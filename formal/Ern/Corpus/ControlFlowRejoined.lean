import Ern.Corpus.ControlFlowHandles
import Ern.Corpus.ControlFlowCalling

/-!
# Control flow corpus: a program that receives a handle on a task, and its terminator (test module)

`let mut y = v; let h = start(&mut y); join(end h); y` (B7.39): the entry is verified against the public contracts of `start` and of `join(end self)` only.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Handled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven

/-- The frame of the entry. -/
def front : Front where
  shape := [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (some 1, 0)]
  names := names

def frontLoom : Loom [] := front.loom terms []

deriving instance DecidableEq for Branch

/-- The requests of the entry before the first call, between the calls, and after them. The code 50 is the initial value. -/
def opening : List (Head (Θo []) Empty × Option Nat) := [(.write (.var 1) (datum 50), none), (.derive (.var 1) .observe, some 20), (.release (.var 20), none), (.derive (.var 1) .modify, some 21), (.derive (.var 2) .modify, some 22)]
def between : List (Head (Θo []) Empty × Option Nat) := [(.derive (.var 2) .observe, some 23), (.release (.var 23), none), (.derive (.var 2) .modify, some 24)]
def closing : List (Head (Θo []) Empty × Option Nat) := [(.readV (.var 1), some 30)]

/-- The data after the first `i` requests of `l`. -/
def past (l : List (Head (Θo []) Empty × Option Nat)) (Cs : List Branch) (i : Nat) : List Branch := (l.take i).foldl (fun Cs h => (eachOne (frontLoom.pose · h.1 h.2) Cs).getD []) Cs

/-- The data at the start, after `start`, and after `join(end self)`: the names of the two variables are all that the entry still uses. -/
def atFirst : List Branch := [{ R := front.woven }]
def atSecond : List Branch := (starting.outs 0).map fun out => { R := { out with env := names } }
def atLast : List Branch := (finishing.outs 0 ++ finishing.outs 1).map fun out => { R := { out with env := names } }

theorem front_settled : (Upward front.shape ∧ (program 0).locals = front.shape.at 0 ∧ (∀ e ∈ front.names, inside (tops front.shape).length e.2 = true ∧ plainLit e.2 = true) ∧ ∀ l ∈ ([] : List Nat), l < front.shape.length) ∧ frontLoom.settled front.woven ∧ ∀ k < front.woven.p.P.length, front.woven.p.s.pframe k = some 1 := ⟨by unfold Upward; decide +kernel, by decide +kernel⟩

theorem past_steps : (∀ i < 5, OptP (opening[i]?) (fun h => eachOne (frontLoom.pose · h.1 h.2) (past opening atFirst i) = some (past opening atFirst (i + 1))) False) ∧
    (∀ i < 3, OptP (between[i]?) (fun h => eachOne (frontLoom.pose · h.1 h.2) (past between atSecond i) = some (past between atSecond (i + 1))) False) ∧
    eachOne (frontLoom.pose · (.readV (.var 1)) (some 30)) atLast = some (past closing atLast 1) := by decide +kernel

/-- The two calls, on the data at the site. -/
theorem start_meets : ∀ c ∈ past opening atFirst 5, starting.meets (starts.call start.sig) c.R 0 [0, 1, 3, 4] (asking 0) (before, operands) ∧ starting.resumes frontLoom c.R 0 [0, 1, 3, 4] names := by decide +kernel

theorem finish_meets : ∀ c ∈ past between atSecond 3, (finishing.meets (finishes.call finish.sig) c.R 0 [0, 1, 2, 3, 5] (holding 0 [taking]) (⟨holding 1 [taking], busy.V, [], busy.kids⟩, receiving) ∧ finishing.resumes frontLoom c.R 0 [0, 1, 2, 3, 5] names) ∨
    (finishing.meets (finishes.call finish.sig) c.R 1 [0, 1, 3] (idle 0 [taking]) (⟨idle 1 [taking], quiet.V, [], []⟩, receiving₀) ∧ finishing.resumes frontLoom c.R 1 [0, 1, 3] names) := by decide +kernel

theorem calls_bare : (∀ c ∈ past opening atFirst 5, c.R.kids = [] ∧ c.regs = []) ∧ ∀ c ∈ past between atSecond 3, c.regs = [] := by decide +kernel

theorem last_closes : ∀ c ∈ past closing atLast 1, c.R.closes ∧ c.fog = [] ∧ Roles.look c.R.env 30 ∈ [some (.data [7]), some (.data [50])] := by decide +kernel

/-! ## The judgment of the entry -/

/-- The contracts of the two functions, for each family of created contexts. -/
def offers (ρ : Roster) (f : Nat) : Option (Pact (Θo []) Empty) := if f = 30 then some (starting.pact (concert (Φ := []) terms).tasks ρ) else if f = 31 then some (finishing.pact (concert (Φ := []) terms).tasks ρ) else none

/-- The interpretation of the roles in the entry: the identities, and the initial value for the code 50. -/
def worth (v : Nat) : Sense := ⟨id, id, fun k => if k < 50 then k else v⟩

theorem worth_reads {v : Nat} (hv : v < 49) : Reads (worth v).v := fun k => by
  show if k < 50 then (if k < 50 then k else v) = k else (if k < 50 then k else v) < 49
  split <;> simp_all

/-- What is fixed around the entry: nothing is static. -/
def home (v : Nat) (ρ : Roster) : Ground [] := { entryGround (Φ := []) terms ρ (program v) with bare := true }

section
variable {v : Nat} {m : Mach} {ρ : Roster}

theorem home_tends (hv : v < 49) : Tends (callWeave (offers ρ) terms m ρ []) frontLoom (home v ρ) (worth v) :=
  call_tends ⟨⟨rfl, rfl⟩, rfl, rfl⟩ ⟨worth_reads hv, plain_sums (worth_reads hv), fun _ _ _ => rfl⟩ ⟨rfl, rfl, rfl, rfl, .inl rfl, nofun, rfl⟩ rfl

/-- The facts of the entry, and those where the last access that it has derived is the one that the name `x` designates: it is alone then, so that this stays true. -/
def Fresh {W : Weave (Θo [])} (hW : W.rely W.ctx = (concert (Φ := []) terms).rely m ρ 0) (T : Guise W) (x : Nat) : Guise W where
  holds as l pt := T.holds as l pt ∧ pt.st.S.C.length = 1 ∧ ∃ a q, pt.env x = some (.desig a q) ∧ a + 1 = pt.st.S.A.length
  steady as l pt s' h hr := by
    have hr' := hr
    rw [hW] at hr'
    obtain ⟨h₁, h₂, h₃⟩ := h
    cases alone_rests h₂ hr'
    exact ⟨h₁, h₂, h₃⟩

theorem derive_last {a q : Nat} {md : Mode} {o : Obs} {w : Edge × Option LVal} {st st' : Shared} (hs : Succ 0 (.derive a q md : Demand Θf) st o w st') : w.2 = some (.desig st.S.A.length q) ∧ st'.S.A.length = st.S.A.length + 1 ∧ st'.S.C.length = st.S.C.length := by
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  exact ⟨rfl, List.length_append.trans rfl, rfl⟩

/-- The text of the entry, for the code 50 of the initial value. -/
def scheme : Plan (Θo []) Empty := series [once (.write (.var 1) (datum 50)), starts.plan start.sig, finishes.plan finish.sig, once (.readV (.var 1)) (some 30)]

theorem scheme_on : onPlan (LVal.on (worth v)) scheme = (program v).entry := rfl

/-- **The judgment of the entry**, against the contracts of the two functions (B4.3; B7.1; B7.39). -/
theorem entry_weft (hv : v < 49) {b : Bool} : Weft (callWeave (offers ρ) terms m ρ []) m b [] (frontLoom.facts (home v ρ) (worth v) (home_tends hv) atFirst) (program v).entry (onward (frontLoom.facts (home v ρ) (worth v) (home_tends hv) (past closing atLast 1))) := by
  let W := callWeave (offers ρ) terms m ρ []
  let F : List Branch → Guise W := fun Cs => frontLoom.facts (home v ρ) (worth v) (home_tends hv) Cs
  have dn : ∀ {A B : Guise W} {p q : Plan (Θo []) Empty} {C : Guise W}, Weft W m b [] A p (onward B) → Weft W m b [] B q (onward C) → Weft W m b [] A (.seq p q) (onward C) := fun h₁ h₂ => .seq h₁ h₂ fun _ _ _ _ _ h => h.elim
  have sk : ∀ {A : Guise W}, Weft W m b [] A .skip (onward A) := .skip fun _ _ _ h => h
  have op₁ : ∀ {i : Nat} {h : Head (Θo []) Empty} {x : Option Nat}, opening[i]? = some (h, x) → Weft W m b [] (F (past opening atFirst i)) (.op (onHead (LVal.on (worth v)) h) x .skip .skip) (onward (F (past opening atFirst (i + 1)))) := fun {i h x} hi => by
    have := past_steps.1 i (lt_of_getElem? hi)
    rw [hi] at this
    exact .op (Loom.poses_sound this fun _ h => h) (minds_none rfl)
  have op₂ : ∀ {i : Nat} {h : Head (Θo []) Empty} {x : Option Nat}, between[i]? = some (h, x) → Weft W m b [] (F (past between atSecond i)) (.op (onHead (LVal.on (worth v)) h) x .skip .skip) (onward (F (past between atSecond (i + 1)))) := fun {i h x} hi => by
    have := past_steps.2.1 i (lt_of_getElem? hi)
    rw [hi] at this
    exact .op (Loom.poses_sound this fun _ h => h) (minds_none rfl)
  -- the last derivation before the first call
  have last : Weft W m b [] (F (past opening atFirst 4)) (once (.derive (.var 2) .modify) (some 22)) (onward (Fresh rfl (F (past opening atFirst 5)) 22)) := by
    refine .op (h := .derive (.var 2) .modify) (fun as l pt ho hp => ?_) (minds_none rfl)
    have h₀ := past_steps.1 4 (by decide)
    obtain ⟨r, h₁, h₂, h₃, h₄⟩ := Loom.poses_sound (W := W) (m := m) (hT := home_tends hv) (h := .derive (.var 2) .modify) (x := some 22) h₀ (fun _ h => h) as l pt ho hp
    refine ⟨r, h₁, h₂, h₃, fun o w st' ha hs => ?_⟩
    obtain ⟨g₁, g₂, g₃⟩ := h₄ o w st' ha hs
    obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h₁
    cases e
    obtain ⟨e₁, e₂, e₃⟩ := derive_last hs
    refine ⟨g₁, g₂, g₃, ?_, _, _, (show ControlFlow.bind pt.env (some 22) w.2 22 = some (.desig pt.st.S.A.length t.2) by rw [e₁]; rfl), e₂.symm⟩
    obtain ⟨c, hc, -, env₀, -, -, E, α, V, -, -, hst⟩ := g₃
    have := (hst.count rfl).1
    rw [(calls_bare.1 c hc).1] at this
    exact this
  have call₁ : Weft W m b [] (Fresh rfl (F (past opening atFirst 5)) 22) (.call (starts.call start.sig)) (onward (F atSecond)) := by
    refine .call (K := starting.pact (concert (Φ := []) terms).tasks ρ) rfl (Visit.calling (f := 30) (Cs := past opening atFirst 5) rfl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, _, rfl⟩ ⟨rfl, fun _ => rfl⟩ rfl (worth_reads hv) (fun as l pt ho hp => ⟨hp.1, fun t ht d hd => ?_⟩) fun c hc => ?_) fun _ => minds_none rfl
    · obtain ⟨-, -, a, q, he, ha⟩ := hp
      obtain ⟨vs, -, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨is, -, ht⟩ := Option.bind_eq_some_iff.1 ht
      have ht : (((pt.env 22).bind LVal.desig?).map fun t => (⟨vs, is, some t⟩ : Entering)) = some t := ht
      rw [he] at ht; cases ht; cases hd; exact ha
    · obtain ⟨h₁, h₂⟩ := start_meets c hc
      exact ⟨0, _, _, _, names, h₁, h₂, fun out ho => List.mem_map.2 ⟨out, ho, by rw [(calls_bare.1 c hc).2]⟩⟩
  have call₂ : Weft W m b [] (F (past between atSecond 3)) (.call (finishes.call finish.sig)) (onward (F atLast)) := by
    refine .call (K := finishing.pact (concert (Φ := []) terms).tasks ρ) rfl (Visit.calling (f := 31) (Cs := past between atSecond 3) rfl ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩, _, rfl⟩ ⟨rfl, fun _ => rfl⟩ rfl (worth_reads hv) (fun as l pt ho hp => ⟨hp, fun t ht d hd => ?_⟩) fun c hc => ?_) fun _ => minds_none rfl
    · obtain ⟨vs, -, ht⟩ := Option.bind_eq_some_iff.1 ht
      obtain ⟨is, -, ht⟩ := Option.bind_eq_some_iff.1 ht
      cases ht; cases hd
    · rcases finish_meets c hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact ⟨0, _, _, _, names, h₁, h₂, fun out ho => List.mem_map.2 ⟨out, List.mem_append.2 (.inl ho), by rw [calls_bare.2 c hc]⟩⟩
      · exact ⟨1, _, _, _, names, h₁, h₂, fun out ho => List.mem_map.2 ⟨out, List.mem_append.2 (.inr ho), by rw [calls_bare.2 c hc]⟩⟩
  have read : Weft W m b [] (F atLast) (once (.readV (.var 1)) (some 30)) (onward (F (past closing atLast 1))) := .op (h := .readV (.var 1)) (Loom.poses_sound (h := .readV (.var 1)) past_steps.2.2 fun _ h => h) (minds_none rfl)
  exact dn (op₁ (i := 0) rfl) (dn (dn sk (dn (op₁ (i := 1) rfl) (dn sk (dn (op₁ (i := 2) rfl) (dn (op₁ (i := 3) rfl) (dn last call₁)))))) (dn (dn sk (dn (op₂ (i := 0) rfl) (dn sk (dn (op₂ (i := 1) rfl) (dn (op₂ (i := 2) rfl) call₂))))) read))

/-- The table of the entry gives each function its signature, and no other one (B4.2). -/
theorem table_sigs : (weaving (manned (Φ := []) offers terms m [] ρ)).table.sigs = (program v).sigs := by
  funext f
  by_cases h₁ : f = 30
  · subst h₁; rfl
  by_cases h₂ : f = 31
  · subst h₂; rfl
  by_cases h₃ : f = 32
  · subst h₃; rfl
  have e₁ : offers ρ f = none := by unfold offers; rw [ite_eq_right h₁, ite_eq_right h₂]
  have e₂ : hired terms f = none := by
    unfold hired terms roll hires
    simp only [List.map_cons, List.map_nil]
    rw [List.filter_cons_of_neg (fun e => h₃ (of_decide_eq_true e).symm)]; rfl
  have e₃ : (program v).resolve f = none := by
    unfold Program.resolve program
    dsimp only
    rw [List.filter_cons_of_neg (fun e => h₁ (of_decide_eq_true e).symm), List.filter_cons_of_neg (fun e => h₂ (of_decide_eq_true e).symm), List.filter_cons_of_neg (fun e => h₃ (of_decide_eq_true e).symm)]; rfl
  show ((offers ρ f).map (·.sig)).or (((hired terms f).map (·.task [])).map (·.pact.sig)) = ((program v).resolve f).map (·.sig)
  rw [e₁, e₂, e₃]; rfl

/-- **The program is accepted with its concurrent terms** (B1.7; B7.1; B7.39), on each machine and for each initial value: with a task, or with the interruption before any publication. -/
theorem handled_accepted (hv : v < 49) (m : Mach) : SafeConcurrent (concert (Φ := []) terms) (fun ρ => weaving (manned (Φ := []) offers terms m [] ρ)) (Ext.empty (Θo [])) m (program v) := by
  have hP := program_formed v
  have hC : (program v).initShared.S.C.length = 1 := rfl
  have hsited : ∀ ρ, Sited (callTable (offers ρ) terms m ρ).sigs start.body ∧ Sited (callTable (offers ρ) terms m ρ).sigs finish.body := fun ρ => by
    have := texts_sited (S := (callTable (offers ρ) terms m ρ).sigs) rfl rfl rfl v
    exact ⟨this.2.1, this.2.2.1⟩
  refine Program.composed (hs := hires) (A₀ := fun ρ => frontLoom.facts (home v ρ) (worth v) (home_tends hv) atFirst) (Q₀ := fun ρ => onward (frontLoom.facts (home v ρ) (worth v) (home_tends hv) (past closing atLast 1))) work_holds hP (program_sited v) (fun f K hK => ?_) (fun ρ => table_sigs) (fun ρ f K hK => ?_)
    (fun b ρ => entry_weft hv _ ?_) (fun ρ _ => ⟨fun as l pt => as = [] ∧ l = [] ∧ pt = ⟨fun _ => none, none, (program v).initShared⟩, fun as l pt s' h hr => ?_⟩) (fun _ => ⟨rfl, rfl, rfl⟩) (fun ρ n src rg md h => by cases h) (fun ρ as l pt hp => ?_) (fun ρ => ?_) ⟨nofun, by unfold Program.Channeled; exact nofun⟩
  · obtain ⟨x, hx, hxn, hxK, -⟩ := hired_some (hs := hires) hK
    cases List.mem_singleton.1 hx
    subst hxn
    exact ⟨_, hx, rfl, hxK, rfl⟩
  · unfold offers at hK
    split at hK
    · rename_i h; subst h; cases hK; exact ⟨start, rfl, start_verified (hsited ρ).1⟩
    · split at hK
      · rename_i h; subst h; cases hK; exact ⟨finish, rfl, finish_verified (hsited ρ).2⟩
      · cases hK
  · exact ⟨⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, ⟨rfl, rfl, rfl, nofun⟩, rfl, ⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, nofun⟩, rfl⟩, ⟨rfl, ⟨rfl, rfl, rfl, nofun⟩, rfl, ⟨rfl, rfl, rfl, nofun⟩, ⟨rfl, rfl, rfl, nofun⟩, rfl⟩, rfl, rfl, rfl, nofun⟩
  · obtain ⟨rfl, rfl, rfl⟩ := h
    rw [alone_rests hC hr]; exact ⟨rfl, rfl, rfl⟩
  · obtain ⟨rfl, rfl, rfl⟩ := hp
    obtain ⟨⟨hk, -, -⟩, -⟩ := init_contentInv hP
    have hstk : (program v).initShared.S.stk 0 = [0] := rfl
    have hpre : EnterPreC (program v).initShared.S 0 (program v).params (program v).locals := ⟨by rw [hstk]; nofun, nofun, upward_ok front_settled.1.1 0, nofun, enter_anchored hk (by rw [hstk]; nofun) nofun⟩
    refine ⟨⟨hpre, encap_of_no_entry rfl hpre, trivial⟩, fun o w st' hx => ?_⟩
    obtain ⟨α, V, hsa, hV, hst⟩ := Front.starts (E := front) (acts := []) (ts := terms) (ρ := ρ) hP ⟨rfl, rfl, fun _ => rfl⟩ front_settled.1 front_settled.2 hx
    refine ⟨⟨_, .head _, rfl, _, .refl, front_settled.2.1, (fun _ => false), α, V, hsa, hV, ?_⟩, hsa.lib⟩
    obtain ⟨ha, hq⟩ := entrySense_same (P := (program v).plain) rfl
    have hq : (entrySense (program v).plain).q = id := funext hq
    have hbl : Baseless (program v).initShared.S := ⟨by show 0 < 1; decide, nofun⟩
    refine ⟨rfl, ⟨fun i hi => (hst.lits.1 i hi).trans (ha i), hst.lits.2⟩, by have := hst.among; rw [hq] at this; exact this, fun k hk hl => ?_, fun x => ?_, hst.inside, hst.few, nofun, hst.count, hst.lone, hst.mono, ⟨Nat.zero_le _, nofun, nofun, fun _ => Baseless.next (s := (program v).initShared) (s' := st') hbl hx⟩⟩
    · have h₀ := hst.contents k hk hl
      have key : ∀ k < front.woven.p.P.length, (front.woven.fills fun _ => false).getD k none = none := by decide +kernel
      rw [key k hk, hq] at h₀
      rw [key k hk]; exact h₀
    · rw [hst.env x, hq]
      cases hx : Roles.look front.woven.env x with
      | none => rfl
      | some u =>
        have key : ∀ e ∈ front.woven.env, OptP (e.2.desig?) (fun d => e.2 = .desig d.1 d.2) False := by decide
        have := key _ (look_mem hx)
        cases u with
        | desig => rfl
        | _ => exact this.elim
  · unfold Epilogue
    rintro as l pt ⟨c, hc, -, env₀, -, hp⟩
    exact Loom.quits (pt := { pt with env := env₀ }) (worth_reads hv) ⟨rfl, _, _, _, rfl⟩ (last_closes c hc).1 hp

end

end Ern.Corpus.ControlFlow.Handled
