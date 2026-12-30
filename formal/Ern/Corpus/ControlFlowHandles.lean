import Ern.Corpus.ControlFlowHandled

/-!
# Control flow corpus: the verification of the functions of a handle (test module)

* `start_verified`: `start` satisfies its public contract, for every use of it, on both machines: its code, the delivery of the handle (O4) and its O7 with the reanchoring of the loan (S1 §73.4), whatever the task does meanwhile;
* `finish_verified`: so does `join(end self)`: it awaits the right task, ends the loan by its actual bearer, and discharges the duty of its receiver.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Handled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven

/-! ## `start` -/

/-- The delivery of the result (B4.6.1, step 3). -/
def delivering : Head (Θo []) Empty := .transfer (.lit (.desig 5 6)) (.lit (.desig 3 1))

/-- What is computed for `start`: its code runs on the data, and, on each path, the handle is delivered and the O7 leaves one of the two outcomes. -/
def StartRuns : Prop := startLoom.simple (·.isNone) (start.code 4 5 operands) = true ∧ OptP (startLoom.exec 40 false (start.code 4 5 operands) [{ R := startCase.visit start [] }]) (fun O => ∀ x ∈ O, OptP (startLoom.act x.2.R delivering none) (fun R => R.Leaves busy [0, 1, 6, 8] ∨ R.Leaves quiet [0, 1]) False) False

instance : Decidable StartRuns := by unfold StartRuns; infer_instance

theorem start_runs : StartRuns := by decide +kernel

theorem found {A : Type} {o : Option A} {p : A → Prop} (h : OptP o p False) : ∃ a, o = some a ∧ p a := by
  cases o with
  | none => exact h.elim
  | some a => exact ⟨a, rfl, h⟩

set_option maxRecDepth 8000 in
theorem start_paths : ∃ O, startLoom.exec 40 false (start.code 4 5 operands) [{ R := startCase.visit start [] }] = some O ∧ ∀ x ∈ O, ∃ R, startLoom.act x.2.R delivering none = some R ∧ (R.Leaves busy [0, 1, 6, 8] ∨ R.Leaves quiet [0, 1]) :=
  (found start_runs.2).imp fun _ h => ⟨h.1, fun x hx => found (h.2 x hx)⟩

theorem start_settled : startLoom.settled (startCase.visit start []) := by decide +kernel

section
variable {P : Nat → Option (Pact (Θo []) Empty)} {m : Mach} {ρ : Roster}

/-- The interpretation of the roles of a callee satisfies what the data suppose of the private places. -/
theorem deep_knows {r : Sense} {K : Known} {n k : Nat} {s : Shared} (hr : Reads r.v) (hK : K.sums = [] ∧ K.near = [] ∧ K.own = k) : Knows K (r.deep n k s).q (r.deep n k s).v := by
  refine ⟨hr, by rw [hK.1]; nofun, fun q i h => ?_⟩
  unfold Known.next at h
  rw [hK.2.1, hK.2.2] at h
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show k ≤ q by simpa using h)
  show onto _ _ _ _ = onto _ _ _ _ + i
  rw [Nat.add_assoc, onto_new, onto_new, Nat.add_assoc]

set_option maxRecDepth 4000 in
/-- Only the first task matters for these data. -/
theorem busy_quit (E : Nat → Bool) : busy.p.quit E = busy.p.quit fun _ => E 0 := rfl

theorem busy_content (E : Nat → Bool) (k : Nat) : busy.content E k = busy.content (fun _ => E 0) k := rfl

/-- What the handle of a task bears is what the contract declares (B4.7.2; B7.39, H2). -/
theorem busy_bears {E : Nat → Bool} {r : Sense} {a : Nat → Nat} {st : Shared} (h₀ : a 0 = r.a 0) (h₂ : st.S.A.length ≤ a 2) : ∀ k < busy.p.P.length, busy.Bears E ⟨a, r.q, r.v⟩ (starting.bound 0 r st) k := fun k hk => by
  refine ⟨fun i hi _ y hy ya hh => ?_, fun i hi => ?_, fun hc => ?_⟩
  · rw [busy_quit] at hy ⊢
    have key : ∀ b : Bool, (∀ i < 4, OptP ((busy.p.quit fun _ => b).A[i]?) (fun y => (y.holder = .place 2 ∧ i = 2 ∧ y.footprint = [0]) ∨ y.holder = .frame 1 ∨ y.holder = .frame 2) True) ∧ (busy.p.quit fun _ => b).s.ancs 2 = [0] := by intro b; cases b <;> decide +kernel
    obtain ⟨h₁, e₂⟩ := key (E 0)
    have h₁ := h₁ i hi
    rw [hy] at h₁
    obtain ⟨e₀, rfl, e₁⟩ := h₁.resolve_right fun h => by rw [hh] at h; rcases h with h | h <;> cases h
    obtain rfl : k = 2 := by rw [hh] at e₀; injection e₀
    refine ⟨.inl ⟨rfl, h₂⟩, fun t ht => ?_, fun l hl _ => ?_⟩
    · rw [e₂] at ht; cases List.mem_singleton.1 ht; exact .inl ⟨rfl, h₀⟩
    · rw [e₁] at hl; cases List.mem_singleton.1 hl; exact .inl ⟨rfl, rfl⟩
  · have key : ∀ k < 5, ∀ i ∈ busy.p.s.D k, i = 2 ∧ k = 2 := by decide
    obtain ⟨rfl, rfl⟩ := key k hk i hi
    exact .inl ⟨rfl, h₂⟩
  · rw [busy_content] at hc
    have key : ∀ b : Bool, ∀ k < 5, busy.content (fun _ => b) k = some 49 → k = 4 := by intro b; cases b <;> decide +kernel
    cases key _ k hk hc
    exact .inr ⟨rfl, rfl⟩

theorem quiet_bears {E : Nat → Bool} {r r' : Sense} {st : Shared} : ∀ k < quiet.p.P.length, quiet.Bears E r' (starting.bound 0 r st) k := fun k hk => by
  refine ⟨fun i hi _ y hy ya hh => ?_, fun i hi => ?_, fun hc => ?_⟩
  · have key : ∀ i < 2, ∀ k < 5, OptP (quiet.p.A[i]?) (fun y => y.holder ≠ .place k) True := by decide
    have := key i hi k hk
    rw [show quiet.p.A[i]? = some y from hy] at this
    exact absurd hh this
  · have key : ∀ k < 5, quiet.p.s.D k = [] := by decide
    rw [key k hk] at hi; cases hi
  · have key : ∀ k < 5, quiet.content (fun _ => false) k ≠ some 49 := by decide +kernel
    exact absurd hc (key k hk)

/-- **`start` satisfies its contract** (B4.3; B7.39, H1–H4), for every state that its precondition describes, whatever the data contains, under every step that the task can do, on each machine. -/
theorem start_verified (hS : Sited (callTable P terms m ρ).sigs start.body) : Verified (callTable P terms m ρ) (Ext.empty (Θo [])) m (starting.pact (concert (Φ := []) terms).tasks ρ) start := by
  refine ⟨rfl, by decide, hS, nofun, fun c lam t st _ hpre _ hk => ?_⟩
  obtain ⟨n, r⟩ := lam
  obtain ⟨rfl, x, hx, ht, E, hp⟩ := hpre
  obtain ⟨rfl, rfl⟩ : n = 0 ∧ x = (before, operands) := by
    cases n with
    | zero => cases hx; exact ⟨rfl, rfl⟩
    | succ => cases hx
  have ht : t = operands.on r := ht
  subst ht
  obtain ⟨⟨g, hstk⟩, -⟩ := hp.based
  have hent := start_enters
  obtain ⟨O, hO, hex⟩ := start_paths
  have hsim := start_runs.1
  let r₁ := r.deep 4 5 st
  let W := callWeave P terms m ρ [r.a 3]
  have hT : Tends W startLoom ((staff (concert (Φ := []) terms).tasks ρ).under st) r₁ := call_tends ⟨⟨rfl, rfl⟩, rfl, rfl⟩ (deep_knows hp.reads ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, .inl rfl, by decide, rfl⟩ rfl
  have hcode : onPlan (LVal.on r₁) (start.code 4 5 operands) = start.code st.S.A.length st.S.P.length (operands.on r) := by
    rw [code_on (F := start) (r := r₁) (N := st.S.A.length) (M := st.S.P.length) hp.reads (fun b => onto_new) (fun b => onto_new) (by decide) (by decide) operands]
    rfl
  have hW := Loom.exec_sound (m := m) (b := true) (hT := hT) (ds := []) nofun _ (fun e => by cases e) (Loom.simple.lists rfl hsim) hO
  rw [hcode] at hW
  have hf := Loom.simple_frag (G := startLoom) (W := W) (φ := LVal.on r₁) hT.tasks.2.2 _ _ hsim
  rw [hcode] at hf
  refine ⟨_, _, _, [], implements_of (P := P) (ts := terms) (m := m) (ρ := ρ) (W := W) rfl rfl hW hf (fun o w st₁ hs => ?_) (fun h ho => ho) fun l pt ho hq hpa => ?_⟩
  · -- the start
    obtain ⟨⟨hsa, hst⟩, hA⟩ := hp.enters hent hs (G := startLoom) (by decide)
    refine ⟨⟨fun y hy => by cases List.mem_singleton.1 hy; exact hA, ?_⟩, _, .head _, rfl, _, .refl, start_settled, E, _, st₁.V, hsa, overlay_nil hsa, by rw [over_same hsa]; exact hst⟩
    exact Crew.governed_snoc (h := []) Crew.governed_nil (fun d' o' e => by cases (show (⟨.op _ (.core (.enter _ _)) _ _ _, st, st₁⟩ : Rec (Θo []) Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); trivial) (confined_free _)
  · -- the end
    obtain ⟨c, hc, -, env₀, -, hfact⟩ := hq
    obtain ⟨R, hR, hend⟩ := hex _ (mem_leaving.1 hc)
    obtain ⟨d, hd, hleg, -, hsu⟩ := Loom.act_sound (m := m) (hT := hT) hR l ⟨env₀, pt.pay, pt.st⟩ ho hfact
    obtain rfl : Demand.transfer (r₁.a 5) (r₁.q 6) (r₁.a 3) (r₁.q 1) = d := by
      have := Option.some.inj hd
      injection this
    refine ⟨hleg, ⟨fun _ l pt => ∃ env₁, (startLoom.fact ((staff (concert (Φ := []) terms).tasks ρ).under st) r₁ hT R).holds l ⟨env₁, pt.pay, pt.st⟩, fun _ l pt s' ⟨env₁, h⟩ hr => ⟨env₁, (startLoom.fact _ r₁ hT R).steady l _ s' h hr⟩⟩, fun o w st' ha hs => ?_, fun l' pt' ho' ⟨env₁, hq'⟩ hpa' => ?_⟩
    · obtain ⟨h₁, h₂, h₃⟩ := hsu o w st' ha hs
      exact ⟨h₂, _, h₃⟩
    · obtain ⟨-, E', α, V, hsa, hV, hst⟩ := hq'
      cases overlay_same hV
      rw [over_same hsa] at hst
      obtain ⟨hkp, hlP, hbk⟩ := paced_back hk hpa'
      have hlow : ∀ i < 6, α i = r₁.a i := hst.lits.1
      -- a place of before that survives is one of the caller
      have hcl : ∀ {o w st'}, Succ 0 (.exit : Demand Θf) pt'.st o w st' → ∀ q < st.S.P.length, st'.S.flat.Usable q → ∃ k < 5, q = r.q k := fun hs q hq hu =>
        hp.closed (fun _ h => absurd h List.not_mem_nil) q (hbk q hq ((succ_usable hkp hs (Nat.lt_of_lt_of_le hq hlP)).1 hu).1)
      have hlive : ∀ {d : Nat} {st' : Shared}, d < st'.S.C.length → ¬ st.S.Live d → d ≠ 0 := fun _ hn e => by
        subst e; exact hn (SC.live_of_stk (by rw [hstk]; nofun))
      rcases hend with hl | hl
      · have h6 : 6 < R.p.A.length := by
          have := ((hl.1 E' hst.ending).1.2.2.1 2 (by rw [Pat.quit_len]; decide)).1
          rwa [Pat.quit_len] at this
        refine Visit.leaves (K := starting) (n := 0) (r := r) (N := 4) (M := 5) hp.reads hstk rfl hst hsa ho' hl (.head _) rfl (by decide) (by decide) rfl fun o w st' hs hq => ⟨hcl hs, busy_bears ?_ ?_, fun d x hd _ _ => ?_, nofun⟩
        · exact (hlow 0 (by decide)).trans (onto_old (α := r.a) (n := 4) (a := st.S.A.length) (i := 0) (by decide))
        · have h₄ : α 4 = st.S.A.length := (hlow 4 (by decide)).trans (onto_new (α := r.a) (n := 4) (a := st.S.A.length) (i := 0))
          have := hst.mono rfl 4 6 (by decide) h6
          show st.S.A.length ≤ α 6
          omega
        · have h₁ : d < st'.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hd.1]; nofun)
          have h₂ := hlive h₁ hd.2
          have h₃ : st'.S.C.length = 2 := hq.count
          have h₄ : st.S.C.length = 1 := hp.count
          show d = st.S.C.length
          omega
      · refine Visit.leaves (K := starting) (n := 0) (r := r) (N := 4) (M := 5) hp.reads hstk rfl hst hsa ho' hl (.tail _ (.head _)) rfl (by decide) (by decide) rfl fun o w st' hs hq => ⟨hcl hs, quiet_bears, fun d x hd _ _ => ?_, nofun⟩
        have h₁ : d < st'.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hd.1]; nofun)
        have h₂ := hlive h₁ hd.2
        have h₃ : st'.S.C.length = 1 := hq.count
        omega

/-! ## `join(end self)`, for a handle with a task -/

def busyCase : Case := cased (holding 0 [taking]) busy.V ⟨[(0, .desig 4 1)], [], none⟩
def quietCase : Case := cased (idle 0 [taking]) quiet.V ⟨[(0, .desig 2 1)], [], none⟩

/-- What is fixed for the code of the terminator. -/
def finishLoom (n : Nat) : Loom [] := { K := { own := 5, sub := true }, n := n }

/-- The requests of the terminator when the handle has a task, in their order: the prologue moves the handle to a local (O4), then the task is awaited, the loan is followed to its bearer and ended, and the duty is discharged. -/
def acts : List (Head (Θo []) Empty × Option Nat) := [(.write (.lit (.desig 5 5)) (datum 0), none), (.transfer (.lit (.desig 4 1)) (.lit (.desig 6 6)), none), (.pure (.field 2) [.var 10], some 50), (.readV (.var 50), some 51), (.join (.var 51), none), (.pure (.field 1) [.var 10], some 52),
  (.follow (.var 52) leaf, some 53), (.release (.var 53), none), (.pure (.field 3) [.var 10], some 54), (.write (.var 54) (datum 0), none)]

/-- The data before the request `i`. -/
def held (i : Nat) : Pass := (acts.take i).foldl (fun R h => ((finishLoom 7).ask R h.1 h.2).getD R) (busyCase.visit finish busy.kids)

/-- Where the duty is then: in the handle of the caller, in that of the callee, or nowhere. -/
def mark (i : Nat) : Option Nat := if i < 2 then some 4 else if i < 10 then some 9 else none

theorem busy_enters : busyCase.Enters finish ⟨holding 1 [taking], busy.V, [], busy.kids⟩ ∧ (finishLoom 7).settled (held 0) := by decide +kernel

theorem held_steps : ∀ i < 10, OptP (acts[i]?) (fun h => (finishLoom 7).ask (held i) h.1 h.2 = some (held (i + 1))) False := by decide +kernel

theorem held_marks : ∀ i < 11, ∀ k ∈ mark i, (held i).Marks k := by decide +kernel

theorem held_len : ∀ i < 11, (held i).p.P.length = 10 := by decide +kernel

/-- The leaves of these data, and where the O4 takes the mark. -/
theorem held_leaves : (footprint (held 0).p.P 5 = [5] ∧ footprint (held 0).p.P 4 = [4]) ∧ (partOf (held 1).p.P 4 1 ∧ Access.corr (held 1).p.P 1 6 4 = some 9) ∧ (Roles.look (held 9).env 54 = some (.desig 6 9) ∧ footprint (held 10).p.P 9 = [9] ∧ ∀ E ∈ (held 10).endings, (held 10).content E 9 = some 0) := by decide +kernel

theorem held_ends : (held 10).Leaves ⟨freed, [some 7, none, none, none, none], [], [tasked [0, 2] true]⟩ [0, 1, 3] ∧ Roles.look (held 4).env 51 = some (.data [1]) := by decide +kernel

section
variable {W : Weave (Θo [])} {m : Mach}

/-- The facts of a plan that no transfer leaves. -/
def onward (T : Guise W) : Option Way → Guise W
  | none => T
  | some _ => .never W

theorem poses_of {P Q : Sure W} {h : Head (Θo []) Empty} {x : Option Nat} (H : Asks W m P h x Q) : Poses W m (P.with []) h x (Q.with []) := by
  rintro as l pt ho ⟨rfl, hp⟩
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := H l pt ho hp
  exact ⟨d, h₁, h₂, h₃, fun o w st' ha hs => let ⟨g₁, g₂, g₃⟩ := h₄ o w st' ha hs; ⟨g₁, g₂, rfl, g₃⟩⟩

theorem minds_none {P : Guise W} {k : Ask (Θo []) Empty} (hd : W.dest = []) : Minds W P k := ⟨[], fun _ _ _ _ _ r hr => by rw [hd] at hr; cases hr⟩

theorem weft_then {P R Q : Guise W} {p q : Plan (Θo []) Empty} (h₁ : Weft W m true [] P p (onward R)) (h₂ : Weft W m true [] R q (onward Q)) : Weft W m true [] P (.seq p q) (onward Q) := .seq h₁ h₂ fun _ _ _ _ _ h => h.elim

/-- These requests move no value and write no leaf. -/
def _root_.Ern.ControlFlow.Head.leavesValues : Head (Θo []) Empty → Prop
  | .pure _ _ | .readV _ | .follow _ _ | .release _ | .join _ => True
  | _ => False

theorem leaves_of_head {h : Head (Θo []) Empty} (hh : h.leavesValues) {env : Env} {d : Demand (Θo [])} (hd : h.request env = some (.core d)) : d.leavesValues := by
  cases h <;> first | exact hh.elim | (obtain ⟨_, _, e⟩ := Option.map_eq_some_iff.1 hd; cases e; trivial)

end

section
variable {P : Nat → Option (Pact (Θo []) Empty)} {m : Mach} {ρ : Roster} {U₀ : Ground []} {r : Sense} {hT : Tends (callWeave P terms m ρ []) (finishLoom 7) U₀ r} {st : Shared} {p d : Nat}

/-- Each request of the terminator, on its data. -/
theorem held_asks {i : Nat} {h : Head (Θo []) Empty} {x : Option Nat} (hi : acts[i]? = some (h, x)) : Asks (callWeave P terms m ρ []) m ((finishLoom 7).fact U₀ r hT (held i)) (onHead (LVal.on r) h) x ((finishLoom 7).fact U₀ r hT (held (i + 1))) := by
  have := held_steps i (lt_of_getElem? hi)
  rw [hi] at this
  exact Loom.ask_sound this

/-- **The end of the loan by its actual bearer** (B7.39, H1, H2, H4; S1 §62), at the instruction of the terminator, whichever facts of the other contexts hold: each condition of S1 §62 is there, on the identity that the `follow` has read again. The authority is active and derived; a part of the receiver holds it, on which the frame of the terminator has an exercisable `Modify`;
no active authority descends from it; and no usable place depends on it, but this part. -/
theorem held_releases {l : Past (Θo []) Empty} {pt : Point} (ho : (callWeave P terms m ρ []).owed l) (h : ((finishLoom 7).fact U₀ r hT (held 7)).holds l pt) : ∃ (a q : Nat) (y : Authority), pt.env 53 = some (.desig a q) ∧ pt.st.S.A[a]? = some y ∧ y.origin ≠ none ∧ y.holder = .place (r.q 7) ∧ HasRight (pt.st.S.view 0) .modify (r.q 7) ∧
    ReleasePre (pt.st.S.view 0) a ∧ Legal 0 (.release a : Demand Θf) pt.st := by
  obtain ⟨d, h₁, h₂, -⟩ := held_asks (P := P) (m := m) (ρ := ρ) (hT := hT) (i := 7) rfl l pt ho h
  obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 h₁
  obtain ⟨v, hv, hd⟩ := Option.bind_eq_some_iff.1 ht
  cases e
  cases v with
  | desig a q =>
    cases hd
    have hpre : ReleasePre (pt.st.S.view 0) a := h₂.1
    obtain ⟨-, E, α, V, hsa, hV, hst⟩ := h
    cases overlay_same hV
    rw [over_same hsa] at hst
    have hc := (hst.count rfl).2
    -- the role that the name designates, and its record
    have key : ∀ E ∈ (held 7).endings, OptP (((held 7).p.quit E).A[2]?) (fun y => y.active = true ∧ y.holder = .place 7) False := by decide +kernel
    have h₀ := hst.env 53
    rw [show Roles.look (held 7).env 53 = some (.desig 2 0) by decide +kernel] at h₀
    rw [show pt.env 53 = _ from hv] at h₀
    cases h₀
    have hk := key E hst.ending
    cases hy : ((held 7).p.quit E).A[2]? with
    | none => rw [hy] at hk; exact hk.elim
    | some y =>
      rw [hy] at hk
      obtain ⟨z, hz, hza, hr⟩ := hst.among.here.fit.row 2 y (by show 2 ≤ 2; decide) hy
      obtain ⟨-, -, -, hh, -⟩ := hr hk.1
      rw [hk.2] at hh
      have hh : z.holder = .place (r.q 7) := hh
      have hz' : (pt.st.S.view 0).A[α 2]? = some z := hz
      have h₃ := hpre.derived
      have h₄ := hpre.holderRight
      rw [hz'] at h₃ h₄
      exact ⟨α 2, _, z, hv, hz, h₃, hh, by have h₄ : HolderRight _ z.holder := h₄; rw [hh] at h₄; exact h₄, hpre, h₂⟩
  | _ => cases hd

/-- **The course of the duty along these requests** (B5.6.4): it moves with the handle, stays with it while the task is awaited and the loan is ended, and the last write discharges it. -/
theorem held_tracked (hone : ∀ r, Belongs st.S p r → Bearer (Θo []) st r → r = d) {i : Nat} {h : Head (Θo []) Empty} {x : Option Nat} (hi : acts[i]? = some (h, x)) :
    Asks (callWeave P terms m ρ []) m ((finishLoom 7).tracked U₀ r hT (held i) st p d (mark i)) (onHead (LVal.on r) h) x ((finishLoom 7).tracked U₀ r hT (held (i + 1)) st p d (mark (i + 1))) := by
  have H := held_asks (P := P) (m := m) (ρ := ρ) (hT := hT) hi
  have h11 : i < 10 := lt_of_getElem? hi
  have hm : ∀ k, mark i = some k → (held i).Marks k := fun k e => held_marks i (by omega) k e
  have hm' : ∀ k, mark (i + 1) = some k → (held (i + 1)).Marks k := fun k e => held_marks (i + 1) (by omega) k e
  -- the places of the data in the state
  have fit : ∀ {l pt}, ((finishLoom 7).fact U₀ r hT (held i)).holds l pt → ∃ E α, (held i).p.quit E = (held i).p.quit E ∧ Fit ((held i).p.quit E) α r.q pt.st.S 0 ∧ KInvCA pt.st.S := fun {l pt} hf => by
    obtain ⟨-, E, α, V, hsa, hV, hst⟩ := hf
    cases overlay_same hV
    rw [over_same hsa] at hst
    have hc := (hst.count rfl).2
    exact ⟨E, α, rfl, hc ▸ hst.among.here.fit, hst.among.here.kernel⟩
  have len : ∀ {i k : Nat} {E : Nat → Bool}, i < 11 → k < 10 → k < ((held i).p.quit E).P.length := fun {i k E} hi hk => (held_len i hi).symm ▸ hk
  match i, hi, h11 with
  | 0, hi, _ =>
    cases hi
    refine Asks.tracked H rfl hone hm hm' fun l pt d' o w st' hf h₁ hs hf' hc => ?_
    obtain rfl : Demand.write (r.a 5) (r.q 5) [r.v 0] = d' := by have := Option.some.inj h₁; injection this
    refine .borne hc ⟨(fact_due hf' (hm' 4 rfl)).owes, rfl, fun ⟨l', h₂, h₃⟩ => ?_⟩
    obtain ⟨E, α, -, hF, hk⟩ := fit hf
    obtain ⟨t₁, g₁, rfl⟩ := (hF.region hk (len (by decide) (by decide : 5 < 10))).1 h₂
    obtain ⟨t₂, g₂, e⟩ := (hF.region hk (len (by decide) (by decide : 4 < 10))).1 h₃
    have e₁ : t₁ = 5 := by have : t₁ ∈ footprint (held 0).p.P 5 := g₁; rw [held_leaves.1.1] at this; exact List.mem_singleton.1 this
    have e₂ : t₂ = 4 := by have : t₂ ∈ footprint (held 0).p.P 4 := g₂; rw [held_leaves.1.2] at this; exact List.mem_singleton.1 this
    subst e₁; subst e₂
    exact absurd (hF.injP _ (region_lt g₂) _ (region_lt g₁) e) (by decide)
  | 1, hi, _ =>
    cases hi
    refine Asks.tracked H rfl hone hm hm' fun l pt d' o w st' hf h₁ hs hf' hc => ?_
    obtain rfl : Demand.transfer (r.a 4) (r.q 1) (r.a 6) (r.q 6) = d' := by have := Option.some.inj h₁; injection this
    obtain ⟨E, α, -, hF, hk⟩ := fit hf
    refine .borne hc ⟨(fact_due hf' (hm' 9 rfl)).owes, .inl ⟨(hF.part hk (len (by decide) (by decide : 1 < 10))).2 ⟨4, rfl, held_leaves.2.1.1⟩, ?_⟩⟩
    refine (hF.corr hk (len (by decide) (by decide : 1 < 10)) (len (by decide) (by decide : 6 < 10)) 5 4 (by decide) (len (by decide) (by decide))).1.trans ?_
    rw [show Access.corr ((held 1).p.quit E).P 1 6 4 = some 9 from held_leaves.2.1.2]; rfl
  | 9, hi, _ =>
    cases hi
    refine Asks.tracked H rfl hone hm hm' fun l pt d' o w st' hf h₁ hs hf' hc => ?_
    obtain ⟨hset, E, α, V, hsa, hV, hst⟩ := hf
    have he : pt.env 54 = some (.desig (r.a 6) (r.q 9)) := by
      have h₀ := hst.env 54
      rw [held_leaves.2.2.1] at h₀
      rw [show pt.env 54 = _ from h₀]
      show some (LVal.desig (α 6) _) = _
      rw [hst.lits.1 6 (by decide)]
    have hz : r.v 0 = 0 := hT.known.reads.lit (by decide)
    obtain rfl : Demand.write (r.a 6) (r.q 9) [0] = d' := by
      have h₂ : (((pt.env 54).bind LVal.desig?).bind fun t => some (Req.core (Demand.write t.1 t.2 [r.v 0]) : Req (Θo []) Empty)) = some (.core d') := h₁
      rw [he, hz] at h₂
      have := Option.some.inj h₂; injection this
    have hd := fact_due (hT := hT) (l := l) ⟨hset, E, α, V, hsa, hV, hst⟩ (hm 9 rfl)
    refine .discharged hc ⟨fun h => h, ?_, fun ho => ?_⟩
    · show zeroed ⟨[.kernel 0 (.write (r.a 6) (region pt.st.S (r.q 9)))], (region pt.st.S (r.q 9)).zip [0]⟩ pt.st st' (r.q 9)
      exact ⟨rfl, by rw [hd.leaf]; nofun, by rw [hd.leaf]; rfl⟩
    · obtain ⟨-, E', α', V', hsa', hV', hst'⟩ := hf'
      cases overlay_same hV'
      rw [over_same hsa'] at hst'
      have h9 : 9 < (held 10).p.P.length := by rw [held_len 10 (by decide)]; decide
      have hlf : isLeaf (held 10).p.P 9 := leaf_of held_leaves.2.2.2.1
      have hv := hst'.contents 9 h9 hlf
      rw [Pass.fills_at h9, held_leaves.2.2.2.2 E' hst'.ending] at hv
      obtain ⟨-, l', hl', hv'⟩ := owing_iff.1 (show Owing Θf st' (r.q 9) from ho)
      rw [show region st'.S (r.q 9) = [r.q 9] from fit_cell hst'.among.here.fit h9 held_leaves.2.2.2.1] at hl'
      cases List.mem_singleton.1 hl'
      rw [show st'.V (r.q 9) = some (r.v 0) from hv, hz] at hv'
      cases hv'
  | 2, hi, _ | 3, hi, _ | 4, hi, _ | 5, hi, _ | 6, hi, _ | 7, hi, _ | 8, hi, _ => cases hi; exact Asks.tracked_still H rfl hone (hm 9 rfl) (hm' 9 rfl) fun _ _ h₁ => by refine leaves_of_head ?_ h₁; exact True.intro

/-- The operands of the terminator, for a handle with a task. -/
def receiving : Entering := ⟨[(0, .desig 4 1)], [], none⟩

/-- **The code of the terminator, with the course of the duty** (B5.6.4; B7.39, H5). -/
theorem finish_weft (hone : ∀ r, Belongs st.S p r → Bearer (Θo []) st r → r = d) : Weft (callWeave P terms m ρ []) m true [] (((finishLoom 7).tracked U₀ r hT (held 0) st p d (some 4)).with []) (onPlan (LVal.on r) (finish.code 5 5 receiving))
    (onward (((finishLoom 7).tracked U₀ r hT (held 10) st p d none).with [])) := by
  let S : Nat → Guise (callWeave P terms m ρ []) := fun i => ((finishLoom 7).tracked U₀ r hT (held i) st p d (mark i)).with []
  have op : ∀ {i : Nat} {h : Head (Θo []) Empty} {x : Option Nat}, acts[i]? = some (h, x) → Weft (callWeave P terms m ρ []) m true [] (S i) (.op (onHead (LVal.on r) h) x .skip .skip) (onward (S (i + 1))) := fun hi => .op (poses_of (held_tracked hone hi)) (minds_none rfl)
  have paid : ∀ {i as l pt}, (S i).holds as l pt → pt.pay = none := fun {i as l pt} h => by
    obtain ⟨-, ⟨-, E, α, V, -, -, hst⟩, -⟩ := h; exact hst.pay
  refine weft_then (R := S 2) (weft_then (R := S 1) (op (i := 0) rfl) (weft_then (R := S 2) (op (i := 1) rfl) (.skip fun _ _ _ h => h))) ?_
  refine Weft.block (R := onward (S 10)) ?_ (fun w as l pt h => ?_) (fun _ _ _ _ h => h) fun _ _ _ _ _ h => h.elim
  rotate_left
  · cases w with
    | none => exact paid h
    | some => exact h.elim
  refine weft_then (R := S 3) (op (i := 2) rfl) (weft_then (R := S 4) (op (i := 3) rfl) ?_)
  refine Weft.cond (S := fun b => if b then S 4 else .never _) (fun as l pt _ h => ⟨true, ?_, h⟩) ?_ (.skip fun _ _ _ h => h.elim)
  · obtain ⟨-, ⟨-, E, α, V, -, -, hst⟩, -⟩ := h
    have h₀ := hst.env 51
    rw [held_ends.2] at h₀
    show testOf pt.env (.var 51) = some true
    unfold testOf
    rw [show (Opd.var 51).eval pt.env = some (.data [r.v 1]) from h₀, hT.known.reads.lit (by decide : 1 < 50)]; rfl
  · exact weft_then (R := S 5) (op (i := 4) rfl) (weft_then (R := S 6) (op (i := 5) rfl) (weft_then (R := S 7) (op (i := 6) rfl) (weft_then (R := S 8) (op (i := 7) rfl) (weft_then (R := S 9) (op (i := 8) rfl) (op (i := 9) rfl)))))

end

end

/-! ## `join(end self)`, for every handle -/

/-- The outcomes, and the operands of the terminator for a handle without task. -/
def joined : Pass := ⟨freed, [some 7, none, none, none, none], [], [tasked [0, 2] true]⟩
def untasked : Pass := ⟨seen 1 [] .moved [], [some 50, none, none, none, none], [], []⟩
def receiving₀ : Entering := ⟨[(0, .desig 2 1)], [], none⟩

/-- What is computed for a handle without task: the terminator only takes it. -/
def QuietRuns : Prop := (finishLoom 5).simple (·.isNone) (finish.code 3 5 receiving₀) = true ∧ OptP ((finishLoom 5).exec 40 false (finish.code 3 5 receiving₀) [{ R := quietCase.visit finish [] }]) (fun O => ∀ x ∈ O, x.2.R.Leaves untasked [0, 1]) False

instance : Decidable QuietRuns := by unfold QuietRuns; infer_instance

theorem quiet_runs : QuietRuns := by decide +kernel

set_option maxRecDepth 8000 in
theorem quiet_paths : ∃ O, (finishLoom 5).exec 40 false (finish.code 3 5 receiving₀) [{ R := quietCase.visit finish [] }] = some O ∧ ∀ x ∈ O, x.2.R.Leaves untasked [0, 1] := found quiet_runs.2

theorem quiet_enters : quietCase.Enters finish ⟨idle 1 [taking], quiet.V, [], []⟩ ∧ (finishLoom 5).settled (quietCase.visit finish []) := by decide +kernel

/-- What the outcomes have in common: the handle is moved, nothing is due, and nothing is held. -/
def Emptied (out : Pass) : Prop := (out.p.P = places 1 ∧ out.p.ext = 0 ∧ ∀ k < 5, out.p.s.D k = []) ∧ (∀ k ∈ [2, 3, 4], out.p.s.I k = .moved) ∧ (∀ y ∈ out.p.A, ∀ k < 5, y.holder ≠ .place k) ∧ ∀ E ∈ endings 1, ∀ k < 5, out.content E k ≠ some 49

instance (out : Pass) : Decidable (Emptied out) := by unfold Emptied; infer_instance

theorem outcomes_emptied : Emptied joined ∧ Emptied untasked := by decide +kernel

theorem joined_content (E : Nat → Bool) (k : Nat) : joined.content E k = joined.content (fun j => decide (j = 0) && E 0) k := rfl

section
variable {P : Nat → Option (Pact (Θo []) Empty)} {m : Mach} {ρ : Roster} {U : Ground []} {r : Sense} {out : Pass} {E : Nat → Bool} {st st' : Shared}

theorem emptied_content (h : Emptied out) (he : ∀ k, out.content E k = out.content (fun j => decide (j = 0) && E 0) k) {k : Nat} (hk : k < 5) : out.content E k ≠ some 49 := by
  rw [he k]; exact h.2.2.2 _ (mem_endings fun j hj => by simp; omega) k hk

/-- Nothing survives the terminator (B4.7.2; B7.39, H2). -/
theorem emptied_bears (h : Emptied out) (he : ∀ k, out.content E k = out.content (fun j => decide (j = 0) && E 0) k) {B : Allowance} : ∀ k < out.p.P.length, out.Bears E r B k := fun k hk => by
  have hk : k < 5 := by rw [h.1.1] at hk; exact hk
  refine ⟨fun i _ _ y hy _ hh => ?_, fun i hi => ?_, fun hc => absurd hc (emptied_content h he hk)⟩
  · rw [Pat.quit_get] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    rw [(quit_same y₀ E).2.2.2.1] at hh
    exact absurd hh (h.2.2.1 y₀ (List.mem_of_getElem? hy₀) k hk)
  · rw [h.1.2.2 k hk] at hi; cases hi

/-- **The receiver is relinquished** (B5.6.4, T1; B7.39, H5): its former value has moved, nothing of it is due, and each duty that it bore has been discharged. -/
theorem emptied_relinquished (hq : Poised U r out E st') (h : Emptied out) (he : ∀ k, out.content E k = out.content (fun j => decide (j = 0) && E 0) k) {B : Allowance} {g : Sig} {t : Entering} {l : Past (Θo []) Empty} (hc : ∀ x, Belongs st.S (r.q 1) x → Bearer (Θo []) st x → Course x l none) :
    Relinquished B g t (r.q 1) st .returned l st' := by
  have hl : out.p.P.length = 5 := by rw [h.1.1]; rfl
  have hown : ∀ k < out.p.P.length, OptP (out.p.P[k]?) (fun y => y.owner = .frame 1) False := by rw [h.1.1]; decide
  refine ⟨⟨fun x hb ho => ?_, fun x hx hi => ?_⟩, fun x hb hr => .inl ⟨none, hc x hb hr, nofun⟩, fun e => by cases e⟩
  · obtain ⟨k, rfl, hp⟩ := hq.belongs hown (by omega) hb
    obtain ⟨t', hp', -, hc'⟩ := hq.owing hp.1 ho
    exact emptied_content h he (hl ▸ hp'.1) hc'
  · obtain ⟨k, hk, rfl⟩ := (hq.among.here.fit.region hq.among.here.kernel (show 1 < _ by show 1 < out.p.P.length; omega)).1 hx
    have key : ∀ k ∈ footprint (places 1) 1, k ∈ [2, 3, 4] := by decide
    have hm : k ∈ [2, 3, 4] := key k (by have : k ∈ footprint out.p.P 1 := hk; rwa [h.1.1] at this)
    have := hq.among.here.fit.init k (region_lt hk) (mem_footprint.1 hk).2.1
    rw [show (out.p.quit E).s.I k = _ from h.2.1 k hm] at this
    rw [this] at hi; cases hi

/-- The first operation of the callee, in the history of what it owes. -/
theorem entered_owed {s : Shared} {ps : List Nat} {sh : UnitShape} {o : Obs} (hA : Aside 0 [] [] st s) : (callWeave P terms m ρ []).owed [Rec.of 0 (.enter ps sh) o st s] :=
  ⟨fun y hy => by cases List.mem_singleton.1 hy; exact hA, Crew.governed_snoc (h := []) Crew.governed_nil (fun d' o' e => by cases (show (⟨.op _ (.core (.enter _ _)) _ _ _, st, s⟩ : Rec (Θo []) Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); trivial) (confined_free _)⟩

/-- **`join(end self)` satisfies its contract** (B4.3; B5.6.4; B7.39, H1, H2, H5), for a handle with a task, whether this one has ended or not, and for a handle without task, on each machine. -/
theorem finish_verified (hS : Sited (callTable P terms m ρ).sigs finish.body) : Verified (callTable P terms m ρ) (Ext.empty (Θo [])) m (finishing.pact (concert (Φ := []) terms).tasks ρ) finish := by
  refine ⟨rfl, by decide, hS, nofun, fun c lam t st _ hpre _ hk => ?_⟩
  obtain ⟨n, r⟩ := lam
  obtain ⟨rfl, x, hx, ht, E, hp⟩ := hpre
  obtain ⟨⟨g, hstk⟩, -⟩ := hp.based
  let r₁ := r.deep 5 5 st
  match n, hx with
  | 0, hx =>
    cases hx
    have ht : t = receiving.on r := ht
    subst ht
    have hent := busy_enters
    let W := callWeave P terms m ρ []
    have hT : Tends W (finishLoom 7) ((staff (concert (Φ := []) terms).tasks ρ).under st) r₁ := call_tends ⟨⟨rfl, rfl⟩, rfl, rfl⟩ (deep_knows hp.reads ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, .inr rfl, nofun, rfl⟩ rfl
    have hown : ∀ k < (holding 1 [taking]).P.length, OptP ((holding 1 [taking]).P[k]?) (fun y => y.owner = .frame 1) False := by decide
    -- the duty is at the mark of the handle
    have hone : ∀ x, Belongs st.S (r.q 1) x → Bearer (Θo []) st x → x = r.q 4 := fun x hb hr => by
      obtain ⟨k, rfl, hpk⟩ := hp.belongs hown (show 1 < 5 by decide) hb
      have hc := hp.bearer hpk.1 hr
      have key : ∀ E ∈ endings 1, ∀ k < 5, (⟨holding 1 [taking], busy.V, [], busy.kids⟩ : Pass).content E k = some 49 → k = 4 := by decide +kernel
      rw [key E (mem_endings hp.few) k hpk.1 hc]
    have hdue : Due st (r.q 4) := hp.among.here.due hp.ending hp.contents hp.reads (by decide +kernel)
    have hcode : onPlan (LVal.on r₁) (finish.code 5 5 receiving) = finish.code st.S.A.length st.S.P.length (receiving.on r) := by
      rw [code_on (F := finish) (r := r₁) (N := st.S.A.length) (M := st.S.P.length) hp.reads (fun b => onto_new) (fun b => onto_new) (by decide) (by decide) receiving]
      rfl
    have hW := finish_weft (P := P) (m := m) (ρ := ρ) (hT := hT) (st := st) (p := r.q 1) (d := r.q 4) hone
    rw [hcode] at hW
    have hf : Frag W (·.isNone) (onPlan (LVal.on r₁) (finish.code 5 5 receiving)) := Loom.simple_frag (G := finishLoom 7) (W := W) hT.tasks.2.2 _ _ (by decide +kernel)
    rw [hcode] at hf
    refine ⟨_, _, _, [], implements_of (P := P) (ts := terms) (m := m) (ρ := ρ) (W := W) rfl rfl hW hf (fun o w st₁ hs => ?_) (fun h ho => ho) fun l pt ho hq hpa => ?_⟩
    · obtain ⟨⟨hsa, hst⟩, hA⟩ := hp.enters hent.1 hs (G := finishLoom 7) (by decide)
      refine ⟨entered_owed hA, rfl, ⟨hent.2, E, _, st₁.V, hsa, overlay_nil hsa, by rw [over_same hsa]; exact hst⟩, ?_⟩
      have hd₁ : Due st₁ (r.q 4) := by
        have : Due st₁ (r₁.q 4) := hst.among.here.due hst.ending hst.contents (show Reads r₁.v from hp.reads) (held_marks 0 (by decide) 4 rfl)
        rw [show r₁.q 4 = r.q 4 from onto_old (α := r.q) (n := 5) (a := st.S.P.length) (i := 4) (by decide)] at this
        exact this
      show Tracks st (r.q 1) (r.q 4) (some (r₁.q 4)) _
      rw [show r₁.q 4 = r.q 4 from onto_old (α := r.q) (n := 5) (a := st.S.P.length) (i := 4) (by decide)]
      exact (Tracks.start hdue).next hone (fun q e => by cases e; exact hdue) (fun q e => by cases e; exact hd₁) (.borne .start (bears_still trivial hd₁.owes))
    · obtain ⟨-, ⟨-, E', α, V, hsa, hV, hst⟩, htr⟩ := hq
      cases overlay_same hV
      rw [over_same hsa] at hst
      refine Visit.leaves (K := finishing) (n := 0) (r := r) (N := 5) (M := 5) (out := joined) hp.reads hstk rfl hst hsa ho held_ends.1 (.head _) rfl (by decide) (by decide) rfl fun o w st' hs hq => ⟨fun q _ hu => hq.closed (by decide) q hu, emptied_bears outcomes_emptied.1 (joined_content E'), fun d x hd _ _ => ?_, fun _ => ⟨r.q 1, rfl, ?_, ?_⟩⟩
      · -- the only task has ended
        have hl := hd.1
        have h₁ : d < st'.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hl]; nofun)
        have h₃ : st'.S.C.length = 2 := hq.count
        obtain ⟨u, hu⟩ := hq.kids 0 _ rfl
        have h₄ : d ≠ 0 := fun e => by subst e; exact hd.2 (SC.live_of_stk (by rw [hstk]; nofun))
        obtain rfl : d = kidOf 0 := by unfold kidOf; omega
        exact absurd hl (not_live_of_done (hu.ended.1 (hu.met rfl)))
      · exact emptied_relinquished (r := ⟨_, r.q, r.v⟩) hq outcomes_emptied.1 (joined_content E') fun x hb hr => by
          rw [hone x hb hr]; exact .after htr.course
      · exact (htr.next hone (o' := none) nofun nofun (.after htr.course)).still
  | 1, hx =>
    cases hx
    have ht : t = receiving₀.on r := ht
    subst ht
    have hent := quiet_enters
    obtain ⟨O, hO, hex⟩ := quiet_paths
    have hsim := quiet_runs.1
    let r₂ := r.deep 3 5 st
    let W := callWeave P terms m ρ []
    have hT : Tends W (finishLoom 5) ((staff (concert (Φ := []) terms).tasks ρ).under st) r₂ := call_tends ⟨⟨rfl, rfl⟩, rfl, rfl⟩ (deep_knows hp.reads ⟨rfl, rfl, rfl⟩) ⟨rfl, rfl, rfl, rfl, .inr rfl, nofun, rfl⟩ rfl
    have hown : ∀ k < (idle 1 [taking]).P.length, OptP ((idle 1 [taking]).P[k]?) (fun y => y.owner = .frame 1) False := by decide
    -- there is no duty
    have hnone : ∀ x, Belongs st.S (r.q 1) x → ¬ Bearer (Θo []) st x := fun x hb hr => by
      obtain ⟨k, rfl, hpk⟩ := hp.belongs hown (show 1 < 5 by decide) hb
      have key : ∀ k < 5, (⟨idle 1 [taking], quiet.V, [], []⟩ : Pass).content (fun _ => false) k ≠ some 49 := by decide +kernel
      exact key k hpk.1 (hp.bearer hpk.1 hr)
    have hcode : onPlan (LVal.on r₂) (finish.code 3 5 receiving₀) = finish.code st.S.A.length st.S.P.length (receiving₀.on r) := by
      rw [code_on (F := finish) (r := r₂) (N := st.S.A.length) (M := st.S.P.length) hp.reads (fun b => onto_new) (fun b => onto_new) (by decide) (by decide) receiving₀]
      rfl
    have hW := Loom.exec_sound (m := m) (b := true) (hT := hT) (ds := []) nofun _ (fun e => by cases e) (Loom.simple.lists rfl hsim) hO
    rw [hcode] at hW
    have hf := Loom.simple_frag (G := finishLoom 5) (W := W) (φ := LVal.on r₂) hT.tasks.2.2 _ _ hsim
    rw [hcode] at hf
    refine ⟨_, _, _, [], implements_of (P := P) (ts := terms) (m := m) (ρ := ρ) (W := W) rfl rfl hW hf (fun o w st₁ hs => ?_) (fun h ho => ho) fun l pt ho hq hpa => ?_⟩
    · obtain ⟨⟨hsa, hst⟩, hA⟩ := hp.enters hent.1 hs (G := finishLoom 5) (by decide)
      exact ⟨entered_owed hA, _, .head _, rfl, _, .refl, hent.2, E, _, st₁.V, hsa, overlay_nil hsa, by rw [over_same hsa]; exact hst⟩
    · obtain ⟨c, hc, -, env₀, -, -, E', α, V, hsa, hV, hst⟩ := hq
      have hl := hex _ (mem_leaving.1 hc)
      cases overlay_same hV
      rw [over_same hsa] at hst
      refine Visit.leaves (K := finishing) (n := 1) (r := r) (N := 3) (M := 5) (out := untasked) hp.reads hstk rfl hst hsa ho hl (.head _) rfl (by decide) (by decide) rfl fun o w st' hs hq => ⟨fun q _ hu => hq.closed nofun q hu, emptied_bears outcomes_emptied.2 (fun _ => rfl), fun d x hd _ _ => ?_, fun _ => ⟨r.q 1, rfl, ?_, fun x hb hr => absurd hr (hnone x hb)⟩⟩
      · have h₁ : d < st'.S.C.length := lifeOf_ne_none.1 (by rw [live_iff_life.1 hd.1]; nofun)
        have h₃ : st'.S.C.length = 1 := hq.count
        have h₄ : d ≠ 0 := fun e => by subst e; exact hd.2 (SC.live_of_stk (by rw [hstk]; nofun))
        omega
      · exact emptied_relinquished (r := ⟨_, r.q, r.v⟩) hq outcomes_emptied.2 (fun _ => rfl) fun x hb hr => absurd hr (hnone x hb)
  | n + 2, hx => cases hx

end

end Ern.Corpus.ControlFlow.Handled
