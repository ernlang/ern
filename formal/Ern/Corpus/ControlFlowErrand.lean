import Ern.Corpus.ControlFlowOverlay
import Ern.Corpus.ControlFlowServed
import Ern.ControlFlow.Sending
import Ern.ControlFlow.Completion
import Ern.ControlFlow.Positions

/-!
# Control flow corpus: public contracts of tasks on roles (test module)

The public contract of a function that a launch starts (B7.1; B6.15.2), written before any body: what the created context receives, by roles, what it leaves in the storages that it has received, and what its neighbours can rely on.

* `Errand`: the data; `Errand.sense`: the roles, from the operands and the state before the creation; `Enlisted`: the precondition;
* `Errand.task`: the contract. Its guarantee is `Aside`: each step touches the own things of the created context only, and its end leaves the declared contents. It tolerates each step of another context that touches the own things of this one only.

Nothing here names a body, a plan, a private place nor an execution. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The authority and the place that an operand designates. -/
def _root_.Ern.ControlFlow.Entering.named (t : Entering) (x : Nat) : Nat × Nat := ((t.args.find? fun v => decide (v.1 = x)).bind fun v => v.2.desig?).getD (0, 0)

/-- The parameter `i` receives a value, that the creation transfers (B7.3). -/
def _root_.Ern.ControlFlow.Sig.valued (g : Sig) (i : Nat) : Bool := (g.params[i]?).any (·.mode.byValue)

/-- The operands without those that are transferred: these are of the creator, and the created context does not name them (B7.3; B7.5). -/
def _root_.Ern.ControlFlow.Entering.bare (t : Entering) (g : Sig) : Entering := { t with args := t.args.map fun v => if g.valued v.1 then (v.1, .data []) else v }

/-- The sources of the values, in the textual order (B7.5, phase 2). -/
def _root_.Ern.ControlFlow.Entering.loads (t : Entering) (g : Sig) : List Nat := t.args.filterMap fun v => if g.valued v.1 then v.2.desig?.map (·.2) else none

section
variable {t : Entering} {g : Sig}

theorem lent_bare : (t.bare g).lent g = t.lent g := by
  unfold Entering.lent Entering.bare
  rw [List.filterMap_map]
  congr 1
  refine filterMap_same fun v _ => ?_
  show g.lends (if g.valued v.1 then _ else v) = _
  split
  · rename_i h
    unfold Sig.valued at h
    unfold Sig.lends
    cases hq : g.params[v.1]? with
    | none => rfl
    | some q => rw [hq] at h; simp only [Option.bind_some]; rw [ite_eq_left (show q.mode.byValue = true from h), ite_eq_left (show q.mode.byValue = true from h)]
  · rfl

theorem bare_on {r : Sense} : (t.on r).bare g = (t.bare g).on r := by
  unfold Entering.on Entering.bare
  simp only [List.map_map]
  congr 1
  refine List.map_congr_left fun v _ => ?_
  show (if g.valued v.1 then _ else _) = ((if g.valued v.1 then _ else v).1, LVal.on r (if g.valued v.1 then _ else v).2)
  split <;> rfl

/-- What the function reads at its entry does not depend on the operands that are transferred (B4.4.1; B7.5). -/
theorem env_bare {F : Func (Θo Φ) Empty} {a p : Nat} : F.env a p (t.bare F.sig) = F.env a p t := by
  have : F.names a p (t.bare F.sig) = F.names a p t := by
    unfold Func.names
    congr 1
    refine filterMap_same fun n _ => ?_
    have : F.value a p (t.bare F.sig) n.2 = F.value a p t n.2 := by
      unfold Func.value
      cases hq : F.sig.params[n.2]? with
      | none => rfl
      | some q =>
        simp only [Option.bind_some]
        split
        · rfl
        · rename_i hm
          have hv : F.sig.valued n.2 = false := by unfold Sig.valued; rw [hq]; simpa using hm
          unfold Entering.bare
          simp only [List.find?_map]
          have : ((fun v : Nat × LVal => decide (v.1 = n.2)) ∘ fun v => if F.sig.valued v.1 then (v.1, LVal.data []) else v) = fun v => decide (v.1 = n.2) := funext fun v => by
            show decide ((if F.sig.valued v.1 then (v.1, LVal.data []) else v).1 = n.2) = _
            split <;> rfl
          rw [this]
          cases hf : t.args.find? fun v => decide (v.1 = n.2) with
          | none => rfl
          | some v =>
            have hv' : v.1 = n.2 := by simpa using List.find?_some hf
            show (some (if F.sig.valued v.1 then _ else v)).map _ = _
            rw [ite_eq_right (by rw [hv', hv]; exact Bool.false_ne_true)]
    rw [this]
  unfold Func.env; rw [this]

end

/-- The contract of a task, by roles (B7.1; B6.15.2). -/
structure Errand where
  sig : Sig
  /-- What the created context receives: the yielded authorities, their origins, and the places that they cover, with their contents. -/
  q : Pat
  V : List (Option Nat)
  /-- The operands. -/
  t : Entering
  /-- How each authority is found: that of an operand, or its origin. -/
  who : List (Nat × Bool)
  /-- How each place is found: a part of the place of an operand. -/
  sites : List (Nat × Nat)
  /-- How each code is found: the content of a place. -/
  codes : List (Nat × Nat) := []
  /-- The code of the content that each parameter by value receives (B7.5; B3.9.1). -/
  gifts : List (Nat × Nat) := []
  /-- The places whose contents can change, and the contents that the end leaves there. -/
  eff : List Nat := []
  V' : List (Option Nat) := []
  /-- The entry needs (B7.2.2). -/
  needs : List (Nat × Mode) := []
  /-- The places whose leaves are `Atomic` (S2 C35): their values are those of the events, and the contract says nothing of them. -/
  flags : List Nat := []
  /-- The parts of the received places, each with its distance from its place (B1.4.6, projections; B6.3.5). -/
  near : List (Nat × Nat) := []

namespace Errand
variable (K : Errand)

/-- The identities that the roles stand for: they are read on the operands and on the state before the creation. -/
def sense (t : Entering) (s : Shared) : Sense :=
  let q := fun k => match K.sites[k]? with
    | some (x, j) => ((K.sig.params[x]?).bind fun p => p.shape.locate s.S.P (t.named x).2 j).getD 0
    | none => 0
  { a := fun i => match K.who[i]? with
      | some (x, false) => (t.named x).1
      | some (x, true) => (s.S.flat.org (t.named x).1).getD 0
      | none => 0
    q := q
    v := fun n => if n < 50 then n else match K.codes.lookup n with
      | some k => (s.V (q k)).getD 0
      | none => match K.gifts.find? fun g => decide (g.2 = n) with
        | some g => (s.V (t.named g.1).2).getD 0
        | none => 0 }

/-- **The precondition** (B7.1; B7.3): the operands are those of the contract, on the identities of the creator; the created context sees the pattern, with its contents, once the authorities are yielded; no mutex is registered; the places are of the frames of others; and the contents are valid, and their inherited invariants hold. -/
structure Enlisted (Φ : List Nat) (r : Sense) (c : Nat) (t : Entering) (s : Shared) : Prop where
  args : t.bare K.sig = K.t.on r
  boards : t.Boards K.sig
  /-- The yields are legal (S1 §72; S2 C4); and each transferred value moves alone, apart from what is yielded, with its declared content (B7.5). -/
  cedes : EnterCheck s.S c (t.lent K.sig)
  loads : (∀ x ∈ t.loads K.sig, Loose s.S x ∧ ∀ k < K.q.P.length, r.q k ≠ x) ∧ (t.loads K.sig).Nodup ∧ ∀ i, K.sig.valued i = true → ∃ g ∈ K.gifts, g.1 = i ∧ s.V (t.named i).2 = some (r.v g.2)
  seen : Fit K.q r.a r.q (entry s.S c (t.lent K.sig)) c
  live : (s.S.view c).top ∈ s.S.frames
  yielded : ∀ a ∈ t.lent K.sig, ∀ y, s.S.A[a]? = some y → y.holder = .frame (s.S.view c).top
  contents : Contents K.q r.q r.v K.V s
  reads : Reads r.v
  sane : Sane Φ s
  /-- The declared places are the `Atomic` ones, and each `Atomic` leaf was there before the created context. -/
  flagged : (∀ k < K.q.P.length, r.q k ∈ Φ ↔ k ∈ K.flags) ∧ ∀ l ∈ Φ, l < s.S.P.length
  known : (∀ x ∈ s.S.pins, ∀ l ∈ x.leaves, l < s.S.P.length) ∧ ∀ r < s.S.P.length, ∀ x ∈ s.S.D r, x < s.S.A.length
  far : ∀ k < K.q.P.length, ∃ (z : Place) (f : Nat), s.S.P[r.q k]? = some z ∧ z.owner = .frame f
  low : ∀ o < K.q.ext, ∀ i, K.q.Inner i → r.a o < r.a i
  clean : Clean s.S
  parts : ∀ e ∈ K.near, r.q (e.1 + e.2) = r.q e.1 + e.2

/-- What the end leaves in the storages that the context has received. -/
def Left₁ (r : Sense) (s : Shared) : Prop := ∀ k ∈ K.eff, match K.V'.getD k none with
  | some v => s.V (r.q k) = some (r.v v)
  | none => True

/-- What each step of the created context guarantees (B7.1): it touches its own things and what it has received only; it creates no context; and its end leaves the declared contents. -/
def Gives (r : Sense) (t : Entering) (s x x' : Shared) : Prop := Aside s.S.C.length (K.eff.map r.q) (t.lent K.sig) x x' ∧ x'.S.C.length = x.S.C.length ∧ (lifeOf x'.S s.S.C.length = some .done → K.Left₁ r x')

/-- What the created context tolerates (B7.1): the steps of the others that touch their own things only. -/
def _root_.Ern.Corpus.ControlFlow.Roles.Tolerates (s x x' : Shared) : Prop := ∃ a L Y, a ≠ s.S.C.length ∧ Aside a L Y x x'

/-- **The public contract of the task** (B7.1; B6.15.2). -/
def task (Φ : List Nat) : Task (Θo Φ) Empty where
  pact := {
    sig := K.sig
    Param := Sense
    pre := fun r c t s => K.Enlisted Φ r c t s
    during := fun _ _ _ _ _ => True
    halts := fun _ _ _ _ _ _ => False
    post := fun r _ _ _ _ _ s' => K.Left₁ r s' }
  param := fun _ t s => K.sense t s
  gives := fun r _ t s x x' => K.Gives r t s x x'
  takes := fun _ _ _ s x x' => Tolerates s x x'
  needs := fun r _ _ _ => K.needs.map fun n => (r.q n.1, n.2)

end Errand

/-! ## The start of the created context (B7.5; S2 C4) -/

/-- A usable place stays usable when the storage and the frames grow (S1 §40). -/
theorem grown_usable {S S' : SC} (hP : ∀ q < S.P.length, S'.P[q]? = S.P[q]?) (hd : ∀ q < S.P.length, S'.dead q = S.dead q) (hF : ∀ f ∈ S.frames, f ∈ S'.frames) {q : Nat} (hu : S.flat.Usable q) : S'.flat.Usable q := by
  induction hu with
  | frame h₁ h₂ h₃ h₄ => exact .frame ((hP _ (lt_of_getElem? h₁)).trans h₁) ((hd _ (lt_of_getElem? h₁)).trans h₂) h₃ (hF _ h₄)
  | place h₁ h₂ h₃ _ ih => exact .place ((hP _ (lt_of_getElem? h₁)).trans h₁) ((hd _ (lt_of_getElem? h₁)).trans h₂) h₃ ih

/-- A pattern is seen in the same way from another context whose current frame has the same identity, if the frames are the same. -/
theorem Fit.shown {p : Pat} {α π : Nat → Nat} {S S' : SC} {c c' : Nat} (h : Fit p α π S c) (hP : S'.P = S.P) (hA : S'.A = S.A) (hI : S'.I = S.I) (hD : S'.D = S.D) (hd : S'.dead = S.dead) (hp : S'.pins = S.pins) (hF : ∀ f, f ∈ S'.frames ↔ f ∈ S.frames) (ht : (S'.view c').top = (S.view c).top) : Fit p α π S' c' := by
  have hu : ∀ {q}, S'.flat.Usable q ↔ S.flat.Usable q := fun {q} =>
    (S3.Usable.congr (s := { S.flat with F := S'.frames }) (s' := S'.flat) hP rfl hd).trans (usable_mem_congr (t := S.flat) (F' := S'.frames) hF)
  have hpf : ∀ q, S'.flat.pframe q = S.flat.pframe q := fun q => S3.pframe_congr hP q
  have hact : ∀ {b}, S'.flat.Active b ↔ S.flat.Active b := fun {b} => by unfold S3.Active; rw [show S'.flat.A = S.flat.A from hA]
  have hanc : S'.flat.ancs = S.flat.ancs := ancs_same fun b => by unfold S3.org; rw [show S'.flat.A = S.flat.A from hA]
  exact {
    base := by rw [hanc]; exact h.base
    down := h.down
    lenA := by rw [hA]; exact h.lenA
    injA := h.injA
    lenP := by rw [hP]; exact h.lenP
    injP := h.injP
    extern := fun i hi => ⟨(h.extern i hi).1, hact.2 (h.extern i hi).2⟩
    row := by rw [hA, ht]; exact h.row
    spot := by
      rw [hP, ht, hd]
      intro q r hr
      obtain ⟨z, h₁, h₂, h₃, h₄, h₅⟩ := h.spot q r hr
      exact ⟨z, h₁, h₂, h₃, h₄, fun hn => by rw [hu, hpf]; exact h₅ hn⟩
    owners := h.owners
    holders := h.holders
    kids := by rw [hP]; exact h.kids
    order := h.order
    init := by rw [hI]; exact h.init
    deps := by rw [hD]; exact h.deps
    pins := fun q hq => by
      have : S'.flat.pin (π q) = S.flat.pin (π q) := by unfold S3.pin; show S'.pins.any _ = S.pins.any _; rw [hp]
      rw [this]; exact h.pins q hq
    shut := by rw [hA, ht]; exact h.shut
    apart := by rw [hP, hD, ht]; exact h.apart }

section
variable {K : Errand} {r : Sense} {cr : Nat} {t : Entering} {s st : Shared} {o : Obs} {w : Edge × Option LVal} {F : Func (Θo Φ) Empty} {κ : Nat → Nat}

/-- The interpretation of the roles in the frame that the creation opens. -/
def Errand.shift (K : Errand) (r : Sense) (s : Shared) : Sense := ⟨onto r.a K.q.A.length s.S.A.length, onto r.q K.q.P.length s.S.P.length, r.v⟩

/-- **The state after a creation without transfer contains the pattern of the contract with the private frame** (B7.5; S2 C4), seen from the created context. -/
theorem Errand.begins (h : K.Enlisted [] r cr t s) (hk : KInvCA s.S) {sh : UnitShape} (hs : Succ cr (.launch (t.lent K.sig) sh [] : Demand Θf) s o w st) (hn : K.q.neat) (hu : Upward sh) (hsolo : K.q.solo = false ∧ K.q.nest = false) (hlod : (K.q.extend (.frame 1) sh).settled 0)
    (hhome : ∀ k < (K.q.extend (.frame 1) sh).P.length, (K.q.extend (.frame 1) sh).s.pframe k ≠ some 1 → k < K.q.P.length) :
    Among (K.q.extend (.frame 1) sh) (K.shift r s).a (K.shift r s).q κ st s.S.C.length ∧ st.V = s.V ∧ st.S.stk s.S.C.length = [s.S.nF] ∧ st.S.A.length = s.S.A.length + (tops sh).length ∧ st.S.P.length = s.S.P.length + sh.length := by
  obtain ⟨B, hB⟩ := running_stack hk h.live
  have hc : s.S.stk cr ≠ [] := by rw [hB]; nofun
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st.S = spawnEff s.S cr (t.lent K.sig) (sh.at s.S.P.length) := hS
  have hpre : SpawnPre s.S cr (t.lent K.sig) (sh.at s.S.P.length) := hpre
  have hck : EnterCheck s.S cr (t.lent K.sig) := (spawn_checks hk (upward_ok hu _)).1 hpre
  have hk₀ := entry_kernel hk hck
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := enter_grafts s.S cr (t.lent K.sig) sh
  have hAl : (entry s.S cr (t.lent K.sig)).A.length = s.S.A.length := by show (mapI _ 0 s.S.A ++ []).length = _; simp [length_mapI]
  have low : ∀ {ls r x}, x ∈ (enterEffC s.S cr (t.lent K.sig) ls).D r → x < s.S.A.length := fun {ls r x} hx => by
    have hx : x ∈ (if s.S.P.length ≤ r then [] else s.S.D r) := hx
    split at hx
    · cases hx
    · exact h.known.2 r (by omega) x hx
  have htop : ∀ ls, ((enterEffC s.S cr (t.lent K.sig) ls).view cr).top = s.S.nF := fun ls => entered_top hc
  have hfit := h.seen.extend (S' := enterEffC s.S cr (t.lent K.sig) (sh.at s.S.P.length)) hk₀ hn (hd := .frame 1) (hd' := .frame s.S.nF) hu (by show (if 1 = 1 then _ else _); rw [ite_eq_left rfl]; exact congrArg Holder.frame (htop []).symm) (fun n e => by cases e; rfl) nofun
    h₁ h₃ h₄ h₅ h₆ rfl ((htop _).trans (htop []).symm) rfl (by rw [h₂]; exact h.known.1) (fun r _ x hx => by rw [hAl]; exact low hx)
  rw [h₂, hAl] at hfit
  have hstk : st.S.stk s.S.C.length = [s.S.nF] := by rw [hS, PreservationAux.spawn_stk]; simp
  have ht' : (st.S.view s.S.C.length).top = s.S.nF := SC.view_top hstk
  have hpush := PreservationAux.spawn_push (ps := t.lent K.sig) (ls := sh.at s.S.P.length) hk.1.1.1 hc
  have hpush' := PreservationAux.enter_push (ps := t.lent K.sig) (ls := sh.at s.S.P.length) hk.1.1.1 hc
  have hlen := (succ_extends hs).len
  have hk' : KInvCA st.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have hfit' : Fit (K.q.extend (.frame 1) sh) (K.shift r s).a (K.shift r s).q st.S s.S.C.length := by
    rw [hS]
    exact hfit.shown rfl rfl rfl rfl rfl rfl (fun f => (hpush.mem f).trans (hpush'.mem f).symm) (by rw [← hS, ht', htop])
  have lP : (K.q.extend (.frame 1) sh).P.length = K.q.P.length + sh.length := grafts_len
  have lA : (K.q.extend (.frame 1) sh).A.length = K.q.A.length + (tops sh).length := by simp [Pat.extend]
  have hAs : st.S.A.length = s.S.A.length + (tops sh).length := by rw [hS]; show (enterEffC s.S cr (t.lent K.sig) (sh.at s.S.P.length)).A.length = _; rw [h₃]; simp [hAl]
  have hPs : st.S.P.length = s.S.P.length + sh.length := by rw [hS]; show (enterEffC s.S cr (t.lent K.sig) (sh.at s.S.P.length)).P.length = _; rw [h₁, grafts_len, h₂]
  refine ⟨⟨⟨hfit', hk', hs.2.2.2.2.1.trans h.sane.lib, by rw [ht']; exact SC.mem_frames.2 ⟨_, by rw [hstk]; exact .head _⟩, fun e => ?_, storedInv_preserved hk h.sane.held h.sane.stored hs, ⟨fun x hx l hl => ?_, fun e => ?_⟩, fun r _ x hx => ?_⟩, fun i y n hi hy ya hh => ?_, fun k hk₀ hne => ?_, fun o' ho i hi => ?_, fun r hr hu' => ?_, fun e => by rw [show (K.q.extend (.frame 1) sh).nest = K.q.nest from rfl, hsolo.2] at e; cases e⟩, hs.2.2.2.1, hstk, hAs, hPs⟩
  · rw [show (K.q.extend (.frame 1) sh).solo = K.q.solo from rfl, hsolo.1] at e; cases e
  · exact Nat.lt_of_lt_of_le (h.known.1 x (by rw [hS] at hx; exact hx) l hl) hlen
  · rw [show (K.q.extend (.frame 1) sh).solo = K.q.solo from rfl, hsolo.1] at e; cases e
  · rw [hS] at hx; exact Nat.lt_of_lt_of_le (low hx) (auths_grow hs)
  · have := hlod.2.1 i (lt_of_getElem? hy) hi y hy ya
    rw [hh] at this; exact absurd this (Nat.not_lt_zero _)
  · have hkl := hhome k hk₀ hne
    obtain ⟨z, f, hz, hzo⟩ := h.far k hkl
    refine ⟨z, f, ?_, hzo⟩
    show st.S.P[onto r.q K.q.P.length s.S.P.length k]? = some z
    rw [onto_old hkl]; exact succ_framed hs hz hzo
  · show onto r.a K.q.A.length s.S.A.length o' < onto r.a K.q.A.length s.S.A.length i
    have hol := (h.seen.extern o' ho).1
    rw [onto_old hol]
    rcases old_or_new K.q.A.length i with hil | ⟨j, rfl⟩
    · rw [onto_old hil]; exact h.low o' ho i ⟨hi.1, hil⟩
    · rw [onto_new]; have := h.seen.lenA o' hol; rw [hAl] at this; omega
  · -- a place that is not usable has no anchor
    have hD : st.S.D r = if s.S.P.length ≤ r then [] else s.S.D r := by rw [hS]; rfl
    rw [hD]
    split
    · rfl
    · rename_i hlt
      have hlt : r < s.S.P.length := by omega
      refine h.clean r hlt fun hus => hu' ?_
      refine grown_usable (fun q hq => ?_) (fun q hq => ?_) (fun f hf => ?_) hus
      · rw [hS]; show (enterEffC s.S cr (t.lent K.sig) (sh.at s.S.P.length)).P[q]? = _; rw [h₁, h₂]; exact grafts_old hq
      · rw [hS]; exact (h₆ q).trans ((ite_eq_right (by rw [h₂]; omega)).trans (ite_eq_right (show ¬ s.S.P.length ≤ q by omega)))
      · rw [hS]; exact (hpush.mem f).2 (.inr hf)

/-- The same contract, without the declaration of its `Atomic` places. -/
def Errand.flat (K : Errand) : Errand := { K with flags := [] }

/-- **The precondition in the ordinary reading** (B7.3): on an overlay of the state, it holds for the same contract. -/
theorem Errand.Enlisted.over {Φ : List Nat} {V : Content} (h : K.Enlisted Φ r cr t s) (hV : Overlay Φ s V) : K.flat.Enlisted [] r cr t (s.over V) := by
  have same : ∀ {l v : Nat}, s.V l = some v → V l = some v := fun {l v} e => (hV.same l fun hl => by rw [atomic_silent h.sane.stored hl] at e; cases e).trans e
  refine ⟨h.args, h.boards, h.cedes, ⟨h.loads.1, h.loads.2.1, fun i hi => let ⟨g, g₁, g₂, g₃⟩ := h.loads.2.2 i hi; ⟨g, g₁, g₂, same g₃⟩⟩, h.seen, h.live, h.yielded, fun k hk hl => ?_, h.reads, ⟨hV.stored, h.sane.held, rfl, hV.valid⟩, ⟨fun _ _ => ⟨nofun, nofun⟩, nofun⟩, h.known, h.far, h.low, h.clean, h.parts⟩
  have := h.contents k hk hl
  show match K.V.getD k none with | some v => V (r.q k) = some (r.v v) | none => V (r.q k) ≠ some 49
  cases hv : K.V.getD k none with
  | some v => rw [hv] at this; exact same this
  | none =>
    rw [hv] at this
    show V (r.q k) ≠ some 49
    by_cases hF : r.q k ∈ Φ
    · exact hV.mild _ hF
    · rw [hV.same _ hF]; exact this

/-- And conversely, if the contract says nothing of the contents of its `Atomic` places, and transfers none. -/
theorem Errand.Enlisted.raw {Φ : List Nat} {V : Content} (h : K.flat.Enlisted [] r cr t (s.over V)) (hV : Overlay Φ s V) (hs : Sane Φ s) (hf : (∀ k < K.q.P.length, r.q k ∈ Φ ↔ k ∈ K.flags) ∧ ∀ l ∈ Φ, l < s.S.P.length)
    (h₀ : ∀ k ∈ K.flags, K.V.getD k none = none) (h₁ : ∀ i, K.sig.valued i = true → (t.named i).2 ∉ Φ) : K.Enlisted Φ r cr t s := by
  refine ⟨h.args, h.boards, h.cedes, ⟨h.loads.1, h.loads.2.1, fun i hi => let ⟨g, g₁, g₂, g₃⟩ := h.loads.2.2 i hi; ⟨g, g₁, g₂, (hV.same _ (h₁ i hi)).symm.trans g₃⟩⟩, h.seen, h.live, h.yielded, fun k hk hl => ?_, h.reads, hs, hf, h.known, h.far, h.low, h.clean, h.parts⟩
  have := h.contents k hk hl
  by_cases hF : r.q k ∈ Φ
  · rw [h₀ k ((hf.1 k hk).1 hF), atomic_silent hs.stored hF]; nofun
  · cases hv : K.V.getD k none with
    | some v => rw [show K.flat.V.getD k none = _ from hv] at this; exact (hV.same _ hF).symm.trans this
    | none => rw [show K.flat.V.getD k none = _ from hv] at this; rw [← hV.same _ hF]; exact this

/-- A legal creation can succeed (S2 C4, C5): it neither waits nor fails. -/
theorem launch_succ {c : Nat} {ps : List Nat} {sh : UnitShape} {vs : List (Nat × Nat × Nat)} (h : Legal c (.launch ps sh vs : Demand Θf) s) : ∃ w st, Succ c (.launch ps sh vs : Demand Θf) s .none w st :=
  ⟨_, ⟨_, _, _⟩, show Relays (Demand.relayed s.S (.launch ps sh vs : Demand Θf)) .none from List.eq_nil_iff_forall_not_mem.2 fun l hl => relayed_unfollowed hl (ordinaryF l), h.2, ((launchStep_guarded (boards s.S vs) _).2 (.ok h.1)), rfl, rfl, rfl⟩

/-- The places of the new frame that receive a value, as roles of the created context (B7.5; S1 §72). -/
def Errand.docks (K : Errand) (F : Func (Θo Φ) Empty) : List Nat := ((List.range K.sig.params.length).filter K.sig.valued).map fun i => K.q.P.length + F.place (F.home i)

/-- The pattern at the start of the created context: what it has received, and its frame, where the values are. -/
def Errand.launched (K : Errand) (F : Func (Θo Φ) Empty) : Pat := (K.q.extend (.frame 1) F.frame).paint [] (K.docks F)

theorem inj_of_nodup {A B : Type} {f : A → B} : ∀ {l : List A}, (l.map f).Nodup → ∀ {a b : A}, a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, _, _, h, _, _ => by cases h
  | x :: l, hn, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · exact absurd (e ▸ List.mem_map_of_mem hb') hn.1
    · exact absurd (e ▸ List.mem_map_of_mem ha') hn.1
    · exact inj_of_nodup hn.2 ha' hb' e

/-- **The state after a creation contains the pattern of the contract with the private frame, where the values have arrived** (B7.5; S2 C4, C5), seen from the created context. -/
theorem Errand.arrives (h : K.Enlisted [] r cr t s) (hk : KInvCA s.S) (hF : F.Formed) (hsig : F.sig = K.sig) (hs : Succ cr (.launch (t.lent F.sig) F.frame (F.moves t) : Demand Θf) s o w st) (hn : K.q.neat) (hu : Upward F.frame) (hsolo : K.q.solo = false ∧ K.q.nest = false) (hlod : (K.q.extend (.frame 1) F.frame).settled 0)
    (hhome : ∀ k < (K.q.extend (.frame 1) F.frame).P.length, (K.q.extend (.frame 1) F.frame).s.pframe k ≠ some 1 → k < K.q.P.length)
    (hleaf : ∀ k ∈ K.docks F, k < K.q.P.length + F.frame.length ∧ isLeaf (K.q.extend (.frame 1) F.frame).P k) :
    Among (K.launched F) (K.shift r s).a (K.shift r s).q κ st s.S.C.length ∧ (∀ l < s.S.P.length, l ∉ t.loads K.sig → st.V l = s.V l) ∧ (∀ i, K.sig.valued i = true → st.V (s.S.P.length + F.place (F.home i)) = s.V (t.named i).2) ∧
      st.S.stk s.S.C.length = [s.S.nF] ∧ st.S.A.length = s.S.A.length + (tops F.frame).length ∧ st.S.P.length = s.S.P.length + F.frame.length := by
  obtain ⟨B, hB⟩ := running_stack hk h.live
  have hc : s.S.stk cr ≠ [] := by rw [hB]; nofun
  -- the creation without the values
  have hpre₀ : SpawnPre s.S cr (t.lent K.sig) (F.frame.at s.S.P.length) := (spawn_checks hk (upward_ok hu _)).2 h.cedes
  obtain ⟨w₀, st₀, hs₀⟩ := launch_succ (c := cr) (ps := t.lent K.sig) (sh := F.frame) (vs := []) ⟨hpre₀, encap_of_no_entry h.sane.lib hpre₀, ⟨nofun, nofun⟩⟩
  obtain ⟨hA, hV, hstk, hAl, hPl⟩ := Errand.begins (κ := κ) h hk hs₀ hn hu hsolo hlod hhome
  have hb : t.Boards F.sig := by rw [hsig]; exact h.boards
  obtain ⟨p₁, p₂, -, p₄⟩ := launch_positions hF hb
  rw [hsig] at hs
  have hbound : ∀ p ∈ t.lent K.sig, p < s.S.A.length := fun p hp => by
    have := hpre₀.params p hp
    exact Nat.lt_of_not_le fun hle => by rw [show (s.S.view cr).A[p]? = none from List.getElem?_eq_none hle] at this; exact this
  -- the parameters by value, their sources and their places
  have hval : ∀ {i : Nat}, K.sig.valued i = true → ∃ q, F.sig.params[i]? = some q ∧ q.mode.byValue = true := fun {i} hi => by
    unfold Sig.valued at hi
    rw [hsig]
    cases hq : K.sig.params[i]? with
    | none => rw [hq] at hi; cases hi
    | some q => rw [hq] at hi; exact ⟨q, rfl, hi⟩
  have hidx : ∀ {i : Nat} {q : Param}, F.sig.params[i]? = some q → q.mode.byValue = true → K.sig.valued i = true ∧ i < K.sig.params.length := fun {i q} hq hm => by
    rw [hsig] at hq
    exact ⟨by unfold Sig.valued; rw [hq]; exact hm, lt_of_getElem? hq⟩
  have hsrcs : (F.moves t).map (·.2.1) = t.loads K.sig := by
    unfold Func.moves Entering.loads
    rw [List.map_filterMap]
    refine filterMap_same fun v _ => ?_
    unfold Sig.valued
    rw [hsig]
    cases K.sig.params[v.1]? with
    | none => rfl
    | some q => simp only [Option.bind_some, Option.any_some]; split <;> cases v.2.desig? <;> rfl
  obtain ⟨g₁, g₂, g₃⟩ := h.loads
  have hdock : ∀ v ∈ F.moves t, K.q.P.length + v.2.2 ∈ K.docks F := fun v hv => by
    obtain ⟨x, -, q, a, hq, hm, -, -, e⟩ := p₁ v hv
    obtain ⟨i₁, i₂⟩ := hidx hq hm
    exact List.mem_map.2 ⟨x.1, List.mem_filter.2 ⟨List.mem_range.2 i₂, i₁⟩, by rw [e]⟩
  have onew : ∀ j, (K.shift r s).q (K.q.P.length + j) = s.S.P.length + j := fun j => onto_new
  have hlenP : (K.q.extend (.frame 1) F.frame).P.length = K.q.P.length + F.frame.length := grafts_len
  obtain ⟨hm, -⟩ := loads_facts hk hc hs hs₀ hbound (fun v hv => (g₁ _ (by rw [← hsrcs]; exact List.mem_map_of_mem hv)).1) (fun v hv => by
    obtain ⟨k₁, k₂⟩ := hleaf _ (hdock v hv)
    rw [← onew]
    exact ⟨(hA.here.fit.leaf (by rw [hlenP]; exact k₁)).2 k₂, hA.here.fit.lenP _ (by rw [hlenP]; exact k₁)⟩) ⟨by rw [hsrcs]; exact g₂, p₄⟩
  have hbs : ∀ {v}, v ∈ boards s.S (F.moves t) → ∃ u ∈ F.moves t, v = (u.2.1, s.S.P.length + u.2.2) := fun hv => let ⟨u, hu, e⟩ := List.mem_map.1 hv; ⟨u, hu, e.symm⟩
  have hk' : KInvCA st.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  -- the places that the pattern had are no sources
  have hsrclt : ∀ x ∈ t.loads K.sig, x < s.S.P.length := fun x hx => (g₁ x hx).1.leaf.2
  have hsrcm : ∀ x, x ∈ (boards s.S (F.moves t)).map (·.1) ↔ x ∈ t.loads K.sig := fun x => by rw [← hsrcs]; unfold boards; rw [List.map_map]; exact Iff.rfl
  have hdstm : ∀ x, x ∈ (boards s.S (F.moves t)).map (·.2) ↔ ∃ u ∈ F.moves t, s.S.P.length + u.2.2 = x := fun x => by unfold boards; rw [List.map_map]; exact List.mem_map
  obtain ⟨A', hr, hS⟩ := hm.kernel
  refine ⟨hA.painted hm hk' (storedInv_preserved hk h.sane.held h.sane.stored hs) (show K.q.solo = false from hsolo.1) (src := []) (dst := K.docks F) (fun k hk₀ hm' => ?_) (fun k hk₀ hm' => ?_) nofun (fun k hk₀ => ?_), fun l hl hn' => ?_, fun i hi => ?_, by rw [hS]; exact hstk, by rw [hS]; exact hr.1.trans hAl, by rw [hS]; exact hPl⟩
  · -- no source is a role
    exfalso
    have hx := (hsrcm _).1 hm'
    rcases old_or_new K.q.P.length k with hl | ⟨j, rfl⟩
    · exact (g₁ _ hx).2 k hl (onto_old hl).symm
    · rw [onew] at hx; have := hsrclt _ hx; omega
  · obtain ⟨u, hu', e⟩ := (hdstm _).1 hm'
    rcases old_or_new K.q.P.length k with hl | ⟨j, rfl⟩
    · have := h.seen.lenP k hl
      have e' : (K.shift r s).q k = r.q k := onto_old hl
      rw [e'] at e
      have hEP : (entry s.S cr (t.lent K.sig)).P.length = s.S.P.length := by rw [(enter_grafts s.S cr (t.lent K.sig) []).2.1]
      omega
    · rw [onew] at e
      obtain rfl : u.2.2 = j := by omega
      exact hdock u hu'
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hk₀
    rw [onew]
    obtain ⟨hi₁, hi₂⟩ := List.mem_filter.1 hi
    obtain ⟨q, hq, hm⟩ := hval hi₂
    obtain ⟨x, hx, e⟩ : ∃ x ∈ t.args, x.1 = i := by
      have := hb.1.mem_iff.2 (List.mem_range.2 (lt_of_getElem? hq))
      obtain ⟨x, hx, e⟩ := List.mem_map.1 this; exact ⟨x, hx, e⟩
    subst e
    obtain ⟨d, -, hd⟩ := p₂ x hx q hq hm
    exact (hdstm _).2 ⟨_, hd, rfl⟩
  · rw [hm.cells, ← hV]
    unfold loadV
    have h₁ : ((boards s.S (F.moves t)).find? fun v => decide (v.2 = l)) = none := List.find?_eq_none.2 fun v hv e => by
      obtain ⟨u, -, rfl⟩ := hbs hv
      have := of_decide_eq_true e
      have : s.S.P.length + u.2.2 = l := this
      omega
    rw [h₁]
    exact ite_eq_right fun h' => hn' ((hsrcm l).1 h')
  · -- the content of the operand is at its place
    obtain ⟨q, hq, hmv⟩ := hval hi
    obtain ⟨x, hfx, hx, e⟩ : ∃ x, (t.args.find? fun v => decide (v.1 = i)) = some x ∧ x ∈ t.args ∧ x.1 = i := by
      obtain ⟨x, hx, e⟩ := List.mem_map.1 (hb.1.mem_iff.2 (List.mem_range.2 (lt_of_getElem? hq)))
      cases hf : t.args.find? fun v => decide (v.1 = i) with
      | none => exact absurd (List.find?_eq_none.1 hf x hx) (by simpa using e)
      | some y => exact ⟨y, rfl, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    subst e
    obtain ⟨d, hd₁, hd⟩ := p₂ x hx q hq hmv
    have hnm : t.named x.1 = d := by unfold Entering.named; rw [hfx, Option.bind_some, hd₁]; rfl
    rw [hm.cells, ← hV, hnm]
    unfold loadV
    have hin : (d.2, s.S.P.length + F.place (F.home x.1)) ∈ boards s.S (F.moves t) := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, s.S.P.length + v.2.2)) hd
    cases hf : (boards s.S (F.moves t)).find? fun v => decide (v.2 = s.S.P.length + F.place (F.home x.1)) with
    | none => exact absurd (List.find?_eq_none.1 hf _ hin) (by simp)
    | some v =>
      obtain ⟨u, hu', rfl⟩ := hbs (List.mem_of_find?_eq_some hf)
      have e : s.S.P.length + u.2.2 = s.S.P.length + F.place (F.home x.1) := by simpa using List.find?_some hf
      have : u = (d.1, d.2, F.place (F.home x.1)) := inj_of_nodup p₄ hu' hd (Nat.add_left_cancel e)
      rw [this]

end

/-! ## The end of the created context (B7.11; S2 C7) -/

/-- The pattern of a created context that can end: it has yielded nothing, its own places have no anchor, and those of the other contexts have external ones only. -/
def Pat.ending (p : Pat) : Prop := (p.settled 0 ∧ p.nest = false) ∧ (∀ k < p.P.length, p.s.pframe k = some 1 → p.s.D k = []) ∧ (∀ k < p.P.length, p.s.pframe k ≠ some 1 → ∀ j ∈ p.s.D k, j < p.ext) ∧ ∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b

instance decErrandEnding (p : Pat) : Decidable p.ending := by unfold Pat.ending; infer_instance

section
variable {p : Pat} {α π κ ν : Nat → Nat} {s s' : Shared} {c f : Nat} {o : Obs} {w : Edge × Option LVal} {V : List (Option Nat)} {L Y : List Nat}

/-- In a pattern without yielded role, no role is one. -/
theorem Pat.settled.unlent {p : Pat} (h : p.settled 0) (i : Nat) : p.Inner i → ¬ p.Lent i := fun hi ⟨_, hl⟩ => by
  cases hy : p.A[i]? with
  | none => rw [hy] at hl; exact hl
  | some y =>
    rw [hy] at hl
    obtain ⟨ya, n, hn, hne⟩ := hl
    have := h.2.1 i hi.2 hi.1 y hy ya
    cases hh : y.holder with
    | place => rw [hh] at hn; cases hn
    | frame m =>
      rw [hh] at hn this
      have hne : m ≠ 1 := fun e => hne (by rw [e] at hn; cases hn; rfl)
      match m, hne, this with
      | 0, _, h => exact h
      | 1, h, _ => exact h rfl
      | n + 2, _, h => exact absurd h (Nat.not_lt_zero _)

/-- The frame `f`, or a place of it. -/
def Under (S : SC) (f : Nat) : Holder → Prop
  | .frame n => n = f
  | .place q => S.flat.pframe q = some f

/-- The current frame of a context that ends is one of its own. -/
theorem Under.ours {S : SC} {f : Nat} (hf : f ∈ S.stk c) {h : Holder} (hu : Under S f h) : Ours S c h := by
  cases h with
  | frame n => cases (show n = f from hu); exact hf
  | place q => exact ⟨f, hf, hu⟩

section
variable {S' : SC} {g : Nat}

/-- After the end of the current frame `f`, an active authority survives exactly if the frame does not hold it, itself or by a place (S1 §73.4). -/
theorem survives_end (hk : KInvCA s.S) (hP : ReparentAux.Pop s.S S' c f g) {b : Nat} {z : Authority} (hz : s.S.A[b]? = some z) (za : z.active = true) :
    Survives (s.S.view c) (s.S.view c).F.tail b ↔ ¬ Under s.S f z.holder := by
  have hlive : s.S.Live c := hP.cLive
  have htail : ∀ {h}, h ∈ (s.S.view c).F.tail ↔ h ∈ s.S.frames ∧ h ≠ f := fun {h} => (ReparentAux.Pop.view_tail hk.1.1.1.nodup hP).trans (ReparentAux.Pop.mem_frames hk.1.1.1.nodup hP)
  have hl := hk.1.1.2.holders b z hz za
  unfold Survives
  rw [show (s.S.view c).A[b]? = some z from hz]
  show z.active = true ∧ HolderLive _ z.holder ↔ _
  unfold Under
  cases hh : z.holder with
  | frame n =>
    rw [hh] at hl
    exact ⟨fun h => (htail.1 h.2).2, fun h => ⟨za, htail.2 ⟨hl, h⟩⟩⟩
  | place r =>
    rw [hh] at hl
    have hu : (s.S.view c).Usable r := (usable_mem_congr (t := s.S.flat) (F' := (s.S.view c).F) fun _ => SC.mem_view_F hlive).2 hl
    obtain ⟨h', k₁, k₂⟩ := hu.frameOf
    have k₁' : FrameOf s.S.flat r h' := (FrameOf.congr (s := s.S.flat) (s' := s.S.view c) rfl).1 k₁
    constructor
    · rintro h e
      obtain ⟨h'', m₁, m₂⟩ := S3.Usable.frameOf (s := { s.S.view c with F := (s.S.view c).F.tail }) h.2
      have m₁ : FrameOf s.S.flat r h'' := (FrameOf.congr (s := s.S.flat) (s' := { s.S.view c with F := (s.S.view c).F.tail }) rfl).1 m₁
      exact (htail.1 m₂).2 (m₁.det (pframe_iff.1 e))
    · exact fun h => ⟨za, usable_in hu k₁ (htail.2 ⟨(SC.mem_view_F hlive).1 k₂, fun e => h (by rw [← e]; exact pframe_iff.2 k₁')⟩)⟩

/-- **The current frame of the context can end** (B7.9; B7.11; S1 §73; S2 C6, C7), beside the other contexts: what survives keeps its anchors and its origins, and no content of the frame owes its end. -/
theorem Among.vacates (h : Among p α π κ s c) (hp : p.ending) (hP : ReparentAux.Pop s.S S' c f g) (htop : (s.S.view c).top = f) (hd : ∀ k < p.P.length, p.s.pframe k = some 1 → isLeaf p.P k → s.V (π k) ≠ some 49) :
    Vacates Θf s.S c f ∧ (∀ b, s.S.flat.Active b → Outside p α b → Survives (s.S.view c) (s.S.view c).F.tail b) ∧ (∀ q, s.S.flat.Usable q → s.S.flat.pframe q ≠ some f → ∀ x ∈ s.S.D q, Outside p α x ∧ s.S.flat.Active x) ∧
      (∀ i, p.Inner i → ∀ z, s.S.A[α i]? = some z → z.active = true → Under s.S f z.holder) ∧ ∀ q, s.S.flat.pframe q = some f → ∀ l ∈ region s.S q, s.V l ≠ some 49 := by
  obtain ⟨⟨hset, hnest⟩, hown, hfar, hin⟩ := hp
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 s.S.flat := hk.1.1.2
  have out : ∀ b, s.S.flat.Active b → Outside p α b → Survives (s.S.view c) (s.S.view c).F.tail b := fun b ⟨z, hz, za⟩ ho => by
    obtain ⟨-, h₂, h₃⟩ := hf.shut b z hz za ho
    refine (survives_end hk hP hz za).2 fun hh => ?_
    cases hzh : z.holder with
    | frame n => rw [hzh] at hh; exact h₂ (by rw [hzh, htop, show n = f from hh])
    | place r =>
      rw [hzh] at hh
      obtain ⟨k, hk', rfl, -⟩ := hf.framed (by rw [htop]; exact pframe_iff.1 hh)
      exact h₃ k hk' hzh
  have anc : ∀ q, s.S.flat.Usable q → s.S.flat.pframe q ≠ some f → ∀ x ∈ s.S.D q, Outside p α x ∧ s.S.flat.Active x := fun q hu hq x hx => by
    refine ⟨?_, hk.1.2.1.1.2.2.1 q hu x hx⟩
    by_cases hin' : ∃ k < p.P.length, q = π k
    · obtain ⟨k, hk₀, rfl⟩ := hin'
      obtain ⟨j, hj, rfl⟩ := ((hf.deps k hk₀).1 x).1 hx
      exact hf.outside_ext (hfar k hk₀ (fun e => hq (by rw [← htop]; exact hf.frame (pframe_iff.1 e))) j hj)
    · exact fun i hi e => hset.unlent i hi ((hf.apart q _ (List.getElem?_eq_getElem hu.lt) fun k hk e => hin' ⟨k, hk, e⟩).2.2 x hx i hi e)
  have role : ∀ i, p.Inner i → ∀ z, s.S.A[α i]? = some z → z.active = true → Under s.S f z.holder := fun i hi z hz za => by
    obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
    obtain ⟨z', hz', hza, hr⟩ := hf.row i y hi.1 hy
    cases hz.symm.trans hz'
    have ya := hza.symm.trans za
    obtain ⟨-, -, -, h₄, -⟩ := hr ya
    have hl := hset.2.1 i hi.2 hi.1 y hy ya
    cases hh : y.holder with
    | place k =>
      rw [hh] at hl h₄
      rw [show z.holder = .place (π k) from h₄]
      show s.S.flat.pframe (π k) = some f
      rw [← htop]; exact hf.frame (pframe_iff.1 (hl.resolve_right fun e => by rw [hnest] at e; cases e))
    | frame n =>
      rw [hh] at hl h₄
      match n, hl, h₄ with
      | 0, hl, _ => exact hl.elim
      | 1, _, h₄ => rw [show z.holder = .frame (s.S.view c).top from h₄]; exact htop
      | n + 2, hl, _ => exact absurd hl (Nat.not_lt_zero _)
  refine ⟨⟨fun q hu hq x hx => ⟨x, .head _, out x (anc q hu hq x hx).2 (anc q hu hq x hx).1⟩, fun j z hz zo hs => ?_, fun q hu hq l hl => ?_⟩, out, anc, role, fun q hq l hl => ?_⟩
  · -- the origin of what survives is outside
    have za : z.active = true := by unfold Survives at hs; rw [show (s.S.view c).A[j]? = some z from hz] at hs; exact hs.1
    have hno := (survives_end hk hP hz za).1 hs
    obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 zo
    have hm : t ∈ s.S.flat.ancs j := by
      have : s.S.flat.org j = some t := by unfold S3.org; rw [show s.S.flat.A[j]? = some z from hz]; exact ht
      rw [show s.S.flat.ancs j = t :: s.S.flat.ancs t from chain_cons this (hw.origins j z t hz ht)]; exact .head _
    have hat : s.S.flat.Active t := (hk.1.2.1.1.2.1 j z t hz ht).elim fun v hv => ⟨v, hv.1, hv.2.2.2 za⟩
    have hout : Outside p α j := fun i hi e => by subst e; exact hno (role i hi z hz za)
    exact ⟨t, hm, out t hat fun i hi e => hset.unlent i hi ((hf.shut j z hz za hout).1 t ht i hi e)⟩
  · obtain ⟨k, hk', rfl, -⟩ := hf.framed (by rw [htop]; exact pframe_iff.1 hq)
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hk').1 hl
    exact ⟨hf.pins t (region_lt ht), unpinnedF _⟩
  · have hfq := pframe_iff.1 hq
    obtain ⟨k, hk', rfl, hpk⟩ := hf.framed (by rw [htop]; exact hfq)
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hk').1 hl
    refine hd t (region_lt ht) ((hf.framed_role (region_lt ht)).1 ?_) (mem_footprint.1 ht).2.1
    obtain ⟨a', b', h₂, h₃, h₄⟩ := hw.ownerOf (mem_footprint.1 hl).2.2
    rw [htop]
    cases hfq with
    | frame hz ho => cases (show s.S.P[π k]? = some b' from h₃).symm.trans hz; exact .frame h₂ (h₄.trans ho)
    | place hz ho hfo => cases (show s.S.P[π k]? = some b' from h₃).symm.trans hz; exact .place h₂ (h₄.trans ho) hfo

/-- What dies with the frame is a place of it. -/
theorem died (hk : KInvCA s.S) (hP : ReparentAux.Pop s.S S' c f g) (hPd : S'.P = s.S.P ∧ S'.dead = s.S.dead) {q : Nat} : S'.flat.Usable q ↔ s.S.flat.Usable q ∧ s.S.flat.pframe q ≠ some f := by
  have hfr : ∀ h, h ∈ S'.frames ↔ h ∈ s.S.frames ∧ h ≠ f := fun h => ReparentAux.Pop.mem_frames hk.1.1.1.nodup hP
  constructor
  · intro hu
    obtain ⟨n, k₁, k₂⟩ := hu.frameOf
    have hu₀ : s.S.flat.Usable q := S3.Usable.mono (s := s.S.flat) (s' := S'.flat) hPd.1 (fun n hn => ((hfr n).1 hn).1) (fun q h => (congrFun hPd.2 q).symm.trans h) hu
    have k₁ : FrameOf s.S.flat q n := (FrameOf.congr (s := s.S.flat) (s' := S'.flat) hPd.1).1 k₁
    exact ⟨hu₀, fun e => ((hfr n).1 k₂).2 (Option.some.inj ((pframe_iff.2 k₁).symm.trans e))⟩
  · rintro ⟨hu, hne⟩
    obtain ⟨n, k₁, k₂⟩ := hu.frameOf
    exact S3.Usable.mono (s := S'.flat) (s' := { s.S.flat with F := S'.frames }) hPd.1.symm (fun _ h => h) (fun q h => (congrFun hPd.2 q).trans h) (usable_in hu k₁ ((hfr n).2 ⟨k₂, fun e => hne (e ▸ pframe_iff.2 k₁)⟩))

/-- What the end of a frame changes (S2 C6, C7; S1 §73): the places keep their records; the authorities that survive too, with the first surviving origin of their chain; and the anchors are renewed in the same way. -/
structure Popped (s s' : Shared) (c f g : Nat) : Prop where
  pop : ReparentAux.Pop s.S s'.S c f g
  places : s'.S.P = s.S.P ∧ s'.S.dead = s.S.dead
  rest : s'.S.I = s.S.I ∧ s'.S.pins = s.S.pins ∧ s'.L = s.L
  deps : ∀ q, s'.S.D q = (s.S.D q).map fun x => (firstSurv (s.S.view c) (s.S.view c).F.tail (x :: (s.S.view c).ancs x)).getD x
  auths : ∀ b, s'.S.A[b]? = (s.S.A[b]?).map (exitG (s.S.view c) (s.S.view c).F.tail b)
  cells : ∀ l, (isLeaf s.S.P l → s.S.flat.Usable l → s.S.flat.pframe l ≠ some f) → s'.V l = s.V l
  life : ∀ b, b ≠ c → lifeOf s'.S b = lifeOf s.S b

/-- **The end of the current frame touches the own things of its context only** (B7.1; B7.9; B7.11). The roles are ended, and no place depends on them. -/
theorem Among.leaves (h : Among p α π κ s c) (hp : p.ending) (htop : (s.S.view c).top = f) (hP : Popped s s' c f g) (hd : ∀ k < p.P.length, p.s.pframe k = some 1 → isLeaf p.P k → s.V (π k) ≠ some 49) (hL : ∀ k ∈ L, k < p.P.length ∧ HasRight p.s .modify k ∧ p.s.pframe k ≠ some 1) :
    Aside c (L.map π) [] s s' ∧ s'.S.C.length = s.S.C.length ∧ (∀ k < p.P.length, p.s.pframe k ≠ some 1 → isLeaf p.P k → s'.V (π k) = s.V (π k)) ∧ ∀ i, p.Inner i → ¬ s'.S.flat.Active (α i) ∧ ∀ r < s'.S.P.length, α i ∉ s'.S.D r := by
  obtain ⟨-, out, anc, role, -⟩ := h.vacates hp hP.pop htop hd
  obtain ⟨⟨hset, hnest⟩, hown, hfar, hin⟩ := hp
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 s.S.flat := hk.1.1.2
  obtain ⟨hpop, ⟨hPl, hdd⟩, ⟨hI, hpn, hL'⟩, hD, hA, hV, hlife⟩ := hP
  have hfs : f ∈ s.S.stk c := by
    have := hpop.head
    cases e : s.S.stk c with
    | nil => rw [e] at this; cases this
    | cons a l => rw [e] at this; cases this; exact .head _
  have hus : ∀ q, s'.S.flat.Usable q ↔ s.S.flat.Usable q ∧ s.S.flat.pframe q ≠ some f := fun q => died hk hpop ⟨hPl, hdd⟩
  have goes : ∀ {b : Nat} {y : Authority}, s.S.A[b]? = some y → y.active = true → ¬ Under s.S f y.holder → s'.S.A[b]? = some y := fun {b y} hy ya hno => by
    have hs := (survives_end hk hpop hy ya).2 hno
    have hout : Outside p α b := fun i hi e => hno (role i hi y (e ▸ hy) ya)
    rw [hA, hy]
    show some (exitG _ _ b y) = _
    unfold exitG
    rw [ite_eq_left hs]
    cases hyo : y.origin with
    | none => rfl
    | some t =>
      have hat : s.S.flat.Active t := (hk.1.2.1.1.2.1 b y t hy hyo).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩
      have hso : (s.S.view c).org b = some t := by unfold S3.org; rw [show (s.S.view c).A[b]? = some y from hy]; exact hyo
      have hanc : (s.S.view c).ancs b = t :: (s.S.view c).ancs t := chain_cons hso (hw.origins b y t hy hyo)
      have hst := out t hat fun i hi e => hset.unlent i hi ((hf.shut b y hy ya hout).1 t hyo i hi e)
      show some { y with origin := firstSurv _ _ _ } = some y
      rw [hanc]; unfold firstSurv; rw [List.find?_cons_of_pos (by simpa using hst), ← hyo]
  -- the anchors of a place that is not of the frame are the same
  have same : ∀ r < s.S.P.length, s.S.flat.pframe r ≠ some f → s'.S.D r = s.S.D r := fun r hr hne => by
    rw [hD]
    by_cases hu : s.S.flat.Usable r
    · refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
      have hst := out x (anc r hu hne x hx).2 (anc r hu hne x hx).1
      unfold firstSurv
      rw [List.find?_cons_of_pos (by simpa using hst)]; rfl
    · rw [h.clean r hr hu]; rfl
  have none : ∀ r < s.S.P.length, s.S.flat.pframe r = some f → s'.S.D r = [] ∧ s.S.D r = [] := fun r hr e => by
    obtain ⟨k, hk', rfl, hp⟩ := hf.framed (by rw [htop]; exact pframe_iff.1 e)
    have : s.S.D (π k) = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
      obtain ⟨j, hj, -⟩ := ((hf.deps k hk').1 x).1 hx
      rw [hown k hk' (pframe_iff.2 hp)] at hj; cases hj
    exact ⟨by rw [hD, this]; rfl, this⟩
  have nof : ∀ {r}, ¬ Ours s.S c (.place r) → s.S.flat.pframe r ≠ some f := fun hno e => hno ⟨f, hfs, e⟩
  refine ⟨⟨fun b y hy ya hno => goes hy ya fun hu => hno (hu.ours hfs), fun b y' hy' ya' => .inl ?_, fun r z hz => .inl (by rw [← hPl]; exact hz), fun r hr hno => ⟨by rw [hdd], fun x => by rw [same r hr (nof hno)], fun _ => ?_⟩, fun r hr x hx => .inl ?_, hpn, hL', fun l hl => ?_, fun b hb _ => hlife b hb, fun hcl r hr hu => ?_, nofun⟩, hpop.len,
    fun k hk₀ hne _ => hV _ fun _ _ e => hne ((hf.framed_role hk₀).1 (by rw [htop]; exact pframe_iff.1 e)), fun i hi => ⟨?_, fun r hr hm => ?_⟩⟩
  · obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((hA b).symm.trans hy')
    have hs' := exitG_active ya'
    have ya : y.active = true := by unfold Survives at hs'; rw [show (s.S.view c).A[b]? = some y from hy] at hs'; exact hs'.1
    have := goes hy ya ((survives_end hk hpop hy ya).1 hs')
    rw [hy'] at this; rw [hy, Option.some.inj this]
  · have hv := hV r fun _ _ => nof hno
    exact ⟨fun e => by rw [hI]; exact e, fun e => by rw [hv]; exact e, fun _ => ⟨by rw [hI], hv⟩⟩
  · have hr₀ : r < s.S.P.length := by rw [← hPl]; exact hr
    refine ⟨hr₀, ?_⟩
    by_cases e : s.S.flat.pframe r = some f
    · rw [(none r hr₀ e).1] at hx; cases hx
    · rw [← same r hr₀ e]; exact hx
  · obtain ⟨k, hk₀, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g₁, g₂, -⟩ := hL k hk₀
    exact hf.right hk (in_ext hin) g₁ g₂
  · have hr₀ : r < s.S.P.length := by rw [← hPl]; exact hr
    by_cases e : s.S.flat.pframe r = some f
    · exact (none r hr₀ e).1
    · rw [same r hr₀ e]; exact hcl r hr₀ fun hu₀ => hu ((hus r).2 ⟨hu₀, e⟩)
  · rintro ⟨y', hy', ya'⟩
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 ((hA _).symm.trans (show s'.S.A[α i]? = some y' from hy'))
    have hs' := exitG_active ya'
    have ya : y.active = true := by unfold Survives at hs'; rw [show (s.S.view c).A[α i]? = some y from hy] at hs'; exact hs'.1
    exact (survives_end hk hpop hy ya).1 hs' (role i hi y hy ya)
  · have hr₀ : r < s.S.P.length := by rw [← hPl]; exact hr
    by_cases e : s.S.flat.pframe r = some f
    · rw [(none r hr₀ e).1] at hm; cases hm
    · rw [same r hr₀ e] at hm
      by_cases hu : s.S.flat.Usable r
      · exact (anc r hu e _ hm).1 i hi rfl
      · rw [h.clean r hr₀ hu] at hm; cases hm

end

/-! ### The C7 of a created context (B7.11; S2 C7) -/

/-- The C7 ends the only frame of its context. -/
theorem finish_pops (hk : KInvCA s.S) (hs : Succ c (.finish : Demand Θf) s o w s') (hstk : s.S.stk c = [f]) : ∃ g, Popped s s' c f g ∧ lifeOf s'.S c = some .done := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : s'.S = termEffC s.S c := hS
  have hlive : s.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hpop := termEffC_pop hk.1.1.1.nodup (by rw [hstk]; rfl) (hk.1.1.1.rooted c hpre.nonInitial hlive)
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl, ← hS] at hpop
  have hPd : s'.S.P = s.S.P ∧ s'.S.dead = s.S.dead := by rw [hS]; exact ⟨rfl, rfl⟩
  refine ⟨_, ⟨hpop, hPd, ⟨by rw [hS]; rfl, by rw [hS]; rfl, hs.2.2.2.2.1⟩, fun q => by rw [hS]; rfl, fun b => by rw [hS]; exact exit_A_get _ _, fun l hl => ?_, fun b hb => ?_⟩, ?_⟩
  · refine (congrFun hs.2.2.2.1 l).trans (ite_eq_right ?_)
    rintro (hm | ⟨h₁, h₂, h₃⟩)
    · cases hm
    · have h₃ : ¬ (termEffC s.S c).flat.Usable l := h₃
      rw [← hS] at h₃
      exact h₃ ((died hk hpop hPd).2 ⟨h₂, hl h₁ h₂⟩)
  · unfold lifeOf
    rw [hS, termEffC_C_get]
    cases s.S.C[b]? with
    | none => rfl
    | some x => simp only [Option.map_some, ite_eq_right (Ne.symm hb)]; split <;> rfl
  · have hlt : c < s.S.C.length := Nat.lt_of_not_le fun h => by unfold SC.stk at hstk; rw [List.getElem?_eq_none h] at hstk; cases hstk
    unfold lifeOf
    rw [hS, termEffC_C_get, List.getElem?_eq_getElem hlt]
    simp

/-- **The C7 of a created context is legal** (B7.11; S2 C7), if no content of its frame owes its end. -/
theorem Among.finishes (h : Among p α π κ s c) (hp : p.ending) (hc : c ≠ 0) (hstk : s.S.stk c = [f]) (hd : ∀ k < p.P.length, p.s.pframe k = some 1 → isLeaf p.P k → s.V (π k) ≠ some 49) : Legal c (.finish : Demand Θf) s := by
  have hk := h.here.kernel
  have hlive : s.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hpop := termEffC_pop hk.1.1.1.nodup (by rw [hstk]; rfl) (hk.1.1.1.rooted c hc hlive)
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl] at hpop
  obtain ⟨hv, -, -, -, hdue⟩ := h.vacates hp hpop (SC.view_top hstk) hd
  refine finish_legal hk h.here.lib hc hstk hv fun q _ hq => ?_
  obtain ⟨hu, hn⟩ : s.S.flat.Usable q ∧ ¬ (termEffC s.S c).flat.Usable q := hq.resolve_left id
  have hfq : s.S.flat.pframe q = some f := Classical.byContradiction fun hne => hn ((died hk hpop ⟨rfl, rfl⟩).2 ⟨hu, hne⟩)
  show ∀ v ∈ ((region s.S q).map fun l => (l, s.V l)).map (·.2), v ≠ some 49
  intro v hv
  obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  exact hdue q hfq l hl

/-- **The C7 of a created context touches its own things only** (B7.1; B7.11): what it had received is ended with it, and no place depends on that any more. -/
theorem Among.ended (h : Among p α π κ s c) (hp : p.ending) (hstk : s.S.stk c = [f]) (hs : Succ c (.finish : Demand Θf) s o w s') (hd : ∀ k < p.P.length, p.s.pframe k = some 1 → isLeaf p.P k → s.V (π k) ≠ some 49)
    (hY : ∀ i ∈ Y, p.Inner i) (hL : ∀ k ∈ L, k < p.P.length ∧ HasRight p.s .modify k ∧ p.s.pframe k ≠ some 1) :
    Aside c (L.map π) (Y.map α) s s' ∧ s'.S.C.length = s.S.C.length ∧ lifeOf s'.S c = some .done ∧ ∀ k < p.P.length, p.s.pframe k ≠ some 1 → isLeaf p.P k → s'.V (π k) = s.V (π k) := by
  obtain ⟨g, hP, hdone⟩ := finish_pops h.here.kernel hs hstk
  obtain ⟨hA, hC, hV, hY'⟩ := h.leaves hp (SC.view_top hstk) hP hd hL
  exact ⟨⟨hA.rows, hA.made, hA.sites, hA.cells, hA.anchors, hA.pins, hA.lib, hA.lents, hA.lives, hA.clean, fun e he => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    exact ⟨fun hne => absurd hdone hne, fun _ => hY' i (hY i hi)⟩⟩, hC, hdone, hV⟩

/-! ### The O7 of the entry (B7.9; B7.13; S2 C6) -/

theorem exit_pops (hk : KInvCA s.S) (hs : Succ c (.bootExit : Demand Θf) s o w s') {g : Nat} {l : List Nat} (hstk : s.S.stk c = f :: g :: l) : Popped s s' c f g ∧ s'.S.stk c = g :: l := by
  have hS : s'.S = exitEffC s.S c := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hpop := exitEffC_pop hk.1.1.1.nodup (c := c) (by rw [hstk]; nofun)
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl, show (s.S.stk c).tail.headD 0 = g by rw [hstk]; rfl, ← hS] at hpop
  have hPd : s'.S.P = s.S.P ∧ s'.S.dead = s.S.dead := by rw [hS]; exact ⟨rfl, rfl⟩
  refine ⟨⟨hpop, hPd, ⟨by rw [hS]; rfl, by rw [hS]; rfl, hs.2.2.2.2.1⟩, fun q => by rw [hS]; rfl, fun b => by rw [hS]; exact exit_A_get _ _, fun l hl => ?_, fun b hb => ?_⟩, by rw [hpop.stk, ite_eq_left rfl, hstk]; rfl⟩
  · refine (congrFun hs.2.2.2.1 l).trans (ite_eq_right ?_)
    rintro (hm | ⟨h₁, h₂, h₃⟩)
    · cases hm
    · have h₃ : ¬ (exitEffC s.S c).flat.Usable l := h₃
      rw [← hS] at h₃
      exact h₃ ((died hk hpop hPd).2 ⟨h₂, hl h₁ h₂⟩)
  · unfold lifeOf
    rw [hS, exitEffC_C_get]
    cases s.S.C[b]? with
    | none => rfl
    | some x => simp only [Option.map_some, ite_eq_right (Ne.symm hb)]; split <;> rfl

/-- **The O7 of the entry is legal beside the created contexts that live** (B7.9; B7.13; S2 C6). -/
theorem Among.exits (h : Among p α π κ s c) (hp : p.ending) {g : Nat} {l : List Nat} (hstk : s.S.stk c = f :: g :: l) (hd : ∀ k < p.P.length, p.s.pframe k = some 1 → isLeaf p.P k → s.V (π k) ≠ some 49) : Legal c (.exit : Demand Θf) s := by
  have hk := h.here.kernel
  have hpop := exitEffC_pop hk.1.1.1.nodup (c := c) (by rw [hstk]; nofun)
  rw [show (s.S.stk c).headD 0 = f by rw [hstk]; rfl, show (s.S.stk c).tail.headD 0 = g by rw [hstk]; rfl] at hpop
  obtain ⟨hv, -, -, -, hdue⟩ := h.vacates hp hpop (SC.view_top hstk) hd
  refine exit_legal_beside hk h.here.lib hstk hv fun q _ hq => ?_
  obtain ⟨hu, hn⟩ : s.S.flat.Usable q ∧ ¬ (exitEffC s.S c).flat.Usable q := hq.resolve_left id
  have hfq : s.S.flat.pframe q = some f := Classical.byContradiction fun hne => hn ((died hk hpop ⟨rfl, rfl⟩).2 ⟨hu, hne⟩)
  show ∀ v ∈ ((region s.S q).map fun l => (l, s.V l)).map (·.2), v ≠ some 49
  intro v hv
  obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hv
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  exact hdue q hfq l hl

end

end Ern.Corpus.ControlFlow.Roles
