import Ern.ControlFlow.Outcome
import Ern.ConcurrencyModel.Outcomes
import Ern.ConcurrencyModel.Correspondence

/-!
# Waiting, attempts and declared failure at the kernel (B1.3)

* `join` (S2 C8) and `alloc` (S1 §71, O14) read as interfaces of B1.1.6 on the inherited relations:
  the first contrasts the legal wait with rejection, the second the declared failure with rejection.
  They are adapters of the kernel relations. `allocIface` is not an allocation protocol of this
  specification, and no form of `Request.Plan` requests O14;
* `IF-03` for O7 (S2 C6) and C7, and `IF-04` for C4 and C5, on the inherited relations and on their
  histories. Neither is stated here at the realization boundary, nor for the complete creation
  protocol (B7): see `Obligations`.

A wait has no transition (B1.2, last row): it is the class of the pending request, computed again
from the current state at each attempt. An unsuccessful physical poll and its events (B1.3) belong
to the correspondence with event graphs, which is a parameter of `Domains`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## C8: rejection, wait and observed completion -/

/-- The independent legality of `join d` requested by `c` (B1.3; S2 C8): the requester is live and the
target is known to the execution. -/
def JoinLegal (S : SC) (c d : Nat) : Prop := S.Live c ∧ S.C[d]? ≠ none

/-- The enablement of a legal `join d` (B1.3; S2 C8): the completion of `d` is recorded. -/
def JoinEnabled (S : SC) (d : Nat) : Prop := OptP (S.C[d]?) (fun x => x.life = .done) False

instance (S : SC) (c d : Nat) : Decidable (JoinLegal S c d) := by unfold JoinLegal; infer_instance
instance (S : SC) (d : Nat) : Decidable (JoinEnabled S d) := by unfold JoinEnabled; infer_instance

/-- The kernel interface of `join` (B1.3; S2 C8). A request is its target. A successful observation
binds no value and leaves the record unchanged. -/
def joinIface : Iface Nat where
  Legal c d st := JoinLegal st.S c d
  Enabled _ d st := JoinEnabled st.S d
  Fails _ _ _ := False
  Adm _ _ _ _ o := o = .none
  Succ c d st o w st' := o = .none ∧ JoinStep st.S c d (.ok st'.S) ∧ st'.V = st.V ∧ st'.L = st.L ∧
    w = .done .normal none
  FailTo _ _ _ _ := False

/-- `JoinLegal` is the negation of the inherited rejection condition (S2 C8). -/
theorem joinLegal_iff {S : SC} {c d : Nat} : JoinLegal S c d ↔ ¬ JoinReject S c d := by
  unfold JoinLegal JoinReject
  constructor
  · rintro ⟨h, h'⟩ (h₁ | h₁)
    · exact h₁ h
    · exact h' h₁
  · intro h
    exact ⟨Decidable.byContradiction fun hl => h (.inl hl), fun hd => h (.inr hd)⟩

/-- B1.3 (S2 C8): the classes of `join` are the inherited ones, and the inherited relation agrees with
them: `reject` exactly for a dead requester or an unknown target, whatever the target's life; a
legal wait, for a live target, has no outcome; `ok` leaves the state unchanged; `fail` never
occurs. -/
theorem join_class {c d : Nat} {st : Shared} :
    (joinIface.HasClass c d st .reject ↔ JoinReject st.S c d) ∧
    (joinIface.HasClass c d st .reject ↔ JoinStep st.S c d .reject) ∧
    (joinIface.HasClass c d st .waiting ↔ JoinNotEnabled st.S c d) ∧
    (joinIface.HasClass c d st .waiting → ∀ o, ¬ JoinStep st.S c d o) ∧
    (joinIface.HasClass c d st .ok ↔ JoinOkClass st.S c d) ∧
    (joinIface.HasClass c d st .ok ↔ JoinStep st.S c d (.ok st.S)) ∧
    ¬ joinIface.HasClass c d st .fail := by
  obtain ⟨-, hrej, hok, hne, -, -⟩ := join_classes (s := st.S) (c := c) (d := d)
  have h1 : joinIface.HasClass c d st .reject ↔ JoinReject st.S c d := by
    show ¬ JoinLegal st.S c d ↔ _
    rw [joinLegal_iff]; exact Classical.not_not
  have h2 : joinIface.HasClass c d st .waiting ↔ JoinNotEnabled st.S c d := by
    show (JoinLegal st.S c d ∧ ¬ JoinEnabled st.S d) ↔ _
    unfold JoinLegal JoinEnabled JoinNotEnabled
    cases hd : st.S.C[d]? with
    | none => simp [OptP]
    | some x => cases hx : x.life <;> simp [OptP, hx]
  have h3 : joinIface.HasClass c d st .ok ↔ JoinOkClass st.S c d := by
    show (JoinLegal st.S c d ∧ JoinEnabled st.S d ∧ ¬ False) ↔ _
    unfold JoinLegal JoinEnabled JoinOkClass
    cases hd : st.S.C[d]? with
    | none => simp [OptP]
    | some x => simp [OptP]
  refine ⟨h1, h1.trans hrej.symm, h2, fun h => hne (h2.1 h), h3, ⟨fun h => hok (h3.1 h),
    fun h => h3.2 ?_⟩, fun h => h.2.2⟩
  cases h with
  | ok hl hd => exact ⟨hl, hd⟩

/-- The interface laws of B1.1.6 for `join`, on both machines: success only in class `ok`, `IF-01`,
`IF-02`, `IF-05` with a singleton domain, and the empty failure contract. -/
theorem joinIface_laws (m : Mach) : joinIface.Sound ∧ joinIface.IF01 m ∧ joinIface.IF02 m ∧
    joinIface.IF05 m ∧ joinIface.FailContract ∧ joinIface.Functional := by
  have hs : joinIface.Sound := fun c d st o w ⟨S', V', L'⟩ h => by
    obtain ⟨-, hj, -⟩ := h
    cases hj with
    | ok hl hd =>
      exact ⟨⟨hl, fun hn => by simp [hn, OptP] at hd⟩, hd, id⟩
  have h2 : joinIface.IF02 m := fun c d st o hl he _ ho =>
    ⟨_, st, ho, .ok hl.1 he, rfl, rfl, rfl⟩
  refine ⟨hs, joinIface.if01_of hs h2, h2, fun _ _ _ _ => ⟨.none, rfl⟩,
    ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.2.2.elim⟩, ?_⟩
  rintro c d st o w w' ⟨S₁, V₁, L₁⟩ ⟨S₂, V₂, L₂⟩ ⟨-, h₁, hv, hl, rfl⟩ ⟨-, h₂, hv', hl', rfl⟩
  cases h₁; cases h₂
  simp only at hv hv' hl hl'
  subst hv; subst hv'; subst hl; subst hl'
  exact ⟨rfl, rfl⟩

/-- B1.3 (S2 C8): a successful observation leaves the recorded completion unchanged, and the same or
another live requester can then succeed on the same target. -/
theorem join_repeat {S S' : SC} {c d : Nat} (h : JoinStep S c d (.ok S')) :
    S' = S ∧ lifeOf S' d = some .done ∧ ∀ c', S'.Live c' → JoinStep S' c' d (.ok S') := by
  cases h with
  | ok hl hd =>
    refine ⟨rfl, ?_, fun c' hl' => .ok hl' hd⟩
    unfold lifeOf
    cases hx : S.C[d]? with
    | none => simp [hx, OptP] at hd
    | some x => simp only [hx, OptP] at hd; simp [hd]

/-- B1.2, B1.3: while no transition records the completion of `d`, a legal `join d` keeps waiting, and it
becomes enabled only through the end of `d` (S2 C7). A wakeup or the passage of steps grants
nothing. -/
theorem join_enabled_by_termination {ks : KShared} {L : MutexLayout} {lbl : Label}
    {st st' : SC × SyncReg × ArenaReg} {c d : Nat} (h : LStep ks L lbl st st')
    (hw : JoinNotEnabled st.1 c d) (he : JoinEnabled st'.1 d) : lbl = .terminate d := by
  obtain ⟨-, hlive⟩ := hw
  have hlt : d < st.1.C.length := by
    apply Decidable.byContradiction; intro hge
    rw [List.getElem?_eq_none (by omega)] at hlive; exact hlive
  have hdone : lifeOf st'.1 d = some .done := by
    unfold lifeOf; unfold JoinEnabled at he
    cases hx : st'.1.C[d]? with
    | none => simp [hx, OptP] at he
    | some x => simp only [hx, OptP] at he; simp [he]
  rcases (lstep_life h d).2.1 hlt with hsame | ⟨hl, -⟩
  · rw [hdone] at hsame
    unfold lifeOf at hsame
    cases hx : st.1.C[d]? with
    | none => simp [hx] at hsame
    | some x => simp only [hx, OptP] at hlive; simp [hx, hlive] at hsame
  · exact hl

/-! ## O14: declared failure against rejection -/

/-- A request of O14 (S1 §71): provider, owner and shape. -/
structure AllocReq where
  provider : Nat
  owner : Nat
  shape : LocalShape

/-- The kernel interface of `alloc` (B1.3; S1 §71): the static preconditions are the legality, and the
availability is `K.Satisfiable` on the view of the requester. An unavailable legal request fails
with the state unchanged. No content is assigned to the fresh, `Uninit` leaves. -/
def allocIface (k : K) : Iface AllocReq where
  Legal c r st := AllocStatic k (st.S.view c) r.provider r.owner r.shape
  Enabled _ _ _ := True
  Fails c r st := ¬ k.Satisfiable r.provider r.shape (st.S.view c)
  Adm _ _ _ _ o := o = .none
  Succ c r st o w st' := o = .none ∧
    opStepC k (.alloc r.provider r.owner r.shape) c st.S (.ok st'.S) ∧ st'.V = st.V ∧ st'.L = st.L ∧
    w = .done .normal none
  FailTo c r st st' := opStepC k (.alloc r.provider r.owner r.shape) c st.S .fail ∧ st' = st

/-- B1.3 (S1 §71): the classes of `alloc` are those of the inherited relation. An illegal provider use
rejects whatever the availability; a legal unavailable request fails and leaves the state
unchanged; there is no wait. -/
theorem alloc_class {k : K} {c : Nat} {r : AllocReq} {st : Shared} :
    ((allocIface k).HasClass c r st .ok ↔
      ∃ S', opStepC k (.alloc r.provider r.owner r.shape) c st.S (.ok S')) ∧
    ((allocIface k).HasClass c r st .fail ↔
      opStepC k (.alloc r.provider r.owner r.shape) c st.S .fail) ∧
    ((allocIface k).HasClass c r st .reject ↔
      opStepC k (.alloc r.provider r.owner r.shape) c st.S .reject) ∧
    ¬ (allocIface k).HasClass c r st .waiting := by
  refine ⟨⟨fun h => ?_, fun ⟨S', h⟩ => ?_⟩, ⟨fun h => ⟨_, .fail h.1 h.2.2, rfl⟩, fun h => ?_⟩,
    ⟨fun h => ⟨_, .reject h, rfl⟩, fun h => ?_⟩, fun h => h.2 trivial⟩
  · by_cases hs : k.Satisfiable r.provider r.shape (st.S.view c)
    · exact ⟨_, _, .ok h.1 hs, rfl⟩
    · exact absurd hs h.2.2
  · obtain ⟨o, hR, ho⟩ := h
    cases hR with
    | ok hst hsat => exact ⟨hst, trivial, fun hn => hn hsat⟩
    | fail => cases ho
    | reject => cases ho
  · obtain ⟨o, hR, ho⟩ := h
    cases hR with
    | ok => cases ho
    | fail hst hsat => exact ⟨hst, trivial, hsat⟩
    | reject => cases ho
  · obtain ⟨o, hR, ho⟩ := h
    cases hR with
    | ok => cases ho
    | fail => cases ho
    | reject hst => exact hst

/-- The laws of B1.1.6 for the kernel interface of `alloc`, on both machines. `IF-02` holds outside the
declared failure class, where the contract is `FailTo`. -/
theorem allocIface_laws (k : K) (m : Mach) : (allocIface k).Sound ∧ (allocIface k).IF01 m ∧
    (allocIface k).IF02 m ∧ (allocIface k).IF05 m ∧ (allocIface k).FailContract := by
  have hs : (allocIface k).Sound := fun c r st o w st' h => alloc_class.1.2 ⟨_, h.2.1⟩
  have h2 : (allocIface k).IF02 m := fun c r st o hl he hf ho =>
    let ⟨S', h⟩ := alloc_class.1.1 ⟨hl, he, hf⟩
    ⟨_, ⟨S', st.V, st.L⟩, ho, h, rfl, rfl, rfl⟩
  exact ⟨hs, (allocIface k).if01_of hs h2, h2, fun _ _ _ _ => ⟨.none, rfl⟩,
    ⟨fun c r st st' h => alloc_class.2.1.2 h.1, fun c r st h => ⟨st, alloc_class.2.1.1 h, rfl⟩⟩⟩

/-! ## IF-03 and IF-04 at the kernel projection -/

/-- **IF-03** (B1.1.6, B1.3) at the kernel projection: neither O7 (`exitFrameC`, S2 C6) nor `terminate`
(S2 C7) has the outcome `fail`. Nothing is stated at the realization boundary (`Obligations`). -/
theorem if03_kernel {k : K} {c : Nat} {s : SC} :
    ¬ opStepC k .exit c s .fail ∧ ¬ TermStep k s c .fail :=
  ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- A creation label (S2 C4, C5). -/
def IsCreation (lbl : Label) : Prop :=
  (∃ c ps ls, lbl = .spawn c ps ls) ∨ ∃ c ps ls vs, lbl = .spawnVal c ps ls vs

/-- The context list does not shrink along a run (S2 C4, C5, C7). -/
theorem lrun_contexts_mono {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg}
    {lbls : List Label} (h : LRun ks L st lbls st') : st.1.C.length ≤ st'.1.C.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hs _ ih => exact Nat.le_trans (lstep_life hs 0).1 ih

/-- An identity is registered exactly below the length of the context list (S2 C1, C2). -/
theorem lifeOf_ne_none {s : SC} {d : Nat} : lifeOf s d ≠ none ↔ d < s.C.length := by
  unfold lifeOf
  constructor
  · intro h; apply Decidable.byContradiction; intro hge
    rw [List.getElem?_eq_none (by omega)] at h; exact h rfl
  · intro h; simp [List.getElem?_eq_getElem h]

/-- The identity created by a creation step (S2 C4, C5) is the first one that no context has. -/
theorem creation_life {ks : KShared} {L : MutexLayout} {lbl : Label}
    {st st' : SC × SyncReg × ArenaReg} (h : LStep ks L lbl st st') (hc : IsCreation lbl) :
    lifeOf st.1 st.1.C.length = none ∧ lifeOf st'.1 st.1.C.length = some .live ∧
      st'.1.C.length = st.1.C.length + 1 ∧
      ∀ e, lifeOf st.1 e ≠ none → e ≠ st.1.C.length ∧ lifeOf st'.1 e = lifeOf st.1 e := by
  have hnone : lifeOf st.1 st.1.C.length = none := by
    unfold lifeOf; rw [List.getElem?_eq_none (Nat.le_refl _)]; rfl
  have hold : ∀ e, lifeOf st.1 e ≠ none → e ≠ st.1.C.length ∧ lifeOf st'.1 e = lifeOf st.1 e := by
    intro e he
    have hlt := lifeOf_ne_none.1 he
    refine ⟨by omega, ?_⟩
    rcases (lstep_life h e).2.1 hlt with h' | ⟨hl, -⟩
    · exact h'
    · rcases hc with ⟨_, _, _, hc⟩ | ⟨_, _, _, _, hc⟩ <;> rw [hc] at hl <;> cases hl
  have hlen : st'.1.C.length = st.1.C.length + 1 := by
    rcases hc with ⟨c, ps, ls, rfl⟩ | ⟨c, ps, ls, vs, rfl⟩
    · cases h with
      | spawn hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; simp [spawn_C]
    · cases h with
      | spawnVal hs =>
        obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
        simp only [spawnValEff, yieldEff]
        rw [transfersEff_C]
        show (spawnEff _ _ _ _).C.length = _
        simp [spawn_C]
  refine ⟨hnone, ?_, hlen, hold⟩
  rcases (lstep_life h st.1.C.length).2.2 (Nat.le_refl _) with h' | h'
  · exact absurd h' (lifeOf_ne_none.2 (by omega))
  · exact h'

/-- **IF-04** (B1.1.6) at the kernel projection, on histories: let `lbl` be a creation step (S2 C4 or
C5) from `st`. Its new identity is registered in no state from which an inherited run leads to
`st`, so it is not the identity of a terminated context either; the identities registered before
keep their record through the creation, a completed one included; and the new identity stays
registered in every later state, after its own termination included, hence no later creation reuses
it. -/
theorem if04_kernel {ks : KShared} {L : MutexLayout} {lbl : Label}
    {st st' : SC × SyncReg × ArenaReg} (h : LStep ks L lbl st st') (hc : IsCreation lbl) :
    (∀ l st₁, LRun ks L st₁ l st → lifeOf st₁.1 st.1.C.length = none) ∧
    lifeOf st'.1 st.1.C.length = some .live ∧
    (∀ e, lifeOf st.1 e ≠ none → e ≠ st.1.C.length ∧ lifeOf st'.1 e = lifeOf st.1 e) ∧
    (∀ l st'', LRun ks L st' l st'' → lifeOf st''.1 st.1.C.length ≠ none ∧
      ∀ lbl' st₃, LStep ks L lbl' st'' st₃ → IsCreation lbl' →
        st''.1.C.length ≠ st.1.C.length) := by
  obtain ⟨-, hlive, hlen, hold⟩ := creation_life h hc
  refine ⟨fun l st₁ h₂ => ?_, hlive, hold, fun l st'' hl => ?_⟩
  · have := lrun_contexts_mono h₂
    apply Decidable.byContradiction; intro hne
    have := lifeOf_ne_none.1 hne; omega
  · have := lrun_contexts_mono hl
    exact ⟨lifeOf_ne_none.2 (by omega), fun _ _ _ _ => by omega⟩

end Ern.ControlFlow
