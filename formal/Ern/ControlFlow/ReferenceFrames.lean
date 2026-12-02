import Ern.ConcurrencyModel.Correspondence
import Ern.ControlFlow.Reference

/-!
# Control flow: contexts and stack heights along a labelled step of the reference machine

Lemmas on reference definitions that the reference modules do not state, needed to relate the
control states to the contexts and frames of `S_C` (B1.1.3): the effect of each labelled step on
the context list and on the local stacks (Spec 1 §72, §73; C4–C7).

* `labelKind`: the role of a label for the context structure, the image of `refKind`.
* `lstep_stk`: a step keeps the stack of every other existing context; an `enterFrame` adds one
  frame to the stack of its requester and an `exitFrame` removes one; a creation adds one context
  with a stack of one frame; every other step keeps the stack of its requester, `terminate` aside.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The role of a label for the context structure (Spec 1 §72, §73; C4, C5, C7). -/
def labelKind : Label → ReqKind
  | .kernel _ (.enter _ _) => .enter
  | .kernel _ .exit => .exit
  | .spawn .. => .create
  | .spawnVal .. => .create
  | .terminate _ => .finish
  | _ => .plain

/-- The role of the label of a request is the kind of the request. -/
theorem labelKind_refLabel (r : RefReq) (c : Nat) (o : RefObs r) :
    labelKind (refLabel r c o) = refKind r := by
  cases r with
  | kernel op => cases op <;> rfl
  | _ => rfl

/-- The local stack reads the context list only (C2). -/
theorem stk_of_C {s s' : SC} (h : s'.C = s.C) (d : Nat) : s'.stk d = s.stk d := by
  unfold SC.stk; rw [h]

/-- The local stack of a context whose stack and lifecycle state are kept (C2). -/
theorem stk_of_map {s s' : SC} {d : Nat} {f : Ctx → Ctx} (h : s'.C[d]? = (s.C[d]?).map f)
    (hf : ∀ x, (f x).stack = x.stack ∧ (f x).life = x.life) : s'.stk d = s.stk d := by
  unfold SC.stk
  rw [h]
  cases s.C[d]? with
  | none => rfl
  | some x => simp only [Option.map_some, (hf x).1, (hf x).2]

/-- A live context is a context of the list, and its stack is the stack of its entry (C2). -/
theorem live_get {s : SC} {c : Nat} (h : s.Live c) :
    ∃ x, s.C[c]? = some x ∧ x.life = .live ∧ s.stk c = x.stack := by
  unfold SC.Live at h
  cases hx : s.C[c]? with
  | none => rw [hx] at h; exact h.elim
  | some x =>
    rw [hx] at h
    exact ⟨x, rfl, h, by simp [SC.stk, hx, show x.life = .live from h]⟩

/-- A live context has an identity below the length of the context list (C2). -/
theorem live_lt {s : SC} {c : Nat} (h : s.Live c) : c < s.C.length := by
  obtain ⟨x, hx, -⟩ := live_get h
  exact (List.getElem?_eq_some_iff.1 hx).1

/-- Appending a live context keeps the stacks of the others and gives the new one its stack
(C4). -/
theorem stk_append {s s' : SC} {x : Ctx} (hC : s'.C = s.C ++ [x]) (hx : x.life = .live) :
    (∀ d, d < s.C.length → s'.stk d = s.stk d) ∧ s'.stk s.C.length = x.stack ∧
      s'.C.length = s.C.length + 1 := by
  refine ⟨fun d hd => ?_, ?_, by rw [hC]; simp⟩
  · unfold SC.stk; rw [hC, List.getElem?_append_left hd]
  · unfold SC.stk; rw [hC]; simp [hx]

/-- The statement of `lstep_stk`, for a label, a source state and a resulting state. -/
def StkFacts (lbl : Label) (st st' : RefState) : Prop :=
  (∀ d, d ≠ lbl.requester → d < st.1.C.length → st'.1.stk d = st.1.stk d) ∧
  (labelKind lbl ≠ .create → st'.1.C.length = st.1.C.length) ∧
  (labelKind lbl = .plain → st'.1.stk lbl.requester = st.1.stk lbl.requester) ∧
  (labelKind lbl = .enter →
    (st'.1.stk lbl.requester).length = (st.1.stk lbl.requester).length + 1) ∧
  (labelKind lbl = .exit →
    (st'.1.stk lbl.requester).length + 1 = (st.1.stk lbl.requester).length) ∧
  (labelKind lbl = .create → st'.1.C.length = st.1.C.length + 1 ∧
    st'.1.stk lbl.requester = st.1.stk lbl.requester ∧ (st'.1.stk st.1.C.length).length = 1)

/-- A step that keeps the context list keeps every stack (C2). -/
theorem stkFacts_of_C {lbl : Label} {st st' : RefState} (hk : labelKind lbl = .plain)
    (hC : st'.1.C = st.1.C) : StkFacts lbl st st' :=
  ⟨fun d _ _ => stk_of_C hC d, fun _ => (by rw [hC]), fun _ => stk_of_C hC _,
    fun h => (by rw [hk] at h; cases h), fun h => (by rw [hk] at h; cases h),
    fun h => (by rw [hk] at h; cases h)⟩

/-- A step that appends a live context with a stack of one frame (C4, C5). -/
theorem stkFacts_of_append {lbl : Label} {st st' : RefState} {x : Ctx}
    (hk : labelKind lbl = .create) (hl : lbl.requester < st.1.C.length)
    (hC : st'.1.C = st.1.C ++ [x]) (hx : x.life = .live) (hs : x.stack.length = 1) :
    StkFacts lbl st st' := by
  obtain ⟨h1, h2, h3⟩ := stk_append hC hx
  exact ⟨fun d _ hd => h1 d hd, fun h => absurd hk h, fun h => (by rw [hk] at h; cases h),
    fun h => (by rw [hk] at h; cases h), fun h => (by rw [hk] at h; cases h),
    fun _ => ⟨h3, h1 _ hl, (by rw [h2]; exact hs)⟩⟩

/-- An inherited operation other than `enterFrame` and `exitFrame` keeps the context list (C2). -/
theorem opStepC_C {k : K} {op : KernelOp} {c : Nat} {s s' : SC}
    (h : opStepC k op c s (.ok s')) (hne : ∀ ps ls, op ≠ .enter ps ls) (hnx : op ≠ .exit) :
    s'.C = s.C := by
  cases op with
  | enter ps ls => exact absurd rfl (hne ps ls)
  | exit => exact absurd rfl hnx
  | transfer => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | store => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | _ =>
    obtain ⟨o, -, ho⟩ := h
    cases o with
    | ok t => cases ho; rfl
    | reject => cases ho
    | fail => cases ho

/-- Spec 1 §72 re-indexed (C2): `enterFrame` executed by `c` keeps the stacks of the other
contexts and adds one frame to the stack of `c`. -/
theorem enter_stk {s s' : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {k : K}
    (h : opStepC k (.enter ps ls) c s (.ok s')) :
    s'.C.length = s.C.length ∧ (∀ d, d ≠ c → s'.stk d = s.stk d) ∧
      (s'.stk c).length = (s.stk c).length + 1 := by
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  have hget : ∀ d, (enterEffC s c ps ls).C[d]? =
      (s.C[d]?).map fun a => if c = d then { a with stack := s.nF :: a.stack } else a :=
    fun d => ReparentAux.getElem?_modify' _ _ _ _
  refine ⟨List.length_modify .., fun d hd => ?_, ?_⟩
  · refine stk_of_map (hget d) fun x => ?_
    simp [show ¬ c = d from fun e => hd e.symm]
  · obtain ⟨x, hx, hl, hs⟩ := live_get (SC.live_of_stk hpre.callerLive)
    rw [hs]
    unfold SC.stk
    rw [hget c, hx]
    simp [hl]

/-- Spec 1 §73 re-indexed (C6): `exitFrameC` executed by `c` keeps the stacks of the other
contexts and removes one frame from the stack of `c`. -/
theorem exit_stk {s s' : SC} {c : Nat} {k : K} (h : opStepC k .exit c s (.ok s')) :
    s'.C.length = s.C.length ∧ (∀ d, d ≠ c → s'.stk d = s.stk d) ∧
      (s'.stk c).length + 1 = (s.stk c).length := by
  obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
  refine ⟨by simp [exitEffC, reparent], fun d hd => ?_, ?_⟩
  · refine stk_of_map (exitEffC_C_get d) fun x => ?_
    simp only [show ¬ c = d from fun e => hd e.symm, ↓reduceIte]
    split <;> exact ⟨rfl, rfl⟩
  · have hne : s.stk c ≠ [] := fun e => hpre.hasCaller (by rw [e]; rfl)
    obtain ⟨x, hx, hl, hs⟩ := live_get (SC.live_of_stk hne)
    have htail : (exitEffC s c).stk c = x.stack.tail := by
      unfold SC.stk
      rw [exitEffC_C_get c, hx]
      simp only [Option.map_some, ↓reduceIte]
      split <;> simp
    rw [htail, hs]
    rw [hs] at hne
    cases hst : x.stack with
    | nil => exact absurd hst hne
    | cons a rest => rfl

/-- **B1.1.3 on the reference machine**: the effect of a labelled step on the context list and on
the local stacks (Spec 1 §72, §73; C4–C7), by the role of its label. Fragment: every state, every
registry. -/
theorem lstep_stk {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : RefState}
    (h : LStep ks L lbl st st') : StkFacts lbl st st' := by
  have hlive := lstep_live h
  cases h with
  | @kernel s s' reg ar c op hop =>
    cases op with
    | enter ps ls =>
      obtain ⟨h1, h2, h3⟩ := enter_stk hop
      exact ⟨fun d hd _ => h2 d hd, fun _ => h1, fun hk => (by cases hk), fun _ => h3,
        fun hk => (by cases hk), fun hk => (by cases hk)⟩
    | exit =>
      obtain ⟨h1, h2, h3⟩ := exit_stk hop
      exact ⟨fun d hd _ => h2 d hd, fun _ => h1, fun hk => (by cases hk), fun hk => (by cases hk),
        fun _ => h3, fun hk => (by cases hk)⟩
    | transfer => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | depend => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | store => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | derive => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | split => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | release => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | read => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | write => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | writeShared => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | pin => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | unpin => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | endUse => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | free => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
    | alloc => exact stkFacts_of_C rfl (opStepC_C hop (by simp) (by simp))
  | @spawn s s' reg ar c ps ls hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    exact stkFacts_of_append (x := ⟨[s.nF], .live, (s.stk c).head?⟩) rfl (live_lt hlive)
      (spawn_C _ _ _ _) rfl rfl
  | @spawnVal s s' reg ar c ps ls vs hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    exact stkFacts_of_append (x := ⟨[s.nF], .live, (s.stk c).head?⟩) rfl (live_lt hlive)
      (by simp only [spawnValEff, yieldEff]; rw [transfersEff_C]; exact spawn_C _ _ _ _) rfl rfl
  | @terminate s s' reg ar c ht =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht
    refine ⟨fun d hd _ => ?_, fun _ => (by simp [termEffC, reparent]), fun hk => (by cases hk),
      fun hk => (by cases hk), fun hk => (by cases hk), fun hk => (by cases hk)⟩
    refine stk_of_map (termEffC_C_get d) fun x => ?_
    simp only [show ¬ c = d from fun e => hd e.symm, ↓reduceIte]
    split <;> exact ⟨rfl, rfl⟩
  | join hj => cases hj; exact stkFacts_of_C rfl rfl
  | deriveSync hs => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact stkFacts_of_C rfl rfl
  | newMutex hn => obtain ⟨-, rfl⟩ := hn; exact stkFacts_of_C rfl rfl
  | acquire ha => obtain ⟨_, _, _, _, rfl⟩ := ha; exact stkFacts_of_C rfl rfl
  | unlock hu => obtain ⟨_, _, _, _, _, _, _, _, rfl⟩ := hu; exact stkFacts_of_C rfl rfl
  | resetLock hr => obtain ⟨_, _, _, _, _, _, rfl⟩ := hr; exact stkFacts_of_C rfl rfl
  | newArena hn => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hn; exact stkFacts_of_C rfl rfl
  | issue hi =>
    cases hi with
    | ok _ _ _ h₁ h₂ =>
      exact stkFacts_of_C rfl ((opStepC_C h₂ (by simp) (by simp)).trans
        (opStepC_C h₁ (by simp) (by simp)))
  | reset hr =>
    obtain ⟨o, -, ho⟩ := hr
    cases o with
    | ok t => cases ho; exact stkFacts_of_C rfl rfl
    | reject => cases ho
    | fail => cases ho
  | readShared => exact stkFacts_of_C rfl rfl
  | writeShared hw => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hw; exact stkFacts_of_C rfl rfl
  | cas hc =>
    rcases cas_ok_cases hc with hk | rfl
    · exact stkFacts_of_C rfl (opStepC_C hk (by simp) (by simp))
    · exact stkFacts_of_C rfl rfl

/-- A context is live exactly when its lifecycle state is `live` (C2). -/
theorem live_iff_lifeOf {s : SC} {c : Nat} : s.Live c ↔ lifeOf s c = some .live := by
  unfold SC.Live lifeOf
  cases s.C[c]? with
  | none => simp [OptP]
  | some x => simp [OptP]

/-- C7: after `terminate` executed by `c`, context `c` is not live. -/
theorem terminate_not_live {ks : KShared} {L : MutexLayout} {c : Nat} {st st' : RefState}
    (h : LStep ks L (.terminate c) st st') : ¬ st'.1.Live c := by
  cases h with
  | @terminate s s' reg ar _ ht =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht
    intro hl
    have hlife := live_iff_lifeOf.1 hl
    simp only [lifeOf, termEffC_C_get] at hlife
    cases hx : s.C[c]? with
    | none => rw [hx] at hlife; cases hlife
    | some x =>
      rw [hx] at hlife
      simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hlife
      split at hlife <;> cases hlife

/-- C4, C5, C7: a context that exists before a labelled step and is live after it was live before
it (`lstep_life`). -/
theorem live_before {ks : KShared} {L : MutexLayout} {lbl : Label} {st st' : RefState}
    (h : LStep ks L lbl st st') {d : Nat} (hd : d < st.1.C.length) (hl : st'.1.Live d) :
    st.1.Live d := by
  rcases (lstep_life h d).2.1 hd with e | ⟨-, e⟩
  · exact live_iff_lifeOf.2 (e ▸ live_iff_lifeOf.1 hl)
  · rw [live_iff_lifeOf.1 hl] at e; cases e

end Ern.ControlFlow
