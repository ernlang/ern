import Ern.ControlFlow.ScopeRuns
import Ern.ControlFlow.B5.EdgePlan

/-!
# B5 — the closure under a selected reason on the structured machine of block B2 (B5.6.1, B5.6.2)

The machine is that of block B2 (`SStep`, `SRun`, `TRun`); nothing is added to it.

* `Reason`, `Reason.cls`: the two reasons projected on the two exit classes, `Ordinary` on
  `normal` and `Error` on `error`; `selection_table` is the table of B5.6.1 read through
  `DeferFilter.sel`.
* `occs`, `selOcc`: the occurrences registered in an activation, numbered in the order of its list
  of actions (most recent first), and those the reason selects; `selectActs_occ`: the bodies
  `selectActs` runs are the bodies of the selected occurrences, in order. The number of an
  occurrence distinguishes occurrences with identical bodies.
* `ordinary_closing_step`, `error_closing_step`: the control step that closes an activation, on
  its normal completion or on a transfer of the class of `Error`, leaves in its cursor the actions
  `selectActs r.cls acts` of its registered occurrences `acts` (the step `SStep.ctl` takes).
* `closure_under_reason`: on runs of configurations, from such a closing item (`actions_order_run`,
  with its premises): the actions started for it are the bodies of the first `k` selected
  occurrences; the closing item keeps its reason and its continuation while it is there, its
  cursor is the rest of the selected occurrences; once it is removed, every selected occurrence
  has started. The prefix equation is the absence of replay; distinctness of the numbers and the
  selection of each started occurrence hold by construction of `selOcc`.
* `error_exit_path_run`: a transfer of the `Error` reason removes the activations it leaves in
  the order of `exitItems`, innermost first (`exit_path_run`, with its premises).
* `ordinary_completion_run`: the normal completion of an open activation closes it under
  `Ordinary` (`completion_path_run`).
* `prepStable`: the prepared alternative survives to the delivery: no step after the end of the
  edge writes a discriminant leaf of `P` (B5.1.3).

Not represented: occurrence identities across activations (the number is local to an activation;
the phantom identity of the activation distinguishes activations); the immediate preparation of
an occurrence (registration is the `defer` step of B2); that at most the next selected occurrence
is running at each level (the items above the closing item are not described by the statements
of B2 used here); the ends of B3 and units inside actions; termination and memory safety.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.ControlFlow

variable {I : OpInterface}

/-- The reason of a closure (B5.1.2, B5.1.3). -/
inductive Reason where
  | ordinary
  | error
deriving DecidableEq, Repr

/-- **The projection of the two reasons on the two exit classes of B2** (B5.6.1, B2.7.2). -/
def Reason.cls : Reason → ExitClass
  | .ordinary => .normal
  | .error => .error

/-- **The selection table** (B5.6.1): `defer` executes under both reasons; `errdefer` skips its
body under `Ordinary` and executes under `Error`. -/
theorem selection_table :
    (∀ r : Reason, DeferFilter.sel .always r.cls = true) ∧
    DeferFilter.sel .onError Reason.ordinary.cls = false ∧
    DeferFilter.sel .onError Reason.error.cls = true :=
  ⟨fun r => by cases r <;> rfl, rfl, rfl⟩

/-- The occurrences of a list of actions, numbered from `n` in the order of the list. -/
def occs : Nat → List (DeferFilter × SProg I) → List (Nat × DeferFilter × SProg I)
  | _, [] => []
  | n, fa :: l => (n, fa) :: occs (n + 1) l

/-- The occurrences selected by an exit class (B5.6.1, B5.6.2). -/
def selOcc (cls : ExitClass) (acts : List (DeferFilter × SProg I)) : List (Nat × DeferFilter × SProg I) :=
  (occs 0 acts).filter fun o => o.2.1.sel cls

theorem occs_sel (cls : ExitClass) : ∀ (n : Nat) (acts : List (DeferFilter × SProg I)),
    ((occs n acts).filter (fun o => o.2.1.sel cls)).map (·.2.2) = selectActs cls acts
  | _, [] => rfl
  | n, fa :: l => by
    have ih := occs_sel cls (n + 1) l
    unfold selectActs at ih ⊢
    cases h : fa.1.sel cls with
    | true =>
      rw [occs, List.filter_cons_of_pos (by exact h), List.filter_cons_of_pos (by exact h),
        List.map_cons, List.map_cons, ih]
    | false =>
      rw [occs, List.filter_cons_of_neg (by simp [h]), List.filter_cons_of_neg (by simp [h]), ih]

/-- **The bodies run are those of the selected occurrences, in order** (B5.6.1, B2.7.2). -/
theorem selectActs_occ (cls : ExitClass) (acts : List (DeferFilter × SProg I)) :
    selectActs cls acts = (selOcc cls acts).map (·.2.2) :=
  (occs_sel cls 0 acts).symm

theorem occs_ge : ∀ (n : Nat) (acts : List (DeferFilter × SProg I)),
    ∀ x ∈ (occs n acts).map (·.1), n ≤ x
  | _, [], _, h => nomatch h
  | n, _ :: l, x, h => by
    rw [occs, List.map_cons] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_refl _
    · exact Nat.le_of_succ_le (occs_ge (n + 1) l x h)

theorem occs_nodup : ∀ (n : Nat) (acts : List (DeferFilter × SProg I)),
    ((occs n acts).map (·.1)).Nodup
  | _, [] => List.nodup_nil
  | n, _ :: l => by
    rw [occs, List.map_cons]
    exact List.nodup_cons.2 ⟨fun h => Nat.not_succ_le_self n (occs_ge (n + 1) l n h),
      occs_nodup (n + 1) l⟩

/-- The numbers of the selected occurrences are distinct (B5.6.1). -/
theorem selOcc_nodup (cls : ExitClass) (acts : List (DeferFilter × SProg I)) :
    ((selOcc cls acts).map (·.1)).Nodup :=
  (List.Sublist.map _ List.filter_sublist).nodup (occs_nodup 0 acts)

/-- **The closing step of a normal completion selects under `Ordinary`** (B5.6.1, B5.6.2; B2.8.1,
`SThread.ctlStep`). -/
theorem ordinary_closing_step {th : SThread I} {kd : AKind} {acts : List (DeferFilter × SProg I)}
    {ι : Nat} {bd : SProg I} {k : List (SKont I)} (hf : th.focus = .ret)
    (hk : th.kont = .act kd acts ι bd :: k) :
    th.ctlStep = some ⟨th.focus, .closing kd (selectActs Reason.ordinary.cls acts) .done ι :: k,
      th.env, th.trapped, th.fresh⟩ := by
  unfold SThread.ctlStep; rw [hf]; dsimp only; rw [hk]; rfl

/-- **The closing step of a transfer of the class of `Error` selects under `Error`** (B5.6.1,
B5.6.2; B2.6.1, `SThread.ctlStep`): an activation other than the root left by the transfer. -/
theorem error_closing_step {th : SThread I} {t : Target} {kd : AKind}
    {acts : List (DeferFilter × SProg I)} {ι : Nat} {bd : SProg I} {k : List (SKont I)}
    (hf : th.focus = .xfer t Reason.error.cls) (hk : th.kont = .act kd acts ι bd :: k)
    (hkd : kd ≠ .root) :
    th.ctlStep = some ⟨.ret, .closing kd (selectActs Reason.error.cls acts)
      (.going t Reason.error.cls) ι :: k, th.env, th.trapped, th.fresh⟩ := by
  unfold SThread.ctlStep; rw [hf]; dsimp only; rw [hk]
  cases kd with
  | root => exact absurd rfl hkd
  | iter => rfl
  | block _ => rfl
  | unit _ => rfl

/-- **The closure under a reason** (B5.6.1, B5.6.2; B2.7.2, `actions_order_run`). From the start
of well-formed programs, let a reached configuration have the context `c` with a closing item of
identity `ι` whose cursor is `selectActs r.cls acts` (the cursor `ordinary_closing_step` and
`error_closing_step` produce from the registered occurrences `acts`). Along any run that follows,
whatever the steps of the other contexts, there is `k` such that: the actions started for `ι` are
the bodies of the first `k` selected occurrences (none is replayed); while the closing item is
there it keeps its kind, its continuation and what follows it (the reason does not change), and
its cursor is the bodies of the other selected occurrences; once it is removed, `k` is the number
of selected occurrences. The distinctness of the numbers and the selection of each started
occurrence hold by construction of `selOcc`. -/
theorem closure_under_reason {S : ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {kd : AKind} {res : ARes}
    {B J : List (SKont I)} {r : Reason} {acts : List (DeferFilter × SProg I)}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hk : th₀.kont = J ++ .closing kd (selectActs r.cls acts) res ι :: B)
    (hr : SRun S cfg tr cfg') :
    ∃ trc th k, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      startedOn ι th₀ trc = ((selOcc r.cls acts).take k).map (·.2.2) ∧
      (((selOcc r.cls acts).take k).map (·.1)).Nodup ∧
      (∀ o ∈ (selOcc r.cls acts).take k, o.2.1.sel r.cls = true) ∧
      ((∃ J', th.kont = J' ++ .closing kd (((selOcc r.cls acts).drop k).map (·.2.2)) res ι :: B) ∨
        (ι ∉ itemIds th.kont ∧ k = (selOcc r.cls acts).length)) := by
  obtain ⟨trc, th, hth', hrc, -, hcase⟩ := actions_order_run hst hr₀ hth hk hr
  rw [selectActs_occ] at hcase
  have hsel : ∀ o ∈ selOcc r.cls acts, o.2.1.sel r.cls = true := fun o ho => (List.mem_filter.1 ho).2
  have hnd := selOcc_nodup r.cls acts
  rcases hcase with ⟨J', rest, hk', hs⟩ | ⟨hn, hs⟩
  · refine ⟨trc, th, (startedOn ι th₀ trc).length, hth', hrc, ?_, ?_, ?_, .inl ⟨J', ?_⟩⟩
    · rw [List.map_take, ← hs, List.take_left' rfl]
    · exact (List.Sublist.map _ (List.take_sublist _ _)).nodup hnd
    · exact fun o ho => hsel o (List.mem_of_mem_take ho)
    · rw [hk', List.map_drop, ← hs, List.drop_left' rfl]
  · refine ⟨trc, th, (selOcc r.cls acts).length, hth', hrc, ?_, ?_, ?_, .inr ⟨hn, rfl⟩⟩
    · rw [List.take_length, hs]
    · rw [List.take_length]; exact hnd
    · exact fun o ho => hsel o (List.mem_of_mem_take ho)

/-- **The exit path under the `Error` reason** (B5.6.2; B2.6.1, `exit_path_run`): a local
propagation, a transfer of class `Reason.error.cls`, removes the items it leaves in the order of
`exitItems` (the reversed active suffix beyond the retained prefix): the items removed form a
prefix of it, all of it when the context has landed. -/
theorem error_exit_path_run {S : ScopeOps I} {c : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {t : Target}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hf : th₀.focus = .xfer t Reason.error.cls) (hr : SRun S cfg tr cfg')
    (hn : NoneBefore (fun cfg : SConfig I =>
      ∃ th, cfg.thr c = some th ∧ LandedOn t (kept t th₀.kont) th) tr) :
    ∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      ∃ pre rem, exitItems t th₀.kont = pre ++ rem ∧
        (labeledRemovals (exitItems t th₀.kont) th₀ trc).map (·.2) = pre ∧
        (∀ x ∈ pre, x ∉ itemsOf th.kont) ∧ (∀ x ∈ rem, x ∈ itemsOf th.kont) ∧
        ((∃ J Rest, th.kont = J ++ Rest ++ kept t th₀.kont ∧ itemsOf Rest = rem) ∨
          (rem = [] ∧ Landed t th₀.kont th)) := by
  obtain ⟨trc, th, hth', hrc, -, -, pre, rem, hsplit, hrm, -, hpre, hrem, hlast⟩ :=
    exit_path_run hst hr₀ hth hf hr hn
  refine ⟨trc, th, hth', hrc, pre, rem, hsplit, hrm, hpre, hrem, ?_⟩
  rcases hlast with ⟨J, Rest, hk, -, -, hR⟩ | hL
  · exact .inl ⟨J, Rest, hk, hR⟩
  · exact .inr hL

/-- **Normal completion under `Ordinary`** (B5.6.2; B2.8.1, `completion_path_run`): the normal
completion of an open activation closes it with the actions `Reason.ordinary` selects. -/
theorem ordinary_completion_run {S : ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {kd : AKind}
    {acts : List (DeferFilter × SProg I)} {bd : SProg I} {k : List (SKont I)}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hf : th₀.focus = .ret) (hk : th₀.kont = .act kd acts ι bd :: k) (hr : SRun S cfg tr cfg')
    (hn : NoneBefore (fun cfg : SConfig I =>
      ∃ th, cfg.thr c = some th ∧ ι ∉ itemIds th.kont) tr) :
    ∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      (trc = [] ∨ ∃ l th₁ trc', trc = (l, th₁) :: trc' ∧
        th₁.kont = .closing kd (selectActs Reason.ordinary.cls acts) .done ι :: k ∧
        ((∃ J rest, th.kont = J ++ .closing kd rest .done ι :: k ∧
            ∀ i ∈ itemIds J, th₀.fresh ≤ i) ∨ CompLanded kd ι k th)) := by
  obtain ⟨trc, th, hth', hrc, -, -, hcase⟩ := completion_path_run hst hr₀ hth hf hk hr hn
  exact ⟨trc, th, hth', hrc, hcase⟩

/-! ## The prepared alternative survives to the delivery (B5.1.3, B5.3.3) -/

/-- A step writing one of the leaves `ls`. -/
def writesAny (ls : List Nat) (x : AStep) : Bool :=
  match x.st.op with
  | .write _ ws => ws.any ls.contains
  | .writeShared _ ws => ws.any ls.contains
  | _ => false

/-- **The prepared alternative is determined once and survives** (B5.1.3, B5.3.3): after the end
of the edge begins (`Ern.ControlFlow.B5.isTail`), no step writes a discriminant leaf `ls` of `P`.
Not represented: transfers into `P` and indirect effects on it (B5.3.3 [O]). -/
def prepStable (ls : List Nat) (p : List AStep) : Bool :=
  !((p.dropWhile fun x => !isTail x).any (writesAny ls))

end Ern.ControlFlow.B5
