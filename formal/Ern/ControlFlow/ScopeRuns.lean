import Ern.ControlFlow.ScopeActions

/-!
# Structured control: the facts of a context along runs of configurations

Exploratory formalization of block B2 of the control flow design text, sections B2.5.1, B2.6.1,
B2.7.2 and B2.8.1, on any operation interface: the statements of `ScopeExitFacts` and
`ScopeActions`, on the run of one context, carried to runs of configurations from the start of
well-formed programs, whatever the steps of the other contexts in between (B1.3.8).

* `labeledRemovals`: the items a run removes, with the label of the step that removes them;
  `labeledRemovals_label`: the removal of an item `unit r` is the operation step of the context on
  `freeReq r` (B2.8.1 step 4).
* `srun_thr_nb`: the run of one context inside a run of configurations, with the states before the
  last one.
* `exit_path_run`, `completion_path_run`, `actions_order_run`, `iterations_run`: the statements
  on runs of configurations, from a start where every context runs a well-formed program.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Removals with their labels -/

/-- The items of `X` a run removes, step by step, each with the label of its step. -/
def labeledRemovals (X : List (AKind × Nat)) : SThread I → List (StepLabel I × SThread I) →
    List (StepLabel I × (AKind × Nat))
  | _, [] => []
  | th, (l, th₁) :: tr => (removedBy X th th₁).map (l, ·) ++ labeledRemovals X th₁ tr

theorem labeledRemovals_items (X : List (AKind × Nat)) :
    ∀ (th : SThread I) (tr : List (StepLabel I × SThread I)),
      (labeledRemovals X th tr).map (·.2) = removals X th tr
  | _, [] => rfl
  | th, (l, th₁) :: tr => by
    simp only [labeledRemovals, removals, List.map_append, List.map_map]
    rw [labeledRemovals_items X th₁ tr]
    congr 1
    exact List.map_id' _

/-- **The removal of a unit is its terminal request** (B2.8.1 step 4): along a run of a context,
every removed item `unit r` is removed by the operation step of the context on `freeReq r`. -/
theorem labeledRemovals_label {S : ScopeOps I} {c : Nat} {X : List (AKind × Nat)} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)}, TRun S c th tr th' →
      ∀ p ∈ labeledRemovals X th tr, ∀ r, p.2.1 = .unit r →
        ∃ o w, p.1 = .op c (S.freeReq r).1 o w
  | _, _, _, .nil, _, hp, _, _ => by cases hp
  | th, _, _, .cons (l := l) (th₁ := th₁) hs hr, p, hp, r, hu => by
    rcases List.mem_append.1 hp with hp | hp
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
      unfold removedBy at hx
      have hx' := (List.mem_filter.1 hx).2
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not] at hx'
      obtain ⟨-, res, k, -, hcase⟩ := tstep_items hs hx'.1 hx'.2
      rcases hcase with ⟨hnu, -⟩ | ⟨u, o, w, hu', hl, -⟩
      · exact absurd hu (hnu r)
      · simp only at hu
        rw [hu] at hu'; cases hu'
        exact ⟨o, w, hl⟩
    · exact labeledRemovals_label hr p hp r hu

/-! ## The run of a context inside a run of configurations -/

theorem NoneBefore.tail {σ : Type} {p : σ → Prop} {x : StepLabel I × σ}
    {tr : List (StepLabel I × σ)} (h : NoneBefore p (x :: tr)) : NoneBefore p tr := by
  cases tr with
  | nil => trivial
  | cons _ _ => exact h.2

/-- **The run of a context** (B1.3.8), with the states before the last one: if no configuration
of the run before the last one has `c` in a state `p`, no state of the run of `c` before its last
one is in `p`. -/
theorem srun_thr_nb {S : ScopeOps I} {c : Nat} {p : SThread I → Prop} :
    ∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)} {th : SThread I},
    SRun S cfg tr cfg' → cfg.thr c = some th →
    NoneBefore (fun cfg : SConfig I => ∃ th, cfg.thr c = some th ∧ p th) tr →
    ∃ trc th', cfg'.thr c = some th' ∧ TRun S c th trc th' ∧
      trc.map (·.1) = (tr.map (·.1)).filter (fun l => l.ctx == c) ∧ NoneBefore p trc
  | _, _, _, th, .nil, hth, _ => ⟨[], th, hth, .nil, rfl, trivial⟩
  | _, _, _, th, .cons (l := l) (cfg₁ := cfg₁) (tr := tr) hs hr, hth, hn => by
    obtain ⟨th₁, h₁, hc, hnc⟩ := sstep_thr hs hth
    obtain ⟨trc, th', h', hrun, hmap, hnb⟩ := srun_thr_nb hr h₁ hn.tail
    by_cases hl : l.ctx = c
    · refine ⟨(l, th₁) :: trc, th', h', .cons (hc hl) hrun, ?_, ?_⟩
      · have hb : (l.ctx == c) = true := beq_iff_eq.2 hl
        show l :: trc.map (·.1) = (l :: tr.map (·.1)).filter (fun l : StepLabel I => l.ctx == c)
        rw [List.filter_cons_of_pos (p := fun l : StepLabel I => l.ctx == c) (a := l) hb, hmap]
      · cases trc with
        | nil => trivial
        | cons y trc' =>
          refine ⟨fun hp => ?_, hnb⟩
          cases tr with
          | nil => cases hmap
          | cons z tr' => exact hn.1 ⟨th₁, h₁, hp⟩
    · rw [hnc hl] at hrun
      refine ⟨trc, th', h', hrun, ?_, hnb⟩
      have hb : ¬ (l.ctx == c) = true := fun h => hl (beq_iff_eq.1 h)
      show trc.map (·.1) = (l :: tr.map (·.1)).filter (fun l : StepLabel I => l.ctx == c)
      rw [List.filter_cons_of_neg (p := fun l : StepLabel I => l.ctx == c) (a := l) hb, hmap]

/-- The facts every context has at a configuration reached from the start of well-formed
programs: the forms of well-formedness (`forms_preserved`) and distinct identities below the next
one (`allIds_run`). -/
theorem reached_facts {S : ScopeOps I} {cfg₀ cfg : SConfig I}
    {tr₀ : List (StepLabel I × SConfig I)} (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg)
    {c : Nat} {th : SThread I} (hth : cfg.thr c = some th) : Forms WfP th ∧ IdsOk th := by
  refine ⟨allForms_run wfP_pred hr₀ (fun c th h => ?_) c th hth,
    allIds_run hr₀ (fun c th h => ?_) c th hth⟩
  · obtain ⟨p, hp, rfl⟩ := hst c th h
    exact forms_start hp
  · obtain ⟨p, -, rfl⟩ := hst c th h
    exact idsOk_start p

/-! ## The statements on runs of configurations -/

/-- **The exit path on runs of configurations** (B2.6.1, B2.8.1). From the start of well-formed
programs, let a reached configuration have the context `c` in front of a transfer `xfer t cls`
with the continuation `K`. Along any run that follows, whatever the steps of the other contexts,
up to the first configuration where `c` has landed: the run `trc` of `c` (its steps in the run,
in order) satisfies `exit_path`; the items of `exitItems t K` it removes are, in order, the prefix
`pre`; each removal of an item `unit r` is the operation step of `c` on `freeReq r`, so the roots
freed for exit items are `unitsOf pre`, all of `unitsOf (exitItems t K)` once `c` has landed. -/
theorem exit_path_run {S : ScopeOps I} {c : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {t : Target} {cls : ExitClass}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hf : th₀.focus = .xfer t cls) (hr : SRun S cfg tr cfg')
    (hn : NoneBefore (fun cfg : SConfig I =>
      ∃ th, cfg.thr c = some th ∧ LandedOn t (kept t th₀.kont) th) tr) :
    ∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      trc.map (·.1) = (tr.map (·.1)).filter (fun l => l.ctx == c) ∧
      (∃ L, th.kont = L ++ kept t th₀.kont) ∧
      ∃ pre rem, exitItems t th₀.kont = pre ++ rem ∧
        (labeledRemovals (exitItems t th₀.kont) th₀ trc).map (·.2) = pre ∧
        (∀ p ∈ labeledRemovals (exitItems t th₀.kont) th₀ trc, ∀ r, p.2.1 = .unit r →
          ∃ o w, p.1 = .op c (S.freeReq r).1 o w) ∧
        (∀ x ∈ pre, x ∉ itemsOf th.kont) ∧ (∀ x ∈ rem, x ∈ itemsOf th.kont) ∧
        ((∃ J Rest, th.kont = J ++ Rest ++ kept t th₀.kont ∧ (∀ i ∈ itemIds J, th₀.fresh ≤ i) ∧
            (∀ x ∈ itemsOf J, x ∉ exitItems t th₀.kont) ∧ itemsOf Rest = rem) ∨
          (rem = [] ∧ Landed t th₀.kont th)) := by
  obtain ⟨hF, hI⟩ := reached_facts hst hr₀ hth
  obtain ⟨trc, th, hth', hrc, hmap, hnb⟩ := srun_thr_nb hr hth hn
  obtain ⟨hsuf, pre, rem, hsplit, hrm, rest⟩ := exit_path hf hF hI hrc hnb
  exact ⟨trc, th, hth', hrc, hmap, hsuf, pre, rem, hsplit,
    by rw [labeledRemovals_items, hrm], labeledRemovals_label hrc, rest⟩

/-- **Normal completion on runs of configurations** (B2.8.1). From the start of well-formed
programs, let a reached configuration have the context `c` in front of the normal completion of an
open activation `act kd acts ι bd` on `k`. Along any run that follows, whatever the steps of the
other contexts, up to the first configuration where `ι` has left the continuation of `c`: the
first step of `c` closes the item with `selectActs normal acts`; then the item stays under
activations of identity at least the next identity at the start, or it is removed and `c` has
landed (`CompLanded`); the removal of an item `unit r` is the operation step of `c` on
`freeReq r`. -/
theorem completion_path_run {S : ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {kd : AKind}
    {acts : List (DeferFilter × SProg I)} {bd : SProg I} {k : List (SKont I)}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hf : th₀.focus = .ret) (hk : th₀.kont = .act kd acts ι bd :: k) (hr : SRun S cfg tr cfg')
    (hn : NoneBefore (fun cfg : SConfig I =>
      ∃ th, cfg.thr c = some th ∧ ι ∉ itemIds th.kont) tr) :
    ∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      trc.map (·.1) = (tr.map (·.1)).filter (fun l => l.ctx == c) ∧
      (∀ p ∈ labeledRemovals [(kd, ι)] th₀ trc, ∀ r, p.2.1 = .unit r →
        ∃ o w, p.1 = .op c (S.freeReq r).1 o w) ∧
      (trc = [] ∨ ∃ l th₁ trc', trc = (l, th₁) :: trc' ∧
        th₁.kont = .closing kd (selectActs .normal acts) .done ι :: k ∧
        ((∃ J rest, th.kont = J ++ .closing kd rest .done ι :: k ∧
            ∀ i ∈ itemIds J, th₀.fresh ≤ i) ∨ CompLanded kd ι k th)) := by
  obtain ⟨-, hI⟩ := reached_facts hst hr₀ hth
  obtain ⟨trc, th, hth', hrc, hmap, hnb⟩ := srun_thr_nb hr hth hn
  refine ⟨trc, th, hth', hrc, hmap, labeledRemovals_label hrc, ?_⟩
  cases hrc with
  | nil => exact .inl rfl
  | @cons _ th₁ _ l trc' h₁ hr' =>
    exact .inr ⟨l, th₁, trc', rfl, completion_path hf hk hI h₁ hr' hnb.tail⟩

/-- **Order and filter of the actions on runs of configurations** (B2.7.2). From the start of
well-formed programs, let a reached configuration have the context `c` with an activation of
identity `ι` that has entered its closing with the actions `selectActs cls acts`. Along any run
that follows, whatever the steps of the other contexts, the actions started for `ι` by the run of
`c` are a prefix of `selectActs cls acts`, all of it once the activation is removed. -/
theorem actions_order_run {S : ScopeOps I} {c ι : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {kd : AKind} {res : ARes}
    {B J : List (SKont I)} {cls : ExitClass} {acts : List (DeferFilter × SProg I)}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hk : th₀.kont = J ++ .closing kd (selectActs cls acts) res ι :: B) (hr : SRun S cfg tr cfg') :
    ∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      trc.map (·.1) = (tr.map (·.1)).filter (fun l => l.ctx == c) ∧
      ((∃ J' rest, th.kont = J' ++ .closing kd rest res ι :: B ∧
          startedOn ι th₀ trc ++ rest = selectActs cls acts) ∨
        (ι ∉ itemIds th.kont ∧ startedOn ι th₀ trc = selectActs cls acts)) := by
  obtain ⟨-, hI⟩ := reached_facts hst hr₀ hth
  obtain ⟨trc, th, hth', hrc, hmap⟩ := srun_thr hr hth
  exact ⟨trc, th, hth', hrc, hmap, actions_order hI hk hrc⟩

/-- **Iterations on runs of configurations** (B2.5.1). From the start of well-formed programs, let
a reached configuration have the context `c` in front of `loop b` with the continuation `K₀`.
Along any run that follows, whatever the steps of the other contexts, up to the first
configuration where the continuation of `c` is `K₀` again: the first step of `c` starts the first
iteration on `act iter [] :: loop b :: K₀`; then `iterations` holds of the run of `c`. -/
theorem iterations_run {S : ScopeOps I} {c : Nat} {cfg₀ cfg cfg' : SConfig I}
    {tr₀ tr : List (StepLabel I × SConfig I)} {th₀ : SThread I} {b : SProg I}
    (hst : cfg₀.StartsWf) (hr₀ : SRun S cfg₀ tr₀ cfg) (hth : cfg.thr c = some th₀)
    (hf : th₀.focus = .run (.loop b)) (hr : SRun S cfg tr cfg')
    (hn : NoneBefore (fun cfg : SConfig I =>
      ∃ th, cfg.thr c = some th ∧ th.kont = th₀.kont) tr) :
    ∃ trc th, cfg'.thr c = some th ∧ TRun S c th₀ trc th ∧
      trc.map (·.1) = (tr.map (·.1)).filter (fun l => l.ctx == c) ∧
      (trc = [] ∨ ∃ l th₁ trc', trc = (l, th₁) :: trc' ∧
        th₁.focus = .run b ∧ th₁.kont = .act .iter [] th₀.fresh b :: .loop b :: th₀.kont ∧
        (LoopAt b th₀.kont th₀.fresh th ∨ th.kont = th₀.kont) ∧
        ∀ {l' : StepLabel I} {th' : SThread I}, TStep S c th l' th' →
          LoopAt b th₀.kont th₀.fresh th →
          LoopAt b th₀.kont th₀.fresh th' ∨ th'.kont = th₀.kont ∨
          (th'.focus = .run b ∧ th'.kont = .act .iter [] th.fresh b :: .loop b :: th₀.kont ∧
            ∀ x ∈ (l, th₁) :: trc', ∀ i ∈ itemIds x.2.kont, i ∉ itemIds th₀.kont →
              i ∉ itemIds th'.kont)) := by
  obtain ⟨-, hI⟩ := reached_facts hst hr₀ hth
  obtain ⟨trc, th, hth', hrc, hmap, hnb⟩ := srun_thr_nb hr hth hn
  refine ⟨trc, th, hth', hrc, hmap, ?_⟩
  cases hrc with
  | nil => exact .inl rfl
  | @cons _ th₁ _ l trc' h₁ hr' =>
    exact .inr ⟨l, th₁, trc', rfl, iterations hf hI h₁ hr' hnb.tail⟩

end Ern.ControlFlow
