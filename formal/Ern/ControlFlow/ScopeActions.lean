import Ern.ControlFlow.ScopeExitFacts

/-!
# Structured control: order of the deferred actions, iterations, normal completion

Exploratory formalization of block B2 of the control flow design text, sections B2.5.1, B2.7.2 and
B2.8.1, on any operation interface.

* `startOf`, `startedOn`: the bodies of the actions a run starts for the activation of a given
  phantom identity.
* `actions_order`: from the state where an activation enters its closing, the actions started for
  it are a prefix of the selected actions, all of them once it is removed (B2.7.2).
* `loop_step`, `iteration_start`: the continuation at the entry of a loop stays under it; each new
  iteration starts on it alone (B2.5.1).
* `completion_path`: the normal completion in front of an open activation removes that activation
  alone, at the top, after the activations its actions stack (B2.8.1).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- The body of the action a control state starts for the activation of identity `ι`: the first
action left, when it is in front of the closing of that activation (B2.7.2). -/
def startOf (ι : Nat) (th : SThread I) : List (SProg I) :=
  match th.focus, th.kont with
  | .ret, .closing _ (a :: _) _ id :: _ => if id = ι then [a] else []
  | _, _ => []

/-- The bodies of the actions a run started from `th` starts for the activation of identity `ι`,
in order. -/
def startedOn (ι : Nat) : SThread I → List (StepLabel I × SThread I) → List (SProg I)
  | _, [] => []
  | th, (_, th₁) :: tr => startOf ι th ++ startedOn ι th₁ tr

theorem startOf_cases (ι : Nat) (th : SThread I) :
    startOf ι th = [] ∨ ∃ a kd rest res k, startOf ι th = [a] ∧ th.focus = .ret ∧
      th.kont = .closing kd (a :: rest) res ι :: k := by
  obtain ⟨focus, kont, env, trapped, fresh⟩ := th
  cases focus with
  | run _ => exact .inl rfl
  | xfer _ _ => exact .inl rfl
  | ret =>
    cases kont with
    | nil => exact .inl rfl
    | cons x k =>
      cases x with
      | seq _ => exact .inl rfl
      | loop _ => exact .inl rfl
      | act _ _ _ _ => exact .inl rfl
      | closing kd rest res id =>
        cases rest with
        | nil => exact .inl rfl
        | cons a rest =>
          by_cases h : id = ι
          · subst h
            exact .inr ⟨a, kd, rest, res, k, by simp only [startOf, ↓reduceIte], rfl, rfl⟩
          · exact .inl (by simp only [startOf, h, ↓reduceIte])

theorem startOf_of {ι : Nat} {th : SThread I} {kd : AKind} {a : SProg I}
    {rest : List (SProg I)} {res : ARes} {k : List (SKont I)} (hf : th.focus = .ret)
    (hk : th.kont = .closing kd (a :: rest) res ι :: k) : startOf ι th = [a] := by
  unfold startOf; rw [hf, hk]; simp only [↓reduceIte]

/-- An identity absent from the continuation and below the next one never comes back, and no
action is started for it. -/
theorem gone_run {S : ScopeOps I} {c ι : Nat} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)}, TRun S c th tr th' →
      IdsOk th → ι < th.fresh → ι ∉ itemIds th.kont →
      ι ∉ itemIds th'.kont ∧ startedOn ι th tr = []
  | _, _, _, .nil, _, _, hn => ⟨hn, rfl⟩
  | th, _, _, .cons (th₁ := th₁) h hr, hI, hlt, hn => by
    obtain ⟨hI₁, hle, hnew⟩ := idsOk_step h hI
    have hn₁ : ι ∉ itemIds th₁.kont := by
      intro hm
      rcases hnew ι hm with hm | hm
      · exact hn hm
      · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlt hm)
    obtain ⟨hn', hs⟩ := gone_run hr hI₁ (Nat.lt_of_lt_of_le hlt hle) hn₁
    refine ⟨hn', ?_⟩
    show startOf ι th ++ startedOn ι th₁ _ = []
    rw [hs, List.append_nil]
    rcases startOf_cases ι th with h0 | ⟨a, kd, rest, res, k, -, -, hk⟩
    · exact h0
    · exact absurd (by rw [hk, itemIds_closing]; exact List.mem_cons_self ..) hn

theorem ids_split_nodup {J : List (SKont I)} {R : SKont I} {B : List (SKont I)} {ι : Nat}
    (hd : (itemIds (J ++ R :: B)).Nodup) (hR : R.idOf.map (·.2) = some ι) :
    ι ∉ itemIds J ∧ ι ∉ itemIds B := by
  have hRi : itemIds (R :: B) = ι :: itemIds B := by
    cases R with
    | seq _ => cases hR
    | loop _ => cases hR
    | act _ _ _ _ => cases hR; rfl
    | closing _ _ _ _ => cases hR; rfl
  rw [itemIds_append, hRi] at hd
  refine ⟨fun hJ => (List.nodup_append.1 hd).2.2 _ hJ _ (List.mem_cons_self ..) rfl, fun hB => ?_⟩
  exact (List.nodup_cons.1 (List.nodup_append.1 hd).2.1).1 hB

/-- The invariant of an activation being closed: the actions started for it and those left make
up the actions it was closed with. -/
theorem actions_run {S : ScopeOps I} {c ι : Nat} {kd : AKind} {res : ARes}
    {B : List (SKont I)} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)} {J : List (SKont I)}
      {rest : List (SProg I)}, TRun S c th tr th' → IdsOk th →
      th.kont = J ++ .closing kd rest res ι :: B →
      (∃ J' rest', th'.kont = J' ++ .closing kd rest' res ι :: B ∧
          startedOn ι th tr ++ rest' = rest) ∨
        (ι ∉ itemIds th'.kont ∧ startedOn ι th tr = rest)
  | _, _, _, J, rest, .nil, _, hk => .inl ⟨J, rest, hk, rfl⟩
  | th, _, _, J, rest, .cons (l := l) (th₁ := th₁) (tr := tr) h hr, hI, hk => by
    obtain ⟨hI₁, -, -⟩ := idsOk_step h hI
    have hιJ : ι ∉ itemIds J := (ids_split_nodup (by rw [← hk]; exact hI.1) rfl).1
    have hιB : ι ∉ itemIds B := (ids_split_nodup (by rw [← hk]; exact hI.1) rfl).2
    have hιlt : ι < th.fresh := by
      apply hI.2; rw [hk, itemIds_append, itemIds_closing]
      exact List.mem_append_right _ (List.mem_cons_self ..)
    rw [show startedOn ι th ((l, th₁) :: tr) = startOf ι th ++ startedOn ι th₁ tr from rfl]
    rcases startOf_cases ι th with h0 | ⟨a, kd', rest₀, res', k, h0, hf, hk'⟩
    · rw [h0, List.nil_append]
      cases tstep_frame h hk ⟨_, rfl⟩ with
      | keep J' hk₁ _ => exact actions_run hr hI₁ hk₁
      | reg _ hR _ => cases hR
      | close _ hR _ => cases hR
      | start hJ hf hR _ _ =>
        subst hJ; cases hR
        rw [startOf_of hf (by rw [hk]; rfl)] at h0; cases h0
      | remove hJ hf hR =>
        subst hJ; cases hR
        have hn₁ : ι ∉ itemIds th₁.kont := by
          intro hm
          rcases closing_end_ids h hf (by rw [hk]; rfl) ι hm with hm | hm
          · exact hιB hm
          · exact Nat.lt_irrefl _ (by rw [← hm] at hιlt; exact hιlt)
        have hlt₁ : ι < th₁.fresh :=
          Nat.lt_of_lt_of_le hιlt (idsOk_step h hI).2.1
        obtain ⟨hn', hs⟩ := gone_run hr hI₁ hlt₁ hn₁
        exact .inr ⟨hn', hs⟩
    · rw [h0]
      -- the action starts at the top, so `J` is empty
      have hJ : J = [] := by
        cases J with
        | nil => rfl
        | cons x J₁ =>
          exfalso; apply hιJ
          rw [hk] at hk'
          injection hk' with hx _
          rw [hx, itemIds_closing]; exact List.mem_cons_self ..
      subst hJ
      rw [hk] at hk'
      injection hk' with hx hkB
      injection hx with hkd hrest hres
      subst hkd hres hkB
      subst hrest
      obtain ⟨-, hk₁, -⟩ := tstep_closing_start h hf hk
      rcases actions_run (J := [.act .root [] th.fresh a]) hr hI₁ hk₁ with
        ⟨J', rest', hk', hs⟩ | ⟨hn, hs⟩
      · exact .inl ⟨J', rest', hk', by rw [List.singleton_append, List.cons_append, hs]⟩
      · exact .inr ⟨hn, by rw [List.singleton_append, hs]⟩

/-- **Order and filter of the actions** (B2.7.2). From the state where an activation of identity
`ι`, with distinct identities, has entered its closing with the class `cls` (by `CtlShape.retAct`
or `CtlShape.xferAct`, its actions left are `selectActs cls acts`), along any run: as long as the
activation is there, the bodies of the actions started for it, followed by those left, are
`selectActs cls acts`; once it is removed, they are all of `selectActs cls acts`. So the actions
started are a prefix of `selectActs cls acts`, equal to it when the activation is removed; none is
started twice, and none outside `selectActs cls acts`. -/
theorem actions_order {S : ScopeOps I} {c ι : Nat} {kd : AKind} {res : ARes}
    {B J : List (SKont I)} {cls : ExitClass} {acts : List (DeferFilter × SProg I)}
    {th₀ th : SThread I} {tr : List (StepLabel I × SThread I)} (hI : IdsOk th₀)
    (hk : th₀.kont = J ++ .closing kd (selectActs cls acts) res ι :: B)
    (hr : TRun S c th₀ tr th) :
    (∃ J' rest, th.kont = J' ++ .closing kd rest res ι :: B ∧
        startedOn ι th₀ tr ++ rest = selectActs cls acts) ∨
      (ι ∉ itemIds th.kont ∧ startedOn ι th₀ tr = selectActs cls acts) :=
  actions_run hr hI hk

/-! ## Iterations -/

/-- The state of a loop entered on the continuation `K₀` with the next identity `f₀`, before it is
left (B2.5.1): an iteration item `R` right above the loop and `K₀`, with the activations stacked
above it, all of identity at least `f₀`. -/
def LoopAt (b : SProg I) (K₀ : List (SKont I)) (f₀ : Nat) (th : SThread I) : Prop :=
  ∃ J R id, th.kont = J ++ R :: .loop b :: K₀ ∧ R.idOf = some (.iter, id) ∧ f₀ ≤ id ∧
    ∀ i ∈ itemIds J, f₀ ≤ i

/-- **Entry of a loop** (B2.5.1): the step from `run (loop b)` with the continuation `K₀` starts
the first iteration on `act iter [] :: loop b :: K₀`. -/
theorem loop_entry {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {b : SProg I} (hf : th.focus = .run (.loop b)) (h : TStep S c th l th') :
    th'.focus = .run b ∧ th'.kont = .act .iter [] th.fresh b :: .loop b :: th.kont ∧
      LoopAt b th.kont th.fresh th' := by
  have hc : CtlShape th th' := by
    cases h with
    | ctl _ hc => exact ctlStep_shape hc
    | op _ _ v st hh =>
      have hs := sokStep_shape hh v st
      generalize th.okStep S v st = th₁ at hs ⊢
      cases hs with
      | op h _ => rw [hf] at h; cases h
      | scope h _ => rw [hf] at h; cases h
      | free h _ _ => rw [hf] at h; cases h
    | fail _ hh =>
      rcases (head_handler hh).2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> rw [hf] at h <;> cases h
  cases hc with
  | loop h0 =>
    rw [hf] at h0; cases h0
    exact ⟨rfl, rfl, [], _, _, rfl, rfl, Nat.le_refl _, fun _ h => (by cases h)⟩
  | skip h0 => rw [hf] at h0; cases h0
  | seq h0 => rw [hf] at h0; cases h0
  | ite h0 => rw [hf] at h0; cases h0
  | xfer h0 => rw [hf] at h0; cases h0
  | block h0 => rw [hf] at h0; cases h0
  | defer h0 _ => rw [hf] at h0; cases h0
  | retSeq h0 _ => rw [hf] at h0; cases h0
  | retAct h0 _ => rw [hf] at h0; cases h0
  | retStart h0 _ => rw [hf] at h0; cases h0
  | retEnd h0 _ _ _ => rw [hf] at h0; cases h0
  | xferSeq h0 _ => rw [hf] at h0; cases h0
  | xferAct h0 _ _ => rw [hf] at h0; cases h0

/-- **One step inside a loop** (B2.5.1): the current iteration item stays, right above the loop and
`K₀`; or it is removed and a new iteration starts on `act iter [] :: loop b :: K₀` alone, with the
next identity; or the loop is left, and the continuation is `K₀`. -/
theorem loop_step {S : ScopeOps I} {c : Nat} {b : SProg I} {K₀ : List (SKont I)} {f₀ : Nat}
    {th th' : SThread I} {l : StepLabel I} {J : List (SKont I)} {R : SKont I} {id : Nat}
    (hk : th.kont = J ++ R :: .loop b :: K₀) (hR : R.idOf = some (.iter, id))
    (hJ : ∀ i ∈ itemIds J, f₀ ≤ i) (hf₀ : f₀ ≤ th.fresh) (h : TStep S c th l th') :
    (∃ J' R', th'.kont = J' ++ R' :: .loop b :: K₀ ∧ R'.idOf = some (.iter, id) ∧
        ∀ i ∈ itemIds J', f₀ ≤ i) ∨
      (th'.focus = .run b ∧ th'.kont = .act .iter [] th.fresh b :: .loop b :: K₀) ∨
      th'.kont = K₀ := by
  cases tstep_frame h hk ⟨_, hR⟩ with
  | keep J' hk' hid' =>
    refine .inl ⟨J', R, hk', hR, fun i hi => ?_⟩
    rcases hid' i hi with hi | rfl
    · exact hJ i hi
    · exact hf₀
  | reg _ hR' hk' => subst hR'; exact .inl ⟨J, _, hk', hR, hJ⟩
  | close _ hR' hk' =>
    subst hR'; cases hR
    exact .inl ⟨[], _, hk', rfl, fun _ h => (by cases h)⟩
  | start _ _ hR' _ hk' =>
    subst hR'; cases hR
    refine .inl ⟨[.act .root [] th.fresh _], _, hk', rfl, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hf₀
    · cases hi
  | remove hJ0 hf hR' =>
    subst hJ0 hR'; cases hR
    rcases tstep_closing_end h hf hk with ⟨_, hres⟩ | ⟨u, hu, _⟩
    · cases hres with
      | doneIter => exact .inr (.inl ⟨rfl, rfl⟩)
      | next => exact .inr (.inl ⟨rfl, rfl⟩)
      | brk => exact .inr (.inr rfl)
      | named => exact .inr (.inr rfl)
      | doneOther hne => exact absurd rfl hne
    · cases hu

/-- The loop state is kept by a step, unless the loop is left. -/
theorem loopAt_step {S : ScopeOps I} {c : Nat} {b : SProg I} {K₀ : List (SKont I)} {f₀ : Nat}
    {th th' : SThread I} {l : StepLabel I} (hL : LoopAt b K₀ f₀ th) (hf₀ : f₀ ≤ th.fresh)
    (h : TStep S c th l th') : LoopAt b K₀ f₀ th' ∨ th'.kont = K₀ := by
  obtain ⟨J, R, id, hk, hR, hid, hJ⟩ := hL
  rcases loop_step hk hR hJ hf₀ h with ⟨J', R', hk', hR', hJ'⟩ | ⟨-, hk'⟩ | hk'
  · exact .inl ⟨J', R', id, hk', hR', hid, hJ'⟩
  · exact .inl ⟨[], _, _, hk', rfl, hf₀, fun _ h => (by cases h)⟩
  · exact .inr hk'

/-- Along a run inside a loop, up to the first state where it is left, the loop state holds. -/
theorem loopAt_run {S : ScopeOps I} {c : Nat} {b : SProg I} {K₀ : List (SKont I)} {f₀ : Nat} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)}, TRun S c th tr th' →
      LoopAt b K₀ f₀ th → f₀ ≤ th.fresh → NoneBefore (fun th => th.kont = K₀) tr →
      LoopAt b K₀ f₀ th' ∨ th'.kont = K₀
  | _, _, _, .nil, hL, _, _ => .inl hL
  | th, _, _, .cons (th₁ := th₁) (tr := tr) h hr, hL, hf₀, hn => by
    have hf₁ : f₀ ≤ th₁.fresh := Nat.le_trans hf₀ (TRun.fresh_le (.cons h .nil))
    rcases loopAt_step hL hf₀ h with hL₁ | hk₁
    · exact loopAt_run hr hL₁ hf₁ (by cases tr with | nil => trivial | cons _ _ => exact hn.2)
    · cases tr with
      | nil => cases hr; exact .inr hk₁
      | cons _ _ => exact absurd hk₁ hn.1

/-- Every state of a run has distinct identities, all below the next identity at the end. -/
theorem trun_states_ids {S : ScopeOps I} {c : Nat} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)}, TRun S c th tr th' →
      IdsOk th → ∀ x ∈ tr, ∀ i ∈ itemIds x.2.kont, i < th'.fresh
  | _, _, _, .nil, _, _, hx, _, _ => by cases hx
  | _, _, _, .cons (th₁ := th₁) hs hr, h, x, hx, i, hi => by
    obtain ⟨h₁, -, -⟩ := idsOk_step hs h
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.lt_of_lt_of_le (h₁.2 i hi) (idsOk_trun hr h₁).2.1
    · exact trun_states_ids hr h₁ x hx i hi

/-- **Iterations** (B2.5.1). From `run (loop b)` with the continuation `K₀` and distinct
identities below the next one `f₀`, the first step starts the first iteration on
`act iter [] :: loop b :: K₀`. Along any run that follows, up to the first state where the loop is
left (its continuation is `K₀` again), the current iteration item stays right above the loop and
`K₀` (`LoopAt`). From such a state, the next step keeps it, or is left, or starts a new
iteration: its continuation is then `act iter [] :: loop b :: K₀`, with `K₀` the continuation at
the entry of the loop, and no item created during the run, in an earlier iteration, is in it. -/
theorem iterations {S : ScopeOps I} {c : Nat} {b : SProg I} {th₀ th₁ th : SThread I}
    {l : StepLabel I} {tr : List (StepLabel I × SThread I)} (hf : th₀.focus = .run (.loop b))
    (hI : IdsOk th₀) (h₁ : TStep S c th₀ l th₁) (hr : TRun S c th₁ tr th)
    (hn : NoneBefore (fun th => th.kont = th₀.kont) tr) :
    th₁.focus = .run b ∧ th₁.kont = .act .iter [] th₀.fresh b :: .loop b :: th₀.kont ∧
      (LoopAt b th₀.kont th₀.fresh th ∨ th.kont = th₀.kont) ∧
      ∀ {l' : StepLabel I} {th' : SThread I}, TStep S c th l' th' → LoopAt b th₀.kont th₀.fresh th →
        LoopAt b th₀.kont th₀.fresh th' ∨ th'.kont = th₀.kont ∨
        (th'.focus = .run b ∧ th'.kont = .act .iter [] th.fresh b :: .loop b :: th₀.kont ∧
          ∀ x ∈ (l, th₁) :: tr, ∀ i ∈ itemIds x.2.kont, i ∉ itemIds th₀.kont →
            i ∉ itemIds th'.kont) := by
  obtain ⟨hf₁, hk₁, hL₁⟩ := loop_entry hf h₁
  have hrun : TRun S c th₀ ((l, th₁) :: tr) th := .cons h₁ hr
  have hfr : th₀.fresh ≤ th₁.fresh := TRun.fresh_le (.cons h₁ .nil)
  refine ⟨hf₁, hk₁, loopAt_run hr hL₁ hfr hn, fun {l' th'} h' hL => ?_⟩
  have hf₀ : th₀.fresh ≤ th.fresh := TRun.fresh_le hrun
  obtain ⟨J, R, id, hk, hR, hid, hJ⟩ := hL
  rcases loop_step hk hR hJ hf₀ h' with ⟨J', R', hk', hR', hJ'⟩ | ⟨hfb, hk'⟩ | hk'
  · exact .inl ⟨J', R', id, hk', hR', hid, hJ'⟩
  · refine .inr (.inr ⟨hfb, hk', fun x hx i hi hni hi' => ?_⟩)
    rw [hk', itemIds_act, itemIds_loop] at hi'
    rcases List.mem_cons.1 hi' with rfl | hi'
    · exact Nat.lt_irrefl _ (trun_states_ids hrun hI x hx _ hi)
    · exact hni hi'
  · exact .inr (.inl hk')

/-! ## Normal completion -/

/-- The state right after the removal of an activation of kind `kd`, of identity `ι`, completed
normally in front of `k` (B2.8.1): a completion on `k`, or for an iteration the next iteration of
the loop at the top of `k`. -/
def CompLanded (kd : AKind) (ι : Nat) (k : List (SKont I)) (th : SThread I) : Prop :=
  ι ∉ itemIds th.kont ∧
    ((kd ≠ .iter → th.focus = .ret ∧ th.kont = k) ∧
      (kd = .iter → ∃ b k' f, k = .loop b :: k' ∧ th.focus = .run b ∧
        th.kont = .act .iter [] f b :: k))

/-- One step of the closing of an activation completed normally: it stays, under activations of
identity at least `f₀`, or it is removed and the control state has landed. -/
theorem completion_step {S : ScopeOps I} {c ι f₀ : Nat} {kd : AKind} {k J : List (SKont I)}
    {rest : List (SProg I)} {th th' : SThread I} {l : StepLabel I}
    (hk : th.kont = J ++ .closing kd rest .done ι :: k) (hJ : ∀ i ∈ itemIds J, f₀ ≤ i)
    (hI : IdsOk th) (hf₀ : f₀ ≤ th.fresh) (h : TStep S c th l th') :
    (∃ J' rest', th'.kont = J' ++ .closing kd rest' .done ι :: k ∧ ∀ i ∈ itemIds J', f₀ ≤ i) ∨
      CompLanded kd ι k th' := by
  have hιB : ι ∉ itemIds k := (ids_split_nodup (by rw [← hk]; exact hI.1) rfl).2
  have hιlt : ι < th.fresh := by
    apply hI.2; rw [hk, itemIds_append, itemIds_closing]
    exact List.mem_append_right _ (List.mem_cons_self ..)
  cases tstep_frame h hk ⟨_, rfl⟩ with
  | keep J' hk' hid =>
    refine .inl ⟨J', rest, hk', fun i hi => ?_⟩
    rcases hid i hi with hi | rfl
    · exact hJ i hi
    · exact hf₀
  | reg _ hR _ => cases hR
  | close _ hR _ => cases hR
  | start _ _ hR _ hk' =>
    cases hR
    refine .inl ⟨[.act .root [] th.fresh _], _, hk', fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hf₀
    · cases hi
  | remove hJ0 hf hR =>
    subst hJ0; cases hR
    have hgone : ι ∉ itemIds th'.kont := by
      intro hm
      rcases closing_end_ids h hf hk ι hm with hm | hm
      · exact hιB hm
      · exact Nat.lt_irrefl _ (by rw [← hm] at hιlt; exact hιlt)
    refine .inr ⟨hgone, ?_⟩
    rcases tstep_closing_end h hf hk with ⟨_, hres⟩ | ⟨u, rfl, rfl⟩
    · cases hres with
      | doneIter => exact ⟨fun h => absurd rfl h, fun _ => ⟨_, _, _, rfl, rfl, rfl⟩⟩
      | doneOther hne => exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => absurd h hne⟩
    · exact ⟨fun _ => ⟨rfl, rfl⟩, fun h => by cases h⟩

/-- The step in front of the normal completion of an open activation closes it with the actions
of the class `normal` (B2.7.2, B2.8.1). -/
theorem tstep_ret_act {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {kd : AKind} {acts : List (DeferFilter × SProg I)} {ι : Nat} {bd : SProg I}
    {k : List (SKont I)} (h : TStep S c th l th') (hf : th.focus = .ret)
    (hk : th.kont = .act kd acts ι bd :: k) :
    th' = { th with kont := .closing kd (selectActs .normal acts) .done ι :: k } := by
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | retAct _ hk₀ => rw [hk] at hk₀; cases hk₀; rfl
    | skip h0 => rw [hf] at h0; cases h0
    | seq h0 => rw [hf] at h0; cases h0
    | ite h0 => rw [hf] at h0; cases h0
    | xfer h0 => rw [hf] at h0; cases h0
    | block h0 => rw [hf] at h0; cases h0
    | loop h0 => rw [hf] at h0; cases h0
    | defer h0 _ => rw [hf] at h0; cases h0
    | retSeq _ hk₀ => rw [hk] at hk₀; cases hk₀
    | retStart _ hk₀ => rw [hk] at hk₀; cases hk₀
    | retEnd _ hk₀ _ _ => rw [hk] at hk₀; cases hk₀
    | xferSeq h0 _ => rw [hf] at h0; cases h0
    | xferAct h0 _ _ => rw [hf] at h0; cases h0
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₂ at hs ⊢
    cases hs with
    | op h0 _ => rw [hf] at h0; cases h0
    | scope h0 _ => rw [hf] at h0; cases h0
    | free _ hk₀ _ => rw [hk] at hk₀; cases hk₀
  | fail _ hh =>
    rcases (head_handler hh).2 with ⟨_, _, _, h0, _⟩ | ⟨_, _, _, h0, _⟩ <;> rw [hf] at h0 <;>
      cases h0

/-- Along a run, up to the first state where `ι` has left the continuation, the closing of `ι`
stays, under activations of identity at least `f₀`. -/
theorem completion_run {S : ScopeOps I} {c ι f₀ : Nat} {kd : AKind} {k : List (SKont I)} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)} {J : List (SKont I)}
      {rest : List (SProg I)}, TRun S c th tr th' →
      th.kont = J ++ .closing kd rest .done ι :: k → (∀ i ∈ itemIds J, f₀ ≤ i) → IdsOk th →
      f₀ ≤ th.fresh → NoneBefore (fun th => ι ∉ itemIds th.kont) tr →
      (∃ J' rest', th'.kont = J' ++ .closing kd rest' .done ι :: k ∧ ∀ i ∈ itemIds J', f₀ ≤ i) ∨
        CompLanded kd ι k th'
  | _, _, _, J, rest, .nil, hk, hJ, _, _, _ => .inl ⟨J, rest, hk, hJ⟩
  | th, _, _, _, _, .cons (th₁ := th₁) (tr := tr) h hr, hk, hJ, hI, hf₀, hn => by
    obtain ⟨hI₁, hle, -⟩ := idsOk_step h hI
    rcases completion_step hk hJ hI hf₀ h with ⟨J₁, rest₁, hk₁, hJ₁⟩ | hL
    · exact completion_run hr hk₁ hJ₁ hI₁ (Nat.le_trans hf₀ hle)
        (by cases tr with | nil => trivial | cons _ _ => exact hn.2)
    · cases tr with
      | nil => cases hr; exact .inr hL
      | cons _ _ => exact absurd hL.1 hn.1

/-- **Normal completion, reduced to its item** (B2.8.1). Let a control state be in front of the
normal completion of an open activation `act kd acts ι bd` on `k`, with distinct identities below
its next identity `f₀`. Its step closes the item with `selectActs normal acts`. Along any run that
follows, up to the first state where `ι` has left the continuation, `k` stays a suffix of the
continuation, and the item is there, under activations stacked by the bodies of its actions, all
of identity at least `f₀`; it is removed only at the top (`Frame.remove`), by the terminal request
of its unit if it is a unit (`unit_item_removed`); right after its removal the control state has
landed: a completion on `k`, or the next iteration for an iteration item (`CompLanded`). -/
theorem completion_path {S : ScopeOps I} {c ι : Nat} {kd : AKind}
    {acts : List (DeferFilter × SProg I)} {bd : SProg I} {k : List (SKont I)}
    {th₀ th₁ th : SThread I} {l : StepLabel I} {tr : List (StepLabel I × SThread I)}
    (hf : th₀.focus = .ret) (hk : th₀.kont = .act kd acts ι bd :: k) (hI : IdsOk th₀)
    (h₁ : TStep S c th₀ l th₁) (hr : TRun S c th₁ tr th)
    (hn : NoneBefore (fun th => ι ∉ itemIds th.kont) tr) :
    th₁.kont = .closing kd (selectActs .normal acts) .done ι :: k ∧
      ((∃ J rest, th.kont = J ++ .closing kd rest .done ι :: k ∧
          ∀ i ∈ itemIds J, th₀.fresh ≤ i) ∨ CompLanded kd ι k th) := by
  have he := tstep_ret_act h₁ hf hk
  obtain ⟨hI₁, hle, -⟩ := idsOk_step h₁ hI
  subst he
  exact ⟨rfl, completion_run (J := []) hr rfl (fun _ h => (by cases h)) hI₁ hle hn⟩

end Ern.ControlFlow
