import Ern.ControlFlow.Propagation

/-!
# Evaluation model: reordering and commutation of steps

Exploratory formalization of the design text of the evaluation model, section B1.4.1.4, with
B1.1.7. The design text is not normative; the frozen specifications prevail.

* `LRunOf`, `Reord`, `reorder_run` (B1.4.1.4): for every labelled transition system, a finite
  execution reordered without exchanging two dependent steps is an execution with the same ends,
  when two adjacent independent steps commute in every state.
* `neutral_commute`, `readShared_neutral`, `read_neutral`, `estep_neutral_commute` (B1.4.1.4,
  B1.1.7): on the enriched instance, the class of the pairs of steps that keep the enriched state
  commutes, with equal states, stores, observations and results; the `readShared` and the ordinary
  read are in it.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The reordering lemma (B1.4.1.4) -/

section Generic

variable {σ α : Type}

/-- A finite execution of a labelled transition system, with its labels. -/
inductive LRunOf (step : σ → α → σ → Prop) : σ → List α → σ → Prop where
  | nil {s : σ} : LRunOf step s [] s
  | cons {s s₁ s₂ : σ} {a : α} {l : List α} :
      step s a s₁ → LRunOf step s₁ l s₂ → LRunOf step s (a :: l) s₂

/-- `Reord dep l l'`: `l'` is a reordering of `l` that keeps the order of the dependent steps
(B1.4.1.4). The first step of `l'` is a step of `l` that depends on none of those that precede it
in `l`, and the rest of `l'` is such a reordering of the rest of `l`. -/
inductive Reord (dep : α → α → Prop) : List α → List α → Prop where
  | nil : Reord dep [] []
  | pick {xs ys l' : List α} {a : α} :
      (∀ x ∈ xs, ¬ dep x a) → Reord dep (xs ++ ys) l' → Reord dep (xs ++ a :: ys) (a :: l')

/-- A list is a reordering of itself. -/
theorem Reord.refl (dep : α → α → Prop) : ∀ l : List α, Reord dep l l
  | [] => .nil
  | _ :: l => .pick (xs := []) (fun _ h => absurd h List.not_mem_nil) (Reord.refl dep l)

/-- The exchange of two adjacent independent steps is a reordering. -/
theorem Reord.swap {dep : α → α → Prop} (xs : List α) {a b : α} (ys : List α)
    (h : ¬ dep a b) : Reord dep (xs ++ a :: b :: ys) (xs ++ b :: a :: ys) := by
  induction xs with
  | nil =>
    exact .pick (xs := [a]) (fun x hx => by cases List.mem_singleton.1 hx; exact h)
      (Reord.refl dep (a :: ys))
  | cons x xs ih =>
    exact .pick (xs := []) (fun _ h => absurd h List.not_mem_nil) ih

/-- A step that depends on none of the steps before it moves to the front of an execution. -/
theorem run_pull {step : σ → α → σ → Prop} {dep : α → α → Prop}
    (hcomm : ∀ s a b s₁ s₂, ¬ dep a b → step s a s₁ → step s₁ b s₂ →
      ∃ s', step s b s' ∧ step s' a s₂) :
    ∀ (xs : List α) {ys : List α} {a : α} {s s' : σ}, (∀ x ∈ xs, ¬ dep x a) →
      LRunOf step s (xs ++ a :: ys) s' → ∃ s₁, step s a s₁ ∧ LRunOf step s₁ (xs ++ ys) s'
  | [], _, _, _, _, _, h => by
    cases h with
    | cons hs ht => exact ⟨_, hs, ht⟩
  | x :: xs, _, _, _, _, hind, h => by
    cases h with
    | cons hs ht =>
      obtain ⟨t₁, ha, hr⟩ :=
        run_pull hcomm xs (fun y hy => hind y (List.mem_cons_of_mem _ hy)) ht
      obtain ⟨t', ha', hx'⟩ := hcomm _ _ _ _ _ (hind x List.mem_cons_self) hs ha
      exact ⟨t', ha', .cons hx' hr⟩

/-- **B1.4.1.4**: the reordering lemma, for every labelled transition system. If two adjacent
steps that the dependency does not relate commute in every state, every reordering of a finite
execution that keeps the order of the dependent steps is an execution with the same ends. -/
theorem reorder_run {step : σ → α → σ → Prop} {dep : α → α → Prop}
    (hcomm : ∀ s a b s₁ s₂, ¬ dep a b → step s a s₁ → step s₁ b s₂ →
      ∃ s', step s b s' ∧ step s' a s₂)
    {l l' : List α} (hr : Reord dep l l') :
    ∀ {s s' : σ}, LRunOf step s l s' → LRunOf step s l' s' := by
  induction hr with
  | nil => exact fun h => h
  | pick hind _ ih =>
    intro s s' h
    obtain ⟨s₁, ha, hrest⟩ := run_pull hcomm _ hind h
    exact .cons ha (ih hrest)

end Generic

/-! ## A class of pairs of steps that commute (B1.4.1.4; B1.1.7) -/

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- **B1.4.1.4**: two steps that keep the enriched state commute, with the same states, stores and
observations. Fragment: every pair of requests and of contexts. -/
theorem neutral_commute {r₁ r₂ : EReq} {c₁ c₂ : Nat} {o₁ : EObs ks K r₁} {o₂ : EObs ks K r₂}
    {st : EState} (h₁ : EvalStep ks L K T D r₁ c₁ o₁ st st)
    (h₂ : EvalStep ks L K T D r₂ c₂ o₂ st st) :
    EvalStep ks L K T D r₂ c₂ o₂ st st ∧ EvalStep ks L K T D r₁ c₁ o₁ st st := ⟨h₂, h₁⟩

/-- C37: a successful `readShared` keeps the enriched state. -/
theorem readShared_neutral {a l c : Nat} {ord : MemOrder} {o : EObs ks K (.readShared a l ord)}
    {st st' : EState} (h : EvalStep ks L K T D (.readShared a l ord) c o st st') : st' = st := by
  have h2 : st'.2 = st.2 := h.2.2.trans (updateV_of_not_written rfl fun _ => rfl)
  obtain ⟨s, V⟩ := st
  obtain ⟨s', V'⟩ := st'
  have h1 : LStep ks L (.readShared c a l ord o.1) s s' := h.2.1
  have h3 : s' = s := by
    cases h1 with
    | readShared _ => rfl
  exact Prod.ext h3 h2

/-- Spec 1 §66: a successful ordinary read keeps the enriched state. -/
theorem read_neutral {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : EObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st') : st' = st := by
  have h2 : st'.2 = st.2 := h.2.2.trans (updateV_of_not_written rfl fun _ => rfl)
  obtain ⟨s, V⟩ := st
  obtain ⟨s', V'⟩ := st'
  have h1 : LStep ks L (.kernel c (.read a ls)) s s' := h.2.1
  have h3 : s' = s := by
    cases h1 with
    | @kernel s₀ s₁ reg ar _ _ hk =>
      obtain ⟨t, hR, rfl⟩ := viewStep_ok hk
      have hR' : Guarded (Read3Pre (s₀.view c) a ls) (s₀.view c) (.ok t) := hR
      obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
      rfl
  exact Prod.ext h3 h2

/-- The tables of control states with two distinct contexts replaced, in either order. -/
theorem setT_comm {I : OpInterface} {c d : Nat} (hne : c ≠ d) (t u : Thread I) :
    ∀ l : List (Nat × Thread I), setT c t (setT d u l) = setT d u (setT c t l)
  | [] => rfl
  | (e, v) :: l => by
    by_cases hc : e = c
    · have hd : e ≠ d := fun h => hne (hc.symm.trans h)
      simp [setT, hc, hc ▸ hd]
    · by_cases hd : e = d
      · simp [setT, hd, hd ▸ hc]
      · simp [setT, hc, hd, setT_comm hne t u l]

/-- **B1.4.1.4; B1.1.7**: two consecutive operation steps of distinct contexts that keep the state
of the instance and create no context commute: the same requests, observations, results and
configurations, in the other order. Fragment: every interface, every realization parameters and
result function. -/
theorem estep_neutral_commute {I : OpInterface} {P : RealParams I} {R : ResultFn I}
    {cfg cfg₁ cfg₂ : Config I} {c₁ c₂ : Nat} {r₁ r₂ : I.Req} {o₁ : I.Obs r₁} {o₂ : I.Obs r₂}
    {w₁ w₂ : Nat} (hne : c₁ ≠ c₂)
    (h₁ : EStep P R cfg (.op c₁ r₁ o₁ w₁) cfg₁) (h₂ : EStep P R cfg₁ (.op c₂ r₂ o₂ w₂) cfg₂)
    (hs₁ : cfg₁.st = cfg.st) (hs₂ : cfg₂.st = cfg.st)
    (hch₁ : ∀ th, cfg.thr c₁ = some th → th.child = none)
    (hch₂ : ∀ th, cfg.thr c₂ = some th → th.child = none) :
    ∃ cfg₁', EStep P R cfg (.op c₂ r₂ o₂ w₂) cfg₁' ∧ EStep P R cfg₁' (.op c₁ r₁ o₁ w₁) cfg₂ ∧
      cfg₁'.st = cfg.st := by
  cases h₁ with
  | op ht₁ hh₁ hst₁ hav₁ hw₁ e₁ =>
    rename_i th₁ g₁ st₁
    subst e₁
    have e₁ : st₁ = cfg.st := hs₁
    subst e₁
    cases h₂ with
    | op ht₂ hh₂ hst₂ hav₂ hw₂ e₂ =>
      rename_i th₂ g₂ st₂
      subst e₂
      have e₂ : st₂ = cfg.st := hs₂
      subst e₂
      have hc₁ := hch₁ th₁ ht₁
      have ht₂' : cfg.thr c₂ = some th₂ := by
        have : getT c₂ (setT c₁ (th₁.resStep (R r₁ c₁ o₁ cfg.st cfg.st)) cfg.threads) =
            some th₂ := by
          simpa [Config.afterRes, Config.thr, hc₁] using ht₂
        rwa [getT_setT_ne (fun h => hne h.symm)] at this
      have hc₂ := hch₂ th₂ ht₂'
      refine ⟨cfg.afterRes c₂ th₂ cfg.st (R r₂ c₂ o₂ cfg.st cfg.st),
        .op ht₂' hh₂ hst₂ hav₂ hw₂ rfl, .op (th := th₁) ?_ hh₁ hst₁ hav₁ hw₁ ?_, rfl⟩
      · show getT c₁ (Config.afterRes cfg c₂ th₂ cfg.st _).threads = some th₁
        simp only [Config.afterRes, hc₂, Option.map_none, Option.toList_none, List.nil_append]
        rw [getT_setT_ne hne]
        exact ht₁
      · simp only [Config.afterRes, hc₁, hc₂, Option.map_none, Option.toList_none,
          List.nil_append]
        rw [setT_comm (fun h => hne h.symm)]

end Ern.ControlFlow
