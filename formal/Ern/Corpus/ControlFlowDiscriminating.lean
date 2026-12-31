import Ern.ControlFlow.Assured
import Ern.Corpus.ControlFlowBarred
import Ern.Corpus.ControlFlowPremises
import Ern.Corpus.ControlFlowUnordered

/-!
# Control flow corpus: what the safety of the events does not ask (test module)

* `cancel_pair`, `asking_pair`: in two accepted programs, an atomic load and an atomic store of one unit, by two contexts, are in conflict and nothing orders them; they are no race (S2 C30, C33). A condition that would order each pair in conflict refuses these programs;
* `cancel_origins`: a creation has two events with a role: `spawn`, of the creator, comes before what the creator does then, and `start`, of the created context, does not (S2 C28, C32.2);
* `cut_ends`: nothing happens after an operation that the program stops in its private phases;
* `published_refused`, `published_accepted`: a release that is published by a store has no order `acq_rel` (S2 C40, C48);
* `stored_unit`: an O8 on an `Atomic` leaf writes this unit, and the loss of the right that it stores stands for its step (S2 C36, C42, C45).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Discriminating

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty}

/-- An execution of the typed machine with an atomic load and an atomic store of the unit `u`, at the entries `i` and `j`, by two contexts: they are in conflict, nothing orders them, and they are no race. -/
def Loose (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (i j u : Nat) (o o' : MemOrder) (v v' : Nat) : Prop := ∃ (h : Trail (capΘ at4 sat ends)) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) (a b : (ρ.chronicle (historyOf (cfgOf h σ) (actOf h))).Ev),
  Run (Step P (Ext.empty _) .typed) (.running P.init) h (.running σ) ∧ a.1 = i ∧ b.1 = j ∧ traitAt ρ _ a = some (.load u o v) ∧ traitAt ρ _ b = some (.store u o' v') ∧
    ((ρ.chronicle _).last ρ.bytes).Conflict a b ∧ ¬ ((ρ.chronicle _).last ρ.bytes).HB a b ∧ ¬ ((ρ.chronicle _).last ρ.bytes).HB b a ∧ ¬ ((ρ.chronicle _).last ρ.bytes).Race a b

/-- What is computed for it. -/
def Separate (ρ : Realization (capΘ at4 sat ends)) (ys : List (Nat × Happening (capΘ at4 sat ends))) (i j : Nat) (t t' : Trait) : Prop := i < j ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e ∈ ρ.events x.2, ∃ e' ∈ ρ.events y.2, e.1 ≠ e'.1 ∧ e.2 = t ∧ e'.2 = t' ∧ Unlinked ρ ys e.1 i j

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

instance (ρ : Realization (capΘ at4 sat ends)) (ys : List (Nat × Happening (capΘ at4 sat ends))) (i j : Nat) (t t' : Trait) : Decidable (Separate ρ ys i j t t') := by unfold Separate; infer_instance

theorem loose {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs : List (Nat × Nat × Nat)) {i j u : Nat} {o o' : MemOrder} {v v' : Nat} (hu₀ : (ρ.bytes u).len ≠ 0) (h : (roam P .typed (phrases cs) P.init []).isSome = true)
    (hg : gather P 0 (phrases cs) P.init [] (fun ys => decide (FedIn ρ (fun _ => none) ys) && decide (Separate ρ ys i j (.load u o v) (.store u o' v'))) = true) : Loose ρ P i j u o o' v v' := by
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₃, -, -⟩ := roam_spec h₁
  have hr := runs_run (runs_any .typed h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true] at hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hS := (of_decide_eq_true hg.1 : FedIn ρ _ _).sources hL
  obtain ⟨hlt, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e, he, e', he', hne, ht, ht', hu⟩ := (of_decide_eq_true hg.2 : Separate ρ _ i j _ _)
  have hx := (hL.mem _ _).2 hx
  have hy := (hL.mem _ _).2 hy
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  obtain ⟨k', hk', ek'⟩ := List.getElem_of_mem he'
  have hca : ((ρ.chronicle _).last ρ.bytes).ctx (produced hx k hk) = e.1 := (produced_ctx hx hk).trans (by rw [ek])
  have hcb : ((ρ.chronicle _).last ρ.bytes).ctx (produced hy k' hk') = e'.1 := (produced_ctx hy hk').trans (by rw [ek'])
  have hta := (traitAt_some (ρ := ρ) (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) ek)
  have htb := (traitAt_some (ρ := ρ) (e := produced hy k' hk') hy hk').trans (congrArg (fun z => some z.2) ek')
  rw [ht] at hta; rw [ht'] at htb
  have hfwd : ∀ {a b}, ((ρ.chronicle _).last ρ.bytes).HB a b → (ρ.chronicle _).Before a b := fun hb => Chronicle.trans_forward (fun hp => Chronicle.last_forward (hS.sound hU) (.inl (hp.elim .inl fun h => .inr (.inl h)))) hb
  have haa : ((ρ.chronicle _).last ρ.bytes).acc? (produced hx k hk) = _ := trait_acc (rf := ((ρ.chronicle _).last ρ.bytes).rf) (mo := ((ρ.chronicle _).last ρ.bytes).mo) hta
  have hab : ((ρ.chronicle _).last ρ.bytes).acc? (produced hy k' hk') = _ := trait_acc (rf := ((ρ.chronicle _).last ρ.bytes).rf) (mo := ((ρ.chronicle _).last ρ.bytes).mo) htb
  refine ⟨_, _, produced hx k hk, produced hy k' hk', hr, rfl, rfl, hta, htb, ?_, no_order hL hU hS (c := e.1) hu hca (by rw [hcb]; exact Ne.symm hne), fun hb => ?_, fun hr => ?_⟩
  · refine ⟨ρ.bytes u, ρ.bytes u, ?_, ?_, by rw [hca, hcb]; exact hne, ⟨(ρ.bytes u).base, ⟨Nat.le_refl _, by omega⟩, ⟨Nat.le_refl _, by omega⟩⟩, .inr ⟨.write, ?_, trivial⟩⟩
    · unfold Graph.range?; rw [haa]; rfl
    · unfold Graph.range?; rw [hab]; rfl
    · unfold Graph.kind?; rw [hab]; rfl
  · rcases hfwd hb with h' | ⟨h', -⟩
    · exact absurd h' (Nat.lt_asymm hlt)
    · exact absurd h' (Nat.ne_of_gt hlt)
  · exact hr.2.2.1.elim (fun h => h ⟨_, _, _, haa⟩) fun h => h ⟨_, _, _, hab⟩

end

/-! ## Two accepted programs -/

/-- **The load of the flag by the creator, and the store of the same flag by the task that it does not see** (B7.16–18; S2 C30, C33): in conflict, without order, and no race. -/
theorem cancel_pair : Loose (reference _) (Cancelled.program 5) 74 114 0 .acquire .release 0 1 := by
  refine loose (init_of rfl fun _ => rfl) [(0, 81, 0), (2, 16, 0), (0, 11, 0), (1, 9, 0), (0, 7, 0)] (by decide) ?_ ?_ <;> decide +kernel

/-- The same in the program that asks for a flag, once (B7.23; S2 C30, C33). -/
theorem asking_pair : Loose (reference _) Peeking.asking 31 46 1 .acquire .release 0 1 := by
  refine loose (init_of rfl fun _ => rfl) [(0, 37, 0), (1, 12, 0), (0, 5, 1)] (by decide) ?_ ?_ <;> decide +kernel

/-! ## The two ends of a creation -/

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty}

/-- An execution where the context `n`, created at the entry `i`, has its `spawn` and its `start` there, and where an event of the creator, at the entry `j`, comes after the first one and not after the second one. -/
def Parted (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (i j n : Nat) (t : Trait) : Prop := ∃ (h : Trail (capΘ at4 sat ends)) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) (p q a : (ρ.chronicle (historyOf (cfgOf h σ) (actOf h))).Ev),
  Run (Step P (Ext.empty _) .typed) (.running P.init) h (.running σ) ∧ p.1 = i ∧ q.1 = i ∧ a.1 = j ∧ traitAt ρ _ p = some (.role (.spawn n)) ∧ traitAt ρ _ q = some (.role (.start n)) ∧ traitAt ρ _ a = some t ∧ ((ρ.chronicle _).last ρ.bytes).HB p a ∧ ¬ ((ρ.chronicle _).last ρ.bytes).HB q a

/-- What is computed for it. -/
def Forked (ρ : Realization (capΘ at4 sat ends)) (ys : List (Nat × Happening (capΘ at4 sat ends))) (i j n : Nat) (t : Trait) : Prop := i < j ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e₁ ∈ ρ.events x.2, ∃ e₂ ∈ ρ.events x.2, ∃ e ∈ ρ.events y.2, e₁.2 = .role (.spawn n) ∧ e₂.2 = .role (.start n) ∧ e.2 = t ∧ e₁.1 = e.1 ∧ e₂.1 ≠ e.1 ∧ Unlinked ρ ys e₂.1 i j

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

instance (ρ : Realization (capΘ at4 sat ends)) (ys : List (Nat × Happening (capΘ at4 sat ends))) (i j n : Nat) (t : Trait) : Decidable (Forked ρ ys i j n t) := by unfold Forked; infer_instance

theorem parted {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs : List (Nat × Nat × Nat)) {i j n : Nat} {t : Trait} (h : (roam P .typed (phrases cs) P.init []).isSome = true)
    (hg : gather P 0 (phrases cs) P.init [] (fun ys => decide (FedIn ρ (fun _ => none) ys) && decide (Forked ρ ys i j n t)) = true) : Parted ρ P i j n t := by
  obtain ⟨⟨l', σ'⟩, h₁⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨h₃, -, -⟩ := roam_spec h₁
  have hr := runs_run (runs_any .typed h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true] at hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hS := (of_decide_eq_true hg.1 : FedIn ρ _ _).sources hL
  obtain ⟨hlt, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e₁, he₁, e₂, he₂, e, he, t₁, t₂, t₃, h₅, h₆, hu⟩ := (of_decide_eq_true hg.2 : Forked ρ _ i j n t)
  have hx := (hL.mem _ _).2 hx
  have hy := (hL.mem _ _).2 hy
  obtain ⟨k₁, hk₁, ek₁⟩ := List.getElem_of_mem he₁
  obtain ⟨k₂, hk₂, ek₂⟩ := List.getElem_of_mem he₂
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  have hc₁ : ((ρ.chronicle _).last ρ.bytes).ctx (produced hx k₁ hk₁) = e₁.1 := (produced_ctx hx hk₁).trans (by rw [ek₁])
  have hc₂ : ((ρ.chronicle _).last ρ.bytes).ctx (produced hx k₂ hk₂) = e₂.1 := (produced_ctx hx hk₂).trans (by rw [ek₂])
  have hc : ((ρ.chronicle _).last ρ.bytes).ctx (produced hy k hk) = e.1 := (produced_ctx hy hk).trans (by rw [ek])
  refine ⟨_, _, produced hx k₁ hk₁, produced hx k₂ hk₂, produced hy k hk, hr, rfl, rfl, rfl, (traitAt_some (ρ := ρ) (e := produced hx k₁ hk₁) hx hk₁).trans ((congrArg (fun z => some z.2) ek₁).trans (congrArg some t₁)),
    (traitAt_some (ρ := ρ) (e := produced hx k₂ hk₂) hx hk₂).trans ((congrArg (fun z => some z.2) ek₂).trans (congrArg some t₂)), (traitAt_some (ρ := ρ) (e := produced hy k hk) hy hk).trans ((congrArg (fun z => some z.2) ek).trans (congrArg some t₃)),
    .single (.inl ⟨hc₁.trans (h₅.trans hc.symm), .inl hlt⟩), no_order hL hU hS (c := e₂.1) hu hc₂ (by rw [hc]; exact Ne.symm h₆)⟩

end

/-- **What the creator does after a creation is after `spawn`, and not after `start`** (B7.26; S2 C28, C32.2): an order that would come from the step as a whole has no edge. -/
theorem cancel_origins : Parted (reference _) (Cancelled.program 5) 64 74 2 (.load 0 .acquire 0) := by
  refine parted (init_of rfl fun _ => rfl) [(0, 81, 0), (2, 16, 0), (0, 11, 0), (1, 9, 0), (0, 7, 0)] ?_ ?_ <;> decide +kernel

/-! ## An interrupted operation, the orders of a publication, and an O8 on a unit -/

/-- **Nothing happens after an operation that the program stops in its private phases** (B7.5; B7.12). -/
theorem cut_ends {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} (h : Unfolding H s) {i j c n : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.begun c d o st st' n)) (hij : i < j) : H j = none :=
  (h.begun i _ _ _ _ _ _ hi).2.2.2.2 j hij

/-- The reference realization, where a release would be published with the order `r`. -/
def releasing (r : MemOrder) : Realization Θf := { reference Θf with orders := { refOrders with rel := r } }

/-- **A release that is a store has not the order `acq_rel`** (S2 C40, C48): this order is at least a `release`, and it is in the row of the read-modify-writes only. -/
theorem published_refused : ReleaseOrder (releasing .acqRel).orders.rel ∧ ¬ (releasing .acqRel).Lawful := ⟨.inr (.inl rfl), fun h => h.published.1⟩

theorem published_accepted : (releasing .release).Lawful ∧ (releasing .seqCst).Lawful := by
  have hr : (reference Θf).Lawful := Premises.caps_established.lawful
  exact ⟨{ hr with releases := .inl rfl, published := ⟨trivial, hr.published.2⟩ }, { hr with releases := .inr (.inr rfl), published := ⟨trivial, hr.published.2⟩ }⟩

/-- **An O8 on an `Atomic` leaf** (S2 C36, C42): its write designates the unit, and comes before the loss of the stored right, which stands for the step. On another leaf, the write stands for it, and the loss comes after it. -/
theorem stored_unit (st st' : Shared) : ((reference (capΘ [0] (fun _ _ _ => True) (fun _ _ _ => True))).beat 0 st st' (.install 3 1 0) .none).main = .loss ∧ ((reference (capΘ [0] (fun _ _ _ => True) (fun _ _ _ => True))).beat 0 st st' (.install 3 1 0) .none).before = [.write 0 53] ∧
    ((reference (capΘ [0] (fun _ _ _ => True) (fun _ _ _ => True))).beat 0 st st' (.install 3 1 1) .none).main = .write 1 53 := ⟨rfl, rfl, rfl⟩

end Ern.Corpus.ControlFlow.Discriminating
