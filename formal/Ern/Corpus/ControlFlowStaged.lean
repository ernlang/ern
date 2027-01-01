import Ern.Corpus.ControlFlowCharted

/-!
# Control flow corpus: an execution that is checked in two parts (test module)

A long schedule is computed twice: its first part with the conditions of each transition; then the same part without them, followed by the second part with its conditions (`roam_two`). The order of the events is checked in the same way, for the operations of the first part against all the later ones, then among the others (`okay_parts`). It proves the same facts as `charted`, with less at once.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Paths

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach}

/-- The transitions of the schedule without their conditions, then `k` on the operations, the last one first, and on the last configuration. -/
def glide {β : Type} (P : Program (capΘ at4 sat ends) Empty) : List (Nat × Nat) → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Stride) → (List (Nat × Stride) → Config (Ctl (capΘ at4 sat ends) Empty) → β) → β
  | [], σ, l, k => k l σ
  | x :: xs, σ, l, k => refresh (advance P x.1 (hears P x σ) σ).1 (advance P x.1 (hears P x σ) σ).2.st fun st => glide P xs ⟨(advance P x.1 (hears P x σ) σ).2.Q, st⟩ (stridesOf [(σ, (advance P x.1 (hears P x σ) σ).1)] ++ l) k

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

theorem glide_roam {β : Type} {k : List (Nat × Stride) → Config (Ctl (capΘ at4 sat ends) Empty) → β} : ∀ {xs : List (Nat × Nat)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} {l : List (Nat × Stride)} {t : List (Nat × Stride) × Config (Ctl (capΘ at4 sat ends) Empty)},
    roam P m xs σ l = some t → glide P xs σ l k = k t.1 t.2
  | [], _, _, _, h => by cases h; rfl
  | x :: xs, σ, l, t, h => by
    unfold roam at h
    unfold glide
    split at h
    · rw [refresh_eq] at h ⊢; exact glide_roam h
    · cases h

theorem roam_cons {x : Nat × Nat} {xs : List (Nat × Nat)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} {l : List (Nat × Stride)} :
    roam P m (x :: xs) σ l = if Ready P m x.1 (hears P x σ) σ then roam P m xs (advance P x.1 (hears P x σ) σ).2 (stridesOf [(σ, (advance P x.1 (hears P x σ) σ).1)] ++ l) else none := by
  rw [roam]; split
  · exact refresh_eq _ _ _
  · rfl

theorem roam_append {ys : List (Nat × Nat)} : ∀ {xs : List (Nat × Nat)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} {l : List (Nat × Stride)}, roam P m (xs ++ ys) σ l = (roam P m xs σ l).bind fun t => roam P m ys t.2 t.1
  | [], _, _ => rfl
  | x :: xs, σ, l => by
    rw [List.cons_append, roam_cons, roam_cons]
    split
    · exact roam_append
    · rfl

/-- **The two parts give the whole.** -/
theorem roam_two {β : Type} {f : List (Nat × Stride) × Config (Ctl (capΘ at4 sat ends) Empty) → β} {r : β} {xs ys : List (Nat × Nat)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} (h₁ : (roam P m xs σ []).isSome = true) (h₂ : (glide P xs σ [] fun l τ => roam P m ys τ l).map f = some r) : (roam P m (xs ++ ys) σ []).map f = some r := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.1 h₁
  rw [glide_roam ht] at h₂
  rw [roam_append, ht]; exact h₂

theorem phrases_append (l l' : List (Nat × Nat × Nat)) : phrases (l ++ l') = phrases l ++ phrases l' := List.flatMap_append

/-- A schedule in two parts, on both machines. -/
theorem roamed_two (cs cs' : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ] (h₁ : (roam P .typed (phrases cs) P.init []).isSome = true)
    (h₂ : (glide P (phrases cs) P.init [] fun l τ => roam P .typed (phrases cs') τ l).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Strolled P m l φ :=
  roamed (cs ++ cs') (by rw [phrases_append]; exact roam_two h₁ h₂)

end

section
variable {Θ : Contracts}

/-- `Follow`, for the `k` first elements only. -/
def FollowTo {A : Type} (R : Nat → A → Nat → A → Prop) : Nat → List (Nat × A) → Prop
  | 0, _ | _, [] => True
  | k + 1, x :: l => (∀ y ∈ l, R x.1 x.2 y.1 y.2) ∧ FollowTo R k l

instance decFollowTo {A : Type} {R : Nat → A → Nat → A → Prop} [∀ i a j b, Decidable (R i a j b)] : ∀ (k : Nat) (l : List (Nat × A)), Decidable (FollowTo R k l)
  | 0, _ | _ + 1, [] => .isTrue trivial
  | k + 1, _ :: l => @instDecidableAnd _ _ inferInstance (decFollowTo k l)

theorem follow_two {A : Type} {R : Nat → A → Nat → A → Prop} : ∀ {k : Nat} {l : List (Nat × A)}, FollowTo R k l → Follow R (l.drop k) → Follow R l
  | 0, _, _, h => h
  | _ + 1, [], _, _ => trivial
  | _ + 1, _ :: _, h, h' => ⟨h.1, follow_two h.2 h'⟩

/-- The conditions of `k` operations, after the `j` first ones, against the later ones. -/
def okayPart (ρ : Realization Θ) (j k : Nat) (ys : List (Nat × Happening Θ)) : Bool := force (makes ys) fun ms => force (finishers ys) fun fs => force (awaits ys) fun js => force (hands ρ ys) fun hs => force (ys.map fun p => (p.1, lineOf ρ p.2)) fun ls =>
  decide (FollowTo (Orderly ms fs js hs) k (ls.drop j))

/-- The conditions among the operations after the `k` first ones, with those of the loads and of the orders. -/
def okayFrom (ρ : Realization Θ) (k : Nat) (ys : List (Nat × Happening Θ)) : Bool := force (makes ys) fun ms => force (finishers ys) fun fs => force (awaits ys) fun js => force (hands ρ ys) fun hs => force (ys.map fun p => (p.1, lineOf ρ p.2)) fun ls =>
  decide (Follow (Orderly ms fs js hs) (ls.drop k)) && (decide (FedIn ρ (fun _ => none) ys) && decide (ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq))

/-- **The parts give all the conditions.** -/
theorem okay_parts {ρ : Realization Θ} {j k : Nat} {ys : List (Nat × Happening Θ)} (h₁ : okayPart ρ 0 j ys = true) (h₂ : okayPart ρ j k ys = true) (h₃ : okayFrom ρ (j + k) ys = true) : okay ρ ys = true := by
  unfold okayPart at h₁ h₂
  unfold okayFrom at h₃
  simp only [Force.eq, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂ h₃
  rw [← List.drop_drop] at h₃
  exact okay_iff.2 ⟨follow_two h₁ (follow_two h₂ h₃.1), h₃.2⟩

/-- The last part, in two. -/
theorem from_next {ρ : Realization Θ} {j k : Nat} {ys : List (Nat × Happening Θ)} (h₁ : okayPart ρ j k ys = true) (h₂ : okayFrom ρ (j + k) ys = true) : okayFrom ρ j ys = true := by
  unfold okayPart at h₁
  unfold okayFrom at h₂ ⊢
  simp only [Force.eq, Bool.and_eq_true, decide_eq_true_eq] at h₁ h₂ ⊢
  rw [← List.drop_drop] at h₂
  exact ⟨follow_two h₁ h₂.1, h₂.2⟩

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach}

/-- The same for a schedule. -/
theorem gathered_parts {ρ : Realization (capΘ at4 sat ends)} {xs : List (Nat × Nat)} (j k : Nat) (h₁ : (gather P 0 xs P.init [] some).any (okayPart ρ 0 j) = true) (h₂ : (gather P 0 xs P.init [] some).any (okayPart ρ j k) = true) (h₃ : (gather P 0 xs P.init [] some).any (okayFrom ρ (j + k)) = true) :
    gather P 0 xs P.init [] (okay ρ) = true := by
  rw [gather_eq] at h₁ h₂ h₃ ⊢; exact okay_parts h₁ h₂ h₃

theorem gathered_next {ρ : Realization (capΘ at4 sat ends)} {xs : List (Nat × Nat)} (j k : Nat) (h₁ : (gather P 0 xs P.init [] some).any (okayPart ρ j k) = true) (h₂ : (gather P 0 xs P.init [] some).any (okayFrom ρ (j + k)) = true) :
    (gather P 0 xs P.init [] some).any (okayFrom ρ j) = true := by
  rw [gather_eq] at h₁ h₂ ⊢; exact from_next h₁ h₂

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- **An execution with its events, from a schedule in two parts.** -/
theorem charted_two {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs cs' : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ] (h₁ : (roam P .typed (phrases cs) P.init []).isSome = true)
    (h₂ : (glide P (phrases cs) P.init [] fun l τ => roam P .typed (phrases cs') τ l).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) (hg : gather P 0 (phrases (cs ++ cs')) P.init [] (okay ρ) = true) : Realized ρ P m l φ :=
  charted hP (cs ++ cs') (by rw [phrases_append]; exact roam_two h₁ h₂) hg

end

end Ern.Corpus.ControlFlow.Events
