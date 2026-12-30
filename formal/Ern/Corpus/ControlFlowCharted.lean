import Ern.Corpus.ControlFlowConforming
import Ern.Corpus.ControlFlowRegistered

/-!
# Control flow corpus: the graph of a schedule, by computation (test module)

The conditions of `ControlFlowConforming.lean`, computed on the list of the operations of a schedule.

* `Line`, `Orderly`, `FedIn`: the operations with what the conditions read of them, and the computed conditions;
* `chart`: the operations of a schedule, each with its states in evaluated form;
* `Realized`: an execution of the machine whose events are in order; `charted`: one pass of the schedule and these computations prove it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Paths

section
variable {Θ : Contracts}

/-- The list `ys` is that of the entries of the history `H`, in their order, each with its place. -/
structure Lists (ys : List (Nat × Happening Θ)) (H : Nat → Option (Happening Θ)) : Prop where
  mem : ∀ i x, H i = some x ↔ (i, x) ∈ ys
  sorted : ys.Pairwise fun a b => a.1 < b.1

/-- What an event is for the conditions: an ordinary read (0) or write (1), an atomic load (2) or modification (3), a birth (4) or an end (5) of a leaf, or something else (6). -/
def tag : Trait → Nat × Nat
  | .read l _ => (0, l)
  | .write l _ => (1, l)
  | .load l _ _ => (2, l)
  | .store l _ _ | .update l _ _ _ => (3, l)
  | .begins l => (4, l)
  | .ends l => (5, l)
  | _ => (6, 0)

theorem tag_leaf {t : Trait} {l : Nat} (h : t.leaf = some l) : (tag t).2 = l ∧ (tag t).1 < 4 := by cases t <;> cases h <;> exact ⟨rfl, by simp [tag]⟩

/-- The events of the kinds `k` and `k'`, on one leaf, need an order: a birth before an access, an access before an end, or two accesses in conflict. -/
def Needy (k k' : Nat) : Prop := k = 4 ∧ k' < 4 ∨ k < 4 ∧ k' = 5 ∨ (k < 4 ∧ k' < 4) ∧ (k = 1 ∨ k = 3 ∨ k' = 1 ∨ k' = 3) ∧ (k ≤ 1 ∨ k' ≤ 1)

instance (k k' : Nat) : Decidable (Needy k k') := by unfold Needy; infer_instance

theorem contact_tag {t t' : Trait} (h : Contact t t') : (tag t).2 = (tag t').2 ∧ Needy (tag t).1 (tag t').1 := by
  obtain ⟨⟨l, h₁, h₂⟩, h₃, h₄⟩ := h
  refine ⟨(tag_leaf h₁).1.trans (tag_leaf h₂).1.symm, ?_⟩
  cases t <;> cases h₁ <;> cases t' <;> cases h₂ <;> first
    | (rcases h₃ with h₃ | h₃ <;> exact h₃.elim)
    | (rcases h₄ with h₄ | h₄ <;> exact h₄.elim)
    | (simp [Needy, tag]; done)

/-- An operation, with its context, its accesses and its events. -/
structure Line (Θ : Contracts) where
  who : Nat
  uses : List (Nat × Mode)
  tags : List (Nat × Nat × Nat)
  op : Happening Θ

def lineOf (ρ : Realization Θ) (x : Happening Θ) : Line Θ := ⟨actor x, touched ρ.orders x, (ρ.events x).map fun e => (e.1, tag e.2), x⟩

/-- The creations of the list, each with its place, its context and the created one; the contexts that end; and the awaitings, each with its place, its target and its context. -/
def makes (ys : List (Nat × Happening Θ)) : List (Nat × Nat × Nat) := ys.filterMap fun p => match p.2 with
  | .done c (.launch _ _ _) _ st _ => some (p.1, c, st.S.C.length)
  | _ => none
def finishers (ys : List (Nat × Happening Θ)) : List Nat := ys.filterMap fun p => match p.2 with
  | .done c .finish _ _ _ => some c
  | _ => none
def awaits (ys : List (Nat × Happening Θ)) : List (Nat × Nat × Nat) := ys.filterMap fun p => match p.2 with
  | .done d (.join c) _ _ _ => some (p.1, c, d)
  | _ => none

/-- The first operation of the list that modifies the unit `u`. -/
def nextOn (ρ : Realization Θ) (u : Nat) (ys : List (Nat × Happening Θ)) : Option (Nat × Happening Θ) := ys.find? fun y => (ρ.events y.2).any fun e => (writesUnit Θ e.2).any fun p => decide (p.1 = u)

/-- The releases of the list that an acquisition reads, each with its place, its context, the place of the acquisition and the next holder. -/
def hands (ρ : Realization Θ) : List (Nat × Happening Θ) → List (Nat × Nat × Nat × Nat)
  | [] => []
  | x :: ys => (match x.2 with
    | .done c (.mutex (.unlock m _)) _ st _ => (controllerAt Θ.L st.S m.2).toList.flatMap fun u => match nextOn ρ u ys with
      | some (q, .done d (.mutex (.acquire m' _)) _ st₁ _) => if controllerAt Θ.L st₁.S m'.2 = some u then [(x.1, c, q, d)] else []
      | _ => []
    | _ => []) ++ hands ρ ys

/-- The computed form of `Linked`. -/
def LinkedIn (ms : List (Nat × Nat × Nat)) (fs : List Nat) (js : List (Nat × Nat × Nat)) (hs : List (Nat × Nat × Nat × Nat)) (c i d j : Nat) : Prop := (∃ e ∈ ms, i ≤ e.1 ∧ e.2.1 = c ∧ e.2.2 = d) ∨ (c ∈ fs ∧ ∃ e ∈ js, e.1 ≤ j ∧ e.2.1 = c ∧ e.2.2 = d) ∨ (∃ e ∈ hs, i ≤ e.1 ∧ e.2.1 = c ∧ e.2.2.1 ≤ j ∧ e.2.2.2 = d) ∨ c ∈ fs ∧ ∃ e ∈ js, e.2.1 = c ∧ ∃ x ∈ ms, e.1 ≤ x.1 ∧ x.2.1 = e.2.2 ∧ x.2.2 = d

instance (ms : List (Nat × Nat × Nat)) (fs : List Nat) (js : List (Nat × Nat × Nat)) (hs : List (Nat × Nat × Nat × Nat)) (c i d j : Nat) : Decidable (LinkedIn ms fs js hs c i d j) := by unfold LinkedIn; infer_instance

/-- **The conditions on two operations**, the first one before the second one. -/
def Orderly (ms : List (Nat × Nat × Nat)) (fs : List Nat) (js : List (Nat × Nat × Nat)) (hs : List (Nat × Nat × Nat × Nat)) (i : Nat) (a : Line Θ) (j : Nat) (b : Line Θ) : Prop := (a.who = b.who ∨ ∀ p ∈ b.uses, LinkedIn ms fs js hs a.who i b.who j ∨ ¬ Losing p.1 p.2 a.op) ∧
  ∀ e ∈ a.tags, ∀ e' ∈ b.tags, ¬ (e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2 ∧ Needy e.2.1 e'.2.1) ∨ LinkedIn ms fs js hs e.1 i e'.1 j

instance (ms : List (Nat × Nat × Nat)) (fs : List Nat) (js : List (Nat × Nat × Nat)) (hs : List (Nat × Nat × Nat × Nat)) (i : Nat) (a : Line Θ) (j : Nat) (b : Line Θ) : Decidable (Orderly ms fs js hs i a j b) := by unfold Orderly; infer_instance

section
variable {A : Type} (R : Nat → A → Nat → A → Prop)

/-- The relation `R` holds between each element of the list and each one after it. -/
def Follow : List (Nat × A) → Prop
  | [] => True
  | x :: l => (∀ y ∈ l, R x.1 x.2 y.1 y.2) ∧ Follow l

variable {R}

instance decFollow [∀ i a j b, Decidable (R i a j b)] : ∀ l : List (Nat × A), Decidable (Follow R l)
  | [] => .isTrue trivial
  | _ :: l => @instDecidableAnd _ _ inferInstance (decFollow l)

theorem Follow.at : ∀ {l : List (Nat × A)}, Follow R l → (l.Pairwise fun a b => a.1 < b.1) → ∀ x ∈ l, ∀ y ∈ l, x.1 < y.1 → R x.1 x.2 y.1 y.2
  | [], _, _, _, hx, _, _, _ => by cases hx
  | z :: l, h, hs, x, hx, y, hy, hlt => by
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.1 hs
    rcases List.mem_cons.1 hx with ex | hx
    · rcases List.mem_cons.1 hy with ey | hy
      · rw [ex, ey] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · rw [ex]; exact h.1 y hy
    · rcases List.mem_cons.1 hy with ey | hy
      · rw [ey] at hlt; exact absurd (hs₁ x hx) (Nat.lt_asymm hlt)
      · exact Follow.at h.2 hs₂ x hx y hy hlt

end

/-- Each atomic load of the list finds the last value. -/
def FedIn (ρ : Realization Θ) : (Nat → Option Nat) → List (Nat × Happening Θ) → Prop
  | _, [] => True
  | f, x :: ys => Fed Θ f ((ρ.events x.2).map (·.2)) ∧ FedIn ρ (((ρ.events x.2).map (·.2)).foldl (leaves Θ) f) ys

instance decFed : ∀ (f : Nat → Option Nat) (ts : List Trait), Decidable (Fed Θ f ts)
  | _, [] => .isTrue trivial
  | f, t :: ts => @instDecidableAnd _ _ (by cases readsUnit Θ t with | none => exact .isTrue nofun | some p => exact decidable_of_iff (f p.1 = some p.2) ⟨fun h _ e => by cases e; exact h, fun h => h p rfl⟩) (decFed _ ts)

instance decFedIn (ρ : Realization Θ) : ∀ (f : Nat → Option Nat) (ys : List (Nat × Happening Θ)), Decidable (FedIn ρ f ys)
  | _, [] => .isTrue trivial
  | _, _ :: ys => @instDecidableAnd _ _ _ (decFedIn ρ _ ys)

variable {ρ : Realization Θ} {ys : List (Nat × Happening Θ)} {H : Nat → Option (Happening Θ)} {s : Nat → Shared}

theorem FedIn.sources (hl : Lists ys H) (h : FedIn ρ (fun _ => none) ys) : Sources ρ H := by
  -- from the place `n` on, the list is `zs`
  have key : ∀ (zs : List (Nat × Happening Θ)) (n : Nat), (∀ i x, n ≤ i → (H i = some x ↔ (i, x) ∈ zs)) → (zs.Pairwise fun a b => a.1 < b.1) → (∀ z ∈ zs, n ≤ z.1) → FedIn ρ (heldTo ρ H n) zs → ∀ i, n ≤ i → Fed Θ (heldTo ρ H i) (eventsAt ρ H i) := by
    intro zs
    -- entries without event
    have skip : ∀ (n k : Nat), (∀ i, n ≤ i → i < n + k → H i = none) → heldTo ρ H (n + k) = heldTo ρ H n := fun n k => by
      induction k with
      | zero => exact fun _ => rfl
      | succ k ih =>
        intro hn
        show (eventsAt ρ H (n + k)).foldl _ (heldTo ρ H (n + k)) = _
        rw [ih fun i h₁ h₂ => hn i h₁ (by omega), show eventsAt ρ H (n + k) = [] by unfold eventsAt; rw [hn (n + k) (by omega) (by omega)]; rfl]; rfl
    induction zs with
    | nil =>
      intro n hm _ _ _ i hi
      have : H i = none := by
        cases hx : H i with
        | none => rfl
        | some x => cases (hm i x hi).1 hx
      unfold eventsAt; rw [this]; trivial
    | cons z zs ih =>
      intro n hm hs hge hf i hi
      obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.1 hs
      have hz := hge z (.head _)
      have hzx : H z.1 = some z.2 := (hm z.1 z.2 hz).2 (.head _)
      have none_ : ∀ i, n ≤ i → i < z.1 → H i = none := fun i h₁ h₂ => by
        cases hx : H i with
        | none => rfl
        | some x =>
          rcases List.mem_cons.1 ((hm i x h₁).1 hx) with e | h
          · rw [← e] at h₂; exact absurd h₂ (Nat.lt_irrefl _)
          · exact absurd (hs₁ _ h) (Nat.lt_asymm h₂)
      have hhz : heldTo ρ H z.1 = heldTo ρ H n := by
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hz
        rw [hk]; exact skip n k fun i h₁ h₂ => none_ i h₁ (by omega)
      have hez : eventsAt ρ H z.1 = (ρ.events z.2).map (·.2) := eventsAt_some hzx
      rcases Nat.lt_trichotomy i z.1 with hlt | rfl | hgt
      · unfold eventsAt; rw [none_ i hi hlt]; trivial
      · rw [hhz, hez]; exact hf.1
      · refine ih (z.1 + 1) (fun i x h => ?_) hs₂ (fun y hy => hs₁ y hy) ?_ i hgt
        · rw [hm i x (by omega), List.mem_cons]
          exact ⟨fun h' => h'.resolve_left fun e => by rw [← e] at h; exact absurd h (Nat.not_succ_le_self _), .inr⟩
        · show FedIn ρ ((eventsAt ρ H z.1).foldl _ (heldTo ρ H z.1)) zs
          rw [hhz, hez]; exact hf.2
  exact fun i => key ys 0 (fun i x _ => hl.mem i x) hl.sorted (fun _ _ => Nat.zero_le _) h i (Nat.zero_le _)

/-- In a sorted list, what is before the first element with `p` does not have it. -/
theorem first_found {A : Type} {p : Nat × A → Bool} : ∀ {l : List (Nat × A)}, (l.Pairwise fun a b => a.1 < b.1) → ∀ {x : Nat × A}, l.find? p = some x → ∀ {y : Nat × A}, y ∈ l → y.1 < x.1 → ¬ p y = true
  | [], _, _, h, _, _, _ => by cases h
  | z :: l, hs, x, h, y, hy, hlt => fun hp => by
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.1 hs
    by_cases hz : p z = true
    · rw [List.find?_cons_of_pos hz] at h; cases h
      rcases List.mem_cons.1 hy with e | hy
      · rw [e] at hlt; exact Nat.lt_irrefl _ hlt
      · exact Nat.lt_asymm hlt (hs₁ y hy)
    · rw [List.find?_cons_of_neg hz] at h
      rcases List.mem_cons.1 hy with e | hy
      · exact hz (e ▸ hp)
      · exact first_found hs₂ h hy hlt hp

/-- Each handoff of the list is one of the history. -/
theorem hands_of (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (hl : Lists ys H) (h : Unfolding H s) {e : Nat × Nat × Nat × Nat} (he : e ∈ hands ρ ys) : Handed ρ H s e.2.1 e.1 e.2.2.2 e.2.2.1 := by
  -- from the release on, the list is `zs`, whose operations are all those that follow
  have key : ∀ (zs : List (Nat × Happening Θ)), (zs.Pairwise fun a b => a.1 < b.1) → (∀ z ∈ zs, z ∈ ys) → (∀ y ∈ ys, ∀ z ∈ zs, z.1 ≤ y.1 → y ∈ zs) → e ∈ hands ρ zs → Handed ρ H s e.2.1 e.1 e.2.2.2 e.2.2.1 := by
    intro zs
    induction zs with
    | nil => exact fun _ _ _ h => by cases h
    | cons x zs ih =>
      intro hs hsub hall he
      obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.1 hs
      rcases List.mem_append.1 he with he | he
      · split at he
        · rename_i c m g o st st' hx
          obtain ⟨u, hu, he⟩ := List.mem_flatMap.1 he
          have hu := Option.mem_toList.1 hu
          split at he
          · rename_i q d m' sh o' st₁ st₁' hq
            split at he
            · rename_i hu'
              cases List.mem_singleton.1 he
              have hqm := List.mem_of_find?_eq_some hq
              have ht := hx ▸ (hl.mem x.1 x.2).2 (hsub x (.head _))
              have hq' := (hl.mem q _).2 (hsub _ (.tail _ hqm))
              obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ ht
              obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ hq'
              refine ⟨hord, hs₁ _ hqm, u, m, m', g, sh, o, o', ht, hq', hu, hu', fun k h₁ h₂ t ht' v hw => ?_⟩
              -- an operation in between is before the first one that modifies the controller
              cases hk : H k with
              | none => unfold eventsAt at ht'; rw [hk] at ht'; cases ht'
              | some z =>
                have hkm : (k, z) ∈ zs := by
                  have := hall (k, z) ((hl.mem k z).1 hk) x (.head _) (Nat.le_of_lt h₁)
                  rcases List.mem_cons.1 this with e | h
                  · rw [← e] at h₁; exact absurd h₁ (Nat.lt_irrefl _)
                  · exact h
                rw [eventsAt_some hk] at ht'
                obtain ⟨ev, hev, rfl⟩ := List.mem_map.1 ht'
                have := first_found hs₂ hq hkm h₂
                refine this (List.any_eq_true.2 ⟨ev, hev, ?_⟩)
                rw [hw]; simp
            · cases he
          · cases he
        · cases he
      · exact ih hs₂ (fun z hz => hsub z (.tail _ hz)) (fun y hy z hz hle => by
          rcases List.mem_cons.1 (hall y hy z (.tail _ hz) hle) with e | h
          · subst e; exact absurd (hs₁ z hz) (Nat.not_lt.2 hle)
          · exact h) he
  exact key ys hl.sorted (fun _ h => h) (fun _ hy _ _ _ => hy) he

theorem linked_of (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (hl : Lists ys H) (h : Unfolding H s) {c i d j : Nat} (hk : LinkedIn (makes ys) (finishers ys) (awaits ys) (hands ρ ys) c i d j) : Linked ρ H s c i d j := by
  rcases hk with ⟨e, he, h₁, rfl, rfl⟩ | ⟨hc, e, he, h₁, rfl, rfl⟩ | ⟨e, he, h₁, rfl, h₂, rfl⟩ | ⟨hc, e, he, rfl, x, hx, h₁, h₂, rfl⟩
  · obtain ⟨p, hp, hm⟩ := List.mem_filterMap.1 he
    split at hm
    · rename_i c ps sh vs o st st' hx
      cases hm
      have := hx ▸ (hl.mem p.1 p.2).2 hp
      obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ this
      exact .inl ⟨p.1, ps, sh, vs, o, h₁, this, rfl⟩
    · cases hm
  · obtain ⟨p', hp', hm'⟩ := List.mem_filterMap.1 hc
    split at hm'
    · rename_i c' o st st' hx'
      have ht := hx' ▸ (hl.mem p'.1 p'.2).2 hp'
      obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ ht
      obtain ⟨p, hp, hm⟩ := List.mem_filterMap.1 he
      split at hm
      · rename_i d c'' o' st₁ st₁' hx
        cases hm
        cases hm'
        have := hx ▸ (hl.mem p.1 p.2).2 hp
        obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ this
        exact .inr (.inl ⟨p'.1, p.1, o, o', h₁, ht, this⟩)
      · cases hm
    · cases hm'
  · exact .inr (.inr (.inl ⟨e.1, e.2.2.1, h₁, h₂, hands_of hord hl h he⟩))
  · obtain ⟨p', hp', hm'⟩ := List.mem_filterMap.1 hc
    split at hm'
    · rename_i c' o st st' hx'
      have ht := hx' ▸ (hl.mem p'.1 p'.2).2 hp'
      obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ ht
      obtain ⟨p, hp, hm⟩ := List.mem_filterMap.1 he
      split at hm
      · rename_i d c'' o' st₁ st₁' hy
        cases hm
        cases hm'
        have hj := hy ▸ (hl.mem p.1 p.2).2 hp
        obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ hj
        obtain ⟨r, hr, hn⟩ := List.mem_filterMap.1 hx
        split at hn
        · rename_i c₂ ps sh vs o₂ st₂ st₂' hz
          cases hn
          cases h₂
          have hk := hz ▸ (hl.mem r.1 r.2).2 hr
          obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ hk
          exact .inr (.inr (.inr ⟨_, p'.1, p.1, r.1, o, o', ps, sh, vs, o₂, h₁, ht, hj, hk, rfl⟩))
        · cases hn
      · cases hm
    · cases hm'

/-- **The computed conditions give those of the history.** -/
theorem orderly_of (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (hl : Lists ys H) (h : Unfolding H s) (hf : Follow (Orderly (makes ys) (finishers ys) (awaits ys) (hands ρ ys)) (ys.map fun p => (p.1, lineOf ρ p.2))) : Losses ρ ρ.orders H s ∧ Lives ρ H s ∧ Contacts ρ H s := by
  have at_ : ∀ {i j : Nat} {x y : Happening Θ}, H i = some x → H j = some y → i < j → Orderly (makes ys) (finishers ys) (awaits ys) (hands ρ ys) i (lineOf ρ x) j (lineOf ρ y) := fun {i j x y} hx hy hlt =>
    hf.at (List.pairwise_map.2 hl.sorted) _ (List.mem_map_of_mem ((hl.mem i x).1 hx)) _ (List.mem_map_of_mem ((hl.mem j y).1 hy)) hlt
  refine ⟨fun i j x y hx hy hlt hne p hp hls => ?_, fun i j x y hx hy hlt e he e' he' hne => ?_, fun i j x y hx hy hlt e he e' he' hne hc => ?_⟩
  · exact linked_of hord hl h (((((at_ hx hy hlt).1.resolve_left hne) p hp)).resolve_right fun hn => hn hls)
  · have key := (at_ hx hy hlt).2 _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem he')
    exact ⟨fun l h₁ h₂ => linked_of hord hl h (key.resolve_left fun hn => hn ⟨hne, by rw [(tag_leaf h₂).1, h₁]; rfl, .inl ⟨by rw [h₁]; rfl, (tag_leaf h₂).2⟩⟩),
      fun l h₁ h₂ => linked_of hord hl h (key.resolve_left fun hn => hn ⟨hne, by rw [(tag_leaf h₂).1, h₁]; rfl, .inr (.inl ⟨(tag_leaf h₂).2, by rw [h₁]; rfl⟩)⟩)⟩
  · have key := (at_ hx hy hlt).2 _ (List.mem_map_of_mem he) _ (List.mem_map_of_mem he')
    exact linked_of hord hl h (key.resolve_left fun hn => hn ⟨hne, contact_tag hc⟩)

end

/-! ## The pairs in conflict -/

/-- A pair in evaluated form. -/
instance {A B : Type} [Force A] [Force B] : Force (A × B) where
  force x k := match x with
    | ⟨a, b⟩ => force a fun a => force b fun b => k ⟨a, b⟩
  eq x _ := by cases x; simp [Force.eq]

/-- What the conditions read of an operation, in evaluated form; the operation stays as it is. -/
instance {Θ : Contracts} : Force (Line Θ) where
  force x k := match x with
    | ⟨a, b, c, d⟩ => force a fun a => force b fun b => force c fun c => k ⟨a, b, c, d⟩
  eq x _ := by cases x; simp [Force.eq]

section
variable {Θ : Contracts}

/-- The events of the kinds `k` and `k'`, on one leaf, are in conflict (S2 C30, C33). -/
def Clash (e e' : Nat × Nat × Nat) : Prop := e.1 ≠ e'.1 ∧ e.2.2 = e'.2.2 ∧ (e.2.1 < 4 ∧ e'.2.1 < 4) ∧ (e.2.1 = 1 ∨ e.2.1 = 3 ∨ e'.2.1 = 1 ∨ e'.2.1 = 3) ∧ (e.2.1 ≤ 1 ∨ e'.2.1 ≤ 1)

instance (e e' : Nat × Nat × Nat) : Decidable (Clash e e') := by unfold Clash; infer_instance

theorem contact_clash {c c' : Nat} {t t' : Trait} (hne : c ≠ c') (h : Contact t t') : Clash (c, tag t) (c', tag t') := by
  obtain ⟨h₁, h₂⟩ := contact_tag h
  obtain ⟨⟨l, h₃, h₄⟩, -⟩ := h
  refine ⟨hne, h₁, ⟨(tag_leaf h₃).2, (tag_leaf h₄).2⟩, ?_⟩
  have := (tag_leaf h₃).2
  have := (tag_leaf h₄).2
  rcases h₂ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
  · omega
  · omega
  · exact h

/-- A pair in conflict between two contexts: the place and the context of each operation, the leaf, and the operation that orders them, a creation, an awaiting or an acquisition. -/
structure Pair where
  first : Nat × Nat
  second : Nat × Nat
  leaf : Nat
  creation : Option Nat
  awaiting : Option Nat
  acquisition : Option Nat
deriving DecidableEq, Repr

/-- What orders the operation `i` of `c` before the operation `j` of `d`. -/
def pairOf (ms js : List (Nat × Nat × Nat)) (hs : List (Nat × Nat × Nat × Nat)) (c i d j l : Nat) : Pair := ⟨(i, c), (j, d), l, (ms.find? fun e => decide (i ≤ e.1 ∧ e.2.1 = c ∧ e.2.2 = d)).map (·.1), (js.find? fun e => decide (e.1 ≤ j ∧ e.2.1 = c ∧ e.2.2 = d)).map (·.1), (hs.find? fun e => decide (i ≤ e.1 ∧ e.2.1 = c ∧ e.2.2.1 ≤ j ∧ e.2.2.2 = d)).map (·.2.2.1)⟩

/-- **The events in conflict of two contexts** (S2 C33, C44), in the order of the history, the copies of the constructions included. -/
def crossing (ms js : List (Nat × Nat × Nat)) (hs : List (Nat × Nat × Nat × Nat)) : List (Nat × Line Θ) → List Pair
  | [] => []
  | x :: ys => (ys.flatMap fun y => x.2.tags.flatMap fun e => y.2.tags.filterMap fun e' => if Clash e e' then some (pairOf ms js hs e.1 x.1 e'.1 y.1 e.2.2) else none) ++ crossing ms js hs ys

/-- Each two events in conflict are in the list. -/
theorem crossing_complete {ρ : Realization Θ} {ms js : List (Nat × Nat × Nat)} {hs : List (Nat × Nat × Nat × Nat)} : ∀ {ys : List (Nat × Happening Θ)}, (ys.Pairwise fun a b => a.1 < b.1) → ∀ x ∈ ys, ∀ y ∈ ys, x.1 < y.1 → ∀ e ∈ ρ.events x.2, ∀ e' ∈ ρ.events y.2, e.1 ≠ e'.1 → Contact e.2 e'.2 →
    pairOf ms js hs e.1 x.1 e'.1 y.1 (tag e.2).2 ∈ crossing ms js hs (ys.map fun p => (p.1, lineOf ρ p.2))
  | [], _, _, hx, _, _, _, _, _, _, _, _, _ => by cases hx
  | z :: ys, hs, x, hx, y, hy, hlt, e, he, e', he', hne, hc => by
    obtain ⟨hs₁, hs₂⟩ := List.pairwise_cons.1 hs
    rcases List.mem_cons.1 hx with ex | hx
    · rcases List.mem_cons.1 hy with ey | hy'
      · rw [ex, ey] at hlt; exact absurd hlt (Nat.lt_irrefl _)
      · subst ex
        exact List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hy', List.mem_flatMap.2 ⟨_, List.mem_map_of_mem he, List.mem_filterMap.2 ⟨_, List.mem_map_of_mem he', ite_eq_left (contact_clash hne hc)⟩⟩⟩)
    · rcases List.mem_cons.1 hy with ey | hy
      · rw [ey] at hlt; exact absurd (hs₁ x hx) (Nat.lt_asymm hlt)
      · exact List.mem_append_right _ (crossing_complete hs₂ x hx y hy hlt e he e' he' hne hc)

/-- The pairs of a list of operations. -/
def clashes (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) : List Pair := force (makes ys) fun ms => force (awaits ys) fun js => force (hands ρ ys) fun hs => force (ys.map fun p => (p.1, lineOf ρ p.2)) fun ls => crossing ms js hs ls

end

/-! ## The operations of a schedule -/

instance (o : MemOrder) : Decidable (ReleaseOrder o) := by unfold ReleaseOrder; infer_instance
instance (o : MemOrder) : Decidable (AcquireOrder o) := by unfold AcquireOrder; infer_instance

/-- **The computed conditions of a list of operations.** -/
def okay {Θ : Contracts} (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) : Bool := force (makes ys) fun ms => force (finishers ys) fun fs => force (awaits ys) fun js => force (hands ρ ys) fun hs => force (ys.map fun p => (p.1, lineOf ρ p.2)) fun ls =>
  decide (Follow (Orderly ms fs js hs) ls) && (decide (FedIn ρ (fun _ => none) ys) && decide (ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq))

theorem okay_iff {Θ : Contracts} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)} : okay ρ ys = true ↔ Follow (Orderly (makes ys) (finishers ys) (awaits ys) (hands ρ ys)) (ys.map fun p => (p.1, lineOf ρ p.2)) ∧ FedIn ρ (fun _ => none) ys ∧ ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq := by
  unfold okay
  simp only [Force.eq, Bool.and_eq_true, decide_eq_true_eq]

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach}

/-- The operations of a schedule, each with its place, from the place `n` on. -/
def chart (P : Program (capΘ at4 sat ends) Empty) : Nat → List (Nat × Obs) → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Happening (capΘ at4 sat ends))
  | _, [], _ => []
  | n, x :: xs, σ => ((happens (advance P x.1 x.2 σ).1 σ.st (advance P x.1 x.2 σ).2.st).toList.map (n, ·)) ++ chart P (n + 1) xs (advance P x.1 x.2 σ).2

/-- The same list given to `k`, with its states in evaluated form. -/
def gather {β : Type} (P : Program (capΘ at4 sat ends) Empty) : Nat → List (Nat × Nat) → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Happening (capΘ at4 sat ends)) → (List (Nat × Happening (capΘ at4 sat ends)) → β) → β
  | _, [], _, acc, k => k acc.reverse
  | n, x :: xs, σ, acc, k => force (n + 1) fun n' => refresh (advance P x.1 (hears P x σ) σ).1 (advance P x.1 (hears P x σ) σ).2.st fun st => match happens (advance P x.1 (hears P x σ) σ).1 σ.st st with
    | some y => gather P n' xs ⟨(advance P x.1 (hears P x σ) σ).2.Q, st⟩ ((n, y) :: acc) k
    | none => gather P n' xs ⟨(advance P x.1 (hears P x σ) σ).2.Q, st⟩ acc k

theorem gather_eq {β : Type} : ∀ {xs : List (Nat × Nat)} {n : Nat} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} {acc : List (Nat × Happening (capΘ at4 sat ends))} {k : List (Nat × Happening (capΘ at4 sat ends)) → β},
    gather P n xs σ acc k = k (acc.reverse ++ chart P n (tread P xs σ) σ)
  | [], _, _, _, _ => by simp [gather, tread, chart]
  | x :: xs, n, σ, acc, k => by
    unfold gather
    rw [Force.eq, refresh_eq]
    unfold tread chart
    cases happens (advance P x.1 (hears P x σ) σ).1 σ.st (advance P x.1 (hears P x σ) σ).2.st with
    | none => dsimp only; rw [gather_eq]; rfl
    | some y => dsimp only; rw [gather_eq]; simp

/-- The list of the operations comes first, then the conditions: the same computation, in two parts. -/
theorem gathered {P : Program (capΘ at4 sat ends) Empty} {xs : List (Nat × Nat)} {f : List (Nat × Happening (capΘ at4 sat ends)) → Bool} (h : (gather P 0 xs P.init [] some).any f = true) : gather P 0 xs P.init [] f = true := by rw [gather_eq] at h ⊢; exact h

theorem chart_lists : ∀ {ts : List (Nat × Obs)} {n : Nat} {σ : Config (Ctl (capΘ at4 sat ends) Empty)}, (∀ i x, (historyOf (cfgOf (trace P σ ts) (after P σ ts)) (actOf (trace P σ ts)) i = some x ↔ (n + i, x) ∈ chart P n ts σ)) ∧ ((chart P n ts σ).Pairwise fun a b => a.1 < b.1) ∧ ∀ z ∈ chart P n ts σ, n ≤ z.1
  | [], n, σ => ⟨fun i x => by simp [chart, historyOf, actOf, trace], .nil, nofun⟩
  | t :: ts, n, σ => by
    obtain ⟨h₁, h₂, h₃⟩ := chart_lists (ts := ts) (n := n + 1) (σ := (advance P t.1 t.2 σ).2)
    have hz : ∀ z ∈ (happens (advance P t.1 t.2 σ).1 σ.st (advance P t.1 t.2 σ).2.st).toList.map (n, ·), z.1 = n := fun z hz => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hz; rfl
    refine ⟨fun i x => ?_, List.pairwise_append.2 ⟨?_, h₂, fun a ha b hb => by rw [hz a ha]; exact h₃ b hb⟩, fun z h => (List.mem_append.1 h).elim (fun h => Nat.le_of_eq (hz z h).symm) fun h => Nat.le_of_succ_le (h₃ z h)⟩
    · unfold chart
      rw [List.mem_append]
      cases i with
      | zero =>
        have : cfgOf (trace P σ (t :: ts)) (after P σ (t :: ts)) 1 = (advance P t.1 t.2 σ).2 := by cases ts <;> rfl
        have e : historyOf (cfgOf (trace P σ (t :: ts)) (after P σ (t :: ts))) (actOf (trace P σ (t :: ts))) 0 = happens (advance P t.1 t.2 σ).1 σ.st (advance P t.1 t.2 σ).2.st := by unfold historyOf; rw [this]; rfl
        rw [e]
        constructor
        · exact fun h => .inl (List.mem_map.2 ⟨x, by rw [h]; exact .head _, rfl⟩)
        · rintro (h | h)
          · obtain ⟨y, hy, e⟩ := List.mem_map.1 h
            cases e
            exact Option.mem_toList.1 hy
          · exact absurd (h₃ _ h) (Nat.not_succ_le_self _)
      | succ i =>
        have := h₁ i x
        rw [Nat.add_assoc, Nat.add_comm 1 i] at this
        refine Iff.trans this ⟨.inr, fun h => h.resolve_left fun h => ?_⟩
        have := hz _ h
        dsimp only at this; omega
    · cases happens (advance P t.1 t.2 σ).1 σ.st (advance P t.1 t.2 σ).2.st with
      | none => exact .nil
      | some => exact .cons nofun .nil

/-- **An execution of the machine `m`** from the start of `P`, whose operations are `l`, whose last configuration satisfies `φ`, **and whose events are in order** (B7.23–30; S2 C34, C44–C47, C51.2(f)). -/
def Realized (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (l : List (Nat × Stride)) (φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ stridesOf h = l ∧ φ σ ∧ Conforms ρ (historyOf (cfgOf h σ) (actOf h)) (fun i => (cfgOf h σ i).st) h.length

theorem Realized.strolled {ρ : Realization (capΘ at4 sat ends)} {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} (h : Realized ρ P m l φ) : Strolled P m l φ := let ⟨h, σ, h₁, h₂, h₃, _⟩ := h; ⟨h, σ, h₁, h₂, h₃⟩

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- The computed conditions prove it, on the execution of a schedule. -/
theorem charted_run {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) {xs : List (Nat × Nat)} (hr : Run (Step P (Ext.empty _) m) (.running P.init) (trace P P.init (tread P xs P.init)) (.running (after P P.init (tread P xs P.init)))) (hg : gather P 0 xs P.init [] (okay ρ) = true) :
    Conforms ρ (historyOf (cfgOf (trace P P.init (tread P xs P.init)) (after P P.init (tread P xs P.init))) (actOf (trace P P.init (tread P xs P.init)))) (fun i => (cfgOf (trace P P.init (tread P xs P.init)) (after P P.init (tread P xs P.init)) i).st) (trace P P.init (tread P xs P.init)).length := by
  rw [gather_eq, List.reverse_nil, List.nil_append] at hg
  obtain ⟨g₁, g₂, hord⟩ := okay_iff.1 hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P xs P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hI := (run_proceeds hP hr).2
  obtain ⟨g₃, g₄, g₅⟩ := orderly_of hord hL hU g₁
  refine conforming hU hP.statics (by rw [hI]; rfl) (fun i hi => ?_) (fun i c d v st hx => ?_) g₃ g₄ g₅ (g₂.sources hL)
  · unfold historyOf actOf; rw [List.getElem?_eq_none hi]; rfl
  · unfold historyOf at hx
    obtain ⟨a, -, hx⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨_, _, _, e⟩ := happens_done hx; cases e

/-- **One pass of the schedule and the computed conditions prove it**, for both machines. -/
theorem charted {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (roam P .typed (phrases cs) P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) (hg : gather P 0 (phrases cs) P.init [] (okay ρ) = true) : Realized ρ P m l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := roam_spec h₁
  simp only [Prod.mk.injEq] at h₂
  have hr : Run (Step P (Ext.empty _) m) (.running P.init) _ (.running _) := runs_run (runs_any m h₃)
  exact ⟨_, _, hr, by rw [← h₂.1, h₄]; rfl, by rw [h₅]; exact of_decide_eq_true h₂.2, charted_run hP hr hg⟩

/-- The same for a program that registers a lock. -/
theorem charted_locked {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (wend P .typed (phrases cs) P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) (hg : gather P 0 (phrases cs) P.init [] (okay ρ) = true) : Realized ρ P m l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hr, h₄, h₅⟩ := wend_spec m h₁
  simp only [Prod.mk.injEq] at h₂
  exact ⟨_, _, hr, by rw [← h₂.1, h₄]; rfl, by rw [h₅]; exact of_decide_eq_true h₂.2, charted_run hP hr hg⟩

end

end Ern.Corpus.ControlFlow.Events
