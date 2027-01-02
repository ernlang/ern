import Ern.TypeSystem.Summaries

/-!
# The finite calculation of the summaries (TS-021)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-021.

* `atomsOf`, `table`: the finite vocabulary of the declarations: for each declaration and each property, `bad` and the pairs of a property and a formal parameter;
* `asksB`, `needsB`: the local rules on a set of entries, decided;
* `rounds`, `summary`: the entries established after `n` rounds from none, and the summary, after as many rounds as the vocabulary has entries. No concrete instantiation is enumerated;
* `closure_stable`: a monotone rule on a finite list is stable after as many rounds as the list has elements. So the calculation ends, and its bound decides nothing by itself: it is proved to be a fixed point;
* `Certificate`, `certified_iff`: a list of entries that one pass checks is the summary;
* `summary_iff`: **the calculation gives exactly the needs of `Ern.TypeSystem.Summaries`**, for declarations that are closed (`Closed`: each parameter that they name is one of their own). So it is the greatest solution for the guarantees, and the least one for the possible duty.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access

/-! ## A closure on a finite list -/

section closure
variable {α : Type} [DecidableEq α] (L : List α) (rule : List α → α → Bool)

/-- One round: what is established, and what the rule gives from it. -/
def round (T : List α) : List α := L.filter fun x => decide (x ∈ T) || rule T x

/-- The elements of `L` that `n` rounds establish, from none. -/
def rounds : Nat → List α
  | 0 => []
  | n + 1 => round L rule (rounds n)

variable {L rule}

theorem rounds_sub : ∀ n, ∀ x ∈ rounds L rule n, x ∈ L
  | 0, _, h => by cases h
  | _ + 1, _, h => (List.mem_filter.1 h).1

theorem rounds_succ (n : Nat) : ∀ x ∈ rounds L rule n, x ∈ rounds L rule (n + 1) := fun x h => List.mem_filter.2 ⟨rounds_sub n x h, by simp [h]⟩

omit [DecidableEq α] in
/-- Two filters of one list, one in the other, with the same length, are equal. -/
theorem filter_eq_of_length {l : List α} {p q : α → Bool} (h : ∀ x ∈ l, p x = true → q x = true) (hl : (l.filter q).length ≤ (l.filter p).length) : l.filter p = l.filter q := by
  have hs : (l.filter p).Sublist (l.filter q) := by
    induction l with
    | nil => exact .refl _
    | cons x l ih =>
      have ih' := fun hl => ih (fun y hy => h y (.tail _ hy)) hl
      have base : (l.filter p).Sublist (l.filter q) := by
        clear ih ih' hl
        induction l with
        | nil => exact .refl _
        | cons y l ih =>
          have hy := h y (.tail _ (.head _))
          have := ih fun z hz => h z (by rcases List.mem_cons.1 hz with rfl | hz; exact .head _; exact .tail _ (.tail _ hz))
          simp only [List.filter_cons]
          by_cases hp : p y = true
          · rw [ite_eq_left hp, ite_eq_left (hy hp)]; exact this.cons_cons _
          · rw [ite_eq_right hp]; split
            · exact this.cons _
            · exact this
      simp only [List.filter_cons]
      by_cases hp : p x = true
      · rw [ite_eq_left hp, ite_eq_left (h x (.head _) hp)]; exact base.cons_cons _
      · rw [ite_eq_right hp]; split
        · exact base.cons _
        · exact base
  exact hs.eq_of_length_le hl

/-- **The rounds are stable after as many of them as the list has elements** (TS-021): the calculation ends, whatever the rule is. -/
theorem closure_stable : ∀ n, L.length ≤ n → rounds L rule (n + 1) = rounds L rule n := by
  have step : ∀ n, rounds L rule (n + 1) = rounds L rule n → rounds L rule (n + 2) = rounds L rule (n + 1) := fun n h => by
    show round L rule _ = round L rule _
    rw [h]
  have key : ∀ n, rounds L rule (n + 1) = rounds L rule n ∨ n + 1 ≤ (rounds L rule (n + 1)).length := by
    intro n
    induction n with
    | zero =>
      by_cases h : (rounds L rule 1).length = 0
      · exact .inl (List.length_eq_zero_iff.1 h)
      · exact .inr (Nat.pos_of_ne_zero h)
    | succ n ih =>
      rcases ih with h | h
      · exact .inl (step n h)
      · by_cases hl : (rounds L rule (n + 2)).length ≤ (rounds L rule (n + 1)).length
        · refine .inl (filter_eq_of_length (l := L) (fun x hx hp => ?_) hl).symm
          have : x ∈ rounds L rule (n + 1) := List.mem_filter.2 ⟨hx, hp⟩
          simp [this]
        · exact .inr (Nat.lt_of_le_of_lt h (Nat.lt_of_not_le hl))
  intro n hn
  rcases key n with h | h
  · exact h
  · have : (rounds L rule (n + 1)).length ≤ L.length := List.length_filter_le _ _
    omega

/-- The stable set is closed under the rule. -/
theorem closure_closed {x : α} (hx : x ∈ L) (h : rule (rounds L rule L.length) x = true) : x ∈ rounds L rule L.length := by
  rw [← closure_stable L.length (Nat.le_refl _)]
  exact List.mem_filter.2 ⟨hx, by simp [h]⟩

end closure

/-! ## The vocabulary -/

variable (Γ : TypeCtx) (X : Edges)

def properties : List Property := [.copy, .ends, .transfer, .share, .duty]

theorem mem_properties (P : Property) : P ∈ properties := by cases P <;> decide

/-- The atoms of a declaration with `n` parameters (TS-021: "the finite vocabulary of pairs of property and formal parameter"), and `bad`. -/
def atomsOf (n : Nat) : List Need := .bad :: (List.range n).flatMap fun i => properties.map (.of · i)

/-- An entry of the table: a declaration, a property, and an atom. -/
abbrev Row := Nat × Property × Need

/-- The finite table of the declarations. -/
def table : List Row := Γ.decls.zipIdx.flatMap fun D => properties.flatMap fun P => (atomsOf D.1.kinds.length).map fun a => (D.2, P, a)

theorem mem_atoms {n : Nat} {a : Need} : a ∈ atomsOf n ↔ a = .bad ∨ ∃ P i, a = .of P i ∧ i < n := by
  simp only [atomsOf, List.mem_cons, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro (h | ⟨i, hi, P, -, rfl⟩)
    · exact .inl h
    · exact .inr ⟨P, i, rfl, hi⟩
  · rintro (h | ⟨P, i, rfl, hi⟩)
    · exact .inl h
    · exact .inr ⟨i, hi, P, mem_properties P, rfl⟩

theorem mem_table {d : Nat} {P : Property} {a : Need} : (d, P, a) ∈ table Γ ↔ ∃ D, Γ.decls[d]? = some D ∧ a ∈ atomsOf D.kinds.length := by
  simp only [table, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨D, i⟩, hD, Q, -, b, hb, e⟩
    cases e
    exact ⟨D, by simpa using List.mem_zipIdx_iff_getElem?.1 hD, hb⟩
  · rintro ⟨D, hD, ha⟩
    exact ⟨(D, d), List.mem_zipIdx_iff_getElem?.2 hD, P, mem_properties P, a, ha, rfl⟩

/-! ## The rules, decided on a set of entries -/

section
variable (T : List Row)

mutual
/-- The needs of a type, where the summaries of the declarations are read in `T`. -/
def asksB : Ty → Property → Need → Bool
  | .prim _, _, _ => false
  | .param i, P, a => decide (a = .of P i)
  | .array n t, P, a => !n.isZero && asksB t P a
  | .seq t, P, a => asksB t P a
  | .ptr m t, P, a => (decide (a = .bad) && decide (none ∈ X.access m P)) || properties.any fun Q => decide (some Q ∈ X.access m P) && asksB t Q a
  | .app d as, P, a => (decide (a = .bad) && decide ((d, P, .bad) ∈ T)) || argsB d P a as 0
/-- The needs that the arguments of an application bring, from the rank `k` on. -/
def argsB (d : Nat) (P : Property) (a : Need) : Args → Nat → Bool
  | .nil, _ => false
  | .ty t as, k => (properties.any fun Q => decide ((d, P, .of Q k) ∈ T) && asksB t Q a) || argsB d P a as (k + 1)
  | .const _ as, k => argsB d P a as (k + 1)
end

/-- The needs of a declaration. -/
def needsB (x : Row) : Bool := match Γ.decls[x.1]? with
  | none => false
  | some D => (decide (x.2.2 = .bad) && (D.restricts x.2.1 || decide (none ∈ X.through D x.2.1))) || properties.any fun Q => decide (some Q ∈ X.through D x.2.1) && D.parts.any fun t => asksB X T t Q x.2.2

end

/-- **The summary of the declarations** (TS-021): the table after as many rounds as it has entries. -/
def summary : List Row := rounds (table Γ) (needsB Γ X) (table Γ).length

/-! ## The calculation is the relation -/

/-- Each parameter that a type names is one of the `n` first. -/
inductive Ty.Within (n : Nat) : Ty → Prop where
  | prim {p : Prim} : Ty.Within n (.prim p)
  | param {i : Nat} : i < n → Ty.Within n (.param i)
  | array {c : Const} {t : Ty} : Ty.Within n t → Ty.Within n (.array c t)
  | seq {t : Ty} : Ty.Within n t → Ty.Within n (.seq t)
  | ptr {m : Mode} {t : Ty} : Ty.Within n t → Ty.Within n (.ptr m t)
  | app {d : Nat} {as : Args} : (∀ i t, as.tyAt i = some t → Ty.Within n t) → Ty.Within n (.app d as)

/-- The declarations are closed: each parameter that a part names is one of its declaration. -/
def Closed : Prop := ∀ (d : Nat) (D : Decl), Γ.decls[d]? = some D → ∀ t ∈ D.parts, t.Within D.kinds.length

variable {Γ X}

/-- The needs of a type, where the summaries of the declarations are read in `N`: the rules of `Asks`. -/
inductive AsksIn (X : Edges) (N : Nat → Property → Need → Prop) : Ty → Property → Need → Prop where
  | param {i : Nat} {P : Property} : AsksIn X N (.param i) P (.of P i)
  | array {n : Const} {t : Ty} {P : Property} {a : Need} : n.isZero = false → AsksIn X N t P a → AsksIn X N (.array n t) P a
  | seq {t : Ty} {P : Property} {a : Need} : AsksIn X N t P a → AsksIn X N (.seq t) P a
  | access {m : Mode} {t : Ty} {P : Property} : none ∈ X.access m P → AsksIn X N (.ptr m t) P .bad
  | target {m : Mode} {t : Ty} {P Q : Property} {a : Need} : some Q ∈ X.access m P → AsksIn X N t Q a → AsksIn X N (.ptr m t) P a
  | own {d : Nat} {as : Args} {P : Property} : N d P .bad → AsksIn X N (.app d as) P .bad
  | arg {d i : Nat} {as : Args} {P Q : Property} {t : Ty} {a : Need} : N d P (.of Q i) → as.tyAt i = some t → AsksIn X N t Q a → AsksIn X N (.app d as) P a

/-- Read in a part of the published needs, they are published needs. -/
theorem AsksIn.sound {N : Nat → Property → Need → Prop} (hN : ∀ d P a, N d P a → Needs Γ X d P a) {t : Ty} {P : Property} {a : Need} (h : AsksIn X N t P a) : Asks Γ X t P a := by
  induction h with
  | param => exact .param
  | array hn _ ih => exact .array hn ih
  | seq _ ih => exact .seq ih
  | access h => exact .access h
  | target h _ ih => exact .target h ih
  | own h => exact .own (hN _ _ _ h)
  | arg h ht _ ih => exact .arg (hN _ _ _ h) ht ih

/-- The atoms of a type that names the `n` first parameters are in the vocabulary of `n` parameters. -/
theorem AsksIn.atoms {N : Nat → Property → Need → Prop} {n : Nat} {t : Ty} {P : Property} {a : Need} (h : AsksIn X N t P a) (ht : t.Within n) : a ∈ atomsOf n := by
  induction h with
  | param => cases ht with | param h => exact mem_atoms.2 (.inr ⟨_, _, rfl, h⟩)
  | array _ _ ih => cases ht with | array h => exact ih h
  | seq _ ih => cases ht with | seq h => exact ih h
  | access | own => exact mem_atoms.2 (.inl rfl)
  | target _ _ ih => cases ht with | ptr h => exact ih h
  | arg _ hu _ ih => cases ht with | app h => exact ih (h _ _ hu)

section
variable {T : List Row}

mutual
/-- The decided rule of a type is the relation read in `T`. -/
theorem asksB_iff : ∀ (t : Ty) (P : Property) (a : Need), asksB X T t P a = true ↔ AsksIn X (fun d P a => (d, P, a) ∈ T) t P a
  | .prim _, _, _ => by simp only [asksB, Bool.false_eq_true, false_iff]; intro h; cases h
  | .param i, P, a => by
    simp only [asksB, decide_eq_true_eq]
    exact ⟨fun h => h ▸ .param, fun h => by cases h; rfl⟩
  | .array n t, P, a => by
    simp only [asksB, Bool.and_eq_true, Bool.not_eq_true', asksB_iff t]
    exact ⟨fun h => .array h.1 h.2, fun h => by cases h with | array h₁ h₂ => exact ⟨h₁, h₂⟩⟩
  | .seq t, P, a => by
    simp only [asksB, asksB_iff t]
    exact ⟨.seq, fun h => by cases h with | seq h => exact h⟩
  | .ptr m t, P, a => by
    simp only [asksB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, asksB_iff t]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨Q, -, h, h'⟩)
      · exact .access h
      · exact .target h h'
    · intro h
      cases h with
      | access h => exact .inl ⟨rfl, h⟩
      | target h h' => exact .inr ⟨_, mem_properties _, h, h'⟩
  | .app d as, P, a => by
    simp only [asksB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, argsB_iff as]
    constructor
    · rintro (⟨rfl, h⟩ | ⟨i, t, Q, ht, h, h'⟩)
      · exact .own h
      · exact .arg (by simpa using h) ht h'
    · intro h
      cases h with
      | own h => exact .inl ⟨rfl, h⟩
      | arg h ht h' => exact .inr ⟨_, _, _, ht, by simpa using h, h'⟩
theorem argsB_iff : ∀ (as : Args) {d : Nat} {P : Property} {a : Need} {k : Nat}, argsB X T d P a as k = true ↔ ∃ i t Q, as.tyAt i = some t ∧ (d, P, .of Q (k + i)) ∈ T ∧ AsksIn X (fun d P a => (d, P, a) ∈ T) t Q a
  | .nil, d, P, a, k => by simp [argsB, Args.tyAt]
  | .ty t as, d, P, a, k => by
    simp only [argsB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, asksB_iff t, argsB_iff as]
    constructor
    · rintro (⟨Q, -, h, h'⟩ | ⟨i, u, Q, hu, h, h'⟩)
      · exact ⟨0, t, Q, rfl, h, h'⟩
      · exact ⟨i + 1, u, Q, hu, by rw [show k + (i + 1) = k + 1 + i by omega]; exact h, h'⟩
    · rintro ⟨i, u, Q, hu, h, h'⟩
      cases i with
      | zero => cases hu; exact .inl ⟨Q, mem_properties Q, h, h'⟩
      | succ i => exact .inr ⟨i, u, Q, hu, by rw [show k + 1 + i = k + (i + 1) by omega]; exact h, h'⟩
  | .const c as, d, P, a, k => by
    simp only [argsB, argsB_iff as]
    constructor
    · rintro ⟨i, u, Q, hu, h, h'⟩; exact ⟨i + 1, u, Q, hu, by rw [show k + (i + 1) = k + 1 + i by omega]; exact h, h'⟩
    · rintro ⟨i, u, Q, hu, h, h'⟩
      cases i with
      | zero => cases hu
      | succ i => exact ⟨i, u, Q, hu, by rw [show k + 1 + i = k + (i + 1) by omega]; exact h, h'⟩
end

theorem needsB_iff {d : Nat} {P : Property} {a : Need} : needsB Γ X T (d, P, a) = true ↔ ∃ D, Γ.decls[d]? = some D ∧ ((a = .bad ∧ (D.restricts P = true ∨ none ∈ X.through D P)) ∨ ∃ Q, some Q ∈ X.through D P ∧ ∃ t ∈ D.parts, AsksIn X (fun d P a => (d, P, a) ∈ T) t Q a) := by
  unfold needsB
  cases hD : Γ.decls[d]? with
  | none => simp
  | some D =>
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, asksB_iff, Option.some.injEq, exists_eq_left']
    exact or_congr Iff.rfl ⟨fun ⟨Q, _, h⟩ => ⟨Q, h⟩, fun ⟨Q, h⟩ => ⟨Q, mem_properties Q, h⟩⟩

end

/-- Each entry that the calculation establishes is a need. -/
theorem summary_sound : ∀ n, ∀ x ∈ rounds (table Γ) (needsB Γ X) n, Needs Γ X x.1 x.2.1 x.2.2
  | 0, _, h => by cases h
  | n + 1, (d, P, a), h => by
    have h := (List.mem_filter.1 h).2
    rcases Bool.or_eq_true _ _ ▸ h with h | h
    · exact summary_sound n _ (of_decide_eq_true h)
    · obtain ⟨D, hD, ⟨rfl, h | h⟩ | ⟨Q, hQ, t, ht, h⟩⟩ := needsB_iff.1 h
      · exact .own hD h
      · exact .edge hD h
      · exact .part hD hQ ht (h.sound fun d P a h => summary_sound n (d, P, a) h)

/-- **The calculation gives exactly the published needs** (TS-021), for closed declarations. With `guaranteed_greatest` and `mayOwe_least`, it is the greatest solution for the guarantees and the least one for the possible duty; with `closure_stable`, it ends. -/
theorem summary_iff (hΓ : Closed Γ) {d : Nat} {P : Property} {a : Need} : (d, P, a) ∈ summary Γ X ↔ Needs Γ X d P a := by
  refine ⟨summary_sound _ _, fun h => ?_⟩
  have enter : ∀ {d D P a}, Γ.decls[d]? = some D → a ∈ atomsOf D.kinds.length → needsB Γ X (summary Γ X) (d, P, a) = true → (d, P, a) ∈ summary Γ X := fun hD ha h => closure_closed ((mem_table Γ).2 ⟨_, hD, ha⟩) h
  refine (needs_induct (Γ := Γ) (X := X) (M := fun t P a => AsksIn X (fun d P a => (d, P, a) ∈ summary Γ X) t P a) (N := fun d P a => (d, P, a) ∈ summary Γ X) .param .array .seq .access .target (fun h => AsksIn.own (N := fun d P a => (d, P, a) ∈ summary Γ X) h)
    (fun h ht ih => AsksIn.arg (N := fun d P a => (d, P, a) ∈ summary Γ X) h ht ih) ?_ ?_ ?_).2 h
  · exact fun hD hr => enter hD (mem_atoms.2 (.inl rfl)) (needsB_iff.2 ⟨_, hD, .inl ⟨rfl, .inl hr⟩⟩)
  · exact fun hD hn => enter hD (mem_atoms.2 (.inl rfl)) (needsB_iff.2 ⟨_, hD, .inl ⟨rfl, .inr hn⟩⟩)
  · exact fun hD hQ ht ih => enter hD (ih.atoms (hΓ _ _ hD _ ht)) (needsB_iff.2 ⟨_, hD, .inr ⟨_, hQ, _, ht, ih⟩⟩)

/-- A certificate of the summaries: a list of entries where each one comes from the earlier ones by the local rules (`justified`), and that the rules do not extend (`stable`). -/
structure Certificate (Γ : TypeCtx) (X : Edges) (S : List Row) : Prop where
  justified : ∀ i ∈ List.range S.length, (S[i]?).any (needsB Γ X (S.take i)) = true
  stable : ∀ x ∈ table Γ, needsB Γ X S x = true → x ∈ S

instance (S : List Row) : Decidable (Certificate Γ X S) := decidable_of_iff (_ ∧ _) ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩

/-- **A certified list is the summary** (TS-021), for closed declarations: one pass checks it, and no number of rounds is in question. -/
theorem certified_iff (hΓ : Closed Γ) {S : List Row} (hS : Certificate Γ X S) {d : Nat} {P : Property} {a : Need} : (d, P, a) ∈ S ↔ Needs Γ X d P a := by
  constructor
  · have key : ∀ n, ∀ x ∈ S.take n, Needs Γ X x.1 x.2.1 x.2.2 := by
      intro n
      induction n with
      | zero => intro x h; simp at h
      | succ n ih =>
        rintro ⟨d, P, a⟩ h
        rw [List.take_add_one, List.mem_append] at h
        rcases h with h | h
        · exact ih _ h
        · have hx : S[n]? = some (d, P, a) := by simpa using h
          have hj := hS.justified n (List.mem_range.2 (List.getElem?_eq_some_iff.1 hx).1)
          rw [hx] at hj
          obtain ⟨D, hD, ⟨rfl, h | h⟩ | ⟨Q, hQ, t, ht, h⟩⟩ := needsB_iff.1 (show needsB Γ X (S.take n) (d, P, a) = true from hj)
          · exact .own hD h
          · exact .edge hD h
          · exact .part hD hQ ht (h.sound fun d P a h => ih (d, P, a) h)
    exact fun h => key S.length (d, P, a) (by rw [List.take_length]; exact h)
  · intro h
    have enter : ∀ {d D P a}, Γ.decls[d]? = some D → a ∈ atomsOf D.kinds.length → needsB Γ X S (d, P, a) = true → (d, P, a) ∈ S := fun hD ha h => hS.stable _ ((mem_table Γ).2 ⟨_, hD, ha⟩) h
    refine (needs_induct (Γ := Γ) (X := X) (M := fun t P a => AsksIn X (fun d P a => (d, P, a) ∈ S) t P a) (N := fun d P a => (d, P, a) ∈ S) .param .array .seq .access .target (fun h => AsksIn.own (N := fun d P a => (d, P, a) ∈ S) h)
      (fun h ht ih => AsksIn.arg (N := fun d P a => (d, P, a) ∈ S) h ht ih) ?_ ?_ ?_).2 h
    · exact fun hD hr => enter hD (mem_atoms.2 (.inl rfl)) (needsB_iff.2 ⟨_, hD, .inl ⟨rfl, .inl hr⟩⟩)
    · exact fun hD hn => enter hD (mem_atoms.2 (.inl rfl)) (needsB_iff.2 ⟨_, hD, .inl ⟨rfl, .inr hn⟩⟩)
    · exact fun hD hQ ht ih => enter hD (ih.atoms (hΓ _ _ hD _ ht)) (needsB_iff.2 ⟨_, hD, .inr ⟨_, hQ, _, ht, ih⟩⟩)

/-- The needs of a type, from a list that gives the needs of the declarations: the calculated summary, or a certified one. -/
theorem asks_iff {S : List Row} (hS : ∀ {d P a}, (d, P, a) ∈ S ↔ Needs Γ X d P a) {t : Ty} {P : Property} {a : Need} : asksB X S t P a = true ↔ Asks Γ X t P a := by
  rw [asksB_iff]
  refine ⟨fun h => h.sound fun d P a h => hS.1 h, fun h => ?_⟩
  exact (needs_induct (Γ := Γ) (X := X) (M := fun t P a => AsksIn X (fun d P a => (d, P, a) ∈ S) t P a) (N := fun d P a => Needs Γ X d P a) .param .array .seq .access .target (fun h => AsksIn.own (N := fun d P a => (d, P, a) ∈ S) (hS.2 h))
    (fun h ht ih => AsksIn.arg (N := fun d P a => (d, P, a) ∈ S) (hS.2 h) ht ih) .own .edge (fun hD hQ ht ih => .part hD hQ ht (ih.sound fun d P a h => hS.1 h))).1 h

/-! ## A decided form of the closure of the declarations -/

mutual
def Ty.withinB (n : Nat) : Ty → Bool
  | .prim _ => true
  | .param i => decide (i < n)
  | .array _ t | .seq t | .ptr _ t => t.withinB n
  | .app _ as => as.withinB n
def Args.withinB (n : Nat) : Args → Bool
  | .nil => true
  | .ty t as => t.withinB n && as.withinB n
  | .const _ as => as.withinB n
end

mutual
theorem Ty.within_of {n : Nat} : ∀ {t : Ty}, t.withinB n = true → t.Within n
  | .prim _, _ => .prim
  | .param _, h => .param (of_decide_eq_true h)
  | .array _ _, h => .array (Ty.within_of h)
  | .seq _, h => .seq (Ty.within_of h)
  | .ptr _ _, h => .ptr (Ty.within_of h)
  | .app _ _, h => .app (Args.within_of h)
theorem Args.within_of {n : Nat} : ∀ {as : Args}, as.withinB n = true → ∀ i t, as.tyAt i = some t → t.Within n
  | .nil, _, _, _, h => by simp [Args.tyAt] at h
  | .ty u as, h, i, t, ht => by
    have h := (Bool.and_eq_true _ _).mp h
    cases i with
    | zero => cases ht; exact Ty.within_of h.1
    | succ i => exact Args.within_of h.2 i t ht
  | .const _ as, h, i, t, ht => by
    cases i with
    | zero => cases ht
    | succ i => exact Args.within_of (as := as) h i t ht
end

theorem closed_of (h : ∀ D ∈ Γ.decls, ∀ t ∈ D.parts, t.withinB D.kinds.length = true) : Closed Γ := fun _ D hD t ht => Ty.within_of (h D (List.mem_of_getElem? hD) t ht)

/-- **The published guarantee of a type without parameter is decided by one look at the summaries** (TS-017, TS-021: "A client evaluates the resulting summary"). -/
theorem has_iff {S : List Row} (hS : ∀ {d P a}, (d, P, a) ∈ S ↔ Needs Γ X d P a) {t : Ty} {P : Property} (ht : t.Within 0) : Has Γ X t P ↔ asksB X S t P .bad = false := by
  rw [← Bool.not_eq_true, asks_iff hS]
  refine ⟨fun h => h _, fun h a ha => ?_⟩
  rcases mem_atoms.1 (((asksB_iff _ _ _).1 ((asks_iff hS).2 ha)).atoms ht) with rfl | ⟨_, _, _, h'⟩
  · exact h ha
  · exact absurd h' (Nat.not_lt_zero _)

end Ern.TypeSystem
