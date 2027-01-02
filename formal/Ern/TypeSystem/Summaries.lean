import Ern.TypeSystem.Types

/-!
# The published summaries (TS-017 to TS-022, TS-025)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-017 to TS-022 and TS-025. One summary for each parametric declaration, on a finite vocabulary: the pairs of a property and a formal parameter, and one atom that no argument satisfies.

* `Property`, `Need`: the four universal guarantees and the possible duty; what one of them asks of a parameter, or `bad`. For a guarantee, `bad` is the impossible requirement; for the duty, it is an own producer;
* `Edges`: what an access, a shared cell and an owner ask of their target. Their contents for the transfer and the sharing belong to the concurrent part (TS-020), so they are a parameter, with the laws that TS-018 and TS-019 fix (`Edges.Lawful`);
* `Asks`, `Needs`: the needs of a type and of a declaration, as the least relations closed under the local rules. `Guaranteed` and `MayOwe`: what the summary says of an application, for given properties of the arguments;
* `guaranteed_fixed`, `guaranteed_greatest`, `mayOwe_fixed`, `mayOwe_least`: the guarantees are the greatest solution of the local equations, and the possible duty is the least one (TS-021);
* `Unfolds`, `published_sound`, `no_producer_lost`: what is published holds for every component that the unfolding of an instance reaches, recursion included, and no producer that it reaches is left out (TS-017 to TS-022). The converse is not claimed: a formal length is not tested (TS-022);
* `passing`: the mode of an unmarked value parameter, resolved from the declaration and its constraints (TS-025).

The computation of the summaries is in `Ern.TypeSystem.Calculation`. A summary certifies no request: an ordinary use still has its own checks (TS-001, TS-017).
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access

/-! ## The vocabulary (TS-021) -/

/-- The published properties (TS-017): ordinary copy, implicit end, transfer across contexts and sharing, which are guarantees, and the possible duty, which is a possibility. -/
inductive Property where
  | copy
  | ends
  | transfer
  | share
  | duty
deriving DecidableEq, Repr

/-- An atom of a summary (TS-021): `bad`, which no argument satisfies, or the property `P` of the parameter `i`. -/
inductive Need where
  | bad
  | of (P : Property) (i : Nat)
deriving DecidableEq, Repr

/-- What an edge asks of its target: `none` is `bad`, and `some P` the property `P`. -/
abbrev Ask := Option Property

/-- What the constructors that hold an access, a shared cell or a separate storage ask of their target (TS-018 to TS-020), for each property. -/
structure Edges where
  access : Mode → Property → List Ask
  cell : Sharing → Property → List Ask
  box : Property → List Ask

/-- What TS-018 and TS-019 fix of these edges, whatever the concurrent part decides of the transfer and of the sharing:

* an installed access, a `SharedMutable` leaf of any discipline and an ownership are never duplicated by an ordinary copy;
* a borrow carries neither the duty of its target nor a condition on its implicit end;
* the duty and the implicit end of owned and shared contents are those of their carrier. -/
structure Edges.Lawful (X : Edges) : Prop where
  access_copy : ∀ m, none ∈ X.access m .copy
  cell_copy : ∀ k, none ∈ X.cell k .copy
  box_copy : none ∈ X.box .copy
  access_duty : ∀ m, X.access m .duty = []
  access_ends : ∀ m, X.access m .ends = []
  cell_duty : ∀ k, X.cell k .duty = [some .duty]
  box_duty : X.box .duty = [some .duty]
  cell_ends : ∀ k, some .ends ∈ X.cell k .ends
  box_ends : some .ends ∈ X.box .ends

/-- The types that a declaration contains, in place or not, with the edge that leads to each one (TS-017: "Inspect the complete declaration, including private fields"). A synonym is transparent; every alternative counts (TS-019). -/
def Decl.parts (D : Decl) : List Ty := match D.body with
  | .alias t => [t]
  | .struct fs => fs.map (·.2)
  | .enum alts => alts.flatMap (·.2)
  | .box t | .cell _ t => [t]

/-- What the constructor of a declaration asks of each of its parts, for a property. -/
def Edges.through (X : Edges) (D : Decl) (P : Property) : List Ask := match D.body with
  | .box _ => X.box P
  | .cell k _ => X.cell k P
  | _ => [some P]

/-- The own restriction of a declaration (TS-017, TS-019): what its contract does not permit. A producer of duty is never copied nor ended implicitly, and it is the own producer of its duty. -/
def Decl.restricts (D : Decl) : Property → Bool
  | .copy => !D.permits.copy || D.duty
  | .ends => !D.permits.ends || D.duty
  | .transfer => !D.permits.transfer
  | .share => !D.permits.share
  | .duty => D.duty

/-- The length is the resolved constant 0 (TS-022). A formal length is not tested. -/
def Const.isZero : Const → Bool
  | .val _ (.int 0) => true
  | _ => false

/-! ## The needs, as least relations -/

variable (Γ : TypeCtx) (X : Edges)

mutual
/-- **The type `t` needs `a` for the property `P`** (TS-018 to TS-022). For a parameter, it is this property of it; for an array whose length is not resolved to zero, that of its elements; for an application, the summary of its declaration, where each formal need is replaced by the needs of the argument (TS-021: "substitute the
argument summary for each corresponding formal requirement"). -/
inductive Asks : Ty → Property → Need → Prop where
  | param {i : Nat} {P : Property} : Asks (.param i) P (.of P i)
  | array {n : Const} {t : Ty} {P : Property} {a : Need} : n.isZero = false → Asks t P a → Asks (.array n t) P a
  | seq {t : Ty} {P : Property} {a : Need} : Asks t P a → Asks (.seq t) P a
  | access {m : Mode} {t : Ty} {P : Property} : none ∈ X.access m P → Asks (.ptr m t) P .bad
  | target {m : Mode} {t : Ty} {P Q : Property} {a : Need} : some Q ∈ X.access m P → Asks t Q a → Asks (.ptr m t) P a
  | own {d : Nat} {as : Args} {P : Property} : Needs d P .bad → Asks (.app d as) P .bad
  | arg {d i : Nat} {as : Args} {P Q : Property} {t : Ty} {a : Need} : Needs d P (.of Q i) → as.tyAt i = some t → Asks t Q a → Asks (.app d as) P a
/-- **The summary of a declaration** (TS-017, TS-021): its own restriction, what its constructor refuses, and the needs of its parts through this constructor. -/
inductive Needs : Nat → Property → Need → Prop where
  | own {d : Nat} {D : Decl} {P : Property} : Γ.decls[d]? = some D → D.restricts P = true → Needs d P .bad
  | edge {d : Nat} {D : Decl} {P : Property} : Γ.decls[d]? = some D → none ∈ X.through D P → Needs d P .bad
  | part {d : Nat} {D : Decl} {t : Ty} {P Q : Property} {a : Need} : Γ.decls[d]? = some D → some Q ∈ X.through D P → t ∈ D.parts → Asks t Q a → Needs d P a
end

/-! ## What a summary says -/

/-- The properties of the parameters, for an application: for a guarantee, it holds; for the duty, it is possible. -/
abbrev Given := Nat → Property → Prop

/-- The atom is satisfied by the given properties: `bad` never is. -/
def Need.Met (ρ : Given) : Need → Prop
  | .bad => False
  | .of P i => ρ i P

/-- The atom produces a possible duty under the given properties: an own producer does. -/
def Need.Produces (ρ : Given) : Need → Prop
  | .bad => True
  | .of P i => ρ i P

/-- **The published guarantee** `P` of the declaration `d` under the given properties of its arguments: every need is met. -/
def Guaranteed (d : Nat) (P : Property) (ρ : Given) : Prop := ∀ a, Needs Γ X d P a → a.Met ρ

/-- **The published possible duty** of the declaration `d`: one of its producers is there. -/
def MayOwe (d : Nat) (ρ : Given) : Prop := ∃ a, Needs Γ X d .duty a ∧ a.Produces ρ

/-- A family of guarantees, one for each declaration, property and given properties; and one of possible duties. -/
abbrev Family := Nat → Property → Given → Prop
abbrev Duties := Nat → Given → Prop

mutual
/-- The guarantee `P` of a type, where the applications are read in the family `G`: the local equation of TS-021, a conjunction. -/
def holdsIn (G : Family) (ρ : Given) : Ty → Property → Prop
  | .prim _, _ => True
  | .param i, P => ρ i P
  | .array n t, P => n.isZero = false → holdsIn G ρ t P
  | .seq t, P => holdsIn G ρ t P
  | .ptr m t, P => none ∉ X.access m P ∧ ∀ Q, some Q ∈ X.access m P → holdsIn G ρ t Q
  | .app d as, P => G d P (givenBy G ρ as)
/-- The properties of the arguments of an application. An index without a type argument has no requirement. -/
def givenBy (G : Family) (ρ : Given) : Args → Given
  | .nil => fun _ _ => True
  | .ty t as => fun i P => match i with | 0 => holdsIn G ρ t P | i + 1 => givenBy G ρ as i P
  | .const _ as => fun i P => match i with | 0 => True | i + 1 => givenBy G ρ as i P
end

mutual
/-- The possible duty of a type, where the applications are read in the family `G`: the local equation of TS-021, a disjunction. -/
def owesIn (G : Duties) (ρ : Nat → Prop) : Ty → Prop
  | .prim _ => False
  | .param i => ρ i
  | .array n t => n.isZero = false ∧ owesIn G ρ t
  | .seq t => owesIn G ρ t
  | .ptr _ _ => False
  | .app d as => G d fun i _ => owedBy G ρ as i
def owedBy (G : Duties) (ρ : Nat → Prop) : Args → Nat → Prop
  | .nil => fun _ => False
  | .ty t as => fun i => match i with | 0 => owesIn G ρ t | i + 1 => owedBy G ρ as i
  | .const _ as => fun i => match i with | 0 => False | i + 1 => owedBy G ρ as i
end

/-- **The local equation of a guarantee** (TS-021): the own contract permits it, no edge refuses it, and every part has what the constructor asks of it. -/
def guaranteeStep (G : Family) : Family := fun d P ρ => ∀ D, Γ.decls[d]? = some D → D.restricts P = false ∧ none ∉ X.through D P ∧ ∀ Q, some Q ∈ X.through D P → ∀ t ∈ D.parts, holdsIn X G ρ t Q

/-- **The local equation of the possible duty** (TS-019, TS-021): an own producer, or a part that may owe. -/
def dutyStep (G : Duties) : Duties := fun d ρ => ∃ D, Γ.decls[d]? = some D ∧ (D.duty = true ∨ ∃ t ∈ D.parts, owesIn G (fun i => ρ i .duty) t)

variable {Γ X}

/-- The joint induction on the two relations. -/
theorem needs_induct {M : Ty → Property → Need → Prop} {N : Nat → Property → Need → Prop} (param : ∀ {i P}, M (.param i) P (.of P i)) (array : ∀ {n t P a}, n.isZero = false → M t P a → M (.array n t) P a) (seq : ∀ {t P a}, M t P a → M (.seq t) P a)
    (access : ∀ {m t P}, none ∈ X.access m P → M (.ptr m t) P .bad) (target : ∀ {m t P Q a}, some Q ∈ X.access m P → M t Q a → M (.ptr m t) P a) (own : ∀ {d as P}, N d P .bad → M (.app d as) P .bad)
    (arg : ∀ {d i as P Q t a}, N d P (.of Q i) → as.tyAt i = some t → M t Q a → M (.app d as) P a) (self : ∀ {d D P}, Γ.decls[d]? = some D → D.restricts P = true → N d P .bad) (edge : ∀ {d D P}, Γ.decls[d]? = some D → none ∈ X.through D P → N d P .bad)
    (part : ∀ {d D t P Q a}, Γ.decls[d]? = some D → some Q ∈ X.through D P → t ∈ D.parts → M t Q a → N d P a) : (∀ {t P a}, Asks Γ X t P a → M t P a) ∧ ∀ {d P a}, Needs Γ X d P a → N d P a :=
  ⟨fun h => Asks.rec (motive_1 := fun t P a _ => M t P a) (motive_2 := fun d P a _ => N d P a) param (fun hn _ ih => array hn ih) (fun _ ih => seq ih) access (fun hQ _ ih => target hQ ih) (fun _ ih => own ih) (fun _ ht _ ih₁ ih₂ => arg ih₁ ht ih₂) self edge (fun hD hQ ht _ ih => part hD hQ ht ih) h,
    fun h => Needs.rec (motive_1 := fun t P a _ => M t P a) (motive_2 := fun d P a _ => N d P a) param (fun hn _ ih => array hn ih) (fun _ ih => seq ih) access (fun hQ _ ih => target hQ ih) (fun _ ih => own ih) (fun _ ht _ ih₁ ih₂ => arg ih₁ ht ih₂) self edge (fun hD hQ ht _ ih => part hD hQ ht ih) h⟩

/-! ## The guarantees are the greatest solution (TS-021) -/

mutual
theorem holdsIn_guaranteed {ρ : Given} : ∀ (t : Ty) (P : Property), holdsIn X (Guaranteed Γ X) ρ t P ↔ ∀ a, Asks Γ X t P a → a.Met ρ
  | .prim _, P => by simp only [holdsIn, true_iff]; intro a h; cases h
  | .param i, P => by
    simp only [holdsIn]
    exact ⟨fun h a ha => by cases ha; exact h, fun h => h _ .param⟩
  | .array n t, P => by
    simp only [holdsIn, holdsIn_guaranteed t P]
    exact ⟨fun h a ha => by cases ha with | array hn ha => exact h hn a ha, fun h hn a ha => h a (.array hn ha)⟩
  | .seq t, P => by
    simp only [holdsIn, holdsIn_guaranteed t P]
    exact ⟨fun h a ha => by cases ha with | seq ha => exact h a ha, fun h a ha => h a (.seq ha)⟩
  | .ptr m t, P => by
    simp only [holdsIn]
    constructor
    · rintro ⟨h₁, h₂⟩ a ha
      cases ha with
      | access h => exact absurd h h₁
      | target hQ ha => exact (holdsIn_guaranteed t _).1 (h₂ _ hQ) a ha
    · exact fun h => ⟨fun hn => h _ (.access hn), fun Q hQ => (holdsIn_guaranteed t Q).2 fun a ha => h a (.target hQ ha)⟩
  | .app d as, P => by
    simp only [holdsIn]
    constructor
    · intro h a ha
      cases ha with
      | own hn => exact (h _ hn).elim
      | arg hn ht ha => exact (givenBy_guaranteed as _ _).1 (h _ hn) _ ht a ha
    · intro h a ha
      cases a with
      | bad => exact h _ (.own ha)
      | of Q i => exact (givenBy_guaranteed as i Q).2 fun t ht a' ha' => h a' (.arg ha ht ha')
theorem givenBy_guaranteed {ρ : Given} : ∀ (as : Args) (i : Nat) (P : Property), givenBy X (Guaranteed Γ X) ρ as i P ↔ ∀ t, as.tyAt i = some t → ∀ a, Asks Γ X t P a → a.Met ρ
  | .nil, i, P => by simp [givenBy, Args.tyAt]
  | .ty t as, 0, P => by simp [givenBy, Args.tyAt, holdsIn_guaranteed t P]
  | .ty t as, i + 1, P => by simpa [givenBy, Args.tyAt] using givenBy_guaranteed as i P
  | .const c as, 0, P => by simp [givenBy, Args.tyAt]
  | .const c as, i + 1, P => by simpa [givenBy, Args.tyAt] using givenBy_guaranteed as i P
end

/-- **The published guarantees are a solution of the local equations** (TS-021). -/
theorem guaranteed_fixed {d : Nat} {P : Property} {ρ : Given} : Guaranteed Γ X d P ρ ↔ guaranteeStep Γ X (Guaranteed Γ X) d P ρ := by
  constructor
  · refine fun h D hD => ⟨Bool.eq_false_iff.2 fun hr => h _ (.own hD hr), fun hn => h _ (.edge hD hn), fun Q hQ t ht => (holdsIn_guaranteed t Q).2 fun a ha => h a (.part hD hQ ht ha)⟩
  · intro h a ha
    cases ha with
    | own hD hr => rw [(h _ hD).1] at hr; cases hr
    | edge hD hn => exact absurd hn (h _ hD).2.1
    | part hD hQ ht ha => exact (holdsIn_guaranteed _ _).1 ((h _ hD).2.2 _ hQ _ ht) a ha

theorem givenBy_get {G : Family} {ρ : Given} : ∀ {as : Args} {i : Nat} {t : Ty} {P : Property}, as.tyAt i = some t → givenBy X G ρ as i P → holdsIn X G ρ t P
  | .ty _ _, 0, _, _, h, h' => by cases h; simpa only [givenBy] using h'
  | .ty _ as, i + 1, _, _, h, h' => givenBy_get (as := as) (i := i) h (by simpa only [givenBy] using h')
  | .const _ as, i + 1, _, _, h, h' => givenBy_get (as := as) (i := i) h (by simpa only [givenBy] using h')
  | .nil, _, _, _, h, _ | .const _ _, 0, _, _, h, _ => by simp [Args.tyAt] at h

/-- **They are the greatest one** (TS-021: "take the greatest fixed point of the local restrictions and substituted requirements"): a family that implies its own local equations implies the published one, whatever the given properties are. -/
theorem guaranteed_greatest {G : Family} (hG : ∀ d P ρ, G d P ρ → guaranteeStep Γ X G d P ρ) {d : Nat} {P : Property} {ρ : Given} (h : G d P ρ) : Guaranteed Γ X d P ρ := by
  intro a ha
  refine (needs_induct (Γ := Γ) (X := X) (M := fun t P a => ∀ ρ, holdsIn X G ρ t P → a.Met ρ) (N := fun d P a => ∀ ρ, G d P ρ → a.Met ρ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 ha ρ h
  · intro i P ρ h; simpa only [holdsIn, Need.Met] using h
  · intro n t P a hn ih ρ h; simp only [holdsIn] at h; exact ih ρ (h hn)
  · intro t P a ih ρ h; simp only [holdsIn] at h; exact ih ρ h
  · intro m t P hn ρ h; simp only [holdsIn] at h; exact absurd hn h.1
  · intro m t P Q a hQ ih ρ h; simp only [holdsIn] at h; exact ih ρ (h.2 Q hQ)
  · intro d as P ih ρ h; simp only [holdsIn] at h; exact (ih _ h).elim
  · intro d i as P Q t a ih₁ ht ih₂ ρ h; simp only [holdsIn] at h; exact ih₂ ρ (givenBy_get ht (ih₁ _ h))
  · intro d D P hD hr ρ h; rw [((hG _ _ _ h) D hD).1] at hr; cases hr
  · intro d D P hD hn ρ h; exact absurd hn ((hG _ _ _ h) D hD).2.1
  · intro d D t P Q a hD hQ ht ih ρ h; exact ih ρ (((hG _ _ _ h) D hD).2.2 Q hQ t ht)

/-! ## The possible duty is the least solution (TS-021) -/

section
variable (hX : X.Lawful)
include hX

theorem through_duty (D : Decl) : X.through D .duty = [some .duty] := by
  unfold Edges.through; split
  · exact hX.box_duty
  · exact hX.cell_duty _
  · rfl

/-- The producers of a duty are own ones, or the duties of parameters. -/
theorem duty_atoms : (∀ {t P a}, Asks Γ X t P a → P = .duty → a = .bad ∨ ∃ i, a = .of .duty i) ∧ ∀ {d P a}, Needs Γ X d P a → P = .duty → a = .bad ∨ ∃ i, a = .of .duty i := by
  refine needs_induct (fun h => .inr ⟨_, by subst h; rfl⟩) (fun _ ih => ih) (fun ih => ih) (fun _ _ => .inl rfl) (fun hQ _ h => by subst h; rw [hX.access_duty] at hQ; cases hQ) (fun _ _ => .inl rfl)
    (fun ih₁ _ ih₂ h => ?_) (fun _ _ _ => .inl rfl) (fun _ _ _ => .inl rfl) (fun _ hQ _ ih h => by subst h; rw [through_duty hX] at hQ; cases List.mem_singleton.1 hQ; exact ih rfl)
  rcases ih₁ h with h | ⟨_, h⟩
  · cases h
  · cases h; exact ih₂ rfl

set_option linter.unusedSectionVars false in
mutual
theorem owesIn_mayOwe {ρ : Given} : ∀ t : Ty, owesIn (MayOwe Γ X) (fun i => ρ i .duty) t ↔ ∃ a, Asks Γ X t .duty a ∧ a.Produces ρ
  | .prim _ => by simp only [owesIn, false_iff]; rintro ⟨_, h, _⟩; cases h
  | .param i => by
    simp only [owesIn]
    exact ⟨fun h => ⟨_, .param, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩
  | .array n t => by
    simp only [owesIn, owesIn_mayOwe t]
    exact ⟨fun ⟨hn, a, h, h'⟩ => ⟨a, .array hn h, h'⟩, fun ⟨a, h, h'⟩ => by cases h with | array hn h => exact ⟨hn, a, h, h'⟩⟩
  | .seq t => by
    simp only [owesIn, owesIn_mayOwe t]
    exact ⟨fun ⟨a, h, h'⟩ => ⟨a, .seq h, h'⟩, fun ⟨a, h, h'⟩ => by cases h with | seq h => exact ⟨a, h, h'⟩⟩
  | .ptr m t => by
    simp only [owesIn, false_iff]
    rintro ⟨a, h, -⟩
    cases h with
    | access h | target h _ => rw [hX.access_duty] at h; cases h
  | .app d as => by
    simp only [owesIn]
    constructor
    · rintro ⟨b, hb, h⟩
      cases b with
      | bad => exact ⟨.bad, .own hb, trivial⟩
      | of Q i =>
        rcases (duty_atoms hX).2 hb rfl with e | ⟨_, e⟩ <;> cases e
        obtain ⟨t, ht, a, ha, h'⟩ := (owedBy_mayOwe as i).1 h
        exact ⟨a, .arg hb ht ha, h'⟩
    · rintro ⟨a, h, h'⟩
      cases h with
      | own hb => exact ⟨.bad, hb, trivial⟩
      | arg hb ht ha =>
        rcases (duty_atoms hX).2 hb rfl with e | ⟨_, e⟩ <;> cases e
        exact ⟨_, hb, (owedBy_mayOwe as _).2 ⟨_, ht, a, ha, h'⟩⟩
theorem owedBy_mayOwe {ρ : Given} : ∀ (as : Args) (i : Nat), owedBy (MayOwe Γ X) (fun i => ρ i .duty) as i ↔ ∃ t, as.tyAt i = some t ∧ ∃ a, Asks Γ X t .duty a ∧ a.Produces ρ
  | .nil, i => by simp [owedBy, Args.tyAt]
  | .ty t as, 0 => by simp [owedBy, Args.tyAt, owesIn_mayOwe t]
  | .ty t as, i + 1 => by simpa [owedBy, Args.tyAt] using owedBy_mayOwe as i
  | .const c as, 0 => by simp [owedBy, Args.tyAt]
  | .const c as, i + 1 => by simpa [owedBy, Args.tyAt] using owedBy_mayOwe as i
end

/-- **The published possible duty is a solution of the local equations** (TS-019, TS-021). -/
theorem mayOwe_fixed {d : Nat} {ρ : Given} : MayOwe Γ X d ρ ↔ dutyStep Γ (MayOwe Γ X) d ρ := by
  constructor
  · rintro ⟨a, h, h'⟩
    cases h with
    | own hD hr => exact ⟨_, hD, .inl hr⟩
    | edge hD hn => rw [through_duty hX] at hn; cases List.mem_singleton.1 hn
    | part hD hQ ht ha => rw [through_duty hX] at hQ; cases List.mem_singleton.1 hQ; exact ⟨_, hD, .inr ⟨_, ht, (owesIn_mayOwe hX _).2 ⟨a, ha, h'⟩⟩⟩
  · rintro ⟨D, hD, h | ⟨t, ht, h⟩⟩
    · exact ⟨.bad, .own hD h, trivial⟩
    · obtain ⟨a, ha, h'⟩ := (owesIn_mayOwe hX t).1 h
      exact ⟨a, .part hD (by rw [through_duty hX]; exact List.mem_singleton_self _) ht ha, h'⟩

/-- **It is the least one** (TS-021: "First compute the least fixed point for possible duties starting with no producer. A closed cycle without a producer creates no duty"): each family that contains what its local equations give contains the published one. -/
theorem mayOwe_least {G : Duties} (hG : ∀ d ρ, dutyStep Γ G d ρ → G d ρ) {d : Nat} {ρ : Given} (h : MayOwe Γ X d ρ) : G d ρ := by
  have get : ∀ {as : Args} {i : Nat} {t : Ty} {ρ : Nat → Prop}, as.tyAt i = some t → owesIn G ρ t → owedBy G ρ as i := by
    intro as i t ρ
    induction as using Args.rec (motive_1 := fun _ => True) generalizing i with
    | nil => intro h; simp [Args.tyAt] at h
    | ty u as _ ih => cases i with
      | zero => intro h h'; cases h; simpa only [owedBy] using h'
      | succ i => intro h h'; simpa only [owedBy] using ih h h'
    | const c as ih => cases i with
      | zero => intro h; simp [Args.tyAt] at h
      | succ i => intro h h'; simpa only [owedBy] using ih h h'
    | _ => trivial
  obtain ⟨a, ha, h'⟩ := h
  have key := needs_induct (Γ := Γ) (X := X) (M := fun t P a => P = .duty → (a = .bad ∨ ∃ i, a = .of .duty i) ∧ ∀ ρ : Given, a.Produces ρ → owesIn G (fun i => ρ i .duty) t)
    (N := fun d P a => P = .duty → (a = .bad ∨ ∃ i, a = .of .duty i) ∧ ∀ ρ : Given, a.Produces ρ → G d ρ) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (key.2 ha rfl).2 ρ h'
  · intro i P hP; subst hP; exact ⟨.inr ⟨i, rfl⟩, fun ρ h => by simpa only [owesIn, Need.Produces] using h⟩
  · intro n t P a hn ih hP; exact ⟨(ih hP).1, fun ρ h => by simp only [owesIn]; exact ⟨hn, (ih hP).2 ρ h⟩⟩
  · intro t P a ih hP; exact ⟨(ih hP).1, fun ρ h => by simp only [owesIn]; exact (ih hP).2 ρ h⟩
  · intro m t P hn hP; subst hP; rw [hX.access_duty] at hn; cases hn
  · intro m t P Q a hQ _ hP; subst hP; rw [hX.access_duty] at hQ; cases hQ
  · intro d as P ih hP; exact ⟨.inl rfl, fun ρ _ => by simp only [owesIn]; exact (ih hP).2 _ trivial⟩
  · intro d i as P Q t a ih₁ ht ih₂ hP
    obtain ⟨h₁, h₂⟩ := ih₁ hP
    rcases h₁ with e | ⟨_, e⟩ <;> cases e
    obtain ⟨h₃, h₄⟩ := ih₂ rfl
    exact ⟨h₃, fun ρ h => by simp only [owesIn]; exact h₂ (fun i _ => owedBy G (fun i => ρ i .duty) as i) (get ht (h₄ ρ h))⟩
  · intro d D P hD hr hP; subst hP; exact ⟨.inl rfl, fun ρ _ => hG _ _ ⟨D, hD, .inl hr⟩⟩
  · intro d D P _ hn hP; subst hP; rw [through_duty hX] at hn; cases List.mem_singleton.1 hn
  · intro d D t P Q a hD hQ ht ih hP; subst hP; rw [through_duty hX] at hQ; cases List.mem_singleton.1 hQ
    exact ⟨(ih rfl).1, fun ρ h => hG _ _ ⟨D, hD, .inr ⟨t, ht, (ih rfl).2 ρ h⟩⟩⟩

/-! ## The guarantees respect the duty (TS-018, TS-019, TS-021) -/

/-- **Where an implicit end is guaranteed, no duty is possible** (TS-019; TS-021: "respecting the duty bounds"), if the given properties of the arguments agree: each producer of a duty is a need that fails the implicit end. -/
theorem ends_no_duty {d : Nat} {ρ : Given} (hρ : ∀ i, ρ i .ends → ¬ ρ i .duty) (h : Guaranteed Γ X d .ends ρ) : ¬ MayOwe Γ X d ρ := by
  have key := needs_induct (Γ := Γ) (X := X) (M := fun t P a => P = .duty → (a = .bad ∧ Asks Γ X t .ends .bad) ∨ ∃ i, a = .of .duty i ∧ Asks Γ X t .ends (.of .ends i))
    (N := fun d P a => P = .duty → (a = .bad ∧ Needs Γ X d .ends .bad) ∨ ∃ i, a = .of .duty i ∧ Needs Γ X d .ends (.of .ends i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, ha, h'⟩
    rcases key.2 ha rfl with ⟨-, hn⟩ | ⟨i, rfl, hn⟩
    · exact h _ hn
    · exact hρ i (h _ hn) h'
  · intro i P hP; subst hP; exact .inr ⟨i, rfl, .param⟩
  · intro n t P a hn ih hP; exact (ih hP).imp (fun h => ⟨h.1, .array hn h.2⟩) fun ⟨i, h, h'⟩ => ⟨i, h, .array hn h'⟩
  · intro t P a ih hP; exact (ih hP).imp (fun h => ⟨h.1, .seq h.2⟩) fun ⟨i, h, h'⟩ => ⟨i, h, .seq h'⟩
  · intro m t P hn hP; subst hP; rw [hX.access_duty] at hn; cases hn
  · intro m t P Q a hQ _ hP; subst hP; rw [hX.access_duty] at hQ; cases hQ
  · intro d as P ih hP
    rcases ih hP with ⟨-, h⟩ | ⟨_, h, _⟩
    · exact .inl ⟨rfl, .own h⟩
    · cases h
  · intro d i as P Q t a ih₁ ht ih₂ hP
    rcases ih₁ hP with ⟨h, _⟩ | ⟨_, h, hn⟩ <;> cases h
    exact (ih₂ rfl).imp (fun h => ⟨h.1, .arg hn ht h.2⟩) fun ⟨j, h, h'⟩ => ⟨j, h, .arg hn ht h'⟩
  · intro d D P hD hr hP; subst hP; exact .inl ⟨rfl, .own hD (by rw [Decl.restricts, show D.duty = true from hr, Bool.or_true])⟩
  · intro d D P _ hn hP; subst hP; rw [through_duty hX] at hn; cases List.mem_singleton.1 hn
  · intro d D t P Q a hD hQ ht ih hP; subst hP; rw [through_duty hX] at hQ; cases List.mem_singleton.1 hQ
    have he : some .ends ∈ X.through D .ends := by
      unfold Edges.through; split
      · exact hX.box_ends
      · exact hX.cell_ends _
      · exact List.mem_singleton_self _
    exact (ih rfl).imp (fun h => ⟨h.1, .part hD he ht h.2⟩) fun ⟨i, h, h'⟩ => ⟨i, h, .part hD he ht h'⟩

end

/-! ## The unfolding of an instance (TS-017 to TS-022) -/

/-- A need of a substituted type comes from a need of the type: the same `bad`, or a formal need whose argument has the need (TS-021: "At a constructor application substitute the argument summary for each corresponding formal requirement"). The instance can need less than the definition, by a length that becomes zero (TS-022). -/
theorem asks_subst {σ : Args} {t : Ty} {P : Property} {a : Need} : Asks Γ X (t.subst σ) P a → (a = .bad ∧ Asks Γ X t P .bad) ∨ ∃ Q i u, Asks Γ X t P (.of Q i) ∧ σ.tyAt i = some u ∧ Asks Γ X u Q a := by
  have zero : ∀ {n : Const}, (n.subst σ).isZero = false → n.isZero = false := fun {n} h => by cases n with
    | val => exact h
    | param => rfl
  refine Ty.rec (motive_1 := fun t => ∀ P a, Asks Γ X (t.subst σ) P a → (a = .bad ∧ Asks Γ X t P .bad) ∨ ∃ Q i u, Asks Γ X t P (.of Q i) ∧ σ.tyAt i = some u ∧ Asks Γ X u Q a)
    (motive_2 := fun as => ∀ j v P a, (as.subst σ).tyAt j = some v → Asks Γ X v P a → ∃ w, as.tyAt j = some w ∧ ((a = .bad ∧ Asks Γ X w P .bad) ∨ ∃ Q i u, Asks Γ X w P (.of Q i) ∧ σ.tyAt i = some u ∧ Asks Γ X u Q a)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t P a
  · intro p P a h; simp only [Ty.subst] at h; cases h
  · intro i P a h
    simp only [Ty.subst] at h
    cases hu : σ.tyAt i with
    | none => rw [hu] at h; cases h
    | some u => rw [hu] at h; exact .inr ⟨P, i, u, .param, hu, h⟩
  · intro n t ih P a h
    simp only [Ty.subst] at h
    cases h with | array hn h =>
    exact (ih _ _ h).imp (fun h => ⟨h.1, .array (zero hn) h.2⟩) fun ⟨Q, i, u, h₁, h₂⟩ => ⟨Q, i, u, .array (zero hn) h₁, h₂⟩
  · intro t ih P a h
    simp only [Ty.subst] at h
    cases h with | seq h =>
    exact (ih _ _ h).imp (fun h => ⟨h.1, .seq h.2⟩) fun ⟨Q, i, u, h₁, h₂⟩ => ⟨Q, i, u, .seq h₁, h₂⟩
  · intro m t ih P a h
    simp only [Ty.subst] at h
    cases h with
    | access h => exact .inl ⟨rfl, .access h⟩
    | target hQ h => exact (ih _ _ h).imp (fun h => ⟨h.1, .target hQ h.2⟩) fun ⟨Q, i, u, h₁, h₂⟩ => ⟨Q, i, u, .target hQ h₁, h₂⟩
  · intro d as ih P a h
    simp only [Ty.subst] at h
    cases h with
    | own h => exact .inl ⟨rfl, .own h⟩
    | arg hn ht h =>
      obtain ⟨w, hw, h⟩ := ih _ _ _ _ ht h
      exact h.imp (fun h => ⟨h.1, .arg hn hw h.2⟩) fun ⟨Q, i, u, h₁, h₂⟩ => ⟨Q, i, u, .arg hn hw h₁, h₂⟩
  · intro j v P a h; simp [Args.subst, Args.tyAt] at h
  · intro u as ih ihs j v P a h ha
    cases j with
    | zero => simp only [Args.subst, Args.tyAt, Option.some.injEq] at h; subst h; exact ⟨u, rfl, ih _ _ ha⟩
    | succ j => simp only [Args.subst, Args.tyAt] at h ⊢; exact ihs _ _ _ _ h ha
  · intro c as ihs j v P a h ha
    cases j with
    | zero => simp [Args.subst, Args.tyAt] at h
    | succ j => simp only [Args.subst, Args.tyAt] at h ⊢; exact ihs _ _ _ _ h ha

/-- **The unfolding of an instance** (TS-018 to TS-022): the component `u`, with the property `Q` that is asked of it, is reached from `t` with the property `P`. An application gives the parts of its declaration under its arguments; an array whose length is zero has no element; an access leads to its target as far as the edge asks something of
it. A recursive declaration unfolds without a bound. -/
inductive Unfolds (Γ : TypeCtx) (X : Edges) : Ty → Property → Ty → Property → Prop where
  | here {t : Ty} {P : Property} : Unfolds Γ X t P t P
  | element {n : Const} {t u : Ty} {P Q : Property} : n.isZero = false → Unfolds Γ X t P u Q → Unfolds Γ X (.array n t) P u Q
  | seq {t u : Ty} {P Q : Property} : Unfolds Γ X t P u Q → Unfolds Γ X (.seq t) P u Q
  | target {m : Mode} {t u : Ty} {P Q R : Property} : some R ∈ X.access m P → Unfolds Γ X t R u Q → Unfolds Γ X (.ptr m t) P u Q
  | part {d : Nat} {as : Args} {D : Decl} {t u : Ty} {P Q R : Property} : Γ.decls[d]? = some D → some R ∈ X.through D P → t ∈ D.parts → Unfolds Γ X (t.subst as) R u Q → Unfolds Γ X (.app d as) P u Q

/-- **What a reached component needs, the published summary of the instance says** (TS-017 to TS-022), at any depth, recursion included. -/
theorem published_sound {t u : Ty} {P Q : Property} (h : Unfolds Γ X t P u Q) {a : Need} (ha : Asks Γ X u Q a) : Asks Γ X t P a := by
  induction h with
  | here => exact ha
  | element hn _ ih => exact .array hn (ih ha)
  | seq _ ih => exact .seq (ih ha)
  | target hR _ ih => exact .target hR (ih ha)
  | part hD hR ht _ ih =>
    rcases asks_subst (ih ha) with ⟨rfl, h⟩ | ⟨S, i, v, h₁, h₂, h₃⟩
    · exact .own (.part hD hR ht h)
    · exact .arg (.part hD hR ht h₁) h₂ h₃

/-- The type has the published guarantee, without parameter left: it needs nothing (TS-017). -/
def Has (Γ : TypeCtx) (X : Edges) (t : Ty) (P : Property) : Prop := ∀ a, ¬ Asks Γ X t P a

/-- **A published guarantee holds for every component that the unfolding reaches** (TS-018 to TS-022): none of them has an own restriction or an edge that refuses the property that is asked of it. -/
theorem guarantee_reaches {t u : Ty} {P Q : Property} (ht : Has Γ X t P) (h : Unfolds Γ X t P u Q) : Has Γ X u Q := fun a ha => ht a (published_sound h ha)

/-- **No producer of duty that the unfolding reaches is left out** (TS-019): if it reaches a declaration that produces a duty, the published duty of the instance is possible. -/
theorem no_producer_lost {t : Ty} {d : Nat} {as : Args} {D : Decl} (h : Unfolds Γ X t .duty (.app d as) .duty) (hD : Γ.decls[d]? = some D) (hd : D.duty = true) : Asks Γ X t .duty .bad := published_sound h (.own (.own hD hd))

/-! ## The mode of an unmarked value parameter (TS-025) -/

/-- The mode of a value parameter (S3 B4.4.1). -/
inductive Passes where
  | copyValue
  | observeAccess
deriving DecidableEq, Repr

open Classical in
/-- **The mode of an unmarked ordinary value parameter of the type `t`** (TS-025), for the stated guarantees `C` of the parameters of the declaration: `CopyValue` exactly when the declaration and its constraints guarantee an ordinary copy. Nothing else is read: neither an argument of a client, nor a size, nor a call. -/
noncomputable def passing (Γ : TypeCtx) (X : Edges) (C : Need → Prop) (t : Ty) : Passes := if ∀ a, Asks Γ X t .copy a → C a ∧ a ≠ .bad then .copyValue else .observeAccess

theorem passing_copy {C : Need → Prop} {t : Ty} : passing Γ X C t = .copyValue ↔ ∀ a, Asks Γ X t .copy a → C a ∧ a ≠ .bad := by unfold passing; split <;> simp_all

/-- **The mode is right for each instance that meets the constraints** (TS-025: "Resolve once at declaration time, before client instantiation"): where the declaration has resolved `CopyValue`, the instance has the published copy. -/
theorem passing_sound {C : Need → Prop} {t : Ty} (h : passing Γ X C t = .copyValue) {σ : Args} (hσ : ∀ Q i u, C (.of Q i) → σ.tyAt i = some u → Has Γ X u Q) : Has Γ X (t.subst σ) .copy := fun a ha => by
  have h := passing_copy.1 h
  rcases asks_subst ha with ⟨-, hb⟩ | ⟨Q, i, u, h₁, h₂, h₃⟩
  · exact (h _ hb).2 rfl
  · exact hσ Q i u (h _ h₁).1 h₂ a h₃

/-- A parameter without a stated guarantee is passed by observation, at each instantiation (TS-025: "For an unconstrained T use `ObserveAccess` even at an instantiation with `f32`"). -/
theorem passing_abstract {i : Nat} : passing Γ X (fun _ => False) (.param i) = .observeAccess := by
  cases h : passing Γ X (fun _ => False) (.param i) with
  | observeAccess => rfl
  | copyValue => exact absurd (passing_copy.1 h _ .param).1 id

/-- A sufficient copy requirement changes the result of the declaration (TS-025). -/
theorem passing_constrained {i : Nat} : passing Γ X (fun a => a = .of .copy i) (.param i) = .copyValue := passing_copy.2 fun a ha => by cases ha; exact ⟨rfl, nofun⟩

end Ern.TypeSystem
