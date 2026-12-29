import Ern.ControlFlow.Conserved

/-!
# The resolved public descriptions of an interface (B4.3; B6.12.1; B6.13.1)

* `Description`: a finite and ordered datum. It declares its formal roles in order, and its relations are codes applied to references;
* `Description.Formed`: each code is known, and each reference is declared with the kind that the code asks;
* `Description.canon`, `Description.Alike`: the comparison of two descriptions, decided on their canonical forms. On the formed ones it is the equality up to a bijection of
  the declared roles (`alike_iff`), and an external identity is never renamed;
* `Meaning`: the interpretation of the codes, fixed once for a program. `Meaning.pact` is the contract of a description;
* `verified_alike`, `selected_conforms`: two alike descriptions have the same public obligations, and each implementation that a site can select is verified against the
  contract that the site presents.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The data (B4.3; B6.12.1) -/

/-- The kind of what a formal role stands for (B4.3, `parameterResourceRelations`; B6.12.1). -/
inductive RoleKind where
  | place
  | authority
  | context
  | code
  | value
deriving DecidableEq, Repr

/-- A reference of a relation (B6.13.1): a formal role, or an external identity, which is the same for every implementation. -/
inductive Mention where
  | role (n : Nat)
  | fixed (x : Nat)
deriving DecidableEq, Repr

/-- A public relation (B6.12.1; B6.13.1): its code and its references in order. -/
structure Relation where
  code : Nat
  refs : List Mention := []
deriving DecidableEq, Repr

/-- A returning alternative (B4.3, "Outcome relations"; B6.12.1): the outcome, its relations, the duties that it transfers or discharges, and the dependences that it can leave (B4.7.2). -/
structure Giving where
  reply : Reply
  relates : List Relation := []
  duties : List Relation := []
  leaves : List Relation := []
deriving DecidableEq, Repr

/-- **A public description** (B4.3; B6.12.1). Each group of the two tables is a field. The types, the ordered shapes, the modes, the mode of the receiver and its consumption are in `sig`. The roles are declared in order: first those of the operands, then the implicit accesses and the
destination, then the others. The code of the function and the layout of a private environment are not in it. -/
structure Description where
  sig : Sig
  roles : List (Nat × RoleKind) := []
  /-- What the preparation has to establish before the O6. -/
  prepares : List Relation := []
  /-- `parameterResourceRelations`. -/
  relations : List Relation := []
  /-- The global, implicit and administrative requirements, with their providers. -/
  requires : List Relation := []
  /-- The dependences and the anchors that the operands have at the entry. -/
  depends : List Relation := []
  /-- The permitted effects of each operation of a prefix: an effect that none covers is refused. -/
  effects : List Relation := []
  /-- What each prefix owes, whether it returns or not. -/
  owes : List Relation := []
  /-- The permitted stops. -/
  stops : List Relation := []
  returns : List Giving := []
  /-- The relations on the waits. -/
  waits : List Relation := []
  /-- Transferability, Shareability, the possible wait and the promised completion. -/
  eligible : Eligibility := {}
deriving DecidableEq, Repr

/-! ## The formation (B6.13.1) -/

/-- What a program declares once for its descriptions: the kinds that each code asks, in order, and the kind of each external identity. -/
structure Lexicon where
  arity : Nat → Option (List RoleKind)
  external : Nat → Option RoleKind

/-- The kind of a reference: that of the declared role, or that of the external identity. -/
def Mention.kind (V : Lexicon) (roles : List (Nat × RoleKind)) : Mention → Option RoleKind
  | .role n => (roles.find? fun r => decide (r.1 = n)).map (·.2)
  | .fixed x => V.external x

/-- A relation is formed (B6.13.1): its code is known, and each reference is declared, with the kind that this code asks at its position. -/
def Relation.Formed (V : Lexicon) (roles : List (Nat × RoleKind)) (κ : Relation) : Prop :=
  ∃ ks ∈ V.arity κ.code, κ.refs.map (Mention.kind V roles) = ks.map some

instance (V : Lexicon) (roles : List (Nat × RoleKind)) (κ : Relation) : Decidable (κ.Formed V roles) := by unfold Relation.Formed; infer_instance

namespace Description

/-- All the relations of a description. -/
def clauses (d : Description) : List Relation :=
  d.prepares ++ (d.relations ++ (d.requires ++ (d.depends ++ (d.effects ++ (d.owes ++ (d.stops ++ (d.waits ++ d.returns.flatMap fun r => r.relates ++ (r.duties ++ r.leaves))))))))

/-- The declared names, in order. -/
def names (d : Description) : List Nat := d.roles.map (·.1)

/-- **The formation of a description** (B6.13.1), checked before any comparison: the roles are distinct, each operand, implicit access and destination has one, and each relation is formed. -/
def Formed (V : Lexicon) (d : Description) : Prop :=
  d.names.Nodup ∧ d.sig.params.length + d.sig.implicit.length + d.sig.result.toList.length ≤ d.roles.length ∧ ∀ κ ∈ d.clauses, κ.Formed V d.roles

instance (V : Lexicon) (d : Description) : Decidable (d.Formed V) := by unfold Formed; infer_instance

end Description

/-! ## The renaming of the formal roles (B6.13.1) -/

/-- The formal roles are renamed. An external identity is kept. -/
def Mention.rename (f : Nat → Nat) : Mention → Mention
  | .role n => .role (f n)
  | .fixed x => .fixed x

def Relation.rename (f : Nat → Nat) (κ : Relation) : Relation := { κ with refs := κ.refs.map (Mention.rename f) }

def Giving.rename (f : Nat → Nat) (r : Giving) : Giving :=
  { r with relates := r.relates.map (Relation.rename f), duties := r.duties.map (Relation.rename f), leaves := r.leaves.map (Relation.rename f) }

namespace Description

/-- Each occurrence of each role is renamed, and every order is kept. -/
def rename (f : Nat → Nat) (d : Description) : Description :=
  { sig := d.sig, roles := d.roles.map fun r => (f r.1, r.2), prepares := d.prepares.map (Relation.rename f), relations := d.relations.map (Relation.rename f),
    requires := d.requires.map (Relation.rename f), depends := d.depends.map (Relation.rename f), effects := d.effects.map (Relation.rename f), owes := d.owes.map (Relation.rename f),
    stops := d.stops.map (Relation.rename f), returns := d.returns.map (Giving.rename f), waits := d.waits.map (Relation.rename f), eligible := d.eligible }

/-- **The canonical form** (B6.13.1): each role is named by its position in the declared order. -/
def canon (d : Description) : Description := d.rename fun n => d.names.idxOf n

/-- **Two descriptions are alike** (B6.13.1): both are formed, and they have the same canonical form. The formation comes first: on a malformed description two absent roles have the same position. -/
def Alike (V : Lexicon) (d d' : Description) : Prop := d.Formed V ∧ d'.Formed V ∧ d.canon = d'.canon

instance (V : Lexicon) (d d' : Description) : Decidable (d.Alike V d') := by unfold Alike; infer_instance

end Description

theorem Mention.rename_rename {f g : Nat → Nat} (r : Mention) : (r.rename f).rename g = r.rename (g ∘ f) := by cases r <;> rfl

theorem Relation.rename_rename {f g : Nat → Nat} (κ : Relation) : (κ.rename f).rename g = κ.rename (g ∘ f) := by
  simp only [Relation.rename, List.map_map]
  exact congrArg _ (List.map_congr_left fun r _ => r.rename_rename)

theorem Giving.rename_rename {f g : Nat → Nat} (r : Giving) : (r.rename f).rename g = r.rename (g ∘ f) := by
  simp only [Giving.rename, List.map_map]
  congr 1 <;> exact List.map_congr_left fun κ _ => κ.rename_rename

theorem Description.rename_rename {f g : Nat → Nat} (d : Description) : (d.rename f).rename g = d.rename (g ∘ f) := by
  simp only [Description.rename, List.map_map]
  congr 1 <;> first | exact List.map_congr_left fun κ _ => κ.rename_rename | exact List.map_congr_left fun r _ => r.rename_rename

/-- The roles that a relation names. -/
def Relation.roles (κ : Relation) : List Nat := κ.refs.filterMap fun r => match r with | .role n => some n | .fixed _ => none

theorem Relation.rename_eq {f g : Nat → Nat} {κ : Relation} (h : ∀ n ∈ κ.roles, f n = g n) : κ.rename f = κ.rename g := by
  simp only [Relation.rename]
  refine congrArg _ (List.map_congr_left fun r hr => ?_)
  cases r with
  | role n => exact congrArg Mention.role (h n (List.mem_filterMap.2 ⟨_, hr, rfl⟩))
  | fixed => rfl

theorem find_declared {roles : List (Nat × RoleKind)} {n : Nat} {k : RoleKind} (h : (roles.find? fun r => decide (r.1 = n)).map (·.2) = some k) : n ∈ roles.map (·.1) := by
  obtain ⟨r, hr, -⟩ := Option.map_eq_some_iff.1 h
  exact List.mem_map.2 ⟨r, List.mem_of_find?_eq_some hr, by simpa using List.find?_some hr⟩

/-- Each role that a formed relation names is declared. -/
theorem Relation.Formed.declared {V : Lexicon} {roles : List (Nat × RoleKind)} {κ : Relation} (h : κ.Formed V roles) {n : Nat} (hn : n ∈ κ.roles) : n ∈ roles.map (·.1) := by
  obtain ⟨ks, -, hk⟩ := h
  obtain ⟨r, hr, he⟩ := List.mem_filterMap.1 hn
  cases r with
  | fixed => cases he
  | role m =>
    cases he
    have : Mention.kind V roles (.role n) ∈ ks.map some := hk ▸ List.mem_map_of_mem hr
    obtain ⟨k, -, hk⟩ := List.mem_map.1 this
    exact find_declared hk.symm

namespace Description

variable {V : Lexicon} {d d' : Description} {f g : Nat → Nat}

/-- Two renamings that agree on the declared roles give the same description, if it is formed. -/
theorem rename_eq (hd : d.Formed V) (h : ∀ n ∈ d.names, f n = g n) : d.rename f = d.rename g := by
  have hc : ∀ l : List Relation, (∀ κ ∈ l, κ ∈ d.clauses) → l.map (Relation.rename f) = l.map (Relation.rename g) := fun l hl =>
    List.map_congr_left fun κ hκ => Relation.rename_eq fun n hn => h n ((hd.2.2 κ (hl κ hκ)).declared hn)
  have hr : ∀ r ∈ d.returns, ∀ κ, κ ∈ r.relates ∨ κ ∈ r.duties ∨ κ ∈ r.leaves → κ ∈ d.clauses := fun r hr κ hκ => by
    simp only [clauses, List.mem_append, List.mem_flatMap]
    exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨r, hr, hκ⟩)))))))
  unfold rename
  congr 1
  · exact List.map_congr_left fun r hr => Prod.ext (h r.1 (List.mem_map_of_mem hr)) rfl
  all_goals first
    | exact hc _ fun κ hκ => by simp only [clauses, List.mem_append]; simp [hκ]
    | skip
  refine List.map_congr_left fun r h' => ?_
  unfold Giving.rename
  congr 1
  · exact hc _ fun κ hκ => hr r h' κ (.inl hκ)
  · exact hc _ fun κ hκ => hr r h' κ (.inr (.inl hκ))
  · exact hc _ fun κ hκ => hr r h' κ (.inr (.inr hκ))

theorem rename_id (d : Description) : d.rename id = d := by
  have h₁ : Mention.rename id = id := by funext r; cases r <;> rfl
  have h₂ : Relation.rename id = id := by funext κ; simp [Relation.rename, h₁]
  have h₃ : Giving.rename id = id := by funext r; simp [Giving.rename, h₂]
  simp [rename, h₂, h₃]

theorem names_rename : (d.rename f).names = d.names.map f := by simp [names, rename]

/-- A role that is declared is at its own position. -/
theorem canon_names (hd : d.Formed V) : d.canon.names = List.range d.names.length := by
  unfold canon; rw [names_rename]
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range]
  exact hd.1.idxOf_getElem i (by simpa using h₁)

/-- The declared names, read by position, undo the canonical form. -/
theorem canon_rename (hd : d.Formed V) : d.canon.rename (fun i => d.names.getD i 0) = d := by
  unfold canon; rw [rename_rename]
  refine (rename_eq hd fun n hn => ?_).trans (rename_id d)
  have h := List.idxOf_lt_length_of_mem hn
  simp only [Function.comp, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some, List.getElem_idxOf h, id]

/-- An injective renaming keeps the positions. -/
theorem idxOf_map_inj : ∀ {l : List Nat} {n : Nat}, n ∈ l → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).idxOf (f n) = l.idxOf n
  | [], _, h, _ => nomatch h
  | a :: l, n, h, hf => by
    simp only [List.map_cons, List.idxOf_cons]
    by_cases ha : a = n
    · subst ha; simp
    · have : f a ≠ f n := fun e => ha (hf a (.head _) n h e)
      simp only [beq_eq_false_iff_ne.2 ha, beq_eq_false_iff_ne.2 this]
      exact congrArg (· + 1) (idxOf_map_inj ((List.mem_cons.1 h).resolve_left (Ne.symm ha)) fun x hx y hy => hf x (.tail _ hx) y (.tail _ hy))

/-- An injective renaming of the declared roles keeps the canonical form. -/
theorem canon_of_rename (hd : d.Formed V) (hf : ∀ a ∈ d.names, ∀ b ∈ d.names, f a = f b → a = b) : (d.rename f).canon = d.canon := by
  unfold canon; rw [rename_rename, names_rename]
  exact rename_eq hd fun n hn => idxOf_map_inj hn hf

/-- **The decided comparison is the equality up to a consistent renaming** (B6.13.1), on the formed descriptions: the two renamings are inverse of each other on the roles that each side declares, each carries every occurrence of every role in its order, and neither names an external
identity. -/
theorem alike_iff (hd : d.Formed V) (hd' : d'.Formed V) :
    d.Alike V d' ↔ ∃ f g : Nat → Nat, d.rename f = d' ∧ d'.rename g = d ∧ (∀ n ∈ d.names, f n ∈ d'.names ∧ g (f n) = n) ∧ ∀ n ∈ d'.names, g n ∈ d.names ∧ f (g n) = n := by
  constructor
  · rintro ⟨-, -, h⟩
    have key : ∀ {d d' : Description}, d.Formed V → d'.Formed V → d.canon = d'.canon →
        d.rename (fun n => d'.names.getD (d.names.idxOf n) 0) = d' ∧ ∀ n ∈ d.names, d'.names.getD (d.names.idxOf n) 0 ∈ d'.names ∧ d.names.getD (d'.names.idxOf (d'.names.getD (d.names.idxOf n) 0)) 0 = n := by
      intro d d' hd hd' h
      have hl : d.names.length = d'.names.length := by
        have := congrArg (fun x => x.names.length) h
        simpa [canon, names_rename] using this
      refine ⟨by
        have e := canon_rename hd'; rw [← h] at e; unfold canon at e; rw [rename_rename] at e; exact e, fun n hn => ?_⟩
      have h₁ := List.idxOf_lt_length_of_mem hn
      have h₂ : d.names.idxOf n < d'.names.length := hl ▸ h₁
      have e : d'.names.getD (d.names.idxOf n) 0 = d'.names[d.names.idxOf n] := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
      rw [e]
      refine ⟨List.getElem_mem h₂, ?_⟩
      rw [hd'.1.idxOf_getElem _ h₂]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₁]
    exact ⟨_, _, (key hd hd' h).1, (key hd' hd h.symm).1, (key hd hd' h).2, (key hd' hd h.symm).2⟩
  · rintro ⟨f, g, h, -, hf, -⟩
    refine ⟨hd, hd', ?_⟩
    rw [← h, canon_of_rename hd fun a ha b hb e => by rw [← (hf a ha).2, ← (hf b hb).2, e]]

/-- The comparison is an equivalence on the formed descriptions (B6.13.1). -/
theorem Alike.refl (hd : d.Formed V) : d.Alike V d := ⟨hd, hd, rfl⟩
theorem Alike.symm (h : d.Alike V d') : d'.Alike V d := ⟨h.2.1, h.1, h.2.2.symm⟩
theorem Alike.trans {d'' : Description} (h : d.Alike V d') (h' : d'.Alike V d'') : d.Alike V d'' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-- Alike descriptions declare the same types, modes, eligibility, wait and completion. -/
theorem Alike.public (h : d.Alike V d') : d.sig = d'.sig ∧ d.eligible = d'.eligible ∧ d.roles.map (·.2) = d'.roles.map (·.2) := by
  refine ⟨congrArg (·.sig) h.2.2, congrArg (·.eligible) h.2.2, ?_⟩
  have := congrArg (fun x => x.roles.map (·.2)) h.2.2
  simpa [canon, rename, Function.comp_def] using this

end Description

/-! ## The interpretation (B4.3; B6.12.1) -/

variable (Θ X) in
/-- **The interpretation of the codes**, fixed once for a program: the values that a role can take, the external identities, and one relation for each code of each group. Two equal codes have the same interpretation, whatever description they are in. -/
structure Meaning where
  Val : Type
  external : Nat → Val
  /-- The values of a kind. -/
  sorted : RoleKind → Val → Prop := fun _ _ => True
  /-- The values of the ordered roles are those of the actual operands, implicit accesses and destination, at their positions. -/
  operands : Sig → List Val → Nat → Entering → Shared → Prop
  /-- A relation on the operands and the state before the O6. -/
  state : Nat → List Val → Nat → Entering → Shared → Prop
  /-- An effect covers an operation. -/
  effect : Nat → List Val → Nat → Entering → Shared → Rec Θ X → Prop
  /-- A relation on a prefix. -/
  history : Nat → List Val → Nat → Entering → Shared → Past Θ X → Prop
  /-- A relation of an outcome. -/
  outcome : Nat → List Val → Nat → Entering → Shared → Past Θ X → Shared → Prop
  /-- A dependence that a survivor can have. -/
  allows : Nat → List Val → Nat → Entering → Shared → Survivor → Dependence → Prop

variable (M : Meaning Θ X)

/-- The values of the references of a relation, in order, for an assignment of the roles. -/
def Relation.vals (ρ : Nat → M.Val) (κ : Relation) : List M.Val := κ.refs.map fun r => match r with | .role n => ρ n | .fixed x => M.external x

/-- **The contract of a description** (B4.3; B6.12.1). Its logical parameter is an assignment of the roles. Before the O6 the values have their kinds, those of the first roles are the actual operands, and each relation on the entry holds. On every prefix each operation is covered by a
declared effect, and what is owed holds, the waits included. A stop is permitted by a declaration. An outcome satisfies one of the returning alternatives, with its duties, and leaves only what one of them declares. -/
def Meaning.pact (d : Description) : Pact Θ X where
  sig := d.sig
  Param := Nat → M.Val
  pre ρ c t st := (∀ r ∈ d.roles, M.sorted r.2 (ρ r.1)) ∧ M.operands d.sig (d.names.map ρ) c t st ∧ ∀ κ ∈ d.prepares ++ (d.relations ++ (d.requires ++ d.depends)), M.state κ.code (κ.vals M ρ) c t st
  during ρ c t st h := (∀ r ∈ h, ∃ κ ∈ d.effects, M.effect κ.code (κ.vals M ρ) c t st r) ∧ ∀ κ ∈ d.owes ++ d.waits, M.history κ.code (κ.vals M ρ) c t st h
  halts ρ c t st h _ := ∃ κ ∈ d.stops, M.history κ.code (κ.vals M ρ) c t st h
  post ρ c t st i h st' := ∃ r ∈ d.returns, r.reply = i ∧ ∀ κ ∈ r.relates ++ r.duties, M.outcome κ.code (κ.vals M ρ) c t st h st'
  eligible := d.eligible
  bound i ρ c t st s x := ∃ r ∈ d.returns, r.reply = i ∧ ∃ κ ∈ r.leaves, M.allows κ.code (κ.vals M ρ) c t st s x

variable {M}

theorem Relation.vals_rename {f : Nat → Nat} {ρ : Nat → M.Val} (κ : Relation) : (κ.rename f).vals M ρ = κ.vals M (ρ ∘ f) := by
  simp only [Relation.vals, Relation.rename, List.map_map]
  exact List.map_congr_left fun r _ => by cases r <;> rfl

theorem exists_mapped {α β : Type} {k : α → β} {l : List α} {p : β → Prop} : (∃ b, b ∈ l.map k ∧ p b) ↔ ∃ a, a ∈ l ∧ p (k a) :=
  ⟨fun ⟨_, hb, h⟩ => have ⟨a, ha, e⟩ := List.mem_map.1 hb; ⟨a, ha, e ▸ h⟩, fun ⟨a, ha, h⟩ => ⟨k a, List.mem_map_of_mem ha, h⟩⟩

/-- **The obligations correspond under a renaming** (B6.13.1): the contract of the renamed description, for an assignment, asks and gives what the original one does for the same values, on each prefix, at each stop and at each outcome. -/
theorem pact_rename (d : Description) (f : Nat → Nat) (ρ : Nat → M.Val) (c : Nat) (t : Entering) (st : Shared) :
    ((M.pact (d.rename f)).pre ρ c t st ↔ (M.pact d).pre (ρ ∘ f) c t st) ∧ (∀ h, (M.pact (d.rename f)).during ρ c t st h ↔ (M.pact d).during (ρ ∘ f) c t st h) ∧
      (∀ h x, (M.pact (d.rename f)).halts ρ c t st h x ↔ (M.pact d).halts (ρ ∘ f) c t st h x) ∧ (∀ i h st', (M.pact (d.rename f)).post ρ c t st i h st' ↔ (M.pact d).post (ρ ∘ f) c t st i h st') ∧
      ∀ i s x, (M.pact (d.rename f)).bound i ρ c t st s x ↔ (M.pact d).bound i (ρ ∘ f) c t st s x := by
  have hn : (d.rename f).names.map ρ = d.names.map (ρ ∘ f) := by rw [Description.names_rename, List.map_map]
  refine ⟨?_, fun h => ?_, fun h x => ?_, fun i h st' => ?_, fun i s x => ?_⟩
  · show (_ ∧ M.operands d.sig ((d.rename f).names.map ρ) c t st ∧ _) ↔ _
    rw [hn]
    simp only [Description.rename, ← List.map_append, List.forall_mem_map, Relation.vals_rename]
    exact .rfl
  · simp only [Meaning.pact, Description.rename, ← List.map_append, List.forall_mem_map, exists_mapped, Relation.vals_rename]; exact .rfl
  · simp only [Meaning.pact, Description.rename, exists_mapped, Relation.vals_rename]; exact .rfl
  · simp only [Meaning.pact, Description.rename, exists_mapped, Giving.rename, ← List.map_append, List.forall_mem_map, Relation.vals_rename]; exact .rfl
  · simp only [Meaning.pact, Description.rename, exists_mapped, Giving.rename, Relation.vals_rename]; exact .rfl

/-! ## The conformity (B4.3; B6.12.4; B6.13.1) -/

variable {T : Table Θ X} {E : Ext Θ X} {m : Mach} {F : Func Θ X}

/-- A function that is verified against a contract is verified against each one with the same signature whose uses are uses of the first, with at most its obligations (B4.3). -/
theorem Verified.through {K K' : Pact Θ X} (h : Verified T E m K F) (hs : K'.sig = K.sig) (tr : K'.Param → K.Param) (hpre : ∀ lam c t st, K'.pre lam c t st → K.pre (tr lam) c t st)
    (hdur : ∀ lam c t st h, K.during (tr lam) c t st h → K'.during lam c t st h) (hhalt : ∀ lam c t st h, K.halts (tr lam) c t st h .trap → K'.halts lam c t st h .trap)
    (hpost : ∀ lam c t st i h st', K.post (tr lam) c t st i h st' → K.Settles T.crew (tr lam) c t st i h st' → K'.post lam c t st i h st' ∧ K'.Settles T.crew lam c t st i h st') : Verified T E m K' F := by
  refine ⟨h.sig.trans hs.symm, h.formed, h.sited, fun x hx => h.channeled x (hs ▸ hx), fun c lam t st had hp ha hk => ?_⟩
  obtain ⟨D, A, Out, O, hi⟩ := h.implements c (tr lam) t st (hs ▸ had) (hpre _ _ _ _ hp) ha hk
  have key : ∀ h st₁, (Engaged.mk K (tr lam) c t st).Leaves T.crew h st₁ → (Engaged.mk K' lam c t st).Leaves T.crew h st₁ := fun h st₁ hl =>
    ⟨hl.1, fun o w st' hsu => have ⟨i, h₁, h₂⟩ := hl.2 o w st' hsu; ⟨i, (show K'.sig.Gives t st' i from hs ▸ h₁), hpost _ _ _ _ _ _ _ h₂.1 h₂.2⟩⟩
  refine ⟨D, A, Out, O, hi.pacts, hi.rely, hi.derived, hi.settled, hi.closed, hi.arrives, hi.owes, fun L h hm hd => hdur _ _ _ _ _ (hi.during L h hm hd), fun L h hm hd => hhalt _ _ _ _ _ (hi.halts L h hm hd), fun L h hm hd ht => hhalt _ _ _ _ _ (hi.answers L h hm hd ht), hi.guard, fun B hB h pt hp hpc => ?_⟩
  have := hi.ends B hB h pt hp hpc
  show match F.delivery st.S.A.length st.S.P.length t with | none => _ | some v => _
  change (match F.delivery st.S.A.length st.S.P.length t with | none => _ | some v => _) at this
  split at this
  · exact key _ _ this
  · obtain ⟨h₁, N, h₂, h₃, h₄⟩ := this
    exact ⟨h₁, N, h₂, h₃, fun h' pt' hp' hpc => key _ _ (h₄ h' pt' hp' hpc)⟩

theorem verified_rename {d : Description} (h : Verified T E m (M.pact d) F) (f : Nat → Nat) : Verified T E m (M.pact (d.rename f)) F := by
  have hb : ∀ (ρ : Nat → M.Val) c t st i, (M.pact (d.rename f)).bound i ρ c t st = (M.pact d).bound i (ρ ∘ f) c t st := fun ρ c t st i => funext fun s => funext fun x => propext ((pact_rename d f ρ c t st).2.2.2.2 i s x)
  refine h.through rfl (fun ρ => ρ ∘ f) (fun ρ c t st => (pact_rename d f ρ c t st).1.1) (fun ρ c t st h => ((pact_rename d f ρ c t st).2.1 h).2) (fun ρ c t st h => ((pact_rename d f ρ c t st).2.2.1 h _).2)
    fun ρ c t st i h st' h₁ h₂ => ⟨((pact_rename d f ρ c t st).2.2.2.1 i h st').2 h₁, ?_⟩
  exact (congrArg (fun B => CoversOwn Θ B st h st' ∧ (d.sig.endSelf = true → ∃ p, t.receiver = some p ∧ Relinquished B d.sig t p st i h st' ∧ Stationary Θ st p h) ∧ T.crew.Declares h st B) (hb ρ c t st i)).mpr h₂

/-- **Alike descriptions have the same obligations** (B6.13.1): a function is verified against the contract of the one when it is against that of the other. The code of the function and its private layout are in neither. -/
theorem verified_alike {V : Lexicon} {d d' : Description} (h : d.Alike V d') : Verified T E m (M.pact d) F ↔ Verified T E m (M.pact d') F := by
  obtain ⟨f, g, h₁, h₂, -⟩ := (Description.alike_iff h.1 h.2.1).1 h
  exact ⟨fun hv => h₁ ▸ verified_rename hv f, fun hv => h₂ ▸ verified_rename hv g⟩

/-- The contract that a site presents (B6.12.1): that of the canonical form of its description. -/
def Meaning.presented (M : Meaning Θ X) (d : Description) : Pact Θ X := M.pact d.canon

/-- The contracts of a table whose functions have declared descriptions. -/
def Meaning.contracts (M : Meaning Θ X) (ds : Nat → Option Description) (f : Nat) : Option (Pact Θ X) := (ds f).map M.presented

/-- **Each implementation that a site can select conforms to the description that the site presents** (B6.12.1, B6.12.4; B6.13.1). If its own description is alike, the table gives it the contract of the site, and its verification against its own description is the one that the
table asks: at the entry, on each prefix, at the stops and at each outcome. An adapter is verified in the same way, and the comparison says nothing of its body. -/
theorem selected_conforms {V : Lexicon} {ds : Nat → Option Description} {f : Nat} {d d' : Description} (hf : ds f = some d') (h : d'.Alike V d) (hv : Verified T E m (M.pact d') F) :
    M.contracts ds f = some (M.presented d) ∧ Verified T E m (M.presented d) F :=
  ⟨by unfold Meaning.contracts; rw [hf]; exact congrArg (fun x => some (M.pact x)) h.2.2, verified_rename ((verified_alike h).1 hv) _⟩

/-- A site that presents a description calls a function under its signature (B6.12.1): the premise of the call asks the contract of this description, whichever function is selected. -/
theorem presented_held {D : Dom Θ X} (o : Opd) (d : Description) : Presented D (.held o d.sig) (M.presented d) := rfl

end Ern.ControlFlow
