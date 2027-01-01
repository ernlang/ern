import Ern.ControlFlow.Correspondence

/-!
# The resolution of the captures of a function value (B6.2.1–3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.2.1–3 and B6.3.1–2. The resolution reads resolved names: the catalogue of the names that the site can refer to, each data binding an instance (a declaration and an activation); the explicit initializers in the written
order; and the free occurrences of the body, each with what it asks for.

* `captures`: the explicit initializers in the written order, then one observation for each outer data binding that has a reference left, in the order of the catalogue. No identifier is compared for its order, so that a renaming transports the schema (`captures_rename`);
* `refusals`: what the resolution refuses. A field takes its designation from the entry of its binding only (`field_of`): a missing one gives no field, and no default;
* `Captured`: the literal that establishes the schema. Its order on every prefix is that of the captures (`capture_order`).

The effective rights of an invocation are verified apart (B6.7.3). The types decide which copies are eligible (Spec 4): this is a datum of the catalogue.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The resolved names (B6.2.1) -/

/-- An instance of a binding: its declaration, and the activation that has introduced it. -/
structure Binding where
  decl : Nat
  act : Nat
deriving DecidableEq, Repr

/-- What a resolved name is: an outer data binding, a designation of code, a declaration of the body itself, or a global. Only the first one is captured. -/
inductive Sorted | data | code | inner | global
deriving DecidableEq, Repr

/-- A stable projection of a binding that can be designated where the function value is created (B6.2.3): its path, its designation there, and whether its contract admits a copy. The empty path is the whole binding. -/
structure Projection where
  path : List Nat
  opd : Opd
  copies : Bool
deriving DecidableEq, Repr

/-- An entry of the catalogue. -/
structure Outer where
  bind : Binding
  sort : Sorted
  parts : List Projection
deriving DecidableEq, Repr

/-- What an occurrence asks of the binding: to observe it, to modify it outside the environment, or to consume it. -/
inductive Usage | observe | modify | own
deriving DecidableEq, Repr

/-- A free data occurrence of the body. -/
structure Occurrence where
  bind : Binding
  path : List Nat
  use : Usage
deriving DecidableEq, Repr

/-- The form of an explicit capture (B6.3.1): a copy, `move x`, `&x` or `&mut x`. -/
inductive Form₀ | copy | move | share | lend
deriving DecidableEq, Repr

/-- An explicit initializer: a capture of a projection of a binding; a capture of a place that an expression designates when the function value is created (B6.2.3); or a nested production, whose value the expression leaves in its evaluation place. -/
inductive Initializer (Θ : Contracts) (X : Type) where
  | named (form : Form₀) (bind : Binding) (path : List Nat)
  | computed (form : Form₀) (eval : Plan Θ X) (opd : Opd)
  | nested (eval : Plan Θ X) (opd : Opd)

/-- An element of the schema: an explicit initializer, or the observation of a whole binding by default (B6.2.2). -/
inductive Capture (Θ : Contracts) (X : Type) where
  | written (i : Initializer Θ X)
  | implied (bind : Binding)

/-! ## The resolution (B6.2.2) -/

section
variable {Θ : Contracts} {X : Type}

/-- What a form admits (B6.2.2): a copy and a `&x` let the body observe; a `&mut x` lets it modify the binding; a transferred value is in the environment, which owns it. -/
def Form₀.grants : Form₀ → Usage → Bool
  | .copy, .observe | .share, .observe | .lend, .observe | .lend, .modify | .move, _ => true
  | _, _ => false

/-- The initializer satisfies the occurrence: it captures the same instance, at a projection that contains the one of the occurrence, in a form that admits its use. -/
def Initializer.serves (o : Occurrence) : Initializer Θ X → Bool
  | .named form b p => decide (b = o.bind) && p.isPrefixOf o.path && form.grants o.use
  | _ => false

/-- The occurrences that no explicit initializer satisfies. -/
def unserved (E : List (Initializer Θ X)) (O : List Occurrence) : List Occurrence := O.filter fun o => !E.any (·.serves o)

/-- The entry is a data binding with a reference left. -/
def implied (E : List (Initializer Θ X)) (O : List Occurrence) (e : Outer) : Bool := decide (e.sort = .data) && (unserved E O).any fun o => decide (o.bind = e.bind)

/-- **The schema** (B6.2.2): the explicit initializers in the written order, then an observation for each outer binding that has a reference left, in the order of the catalogue. -/
def captures (K : List Outer) (E : List (Initializer Θ X)) (O : List Occurrence) : List (Capture Θ X) := E.map .written ++ (K.filter (implied E O)).map (.implied ·.bind)

/-- What the resolution refuses (B6.2.1–3). -/
inductive Fault where
  /-- The catalogue has two entries for one instance. -/
  | repeated (b : Binding)
  /-- A data binding is asked for, and the catalogue has none for this instance. -/
  | absent (b : Binding)
  /-- The name is not an outer data binding. -/
  | missorted (b : Binding)
  /-- The binding has no such projection. -/
  | outside (b : Binding) (p : List Nat)
  /-- The contract of the projection admits no copy. -/
  | uncopied (b : Binding) (p : List Nat)
  /-- The body modifies the binding, and no explicit capture gives it this access. -/
  | unmodified (b : Binding)
  /-- The body consumes the binding, and no explicit capture transfers it. -/
  | unowned (b : Binding)
deriving DecidableEq, Repr

def entry (K : List Outer) (b : Binding) : Option Outer := K.find? fun e => decide (e.bind = b)

def Outer.at (e : Outer) (p : List Nat) : Option Projection := e.parts.find? fun t => decide (t.path = p)

/-- The refusals of a reference to the projection `p` of `b`: `f` are those of the projection. -/
def lookup (K : List Outer) (b : Binding) (p : List Nat) (f : Projection → List Fault) : List Fault := match entry K b with
  | none => [.absent b]
  | some e => if e.sort = .data then (match e.at p with | none => [.outside b p] | some t => f t) else [.missorted b]

def Initializer.refusals (K : List Outer) : Initializer Θ X → List Fault
  | .named form b p => lookup K b p fun t => if form = .copy ∧ t.copies = false then [.uncopied b p] else []
  | _ => []

/-- A reference left has the default form, an observation of the whole binding: it admits no other use. -/
def Occurrence.refusals (K : List Outer) (o : Occurrence) : List Fault :=
  lookup K o.bind o.path (fun _ => match o.use with
    | .observe => []
    | .modify => [.unmodified o.bind]
    | .own => [.unowned o.bind]) ++ (match entry K o.bind with
    | some e => if e.sort = .data ∧ o.path ≠ [] ∧ e.at [] = none then [.outside o.bind []] else []
    | none => [])

def repeats (K : List Outer) : List Fault := (K.filter fun e => decide (1 < (K.filter fun e' => decide (e'.bind = e.bind)).length)).map (.repeated ·.bind)

def refusals (K : List Outer) (E : List (Initializer Θ X)) (O : List Occurrence) : List Fault := repeats K ++ (E.flatMap (·.refusals K) ++ (unserved E O).flatMap (·.refusals K))

/-- **The resolution**: the schema, when nothing is refused. -/
def resolve (K : List Outer) (E : List (Initializer Θ X)) (O : List Occurrence) : Option (List (Capture Θ X)) := if refusals K E O = [] then some (captures K E O) else none

/-! ## The occurrences count once (B6.2.2–3) -/

variable {K : List Outer} {E : List (Initializer Θ X)} {O O' : List Occurrence}

theorem mem_unserved {o : Occurrence} : o ∈ unserved E O ↔ o ∈ O ∧ ∀ i ∈ E, i.serves o = false := by
  unfold unserved; rw [List.mem_filter]; simp

/-- **The schema depends on the set of the references only** (B6.2.2): neither their order in the body nor their number changes it. -/
theorem captures_occurrences (h : ∀ o, o ∈ O ↔ o ∈ O') : captures K E O = captures K E O' := by
  have : implied E O = implied E O' := funext fun e => by
    unfold implied
    congr 1
    rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
    simp only [mem_unserved, h]
  unfold captures; rw [this]

theorem mem_refusals {f : Fault} : f ∈ refusals K E O ↔ f ∈ repeats K ∨ (∃ i ∈ E, f ∈ i.refusals K) ∨ ∃ o ∈ O, (∀ i ∈ E, i.serves o = false) ∧ f ∈ o.refusals K := by
  unfold refusals
  simp only [List.mem_append, List.mem_flatMap, mem_unserved, and_assoc]

theorem refusals_occurrences (h : ∀ o, o ∈ O ↔ o ∈ O') (f : Fault) : f ∈ refusals K E O ↔ f ∈ refusals K E O' := by simp only [mem_refusals, h]

/-- The same for the resolution, refusals included. -/
theorem resolve_occurrences (h : ∀ o, o ∈ O ↔ o ∈ O') : resolve K E O = resolve K E O' := by
  have : refusals K E O = [] ↔ refusals K E O' = [] := by simp only [List.eq_nil_iff_forall_not_mem, refusals_occurrences h]
  unfold resolve; simp only [this, captures_occurrences h]

/-! ## The renaming of the bindings (B6.2.1–2) -/

def Outer.rename (f : Binding → Binding) (e : Outer) : Outer := { e with bind := f e.bind }
def Occurrence.rename (f : Binding → Binding) (o : Occurrence) : Occurrence := { o with bind := f o.bind }

def Initializer.rename (f : Binding → Binding) : Initializer Θ X → Initializer Θ X
  | .named form b p => .named form (f b) p
  | .computed form e o => .computed form e o
  | .nested e o => .nested e o

def Capture.rename (f : Binding → Binding) : Capture Θ X → Capture Θ X
  | .written i => .written (i.rename f)
  | .implied b => .implied (f b)

def Fault.rename (f : Binding → Binding) : Fault → Fault
  | .repeated b => .repeated (f b)
  | .absent b => .absent (f b)
  | .missorted b => .missorted (f b)
  | .outside b p => .outside (f b) p
  | .uncopied b p => .uncopied (f b) p
  | .unmodified b => .unmodified (f b)
  | .unowned b => .unowned (f b)

section
variable {f : Binding → Binding} (hf : ∀ a b, f a = f b → a = b)
include hf

theorem serves_rename {i : Initializer Θ X} {o : Occurrence} : (i.rename f).serves (o.rename f) = i.serves o := by
  cases i with
  | named form b p => show (decide (f b = f o.bind) && _ && _) = _; rw [decide_eq_decide.2 ⟨hf _ _, congrArg f⟩]; rfl
  | computed | nested => rfl

theorem unserved_rename : unserved (E.map (·.rename f)) (O.map (·.rename f)) = (unserved E O).map (·.rename f) := by
  unfold unserved
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun o _ => ?_
  simp only [Function.comp_def, List.any_map, serves_rename hf]

/-- **An injective renaming of the bindings transports the schema, in its order** (B6.2.2), whatever the order of the identifiers. -/
theorem captures_rename : captures (K.map (·.rename f)) (E.map (·.rename f)) (O.map (·.rename f)) = (captures K E O).map (·.rename f) := by
  have himp : ∀ e : Outer, implied (E.map (·.rename f)) (O.map (·.rename f)) (e.rename f) = implied E O e := fun e => by
    unfold implied
    rw [unserved_rename hf, List.any_map]
    congr 2
    funext o; exact decide_eq_decide.2 ⟨hf _ _, congrArg f⟩
  unfold captures
  rw [List.map_append, List.map_map, List.map_map, List.filter_map, List.map_map, List.map_map]
  congr 1
  rw [show ((implied (E.map (·.rename f)) (O.map (·.rename f))) ∘ fun e : Outer => e.rename f) = implied E O from funext himp]
  rfl

theorem entry_rename {b : Binding} : entry (K.map (·.rename f)) (f b) = (entry K b).map (·.rename f) := by
  unfold entry
  rw [List.find?_map]
  congr 2
  funext e; exact decide_eq_decide.2 ⟨hf _ _, congrArg f⟩

theorem lookup_rename {b : Binding} {p : List Nat} {g g' : Projection → List Fault} (h : ∀ t, g' t = (g t).map (·.rename f)) : lookup (K.map (·.rename f)) (f b) p g' = (lookup K b p g).map (·.rename f) := by
  unfold lookup
  rw [entry_rename hf]
  cases entry K b with
  | none => rfl
  | some e =>
    show (if e.sort = .data then (match e.at p with | none => _ | some t => g' t) else _) = _
    simp only
    split
    · cases e.at p with
      | none => rfl
      | some t => exact h t
    · rfl

/-- **It transports what the resolution refuses, in its order**. -/
theorem refusals_rename : refusals (K.map (·.rename f)) (E.map (·.rename f)) (O.map (·.rename f)) = (refusals K E O).map (·.rename f) := by
  have hi : ∀ i : Initializer Θ X, (i.rename f).refusals (K.map (·.rename f)) = (i.refusals K).map (·.rename f) := fun i => by
    cases i with
    | named form b p => exact lookup_rename hf fun t => by split <;> rfl
    | computed | nested => rfl
  have ho : ∀ o : Occurrence, (o.rename f).refusals (K.map (·.rename f)) = (o.refusals K).map (·.rename f) := fun o => by
    unfold Occurrence.refusals
    rw [List.map_append]
    congr 1
    · exact lookup_rename hf fun _ => by show (match o.use with | .observe => _ | .modify => _ | .own => _) = _; cases o.use <;> rfl
    · show (match entry (K.map (·.rename f)) (f o.bind) with | some e => _ | none => _) = _
      rw [entry_rename hf]
      cases entry K o.bind with
      | none => rfl
      | some e => show (if e.sort = .data ∧ o.path ≠ [] ∧ e.at [] = none then _ else _) = _; simp only; split <;> rfl
  have hr : repeats (K.map (·.rename f)) = (repeats K).map (·.rename f) := by
    unfold repeats
    rw [List.filter_map, List.map_map, List.map_map]
    congr 1
    refine List.filter_congr fun e _ => ?_
    simp only [Function.comp, List.filter_map, List.length_map]
    congr 3
    exact List.filter_congr fun e' _ => decide_eq_decide.2 ⟨hf _ _, congrArg f⟩
  unfold refusals
  rw [hr, unserved_rename hf, List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.flatMap_map, List.flatMap_map]
  simp only [hi, ho]

theorem resolve_rename : resolve (K.map (·.rename f)) (E.map (·.rename f)) (O.map (·.rename f)) = (resolve K E O).map (List.map (·.rename f)) := by
  unfold resolve
  simp only [refusals_rename hf, captures_rename hf, List.map_eq_nil_iff]
  split <;> rfl

end

/-! ## What is refused (B6.2.1–3) -/

/-- No instance has two entries. -/
theorem repeats_nil : repeats K = [] ↔ (K.map (·.bind)).Nodup := by
  unfold repeats
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff, List.nodup_iff_count]
  have hc : ∀ b, (K.map (·.bind)).count b = (K.filter fun e' => decide (e'.bind = b)).length := fun b => by
    rw [List.count, List.countP_map, List.countP_eq_length_filter]
    congr 1
  constructor
  · intro h b
    rw [hc]
    by_cases hb : ∃ e ∈ K, e.bind = b
    · obtain ⟨e, he, rfl⟩ := hb
      have := h e he; simp only [decide_eq_true_eq] at this; omega
    · rw [List.filter_eq_nil_iff.2 fun e he => by simpa using fun e' => hb ⟨e, he, e'⟩]; exact Nat.zero_le _
  · intro h e _
    have := h e.bind; rw [hc] at this
    simp only [decide_eq_true_eq]; omega

theorem entry_some (hK : (K.map (·.bind)).Nodup) {b : Binding} {e : Outer} : entry K b = some e ↔ e ∈ K ∧ e.bind = b := by
  unfold entry
  constructor
  · intro h; exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩
  · rintro ⟨he, rfl⟩
    cases h : K.find? fun e' => decide (e'.bind = e.bind) with
    | none => have := List.find?_eq_none.1 h e he; simp at this
    | some e' =>
      have h₁ := List.mem_of_find?_eq_some h
      have h₂ : e'.bind = e.bind := by simpa using List.find?_some h
      congr 1
      have h₃ : K.Pairwise fun a b => a.bind ≠ b.bind := List.pairwise_map.1 hK
      exact Classical.byContradiction fun hne => pairwise_all (fun _ _ => Ne.symm) h₃ e' h₁ e he hne h₂

theorem entry_none {b : Binding} : entry K b = none ↔ ∀ e ∈ K, e.bind ≠ b := by unfold entry; simp

/-- The site refers to the projection `p` of the binding `b`: by an explicit initializer, or by an occurrence that none satisfies, which asks for its own projection and, by default, for the whole binding. -/
def Refers (E : List (Initializer Θ X)) (O : List Occurrence) (b : Binding) (p : List Nat) : Prop :=
  (∃ form, .named form b p ∈ E) ∨ ∃ o ∈ O, (∀ i ∈ E, i.serves o = false) ∧ o.bind = b ∧ (p = o.path ∨ p = [])

/-- What is refused, without the function that computes it: each case has its own condition on the catalogue, and none stands for another. -/
def Refused (K : List Outer) (E : List (Initializer Θ X)) (O : List Occurrence) : Fault → Prop
  | .repeated b => ¬ (K.map (·.bind)).Nodup ∧ ∃ e ∈ K, e.bind = b ∧ 1 < (K.filter fun e' => decide (e'.bind = b)).length
  | .absent b => (∃ p, Refers E O b p) ∧ ∀ e ∈ K, e.bind ≠ b
  | .missorted b => (∃ p, Refers E O b p) ∧ ∃ e ∈ K, e.bind = b ∧ e.sort ≠ .data
  | .outside b p => Refers E O b p ∧ ∃ e ∈ K, e.bind = b ∧ e.sort = .data ∧ e.at p = none
  | .uncopied b p => .named .copy b p ∈ E ∧ ∃ e ∈ K, e.bind = b ∧ e.sort = .data ∧ ∃ t, e.at p = some t ∧ t.copies = false
  | .unmodified b => ∃ o ∈ O, (∀ i ∈ E, i.serves o = false) ∧ o.bind = b ∧ o.use = .modify ∧ ∃ e ∈ K, e.bind = b ∧ e.sort = .data ∧ e.at o.path ≠ none
  | .unowned b => ∃ o ∈ O, (∀ i ∈ E, i.serves o = false) ∧ o.bind = b ∧ o.use = .own ∧ ∃ e ∈ K, e.bind = b ∧ e.sort = .data ∧ e.at o.path ≠ none

theorem mem_lookup (hK : (K.map (·.bind)).Nodup) {b : Binding} {p : List Nat} {g : Projection → List Fault} {f : Fault} : f ∈ lookup K b p g ↔
    (f = .absent b ∧ ∀ e ∈ K, e.bind ≠ b) ∨ ∃ e ∈ K, e.bind = b ∧ ((e.sort ≠ .data ∧ f = .missorted b) ∨ e.sort = .data ∧ ((e.at p = none ∧ f = .outside b p) ∨ ∃ t, e.at p = some t ∧ f ∈ g t)) := by
  unfold lookup
  cases he : entry K b with
  | none =>
    have hn := entry_none.1 he
    simp only [List.mem_singleton]
    exact ⟨fun h => .inl ⟨h, hn⟩, fun h => h.elim (·.1) fun ⟨e, h₁, h₂, _⟩ => absurd h₂ (hn e h₁)⟩
  | some e =>
    obtain ⟨h₁, h₂⟩ := (entry_some hK).1 he
    have huniq : ∀ e' ∈ K, e'.bind = b → e' = e := fun e' h h' => Option.some.inj (((entry_some hK).2 ⟨h, h'⟩).symm.trans he)
    simp only
    constructor
    · intro hf
      refine .inr ⟨e, h₁, h₂, ?_⟩
      split at hf
      · rename_i hs
        refine .inr ⟨hs, ?_⟩
        cases ht : e.at p with
        | none => rw [ht] at hf; exact .inl ⟨rfl, List.mem_singleton.1 hf⟩
        | some t => rw [ht] at hf; exact .inr ⟨t, rfl, hf⟩
      · exact .inl ⟨by assumption, List.mem_singleton.1 hf⟩
    · rintro (⟨-, h⟩ | ⟨e', h₃, h₄, h⟩)
      · exact absurd h₂ (h e h₁)
      · obtain rfl := huniq e' h₃ h₄
        rcases h with ⟨hs, rfl⟩ | ⟨hs, ⟨ht, rfl⟩ | ⟨t, ht, hf⟩⟩
        · rw [ite_eq_right hs]; exact .head _
        · rw [ite_eq_left hs, ht]; exact .head _
        · rw [ite_eq_left hs, ht]; exact hf

/-- **The refusals of the resolution, on a catalogue without repetition** (B6.2.1–3): exactly those of `Refused`. An absent binding, a name of another sort and a projection out of the domain are three different ones, and none of them gives an identity. -/
theorem mem_refusals_iff (hK : (K.map (·.bind)).Nodup) {f : Fault} : f ∈ refusals K E O ↔ Refused K E O f := by
  rw [mem_refusals, repeats_nil.2 hK]
  simp only [List.not_mem_nil, false_or]
  constructor
  · rintro (⟨i, hi, hf⟩ | ⟨o, ho, hs, hf⟩)
    · cases i with
      | computed | nested => cases hf
      | named form b p =>
        have hr : Refers E O b p := .inl ⟨form, hi⟩
        rcases (mem_lookup hK).1 hf with ⟨rfl, h⟩ | ⟨e, h₁, h₂, ⟨h₃, rfl⟩ | ⟨h₃, ⟨h₄, rfl⟩ | ⟨t, h₄, h₅⟩⟩⟩
        · exact ⟨⟨p, hr⟩, h⟩
        · exact ⟨⟨p, hr⟩, e, h₁, h₂, h₃⟩
        · exact ⟨hr, e, h₁, h₂, h₃, h₄⟩
        · split at h₅
          · rename_i hc
            obtain ⟨rfl, hc⟩ := hc
            rw [List.mem_singleton.1 h₅]; exact ⟨hi, e, h₁, h₂, h₃, t, h₄, hc⟩
          · cases h₅
    · have hr : ∀ p, p = o.path ∨ p = [] → Refers E O o.bind p := fun p hp => .inr ⟨o, ho, hs, rfl, hp⟩
      rcases List.mem_append.1 hf with hf | hf
      · rcases (mem_lookup hK).1 hf with ⟨rfl, h⟩ | ⟨e, h₁, h₂, ⟨h₃, rfl⟩ | ⟨h₃, ⟨h₄, rfl⟩ | ⟨t, h₄, h₅⟩⟩⟩
        · exact ⟨⟨_, hr _ (.inl rfl)⟩, h⟩
        · exact ⟨⟨_, hr _ (.inl rfl)⟩, e, h₁, h₂, h₃⟩
        · exact ⟨hr _ (.inl rfl), e, h₁, h₂, h₃, h₄⟩
        · have hne : e.at o.path ≠ none := by rw [h₄]; nofun
          cases hu : o.use <;> rw [hu] at h₅
          · cases h₅
          · rw [List.mem_singleton.1 h₅]; exact ⟨o, ho, hs, rfl, hu, e, h₁, h₂, h₃, hne⟩
          · rw [List.mem_singleton.1 h₅]; exact ⟨o, ho, hs, rfl, hu, e, h₁, h₂, h₃, hne⟩
      · cases he : entry K o.bind with
        | none => rw [he] at hf; cases hf
        | some e =>
          obtain ⟨h₁, h₂⟩ := (entry_some hK).1 he
          rw [he] at hf; simp only at hf
          split at hf
          · rename_i hc
            rw [List.mem_singleton.1 hf]; exact ⟨hr _ (.inr rfl), e, h₁, h₂, hc.1, hc.2.2⟩
          · cases hf
  · intro h
    have byRef : ∀ {b : Binding} {p : List Nat}, Refers E O b p → ((f = .absent b ∧ ∀ e ∈ K, e.bind ≠ b) ∨ ∃ e ∈ K, e.bind = b ∧ e.sort ≠ .data ∧ f = .missorted b) → (∃ i ∈ E, f ∈ i.refusals K) ∨ ∃ o ∈ O, (∀ i ∈ E, i.serves o = false) ∧ f ∈ o.refusals K := by
      rintro b p hr hf
      have hin : ∀ {p : List Nat} {g : Projection → List Fault}, f ∈ lookup K b p g := (mem_lookup hK).2 (hf.imp_right fun ⟨e, h₁, h₂, h₃, h₄⟩ => ⟨e, h₁, h₂, .inl ⟨h₃, h₄⟩⟩)
      rcases hr with ⟨form, hi⟩ | ⟨o, ho, hs, rfl, -⟩
      · exact .inl ⟨_, hi, hin⟩
      · exact .inr ⟨o, ho, hs, List.mem_append_left _ hin⟩
    cases f with
    | repeated b => exact absurd hK h.1
    | absent b => obtain ⟨⟨p, hr⟩, h⟩ := h; exact byRef hr (.inl ⟨rfl, h⟩)
    | missorted b => obtain ⟨⟨p, hr⟩, e, h₁, h₂, h₃⟩ := h; exact byRef hr (.inr ⟨e, h₁, h₂, h₃, rfl⟩)
    | outside b p =>
      obtain ⟨hr, e, h₁, h₂, h₃, h₄⟩ := h
      rcases hr with ⟨form, hi⟩ | ⟨o, ho, hs, rfl, hp⟩
      · exact .inl ⟨_, hi, (mem_lookup hK).2 (.inr ⟨e, h₁, h₂, .inr ⟨h₃, .inl ⟨h₄, rfl⟩⟩⟩)⟩
      · refine .inr ⟨o, ho, hs, ?_⟩
        by_cases hpo : p = o.path
        · subst hpo; exact List.mem_append_left _ ((mem_lookup hK).2 (.inr ⟨e, h₁, h₂, .inr ⟨h₃, .inl ⟨h₄, rfl⟩⟩⟩))
        · obtain rfl := hp.resolve_left hpo
          refine List.mem_append_right _ ?_
          rw [(entry_some hK).2 ⟨h₁, h₂⟩]
          simp only
          rw [ite_eq_left ⟨h₃, Ne.symm hpo, h₄⟩]; exact .head _
    | uncopied b p =>
      obtain ⟨hi, e, h₁, h₂, h₃, t, h₄, h₅⟩ := h
      exact .inl ⟨_, hi, (mem_lookup hK).2 (.inr ⟨e, h₁, h₂, .inr ⟨h₃, .inr ⟨t, h₄, by rw [ite_eq_left (show Form₀.copy = .copy ∧ t.copies = false from ⟨rfl, h₅⟩)]; exact .head _⟩⟩⟩)⟩
    | unmodified b | unowned b =>
      obtain ⟨o, ho, hs, rfl, hu, e, h₁, h₂, h₃, h₄⟩ := h
      obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 h₄
      exact .inr ⟨o, ho, hs, List.mem_append_left _ ((mem_lookup hK).2 (.inr ⟨e, h₁, h₂, .inr ⟨h₃, .inr ⟨t, ht, by rw [hu]; exact .head _⟩⟩⟩))⟩

/-! ## The literal of a schema (B6.3.1–2) -/

/-- The designation of a projection, where the function value is created: that of its entry, and none without one. -/
def designation (K : List Outer) (b : Binding) (p : List Nat) : Option Opd := (entry K b).bind fun e => if e.sort = .data then (e.at p).map (·.opd) else none

/-- Where a capture is stored: the element of the environment, its designation, and the internal names of the protocol. -/
structure Cell where
  part : Nat
  into : Opd
  held : Nat
  taken : Nat
deriving DecidableEq, Repr

def Form₀.takes (o : Opd) (h t : Nat) : Form₀ → Feeding
  | .copy => .copy o h
  | .move => .move o h t
  | .share => .share o h
  | .lend => .lend o h t

/-- The field that a capture establishes in the cell `s` (B6.3.1–2): a binding whose designation is unknown gives none. -/
def Capture.field (K : List Outer) (s : Cell) : Capture Θ X → Option (Field Θ X)
  | .written (.named form b p) => (designation K b p).map fun o => { takes := form.takes o s.held s.taken, part := s.part, into := s.into }
  | .written (.computed form q o) => some { eval := q, takes := form.takes o s.held s.taken, part := s.part, into := s.into }
  | .written (.nested q o) => some { eval := q, takes := .nested o, part := s.part, into := s.into }
  | .implied b => (designation K b []).map fun o => { takes := .share o s.held, part := s.part, into := s.into }

/-- The fields are those of the captures, one for each, in this order. -/
inductive FieldsOf (K : List Outer) : List (Capture Θ X) → List (Field Θ X) → Prop where
  | nil : FieldsOf K [] []
  | cons {s : Capture Θ X} {cell : Cell} {x : Field Θ X} {l : List (Capture Θ X)} {xs : List (Field Θ X)} : s.field K cell = some x → FieldsOf K l xs → FieldsOf K (s :: l) (x :: xs)

/-- `L` is the literal of the resolved site (B6.2.2; B6.3.2): nothing is refused, and its fields are the captures of the schema, one for each, in this order. -/
structure Captured (K : List Outer) (E : List (Initializer Θ X)) (O : List Occurrence) (L : Literal Θ X) : Prop where
  clean : refusals K E O = []
  fields : FieldsOf K (captures K E O) L.fields

/-- The capture has its designations. -/
theorem capture_field (hc : refusals K E O = []) {s : Capture Θ X} (hs : s ∈ captures K E O) (cell : Cell) : ∃ x, s.field K cell = some x := by
  have hK : (K.map (·.bind)).Nodup := repeats_nil.1 (List.append_eq_nil_iff.1 hc).1
  have none' : ∀ f, ¬ Refused K E O f := fun f h => by have := (mem_refusals_iff hK).2 h; rw [hc] at this; cases this
  have known : ∀ {b : Binding} {p : List Nat}, Refers E O b p → ∃ o, designation K b p = some o := fun {b p} hr => by
    obtain ⟨e, he, hb⟩ : ∃ e ∈ K, e.bind = b := Classical.byContradiction fun h => none' (.absent b) ⟨⟨p, hr⟩, fun e he hb => h ⟨e, he, hb⟩⟩
    have hd : e.sort = .data := Decidable.byContradiction fun h => none' (.missorted b) ⟨⟨p, hr⟩, e, he, hb, h⟩
    cases ht : e.at p with
    | none => exact absurd ⟨hr, e, he, hb, hd, ht⟩ (none' (.outside b p))
    | some t => exact ⟨t.opd, by unfold designation; rw [(entry_some hK).2 ⟨he, hb⟩]; simp only [Option.bind_some]; rw [ite_eq_left hd, ht]; rfl⟩
  rcases List.mem_append.1 hs with hs | hs
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hs
    cases i with
    | named form b p => obtain ⟨o, ho⟩ := known (.inl ⟨form, hi⟩); exact ⟨_, by show Option.map _ (designation K b p) = _; rw [ho]; rfl⟩
    | computed | nested => exact ⟨_, rfl⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hs
    obtain ⟨-, he⟩ := List.mem_filter.1 he
    unfold implied at he
    rw [Bool.and_eq_true, List.any_eq_true] at he
    obtain ⟨o, ho, hb⟩ := he.2
    obtain ⟨ho, hn⟩ := mem_unserved.1 ho
    obtain ⟨o', h⟩ := known (p := []) (.inr ⟨o, ho, hn, of_decide_eq_true hb, .inr rfl⟩)
    exact ⟨_, by show Option.map _ (designation K e.bind []) = _; rw [h]; rfl⟩

/-- **A resolved schema has its literal** (B6.2.2; B6.3.1), for any choice of the cells. -/
theorem captured_exists (hc : refusals K E O = []) (id : Nat) (shape : UnitShape) (cells : Nat → Cell) : ∃ L : Literal Θ X, L.id = id ∧ L.shape = shape ∧ Captured K E O L := by
  have key : ∀ (l : List (Capture Θ X)) (n : Nat), (∀ s ∈ l, s ∈ captures K E O) → ∃ xs : List (Field Θ X), FieldsOf K l xs := by
    intro l
    induction l with
    | nil => exact fun _ _ => ⟨[], .nil⟩
    | cons s l ih =>
      intro n h
      obtain ⟨xs, hx⟩ := ih (n + 1) fun s hs => h s (.tail _ hs)
      obtain ⟨x, hs⟩ := capture_field hc (h s (.head _)) (cells n)
      exact ⟨x :: xs, .cons hs hx⟩
  obtain ⟨xs, hx⟩ := key _ 0 fun _ h => h
  exact ⟨⟨id, shape, xs⟩, rfl, rfl, hc, hx⟩

/-- What a field designates comes from the entry of its binding: no default gives an identity (B6.2.1–2). Only an explicit expression is evaluated when the function value is created: a reference of the body evaluates nothing there (B6.2.3). -/
theorem field_of {s : Capture Θ X} {cell : Cell} {x : Field Θ X} (h : s.field K cell = some x) : match s with
    | .written (.named form b p) => ∃ o, designation K b p = some o ∧ x.eval = .skip ∧ x.takes = form.takes o cell.held cell.taken
    | .written (.computed form q o) => x.eval = q ∧ x.takes = form.takes o cell.held cell.taken
    | .written (.nested q o) => x.eval = q ∧ x.takes = .nested o
    | .implied b => ∃ o, designation K b [] = some o ∧ x.eval = .skip ∧ x.takes = .share o cell.held := by
  cases s with
  | written i =>
    cases i with
    | named form b p => obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨o, ho, rfl, rfl⟩
    | computed | nested => cases h; exact ⟨rfl, rfl⟩
  | implied b => obtain ⟨o, ho, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨o, ho, rfl, rfl⟩

theorem designation_some (hK : (K.map (·.bind)).Nodup) {b : Binding} {p : List Nat} {o : Opd} : designation K b p = some o ↔ ∃ e ∈ K, e.bind = b ∧ e.sort = .data ∧ ∃ t, e.at p = some t ∧ t.opd = o := by
  unfold designation
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨e, he, h⟩
    obtain ⟨h₁, h₂⟩ := (entry_some hK).1 he
    split at h
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨e, h₁, h₂, by assumption, t, ht, rfl⟩
    · cases h
  · rintro ⟨e, h₁, h₂, h₃, t, h₄, rfl⟩
    exact ⟨e, (entry_some hK).2 ⟨h₁, h₂⟩, by rw [ite_eq_left h₃, h₄]; rfl⟩

/-- **An outer binding is observed by default once** (B6.2.3), whatever the number of its references: on a catalogue without repetition, no two captures by default are of one instance. -/
theorem implied_once (hK : (K.map (·.bind)).Nodup) : ((captures K E O).filterMap fun s => match s with | .implied b => some b | _ => none).Nodup := by
  unfold captures
  rw [List.filterMap_append, List.filterMap_map, List.filterMap_map]
  have h₁ : E.filterMap ((fun s : Capture Θ X => match s with | .implied b => some b | _ => none) ∘ .written) = [] := List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  have h₂ : ((K.filter (implied E O)).filterMap ((fun s : Capture Θ X => match s with | .implied b => some b | _ => none) ∘ fun e => .implied e.bind)) = (K.filter (implied E O)).map (·.bind) := by
    rw [← List.filterMap_eq_map]; rfl
  rw [h₁, h₂, List.nil_append]
  exact hK.sublist (List.filter_sublist.map _)

/-- **The order of the captures, on every prefix** (B6.2.2; B6.3.2; B5.4.1): before the boundary, the fields that have made their request are those of the first captures of the schema, in its order: a capture by default has reserved its binding only when every explicit initializer has made its own. This holds when the literal is
cut, or left by an interruption, as when it goes on. -/
theorem capture_order {L : Literal Θ X} (hL : Captured K E O L) {is : List (Item Θ X)} {rs : List (Field Θ X)} {e : Leave} (h : Fields (some L.id) L.fields is rs e) :
    ∃ done left, captures K E O = done ++ left ∧ FieldsOf K done rs ∧ ((∃ b, .implied b ∈ done) → E.map .written <+: done) := by
  have hpre : rs <+: L.fields := by
    generalize L.fields = l at h
    induction h with
    | done | inside | evaluated => exact List.nil_prefix
    | taken _ _ ih => exact List.prefix_cons_inj _ |>.2 ih
  obtain ⟨t, ht⟩ := hpre
  have hf := hL.fields
  rw [← ht] at hf
  have split : ∀ {rs t : List (Field Θ X)} {l : List (Capture Θ X)}, FieldsOf K l (rs ++ t) → ∃ d r, l = d ++ r ∧ FieldsOf K d rs := by
    intro rs
    induction rs with
    | nil => exact fun _ => ⟨[], _, rfl, .nil⟩
    | cons x rs ih =>
      intro t l h
      cases h with
      | cons h₁ h₂ => obtain ⟨d, r, rfl, h₃⟩ := ih h₂; exact ⟨_ :: d, r, rfl, .cons h₁ h₃⟩
  obtain ⟨d, r, hd, hdr⟩ := split hf
  refine ⟨d, r, hd, hdr, fun ⟨b, hb⟩ => ?_⟩
  unfold captures at hd
  rcases List.append_eq_append_iff.1 hd with ⟨m, h₁, -⟩ | ⟨m, h₁, -⟩
  · exact ⟨m, h₁.symm⟩
  · exfalso
    have : .implied b ∈ E.map (Capture.written (Θ := Θ) (X := X)) := by rw [h₁]; exact List.mem_append_left _ hb
    obtain ⟨_, -, h⟩ := List.mem_map.1 this; cases h

theorem FieldsOf.mem {l : List (Capture Θ X)} {xs : List (Field Θ X)} (h : FieldsOf K l xs) : ∀ x ∈ xs, ∃ s ∈ l, ∃ cell, s.field K cell = some x := by
  induction h with
  | nil => exact fun _ h => nomatch h
  | cons h₁ _ ih =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, .head _, _, h₁⟩
    · obtain ⟨s, hs, h⟩ := ih x hx; exact ⟨s, .tail _ hs, h⟩

end

/-! ## The instances of the catalogue (B6.2.1) -/

/-- The entries of the catalogue are the instances `loc` of the activations that have introduced them, under the names `env` of the creation: each projection designates the place of this instance, and two instances have two places. -/
structure Instances (K : List Outer) (env : Env) (loc : Binding → List Nat → Nat) : Prop where
  designates : ∀ e ∈ K, e.sort = .data → ∀ p t, e.at p = some t → ∃ a, t.opd.eval env = some (.desig a (loc e.bind p))
  apart : ∀ e ∈ K, ∀ e' ∈ K, e.sort = .data → e'.sort = .data → loc e.bind [] = loc e'.bind [] → e.bind = e'.bind

/-- The instance and the projection that a capture refers to. -/
def Capture.refers {Θ : Contracts} {X : Type} : Capture Θ X → Option (Binding × List Nat)
  | .written (.named _ b p) => some (b, p)
  | .implied b => some (b, [])
  | _ => none

/-- **A capture reserves the instance that it was resolved to** (B6.2.1; B6.3.2; B6.3.4): at the boundary of its literal, on any execution, the reservation of the field of a capture is the one acquired in the history on the place of this instance; it is due, on this place. Two activations of one declaration give two instances, whatever their
identifiers. -/
theorem capture_reserves {Θ : Contracts} {K : List Outer} {E : List (Initializer Θ Empty)} {O : List Occurrence} {L : Literal Θ Empty} {C : Plan Θ Empty} (hC : Captured K E O L) (hL : L.Formed) {c i f N M : Nat} {B : List Nat} {au : List (Nat × Nat)} {v : Env}
    {σ : Config (Ctl Θ Empty)} {K' : List (Kont Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hi : EarlyInv (L.guarded C) c i K' f B N M (L.guarded C).stages [] au v σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    (hk : q.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare) (hm : ∀ e ∈ au, ∃ o b p, Matched (L.guarded C) c i K' h (L.guarded C).stages v q e.1 e.2 o b p) {loc : Binding → List Nat → Nat} (hI : Instances K q.env loc) :
    ∀ x ∈ L.fields, ∀ y, x.reserved = some y → ∃ s ∈ captures K E O, (∃ cell, s.field K cell = some x) ∧ ∀ b p, s.refers = some (b, p) → ∃ e a, Matched (L.guarded C) c i K' h (L.guarded C).stages v q y e x.takes.source a (loc b p) ∧
      q.env y = some (.desig e (loc b p)) ∧ Outstanding σ.st.S f e (loc b p) := by
  intro x hx y hy
  have hK : (K.map (·.bind)).Nodup := repeats_nil.1 (List.append_eq_nil_iff.1 hC.clean).1
  obtain ⟨s, hs, cell, hx'⟩ := hC.fields.mem x hx
  refine ⟨s, hs, ⟨cell, hx'⟩, fun b p hr => ?_⟩
  obtain ⟨e, a, p', h₁, h₂, h₃, h₄⟩ := fields_matched hL hi hq hk hm x hx y hy
  -- the source of the field is the designation of the entry
  have hsrc : ∃ o, designation K b p = some o ∧ x.takes.source = o := by
    have hf := field_of hx'
    cases s with
    | written i =>
      cases i with
      | named form b' p' => cases hr; obtain ⟨o, ho, -, ht⟩ := hf; exact ⟨o, ho, by rw [ht]; cases form <;> rfl⟩
      | computed | nested => cases hr
    | implied b' => cases hr; obtain ⟨o, ho, -, ht⟩ := hf; exact ⟨o, ho, by rw [ht]; rfl⟩
  obtain ⟨o, ho, hxo⟩ := hsrc
  obtain ⟨e', g₁, rfl, g₂, t, g₃, rfl⟩ := (designation_some hK).1 ho
  obtain ⟨a', g₄⟩ := hI.designates e' g₁ g₂ p t g₃
  rw [hxo, g₄] at h₃
  cases h₃
  exact ⟨e, _, h₁, h₂, h₄⟩

end Ern.ControlFlow
