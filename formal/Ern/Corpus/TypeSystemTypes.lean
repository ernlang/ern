import Ern.Corpus.ControlFlowScenes
import Ern.TypeSystem.Operators
import Ern.TypeSystem.Variants

/-!
# Type system corpus: types, forms and sums (test module)

Witnesses for `specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-002 to TS-010 and TS-013. The names are those of the clauses; the declarations are illustrative.

* identity: `Meters` as a synonym and as a structure, two structures with one shape, two lengths, `*T` and `*mut T`, and a cycle of synonyms (`meters_alias`, `meters_struct`, `lengths_apart`, `modes_apart`, `cycle_none`);
* forms: `Node` and a direct recursion, `?f32` and `?never`, the positions of the unit of TS-014 (`node_form`, `bad_formless`, `option_forms`, `unit_positions`, `consumed_z`);
* sums: the absent value, the same filler at `::None` and `::Some(0)`, the whole O4 of a filled sum, and the exact refusal of a sum with a hole (`same_filler`, `sum_moves`, `hole_stops`);
* operators: `Vec3 * f32`, `Vec3 * Vec3`, the reversed key and a duplicate by a synonym (`vec_table`, `vec_reversed`, `vec_duplicate`).

The moves are executions under the contracts `Θk`, whose leaves have one declared type: what they show is the kernel condition of S1 §63.3, and no typed domain. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem

/-! ## The declarations -/

abbrev scalar (p : Prim) : Ty := .prim p
abbrev len (n : Nat) : Const := .val .usize (.int n)
abbrev opt (t : Ty) : Ty := .app 0 (.ty t .nil)
abbrev boxed (t : Ty) : Ty := .app 7 (.ty t .nil)

/-- The declarations of the witnesses, by their positions. -/
def decls : List Decl :=
  [ optionDecl,                                                                              -- 0
    resultDecl,                                                                              -- 1
    { body := .alias (scalar .f32) },                                                        -- 2 `type Meters = f32`
    { body := .struct [("value", scalar .f32)] },                                            -- 3 `struct Meters { value: f32 }`
    { body := .struct [("value", scalar .f32)] },                                            -- 4 `struct Seconds { value: f32 }`
    { body := .alias (.app 6 .nil) },                                                        -- 5 `type A = B`
    { body := .alias (.app 5 .nil) },                                                        -- 6 `type B = A`
    { kinds := [.type], body := .box (.param 0), permits := { copy := false } },             -- 7 `Box[T]`
    { body := .struct [("value", scalar .i32), ("next", opt (boxed (.app 8 .nil)))] },       -- 8 `Node`
    { body := .struct [("value", scalar .i32), ("next", .app 9 .nil)] },                     -- 9 a direct recursion
    { body := .struct [("next", boxed (.app 10 .nil))] },                                    -- 10 `Loop`
    { body := .struct [("x", scalar .f32), ("y", scalar .f32), ("z", scalar .f32)] },        -- 11 `Vec3`
    { body := .alias (.app 11 .nil) },                                                       -- 12 `type V = Vec3`
    { kinds := [.type], body := .alias (.ptr .observe (.param 0)) } ]                        -- 13 `type Ref[T] = *T`

/-- A target with 64-bit `usize` and `isize`, where the code of a floating datum is a number of its width. -/
def target : Target := ⟨64, 64, (· < 2 ^ 16), (· < 2 ^ 32), (· < 2 ^ 64)⟩

abbrev Γt : TypeCtx := { decls := decls, target := target }

instance : DecidablePred Γt.target.f16 := fun c => inferInstanceAs (Decidable (c < 2 ^ 16))
instance : DecidablePred Γt.target.f32 := fun c => inferInstanceAs (Decidable (c < 2 ^ 32))
instance : DecidablePred Γt.target.f64 := fun c => inferInstanceAs (Decidable (c < 2 ^ 64))

/-- No declaration of these witnesses has an invariant. -/
abbrev free : Invariants := fun _ _ _ => True

/-! ## Identity (TS-002) -/

theorem res (n : Nat) {t r : Ty} (h : resolve Γt n t = some r) : Resolves Γt t r := (resolve_sound (Γ := Γt) n).1 _ _ h
theorem resArgs (n : Nat) {as bs : Ern.TypeSystem.Args} (h : resolveArgs Γt n as = some bs) : ResolvesArgs Γt as bs := (resolve_sound (Γ := Γt) n).2 _ _ h

theorem same_of {n : Nat} {t u r : Ty} (h : resolve Γt n t = some r ∧ resolve Γt n u = some r) : Same Γt t u := (same_of_resolve h.1 h.2).2 rfl
theorem apart_of {n : Nat} {t u r r' : Ty} (h : resolve Γt n t = some r ∧ resolve Γt n u = some r' ∧ r ≠ r') : ¬ Same Γt t u := fun e => h.2.2 ((same_of_resolve h.1 h.2.1).1 e)

/-- `type Meters = f32` denotes `f32` (TS-002). -/
theorem meters_alias : Same Γt (.app 2 .nil) (scalar .f32) := same_of (n := 3) (r := scalar .f32) (by decide)

/-- `struct Meters { value: f32 }` has a distinct nominal type, and another structure with the same shape cannot replace it (TS-002). Their forms are equal. -/
theorem meters_struct : ¬ Same Γt (.app 3 .nil) (scalar .f32) ∧ ¬ Same Γt (.app 3 .nil) (.app 4 .nil) ∧ Same Γt (.app 3 .nil) (.app 3 .nil) ∧
    ∃ f, FormOf Γt free (.app 3 .nil) f ∧ FormOf Γt free (.app 4 .nil) f := by
  refine ⟨apart_of (n := 3) (r := .app 3 .nil) (r' := scalar .f32) (by decide), apart_of (n := 3) (r := .app 3 .nil) (r' := .app 4 .nil) (by decide), same_of (n := 3) (r := .app 3 .nil) (by decide), .node [.leaf (.scalar .f32)], ?_, ?_⟩
  · exact .struct (D := decls[3]) rfl rfl (by decide) (.cons (.scalar (by decide) (by decide)) .nil)
  · exact .struct (D := decls[4]) rfl rfl (by decide) (.cons (.scalar (by decide) (by decide)) .nil)

/-- The length belongs to the identity (TS-005), even without bytes for the elements: `[2]f32` and `[3]f32`, `[0]void` and `[1]void`; the same length written through a synonym of the element is the same type. -/
theorem lengths_apart : ¬ Same Γt (.array (len 2) (scalar .f32)) (.array (len 3) (scalar .f32)) ∧ ¬ Same Γt (.array (len 0) (scalar .void)) (.array (len 1) (scalar .void)) ∧
    Same Γt (.array (len 2) (.app 2 .nil)) (.array (len 2) (scalar .f32)) :=
  ⟨apart_of (n := 4) (r := .array (len 2) (scalar .f32)) (r' := .array (len 3) (scalar .f32)) (by decide), apart_of (n := 4) (r := .array (len 0) (scalar .void)) (r' := .array (len 1) (scalar .void)) (by decide),
    same_of (n := 4) (r := .array (len 2) (scalar .f32)) (by decide)⟩

/-- A length is an admissible nonnegative constant of `usize` (TS-002, TS-005): a negative one, and one of another scalar type, form no type. -/
theorem lengths_checked : ¬ Formed Γt (.array (.val .usize (.int (-1))) (scalar .f32)) ∧ ¬ Formed Γt (.array (.val .u8 (.int 2)) (scalar .f32)) := by
  constructor <;> rintro ⟨_, h⟩ <;> cases h with | array h _ => revert h; decide

/-- The mode belongs to the identity of a pointer (TS-002: "A legal weakening of authority does not identify `*mut T` with `*T`"); a synonym with a parameter gives the same pointer. -/
theorem modes_apart : ¬ Same Γt (.ptr .modify (scalar .f32)) (.ptr .observe (scalar .f32)) ∧ Same Γt (.app 13 (.ty (scalar .f32) .nil)) (.ptr .observe (.app 2 .nil)) :=
  ⟨apart_of (n := 4) (r := .ptr .modify (scalar .f32)) (r' := .ptr .observe (scalar .f32)) (by decide), same_of (n := 5) (r := .ptr .observe (scalar .f32)) (by decide)⟩

/-- **`type A = B` with `type B = A` determines no type** (TS-002), and the twin with a constructor does. -/
theorem cycle_none : ¬ Formed Γt (.app 5 .nil) ∧ ¬ Formed Γt (.app 6 .nil) ∧ Formed Γt (.app 12 .nil) := by
  have hC : ∀ d, (d = 5 ∨ d = 6) → ∀ D, Γt.decls[d]? = some D → ∃ e as, D.body = .alias (.app e as) ∧ (e = 5 ∨ e = 6) := by
    rintro d (rfl | rfl) D h <;> cases h
    · exact ⟨6, .nil, rfl, .inr rfl⟩
    · exact ⟨5, .nil, rfl, .inl rfl⟩
  exact ⟨cycle_unformed hC (.inl rfl) _, cycle_unformed hC (.inr rfl) _, _, res 4 (r := .app 11 .nil) (by decide)⟩

/-- An application with a wrong arity or a wrong kind forms no type (TS-002). -/
theorem arity_checked : ¬ Formed Γt (.app 0 .nil) ∧ ¬ Formed Γt (.app 0 (.const (len 1) .nil)) ∧ Formed Γt (opt (scalar .f32)) := by
  refine ⟨?_, ?_, _, res 4 (r := opt (scalar .f32)) (by decide)⟩ <;> rintro ⟨_, h⟩ <;>
    cases h with
    | nominal hD _ hf _ => cases hD; exact hf
    | alias hD hb _ _ _ => cases hD; cases hb

/-! ## Forms (TS-005, TS-007, TS-009) -/

theorem no_scalar_empty {p : Prim} {v : Scalar} (h : p.Dom target v) : ¬ Uninhabited Γt free (scalar p) := fun hn => hn (.scalar v) (.scalar h)

/-- The absent value of an option, and a box of any inhabited type, are values. -/
theorem node_inhabited : ∃ v, HasVal Γt free (.app 8 .nil) v :=
  ⟨.tuple [.scalar (.int 0), .alt 0 []], .struct (D := decls[8]) rfl rfl (by decide) (.cons (.scalar (by decide)) (.cons (none_formed rfl rfl _) .nil)) trivial⟩

/-- **`Node` has a finite form** (TS-007, TS-023): its value, then an option with the discriminant and the position of the owner. The box stops the expansion. -/
theorem node_form : FormOf Γt free (.app 8 .nil) (.node [.leaf (.scalar .i32), .node [.leaf (.tag 2), .leaf (.owner 7 (.ty (.app 8 .nil) .nil))]]) := by
  have hb : ¬ Uninhabited Γt free (boxed (.app 8 .nil)) := fun hn => node_inhabited.elim fun v h => hn (.owner v) (.box (D := decls[7]) rfl rfl (by decide) h trivial)
  refine .struct (D := decls[8]) rfl rfl (by decide) (.cons (.scalar (by decide) (by decide)) (.cons ?_ .nil))
  refine .enum (D := optionDecl) rfl rfl (by decide) (.keep (fs := []) nofun .nil (.keep (fs := [_]) (gs := []) (fun t ht => ?_) (.cons (.box (as := .ty (.app 8 .nil) .nil) (D := decls[7]) rfl rfl (by decide) (resArgs 5 (bs := .ty (.app 8 .nil) .nil) (by decide))) .nil) .nil))
  obtain rfl := List.mem_singleton.1 ht; exact hb

/-- **A field of its own type has no form** (TS-007). The occurrence resolves: it is the materialization that fails. -/
theorem bad_formless : Formed Γt (.app 9 .nil) ∧ ∀ f, ¬ FormOf Γt free (.app 9 .nil) f :=
  ⟨⟨_, res 4 (r := .app 9 .nil) (by decide)⟩, direct_cycle (D := decls[9]) rfl rfl (by decide)⟩

/-- `Loop` has a finite form and no finite complete value (TS-023). -/
theorem loop_form : FormOf Γt free (.app 10 .nil) (.node [.leaf (.owner 7 (.ty (.app 10 .nil) .nil))]) ∧ ∀ v, ¬ HasVal Γt free (.app 10 .nil) v :=
  ⟨.struct (as := .nil) (D := decls[10]) rfl rfl (by decide) (.cons (.box (as := .ty (.app 10 .nil) .nil) (D := decls[7]) rfl rfl (by decide) (resArgs 5 (bs := .ty (.app 10 .nil) .nil) (by decide))) .nil), owned_cycle_empty (E := decls[7]) rfl rfl rfl⟩

/-- **`?f32` has a position for its payload, and `?never` has none** (TS-009): the payload of an alternative that has no value is left out, by the proof that `never` has none. -/
theorem option_forms : FormOf Γt free (opt (scalar .f32)) (.node [.leaf (.tag 2), .leaf (.scalar .f32)]) ∧ FormOf Γt free (opt (scalar .never)) (.node [.leaf (.tag 2)]) := by
  constructor
  · refine .enum (D := optionDecl) rfl rfl (by decide) (.keep (fs := []) nofun .nil (.keep (fs := [_]) (gs := []) (fun t ht => ?_) (.cons (.scalar (by decide) (by decide)) .nil) .nil))
    obtain rfl := List.mem_singleton.1 ht; exact no_scalar_empty (v := .float 0) (by decide)
  · exact .enum (D := optionDecl) rfl rfl (by decide) (.keep (fs := []) nofun .nil (.omit ⟨_, List.mem_singleton_self _, never_empty⟩ .nil))

/-- The unit of TS-014: `x` with its fields `a` and `z`, then `y`, under one root. -/
def unitForm : Form := .node [.node [.leaf (.scalar .f32), .leaf .mark], .leaf (.scalar .f32)]

/-- **The numbering of TS-014**: the unit, `x`, `x.a`, `x.z` and `y` are at 0 to 4, with both fields under `x` and the two bindings under the root. `x.z` has no byte and keeps its position. -/
theorem unit_positions : unitForm.shape (fun _ => 0) = [(none, 0), (some 0, 0), (some 1, 0), (some 1, 0), (some 0, 0)] ∧
    [[], [0], [0, 0], [0, 1], [1]].map unitForm.pos = [some 0, some 1, some 2, some 3, some 4] := by decide

/-! ## Sums (TS-009) -/

/-- The domains of the codes of a simple representation: the discriminant is an index, a floating datum is its code, and an owner has no filler. -/
def codes : Codes
  | .tag n, c => c < n
  | .scalar .f32, c => c < 2 ^ 32
  | .mark, c => c = 0
  | _, _ => False

/-- **`::None` and `::Some(0)` can have the same valid code at the position of the payload** (TS-009): their discriminants differ. Both lists are complete, in the existing domains. -/
theorem same_filler : Filled codes (Form.node [.leaf (.tag 2), .leaf (.scalar .f32)]).leaves [0, 0] ∧ Filled codes (Form.node [.leaf (.tag 2), .leaf (.scalar .f32)]).leaves [1, 0] ∧ ([0, 0] : List Nat) ≠ [1, 0] :=
  ⟨.cons (show 0 < 2 by decide) (.cons (show 0 < 2 ^ 32 by decide) .nil), .cons (show 1 < 2 by decide) (.cons (show 0 < 2 ^ 32 by decide) .nil), by decide⟩

/-- `?never` needs no filler (TS-009); an option of an owner is not covered by a representation that has no code for a passive owner. This is a limit of this representation: `none_formed` still forms the absent value. -/
theorem uncovered_owner : Filled codes (Form.node [.leaf (.tag 2)]).leaves [0] ∧ (∀ cs, ¬ Filled codes (Form.node [.leaf (.tag 2), .leaf (.owner 7 (.ty (.app 8 .nil) .nil))]).leaves cs) ∧ HasVal Γt free (opt (boxed (.app 8 .nil))) (.alt 0 []) :=
  ⟨.cons (show 0 < 2 by decide) .nil, no_filler (l := .owner 7 (.ty (.app 8 .nil) .nil)) (by simp [Form.leaves, Form.leavesOf]) fun _ h => h, none_formed rfl rfl _⟩

section moves

open Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Points

/-- Two places of the form `?f32`: 3 with the discriminant 4 and the payload 5, and 6 with 7 and 8. The source gets the discriminant 0, then the filler 0 if `filled`, and moves as a whole. -/
def sums (filled : Bool) : Program Θk Empty := scene [pair, pair] [] (steps ([once (.write (.var 4) (datum 0))] ++ (if filled then [once (.write (.var 5) (datum 0))] else []) ++ [once (.transfer (.var 3) (.var 6)), once (.readV (.var 7)) (some 30)]))

/-- The form of the two places is the one of `?f32`. -/
theorem sum_shape : (Form.node [.leaf (.tag 2), .leaf (.scalar .f32)]).shape (fun _ => 0) = pair := by decide

/-- **The whole O4 of an absent value whose positions are filled is legal** (TS-009; S1 §63), on both machines: the source is `Moved` and the destination gives the discriminant. -/
theorem sum_moves (m : Mach) : Walked (sums true) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [0], .write 3 5 [0], .move 3 3 4 6, .read 4 7, .exit] fun σ =>
    σ.st.S.I 4 = .moved ∧ σ.st.S.I 5 = .moved ∧ seenAt σ 30 = some (.data [0]) := by
  refine walked 19 [] ?_
  decide +kernel

/-- **The same transfer with the inactive position left `Uninit` is refused, at S1 §63.3 and by no earlier condition** (TS-009). -/
theorem hole_stops (m : Mach) : Walked (sums false) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 4 [0]] (Refuses (sums false) (.move 3 3 4 6) (63, 3, 1)) := by
  refine walked 11 [] ?_
  decide +kernel

/-- The unit of TS-014, and a place that receives its field `x.a`: the byte-free part `x.z` holds a duty, here the content 99. -/
def consuming : Program Θk Empty := scene [unitForm.shape (fun _ => 0), leaf] [] (steps [once (.write (.var 5) (datum 7)), once (.write (.var 6) (datum 99)), once (.transfer (.var 5) (.var 8)), once (.write (.var 6) (datum 0))])

/-- **When `x.a` is moved, the duty of `x.z` stays at the base plus 3** (TS-014: "a byte-free duty of `x.z` stays at b+3 when `x.a` is moved"), here at the place 6 for the base 3; and the field can then be discharged there. -/
theorem consumed_z (m : Mach) : Walked consuming m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 5 [7], .write 3 6 [99], .move 3 5 4 8] fun σ =>
    σ.st.S.I 5 = .moved ∧ σ.st.V 6 = some 99 ∧ kids σ.st.S.P 4 = [5, 6] ∧ kids σ.st.S.P 3 = [4, 7] := by
  refine walked 16 [] ?_
  decide +kernel

end moves

/-! ## Operators (TS-013) -/

abbrev vec : Ty := .app 11 .nil

/-- `Vec3 * f32`, `Vec3 * Vec3` and `f32 * Vec3`. -/
def table : List Entry := [⟨.mul, vec, scalar .f32, 1⟩, ⟨.mul, vec, vec, 2⟩, ⟨.mul, scalar .f32, vec, 3⟩]

/-- **The products of `Vec3` by `f32` and by `Vec3` are two keys** (TS-013), and the reversed product is a third one. -/
theorem vec_table : Coherent Γt table ∧ Key.mk .mul vec (scalar .f32) ≠ .mk .mul vec vec ∧ Key.mk .mul vec (scalar .f32) ≠ .mk .mul (scalar .f32) vec :=
  ⟨coherent_of_keys (n := 4) (ks := [⟨.mul, vec, scalar .f32⟩, ⟨.mul, vec, vec⟩, ⟨.mul, scalar .f32, vec⟩]) (by decide) (by decide), by decide, reversed_key (by decide)⟩

/-- **A synonym cannot create another key** (TS-013): `V * Meters` beside `Vec3 * f32` is a conflict. -/
theorem vec_duplicate : ¬ Coherent Γt (table ++ [⟨.mul, .app 12 .nil, .app 2 .nil, 4⟩]) :=
  key_conflict (i := 0) (j := 3) (by decide) rfl rfl rfl (same_of (n := 4) (r := vec) (by decide)) (same_of (n := 4) (r := scalar .f32) (by decide))

end Ern.Corpus.TypeSystem
