import Ern.Corpus.TypeSystemTypes
import Ern.TypeSystem.Calculation
import Ern.TypeSystem.Possession

/-!
# Type system corpus: the published properties (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-018 to TS-023 and TS-025. The edges `edges` are one choice for the transfer and the sharing, whose rules belong to the concurrent part (TS-020): they only have to satisfy the laws that TS-018 and TS-019 fix (`edges_lawful`).

* `nest_transfer`, `closed_cycle`: the summary of `Nest` is conditional on `X(T)`; two declarations that own each other without a producer have no duty (TS-021);
* `buffer_copy`: `Buf[f32, 8]`, `Buf[File, 0]` and a directly resolved `[0]File` (TS-022); `counter_copy`: `Counter` with a cell and with a number (TS-018); `exact_duty`: a possible duty is no actual one (TS-019);
* `node_transfer`: `Node` is transferable without the copy of its box; a field with a mandatory affinity defeats it, and the ordered handoff restores it (TS-020, TS-023); `three_cases`: the three cases of TS-020, apart;
* `modes`: the modes of TS-025;
* `chain_moves`, `chain_blocked`: the induction on the possessions of a state with two boxes.

`published` is a list of 45 entries that one pass certifies (`certified`): the calculation itself is `Ern.TypeSystem.summary`, and both give the same needs (`summaries`, `summary_iff`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Summaries

open Ern.MemoryModel.Access Ern.TypeSystem Ern.Corpus.TypeSystem

/-- An edge to a confined cell asks for the ordered handoff to change of context (S2 C35): it is there or not (`ordered`). -/
def edges (ordered : Bool) : Edges where
  access
    | _, .copy => [none]
    | _, .ends | _, .duty => []
    | .observe, .transfer => [some .share]
    | .modify, .transfer => [some .transfer]
    | _, .share => [some .share]
  cell
    | _, .copy => [none]
    | _, .ends => [some .ends]
    | _, .duty => [some .duty]
    | .confined, .transfer => if ordered then [some .transfer] else [none]
    | _, .transfer => [some .transfer]
    | .confined, .share => [none]
    | _, .share => [some .transfer]
  box
    | .copy => [none]
    | P => [some P]

theorem edges_lawful (ordered : Bool) : (edges ordered).Lawful := by
  constructor <;> intros <;> first
    | (rename_i m; cases m <;> simp [edges])
    | simp [edges]

abbrev num (n : Nat) : Args := .const (len n) .nil
abbrev tyArg (t : Ty) (as : Args := .nil) : Args := .ty t as

/-- The declarations of the cases, by their positions. -/
def decls : List Decl :=
  [ optionDecl,                                                                                                        -- 0
    { kinds := [.type], body := .box (.param 0), permits := { copy := false } },                                       -- 1 `Box[T]`
    { kinds := [.type], body := .struct [("value", .param 0), ("next", .app 0 (tyArg (.app 1 (tyArg (.app 2 (tyArg (.array (len 2) (.param 0))))))))] },  -- 2 `Nest[T]`
    { body := .struct [("fd", .prim .i32)], duty := true },                                                            -- 3 `File`
    { kinds := [.type, .const .usize], body := .struct [("items", .array (.param 1) (.param 0))] },                    -- 4 `Buf[T, N]`
    { kinds := [.type], body := .cell .confined (.param 0) },                                                          -- 5 `Cell[T]`
    { body := .struct [("n", .app 5 (tyArg (.prim .u32)))] },                                                          -- 6 `Counter`
    { body := .struct [("n", .prim .u32)] },                                                                           -- 7 the same with `n: u32`
    { body := .struct [("value", .prim .i32), ("next", .app 0 (tyArg (.app 1 (tyArg (.app 8 .nil)))))] },              -- 8 `Node`
    { body := .struct [("value", .prim .i32), ("slot", .app 5 (tyArg (.prim .u32))), ("next", .app 0 (tyArg (.app 1 (tyArg (.app 9 .nil)))))] },  -- 9 `Node` with a confined field
    { body := .struct [("next", .app 1 (tyArg (.app 11 .nil)))] },                                                     -- 10 a closed cycle
    { body := .struct [("next", .app 1 (tyArg (.app 10 .nil)))] },                                                     -- 11
    { kinds := [.type], body := .box (.param 0), permits := { copy := false, transfer := false } },                    -- 12 a box whose provider is bound to its context
    { body := .struct [("value", .prim .f32)] },                                                                       -- 13 `Meters`
    { body := .struct [("value", .prim .f32), ("source", .ptr .observe (.prim .f32))] } ]                              -- 14 `Meters` with a private access

abbrev Δ : TypeCtx := { decls := decls, target := target }

theorem decls_closed : Closed Δ := closed_of (by decide)

/-- The entries of a declaration whose properties are those of its first parameter. -/
def follows (d : Nat) (Ps : List Property) : List Row := Ps.map fun P => (d, P, .of P 0)
def refuses (d : Nat) (Ps : List Property) : List Row := Ps.map fun P => (d, P, .bad)

/-- The published summaries of the declarations, each entry after those from which it comes. -/
def published (ordered : Bool) : List Row :=
  follows 0 properties ++ refuses 1 [.copy] ++ follows 1 [.ends, .transfer, .share, .duty] ++ follows 2 properties ++ refuses 2 [.copy] ++ refuses 3 [.copy, .ends, .duty] ++ follows 4 properties ++
    refuses 5 [.copy, .share] ++ follows 5 [.ends, .duty] ++ (if ordered then follows 5 [.transfer] else refuses 5 [.transfer]) ++ refuses 6 [.copy, .share] ++ refuses 8 [.copy] ++ refuses 9 [.copy, .share] ++
    (if ordered then [] else refuses 6 [.transfer] ++ refuses 9 [.transfer]) ++ refuses 10 [.copy] ++ refuses 11 [.copy] ++ refuses 12 [.copy, .transfer] ++ follows 12 [.ends, .transfer, .share, .duty] ++ refuses 14 [.copy]

set_option maxRecDepth 4000 in
theorem certified : ∀ ordered, Certificate Δ (edges ordered) (published ordered) := by decide +kernel

/-- **The list is the summary of the declarations** (TS-021). -/
theorem summaries (ordered : Bool) {d : Nat} {P : Property} {a : Need} : (d, P, a) ∈ published ordered ↔ Needs Δ (edges ordered) d P a := certified_iff decls_closed (certified ordered)

/-- What a declaration needs for a property is the given list. -/
theorem needs_exactly {ordered : Bool} {d : Nat} {P : Property} {l : List Need} (h : ((published ordered).filter fun x => x.1 = d ∧ x.2.1 = P).map (·.2.2) = l) {a : Need} : Needs Δ (edges ordered) d P a ↔ a ∈ l := by
  subst h; rw [← summaries]; simp

theorem holds {ordered : Bool} {t : Ty} {P : Property} (ht : t.Within 0) (h : asksB (edges ordered) (published ordered) t P .bad = false) : Has Δ (edges ordered) t P := (has_iff (summaries ordered) ht).2 h
theorem fails {ordered : Bool} {t : Ty} {P : Property} (h : asksB (edges ordered) (published ordered) t P .bad = true) : Asks Δ (edges ordered) t P .bad := (asks_iff (summaries ordered)).1 h

theorem named {n d : Nat} : (Ty.app d .nil).Within n := .app fun i t h => by simp [Args.tyAt] at h
theorem applied {n d : Nat} {t : Ty} {as : Args} (ht : t.Within n) (h : ∀ i, as.tyAt i = none) : (Ty.app d (.ty t as)).Within n := .app fun i u h' => by
  cases i with
  | zero => cases h'; exact ht
  | succ i => rw [Args.tyAt, h i] at h'; cases h'

theorem no_type {n i : Nat} : (num n).tyAt i = none := by rcases i with _ | i <;> simp [Args.tyAt]
theorem no_arg {i : Nat} : Args.nil.tyAt i = none := by simp [Args.tyAt]

abbrev scalarTy (p : Prim) : Ty := .prim p
abbrev file : Ty := .app 3 .nil
/-- `Buf[t, n]`, and `Box[t]`. -/
abbrev buf (t : Ty) (n : Nat) : Ty := .app 4 (tyArg t (num n))
abbrev box (t : Ty) : Ty := .app 1 (tyArg t)
abbrev option (t : Ty) : Ty := .app 0 (tyArg t)

/-- **`Nest[T]`** (TS-021): its transfer needs the transfer of `T` and nothing else, though its expansion never ends. So `Nest[i32]` has it, and an incompatible affinity of the argument defeats it. -/
theorem nest_transfer : (∀ ordered a, Needs Δ (edges ordered) 2 .transfer a ↔ a = .of .transfer 0) ∧ Has Δ (edges false) (.app 2 (tyArg (.prim .i32))) .transfer ∧ Asks Δ (edges false) (.app 2 (tyArg (.app 6 .nil))) .transfer .bad :=
  ⟨fun ordered a => by rw [needs_exactly (l := [.of .transfer 0]) (by cases ordered <;> decide +kernel)]; simp, holds (applied .prim fun _ => no_arg) (by decide +kernel), fails (by decide +kernel)⟩

/-- **A closed cycle without a producer creates no duty** (TS-021), and it is copied by none of its declarations. With a producer in the cycle, the duty is there: `Nest[File]`. -/
theorem closed_cycle : (∀ ρ, ¬ MayOwe Δ (edges false) 10 ρ ∧ ¬ MayOwe Δ (edges false) 11 ρ) ∧ (∃ ρ, Guaranteed Δ (edges false) 10 .ends ρ) ∧ Asks Δ (edges false) (.app 2 (tyArg file)) .duty .bad := by
  have h₁ : ∀ a, ¬ Needs Δ (edges false) 10 .duty a := fun a h => by simpa using (needs_exactly (l := []) (by decide +kernel)).1 h
  have h₂ : ∀ a, ¬ Needs Δ (edges false) 11 .duty a := fun a h => by simpa using (needs_exactly (l := []) (by decide +kernel)).1 h
  refine ⟨fun ρ => ⟨fun ⟨a, h, _⟩ => h₁ a h, fun ⟨a, h, _⟩ => h₂ a h⟩, ⟨fun _ _ => False, fun a h => ?_⟩, fails (by decide +kernel)⟩
  simpa using (needs_exactly (l := []) (by decide +kernel)).1 h

/-- **`Buf[T, N]`** (TS-022): its copy needs the copy of `T`, without a test on `N`. So `Buf[f32, 8]` has it, `Buf[File, 0]` lacks it, and a directly resolved `[0]File` needs nothing. -/
theorem buffer_copy : (∀ a, Needs Δ (edges false) 4 .copy a ↔ a = .of .copy 0) ∧ Has Δ (edges false) (buf (.prim .f32) 8) .copy ∧ Asks Δ (edges false) (buf file 0) .copy .bad ∧ ∀ P, Has Δ (edges false) (.array (len 0) file) P :=
  ⟨fun a => by rw [needs_exactly (l := [.of .copy 0]) (by decide +kernel)]; simp, holds (applied .prim fun _ => no_type) (by decide +kernel), fails (by decide +kernel), fun P a h => by cases h with | array h _ => cases h⟩

/-- **`Counter`** (TS-018): with a shared cell it has no ordinary copy; with the number alone it has one. A private access takes it away from `Meters` (TS-017). -/
theorem counter_copy : Asks Δ (edges false) (.app 6 .nil) .copy .bad ∧ Has Δ (edges false) (.app 7 .nil) .copy ∧ Has Δ (edges false) (.app 13 .nil) .copy ∧ Asks Δ (edges false) (.app 14 .nil) .copy .bad :=
  ⟨fails (by decide +kernel), holds named (by decide +kernel), holds named (by decide +kernel), fails (by decide +kernel)⟩

/-- **A possible duty is no actual one** (TS-019): `?File` may owe, and its absent value holds no file; `?File` has no unconditional implicit end, while an access to the file has one and carries no duty. -/
theorem exact_duty : Asks Δ (edges false) (option file) .duty .bad ∧ HasVal Δ (fun _ _ _ => True) (option file) (.alt 0 []) ∧ Asks Δ (edges false) (option file) .ends .bad ∧ Has Δ (edges false) (.ptr .modify file) .duty ∧ Has Δ (edges false) (.ptr .modify file) .ends :=
  ⟨fails (by decide +kernel), none_formed rfl rfl _, fails (by decide +kernel), holds (.ptr named) (by decide +kernel), holds (.ptr named) (by decide +kernel)⟩

/-- **`Node`** (TS-020, TS-023): it has the transfer, its box has no copy. An added field with a mandatory affinity defeats the transfer, and the ordered handoff restores it. -/
theorem node_transfer : Has Δ (edges false) (.app 8 .nil) .transfer ∧ Asks Δ (edges false) (box (.app 8 .nil)) .copy .bad ∧ Asks Δ (edges false) (.app 8 .nil) .copy .bad ∧ Asks Δ (edges false) (.app 9 .nil) .transfer .bad ∧ Has Δ (edges true) (.app 9 .nil) .transfer :=
  ⟨holds named (by decide +kernel), fails (by decide +kernel), fails (by decide +kernel), fails (by decide +kernel), holds named (by decide +kernel)⟩

/-- **The three cases of TS-020, apart**: a provider that is bound to its context defeats the transfer, even with the ordered handoff; a confined cell has it with the ordered handoff only; and the exposure of this cell to two contexts that are able to use it at once stays refused with this guarantee. The transfer gives neither
the sharing nor the implicit end: a file is transferable. -/
theorem three_cases : (∀ ordered, Asks Δ (edges ordered) (.app 12 (tyArg (.prim .i32))) .transfer .bad) ∧ (Asks Δ (edges false) (.app 6 .nil) .transfer .bad ∧ Has Δ (edges true) (.app 6 .nil) .transfer) ∧ (∀ ordered, Asks Δ (edges ordered) (.app 6 .nil) .share .bad) ∧
    Has Δ (edges false) file .transfer ∧ Asks Δ (edges false) file .ends .bad :=
  ⟨fun o => by cases o <;> exact fails (by decide +kernel), ⟨fails (by decide +kernel), holds named (by decide +kernel)⟩, fun o => by cases o <;> exact fails (by decide +kernel), holds named (by decide +kernel), fails (by decide +kernel)⟩

/-! ## The modes (TS-025) -/

/-- Without a stated guarantee, the mode follows from the summary. -/
theorem copies {t : Ty} (h : Has Δ (edges false) t .copy) (C : Need → Prop) : passing Δ (edges false) C t = .copyValue := passing_copy.2 fun a ha => absurd ha (h a)
theorem observes {t : Ty} (h : Asks Δ (edges false) t .copy .bad) (C : Need → Prop) : passing Δ (edges false) C t = .observeAccess := by
  cases h' : passing Δ (edges false) C t with
  | observeAccess => rfl
  | copyValue => exact absurd rfl (passing_copy.1 h' _ h).2

/-- **The modes of TS-025**: the value for `f32`, `Meters`, `Buf[f32, 8]` and a large array of scalars; the observation for `Counter`, for `Buf[File, 0]`, and for a parameter `T` without a stated guarantee, **whatever a client gives for it** (`f32` included); the value again when the copy of `T` is required. -/
theorem modes : (∀ C, passing Δ (edges false) C (.prim .f32) = .copyValue ∧ passing Δ (edges false) C (.app 13 .nil) = .copyValue ∧ passing Δ (edges false) C (buf (.prim .f32) 8) = .copyValue ∧ passing Δ (edges false) C (.array (len 1000000) (.prim .u8)) = .copyValue ∧
      passing Δ (edges false) C (.app 6 .nil) = .observeAccess ∧ passing Δ (edges false) C (buf file 0) = .observeAccess) ∧
    (passing Δ (edges false) (fun _ => False) (.param 0) = .observeAccess ∧ (Ty.param 0).subst (tyArg (.prim .f32)) = .prim .f32 ∧ Has Δ (edges false) (.prim .f32) .copy) ∧ passing Δ (edges false) (fun a => a = .of .copy 0) (.param 0) = .copyValue :=
  ⟨fun C => ⟨copies (fun a h => by cases h) C, copies counter_copy.2.2.1 C, copies buffer_copy.2.1 C, copies (fun a h => by cases h with | array _ h => cases h) C, observes counter_copy.1 C, observes buffer_copy.2.2.1 C⟩, ⟨passing_abstract, rfl, fun a h => by cases h⟩, passing_constrained⟩

/-! ## A chain of two boxes (TS-023) -/

/-- Three places, each one owned by the one before it: a node in a frame, and the two nodes that its boxes own. -/
def chained : Statics := [((none, none, 0), true), ((none, some 0, 0), true), ((none, some 1, 0), true)]

theorem chained_wf : WF3 (S3.init chained) := (init_kinv (statics := chained) (by decide)).1.1

theorem chained_owns : Owns (S3.init chained) 0 1 ∧ Owns (S3.init chained) 1 2 :=
  ⟨⟨_, 0, rfl, rfl, by decide, .inl rfl⟩, ⟨_, 1, rfl, rfl, by decide, .inl rfl⟩⟩

theorem chained_usable : (S3.init chained).Usable 0 ∧ (S3.init chained).Usable 2 :=
  have h₀ : (S3.init chained).Usable 0 := .frame rfl rfl rfl (by decide)
  ⟨h₀, .place rfl rfl rfl (.place rfl rfl rfl h₀)⟩

/-- No affinity binds the node at `q` to its context; `B` is the list of the bound ones. -/
def Unbound (B : List Nat) (q : Nat) : Prop := q ∉ B

/-- **The transfer of a chain of two boxes** (TS-023): each node has the local conditions, here that no affinity binds it, and the induction gives the whole criterion at the first one. The premises on the nodes speak of one node at a time. -/
theorem chain_moves : Moves (S3.init chained) (Unbound []) 0 :=
  recursive_moves chained_wf (N := fun q => q < 3) (fun _ _ _ => by simp [Unbound]) (fun _ r _ _ hr => hr.lt) chained_usable.1 (by decide)

/-- The same chain, whose last node has a mandatory affinity: the first one is not transferable, though its own conditions and those of its direct box hold. -/
theorem chain_blocked : ¬ Moves (S3.init chained) (Unbound [2]) 0 ∧ Unbound [2] 0 ∧ Unbound [2] 1 :=
  ⟨blocked_moves (.step (o := 1) rfl rfl (.direct rfl rfl (by decide))) chained_usable.2 (by simp [Unbound]), by simp [Unbound], by simp [Unbound]⟩

end Ern.Corpus.TypeSystem.Summaries
