/-!
# The scalar domains (TS-003, TS-004)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-003 and the first paragraph of TS-004.

* `Prim`: the scalar constructors, with `void` and `never`, which have no scalar value;
* `Target`: what the target contract supplies, the widths of `usize` and `isize` and the floating domains. They are parameters, and nothing here restricts them (Specifications 7 and 8);
* `Prim.Dom`: the domain of a constructor. A domain is not an encoding, and no conversion nor overflow follows from it.
-/

namespace Ern.TypeSystem

/-- The scalar constructors of TS-003, and the two types of TS-004 that have no scalar value. Two constructors are distinct whatever their widths are. -/
inductive Prim where
  | bool
  | u8 | u16 | u32 | u64 | usize
  | i8 | i16 | i32 | i64 | isize
  | f16 | f32 | f64
  | void
  | never
deriving DecidableEq, Repr

/-- A scalar datum: a boolean, a number, or the code of a floating datum, whose meaning belongs to Specification 7. -/
inductive Scalar where
  | bool (b : Bool)
  | int (v : Int)
  | float (c : Nat)
deriving DecidableEq, Repr

/-- What the target contract supplies (TS-003): the widths of `usize` and `isize`, and the floating domains. -/
structure Target where
  usize : Nat
  isize : Nat
  f16 : Nat → Prop
  f32 : Nat → Prop
  f64 : Nat → Prop

/-- The unsigned bounds at the width `n` (TS-003): from 0 to `2ⁿ - 1`. -/
def Unsigned (n : Nat) (v : Int) : Prop := 0 ≤ v ∧ v ≤ 2 ^ n - 1

/-- The signed bounds at the width `n` (TS-003): from `-2ⁿ⁻¹` to `2ⁿ⁻¹ - 1`. -/
def Signed (n : Nat) (v : Int) : Prop := -2 ^ (n - 1) ≤ v ∧ v ≤ 2 ^ (n - 1) - 1

instance (n : Nat) (v : Int) : Decidable (Unsigned n v) := by unfold Unsigned; infer_instance
instance (n : Nat) (v : Int) : Decidable (Signed n v) := by unfold Signed; infer_instance

/-- **The domain of a scalar constructor** (TS-003, TS-004). `void` has no scalar value: its only value is the trivial one. `never` has no value. -/
def Prim.Dom (T : Target) : Prim → Scalar → Prop
  | .bool, .bool _ => True
  | .u8, .int v => Unsigned 8 v
  | .u16, .int v => Unsigned 16 v
  | .u32, .int v => Unsigned 32 v
  | .u64, .int v => Unsigned 64 v
  | .usize, .int v => Unsigned T.usize v
  | .i8, .int v => Signed 8 v
  | .i16, .int v => Signed 16 v
  | .i32, .int v => Signed 32 v
  | .i64, .int v => Signed 64 v
  | .isize, .int v => Signed T.isize v
  | .f16, .float c => T.f16 c
  | .f32, .float c => T.f32 c
  | .f64, .float c => T.f64 c
  | _, _ => False

instance (T : Target) [DecidablePred T.f16] [DecidablePred T.f32] [DecidablePred T.f64] (p : Prim) (v : Scalar) : Decidable (p.Dom T v) := by unfold Prim.Dom; split <;> infer_instance

/-- The boolean domain is `false` and `true`, and nothing else (TS-003). -/
theorem bool_dom {T : Target} {v : Scalar} : Prim.bool.Dom T v ↔ v = .bool false ∨ v = .bool true := by
  cases v with
  | bool b => cases b <;> simp [Prim.Dom]
  | _ => simp [Prim.Dom]

/-- 255 belongs to `u8` and 256 does not (TS-003), for every target. -/
theorem u8_last (T : Target) : Prim.u8.Dom T (.int 255) ∧ ¬ Prim.u8.Dom T (.int 256) := by simp [Prim.Dom, Unsigned]

/-- The bounds of `i8` (TS-003). -/
theorem i8_bounds (T : Target) : Prim.i8.Dom T (.int (-128)) ∧ Prim.i8.Dom T (.int 127) ∧ ¬ Prim.i8.Dom T (.int (-129)) ∧ ¬ Prim.i8.Dom T (.int 128) := by simp [Prim.Dom, Signed]

/-- **Equal widths do not identify two constructors** (TS-003): on a target where `usize` has 64 bits, `usize` and `u64` have one domain, and they are two types. -/
theorem same_width_apart {T : Target} (h : T.usize = 64) : (∀ v, Prim.usize.Dom T v ↔ Prim.u64.Dom T v) ∧ Prim.usize ≠ Prim.u64 :=
  ⟨fun v => by cases v <;> simp [Prim.Dom, h], by decide⟩

/-- The domain of `usize` is that of the target: one bit more changes it (TS-003). -/
theorem usize_target : ∃ T T' : Target, Prim.usize.Dom T (.int (2 ^ 32)) ∧ ¬ Prim.usize.Dom T' (.int (2 ^ 32)) :=
  ⟨⟨64, 64, fun _ => True, fun _ => True, fun _ => True⟩, ⟨32, 32, fun _ => True, fun _ => True, fun _ => True⟩, by simp [Prim.Dom, Unsigned], by simp [Prim.Dom, Unsigned]⟩

/-- A floating domain is the one that the target supplies (TS-003): none is fixed here. -/
theorem f32_target (D : Nat → Prop) (c : Nat) : Prim.f32.Dom ⟨64, 64, fun _ => False, D, fun _ => False⟩ (.float c) ↔ D c := Iff.rfl

/-- `void` and `never` have no scalar value (TS-004). -/
theorem no_scalar (T : Target) (v : Scalar) : ¬ Prim.void.Dom T v ∧ ¬ Prim.never.Dom T v := by cases v <;> simp [Prim.Dom]

/-- A number belongs to no boolean, and a boolean to no numeric constructor (TS-003): the sorts are apart. -/
theorem sorts_apart (T : Target) : ¬ Prim.bool.Dom T (.int 1) ∧ ¬ Prim.u8.Dom T (.bool true) := by simp [Prim.Dom]

end Ern.TypeSystem
