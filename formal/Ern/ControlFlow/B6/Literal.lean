import Ern.ControlFlow.B6.Resolve
import Ern.ControlFlow.B6.SymPlan

/-!
# B6 — the elaborator of an aggregate literal with five initializers (B6.3.2–B6.3.4, B6.4)

Level 1 of block B6 of the control flow design text. One elaborator serves the named aggregate and
the anonymous environment; it never receives that distinction (B6.3.1, DS-B6-3). It imports only
the resolution of captures and the symbolic plans: no kernel step, no precondition, no judgment of
block B3 and no executor is in its dependency closure.

* `LField`: a field with its initializer resolved to symbolic identities: admissible copy, direct
  move, `&x`, `&mut x`, nested production (B6.3.2).
* `litPos`, `elabLit6`: the reference plan of B6.3.2: the field positions in order (the copy
  performed, an `O1 Observe` reservation for a direct move, `&x` and `&mut x`, the plan of a
  nested production), then the `O3` of the reservations to replace in field order, then the
  `O1 Modify` in the same order, then the `O4` and `O8` in field order. The reservation of `&x` is
  stored by its own `O8` (fourth end, B6.3.3); for `&mut x` the replacement authority is stored.
  Each created identity is named by the step that creates it, never by a count of fields.
* `elabLitInt`: the plan of a literal interrupted by its field `j`, a nested production of which
  only the first `m` steps run (B6.4.1): the positions before `j`, that prefix, then the
  withdrawal of the due reservations in reverse order of acquisition. No `O4` and no `O8` of the
  literal.
* `BEnv`, `Dest`, `fieldsOf`: the passage from a schema of initializers (named or resolved) to
  fields; `envPlan`, `namedPlan`: the plans of an anonymous environment and of a named aggregate,
  through the same functions.

Not represented: the admissibility of a copy and its contract (Spec 4; the copy is a read of the
source and a write of the field), the contract of a nested production (its plan is given), types,
representations, the order of evaluation of the expressions of the positions (B6.3.2, step 1, is
the order of the list).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (KOp KMode AWit)

/-- A field with its initializer (B6.3.2), over symbolic identities. `dr` is the authority that
gives the right over the field (the root of the aggregate in the current frame). -/
inductive LField where
  /-- An admissible copy: read of `fp` through `src`, write of the field leaves `dl`. -/
  | copy (src : SRef) (fp : List SRef) (dr : SRef) (dl : List SRef)
  /-- A direct move of the place `pl` designated through `src` (route `rt`, footprint `fp`) into
  the field place `dst`, of leaves `dl`. -/
  | move (src : SRef) (rt fp : List SRef) (pl dst dr : SRef) (dl : List SRef)
  /-- `&x`: an observation of `fp` through `src`, stored in the field leaf `leaf`. -/
  | obs (src : SRef) (rt fp : List SRef) (leaf dr : SRef)
  /-- `&mut x`: a modification of `fp` through `src`, stored in the field leaf `leaf`. -/
  | mut (src : SRef) (rt fp : List SRef) (leaf dr : SRef)
  /-- A nested production with its own plan, its references relative to its first step. -/
  | nested (plan : List SStep)
deriving Repr

/-- A pointer or moved field after its position (B6.3.2): field index, initializer, and the
reference of its reservation. -/
structure FInfo where
  idx : Nat
  f : LField
  resv : SRef
deriving Repr

/-- The field replaces its reservation (B6.3.2: direct move and `&mut x`). -/
def LField.replaces : LField → Bool
  | .move .. => true
  | .mut .. => true
  | _ => false

/-- Source, route and footprint of a reserved field. -/
def LField.srcOf : LField → SRef × List SRef × List SRef
  | .move s rt fp .. => (s, rt, fp)
  | .obs s rt fp .. => (s, rt, fp)
  | .mut s rt fp .. => (s, rt, fp)
  | .copy s fp .. => (s, [], fp)
  | .nested _ => (.abs 0, [], [])

/-- **The field positions** (B6.3.2, step 1), from the plan step `k` and the field index `j`:
the steps, and the reserved fields in order. -/
def litPos (pi act : Nat) : Nat → Nat → List LField → List SStep × List FInfo
  | _, _, [] => ([], [])
  | k, j, f :: fs =>
    match f with
    | .copy src fp dr dl =>
      let r := litPos pi act (k + 2) (j + 1) fs
      (⟨.read src fp, .other, [⟨src, [], .observe, fp⟩]⟩ ::
        ⟨.write dr dl, .other, [⟨dr, [], .modify, dl⟩]⟩ :: r.1, r.2)
    | .move src rt fp _ _ _ _ | .obs src rt fp _ _ | .mut src rt fp _ _ =>
      let r := litPos pi act (k + 1) (j + 1) fs
      (⟨.derive src fp .observe, .acquire ⟨pi, act, j⟩, [⟨src, rt, .observe, fp⟩]⟩ :: r.1,
        ⟨j, f, .auth k 0⟩ :: r.2)
    | .nested p =>
      let r := litPos pi act (k + p.length) (j + 1) fs
      (p.map (SStep.shift k) ++ r.1, r.2)

/-- Step 3 of B6.3.2: the `O3` of the reservations to replace, in field order. -/
def litReleases (pi act : Nat) (is : List FInfo) : List SStep :=
  (is.filter (·.f.replaces)).map fun i =>
    ⟨.release i.resv, .ownEnd ⟨pi, act, i.idx⟩ .replace, [⟨i.resv, [], .observe, i.f.srcOf.2.2⟩]⟩

/-- Step 4 of B6.3.2: the `O1 Modify` in the same order. -/
def litModifies (is : List FInfo) : List SStep :=
  (is.filter (·.f.replaces)).map fun i =>
    ⟨.derive i.f.srcOf.1 i.f.srcOf.2.2 .modify, .other,
      [⟨i.f.srcOf.1, i.f.srcOf.2.1, .modify, i.f.srcOf.2.2⟩]⟩

/-- The replacement authority of each replaced field: the creation of its `O1 Modify`, the
`n`-th step from the step `k4`. -/
def modRefs (k4 : Nat) : Nat → List FInfo → List (Nat × SRef)
  | _, [] => []
  | n, i :: is => if i.f.replaces then (i.idx, .auth (k4 + n) 0) :: modRefs k4 (n + 1) is
    else modRefs k4 n is

/-- Lookup of the replacement of a field. -/
def mlook (j : Nat) : List (Nat × SRef) → SRef
  | [] => .abs 0
  | (a, r) :: l => if a = j then r else mlook j l

/-- Step 5 of B6.3.2: the `O4` and `O8` in field order. The reservation of `&x` is stored by its
own `O8`; for a direct move and `&mut x`, the replacement authority. -/
def litEstablish (pi act : Nat) (ms : List (Nat × SRef)) (is : List FInfo) : List SStep :=
  is.filterMap fun i =>
    match i.f with
    | .move _ rt fp pl dst dr dl =>
      let m := mlook i.idx ms
      some ⟨.transfer pl dst, .other, [⟨m, rt, .modify, fp⟩, ⟨dr, [], .modify, dl⟩]⟩
    | .obs _ _ fp leaf dr =>
      some ⟨.store i.resv leaf, .ownEnd ⟨pi, act, i.idx⟩ .store,
        [⟨i.resv, [], .observe, fp⟩, ⟨dr, [], .modify, [leaf]⟩]⟩
    | .mut _ _ fp leaf dr =>
      let m := mlook i.idx ms
      some ⟨.store m leaf, .other, [⟨m, [], .modify, fp⟩, ⟨dr, [], .modify, [leaf]⟩]⟩
    | _ => none

/-- **The reference plan of a literal** (B6.3.2), placed at the step `o` of the enclosing plan,
for the protocol instance `pi` of the activation `act`. -/
def elabLit6 (pi act o : Nat) (fs : List LField) : List SStep :=
  let p := litPos pi act o 0 fs
  let k3 := o + p.1.length
  let rl := litReleases pi act p.2
  let k4 := k3 + rl.length
  let md := litModifies p.2
  p.1 ++ rl ++ md ++ litEstablish pi act (modRefs k4 0 p.2) p.2

/-- **The plan of a literal interrupted by its field `j`** (B6.4.1; B5.3, B5.5.3): the positions
of the fields before `j`, the first `m` steps of the nested production `j`, then the withdrawal
of the due reservations in reverse order of acquisition. -/
def elabLitInt (pi act o : Nat) (fs : List LField) (j m : Nat) : List SStep :=
  let p := litPos pi act o 0 (fs.take j)
  let sub := match fs[j]? with
    | some (.nested q) => (q.take m).map (SStep.shift (o + p.1.length))
    | _ => []
  p.1 ++ sub ++ p.2.reverse.map fun i =>
    ⟨.release i.resv, .ownEnd ⟨pi, act, i.idx⟩ .withdraw, [⟨i.resv, [], .observe, i.f.srcOf.2.2⟩]⟩

/-! ## From a schema to fields (B6.3.1) -/

/-- The binding environment of an activation (B6.2.1): for a binding instance, the authority
designating it, its route, its footprint and its place. -/
abbrev BEnv := BInst → Option (SRef × List SRef × List SRef × SRef)

/-- The destination of a field: its place, its leaves, and the authority giving the right over
it. -/
structure Dest where
  place : SRef
  leaves : List SRef
  dr : SRef
deriving DecidableEq, Repr

/-- The field of an initializer at its destination (B6.3.2); the plans of nested productions are
given by `prods`. -/
def fieldOf (be : BEnv) (prods : Nat → List SStep) (i : Init) (d : Dest) : Option LField :=
  match i with
  | .copy b => (be b).map fun (s, _, fp, _) => .copy s fp d.dr d.leaves
  | .move b => (be b).map fun (s, rt, fp, pl) => .move s rt fp pl d.place d.dr d.leaves
  | .obs b => (be b).map fun (s, rt, fp, _) => .obs s rt fp d.place d.dr
  | .mut b => (be b).map fun (s, rt, fp, _) => .mut s rt fp d.place d.dr
  | .nested p => some (.nested (prods p))

/-- The fields of a schema at its destinations, in order; `none` if a binding is not in the
environment or the lengths differ. -/
def fieldsOf (be : BEnv) (prods : Nat → List SStep) : List Init → List Dest → Option (List LField)
  | [], [] => some []
  | i :: is, d :: ds => do
    let f ← fieldOf be prods i d
    let r ← fieldsOf be prods is ds
    return f :: r
  | _, _ => none

/-- The plan of an anonymous environment (B6.2.2, B6.3.2): the resolved schema of the site,
through the common elaborator. -/
def envPlan (pi act o : Nat) (be : BEnv) (prods : Nat → List SStep) (s : Site) (b : Body)
    (ds : List Dest) : Option (List SStep) :=
  (fieldsOf be prods (resolve s b.occs) ds).map (elabLit6 pi act o)

/-- The plan of a named aggregate literal (B6.3.1): its written initializers, through the same
functions. -/
def namedPlan (pi act o : Nat) (be : BEnv) (prods : Nat → List SStep) (fields : List Init)
    (ds : List Dest) : Option (List SStep) :=
  (fieldsOf be prods fields ds).map (elabLit6 pi act o)

/-- **An environment without implicit capture is planned as the named aggregate of its written
initializers** (B6.3.1, B6.3.2; DS-B6-3): one elaboration, no closure-specific function. -/
theorem envPlan_eq_namedPlan (pi act o : Nat) (be : BEnv) (prods : Nat → List SStep) (s : Site)
    (b : Body) (ds : List Dest) (h : implicitObs s b.occs = []) :
    envPlan pi act o be prods s b ds = namedPlan pi act o be prods s.written ds := by
  simp [envPlan, namedPlan, resolve, h]

/-- **The plan of an environment depends on the body only through the referenced instances**
(B6.2.3): no expression of the body is an input of the plan. -/
theorem envPlan_body (pi act o : Nat) (be : BEnv) (prods : Nat → List SStep) (s : Site)
    (b₁ b₂ : Body) (ds : List Dest) (h : ∀ x, referenced b₁.occs x = referenced b₂.occs x) :
    envPlan pi act o be prods s b₁ ds = envPlan pi act o be prods s b₂ ds := by
  simp only [envPlan, resolve_body s b₁ b₂ h]

/-! ## Roles are derived (B5.5.2, B6.3.4) -/

/-- The roles of a plan. -/
def roles (p : List SStep) : List SRole := p.map (·.role)

/-- **The roles of an annotated plan are those its elaboration derives** (B6.3.4; B5.5.2): the
plan with its roles erased and re-derived from the same fields is the same plan. A plan whose
annotations differ from the derived ones is refused by this check, so no role is taken from the
annotation alone. -/
def rolesFaithful (pi act o : Nat) (fs : List LField) (p : List SStep) : Bool :=
  p.map (fun x => (x.op, x.wit)) == (elabLit6 pi act o fs).map (fun x => (x.op, x.wit)) &&
    roles p == roles (elabLit6 pi act o fs)

end Ern.ControlFlow.B6
