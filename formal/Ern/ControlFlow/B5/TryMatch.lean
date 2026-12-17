import Ern.ControlFlow.B4.PlanFacts

/-!
# B5 — `try` and its reference `match move` (B5.3.1, B5.2)

* `Domain`, `Variant`, `Inj`, `resolveInj`: the resolution of a declared error injection
  (B5.2.1) on semantic data: identity when the domains coincide, otherwise the unique variant of
  the target domain that designates the source domain; nothing in every other case.
* `Scrut`, `RetCtx`, `TrySite`: a `try e` site of the fragment: the delivering evaluation of `e`
  and its delivered container (discriminant leaf, common payload slot, root authority), the
  continuation destination of the success payload, and the return context of the enclosing
  invocation (root authority of `P`, its error domain, the payload part and the discriminant
  leaves of each injection, the end of the edge).
* `elabTry`: the direct elaboration of `try e`.
* `Arm`, `Body`, `MatchSite`, `elabMatch`: a separately written elaboration of a consuming
  `match move e` over any list of arms, each binding the payload by move and either yielding it
  as the value of the match or returning it as an injected error.
* `asMatch`: the reference match of B5.3.1 for a `try` site.
* `try_is_its_reference_match`: for every site, the two elaborations give the same plan.

The fresh identities of this fragment are those of the evaluation of `e` and of the return
context, shared by both elaborations; the binding of the payload is a designation of its part, not
a fresh place. The consistent renaming of B5.3.1 is therefore the identity here.

Not represented: discriminant values (the kernel has none: the discriminant is a leaf written or
read); types and the shapes of Specs 4 and 8 (B5.2.2 [O]); copyable payloads; patterns other than
a move binding of a whole payload; arms other than the two bodies; the protocols of the operands
of `e`; regions. The checks of O4 (S1 §63) are those of the kernel on executed instances.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.ControlFlow.B4 (KOp PStep Phase)

/-- A variant of an error domain (B5.2.1): its tag, the type of its payload, and the source domain
it designates for injection, if any. -/
structure Variant where
  tag : Nat
  payload : Nat
  injectFrom : Option Nat
deriving DecidableEq, Repr

/-- An error domain (B5.2.1): its identity and its variants. -/
structure Domain where
  id : Nat
  variants : List Variant
deriving DecidableEq, Repr

/-- A resolved injection (B5.2.1): identity, or the designated variant. -/
inductive Inj where
  | ident
  | variant (tag : Nat)
deriving DecidableEq, Repr

/-- **Resolution of a direct injection** (B5.2.1): by the ordered pair of domains; identity when
they coincide; otherwise the unique variant of the target domain designating the source domain.
A variant whose payload type is the source domain but which designates nothing supplies no
injection; missing or ambiguous designation gives nothing. No transitive search. -/
def resolveInj (src : Nat) (tgt : Domain) : Option Inj :=
  if src = tgt.id then some .ident
  else match tgt.variants.filter (fun v => v.injectFrom == some src) with
    | [v] => some (.variant v.tag)
    | _ => none

/-- The scrutinee `e` (B5.3.1): its delivering evaluation, its error domain, its delivered
container, the root authority over it, its discriminant leaf and its common payload slot. -/
structure Scrut where
  plan : List (PStep Nat)
  dom : Nat
  box : Nat
  auth : Nat
  disc : Nat
  pay : Nat

/-- The return context of the enclosing invocation (B5.3.1–B5.3.3, B5.2.2): the root authority of
its `P`, its error domain, the payload part and the discriminant leaves of `P` for each injection,
and the end of the edge (withdrawals, closings, final `O4`, `O7`). -/
structure RetCtx where
  auth : Nat
  dom : Domain
  part : Inj → Option Nat
  discs : Inj → List Nat
  edgeEnd : List (PStep Nat)

/-- A `try e` site (B5.3.1): the scrutinee, the continuation destination of the success payload,
the return context. -/
structure TrySite where
  e : Scrut
  dst : Nat
  ret : RetCtx

/-- A plan with a discriminating branch: the common prefix (evaluation of the scrutinee and one
read of its discriminant), the success branch, the error branch. -/
abbrev TryPlan := List (PStep Nat) × List (PStep Nat) × List (PStep Nat)

/-- **The direct elaboration of `try e`** (B5.3.1, B5.2.2): evaluate `e` once, read its
discriminant once; on success move the payload to the continuation; on error resolve the
injection, move the payload to the payload part of `P` for it, write the discriminant leaves of
`P`, then the end of the edge. Ill-formed (nothing) when the injection is missing or ambiguous. -/
def elabTry (s : TrySite) : Option TryPlan :=
  match resolveInj s.e.dom s.ret.dom with
  | none => none
  | some i =>
    match s.ret.part i with
    | none => none
    | some tp =>
      some (s.e.plan ++ [⟨.read s.e.auth [s.e.disc], .recover, []⟩],
        [⟨.transfer s.e.pay s.dst, .recover, []⟩],
        ⟨.transfer s.e.pay tp, .recover, []⟩ :: ⟨.write s.ret.auth (s.ret.discs i), .recover, []⟩ ::
          s.ret.edgeEnd)

/-! ## The consuming match -/

/-- The body of an arm whose pattern binds the payload by move (B5.3.1): the binding as the value
of the match, or `return ::Err(inject(x))`. -/
inductive Body where
  | yield
  | retErr
deriving DecidableEq, Repr

/-- An arm: the outer alternative it matches and its body. -/
structure Arm where
  alt : Nat
  body : Body
deriving DecidableEq, Repr

/-- A `match move e` site: the scrutinee, the outer alternatives of its result, the arms, the
destination of the value of the match, the return context. -/
structure MatchSite where
  e : Scrut
  alts : List Nat
  arms : List Arm
  dst : Nat
  ret : RetCtx

/-- The plan of a body, the payload bound by move (B5.3.1, B5.2.2). -/
def bodyPlan (m : MatchSite) : Body → Option (List (PStep Nat))
  | .yield => some [⟨.transfer m.e.pay m.dst, .recover, []⟩]
  | .retErr =>
    (resolveInj m.e.dom m.ret.dom).bind fun i => (m.ret.part i).map fun tp =>
      ⟨.transfer m.e.pay tp, .recover, []⟩ :: ⟨.write m.ret.auth (m.ret.discs i), .recover, []⟩ ::
        m.ret.edgeEnd

/-- The branches of the arms, in the order of the arms. -/
def armPlans (m : MatchSite) : List Arm → Option (List (Nat × List (PStep Nat)))
  | [] => some []
  | a :: l => (bodyPlan m a.body).bind fun b => (armPlans m l).map fun bs => (a.alt, b) :: bs

/-- The arms cover each outer alternative exactly once, and only those. -/
def coversOnce (alts : List Nat) (arms : List Arm) : Bool :=
  alts.all (fun a => alts.count a == 1 && (arms.map (·.alt)).count a == 1) &&
    arms.all (fun x => alts.contains x.alt)

/-- **The elaboration of a consuming `match move e`** (B5.3.1): the arms cover each outer
alternative exactly once; the scrutinee is evaluated once and its discriminant read once; each
alternative selects the plan of its arm. -/
def elabMatch (m : MatchSite) : Option (List (PStep Nat) × List (Nat × List (PStep Nat))) :=
  if coversOnce m.alts m.arms then
    (armPlans m m.arms).map fun bs =>
      (m.e.plan ++ [⟨.read m.e.auth [m.e.disc], .recover, []⟩], bs)
  else none

/-- The outer alternatives: success `0`, error `1`. -/
def okAlt : Nat := 0
def errAlt : Nat := 1

/-- **The reference match of a `try`** (B5.3.1):
`match move e { ::Ok(v) => v, ::Err(x) => return ::Err(inject(x)) }`. -/
def asMatch (s : TrySite) : MatchSite :=
  ⟨s.e, [okAlt, errAlt], [⟨okAlt, .yield⟩, ⟨errAlt, .retErr⟩], s.dst, s.ret⟩

/-- The branches of a `try` plan as the branches of a match. -/
def TryPlan.branches (p : TryPlan) : List (PStep Nat) × List (Nat × List (PStep Nat)) :=
  (p.1, [(okAlt, p.2.1), (errAlt, p.2.2)])

/-- **`try e` is its reference match** (B5.3.1, B5.2.1): for every site of the fragment, the
elaboration of the reference `match move` and the elaboration of `try e` are both ill-formed or
give the same plan: the same evaluation, one read of the discriminant, the same success and error
branches. The renaming of fresh identities is the identity (module documentation). -/
theorem try_is_its_reference_match (s : TrySite) :
    elabMatch (asMatch s) = (elabTry s).map TryPlan.branches := by
  have hc : coversOnce (asMatch s).alts (asMatch s).arms = true := rfl
  unfold elabMatch
  rw [ite_eq_left hc]
  simp only [asMatch, armPlans, bodyPlan, elabTry]
  cases hr : resolveInj s.e.dom s.ret.dom with
  | none => rfl
  | some i =>
    cases hp : s.ret.part i with
    | none => simp only [hp, Option.bind_some, Option.map_none, Option.bind_none]
    | some tp => simp only [hp, Option.bind_some, Option.map_some]; rfl

end Ern.ControlFlow.B5
