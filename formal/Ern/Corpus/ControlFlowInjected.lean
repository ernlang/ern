import Ern.Corpus.ControlFlowRecovery
import Ern.ControlFlow.LocalUse

/-!
# Control flow corpus: the resolution of an injection, and the local use of a result (test module)

The conditions of formation on the use of a recoverable expression (B5.1.4; B5.2.1–2), decided on the declarations:

* `injections_refused`, `injections_accepted`, `shapes_apart` (B5-T03): an injection that is missing, ambiguous, declared for the other direction or for a chain of domains only; a payload of another resolved type, with the same shape; a payload whose shape does not correspond;
* `uses_refused`, `uses_accepted` (T2): the contexts that lose a recoverable result, and those that receive it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The injection (B5-T03) -/

/-- Three domains: the payload of the first two has the type 10, and that of the third one the type 11. -/
abbrev ioDomain : Domain := ⟨1, 10⟩
abbrev netDomain : Domain := ⟨2, 10⟩
abbrev appDomain : Domain := ⟨3, 11⟩

/-- The variant of `appDomain` for an error of `ioDomain`: the payload goes to the element 4 of the result, under a discriminant of its own, the element 3. -/
abbrev wrapped : Variant := { target := 3, source := 1, accepts := 10, into := [4], marks := [(3, 1)] }

/-- **B5-T03, the refusals** (B5.2.1): no declaration; two declarations for one ordered pair; a declaration for the other direction; a chain through a third domain, which is never searched; and a variant that accepts another resolved type, though both payloads are one leaf. -/
theorem injections_refused : inject [] [2] ioDomain appDomain = none ∧ inject [wrapped, { wrapped with into := [2], marks := [] }] [2] ioDomain appDomain = none ∧ inject [{ wrapped with target := 1, source := 3 }] [2] ioDomain appDomain = none ∧
    inject [{ target := 2, source := 1, accepts := 10, into := [2] }, { target := 3, source := 2, accepts := 10, into := [2] }] [2] ioDomain appDomain = none ∧ inject [{ wrapped with accepts := 11 }] [2] ioDomain appDomain = none ∧
    pair1.fits 2 [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0)] 4 = true := by decide

/-- **B5-T03, the twins** (B5.2.1–2): the identity for one domain, and the only declared variant for a distinct one, the result being larger than the source: the payload goes to its part, and the discriminant of the variant is written besides. A declaration for another pair changes nothing. -/
theorem injections_accepted : inject [] [2] ioDomain ioDomain = some ⟨[2], []⟩ ∧ inject [wrapped] [2] ioDomain appDomain = some ⟨[4], [(3, 1)]⟩ ∧ inject [wrapped, { wrapped with source := 2 }] [2] ioDomain appDomain = some ⟨[4], [(3, 1)]⟩ := by decide

/-- The result with the variant: the element 2 is the payload of the error, with its discriminant 3 and its content 4. -/
abbrev wide : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0)]

/-- **B5-T03** (B5.2.2; S1 §63.2): the resolution is not the transfer. A variant that is declared for the pair and accepts the type, but whose part 2 has two leaves, gives an injection and no plan: the O4 would not be between subtrees of one shape. With the part 4 there is one. -/
theorem shapes_apart : inject [{ wrapped with into := [2], marks := [] }] [2] ⟨1, 0⟩ ⟨3, 11⟩ = none ∧ inject [{ wrapped with accepts := 0, into := [2], marks := [] }] [2] ⟨1, 0⟩ ⟨3, 11⟩ = some ⟨[2], []⟩ ∧
    (tried.transport mainSlot wide [2] [2]).isNone = true ∧ (tried.transport mainSlot wide [2] [4]).isSome = true := by decide

/-- The function whose result is `wide`, and which propagates the error of `gives`. -/
abbrev wideEnclosing (vs : List Variant) : Enclosing Θc where
  result := mainSlot
  shape := wide
  channel := some { disc := 1, success := 7, failure := 2, successParts := [2], failureParts := [2] }
  domain := ⟨3, 11⟩
  variants := vs

/-- The whole elaboration of `try` follows these answers: a plan for the declared variant, an error of formation for the others. -/
theorem elaborations : ((⟨tried, [], 1⟩ : Trying Θc Empty).elaborate (wideEnclosing [{ wrapped with accepts := 0 }])).isSome = true ∧ ((⟨tried, [], 1⟩ : Trying Θc Empty).elaborate (wideEnclosing [])).isNone = true ∧
    ((⟨tried, [], 1⟩ : Trying Θc Empty).elaborate (wideEnclosing [{ wrapped with accepts := 0, into := [2], marks := [] }])).isNone = true := by decide

/-! ## The local use (T2) -/

/-- The signature of `file.close()`: a recoverable result. -/
abbrev closing' : Sig := { params := [⟨.move, leaf1⟩], result := some pair1, channel := some chan, endSelf := true }

/-- **T2, the refusals** (B5.1.4): the call alone; the direct action of a `defer`; the call alone in the block of an action; and a block whose value is the call, in a statement that drops it. -/
theorem uses_refused : ¬ LocallyUsed [.alone (.value closing')] ∧ ¬ LocallyUsed [.action (.value closing')] ∧ ¬ LocallyUsed [.within [.alone (.value closing')]] ∧ ¬ LocallyUsed [.alone (.block [] (.value closing'))] := by decide

/-- **T2, the twins** (B5.1.4): `let ignored = file.close();`, `is`, `match` and `try` receive the value, in a body or in the block of an action. The test says nothing of what becomes of the alternative, nor of a duty: those are apart (`Relinquished`, `EndsOK`). -/
theorem uses_accepted : LocallyUsed [.received (.value closing')] ∧ LocallyUsed [.within [.received (.value closing')]] ∧ LocallyUsed [.received (.block [.received (.value closing')] (.value closing'))] ∧ LocallyUsed [.alone (.value { closing' with channel := none })] := by decide

end Ern.Corpus.ControlFlow.Calls
