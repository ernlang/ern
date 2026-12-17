import Ern.ControlFlow.B5.Closure

/-!
# B5 — selection of the reason by the prepared outer alternative (B5.1.2, B5.1.3)

* `Val`: a prepared value as data: plain data, or an outer alternative `ok`/`err` with its
  payload, which may itself be a result.
* `Src`: how the returned value is produced: a variable holding it, or its direct constructor.
* `retReason`: the reason of a return: `Ordinary` without a result and for an outer success,
  `Error` for the outer error alternative, read from the prepared value once.

Not represented: types and channels (the resolved channel is the outer result of the value);
the physical read of the tag and its refinement (B5.1.3); constructions other than the two
sources.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

/-- A prepared value (B5.1.1): plain data, or an outer alternative with its payload. -/
inductive Val where
  | data (n : Nat)
  | ok (v : Val)
  | err (v : Val)
deriving DecidableEq, Repr

/-- The source of a returned value (B5.1.3): a variable holding it, or its direct constructor. -/
inductive Src where
  | var (v : Val)
  | ctor (v : Val)
deriving DecidableEq, Repr

/-- The value a source prepares. -/
def Src.val : Src → Val
  | .var v => v
  | .ctor v => v

/-- **The reason of a return** (B5.1.2, B5.1.3): selected by the prepared outer alternative only:
`Error` for the outer error alternative; `Ordinary` for a return without a result, plain data and
an outer success, whatever its payload. -/
def retReason : Option Src → Reason
  | none => .ordinary
  | some s =>
    match s.val with
    | .err _ => .error
    | _ => .ordinary

end Ern.ControlFlow.B5
