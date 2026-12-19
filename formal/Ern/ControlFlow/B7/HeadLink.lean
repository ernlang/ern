import Ern.ControlFlow.B7.WitAnnex

/-!
# B7 — `H-HeadLink` at a state, and its instances on the witnesses (B7.33)

`headLink s`: every active derived authority held by the current frame of a context covers only
leaves whose place has a frame equal to that frame or an ancestor of it (C3 `ancestorC`). The
statement concerns the current frame only; derivatives held by suspended frames are not read.
Evaluated on the end states of the hand-written trajectories and of emitted plans: it holds on
every state reached by moves that pass R1-M, and fails on each state reached by a move that R1-M
refuses and the base accepts.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- **`H-HeadLink` at a state** (B7.33): for every context with a current frame `f`, every active
derived authority held by `f` covers only leaves whose place has a frame `g` with `ancestorC g f`
(C3). A leaf without a frame imposes nothing. -/
def headLink (s : SC) : Bool :=
  (List.range s.C.length).all fun c => match (s.stk c).head? with
    | none => true
    | some f => (List.range s.A.length).all fun a => match s.A[a]? with
      | some y => !(y.active && y.origin.isSome && y.holder == .frame f) ||
          y.footprint.all fun l => match s.flat.pframe l with
            | some g => decide (s.ancestorC g f)
            | none => true
      | none => true

namespace WitAnnex

open Ern.ControlFlow.B7.WitEvents (K)
open Ern.ControlFlow.B7.Wit Ern.ControlFlow.B7.WitRights Ern.ControlFlow.B7.WitFrames

/-- **`H-HeadLink` on the witnesses** (B7.33; C5, S1 §63): it fails after the moves that the base
accepts and R1-M refuses (the owner moved by value or by O4 while the worker holds `dH`, the
mailbox created with `X` and `dB`, the owner carried while the scope keeps `d_i`, and the emitted
plan of `posted`), and holds after their twins and after the moves that pass R1-M (the owner moved
once the worker has released, the mailbox after both releases, the move inside the frame of the
source, the O4 of the aggregate, the stored right, the worker created with `dH`, the first site of
the mailbox and the release of its parameter). -/
theorem head_link_on_the_witnesses :
    (fin (w1owned ++ [K 1 (.write 4 [3]), c5 [] [(none, 0)] [(1, 4)]])).map headLink = some false ∧
    (fin (w1owned ++ [K 1 (.release 4), c5 [] [(none, 0)] [(1, 4)]])).map headLink = some true ∧
    (fin (w1owned ++ [K 0 (.derive 1 [1] .modify), K 0 (.enter [5] [(none, 0)]),
      K 0 (.transfer 1 4)])).map headLink = some false ∧
    (fin (w1owned ++ [K 1 (.release 4), K 0 (.derive 1 [1] .modify), K 0 (.enter [5] [(none, 0)]),
      K 0 (.transfer 1 4)])).map headLink = some true ∧
    (fin (w1mail ++ [c5 [5] [(none, 0), (none, 0)] [(1, 5)]])).map headLink = some false ∧
    (fin noParam).map headLink = some true ∧
    (fin carried).map headLink = some false ∧
    (fin (sameFrame ++ [K 0 (.transfer 1 3)])).map headLink = some true ∧
    (fin (aggPre ++ [K 0 (.transfer 1 6)])).map headLink = some true ∧
    headLink (finS (mailP ++ [pl (elabSite mailSite1), pl (elabSite mailSite2)])) = false ∧
    headLink (finS (mailP ++ [pl (elabSite mailSite1)])) = true ∧
    headLink (finS (mailP ++ [pl (elabSite mailSite1), R 1 (.release 7)])) = true ∧
    headLink (finS (storedP ++ [pl (elabSite sS)])) = true ∧ headLink (finS owned1) = true := by
  and_intros <;> decide +kernel

end WitAnnex

end Ern.ControlFlow.B7
