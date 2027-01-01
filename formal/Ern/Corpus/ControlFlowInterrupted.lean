import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a site whose second operand is an environment (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.2.1, last paragraph, B6.11.1–3 and B5.4.1, on both machines, for `f(move x, closure(move y), try g())`. `x` is the local 40; `y`, the local 42, has a duty; the environment is the local 41, which the second operand builds.

* `source_refused`: `g` fails. The direct move of `x` has only reserved it; the literal has consumed `y`. A deferred use of `y` is refused;
* `moved_runs`: a deferred use of the environment, which has received the duty; the reservations are withdrawn after the preparation of the error and before the action, and `x` is read by another action;
* `prepared_refused`: the preparation of the outcome itself writes `x`: the refusal comes earlier, from the reservation;
* `called_runs`: `g` succeeds: the call takes `x` and the environment.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Interrupted

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- `f(move a, end e, copy n)`: discharges the duty of `e`. -/
def uses : FuncK where
  name := 47
  sig := { params := [⟨.move, leaf⟩, ⟨.move, leaf⟩, ⟨.copy, leaf⟩], endSelf := true }
  schema := { params := [10, 12, 14] }
  body := steps [once (.readV (.var 10)) (some 30), once (.write (.var 12) (datum 0))]

/-- `closure(move y)`: one field, taken and established by the literal. -/
def closing : Literal Θk Empty where
  id := 5
  shape := leaf
  fields := [{ takes := .move (.var 42) 63 64, part := 0, into := .var 41 }]

def site (third : PlanK) (o : Opd) : SiteK := { fn := 47, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := closing.plan, opd := .var 41, held := 54, taken := 55 }, { param := 2, eval := third, opd := o, held := 56, taken := 57 }] }

/-- `peek(&a)`: reads `a`. -/
def peek : FuncK where
  name := 46
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := once (.readV (.var 10)) (some 30)

def peeking (x n : Nat) : PlanK := ({ fn := 46, site := n, args := [{ param := 0, opd := .var x, held := n, taken := n + 1 }] } : SiteK).plan peek.sig

def acting (l : List PlanK) : Program Θk Empty := calls [(40, leaf), (41, leaf), (42, leaf)] (.scope { id := 1 } (steps (once (.write (.var 40) (datum 7)) :: once (.write (.var 42) (datum 99)) :: l))) [ask, drop, uses, peek]

/-- `errdefer drop(q)`, then the site, whose third operand is `try ask(io)`. -/
def spread (q : Nat) : Program Θk Empty := acting [onError 7 (dropping q 70), onError 8 (peeking 40 75), (site (tryAsk 80 90 1) (.var 90)).sealed uses.sig, ok 1 0]

/-- **The source of the nested construction is consumed**, although the call has not been entered. -/
theorem source_refused (m : Mach) : Walked (spread 42) m ((Scenes.opening 8 ++ [.write 9 11 [7], .write 11 13 [99], .derive 9 11 .observe, .derive 11 13 .observe, .release 13, .derive 11 13 .modify, .move 14 13 10 12, .release 14,
      .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 16 14 .modify, .enter [17, 18] 4, .write 19 17 [0], .swap 2 false, .write 20 20 [5], .write 20 19 [2], .move 20 18 18 14, .exit, .read 16 15, .move 16 16 8 10, .write 8 9 [2],
      .free 14, .release 15, .release 12, .derive 9 11 .observe, .enter [21] 1, .write 22 21 [0], .read 21 11, .exit, .derive 11 13 .observe, .release 23, .derive 11 13 .modify, .enter [24] 2, .write 25 22 [0]])) (Refuses (spread 42) (.move 24 13 26 23) (63, 3, 1)) := by
  refine walked 199 [false] ?_
  decide +kernel

/-- **The duty is in the environment, a named storage that survives**: the action discharges it there. `x` is still `Init`, and its reservation is withdrawn. -/
theorem moved_runs (m : Mach) : Walked (spread 41) m ((Scenes.opening 8 ++ [.write 9 11 [7], .write 11 13 [99], .derive 9 11 .observe, .derive 11 13 .observe, .release 13, .derive 11 13 .modify, .move 14 13 10 12, .release 14,
      .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 16 14 .modify, .enter [17, 18] 4, .write 19 17 [0], .swap 2 false, .write 20 20 [5], .write 20 19 [2], .move 20 18 18 14, .exit, .read 16 15, .move 16 16 8 10, .write 8 9 [2],
      .free 14, .release 15, .release 12, .derive 9 11 .observe, .enter [21] 1, .write 22 21 [0], .read 21 11, .exit, .derive 10 12 .observe, .release 23, .derive 10 12 .modify, .enter [24] 2, .write 25 22 [0], .move 24 12 26 23, .write 26 23 [0], .exit, .move 8 8 5 3, .exit, .read 3 4, .exit])) fun σ => Over 2 σ := by
  refine walked 219 [false] ?_
  decide +kernel

/-- `g` succeeds, and both operands are taken. -/
theorem called_runs (m : Mach) : Walked (spread 41) m ((Scenes.opening 8 ++ [.write 9 11 [7], .write 11 13 [99], .derive 9 11 .observe, .derive 11 13 .observe, .release 13, .derive 11 13 .modify, .move 14 13 10 12, .release 14,
      .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 16 14 .modify, .enter [17, 18] 4, .write 19 17 [0], .swap 2 true, .write 20 20 [1], .write 20 19 [7], .move 20 18 18 14, .exit, .read 16 15, .read 16 16, .free 14,
      .release 12, .release 15, .derive 9 11 .modify, .derive 10 12 .modify, .enter [21, 22] 4, .write 23 21 [0], .move 21 11 24 22, .move 22 12 25 23, .write 26 24 [1], .read 24 22, .write 25 23 [0], .exit, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit])) fun σ => Over 7 σ := by
  refine walked 199 [true] ?_
  decide +kernel

/-- The third operand is an exchange whose failure prepares its outcome with a write of `x`. -/
def prepared : Program Θk Empty := acting [onError 7 (dropping 41 70), (site (exchange 10 (datum 0) (.seq (once (.write (.var 40) (datum 1))) (err 5 1))) (.lit (.data [1]))).sealed uses.sig, ok 1 0]

theorem prepared_refused (m : Mach) : Walked (prepared) m ((Scenes.opening 8 ++ [.write 9 11 [7], .write 11 13 [99], .derive 9 11 .observe, .derive 11 13 .observe, .release 13, .derive 11 13 .modify, .move 14 13 10 12, .release 14,
      .derive 10 12 .observe, .swap 2 false])) (Refuses (prepared) (.write 9 11 [1]) (67, 1, 3)) := by
  refine walked 79 [false] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Interrupted
