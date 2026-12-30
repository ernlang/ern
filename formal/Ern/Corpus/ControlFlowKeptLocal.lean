import Ern.Corpus.ControlFlowReinvoked

/-!
# Control flow corpus: a closure that retains a dying local (test module)

CF-T19 (S1 §31–§37, §79; O4, O5, O8; B6.4–6; B6.9–10). An environment is a capture and a number.

* `escaping_refused`: the function gives back an environment whose capture observes its own local: the final O4 is refused, on the anchor, before the O7;
* `invoked_inside`: the same environment is invoked in the function that makes it, then its capture ends: no request is refused;
* `anchored_escapes`: the capture observes a parameter: the environment is delivered, its capture goes to the authority of the caller at the O7, and the caller invokes it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Reinvoked

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- An environment: the capture, then the number. -/
abbrev envShape : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]

/-- The environment in `e` captures an observation of `x`; its number is 4. -/
def capturing (e x : Nat) : List PlanK := [once (.derive (.var x) .observe) (some 40), once (.pure (.field 1) [.var e]) (some 41), once (.install (.var 40) (.var 41)), once (.pure (.field 2) [.var e]) (some 42), once (.write (.var 42) (datum 4))]

/-- `add(&e) -> n`: reads through the capture, and adds the number. -/
def adds : FuncK where
  name := 66
  sig := { params := [⟨.observe, envShape⟩], result := some leaf }
  schema := { params := [10], result := 11 }
  body := steps [once (.pure (.field 1) [.var 10]) (some 30), once (.follow (.var 30) leaf) (some 31), once (.readV (.var 31)) (some 32), once (.pure (.field 2) [.var 10]) (some 33), once (.readV (.var 33)) (some 34), once (.pure .plus [.var 32, .var 34]) (some 35), once (.write (.var 11) (.var 35))]

/-- The invocation of the environment in `e`, whose result goes to `d`. -/
def adding₁ (n e d : Nat) : PlanK := ({ fn := 66, site := n, args := [{ param := 0, opd := .var e, held := n, taken := n + 1 }], dest := some ⟨.var d, n + 2⟩ } : SiteK).plan adds.sig

/-- `make(&x) -> e`: the capture is its own local, whose content is 3, if `own`, or the parameter. -/
def makes₁ (own : Bool) : FuncK where
  name := 67
  sig := { params := [⟨.observe, leaf⟩], result := some envShape }
  schema := { params := [10], result := 11, locals := [(12, leaf)] }
  body := steps (once (.write (.var 12) (datum 3)) :: capturing 11 (if own then 12 else 10))

/-- `inside() -> n`: the environment is a local; it is invoked, then its capture ends. -/
def inside : FuncK where
  name := 68
  sig := { result := some leaf }
  schema := { result := 11, locals := [(12, leaf), (13, envShape)] }
  body := steps (once (.write (.var 12) (datum 3)) :: capturing 13 12 ++ [adding₁ 60 13 11, once (.follow (.var 41) leaf) (some 43), once (.release (.var 43))])

/-- `x` is the place 3, the environment 4, the number 7 of the scene. -/
def giving₁ (own : Bool) : Program Θk Empty := scene [leaf, envShape, leaf] [makes₁ own, adds] (steps [once (.write (.var 3) (datum 1)), ({ fn := 67, site := 50, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }], dest := some ⟨.var 4, 52⟩ } : SiteK).plan (makes₁ own).sig, adding₁ 70 4 7, once (.readV (.var 7)) (some 80)])

def local₁ : Program Θk Empty := scene [leaf] [inside, adds] (steps [({ fn := 68, site := 50, dest := some ⟨.var 3, 52⟩ } : SiteK).plan inside.sig, once (.readV (.var 3)) (some 80)])

/-- **CF-T19** (S1 §63.6, §79; B6.10): the environment is complete in the local of the result, and its capture, the authority 11, observes the local 12 of the function. The final O4 is refused on this anchor, before any O7. -/
theorem escaping_refused (m : Mach) : Walked (giving₁ true) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .modify, .enter [6, 7] 5, .write 8 8 [0], .write 10 12 [3], .derive 10 12 .observe, .install 11 10, .write 9 11 [4]] (Refuses (giving₁ true) (.move 9 9 7 4) (63, 6, 2)) :=
  walked 47 [] (by decide +kernel)

/-- **CF-T19, the invocation inside**: the environment does not leave the function; it is invoked, its capture ends, and the function gives the sum 7. -/
theorem invoked_inside (m : Mach) : Walked local₁ m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .derive 3 3 .modify, .enter [4] 6, .write 5 4 [0], .write 7 6 [3], .derive 7 6 .observe, .install 9 8, .write 8 9 [4], .derive 8 7 .observe, .derive 6 5 .modify, .enter [10, 11] 2, .write 12 10 [0],
      .read 10 8, .read 9 6, .read 10 9, .write 13 11 [7], .move 13 11 11 5, .exit, .read 8 8, .release 9, .move 6 5 4 3, .exit, .read 3 3, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 80 = some (.data [7]) :=
  walked 92 [] (by decide +kernel)

/-- **CF-T19, an environment with an anchor that lives** (B6.9.2; S1 §73.4): the capture observes the parameter. The final O4 and the O7 are legal, and the caller invokes the environment, whose sum is 5. -/
theorem anchored_escapes (m : Mach) : Walked (giving₁ false) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .modify, .enter [6, 7] 5, .write 8 8 [0], .write 10 12 [3], .derive 6 3 .observe, .install 11 10, .write 9 11 [4], .move 9 9 7 4, .exit,
      .derive 4 4 .observe, .derive 5 7 .modify, .enter [12, 13] 2, .write 14 13 [0], .read 12 5, .read 11 3, .read 12 6, .write 15 14 [5], .move 15 14 13 7, .exit, .read 5 7, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 80 = some (.data [5]) :=
  walked 96 [] (by decide +kernel)

end Ern.Corpus.ControlFlow.Reinvoked
