import Ern.Corpus.ControlFlowScripted
import Ern.Corpus.ControlFlowEnclosed
import Ern.Corpus.ControlFlowDesignate
import Ern.Corpus.ControlFlowBlocks

/-!
# Control flow corpus: adverse cases of one context (test module)

The cases S3-HC-01 to S3-HC-03 and S3-HC-05 to S3-HC-10, on the reference. Each statement has its level: a script of the kernel, with the list of its conditions that fail (`failures`, `failures_nil`); a designated plan; or the execution of a program, on both machines, with the condition that refuses its next request. A script that the kernel accepts is not an accepted program.

* 01: two arrivals at one read, after a call that has taken the value or without it;
* 02: an exit that crosses an inner loop and skips an action of the error, before the progression of the outer loop;
* 03: the same contents at the end, and two orders of the ends: the kernel accepts both in each plan, and the designated plans are not the same;
* 05: two reservations in two activations: each one ends its own, on its own edge;
* 06: a pin that is made and ended inside a call: nothing of it is seen at the return, but the prefix has used the right;
* 07: two results in one arena; a dependence on the value of the arena is not an observation of it;
* 08: a callee that takes the owner of its destination;
* 09: a duty in the charge of an error, two activations below;
* 10: a view and a diagnostic that survive a capture.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Adverse

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Scripted

/-- A context, its request and the observation, without any `Atomic` leaf. -/
abbrev Step₁ := Deed [] (fun _ _ _ => True) dueF

/-- A place of one leaf, and a part of the place `r`. -/
abbrev own : Option Nat × Nat := (none, 0)
abbrev part (r : Nat) : Option Nat × Nat := (some r, 0)

/-- **The conditions of the kernel that fail** for a request, in the order of Spec 1 (`Calls.conditions_iff`). The request is legal for the kernel if the list is empty. -/
def failures (st : Shared) (c : Nat) (d : Demand (capΘ [] (fun _ _ _ => True) dueF)) : List Calls.At := ((Calls.conditions st.S c d).filter fun x => !x.2).map (·.1)

theorem failures_nil {st : Shared} {c : Nat} {d : Demand (capΘ [] (fun _ _ _ => True) dueF)} (hd : Calls.Listed d) : failures st c d = [] ↔ KPre c d st := by
  rw [← Calls.conditions_iff hd]
  unfold failures
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact ⟨fun h x hx => by simpa using h x hx, fun h x hx => by simpa using h x hx⟩

/-! ## S3-HC-01 -/

/-- `x` and the place of the result; then the call of a function that takes `x` by value and gives a result. -/
def written₁ : List Step₁ := [(0, .bootEnter [] [own, own], .none), (0, .write 0 0 [5], .none)]
def called₁ : List Step₁ := [(0, .derive 0 0 .observe, .none), (0, .release 2, .none), (0, .derive 0 0 .modify, .none), (0, .derive 1 1 .modify, .none), (0, .enter [3, 4] [own, own], .none), (0, .transfer 3 0 5 2, .none), (0, .write 6 3 [7], .none), (0, .transfer 6 3 4 1, .none), (0, .exit, .none)]

/-- **S3-HC-01, on the machine** (S1 §63, §66): after the call `x` is `Moved`, the result is `Init`, the read of `x` fails on the initialization alone, and a modification of `x` can still be derived. Without the call, or once `x` is written again, the read is legal. -/
theorem taken_then_read : Did (written₁ ++ called₁) (fun st => (st.S.I 0 = .moved ∧ st.S.I 1 = .init) ∧ failures st 0 (.readV 0 0) = [(66, 1, 2)] ∧ failures st 0 (.derive 0 0 .modify) = []) ∧
    Did (written₁ ++ [(0, .readV 0 0, .content [5])]) (fun _ => True) ∧ Did (written₁ ++ called₁ ++ [(0, .write 0 0 [1], .none), (0, .readV 0 0, .content [1])]) (fun _ => True) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-! ## S3-HC-03 -/

/-- `U`, the place 0, with the leaves 1 and 2; `D`, the place 3; `z`, the place 4, which the authority 3 observes. The second leaf of `U` is written once after the move of the first one, and also before it if `early`. -/
def plan₃ (early : Bool) : List Step₁ := [(0, .bootEnter [] [own, part 0, part 0, own, own], .none), (0, .write 0 1 [5], .none)] ++ (if early then [(0, .write 0 2 [6], .none)] else []) ++ [(0, .write 2 4 [1], .none), (0, .derive 2 4 .observe, .none), (0, .transfer 0 1 1 3, .none), (0, .write 0 2 [7], .none)]

/-- **S3-HC-03, on the machine** (S1 §62, §63, §69): the two plans end with the first leaf `Moved`, the second one and `D` `Init`, and the same authorities; in each of them both orders of the end of `U` and of the end of the observation are legal. -/
theorem two_orders : ∀ early ∈ [false, true], Did (plan₃ early) (fun st => (st.S.I 1, st.S.I 2, st.S.I 3) = (.moved, .init, .init) ∧ st.S.A.map (fun y => (y.origin, y.active)) = [(none, true), (none, true), (none, true), (some 2, true)]) ∧
    Did (plan₃ early ++ [(0, .endV 0, .none), (0, .release 3, .none)]) (fun _ => True) ∧ Did (plan₃ early ++ [(0, .release 3, .none), (0, .endV 0, .none)]) (fun _ => True) := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩, did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-- **S3-HC-03, what the kernel does not say** (B3.5.5–B3.5.6): the designated plan of the same two texts. If the second leaf of `U` is written after the move only, `U` has closed with the move, and opens a new occurrence that is younger than the observation: it ends first. If it was written before, the occurrence of `U` has kept its rank, and the observation ends first. The branch drops both demands at once. -/
theorem two_ranks :
    Frontiers (decl [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (none, 0), (none, 0)] [1]) (line [put 5 1, put 2 4, obs 5 20, mv 2 4, put 3 6, when' (line [look 3, look 20])])
      [(aft 25, [o3 20]), (aft 22, [o12 1]), (.branch 20 false none, [o12 1, o3 20])] ∧
    Frontiers (decl [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (none, 0), (none, 0)] [1]) (line [put 5 1, put 2 4, put 3 6, obs 5 20, mv 2 4, put 3 6, when' (line [look 3, look 20])])
      [(aft 29, [o3 20]), (aft 26, [o12 1]), (.branch 24 false none, [o3 20, o12 1])] := by
  constructor <;> decide +kernel

/-! ## S3-HC-05 -/

/-- `x` and `y`; `F` keeps the reservation 2 on `x`, and calls `W` with `y`; the frame `G` of `W` has the reservation 5 on `y`. -/
def nested₅ : List Step₁ := [(0, .bootEnter [] [own, own], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 1 .observe, .none), (0, .release 3, .none), (0, .derive 1 1 .modify, .none), (0, .enter [4] [], .none), (0, .derive 4 1 .observe, .none)]

/-- **S3-HC-05, on the machine** (S1 §43, §60, §62.2, §72, §73): in `G`, the end of its own reservation 5 is legal, and that of the reservation 2 of `F` fails on its holder alone, before and after. Back in `F`, the modification of `x` fails while 2 is active, on its mode and on the other access, and it is legal once 2 has ended. The kernel also accepts the return of `G` without the end of 5, which this return ends: the withdrawal is a duty of B5.5, not of S1. -/
theorem two_activations : Did nested₅ (fun st => failures st 0 (.release 5) = [] ∧ failures st 0 (.release 2) = [(62, 2, 1)] ∧ failures st 0 .exit = []) ∧
    Did (nested₅ ++ [(0, .release 5, .none)]) (fun st => failures st 0 (.release 2) = [(62, 2, 1)]) ∧ Did (nested₅ ++ [(0, .release 5, .none), (0, .exit, .none)]) (fun st => failures st 0 (.derive 0 0 .modify) = [(60, 2, 3), (60, 3, 1)]) ∧
    Did (nested₅ ++ [(0, .release 5, .none), (0, .exit, .none), (0, .release 2, .none), (0, .derive 0 0 .modify, .none)]) (fun _ => True) ∧ Did (nested₅ ++ [(0, .exit, .none)]) (fun st => ¬ st.S.flat.Active 5) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-! ## S3-HC-08 -/

/-- `X`, the place 0, and a provider; `D`, the place 2, is not initialized, and `X` owns it. The caller keeps `u`, the authority 3, on `D`; it has `m`, 5, on `X`, and `r`, 6, on `D`. The callee has the locals 3, `Y`, and 4, which is written. -/
def lent₈ : List Step₁ := [(0, .bootEnter [] [own, own], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .alloc 1 0 [own], .none), (0, .derive 2 2 .modify, .none), (0, .derive 0 0 .observe, .none), (0, .release 4, .none), (0, .derive 0 0 .modify, .none), (0, .derive 3 2 .modify, .none), (0, .enter [5, 6] [own, own], .none), (0, .write 8 4 [9], .none)]

/-- **S3-HC-08, the destination leaves with its owner** (S1 §63, §72.3, §73.4; B4.4.2, B4.6.1–3): the callee moves `X` in its local, and the frame of `D` becomes its own; the final O4 to `D` is legal all the same. The return is refused, with this O4 or without it, on the origin of a surviving authority alone: `u` has lost its own. -/
theorem owner_taken : Did lent₈ (fun st => st.S.flat.pframe 2 = some 1 ∧ failures st 0 (.transfer 5 0 7 3) = []) ∧
    Did (lent₈ ++ [(0, .transfer 5 0 7 3, .none)]) (fun st => st.S.flat.pframe 2 = some 2 ∧ failures st 0 (.transfer 8 4 6 2) = [] ∧ failures st 0 .exit = [(73, 4, 1)]) ∧
    Did (lent₈ ++ [(0, .transfer 5 0 7 3, .none), (0, .transfer 8 4 6 2, .none)]) (fun st => failures st 0 .exit = [(73, 4, 1)]) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-- **S3-HC-08, the twins** (S1 §62, §66, §73): without the move of `X`, or with `X` given back before the final O4, the return is legal, and the caller reads `D` through `u`. -/
theorem owner_given_back : Did (lent₈ ++ [(0, .transfer 8 4 6 2, .none), (0, .exit, .none), (0, .readV 3 2, .content [9]), (0, .release 3, .none)]) (fun _ => True) ∧
    Did (lent₈ ++ [(0, .transfer 5 0 7 3, .none), (0, .transfer 7 3 5 0, .none), (0, .transfer 8 4 6 2, .none), (0, .exit, .none), (0, .readV 3 2, .content [9])]) (fun _ => True) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## S3-HC-10 -/

/-- `X`, the place 0; `H`, 1, holds the authority `h`, 5, on `X`; `K`, 2; `D`, 3, with a view, 4, and a diagnostic, 5; the capture `E`, 6, holds 6, which derives from `h`. The callee moves `E` in its local, gives a view of `X` that derives from the capture, and a diagnostic that depends on the capture. -/
def consumed₁₀ : List Step₁ := [(0, .bootEnter [] [own, own, own, own, part 3, part 3, own], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .observe, .none), (0, .install 5 1 1, .none), (0, .derive 5 0 .observe, .none), (0, .install 6 4 6, .none), (0, .derive 4 6 .observe, .none), (0, .release 7, .none), (0, .derive 4 6 .modify, .none), (0, .derive 3 3 .modify, .none),
  (0, .enter [8, 9] [own, own, part 1, part 1], .none), (0, .transfer 8 6 10 7, .none), (0, .derive 6 0 .observe, .none), (0, .install 12 11 9, .none), (0, .write 11 10 [3], .none), (0, .depend 11 10 6, .none), (0, .transfer 11 8 9 3, .none), (0, .exit, .none)]
/-- `H` is then moved in `K`, and `X` is read through the view. -/
def moved₁₀ : List Step₁ := consumed₁₀ ++ [(0, .transfer 1 1 2 2, .none), (0, .readV 12 0, .content [5])]

/-- **S3-HC-10, two obstacles on one origin** (S1 §62.3–4, §63, §64, §69, §73.4): after the return the view derives from `h`, and the diagnostic depends on `h`. After the move of `H` the end of `h` fails twice; with the end of the view alone, on the diagnostic; with the end of the diagnostic alone, on the view. Once both have ended, in whatever state the field of the view is, `h` ends. -/
theorem two_survivors : Did moved₁₀ (fun st => (st.S.flat.org 12 = some 5 ∧ st.S.D 5 = [5]) ∧ failures st 0 (.release 5) = [(62, 3, 1), (62, 4, 1)]) ∧
    Did (moved₁₀ ++ [(0, .release 12, .none)]) (fun st => failures st 0 (.release 5) = [(62, 4, 1)]) ∧ Did (moved₁₀ ++ [(0, .endV 5, .none)]) (fun st => failures st 0 (.release 5) = [(62, 3, 1)]) ∧
    Did (moved₁₀ ++ [(0, .release 12, .none), (0, .endV 5, .none), (0, .release 5, .none)]) (fun _ => True) ∧ Did (moved₁₀ ++ [(0, .release 12, .none), (0, .endV 4, .none), (0, .endV 5, .none), (0, .release 5, .none)]) (fun _ => True) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-! ## The programs -/

section
open Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- `f(move x) -> n`: the result is 3. -/
def takes₁ : FuncK where
  name := 71
  sig := { params := [⟨.move, leaf⟩], result := some leaf }
  schema := { params := [10], result := 11 }
  body := once (.write (.var 11) (datum 3))

/-- `c && f(move x)`, then a read of `x`, the place 3; the result goes to 4. With `again`, `x` is written after the call, on this path only. -/
def arrivals (c : Nat) (again : Bool) : Program Θk Empty := scene [leaf, leaf] [takes₁] (steps [once (.write (.var 3) (datum 1)), once (.value (some 1) (.data [c])) (some 40),
  .cond (.var 40) (.seq (({ fn := 71, site := 50, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }], dest := some ⟨.var 4, 52⟩ } : SiteK).plan takes₁.sig) (if again then once (.write (.var 3) (datum 6)) else .skip)) .skip, once (.readV (.var 3)) (some 80)])

/-- An outer loop; each turn registers a write of `b`, the place 3, then leaves an inner loop, whose turn has moved `b` in a unit of its own, by `continue` on the outer one. The progression reads `b`, and the loop ends after the second turn, by the count in 4. -/
def skipping (errOnly : Bool) : Program Θk Empty := scene [leaf, leaf] [] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 4) (datum 1)), .block 8 none (.loop (steps [
  .block 1 none (.scope { id := 1 } (steps [.register { site := 1, errOnly := errOnly, region := { id := 2 } } (once (.write (.var 3) (datum 7))),
    .loop (.scope { id := 5, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), leaf, [(60, 0)]⟩ } (steps [once (.transfer (.var 3) (.var 60)), .exit ⟨1, .ordinary, 0⟩ none]))])),
  once (.readV (.var 3)) (some 70), once (.readV (.var 4)) (some 71), .cond (.var 71) (once (.write (.var 4) (datum 0))) (.exit ⟨8, .ordinary, 0⟩ none)]))])

/-- `fail() -> 1`: a code that is not 0 is an error. -/
def fails₅ : FuncK where
  name := 72
  sig := { result := some leaf }
  schema := { result := 11 }
  body := once (.write (.var 11) (datum 1))

/-- `g(&mut y, &n)`: writes `y`. -/
def uses₅ : FuncK where
  name := 73
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 12] }
  body := once (.write (.var 10) (datum 8))

/-- The preparation of the second argument: the function `f` gives a code to `.var c`, and an error goes to the block 9 if it propagates. -/
def tried (c : Nat) (p : PlanK) (up : Bool) : PlanK := steps [p, once (.readV (.var c)) (some (c + 100)), if up then .cond (.var (c + 100)) (.exit ⟨9, .error, 0⟩ none) .skip else .skip]

/-- `w(&mut y) -> code`: `g(&mut *y, try fail())`; the code is 2 on the error. -/
def inner₅ : FuncK where
  name := 74
  sig := { params := [⟨.modify, leaf⟩], result := some leaf }
  schema := { params := [10], result := 11, locals := [(13, leaf)] }
  body := .block 7 none (.seq (.block 9 none (.seq (({ fn := 73, site := 60, args := [{ param := 0, opd := .var 10, held := 60, taken := 61 },
    { param := 1, eval := tried 13 (({ fn := 72, site := 65, dest := some ⟨.var 13, 65⟩ } : SiteK).plan fails₅.sig) true, opd := .var 13, held := 62, taken := 63 }] } : SiteK).sealed uses₅.sig) (.seq (once (.write (.var 11) (datum 0))) (.exit ⟨7, .ordinary, 0⟩ none))))
    (once (.write (.var 11) (datum 2))))

/-- `f(&mut x, &mut y) -> code`: `g(&mut *x, try w(&mut *y))`, or the same with the error of `w` handled in place. -/
def outer₅ (up : Bool) : FuncK where
  name := 75
  sig := { params := [⟨.modify, leaf⟩, ⟨.modify, leaf⟩], result := some leaf }
  schema := { params := [10, 12], result := 11, locals := [(14, leaf)] }
  body := .block 7 none (.seq (.block 9 none (.seq (({ fn := 73, site := 70, args := [{ param := 0, opd := .var 10, held := 70, taken := 71 },
    { param := 1, eval := tried 14 (({ fn := 74, site := 75, args := [{ param := 0, opd := .var 12, held := 76, taken := 77 }], dest := some ⟨.var 14, 75⟩ } : SiteK).plan inner₅.sig) up, opd := .var 14, held := 72, taken := 73 }] } : SiteK).sealed uses₅.sig) (.seq (once (.write (.var 11) (datum 0))) (.exit ⟨7, .ordinary, 0⟩ none))))
    (once (.write (.var 11) (datum 3))))

/-- `x`, `y` and the code are the places 3, 4 and 5. -/
def reserving (up : Bool) : Program Θk Empty := scene [leaf, leaf, leaf] [fails₅, uses₅, inner₅, outer₅ up] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 4) (datum 2)),
  ({ fn := 75, site := 80, args := [{ param := 0, opd := .var 3, held := 80, taken := 81 }, { param := 1, opd := .var 4, held := 82, taken := 83 }], dest := some ⟨.var 5, 84⟩ } : SiteK).plan (outer₅ up).sig, once (.readV (.var 5)) (some 90), once (.readV (.var 3)) (some 91)])

/-- The closure that consumes its environment, whose capture is the resource: its error has the code 2 and the resource for charge. -/
def closure₉ : FuncK where
  name := 76
  sig := { params := [⟨.move, leaf⟩], result := some pair }
  schema := { params := [10], result := 11 }
  body := steps [once (.pure (.field 1) [.var 11]) (some 30), once (.write (.var 30) (datum 2)), once (.pure (.field 2) [.var 11]) (some 31), once (.transfer (.var 10) (.var 31))]

/-- An error of the outer function: its code, then a variant with its own code and its charge. -/
abbrev wide : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0)]

/-- The function that has the resource: it captures it, invokes the closure, and injects the error in its own. -/
def injects₉ : FuncK where
  name := 77
  sig := { params := [⟨.move, leaf⟩], result := some wide }
  schema := { params := [10], result := 11, locals := [(12, leaf), (13, pair)] }
  body := steps [once (.transfer (.var 10) (.var 12)), ({ fn := 76, site := 60, args := [{ param := 0, opd := .var 12, held := 60, taken := 61 }], dest := some ⟨.var 13, 62⟩ } : SiteK).plan closure₉.sig,
    once (.pure (.field 1) [.var 13]) (some 40), once (.readV (.var 40)) (some 41), once (.pure (.field 2) [.var 13]) (some 42), once (.pure (.field 4) [.var 11]) (some 43), once (.transfer (.var 42) (.var 43)),
    once (.pure (.field 1) [.var 11]) (some 44), once (.write (.var 44) (datum 2)), once (.pure (.field 3) [.var 11]) (some 45), once (.write (.var 45) (datum 1))]

/-- The terminator of the resource: its write of 0 discharges the duty. -/
def ends₉ : FuncK where
  name := 78
  sig := { params := [⟨.move, leaf⟩], endSelf := true }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 0))

/-- The resource is the place 3; the client keeps the whole error in the place 4, and gives its charge, the place 8, to the terminator, or ignores it. -/
def client₉ (matched : Bool) : Program Θk Empty := scene [leaf, wide] [closure₉, injects₉, ends₉] (steps [once (.write (.var 3) (datum 99)),
  ({ fn := 77, site := 50, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }], dest := some ⟨.var 4, 52⟩ } : SiteK).plan injects₉.sig, once (.readV (.var 5)) (some 80), once (.readV (.var 7)) (some 81),
  if matched then ({ fn := 78, site := 55, args := [{ param := 0, opd := .var 8, held := 55, taken := 56 }] } : SiteK).plan ends₉.sig else .skip])

/-- A call that only reads `x`, the place 3; that also pins it, and ends the pin; or that leaves the pin. -/
def visits₆ (pin unpin : Bool) : FuncK where
  name := 79
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := steps [once (.readV (.var 10)) (some 30), if pin then once (.pin (.var 10)) (some 31) else .skip, if unpin then once (.unpin (.var 10) (.var 31)) else .skip]
def visited₆ (pin unpin : Bool) : Program Θk Empty := scene [leaf] [visits₆ pin unpin] (steps [once (.write (.var 3) (datum 1)), ({ fn := 79, site := 50, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }] } : SiteK).plan (visits₆ pin unpin).sig, once (.readV (.var 3)) (some 80)])

/-- **S3-HC-01, in a program** (B2.4.2; B3.6.2–4): the path of the call arrives at the read with `x` consumed, and it is refused; the other path reads. With a write on the path of the call only, both read. The static verdict on such a join is `consumed_on_a_branch`: the arrivals are joined, and one of them is enough to refuse. -/
theorem two_arrivals (m : Mach) : Walked (arrivals 1 false) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 5, .derive 3 3 .modify, .derive 4 4 .modify, .enter [6, 7] 3, .write 8 5 [0], .move 6 3 9 6, .write 10 7 [3], .move 10 7 7 4, .exit] (Refuses (arrivals 1 false) (.read 3 3) (66, 1, 2)) ∧
    Walked (arrivals 0 false) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .read 3 3, .exit] (fun σ => seenAt σ 80 = some (.data [1])) ∧
    Walked (arrivals 1 true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 5, .derive 3 3 .modify, .derive 4 4 .modify, .enter [6, 7] 3, .write 8 5 [0], .move 6 3 9 6, .write 10 7 [3], .move 10 7 7 4, .exit, .write 3 3 [6], .read 3 3, .exit] (fun σ => seenAt σ 80 = some (.data [6])) :=
  ⟨walked 48 [] (by decide +kernel), walked 19 [] (by decide +kernel), walked 52 [] (by decide +kernel)⟩

/-- **S3-HC-02** (S1 §63, §66, §70; B2.5–8; B5.6.1): `continue` on the outer loop is an ordinary exit. It ends the unit of the inner turn, where `b` has gone, and skips the action of the error: `b` stays `Moved`, and the progression, which comes before the next test, is refused on its read. -/
theorem skipped_by_exit (m : Mach) : Walked (skipping true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 4 [1], .open 1, .move 3 3 5 5, .free 5] (fun σ => Refuses (skipping true) (.read 3 3) (66, 1, 2) σ ∧ σ.st.S.I 3 = .moved) :=
  walked 38 [] (by decide +kernel)

/-- **S3-HC-02, the twin**: with an action of each exit, `b` is written once the unit of the turn has ended; two turns run, each with a unit of its own, and the loop ends. -/
theorem kept_by_exit (m : Mach) : Walked (skipping false) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 4 [1], .open 1, .move 3 3 5 5, .free 5, .write 3 3 [7], .read 3 3, .read 4 4, .write 4 4 [0], .open 1, .move 3 3 6 6, .free 6, .write 3 3 [7], .read 3 3, .read 4 4, .exit]
    (fun σ => standing σ = some (.completed, [0], 0)) :=
  walked 94 [] (by decide +kernel)

/-- What `f` and `w` do up to the error of `fail`: the reservations 14 on `x`, in `f`, and 21 on `y`, in `w`. -/
def nested₇₅ : List Event := [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 4 [2], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .release 7, .derive 3 3 .modify, .derive 4 4 .modify, .derive 5 5 .modify, .enter [8, 9, 10] 3, .write 11 6 [0], .derive 8 3 .observe,
  .derive 9 4 .observe, .release 15, .derive 9 4 .modify, .derive 13 8 .modify, .enter [16, 17] 3, .write 18 9 [0], .derive 16 4 .observe, .derive 20 11 .modify, .enter [22] 2, .write 23 12 [0], .write 24 13 [1], .move 24 13 22 11, .exit, .read 20 11]

/-- **S3-HC-05, the two edges** (B5.5.1, B5.5.3): the region of the site of `w` ends 21 on its error edge, before the delivery and the O7 of `w`; that of the site of `f` ends 14 on its own, after this return. Neither names the reservation of the other. -/
theorem two_edges (m : Mach) : Walked (reserving true) m (nested₇₅ ++ [.release 21, .write 19 10 [2], .move 19 10 17 8, .exit, .read 13 8, .release 14, .write 12 7 [3], .move 12 7 10 5, .exit, .read 5 5, .read 3 3, .exit]) (fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 90 = some (.data [3])) :=
  walked 162 [] (by decide +kernel)

/-- **S3-HC-05, the error handled in place** (B5.3.2): `w` has ended its reservation; that of `f` is still there after the return, and ends once, when the modification that the call needs replaces it. -/
theorem handled_in_place (m : Mach) : Walked (reserving false) m (nested₇₅ ++ [.release 21, .write 19 10 [2], .move 19 10 17 8, .exit, .read 13 8, .derive 13 8 .observe, .release 14, .derive 8 3 .modify, .enter [26, 25] 1, .write 27 14 [0], .write 26 3 [8], .exit, .write 12 7 [0], .move 12 7 10 5, .exit, .read 5 5, .read 3 3, .exit])
    (fun σ => seenAt σ 90 = some (.data [0]) ∧ seenAt σ 91 = some (.data [8])) :=
  walked 187 [] (by decide +kernel)

/-- What precedes the return of the client: the resource, whose content 99 owes its end, is captured, goes to the receiver of the closure, to the charge of its error, to that of the error of the outer function, and to the place 8 of the client. -/
def injected₉ : List Event := [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .release 5, .derive 3 3 .modify, .derive 4 4 .modify, .enter [6, 7] 11, .write 8 9 [0], .move 6 3 9 10, .move 9 10 11 16, .derive 11 16 .observe, .release 13, .derive 11 16 .modify, .derive 12 17 .modify,
  .enter [14, 15] 5, .write 16 20 [0], .move 14 16 17 21, .write 18 23 [2], .move 17 21 18 24, .move 18 22 15 17, .exit, .read 12 18, .move 12 19 10 15, .write 10 12 [2], .write 10 14 [1], .move 10 11 7 4, .exit, .read 4 5, .read 4 7]

/-- **S3-HC-09, an ignored charge** (S1 §63, §73; B5.1.4, B5.6.4, B6.8): each O7 on the way is legal, since the duty has left the frame that ends. At the return of the client all the conditions of the kernel hold, and the duty of the charge refuses it. -/
theorem charge_ignored (m : Mach) : Walked (client₉ false) m injected₉ (fun σ => Owes (client₉ false) .exit σ ∧ σ.st.V 8 = some 99) :=
  walked 116 [] (by decide +kernel)

/-- **S3-HC-09, the twin**: the client gives the charge to the terminator, which discharges the duty in its parameter, and returns. -/
theorem charge_ended (m : Mach) : Walked (client₉ true) m (injected₉ ++ [.derive 4 8 .observe, .release 19, .derive 4 8 .modify, .enter [20] 2, .write 21 25 [0], .move 20 8 22 26, .write 22 26 [0], .exit, .exit]) (fun σ => standing σ = some (.completed, [0], 0)) :=
  walked 144 [] (by decide +kernel)

/-- The authorities of a state, with their origins and activity, and the pins. -/
def table₆ (σ : Config (Ctl Θk Empty)) : List (Option Nat × Bool) := σ.st.S.A.map fun y => (y.origin, y.active)
def pins₆ (σ : Config (Ctl Θk Empty)) : List Bool := σ.st.S.pins.map (·.active)

/-- **S3-HC-06, at the return** (S1 §66, §74, §75; B4.3; B6.12–13): the call that reads, and the one that also pins and unpins, leave the same authorities, the same `Init` leaf and the same content; only the list of the pins has one more, which is over. A pin that stays does not prevent the return of the call either. -/
theorem pin_unseen (m : Mach) : Walked (visited₆ false false) m ([.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 1, .write 6 4 [0], .read 5 3, .exit, .read 3 3]) (fun σ => (table₆ σ = [(none, true), (none, true), (none, true), (none, true), (some 3, false), (some 3, false), (none, false)] ∧ σ.st.S.I 3 = .init ∧ σ.st.V 3 = some 1) ∧ pins₆ σ = []) ∧
    Walked (visited₆ true true) m ([.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 1, .write 6 4 [0], .read 5 3, .pin 3, .unpin 3, .exit, .read 3 3]) (fun σ => (table₆ σ = [(none, true), (none, true), (none, true), (none, true), (some 3, false), (some 3, false), (none, false)] ∧ σ.st.S.I 3 = .init ∧ σ.st.V 3 = some 1) ∧ pins₆ σ = [false]) ∧
    Walked (visited₆ true false) m ([.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 1, .write 6 4 [0], .read 5 3, .pin 3, .exit, .read 3 3]) (fun σ => (table₆ σ = [(none, true), (none, true), (none, true), (none, true), (some 3, false), (some 3, false), (none, false)] ∧ σ.st.S.I 3 = .init ∧ σ.st.V 3 = some 1) ∧ pins₆ σ = [true]) :=
  ⟨walked 42 [] (by decide +kernel), walked 44 [] (by decide +kernel), walked 43 [] (by decide +kernel)⟩

/-- **S3-HC-06, what a summary of accesses says** (S2 C30; S1 §74; B4.3): the pin has no classified access and no event of access, whereas a write has one: such a summary does not show it, on the prefix either. What shows it is its condition, `Modify` on the place, and the pin that it adds to the state: a public contract has to say it by its own relation. -/
theorem pin_unlisted : (let s := Ern.Corpus.ControlFlow.Scripted.stateAt ([(0, .bootEnter [] [own], .none), (0, .write 0 0 [5], .none)] : List Step₁) (origin [] blank) 2
    Events.touched refOrders (Happening.done 0 (.pin 0 0 : Demand (capΘ [] (fun _ _ _ => True) dueF)) .none s s) = [] ∧ Events.touched refOrders (Happening.done 0 (.write 0 0 [6] : Demand (capΘ [] (fun _ _ _ => True) dueF)) .none s s) = [(0, .modify)] ∧
    (reference (capΘ [] (fun _ _ _ => True) dueF)).events (.done 0 (.pin 0 0) .none s s) = [(0, .marker)] ∧ (effect 0 (.pin 0 0 : Demand (capΘ [] (fun _ _ _ => True) dueF)) .none s).S.pins.length = 1) ∧
    ∀ {st : Shared} {c a p : Nat}, KPre c (.pin a p : Demand (capΘ [] (fun _ _ _ => True) dueF)) st → HasRight (st.S.view c) .modify p :=
  ⟨by decide +kernel, fun h => h.right⟩

end

end Ern.Corpus.ControlFlow.Adverse

/-! ## S3-HC-07, with an arena -/

namespace Ern.Corpus.ControlFlow.Arenas

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- One arena, whose value is the place 6, with a first block, held by the place 7. With `dep`, the first result also depends on the authority of this value. -/
def parses (dep : Bool) (rest : List PlanX) : Program Θk AX := yard ([issuing 7 4] ++ (if dep then [one (.depend (.var 7) (.var 6))] else []) ++ rest)

/-- What a second call does with the value of the arena: a reservation, its end, and the modification that replaces it; then its block, in the place 8. -/
def second₇ : List PlanX := [one (.derive (.var 6) .observe) (some 60), freed 60, one (.derive (.var 6) .modify) (some 61), freed 61, issuing 8 5]

/-- The first result keeps, in the place 10, an observation of the value of the arena. -/
def keeps₇ : List PlanX := [one (.derive (.var 6) .observe) (some 62), one (.install (.var 62) (.var 10))]

/-- The end of this observation, by the place that holds it. -/
def drops₇ : List PlanX := [held 10 63, freed 63]

/-- **S3-HC-07, a dependence is not an observation** (S1 §60, §64, §69, §76–§78): with or without a dependence of the first result on the value of the arena, the second use reserves this value, replaces its reservation by a modification, and issues its block. With the dependence, the end of the value of the arena is refused in the end. Two calls that leave their blocks in their caller are in `calling_live`. -/
theorem second_block (m : Mach) : Administered (parses false second₇) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] Finished ∧ Administered (parses true second₇) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] Finished ∧
    Administered (parses true (second₇ ++ [one (.endV (.var 6))])) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] (Declines (parses true (second₇ ++ [one (.endV (.var 6))])) (.inl (.endV 6)) (69, 2, 2)) :=
  ⟨administered 37 (by decide +kernel), administered 40 (by decide +kernel), administered 40 (by decide +kernel)⟩

/-- **S3-HC-07, a kept observation** (S1 §43, §60, §62): the first result keeps an observation of the value of the arena. The reservation of the second use goes with it, and the modification that replaces it does not. Once the observation has ended, the second block is issued. -/
theorem kept_observation (m : Mach) : Administered (parses false (keeps₇ ++ second₇)) m [.created 3 9, .issued 0 [4] 7] (Declines (parses false (keeps₇ ++ second₇)) (.inl (.derive 4 6 .modify)) (60, 2, 3)) ∧
    Administered (parses false (keeps₇ ++ drops₇ ++ second₇)) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] Finished :=
  ⟨administered 35 (by decide +kernel), administered 49 (by decide +kernel)⟩

/-- **S3-HC-07, between the two uses** (S1 §78): the reset is refused while the block of the first result lives, and legal after its end. -/
theorem reset_between (m : Mach) : Administered (parses false [clearing]) m [.created 3 9, .issued 0 [4] 7] (Declines (parses false [clearing]) (.inr (.cleared 0)) (78, 2, 1)) ∧
    Administered (parses false [held 7 53, freed 53, clearing]) m [.created 3 9, .issued 0 [4] 7, .cleared 0] Finished :=
  ⟨administered 22 (by decide +kernel), administered 31 (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Arenas
