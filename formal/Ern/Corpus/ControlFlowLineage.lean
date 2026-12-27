import Ern.Corpus.ControlFlowInstalled

/-!
# Control flow corpus: the life of a yielded authority (test module)

The cases of B4.5 and B4.7.2 on the authorities that a call yields, on both machines:

* `early_return`, `early_abandons`, `early_ends` (CF-T08): an O3 of a parameter in the callee, and with or without an abandoned dependency;
* `anchor_kept`, `anchor_none`, `root_anchor` (CF-T08): the same after the return, for the source of the caller;
* `lent_blocks`, `lent_first` (CF-T09): an O3 with an active derivative, and after its end;
* `lineage_exits` (CF-T09, CF-T57): the origin of a stored authority at each of two exits, up to a first surviving origin that a place holds;
* `identity_ends`, `reborrow_lasts` (CF-T10, B4-T10, CF-T55): an identity that is yielded directly, and a fresh derivative of it;
* `passed_on`, `passed_fresh` (CF-T56): an authority received by a frame and yielded again, and the ordinary site;
* `couple_refused`, `derived_alone` (B4-T01): an authority yielded with its `Modify` derivative, and the derivative alone;
* `middle_refused`, `middle_twin`: an O5 between two calling frames.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The programs -/

/-- Ends the authority that it is given to modify, before its return. -/
def giveUp : FuncC where
  name := 30
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := .seq (op1 (.write (.var 10) (num 5))) (op1 (.release (.var 10)))

/-- `f(mut p0)`, then a write of the place 0. -/
def giveBack (F : FuncC) : Program Θc Empty := calling 1 [F] <| seqs [op1 (.write (.var 0) (num 3)), ({ fn := F.name, args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }] } : SiteC).plan F.sig,
  op1 (.write (.var 0) (num 7))]

/-- Attaches to the place that it modifies a dependency on what it observes, by an O5. -/
def tieTo : FuncC where
  name := 31
  sig := { params := [⟨.modify, leaf1⟩, ⟨.observe, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.depend (.var 10) (.var 11))

/-- The caller derives an authority on the place 1, named 40, passes the place 0 and this authority, then continues by `k`. -/
def tiesTo (F : FuncC) (k : List PlanC) : Program Θc Empty := calling 2 [F] <| seqs ([op1 (.write (.var 1) (num 3)), op1 (.derive (.var 1) .observe) (some 40),
  ({ fn := F.name, args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }, { param := 1, opd := .var 40, held := 62, taken := 63 }] } : SiteC).plan F.sig] ++ k)

/-- The same signature, without the O5. -/
def untied : FuncC := { tieTo with body := .skip }

/-- Ends its parameter while a derivative of it is active, or after the end of the derivative. -/
def lender (l : List PlanC) : FuncC where
  name := 32
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := seqs ([op1 (.derive (.var 10) .observe) (some 20)] ++ l)

/-- Stores in the place that it modifies a derivative of what it observes. -/
def keepNew : FuncC where
  name := 33
  sig := { params := [⟨.observe, leaf1⟩, ⟨.modify, leaf1⟩] }
  schema := { params := [10, 11] }
  body := .seq (op1 (.derive (.var 10) .observe) (some 20)) (op1 (.install (.var 20) (.var 11)))

/-- Passes both to `keepNew`. -/
def through : FuncC where
  name := 34
  sig := { params := [⟨.observe, leaf1⟩, ⟨.modify, leaf1⟩] }
  schema := { params := [10, 11] }
  body := ({ fn := 33, args := [{ param := 0, opd := .var 10, held := 50, taken := 51 }, { param := 1, opd := .var 11, held := 52, taken := 53 }] } : SiteC).plan keepNew.sig

/-- The place 1 holds `o`, the authority 3 on the leaf 0. The call passes a reborrow of `o` and the place 2. -/
def lineage : Program Θc Empty := calling 3 [keepNew, through] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), op1 (.install (.var 20) (.var 1)),
  ({ fn := 34, args := [{ param := 0, opd := .var 20, held := 60, taken := 61 }, { param := 1, opd := .var 2, held := 62, taken := 63 }] } : SiteC).plan through.sig]

/-- Writes through its parameter. -/
def poke : FuncC where
  name := 35
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := op1 (.write (.var 10) (num 5))

/-- Passes on: directly, or by a site; then writes through its parameter. -/
def onward (c : PlanC) : FuncC where
  name := 36
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := .seq c (op1 (.write (.var 10) (num 6)))

def given (c : PlanC) (n : Nat) : Program Θc Empty := calling 1 [poke, onward c] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), .call { fn := n, args := [(0, .var 20)] },
  op1 (.write (.var 20) (num 7))]
def pokeSite (x : Opd) : SiteC := { fn := 35, args := [{ param := 0, opd := x, held := 50, taken := 51 }] }
def reborrowed : Program Θc Empty := calling 1 [poke] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), (pokeSite (.var 20)).plan poke.sig, op1 (.write (.var 20) (num 7))]

/-- Two parameters to modify. -/
def pokeBoth : FuncC where
  name := 37
  sig := { params := [⟨.modify, leaf1⟩, ⟨.modify, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.write (.var 11) (num 5))

/-- An authority 20, and 21 derived from it, both in `Modify`, yielded by `c`. -/
def coupled (c : Call) : Program Θc Empty := calling 1 [poke, pokeBoth] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), op1 (.derive (.var 20) .modify) (some 21), .call c]

/-- The source is the place 1 itself, through its root authority. -/
def tiesRoot : Program Θc Empty := calling 2 [tieTo] <| seqs [op1 (.write (.var 1) (num 3)),
  ({ fn := 31, args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }, { param := 1, opd := .var 1, held := 62, taken := 63 }] } : SiteC).plan tieTo.sig, op1 (.write (.var 1) (num 8))]

/-! ## An O3 before the return (CF-T08) -/

/-- CF-T08, B4.5.4: the callee ends its parameter, 2. The effective mode of the origin 0 on the leaf is `Modify` again, but its holder is the frame of the suspended caller, which exercises it in no
mode. After the O7 the caller exercises it, and writes. -/
theorem early_return (m : Mach) :
    Shown (giveBack giveUp) m 31 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 1, .write 3 1 [0], .write 2 0 [5], .release 2]
      (fun σ => effective σ.st.S.flat 0 0 = some .modify ∧ ¬ (σ.st.S.view 0).ExercisableAt 0 .observe) ∧
    Shown (giveBack giveUp) m 35 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 1, .write 3 1 [0], .write 2 0 [5], .release 2, .exit,
        .write 0 0 [7]] fun σ => (σ.st.S.view 0).ExercisableAt 0 .modify ∧ σ.st.V 0 = some 7 := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- CF-T08: the callee has attached to the place 0 a dependency on its parameter 4, derived from 2; after the O7 the place depends on 2. The O3 of 2 is refused at S1 §62.4 alone: the place 0 is still
usable and would lose its anchor. -/
theorem anchor_kept (m : Mach) : Shown (tiesTo tieTo [op1 (.release (.var 40))]) m 41 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe,
      .release 3, .derive 0 0 .modify, .enter [5, 4] 1, .write 6 2 [0], .other, .exit]
    fun σ => σ.st.S.D 0 = [2] ∧ Refuses (tiesTo tieTo [op1 (.release (.var 40))]) (.release 2) (62, 4, 1) σ := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T08, the twin: without the O5 the same O3 is legal, and the program completes. -/
theorem anchor_none (m : Mach) : Shown (tiesTo untied [op1 (.release (.var 40))]) m 43 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe,
      .release 3, .derive 0 0 .modify, .enter [5, 4] 1, .write 6 2 [0], .exit, .release 2, .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4.7.2: with the place 1 itself as the source, the dependency is on its root authority, 1. It protects a life, not a content: the write of the source is legal. -/
theorem root_anchor (m : Mach) : Shown tiesRoot m 39 [.enter [] 2, .write 1 1 [3], .derive 0 0 .observe, .derive 1 1 .observe, .release 2, .derive 0 0 .modify, .enter [4, 3] 1,
      .write 5 2 [0], .other, .exit, .write 1 1 [8]] fun σ => σ.st.S.D 0 = [1] ∧ σ.st.V 1 = some 8 := by
  cases m <;> exact shown (by decide +kernel)

/-- Attaches the dependency if `ties`, then ends the parameter that it observes. -/
def endsEarly (ties : Bool) : FuncC := { tieTo with body := .seq (if ties then op1 (.depend (.var 10) (.var 11)) else .skip) (op1 (.release (.var 11))) }

/-- CF-T08, in the callee: the early O3 of the parameter 4 is refused at S1 §62.4, on which the place 0, still usable, now depends. -/
theorem early_abandons (m : Mach) : Shown (tiesTo (endsEarly true) []) m 39 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe, .release 3,
      .derive 0 0 .modify, .enter [5, 4] 1, .write 6 2 [0], .other]
    fun σ => place0 σ = some (.entry, [2, 1, 0], 1) ∧ σ.st.S.D 0 = [4] ∧ Refuses (tiesTo (endsEarly true) []) (.release 4) (62, 4, 1) σ := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T08, the twin: without a dependency the same early O3 is legal, and the call returns. -/
theorem early_ends (m : Mach) : Shown (tiesTo (endsEarly false) []) m 43 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe, .release 3,
      .derive 0 0 .modify, .enter [5, 4] 1, .write 6 2 [0], .release 4, .exit, .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## The chain of an authority (CF-T09, CF-T57) -/

/-- CF-T09: the O3 of the parameter 2 is refused at S1 §62.3 while 4, derived from it, is active. -/
theorem lent_blocks (m : Mach) : Stuck (giveBack (lender [op1 (.release (.var 10))])) m 30 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify,
      .enter [2] 1, .write 3 1 [0], .derive 2 0 .observe] (.release 2) (62, 3, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T09, the twin: the derivative ends first. -/
theorem lent_first (m : Mach) : Shown (giveBack (lender [op1 (.release (.var 20)), op1 (.release (.var 10))])) m 40 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1,
      .derive 0 0 .modify, .enter [2] 1, .write 3 1 [0], .derive 2 0 .observe, .release 4, .release 2, .exit, .write 0 0 [7], .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-- The operations of `lineage` up to the store. -/
def lineageOps : List Mark := [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 3 0 .observe, .derive 2 2 .observe, .release 5, .derive 2 2 .modify, .enter [4, 6] 1, .write 7 3 [0],
  .derive 4 0 .observe, .derive 6 2 .observe, .release 9, .derive 6 2 .modify, .enter [8, 10] 1, .write 11 4 [0], .derive 8 0 .observe, .other]

/-- **CF-T09, CF-T57** (S1 §73.4, §79): the inner callee stores 12, an `Observe` authority derived from its parameter, in the place 2. Its origin follows the exits: 8, the parameter of the inner callee; then
4, that of the outer one, after the first O7; then 3 after the second one, the first active origin that survives, though a place holds it, and not 0, which a frame holds above it. Its mode, its
footprint and its holder never change. -/
theorem lineage_exits (m : Mach) :
    Shown lineage m 72 lineageOps (fun σ => σ.st.S.A[12]? = some ⟨.observe, some 8, [0], .place 2, true⟩ ∧ σ.st.S.D 2 = [12]) ∧
    Shown lineage m 74 (lineageOps ++ [.exit]) (fun σ => σ.st.S.A[12]? = some ⟨.observe, some 4, [0], .place 2, true⟩) ∧
    Shown lineage m 76 (lineageOps ++ [.exit, .exit]) fun σ => σ.st.S.A[12]? = some ⟨.observe, some 3, [0], .place 2, true⟩ ∧
      σ.st.S.A[3]? = some ⟨.modify, some 0, [0], .place 1, true⟩ ∧ ¬ Alive σ 4 ∧ ¬ Alive σ 8 := by
  refine ⟨?_, ?_, ?_⟩ <;> cases m <;> exact shown (by decide +kernel)

/-! ## The identity of a yielded authority (CF-T10, B4-T10, CF-T55, CF-T56) -/

/-- CF-T10, B4-T10, CF-T55, at the kernel: the authority 1 is yielded itself. During the call the frame of the callee is its only holder, and the caller exercises it in no mode. The O7 ends it: its next
use is refused at S1 §67.1, on the exercise. -/
theorem identity_ends (m : Mach) :
    Shown (given .skip 35) m 9 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1]
      (fun σ => σ.st.S.A[1]? = some ⟨.modify, some 0, [0], .frame 2, true⟩ ∧ σ.st.S.stk 0 = [2, 1, 0]) ∧
    Shown (given .skip 35) m 21 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1, .write 2 1 [0], .write 1 0 [5], .exit]
      fun σ => ¬ Alive σ 1 ∧ Refuses (given .skip 35) (.write 1 0 [7]) (67, 1, 2) σ := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- CF-T10, B4-T10, CF-T55, the twin: the ordinary site yields 3, a fresh derivative of 1. After the return 3 is ended, and 1 is used again. `depth_unbounded` and `entries_apart` extend the
freshness to every depth. -/
theorem reborrow_lasts (m : Mach) : Shown reborrowed m 35 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .derive 1 0 .observe, .release 2, .derive 1 0 .modify, .enter [3] 1,
      .write 4 1 [0], .write 3 0 [5], .exit, .write 1 0 [7]] fun σ => ¬ Alive σ 3 ∧ Alive σ 1 ∧ σ.st.V 0 = some 7 := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T56, at the kernel (S1 §45, §72.1–4): the frame 2 yields again the authority 1, which its caller has derived. The O6 is legal: the condition is on the current holder, not on the frame of the
derivation. After the inner O7 the frame 2 has lost it. -/
theorem passed_on (m : Mach) :
    Shown (given (.call { fn := 35, args := [(0, .var 10)] }) 36) m 19 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1, .write 2 1 [0], .enter [1] 1]
      (fun σ => σ.st.S.A[1]? = some ⟨.modify, some 0, [0], .frame 3, true⟩) ∧
    Stuck (given (.call { fn := 35, args := [(0, .var 10)] }) 36) m 31 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1, .write 2 1 [0], .enter [1] 1, .write 3 2 [0],
      .write 1 0 [5], .exit] (.write 1 0 [6]) (67, 1, 2) := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- CF-T56, the ordinary call: the frame 2 yields a fresh reborrow, 4, of what it has received, and writes through 1 after the inner return. -/
theorem passed_fresh (m : Mach) : Shown (given ((pokeSite (.var 10)).plan poke.sig) 36) m 45 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1, .write 2 1 [0], .derive 1 0 .observe,
      .release 3, .derive 1 0 .modify, .enter [4] 1, .write 5 2 [0], .write 4 0 [5], .exit, .write 1 0 [6]] fun σ => ¬ Alive σ 4 ∧ Alive σ 1 ∧ σ.st.V 0 = some 6 := by
  cases m <;> exact shown (by decide +kernel)

/-! ## An authority with its `Modify` derivative (B4-T01) -/

/-- B4-T01: the callee would have 1, and 2 derived from it in `Modify`. In the candidate state 1, the origin of the parameter 2, is exercisable by the callee: the O6 is refused at S1 §72.3, after
the conditions on the holders and on the frame. -/
theorem couple_refused (m : Mach) : Stuck (coupled { fn := 37, args := [(0, .var 20), (1, .var 21)] }) m 10 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .derive 1 0 .modify]
    (.enter [1, 2] 1) (72, 3, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T01, the twin: the derivative alone enters, and the callee writes through it. -/
theorem derived_alone (m : Mach) : Shown (coupled { fn := 35, args := [(0, .var 21)] }) m 24 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .derive 1 0 .modify, .enter [2] 1,
      .write 3 1 [0], .write 2 0 [5], .exit, .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## Three frames (S1 §64.3) -/

/-- It has a local, and passes to `tieTo` its parameter and this local: the first one is modified, unless `swap`. -/
def between (swap : Bool) : FuncC where
  name := 38
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10], locals := [(12, leaf1)] }
  body := .seq (op1 (.write (.var 12) (num 4))) (({ fn := 31, args := [{ param := 0, opd := .var (if swap then 12 else 10), held := 50, taken := 51 },
    { param := 1, opd := .var (if swap then 10 else 12), held := 52, taken := 53 }] } : SiteC).plan tieTo.sig)

def middle (swap : Bool) : Program Θc Empty := calling 1 [between swap, tieTo] <| seqs [op1 (.write (.var 0) (num 3)),
  ({ fn := 38, args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }] } : SiteC).plan (between swap).sig]

/-- S1 §64.3 with three frames: the frame 3 has the modification of the place 0, of the frame 1, and observes the local 2 of the frame 2. An O5 of the place 0 on this local is refused: its root
authority is in an intermediate frame, younger than that of the place, although older than the current one. It is the only condition that fails. -/
theorem middle_refused (m : Mach) : Shown (middle false) m 58 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 2, .write 3 1 [0],
      .write 4 2 [4], .derive 2 0 .observe, .derive 4 2 .observe, .release 5, .derive 2 0 .modify, .enter [7, 6] 1, .write 8 3 [0]]
    fun σ => place0 σ = some (.entry, [3, 2, 1, 0], 2) ∧ Refuses (middle false) .other (64, 3, 1) σ ∧ (σ.st.S.P[0]?).map (·.owner) = some (.frame 1) ∧
      (σ.st.S.P[2]?).map (·.owner) = some (.frame 2) := by
  cases m <;> exact shown (by decide +kernel)

/-- The twin: the place of the intermediate frame depends on a resource of the oldest one. The three O7 are legal. -/
theorem middle_twin (m : Mach) : Shown (middle true) m 65 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 2, .write 3 1 [0],
      .write 4 2 [4], .derive 4 2 .observe, .derive 2 0 .observe, .release 5, .derive 4 2 .modify, .enter [7, 6] 1, .write 8 3 [0], .other, .exit, .exit, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
