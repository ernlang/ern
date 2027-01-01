import Ern.Corpus.ControlFlowArguments
import Ern.Corpus.ControlFlowLineage
import Ern.ControlFlow.Delivery

/-!
# Control flow corpus: the result and its destination (test module)

The cases of B4.6 and B4.7, and those of S1 §63 on the resulting state, on both machines:

* `own_local`, `own_anchor`, `caller_anchor` (CF-T11, CF-T12, B-02): a result that holds or cites an authority on a dying local, and one that observes a resource of the caller;
* `onto_itself`, `anchor_destroyed`, `replaced` (CF-T43, B4-T14): `x = f(x)`, the end of an old content that anchors the result, and a replacement;
* `filled_refused`, `wider_refused`, `blank_accepted` (CF-T59): the state and the shape of the destination;
* `deferred_dead`, `deferred_live` (B4-T13): a deferred read of a source that the result has consumed, and of one that it has copied;
* `closing_refused`, `closing_done` (B4-T23): an O13 that is refused before the delivery, and its twin;
* `low_anchor`, `five_eight` (CF-T52, B4-T15): an anchor that is too young, and the difference between an O5 and an O8;
* `behind_refused`, `itself_refused`, `owned_refused`, `deep_refused` (B4-T08): the conditions of S1 §63.6, §63.8 and §63.9, each with a twin. `seven_follows`: that of §63.7 follows from the others;
* `reentry_refused`, `reentry_done` (B-01): a second exclusive access on a receiver, during and after an observation of its part;
* `by_name` (CF-T58): a global by its name alone.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The programs -/

/-- Its result holds an observation, of its own local if `own`, and of its parameter otherwise. -/
def lends (own : Bool) : FuncC where
  name := 40
  sig := { params := [⟨.observe, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11, locals := [(12, leaf1)] }
  body := seqs [op1 (.write (.var 12) (num 3)), op1 (.derive (.var (if own then 12 else 10)) .observe) (some 20), op1 (.install (.var 20) (.var 11))]

/-- Its result depends on its own local by an O5. -/
def leans : FuncC := { lends true with body := seqs [op1 (.write (.var 12) (num 3)), op1 (.write (.var 11) (num 4)), op1 (.depend (.var 11) (.var 12))] }

/-- `f(p0)` to the place 1, then `k`. -/
def lending (F : FuncC) (k : List PlanC) : Program Θc Empty := calling 2 [F] <| seqs ([op1 (.write (.var 0) (num 3)), (part1 40).plan F.sig] ++ k)

/-- Reads through the authority 7, that the place 1 holds; ends it if `ends`; then writes the place 0. -/
def lentThen (ends : Bool) : List PlanC := [op1 (.readV (.lit (.desig 7 0))) (some 40), if ends then op1 (.release (.lit (.desig 7 0))) else .skip, op1 (.write (.var 0) (num 9))]

/-- The place 1, `x`, holds `o`, an authority on the leaf 0. The result of a function on `o` goes to the place `d`; then `k`. -/
def replaces (F : FuncC) (d : Nat) (k : List PlanC) : Program Θc Empty := calling 3 [F] <| seqs ([op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .observe) (some 20), op1 (.install (.var 20) (.var 1)),
  ({ fn := F.name, args := [{ param := 0, opd := .var 20, held := 50, taken := 51 }], dest := some ⟨.var d, 52⟩ } : SiteC).plan F.sig] ++ k)
def renew : List PlanC := [op1 (.endV (.var 1)), op1 (.transfer (.var 2) (.var 1))]

/-- The destination is a pair. -/
def widerCall : Program Θc Empty := callingIn [(none, 0), (none, 0), (some 1, 0), (some 1, 0)] [(0, 0), (1, 1)] [len] <| seqs [op1 (.write (.var 0) (num 3)), (part1 2).plan len.sig]
def filledCall : Program Θc Empty := calling 2 [len] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.write (.var 1) (num 4)), (part1 2).plan len.sig]
def blankCall : Program Θc Empty := calling 2 [len] <| seqs [op1 (.write (.var 0) (num 3)), (part1 2).plan len.sig]

/-- Defers a read of its local, and prepares its result by `k`. -/
def defers (k : PlanC) : FuncC where
  name := 41
  sig := { result := some leaf1 }
  schema := { result := 11, locals := [(12, leaf1)] }
  body := .seq (op1 (.write (.var 12) (num 3))) (.scope { id := 1 } (.seq (.register { site := 0, region := { id := 100, region := false } } (op1 (.readV (.var 12)) (some 21))) k))

/-- Prepares its result in a scope with a unit, whose leaf is pinned if `held`. -/
def pins (held : Bool) : FuncC where
  name := 42
  sig := { result := some leaf1 }
  schema := { slots := 1, result := 11 }
  body := .scope { id := 1, unit := some { prov := .lit (.desig 0 0), owner := .lit (.desig 1 1), shape := leaf1, parts := [(30, 0)] }, names := [30] } <|
    seqs [op1 (.write (.var 30) (num 5)), op1 (.write (.var 11) (num 7)), if held then op1 (.pin (.var 30)) (some 31) else .skip]

/-- `f()` to the place 0. -/
def results (F : FuncC) : Program Θc Empty := calling 1 [F] <| seqs [({ fn := F.name, dest := some ⟨.var 0, 52⟩ } : SiteC).plan F.sig, op1 (.readV (.var 0)) (some 40)]

/-- An O5 on the parameter 10, with its own local as the anchor. -/
def lowAnchor : FuncC := { tieTo with schema := { params := [10, 11], locals := [(12, leaf1)] }, body := .seq (op1 (.write (.var 12) (num 3))) (op1 (.depend (.var 10) (.var 12))) }
/-- An O8 in the parameter 10. -/
def stores : FuncC := { tieTo with body := op1 (.install (.var 11) (.var 10)) }

/-- Modifies a pair, and calls itself once on the whole of it, with an observation of the first leaf that it ends before if `first`. -/
def reenters (first : Bool) : FuncC where
  name := 43
  sig := { params := [⟨.modify, pair1⟩, ⟨.copy, leaf1⟩] }
  schema := { params := [10, 11] }
  body := .seq (op1 (.readV (.var 11)) (some 20)) <| .cond (.var 20) (seqs [op1 (.pure (.field 1) [.var 10]) (some 21), op1 (.derive (.var 21) .observe) (some 22), op1 (.readV (.var 22)) (some 23),
    if first then op1 (.release (.var 22)) else .skip,
    ({ fn := 43, args := [{ param := 0, opd := .var 10, held := 60, taken := 61 }, { param := 1, opd := num 0, held := 62, taken := 63 }] } : SiteC).plan { params := [⟨.modify, pair1⟩, ⟨.copy, leaf1⟩] }]) .skip

def reentry (first : Bool) : Program Θc Empty := callingIn [(none, 0), (some 0, 0), (some 0, 0)] [(0, 0), (0, 1), (0, 2)] [reenters first] <| seqs [op1 (.write (.var 1) (num 3)),
  ({ fn := 43, args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }, { param := 1, opd := num 1, held := 62, taken := 63 }] } : SiteC).plan (reenters first).sig]

/-- The place 1 owns a unit, the leaf 3, named 30; then `k`. -/
def owning (fs : List FuncC) (k : List PlanC) : Program Θc Empty := calling 3 fs <| .seq (op1 (.write (.var 0) (num 0))) <| .seq (op1 (.write (.var 1) (num 3))) <|
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := leaf1, parts := [(30, 0)] } } (seqs ([op1 (.write (.var 30) (num 5))] ++ k))

/-- The place 2 holds an observation of the unit, or of the place 0, when the owner is moved to a callee. -/
def leftBehind (own : Bool) : Program Θc Empty := owning [eat1] [op1 (.derive (.var (if own then 30 else 0)) .observe) (some 20), op1 (.install (.var 20) (.var 2)), (eats 20 (.var 1)).plan eat1.sig]

/-- The place 0 holds an authority on the place `k`; its content moves to the place 1. -/
def intoItself (k : Nat) : Program Θc Empty := calling 3 [] <| seqs [op1 (.derive (.var k) .modify) (some 20), op1 (.install (.var 20) (.var 0)), op1 (.transfer (.var 0) (if k = 1 then .var 20 else .var 1))]

/-- The owner moves into the storage that it owns, or beside it. -/
def intoOwned (own : Bool) : Program Θc Empty := calling 3 [] <| .seq (op1 (.write (.var 0) (num 0))) <| .seq (op1 (.write (.var 1) (num 3))) <|
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := leaf1, parts := [(30, 0)] } } (op1 (.transfer (.var 1) (.var (if own then 30 else 2))))

/-- Writes the place 0 of its caller, by its name. -/
def byName : FuncC where
  name := 44
  sig := {}
  schema := {}
  body := op1 (.write (.var 0) (num 5))
def naming : Program Θc Empty := calling 1 [byName] <| seqs [op1 (.write (.var 0) (num 3)), ({ fn := 44 } : SiteC).plan {}]

/-- The place 1 owns the leaf 3, which owns the leaf 4; the owner moves into the place `k`. -/
def intoDeep (k : Nat) : Program Θc Empty := calling 3 [] <| .seq (op1 (.write (.var 0) (num 0))) <| .seq (op1 (.write (.var 1) (num 3))) <|
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := leaf1, parts := [(30, 0)] } } <|
  .scope { id := 2, unit := some { prov := .var 0, owner := .var 30, shape := leaf1, parts := [(31, 0)] } } (op1 (.transfer (.var 1) (.var k)))

/-! ## A result that depends on a resource (CF-T11, CF-T12, B-02) -/

/-- CF-T12, B-02: the place of the result, 3, holds the authority 7, which observes a local of the callee. The final O4 is refused at S1 §63.6, on the anchor that would be too young for the frame of the
destination; the condition of §63.7, on the holder, does not hold either. The O7 is not reached. -/
theorem own_local (m : Mach) : Shown (lending (lends true) []) m 31 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 3, .write 4 2 [0],
      .write 6 4 [3], .derive 6 4 .observe, .other]
    fun σ => HeldBy σ.st.S 7 3 ∧ Refuses (lending (lends true) []) (.move 5 3 3 1) (63, 6, 2) σ ∧ ((63, 7, 1), false) ∈ clauses σ.st.S 0 (.transfer 5 3 3 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T12: the same with an O5 of the result on the local, without a store. The condition of S1 §63.6 is the only one that fails. -/
theorem own_anchor (m : Mach) : Shown (lending leans []) m 31 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 3, .write 4 2 [0],
      .write 6 4 [3], .write 5 3 [4], .other]
    fun σ => Refuses (lending leans []) (.move 5 3 3 1) (63, 6, 2) σ ∧ ((clauses σ.st.S 0 (.transfer 5 3 3 1)).filter fun x => !x.2).length = 1 := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T11, B-02: the result observes the parameter instead. It is delivered; after the O7 the caller reads 3 through the authority 7, which its place 1 holds and whose origin is its own root 0. A write
of the resource is refused while 7 is active (S1 §67.1), and legal after its end. -/
theorem caller_anchor (m : Mach) :
    Shown (lending (lends false) (lentThen false)) m 40 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 3, .write 4 2 [0], .write 6 4 [3],
        .derive 2 0 .observe, .other, .move 5 3 3 1, .exit, .read 7 0]
      (fun σ => σ.st.S.A[7]? = some ⟨.observe, some 0, [0], .place 1, true⟩ ∧ seen σ 40 = some (.data [3]) ∧ Refuses (lending (lends false) (lentThen false)) (.write 0 0 [9]) (67, 1, 3) σ) ∧
    Shown (lending (lends false) (lentThen true)) m 44 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 3, .write 4 2 [0], .write 6 4 [3],
        .derive 2 0 .observe, .other, .move 5 3 3 1, .exit, .read 7 0, .release 7, .write 0 0 [9], .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-! ## A replacement (CF-T43, B4-T14) -/

/-- CF-T43, `x = f(x)`: the destination is the place 1, which still has its content. The final O4 is refused at S1 §63.3, on the state of the destination. -/
theorem onto_itself (m : Mach) : Stuck (replaces (lends false) 1 []) m 37 [.enter [] 3, .write 0 0 [3], .derive 0 0 .observe, .other, .derive 3 0 .observe, .derive 1 1 .modify,
      .enter [4, 5] 3, .write 6 3 [0], .write 8 5 [3], .derive 4 0 .observe, .other] (.move 7 4 5 1) (63, 3, 2) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T14: the result, in the place 2, holds 9, whose origin is the authority 3 that `x` holds. The O12 of the old content of `x` would end 3 under it, and is refused at S1 §69.2. -/
theorem anchor_destroyed (m : Mach) : Shown (replaces (lends false) 2 renew) m 42 [.enter [] 3, .write 0 0 [3], .derive 0 0 .observe, .other, .derive 3 0 .observe, .derive 2 2 .modify,
      .enter [4, 5] 3, .write 6 3 [0], .write 8 5 [3], .derive 4 0 .observe, .other, .move 7 4 5 2, .exit]
    fun σ => σ.st.S.A[9]? = some ⟨.observe, some 3, [0], .place 2, true⟩ ∧ HeldBy σ.st.S 3 1 ∧ Refuses (replaces (lends false) 2 renew) .other (69, 2, 2) σ := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T43, B4-T14, the twin: the result does not depend on the old content. It goes to a distinct place, the old content ends, and the O4 to `x` is legal. -/
theorem replaced (m : Mach) : Shown (replaces { len with name := 40 } 2 renew) m 42 [.enter [] 3, .write 0 0 [3], .derive 0 0 .observe, .other, .derive 3 0 .observe, .derive 2 2 .modify,
      .enter [4, 5] 2, .write 6 3 [0], .read 4 0, .write 7 4 [3], .move 7 4 5 2, .exit, .other, .move 2 2 1 1]
    fun σ => σ.st.V 1 = some 3 ∧ σ.st.S.I 2 = .moved ∧ ¬ Alive σ 3 := by
  cases m <;> exact shown (by decide +kernel)

/-! ## The destination (CF-T59) -/

/-- CF-T59: a destination with a content (S1 §63.3). -/
theorem filled_refused (m : Mach) : Stuck filledCall m 31 [.enter [] 2, .write 0 0 [3], .write 1 1 [4], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 2, .write 4 2 [0],
      .read 2 0, .write 5 3 [3]] (.move 5 3 3 1) (63, 3, 2) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T59: a destination of another ordered shape (S1 §63.2). -/
theorem wider_refused (m : Mach) : Stuck widerCall m 28 [.enter [] 4, .write 0 0 [3], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 2, .write 4 4 [0], .read 2 0,
      .write 5 5 [3]] (.move 5 5 3 1) (63, 2, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T59, the twin: a destination of the shape of the result, without content. -/
theorem blank_accepted (m : Mach) : Shown blankCall m 32 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 1 1 .modify, .enter [2, 3] 2, .write 4 2 [0], .read 2 0,
      .write 5 3 [3], .move 5 3 3 1, .exit, .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## The deferred actions and the closing, before the delivery (B4-T13, B4-T23) -/

/-- B4-T13: the result has consumed the local 3; the deferred action runs after this preparation and before the delivery (B4.6.1, steps 1 and 2), and its read is refused at S1 §66.1. The destination
has received nothing. -/
theorem deferred_dead (m : Mach) : Shown (results (defers (op1 (.transfer (.var 12) (.var 11))))) m 27 [.enter [] 1, .derive 0 0 .modify, .enter [1] 3, .write 2 1 [0], .write 4 3 [3],
      .move 4 3 3 2] fun σ => Refuses (results (defers (op1 (.transfer (.var 12) (.var 11))))) (.read 4 3) (66, 1, 2) σ ∧ σ.st.S.I 0 = .uninit := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T13, the twin: the result is a copy, so the source is still alive for the deferred read; then come the delivery and the O7. -/
theorem deferred_live (m : Mach) : Shown (results (defers (.seq (op1 (.readV (.var 12)) (some 20)) (op1 (.write (.var 11) (.var 20)))))) m 40 [.enter [] 1, .derive 0 0 .modify,
      .enter [1] 3, .write 2 1 [0], .write 4 3 [3], .read 4 3, .write 3 2 [3], .read 4 3, .move 3 2 1 0, .exit, .read 0 0] fun σ => seen σ 40 = some (.data [3]) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T23: the result is prepared, and the O13 of the unit of the scope is refused at S1 §70.4, since its leaf is pinned. There is no delivery: the invocation is open, and the destination has no
content. -/
theorem closing_refused (m : Mach) : Shown (results (pins true)) m 24 [.enter [] 1, .derive 0 0 .modify, .enter [1] 3, .write 2 1 [0], .other, .write 5 4 [5], .write 4 3 [7], .other]
    fun σ => Refuses (results (pins true)) .other (70, 4, 1) σ ∧ place0 σ = some (.entry, [2, 1, 0], 1) ∧ σ.st.S.I 0 = .uninit ∧ σ.st.V 3 = some 7 := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T23, the twin: the closing is legal, and the delivery follows it. -/
theorem closing_done (m : Mach) : Shown (results (pins false)) m 32 [.enter [] 1, .derive 0 0 .modify, .enter [1] 3, .write 2 1 [0], .other, .write 5 4 [5], .write 4 3 [7], .other,
      .move 4 3 1 0, .exit, .read 0 0, .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## An anchor for a receiver (CF-T52, B4-T15) -/

/-- CF-T52: the callee attaches its receiver to its own local. The O5 is refused at S1 §64.3 alone: the frame of the anchor is younger than that of the receiver. The admissible anchors are in
`anchor_kept`, and the bound that omits one in `attach_unverified`. -/
theorem low_anchor (m : Mach) : Stuck (tiesTo lowAnchor []) m 39 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe, .release 3,
      .derive 0 0 .modify, .enter [5, 4] 2, .write 6 2 [0], .write 7 3 [3]] .other (64, 3, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T52, B4-T15, B4.7.2: an O5 and an O8 give the receiver, the place 0, the same dependency on 4. After the O5 the frame still holds 4, which dies with it, and the receiver has no content; after the
O8 the receiver holds 4 and has a content, and 4 survives the O7. -/
theorem five_eight (m : Mach) :
    Shown (tiesTo tieTo []) m 37 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe, .release 3, .derive 0 0 .modify, .enter [5, 4] 1,
        .write 6 2 [0], .other] (fun σ => σ.st.S.D 0 = [4] ∧ σ.st.S.A[4]? = some ⟨.observe, some 2, [1], .frame 2, true⟩ ∧ σ.st.S.I 0 = .uninit) ∧
    Shown (tiesTo stores []) m 37 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe, .release 3, .derive 0 0 .modify, .enter [5, 4] 1,
        .write 6 2 [0], .other] (fun σ => σ.st.S.D 0 = [4] ∧ σ.st.S.A[4]? = some ⟨.observe, some 2, [1], .place 0, true⟩ ∧ σ.st.S.I 0 = .init) ∧
    Shown (tiesTo stores []) m 39 [.enter [] 2, .write 1 1 [3], .derive 1 1 .observe, .derive 0 0 .observe, .derive 2 1 .observe, .release 3, .derive 0 0 .modify, .enter [5, 4] 1,
        .write 6 2 [0], .other, .exit] fun σ => Alive σ 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> cases m <;> exact shown (by decide +kernel)

/-! ## The resulting state of an O4 (B4-T08; S1 §63.6–§63.9) -/

/-- B4-T08, S1 §63.6, at an installation: the place 2 of the caller holds an observation of the storage that the operand owns. In the resulting state this storage belongs to a frame younger than that of
the place 2, and the O4 is refused. -/
theorem behind_refused (m : Mach) : Shown (leftBehind true) m 37 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .other, .write 3 3 [5], .derive 3 3 .observe, .other, .derive 1 1 .observe,
      .release 5, .derive 1 1 .modify, .enter [6] 2, .write 7 4 [0]]
    fun σ => Refuses (leftBehind true) (.move 6 1 8 5) (63, 6, 2) σ ∧ ((clauses σ.st.S 0 (.transfer 6 1 8 5)).filter fun x => !x.2).length = 1 := by
  cases m <;> exact shown (by decide +kernel)

/-- S1 §63.6, the twin: the place 2 observes another leaf of the caller, and the operand is installed with its storage. -/
theorem behind_moves (m : Mach) : Shown (leftBehind false) m 42 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .other, .write 3 3 [5], .derive 0 0 .observe, .other, .derive 1 1 .observe,
      .release 5, .derive 1 1 .modify, .enter [6] 2, .write 7 4 [0], .move 6 1 8 5, .read 8 5]
    fun σ => σ.st.S.I 5 = .init ∧ (σ.st.S.P[3]?).map (·.owner) = some (.place 5) ∧ σ.st.V 3 = some 5 := by
  cases m <;> exact shown (by decide +kernel)

/-- **The condition of S1 §63.7 follows from that of §63.6** in a state of the kernel, for a source and a destination that satisfy §63.1–§63.3: an authority that a usable place holds is a dependency of
this place, or is a root and its own anchor. So no request has §63.7 as its first condition that fails; `own_local` is one where both fail. -/
theorem seven_follows {S : SC} {c src dst : Nat} (hk : KInvCA S) (hr : HasRight (S.view c) .modify src) (hsrc : (S.view c).Usable src) (hdst : (S.view c).Usable dst) (hsh : SameShape S.P src dst) (hdis : ¬ overlap S.P src dst)
    (h₆ : AnchorOrderC (transferEffC S c src dst)) : ∀ x, AnchorMoves (S.view c) src x → ∀ q, (transferEff (S.view c) src dst).Usable q →
      OptP ((transferEff (S.view c) src dst).A[x]?) (fun y => y.active = true → y.holder = .place q →
        EffAnchorOKC (transferEffC S c src dst) x ((transferEff (S.view c) src dst).pframe q)) True := by
  intro x _ q hq
  have hcl := SC.live_of_hasRight hr
  obtain ⟨hw, -, -, -, hh⟩ := PreservationAux.view_facts hk hcl
  have hh' := PreservationAux.transfer_heldAnchored' hw hh hsrc hdst hsh hdis
  have hmem : ∀ f, f ∈ (transferEff (S.view c) src dst).F ↔ f ∈ S.frames := fun _ => SC.mem_view_F hcl
  have hu : ∀ q, (transferEffC S c src dst).flat.Usable q ↔ (transferEff (S.view c) src dst).Usable q := fun q => PreservationAux.set_usable hmem
  have key := held_of_order h₆ fun x y q hy ya ho hh hq => hh' x y q hy ya ho hh ((hu q).1 hq)
  cases hy : (transferEff (S.view c) src dst).A[x]? with
  | none => trivial
  | some y =>
    refine fun ya hyq => ?_
    have := key q ((hu q).2 hq) x y hy ya hyq
    rwa [S3.pframe_congr (s' := (transferEffC S c src dst).flat) (s := transferEff (S.view c) src dst) rfl q] at this

/-- B4-T08, S1 §63.8: the place 0 holds an authority on the place 1, and its content moves there. The place 1 would hold an authority that covers itself. -/
theorem itself_refused (m : Mach) : Stuck (intoItself 1) m 7 [.enter [] 3, .derive 1 1 .modify, .other] (.move 0 0 3 1) (63, 8, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- S1 §63.8, the twin: the place 0 holds an authority on the place 2. -/
theorem itself_moves (m : Mach) : Shown (intoItself 2) m 8 [.enter [] 3, .derive 2 2 .modify, .other, .move 0 0 1 1] fun σ => HeldBy σ.st.S 3 1 ∧ σ.st.S.I 0 = .moved := by
  cases m <;> exact shown (by decide +kernel)

/-- S1 §63.8 again: an owner moves into the leaf that it owns, whose root authority it holds. -/
theorem owned_refused (m : Mach) : Stuck (intoOwned true) m 9 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .other] (.move 1 1 3 3) (63, 8, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T08, S1 §63.9: with two levels, the owner moves into the leaf 4, that a leaf of its unit owns. No authority covers its new holder, and the destination would only be owned by itself: it would not be
usable. This condition is the only one that fails. -/
theorem deep_refused (m : Mach) : Shown (intoDeep 31) m 11 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .other, .other]
    fun σ => Refuses (intoDeep 31) (.move 1 1 4 4) (63, 9, 1) σ ∧ ((clauses σ.st.S 0 (.transfer 1 1 4 4)).filter fun x => !x.2).length = 1 := by
  cases m <;> exact shown (by decide +kernel)

/-- S1 §63.8, §63.9, the twin: the same owner moves beside its storage, which follows it. -/
theorem deep_moves (m : Mach) : Shown (intoDeep 2) m 20 [.enter [] 3, .write 0 0 [0], .write 1 1 [3], .other, .other, .move 1 1 2 2, .other, .other, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A second access on a receiver (B-01) -/

/-- B-01, partial: the activation observes the leaf 1 of its receiver by 5, and calls itself on the whole of it. The reservation 6 is legal; after its end, 5 still blocks the exclusive access on the
receiver (S1 §60.2). -/
theorem reentry_refused (m : Mach) : Stuck (reentry false) m 59 [.enter [] 3, .write 0 1 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 2, .write 3 3 [0],
      .write 4 4 [1], .read 4 4, .other, .derive 2 1 .observe, .read 5 1, .derive 2 0 .observe, .release 6] (.derive 2 0 .modify) (60, 2, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- B-01, the twin: the observation ends first, and the nested activation enters and returns. -/
theorem reentry_done (m : Mach) : Shown (reentry true) m 84 [.enter [] 3, .write 0 1 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 2, .write 3 3 [0], .write 4 4 [1],
      .read 4 4, .other, .derive 2 1 .observe, .read 5 1, .release 5, .derive 2 0 .observe, .release 6, .derive 2 0 .modify, .enter [7] 2, .write 8 5 [0], .write 9 6 [0], .read 9 6,
      .exit, .exit, .exit] fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A global by its name (CF-T58) -/

/-- CF-T58 (B4.8): the callee names a leaf that no declared access gives it. The name has no binding in its frame, so no request is formed and there is no transition; and at the kernel the authority of
the caller is not exercisable by the frame of the callee (S1 §67.1). The right that two calls transmit is `global_accepted`. -/
theorem by_name (m : Mach) : Shown naming m 13 [.enter [] 1, .write 0 0 [3], .enter [] 1, .write 1 1 [0]]
    fun σ => place0 σ = some (.entry, [2, 1, 0], 1) ∧ ((σ.Q 0).bind tauStep).isNone = true ∧ asked naming σ = none ∧ seen σ 0 = none ∧ firstOf (clauses σ.st.S 0 (.write 0 0 [5])) = some (67, 1, 2) := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
