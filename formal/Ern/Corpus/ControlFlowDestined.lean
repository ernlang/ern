import Ern.Corpus.ControlFlowInstalled
import Ern.ControlFlow.Delivery

/-!
# Control flow corpus: the result and its authority (test module)

The witnesses of B4.6 on the machine. In `movedOut`, the destination of a result is the leaf 1, the only part of the place 0, whose content has been moved away; the
callee has the authority 2 for it. At a point of its body, before the delivery:

* `parent_end`: the end of the use of the place 0 through the authority 2 is legal for the kernel, and changes the state of the destination leaf. Without a declared
  witness the request is not formed; with its witness it is refused by the discipline; the same end on a local is accepted by both;
* `early_end` (B4-T12, CF-T10), `early_use` (B4-T27), `early_anchor` (B4.6.2, B8.2.2): an O3 of the result authority, a write through it, an O5 that it exercises and an O5
  that cites it: legal for the kernel, refused by the discipline, each with a disciplined twin;
* `late_read` (B4-T29): after the delivery the kernel still accepts a read through it, and the next request is the O7;
* `designated_chain` (B4-T28): a route that is blocked is refused though the kernel has another one, and a route with two links agrees up to the access.

And on whole executions:

* `delivered_pair` (B4-T18, positive side): a result with two leaves and its contents, read by the caller;
* `owner_kept`, `owner_restored` (B8.2.2): the callee moves the owner of the destination into its frame; the delivery is legal and the O7 is refused; the owner moved back before
  the delivery, the O7 is legal and the caller reads the result through its own right.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- What the current activation could ask here, seen by the kernel: the first clause that refuses it, if any. -/
def kernel (σ : Config (Ctl Θc Empty)) (k : Ask Θc Empty) : Option At := match (σ.Q 0).bind fun q => k.request q.env with
  | some (.core d) => firstOf (clauses σ.st.S 0 d)
  | _ => some (0, 0, 0)

/-- The same, seen by the discipline of the result authority `r`, with the declared routes `Rs`. -/
def discipline (r : Nat) (σ : Config (Ctl Θc Empty)) (k : Ask Θc Empty) (Rs : Routes) : Prop := OptP (σ.Q 0) (fun q => Disciplined r (σ.st.S.view 0) q.env k Rs) False

instance (r : Nat) (σ : Config (Ctl Θc Empty)) (k : Ask Θc Empty) (Rs : Routes) : Decidable (discipline r σ k Rs) := by unfold discipline; infer_instance

/-- The declaration is well formed: one bound route for each witness that the head requires. -/
def formedUse (σ : Config (Ctl Θc Empty)) (k : Ask Θc Empty) (Rs : Routes) : Bool := ((σ.Q 0).bind fun q => k.uses q.env Rs).isSome

abbrev at_ (a p : Nat) : Opd := .lit (.desig a p)

/-- Returns 7. -/
def seven : FuncC where
  name := 40
  sig := { result := some leaf1 }
  schema := { result := 11, locals := [(12, leaf1)], ret := 5 }
  body := .seq (op1 (.write (.var 12) (num 1))) (op1 (.write (.var 11) (num 7)))

def sevenSite (d : Opd) : SiteC := { fn := 40, dest := some ⟨d, 60⟩ }

/-- The place 0 has one part, the leaf 1, which is the destination; its content has been moved to the leaf 2. -/
def movedOut : Program Θc Empty := callingIn [(none, 0), (some 0, 0), (none, 0)] [(0, 0), (0, 1), (1, 2)] [seven] <|
  seqs [op1 (.write (.var 1) (num 3)), op1 (.transfer (.var 1) (.var 2)), (sevenSite (.var 1)).plan seven.sig, op1 (.readV (.var 1)) (some 20)]

/-- Returns a pair of values. -/
def twoOf : FuncC where
  name := 41
  sig := { result := some pair1 }
  schema := { result := 11, ret := 5 }
  body := op1 (.write (.var 11) (.lit (.data [8, 9])))

def twoFrom : Program Θc Empty := callingIn [(none, 0), (some 0, 0), (some 0, 0)] [(0, 0), (0, 1), (0, 2)] [twoOf] <|
  seqs [({ fn := 41, dest := some ⟨.var 0, 60⟩ } : SiteC).plan twoOf.sig, op1 (.readV (.var 1)) (some 20), op1 (.readV (.var 2)) (some 21)]

/-- Takes the owner of the destination in a local, and gives it back or not. -/
def takeOwner (back : Bool) : FuncC where
  name := 42
  sig := { params := [⟨.modify, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11, locals := [(12, leaf1)], ret := 5 }
  body := seqs ([op1 (.write (.var 11) (num 7)), op1 (.transfer (.var 10) (.var 12))] ++ if back then [op1 (.transfer (.var 12) (.var 10))] else [])

/-- The leaf 1 owns a unit, whose leaf is the destination, given through the authority `u`, which the caller keeps. -/
def interposed (back : Bool) : Program Θc Empty := calling 2 [takeOwner back] <| seqs [op1 (.write (.var 0) (num 0)), op1 (.write (.var 1) (num 3)),
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := leaf1, parts := [(30, 0)] } } <| seqs
    [op1 (.derive (.var 30) .modify) (some 31),
     ({ fn := 42, args := [{ param := 0, opd := .var 1, held := 50, taken := 51 }], dest := some ⟨.var 31, 60⟩ } : SiteC).plan (takeOwner back).sig,
     op1 (.readV (.var 31)) (some 32)]]

/-- The leaf 0 is reached through the authority 3 that the place 1 holds; the place 2 holds the authority 4 over the place 1. -/
def chained : Program Θc Empty := calling 3 [] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), op1 (.install (.var 20) (.var 1)),
  op1 (.derive (.var 1) .modify) (some 21), op1 (.install (.var 21) (.var 2)), op1 (.write (.var 20) (num 4)), op1 (.readV (.var 20)) (some 22)]

/-- The operations of `movedOut` up to the point of the body where the asks below are placed. -/
def inBody : List Mark := [.enter [] 3, .write 0 1 [3], .move 0 1 1 2, .derive 0 1 .modify, .enter [2] 3, .write 3 3 [0], .write 5 5 [1]]

/-- B4.6.2, evidence: the authority 2 covers every leaf of the place 0, so the kernel accepts the end of its use, which makes the leaf 1 `Uninit`, where it was `Moved`. The missing witness is a
formation error; the complete one is refused, since it is the result authority. The twin ends the use of the local 5 of the callee, and the leaf 1 stays `Moved`. -/
theorem parent_end (m : Mach) : Shown movedOut m 23 inBody fun σ =>
    (σ.st.S.I 1 = .moved ∧ kernel σ (.head (.endV (at_ 2 0))) = none ∧ (effect 0 (.endV 0 : Demand Θc) .none σ.st).S.I 1 = .uninit) ∧
    (formedUse σ (.head (.endV (at_ 2 0))) [] = false ∧ formedUse σ (.head (.endV (at_ 2 0))) [[]] = true ∧ ¬ discipline 2 σ (.head (.endV (at_ 2 0))) [[]]) ∧
    kernel σ (.head (.endV (at_ 5 5))) = none ∧ discipline 2 σ (.head (.endV (at_ 5 5))) [[]] ∧ (effect 0 (.endV 5 : Demand Θc) .none σ.st).S.I 1 = .moved := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T12, CF-T10: the callee holds the authority 2, so its O3 is legal for the kernel; the discipline refuses it. After it, the final O4 has no right over the destination: S1 §63.1.
The twin releases an authority that the callee has derived from its own local. -/
theorem early_end (m : Mach) : Shown movedOut m 23 inBody fun σ =>
    (kernel σ (.head (.release (at_ 2 1))) = none ∧ formedUse σ (.head (.release (at_ 2 1))) [[]] = true ∧ ¬ discipline 2 σ (.head (.release (at_ 2 1))) [[]]) ∧
    (let S := (effect 0 (.write 4 4 [7] : Demand Θc) .none σ.st).S
     firstOf (clauses S 0 (.transfer 4 4 2 1)) = none ∧ firstOf (clauses (S.set (releaseEff (S.view 0) 2)) 0 (.transfer 4 4 2 1)) = some (63, 1, 4)) ∧
    (let σ' : Config (Ctl Θc Empty) := ⟨σ.Q, effect 0 (.derive 5 5 .modify : Demand Θc) .none σ.st⟩
     kernel σ' (.head (.release (at_ 6 5))) = none ∧ discipline 2 σ' (.head (.release (at_ 6 5))) [[]]) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T27: a write through the authority 2 follows a declared route, the empty one, and is legal for the kernel; the discipline refuses it before the delivery. The twin writes in a
local. -/
theorem early_use (m : Mach) : Shown movedOut m 23 inBody fun σ =>
    (kernel σ (.head (.write (at_ 2 1) (num 4))) = none ∧ formedUse σ (.head (.write (at_ 2 1) (num 4))) [[]] = true ∧ ¬ discipline 2 σ (.head (.write (at_ 2 1) (num 4))) [[]]) ∧
    kernel σ (.head (.write (at_ 5 5) (num 4))) = none ∧ discipline 2 σ (.head (.write (at_ 5 5) (num 4))) [[]] := by
  cases m <;> exact shown (by decide +kernel)

/-- B4.6.2, B8.2.2: an O5 on the destination, with the root authority 1 of a place of the caller as anchor, names no use of the authority 2; its provider over the destination is this
authority, so the first violation is this implicit exercise. An O5 on a local that cites the authority 2 as its anchor exercises the local only, and is refused by the effects. The
kernel accepts both. The twin attaches the anchor 1 to the local. -/
theorem early_anchor (m : Mach) : Shown movedOut m 23 inBody fun σ =>
    (kernel σ (.head (.depend (at_ 2 1) (at_ 1 2))) = none ∧ ¬ discipline 2 σ (.head (.depend (at_ 2 1) (at_ 1 2))) [[]]) ∧
    (kernel σ (.head (.depend (at_ 5 5) (at_ 2 1))) = none ∧ ¬ discipline 2 σ (.head (.depend (at_ 5 5) (at_ 2 1))) [[]]) ∧
    kernel σ (.head (.depend (at_ 5 5) (at_ 1 2))) = none ∧ discipline 2 σ (.head (.depend (at_ 5 5) (at_ 1 2))) [[]] := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T29: the delivery is done, the leaf 1 holds the result, and the authority 2 is still active: the kernel accepts a read through it. The control asks nothing more: its next request is the
O7, after which the authority is extinguished and the caller reads the result with its own right. -/
theorem late_read (m : Mach) :
    Shown movedOut m 26 (inBody ++ [.write 4 4 [7], .move 4 4 2 1])
      (fun σ => kernel σ (.head (.readV (at_ 2 1))) = none ∧ ¬ discipline 2 σ (.head (.readV (at_ 2 1))) [[]] ∧ (asked movedOut σ).map markOf = some .exit ∧ σ.st.V 1 = some 7) ∧
    Shown movedOut m 29 (inBody ++ [.write 4 4 [7], .move 4 4 2 1, .exit, .read 0 1]) fun σ => ¬ Alive σ 2 ∧ σ.st.V 1 = some 7 := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- B4-T28: the leaf 0 is written through the authority 3, which the place 1 holds. The root authority 1 of this place has lost its effective mode to the authority 4, which the place 2
holds: the route through 1 is blocked, though the kernel accepts the request. The declared route has two links, 4 then the root authority 2, and each one is checked; the write is
then done. -/
theorem designated_chain (m : Mach) :
    Shown chained m 17 [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 1 1 .modify, .other]
      (fun σ => (asked chained σ).map markOf = some (.write 3 0 [4]) ∧ refusal chained σ = none ∧
        ¬ discipline 9 σ (.head (.write (.var 20) (num 4))) [[.var 1]] ∧ ¬ discipline 9 σ (.head (.write (.var 20) (num 4))) [[.var 21]] ∧
        discipline 9 σ (.head (.write (.var 20) (num 4))) [[.var 21, .var 2]]) ∧
    Shown chained m 18 [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 1 1 .modify, .other, .write 3 0 [4]] fun σ => σ.st.V 0 = some 4 := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- B4.6.1, B3.9.1: a result with two leaves and two contents goes from the prepared place 4, whose leaves are 5 and 6, to the destination 0, whose leaves are 1 and 2, position by position; the
caller reads both. -/
theorem delivered_pair (m : Mach) : Shown twoFrom m 23
    [.enter [] 3, .derive 0 0 .modify, .enter [1] 4, .write 2 3 [0], .write 3 4 [8, 9], .move 3 4 1 0, .exit, .read 0 1, .read 0 2]
    fun σ => σ.st.V 1 = some 8 ∧ σ.st.V 2 = some 9 ∧ seen σ 20 = some (.data [8]) ∧ seen σ 21 = some (.data [9]) := by
  cases m <;> exact shown (by decide +kernel)

/-- B8.2.2, interposed origin: the caller keeps the authority 3 on the leaf 2, and the result authority 6 derives from it. The callee, which has the modification of the place 1, moves this
owner into its local 5, without any use of the authority 6. The delivery is legal: the leaf 2 is usable, though it is now stored in the frame 2 of the callee. This frame cannot end: the
authority 3 would lose every origin, S1 §73.4. The exclusion of O6.3 at the entry does not decide it. -/
theorem owner_kept (m : Mach) : Shown (interposed false) m 44
    [.enter [] 2, .write 0 0 [0], .write 1 1 [3], .other, .derive 2 2 .modify, .derive 1 1 .observe, .release 4, .derive 1 1 .modify, .derive 3 2 .modify,
      .enter [5, 6] 3, .write 7 3 [0], .write 8 4 [7], .move 5 1 9 5, .move 8 4 6 2]
    fun σ => σ.st.V 2 = some 7 ∧ σ.st.S.flat.pframe 2 = some 2 ∧ Alive σ 6 ∧ AnchorOrderC σ.st.S ∧ AnchorOrderHeldC σ.st.S ∧ Refuses (interposed false) .exit (73, 4, 1) σ := by
  cases m <;> exact shown (by decide +kernel)

/-- The twin: the callee moves the owner back before the end of its body. The leaf 2 is again in the frame of the caller, the O7 is legal, and the caller reads the result through the
authority 3. -/
theorem owner_restored (m : Mach) : Shown (interposed true) m 55
    [.enter [] 2, .write 0 0 [0], .write 1 1 [3], .other, .derive 2 2 .modify, .derive 1 1 .observe, .release 4, .derive 1 1 .modify, .derive 3 2 .modify,
      .enter [5, 6] 3, .write 7 3 [0], .write 8 4 [7], .move 5 1 9 5, .move 9 5 5 1, .move 8 4 6 2, .exit, .read 3 2, .other, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) ∧ seen σ 32 = some (.data [7]) := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
