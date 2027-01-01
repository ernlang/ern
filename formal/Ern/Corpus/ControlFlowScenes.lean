import Ern.Corpus.ControlFlowTries
import Ern.Corpus.ControlFlowPaths
import Ern.Corpus.ControlFlowAssign

/-!
# Control flow corpus: the scene of the witnesses with errors (test module)

What the programs of the contrasts share: contracts with a duty and a device; an entry with the provider and the owner slot of the storages, the device and some places; a function with a channel that the entry calls; and the small functions that its operands call.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- The leaf 2 is the shared cell of a device, whose exchanges can fail; a value owes its end as long as it contains 99 (B2.3.2). -/
abbrev Θk : Contracts := capΘ [2] (fun _ _ _ => True) owed

abbrev PlanK := Plan Θk Empty
abbrev FuncK := Func Θk Empty
abbrev SiteK := Site Θk Empty

/-- Plans in sequence. -/
def steps : List PlanK → PlanK
  | [] => .skip
  | [p] => p
  | p :: l => .seq p (steps l)

/-- The place `p` of the shapes `l`, through the root authority of its shape. -/
def named (l : List UnitShape) (p : Nat) : Option LVal := (go l 0 0) where
  go : List UnitShape → Nat → Nat → Option LVal
    | [], _, _ => none
    | s :: l, a, n => if p < n + s.length then some (.desig a p) else go l (a + 1) (n + s.length)

/-- The entry `p` has the provider 0, the slot 1, the device 2, and the places of the shapes `l` from the place 3 on, each named by its number. -/
def scene (l : List UnitShape) (fs : List FuncK) (p : PlanK) : Program Θk Empty where
  statics := []
  initV := fun _ => none
  locals := Func.joined 0 ([leaf, leaf, leaf] ++ l)
  entryEnv := named ([leaf, leaf, leaf] ++ l)
  entry := .seq (once (.write (.var 0) (datum 0))) (.seq (once (.write (.var 2) (datum 0))) p)
  funs := fs

/-- The place of the result of a function with one slot, whose parameters have no local of their own. -/
abbrev T : ResultSlot Θk := slotAt 2 2

/-- A function with a channel, which receives the device as `10`; its other places are `ls`, and its slot owns the storages of its fallible calls. -/
def body (ls : List (Nat × UnitShape)) (p : PlanK) : FuncK where
  name := 40
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { slots := 1, params := [10], result := 11, locals := ls, ret := 90 }
  decode := some decoding
  body := .scope { id := 1 } p

/-- The entry calls this function, whose result goes to the pair 3, and reads its discriminant. -/
def calls (ls : List (Nat × UnitShape)) (p : PlanK) (fs : List FuncK) : Program Θk Empty := scene [pair] (body ls p :: fs)
  (.seq (({ fn := 40, args := [{ param := 0, opd := .var 2, held := 22, taken := 23 }], dest := some ⟨.var 3, 20⟩ } : SiteK).plan (body ls p).sig) (once (.readV (.var 4)) (some 21)))

/-- `return ::Ok(v)`, `return ::Err(v)`, by the edge `e`. -/
abbrev ok (v e : Nat) : PlanK := (builds T .success v e).plan T twoWay
abbrev err (v e : Nat) : PlanK := (builds T .failure v e).plan T twoWay

/-- `ask(io)`: the value 1, or the error 5. -/
def ask : FuncK where
  name := 41
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 10 (datum 0) ((builds (slotAt 1 1) .failure 5 1).plan (slotAt 1 1) twoWay)) ((builds (slotAt 1 1) .success 1 0).plan (slotAt 1 1) twoWay)

/-- `take(move a, b)`: reads both. -/
def take : FuncK where
  name := 42
  sig := { params := [⟨.move, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12] }
  body := .seq (once (.readV (.var 10)) (some 30)) (once (.readV (.var 12)) (some 31))

/-- `look(&a, b)`: reads both. -/
def look : FuncK where
  name := 43
  sig := { params := [⟨.observe, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12] }
  body := .seq (once (.readV (.var 10)) (some 30)) (once (.readV (.var 12)) (some 31))

/-- `pass(move a)`: gives `a` back. -/
def pass : FuncK where
  name := 44
  sig := { params := [⟨.move, leaf⟩], result := some leaf }
  schema := { params := [10], result := 11 }
  body := once (.transfer (.var 10) (.var 11))

/-- `drop(end self)`: discharges the duty of `a`. -/
def drop : FuncK where
  name := 45
  sig := { params := [⟨.move, leaf⟩], endSelf := true }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 0))

/-- `ask(io)`, in the storage whose names start at `n`. -/
abbrev asking (n : Nat) : Scrutinee Θk Empty := fallibleCall n n (fun d => { fn := 41, site := n, args := [{ param := 0, opd := .var 10, held := n + 6, taken := n + 7 }], dest := d }) ask.sig

/-- `try ask(io)`, whose value is read as `x`. -/
abbrev tryAsk (n x e : Nat) : PlanK := tries T (asking n) [(.readV (.var (n + 2)), some x)] e

/-- `pass(move x)`, whose result goes to the place named `d`. -/
def passing (x d n : Nat) : PlanK := ({ fn := 44, site := n, args := [{ param := 0, opd := .var x, held := n, taken := n + 1 }], dest := some ⟨.var d, n + 2⟩ } : SiteK).plan pass.sig

/-- `drop(move x)`. -/
def dropping (x n : Nat) : PlanK := ({ fn := 45, site := n, args := [{ param := 0, opd := .var x, held := n, taken := n + 1 }] } : SiteK).plan drop.sig

/-- `errdefer p` and `defer p`, at the site `n`. -/
def onError (n : Nat) (p : PlanK) : PlanK := .register { site := n, errOnly := true, region := { id := n } } p
def always (n : Nat) (p : PlanK) : PlanK := .register { site := n, region := { id := n } } p

/-- The operations of `calls` up to the start of the body, whose frame has `n` places: the device is lent by the authority 4, and the pair 3 is the destination, by the authority 5. -/
def opening (n : Nat) : List Event := [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .derive 3 3 .modify, .enter [4, 5] n, .write 6 6 [0]]

/-- The entry has ended, and has read the discriminant `v`. -/
def Over (v : Nat) (σ : Config (Ctl Θk Empty)) : Prop := standing σ = some (.completed, [0], 0) ∧ seenAt σ 21 = some (.data [v])

instance (v : Nat) (σ : Config (Ctl Θk Empty)) : Decidable (Over v σ) := by unfold Over; infer_instance

end Ern.Corpus.ControlFlow.Scenes
