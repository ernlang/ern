import Ern.Corpus.ControlFlowAdministered

/-!
# Control flow corpus: programs with an arena (test module)

`specs/ERN_Memory_Model_Specification_v0.1.md`, §62, §69, §70 and §74–§78, and `specs/ERN_Control_Flow_Specification_v0.1.md`, B4.7.3, B5.6.5 and B6.14.1, on both machines (B4-T16, B5-T12, CF-T45, B-11, B-12, B-13). What each result relies on is one of these:
* the kernel: the conditions of O3, O10, O13 (§62, §67, §70), with the authorities that an administration has given;
* the administration: the registry, its uniqueness (§76.4) and the availability (§77.4);
* the contract of the library: `MetaRight` (§36) and the conditions of §76–§78;
* what stays external: `K.ExternalDone` for each pin (§75), which the contracts of these witnesses declare for all of them, and the authenticity of a handle (Specification 8).

The storage of the arena is the pair 3, with the leaves 4 and 5; its value is the place 6; the blocks go to the places 7 to 9, and 10 is an ordinary place.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Arenas

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

abbrev PlanX := Plan Θk AX

/-- Plans in sequence. -/
def line : List PlanX → PlanX
  | [] => .skip
  | [p] => p
  | p :: l => .seq p (line l)

/-- One operation, whose result has the name `x`. -/
abbrev one (h : Head Θk AX) (x : Option Nat := none) : PlanX := .op h x .skip .skip

/-- The entry, as in `scene`. -/
def field (l : List UnitShape) (fs : List (Func Θk AX)) (p : PlanX) : Program Θk AX where
  statics := []
  initV := fun _ => none
  locals := Func.joined 0 ([leaf, leaf, leaf] ++ l)
  entryEnv := named ([leaf, leaf, leaf] ++ l)
  entry := .seq (one (.write (.var 0) (datum 0))) (.seq (one (.write (.var 2) (datum 0))) p)
  funs := fs

/-- `internal` is a new authority on the storage `d`, which goes to the value 6; `51` designates the storage through it. -/
def owning (d : Nat) : List PlanX := [one (.derive (.var d) .modify) (some 50), one (.install (.var 50) (.var 6)), one (.follow (.var 6) pair) (some 51)]

/-- The entry creates the arena, whose handle is `52`. -/
def yard (rest : List PlanX) (fs : List (Func Θk AX) := []) : Program Θk AX := field [pair, leaf, leaf, leaf, leaf, leaf] fs (line (owning 3 ++ [one (.ext .newArena [.var 51]) (some 52)] ++ rest))

/-- `issue(arena, d, leaf q)`; `reset(arena)`. -/
def issuing (d q : Nat) : PlanX := one (.ext .issue [.var 52, .var d, .var q])
def clearing : PlanX := one (.ext .reset [.var 52])

/-- The block that the place `d` holds is `x`; and its end by an O3. -/
def held (d x : Nat) : PlanX := one (.follow (.var d) leaf) (some x)
def freed (x : Nat) : PlanX := one (.release (.var x))

/-- The entry `i` of the registry: the available leaves, and the regions of the issues that are still active. -/
def entryAt (σ : Config (Ctl Θk AX)) (i : Nat) : Option (List Nat × List (List Nat)) := (σ.st.L.ar[i]?).map fun E => (E.available, (E.issued.filter fun x => decide (σ.st.S.flat.Active x.2)).map (·.1))

def valueOf (σ : Config (Ctl Θk AX)) (x : Nat) : Option LVal := (σ.Q 0).bind (·.env x)
def phaseOf (σ : Config (Ctl Θk AX)) : Option (Phase × Nat) := (σ.Q 0).map fun q => (q.phase, q.depth)
abbrev Finished (σ : Config (Ctl Θk AX)) : Prop := phaseOf σ = some (.completed, 0)

/-! ## The creation and its uniqueness (S1 §56, §76) -/

/-- **One live administration for an authority** (S1 §56, §76.4): a second one is refused by the registry; all the conditions of the kernel hold. -/
def doubled : Program Θk AX := yard [one (.ext .newArena [.var 51]) (some 53)]

theorem doubled_refused (m : Mach) : Administered (doubled) m [.created 3 9] (Declines (doubled) (.inr (.created 3 9)) (76, 4, 1)) := administered 19 (by decide +kernel)

/-- The authority is not yet held by a place: there is no value of the arena (S1 §76.3). -/
def unheld : Program Θk AX := field [pair, leaf] [] (line [one (.derive (.var 3) .modify) (some 50), one (.ext .newArena [.var 50]) (some 52)])

theorem unheld_refused (m : Mach) : Administered (unheld) m [] (Declines (unheld) (.inr (.created 3 5)) (76, 3, 1)) := administered 10 (by decide +kernel)

/-- The end of `internal` ends the administration; another authority on the same storage gives another one. `stale` uses the first handle after that. -/
def renewed (stale : Bool) : Program Θk AX := yard ([freed 51] ++ owning 3 ++ [one (.ext .newArena [.var 51]) (some 53)] ++ if stale then [clearing] else [one (.ext .reset [.var 53])])

theorem renewed_runs (m : Mach) : Administered (renewed false) m [.created 3 9, .created 3 10, .cleared 1] Finished := administered 37 (by decide +kernel)

/-- The first entry is no longer live (S1 §78.1). Only the rank distinguishes the two handles here. -/
theorem stale_refused (m : Mach) : Administered (renewed true) m [.created 3 9, .created 3 10] (Declines (renewed true) (.inr (.cleared 0)) (78, 1, 2)) := administered 34 (by decide +kernel)

/-- An arena in a block of the first one: `internal` is the authority of the block, and its value is the place 7. -/
def nested (rest : List PlanX) : Program Θk AX := yard ([issuing 7 4, held 7 53, one (.ext .newArena [.var 53]) (some 54), one (.ext .issue [.var 54, .var 8, .var 4])] ++ rest)

/-- **Two administrations can cover the same leaf** (S1 §76, last paragraph). -/
theorem nested_runs (m : Mach) : Administered (nested []) m [.created 3 9, .issued 0 [4] 7, .created 4 10, .issued 1 [4] 8] fun σ => Finished σ ∧ σ.st.L.ar.length = 2 := administered 31 (by decide +kernel)

/-- The reset of the first one is refused as long as the second one is live. -/
theorem nested_refused (m : Mach) : Administered (nested [held 8 55, freed 55, clearing]) m [.created 3 9, .issued 0 [4] 7, .created 4 10, .issued 1 [4] 8] (Declines (nested [held 8 55, freed 55, clearing]) (.inr (.cleared 0)) (78, 2, 1)) := administered 37 (by decide +kernel)

/-- The administration in the block ends first: its block, then its authority. -/
theorem nested_ended (m : Mach) : Administered (nested [held 8 55, freed 55, freed 53, clearing]) m [.created 3 9, .issued 0 [4] 7, .created 4 10, .issued 1 [4] 8, .cleared 0] fun σ => Finished σ ∧ entryAt σ 0 = some ([4, 5], []) := administered 43 (by decide +kernel)

/-! ## Two blocks, the availability and the destination (S1 §77) -/

/-- Two disjoint blocks; the first one is written. -/
def blocks (rest : List PlanX) : Program Θk AX := yard ([issuing 7 4, issuing 8 5, held 7 53, one (.write (.var 53) (datum 9))] ++ rest)

theorem blocks_live (m : Mach) : Administered (blocks []) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] fun σ => entryAt σ 0 = some ([], [[5], [4]]) ∧ σ.st.V 4 = some 9 := administered 29 (by decide +kernel)

/-- **A block that is live prevents the reset** (S1 §78.2). -/
theorem blocks_refused (m : Mach) : Administered (blocks [clearing]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] (Declines (blocks [clearing]) (.inr (.cleared 0)) (78, 2, 1)) := administered 31 (by decide +kernel)

/-- **A reset initializes nothing and erases nothing** (S1 §78, effect): the leaf 5 was never written, and is still `Uninit`; the next block on 4 reads the former content. -/
def cleared (q : Nat) : Program Θk AX := blocks [freed 53, held 8 54, freed 54, clearing, issuing 9 q, held 9 55, one (.readV (.var 55)) (some 56)]

theorem cleared_runs (m : Mach) : Administered (cleared 4) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [4] 9] fun σ => Finished σ ∧ valueOf σ 56 = some (.data [9]) := administered 52 (by decide +kernel)

theorem cleared_uninit (m : Mach) : Administered (cleared 5) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [5] 9] (Declines (cleared 5) (.inl (.read 13 5)) (66, 1, 2)) := administered 49 (by decide +kernel)

/-- A second issue of the leaf 4, to the place `d`; its failure continuation writes 5 in the place 10. -/
def exceeding (d : Nat) : Program Θk AX := yard [issuing 7 4, .op (.ext .issue [.var 52, .var d, .var 4]) none (one (.write (.var 10) (datum 6))) (one (.write (.var 10) (datum 5))), one (.readV (.var 10)) (some 56)]

/-- **The destination is checked before the availability** (S1 §77.2, §77.4): the place 7 already holds an authority, and the request is refused although its region is not available. -/
theorem destination_refused (m : Mach) : Administered (exceeding 7) m [.created 3 9, .issued 0 [4] 7] (Declines (exceeding 7) (.inr (.issued 0 [4] 7)) (77, 2, 4)) := administered 23 (by decide +kernel)

/-- **An unavailable region is a failure** (S1 §77.4), which the caller handles: nothing has changed. -/
theorem exceeding_fails (m : Mach) : Administered (exceeding 8) m [.created 3 9, .issued 0 [4] 7, .lacked] fun σ => Finished σ ∧ valueOf σ 56 = some (.data [5]) ∧ entryAt σ 0 = some ([5], []) := administered 29 (by decide +kernel)

/-- The destination is in the region, which is available: refused statically. -/
theorem inside_refused (m : Mach) : Administered (yard [issuing 4 4]) m [.created 3 9] (Declines (yard [issuing 4 4]) (.inr (.issued 0 [4] 4)) (77, 2, 6)) := administered 19 (by decide +kernel)

/-- **The empty issue** (S1 §77.4, §78.2): it is always available, and its authority, still active, does not prevent the reset. -/
def hollow : Program Θk AX := yard [issuing 7 4, issuing 8 5, one (.ext .issue [.var 52, .var 9]), held 7 53, freed 53, held 8 54, freed 54, clearing]

theorem hollow_runs (m : Mach) : Administered (hollow) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .issued 0 [] 9, .cleared 0] fun σ => entryAt σ 0 = some ([4, 5], []) ∧ (σ.st.S.A.filter fun y => decide (y.active = true ∧ y.footprint = [])).length = 1 := administered 41 (by decide +kernel)

/-! ## A diagnostic that depends on a block (B5.6.5; S1 §62, §69, §78) -/

/-- The block is in 7, and the place 8 contains the diagnostic 5, which depends on the authority of the block by an O5. -/
def diagnosed (rest : List PlanX) : Program Θk AX := yard ([issuing 7 4, held 7 53, one (.write (.var 53) (datum 9)), one (.write (.var 8) (datum 5)), one (.depend (.var 8) (.var 53))] ++ rest)

/-- The reset is refused by §78.2 already: the block is active. The dependence of §78.3 is not the first obstacle. -/
theorem diagnosed_refused (m : Mach) : Administered (diagnosed [clearing]) m [.created 3 9, .issued 0 [4] 7] (Declines (diagnosed [clearing]) (.inr (.cleared 0)) (78, 2, 1)) := administered 34 (by decide +kernel)

/-- The O3 of the block is refused too, although the frame modifies its holder: the diagnostic still depends on it (S1 §62.4). -/
theorem attached_refused (m : Mach) : Administered (diagnosed [freed 53]) m [.created 3 9, .issued 0 [4] 7] (Declines (diagnosed [freed 53]) (.inl (.release 10)) (62, 4, 1)) := administered 34 (by decide +kernel)

/-- `defer p`, at the site `n`. -/
def later (n : Nat) (p : PlanX) : PlanX := .register { site := n, region := { id := n } } p

/-- The content of the diagnostic is copied to 10; the ends of the diagnostic, then of the block, by O12, then the reset, are deferred: they are registered in the reverse order. If `early`, the reset is registered last. -/
def resolved (early : Bool) : Program Θk AX := diagnosed [.scope { id := 1 } (line ((if early then [later 7 (one (.endV (.var 7))), later 8 (one (.endV (.var 8))), later 9 clearing] else [later 7 clearing, later 8 (one (.endV (.var 7))), later 9 (one (.endV (.var 8)))]) ++
  [one (.readV (.var 8)) (some 55), one (.write (.var 10) (.var 55))])), one (.readV (.var 10)) (some 56)]

/-- **The effective order of the actions gives each end its supports** (B5.6.1, B5.6.5): the diagnostic, its support, then the arena. The copy survives. -/
theorem resolved_runs (m : Mach) : Administered (resolved false) m [.created 3 9, .issued 0 [4] 7, .cleared 0] fun σ => Finished σ ∧ valueOf σ 56 = some (.data [5]) ∧ entryAt σ 0 = some ([4, 5], []) := administered 77 (by decide +kernel)

theorem early_refused (m : Mach) : Administered (resolved true) m [.created 3 9, .issued 0 [4] 7] (Declines (resolved true) (.inr (.cleared 0)) (78, 2, 1)) := administered 54 (by decide +kernel)

/-! ## A pinned storage (S1 §70, §74, §75, §78) -/

/-- The storage is the unit `70` of a scope, whose leaf `71` is pinned before the derivation of `internal`. Only the stability of the address is promised. -/
def pinned (rest : List PlanX) : Program Θk AX := field [pair, leaf, leaf] [] (.scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), pair, [(70, 0), (71, 1), (72, 2)]⟩ }
  (line ([one (.pin (.var 71)) (some 60)] ++ owning 70 ++ [one (.ext .newArena [.var 51]) (some 52), clearing] ++ rest)))

/-- **A pin does not prevent the reset** (S1 §78), and survives it. -/
theorem pinned_clears (m : Mach) : Administered (pinned []) m [.created 8 7, .cleared 0] fun σ => σ.st.S.pins.map (·.active) = [true] ∧ entryAt σ 0 = some ([9, 10], []) := administered 25 (by decide +kernel)

/-- The root of the storage is suspended by `internal`: it cannot write a leaf. -/
theorem suspended_refused (m : Mach) : Administered (pinned [one (.write (.var 72) (datum 1))]) m [.created 8 7, .cleared 0] (Declines (pinned [one (.write (.var 72) (datum 1))]) (.inl (.write 6 10 [1])) (67, 1, 3)) := administered 27 (by decide +kernel)

/-- **The administration is closed, the root exercises its right again, and the O13 is still refused by the pin** (S1 §70.4). -/
theorem pinned_refused (m : Mach) : Administered (pinned [freed 51, one (.write (.var 72) (datum 1))]) m [.created 8 7, .cleared 0] (Declines (pinned [freed 51, one (.write (.var 72) (datum 1))]) (.inl (.free 8)) (70, 4, 1)) := administered 32 (by decide +kernel)

/-- Without the end of `internal`, another condition fails. -/
theorem unclosed_refused (m : Mach) : Administered (pinned []) m [.created 8 7, .cleared 0] (Declines (pinned []) (.inl (.free 8)) (70, 3, 4)) := administered 26 (by decide +kernel)

/-- The O16 comes after the closure and before the O13. It relies on `K.ExternalDone` (S1 §75), a hypothesis of the contracts: no transition of the arena establishes it. -/
theorem unpinned_runs (m : Mach) : Administered (pinned [freed 51, one (.unpin (.var 71) (.var 60))]) m [.created 8 7, .cleared 0] fun σ => Finished σ ∧ σ.st.S.pins.map (·.active) = [false] := administered 36 (by decide +kernel)

/-- **What remains external**: an O16 is legal only if the contracts say that the external action of its pin is over, in whatever contracts (S1 §75). -/
theorem external_hypothesis {Θ : Contracts} {c a p o : Nat} {st : Shared} (h : Legal c (.unpin a p o : Demand Θ) st) : Θ.ks.toK.ExternalDone o := h.1.externalDone

/-! ## The administration in a call (S1 §36; B4.7.3, B6.14.1) -/

/-- `emit(arena value, &mut d, copy handle, copy i)`: issues the leaf `i` of the storage to `d`. The value of the arena is lent in the mode `md`. -/
def emit (md : Passing) : Func Θk AX where
  name := 40
  sig := { params := [⟨md, leaf⟩, ⟨.modify, leaf⟩, ⟨.copy, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12, 14, 16] }
  body := line [one (.follow (.var 10) pair) (some 30), one (.readV (.var 14)) (some 31), one (.readV (.var 16)) (some 32), one (.pure (.at 2) [.var 30, .var 32]) (some 33), one (.ext .issue [.var 31, .var 12, .var 33])]

def emitting (md : Passing) (n d i : Nat) : PlanX := ({ fn := 40, site := n, args := [{ param := 0, opd := .var 6, held := 20 + 10 * n, taken := 21 + 10 * n }, { param := 1, opd := .var d, held := 22 + 10 * n, taken := 23 + 10 * n },
  { param := 2, opd := .var 52, held := 24 + 10 * n, taken := 25 + 10 * n }, { param := 3, opd := .lit (.data [i]), held := 26 + 10 * n, taken := 27 + 10 * n }] } : Site Θk AX).plan (emit md).sig

/-- Two calls, which receive the handle by copy. -/
def calling (md : Passing) (rest : List PlanX) : Program Θk AX := yard ([emitting md 1 7 0, emitting md 2 8 1] ++ rest) [emit md]

/-- **Two disjoint blocks of two successive calls are live in the caller** (B4.7.3), after both O7: each of them leaves the block that its call has issued. -/
theorem calling_live (m : Mach) : Administered (calling .modify []) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] fun σ => phaseOf σ = some (.entry, 0) ∧ entryAt σ 0 = some ([], [[5], [4]]) := administered 141 (by decide +kernel)

theorem calling_refused (m : Mach) : Administered (calling .modify [clearing]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8] (Declines (calling .modify [clearing]) (.inr (.cleared 0)) (78, 2, 1)) := administered 143 (by decide +kernel)

theorem calling_cleared (m : Mach) : Administered (calling .modify [held 7 53, freed 53, held 8 54, freed 54, clearing]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0] fun σ => Finished σ ∧ entryAt σ 0 = some ([4, 5], []) := administered 158 (by decide +kernel)

/-- **A valid handle gives no right of administration** (S1 §36, §77.1): the callee observes the value of the arena, and has the handle, the destination and an available region. -/
theorem observing_refused (m : Mach) : Administered (calling .observe []) m [.created 3 9] (Declines (calling .observe []) (.inr (.issued 0 [4] 7)) (77, 1, 3)) := administered 71 (by decide +kernel)

end Ern.Corpus.ControlFlow.Arenas
