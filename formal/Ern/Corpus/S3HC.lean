import Ern.ControlFlow.B4.KernelWitnesses
import Ern.ControlFlow.B4.EntryWitnesses
import Ern.ControlFlow.B3.JudgeWitnesses
import Ern.ControlFlow.B5.DestWitnesses
import Ern.ControlFlow.B6.DutyWitnesses
import Ern.ControlFlow.B6.Iface
import Ern.ControlFlow.ScopeRefWitnesses

/-!
# Adversarial cases of the control flow candidate, one context (exploratory test module)

Cases `S3-HC-01` to `S3-HC-03` and `S3-HC-05` to `S3-HC-10`. The control flow candidate is not
validated: its clauses (`B…`) only name what an exploratory predicate encodes. No statement of this
module is an admission verdict of Spec 3, and a script accepted by the kernel is not an accepted
plan. No model module imports this file.

Each assertion has one of two natures:

* **A**: a verdict of the inherited kernel (`specs/ERN_Memory_Model_Specification_v0.1.md`, cited
  `S1`), on a script run by the corpus executor and read by `Ern.ControlFlow.B4.obs`: the longest
  accepted prefix, then the verdict of the next request. A projection of the state after a script
  comes with the acceptance of that script in the same statement;
* **B**: the value of an existing exploratory predicate or calculator of the control flow modules,
  on data produced by operations; the docstring names it (« as encoded by »).

| Target | Nature |
|---|---|
| `HC01` | A, B (`JCtx.jstep`, `JS.join`, `JCtx.sat`, `judge`) |
| `HC02` | B (structured machine of the reference instance) |
| `HC03` | A |
| `HC05` | A; B in `HC05_edges` and `HC05_handled` (`elabEdge`, `edgeWs`, `desigDisc`) |
| `HC06` | A, B (`prefixEffects`, `effOf`) |
| `HC07` | A |
| `HC08` | A, B (`touchesD`) |
| `HC09` | A, B (`dutyRun`, `noAbandon`) |
| `HC10` | A |

A verdict does not give its cause. Where a cause is stated, the fields of the model precondition
that fail are listed (`releaseFails` and the others): each list is empty exactly when the
precondition holds. Every conclusion is about the witness named in its statement.

Leaves, places and authorities are numbered in creation order; the base frame is 0 and the first
`enter` creates the frame of the caller.
-/

set_option autoImplicit false

namespace Ern.Corpus.S3HC

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus
open Ern.ControlFlow.B2.Lot14 (lf pt kB st)
open Ern.ControlFlow.B4 (obs KOp PStep Ctx)
open Ern.ControlFlow.B4.PW (toOp)

/-! ## Precondition fields -/

/-- Names of precondition fields: those of the model structures `DerivePre` (S1 §60), `ReleasePre`
(S1 §62), `Read3Pre` (S1 §66), `ExitPre` (S1 §73), `IssueStatic` (S1 §77) and `ResetPre`
(S1 §78). -/
inductive Field where
  | active | exercisable | chainActive | leaves | within | modeOK | exclusive | frameLive
  | derived | holderRight | noActiveDesc | anchors
  | usable | init | effectivePresent | anchorsValid
  | hasCaller | origins | notPinned | anchorOrderHeld
  | live | metaRight | regionIn | dstUsable | dstLeaf | dstFree | dstRight | dstNotIn
  | noCover | noDeps
deriving DecidableEq, Repr

/-- The fields that fail, in the order of the list. -/
def failing {F : Type} (l : List (F × Bool)) : List F := (l.filter fun x => !x.2).map (·.1)

/-- No field fails exactly when every field holds. -/
theorem failing_nil {F : Type} : ∀ {l : List (F × Bool)}, failing l = [] ↔ ∀ x ∈ l, x.2 = true
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | (_, true) :: l => (failing_nil (l := l)).trans
      ⟨fun h x hx => (List.mem_cons.1 hx).elim (fun e => e ▸ rfl) (h x),
        fun h x hx => h x (List.mem_cons_of_mem _ hx)⟩
  | (_, false) :: _ =>
    ⟨fun h => (nomatch h), fun h => absurd (h _ List.mem_cons_self) Bool.false_ne_true⟩

/-- The failing fields of `DerivePre` (O1, S1 §60). -/
def deriveFails (s : S3) (src : Nat) (region : List Nat) (m : Mode) : List Field :=
  failing [(.active, decide (s.Active src)), (.exercisable, decide (s.ExercisableAt src m)),
    (.chainActive, decide (∀ x ∈ s.ancs src, s.Active x)),
    (.leaves, decide (∀ l ∈ region, l < s.P.length ∧ isLeaf s.P l)),
    (.within, decide (∀ l ∈ region, l ∈ s.afp src)),
    (.modeOK, decide (∀ l ∈ region, Allows (effective s src l) m)),
    (.exclusive, decide (∀ b ∈ List.range s.A.length, OptP (s.A[b]?) (fun y => y.active = true →
      b ∉ src :: s.ancs src → (∃ l ∈ region, l ∈ y.footprint) → y.mode = .observe ∧ m = .observe)
      True)),
    (.frameLive, decide (s.top ∈ s.F))]

/-- `deriveFails` is `DerivePre` (S1 §60) field by field. -/
theorem deriveFails_nil {s : S3} {src : Nat} {region : List Nat} {m : Mode} :
    DerivePre s src region m ↔ deriveFails s src region m = [] := by
  simp only [deriveFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, _⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The failing fields of `ReleasePre` (O3, S1 §62). -/
def releaseFails (s : S3) (a : Nat) : List Field :=
  failing [(.active, decide (s.Active a)),
    (.derived, decide (OptP (s.A[a]?) (fun y => y.origin ≠ none) False)),
    (.holderRight, decide (OptP (s.A[a]?) (fun y => HolderRight s y.holder) False)),
    (.noActiveDesc, decide (∀ j ∈ List.range s.A.length, a ∈ s.ancs j → ¬ s.Active j)),
    (.anchors, decide (∀ q ∈ List.range s.P.length, s.Usable q → a ∈ s.D q →
      (s.A[a]?).map (·.holder) = some (.place q)))]

/-- `releaseFails` is `ReleasePre` (S1 §62) field by field. -/
theorem releaseFails_nil {s : S3} {a : Nat} : ReleasePre s a ↔ releaseFails s a = [] := by
  simp only [releaseFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e, nofun⟩, fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩⟩

/-- The failing fields of `Read3Pre` (O9, S1 §66). -/
def readFails (s : S3) (a : Nat) (ls : List Nat) : List Field :=
  failing [(.usable, decide (∀ l ∈ ls, LeafOfUsable s l)),
    (.init, decide (∀ l ∈ ls, s.I l = .init)), (.exercisable, decide (s.ExercisableAt a .observe)),
    (.effectivePresent, decide (∀ l ∈ ls, effective s a l ≠ none)),
    (.anchorsValid, decide (∀ l ∈ ls, DepsValid s l))]

/-- `readFails` is `Read3Pre` (S1 §66) field by field. -/
theorem readFails_nil {s : S3} {a : Nat} {ls : List Nat} :
    Read3Pre s a ls ↔ readFails s a ls = [] := by
  simp only [readFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e, nofun⟩, fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩⟩

/-- The failing fields of `ExitPre` (O7, S1 §73) under the contract `kB`. -/
def exitFails (s : S3) : List Field :=
  failing [(.hasCaller, decide (s.F.tail ≠ [])),
    (.anchors, decide (∀ q ∈ List.range s.P.length, ({ s with F := s.F.tail } : S3).Usable q →
      ∀ x ∈ s.D q, firstSurv s s.F.tail (x :: s.ancs x) ≠ none)),
    (.origins, decide (∀ a ∈ List.range s.A.length, Survives s s.F.tail a → s.org a ≠ none →
      firstSurv s s.F.tail (s.ancs a) ≠ none)),
    (.notPinned, decide (∀ q ∈ List.range s.P.length, s.Usable q →
      ¬ ({ s with F := s.F.tail } : S3).Usable q →
      ∀ l ∈ footprint s.P q, s.pin l = false ∧ ¬ kB.Pinned l)),
    (.anchorOrderHeld, decide (AnchorOrderHeld (exitEff s)))]

/-- `exitFails` is `ExitPre` (S1 §73) field by field. -/
theorem exitFails_nil {s : S3} : ExitPre kB s ↔ exitFails s = [] := by
  simp only [exitFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e, nofun⟩, fun ⟨a, b, c, d, e, _⟩ => ⟨a, b, c, d, e⟩⟩

/-- The failing static fields of `issue` (O18, S1 §77.1, §77.2); the availability of the region
(S1 §77.4) is not one of them. -/
def issueFails (s : S3) (E : ArenaEntry) (region : List Nat) (dst : Nat) : List Field :=
  failing [(.live, decide (s.Active E.internal)), (.metaRight, decide (MetaRight s E)),
    (.regionIn, decide (∀ l ∈ region, l ∈ footprint s.P E.storage)),
    (.dstUsable, decide (s.Usable dst)), (.dstLeaf, decide (isLeaf s.P dst)),
    (.dstFree, decide (∀ j ∈ List.range s.A.length,
      OptP (s.A[j]?) (fun z => z.active = true → z.holder ≠ .place dst) True)),
    (.dstRight, decide (HasRight s .modify dst)), (.dstNotIn, decide (dst ∉ region))]

/-- `issueFails` is `IssueStatic` (S1 §77) field by field. -/
theorem issueFails_nil {s : S3} {E : ArenaEntry} {region : List Nat} {dst : Nat} :
    IssueStatic s E region dst ↔ issueFails s E region dst = [] := by
  simp only [issueFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d, e, f, g, h⟩ => ⟨a, b, c, d, e, f, g, h, nofun⟩,
    fun ⟨a, b, c, d, e, f, g, h, _⟩ => ⟨a, b, c, d, e, f, g, h⟩⟩

/-- The failing fields of `ResetPre` (O19, S1 §78). -/
def resetFails (s : S3) (E : ArenaEntry) : List Field :=
  failing [(.live, decide (s.Active E.internal)), (.metaRight, decide (MetaRight s E)),
    (.noCover, decide (∀ j ∈ List.range s.A.length, E.internal ∈ s.ancs j → s.Active j →
      ∀ l ∈ s.afp j, l ∉ footprint s.P E.storage)),
    (.noDeps, decide (ResetNoDeps s E))]

/-- `resetFails` is `ResetPre` (S1 §78) field by field. -/
theorem resetFails_nil {s : S3} {E : ArenaEntry} : ResetPre s E ↔ resetFails s E = [] := by
  simp only [resetFails, failing_nil, List.forall_mem_cons, decide_eq_true_eq]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d, nofun⟩, fun ⟨a, b, c, d, _⟩ => ⟨a, b, c, d⟩⟩

/-- Origin, holder, activity and footprint of the authority `a` after the script `os`. -/
def au (os : List Op) (a : Nat) : Option (Option Nat × Holder × Bool × List Nat) :=
  ((st os).A[a]?).map fun y => (y.origin, y.holder, y.active, y.footprint)

/-! ## S3-HC-01: two ways of obtaining false -/

section Case01

open Ern.ControlFlow.B3 Ern.ControlFlow.B3.Annex Ern.ControlFlow.B3.Graphs
  Ern.ControlFlow.B3.JudgeW

/-- `x` (0), written, and the result place (1). -/
def c1 : List Op := [.enter [] [lf, lf], .write 0 [0]]

/-- The call `f(move x, b)` in the order of B4.4.2: reservation 2 on `x`, its end, `Modify` 3 on
`x`, result right 4; the callee moves `x` into its parameter place 2, writes `P` (3), delivers it
and exits. -/
def call1x : List Op := [.derive 0 [0] .observe, .release 2, .derive 0 [0] .modify,
  .derive 1 [1] .modify, .enter [3, 4] [lf, lf], .transfer 0 2, .write 6 [3], .transfer 3 1,
  .exit]

/-- The two false arrivals of `c && f(move x, b)` at the read of `x` (place 1): the node 2 is the
test of `c`, whose false edge goes to the read (node 4); the node 3 is the transfer of `x`. -/
def g1 : Graph := [nd (.enter [rl 0 0, rl 1 1, rl 2 2]) [1], nd (.write 1 [1]) [2],
  nd .skip [3, 4], nd (.transfer 1 2 .root .root) [4], nd (.read 1 [1]) []]

/-- The same graph with `x` written again (node 4) on the edge of the transfer only. -/
def g1w : Graph := [nd (.enter [rl 0 0, rl 1 1, rl 2 2]) [1], nd (.write 1 [1]) [2],
  nd .skip [3, 5], nd (.transfer 1 2 .root .root) [4], nd (.write 1 [1]) [5],
  nd (.read 1 [1]) []]

/-- The abstract state on the edges leaving the node `m`, in the least solution (B3.6.3). -/
def arrive (G : Graph) (m : Nat) : Option JS := G.jctx.outJ m (G.jctx.solveJ.getD m none)

/-- The possibilities of the leaf `x` in an abstract state of `g1` or `g1w` (three authorities). -/
def xOf (X : Option JS) : Option (List Nat) := X.map fun X => (X.getD (cP 3 1) []).elems

/-- **S3-HC-01**, two arrivals at one read (S1 §63, §66; B2.4.2, B3.6.2–B3.6.4).

A: without the call, `x` is read; after the call that moves it, `x` is `Moved`, the result is
`Init`, the read of `x` is `reject` on the initialization of §66.1 alone, and a new `Modify` on `x`
is still derived. Twin: `x` written again after the call, then read.

B, as encoded by `JCtx.jstep`, `JS.join`, `JCtx.sat` and `judge`: the arrival of the transfer has
the leaf `{pMoved}`, the arrival of the short-circuit `{pInit}`, their join is `{pInit, pMoved}` and
does not satisfy the requirement `nInit` of the read; the judgment refuses the graph. Twin: with `x`
written on the edge of the transfer only, both arrivals and their join are `{pInit}`, which
satisfies `nInit`, and the judgment accepts.

The arrival is computed on the transfer alone, not through the call: `jstep` on an exit gives no
summary of the call. -/
theorem HC01 :
    (obs (c1 ++ [.read 0 [0]]) = .accepted 3 ∧ obs (c1 ++ call1x) = .accepted 11 ∧
      (st (c1 ++ call1x)).I 0 = .moved ∧ (st (c1 ++ call1x)).I 1 = .init ∧
      obs (c1 ++ call1x ++ [.read 0 [0]]) = .stopped 11 .reject ∧
      readFails (st (c1 ++ call1x)) 0 [0] = [.init] ∧
      obs (c1 ++ call1x ++ [.derive 0 [0] .modify]) = .accepted 12 ∧
      obs (c1 ++ call1x ++ [.write 0 [0], .read 0 [0]]) = .accepted 13) ∧
    (xOf (arrive g1 3) = some [pMoved] ∧ xOf (arrive g1 2) = some [pInit] ∧
      xOf (jjoin (arrive g1 3) (arrive g1 2)) = some [pInit, pMoved] ∧
      (jjoin (arrive g1 3) (arrive g1 2)).map (JCtx.sat · (JCtx.nInit 3 1)) = some false ∧
      judge g1 none0 = false) ∧
    xOf (arrive g1w 4) = some [pInit] ∧ xOf (arrive g1w 2) = some [pInit] ∧
      xOf (jjoin (arrive g1w 4) (arrive g1w 2)) = some [pInit] ∧
      (jjoin (arrive g1w 4) (arrive g1w 2)).map (JCtx.sat · (JCtx.nInit 3 1)) = some true ∧
      judge g1w none0 = true := by
  and_intros <;> decide +kernel

end Case01

/-! ## S3-HC-02: the exit that crosses the inner loop, then the progress operation -/

section Case02

open Ern.ConcurrencyModel Ern.ControlFlow Ern.ControlFlow.ScopeRefW

/-- O4 of `b` (place 2) into the unit of the inner loop, whose root is in the variable 0. -/
def moveB : SProg (RI KF) :=
  .op (fun e => ⟨.kernel (.transfer 2 (e 0)), rfl⟩) (fun _ => 0) none .trap

/-- An outer loop whose body is the block 1, then the progress operation, which reads `b`, then the
next test, false once the second unit (root 5) has existed. The block registers an action writing
`b` with the filter `f`, then runs an inner loop, whose body creates the unit `t`, moves `b` into
it and leaves by `named 1` with the class `normal`. -/
def progLoop (f : DeferFilter) : SProg (RI KF) :=
  .loop (.seq
    (.block 1 (.seq (.defer f (op KF (.kernel (.write 2 [2]))))
      (.loop (sc KF u1 0 .trap (.seq moveB (.xfer (.named 1) .normal))))))
    (.seq (op KF (.kernel (.read 2 [2])))
      (.ite (fun e => e 0 == 5) (.xfer .brk .normal) .skip)))

/-- **S3-HC-02**, the action skipped before the progress operation (S1 §63, §66, §70, §71;
B2.5–B2.8, B5.6 as encoded by the structured machine on the reference instance). With the filter
`onError`, the transfer of class `normal` closes the inner unit by its O13 and skips the action: `b`
stays `Moved`, and the read of the progress operation, in front of the context before the next test,
is `reject` on the initialization of §66.1 alone. The log is the whole list of operations up to that
refusal. Twin: `HC02_twin`.

The registration is placed in an explicit block, because the loop of the machine has no progress
field: the program tests the operations of the closed suffix, and is not a `continue` of the outer
loop. -/
theorem HC02 :
    ∃ tr cfg, SRun (ops KF) (init KF (progLoop .onError)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.transfer 2 4), .kernel (.free 4 0)] ∧
      (cfg.st.1.view 0).I 2 = .moved ∧ headReq KF cfg = some (.kernel (.read 2 [2])) ∧
      readFails (cfg.st.1.view 0) 2 [2] = [.init] ∧
      (∀ o, (RI KF).reject (.kernel (.read 2 [2])) 0 o cfg.st) ∧
      ∀ {l cfg'}, l.ctx = 0 → ¬ SStep (ops KF) cfg l cfg' := by
  obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := progLoop .onError) (n := 20)
    (v := ([.kernel (.alloc 0 1 u1), .kernel (.transfer 2 4), .kernel (.free 4 0)], .moved,
      some (.kernel (.read 2 [2])), [.init], true))
    (f := fun x => (okReqs KF x.1, (x.2.st.1.view 0).I 2, headReq KF x.2,
      readFails (x.2.st.1.view 0) 2 [2], refRej? KF (.kernel (.read 2 [2])) 0 x.2.st))
    (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hv
  exact ⟨tr, cfg, hr, h₁, h₂, h₃, h₄, (rejected h₃ h₅).1, (rejected h₃ h₅).2⟩

/-- **S3-HC-02**, twin: the same program with the filter `always` (S1 §63, §66, §67, §70, §71; B2.5–
B2.8). The action writes `b` when the block closes, after the O13 of the inner unit, and the read
of the progress operation is accepted. Two turns run, with the fresh roots 4 and 5 for `t`; the test
is then false, the loop is left by `brk` and the context finishes. -/
theorem HC02_twin :
    ∃ tr cfg, SRun (ops KF) (init KF (progLoop .always)) tr cfg ∧
      okReqs KF tr = [.kernel (.alloc 0 1 u1), .kernel (.transfer 2 4), .kernel (.free 4 0),
        .kernel (.write 2 [2]), .kernel (.read 2 [2]), .kernel (.alloc 0 1 u1),
        .kernel (.transfer 2 5), .kernel (.free 5 0), .kernel (.write 2 [2]),
        .kernel (.read 2 [2])] ∧
      isFinished KF cfg = true := by
  obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KF) (p := progLoop .always) (n := 61)
    (v := ([.kernel (.alloc 0 1 u1), .kernel (.transfer 2 4), .kernel (.free 4 0),
      .kernel (.write 2 [2]), .kernel (.read 2 [2]), .kernel (.alloc 0 1 u1),
      .kernel (.transfer 2 5), .kernel (.free 5 0), .kernel (.write 2 [2]),
      .kernel (.read 2 [2])], true))
    (f := fun x => (okReqs KF x.1, isFinished KF x.2)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  exact ⟨tr, cfg, hr, hv.1, hv.2⟩

end Case02

/-! ## S3-HC-03: the same final contents, two orders of end -/

/-- `U` (0, with the leaves `a` 1 and `b` 2), `D` (3) and `z` (4): `a` is written, `t` (3) observes
`z`, `a` is moved into `D`, `b` is written. -/
def n3 : List Op := [.enter [] [lf, pt 0, pt 0, lf, lf], .write 0 [1], .write 2 [4],
  .derive 2 [4] .observe, .transfer 1 3, .write 0 [2]]

/-- The same plan, `b` being also written before `t` is created. -/
def r3 : List Op := [.enter [] [lf, pt 0, pt 0, lf, lf], .write 0 [1], .write 0 [2],
  .write 2 [4], .derive 2 [4] .observe, .transfer 1 3, .write 0 [2]]

/-- **S3-HC-03**, the kernel does not separate the two orders of end (S1 §62, §63, §69). Both plans
end with `a` `Moved`, `b` and `D` `Init`, and the same table of authorities; in each of them the
end of `U` then the release of `t`, and the release of `t` then the end of `U`, are accepted. The
occurrence rank of B3.5.5, which the two plans do not share, is computed by no exploratory module
and is not stated here. -/
theorem HC03 :
    obs n3 = .accepted 6 ∧ obs r3 = .accepted 7 ∧ (st n3).A = (st r3).A ∧
    ((st n3).I 1, (st n3).I 2, (st n3).I 3) = (.moved, .init, .init) ∧
    ((st r3).I 1, (st r3).I 2, (st r3).I 3) = (.moved, .init, .init) ∧
    obs (n3 ++ [.endUse 0, .release 3]) = .accepted 8 ∧
    obs (n3 ++ [.release 3, .endUse 0]) = .accepted 8 ∧
    obs (r3 ++ [.endUse 0, .release 3]) = .accepted 9 ∧
    obs (r3 ++ [.release 3, .endUse 0]) = .accepted 9 := by
  and_intros <;> decide +kernel

/-! ## S3-HC-05: the reservation that still belongs to the caller -/

section Case05

open Ern.ControlFlow.B5 Ern.ControlFlow.B5.W

/-- `x` (0) and `y` (1); `F` holds the reservation `a` (2) on `x`; for the call of `W` it reserves
`y` (3), ends that reservation and acquires `Modify` 4 on `y`; in the frame `G` of `W`, the
reservation `b` (5) on `y`. -/
def p5 : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1], .derive 0 [0] .observe,
  .derive 1 [1] .observe, .release 3, .derive 1 [1] .modify, .enter [4] [],
  .derive 4 [1] .observe]

/-- **S3-HC-05**, two reservations in two activations (S1 §43, §60, §62.2, §72, §73). In `G`, O3 of
`b` is accepted and O3 of `a` is `reject`, before and after O3 of `b`: only `holderRight` fails,
`a` being held by the suspended frame. After the exit of `G`, O3 of `a` is accepted. Back in `F`,
the `Modify` replacement on `x` is `reject` while `a` is active, on the effective mode (§43) and on
exclusivity (§60), and accepted after O3 of `a`.

Limit: the exit of `G` requested while `b` is active is accepted, and it ends `b`: the omission of
the explicit withdrawal of `b` is not a refusal of the kernel. -/
theorem HC05 :
    obs p5 = .accepted 9 ∧ obs (p5 ++ [.release 5]) = .accepted 10 ∧
    obs (p5 ++ [.release 2]) = .stopped 9 .reject ∧ releaseFails (st p5) 2 = [.holderRight] ∧
    obs (p5 ++ [.release 5, .release 2]) = .stopped 10 .reject ∧
    releaseFails (st (p5 ++ [.release 5])) 2 = [.holderRight] ∧
    obs (p5 ++ [.release 5, .exit]) = .accepted 11 ∧
    obs (p5 ++ [.release 5, .exit, .derive 0 [0] .modify]) = .stopped 11 .reject ∧
    deriveFails (st (p5 ++ [.release 5, .exit])) 0 [0] .modify = [.modeOK, .exclusive] ∧
    obs (p5 ++ [.release 5, .exit, .release 2]) = .accepted 12 ∧
    obs (p5 ++ [.release 5, .exit, .release 2, .derive 0 [0] .modify]) = .accepted 13 ∧
    ((st p5).A[5]?).map (·.active) = some true ∧ obs (p5 ++ [.exit]) = .accepted 10 ∧
    ((st (p5 ++ [.exit])).A[5]?).map (·.active) = some false := by
  and_intros <;> decide +kernel

/-- The caller of `F` with the destination of `F` (0: 1, 2) and its result right 1, then `F` with
`x` (3), `y` (4), its result place (5: 6, 7) and the destination of `W` (8: 9, 10). -/
def top5 : List Op := [.enter [] [lf, pt 0, pt 0], .derive 0 [1, 2] .modify,
  .enter [1] [lf, lf, lf, pt 5, pt 5, lf, pt 8, pt 8], .write 2 [3], .write 3 [4]]

/-- The call of `W` by `F` (B4.4.2): reservation 7 on `y`, its end, `Modify` 8 on `y`, result right
9, and the entry of `G`, with its result place (11: 12, 13) and the destination of its callee
(14: 15, 16). -/
def prep5 : List (PStep Nat) := [⟨.derive 3 [4] .observe, .operand 0, []⟩,
  ⟨.release 7, .release 0, []⟩, ⟨.derive 3 [4] .modify, .modify 0, []⟩,
  ⟨.derive 5 [9, 10] .modify, .result, []⟩,
  ⟨.enter [8, 9] [lf, pt 11, pt 11, lf, pt 14, pt 14], .entry, []⟩]

/-- The error edge of `G`: its reservation `b` (12) on `y`, a callee that delivers an error, the
preparation of the error of `G`, the withdrawal, the delivery and the exit. -/
def eG : IEdge where
  act := 1
  protos := [⟨1, [⟨8, [4]⟩]⟩]
  next := 12
  sub := [⟨.derive 11 [15, 16] .modify, .result, []⟩,
    ⟨.enter [13] [lf, pt 17, pt 17], .entry, []⟩, ⟨.write 14 [18, 19], .body, []⟩,
    ⟨.transfer 17 14, .deliver, []⟩, ⟨.exit, .exit, []⟩]
  discr := .read 11 [15]
  extract := [.transfer 16 13]
  prepare := [.write 10 [12]]
  close := [.endUse 14]
  deliver := .transfer 11 8

/-- The error edge of `F` on propagation: its reservation `a` (6) on `x`; its sub-call is the call
of `W`, whose steps are those of the edge of `G`. -/
def eF : IEdge where
  act := 0
  protos := [⟨0, [⟨2, [3]⟩]⟩]
  next := 6
  sub := prep5 ++ AStep.erase (elabEdge eG)
  discr := .read 5 [9]
  extract := [.transfer 10 7]
  prepare := [.write 4 [6]]
  close := [.endUse 8]
  deliver := .transfer 5 0

/-- The kernel operations of an annotated plan. -/
def opsA (p : List AStep) : List Op := p.map fun x => toOp x.st.op

/-- `F` up to the entry of `G`: the reservation `a`, then the call of `W`. -/
def inG : List Op := top5 ++ opsA (acqAll 0 6 eF.protos) ++ prep5.map (toOp ·.op)

/-- **S3-HC-05**, the due withdrawals of two edges (B5.5.1, B5.5.3 as encoded by `dueKeys`,
`edgeWs`, `edgeOrder` and `desigDisc`; S1 §62, §73). Two projections, one per activation. Edge of
`G`: the only due reservation and the only withdrawal is `b` (12), and the kernel accepts the whole
edge; after it `b` is inactive and `a` (6) is still active, held by the frame of `F`. Edge of `F` on
propagation: the only due reservation and the only withdrawal is `a`, and the kernel accepts the
whole edge. The two are linked: the run of the edge of `F` begins with the run of the edge of `G`.

An `IEdge` has one activation: `a` and `b` are not two due withdrawals of one edge. -/
theorem HC05_edges :
    obs inG = .accepted 11 ∧ edgeOrder (elabEdge eG) = true ∧ desigDisc (elabEdge eG) = true ∧
    dueKeys (edgePre (elabEdge eG)) = [⟨1, 1, 0, 12⟩] ∧
    (edgeWs (elabEdge eG)).filterMap wKey = [⟨1, 1, 0, 12⟩] ∧
    obs (inG ++ opsA (elabEdge eG)) = .accepted 24 ∧
    au (inG ++ opsA (elabEdge eG)) 12 = some (some 8, .frame 3, false, [4]) ∧
    au (inG ++ opsA (elabEdge eG)) 6 = some (some 2, .frame 2, true, [3]) ∧
    edgeOrder (elabEdge eF) = true ∧ desigDisc (elabEdge eF) = true ∧
    dueKeys (edgePre (elabEdge eF)) = [⟨0, 0, 0, 6⟩] ∧
    (edgeWs (elabEdge eF)).filterMap wKey = [⟨0, 0, 0, 6⟩] ∧
    obs (top5 ++ opsA (elabEdge eF)) = .accepted 31 ∧
    au (top5 ++ opsA (elabEdge eF)) 6 = some (some 2, .frame 2, false, [3]) ∧
    (top5 ++ opsA (elabEdge eF)).take 24 = inG ++ opsA (elabEdge eG) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩ <;> decide +kernel

/-- The steps of `F` when it handles the error of `W` locally: the read of the discriminant and the
end of the delivered container. -/
def back5 : List AStep := acqAll 0 6 eF.protos ++ eF.sub.map (fun s => ⟨s, .other, .plain⟩) ++
  [tagged .recover .discr (.read 5 [9]), tagged .body .plain (.endUse 8)]

/-- The replacement of `a` in the call that continues: its O3, then the fresh `Modify` on `x`. -/
def repl5 : List AStep :=
  [⟨⟨.release 6, .release 0, []⟩, .ownEnd ⟨0, 0, 0, 6⟩ .replace, .plain⟩,
   ⟨⟨.derive 2 [3] .modify, .modify 0, []⟩, .other, .plain⟩]

/-- **S3-HC-05**, local handling in `F` (S1 §43, §60, §62; B5.3.2, B5.5.1 as encoded by
`desigDisc`).
After the return of `W` with its error handled in `F`, the reservation `a` is still active, `F` is
current and the `Modify` on `x` is `reject`; the designation discipline holds on the plan, whose
only release of `a` is its replacement, and the plan is not an interrupted edge. The check
accepts the labels of a withdrawal and of a replacement for the same O3: nothing is concluded from
the label. -/
theorem HC05_handled :
    obs (top5 ++ opsA back5) = .accepted 26 ∧
    au (top5 ++ opsA back5) 6 = some (some 2, .frame 2, true, [3]) ∧
    (st (top5 ++ opsA back5)).F = [2, 1, 0] ∧
    obs (top5 ++ opsA back5 ++ [.derive 2 [3] .modify]) = .stopped 26 .reject ∧
    desigDisc (back5 ++ repl5) = true ∧ edgeOrder (back5 ++ repl5) = false ∧
    ((back5 ++ repl5).filter fun x => x.st.op = .release 6).length = 1 ∧
    obs (top5 ++ opsA (back5 ++ repl5)) = .accepted 28 ∧
    au (top5 ++ opsA (back5 ++ repl5)) 6 = some (some 2, .frame 2, false, [3]) := by
  and_intros <;> decide +kernel

end Case05

/-! ## S3-HC-06: a pinning effect invisible at the return -/

section Case06

open Ern.ControlFlow Ern.ControlFlow.B6

/-- `X` (0), written. -/
def s6 : List Op := [.enter [] [lf], .write 0 [0]]

/-- The counters after `s6`. -/
def c6 : Ctx := ⟨1, 1, 2⟩

/-- The call in the order of B4.4.2 (reservation 1 on `X`, its end, `Modify` 2, entry), then the
body. -/
def plan6 (body : List (KOp Nat)) : List (PStep Nat) :=
  [⟨.derive 0 [0] .observe, .operand 0, []⟩, ⟨.release 1, .release 0, []⟩,
   ⟨.derive 0 [0] .modify, .modify 0, []⟩, ⟨.enter [2] [], .entry, []⟩] ++
  body.map fun o => ⟨o, .body, []⟩

/-- The script of the call with the body `body`. -/
def run6 (body : List (KOp Nat)) : List Op := s6 ++ (plan6 body).map (toOp ·.op)

/-- The callee reads `X` through its parameter and returns. -/
def reads : List (KOp Nat) := [.read 2 [0], .exit]

/-- The callee reads `X`, pins it, removes the pin and returns. -/
def pins : List (KOp Nat) := [.read 2 [0], .pin 0, .unpin 0, .exit]

/-- **S3-HC-06**, a pin installed and removed inside the callee (S1 §66, §74, §75; B4.3, B6.12,
B6.13).

A: the callee that reads and returns, and the callee that reads, pins `X`, removes the pin and
returns, are both accepted; they leave the same authorities and the same initialization of `X`; only
the list of pinning obligations differs. A pin left in place does not prevent the return either.

B, as encoded by `prefixEffects` and `effOf`: on the plan that contains the entry of the call, the
walk starts from the counters of the state, both bodies have the same list of effects, one read
through the parameter 0, and no pinning step has an effect. This is a limit of the projection:
`Eff` has `read`, `write` and `consume` only. Nothing is concluded on the conformity of a body to
its interface. -/
theorem HC06 :
    (obs (run6 reads) = .accepted 8 ∧ obs (run6 pins) = .accepted 10 ∧
      (st (run6 reads)).A = (st (run6 pins)).A ∧
      (st (run6 reads)).I 0 = .init ∧ (st (run6 pins)).I 0 = .init ∧
      (st (run6 reads)).pins.map (·.active) = [] ∧
      (st (run6 pins)).pins.map (·.active) = [false] ∧
      obs (run6 [.read 2 [0], .pin 0, .exit]) = .accepted 9) ∧
    (obs s6 = .accepted 2 ∧ c6 = ⟨(st s6).A.length, (st s6).P.length, (st s6).nF⟩ ∧
      prefixEffects false c6 (plan6 reads) = [(.param 0, .read)] ∧
      prefixEffects false c6 (plan6 pins) = [(.param 0, .read)]) ∧
    ∀ (c : Ctx) (w : Walk) (p : Nat),
      B6.effOf c w (.pin p) = [] ∧ B6.effOf c w (.unpin p) = [] := by
  refine ⟨?_, ?_, fun c w p => ?_⟩
  · and_intros <;> decide +kernel
  · and_intros <;> decide +kernel
  · unfold B6.effOf; cases w.p0 <;> exact ⟨rfl, rfl⟩

end Case06

/-! ## S3-HC-07: two `parse`, one arena, two live results -/

section Case07

/-- The registry entry of the arena 0 after the script `os`. -/
def arena0 (os : List Op) : Option ArenaEntry := (final kB [] os).arenas[0]?

/-- `A` (0, the arena value), a provider (1), the texts `a` (2) and `b` (3), the destinations
`D1` (4: fields 5 and 6) and `D2` (7: fields 8 and 9); the storage 10 with the leaves `l` (11)
and `r` (12), owned by `A` through O14; `internal` is the root 6 of that storage (O17). -/
def base : List Op := [.enter [] [lf, lf, lf, lf, lf, pt 4, pt 4, lf, pt 7, pt 7],
  .write 1 [1], .write 2 [2], .write 3 [3], .alloc 1 0 [lf, pt 10, pt 10], .write 0 [0],
  .newArena 10 6]

/-- The first call: reservations 7 on `a` and 8 on `A`; end of 8; `Modify` 9 on `A`; result right
10. The callee stores a view 12 of `a`, issues the block 13 on `l`, writes `l`, delivers, exits. -/
def call1 : List Op := [.derive 2 [2] .observe, .derive 0 [0] .observe, .release 8,
  .derive 0 [0] .modify, .derive 4 [5, 6] .modify, .enter [7, 9, 10] [lf, pt 13, pt 13],
  .derive 7 [2] .observe, .store 12 14, .issue 0 [11] 15, .write 13 [11], .transfer 13 4, .exit]

/-- The second call up to the stored view 19: reservations 14 on `b` and 15 on `A`; end of 15;
`Modify` 16 on `A`; result right 17. -/
def pre2 : List Op := [.derive 3 [3] .observe, .derive 0 [0] .observe, .release 15,
  .derive 0 [0] .modify, .derive 5 [8, 9] .modify, .enter [14, 16, 17] [lf, pt 16, pt 16],
  .derive 14 [3] .observe, .store 19 17]

/-- The end of the second call: the block 20 on `r`. -/
def end2 : List Op := [.issue 0 [12] 18, .write 20 [12], .transfer 16 7, .exit]

/-- After the first call. -/
def one : List Op := base ++ call1

/-- Inside the second callee, before its issue. -/
def inTwo : List Op := one ++ pre2

/-- After the second call. -/
def two : List Op := inTwo ++ end2

/-- **S3-HC-07**, two calls, each with its reservation and its replacement on the arena (S1 §36,
§60, §62, §63, §73, §76–§78). Both calls are accepted. After the first one the block 13 covers `l`,
has the origin `internal` and is held by `D1`, and the reservation 8 and the parameter 9 on `A` are
inactive. After the second one the block 20 covers `r` and the block 13 is unchanged. The four
reads, the two ends and the reset are accepted.

`internal` is the root of a storage allocated by O14 with the owner `A`: no check of O8 is credited
for its installation. The scripts have no parser body, no error issue and no `try`; the obligation
of S1 §25 and the presumption of S1 §33 are read on the contract of the call and are not stated. -/
theorem HC07 :
    (arena0 base).map (fun E => (E.storage, E.internal)) = some (10, 6) ∧
    obs base = .accepted 7 ∧ obs one = .accepted 19 ∧
    au one 13 = some (some 6, .place 6, true, [11]) ∧
    au one 12 = some (some 2, .place 5, true, [2]) ∧
    au one 9 = some (some 0, .frame 2, false, [0]) ∧
    au one 8 = some (some 0, .frame 1, false, [0]) ∧
    obs two = .accepted 31 ∧ au two 20 = some (some 6, .place 9, true, [12]) ∧
    au two 13 = some (some 6, .place 6, true, [11]) ∧
    obs (two ++ [.read 12 [2], .read 13 [11], .read 19 [3], .read 20 [12], .endUse 4, .endUse 7,
      .reset 0]) = .accepted 38 := by
  and_intros <;> decide +kernel

/-- **S3-HC-07**, the refusals inside the second callee, after 27 steps (S1 §43, §69, §77, §78).
Issuing `l` again is `fail`: every static condition of O18 holds and `l` is not available (§77.4).
Taking `l`, or the available `r`, as the destination of its own issue is `reject`: the destination
is in the region (§77.2), and `l`, covered by the live block, is moreover not writable. The reset is
`reject` on two fields: the block covers `l` (`noCover`) and its holding leaf keeps an anchor
under `internal` (`noDeps`). The end of `A` is `reject`, and so are a read and a write of `l`
through the block of the first result. Accepted twin: `HC07`, where the second callee issues
`r`. -/
theorem HC07_second_callee :
    obs inTwo = .accepted 27 ∧
    obs (inTwo ++ [.issue 0 [11] 18]) = .stopped 27 .fail ∧
    (arena0 inTwo).map (fun E => (issueFails (st inTwo) E [11] 18, decide (Avail E [11]))) =
      some ([], false) ∧
    obs (inTwo ++ [.issue 0 [11] 11]) = .stopped 27 .reject ∧
    (arena0 inTwo).map (fun E => issueFails (st inTwo) E [11] 11) =
      some [.dstRight, .dstNotIn] ∧
    obs (inTwo ++ [.issue 0 [12] 12]) = .stopped 27 .reject ∧
    (arena0 inTwo).map (fun E => (issueFails (st inTwo) E [12] 12, decide (Avail E [12]))) =
      some ([.dstNotIn], true) ∧
    obs (inTwo ++ [.reset 0]) = .stopped 27 .reject ∧
    (arena0 inTwo).map (resetFails (st inTwo)) = some [.noCover, .noDeps] ∧
    obs (inTwo ++ [.endUse 0]) = .stopped 27 .reject ∧
    obs (inTwo ++ [.read 13 [11]]) = .stopped 27 .reject ∧
    obs (inTwo ++ [.write 13 [11]]) = .stopped 27 .reject := by
  and_intros <;> decide +kernel

/-- **S3-HC-07**, the caller between the two calls (S1 §60, §67, §69, §78). The reset is `reject`
while the block lives, and accepted after the end of `D1`. The write of the text observed by the
view and the end of `A` are `reject`. The write of the leaf of `A` is accepted: it gives no
permission on the blocks. -/
theorem HC07_between :
    obs one = .accepted 19 ∧ obs (one ++ [.reset 0]) = .stopped 19 .reject ∧
    (arena0 one).map (resetFails (st one)) = some [.noCover, .noDeps] ∧
    obs (one ++ [.endUse 4, .reset 0]) = .accepted 21 ∧
    obs (one ++ [.write 2 [2]]) = .stopped 19 .reject ∧
    obs (one ++ [.endUse 0]) = .stopped 19 .reject ∧
    obs (one ++ [.write 0 [0]]) = .accepted 20 := by
  and_intros <;> decide +kernel

/-- The first call, the result also depending on the arena parameter 9 by O5. -/
def call1d : List Op := [.derive 2 [2] .observe, .derive 0 [0] .observe, .release 8,
  .derive 0 [0] .modify, .derive 4 [5, 6] .modify, .enter [7, 9, 10] [lf, pt 13, pt 13],
  .derive 7 [2] .observe, .store 12 14, .issue 0 [11] 15, .write 13 [11], .depend 13 9,
  .transfer 13 4, .exit]

/-- **S3-HC-07**, a dependency on the arena is not an observation of it (S1 §64, §69, §73.4). The
dependency of the first result on the arena parameter is re-anchored on the root of `A` and
carried to `D1`; the second call is still accepted, its preparation included; the end of `A` is
`reject`. -/
theorem HC07_dependency :
    obs (base ++ call1d) = .accepted 20 ∧ (st (base ++ call1d)).D 4 = [0] ∧
    obs (base ++ call1d ++ pre2 ++ end2) = .accepted 32 ∧
    obs (base ++ call1d ++ [.endUse 0]) = .stopped 20 .reject := by
  and_intros <;> decide +kernel

/-- The first call, the first field of the result receiving an observation 13 of `A`, derived from
the parameter 9, in place of the view of `a`. -/
def call1o : List Op := [.derive 2 [2] .observe, .derive 0 [0] .observe, .release 8,
  .derive 0 [0] .modify, .derive 4 [5, 6] .modify, .enter [7, 9, 10] [lf, pt 13, pt 13],
  .issue 0 [11] 15, .write 12 [11], .derive 9 [0] .observe, .store 13 14, .transfer 13 4, .exit]

/-- The reservations of the second call after `call1o`, and the end of the one on `A`. -/
def resv2 : List Op := base ++ call1o ++
  [.derive 3 [3] .observe, .derive 0 [0] .observe, .release 15]

/-- **S3-HC-07**, crossed twin: a kept observation of the arena (S1 §43, §60, §62, §73.4). The
observation 13 is re-anchored on the root of `A` and held by `D1`. The reservations of the second
call coexist with it. After the end of the reservation on `A`, the `Modify` replacement is `reject`
on two fields at once: the covering descendant brings the effective mode down to `Observe`
(`modeOK`), and the observation is outside the chain of the new derivation (`exclusive`). It is
accepted once the observation is released. -/
theorem HC07_kept_observation :
    obs (base ++ call1o) = .accepted 19 ∧
    au (base ++ call1o) 13 = some (some 0, .place 5, true, [0]) ∧
    obs resv2 = .accepted 22 ∧ obs (resv2 ++ [.derive 0 [0] .modify]) = .stopped 22 .reject ∧
    deriveFails (st resv2) 0 [0] .modify = [.modeOK, .exclusive] ∧
    obs (resv2 ++ [.release 13, .derive 0 [0] .modify]) = .accepted 24 := by
  and_intros <;> decide +kernel

end Case07

/-! ## S3-HC-08: the callee moves the owner of the destination -/

section Case08

/-- `X` (0) and a provider (1); the destination `D` (2), not initialized, owned by `X`. The caller
keeps `u` (3) on `D`, reserves `X` (4), ends that reservation, acquires `m` (5) on `X`, then
derives `r` (6) from `u`. -/
def f8 : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1], .alloc 1 0 [lf],
  .derive 2 [2] .modify, .derive 0 [0] .observe, .release 4, .derive 0 [0] .modify,
  .derive 3 [2] .modify]

/-- The callee receives `m` and `r`, with the locals `Y` (3) and `P` (4), `P` written. -/
def g8 : List Op := f8 ++ [.enter [5, 6] [lf, lf], .write 8 [4]]

/-- The callee has moved `X` into `Y`. -/
def mv8 : List Op := g8 ++ [.transfer 0 3]

/-- The same preparation without `u`: `r` (5) is derived from the root of `D` after `m` (4). -/
def d8 : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1], .alloc 1 0 [lf],
  .derive 0 [0] .observe, .release 3, .derive 0 [0] .modify, .derive 2 [2] .modify]

/-- The entry with the reservation 4 on `X` kept in place of `m`. -/
def o8 : List Op := [.enter [] [lf, lf], .write 0 [0], .write 1 [1], .alloc 1 0 [lf],
  .derive 2 [2] .modify, .derive 0 [0] .observe, .derive 3 [2] .modify, .enter [4, 5] [lf, lf],
  .write 7 [4]]

/-- **S3-HC-08**, the destination leaves the frame of the caller with its owner (S1 §63, §72.3,
§73.4; B4.4.2, B4.6.1–B4.6.3).

A: the entry is accepted; the move of `X` into `Y` is accepted, the frame of `D` becomes the frame
of the callee, and both anchor orders hold after it; the final O4 from `P` to `D` is accepted. The
exit is then `reject`, with or without that delivery, on the field `origins` alone: `u` survives
and has no surviving active origin (§73.4). Accepted twins: `HC08_twins`. These two refusals are
those of this script, not a property of every return; the condition of S1 §73.2 on the result is
only partly represented by the model precondition.

B, as encoded by `touchesD`: the step that moves `X` does not touch the destination, while the
delivery does. The test reads the places named by a step and does not follow ownership. -/
theorem HC08 :
    (obs g8 = .accepted 11 ∧ (st g8).pframe 2 = some 1 ∧
      obs mv8 = .accepted 12 ∧ (st mv8).pframe 2 = some 2 ∧
      AnchorOrder (st mv8) ∧ AnchorOrderHeld (st mv8) ∧
      obs (mv8 ++ [.transfer 4 2]) = .accepted 13 ∧
      obs (mv8 ++ [.transfer 4 2, .exit]) = .stopped 13 .reject ∧
      exitFails (st (mv8 ++ [.transfer 4 2])) = [.origins] ∧
      obs (mv8 ++ [.exit]) = .stopped 12 .reject ∧ exitFails (st mv8) = [.origins]) ∧
    Ern.ControlFlow.B5.W.touchesD [2] ⟨⟨.transfer 0 3, .body, []⟩, .other, .plain⟩ = false ∧
    Ern.ControlFlow.B5.W.touchesD [2] ⟨⟨.transfer 4 2, .deliver, []⟩, .other, .deliver⟩ = true := by
  refine ⟨?_, by decide, by decide⟩
  and_intros <;> decide +kernel

/-- **S3-HC-08**, twins (S1 §62, §63, §66, §73). Without the move of `X`: the delivery, the exit,
the read through `u` and O3 of `u` are accepted. With `X` moved back before the delivery: the exit
and the read are accepted. With `X` moved back after the delivery, the kernel accepts them too:
this acceptance is not an admission, B4.6.1 (step 4) leaving no operation between the delivery
and the exit. -/
theorem HC08_twins :
    obs (g8 ++ [.transfer 4 2, .exit, .read 3 [2], .release 3]) = .accepted 15 ∧
    obs (mv8 ++ [.transfer 3 0, .transfer 4 2, .exit, .read 3 [2]]) = .accepted 16 ∧
    obs (mv8 ++ [.transfer 4 2, .transfer 3 0, .exit, .read 3 [2]]) = .accepted 16 := by
  and_intros <;> decide +kernel

/-- **S3-HC-08**, two branches stopped earlier (S1 §60, §63.1, §72.3). Without `u`, the derivation
of `r` from the root of `D` after `m` is accepted and the entry is `reject`. With the reservation on
`X` kept in place of `m`, a mutation of the order of B4.4.2, the entry is accepted and the move of
`X` is `reject`. Neither branch reaches a delivery. -/
theorem HC08_earlier :
    obs d8 = .accepted 8 ∧ obs (d8 ++ [.enter [4, 5] [lf, lf]]) = .stopped 8 .reject ∧
    obs o8 = .accepted 9 ∧ obs (o8 ++ [.transfer 0 3]) = .stopped 9 .reject := by
  and_intros <;> decide +kernel

end Case08

/-! ## S3-HC-09: the duty kept two activations below -/

section Case09

open Ern.ControlFlow.B6

/-- The client with `ignored` (0: discriminant 1, `FErr` 2 with its discriminant 3 and its charge 4)
and a local (5); the intermediate `W` with the resource `R` (6), the environment of the closure
(7: 8), the destination of its result (9: 10, 11) and its own result place (12: 13, 14: 15, 16). -/
def top9 : List Op := [.enter [] [lf, pt 0, pt 0, pt 2, pt 2, lf], .derive 0 [1, 3, 4] .modify,
  .enter [2] [lf, lf, pt 7, lf, pt 9, pt 9, lf, pt 12, pt 12, pt 14, pt 14], .write 3 [6]]

/-- The error edge: `R` is captured by move, installed in the receiver (17: 18), moved into the
charge of the error of the closure (19: 20, 21), delivered to `W`, injected in the charge of the
variant of `FErr`, and delivered with the whole result into `ignored`. -/
def s9 : List Op := [.transfer 6 8, .derive 4 [8] .observe, .release 7, .derive 4 [8] .modify,
  .derive 5 [10, 11] .modify, .enter [8, 9] [lf, pt 17, lf, pt 19, pt 19], .transfer 7 17,
  .write 11 [20], .transfer 18 21, .transfer 19 9, .exit, .read 5 [10], .transfer 11 16,
  .write 6 [13, 15], .endUse 9, .transfer 12 0, .exit]

/-- The events of `s9`, each transfer with its correspondence of places. -/
def ev9 : List DEv := [.op (.transfer 6 8) [(6, 8)], .op (.derive 4 [8] .observe) [],
  .op (.release 7) [], .op (.derive 4 [8] .modify) [], .op (.derive 5 [10, 11] .modify) [],
  .op (.enter [8, 9] [lf, pt 17, lf, pt 19, pt 19]) [], .op (.transfer 7 17) [(7, 17), (8, 18)],
  .op (.write 11 [20]) [], .op (.transfer 18 21) [(18, 21)],
  .op (.transfer 19 9) [(19, 9), (20, 10), (21, 11)], .op .exit [], .op (.read 5 [10]) [],
  .op (.transfer 11 16) [(11, 16)], .op (.write 6 [13, 15]) [], .op (.endUse 9) [],
  .op (.transfer 12 0) [(12, 0), (13, 1), (14, 2), (15, 3), (16, 4)], .op .exit []]

/-- The client matches the result: it reads both discriminants, extracts `R` into its local, and
passes it by value to its terminator, which reads it and ends. -/
def m9 : List Op := [.read 0 [1], .read 0 [3], .transfer 4 5, .derive 1 [5] .observe, .release 12,
  .derive 1 [5] .modify, .enter [13] [lf], .transfer 5 22, .read 14 [22], .exit]

/-- The events of `m9`, with the discharge of the duty 1 at the step of the terminator. -/
def em9 : List DEv := [.op (.read 0 [1]) [], .op (.read 0 [3]) [], .op (.transfer 4 5) [(4, 5)],
  .op (.derive 1 [5] .observe) [], .op (.release 12) [], .op (.derive 1 [5] .modify) [],
  .op (.enter [13] [lf]) [], .op (.transfer 5 22) [(5, 22)], .op (.read 14 [22]) [],
  .discharge 1, .op .exit []]

/-- The kernel operations of a run of events. -/
def opsD (evs : List DEv) : List Op := (kopsD evs).map toOp

/-- The correspondence of S1 §63.2 for a transfer of `a` to `b`: each part of `a` with its image. -/
def corrAt (s : S3) (a b : Nat) : List (Nat × Nat) :=
  (List.range s.P.length).filterMap fun r =>
    if partOf s.P r a then (corr s.P a b r).map (r, ·) else none

/-- Before each transfer of the run, after `pre`, the correspondence supplied with it is that of
S1 §63.2. -/
def corrOK (pre : List Op) (evs : List DEv) : Bool :=
  (List.range evs.length).all fun i => match evs[i]? with
    | some (.op (.transfer a b) c) => decide (c = corrAt (st (pre ++ opsD (evs.take i))) a b)
    | _ => true

/-- The places usable before the exit requested after `os`, and not after it (S1 §73). -/
def dying (os : List Op) : List Nat :=
  (List.range (st os).P.length).filter fun q =>
    decide ((st os).Usable q ∧ ¬ (st (os ++ [.exit])).Usable q)

/-- **S3-HC-09**, the same duty after the injection (S1 §63, §66, §67, §69, §73; B3.7.3, B5.1.4,
B5.6.4, B6.8).

A: the script with three activations is accepted, and so is the exit of the client, which ends
`ignored`: the kernel sees no duty.

B, as encoded by `dutyRun`, `retAlt` and `noAbandon`, from the only row (1, `R`): the events have
the operations of the script, and before each transfer the supplied correspondence is that of its
parts, the charge of the injection included. After each transfer the duty has one location: the
captured leaf 8, the receiver leaf 18, the charge 21 of the error, the delivered charge 11, the
charge 16 of the variant of `FErr`, the charge 4 of `ignored`. At the return of the closure nothing
is left on the receiver and the duty is in the charge. Nothing is discharged. When the client exits,
`ignored` and its charge are among the places that end, and `noAbandon` is false.

`follow` keeps a place when its correspondence is missing: without the check of the correspondences
the row would prove nothing. `EndAdmissible` is not represented. -/
theorem HC09 :
    obs top9 = .accepted 4 ∧ obs (top9 ++ s9) = .accepted 21 ∧
    obs (top9 ++ s9 ++ [.exit]) = .accepted 22 ∧
    opsD ev9 = s9 ∧ corrOK top9 ev9 = true ∧
    [1, 7, 9, 10, 13, 16].map (fun n => dutyRun [(1, 6)] (ev9.take n)) =
      [[(1, 8)], [(1, 18)], [(1, 21)], [(1, 11)], [(1, 16)], [(1, 4)]] ∧
    retAlt [(1, 6)] (ev9.take 11) [17, 18] [11] = ⟨[], [1], []⟩ ∧
    dutyRun [(1, 6)] ev9 = [(1, 4)] ∧ dischargedBy ev9 = [] ∧
    dying (top9 ++ s9) = [0, 1, 2, 3, 4, 5] ∧
    noAbandon [(1, 6)] ev9 (dying (top9 ++ s9)) = false := by
  refine ⟨?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **S3-HC-09**, twin: the client matches the error, extracts `R` and gives it to its terminator
(S1 §63, §66, §73; B5.6.4, B6.8 as encoded by `dutyRun` and `noAbandon`). The script and the exit of
the client are accepted; the correspondences are those of the transfers; the duty reaches the
parameter of the terminator, where it is discharged, exactly once in the whole run; no row is left,
and `noAbandon` is true on the same places that end. That the step of the terminator discharges the
duty is a contract supplied by this test. -/
theorem HC09_twin :
    obs (top9 ++ s9 ++ m9) = .accepted 31 ∧ obs (top9 ++ s9 ++ m9 ++ [.exit]) = .accepted 32 ∧
    opsD (ev9 ++ em9) = s9 ++ m9 ∧ corrOK top9 (ev9 ++ em9) = true ∧
    dutyRun [(1, 6)] (ev9 ++ em9.take 8) = [(1, 22)] ∧ dischargedBy (ev9 ++ em9) = [1] ∧
    dutyRun [(1, 6)] (ev9 ++ em9) = [] ∧
    dying (top9 ++ s9 ++ m9) = [0, 1, 2, 3, 4, 5] ∧
    noAbandon [(1, 6)] (ev9 ++ em9) (dying (top9 ++ s9 ++ m9)) = true := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Case09

/-! ## S3-HC-10: two ways of surviving a consumed capture -/

section Case10

/-- `X` (0), `H` (1), `K` (2), `D` (3: view 4, diagnostic 5), `E` (6); `h` (5) observes `X` and is
stored in `H`; `e` (6), derived from `h`, is stored in `E`. The caller reserves `E` (7), ends that
reservation, acquires `mE` (8) on `E`, then derives `r` (9) on `D`. The callee moves `E` into its
local 7, stores the view (12) derived from `e` in `P.view` (9), writes `P.diag` (10), makes it
depend on `e` (O5), delivers `P` (8) into `D` and exits. -/
def g10 : List Op := [.enter [] [lf, lf, lf, lf, pt 3, pt 3, lf], .write 0 [0],
  .derive 0 [0] .observe, .store 5 1, .derive 5 [0] .observe, .store 6 6,
  .derive 4 [6] .observe, .release 7, .derive 4 [6] .modify, .derive 3 [4, 5] .modify,
  .enter [8, 9] [lf, lf, pt 8, pt 8], .transfer 6 7, .derive 6 [0] .observe, .store 12 9,
  .write 11 [10], .depend 10 6, .transfer 8 3, .exit]

/-- `H` is then moved into `K` and the view is read. -/
def k10 : List Op := g10 ++ [.transfer 1 2, .read 12 [0]]

/-- **S3-HC-10**, two obstacles on the re-anchored origin (S1 §62.3, §62.4, §63, §64, §69, §73.4).
After the exit the view has the origin `h`, not the root of `X`, and the diagnostic is anchored on
`h`. After the move of `H` into `K` and a read through the view, O3 of `h` is `reject` in three
states: nothing else has changed, where the active view (`noActiveDesc`, §62.3) and the anchor of
the diagnostic (`anchors`, §62.4) fail together; the view alone released, where only `anchors`
fails; the diagnostic alone ended, where only `noActiveDesc` fails. Twin: O3 of the view, end of the
diagnostic, O3 of `h` are accepted; ending the view field in between changes nothing. The
delivery of this pair shows nothing on other captures. -/
theorem HC10 :
    obs g10 = .accepted 18 ∧ au g10 12 = some (some 5, .place 4, true, [0]) ∧
    (st g10).D 5 = [5] ∧ obs k10 = .accepted 20 ∧
    au k10 5 = some (some 0, .place 2, true, [0]) ∧
    obs (k10 ++ [.release 5]) = .stopped 20 .reject ∧
    releaseFails (st k10) 5 = [.noActiveDesc, .anchors] ∧
    obs (k10 ++ [.release 12]) = .accepted 21 ∧
    obs (k10 ++ [.release 12, .release 5]) = .stopped 21 .reject ∧
    releaseFails (st (k10 ++ [.release 12])) 5 = [.anchors] ∧
    obs (k10 ++ [.endUse 5]) = .accepted 21 ∧
    obs (k10 ++ [.endUse 5, .release 5]) = .stopped 21 .reject ∧
    releaseFails (st (k10 ++ [.endUse 5])) 5 = [.noActiveDesc] ∧
    obs (k10 ++ [.release 12, .endUse 5, .release 5]) = .accepted 23 ∧
    obs (k10 ++ [.release 12, .endUse 4, .endUse 5, .release 5]) = .accepted 24 := by
  and_intros <;> decide +kernel

end Case10

end Ern.Corpus.S3HC
