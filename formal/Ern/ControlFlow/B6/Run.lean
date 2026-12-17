import Ern.ControlFlow.B6.Adapter
import Ern.ControlFlow.B4.PlanWitnesses

/-!
# B6 — executable trace reader (B6.3.4; B4.10; S1 §58)

Witness-side twin of the adapter: it runs a symbolic plan on the corpus executor, instantiating
each step by the table of the creations read on the states reached, and keeps the first refused
request with its role and verdict. It never filters a refusal and never supplies a verdict to a
check: it records the projected facts of the states (`View`), which the pure checks read.

* `view`: the projection of a kernel state on the facts the checks read (S1 §38, §41, §42, §64).
* `runS`, `strace`: the trace of a symbolic plan from a library state.
* `lstep_kop`: an `ok` step of the executor on a plan operation is an accepted kernel step.
* `runS_srun`: the accepted prefix of a trace is a run `SRun` of the adapter, so the general
  statements of resolution exactness apply to every executed trace.

This module reads the corpus executor (`Ern.Corpus.Runner`); no elaborator, discipline or pure
check imports it.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus
open Ern.ControlFlow.B4 (KOp KMode PStep)
open Ern.ControlFlow.B4.PW (toOp)
open Ern.ControlFlow.B5 (kop)

/-- The requested mode of a kernel mode. -/
def kmode : Mode → KMode
  | .observe => .observe
  | .modify => .modify

/-- The projection of a holder. -/
def hview : Holder → HV
  | .frame f => .frame f
  | .place p => .place p

/-- The projection of an initialization state. -/
def iview : InitSt → IV
  | .uninit => .uninit
  | .init => .init
  | .moved => .moved

/-- **The projection of a kernel state** (S1 §38, §39, §41, §42, §64): the current frame, the
frame stack, for each authority its activity, holder, own mode, origin and footprint, for each
place its initialization state, its anchors and its leaves. -/
def view (s : S3) : View :=
  ⟨s.top, s.F, s.A.map fun y => ⟨y.active, hview y.holder, kmode y.mode, y.origin, y.footprint⟩,
   (List.range s.P.length).map fun l => iview (s.I l),
   (List.range s.P.length).map s.D,
   (List.range s.P.length).map (footprint s.P)⟩

section
variable (k : K) [∀ r r', Decidable (k.DeclaredDisjoint r r')] [DecidablePred k.SharedMutable]
  [DecidablePred k.Pinned] [DecidablePred k.ExternalDone] [DecidablePred k.Deallocable]
  [∀ p a, Decidable (k.FreeCompat p a)] [∀ p ls s, Decidable (k.Satisfiable p ls s)]

/-- **The trace of a symbolic plan** (B6.3.4; S1 §58): each step instantiated by the table of the
creations of the executed prefix, run by the executor; an accepted step adds its creations, read
on the states, to the table; the first refused request is kept, instantiated, with its role and
verdict; a step whose references do not resolve stops the trace. -/
def runS (t : Tbl) (L : LState) : List SStep → List (PStep Nat × SRole × View) × Stop × Tbl × LState
  | [] => ([], .done, t, L)
  | x :: xs =>
    match x.inst t with
    | none => ([], .unresolved x, t, L)
    | some st =>
      match lstep k L (toOp st.op) with
      | .ok L' =>
        let r := runS (t ++ [made L.kern L'.kern]) L' xs
        ((st, x.role, view L'.kern) :: r.1, r.2)
      | .reject => ([], .refused st x.role .reject, t, L)
      | .fail => ([], .refused st x.role .fail, t, L)

/-- The projected trace of a symbolic plan from a library state, with an empty table. -/
def strace (L : LState) (p : List SStep) : STrace :=
  let r := runS k [] L p
  ⟨view L.kern, r.1, r.2.1⟩

/-- An `ok` step of the executor on a plan operation is an accepted kernel step (S1 §58). -/
theorem lstep_kop {L L' : LState} (o : KOp Nat) (h : lstep k L (toOp o) = .ok L') :
    (kop o).Step k L.kern (.ok L'.kern) := by
  have := lstep_sound (k := k) L (toOp o)
  rw [h] at this
  cases o <;> exact this.1

/-- **The accepted prefix of a trace is a run of the adapter** (B6.3.4): there is a prefix of the
plan, as long as the accepted steps, that `SRun` relates from the starting table and state to the
final table and state of the trace. -/
theorem runS_srun (t : Tbl) (L : LState) (p : List SStep) :
    ∃ q, q <+: p ∧ q.length = (runS k t L p).1.length ∧
      SRun k t L.kern q (runS k t L p).2.2.1 (runS k t L p).2.2.2.kern := by
  induction p generalizing t L with
  | nil => exact ⟨[], List.nil_prefix, rfl, .nil _ _⟩
  | cons x xs ih =>
    simp only [runS]
    split
    · exact ⟨[], List.nil_prefix, rfl, .nil _ _⟩
    · rename_i st hst
      split
      · rename_i L' hL
        obtain ⟨q, hq, hl, hr⟩ := ih (t ++ [made L.kern L'.kern]) L'
        exact ⟨x :: q, List.cons_prefix_cons.2 ⟨rfl, hq⟩, by simp [hl],
          .cons st hst (lstep_kop k st.op hL) hr⟩
      · exact ⟨[], List.nil_prefix, rfl, .nil _ _⟩
      · exact ⟨[], List.nil_prefix, rfl, .nil _ _⟩

end

/-- The number of accepted steps and the stop of a trace. -/
def STrace.verdict (t : STrace) : Nat × Stop := (t.steps.length, t.stop)

/-- The trace of a plan on the contract `kB` of the witnesses of block B2, from a library state
reached by the hand-written prefix `pre` (S1 §47); `none` if the prefix is refused. -/
def stB (pre : List Op) (p : List SStep) : Option STrace :=
  (lrun Ern.ControlFlow.B2.Lot14.kB (LState.init []) pre).map fun L =>
    strace Ern.ControlFlow.B2.Lot14.kB L p

end Ern.ControlFlow.B6
