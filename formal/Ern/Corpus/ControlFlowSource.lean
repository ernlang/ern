import Ern.ControlFlow.Structured
import Ern.Corpus.ControlFlowDefer

/-!
# Control flow corpus: programs of structured constructions (test module)

The shared setup of the witnesses on elaborated source constructions: abbreviations of the source, the program of
a construction, and a schedule that follows it up to the first request that is not ready.

The entry frame has five places of one leaf. The names 0, 1 and 2 designate the places 0, 2 and 4; no name
designates the places 1 and 3, which own the automatic units. The place 0 is the provider. The place 5 is the
root of the first unit.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The setup -/

/-- The read of a name, a scalar, its write through a name, the end of a name, and the test of zero. -/
abbrev rd (x : Nat) : Src Θ₂ := .op .readV (.cons 0 (.name x) .nil)
abbrev sc (v : Nat) : Src Θ₂ := .value (some 1) (.data [v])
abbrev wrS (x : Nat) (s : Src Θ₂) : Src Θ₂ := .op .write (.cons 0 (.name x) (.cons 1 s .nil))
abbrev wr (x v : Nat) : Src Θ₂ := wrS x (sc v)
abbrev fin (x : Nat) : Src Θ₂ := .op .endV (.cons 0 (.name x) .nil)
abbrev zero (s : Src Θ₂) : Src Θ₂ := .pure .isZero [0] (.cons 0 s .nil)

/-- An evaluation in a region without storage. -/
abbrev ev (s : Src Θ₂) : Stmt Θ₂ := .leaf { id := 70 } s

/-- A scope or region with a unit of one leaf, owned by the place `own`, whose part is `x`. -/
abbrev room (i own x : Nat) (ends : List ((Departure × Pos) × EndOp) := []) : Layout :=
  { id := i, unit := some ⟨.lit (.desig 0 0), .lit (.desig own own), [(none, 0)], [(x, 0)]⟩, ends := ends }

/-- The read of a name, whose value is discarded. -/
abbrev use (x : Nat) : Stmt Θ₂ := .seq (ev (rd x)) .nop

abbrev brk (ℓ : Nat) : Stmt Θ₂ := .jump { brk := true, loop := ℓ }
abbrev cont (ℓ : Nat) : Stmt Θ₂ := .jump { brk := false, loop := ℓ }

/-- The construction is accepted at the start of an invocation, with the names 0, 1 and 2. -/
abbrev accepted (c : Stmt Θ₂) : Bool := (c.elab (X := WX) [] none [0, 1, 2]).isSome

/-- Its plan. -/
def planOfStmt (c : Stmt Θ₂) : Plan Θ₂ WX := ((c.elab [] none [0, 1, 2]).map (·.1)).getD .trap

/-- The observation that the state gives to the request of context 0, for an ordinary read. -/
def seen (P : Program Θ₂ WX) (σ : Config (Ctl Θ₂ WX)) : Obs := match (σ.Q 0).bind (request P) with
  | some (.core (.readV _ p)) => .content ((region σ.st.S p).filterMap σ.st.V)
  | _ => .none

/-- A schedule of context 0 alone, up to the first transition that is not ready or to `n` transitions. It only
proposes a schedule, which `Runs` checks; reaching `n` claims nothing. -/
def follow (P : Program Θ₂ WX) : Nat → Config (Ctl Θ₂ WX) → List (Nat × Obs)
  | 0, _ => []
  | n + 1, σ =>
    let o := match (σ.Q 0).bind tauStep with | some _ => .none | none => seen P σ
    if Ready P .typed 0 o σ then (0, o) :: follow P n (advance P 0 o σ).2 else []

/-- The program of a construction, its start, its schedule, its history and the configuration it reaches. -/
abbrev progOf (c : Stmt Θ₂) : Program Θ₂ WX := frame 5 (planOfStmt c)
abbrev startOf (c : Stmt Θ₂) : Config (Ctl Θ₂ WX) := start 5 (planOfStmt c)
def sched (c : Stmt Θ₂) (n : Nat := 400) : List (Nat × Obs) := follow (progOf c) n (startOf c)
abbrev past (c : Stmt Θ₂) : List (Config (Ctl Θ₂ WX) × Act Θ₂ WX) := trace (progOf c) (startOf c) (sched c)
abbrev last (c : Stmt Θ₂) : Config (Ctl Θ₂ WX) := after (progOf c) (startOf c) (sched c)

/-- The construction is accepted, its schedule is a prefix of an execution on both machines, and its requests are
`ts`, in this order. -/
def Shows (c : Stmt Θ₂) (ts : List Tag) : Prop :=
  accepted c = true ∧ (∀ m ∈ [Mach.typed, .raw], Runs (progOf c) m (startOf c) (sched c)) ∧ tags (past c) = ts

instance (c : Stmt Θ₂) (ts : List Tag) : Decidable (Shows c ts) := by unfold Shows; infer_instance

/-- The schedule stops at the request of an ordinary read of the place `p` through the authority `a`, which meets
every condition but the initialization of the leaves: it is rejected and pending (S1 §66.1; B1.2). -/
def Unread (c : Stmt Θ₂) (a p : Nat) : Prop :=
  Heads (progOf c) (last c) (.readV a p) ∧ OnlyInitFails (Θ := Θ₂) 0 a p (last c).st ∧
    Pending (progOf c) wExt (last c) 0 .reject

theorem unread_of {c : Stmt Θ₂} {a p : Nat} (h : Heads (progOf c) (last c) (.readV a p))
    (hL : (last c).st.L = ⟨[], []⟩) (hc : (∀ l ∈ region (last c).st.S p,
      LeafOfUsable ((last c).st.S.view 0) l ∧ effective ((last c).st.S.view 0) a l ≠ none ∧
        DepsValid ((last c).st.S.view 0) l) ∧ ((last c).st.S.view 0).ExercisableAt a .observe ∧
      (last c).st.S.flat.Usable p ∧ ExclusiveOK (Θ := Θ₂) (last c).st.S 0 a (region (last c).st.S p) ∧
      ∃ l ∈ region (last c).st.S p, (last c).st.S.I l = .uninit) : Unread c a p := by
  have hi := onlyInit_of_check hL hc
  refine ⟨h, hi, reject_of h fun hk => ?_⟩
  obtain ⟨l, hm, hu⟩ := hi.uninit
  have := hk.init l hm
  rw [show ((last c).st.S.view 0).I l = (last c).st.S.I l from rfl, hu] at this
  cases this

/-- The names bound along a history in the control of context 0. -/
def everBound (h : List (Config (Ctl Θ₂ WX) × Act Θ₂ WX)) (x : Nat) : Bool :=
  h.any fun p => ((p.1.Q 0).bind (·.env (nameVar x))).isSome

end Ern.Corpus.ControlFlow
