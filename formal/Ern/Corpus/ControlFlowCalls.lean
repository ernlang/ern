import Ern.Corpus.ControlFlowBase
import Ern.Corpus.ControlFlowForce
import Ern.ControlFlow.Invocations

/-!
# Control flow corpus: calls (test module)

The programs with functions of the witnesses (B4.4–B4.6), with the contracts `wΘ` and no extension head, and their first
executions on both machines:

* `reach_plain`, a call without result: no place of a result, no destination, no O4 of delivery;
* `reach_result`, a call with a result: a parameter that observes, one moved and one copied, given by name in another order than
  that of the parameters; the delivery is the last O4 of the callee, and its O7 is the next request;
* `reach_deep`, a function that calls itself until a value read in a shared place is null: one frame for each activation, each
  with its own places, and the return of each to its caller.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Programs with functions -/

/-- The contracts of these witnesses, and their plans. -/
abbrev Θc : Contracts := wΘ []
abbrev PlanC := Plan Θc Empty
abbrev FuncC := Func Θc Empty

/-- An operation followed by nothing else. -/
abbrev op1 (h : Head Θc Empty) (x : Option Nat := none) : PlanC := .op h x .skip .skip

/-- Plans in sequence. -/
def seqs : List PlanC → PlanC
  | [] => .skip
  | [p] => p
  | p :: l => .seq p (seqs l)

/-- The shape of one leaf, and the number `n` as an operand. -/
abbrev leaf1 : UnitShape := [(none, 0)]
abbrev num (n : Nat) : Opd := .lit (.data [n])

/-- The program whose entry `p` runs in a frame with `k` places, bound to the names `0` to `k - 1`, with the functions `fs`. -/
def calling (k : Nat) (fs : List FuncC) (p : PlanC) : Program Θc Empty where
  statics := []
  initV := fun _ => none
  locals := List.replicate k (none, 0)
  entryEnv := fun n => if n < k then some (.desig n n) else none
  entry := p
  funs := fs

theorem calling_init (k : Nat) (fs : List FuncC) (p : PlanC) : InitContract (calling k fs p) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (Nat.zero_le l))⟩
  valid _ _ h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-! ## Executions -/

/-- The content that the next request of context 0 observes, if it reads one: that of `V`. -/
def seeing (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Obs := match σ.Q 0 with
  | none => .none
  | some q => match tauStep q, request P q with
    | none, some (.core (.readV _ p)) | none, some (.core (.follow _ p _)) => .content ((region σ.st.S p).map fun l => (σ.st.V l).getD 0)
    | _, _ => .none

/-- The schedule of `n` transitions of context 0 alone. -/
def alone (P : Program Θc Empty) : Nat → Config (Ctl Θc Empty) → List (Nat × Obs)
  | 0, _ => []
  | n + 1, σ => (0, seeing P σ) :: alone P n (advance P 0 (seeing P σ) σ).2

/-- The configuration after `n` transitions of context 0 alone from the start. -/
abbrev reach (P : Program Θc Empty) (n : Nat) : Config (Ctl Θc Empty) := after P P.init (alone P n P.init)

/-- A readable form of the requests: the authorities and the places that they name. -/
inductive Mark where
  | enter (ps : List Nat) (n : Nat)
  | exit
  | read (a p : Nat)
  | write (a p : Nat) (vs : List Nat)
  | derive (a p : Nat) (m : Mode)
  | release (a : Nat)
  | move (a p b q : Nat)
  | stop
  | other
deriving DecidableEq, Repr

/-- The form of a request. -/
def markOf : Demand Θc → Mark
  | .bootEnter ps ls => .enter ps ls.length
  | .enter ps s => .enter ps s.length
  | .bootExit | .exit => .exit
  | .readV a p | .follow a p _ => .read a p
  | .write a p vs => .write a p vs
  | .derive a p m => .derive a p m
  | .release a => .release a
  | .transfer a p b q => .move a p b q
  | _ => .other

/-- The operations performed by a history, in order. -/
def marks (h : List (Config (Ctl Θc Empty) × Act Θc Empty)) : List Mark := h.filterMap fun p => match p.2 with
  | .op _ (.core d) _ _ _ => some (markOf d)
  | .trap _ => some .stop
  | _ => none

/-- The operations of `n` transitions of context 0 alone from the start. -/
abbrev done (P : Program Θc Empty) (n : Nat) : List Mark := marks (trace P P.init (alone P n P.init))

/-- `n` transitions of context 0 alone in one pass, if each is ready: the operations performed, the last one first, before
those of `l`, and the last configuration. The state is evaluated after each transition (`Force`). -/
def play (P : Program Θc Empty) (m : Mach) : Nat → Config (Ctl Θc Empty) → List Mark → Option (List Mark × Config (Ctl Θc Empty))
  | 0, σ, l => some (l, σ)
  | n + 1, σ, l =>
    if Ready P m 0 (seeing P σ) σ then
      force (advance P 0 (seeing P σ) σ).2.st fun st =>
        play P m n ⟨(advance P 0 (seeing P σ) σ).2.Q, st⟩ (marks [(σ, (advance P 0 (seeing P σ) σ).1)] ++ l)
    else none

/-- One pass gives the execution, its operations and its last configuration. -/
theorem play_spec {P : Program Θc Empty} {m : Mach} : ∀ {n : Nat} {σ σ' : Config (Ctl Θc Empty)} {l l' : List Mark},
    play P m n σ l = some (l', σ') → Runs P m σ (alone P n σ) ∧ l'.reverse = l.reverse ++ marks (trace P σ (alone P n σ)) ∧
      after P σ (alone P n σ) = σ'
  | 0, σ, σ', l, l', h => by cases h; exact ⟨trivial, by simp [alone, trace, marks], rfl⟩
  | n + 1, σ, σ', l, l', h => by
    unfold play at h
    split at h
    · rename_i hr
      rw [Force.eq] at h
      obtain ⟨h₁, h₂, h₃⟩ := play_spec h
      refine ⟨⟨hr, h₁⟩, ?_, h₃⟩
      have hm : (marks [(σ, (advance P 0 (seeing P σ) σ).1)]).reverse = marks [(σ, (advance P 0 (seeing P σ) σ).1)] := by
        unfold marks; simp only [List.filterMap_cons, List.filterMap_nil]; split <;> rfl
      rw [h₂, List.reverse_append, hm, List.append_assoc]
      congr 1
      show _ = marks ((σ, _) :: trace P _ _)
      unfold marks
      rw [← List.filterMap_append]; rfl
    · cases h

/-- The witness of an execution (B1.1.7): `n` transitions of context 0 alone, from the start of `P`, are transitions of the machine
`m`; their operations are `l`, in order; and the last configuration satisfies `φ`. -/
def Shown (P : Program Θc Empty) (m : Mach) (n : Nat) (l : List Mark) (φ : Config (Ctl Θc Empty) → Prop) : Prop :=
  Runs P m P.init (alone P n P.init) ∧ done P n = l ∧ φ (reach P n)

/-- One pass decides it. -/
theorem shown {P : Program Θc Empty} {m : Mach} {n : Nat} {l : List Mark} {φ : Config (Ctl Θc Empty) → Prop} [DecidablePred φ]
    (h : (play P m n P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Shown P m n l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := play_spec h₁
  simp only [Prod.mk.injEq] at h₂
  refine ⟨h₃, ?_, by rw [reach, h₅]; exact of_decide_eq_true h₂.2⟩
  rw [← h₂.1, h₄]; rfl

/-- The value of a name of the current activation of context 0. -/
def seen (σ : Config (Ctl Θc Empty)) (x : Nat) : Option LVal := (σ.Q 0).bind (·.env x)

/-- The phase, the stack and the number of open calls of context 0. -/
def place0 (σ : Config (Ctl Θc Empty)) : Option (Phase × List Nat × Nat) :=
  (σ.Q 0).map fun q => (q.phase, σ.st.S.stk 0, q.depth)

/-! ## A call without result -/

/-- Writes 9 in the place that it is given to modify. -/
def fill : FuncC where
  name := 1
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := op1 (.write (.var 10) (num 9))

theorem fill_formed : fill.Formed := by decide

/-- Calls `fill` on the place `0`, then reads this place. -/
def plainCall : Program Θc Empty := calling 1 [fill] <| seqs
  [op1 (.derive (.var 0) .modify) (some 20), .call { fn := 1, args := [(0, .var 20)] }, op1 (.readV (.var 0)) (some 21)]

/-- B4.6.1, without result: the entry reborrows, and its O6 yields the authority 1; the callee initializes its provider, writes
through its parameter, and its O7 is its last request. There is neither O4 nor destination. The caller resumes with its
names, and reads what the callee has written. -/
theorem reach_plain (m : Mach) : Shown plainCall m 21
    [.enter [] 1, .derive 0 0 .modify, .enter [1] 1, .write 2 1 [0], .write 1 0 [9], .exit, .read 0 0, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) ∧ seen σ 21 = some (.data [9]) := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A call with a result -/

/-- Reads its three parameters, prepares its result from the moved one, and returns: `trap` is not reached. -/
def pick3 : FuncC where
  name := 2
  sig := { params := [⟨.observe, leaf1⟩, ⟨.move, leaf1⟩, ⟨.copy, leaf1⟩], result := some leaf1 }
  schema := { params := [10, 11, 12], result := 13, ret := 5 }
  body := seqs [op1 (.readV (.var 10)) (some 20), op1 (.readV (.var 11)) (some 21), op1 (.readV (.var 12)) (some 22),
    op1 (.write (.var 13) (.var 21)), .exit 5 none, .trap]

theorem pick3_formed : pick3.Formed := by decide

/-- Calls `pick3` with its operands given by name, the parameters 1, 2 then 0, and reads the result in the place `2`. -/
def resultCall : Program Θc Empty := calling 3 [pick3] <| seqs
  [op1 (.write (.var 0) (num 3)), op1 (.write (.var 1) (num 4)), op1 (.derive (.var 1) .modify) (some 21),
   op1 (.derive (.var 0) .observe) (some 20), op1 (.derive (.var 2) .modify) (some 22),
   .call { fn := 2, args := [(1, .var 21), (2, num 8), (0, .var 20)], dest := some (.var 22) }, op1 (.readV (.var 2)) (some 23)]

/-- B4.5.1–2, B4.6.1, with a result. The O6 yields the three reborrowed authorities, that of the result included. The prologue
initializes the provider, the place 3, then installs the operands in the textual order: the O4 to the local 4, the O10 of the
local 5; the observing parameter has no local. The return ends the block of the body. Then come the O4 from the prepared place 6
to the destination 2 by the authority of the result, and at once the O7. The caller reads the content moved from its place
1, which is `Moved`; the place that the callee observed keeps its content. -/
theorem reach_result (m : Mach) : Shown resultCall m 52 [.enter [] 3, .write 0 0 [3], .write 1 1 [4], .derive 1 1 .modify,
      .derive 0 0 .observe, .derive 2 2 .modify, .enter [3, 4, 5] 4, .write 6 3 [0], .move 3 1 7 4, .write 8 5 [8], .read 4 0,
      .read 7 4, .read 8 5, .write 9 6 [4], .move 9 6 5 2, .exit, .read 2 2]
    fun σ => place0 σ = some (.entry, [1, 0], 0) ∧ seen σ 23 = some (.data [4]) ∧ σ.st.S.I 1 = .moved ∧ σ.st.V 0 = some 3 := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A recursion -/

/-- While the place that it is given to modify is not null: sets it to zero, calls itself on it, and reads it again. -/
def drain : FuncC where
  name := 3
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := seqs [op1 (.readV (.var 10)) (some 20), .cond (.var 20) (seqs [op1 (.write (.var 10) (num 0)),
    op1 (.derive (.var 10) .modify) (some 21), .call { fn := 3, args := [(0, .var 21)] }, op1 (.readV (.var 10)) (some 22)]) .skip]

theorem drain_formed : drain.Formed := by decide

def deepCall : Program Θc Empty := calling 1 [drain] <| seqs
  [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 21), .call { fn := 3, args := [(0, .var 21)] },
   op1 (.readV (.var 0)) (some 23)]

/-- B2.9.1, B4.5.1, B4.6.1: at the deepest point, two activations of the same function are open. Each has its own frame, 2 then
3, above that of the entry, its own provider, the places 1 then 2, and its own names: the inner one has read 0 where the outer
one had read 3. Each O7 gives back the frame of the caller, which finds its own names again. -/
theorem reach_deep (m : Mach) : Shown deepCall m 40 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1,
      .write 2 1 [0], .read 1 0, .write 1 0 [0], .derive 1 0 .modify, .enter [3] 1, .write 4 2 [0], .read 3 0]
      (fun σ => place0 σ = some (.entry, [3, 2, 1, 0], 2) ∧ seen σ 20 = some (.data [0])) ∧
    Shown deepCall m 51 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 1, .write 2 1 [0], .read 1 0,
      .write 1 0 [0], .derive 1 0 .modify, .enter [3] 1, .write 4 2 [0], .read 3 0, .exit, .read 1 0, .exit, .read 0 0, .exit]
      fun σ => place0 σ = some (.completed, [0], 0) ∧ seen σ 23 = some (.data [0]) := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
