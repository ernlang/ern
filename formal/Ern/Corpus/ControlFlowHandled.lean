import Ern.Corpus.ControlFlowVisited

/-!
# Control flow corpus: a handle on a task that has borrowed (test module)

`let mut y = v; let h = start(&mut y); join(end h); y` (B7.39). `start` derives `d0` on the data, stores it by O8 in the slot of the handle, derives `d1` from `d0` by its actual bearer, and yields `d1` to a task. The handle bears `d0`, the identity of the task and a duty. `join(end self)` observes the task, ends `d0` by the bearer,
then discharges the duty of the receiver.

* `setting`: the public contract of the task; `starting`, `finishing`: those of the two functions, fixed before their bodies: what the state of the caller contains before and after them, the tasks that can still live, and the dependences that survive (`lending`);
* `work`, `start`, `finish`, `program`: the texts. If the data is 0, `start` gives up before any publication: it ends `d0` by its bearer, and delivers a handle without task nor duty.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Handled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven

/-! ## The public contracts -/

/-- A handle: the slot of the loan, the identity of the task, and the mark of the duty, which is due as long as it contains 49 (B2.3.2). -/
abbrev grip : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- One place of the creator, with a yielded `Modify` that derives from an access that the creator keeps. -/
def lent : Pat where
  ext := 1
  A := [foreign, ⟨.modify, some 0, [0], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩]
  I := [.init]
  D := [[]]
  dead := [false]
  solo := false

/-- **The contract of the task** (B7.1; B6.15.2): any content before; 7 after the C7. -/
def setting : Errand where
  sig := { params := [⟨.modify, leaf⟩] }
  q := lent
  V := [none]
  t := ⟨[(0, .desig 1 0)], [], none⟩
  who := [(0, true), (0, false)]
  sites := [(0, 0)]
  eff := [0]
  V' := [some 7]
  needs := [(0, .modify)]

/-- The task, for the creator that knows its access and the yielded one as the roles `ia`. -/
def tasked (ia : List Nat) (met : Bool) : Kid := { K := setting, ia := ia, iq := [0], met := met }

/-- The places of the caller: the data, then the handle and its parts. The frame `o` of the pattern owns them. -/
def places (o : Nat) : List Place := [⟨none, .frame o, 0⟩, ⟨none, .frame o, 0⟩, ⟨some 1, .frame o, 0⟩, ⟨some 1, .frame o, 0⟩, ⟨some 1, .frame o, 0⟩]

/-- Their root authorities. -/
def owners (o : Nat) : List Authority := [⟨.modify, none, [0], .frame o, true⟩, ⟨.modify, none, [2, 3, 4], .frame o, true⟩]

/-- A state of the caller with the authorities `rest` beside the roots: seen from its own frame (`o = 1`), or from that of a function that it calls (`o = 0`). -/
def seen (o : Nat) (rest : List Authority) (I : InitSt) (slot : List Nat) : Pat where
  ext := if o = 1 then 0 else 2
  A := owners o ++ rest
  P := places o
  I := [.init, .uninit, I, I, I]
  D := [[], [], slot, [], []]
  dead := List.replicate 5 false
  solo := false
  nest := decide (o ≠ 1)

/-- At the call of `start`: a `Modify` on the data, and one on the destination. -/
def asking (o : Nat) : Pat := seen o [⟨.modify, some 0, [0], .frame 1, true⟩, ⟨.modify, some 1, [2, 3, 4], .frame 1, true⟩] .uninit []

/-- With the handle of a task: its slot holds `d0`, which derives from the owner of the data, and the task holds `d1`, which derives from `d0`. -/
def holding (o : Nat) (rest : List Authority) : Pat := seen o ([⟨.modify, some 0, [0], .place 2, true⟩, ⟨.modify, some 2, [0], .frame 2, true⟩] ++ rest) .init [2]

/-- With a handle without task. -/
def idle (o : Nat) (rest : List Authority) : Pat := seen o rest .init []

/-- The access to the handle that the terminator receives. -/
def taking : Authority := ⟨.modify, some 1, [2, 3, 4], .frame 1, true⟩

/-- **What `start` can leave to a survivor** (B4.7.2; B7.10; B7.39, H2): the slot holds a new authority, which is its anchor, derives from the owner of the data, and covers the data; the mark of the handle bears a duty; and one task can live, the first new context. -/
def lending (_ : Nat) (r : Sense) (st : Shared) : Allowance
  | .place q, x => q = r.q 2 ∧ (match x with
      | .holds a | .anchor a => st.S.A.length ≤ a
      | .origin a => a = r.a 0
      | .direct l => l = r.q 0
      | _ => False) ∨ q = r.q 4 ∧ x = .duty (r.q 4)
  | .context d, _ => d = st.S.C.length

/-- The data at the call of `start`, with its operands. -/
def before : Pass := ⟨asking 1, [some 50, none, none, none, none], [], []⟩
def operands : Entering := ⟨[(0, .desig 2 0)], [], some (3, 1)⟩

/-- The two outcomes: a task has the data, and the handle bears `d0` with a duty; or there is neither task nor loan nor duty. -/
def busy : Pass := ⟨holding 1 [], [none, none, none, some 1, some 49], [], [tasked [2, 3] false]⟩
def quiet : Pass := ⟨idle 1 [], [some 50, none, none, some 0, some 0], [], []⟩

/-- **The contract of `start`** (B4.3; B7.39, H1–H4). -/
def starting : Visit where
  sig := { params := [⟨.modify, leaf⟩], result := some grip }
  ins := [(before, operands)]
  outs := fun _ => [busy, quiet]
  keep := 2
  bound := lending

/-- After the terminator: the handle is moved, the task has ended, and so have the loan and its derivatives. -/
def freed : Pat := seen 1 [⟨.modify, some 0, [0], .frame 2, false⟩] .moved []

/-- **The contract of `join(end self)`** (B4.3; B5.6.4; B7.39, H1, H2, H5), for a handle with a task, or without. Nothing survives, and the data has what the task has left. -/
def finishing : Visit where
  sig := { params := [⟨.move, grip⟩], endSelf := true }
  ins := [(⟨holding 1 [taking], busy.V, [], busy.kids⟩, ⟨[(0, .desig 4 1)], [], none⟩), (⟨idle 1 [taking], quiet.V, [], []⟩, ⟨[(0, .desig 2 1)], [], none⟩)]
  outs := fun n => if n = 0 then [⟨freed, [some 7, none, none, none, none], [], [tasked [0, 2] true]⟩] else [⟨seen 1 [] .moved [], [some 50, none, none, none, none], [], []⟩]
  keep := 2

/-! ## The texts -/

/-- `work(p)`: `*p = 7`. -/
def work : Func Θf Empty where
  name := 32
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 7))

/-- The launch of the task on `d1`, derived from the loan by its bearer (B7.3). -/
def sending : Launch Θf Empty where
  site := { fn := .code 32, site := 5, args := [{ param := 0, opd := .var 47, held := 41, taken := 42 }] }
  task := 43

/-- `start(p) -> Handle`. -/
def start : Func Θf Empty where
  name := 30
  sig := { params := [⟨.modify, leaf⟩], result := some grip }
  schema := { params := [10], result := 11 }
  body := series [once (.derive (.var 10) .modify) (some 40), once (.pure (.field 1) [.var 11]) (some 44), once (.install (.var 40) (.var 44)), once (.pure (.field 2) [.var 11]) (some 45), once (.pure (.field 3) [.var 11]) (some 46),
    once (.follow (.var 44) leaf) (some 47), once (.readV (.var 47)) (some 48),
    .cond (.var 48) (series [sending.plan work.sig, once (.write (.var 45) (.var 43)), once (.write (.var 46) (datum 49))])
      (series [once (.release (.var 47)), once (.write (.var 45) (datum 0)), once (.write (.var 46) (datum 0))])]

/-- `join(end self)`. -/
def finish : Func Θf Empty where
  name := 31
  sig := { params := [⟨.move, grip⟩], endSelf := true }
  schema := { params := [10] }
  body := series [once (.pure (.field 2) [.var 10]) (some 50), once (.readV (.var 50)) (some 51),
    .cond (.var 51) (series [once (.join (.var 51)), once (.pure (.field 1) [.var 10]) (some 52), once (.follow (.var 52) leaf) (some 53), once (.release (.var 53)), once (.pure (.field 3) [.var 10]) (some 54), once (.write (.var 54) (datum 0))]) .skip]

def starts : Site Θf Empty where
  site := 1
  fn := .code 30
  args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }]
  dest := some ⟨.var 2, 22⟩

def finishes : Site Θf Empty where
  site := 2
  fn := .code 31
  args := [{ param := 0, opd := .var 2, held := 23, taken := 24 }]

def names : Names := [(1, .desig 0 0), (2, .desig 1 1)]

def program (v : Nat) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (some 1, 0)]
  entryEnv := Roles.look names
  entry := series [once (.write (.var 1) (datum v)), starts.plan start.sig, finishes.plan finish.sig, once (.readV (.var 1)) (some 30)]
  funs := [start, finish, work]

/-! ## The formation -/

theorem program_formed (v : Nat) : InitContract (program v) := init_of rfl fun _ => rfl

/-- The calls and the launch come from formed sites, for each table with these signatures. -/
theorem texts_sited {S : Nat → Option Sig} (h₁ : S 30 = some start.sig) (h₂ : S 31 = some finish.sig) (h₃ : S 32 = some work.sig) (v : Nat) : Sited S (program v).entry ∧ Sited S start.body ∧ Sited S finish.body ∧ Sited S work.body := by
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited S (once h x) := .op .skip .skip
  refine ⟨series_sited fun p hp => ?_, series_sited fun p hp => ?_, series_sited fun p hp => ?_, ops⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .site h₁ (by decide) (by decide) (silent_sited rfl) | exact .site h₂ (by decide) (by decide) (silent_sited rfl)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | skip
    refine .cond (series_sited fun p hp => ?_) (series_sited fun p hp => ?_) <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    · rcases hp with rfl | rfl | rfl
      all_goals first | exact ops | exact .launch h₃ (by decide) (by decide) (silent_sited rfl)
    · rcases hp with rfl | rfl | rfl <;> exact ops
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    all_goals first | exact ops | skip
    refine .cond (series_sited fun p hp => ?_) .skip
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ops

theorem program_sited (v : Nat) : (program v).Sited := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := texts_sited (S := (program v).sigs) rfl rfl rfl v
  refine ⟨h₁, fun g hg => ?_⟩
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> assumption

/-! ## What is computed on the data -/

/-- The contract of the function that the launch names, and the function that has it. -/
def terms : Roll := [(32, setting)]
def hires : List (Hire []) := [{ F := work, K := setting }]

theorem work_holds : ∀ x ∈ hires, x.Holds := by decide +kernel

/-- The case of a contract, seen from the function. -/
def cased (q : Pat) (V : List (Option Nat)) (t : Entering) : Case := { q := q, V := V, t := t, q' := q, V' := V }

def startCase : Case := cased (asking 0) before.V operands

/-- What is fixed for the code of `start`: the names of its launch, and the bearer of the loan. -/
def startLoom : Loom [] where
  K := { own := 5, sub := true }
  n := 6
  errands := hired terms
  hints := [{ site := 5, case := 0, ia := [6, 8], iq := [0] }]
  dest := [3]
  via := [(47, [11])]

theorem start_enters : startCase.Enters start before := by decide +kernel

end Ern.Corpus.ControlFlow.Handled
