import Ern.Corpus.ControlFlowUsages
import Ern.Corpus.ControlFlowCharted

/-!
# Control flow corpus: a batch of three tasks (test module)

The scope protocol of B7.35 at three distinct sites. An input is shared by the three tasks (`Observe`); an output of five leaves is distributed by an O2 between three blocks, of sizes 2, 2 and 1, each one a place; each task has a cell of its own for its result and its state. An `Atomic` flag carries a request to stop:
the first task raises it once its block is done, so its source is a context that lives between two launches.

* Admission: a launch takes one of the `n` slots before its engagement (B7.4). With two slots, the third one leaves the site: its reservations are ended by the region of its protocol, and nothing of this launch exists.
* Each published task is registered at once, by a deferred action on the identity that the launch has returned; then the request is read. The closing awaits exactly the tasks that exist.
* The tasks 0 and 1 receive a reborrow of the access `d_0` or `d_1`, which stays with the creator and is ended after the closing; the task 2 receives `d_2` itself, which ends with it (B7.3, table; B7.35, step 3). A right on a region without a place of the same footprint is not used here.
* A task that sees the request at its control reports a failure. The results are reduced after three states without failure only.

`batch_accepted`, `batch_safe`, `batch_grounded`: the program is accepted with its concurrent terms, on both machines, for two or three slots and two inputs. `batch_reduces`, `batch_overlaps`: the three successes, in two interleavings; `batch_fails`: the failure of a task; `batch_stops`: the request seen after the
first launch; `batch_short`: the shortage at the third one. `batch_uses`: two uses of each contract. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Batched

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The public contracts -/

/-- The request to stop is `Atomic` (S2 C35). -/
abbrev Φ : List Nat := [0]

/-- A place with two parts. -/
abbrev twin : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]

/-- The input, the flag, a block of two leaves, and the cell of the task: its result and its state. The block is a part of a larger place, whose other parts are of other tasks. -/
def pairTeam : Pat where
  ext := 4
  A := [foreign, foreign, foreign, foreign, ⟨.observe, some 0, [0], .frame 1, true⟩, ⟨.observe, some 1, [1], .frame 1, true⟩, ⟨.modify, some 2, [3, 4], .frame 1, true⟩, ⟨.modify, some 3, [6, 7], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 2, .frame 0, 0⟩, ⟨some 2, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 5, .frame 0, 0⟩, ⟨some 5, .frame 0, 0⟩]
  I := [.init, .init, .uninit, .init, .init, .uninit, .init, .init]
  D := [[], [], [], [], [], [], [], []]
  dead := [false, false, false, false, false, false, false, false]
  solo := false

/-- **The contract of a task on a block of two leaves** (B7.1; B7.35): it receives an input with any content, of the code 50, the flag, a block and a cell; its end leaves this content in the block and in the result, and an initialized state. -/
def pairing : Errand where
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩, ⟨.modify, twin⟩, ⟨.modify, twin⟩] }
  q := pairTeam
  V := [some 50, none, none, none, none, none, none, none]
  t := ⟨[(0, .desig 4 0), (1, .desig 5 1), (2, .desig 6 2), (3, .desig 7 5)], [], none⟩
  who := [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]
  sites := [(0, 0), (1, 0), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1), (3, 2)]
  codes := [(50, 0)]
  eff := [3, 4, 6, 7]
  V' := [none, none, none, some 50, some 50, none, some 50, none]
  needs := [(0, .observe), (1, .observe), (3, .modify), (4, .modify), (6, .modify), (7, .modify)]
  flags := [1]
  near := [(2, 1), (2, 2), (5, 1), (5, 2)]

/-- The same, with a block of one leaf. -/
def lastTeam : Pat where
  ext := 4
  A := [foreign, foreign, foreign, foreign, ⟨.observe, some 0, [0], .frame 1, true⟩, ⟨.observe, some 1, [1], .frame 1, true⟩, ⟨.modify, some 2, [2], .frame 1, true⟩, ⟨.modify, some 3, [4, 5], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 3, .frame 0, 0⟩, ⟨some 3, .frame 0, 0⟩]
  I := [.init, .init, .init, .uninit, .init, .init]
  D := [[], [], [], [], [], []]
  dead := [false, false, false, false, false, false]
  solo := false

/-- **The contract of a task on a block of one leaf** (B7.1; B7.35). -/
def ending : Errand where
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩, ⟨.modify, leaf⟩, ⟨.modify, twin⟩] }
  q := lastTeam
  V := [some 50, none, none, none, none, none]
  t := ⟨[(0, .desig 4 0), (1, .desig 5 1), (2, .desig 6 2), (3, .desig 7 3)], [], none⟩
  who := [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]
  sites := [(0, 0), (1, 0), (2, 0), (3, 0), (3, 1), (3, 2)]
  codes := [(50, 0)]
  eff := [2, 4, 5]
  V' := [none, none, some 50, none, some 50, none]
  needs := [(0, .observe), (1, .observe), (2, .modify), (4, .modify), (5, .modify)]
  flags := [1]
  near := [(3, 1), (3, 2)]

/-! ## The program -/

/-- The work of a task on a block of two leaves: the block and the result take the input. -/
def filling : List (Plan (Θo Φ) Empty) := [once (.readV (.var 10)) (some 31),
  once (.pure (.field 1) [.var 12]) (some 32), once (.write (.var 32) (.var 31)), once (.pure (.field 2) [.var 12]) (some 33), once (.write (.var 33) (.var 31)),
  once (.pure (.field 1) [.var 13]) (some 34), once (.write (.var 34) (.var 31)), once (.pure (.field 2) [.var 13]) (some 35)]

/-- The control of a task: its state says if the request to stop has been seen. -/
def reporting : List (Plan (Θo Φ) Empty) := [once (.observe (.var 11) .acquire) (some 36), .cond (.var 36) (once (.write (.var 35) (datum 1))) (once (.write (.var 35) (datum 0)))]

/-- `lead_work(x, f, b, c)`: the work; then the state, without failure, and the request to stop. -/
def leadWork : Func (Θo Φ) Empty where
  name := 16
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩, ⟨.modify, twin⟩, ⟨.modify, twin⟩] }
  schema := { params := [10, 11, 12, 13] }
  body := series (filling ++ [once (.write (.var 35) (datum 0)), once (.store (.var 11) (some .release) (datum 1))])

/-- `pair_work(x, f, b, c)`: the work, then the control. -/
def pairWork : Func (Θo Φ) Empty where
  name := 17
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩, ⟨.modify, twin⟩, ⟨.modify, twin⟩] }
  schema := { params := [10, 11, 12, 13] }
  body := series (filling ++ reporting)

/-- `last_work(x, f, b, c)`: the same, for a block of one leaf. -/
def lastWork : Func (Θo Φ) Empty where
  name := 18
  sig := { params := [⟨.observe, leaf⟩, ⟨.observe, leaf⟩, ⟨.modify, leaf⟩, ⟨.modify, twin⟩] }
  schema := { params := [10, 11, 12, 13] }
  body := series ([once (.readV (.var 10)) (some 31), once (.write (.var 12) (.var 31)), once (.pure (.field 1) [.var 13]) (some 34), once (.write (.var 34) (.var 31)), once (.pure (.field 2) [.var 13]) (some 35)] ++ reporting)

/-- The places of the entry: the flag; the input; the output with its three blocks, of sizes 2, 2 and 1; the three cells; the number of slots that are taken; and the result. -/
def shape : UnitShape := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 3, 0), (some 3, 0), (some 2, 0), (some 6, 0), (some 6, 0), (some 2, 0),
  (none, 0), (some 10, 0), (some 10, 0), (none, 0), (some 13, 0), (some 13, 0), (none, 0), (some 16, 0), (some 16, 0), (none, 0), (none, 0)]

/-- The bindings: each storage, then the blocks, their leaves, and the parts of the cells. -/
def names : Names := [(1, .desig 0 0), (3, .desig 1 1), (4, .desig 2 2), (5, .desig 3 10), (6, .desig 4 13), (7, .desig 5 16), (8, .desig 6 19), (9, .desig 7 20),
  (30, .desig 2 3), (31, .desig 2 6), (32, .desig 2 9), (40, .desig 2 4), (41, .desig 2 5), (42, .desig 2 7), (43, .desig 2 8),
  (45, .desig 3 11), (46, .desig 3 12), (47, .desig 4 14), (48, .desig 4 15), (49, .desig 5 17), (50, .desig 5 18)]

/-- A transfer to the block `ℓ` (B2.6). -/
def leave (ℓ : Nat) (r : Reason) : Plan (Θo Φ) Empty := .exit { reason := r, target := ℓ } none

/-- The admission of the launch number `i` (B7.4): a slot of the `n` ones, or the shortage. -/
def admitting (n i : Nat) : Plan (Θo Φ) Empty := .seq (once (.readV (.var 8)) (some (110 + i))) (.seq (once (.pure (.below n) [.var (110 + i)]) (some (120 + i)))
  (.cond (.var (120 + i)) (.seq (once (.pure .plus [.var (110 + i), datum 1]) (some (130 + i))) (once (.write (.var 8) (.var (130 + i))))) (leave 93 .error)))

/-- The launch of the task number `i` on the block `i`, by the access `d_i` that the O2 has given, whose identity is bound to `25 + i`. The two first ones yield a reborrow of `d_i`, which stays with the creator; the last one yields `d_2` itself (B7.3, table; B7.35, step 3). -/
def launching (n i : Nat) : Launch (Θo Φ) Empty where
  site := { fn := .code (16 + i), site := 1 + i, admission := some (admitting n i), args := [{ param := 0, opd := .var 3, held := 140 + 10 * i, taken := 141 + 10 * i }, { param := 1, opd := .var 1, held := 142 + 10 * i, taken := 143 + 10 * i },
    { param := 2, opd := .nth 33 i, held := 144 + 10 * i, taken := 145 + 10 * i }, { param := 3, opd := .var (5 + i), held := 146 + 10 * i, taken := 147 + 10 * i }] }
  task := 25 + i
  direct := if i = 2 then [2] else []

/-- The signature of the function of the task number `i`. -/
def sigOf (i : Nat) : Sig := if i = 2 then lastWork.sig else pairWork.sig

/-- The deferred action that awaits the task number `i`: it captures the identity that the launch has returned. -/
def awaiting (i : Nat) : ActDecl × Plan (Θo Φ) Empty := ({ site := 1 + i, prep := [(200 + i, .var (25 + i))], region := { id := 10 + i, region := true } }, once (.join (.var (200 + i))))
/-- The deferred actions. -/
def acts := [awaiting 0, awaiting 1, awaiting 2]

/-- The scope of the launches (B7.35, steps 4 and 5): each success is registered before anything else, then the stop is read; the closing awaits exactly the tasks that have been launched, the last one first. -/
def launches (n : Nat) : Plan (Θo Φ) Empty := .scope { id := 1, names := [25, 26, 27, 70, 71] } (series [
  (launching n 0).sealed (sigOf 0), .register (awaiting 0).1 (awaiting 0).2, once (.observe (.var 1) .acquire) (some 70), .cond (.var 70) (leave 91 .ordinary) .skip,
  (launching n 1).sealed (sigOf 1), .register (awaiting 1).1 (awaiting 1).2, once (.observe (.var 1) .acquire) (some 71), .cond (.var 71) (leave 92 .ordinary) .skip,
  (launching n 2).sealed (sigOf 2), .register (awaiting 2).1 (awaiting 2).2])

/-- The O3 of the accesses that stay with the creator. -/
def giveBack (l : List Nat) : List (Plan (Θo Φ) Empty) := l.map fun i => once (.release (.nth 33 i))

/-- The reduction of the three results (B7.35, step 6). -/
def reduction : Plan (Θo Φ) Empty := series ([once (.readV (.var 45)) (some 80), once (.readV (.var 47)) (some 81), once (.readV (.var 49)) (some 82), once (.pure .plus [.var 80, .var 81]) (some 83), once (.pure .plus [.var 83, .var 82]) (some 84), once (.write (.var 9) (.var 84))])

/-- The code of the failure of a task. -/
def failing : Plan (Θo Φ) Empty := once (.write (.var 9) (datum 1))

/-- The states are read in the order of the tasks; the results are reduced after three successes only. -/
def judging : Plan (Θo Φ) Empty := .seq (once (.readV (.var 46)) (some 85)) (.cond (.var 85) failing (.seq (once (.readV (.var 48)) (some 86)) (.cond (.var 86) failing (.seq (once (.readV (.var 50)) (some 87)) (.cond (.var 87) failing reduction)))))

/-- What follows an incomplete batch, where `d_2` has not been yielded: the three accesses are ended, and the result is the code `c`. -/
def abandoned (c : Nat) : Plan (Θo Φ) Empty := series (giveBack [0, 1, 2] ++ [once (.write (.var 9) (datum c))])

/-- The batch: its three tasks, or a request to stop that is seen after the first one (91) or after the second one (92), or a shortage (93). -/
def batch (n : Nat) : Plan (Θo Φ) Empty := .block 90 none (.seq (.block 93 none (.seq (.block 92 none (.seq (.block 91 none (.seq (launches n) (series ([judging] ++ giveBack [0, 1] ++ [leave 90 .ordinary]))))
  (.seq (abandoned 2) (leave 90 .ordinary)))) (.seq (abandoned 2) (leave 90 .ordinary)))) (abandoned 3))

/-- The initializations. -/
def initial (x : Nat) : List (Plan (Θo Φ) Empty) := [once (.write (.var 1) (datum 0)), once (.write (.var 3) (datum x)), once (.write (.var 8) (datum 0))] ++
  [40, 41, 42, 43, 32, 45, 46, 47, 48, 49, 50].map fun y => once (.write (.var y) (datum 0))

/-- The O2 of the output between its three blocks (S1 §61). -/
def dividing : Plan (Θo Φ) Empty := once (.split (.var 4) [[.var 30], [.var 31], [.var 32]]) (some 33)

/-- The program, for `n` slots and the input `x`. -/
def program (n x : Nat) : Program (Θo Φ) Empty where
  statics := []
  initV := fun _ => none
  locals := shape.at 0
  entryEnv := Roles.look names
  entry := series (initial x ++ [dividing, batch n, once (.readV (.var 9)) (some 88)])
  funs := [leadWork, pairWork, lastWork]

/-- The public contracts of the tasks. -/
def terms : Roll := [(16, pairing), (17, pairing), (18, ending)]

/-- The functions, with these contracts. -/
def hires : List (Hire Φ) := [{ F := leadWork, K := pairing }, { F := pairWork, K := pairing }, { F := lastWork, K := ending }]

/-- The roles of the contracts at the launches. -/
def front (x : Nat) : Front where
  shape := shape
  names := names
  sheet := { fuel := 100, hints := [{ site := 1, case := 0, ia := [1, 0, 8, 3, 11, 12, 15, 16], iq := [1, 0, 3, 4, 5, 10, 11, 12], codes := [(50, x)] },
    { site := 2, case := 0, ia := [1, 0, 9, 4, 17, 18, 21, 22], iq := [1, 0, 6, 7, 8, 13, 14, 15], codes := [(50, x)] }, { site := 3, case := 0, ia := [1, 0, 2, 5, 23, 24, 10, 27], iq := [1, 0, 9, 16, 17, 18], codes := [(50, x)] }] }

/-! ## The acceptance -/

/-- Each task keeps its contract, for every use that its precondition allows. -/
theorem all_hold : ∀ x ∈ hires, x.Holds := by decide +kernel

/-- The numbers of slots and the inputs. -/
abbrev Tried (n x : Nat) : Prop := (n = 3 ∧ x = 7) ∨ (n = 3 ∧ x = 9) ∨ (n = 2 ∧ x = 7)

theorem weaves_seven : (front 7).Weaves (program 3 7) terms acts := by decide +kernel

theorem weaves_nine : (front 9).Weaves (program 3 9) terms acts := by decide +kernel

theorem weaves_short : (front 7).Weaves (program 2 7) terms acts := by decide +kernel

theorem entry_weaves {n x : Nat} (h : Tried n x) : (front x).Weaves (program n x) terms acts := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h
  · exact weaves_seven
  · exact weaves_nine
  · exact weaves_short

theorem entry_drawn (n x : Nat) : ((front x).loom terms acts).Drawn (program n x).entry := by
  have three : ∀ {q : ActDecl × Plan (Θo Φ) Empty → Prop}, q (awaiting 0) → q (awaiting 1) → q (awaiting 2) → ∀ e ∈ acts, q e := fun h₀ h₁ h₂ e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h₀
    · rcases List.mem_cons.1 he with rfl | he
      · exact h₁
      · cases List.mem_singleton.1 he; exact h₂
  exact ⟨Loom.lists_of (show ∀ e ∈ deferred (program n x).entry, _ from three rfl rfl rfl), three ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩⟩

theorem program_formed (n x : Nat) : InitContract (program n x) := init_of rfl fun _ => rfl

theorem sites_formed : ∀ n ∈ [3, 2], ∀ i ∈ [0, 1, 2], (launching n i).Formed (sigOf i) ∧ Separate ((launching n i).site.early (sigOf i)) := by decide +kernel

theorem program_sited {n x : Nat} (hn : n ∈ [3, 2]) : (program n x).Sited := by
  have h₁ : (program n x).sigs 16 = some pairWork.sig := congrArg (Option.map Func.sig) (resolves (P := program n x) (F := leadWork) rfl (by decide +kernel))
  have h₂ : (program n x).sigs 17 = some pairWork.sig := congrArg (Option.map Func.sig) (resolves (P := program n x) (F := pairWork) rfl (by decide +kernel))
  have h₃ : (program n x).sigs 18 = some lastWork.sig := congrArg (Option.map Func.sig) (resolves (P := program n x) (F := lastWork) rfl (by decide +kernel))
  have ops : ∀ {h : Head (Θo Φ) Empty} {y : Option Nat}, Sited (program n x).sigs (once h y) := .op .skip .skip
  have both : ∀ {t : Opd} {h h' : Head (Θo Φ) Empty}, Sited (program n x).sigs (.cond t (once h) (once h')) := .cond ops ops
  have back : ∀ l, ∀ p ∈ giveBack l, Sited (program n x).sigs p := fun l p hp => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact ops
  have site : ∀ i ∈ [0, 1, 2], Sited (program n x).sigs ((launching n i).sealed (sigOf i)) := fun i hi => by
    obtain ⟨g₁, g₂⟩ := sites_formed n hn i hi
    refine .launched ?_ g₁ g₂ fun w hw => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
    · rcases List.mem_append.1 hw with hw | hw
      · have : w.eval = .skip := by
          simp only [launching, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> rfl
        rw [this]; exact .skip
      · cases List.mem_singleton.1 hw
        exact .seq ops (.seq ops (.cond (.seq ops ops) .exit))
  have gone : ∀ c, Sited (program n x).sigs (abandoned c) := fun c => series_sited fun p hp => (List.mem_append.1 hp).elim (back _ p) fun h => by cases List.mem_singleton.1 h; exact ops
  have scope : Sited (program n x).sigs (launches n) := .scope (series_sited fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact site 0 (by decide)
    · exact .register ops
    · exact ops
    · exact .cond .exit .skip
    · exact site 1 (by decide)
    · exact .register ops
    · exact ops
    · exact .cond .exit .skip
    · exact site 2 (by decide)
    · exact .register ops)
  have judged : Sited (program n x).sigs judging := .seq ops (.cond ops (.seq ops (.cond ops (.seq ops (.cond ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops ops))))))))))
  refine ⟨series_sited fun p hp => ?_, fun g hg => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · simp only [initial, List.mem_append, List.mem_cons, List.mem_map, List.not_mem_nil, or_false] at hp
      rcases hp with (rfl | rfl | rfl) | ⟨y, -, rfl⟩ <;> exact ops
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ops
      · refine .block (.seq (.block (.seq (.block (.seq (.block (.seq scope (series_sited fun p hp => ?_))) (.seq (gone 2) .exit))) (.seq (gone 2) .exit))) (gone 3))
        rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_append.1 hp with hp | hp
          · cases List.mem_singleton.1 hp; exact judged
          · exact back _ p hp
        · cases List.mem_singleton.1 hp; exact .exit
      · exact ops
  · simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops ops))))))))
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops both))))))))
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops both)))))

/-- **The program is accepted with its concurrent terms** (B1.7; B7.1; B7.35), on both machines: every interleaving of the entry and of the tasks is covered, whatever value each control reads. -/
theorem batch_accepted {n x : Nat} (h : Tried n x) (m : Mach) : SafeConcurrent (concert (Φ := Φ) terms) (fun ρ => Woven.weaving (entryWeave (Φ := Φ) terms m ρ)) (Ext.empty (Θo Φ)) m (program n x) :=
  Front.concurrent (E := front x) all_hold (program_formed n x) (program_sited (by obtain ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ := h <;> decide)) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ (entry_weaves h) (entry_drawn n x)

theorem batch_safe {n x : Nat} (h : Tried n x) (m : Mach) (ρ : Roster) : SafeAccepted (Woven.weaving (entryWeave (Φ := Φ) terms m ρ)) (Ext.empty (Θo Φ)) m (program n x) := (batch_accepted h m).accepted ρ

theorem batch_grounded {n x : Nat} (h : Tried n x) : (program n x).Grounded := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h <;> exact series_grounded (names := names) (fun _ => rfl) (by decide) (n := 8) (m := 21) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

end Ern.Corpus.ControlFlow.Batched
