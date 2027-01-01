import Ern.Corpus.ControlFlowBatched

/-!
# Control flow corpus: a batch that doubles five numbers (test module)

The row C-NNE of C.1 and its composite control (D.8.3, point 1; B7.3–12; B7.26–29; B7.34–35; S1 §60–62; S2 C4, C7, C8, C46–C47, C50–C51). The input is `[1, 2, 3, 4, 5]`. An O2 divides the output, which is 0, between the blocks `[0,2)`, `[2,4)` and `[4,5)`; each block has a sum and a status of its own. The sites are fixed, the frame of the entry is stable, and each task is a new context (B7.34).

* A launch reserves the input, the block, the sum and the status, in this order. After the admission the observation of the input stays, and the three others are replaced by modifications in the same order (B7.3, table): that of the block is a reborrow of the access `d_i` that the O2 has given, which the creator keeps.
* Each published task is registered at once, and the closing awaits exactly the tasks that exist (B7.35).
* The statuses are read after the closing, and the sums are reduced after the successes only.

`doubled_typed`: each instance is accepted on the machine with typed observations: the three blocks with three, two or no slot, the last block alone, and no block. `doubled_raw`: the acceptance on the raw machine is a statement of its own, with the same contracts. The executions are in the modules `ControlFlowDoubledRuns` and `ControlFlowDoubledShort`.

The numbers are small literals: the public contract of a task says what it leaves for this input, and each sum is representable (B1.4.6). This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Doubled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Batched Ern.Corpus.ControlFlow.Events

/-! ## The public contracts -/

/-- No leaf is shared. -/
abbrev Φ₀ : List Nat := []

/-- A place with five parts. -/
abbrev five : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- The input of five leaves, a block of two leaves, a sum and a status. -/
def blockTeam : Pat where
  ext := 4
  A := [foreign, foreign, foreign, foreign, ⟨.observe, some 0, [1, 2, 3, 4, 5], .frame 1, true⟩, ⟨.modify, some 1, [7, 8], .frame 1, true⟩, ⟨.modify, some 2, [9], .frame 1, true⟩, ⟨.modify, some 3, [10], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 6, .frame 0, 0⟩, ⟨some 6, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init, .init, .init, .uninit, .init, .init, .init, .init]
  D := [[], [], [], [], [], [], [], [], [], [], []]
  dead := [false, false, false, false, false, false, false, false, false, false, false]
  solo := false

/-- **The contract of a task on a block of two leaves** (B7.1; B7.35): it observes the whole input, `[1, 2, 3, 4, 5]`; its end leaves the doubles of the leaves `i` and `i + 1` in its block, their sum, and the status 1. -/
def doubling (i : Nat) : Errand where
  sig := { params := [⟨.observe, five⟩, ⟨.modify, twin⟩, ⟨.modify, leaf⟩, ⟨.modify, leaf⟩] }
  q := blockTeam
  V := [none, some 1, some 2, some 3, some 4, some 5, none, none, none, none, none]
  t := ⟨[(0, .desig 4 0), (1, .desig 5 6), (2, .desig 6 9), (3, .desig 7 10)], [], none⟩
  who := [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]
  sites := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (2, 0), (3, 0)]
  codes := []
  eff := [7, 8, 9, 10]
  V' := [none, none, none, none, none, none, none, some (2 * i), some (2 * i + 2), some (4 * i + 2), some 1]
  needs := [(1, .observe), (2, .observe), (3, .observe), (4, .observe), (5, .observe), (7, .modify), (8, .modify), (9, .modify), (10, .modify)]
  flags := []
  near := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (6, 1), (6, 2)]

/-- The same, with a block of one leaf. -/
def tailTeam : Pat where
  ext := 4
  A := [foreign, foreign, foreign, foreign, ⟨.observe, some 0, [1, 2, 3, 4, 5], .frame 1, true⟩, ⟨.modify, some 1, [6], .frame 1, true⟩, ⟨.modify, some 2, [7], .frame 1, true⟩, ⟨.modify, some 3, [8], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init, .init, .init, .init, .init, .init]
  D := [[], [], [], [], [], [], [], [], []]
  dead := [false, false, false, false, false, false, false, false, false]
  solo := false

/-- **The contract of the task on the last block**, of one leaf. -/
def finishing₁ : Errand where
  sig := { params := [⟨.observe, five⟩, ⟨.modify, leaf⟩, ⟨.modify, leaf⟩, ⟨.modify, leaf⟩] }
  q := tailTeam
  V := [none, some 1, some 2, some 3, some 4, some 5, none, none, none]
  t := ⟨[(0, .desig 4 0), (1, .desig 5 6), (2, .desig 6 7), (3, .desig 7 8)], [], none⟩
  who := [(0, true), (1, true), (2, true), (3, true), (0, false), (1, false), (2, false), (3, false)]
  sites := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (2, 0), (3, 0)]
  codes := []
  eff := [6, 7, 8]
  V' := [none, none, none, none, none, none, some 10, some 10, some 1]
  needs := [(1, .observe), (2, .observe), (3, .observe), (4, .observe), (5, .observe), (6, .modify), (7, .modify), (8, .modify)]
  flags := []
  near := [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5)]

/-! ## The program -/

section
variable {Φ : List Nat}

/-- The double of the leaf `i` of the input, in the variable `v`. -/
def double (i v : Nat) : List (Plan (Θo Φ) Empty) := [once (.pure (.field i) [.var 10]) (some 30), once (.readV (.var 30)) (some 31), once (.pure .plus [.var 31, .var 31]) (some v)]

/-- `double(x, b, s, t)` for a block of two leaves, from the leaf `i` of the input: the two doubles, their sum, then the status 1. -/
def pairOf (i : Nat) : Func (Θo Φ) Empty where
  name := 50 + i
  sig := (doubling i).sig
  schema := { params := [10, 11, 12, 13] }
  body := series (double i 40 ++ [once (.pure (.field 1) [.var 11]) (some 32), once (.write (.var 32) (.var 40))] ++ double (i + 1) 41 ++ [once (.pure (.field 2) [.var 11]) (some 33), once (.write (.var 33) (.var 41)),
    once (.pure .plus [.var 40, .var 41]) (some 42), once (.write (.var 12) (.var 42)), once (.write (.var 13) (datum 1))])

/-- The same for the last block. -/
def lastOf : Func (Θo Φ) Empty where
  name := 55
  sig := finishing₁.sig
  schema := { params := [10, 11, 12, 13] }
  body := series (double 5 40 ++ [once (.write (.var 11) (.var 40)), once (.write (.var 12) (.var 40)), once (.write (.var 13) (datum 1))])

/-- The places of the entry: the input; the output with its blocks `[0,2)`, `[2,4)` and `[4,5)`; the three sums; the three statuses; the number of slots that are taken; and the total. -/
def shape₅ : UnitShape := five ++ [(none, 0), (some 6, 0), (some 7, 0), (some 7, 0), (some 6, 0), (some 10, 0), (some 10, 0), (some 6, 0), (none, 0), (none, 0), (none, 0), (none, 0), (none, 0), (none, 0), (none, 0), (none, 0)]

/-- The bindings: the input and its leaves; the output, its blocks and their leaves; the sums; the statuses; the slots; the total. -/
def names₅ : Names := [(1, .desig 0 0), (61, .desig 0 1), (62, .desig 0 2), (63, .desig 0 3), (64, .desig 0 4), (65, .desig 0 5), (2, .desig 1 6), (30, .desig 1 7), (31, .desig 1 10), (32, .desig 1 13), (40, .desig 1 8), (41, .desig 1 9), (42, .desig 1 11), (43, .desig 1 12),
  (5, .desig 2 14), (6, .desig 3 15), (7, .desig 4 16), (15, .desig 5 17), (16, .desig 6 18), (17, .desig 7 19), (8, .desig 8 20), (9, .desig 9 21)]

/-- The admission of the launch number `i` (B7.4): a slot of the `n` ones, or the shortage. -/
def admitting₅ (n i : Nat) : Plan (Θo Φ) Empty := .seq (once (.readV (.var 8)) (some (110 + i))) (.seq (once (.pure (.below n) [.var (110 + i)]) (some (120 + i)))
  (.cond (.var (120 + i)) (.seq (once (.pure .plus [.var (110 + i), datum 1]) (some (130 + i))) (once (.write (.var 8) (.var (130 + i))))) (.exit { reason := .error, target := 93 } none)))

/-- The function of the task number `i`. -/
def codeOf (i : Nat) : Nat := if i = 0 then 51 else if i = 1 then 53 else 55
def sigOf₅ (i : Nat) : Sig := if i = 2 then finishing₁.sig else (doubling 1).sig

/-- The launch of the task number `i`: the four reservations are taken in the order of the parameters; after the admission, that of the input stays, and the three others are replaced in this order. The access `d_i` that the O2 has given stays with the creator, and the task has a reborrow of it. -/
def launching₅ (n i : Nat) : Launch (Θo Φ) Empty where
  site := { fn := .code (codeOf i), site := 1 + i, admission := some (admitting₅ n i), args := [{ param := 0, opd := .var 1, held := 140 + 10 * i, taken := 141 + 10 * i }, { param := 1, opd := .nth 33 i, held := 142 + 10 * i, taken := 143 + 10 * i },
    { param := 2, opd := .var (5 + i), held := 144 + 10 * i, taken := 145 + 10 * i }, { param := 3, opd := .var (15 + i), held := 146 + 10 * i, taken := 147 + 10 * i }] }
  task := 25 + i

/-- The deferred action that awaits the task number `i`. -/
def awaiting₅ (i : Nat) : ActDecl × Plan (Θo Φ) Empty := ({ site := 1 + i, prep := [(200 + i, .var (25 + i))], region := { id := 10 + i, region := true } }, once (.join (.var (200 + i))))
def acts₅ : List (ActDecl × Plan (Θo Φ₀) Empty) := [awaiting₅ 0, awaiting₅ 1, awaiting₅ 2]

/-- The scope of the launches, for the blocks `is`: each published task is registered at once, and the closing awaits exactly those that exist. -/
def launches₅ (n : Nat) (is : List Nat) : Plan (Θo Φ) Empty := .scope { id := 1, names := [25, 26, 27] } (series (is.flatMap fun i => [(launching₅ (Φ := Φ) n i).sealed (sigOf₅ i), .register (awaiting₅ (Φ := Φ) i).1 (awaiting₅ (Φ := Φ) i).2]))

/-- The ends of the accesses that the O2 has given. -/
def giveBack₅ : List (Plan (Θo Φ) Empty) := [0, 1, 2].map fun i => once (.release (.nth 33 i))

/-- The sums of the blocks `is` are added to what is in `acc`, and the total is written. -/
def reduction₅ : List Nat → Opd → Plan (Θo Φ) Empty
  | [], acc => once (.write (.var 9) acc)
  | i :: is, acc => .seq (once (.readV (.var (5 + i))) (some (80 + i))) (.seq (once (.pure .plus [acc, .var (80 + i)]) (some (90 + i))) (reduction₅ is (.var (90 + i))))

/-- The statuses of the blocks `is` are read in this order; the sums of `all` are reduced after the successes only. -/
def judging₅ (all : List Nat) : List Nat → Plan (Θo Φ) Empty
  | [] => reduction₅ all (datum 0)
  | i :: is => .seq (once (.readV (.var (15 + i))) (some (85 + i))) (.cond (.var (85 + i)) (judging₅ all is) .skip)

/-- The batch on the blocks `is`: its tasks and the reduction, or a shortage (93). -/
def batch₅ (n : Nat) (is : List Nat) : Plan (Θo Φ) Empty := .block 90 none (.seq (.block 93 none (.seq (launches₅ n is) (series ([judging₅ is is] ++ giveBack₅ ++ [.exit { reason := .ordinary, target := 90 } none])))) (series giveBack₅))

/-- The input is `[1, 2, 3, 4, 5]`; everything else is 0. -/
def initial₅ : List (Plan (Θo Φ) Empty) := ([1, 2, 3, 4, 5].map fun i => once (.write (.var (60 + i)) (datum i))) ++ [40, 41, 42, 43, 32, 5, 6, 7, 15, 16, 17, 8, 9].map fun y => once (.write (.var y) (datum 0))

/-- The O2 of the output between its three blocks (S1 §61). -/
def dividing₅ : Plan (Θo Φ) Empty := once (.split (.var 2) [[.var 30], [.var 31], [.var 32]]) (some 33)

end

/-- The program, for `n` slots and the blocks `is`. -/
def program₅ (n : Nat) (is : List Nat) : Program (Θo Φ₀) Empty where
  statics := []
  initV := fun _ => none
  locals := shape₅.at 0
  entryEnv := Roles.look names₅
  entry := series (initial₅ ++ [dividing₅, batch₅ n is, once (.readV (.var 9)) (some 88)])
  funs := [pairOf 1, pairOf 3, lastOf]

/-- The public contracts of the tasks. -/
def terms₅ : Roll := [(51, doubling 1), (53, doubling 3), (55, finishing₁)]

/-- The functions, with these contracts. -/
def hires₅ : List (Hire Φ₀) := [{ F := pairOf 1, K := doubling 1 }, { F := pairOf 3, K := doubling 3 }, { F := lastOf, K := finishing₁ }]

/-- The roles of the contract at the launch number `i`, when `p` launches come before it: each launch makes seven accesses. -/
def hint₅ (i p : Nat) : Hint := { site := 1 + i, case := 0, ia := [0, 10 + i, 2 + i, 5 + i, 13 + 7 * p, 17 + 7 * p, 18 + 7 * p, 19 + 7 * p], iq := [0, 1, 2, 3, 4, 5] ++ (if i = 2 then [13] else [7 + 3 * i, 8 + 3 * i, 9 + 3 * i]) ++ [14 + i, 17 + i], codes := [] }

/-- The roles of the contracts at the launches. -/
def front₅ (is : List Nat) : Front where
  shape := shape₅
  names := names₅
  sheet := { fuel := 100, hints := is.zipIdx.map fun e => hint₅ e.1 e.2 }

/-! ## The acceptance -/

/-- Each task keeps its contract, for every use that its precondition allows. -/
theorem all_hold₅ : ∀ x ∈ hires₅, x.Holds := by decide +kernel

/-- The batches that are tried: the three blocks, with three, two or no slot; the last block alone; and no block. -/
def tried₅ : List (Nat × List Nat) := [(3, [0, 1, 2]), (2, [0, 1, 2]), (0, [0, 1, 2]), (3, [2]), (3, [])]

theorem weaves_full : (front₅ [0, 1, 2]).Weaves (program₅ 3 [0, 1, 2]) terms₅ acts₅ := by decide +kernel
theorem weaves_shortage : (front₅ [0, 1, 2]).Weaves (program₅ 2 [0, 1, 2]) terms₅ acts₅ := by decide +kernel
theorem weaves_none : (front₅ [0, 1, 2]).Weaves (program₅ 0 [0, 1, 2]) terms₅ acts₅ := by decide +kernel
theorem weaves_last : (front₅ [2]).Weaves (program₅ 3 [2]) terms₅ acts₅ := by decide +kernel
theorem weaves_idle : (front₅ []).Weaves (program₅ 3 []) terms₅ acts₅ := by decide +kernel

theorem entry_weaves₅ : ∀ x ∈ tried₅, (front₅ x.2).Weaves (program₅ x.1 x.2) terms₅ acts₅ := by
  simp only [tried₅, List.forall_mem_cons]
  exact ⟨weaves_full, weaves_shortage, weaves_none, weaves_last, weaves_idle, nofun⟩

theorem entry_drawn₅ : ∀ x ∈ tried₅, ((front₅ x.2).loom terms₅ acts₅).Drawn (program₅ x.1 x.2).entry := by
  have three : ∀ {q : ActDecl × Plan (Θo Φ₀) Empty → Prop}, q (awaiting₅ 0) → q (awaiting₅ 1) → q (awaiting₅ 2) → ∀ e ∈ acts₅, q e := fun h₀ h₁ h₂ e he => by
    rcases List.mem_cons.1 he with rfl | he
    · exact h₀
    · rcases List.mem_cons.1 he with rfl | he
      · exact h₁
      · cases List.mem_singleton.1 he; exact h₂
  intro x hx
  refine ⟨Loom.lists_of ?_, three ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩ ⟨⟨trivial, trivial⟩, rfl, rfl⟩⟩
  simp only [tried₅, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact three rfl rfl rfl
  · exact three rfl rfl rfl
  · exact three rfl rfl rfl
  · exact fun e he => by cases List.mem_singleton.1 he; rfl
  · nofun

theorem program_formed₅ (n : Nat) (is : List Nat) : InitContract (program₅ n is) := init_of rfl fun _ => rfl

theorem sites_formed₅ : ∀ n ∈ [3, 2, 0], ∀ i ∈ [0, 1, 2], (launching₅ (Φ := Φ₀) n i).Formed (sigOf₅ i) ∧ Separate ((launching₅ (Φ := Φ₀) n i).site.early (sigOf₅ i)) := by decide +kernel

theorem program_sited₅ {n : Nat} {is : List Nat} (hn : n ∈ [3, 2, 0]) (his : ∀ i ∈ is, i ∈ [0, 1, 2]) : (program₅ n is).Sited := by
  have h₁ : (program₅ n is).sigs 51 = some (doubling 1).sig := congrArg (Option.map Func.sig) (resolves (P := program₅ n is) (F := pairOf 1) rfl (by decide +kernel))
  have h₂ : (program₅ n is).sigs 53 = some (doubling 3).sig := congrArg (Option.map Func.sig) (resolves (P := program₅ n is) (F := pairOf 3) rfl (by decide +kernel))
  have h₃ : (program₅ n is).sigs 55 = some finishing₁.sig := congrArg (Option.map Func.sig) (resolves (P := program₅ n is) (F := lastOf) rfl (by decide +kernel))
  have ops : ∀ {h : Head (Θo Φ₀) Empty} {y : Option Nat}, Sited (program₅ n is).sigs (once h y) := .op .skip .skip
  have back : ∀ p ∈ giveBack₅, Sited (program₅ n is).sigs p := fun p hp => by obtain ⟨i, -, rfl⟩ := List.mem_map.1 hp; exact ops
  have site : ∀ i ∈ [0, 1, 2], Sited (program₅ n is).sigs ((launching₅ n i).sealed (sigOf₅ i)) := fun i hi => by
    obtain ⟨g₁, g₂⟩ := sites_formed₅ n hn i hi
    refine .launched ?_ g₁ g₂ fun w hw => ?_
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact h₁
      · exact h₂
      · exact h₃
    · rcases List.mem_append.1 hw with hw | hw
      · have : w.eval = .skip := by
          simp only [launching₅, List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl <;> rfl
        rw [this]; exact .skip
      · cases List.mem_singleton.1 hw
        exact .seq ops (.seq ops (.cond (.seq ops ops) .exit))
  have scope : Sited (program₅ n is).sigs (launches₅ n is) := .scope (series_sited fun p hp => by
    obtain ⟨i, hi, hp⟩ := List.mem_flatMap.1 hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact site i (his i hi)
    · exact .register ops)
  have reduced : ∀ (l : List Nat) (acc : Opd), Sited (program₅ n is).sigs (reduction₅ l acc) := fun l => by
    induction l with
    | nil => exact fun _ => ops
    | cons i l ih => exact fun _ => .seq ops (.seq ops (ih _))
  have judged : ∀ l : List Nat, Sited (program₅ n is).sigs (judging₅ is l) := fun l => by
    induction l with
    | nil => exact reduced _ _
    | cons i l ih => exact .seq ops (.cond ih .skip)
  refine ⟨series_sited fun p hp => ?_, fun g hg => ?_⟩
  · rcases List.mem_append.1 hp with hp | hp
    · rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp <;> exact ops
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact ops
      · refine .block (.seq (.block (.seq scope (series_sited fun p hp => ?_))) (series_sited back))
        rcases List.mem_append.1 hp with hp | hp
        · rcases List.mem_append.1 hp with hp | hp
          · cases List.mem_singleton.1 hp; exact judged _
          · exact back p hp
        · cases List.mem_singleton.1 hp; exact .exit
      · exact ops
  · simp only [program₅, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops ops)))))))))))
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops ops)))))))))))
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops ops))))

theorem program_accepted₅ (m : Mach) : ∀ x ∈ tried₅, SafeConcurrent (concert (Φ := Φ₀) terms₅) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) terms₅ m ρ)) (Ext.empty (Θo Φ₀)) m (program₅ x.1 x.2) := fun x hx =>
  Front.concurrent (E := front₅ x.2) all_hold₅ (program_formed₅ x.1 x.2) (program_sited₅ (by revert x; decide) (by revert x; decide)) ⟨rfl, rfl⟩ ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ (entry_weaves₅ x hx) (entry_drawn₅ x hx)

/-- **C-NNE: each typed instance is accepted** (B1.7; B7.1; B7.35). -/
theorem doubled_typed : ∀ x ∈ tried₅, SafeConcurrent (concert (Φ := Φ₀) terms₅) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) terms₅ .typed ρ)) (Ext.empty (Θo Φ₀)) .typed (program₅ x.1 x.2) := program_accepted₅ .typed

/-- **C-NNE on the raw machine**: a statement of its own (B1.4.6–8), with the same public contracts. It does not come from the typed execution. -/
theorem doubled_raw : ∀ x ∈ tried₅, SafeConcurrent (concert (Φ := Φ₀) terms₅) (fun ρ => Woven.weaving (entryWeave (Φ := Φ₀) terms₅ .raw ρ)) (Ext.empty (Θo Φ₀)) .raw (program₅ x.1 x.2) := program_accepted₅ .raw

theorem doubled_grounded : ∀ x ∈ tried₅, (program₅ x.1 x.2).Grounded := by
  intro x hx
  simp only [tried₅, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact series_grounded (names := names₅) (fun _ => rfl) (by decide) (n := 10) (m := 22) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## The parts of its executions -/

/-- What the entry does first: its frame, the input, the zeros, and the O2 of the output. -/
def opening₅ : List (Nat × Stride) := [(0, .did (.enter [] 22)), (0, .did (.write 0 1 [1])), (0, .did (.write 0 2 [2])), (0, .did (.write 0 3 [3])), (0, .did (.write 0 4 [4])), (0, .did (.write 0 5 [5])), (0, .did (.write 1 8 [0])), (0, .did (.write 1 9 [0])), (0, .did (.write 1 11 [0])), (0, .did (.write 1 12 [0])), (0, .did (.write 1 13 [0])), (0, .did (.write 2 14 [0])), (0, .did (.write 3 15 [0])), (0, .did (.write 4 16 [0])), (0, .did (.write 5 17 [0])), (0, .did (.write 6 18 [0])), (0, .did (.write 7 19 [0])), (0, .did (.write 8 20 [0])), (0, .did (.write 9 21 [0])), (0, .split 1 [[7], [10], [13]])]

/-- The reservations of the launch number `i` (B7.3): the input, the block, the sum and the status, in this order, by observations. -/
def reserve₅ (i : Nat) : List (Nat × Stride) := [(0, .did (.derive 0 0 .observe)), (0, .did (.derive (10 + i) (7 + 3 * i) .observe)), (0, .did (.derive (2 + i) (14 + i) .observe)), (0, .did (.derive (5 + i) (17 + i) .observe))]

/-- What follows them, when `p` launches come before it: the slot is taken; the observation of the input stays, the three others are ended and replaced by modifications, in the same order, that of the block coming from the retained access; then the four accesses are yielded at the creation (B7.3, table; S2 C4). -/
def engage₅ (i p : Nat) : List (Nat × Stride) := [(0, .did (.read 8 20)), (0, .did (.write 8 20 [p + 1])), (0, .did (.release (14 + 8 * p))), (0, .did (.release (15 + 8 * p))), (0, .did (.release (16 + 8 * p))),
  (0, .did (.derive (10 + i) (7 + 3 * i) .modify)), (0, .did (.derive (2 + i) (14 + i) .modify)), (0, .did (.derive (5 + i) (17 + i) .modify)), (0, .launch (p + 1) [13 + 8 * p, 17 + 8 * p, 18 + 8 * p, 19 + 8 * p] [])]

/-- The five leaves of the output, the three sums, the three statuses, and the total. -/
def out₅ (σ : Config (Ctl (Θo Φ₀) Empty)) : List (Option Nat) := [8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21].map σ.st.V

end Ern.Corpus.ControlFlow.Doubled
