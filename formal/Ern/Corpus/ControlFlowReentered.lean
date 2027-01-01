import Ern.Corpus.ControlFlowIntact
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a recursive use of an environment (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.6.4, B6.7.1 and B6.7.4 (B-01). `again(mut f, n)` takes a view of the environment and reads the step through it, ends this view, adds the step to the counter through the pointer, and calls itself with 0 if `n` is not 0. The kernel level, with the view that is
still active and the refusal that it causes, is in `ControlFlowReinvoked`.

* `adding`: the contract, with one case for each value of `n`: the counter receives the step once, or twice;
* `reusing`: the environment as the contract of the callable gives it, whole and usable after each invocation;
* `again_conforms`, `recursion_accepted`, `recursion_grounded`: the function satisfies its contract, its own nested call included, and the program is accepted, on both machines;
* `recursion_restores`: **each return, that of the nested call included, leaves the environment whole**; `recursion_runs`: the execution, whose nested call exercises the pointer.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Reentered

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The public contract -/

/-- The environment: a pointer to the counter, and a copy of the step. The external authorities are the owner of the environment, from which the parameter derives, and that of the counter. -/
def lent (active : Bool) : Pat where
  ext := 2
  A := [foreign, foreign, ⟨.modify, some 0, [1, 2], .frame 1, active⟩, ⟨.modify, some 1, [3], .place 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init]
  D := [[], [3], [], []]
  dead := [false, false, false, false]

/-- `again(mut f, n)`: the counter contains `x` (100) and the step is `s` (101). For `n = 0` the counter then contains their sum (102); for `n = 1`, this sum and the step again (103). Both are in the domain of the scalars. -/
def adding : Terms where
  sig := { params := [⟨.modify, pair⟩, ⟨.copy, leaf⟩] }
  cases := [{ q := lent true, V := [none, none, some 101, some 100], t := ⟨[(0, .desig 2 0), (1, .data [0])], [], none⟩, sums := [(100, 101, 102)], near := [(0, 1), (0, 2)], eff := [3], q' := lent false, V' := [none, none, some 101, some 102] },
    { q := lent true, V := [none, none, some 101, some 100], t := ⟨[(0, .desig 2 0), (1, .data [1])], [], none⟩, sums := [(100, 101, 102), (102, 101, 103)], near := [(0, 1), (0, 2)], eff := [3], q' := lent false, V' := [none, none, some 101, some 103] }]

/-- The schema of the environment (B6.3.1; B6.7.1): the pointer field and the scalar. -/
def fields : Stock := { shape := pair, scalars := [2], grants := [{ part := 1, mode := .modify, target := leaf }] }

/-- **The contract of the callable is the one on roles** (B6.7.1): at each outcome, the environment is whole and satisfies what a next use asks of it. -/
theorem reusing : (adding.callable fields).contract = adding.pact := Terms.callable_pact (by decide +kernel) fun _ => by decide +kernel

/-! ## The program -/

/-- The nested call. -/
def inner : Site Θf Empty := { fn := 10, site := 7, args := [{ param := 0, opd := .var 10, held := 40, taken := 41 }, { param := 1, opd := datum 0, held := 42, taken := 43 }] }

def again : Func Θf Empty where
  name := 10
  sig := { params := [⟨.modify, pair⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 9] }
  body := chained [once (.derive (.var 10) .observe) (some 17), once (.pure (.field 2) [.var 17]) (some 14), once (.readV (.var 14)) (some 15), once (.release (.var 17)),
    once (.pure (.field 1) [.var 10]) (some 11), once (.follow (.var 11) leaf) (some 12), once (.readV (.var 12)) (some 13), once (.pure .plus [.var 13, .var 15]) (some 16), once (.write (.var 12) (.var 16)),
    once (.readV (.var 9)) (some 18), .cond (.var 18) (inner.plan { params := [⟨.modify, pair⟩, ⟨.copy, leaf⟩] }) .skip]

/-- `{ &mut c, s }`, in the place 2. -/
def environment : Literal Θf Empty where
  id := 1
  shape := pair
  fields := [{ takes := .lend (.var 1) 20 21, part := 1, into := .lit (.desig 2 3) }, { takes := .copy (.var 2) 22, part := 2, into := .lit (.desig 2 4) }]

def outer : Site Θf Empty := { fn := 10, site := 1, args := [{ param := 0, opd := .var 3, held := 32, taken := 33 }, { param := 1, opd := datum 1, held := 34, taken := 35 }] }

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 2 3)]

def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0)]
  entryEnv := Roles.look names
  entry := chained [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 3)), environment.plan, outer.plan again.sig, once (.follow (.var 4) leaf) (some 40), once (.release (.var 40)), once (.readV (.var 1)) (some 41)]
  funs := [again]

def offers : List Offer := [{ F := again, T := adding, sheets := fun _ => { hints := [{ site := 7, case := 0, ia := [2, 1, 8, 3], iq := [0, 1, 2, 3], codes := [(100, 102), (101, 101), (102, 103)] }] } }]

/-- The cases of the sites: the contents are those of each call. -/
def front : Front where
  shape := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 1, ia := [2, 0, 6, 4], iq := [2, 3, 4, 0], codes := [(100, 5), (101, 3), (102, 8), (103, 11)] }] }

def anyTie : Nat → Entering → Pat → List (Option Nat) → Bool := fun _ _ _ _ => true

/-! ## The acceptance -/

theorem agreed : Agreed offers anyTie where
  formed := by decide +kernel
  channeled := by
    intro o ho h hh
    cases List.mem_singleton.1 ho
    cases hh
  serves := by decide +kernel

/-- **The conformity of `again`, for each instance of the parameters and each value of `n`** (B4.3; B6.7.4): any environment and any counter of any state that contains the pattern, with any contents whose sum is a scalar. -/
theorem again_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m offers[0] := agreed.conforms (plain_bound (by decide)) (.head _)

theorem program_formed : InitContract program := init_of rfl fun _ => rfl

theorem again_resolves : program.resolve 10 = some again := resolves (P := program) (F := again) rfl (by decide +kernel)

theorem program_sited : program.Sited := by
  have hb : program.sigs 10 = some again.sig := congrArg (Option.map Func.sig) again_resolves
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited program.sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ops
    · exact ops
    · refine .literal (by decide) (fun f hf => ?_) .skip
      simp only [environment, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact .skip
    · exact .site hb (by decide) (by decide) (silent_sited rfl)
    · exact ops
    · exact ops
    · exact ops
  · cases List.mem_singleton.1 hg
    refine chained_sited fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | exact .cond (.site hb (by decide) (by decide) (silent_sited rfl)) .skip

theorem recursion_grounded : program.Grounded :=
  front_grounded (names := names) (fun _ => rfl) (by decide) (n := 3) (m := 5) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

theorem entry_passes : front.Passes program (offered offers) anyTie := by decide +kernel

/-- **The program is accepted against the public contract of `again`** (B1.7; B4.3; B6.6), on both machines. -/
theorem recursion_accepted (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers fun _ _ _ _ => True)) (Ext.empty Θf) m program :=
  accepted_by_terms (E := front) agreed (plain_bound (by decide)) program_formed program_sited rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_passes

/-- **`Whole` at each return** (B-01; B6.7.1), that of the nested call before that of the outer one, in every execution of the program, with what a next use asks. -/
theorem recursion_restores {m : Mach} {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ σ' : Config (Ctl Θf Empty)} (hr : Ern.ControlFlow.Run (Step program (Ext.empty Θf) m) (.running program.init) h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step program (Ext.empty Θf) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θf Empty} {I : Invocation} {k : List (Kont Θf Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (hf : I.fn = 10) :
    ∃ e, fields.schema.Whole Θf σ'.st e ∧ (adding.callable fields).ContractUse σ'.st e := by
  obtain ⟨_, _, e, _, -, -, -, -, -, h₁, h₂⟩ := accepted_restores (C := adding.callable fields) (recursion_accepted m) hr (accepted_unlaunched (recursion_accepted m) (fun _ => rfl) hr) hs hq hk (by rw [hf, reusing]; rfl) (by decide)
  exact ⟨e, h₁, h₂⟩

/-- The nested entry has the counter that the outer one has written. -/
theorem recursion_entries (m : Mach) : Entered program m adding (fun st => st.V 0 = some 5) ∧ Entered program m adding (fun st => st.V 0 = some 8) :=
  ⟨entered_at (recursion_accepted m) (f := 10) rfl 53 [] (by decide +kernel), entered_at (recursion_accepted m) (f := 10) rfl 111 [] (by decide +kernel)⟩

/-! ## The execution -/

/-- **The recursive call exercises the pointer of the same environment**, after the end of the view (B6.7.4). The O3 of the access gives the counter back, whose content is 11. -/
theorem recursion_runs (m : Mach) : Walked (program) m [.enter [] 5, .write 0 0 [5], .write 1 1 [3], .derive 0 0 .observe, .read 1 1, .release 3, .derive 0 0 .modify, .install 4 3, .write 2 4 [3], .derive 2 2 .observe, .release 5,
      .derive 2 2 .modify, .enter [6] 2, .write 7 5 [0], .write 8 6 [1], .derive 6 2 .observe, .read 9 4, .release 9, .read 6 3, .read 4 0, .write 4 0 [8], .read 8 6, .derive 6 2 .observe, .release 10, .derive 6 2 .modify, .enter [11] 2,
      .write 12 7 [0], .write 13 8 [0], .derive 11 2 .observe, .read 14 4, .release 14, .read 11 3, .read 4 0, .write 4 0 [11], .read 13 8, .exit, .exit, .read 2 3, .release 4, .read 0 0, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [11]) := by
  refine walked 168 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Reentered
