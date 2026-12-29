import Ern.Corpus.ControlFlowIntact
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a counter called twice (test module)

`let mut c = 5; let s = 3; let f = { &mut c, s }; bump(mut f); bump(mut f); drop f; c`, with a public contract that is fixed before the body: the callee adds the step to the counter, through the pointer of the environment.

* `bumping`: the contract, whose case has for parameters the identities of the environment and of the counter, and both contents;
* `counting`: the environment as the contract of the callable gives it, whole and usable after each invocation (B6.7.1);
* `bump_conforms`: the function satisfies its contract for each instance of the parameters;
* `counter_accepted`, `counter_grounded`: the program is accepted against this contract, on both machines;
* `counter_restores`: each return leaves the environment whole; `counter_entries`: two entries with distinct contents under one precondition; `counter_runs`: the execution.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Counter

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

/-- `bump(mut f)`: the counter contains `x` (100) and the step is `s` (101); after the call the counter contains their sum (102), which is in the domain of the scalars. Nothing else changes: neither the step, nor the pointer. -/
def bumping : Terms where
  sig := { params := [⟨.modify, pair⟩] }
  cases := [{ q := lent true, V := [none, none, some 101, some 100], t := ⟨[(0, .desig 2 0)], [], none⟩, sums := [(100, 101, 102)], near := [(0, 1), (0, 2)], eff := [3], q' := lent false, V' := [none, none, some 101, some 102] }]

/-- The schema of the environment (B6.3.1; B6.7.1): the pointer field and the scalar. -/
def fields : Stock := { shape := pair, scalars := [2], grants := [{ part := 1, mode := .modify, target := leaf }] }

/-- **The contract of the callable is the one on roles** (B6.7.1): at each outcome, the environment is whole and satisfies what a next use asks of it. -/
theorem counting : (bumping.callable fields).contract = bumping.pact := Terms.callable_pact (by decide +kernel) fun _ => by decide +kernel

/-! ## The program -/

def bump : Func Θf Empty where
  name := 10
  sig := { params := [⟨.modify, pair⟩] }
  schema := { params := [10] }
  body := chained [once (.pure (.field 1) [.var 10]) (some 11), once (.follow (.var 11) leaf) (some 12), once (.readV (.var 12)) (some 13), once (.pure (.field 2) [.var 10]) (some 14), once (.readV (.var 14)) (some 15),
    once (.pure .plus [.var 13, .var 15]) (some 16), once (.write (.var 12) (.var 16))]

/-- `{ &mut c, s }`, in the place 2. -/
def environment : Literal Θf Empty where
  id := 1
  shape := pair
  fields := [{ takes := .lend (.var 1) 20 21, part := 1, into := .lit (.desig 2 3) }, { takes := .copy (.var 2) 22, part := 2, into := .lit (.desig 2 4) }]

def calling (n : Nat) : Site Θf Empty := { fn := 10, site := n, args := [{ param := 0, opd := .var 3, held := 30 + 2 * n, taken := 31 + 2 * n }] }

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 2 3)]

def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0)]
  entryEnv := Roles.look names
  entry := chained [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 3)), environment.plan, (calling 1).plan bump.sig, (calling 2).plan bump.sig, once (.follow (.var 4) leaf) (some 40), once (.release (.var 40)), once (.readV (.var 1)) (some 41)]
  funs := [bump]

def offers : List Offer := [{ F := bump, T := bumping }]

/-- The cases of the sites: the contents are those of each call. -/
def front : Front where
  shape := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 0, ia := [2, 0, 6, 4], iq := [2, 3, 4, 0], codes := [(100, 5), (101, 3), (102, 8)] }, { site := 2, case := 0, ia := [2, 0, 8, 4], iq := [2, 3, 4, 0], codes := [(100, 8), (101, 3), (102, 11)] }] }

def anyTie : Nat → Entering → Pat → List (Option Nat) → Bool := fun _ _ _ _ => true

/-! ## The acceptance -/

theorem bump_serves : ∀ k < 1, ∀ C ∈ bumping.cases[k]?, C.Serves bump (offered offers) anyTie {} := by decide +kernel

theorem agreed : Agreed offers anyTie where
  formed := by decide +kernel
  channeled := by
    intro o ho h hh
    cases List.mem_singleton.1 ho
    cases hh
  serves := by
    intro o ho k C hC
    cases List.mem_singleton.1 ho
    exact bump_serves k (lt_of_getElem? hC) C hC

/-- **The conformity of `bump`, for each instance of the parameters** (B4.3; B6.6.3, fourth row): any environment and any counter of any state that contains the pattern, with any contents whose sum is a scalar. -/
theorem bump_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m { F := bump, T := bumping } := agreed.conforms (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (.head _)

theorem program_formed : InitContract program := init_of rfl fun _ => rfl

theorem bump_resolves : program.resolve 10 = some bump := resolves (P := program) (F := bump) rfl (by decide +kernel)

theorem program_sited : program.Sited := by
  have hb : program.sigs 10 = some bump.sig := congrArg (Option.map Func.sig) bump_resolves
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited program.sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ops
    · exact ops
    · refine .literal (by decide) (fun f hf => ?_) .skip
      simp only [environment, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact .skip
    · exact .site hb (by decide) (by decide) (silent_sited rfl)
    · exact .site hb (by decide) (by decide) (silent_sited rfl)
    · exact ops
    · exact ops
    · exact ops
  · cases List.mem_singleton.1 hg
    refine chained_sited fun p hp => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ops

theorem counter_grounded : program.Grounded :=
  front_grounded (names := names) (fun _ => rfl) (by decide) (n := 3) (m := 5) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

theorem entry_passes : front.Passes program (offered offers) anyTie := by decide +kernel

/-- **The program is accepted against the public contract of `bump`** (B1.7; B4.3; B6.6), on both machines. -/
theorem counter_accepted (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers fun _ _ _ _ => True)) (Ext.empty Θf) m program :=
  accepted_by_terms (E := front) agreed (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) program_formed program_sited rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_passes

/-- **Each return of `bump` leaves the environment whole, with what a next use asks** (B6.7.1), in every execution of the program. -/
theorem counter_restores {m : Mach} {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ σ' : Config (Ctl Θf Empty)} (hr : Ern.ControlFlow.Run (Step program (Ext.empty Θf) m) (.running program.init) h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step program (Ext.empty Θf) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θf Empty} {I : Invocation} {k : List (Kont Θf Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (hf : I.fn = 10) :
    ∃ e, fields.schema.Whole Θf σ'.st e ∧ (bumping.callable fields).ContractUse σ'.st e := by
  obtain ⟨_, _, e, _, -, -, -, -, -, h₁, h₂⟩ := accepted_restores (C := bumping.callable fields) (counter_accepted m) hr hs hq hk (by rw [hf, counting]; rfl) (by decide)
  exact ⟨e, h₁, h₂⟩

/-- **Two distinct entries under one precondition** (B4.3): the counter contains 5 at the first call and 8 at the second one. -/
theorem counter_entries (m : Mach) : Entered program m bumping (fun st => st.V 0 = some 5) ∧ Entered program m bumping (fun st => st.V 0 = some 8) :=
  ⟨entered_at (counter_accepted m) (f := 10) rfl 51 [] (by decide +kernel), entered_at (counter_accepted m) (f := 10) rfl 96 [] (by decide +kernel)⟩

/-! ## The execution -/

/-- **Both calls are done, and the counter is read by its owner** (B6.6.2; B6.7.1): each call follows the pointer of the environment, reads the counter and the step, and writes their sum. The O3 of the access gives the counter back, whose content is 11. -/
theorem counter_runs (m : Mach) : Walked (program) m [.enter [] 5, .write 0 0 [5], .write 1 1 [3], .derive 0 0 .observe, .read 1 1, .release 3, .derive 0 0 .modify, .install 4 3, .write 2 4 [3], .derive 2 2 .observe, .release 5,
      .derive 2 2 .modify, .enter [6] 1, .write 7 5 [0], .read 6 3, .read 4 0, .read 6 4, .write 4 0 [8], .exit, .derive 2 2 .observe, .release 8, .derive 2 2 .modify, .enter [9] 1, .write 10 6 [0], .read 9 3, .read 4 0, .read 9 4,
      .write 4 0 [11], .exit, .read 2 3, .release 4, .read 0 0, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 41 = some (.data [11]) := by
  refine walked 136 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Counter
