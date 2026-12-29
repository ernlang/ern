import Ern.Corpus.ControlFlowDelivered
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a table of closures (test module)

`table[i](mut trace)`, for an index `i` that is read in memory and checked, with one public contract for both targets, which is fixed before the bodies. An entry of the table is a designation of code with its environment.

* `stepping`: the public contract: the counter that the environment designates is incremented; the trace can have any scalar content;
* `adding`: the contract of the function that the adapter calls;
* `direct`, `adapted`: two bodies; each one needs the environment that has been built for it (`Offer.keys`; B6.1.1–2; B6.12.4), which the public contract does not show;
* `stepping_conforms`: the substitution property: every function that has this contract in the table conforms to it, for each instance of the parameters and with its association;
* `table_accepted`, `twin_accepted`, `swapped_unbound`, `table_grounded`, `table_restores`, `table_selects`, `table_runs`: the acceptance, that of a table with the same code twice, the check that a wrong environment fails, the integrity at each return, both selections, and the execution.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Tables

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The public contracts -/

/-- The environment (0), its pointer (1) and its private part (2); the counter (3) and the trace (4). The external authorities are the owners of the environment, of the counter and of the trace. -/
def lent (active : Bool) : Pat where
  ext := 3
  A := [foreign, foreign, foreign, ⟨.modify, some 0, [1, 2], .frame 1, active⟩, ⟨.modify, some 1, [3], .place 1, true⟩, ⟨.modify, some 2, [4], .frame 1, active⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init, .init]
  D := [[], [4], [], [], []]
  dead := List.replicate 5 false

/-- `f(mut e, mut trace)`: the counter contains `x + 1`, in the domain of the scalars. The content of the trace after the call is not specified, and that of the private part of the environment is not described: it is only known that it owes nothing, and that the call does not change it. -/
def stepping : Terms where
  sig := { params := [⟨.modify, pair⟩, ⟨.modify, leaf⟩] }
  cases := [{ q := lent true, V := [none, none, none, some 100, none], t := ⟨[(0, .desig 3 0), (1, .desig 5 4)], [], none⟩, sums := [(100, 1, 101)], near := [(0, 1), (0, 2)], eff := [3, 4], q' := lent false, V' := [none, none, none, some 101, none] }]

/-- The counter alone. -/
def single (active : Bool) : Pat where
  ext := 1
  A := [foreign, ⟨.modify, some 0, [0], .frame 1, active⟩]
  P := [⟨none, .frame 0, 0⟩]
  I := [.init]
  D := [[]]
  dead := [false]

/-- `add(mut c, n)`: the counter contains `x + n`. -/
def adding : Terms where
  sig := { params := [⟨.modify, leaf⟩, ⟨.copy, leaf⟩] }
  cases := [{ q := single true, V := [some 100], t := ⟨[(0, .desig 1 0), (1, .data [101])], [], none⟩, sums := [(100, 101, 102)], eff := [0], q' := single false, V' := [some 102] }]

/-! ## The functions -/

def add : Func Θf Empty where
  name := 30
  sig := adding.sig
  schema := { params := [10, 12] }
  body := chained [once (.readV (.var 10)) (some 30), once (.readV (.var 12)) (some 31), once (.pure .plus [.var 30, .var 31]) (some 32), once (.write (.var 10) (.var 32))]

/-- The first body: it adds the private part of its environment, which contains 1, and writes 7 in the trace. -/
def direct : Func Θf Empty where
  name := 31
  sig := stepping.sig
  schema := { params := [10, 12] }
  body := chained [once (.pure (.field 1) [.var 10]) (some 30), once (.follow (.var 30) leaf) (some 31), once (.pure (.field 2) [.var 10]) (some 32), once (.readV (.var 32)) (some 33), once (.readV (.var 31)) (some 34), once (.pure .plus [.var 34, .var 33]) (some 35),
    once (.write (.var 31) (.var 35)), once (.write (.var 12) (datum 7))]

def bridging : Site Θf Empty := { fn := 30, site := 9, args := [{ param := 0, opd := .var 31, held := 40, taken := 41 }, { param := 1, opd := datum 1, held := 42, taken := 43 }] }

/-- The second body, an adapter: it calls `add` on the counter that its environment designates, if the private part of this environment contains 0, and writes 8 in the trace. -/
def adapted : Func Θf Empty where
  name := 32
  sig := stepping.sig
  schema := { params := [10, 12] }
  body := chained [once (.pure (.field 1) [.var 10]) (some 30), once (.follow (.var 30) leaf) (some 31), once (.pure (.field 2) [.var 10]) (some 32), once (.readV (.var 32)) (some 33), .cond (.var 33) .skip (bridging.plan add.sig), once (.write (.var 12) (datum 8))]

def sheet : Sheet := { via := [(31, [.var 10])], hints := [{ site := 9, case := 0, ia := [4, 8], iq := [3], codes := [(100, 100), (101, 1), (102, 101)] }] }

def offers : List Offer := [{ F := add, T := adding }, { F := direct, T := stepping, sheets := fun _ => sheet, shape := pair, keys := [(2, 1)] }, { F := adapted, T := stepping, sheets := fun _ => sheet, shape := pair, keys := [(2, 0)] }]

/-! ## The program -/

/-- The table: two entries, each one with a designation of code and an access to an environment. -/
abbrev table : UnitShape := [(none, 0), (some 0, 0), (some 1, 0), (some 1, 0), (some 0, 0), (some 4, 0), (some 4, 0)]

/-- The environment of `direct`: an access to the first counter, and 1. -/
def first : Literal Θf Empty where
  id := 1
  shape := pair
  fields := [{ takes := .lend (.var 1) 20 21, part := 1, into := .lit (.desig 6 7) }, { takes := .copy (.var 5) 22, part := 2, into := .lit (.desig 6 8) }]

/-- The environment of `adapted`: an access to the second counter, and 0. -/
def second : Literal Θf Empty where
  id := 2
  shape := pair
  fields := [{ takes := .lend (.var 2) 23 24, part := 1, into := .lit (.desig 7 10) }, { takes := .copy (.var 6) 25, part := 2, into := .lit (.desig 7 11) }]

/-- The entries of the table: each designation of code goes with the environment that has been built for it (B6.1.1–2). -/
def filling : Literal Θf Empty where
  id := 3
  shape := table
  fields := [{ takes := .copy (.var 7) 26, part := 2, into := .lit (.desig 8 14) }, { takes := .lend (.var 9) 27 28, part := 3, into := .lit (.desig 8 15) }, { takes := .copy (.var 8) 29, part := 5, into := .lit (.desig 8 17) }, { takes := .lend (.var 10) 30 31, part := 6, into := .lit (.desig 8 18) }]

/-- The call of the function that the entry designates, on the environment that it gives access to. -/
def invoking (n : Nat) : Site Θf Empty := { fn := .held (.var (53 + 20 * n)) stepping.sig, site := n, args := [{ param := 0, opd := .var (54 + 20 * n), held := 55 + 20 * n, taken := 56 + 20 * n }, { param := 1, opd := .var 3, held := 57 + 20 * n, taken := 58 + 20 * n }] }

/-- `table[i](mut trace)`: the index is read once, and checked before the access; the entry is read once, before the operands (B6.14.1). -/
def selecting (n : Nat) : Plan Θf Empty := chained [once (.readV (.var 4)) (some (50 + 20 * n)), once (.pure (.below 2) [.var (50 + 20 * n)]) (some (51 + 20 * n)), .cond (.var (51 + 20 * n))
  (chained [once (.pure (.slot 2 3) [.var 11, .var (50 + 20 * n)]) (some (52 + 20 * n)), once (.pure (.field 1) [.var (52 + 20 * n)]) (some (59 + 20 * n)), once (.readV (.var (59 + 20 * n))) (some (53 + 20 * n)), once (.pure (.field 2) [.var (52 + 20 * n)]) (some (60 + 20 * n)),
    once (.follow (.var (60 + 20 * n)) pair) (some (54 + 20 * n)), (invoking n).plan stepping.sig]) .skip]

/-- The counters (1, 2), the trace (3), the index (4), the constants of the environments (5, 6) and the designations of code (7, 8); the environments (9, 10) and the table (11). -/
def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 3 3), (5, .desig 4 4), (6, .desig 5 5), (9, .desig 6 6), (10, .desig 7 9), (11, .desig 8 12), (12, .desig 6 7), (13, .desig 7 10), (14, .desig 8 15), (15, .desig 8 18), (7, .desig 9 19), (8, .desig 10 20)]

/-- The accesses end in the reverse order: those of the table, then those of the environments. -/
def withdrawing : List (Plan Θf Empty) := [once (.follow (.var 15) pair) (some 40), once (.release (.var 40)), once (.follow (.var 14) pair) (some 41), once (.release (.var 41)), once (.follow (.var 13) leaf) (some 42), once (.release (.var 42)), once (.follow (.var 12) leaf) (some 43), once (.release (.var 43))]

/-- The second entry has the designation `code` and an environment whose private part is `key`. -/
def stmtsOf (code key : Nat) : List (Plan Θf Empty) := [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 20)), once (.write (.var 3) (datum 3)), once (.write (.var 4) (datum 0)), once (.write (.var 5) (datum 1)), once (.write (.var 6) (datum key)), once (.write (.var 7) (datum 31)), once (.write (.var 8) (datum code)),
  first.plan, second.plan, filling.plan, selecting 1, once (.write (.var 4) (datum 1)), selecting 2] ++ (withdrawing ++ [once (.readV (.var 1)) (some 44), once (.readV (.var 2)) (some 45)])

def shapes : UnitShape := List.replicate 6 (none, 0) ++ [(none, 0), (some 6, 0), (some 6, 0), (none, 0), (some 9, 0), (some 9, 0), (none, 0), (some 12, 0), (some 13, 0), (some 13, 0), (some 12, 0), (some 16, 0), (some 16, 0), (none, 0), (none, 0)]

def tableOf (code key : Nat) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := shapes
  entryEnv := Roles.look names
  entry := chained (stmtsOf code key)
  funs := [add, direct, adapted]

/-- The table with both functions. -/
abbrev program : Program Θf Empty := tableOf 32 0

/-- The table whose entries have the same code, and distinct instances. -/
abbrev twin : Program Θf Empty := tableOf 31 1

/-- Both sites are in the only case of the public contract, whatever they select. -/
def front : Front where
  shape := shapes
  names := names
  sheet := { via := [(74, [.var 11]), (94, [.var 11]), (40, [.var 11]), (41, [.var 11]), (42, [.var 10]), (43, [.var 9])],
             hints := [{ site := 1, case := 0, ia := [17, 0, 2, 21, 12, 22], iq := [6, 7, 8, 0, 2], codes := [(100, 5), (101, 6)] }, { site := 2, case := 0, ia := [18, 1, 2, 25, 14, 26], iq := [9, 10, 11, 1, 2], codes := [(100, 20), (101, 21)] }] }

/-- The schema of an environment (B6.3.1; B6.7.1): the access and the private part. -/
def fields : Stock := { shape := pair, grants := [{ part := 1, mode := .modify, target := leaf }] }

/-- **The contract of the callable is the one on roles** (B6.7.1): an invocation leaves the environment whole, whatever the target is. -/
theorem stepping_callable : (stepping.callable fields).contract = stepping.pact := Terms.callable_pact (by decide +kernel) fun _ => by decide +kernel

/-! ## The formation -/

theorem agreed : Agreed offers (tied offers) where
  formed := by decide +kernel
  channeled := by
    intro o ho h hh
    simp only [offers, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> cases hh
  serves := by decide +kernel

theorem program_formed (code key : Nat) : InitContract (tableOf code key) := init_of rfl fun _ => rfl

theorem program_sited (code key : Nat) : (tableOf code key).Sited := by
  have ha : (tableOf code key).sigs 30 = some add.sig := congrArg (Option.map Func.sig) (resolves (P := tableOf code key) (F := add) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited (tableOf code key).sigs (once h x) := .op .skip .skip
  have lits : ∀ {L : Literal Θf Empty}, L.Formed → (∀ f ∈ L.fields.map (·.eval), Sited (tableOf code key).sigs f) → Sited (tableOf code key).sigs L.plan := fun h₁ h₂ => .literal h₁ (fun f hf => h₂ _ (List.mem_map_of_mem hf)) .skip
  have sel : ∀ n ∈ [1, 2], Sited (tableOf code key).sigs (selecting n) := fun n hn => by
    have call : Sited (tableOf code key).sigs ((invoking n).plan stepping.sig) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
      rcases hn with rfl | rfl <;> exact .site rfl (by decide) (by decide) (silent_sited rfl)
    exact .seq ops (.seq ops (.cond (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops call))))) .skip))
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [stmtsOf, withdrawing, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ops
      | exact sel 1 (.head _)
      | exact sel 2 (.tail _ (.head _))
      | exact lits (by decide) fun f hf => by
          simp only [first, second, filling, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false, or_self] at hf
          subst hf; exact .skip
  · simp only [tableOf, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact .seq ops (.seq ops (.seq ops ops))
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops (.seq ops ops))))))
    · exact .seq ops (.seq ops (.seq ops (.seq ops (.seq (.cond .skip (.site ha (by decide) (by decide) (silent_sited rfl))) ops))))

theorem table_grounded : program.Grounded ∧ twin.Grounded :=
  ⟨front_grounded (names := names) (fun _ => rfl) (by decide) (n := 11) (m := 21) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide), front_grounded (names := names) (fun _ => rfl) (by decide) (n := 11) (m := 21) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)⟩

/-! ## The acceptance -/

theorem entry_passes : front.Passes program (offered offers) (tied offers) ∧ front.Passes twin (offered offers) (tied offers) := by decide +kernel

/-- **The program is accepted against one public contract for both targets** (B1.7; B4.3; B6.12; B6.14.1), on both machines: each site checks the private association of the function that it selects with the environment that it takes in the entry. -/
theorem table_accepted (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers (bonds offers))) (Ext.empty Θf) m program :=
  accepted_by_terms (E := front) agreed keyed_bound (program_formed _ _) (program_sited _ _) rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_passes.1

/-- **The same code with two instances** (B6.1.1–2): the table whose entries both designate `direct`, each with its own environment and its own counter, is accepted too. -/
theorem twin_accepted (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers (bonds offers))) (Ext.empty Θf) m twin :=
  accepted_by_terms (E := front) agreed keyed_bound (program_formed _ _) (program_sited _ _) rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_passes.2

/-- **The association is not the code** (B6.12.4): with the environment of `adapted`, `direct` does not pass the check of its site, although the interface and the shape are the same. -/
theorem swapped_unbound : ¬ front.Passes (tableOf 31 0) (offered offers) (tied offers) := by decide +kernel

/-- The functions of the program that have the public contract are the two targets. -/
theorem targets : ∀ o ∈ offers, o.T = stepping → o.F.name = 31 ∨ o.F.name = 32 := by
  intro o ho e
  simp only [offers, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact absurd (congrArg (fun T => T.cases.map (·.q.ext)) e) (by decide)
  · exact .inl rfl
  · exact .inr rfl

/-- **The substitution property** (B6.12.1; B6.13.1; B4.3): each function that has the public contract in the table conforms to it, for each instance of the parameters, on each environment that is associated with it. A caller that relies on this contract only can receive any of them. -/
theorem stepping_conforms (m : Mach) : ∀ o ∈ offers, o.T = stepping → Conforms offers (bonds offers) m o ∧ (tabled offers (bonds offers)).pacts o.F.name = some stepping.pact := fun o ho e => by
  refine ⟨agreed.conforms keyed_bound ho, ?_⟩
  simp only [offers, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact absurd (congrArg (fun T => T.cases.map (·.q.ext)) e) (by decide)
  · rfl
  · rfl

/-- **Each return of a target leaves the environment whole, with what a next use asks** (B6.7.1), in every execution of the program. -/
theorem table_restores {m : Mach} {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ σ' : Config (Ctl Θf Empty)} (hr : Ern.ControlFlow.Run (Step program (Ext.empty Θf) m) (.running program.init) h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step program (Ext.empty Θf) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θf Empty} {I : Invocation} {k : List (Kont Θf Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (hf : I.fn = 31 ∨ I.fn = 32) :
    ∃ e, fields.schema.Whole Θf σ'.st e ∧ (stepping.callable fields).ContractUse σ'.st e := by
  obtain ⟨_, _, e, _, -, -, -, -, -, h₁, h₂⟩ := accepted_restores (C := stepping.callable fields) (table_accepted m) hr (accepted_unlaunched (table_accepted m) (fun _ => rfl) hr) hs hq hk (by rcases hf with hf | hf <;> rw [hf, stepping_callable] <;> rfl) (by decide)
  exact ⟨e, h₁, h₂⟩

end Ern.Corpus.ControlFlow.Tables
