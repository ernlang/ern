import Ern.Corpus.ControlFlowDelivered
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a constructor of closures (test module)

`make(mut c, mut file, mut log, n) -> ! { a: &mut *c, b: move file, c: try prepare(mut log, n) }`, with public contracts that are fixed before the bodies. In one program it fails, and the owner of the file moves it and closes it; in the other one it succeeds, and `dispose(end f)` ends the closure.

* `preparing`: the contract of `prepare`, which writes the log on both outcomes;
* `making`: that of `make`. An error leaves the file where it is, with its duty, and retains nothing; a success gives the closure, which has the file with its duty, the prepared value, and an access to the counter whose origin is, after the return, the one of the parameter;
* `disposing`, `disposed`: the invocation by `end self` that ends the closure (B6.8.2);
* `make_conforms`, `prepare_conforms`, `dispose_conforms`: each function satisfies its contract for each instance of its parameters;
* `making_accepted`, `making_grounded`: both programs are accepted against these contracts, on both machines;
* `making_settles`: T1 at each return of `dispose`. The execution is in `ControlFlowMakingPaths`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Making

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The public contracts -/

/-- The environment: the access, the file and the prepared value. -/
abbrev capsule : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]
/-- The result of the constructor: the discriminant, then the closure. The first part of the closure is that of the error. -/
abbrev outcome : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0), (some 2, 0)]
abbrev channel : Channel := { disc := 1, success := 7, failure := 2, successParts := [2], failureParts := [3] }

/-- The log (0) and the destination (1), with its discriminant (2) and its payload (3). -/
def asked : Pat where
  ext := 2
  A := [foreign, foreign, ⟨.modify, some 0, [0], .frame 1, true⟩, ⟨.modify, some 1, [2, 3], .frame 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 1, .frame 0, 0⟩, ⟨some 1, .frame 0, 0⟩]
  I := [.init, .uninit, .uninit, .uninit]
  D := [[], [], [], []]
  dead := [false, false, false, false]

def answered : Pat := { asked with
  A := [foreign, foreign, ⟨.modify, some 0, [0], .frame 1, false⟩, ⟨.modify, some 1, [2, 3], .frame 1, false⟩]
  I := [.init, .uninit, .init, .init] }

/-- `prepare(mut log, n)`: with 0, the value 4, and the log contains 1; with 1, the error 5, and the log contains 2. -/
def preparing : Terms where
  sig := { params := [⟨.modify, leaf⟩, ⟨.copy, leaf⟩], result := some pair, channel := some twoWay }
  cases := [
    { q := asked, V := [some 100, none, none, none], t := ⟨[(0, .desig 2 0), (1, .data [0])], [], some (3, 1)⟩, near := [(1, 1), (1, 2)], homes := [1], eff := [0, 2, 3], i := .success, q' := answered, V' := [some 1, none, some 7, some 4] },
    { q := asked, V := [some 100, none, none, none], t := ⟨[(0, .desig 2 0), (1, .data [1])], [], some (3, 1)⟩, near := [(1, 1), (1, 2)], homes := [1], eff := [0, 2, 3], i := .failure, q' := answered, V' := [some 2, none, some 2, some 5] }]

/-- The counter (0), the file (1) and the log (2); the destination (3), its discriminant (4) and its payload (5), with the access (6), the file (7) and the value (8). -/
def places : List Place := [⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 3, .frame 0, 0⟩, ⟨some 3, .frame 0, 0⟩, ⟨some 5, .frame 0, 0⟩, ⟨some 5, .frame 0, 0⟩, ⟨some 5, .frame 0, 0⟩]

/-- Before the O6 of `make`: the three accesses and the authority of the result. The external authorities are the owners of the four places. -/
def given : Pat where
  ext := 4
  A := [foreign, foreign, foreign, foreign, ⟨.modify, some 0, [0], .frame 1, true⟩, ⟨.modify, some 1, [1], .frame 1, true⟩, ⟨.modify, some 2, [2], .frame 1, true⟩, ⟨.modify, some 3, [4, 6, 7, 8], .frame 1, true⟩]
  P := places
  I := [.init, .init, .init, .uninit, .uninit, .uninit, .uninit, .uninit, .uninit]
  D := List.replicate 9 []
  dead := List.replicate 9 false

/-- After an error: the file is where it was. -/
def refused : Pat := { given with
  A := [foreign, foreign, foreign, foreign, ⟨.modify, some 0, [0], .frame 1, false⟩, ⟨.modify, some 1, [1], .frame 1, false⟩, ⟨.modify, some 2, [2], .frame 1, false⟩, ⟨.modify, some 3, [4, 6, 7, 8], .frame 1, false⟩]
  I := [.init, .init, .init, .uninit, .init, .uninit, .init, .init, .init] }

/-- After a success: the closure holds an access to the counter, whose origin is that of the parameter (B6.10.3; S1 §73). -/
def built : Pat := { refused with
  A := refused.A ++ [⟨.modify, some 0, [0], .place 6, true⟩]
  I := [.init, .moved, .init, .uninit, .init, .uninit, .init, .init, .init]
  D := [[], [], [], [], [], [], [8], [], []] }

def near : List (Nat × Nat) := [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5)]

/-- `make(mut c, mut file, mut log, n)`: with 0, the closure; with 1, the error 5 of `prepare`. -/
def making : Terms where
  sig := { params := [⟨.modify, leaf⟩, ⟨.modify, leaf⟩, ⟨.modify, leaf⟩, ⟨.copy, leaf⟩], result := some outcome, channel := some channel }
  cases := [
    { q := given, V := [some 100, some 49, some 101, none, none, none, none, none, none], t := ⟨[(0, .desig 4 0), (1, .desig 5 1), (2, .desig 6 2), (3, .data [0])], [], some (7, 3)⟩, near := near, homes := [3], eff := [1, 2, 4, 6, 7, 8], i := .success, q' := built,
      V' := [some 100, none, some 1, none, some 7, none, none, some 49, some 4], rets := [{ site := 6, fresh := true, origins := [0], leaves := [0] }, { site := 7, duty := true }] },
    { q := given, V := [some 100, some 49, some 101, none, none, none, none, none, none], t := ⟨[(0, .desig 4 0), (1, .desig 5 1), (2, .desig 6 2), (3, .data [1])], [], some (7, 3)⟩, near := near, homes := [3], eff := [2, 4, 6, 7, 8], i := .failure, q' := refused,
      V' := [some 100, some 49, some 2, none, some 2, none, some 5, some 0, some 0] }]

/-- The closure (0), with the access (1), the file (2) and the value (3); and the counter (4). -/
def closure : Pat where
  ext := 2
  A := [foreign, foreign, ⟨.modify, some 0, [1, 2, 3], .frame 1, true⟩, ⟨.modify, some 1, [4], .place 1, true⟩]
  P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩]
  I := [.uninit, .init, .init, .init, .init]
  D := [[], [3], [], [], []]
  dead := List.replicate 5 false

def ended : Pat := { closure with
  A := [foreign, foreign, ⟨.modify, some 0, [1, 2, 3], .frame 1, false⟩, ⟨.modify, some 1, [4], .place 1, false⟩]
  I := [.uninit, .moved, .moved, .moved, .init]
  D := List.replicate 5 [] }

/-- `dispose(end f)`: closes the file, stores the prepared value in the counter, and ends the access. -/
def disposing : Terms where
  sig := { params := [⟨.move, capsule⟩], endSelf := true }
  cases := [{ q := closure, V := [none, none, some 49, some 101, some 100], t := ⟨[(0, .desig 2 0)], [], none⟩, near := [(0, 1), (0, 2), (0, 3)], eff := [1, 2, 3, 4], q' := ended, V' := [none, none, none, none, some 101] }]

/-- The schema of the environment (B6.3.1; B6.7.1). -/
def fields : Stock := { shape := capsule, scalars := [3], grants := [{ part := 1, mode := .modify, target := leaf }], dues := [2] }

/-- The contract of the callable is the one on roles: `dispose` receives a whole environment. -/
theorem disposed : (disposing.callable fields).contract = disposing.pact := Terms.callable_pact (by decide +kernel) nofun

/-! ## The functions -/

abbrev Tp : ResultSlot Θf := ⟨90, 11, none, 2, 2⟩

def prepare : Func Θf Empty where
  name := 21
  sig := preparing.sig
  schema := { params := [10, 12], result := 11, ret := 90 }
  body := .seq (once (.readV (.var 12)) (some 30)) (.cond (.var 30)
    (chained [once (.write (.var 10) (datum 2)), (giving Tp twoWay .failure [(.write (Tp.out 2) (datum 5), none)] [] 1).plan Tp twoWay])
    (chained [once (.write (.var 10) (datum 1)), (giving Tp twoWay .success [(.write (Tp.out 2) (datum 4), none)] [] 0).plan Tp twoWay]))

abbrev T : ResultSlot Θf := ⟨90, 11, none, 3, 3⟩

/-- `try prepare(mut log, n)`, whose value goes to the place `41` (B5.3.1). -/
def prepares : Plan Θf Empty := ((⟨fallibleCall 70 70 (fun d => { fn := 21, site := 7, args := [{ param := 0, opd := .var 13, held := 76, taken := 77 }, { param := 1, opd := .var 30, held := 78, taken := 79 }], dest := d }) prepare.sig,
  [(.transfer (.var 72) (.var 41), none)], 1⟩ : Trying Θf Empty).elaborate { result := T, shape := outcome, channel := some channel, domain := ⟨1, 0⟩, residual := [(4, [0]), (5, [0])] }).getD .trap

/-- `{ a: &mut *c, b: move file, c: try prepare(mut log, n) }`, in a local. -/
def environment : Literal Θf Empty where
  id := 3
  shape := capsule
  fields := [{ takes := .lend (.var 10) 60 61, part := 1, into := .lit (.desig 4 10) }, { takes := .move (.var 12) 62 63, part := 2, into := .lit (.desig 4 11) }, { eval := prepares, takes := .nested (.var 41), part := 3, into := .lit (.desig 4 12) }]

def make : Func Θf Empty where
  name := 20
  sig := making.sig
  schema := { slots := 1, params := [10, 12, 13, 14], result := 11, locals := [(40, capsule), (41, leaf)], ret := 90 }
  body := chained [once (.readV (.var 14)) (some 30), environment.plan, (giving T channel .success [(.transfer (.var 40) (T.out 2), none)] [] 0).plan T channel]

def dispose : Func Θf Empty where
  name := 22
  sig := disposing.sig
  schema := { params := [10] }
  body := chained [once (.write (.lit (.desig 1 3)) (datum 0)), once (.follow (.lit (.desig 1 2)) leaf) (some 31), once (.readV (.lit (.desig 1 4))) (some 32), once (.write (.var 31) (.var 32)), once (.release (.var 31))]

def anyTie : Nat → Entering → Pat → List (Option Nat) → Bool := fun _ _ _ _ => true

/-- The storage of the call of `prepare` is exercised through its owner, a slot of the frame (B2.1.4; B3.2.3); the site is in the case of the outcome. -/
def sheetM (k : Nat) : Sheet :=
  { fuel := 80, via := [(70, [.lit (.desig 9 10)]), (71, [.lit (.desig 9 10)]), (72, [.lit (.desig 9 10)])], hints := [{ site := 7, case := k, ia := [6, 16, 18, 19], iq := [2, 23, 24, 25], codes := [(100, 101)] }], ex := if k = 0 then [20] else [] }

/-- The access is exercised through the local of the receiver, which holds it. -/
def sheetD : Sheet := { via := [(31, [.var 10])] }

def offers : List Offer := [{ F := prepare, T := preparing }, { F := make, T := making, sheets := sheetM }, { F := dispose, T := disposing, sheets := fun _ => sheetD }]

/-! ## The programs -/

/-- `make(mut c, mut file, mut log, k)`, whose result goes to the place 4. -/
def constructing (k : Nat) : Site Θf Empty :=
  { fn := 20, site := 1, args := [{ param := 0, opd := .var 1, held := 30, taken := 31 }, { param := 1, opd := .var 2, held := 32, taken := 33 }, { param := 2, opd := .var 3, held := 34, taken := 35 }, { param := 3, opd := datum k, held := 36, taken := 37 }],
    dest := some ⟨.var 4, 38⟩ }

def ending : Site Θf Empty := { fn := 22, site := 2, args := [{ param := 0, opd := .var 8, held := 40, taken := 41 }] }

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 3 3), (5, .desig 3 4), (6, .desig 3 5), (7, .desig 3 6), (8, .desig 4 9), (9, .desig 5 13)]

/-- What the caller does with the result: after the error, the file goes to another place of the owner, which closes it; after the success, the closure goes to a local, and is ended by its terminator. -/
def rest (fails : Bool) : List (Plan Θf Empty) :=
  if fails then [once (.readV (.var 7)) (some 71), once (.transfer (.var 2) (.var 9)), once (.readV (.var 9)) (some 72), once (.write (.var 9) (datum 0))] else [once (.transfer (.var 6) (.var 8)), ending.plan dispose.sig]

def stmts (fails : Bool) : List (Plan Θf Empty) := [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 49)), once (.write (.var 3) (datum (if fails then 0 else 3))), (constructing (if fails then 1 else 0)).plan make.sig, once (.readV (.var 5)) (some 70)] ++
  (rest fails ++ [once (.readV (.var 1)) (some 73), once (.readV (.var 3)) (some 74)])

def shapes : UnitShape := [(none, 0), (none, 0), (none, 0), (none, 0), (some 3, 0), (some 3, 0), (some 5, 0), (some 5, 0), (some 5, 0), (none, 0), (some 9, 0), (some 9, 0), (some 9, 0), (none, 0)]

def program (fails : Bool) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := shapes
  entryEnv := Roles.look names
  entry := chained (stmts fails)
  funs := [prepare, make, dispose]

/-- The cases of the sites. -/
def front (fails : Bool) : Front where
  shape := shapes
  names := names
  sheet := { hints := [{ site := 1, case := if fails then 1 else 0, ia := [0, 1, 2, 3, 9, 10, 11, 12], iq := [0, 1, 2, 3, 4, 5, 6, 7, 8], codes := [(100, 5), (101, if fails then 0 else 3)] }, { site := 2, case := 0, ia := [4, 0, 15, 13], iq := [9, 10, 11, 12, 0], codes := [(100, 5), (101, 4)] }] }

/-! ## The formation -/

theorem prepare_channeled : prepare.Channeled twoWay pair := ⟨rfl, rfl, by decide, by decide, .seq (apart_rends (by decide) trivial) (.cond
  (chained_rends (l := [once (.write (.var 10) (datum 2))]) (by decide) (gives_rends (by decide))) (chained_rends (l := [once (.write (.var 10) (datum 1))]) (by decide) (gives_rends (by decide))))⟩

/-- `try` is the consuming match whose error branch returns the injected error (B5.3.1). -/
theorem prepares_eq : prepares = (fallibleCall 70 70 (fun d => { fn := 21, site := 7, args := [{ param := 0, opd := .var 13, held := 76, taken := 77 }, { param := 1, opd := .var 30, held := 78, taken := 79 }], dest := d }) prepare.sig).plan
    ((giving T channel .failure [(.transfer (.var 72) (T.out 3), none)] [(4, [0]), (5, [0])] 1).plan T channel) (Site.line [(.transfer (.var 72) (.var 41), none)] .skip) := rfl

theorem make_channeled : make.Channeled channel outcome := by
  refine ⟨rfl, rfl, by decide, by decide, .seq (apart_rends (by decide) trivial) (.seq (.scope (staging_rends (apart_rends (by decide) trivial) fun t ht => ?_)) (gives_rends (by decide)))⟩
  simp only [environment, Literal.early, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append, List.mem_cons, Feeding.position, Option.toList, List.map_cons, List.map_nil, List.not_mem_nil, or_false] at ht
  rcases ht with (rfl | rfl) | (rfl | rfl) | rfl
  · exact .skip trivial
  · exact apart_rends (by decide) trivial
  · exact .skip trivial
  · exact apart_rends (by decide) trivial
  · show Rends T channel outcome _ prepares
    rw [prepares_eq]
    exact scrutinee_rends (apart_rends (by decide) trivial) (gives_rends (by decide)) (apart_rends (by decide) trivial)

theorem agreed : Agreed offers anyTie where
  formed := by decide +kernel
  channeled := by
    intro o ho h hh
    simp only [offers, List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl | rfl <;> cases hh
    · exact ⟨_, prepare_channeled⟩
    · exact ⟨_, make_channeled⟩
  serves := by decide +kernel

theorem program_formed (b : Bool) : InitContract (program b) := init_of rfl fun _ => rfl

theorem program_sited (b : Bool) : (program b).Sited := by
  have hr : ∀ F ∈ (program b).funs, (program b).sigs F.name = some F.sig := fun F hF => by
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hF
    rcases hF with rfl | rfl | rfl <;> exact congrArg (Option.map Func.sig) (resolves (P := program b) rfl (by decide +kernel))
  have h₁ := hr prepare (.head _)
  have h₂ := hr make (.tail _ (.head _))
  have h₃ := hr dispose (.tail _ (.tail _ (.head _)))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited (program b).sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · cases b
    all_goals
      simp only [stmts, rest, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false, Bool.false_eq_true, ite_false, ite_true] at hp
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact ops
        | exact .site h₂ (by decide) (by decide) (silent_sited rfl)
        | exact .site h₃ (by decide) (by decide) (silent_sited rfl)
    · rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
        | exact ops
        | exact .site h₂ (by decide) (by decide) (silent_sited rfl)
  · simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl
    · exact .seq ops (.cond (.seq ops giving_sited) (.seq ops giving_sited))
    · refine .seq ops (.seq (.literal (by decide) (fun f hf => ?_) .skip) giving_sited)
      simp only [environment, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact .skip
      · exact .skip
      · show Sited _ prepares
        rw [prepares_eq]
        exact scrutinee_sited (.site h₁ (by decide) (by decide) (silent_sited rfl)) giving_sited (line_sited .skip)
    · refine chained_sited fun p hp => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact ops

theorem making_grounded (b : Bool) : (program b).Grounded :=
  front_grounded (names := names) (fun _ => rfl) (show ∀ g ∈ [prepare, make, dispose], g.Local by decide) (n := 6) (m := 14) ⟨fun _ h => h, fun _ h => h⟩ (by cases b <;> decide) (by decide)

/-! ## The acceptance -/

theorem entry_passes : ∀ b, (front b).Passes (program b) (offered offers) anyTie := by decide +kernel

/-- **Both programs are accepted against the public contracts of their functions** (B1.7; B4.3; B5.4.1; B6.3; B6.4; B6.8; B6.10), on both machines. -/
theorem making_accepted (b : Bool) (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers fun _ _ _ _ => True)) (Ext.empty Θf) m (program b) :=
  accepted_by_terms (E := front b) agreed (plain_bound (by decide)) (program_formed b) (program_sited b) rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ (entry_passes b)

/-- **The conformity of `prepare`, for each instance of the parameters**, with its effect on the log on both outcomes. -/
theorem prepare_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m { F := prepare, T := preparing } := agreed.conforms (plain_bound (by decide)) (.head _)

/-- **The conformity of `make`, for each instance of the parameters** (B4.3; B6.3.2; B6.4): it relies on the public contract of `prepare` only. -/
theorem make_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m { F := make, T := making, sheets := sheetM } := agreed.conforms (plain_bound (by decide)) (.tail _ (.head _))

/-- **The conformity of `dispose`, for each instance of the parameters** (B4.3; B5.6.4). -/
theorem dispose_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m { F := dispose, T := disposing, sheets := fun _ => sheetD } := agreed.conforms (plain_bound (by decide)) (.tail _ (.tail _ (.head _)))

/-- **T1 at each return of `dispose`** (B5.6.4; B6.8.3), in every execution of the programs. -/
theorem making_settles {b : Bool} {m : Mach} {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ σ' : Config (Ctl Θf Empty)} (hr : Ern.ControlFlow.Run (Step (program b) (Ext.empty Θf) m) (.running (program b).init) h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step (program b) (Ext.empty Θf) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θf Empty} {I : Invocation} {k : List (Kont Θf Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (hf : I.fn = 22) :
    ∃ (lam : disposing.pact.Param) (t : Entering) (st : Shared) (past : Past Θf Empty) (r : Nat) (i : Reply), st.S.nF = I.frame ∧ t.receiver = some r ∧ disposing.sig.Gives t σ'.st i ∧ Relinquished (disposing.pact.bound i lam 0 t st) disposing.sig t r st i past σ'.st :=
  terminated (C := disposing.callable fields) (making_accepted b m) hr (accepted_unlaunched (making_accepted b m) (fun _ => rfl) hr) hs hq hk ⟨by rw [hf, disposed]; rfl, rfl, rfl⟩

end Ern.Corpus.ControlFlow.Making
