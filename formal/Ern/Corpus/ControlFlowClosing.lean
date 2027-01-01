import Ern.Corpus.ControlFlowDelivered
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a closure that carries a file, ended by its own invocation (test module)

`let f = { move file, &mut log }; let r = finish(end f, 1); f = move r.charge; finish(end f, 0); log`, with a public contract that is fixed before the body. The outcome is chosen by the second operand.

* `finishing`: the contract, with one case for each outcome: a success closes the file and writes the log; an error gives back the same file, with its duty, and the same link, in its charge;
* `closing`, `file_terminable`: the callable whose environment has a duty, and its terminator (B6.8.2); `file_unterminated`: the same environment without one;
* `finish_conforms`: the function satisfies its contract for each instance of the parameters;
* `closing_accepted`, `closing_grounded`: the program is accepted against this contract, on both machines;
* `closing_settles`: T1 at each return, on both outcomes (B5.6.4; B6.8.3); `closing_entries`: distinct entries; `closing_runs`: the execution, whose charge is consumed in its turn.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Closing

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The public contract -/

/-- The result: the discriminant, then the charge of the error, which has the shape of the environment. -/
abbrev charge : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0)]
abbrev channel : Channel := { disc := 1, success := 7, failure := 2, successParts := [], failureParts := [2] }

/-- The places: the environment (0), its file (1) and its link (2); the log (3); the destination (4), its discriminant (5), and its charge (6) with the file (7) and the link (8). -/
def places : List Place := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 4, .frame 0, 0⟩, ⟨some 4, .frame 0, 0⟩, ⟨some 6, .frame 0, 0⟩, ⟨some 6, .frame 0, 0⟩]

/-- Before the O6. The external authorities are the owners of the environment, of the log and of the destination. -/
def given : Pat where
  ext := 3
  A := [foreign, foreign, foreign, ⟨.modify, some 0, [1, 2], .frame 1, true⟩, ⟨.modify, some 1, [3], .place 2, true⟩, ⟨.modify, some 2, [5, 7, 8], .frame 1, true⟩]
  P := places
  I := [.uninit, .init, .init, .init, .uninit, .uninit, .uninit, .uninit, .uninit]
  D := [[], [], [4], [], [], [], [], [], []]
  dead := List.replicate 9 false

/-- After a success: the link is ended. -/
def closed : Pat := { given with
  A := [foreign, foreign, foreign, ⟨.modify, some 0, [1, 2], .frame 1, false⟩, ⟨.modify, some 1, [3], .place 2, false⟩, ⟨.modify, some 2, [5, 7, 8], .frame 1, false⟩]
  I := [.uninit, .moved, .moved, .init, .uninit, .init, .uninit, .init, .init]
  D := List.replicate 9 [] }

/-- After an error: the same link is in the charge. -/
def kept : Pat := { closed with
  A := [foreign, foreign, foreign, ⟨.modify, some 0, [1, 2], .frame 1, false⟩, ⟨.modify, some 1, [3], .place 8, true⟩, ⟨.modify, some 2, [5, 7, 8], .frame 1, false⟩]
  D := [[], [], [], [], [], [], [], [], [4]] }

/-- `finish(end f, n)`: with 0, the file is closed and the log contains 1; with 1, the charge of the error has the same file, with its duty, and the same link to the log. In both cases the environment is consumed. -/
def finishing : Terms where
  sig := { params := [⟨.move, pair⟩, ⟨.copy, leaf⟩], result := some charge, channel := some channel, endSelf := true }
  cases := [
    { q := given, V := [none, some 49, none, some 100, none, none, none, none, none], t := ⟨[(0, .desig 3 0), (1, .data [0])], [], some (5, 4)⟩, near := [(0, 1), (0, 2), (4, 1), (4, 2), (4, 3), (4, 4)], homes := [4], eff := [1, 2, 3, 5, 7, 8], i := .success, q' := closed,
      V' := [none, none, none, some 1, none, some 7, none, some 0, some 0] },
    { q := given, V := [none, some 49, none, some 100, none, none, none, none, none], t := ⟨[(0, .desig 3 0), (1, .data [1])], [], some (5, 4)⟩, near := [(0, 1), (0, 2), (4, 1), (4, 2), (4, 3), (4, 4)], homes := [4], eff := [1, 2, 5, 7, 8], i := .failure, q' := kept,
      V' := [none, none, none, some 100, none, some 2, none, some 49, none], rets := [{ site := 7, duty := true }, { site := 8, rights := [4], origins := [1], leaves := [3] }] }]

/-! ## The program -/

abbrev T : ResultSlot Θf := ⟨90, 11, none, 3, 5⟩

def finish : Func Θf Empty where
  name := 10
  sig := finishing.sig
  schema := { params := [10, 12], result := 11, ret := 90 }
  body := .seq (once (.readV (.var 12)) (some 30)) (.cond (.var 30)
    ((giving T channel .failure [(.transfer (.var 10) (T.out 2), none)] [] 1).plan T channel)
    (chained [once (.write (.lit (.desig 1 2)) (datum 0)), once (.follow (.lit (.desig 1 3)) leaf) (some 31), once (.write (.var 31) (datum 1)), once (.release (.var 31)), (giving T channel .success [] [(3, [0]), (4, [0])] 0).plan T channel]))

/-- The link is exercised through the local of the receiver, which holds it (B3.2.3). -/
def sheet : Sheet := { via := [(31, [.var 10])] }

def anyTie : Nat → Entering → Pat → List (Option Nat) → Bool := fun _ _ _ _ => true
def offers : List Offer := [{ F := finish, T := finishing, sheets := fun _ => sheet }]

/-- `{ move file, &mut log }`, in the place 2. -/
def environment : Literal Θf Empty where
  id := 1
  shape := pair
  fields := [{ takes := .move (.var 2) 20 21, part := 1, into := .lit (.desig 2 3) }, { takes := .lend (.var 1) 22 23, part := 2, into := .lit (.desig 2 4) }]

/-- `finish(end f, k)`, whose result goes to the place named `d`. -/
def ending (n d k : Nat) : Site Θf Empty := { fn := 10, site := n, args := [{ param := 0, opd := .var 3, held := 30 + 5 * n, taken := 31 + 5 * n }, { param := 1, opd := datum k, held := 32 + 5 * n, taken := 33 + 5 * n }], dest := some ⟨.var d, 34 + 5 * n⟩ }

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (5, .desig 3 5), (6, .desig 3 6), (7, .desig 3 7), (8, .desig 4 10), (9, .desig 4 11)]

def stmts : List (Plan Θf Empty) := [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 49)), environment.plan, (ending 1 5 1).plan finish.sig, once (.readV (.var 6)) (some 60), once (.transfer (.var 7) (.var 3)),
    (ending 2 8 0).plan finish.sig, once (.readV (.var 9)) (some 61), once (.readV (.var 1)) (some 62)]

def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0), (none, 0), (some 5, 0), (some 5, 0), (some 7, 0), (some 7, 0), (none, 0), (some 10, 0), (some 10, 0), (some 12, 0), (some 12, 0)]
  entryEnv := Roles.look names
  entry := chained stmts
  funs := [finish]

def front : Front where
  shape := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0), (none, 0), (some 5, 0), (some 5, 0), (some 7, 0), (some 7, 0), (none, 0), (some 10, 0), (some 10, 0), (some 12, 0), (some 12, 0)]
  names := names
  sheet := { hints := [{ site := 1, case := 1, ia := [2, 0, 3, 10, 8, 11], iq := [2, 3, 4, 0, 5, 6, 7, 8, 9], codes := [(100, 5)] }, { site := 2, case := 0, ia := [2, 0, 4, 13, 8, 14], iq := [2, 3, 4, 0, 10, 11, 12, 13, 14], codes := [(100, 5)] }] }

/-! ## The formation -/

theorem finish_channeled : finish.Channeled channel charge := ⟨rfl, rfl, by decide, by decide, .seq (apart_rends (by decide) trivial) (.cond (gives_rends (by decide))
  (chained_rends (l := [once (.write (.lit (.desig 1 2)) (datum 0)), once (.follow (.lit (.desig 1 3)) leaf) (some 31), once (.write (.var 31) (datum 1)), once (.release (.var 31))]) (by decide) (gives_rends (by decide))))⟩

theorem agreed : Agreed offers anyTie where
  formed := by decide +kernel
  channeled := by
    intro o ho h hh
    cases List.mem_singleton.1 ho
    cases hh
    exact ⟨_, finish_channeled⟩
  serves := by decide +kernel

theorem program_formed : InitContract program := init_of rfl fun _ => rfl

theorem program_sited : program.Sited := by
  have hb : program.sigs 10 = some finish.sig := congrArg (Option.map Func.sig) (resolves (P := program) (F := finish) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited program.sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [stmts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ops
    · exact ops
    · refine .literal (by decide) (fun f hf => ?_) .skip
      simp only [environment, List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> exact .skip
    · exact .site hb (by decide) (by decide) (silent_sited rfl)
    · exact ops
    · exact ops
    · exact .site hb (by decide) (by decide) (silent_sited rfl)
    · exact ops
    · exact ops
  · cases List.mem_singleton.1 hg
    refine .seq ops (.cond giving_sited (chained_sited fun p hp => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;> first | exact ops | exact giving_sited

theorem closing_grounded : program.Grounded :=
  front_grounded (names := names) (fun _ => rfl) (by decide) (n := 5) (m := 15) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## The acceptance -/

theorem entry_passes : front.Passes program (offered offers) anyTie := by decide +kernel

/-- **The program is accepted against the public contract of `finish`** (B1.7; B4.3; B5.6.4; B6.8), on both machines. -/
theorem closing_accepted (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers fun _ _ _ _ => True)) (Ext.empty Θf) m program :=
  accepted_by_terms (E := front) agreed (plain_bound (by decide)) program_formed program_sited rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_passes

/-- **The conformity of `finish`, for each instance of the parameters** (B4.3; B5.6.4), T1 included. -/
theorem finish_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m { F := finish, T := finishing, sheets := fun _ => sheet } := agreed.conforms (plain_bound (by decide)) (.head _)

/-- The schema of the environment (B6.3.1; B6.7.1): the file, whose end is due, and the link. -/
def fields : Stock := { shape := pair, grants := [{ part := 2, mode := .modify, target := leaf }], dues := [1] }

/-- The contract of the callable is the one on roles: each invocation receives a whole environment. -/
theorem closing : (finishing.callable fields).contract = finishing.pact := Terms.callable_pact (by decide +kernel) nofun

/-- **Distinct entries under one precondition** (B4.3): the first call receives the environment that the literal has built, and the second one the one that the charge of the error has given back; the log contains 5 at both, and the discriminant of the first result is established between them. -/
theorem closing_entries (m : Mach) : Entered program m finishing (fun st => st.V 6 = none) ∧ Entered program m finishing (fun st => st.V 6 = some 2) :=
  ⟨entered_at (closing_accepted m) (f := 10) rfl 65 [] (by decide +kernel), entered_at (closing_accepted m) (f := 10) rfl 124 [] (by decide +kernel)⟩

/-- **The environment can bear a duty, and it has a terminator** (B6.8.2): `finish`, which takes it by `end self`. -/
theorem file_terminable (m : Mach) : fields.schema.Burdened Θf ∧ Terminable (Straight.owing (entryOwing offers fun _ _ _ _ => True)).table fields.schema := by
  obtain ⟨_, _, _, _, _, hp, _⟩ := (closing_entries m).1
  exact ⟨Terms.burdened (T := finishing) (by decide +kernel) nofun hp, fun _ => ⟨10, finishing.callable fields, by rw [closing]; rfl, rfl, rfl⟩⟩

/-- The same environment, received by a function that modifies it and gives it back. -/
def touching : Callable Θf Empty := { finishing.callable fields with sig := { params := [⟨.modify, pair⟩] } }

/-- **Without a function that takes it by `end self`, the closure is not terminable** (B6.8.2): a table whose functions only receive this environment without consuming it does not supply its end. The table of `touching` alone is one of them. -/
theorem file_unterminated : (∀ T : Table Θf Empty, (∀ f (C : Callable Θf Empty), T.pacts f = some C.contract → C.env = fields.schema → C.sig.endSelf = false) → ¬ Terminable T fields.schema) ∧
    ¬ Terminable ({ pacts := fun f => if f = 10 then some touching.contract else none, rely := fun _ s s' => s' = s } : Table Θf Empty) fields.schema := by
  refine ⟨fun _ hn => unterminated (file_terminable .typed).1 hn, unterminated (file_terminable .typed).1 fun f C h _ => ?_⟩
  replace h : (if f = 10 then some touching.contract else none) = some C.contract := h
  split at h
  · have e : touching.sig = C.sig := congrArg Pact.sig (Option.some.inj h)
    rw [← e]; rfl
  · cases h

/-- **T1 at each return of `finish`, on both outcomes** (B5.6.4; B6.8.3), in every execution of the program: nothing is due any more in the consumed environment; the duty of the file is discharged by its declared operation, or it is due, for the same file, in the charge of the error, where the bound of the contract
declares it. -/
theorem closing_settles {m : Mach} {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ σ' : Config (Ctl Θf Empty)} (hr : Ern.ControlFlow.Run (Step program (Ext.empty Θf) m) (.running program.init) h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step program (Ext.empty Θf) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θf Empty} {I : Invocation} {k : List (Kont Θf Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (hf : I.fn = 10) :
    ∃ (lam : finishing.pact.Param) (t : Entering) (st : Shared) (past : Past Θf Empty) (r : Nat) (i : Reply), st.S.nF = I.frame ∧ t.receiver = some r ∧ finishing.sig.Gives t σ'.st i ∧ Relinquished (finishing.pact.bound i lam 0 t st) finishing.sig t r st i past σ'.st :=
  terminated (C := finishing.callable fields) (closing_accepted m) hr (accepted_unlaunched (closing_accepted m) (fun _ => rfl) hr) hs hq hk ⟨by rw [hf, closing]; rfl, rfl, rfl⟩

/-! ## The execution -/

/-- **Both outcomes, one after the other** (B6.8.1; B6.8.3): the error gives back the file, whose content is not read, and the link; the new instance is built from the charge, and a second invocation closes the file and writes the log, which its owner reads. -/
theorem closing_runs (m : Mach) : Walked (program) m [.enter [] 15, .write 0 0 [5], .write 1 1 [49], .derive 1 1 .observe, .derive 0 0 .observe, .release 5, .release 6, .derive 1 1 .modify, .derive 0 0 .modify, .move 7 1 2 3, .release 7,
      .install 8 4, .derive 2 2 .observe, .release 9, .derive 2 2 .modify, .derive 3 5 .modify, .enter [10, 11] 10, .write 12 15 [0], .move 10 2 13 16, .write 14 19 [1], .read 14 19, .move 13 16 15 22, .write 15 21 [2], .move 15 20 11 5, .exit,
      .read 3 6, .move 3 7 2 2, .derive 2 2 .observe, .release 16, .derive 2 2 .modify, .derive 4 10 .modify, .enter [17, 18] 10, .write 19 25 [0], .move 17 2 20 26, .write 21 29 [0], .read 21 29, .write 20 27 [0], .read 20 28, .write 8 0 [1], .release 8, .write 22 31 [7], .write 22 33 [0], .write 22 34 [0], .move 22 30 18 10, .exit, .read 4 11, .read 0 0, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 60 = some (.data [2]) ∧ seenAt σ 61 = some (.data [7]) ∧ seenAt σ 62 = some (.data [1]) := by
  refine walked 179 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Closing
