import Ern.Corpus.ControlFlowDelivered
import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: a view that an invocation in observation gives (test module)

`let f = { &x, n }; let v = look(&f, 1); let w = look(&f, 1); drop w; let e = look(&f, 0); drop v; drop f; x = 9`, with a public contract that is fixed before the body.

* `looking`: the contract. A success gives an observation of the external source, stored in the payload, whose origin is the capture; an error keeps nothing. Another view of the same source can be active at the entry, and stays so;
* `viewing`: the environment is whole and usable after each invocation (B6.7.1);
* `look_conforms`: the function satisfies its contract for each instance of the parameters;
* `viewing_accepted`, `viewing_grounded`: the program is accepted against this contract, on both machines;
* `viewing_restores`, `viewing_entries`, `viewing_runs`: the returns, distinct entries, and the execution, with two calls while the first view is active.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Viewing

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles

/-! ## The public contract -/

/-- The places: the environment (0), its pointer (1) and its number (2); the source (3); the destination (4), its discriminant (5) and its payload (6). -/
def places : List Place := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨some 0, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨none, .frame 0, 0⟩, ⟨some 4, .frame 0, 0⟩, ⟨some 4, .frame 0, 0⟩]

/-- Before the O6: the receiver is an observation of the whole environment, which holds an observation of the source. The external authorities are the owners of the environment, of the source and of the destination. -/
def given : Pat where
  ext := 3
  A := [foreign, foreign, foreign, ⟨.observe, some 0, [1, 2], .frame 1, true⟩, ⟨.observe, some 1, [3], .place 1, true⟩, ⟨.modify, some 2, [5, 6], .frame 1, true⟩]
  P := places
  I := [.uninit, .init, .init, .init, .uninit, .uninit, .uninit]
  D := [[], [4], [], [], [], [], []]
  dead := List.replicate 7 false

/-- After an error: nothing is retained. -/
def nothing : Pat := { given with
  A := [foreign, foreign, foreign, ⟨.observe, some 0, [1, 2], .frame 1, false⟩, ⟨.observe, some 1, [3], .place 1, true⟩, ⟨.modify, some 2, [5, 6], .frame 1, false⟩]
  I := [.uninit, .init, .init, .init, .uninit, .init, .init] }

/-- After a success: the payload holds a new observation of the source, whose origin is the capture (B6.10.3, first case). -/
def seen : Pat := { nothing with
  A := nothing.A ++ [⟨.observe, some 4, [3], .place 6, true⟩]
  D := [[], [4], [], [], [], [], [6]] }

/-- The same with another active view of the source, that another place of the caller holds (7, 8, 9). -/
def beside (p : Pat) (v : List Authority) (d : List Nat) : Pat := { p with
  A := p.A.take 6 ++ (⟨.observe, some 4, [3], .place 9, true⟩ :: v)
  P := p.P ++ [⟨none, .frame 0, 0⟩, ⟨some 7, .frame 0, 0⟩, ⟨some 7, .frame 0, 0⟩]
  I := p.I ++ [.uninit, .init, .init]
  D := [[], [4], [], [], [], [], d, [], [], [6]]
  dead := List.replicate 10 false }

def near : List (Nat × Nat) := [(0, 1), (0, 2), (4, 1), (4, 2)]

/-- `look(&f, n)`: with another number than 0, a view of the source; with 0, the error 5. In both cases the environment, the source and the other view are as before. -/
def looking : Terms where
  sig := { params := [⟨.observe, pair⟩, ⟨.copy, leaf⟩], result := some pair, channel := some twoWay }
  cases := [
    { q := given, V := [none, none, some 101, some 100, none, none, none], t := ⟨[(0, .desig 3 0), (1, .data [1])], [], some (5, 4)⟩, near := near, homes := [4], eff := [5, 6], i := .success, q' := seen, V' := [none, none, some 101, some 100, none, some 7, none],
      rets := [{ site := 6, fresh := true, origins := [1, 4], leaves := [3] }] },
    { q := given, V := [none, none, some 101, some 100, none, none, none], t := ⟨[(0, .desig 3 0), (1, .data [0])], [], some (5, 4)⟩, near := near, homes := [4], eff := [5, 6], i := .failure, q' := nothing, V' := [none, none, some 101, some 100, none, some 2, some 5] },
    { q := beside given [] [], V := [none, none, some 101, some 100, none, none, none, none, some 7, none], t := ⟨[(0, .desig 3 0), (1, .data [1])], [], some (5, 4)⟩, near := near, homes := [4], eff := [5, 6], i := .success,
      q' := beside nothing [⟨.observe, some 4, [3], .place 6, true⟩] [7], V' := [none, none, some 101, some 100, none, some 7, none, none, some 7, none], rets := [{ site := 6, fresh := true, origins := [1, 4], leaves := [3] }] },
    { q := beside given [] [], V := [none, none, some 101, some 100, none, none, none, none, some 7, none], t := ⟨[(0, .desig 3 0), (1, .data [0])], [], some (5, 4)⟩, near := near, homes := [4], eff := [5, 6], i := .failure,
      q' := beside nothing [] [], V' := [none, none, some 101, some 100, none, some 2, some 5, none, some 7, none] }]

/-- The schema of the environment (B6.3.1; B6.7.1): the pointer field, an observation, and the number. -/
def fields : Stock := { shape := pair, scalars := [2], grants := [{ part := 1, mode := .observe, target := leaf }] }

/-- **The contract of the callable is the one on roles** (B6.7.1): on both outcomes the environment is whole and satisfies what a next use asks of it. -/
theorem viewing : (looking.callable fields).contract = looking.pact := Terms.callable_pact (by decide +kernel) fun _ => by decide +kernel

/-! ## The program -/

abbrev T : ResultSlot Θf := ⟨90, 11, none, 2, 2⟩

def look : Func Θf Empty where
  name := 10
  sig := looking.sig
  schema := { params := [10, 12], result := 11, ret := 90 }
  body := .seq (once (.readV (.var 12)) (some 30)) (.cond (.var 30)
    (chained [once (.pure (.field 1) [.var 10]) (some 31), once (.follow (.var 31) leaf) (some 32), once (.derive (.var 32) .observe) (some 33), (giving T twoWay .success [(.install (.var 33) (T.out 2), none)] [] 0).plan T twoWay])
    ((giving T twoWay .failure [(.write (T.out 2) (datum 5), none)] [] 1).plan T twoWay))

/-- The capture is exercised through the environment that holds it (B3.2.3; B6.6.3, first row). -/
def sheet (n : List Nat) : Sheet := { via := [(32, [.var 10])], ex := n }

def sheets : Nat → Sheet
  | 0 => sheet [9]
  | 2 => sheet [10]
  | _ => sheet []

/-- `{ &x, n }`, in the place 2. -/
def environment : Literal Θf Empty where
  id := 1
  shape := pair
  fields := [{ takes := .share (.var 1) 20, part := 1, into := .lit (.desig 2 3) }, { takes := .copy (.var 2) 21, part := 2, into := .lit (.desig 2 4) }]

/-- `look(&f, k)`, whose result goes to the place named `d`. -/
def asking (n d k : Nat) : Site Θf Empty := { fn := 10, site := n, args := [{ param := 0, opd := .var 3, held := 30 + 5 * n, taken := 31 + 5 * n }, { param := 1, opd := datum k, held := 32 + 5 * n, taken := 33 + 5 * n }], dest := some ⟨.var d, 34 + 5 * n⟩ }

def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 2 3), (5, .desig 3 5), (6, .desig 3 6), (7, .desig 3 7), (8, .desig 4 8), (9, .desig 4 9), (10, .desig 4 10), (11, .desig 5 11), (12, .desig 5 12), (13, .desig 5 13)]

def stmts : List (Plan Θf Empty) := [once (.write (.var 1) (datum 4)), once (.write (.var 2) (datum 3)), environment.plan, (asking 1 5 1).plan look.sig, once (.readV (.var 6)) (some 60), once (.follow (.var 7) leaf) (some 61), once (.readV (.var 61)) (some 62),
  (asking 2 8 1).plan look.sig, once (.readV (.var 9)) (some 63), once (.follow (.var 10) leaf) (some 64), once (.readV (.var 64)) (some 65), once (.release (.var 64)), (asking 3 11 0).plan look.sig, once (.readV (.var 12)) (some 66), once (.readV (.var 13)) (some 67),
  once (.readV (.var 61)) (some 68), once (.release (.var 61)), once (.follow (.var 4) leaf) (some 69), once (.release (.var 69)), once (.write (.var 1) (datum 9)), once (.readV (.var 1)) (some 70)]

def shapes : UnitShape := [(none, 0), (none, 0), (none, 0), (some 2, 0), (some 2, 0), (none, 0), (some 5, 0), (some 5, 0), (none, 0), (some 8, 0), (some 8, 0), (none, 0), (some 11, 0), (some 11, 0)]

def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := shapes
  entryEnv := Roles.look names
  entry := chained stmts
  funs := [look]

/-- The cases of the sites: the second and the third ones see the first view. -/
def front : Front where
  shape := shapes
  names := names
  sheet := { via := [(61, [.var 5]), (64, [.var 8]), (69, [.var 3])], hints := [{ site := 1, case := 0, ia := [2, 0, 3, 7, 6, 8], iq := [2, 3, 4, 0, 5, 6, 7], codes := [(100, 4), (101, 3)] },
    { site := 2, case := 2, ia := [2, 0, 4, 10, 6, 11, 9], iq := [2, 3, 4, 0, 8, 9, 10, 5, 6, 7], codes := [(100, 4), (101, 3)] }, { site := 3, case := 3, ia := [2, 0, 5, 13, 6, 14, 9], iq := [2, 3, 4, 0, 11, 12, 13, 5, 6, 7], codes := [(100, 4), (101, 3)] }] }

def anyTie : Nat → Entering → Pat → List (Option Nat) → Bool := fun _ _ _ _ => true
def offers : List Offer := [{ F := look, T := looking, sheets := sheets }]

/-- The active authorities that places hold, with their origin, their leaves and their holder. -/
def held (st : Shared) : List (Nat × Option Nat × List Nat × Nat) := (List.range st.S.A.length).filterMap fun a => (st.S.A[a]?).bind fun y => match y.holder with
  | .place q => if y.active then some (a, y.origin, y.footprint, q) else none
  | .frame _ => none

/-! ## The formation -/

theorem look_channeled : look.Channeled twoWay pair := ⟨rfl, rfl, by decide, by decide, .seq (apart_rends (by decide) trivial) (.cond
  (chained_rends (l := [once (.pure (.field 1) [.var 10]) (some 31), once (.follow (.var 31) leaf) (some 32), once (.derive (.var 32) .observe) (some 33)]) (by decide) (gives_rends (by decide))) (gives_rends (by decide)))⟩

theorem look_serves : ∀ k < 4, ∀ C ∈ looking.cases[k]?, C.Serves look (offered offers) anyTie (sheets k) := by decide +kernel

theorem agreed : Agreed offers anyTie where
  formed := by decide +kernel
  channeled := by
    intro o ho h hh
    cases List.mem_singleton.1 ho
    cases hh
    exact ⟨_, look_channeled⟩
  serves := by
    intro o ho k C hC
    cases List.mem_singleton.1 ho
    exact look_serves k (lt_of_getElem? hC) C hC

theorem program_formed : InitContract program := init_of rfl fun _ => rfl

theorem program_sited : program.Sited := by
  have hb : program.sigs 10 = some look.sig := congrArg (Option.map Func.sig) (resolves (P := program) (F := look) rfl (by decide +kernel))
  have ops : ∀ {h : Head Θf Empty} {x : Option Nat}, Sited program.sigs (once h x) := .op .skip .skip
  refine ⟨chained_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [stmts, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first
      | exact ops
      | exact .site hb (by decide) (by decide) (silent_sited rfl)
      | exact .literal (by decide) (fun f hf => by
          simp only [environment, List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl <;> exact .skip) .skip
  · cases List.mem_singleton.1 hg
    refine .seq ops (.cond (chained_sited fun p hp => ?_) giving_sited)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> first | exact ops | exact giving_sited

theorem viewing_grounded : program.Grounded :=
  front_grounded (names := names) (fun _ => rfl) (by decide) (n := 6) (m := 14) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-! ## The acceptance -/

theorem entry_passes : front.Passes program (offered offers) anyTie := by decide +kernel

/-- **The program is accepted against the public contract of `look`** (B1.7; B4.3; B6.6.3; B6.9; B6.10), on both machines. -/
theorem viewing_accepted (m : Mach) : SafeAccepted (Straight.owing (entryOwing offers fun _ _ _ _ => True)) (Ext.empty Θf) m program :=
  accepted_by_terms (E := front) agreed (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) program_formed program_sited rfl ⟨⟨rfl, rfl, fun _ => rfl⟩, rfl, rfl⟩ entry_passes

/-- **The conformity of `look`, for each instance of the parameters** (B4.3; B6.6.3, first row; B6.9.4). -/
theorem look_conforms (m : Mach) : Conforms offers (fun _ _ _ _ => True) m { F := look, T := looking, sheets := sheets } := agreed.conforms (fun _ _ _ _ _ _ _ _ _ _ _ _ => trivial) (.head _)

/-- **An error declares no retention** (B6.9.4): the bound of its cases covers no dependence. -/
theorem error_retains_nothing : ∀ C ∈ looking.cases, C.i = .failure → C.rets = [] := by decide +kernel

/-- **Each return of `look` leaves the environment whole, with what a next use asks** (B6.7.1), in every execution of the program, whatever the outcome is and whether another view is active. -/
theorem viewing_restores {m : Mach} {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {σ σ' : Config (Ctl Θf Empty)} (hr : Ern.ControlFlow.Run (Step program (Ext.empty Θf) m) (.running program.init) h (.running σ))
    {o : Obs} {ls : List Label} {n : Option Nat} (hs : Step program (Ext.empty Θf) m σ (.op 0 (.core .exit) o ls n) (.running σ')) {q : Ctl Θf Empty} {I : Invocation} {k : List (Kont Θf Empty)} (hq : σ.Q 0 = some q) (hk : q.kont = .frame I :: k) (hf : I.fn = 10) :
    ∃ e, fields.schema.Whole Θf σ'.st e ∧ (looking.callable fields).ContractUse σ'.st e := by
  obtain ⟨_, _, e, _, -, -, -, -, -, h₁, h₂⟩ := accepted_restores (C := looking.callable fields) (viewing_accepted m) hr hs hq hk (by rw [hf, viewing]; rfl) (by decide)
  exact ⟨e, h₁, h₂⟩

/-- **Distinct entries under one precondition** (B4.3; B6.7.3): without a view, then with an active one, whose destination is established. -/
theorem viewing_entries (m : Mach) : Entered program m looking (fun st => held st = [(6, some 0, [0], 3)]) ∧ Entered program m looking (fun st => (held st).length = 2) :=
  ⟨entered_at (viewing_accepted m) (f := 10) rfl 44 [] (by decide +kernel), entered_at (viewing_accepted m) (f := 10) rfl 108 [] (by decide +kernel)⟩

/-! ## The execution -/

/-- **Three calls, the last two while the first view is active** (B6.7.3; B6.9.2; B6.10.3): the first and the second ones give a view of the source, which is read; the third one gives the error 5 and retains nothing. The views end before the capture, and the owner of the source then writes it. -/
theorem viewing_runs (m : Mach) : Walked (program) m [.enter [] 14, .write 0 0 [4], .write 1 1 [3], .derive 0 0 .observe, .read 1 1, .install 6 3, .write 2 4 [3], .derive 2 2 .observe, .derive 3 5 .modify, .enter [7, 8] 5, .write 9 14 [0],
      .write 10 15 [1], .read 10 15, .read 7 3, .derive 6 0 .observe, .install 12 18, .write 11 17 [7], .move 11 16 8 5, .exit, .read 3 6, .read 3 7, .read 12 0, .derive 2 2 .observe, .derive 4 8 .modify, .enter [13, 14] 5, .write 15 19 [0],
      .write 16 20 [1], .read 16 20, .read 13 3, .derive 6 0 .observe, .install 18 23, .write 17 22 [7], .move 17 21 14 8, .exit, .read 4 9, .read 4 10, .read 18 0, .release 18, .derive 2 2 .observe, .derive 5 11 .modify, .enter [19, 20] 5, .write 21 24 [0], .write 22 25 [0], .read 22 25, .write 23 28 [5], .write 23 27 [2], .move 23 26 20 11, .exit, .read 5 12, .read 5 13, .read 12 0, .release 12, .read 2 3, .release 6, .write 0 0 [9], .read 0 0, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 62 = some (.data [4]) ∧ seenAt σ 65 = some (.data [4]) ∧ seenAt σ 66 = some (.data [2]) ∧ seenAt σ 68 = some (.data [4]) ∧ seenAt σ 70 = some (.data [9]) := by
  refine walked 232 [] ?_
  decide +kernel

/-- **The relations of the views** (B6.10.3, first case; S1 §73): after the second return, each view is held by the payload of its destination, covers the source, and has the capture for origin; the capture stays in the environment. -/
theorem views_held (m : Mach) : Walked (program) m [.enter [] 14, .write 0 0 [4], .write 1 1 [3], .derive 0 0 .observe, .read 1 1, .install 6 3, .write 2 4 [3], .derive 2 2 .observe, .derive 3 5 .modify, .enter [7, 8] 5, .write 9 14 [0],
      .write 10 15 [1], .read 10 15, .read 7 3, .derive 6 0 .observe, .install 12 18, .write 11 17 [7], .move 11 16 8 5, .exit, .read 3 6, .read 3 7, .read 12 0, .derive 2 2 .observe, .derive 4 8 .modify, .enter [13, 14] 5, .write 15 19 [0],
      .write 16 20 [1], .read 16 20, .read 13 3, .derive 6 0 .observe, .install 18 23, .write 17 22 [7], .move 17 21 14 8, .exit] fun σ => held σ.st = [(6, some 0, [0], 3), (12, some 6, [0], 7), (18, some 6, [0], 10)] := by
  refine walked 151 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Viewing
