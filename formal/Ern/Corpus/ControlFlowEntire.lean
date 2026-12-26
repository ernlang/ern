import Ern.ControlFlow.Designate
import Ern.Corpus.ControlFlowCapacity
import Ern.Corpus.ControlFlowComplete

/-!
# Control flow corpus: an accepted program, from its source to its normal end (test module)

`entire` is a base plan with a loop, a branch, a `defer`, an `errdefer`, an automatic unit, a stored authority, an O4, a
replacement and a termination duty that is discharged. The entry frame has the provider 0 and the owner slot 1, which no name
of the source designates (B2.1.4), and the places 2 to 5, designated by the names 2 to 5. The content 40 of a leaf has a duty
that is due (B3.7.3), and the provider has room for one place.

* the designated plan, whose computation and verdict are in `Ern.Corpus.ControlFlowEntirePlan`, runs from `Program.init` to the end of the program, on both machines (`entire_runs`);
* the program has a derivation, `SafeAccepted` (`entire_accepted`). This one comes from its only execution, not from the
  verdict.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

namespace Entire

/-! ## The contracts and the program -/

/-- The reserved places: the provider and one owner slot (B2.1.4). -/
def inner : Reserve := ⟨0, [1]⟩

/-- The provider has room for one place (B2.1.4). -/
abbrev room : Sat := (limited (wK []) inner 1).toK.Satisfiable

instance (p : Nat) (ls : LocalShape) (s : S3) : Decidable (room p ls s) :=
  inferInstanceAs (Decidable (if p = inner.prov then load inner s + ls.length ≤ 1 else True))

/-- No place ends while the content 40 of one of its leaves is due (B2.3.2, B3.7.3). -/
def due : EndPoint → EndPart → Boundary → Prop
  | _, .place _ ls, _ => ∀ l ∈ ls, l.2 ≠ some 40
  | _, .authority _, _ => True

instance (e : EndPoint) (p : EndPart) (k : Boundary) : Decidable (due e p k) := by unfold due; split <;> infer_instance

abbrev Θd : Contracts := capΘ [] room due
abbrev Body := Plan Θd Empty

abbrev one (h : Head Θd Empty) (x : Option Nat := none) : Body := .op h x .skip .skip
abbrev set (d v : Nat) : Body := one (.write (.var d) (.lit (.data [v])))
abbrev get (d : Nat) (x : Option Nat := none) : Body := one (.readV (.var d)) x

/-- A sequence. -/
def all : List Body → Body
  | [] => .skip
  | [a] => a
  | a :: l => .seq a (all l)

/-- The registration of the site `s`, an `errdefer` if `e`. -/
def at_ (s : Nat) (e : Bool) (p : Body) : Body := .register { site := s, errOnly := e, region := { id := 100 + s } } p

/-- One turn: the `errdefer` clears the flag 5, the `defer` reads the unit, and a turn whose flag is not zero is left towards
the next one with the reason `Error`. -/
def turn : Body := .scope { id := 2 } <| all [at_ 0 true (set 5 0), at_ 1 false (get 10), get 5 (some 31),
  .cond (.var 31) (.exit ⟨8, .error, 1⟩ none) .skip, .exit ⟨8, .ordinary, 0⟩ none]

/-- The plan. The place 2 receives a content with a due duty, which an O4 moves to the place 3, where the write of 0 discharges
it if `d`. An observation of the place 3 is stored in the place 4 and used there. Then the content of the place 3 is replaced,
by its O12 and a write (B3.3.2). -/
def source (d : Bool) : Body := all <| [set 2 40, set 5 1,
    .scope (unitIn 1 1 10 oneCell) (all [set 10 7, .block 9 none (.loop (.block 8 none (all [get 5 (some 30),
      .cond (.var 30) turn (.exit ⟨9, .ordinary, 0⟩ none)])))]),
    one (.transfer (.var 2) (.var 3))] ++ (if d then [set 3 0] else []) ++
  [one (.derive (.var 3) .observe) (some 20), one (.install (.var 20) (.var 4)), get 20, set 4 0,
    one (.endV (.var 3)), set 3 7]

def entire : Body := source true

/-- The program of a plan: the provider is initialized before it. -/
def prog (p : Body) : Program Θd Empty where
  statics := []
  initV := fun _ => none
  locals := List.replicate 6 (none, 0)
  entryEnv := fun n => if 2 ≤ n ∧ n < 6 then some (.desig n n) else none
  entry := .seq (set₀ (inner₀ 0) [1]) p

/-! ## The designated plan -/

/-- The end that the designation inserts: the O3 of the stored observation, after its last use. -/
abbrev inserted : List (Slot × List EndOp) := [(.after 60 false none, [.release (.var 20)])]

/-- The plan with this end (`entire_designated`). -/
def designated : Body := entire.insert (endsIn inserted)

/-- The plan names no reserved place outside its unit, and it needs one place (B2.1.4). -/
theorem entire_tidy : entire.Tidy inner ∧ entire.peak = 1 := by
  refine ⟨?_, by decide⟩
  have u : (unitIn 1 1 10 oneCell).Tidy inner := by
    refine ⟨fun u hu => ?_, by simp [unitIn]⟩
    cases hu
    exact ⟨⟨0, rfl⟩, ⟨1, 1, by simp [inner], rfl⟩, by simp [oneCell], by decide⟩
  have t : ∀ i, ({ id := i } : ScopeDecl).Tidy inner := fun i => ⟨fun _ h => (nomatch h), by simp⟩
  simp [entire, source, all, turn, at_, set, get, one, Plan.Tidy, Head.Tidy, Opd.Tidy, u, t]

/-! ## The execution -/

/-- `n` transitions without an observation. -/
abbrev still (n : Nat) : List (Nat × Obs) := List.replicate n (0, .none)
abbrev seen (v : Nat) : List (Nat × Obs) := [(0, .content [v])]

/-- The schedule between the O6 and the O7 of the program: the flag is read twice in the first turn, which is left by its error
edge, then the unit is read by the `defer`, the flag is zero at the second test, and the stored observation reads 0. -/
def schedule : List (Nat × Obs) :=
  still 19 ++ seen 1 ++ still 11 ++ seen 1 ++ still 9 ++ seen 7 ++ still 15 ++ seen 0 ++ still 24 ++ seen 0 ++ still 10

/-- The configuration after the O6. -/
def opened : Config (Ctl Θd Empty) := (advance (prog designated) 0 .none (prog designated).init).2

/-- The program runs from its initial configuration to its normal end, on both machines. -/
theorem entire_runs : (∀ m ∈ [Mach.typed, .raw],
      Runs (prog designated) m (prog designated).init (still 1 ++ schedule ++ still 2)) ∧
    ((after (prog designated) (prog designated).init (still 1 ++ schedule ++ still 2)).Q 0).map (·.phase) =
      some .completed := by decide +kernel

/-- The contracts of the start hold (B1.6). -/
theorem entire_init (p : Body) : InitContract (prog p) where
  disjoint := fun _ _ h => h.elim
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt_zero _)⟩
  valid l v h := by cases h
  holders a q h := absurd h (init_no_holder _ a q)

/-- Every raw pre-execution of these programs is in `D(P)` (B1.8): their leaves are ordinary. -/
theorem entire_typed {p : Body} {t : Trace Θd Empty} (ht : PreExec₀ (prog p) (.empty Θd) t) :
    TypedPre (prog p) (.empty Θd) t := ht.typed_of_ordinary (entire_init p) fun l => by
  constructor <;> simp [AtomicLeaf, testKS]

/-- The program of the designated plan has a derivation with its boot, its normal exit fact and no unresolved transfer (B1.7).
It is drawn from the only execution of the program (`accepted_of_path`), not from the verdict. -/
theorem entire_accepted : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (Ext.empty Θd) .typed
    (prog designated) :=
  accepted_of_path (ts := schedule) (entire_init _) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Entire

end Ern.Corpus.ControlFlow
