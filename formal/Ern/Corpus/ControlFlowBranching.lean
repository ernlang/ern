import Ern.ControlFlow.Verdict
import Ern.Corpus.ControlFlowEntirePlan

/-!
# Control flow corpus: an accepted program with several executions (test module)

`source` has an automatic unit, a stored authority and a weak CAS whose two issues go to different branches: the failure reads the place 3
through the stored authority, the success writes the unit and reads it. Each branch leaves the scope with this authority as its result.

* `branching_accepted`: the program of the designated plan is accepted, from its verdict;
* `both_issues`: each issue of the CAS has an execution of the program up to its normal end;
* `branching_safe`: no pre-execution of `D(P)` has a rejected demand, whatever the observations are.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

namespace Branching

/-- The provider 0, the owner slot 1, the Atomic leaf 2, and three ordinary leaves. -/
abbrev frame' : UnitShape := [(none, 0), (none, 0), (none, 1), (none, 0), (none, 0), (none, 0)]

/-- The provider has room for one place (B2.1.4). -/
abbrev room : Sat := (limited (wK [2]) Entire.inner 1).toK.Satisfiable

instance (p : Nat) (ls : LocalShape) (s : S3) : Decidable (room p ls s) :=
  inferInstanceAs (Decidable (if p = Entire.inner.prov then load Entire.inner s + ls.length ≤ 1 else True))

abbrev Θb : Contracts := capΘ [2] room
abbrev Body := Plan Θb Empty
abbrev one (h : Head Θb Empty) (x : Option Nat := none) : Body := .op h x .skip .skip
abbrev set (d v : Nat) : Body := one (.write (.var d) (.lit (.data [v])))
abbrev get (d : Nat) (x : Option Nat := none) : Body := one (.readV (.var d)) x
/-- A sequence. -/
def all : List Body → Body
  | [] => .skip
  | [a] => a
  | a :: l => .seq a (all l)

/-- The plan. The weak CAS compares the Atomic leaf with 1. Both branches leave the scope of the unit with the stored observation 20 as the
result 40 of the block. -/
def source : Body := all [set 2 1, set 3 5, one (.derive (.var 3) .observe) (some 20), one (.install (.var 20) (.var 4)),
  .block 9 (some 40) (.scope (unitIn 1 1 10 oneCell) (all [set 10 7,
    .op (.cas (.var 2) .relaxed .relaxed false (.lit (.data [1])) (.lit (.data [9]))) (some 30)
      (all [get 20, .exit ⟨9, .ordinary, 0⟩ (some (.var 20))]) .skip,
    set 10 8, get 10, .exit ⟨9, .ordinary, 1⟩ (some (.var 20))])),
  get 40, set 3 6]

/-! ## What the static judgment reads -/

/-- The names of the entry with their places: those of the source, then the internal ones. -/
def names : List (NKey × Nat) := (List.range' 2 4).map (fun x => (nVar x, x)) ++ [(nLit 0 0, 0), (nLit 1 1, 1)]

/-- An operation on the unit goes through the owner slot, and one on the stored authority through the name of its holder (B3.2.2). -/
def decls (b : Body) : Decls where
  places := frame'
  entry := { names := names.map fun x => (x.1, .desig (root x.2) (root x.2))
             rights := (List.range 6).map fun x => (root x, { foot := [root x] }) }
  residual := fun r => decide (r = root 4)
  route := fun i => match ((b.heads[i]?).bind id).map fun h => namesOf h.skel with
    | some [10] => [inner₀ 1]
    | some [20] | some [40] => [.var 4]
    | _ => []

/-- The kind 1 is the Atomic one. No content has a duty. -/
def rules : Rules where
  ty _ := 0
  atomic := (· == 1)
  shared := (· == 1)
  sized := (· == 1)
  fixed _ := false
  valid _ v := decide (v < 100)
  owes _ _ := false
  mayOwe _ := false
  stores _ := true
  quiet _ := true
  outer _ := false
  freeable := true
  domain _ := true
  args _ := [0]
  rights := 6
  cap := 1
  entry := .caller :: names.flatMap (fun p => [.bound p.1, .right p.1 0 (root p.2), .place p.1 0 (root p.2)]) ++
    (List.range 6).flatMap fun x => [.live (root x), .foot (root x) (root x),
      .ini (root x) (if x = 0 then .init else .uninit), .act (root x), .excl (root x), .framed (root x)]

/-! ## The designated plan and its verdict -/

/-- The end that the designation inserts (B3.5.5): the O3 of the stored observation, after the read of the result. -/
def ends : List (Slot × List EndOp) := [(.after 41 false none, [.release (.var 20)])]

def designated : Body := source.insert (endsIn ends)

set_option maxRecDepth 50000 in
theorem branching_designated : designate (decls source) 3000 source = some (.ok designated) :=
  designate_of (t := ends) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
theorem branching_judged : judge (decls source) rules 3000 source = some (.ok []) :=
  judge_of branching_designated (by decide +kernel)

/-! ## The contracts -/

def env : Env := fun n => if 2 ≤ n ∧ n < 6 then some (.desig n n) else none

/-- The program of the designated plan. -/
abbrev prog : Program Θb Empty := framed frame' env 0 Entire.inner.prov 1 designated

theorem branching_init : InitContract prog where
  disjoint := fun _ _ h => h.elim
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt_zero _)⟩
  valid l v h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-- The place `i` is in the class of the kind `k`: the Atomic leaf is the place 2. -/
theorem kinded {k i : Nat} (h : k = 1 ↔ i = 2) : Kinded Θb (rules.on (decls source) designated) k i := by
  constructor <;> simp [rules, Rules.on, AtomicLeaf, testKS, ZeroAtomic, h]
  · exact fun _ => rfl
  · exact id
  · rintro rfl; exact List.mem_singleton_self _

theorem endByPlace_true (e : EndPoint) (p : EndPart) (k : Boundary) : endByPlace (fun _ => True) e p k := by
  unfold endByPlace; split <;> trivial

theorem branching_declares : (rules.on (decls source) designated).Declares Θb designated := by
  have only_cas : ∀ i h, designated.headAt i = some h → (match h with | .value _ _ | .pure _ _ | .rmw _ _ _ _ => false | _ => true) = true := by
    intro i h hi
    have hlt : i < designated.skel.size := by
      unfold Plan.headAt at hi
      split at hi
      · rename_i e; have := Plan.sub_size e; simp only [Plan.skel, Skel.size] at this; omega
      · cases hi
    have key : ∀ i < designated.skel.size, ((designated.headAt i).elim true fun h => match h with
        | .value _ _ | .pure _ _ | .rmw _ _ _ _ => false | _ => true) = true := by decide +kernel
    simpa [hi] using key i hlt
  exact {
    valid := fun _ _ h => of_decide_eq_true h
    ends := fun _ _ _ _ _ => endByPlace_true _ _ _
    releases := fun _ _ _ => endByPlace_true _ _ _
    mayOwe := fun _ _ h => h
    stores := fun _ a _ => show 50 + a % 50 < 100 by omega
    quiet := fun _ _ _ => rfl
    freeable := fun _ _ _ => ⟨trivial, trivial⟩
    value := fun _ _ _ h => nomatch only_cas _ _ h
    pure := fun _ _ _ _ h => nomatch only_cas _ _ h
    rmw := fun _ _ _ _ _ _ h => nomatch only_cas _ _ h
    cas := fun _ _ _ _ _ _ _ _ _ _ _ => trivial }

/-- The names of the entry, with the authority and the place that each designates. -/
def entryNames : List (NKey × Nat × Nat) := names.map fun x => (x.1, x.2, x.2)

theorem branching_declared : Declared (decls source) (rules.on (decls source) designated) designated Entire.inner frame' env 0 1 entryNames where
  shape := rfl
  wf := by decide
  rights := by decide
  own := fun _ _ => rfl
  kinds := fun j hj => kinded ((by decide +kernel : ∀ j < 6, kindOf (decls source) designated.skel ⟨0, j, false⟩ = 1 ↔ j = 2) j hj)
  facts := fun f => ⟨(by decide +kernel : ∀ f ∈ rules.entry, f ∈ frameFacts (decls source) designated.skel Entire.inner.prov entryNames) f,
    (by decide +kernel : ∀ f ∈ frameFacts (decls source) designated.skel Entire.inner.prov entryNames, f ∈ rules.entry) f⟩
  names := by decide
  scalars := fun x vs h => by unfold env at h; split at h <;> cases h
  env := fun x v h => by
    unfold env at h; split at h
    · cases h; simp only [LVal.Tidy, Reserve.Has, Entire.inner, List.mem_singleton]; omega
    · cases h
  reserved := fun x hx => by
    have : x ∈ [0, 1] := by simpa [Reserve.Has, Entire.inner] using hx
    exact (by decide +kernel : ∀ x ∈ [0, 1], x ∈ Decls.rootsOf frame' ∧ ((decls source).kids designated.skel ⟨0, x, false⟩).isEmpty = true) x this
  provider := rfl
  valid := by show (1 : Nat) < 100; decide
  settled := rfl

/-- The places of the unit have the kind 0, and their identities are not those of the frame. -/
theorem branching_contracted : Contracted (decls source) rules designated Entire.inner frame' env 0 1 entryNames 1 where
  init := branching_init
  declared := branching_declared
  declares := branching_declares
  capacity := (limited_capacity (wK [2]) Entire.inner 1).1
  grants := branching_declared.grants branching_init (fun i j p hj hp => kinded (by
      have hi : i < designated.skel.size := List.mem_range.1 (List.mem_filter.1 (shape_unit (Γ := decls source) (K := designated.skel) (i := i) hj)).1
      have := (by decide +kernel : ∀ i < designated.skel.size, ∀ j < ((decls source).shape designated.skel (i + 1)).length,
        kindOf (decls source) designated.skel ⟨i + 1, j, false⟩ = 0) i hi j hj
      rw [this]; simp only [frame', List.length_cons, List.length_nil] at hp; omega)) (fun _ _ _ _ _ => trivial) fun _ _ _ => trivial

/-! ## The acceptance and the executions -/

theorem source_tidy : source.Tidy Entire.inner ∧ source.peak = 1 ∧ source.Formed [] false := by
  refine ⟨?_, by decide, by decide +kernel⟩
  have u : (unitIn 1 1 10 oneCell).Tidy Entire.inner := by
    refine ⟨fun u hu => ?_, by simp [unitIn]⟩
    cases hu
    exact ⟨⟨0, rfl⟩, ⟨1, 1, by simp [Entire.inner], rfl⟩, by simp [oneCell], by decide⟩
  simp [source, all, set, get, one, Plan.Tidy, Head.Tidy, Opd.Tidy, LVal.Tidy, u]

/-- The program reaches the start of its designated plan, whose state is represented by the declared facts (B1.6, B3.6.5). -/
theorem branching_entered :
    (∃ h, Run (Step prog (.empty Θb) .typed) (.running prog.init) h (.running (framedStart frame' env 0 Entire.inner.prov 1 designated))) ∧
    Entered (decls source) (rules.on (decls source) designated) designated Entire.inner 1 (framedStart frame' env 0 Entire.inner.prov 1 designated)
      ⟨.entry, env, none, .run designated, [], 0⟩ :=
  ⟨branching_declared.run (branching_declared.inv₁ branching_init), branching_declared.entered branching_init
    (designated_formed (((designate_iff branching_designated).1 designated).1 rfl) source_tidy.2.2)
    (designated_tidy (((designate_iff branching_designated).1 designated).1 rfl) source_tidy.1)⟩

/-- **The program is accepted from its verdict** (B1.7, B3.6.6). -/
theorem branching_accepted : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (.empty Θb) .typed prog :=
  verdict_accepted branching_judged branching_designated source_tidy.2.2 source_tidy.1 (Nat.le_of_eq source_tidy.2.1) branching_contracted _

/-- **No pre-execution of `D(P)` has a rejected demand** (B1.8), whatever the value and the branch that the CAS observes. -/
theorem branching_safe {t : Trace Θb Empty} (ht : TypedPre prog (.empty Θb) t) (c : Nat) : ¬ t.Demand prog (.empty Θb) c .reject :=
  (verdict_typed branching_judged branching_designated source_tidy.2.2 source_tidy.1 (Nat.le_of_eq source_tidy.2.1) branching_contracted ht).1 c

/-- The schedule of the program whose CAS has the observation `o`, followed by the observations `os`. -/
def schedule (o : Obs) (os : List Obs) : List (Nat × Obs) :=
  solo prog 0 90 prog.init (List.replicate 8 .none ++ o :: os)
abbrev succeeds : List (Nat × Obs) := schedule (.cas 1 true) [.none, .content [8], .none, .content [5], .none, .none, .none, .none]
abbrev fails : List (Nat × Obs) := schedule (.cas 1 false) [.content [5], .none, .content [5], .none, .none, .none, .none]
abbrev differs : List (Nat × Obs) := schedule (.cas 3 false) [.content [5], .none, .content [5], .none, .none, .none, .none]

/-- **Each issue of the CAS has an execution up to the normal end of the program**: its success, its failure on the expected value, since it
is weak (S2 C40), and its failure on another value. The success alone writes the unit again and reads it; the failure alone reads the place 3 through 20. -/
theorem both_issues : ∀ ts ∈ [succeeds, fails, differs], Runs prog .typed prog.init ts ∧
    ((after prog prog.init ts).Q 0).map (·.phase) = some .completed := by decide +kernel


end Branching

end Ern.Corpus.ControlFlow
