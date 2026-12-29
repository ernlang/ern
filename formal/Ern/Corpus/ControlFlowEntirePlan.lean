import Ern.ControlFlow.Located
import Ern.Corpus.ControlFlowEntire
import Ern.Corpus.ControlFlowStages
import Ern.Corpus.ControlFlowStatic

/-!
# Control flow corpus: the designated plan and the verdict of `entire` (test module)

The conventions are those of `Ern.Corpus.ControlFlowEntire`. The designated plan is computed from the declarations, and the
static judgment accepts it. The plan without the discharge of the duty is in `Ern.Corpus.ControlFlowEntireDuty`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

namespace Entire

/-! ## What the static judgment reads -/

/-- The names of the entry with their places: those of the source, then the internal ones. -/
def names : List (NKey × Nat) := (List.range' 2 4).map (fun x => (nVar x, x)) ++ [(nLit 0 0, 0), (nLit 1 1, 1)]

/-- The declarations: the place 4 admits a passive residual (B3.5.1); an operation on the unit goes through the owner slot, and
one on the stored authority through the name of its holder (B3.2.2). -/
def decls (b : Body) : Decls where
  places := leaves' 6
  entry := { names := names.map fun x => (x.1, .desig (root x.2) (root x.2))
             rights := (List.range 6).map fun x => (root x, { foot := [root x] }) }
  residual := fun r => decide (r = root 4)
  route := fun i => match ((b.heads[i]?).bind id).map fun h => namesOf h.skel with
    | some [10] => [inner₀ 1]
    | some [20] => [.var 4]
    | _ => []

/-- The contracts of `Θd`, and the facts of the entry of the plan: the frame holds the root of each place, and the provider only
is initialized. The write of 0 in the place 3, at the position 48, discharges the duty of the content that it overwrites. -/
def rules : Rules where
  ty _ := 0
  atomic _ := false
  fixed _ := false
  valid _ v := decide (v < 100)
  owes _ v := decide (v = 40)
  mayOwe _ := true
  stores _ := true
  quiet _ := true
  outer _ := false
  freeable := true
  settles i := if i = 48 then some true else none
  rights := 6
  cap := 1
  entry := .caller :: names.flatMap (fun p => [.bound p.1, .right p.1 0 (root p.2), .place p.1 0 (root p.2)]) ++
    (List.range 6).flatMap fun x => [.live (root x), .foot (root x) (root x),
      .ini (root x) (if x = 0 then .init else .uninit), .act (root x), .excl (root x), .framed (root x)]

/-- What the judgment reads in `rules` is guaranteed by the contracts of `Θd` (B1.1.6, B3.6.1). The plan has no local operation, no
RMW and no CAS. -/
theorem entire_declares : (rules.on (decls entire) designated).Declares Θd designated := by
  have none_local : ∀ i h, designated.headAt i = some h → (match h with
      | .value _ _ | .pure _ _ | .rmw _ _ _ _ | .cas _ _ _ _ _ _ => false | _ => true) = true := by
    intro i h hi
    have hlt : i < designated.skel.size := by
      unfold Plan.headAt at hi
      split at hi
      · rename_i e; have := Plan.sub_size e; simp only [Plan.skel, Skel.size] at this; omega
      · cases hi
    have key : ∀ i < designated.skel.size, ((designated.headAt i).elim true fun h => match h with
        | .value _ _ | .pure _ _ | .rmw _ _ _ _ | .cas _ _ _ _ _ _ => false | _ => true) = true := by decide +kernel
    simpa [hi] using key i hlt
  exact {
    valid := fun _ _ h => of_decide_eq_true h
    ends := fun _ _ _ _ h l hl e => Bool.noConfusion (show true = false from h l hl 40 e)
    releases := fun _ _ _ => trivial
    mayOwe := fun _ _ _ => rfl
    stores := fun _ a _ => show 50 + a % 50 < 100 by omega
    quiet := fun _ a _ => decide_eq_false (show ¬ 50 + a % 50 = 40 by omega)
    freeable := fun _ _ _ => ⟨trivial, trivial⟩
    value := fun _ _ _ h => nomatch none_local _ _ h
    pure := fun _ _ _ _ h => nomatch none_local _ _ h
    rmw := fun _ _ _ _ _ _ h => nomatch none_local _ _ h
    cas := fun _ _ _ _ _ _ _ _ h => nomatch none_local _ _ h }

private def entireFlow : Explored := value% (exploreFlow (decls entire) entire.skel 3000).getD ⟨[], []⟩

private def entireEdges : List (Arc × Option (List Role)) :=
  value% (orders (decls entire) entire.skel 3000 (entireFlow.steps (decls entire) entire.skel)).getD []

set_option maxRecDepth 50000 in
private theorem entire_flow : exploreFlow (decls entire) entire.skel 3000 = some entireFlow := by decide +kernel

set_option maxRecDepth 50000 in
private theorem entire_orders :
    orders (decls entire) entire.skel 3000 (entireFlow.steps (decls entire) entire.skel) = some entireEdges := by decide +kernel

set_option maxRecDepth 50000 in
private theorem entire_vertices : entireFlow.faults (decls entire) entire.skel = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem entire_edges :
    entireEdges.flatMap (fun t => t.1.faults (decls entire) entire.skel t.2) = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem entire_joins : entireFlow.forks = [] := by decide +kernel

set_option maxRecDepth 50000 in
private theorem entire_boundaries : ((slots entire.skel entireEdges).filterMap fun p =>
    if placed (decls entire) entire.skel entireEdges p = none then some (Cause.conditional p) else none) = [] := by decide +kernel

set_option maxRecDepth 50000 in
/-- The frontiers of the source (B3.5.5). -/
theorem frontiers : placement (decls entire) entire.skel 3000 = some (.ok inserted) :=
  placement_stages (by decide +kernel) (by decide +kernel) entire_flow entire_orders entire_vertices entire_edges entire_joins entire_boundaries
    (by decide +kernel)

/-- The computation of the designated plan (B3.1.1). -/
theorem entire_designated : designate (decls entire) 3000 entire = some (.ok designated) :=
  designate_of (t := inserted) frontiers rfl

set_option maxRecDepth 50000 in
/-- No obligation of the designated plan is left. -/
theorem entire_checked : designated.check (decls entire) (rules.on (decls entire) designated) 3000 = some [] := by
  decide +kernel

/-- **The verdict of the source is an acceptance, and it is that of the judgment** (B3.6.5, B3.6.6). -/
theorem entire_judged : judge (decls entire) rules 3000 entire = some (.ok []) ∧ Judged (decls entire) rules entire := by
  have h := judge_of entire_designated entire_checked
  exact ⟨h, (judge_iff h).1 rfl⟩

/-- The hygiene and the bound of the designated plan come from those of the source (B2.1.4). -/
theorem designated_fits : designated.Tidy inner ∧ designated.peak = 1 := by
  have h : Designated (decls entire) entire designated := ((designate_iff entire_designated).1 designated).1 rfl
  exact ⟨designated_tidy h entire_tidy.1, (designated_peak h).trans entire_tidy.2⟩

/-- The configuration at the start of the designated plan, after the O6 and the prefix that initializes the provider. -/
def begun : Config (Ctl Θd Empty) := after (prog designated) (prog designated).init (still 4)

/-- The control is there at the start of the designated plan, without enclosing continuation. -/
theorem begun_control : ∃ q, begun.Q 0 = some q ∧ q.phase = .entry ∧ q.cur = .run designated ∧ q.kont = [] :=
  ⟨_, rfl, rfl, rfl, rfl⟩

/-- Every execution from there stays on the graph of the designated plan (B3.5.2, B3.6.4). `entire_runs` gives such an execution
up to the normal end. -/
theorem entire_located {m : Mach} {h : List (Config (Ctl Θd Empty) × Act Θd Empty)} {σ : Config (Ctl Θd Empty)}
    (hr : Run (Step (prog designated) (.empty Θd) m) (.running begun) h (.running σ)) :
    ∃ q, σ.Q 0 = some q ∧
      ((q.phase.User ∧ ∃ n, designated.Reaches n ∧ At designated n q) ∨ q.phase = .returned ∨ q.phase = .completed) := by
  have hd : Designated (decls entire) entire designated := ((designate_iff entire_designated).1 designated).1 rfl
  obtain ⟨q, hq, hp, hc, hk⟩ := begun_control
  have h₁ : Runs (prog designated) .typed (prog designated).init (still 4) := by decide +kernel
  refine (located_plain rfl hr
    (controlLive_run (Ext.empty_lawful _) (init_contentInv (entire_init designated)).2 (runs_run h₁)) hq
    (by rw [hp]; trivial) hc hk (designated_formed hd (by decide +kernel)) (designated_callFree hd).2).resolve_left fun h => ?_
  rw [hp] at h; cases h.1

end Entire

end Ern.Corpus.ControlFlow
