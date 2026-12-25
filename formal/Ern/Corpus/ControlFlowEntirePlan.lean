import Ern.ControlFlow.Hygiene
import Ern.Corpus.ControlFlowEntire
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
is initialized. -/
def rules : Rules where
  ty _ := 0
  valid _ v := decide (v < 100)
  owes _ v := decide (v = 40)
  mayOwe _ := true
  quiet _ := true
  rights := 6
  cap := 1
  entry := .caller :: names.flatMap (fun p => [.bound p.1, .right p.1 0 (root p.2), .place p.1 0 (root p.2)]) ++
    (List.range 6).flatMap fun x => [.live (root x), .foot (root x) (root x),
      .ini (root x) (if x = 0 then .init else .uninit), .act (root x), .excl (root x), .framed (root x)]

set_option maxRecDepth 50000 in
/-- The frontiers of the source (B3.5.5). -/
theorem frontiers : placement (decls entire) entire.skel 3000 = some (.ok inserted) := by decide +kernel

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

end Entire

end Ern.Corpus.ControlFlow
