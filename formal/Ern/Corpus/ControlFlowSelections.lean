import Ern.Corpus.ControlFlowPointers
import Ern.ControlFlow.Selection

/-!
# Control flow corpus: the calls through a table of functions (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.14.1, B6.6.2 and B6.12.4, on both machines. The entry checks an index, reads the entry of a table, prepares its operand, and calls the function that the entry has selected.

* `chosen_first`, `chosen_second`, `beyond_runs`: the two entries, and an index that is not below the length;
* `replaced_runs`: the entry of the table is replaced during the preparation, and the call enters the function that was read first; `renewed_runs`: a new designation reads the new entry;
* `stale_refused`: a selection kept as an authority on the entry, whose support has been ended by the replacement; `early_refused`: the same authority, still held, prevents the replacement, before any entry;
* `absent_silent`, `absent_refused`: an entry that names no function: the call has no request, the kernel rejects nothing, and no table of contracts makes the program acceptable;
* `foreign_silent`: an entry whose function has another signature than the one that the site presents;
* `site_formed`, `replaced_kept`: the formation of the site, and `selection_kept` on it: the preparation that replaces the entry does not change the function that is selected;
* `mismatched_refused`: two functions with one signature, and the state of the other one.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Selections

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The programs -/

/-- `put(mut x)`: writes `v`. The functions of the table have this signature. -/
def put (n v : Nat) : FuncK where
  name := n
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum v))

/-- A function with another signature. -/
def peek : FuncK where
  name := 63
  sig := { params := [⟨.observe, leaf⟩] }
  schema := { params := [10] }
  body := once (.readV (.var 10)) (some 30)

/-- The site of the call: its operand is the place 6, prepared by `p`, and its function is the one that `50` designates. -/
def site (p : PlanK) : SiteK := { fn := .held (.var 50) (put 61 7).sig, args := [{ param := 0, eval := p, opd := .var 6, held := 52, taken := 53 }] }

/-- The table is the pair 3, whose elements are the places 4 and 5, with the contents `a` and `b`. The index `i` is checked before the access to its entry, whose content is bound to `50` before the operand (B6.14.1; B6.6.2, steps 1 and 2). -/
def table (a b i : Nat) (p q : PlanK) : Program Θk Empty := scene [pair, leaf] [put 61 7, put 62 8, peek] (steps [once (.write (.var 4) (datum a)), once (.write (.var 5) (datum b)), once (.write (.var 6) (datum 1)), once (.value (some 1) (.data [i])) (some 40),
  once (.pure (.below 2) [.var 40]) (some 41), .cond (.var 41) (steps [once (.pure (.at 2) [.var 3, .var 40]) (some 42), p]) q, once (.readV (.var 6)) (some 45), once (.readV (.var 4)) (some 46)])

/-- The entry is read, then the site runs. -/
def reads (p : PlanK) : PlanK := .seq (once (.readV (.var 42)) (some 50)) ((site p).plan (put 61 7).sig)

def chosen (i : Nat) : Program Θk Empty := table 61 62 i (reads .skip) (once (.write (.var 6) (datum 0)))

/-- The preparation of the operand replaces the entry that was read. -/
def replaced : Program Θk Empty := table 61 62 0 (reads (once (.write (.var 4) (datum 62)))) .skip

/-- After the replacement, the entry is designated again. -/
def renewed : Program Θk Empty := table 61 62 0 (.seq (once (.write (.var 4) (datum 62))) (reads .skip)) .skip

/-- The selection is an authority on the entry, `51`. The entry is replaced after its end if `ended`, and the content is read through it for the call. -/
def referred (ended : Bool) : Program Θk Empty := table 61 62 0 (steps [once (.derive (.var 42) .observe) (some 51), if ended then once (.release (.var 51)) else .skip, once (.write (.var 4) (datum 62)), once (.readV (.var 51)) (some 50), (site .skip).plan (put 61 7).sig]) .skip

/-- The first entry names no function. -/
def absent : Program Θk Empty := table 9 62 0 (reads .skip) .skip

/-- The first entry names a function with another signature. -/
def foreign : Program Θk Empty := table 63 62 0 (reads .skip) .skip

/-! ## The runs -/

/-- Each index selects its entry: the operand has the value that the function of this entry writes. -/
theorem chosen_first (m : Mach) : Walked (chosen 0) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .read 3 4, .derive 4 6 .observe, .release 5, .derive 4 6 .modify, .enter [6] 1,
      .write 7 7 [0], .write 6 6 [7], .exit, .read 4 6, .read 3 4, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 45 = some (.data [7]) := by
  refine walked 62 [] ?_
  decide +kernel

theorem chosen_second (m : Mach) : Walked (chosen 1) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .read 3 5, .derive 4 6 .observe, .release 5, .derive 4 6 .modify, .enter [6] 1,
      .write 7 7 [0], .write 6 6 [8], .exit, .read 4 6, .read 3 4, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 45 = some (.data [8]) := by
  refine walked 62 [] ?_
  decide +kernel

/-- An index that is not in the table: no entry is designated, and none is read. -/
theorem beyond_runs (m : Mach) : Walked (chosen 2) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .write 4 6 [0], .read 4 6, .read 3 4,
      .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 45 = some (.data [0]) := by
  refine walked 32 [] ?_
  decide +kernel

/-- **The copy of the entry survives its replacement** (B6.14.1): the entry is 62 when the O6 is asked for, and the function 61 is entered. -/
theorem replaced_runs (m : Mach) : Walked (replaced) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .read 3 4, .write 3 4 [62], .derive 4 6 .observe, .release 5, .derive 4 6 .modify,
      .enter [6] 1, .write 7 7 [0], .write 6 6 [7], .exit, .read 4 6, .read 3 4, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ [45, 46].map (seenAt σ) = [some (.data [7]), some (.data [62])] := by
  refine walked 63 [] ?_
  decide +kernel

/-- A new designation after the replacement selects the new function. -/
theorem renewed_runs (m : Mach) : Walked (renewed) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .write 3 4 [62], .read 3 4, .derive 4 6 .observe, .release 5, .derive 4 6 .modify,
      .enter [6] 1, .write 7 7 [0], .write 6 6 [8], .exit, .read 4 6, .read 3 4, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 45 = some (.data [8]) := by
  refine walked 65 [] ?_
  decide +kernel

/-- **A stale selection** (B6.14.1): the authority on the entry has been ended for the replacement, which is legal, and the read through it is refused. The current content of the entry repairs nothing. -/
theorem stale_refused (m : Mach) : Walked (referred true) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .derive 3 4 .observe, .release 5,
      .write 3 4 [62]] (Refuses (referred true) (.read 5 4) (66, 2, 1)) := by
  refine walked 37 [] ?_
  decide +kernel

/-- **The earlier conflict**: as long as the selection holds its authority on the entry, the replacement is refused (S1 §67), and the call is not reached. -/
theorem early_refused (m : Mach) : Walked (referred false) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [61], .write 3 5 [62], .write 4 6 [1], .derive 3 4 .observe] (Refuses (referred false) (.write 3 4 [62]) (67, 1, 3)) := by
  refine walked 33 [] ?_
  decide +kernel

/-- **A selection that finds no function** (B6.14.1): the preparation has run, reservation included, and the call has no request. -/
theorem absent_silent (m : Mach) : Walked (absent) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [9], .write 3 5 [62], .write 4 6 [1], .read 3 4, .derive 4 6 .observe, .release 5,
      .derive 4 6 .modify] fun σ => Paths.pending absent σ = none ∧ standing σ = some (.entry, [1, 0], 0) := by
  refine walked 43 [] ?_
  decide +kernel

/-- The same for a function whose signature is not the one that the site presents. -/
theorem foreign_silent (m : Mach) : Walked (foreign) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 4 [63], .write 3 5 [62], .write 4 6 [1], .read 3 4, .derive 4 6 .observe, .release 5,
      .derive 4 6 .modify] fun σ => Paths.pending foreign σ = none ∧ standing σ = some (.entry, [1, 0], 0) := by
  refine walked 43 [] ?_
  decide +kernel

/-! ## The identity of the selection (B6.6.2, step 1) -/

/-- The site is formed, whether its preparation does nothing or replaces the entry that was read. -/
theorem site_formed : (site .skip).Formed (put 61 7).sig ∧ (site (once (.write (.var 4) (datum 62)))).Formed (put 61 7).sig := by decide

/-- **The function that was selected first stays selected** while the preparation replaces the entry (`selection_kept`), on every prefix of the site, from any state where the entry has been bound to the name of the function 61. -/
theorem replaced_kept {m : Mach} {σ : Config (Ctl Θk Empty)} {q : Ctl Θk Empty} {z : RunState (Ctl Θk Empty)} {h : List (Config (Ctl Θk Empty) × Act Θk Empty)} (hr : Run (Step replaced (Ext.empty Θk) m) (.running σ) h z) (hσ : ControlLive σ) (hq : σ.Q 0 = some q)
    (hu : q.phase.User) (hc : q.cur = .run ((site (once (.write (.var 4) (datum 62)))).plan (put 61 7).sig)) (he : q.env 50 = some (.data [61])) :
    ((∀ x ∈ h, ∀ q', x.1.Q 0 = some q' → Level q.kont q' → replaced.select q'.env (.held (.var 50) (put 61 7).sig) = some (put 61 7)) ∧
      ∀ q', ctlAt 0 z = some q' → Level q.kont q' → replaced.select q'.env (.held (.var 50) (put 61 7).sig) = some (put 61 7)) ∨
    ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step replaced (Ext.empty Θk) m) (.running σ) h₁ (.running σ₁) ∧ σ₁.Q 0 = some q₁ ∧ Beyond q.kont q₁ ∧
      ∀ x ∈ h₁, ∀ q', x.1.Q 0 = some q' → Level q.kont q' → replaced.select q'.env (.held (.var 50) (put 61 7).sig) = some (put 61 7) := by
  have hres : replaced.resolve 61 = some (put 61 7) := by
    have hf : (put 61 7).Formed := by decide
    unfold Program.resolve; simp [replaced, table, scene, put, peek]; exact hf
  refine selection_kept (Ext.empty_lawful m) (s := site (once (.write (.var 4) (datum 62)))) site_formed.2 hr hσ hq hu (.inr hc) ?_
  exact select_some.2 ⟨by simp [Callee.target, site, Opd.eval, he, LVal.one?]; rfl, hres, rfl⟩

/-! ## The acceptance (B6.12.4; B6.14.1) -/

/-- The control is at a call whose selection finds no function. -/
def uncalled (P : Program Θk Empty) (σ : Config (Ctl Θk Empty)) : Bool := match σ.Q 0 with
  | some q => match q.cur with
    | .run (.call cl) => decide (q.phase = .entry) && (P.select q.env cl.fn).isNone
    | _ => false
  | none => false

theorem uncalled_refused {P : Program Θk Empty} {n : Nat} (h : (walk P .typed n [] P.init []).map (fun t => uncalled P t.2) = some true) (m : Mach) (D : Dom Θk Empty) (hb : P.Bars false true := by decide) : ¬ SafeAccepted D (Ext.empty Θk) m P := by
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hs, σ, hr, -, hu⟩ : Walked P m t.1.reverse fun σ => uncalled P σ = true := walked n [] (by rw [h₁, Option.map_some, h₂]; rfl)
  unfold uncalled at hu
  cases hq : σ.Q 0 with
  | none => rw [hq] at hu; cases hu
  | some q =>
    rw [hq] at hu; dsimp only at hu
    split at hu
    · rename_i cl hc
      simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at hu
      exact unselected_refused hr (hb.unlaunched hr) hq (by rw [hu.1]; trivial) hc hu.2
    · cases hu

/-- **No table of contracts and no domain of facts makes such a program acceptable** (B6.14.1), although no request of its execution is refused. -/
theorem absent_refused (m : Mach) (D : Dom Θk Empty) : ¬ SafeAccepted D (Ext.empty Θk) m absent := uncalled_refused (n := 43) (by decide +kernel) m D

theorem foreign_refused (m : Mach) (D : Dom Θk Empty) : ¬ SafeAccepted D (Ext.empty Θk) m foreign := uncalled_refused (n := 43) (by decide +kernel) m D

/-- Two states with a tag, the places 4 and 5, and two functions with the same signature, 61 for the tag 1 and 62 for the tag 2. The function `f` receives the state `p`. -/
def matched (f p : Nat) : Program Θk Empty := scene [pair] [put 61 7, put 62 8] (steps [once (.write (.var 4) (datum 1)), once (.write (.var 5) (datum 2)), once (.value (some 1) (.data [f])) (some 50),
  ({ fn := .held (.var 50) (put 61 7).sig, args := [{ param := 0, opd := .var p, held := 52, taken := 53 }] } : SiteK).plan (put 61 7).sig])

/-- The kernel accepts both pairs: the signatures are the same. -/
theorem matched_runs (m : Mach) : Walked (matched 62 5) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .derive 3 5 .observe, .release 4, .derive 3 5 .modify, .enter [5] 1, .write 6 6 [0], .write 5 5 [8], .exit,
      .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 43 [] ?_
  decide +kernel

theorem mismatched_runs (m : Mach) : Walked (matched 62 4) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 4 [1], .write 3 5 [2], .derive 3 4 .observe, .release 4, .derive 3 4 .modify, .enter [5] 1, .write 6 6 [0], .write 5 4 [8],
      .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 43 [] ?_
  decide +kernel

/-- The control is at a call that enters the function 62 with a state whose tag is not 2. -/
def mismatch (P : Program Θk Empty) (σ : Config (Ctl Θk Empty)) : Bool := match σ.Q 0 with
  | some q => match q.cur with
    | .run (.call cl) => decide (q.phase = .entry) && (P.entering q.env cl).any fun x => decide (x.1.name = 62) && x.2.receiver.any fun r => decide (σ.st.V r ≠ some 2)
    | _ => false
  | none => false

/-- **A valid code with the state of another one** (B6.1.2; B6.12.4; B6.14.2): no table whose private association relates the function 62 to a state of the tag 2 makes the program acceptable. An equal signature, an equal shape and a legal execution do not give the association. -/
theorem mismatched_refused (m : Mach) {D : Dom Θk Empty} (hA : ∀ c t st r, D.assoc 62 c t st → t.receiver = some r → st.V r = some 2) : ¬ SafeAccepted D (Ext.empty Θk) m (matched 62 4) := by
  intro hS
  have h : (walk (matched 62 4) .typed 29 [] (matched 62 4).init []).map (fun t => mismatch (matched 62 4) t.2) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hs, σ, hr, -, hu⟩ : Walked (matched 62 4) m t.1.reverse fun σ => mismatch (matched 62 4) σ = true := walked 29 [] (by rw [h₁, Option.map_some, h₂]; rfl)
  unfold mismatch at hu
  cases hq : σ.Q 0 with
  | none => rw [hq] at hu; cases hu
  | some q =>
    rw [hq] at hu; dsimp only at hu
    split at hu
    · rename_i cl hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨K, F, t, lam, -, hen, -, -, -, has, -⟩ := accepted_selects hS hr ((show (matched 62 4).Bars false true by decide).unlaunched hr) hq (by rw [hu.1]; trivial) hc
      rw [hen] at hu
      simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at hu
      obtain ⟨-, hn, hv⟩ := hu
      cases hrc : t.receiver with
      | none => rw [hrc] at hv; cases hv
      | some r =>
        rw [hrc] at hv
        exact of_decide_eq_true hv (hA 0 t σ.st r (hn ▸ has) hrc)
    · cases hu

end Ern.Corpus.ControlFlow.Selections
