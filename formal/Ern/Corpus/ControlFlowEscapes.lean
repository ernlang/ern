import Ern.Corpus.ControlFlowPointers
import Ern.ControlFlow.Escape

/-!
# Control flow corpus: the paths of a dependence to the caller (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.9.4, on both machines. A function receives an observation of the place 3 and gives a value to the place 4 of its caller. The seven paths of the specification:

* a dependence that an O5 has attached to a local, which is then moved; an access that an O8 has stored in a local, which is moved at once, through another local, or through two; the same access, ended before the move; an O8 of a nested call in the received place, or in a local that is then moved;
* `path_runs`: the kernel accepts each of them; `path_undeclared`: no table that declares nothing for this function accepts the program, for the six paths that leave a dependence; `path_accepted`: with a bound that names it, each is accepted;
* `ended_accepted`: the path whose access was ended is accepted with the empty bound: the contents that remain are a residue, and `accepted_retains_nothing` applies.

* `joint_*`: a partial O4, a storage whose owner changes, a dependence on a distinct place, its support, and the holders that survive, on one trajectory (B6.9.5).

The dependence that reaches a place through a stored right, which no operand designates, is in `ControlFlowPointers` (`linked_undeclared`, `linked_accepted`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Escapes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- The paths of B6.9.4, in the order of the text; `ended` is the contrast. -/
inductive Path where
  | attached
  | direct
  | through
  | twice
  | ended
  | nested
  | inner
deriving DecidableEq

/-- `stow(&x, mut d)`: stores in `d` an observation of `x`. -/
def stow : FuncK where
  name := 55
  sig := { params := [⟨.observe, leaf⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 12] }
  body := .seq (once (.derive (.var 10) .observe) (some 30)) (once (.install (.var 30) (.var 12)))

/-- `stow(&x, mut d)` for the place that `d` names. -/
def stowing (d : Nat) : PlanK := ({ fn := 55, args := [{ param := 0, opd := .var 10, held := 60, taken := 61 }, { param := 1, opd := .var d, held := 62, taken := 63 }] } : SiteK).plan stow.sig

/-- An observation of `x` is stored in the local 70. -/
def storing : PlanK := .seq (once (.derive (.var 10) .observe) (some 31)) (once (.install (.var 31) (.var 70)))

def moving (l : List Nat) : PlanK := steps ((l.zip l.tail).map fun x => once (.transfer (.var x.1) (.var x.2)))

/-- `give(&x, mut d)`, by the path `r`. -/
def give (r : Path) : FuncK where
  name := 56
  sig := { params := [⟨.observe, leaf⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 12], locals := [(70, leaf), (71, leaf), (72, leaf)] }
  body := match r with
    | .attached => steps [once (.write (.var 70) (datum 7)), once (.depend (.var 70) (.var 10)), moving [70, 12]]
    | .direct => .seq storing (moving [70, 12])
    | .through => .seq storing (moving [70, 71, 12])
    | .twice => .seq storing (moving [70, 71, 72, 12])
    | .ended => steps [storing, once (.follow (.var 70) leaf) (some 32), once (.release (.var 32)), moving [70, 12]]
    | .nested => stowing 12
    | .inner => .seq (stowing 70) (moving [70, 12])

/-- The place 3 is the source, and the place 4 receives the value. -/
def path (r : Path) : Program Θk Empty := scene [leaf, leaf] [give r, stow] (.seq (once (.write (.var 3) (datum 1)))
  (({ fn := 56, args := [{ param := 0, opd := .var 3, held := 52, taken := 53 }, { param := 1, opd := .var 4, held := 54, taken := 55 }] } : SiteK).plan (give r).sig))

/-! ## The seven executions -/

/-- The place 4 holds the authority `x`, whose origin is the root of the place 3 since the O7 (S1 §73.4), and has it as its anchor. -/
def stands (σ : Config (Ctl Θk Empty)) (x : Nat) : Prop := σ.st.S.D 4 = [x] ∧ (σ.st.S.A[x]?).map (fun y => (y.origin, decide (y.holder = .place 4))) = some (some 3, true)

instance (σ : Config (Ctl Θk Empty)) (x : Nat) : Decidable (stands σ x) := by unfold stands; infer_instance

/-- The dependence that the O5 has attached to the local goes with its value: the place 4 depends on the root of the place 3 after the O7. -/
theorem attached_runs (m : Mach) : Walked (path .attached) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .write 9 6 [7], .depend 6 5, .move 9 6 7 4, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.S.D 4 = [3] := by
  refine walked 50 [] ?_
  decide +kernel

/-- The stored access is moved at once: the place 4 holds it. -/
theorem direct_runs (m : Mach) : Walked (path .direct) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .derive 5 3 .observe, .install 12 6, .move 9 6 7 4, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ stands σ 12 := by
  refine walked 50 [] ?_
  decide +kernel

/-- Through another local. -/
theorem through_runs (m : Mach) : Walked (path .through) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .derive 5 3 .observe, .install 12 6, .move 9 6 10 7, .move 10 7 7 4, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ stands σ 12 := by
  refine walked 53 [] ?_
  decide +kernel

/-- Through two locals. -/
theorem twice_runs (m : Mach) : Walked (path .twice) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .derive 5 3 .observe, .install 12 6, .move 9 6 10 7, .move 10 7 11 8, .move 11 8 7 4, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ stands σ 12 := by
  refine walked 56 [] ?_
  decide +kernel

/-- The access is ended before the move: the place 4 has the contents, and neither an authority nor an anchor. -/
theorem ended_runs (m : Mach) : Walked (path .ended) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .derive 5 3 .observe, .install 12 6, .read 9 6, .release 12, .move 9 6 7 4, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.S.D 4 = [] ∧ (σ.st.S.A[12]?).map (·.active) = some false := by
  refine walked 56 [] ?_
  decide +kernel

/-- The nested call stores the access in the received place. -/
theorem nested_runs (m : Mach) : Walked (path .nested) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .derive 5 3 .observe, .derive 7 4 .observe, .release 13, .derive 7 4 .modify, .enter [12, 14] 1, .write 15 9 [0], .derive 12 3 .observe, .install 16 4, .exit, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ stands σ 16 := by
  refine walked 78 [] ?_
  decide +kernel

/-- The nested call stores it in a local, whose value is then moved. -/
theorem inner_runs (m : Mach) : Walked (path .inner) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [5, 7] 4, .write 8 5 [0],
      .derive 5 3 .observe, .derive 9 6 .observe, .release 13, .derive 9 6 .modify, .enter [12, 14] 1, .write 15 9 [0], .derive 12 3 .observe, .install 16 6, .exit, .move 9 6 7 4, .exit,
      .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ stands σ 16 := by
  refine walked 81 [] ?_
  decide +kernel

/-! ## Without a declaration -/

/-- The table declares no dependence for `give`. -/
abbrev Undeclared (D : Dom Θk Empty) : Prop := ∀ K ∈ D.pacts 56, ∀ i lam c t st s y, ¬ K.bound i lam c t st s y

/-- **Each path that leaves a dependence is refused without a declaration** (B6.9.4; B4.7.2), by its actual state after the O7: the place 4 bears an anchor, or holds an authority, that it did not have. -/
theorem path_undeclared (m : Mach) (D : Dom Θk Empty) (hD : Undeclared D) : ∀ r ∈ [Path.attached, .direct, .through, .twice, .nested, .inner], ¬ SafeAccepted D (Ext.empty Θk) m (path r) := by
  intro r hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 47) (a := []) (xs := [5, 7]) (q := 4) (r := 4) (x := .anchor 3) (by decide +kernel) m D hD
  · exact Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 47) (a := []) (xs := [5, 7]) (q := 4) (r := 4) (x := .holds 12) (by decide +kernel) m D hD
  · exact Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 50) (a := []) (xs := [5, 7]) (q := 4) (r := 4) (x := .holds 12) (by decide +kernel) m D hD
  · exact Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 53) (a := []) (xs := [5, 7]) (q := 4) (r := 4) (x := .holds 12) (by decide +kernel) m D hD
  · exact Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 75) (a := []) (xs := [5, 7]) (q := 4) (r := 4) (x := .holds 16) (by decide +kernel) m D hD
  · exact Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 78) (a := []) (xs := [5, 7]) (q := 4) (r := 4) (x := .holds 16) (by decide +kernel) m D hD

/-! ## With a declaration -/

/-- The bound of `give`: the place that its second operand designates can depend on an ancestor of the first authority, or hold a new authority on the first place, whose origin is such an ancestor. -/
def bound (t : Entering) (st : Shared) : Limit := fun s x => match s, t.args with
  | .place q, [(_, .desig b p), (_, .desig _ d)] => decide (q = d) && (match x with
      | .origin a => (st.S.flat.ancs b).contains a
      | .anchor a => (st.S.flat.ancs b).contains a || decide (st.S.A.length ≤ a)
      | .holds a => decide (st.S.A.length ≤ a)
      | .direct l => decide (l ∈ region st.S p)
      | _ => false)
  | _, _ => false

/-- The bound for `give`, and for `stow`. -/
def stated (decl : Bool) : Stated where
  due := dueAt
  bounds f _ _ t st := if f = 55 ∨ f = 56 ∧ decl = true then bound t st else fun _ _ => false

def declared (decl : Bool) : Declared Θk := (slotted fun _ => []).with (stated decl)

theorem path_resolves (r : Path) : ∀ F ∈ (path r).funs, (path r).resolve F.name = some F := fun F hF => by
  have hf : stow.Formed := by decide
  have hg : (give r).Formed := by cases r <;> decide
  rcases List.mem_cons.1 hF with rfl | hF
  · unfold Program.resolve; simp [path, scene, give, stow]; exact hg
  · rw [List.mem_singleton.1 hF]; unfold Program.resolve; simp [path, scene, give, stow]; exact hf

theorem path_sited (r : Path) : (path r).Sited := by
  have h₁ : (path r).sigs 56 = some (give r).sig := congrArg (Option.map Func.sig) (path_resolves r (give r) (.head _))
  have h₂ : (path r).sigs 55 = some stow.sig := congrArg (Option.map Func.sig) (path_resolves r stow (.tail _ (.head _)))
  refine ⟨.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.site h₁ (by cases r <;> decide) (by cases r <;> decide) (silent_sited rfl)))), fun g hg => ?_⟩
  rcases List.mem_cons.1 hg with rfl | hg
  · cases r with
    | nested => exact .site h₂ (by decide) (by decide) (silent_sited rfl)
    | inner => exact .seq (.site h₂ (by decide) (by decide) (silent_sited rfl)) (Plan.CallFree.sited (by decide))
    | _ => exact Plan.CallFree.sited (by decide)
  · rw [List.mem_singleton.1 hg]; exact .seq (.op .skip .skip) (.op .skip .skip)

theorem path_trial (r : Path) (decl : Bool) (hr : (trial (path r) (declared decl) (path r).funs 60 (stated decl).more (fun _ => false) 2).all = true) (m : Mach) :
    SafeAccepted (dom (pactsOf (path r) m (declared decl)) (watchEntry (path r) (declared decl))) (Ext.empty Θk) m (path r) :=
  accepted_of_trial (tbl := (path r).funs) (N := 60) (more := (stated decl).more) (rest := fun _ => false) (k := 2) hr (init_of rfl fun _ => rfl) (path_sited r) (path_resolves r) (fun _ h => h) ⟨by cases r <;> decide +kernel, by cases r <;> decide +kernel⟩
    ⟨fun F hF => by rcases List.mem_cons.1 hF with rfl | hF
                    · exact fun h hh => (nomatch hh)
                    · rw [List.mem_singleton.1 hF]; exact fun h hh => (nomatch hh), nofun⟩ (Declared.with_uniform slotted_uniform) (Stated.extra dueAt_iff) nofun

/-- **With the bound, each path is accepted**, on both machines. -/
theorem path_accepted (m : Mach) (r : Path) : SafeAccepted (dom (pactsOf (path r) m (declared true)) (watchEntry (path r) (declared true))) (Ext.empty Θk) m (path r) :=
  path_trial r true (by cases r <;> decide +kernel) m

/-- **The access that was ended before the move needs no declaration** (B6.9.4): the contents that remain are a residue, which gives no right (`follow_residue`), and nothing else remains. -/
theorem ended_accepted (m : Mach) : SafeAccepted (dom (pactsOf (path .ended) m (declared false)) (watchEntry (path .ended) (declared false))) (Ext.empty Θk) m (path .ended) :=
  path_trial .ended false (by decide +kernel) m

/-! ## One trajectory for the five phenomena (B6.9.5) -/

/-- What becomes of the support: its end is asked for while the moved part still needs it, the dependence stays, or the dependent value is ended first. -/
inductive Fate where
  | asked
  | kept
  | lifted

/-- The environment 4 has a capture of the external place 3 in its element 5, and its element 6 owns a storage and depends on the place 10. The element 6 alone goes to 9: the storage has another owner, and the dependence another bearer. The support of the dependence is the authority `51` on the place 10. -/
def joint (f : Fate) : Program Θk Empty := scene [leaf, pair, pair, leaf] [] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 10) (datum 8)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 5)),
  .scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 4 6), pair, [(70, 0), (71, 1), (72, 2)]⟩ } (steps [once (.write (.var 71) (datum 2)), once (.derive (.var 10) .observe) (some 51), once (.depend (.var 6) (.var 51)), once (.write (.var 6) (datum 7)),
    once (.transfer (.var 6) (.var 9)), once (.readV (.var 71)) (some 46)]),
  (match f with
    | .asked => once (.release (.var 51))
    | .kept => .skip
    | .lifted => steps [once (.endV (.var 9)), once (.release (.var 51)), once (.write (.var 10) (datum 5))]),
  once (.follow (.var 5) leaf) (some 45), once (.write (.var 45) (datum 6))])

/-- The five phenomena at one point of the execution: the element 6 is `Moved` and the element 5 is not; the storage 11 belongs to the place 9; the place 9 has the dependence, and the place 6 none; the support, on the distinct place 10, is active; and both holders are usable. -/
def jointly (σ : Config (Ctl Θk Empty)) : Prop := (σ.st.S.I 6 = .moved ∧ σ.st.S.I 5 = .init) ∧ (σ.st.S.P[11]?).map (fun p => decide (p.owner = .place 9)) = some true ∧ (σ.st.S.D 9 ≠ [] ∧ σ.st.S.D 6 = []) ∧
  (σ.st.S.D 9).all (fun a => decide (σ.st.S.flat.Active a) && (σ.st.S.A[a]?).any fun y => decide (y.footprint = [10])) = true ∧ σ.st.S.flat.Usable 5 ∧ σ.st.S.flat.Usable 9 ∧ (stored σ.st.S 5).isSome = true

instance (σ : Config (Ctl Θk Empty)) : Decidable (jointly σ) := by unfold jointly; infer_instance

/-- **The five phenomena on one trajectory** (B6.9.5), which the three fates share up to this point. -/
theorem joint_state (m : Mach) (f : Fate) : ∃ l, Walked (joint f) m l jointly := by
  have h : ((walk (joint f) .typed 40 [] (joint f).init []).map fun t => decide (jointly t.2)) = some true := by cases f <;> decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t.1.reverse, walked 40 [] (by rw [h₁, Option.map_some, h₂])⟩

/-- **The end of the support is refused** as long as the value that has moved depends on it (S1 §62.4). -/
theorem joint_refused (m : Mach) : Walked (joint .asked) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 6 10 [8], .derive 3 3 .modify, .install 7 5, .open 3, .write 8 12 [2], .derive 6 10 .observe, .depend 6 9,
      .write 4 6 [7], .move 4 6 5 9, .read 8 12, .free 11] (Refuses (joint .asked) (.release 9) (62, 4, 1)) := by
  refine walked 43 [] ?_
  decide +kernel

/-- The dependence is preserved: nothing else is refused, and the capture that has stayed is exercised. -/
theorem joint_kept (m : Mach) : Walked (joint .kept) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 6 10 [8], .derive 3 3 .modify, .install 7 5, .open 3, .write 8 12 [2], .derive 6 10 .observe, .depend 6 9,
      .write 4 6 [7], .move 4 6 5 9, .read 8 12, .free 11, .read 4 5, .write 7 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 50 [] ?_
  decide +kernel

/-- The dependence is discharged by the end of its bearer; the support is then ended, and its place is written. -/
theorem joint_lifted (m : Mach) : Walked (joint .lifted) m [.enter [] 11, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 6 10 [8], .derive 3 3 .modify, .install 7 5, .open 3, .write 8 12 [2], .derive 6 10 .observe, .depend 6 9,
      .write 4 6 [7], .move 4 6 5 9, .read 8 12, .free 11, .endV 9, .release 9, .write 6 10 [5], .read 4 5, .write 7 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 57 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Escapes
