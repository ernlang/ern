import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowScenes
import Ern.ControlFlow.Exercise

/-!
# Control flow corpus: designation and exercise through a stored authority (test module)

Programs whose plans read a pointer field (`Head.follow`; B6.3.5) and exercise what it designates (B6.6.3–4), on both machines:

* `reading_reads`: the read of a field gives the stored authority and its place, before and after the O4 of the holder; the copy of its contents gives data only, although the authority is active; so does the residue of an O3; another authority installed there is then the one that
  is read;
* `line_*`: the five lines of B6.6.3, a receiver installed by an O4, and an intermediate holder, each with the first condition that fails;
* `both_*`: the condition O6.3 at the entry of a call, refused for the holder and its derivative together, and accepted for the derivative alone, with an independent part, and for two `Observe`;
* `linked_undeclared`, `linked_accepted`: an O5 through a stored right gives a dependence to a place that no operand of the call designates. A table whose bound omits it accepts the program for no domain of facts; with the bound, it is accepted.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Pointers

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The read (B1.1.4–6; B3.9.1; B6.3.5) -/

/-- The entry stores a `Modify` on the place 3 in the place 5, reads it, writes through it, copies its contents in the place 7, moves the field to the place 6, ends the stored authority, then stores there a `Modify` on the place 4. -/
def reading : Program Θk Empty := scene [leaf, leaf, leaf, leaf, leaf] [] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 4) (datum 2)),
  once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 5)), once (.follow (.var 5) leaf) (some 51), once (.write (.var 51) (datum 7)),
  once (.readV (.var 5)) (some 52), once (.write (.var 7) (.var 52)), once (.follow (.var 7) leaf) (some 53),
  once (.transfer (.var 5) (.var 6)), once (.follow (.var 6) leaf) (some 54), once (.release (.var 54)), once (.follow (.var 6) leaf) (some 55),
  once (.derive (.var 4) .modify) (some 56), once (.install (.var 56) (.var 6)), once (.follow (.var 6) leaf) (some 57)])

/-- **What each read gives**: the authority 8 and the place 3, twice; the contents 58, which represent this authority while it is active elsewhere; the same contents after its O3; then the authority 9 and the place 4. -/
theorem reading_reads (m : Mach) : Walked reading m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 4 [2], .derive 3 3 .modify, .install 8 5, .read 5 5, .write 8 3 [7], .read 5 5, .write 7 7 [58], .read 7 7,
      .move 5 5 6 6, .read 6 6, .release 8, .read 6 6, .derive 4 4 .modify, .install 9 6, .read 6 6, .exit]
    fun σ => standing σ = some (.completed, [0], 0) ∧ [51, 52, 53, 54, 55, 57].map (seenAt σ) = [some (.desig 8 3), some (.data [58]), some (.data [58]), some (.desig 8 3), some (.data [58]), some (.desig 9 4)] := by
  refine walked 55 [] ?_
  decide +kernel

/-! ## The table of B6.6.3 -/

/-- `use(e)`, whose receiver has the mode `m`: reads the pointer, then writes or reads its referent. -/
def use (m : Passing) (w : Bool) : FuncK where
  name := 57
  sig := { params := [⟨m, leaf⟩] }
  schema := { params := [10] }
  body := .seq (once (.follow (.var 10) leaf) (some 30)) (if w then once (.write (.var 30) (datum 9)) else once (.readV (.var 30)) (some 31))

/-- The entry stores an authority of the mode `ms` on the place 3 in the place 4, and calls `use` on it. -/
def captured (m : Passing) (ms : Mode) (w : Bool) : Program Θk Empty := scene [leaf, leaf] [use m w] (steps [once (.write (.var 3) (datum 1)), once (.derive (.var 3) ms) (some 50), once (.install (.var 50) (.var 4)),
  ({ fn := 57, args := [{ param := 0, opd := .var 4, held := 52, taken := 53 }] } : SiteK).plan (use m w).sig])

/-- The two lines that read under an `Observe` receiver: the stored mode does not matter. -/
theorem line_reads (m : Mach) : ∀ ms ∈ [Mode.observe, .modify], Walked (captured .observe ms false) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 ms, .install 5 4, .derive 4 4 .observe, .enter [6] 1, .write 7 5 [0], .read 6 4, .read 5 3,
    .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  intro ms hms
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hms
  rcases hms with rfl | rfl <;> exact walked 40 [] (by decide +kernel)

/-- An ordinary write through a stored `Modify` under an `Observe` receiver: refused by S1 §67.1, since the capture is not exercisable for a modification. -/
theorem line_observed_write (m : Mach) : Walked (captured .observe .modify true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .enter [6] 1, .write 7 5 [0], .read 6 4]
    (Refuses (captured .observe .modify true) (.write 5 3 [9]) (67, 1, 2)) := by
  refine walked 35 [] ?_
  decide +kernel

/-- The same write under a `Modify` receiver is accepted. -/
theorem line_modified_write (m : Mach) : Walked (captured .modify .modify true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1, .write 8 5 [0],
    .read 7 4, .write 5 3 [9], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 46 [] ?_
  decide +kernel

/-- A write through a stored `Observe` under a `Modify` receiver: refused by the same condition, for the other link. -/
theorem line_through_observation (m : Mach) : Walked (captured .modify .observe true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .observe, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 1, .write 8 5 [0],
    .read 7 4] (Refuses (captured .modify .observe true) (.write 5 3 [9]) (67, 1, 2)) := by
  refine walked 41 [] ?_
  decide +kernel

/-- The receiver transferred to a local: the capture has moved with it, and the frame writes through the root of this local. -/
theorem line_installed (m : Mach) : Walked (captured .move .modify true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 5 4, .derive 4 4 .observe, .release 6, .derive 4 4 .modify, .enter [7] 2, .write 8 5 [0],
    .move 7 4 9 6, .read 9 6, .write 5 3 [9], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 47 [] ?_
  decide +kernel

/-- `inner(mut e)`: writes the place that a second pointer designates, which the first one designates. -/
def inner : FuncK where
  name := 58
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := .seq (once (.follow (.var 10) leaf) (some 30)) (.seq (once (.follow (.var 30) leaf) (some 31)) (once (.write (.var 31) (datum 9))))

/-- The place 5 holds an authority of the mode `md` on the place 4, which holds a `Modify` on the place 3. -/
def chained (md : Mode) : Program Θk Empty := scene [leaf, leaf, leaf] [inner] (steps [once (.write (.var 3) (datum 1)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 4)),
  once (.derive (.var 4) md) (some 51), once (.install (.var 51) (.var 5)),
  ({ fn := 58, args := [{ param := 0, opd := .var 5, held := 52, taken := 53 }] } : SiteK).plan inner.sig])

/-- A route of three links, all `Modify` (S1 §43). -/
theorem chained_write (m : Mach) : Walked (chained .modify) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 6 4, .derive 4 4 .modify, .install 7 5, .derive 5 5 .observe, .release 8, .derive 5 5 .modify, .enter [9] 1,
    .write 10 6 [0], .read 9 5, .read 7 4, .write 6 3 [9], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 55 [] ?_
  decide +kernel

/-- An intermediate `Observe` is not enough for the write, although both ends of the route are `Modify`; both reads pass. -/
theorem chained_refused (m : Mach) : Walked (chained .observe) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .derive 3 3 .modify, .install 6 4, .derive 4 4 .observe, .install 7 5, .derive 5 5 .observe, .release 8, .derive 5 5 .modify, .enter [9] 1,
    .write 10 6 [0], .read 9 5, .read 7 4] (Refuses (chained .observe) (.write 6 3 [9]) (67, 1, 2)) := by
  refine walked 50 [] ?_
  decide +kernel

/-! ## The entry (S1 §72.3; B6.6.4) -/

/-- A function without body, with these modes. -/
def lent (l : List Passing) : FuncK where
  name := 59
  sig := { params := l.map fun m => ⟨m, leaf⟩ }
  schema := { params := (List.range l.length).map (10 + ·) }
  body := .skip

/-- The places 4 to 6 are a pair: its first element, the place 5, is a pointer field that holds a `Modify` on the place 3, and the second one, the place 6, is ordinary. The entry reads the field as `51`, then calls `lent` with these operands. -/
def lending (l : List (Passing × Nat)) : Program Θk Empty := scene [leaf, pair] [lent (l.map (·.1))] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 6) (datum 4)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 5)),
  once (.follow (.var 5) leaf) (some 51),
  ({ fn := 59, args := l.zipIdx.map fun x => { param := x.2, opd := .var x.1.2, held := 60 + 2 * x.2, taken := 61 + 2 * x.2 } } : SiteK).plan (lent (l.map (·.1))).sig])

/-- **The holder and its derivative together** (B6.6.4): each preparation is legal, and the O6 is refused by S1 §72.3, since the callee would exercise the direct origin of its second parameter through its first one. -/
theorem both_refused (m : Mach) : Walked (lending [(.modify, 5), (.modify, 51)]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 6 [4], .derive 3 3 .modify, .install 5 5, .read 4 5, .derive 4 5 .observe, .derive 5 3 .observe, .release 6,
    .release 7, .derive 4 5 .modify, .derive 5 3 .modify] (Refuses (lending [(.modify, 5), (.modify, 51)]) (.enter [8, 9] 1) (72, 3, 1)) := by
  refine walked 46 [] ?_
  decide +kernel

/-- With an `Observe` on the holder, the refusal comes before the entry: the reservation of the holder, still due, prevents the O1 `Modify` (S1 §60.1). -/
theorem both_earlier (m : Mach) : Walked (lending [(.observe, 5), (.modify, 51)]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 6 [4], .derive 3 3 .modify, .install 5 5, .read 4 5, .derive 4 5 .observe, .derive 5 3 .observe, .release 7]
    (Refuses (lending [(.observe, 5), (.modify, 51)]) (.derive 5 3 .modify) (60, 1, 2)) := by
  refine walked 38 [] ?_
  decide +kernel

/-- The derivative alone (B6.6.4). -/
theorem both_alone (m : Mach) : Walked (lending [(.modify, 51)]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 6 [4], .derive 3 3 .modify, .install 5 5, .read 4 5, .derive 5 3 .observe, .release 6, .derive 5 3 .modify, .enter [7] 1, .write 8 7 [0], .exit, .exit]
    fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 48 [] ?_
  decide +kernel

/-- The derivative with an independent part of the same aggregate (B6.6.4). -/
theorem both_apart (m : Mach) : Walked (lending [(.modify, 6), (.modify, 51)]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 6 [4], .derive 3 3 .modify, .install 5 5, .read 4 5, .derive 4 6 .observe, .derive 5 3 .observe, .release 6,
    .release 7, .derive 4 6 .modify, .derive 5 3 .modify, .enter [8, 9] 1, .write 10 7 [0], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 61 [] ?_
  decide +kernel

/-- Two `Observe` parameters, of which the first one gives access to the origin of the second one: the condition does not bear on them (B6.6.4). -/
theorem both_observed (m : Mach) : Walked (lending [(.observe, 5), (.observe, 51)]) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 6 [4], .derive 3 3 .modify, .install 5 5, .read 4 5, .derive 4 5 .observe, .derive 5 3 .observe, .enter [6, 7] 1,
    .write 8 7 [0], .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 49 [] ?_
  decide +kernel

/-! ## A dependence attached through a stored right (B4.7.2; B6.9.4) -/

/-- `link(mut e, &y)`: the place that `e` designates depends on the borrow of `y`. -/
def link : FuncK where
  name := 56
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 12] }
  body := .seq (once (.follow (.var 10) leaf) (some 30)) (once (.depend (.var 30) (.var 12)))

/-- The place 5 holds a `Modify` on the place 3; `link` attaches to the place 3 a dependence on the place 4. -/
def linking : Program Θk Empty := scene [leaf, leaf, leaf] [link] (steps [once (.write (.var 3) (datum 1)), once (.write (.var 4) (datum 2)), once (.derive (.var 3) .modify) (some 50), once (.install (.var 50) (.var 5)),
  ({ fn := 56, args := [{ param := 0, opd := .var 5, held := 52, taken := 53 }, { param := 1, opd := .var 4, held := 54, taken := 55 }] } : SiteK).plan link.sig])

/-- The execution: the O7 reanchors the dependence on the root of the place 4, the authority of the parameter being dead. The pointer field and the authority that it holds are those of before the call. -/
theorem linking_runs (m : Mach) : Walked linking m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .write 3 3 [1], .write 4 4 [2], .derive 3 3 .modify, .install 6 5, .derive 5 5 .observe, .derive 4 4 .observe, .release 7, .derive 5 5 .modify, .enter [9, 8] 1, .write 10 6 [0],
    .read 9 5, .depend 3 8, .exit, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.S.D 3 = [4] ∧ σ.st.S.D 5 = [6] ∧ stored σ.st.S 5 = none := by
  refine walked 56 [] ?_
  decide +kernel

theorem link_resolves : ∀ F ∈ linking.funs, linking.resolve F.name = some F := fun F hF => by
  have hf : link.Formed := by decide +kernel
  rw [List.mem_singleton.1 hF]; exact resolves rfl hf

theorem linking_sited : linking.Sited := by
  have h₁ : linking.sigs link.name = some link.sig := congrArg (Option.map Func.sig) (link_resolves link (.head _))
  refine ⟨.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.site h₁ (by decide) (by decide) (silent_sited rfl))))))), fun g hg => ?_⟩
  rw [List.mem_singleton.1 hg]; exact .seq (.op .skip .skip) (.op .skip .skip)

/-- **The dependence is new, and its bearer is no operand of the call**: a table whose contract for `link` declares nothing accepts the program for no domain of facts (B4.7.2; B6.9.4). -/
theorem linked_undeclared (m : Mach) (D : Dom Θk Empty) (hD : ∀ K ∈ D.pacts 56, ∀ i lam c t st s y, ¬ K.bound i lam c t st s y) : ¬ SafeAccepted D (Ext.empty Θk) m linking :=
  Refused.retained_refused dueAt_iff (f := 56) (g := 2) (n := 53) (a := []) (xs := [9, 8]) (q := 3) (r := 3) (x := .anchor 4) (by decide +kernel) m D hD

/-- The bound of `link`: the place that the first operand designates can depend on an ancestor of the authority of the second one. It reads the state before the call. -/
def linked (t : Entering) (st : Shared) : Limit := fun s x => match s, x, t.args with
  | .place q, .anchor a, [(_, .desig _ p), (_, .desig b _)] => decide ((stored st.S p).bind (pointee st.S leaf) = some q) && (st.S.flat.ancs b).contains a
  | _, _, _ => false

def linkedStated : Stated where
  due := dueAt
  bounds f _ _ t st := if f = 56 then linked t st else fun _ _ => false

def linkedDeclared : Declared Θk := (slotted fun _ => []).with linkedStated

/-- **With this bound the program is accepted**, on both machines. -/
theorem linked_accepted (m : Mach) : SafeAccepted (dom (pactsOf linking m linkedDeclared) (watchEntry linking linkedDeclared)) (Ext.empty Θk) m linking :=
  accepted_of_trial (tbl := linking.funs) (N := 40) (more := linkedStated.more) (rest := fun _ => false) (k := 2) (by decide +kernel) (init_of rfl fun _ => rfl) linking_sited link_resolves (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by rw [List.mem_singleton.1 hF]; exact fun h hh => (nomatch hh), nofun⟩ (Declared.with_uniform slotted_uniform) (Stated.extra dueAt_iff) nofun

end Ern.Corpus.ControlFlow.Pointers
