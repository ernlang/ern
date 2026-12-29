import Ern.Corpus.ControlFlowCalls
import Ern.ControlFlow.Protection

/-!
# Control flow corpus: the sites of calls (test module)

The programs whose calls are elaborated from their sites (B4.4), on both machines:

* `reach_site`, one site with the four modes of passing and a result, whose copied operand is a call, and whose operands are
  associated by name in another order than that of the parameters.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The sites of these witnesses, and their operands. -/
abbrev SiteC := Site Θc Empty
abbrev WrittenC := Written Θc Empty

/-- Returns what it reads in the place that it observes. -/
def peek : FuncC where
  name := 4
  sig := { params := [⟨.observe, leaf1⟩], result := some leaf1 }
  schema := { params := [10], result := 11, ret := 5 }
  body := seqs [op1 (.readV (.var 10)) (some 20), op1 (.write (.var 11) (.var 20))]

theorem peek_formed : peek.Formed := by decide

/-- Writes in the place that it is given to modify what it observes, and returns the copied parameter, after a read of the moved one. -/
def blend : FuncC where
  name := 5
  sig := { params := [⟨.observe, leaf1⟩, ⟨.modify, leaf1⟩, ⟨.move, leaf1⟩, ⟨.copy, leaf1⟩], result := some leaf1 }
  schema := { params := [10, 11, 12, 13], result := 14, ret := 5 }
  body := seqs [op1 (.readV (.var 10)) (some 20), op1 (.write (.var 11) (.var 20)), op1 (.readV (.var 12)) (some 21),
    op1 (.readV (.var 13)) (some 22), op1 (.write (.var 14) (.var 22)), .exit 5 none, .trap]

theorem blend_formed : blend.Formed := by decide

/-- `peek(p0)`, to the place `3`. -/
def inner : SiteC where
  site := 1
  fn := 4
  args := [{ param := 0, opd := .var 0, held := 50, taken := 51 }]
  dest := some ⟨.var 3, 52⟩

/-- `blend(move p2, p0, peek(p0), mut p1)`, given by name in this order, to the place `4`. -/
def outer : SiteC where
  site := 2
  fn := 5
  args := [{ param := 2, opd := .var 2, held := 60, taken := 61 }, { param := 0, opd := .var 0, held := 62, taken := 63 },
    { param := 3, eval := .seq (inner.plan peek.sig) (op1 (.readV (.var 3)) (some 30)), opd := .var 30, held := 64, taken := 65 },
    { param := 1, opd := .var 1, held := 66, taken := 67 }]
  dest := some ⟨.var 4, 68⟩

theorem inner_formed : inner.Formed peek.sig := by decide
theorem outer_formed : outer.Formed blend.sig := by decide

def siteCall : Program Θc Empty := calling 5 [peek, blend] <| seqs
  [op1 (.write (.var 0) (num 3)), op1 (.write (.var 1) (num 4)), op1 (.write (.var 2) (num 5)), outer.plan blend.sig,
   op1 (.readV (.var 4)) (some 40), op1 (.readV (.var 1)) (some 41)]

/-- Every call of the entry and of the functions comes from a formed site, the nested one included (B4.4.1–2). -/
theorem siteCall_sited : siteCall.Sited := by
  have hp : siteCall.sigs 4 = some peek.sig := by decide
  have hb : siteCall.sigs 5 = some blend.sig := by decide
  refine ⟨.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.site hb outer_formed (by decide) fun w hw => ?_)
    (.seq (.op .skip .skip) (.op .skip .skip))))), fun g hg => ?_⟩
  · replace hw : w ∈ outer.args := hw
    simp only [outer, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact .skip
    · exact .skip
    · exact .seq (.site hp inner_formed (by decide) fun w hw => by
        replace hw : w ∈ inner.args := hw
        simp only [inner, List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw; exact .skip) (.op .skip .skip)
    · exact .skip
  · simp only [siteCall, calling, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact Plan.CallFree.sited (by decide)

/-- B4.4.1–4, B4.5.2, B4.6.1: the operands are treated in the order of the source, the parameters 2, 0, 3, then 1. The operand to move is
reserved by an `Observe`, the authority 5; the one to observe by the authority 6. The copied operand is a call: its site has its own
sequence, from its reservation 7 to its delivery and its O7, and its content is read at this position, without a reservation.
The operand to modify is reserved last, by the authority 11. Beyond the boundary come the two ends, 5 then 11; the two fresh `Modify`, in
the same order; the authority of the result, 14; and the O6 that yields the four authorities in one request. The prologue
installs the moved operand and the copied one in the textual order. The content of place 0 goes through the nested call to
the result, and through the observing parameter to place 1. -/
theorem reach_site (m : Mach) : Shown siteCall m 119 [.enter [] 5, .write 0 0 [3], .write 1 1 [4], .write 2 2 [5],
      .derive 2 2 .observe, .derive 0 0 .observe, .derive 0 0 .observe, .derive 3 3 .modify, .enter [7, 8] 2, .write 9 5 [0],
      .read 7 0, .write 10 6 [3], .move 10 6 8 3, .exit, .read 3 3, .derive 1 1 .observe, .release 5, .release 11,
      .derive 2 2 .modify, .derive 1 1 .modify, .derive 4 4 .modify, .enter [12, 6, 13, 14] 4, .write 15 7 [0], .move 12 2 16 8,
      .write 17 9 [3], .read 6 0, .write 13 1 [3], .read 16 8, .read 17 9, .write 18 10 [3], .move 18 10 14 4, .exit, .read 4 4,
      .read 1 1, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) ∧ seen σ 40 = some (.data [3]) ∧ seen σ 41 = some (.data [3]) ∧ σ.st.S.I 2 = .moved := by
  cases m <;> exact shown (by decide +kernel)

/-- The pure operations of the witnesses that forge no designation (B1.4.6): a projection of a designation gives another place, which its operand
does not name. -/
instance honest {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} : ∀ h : Head (capΘ at4 sat ends) Empty, Decidable h.Honest
  | .pure .pair _ => isTrue fun R vs _ => by
      show (wPureFn .pair vs).Inside R; unfold wPureFn; split <;> first | trivial | contradiction
  | .pure .plus _ => isTrue fun R vs _ => by
      show (wPureFn .plus vs).Inside R; unfold wPureFn; split <;> first | trivial | contradiction
  | .pure .isZero _ => isTrue fun R vs _ => by
      show (wPureFn .isZero vs).Inside R; unfold wPureFn; split <;> first | trivial | contradiction
  | .pure (.below n) _ => isTrue fun R vs _ => by
      show (wPureFn (.below n) vs).Inside R; unfold wPureFn; split <;> first | trivial | contradiction
  | .pure (.field 0) _ => isTrue fun R vs h => by
      show (wPureFn (.field 0) vs).Inside R; unfold wPureFn; split <;> first | trivial | contradiction | skip
      rename_i he; cases he; exact h _ (.head _)
  | .pure (.field (n + 1)) _ => isFalse fun h => absurd (h ⟨(· = 0), (· = 0)⟩ [.desig 0 0] (by simp [LVal.Inside])).2 (by simp)
  | .pure (.at n) _ => isFalse fun h => absurd (h ⟨(· = 0), (· = 0)⟩ [.desig 0 0, .data [0]] (by simp [LVal.Inside])).2 (by simp)
  | .rmw _ _ _ _ => isTrue fun _ _ _ _ _ => trivial
  | .ext x _ => x.elim
  | .value _ _ | .readV _ | .follow _ _ | .write _ _ | .endV _ | .observe _ _ | .store _ _ _ | .cas _ _ _ _ _ _ | .join _ | .derive _ _ | .release _
  | .split _ _ | .transfer _ _ | .depend _ _ | .install _ _ | .pin _ | .unpin _ _ | .fin _ => isTrue trivial

instance (g : FuncC) : Decidable g.Local := inferInstanceAs (Decidable (g.body.Inside (upTo g.parts.length g.frame.length) .none))

/-- A program of these witnesses designates identities that exist (`Program.Grounded`), by computation on its declarations. -/
theorem calling_grounded {k : Nat} {fs : List FuncC} {p : PlanC} (hf : ∀ g ∈ fs, g.Local) (hp : p.Inside (upTo k k) .none)
    (hk : (rootIdx (LocalShape.toShape (List.replicate k (none, 0)))).length = k) : (calling k fs p).Grounded := by
  have hle : (upTo k k).Le (calling k fs p).scope := ⟨fun a ha => by
      show a < (S3.init []).A.length + 0 + (rootIdx (LocalShape.toShape (List.replicate k (none, 0)))).length
      rw [hk]; exact Nat.lt_of_lt_of_le ha (Nat.le_add_left ..), fun q hq => by
      show q < (S3.init []).P.length + (List.replicate k (none, 0)).length
      rw [List.length_replicate]; exact Nat.lt_of_lt_of_le hq (Nat.le_add_left ..)⟩
  refine ⟨hf, hp.mono hle, fun x v hv => ?_⟩
  have hv : (if x < k then some (LVal.desig x x) else none) = some v := hv
  split at hv
  · rename_i hx; cases hv; exact LVal.Inside.mono hle ⟨hx, hx⟩
  · cases hv

/-- The premises on the declarations hold for the site with the four modes (B4.4.1, B4.5.1). -/
theorem siteCall_grounded : siteCall.Grounded := calling_grounded (by decide) (by decide) (by decide)

/-- **The inventory of the protocol, on this execution** (B4.4.1–3, B4.5.1). The site of `blend` starts after 11 transitions; from there `site_run` applies:
its premises are those of the declarations, and the state is reached. -/
theorem siteCall_starts (m : Mach) : ∃ q, (reach siteCall 11).Q 0 = some q ∧ q.cur = .run (outer.plan blend.sig) ∧
    outer.Names (upTo (reach siteCall 11).st.S.A.length (reach siteCall 11).st.S.P.length) ∧
    SiteInv blend.sig outer 0 q.kont 1 [1, 0] (reach siteCall 11).st.S.A.length (reach siteCall 11).st.S.P.length [] (outer.stages blend.sig) [] q.env
      (reach siteCall 11) := by
  have hr : Run (Step siteCall (Ext.empty Θc) m) (.running siteCall.init) _ (.running (reach siteCall 11)) := runs_run (show Runs siteCall m siteCall.init (alone siteCall 11 siteCall.init) by
    cases m <;> decide +kernel)
  have hq : ∃ q, (reach siteCall 11).Q 0 = some q ∧ q.cur = .run (outer.plan blend.sig) ∧ q.phase = .entry ∧ q.calls = [] := ⟨_, rfl, rfl, rfl, rfl⟩
  obtain ⟨q, hq, hcur, hph, hcl⟩ := hq
  have hstk : (reach siteCall 11).st.S.stk 0 = [1, 0] := by decide +kernel
  have hi := init_contentInv (calling_init 5 [peek, blend] siteCall.entry)
  refine ⟨q, hq, hcur, site_start outer_formed (controlLive_run (Ext.empty_lawful m) hi.2 hr) (run_kInvCA (Ext.empty_lawful m) (wΘ_dd _) hr hi.1.kernel)
    (names_run siteCall_grounded hr fun q' hq' => ?_) hq (by rw [hph]; trivial) hcur (by rw [hcl]; exact hstk) hstk⟩
  rw [hq] at hq'; cases hq'; rw [hph]; nofun

end Ern.Corpus.ControlFlow.Calls
