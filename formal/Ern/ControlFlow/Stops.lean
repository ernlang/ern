import Ern.ControlFlow.Safe

/-!
# The global stops (B1-D01, B1.2, B5.7.1–2, B5.9.3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.7.1. A call whose O6 is the next request and is legal can be stopped by the exhaustion of the stack instead of being entered. The model allows this at every
such call, recursion and cleanup included: it is an over-approximation, and says nothing of a physical budget, of a guard nor of a diagnostic path.

* `exhaustion_keeps`: the exhaustion keeps the state, the contents, the registers, the controls and the history; no O6 of the call that was to be entered is done, so nothing of its prologue is;
* `exhaustion_twin`: at the same configuration the O6 is also a transition, on the same request: it is the execution with enough room;
* `exhaustion_legal`: a call whose O6 is illegal has no such stop, and stays rejected (B5.7.2);
* `stop_adds_nothing`: a global stop, of either kind, ends every ordinary continuation of every context: it adds no operation, no event of a scope, no return, and what was done stays done;
* `creation_never_exhausts`: the O14 of an automatic unit has no such stop; its failure is excluded by the judgment (`accepted_run`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

section
variable {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)} {c : Nat}

/-- The operations that a history has performed for the O6 of the calls of a context (S1 §72). -/
def entries (c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List (List Nat × UnitShape) := h.filterMap fun x => match x.2 with
  | .op d (.core (.enter ps s)) _ _ _ => if d = c then some (ps, s) else none
  | _ => none

/-- **The exhaustion of the stack keeps everything** (B5.7.1; B1-D01): the configuration is that of the pending call, with its shared state, its contents `V`, its registers and every control; the public history is
the same; and no O6 is done, so the callee has no frame, no provider and no installed operand. -/
theorem exhaustion_keeps (h : Step P E m σ (.exhausted c) s) (hist : List (Config (Ctl Θ X) × Act Θ X)) :
    s = .stopped σ ∧ sharedAt s = σ.st ∧ publicHistory ((hist ++ [(σ, Act.exhausted c)]).map Prod.snd) = publicHistory (hist.map Prod.snd) ∧
      (∀ d, entries d (hist ++ [(σ, .exhausted c)]) = entries d hist) ∧
      ∃ q cl F t, σ.Q c = some q ∧ q.phase.User ∧ q.cur = .run (.call cl) ∧ P.entering q.env cl = some (F, t) ∧ Legal c (.enter (t.ceded F.sig) F.frame : Demand Θ) σ.st := by
  cases h with
  | @exhausted _ q ps sh hq hr hl =>
    obtain ⟨hu, cl, F, t, hc, he, rfl, rfl⟩ := enter_call hr
    refine ⟨rfl, rfl, ?_, fun d => ?_, q, cl, F, t, hq, hu, hc, he, hl⟩
    · rw [List.map_append, publicHistory_append]; exact List.append_nil _
    · unfold entries; rw [List.filterMap_append]; exact List.append_nil _

/-- **The twin with enough room** (B5.7.1): where the stack can be exhausted, the same request can also be performed, with the same operands, and the callee starts. The model does not choose: the two transitions
have different elements in the history, and each is determined by its own (`step_determined`). -/
theorem exhaustion_twin (h : Step P E m σ (.exhausted c) s) : ∃ q cl t, σ.Q c = some q ∧ q.cur = .run (.call cl) ∧ P.entering q.env cl = some t ∧
    ∃ lbls, Step P E m σ (.op c (.core (.enter (t.2.ceded t.1.sig) t.1.frame)) .none lbls none)
      (.running (σ.next c ⟨some (q.call cl t σ.st.S.nF σ.st.S.A.length σ.st.S.P.length), none⟩ (effect c (.enter (t.2.ceded t.1.sig) t.1.frame : Demand Θ) .none σ.st))) := by
  cases h with
  | @exhausted _ q ps sh hq hr hl =>
    obtain ⟨hu, cl, F, t, hc, he, rfl, rfl⟩ := enter_call hr
    have := step_core (P := P) (E := E) (m := m) (o := .none) (d := .enter _ _) trivial hq hr hl trivial id ⟨rfl, trivial⟩
    rw [ctl_call hu hc he] at this
    exact ⟨q, cl, (F, t), hq, hc, he, _, this⟩

/-- **An illegal O6 stays a rejection** (B5.7.2: legality is checked before the availability; B1.2): it has no exhaustion, and no transition at all. -/
theorem exhaustion_legal (hE : E.Lawful m) (h : Pending P E σ c .reject) : ¬ ∃ s, Step P E m σ (.exhausted c) s :=
  fun ⟨_, hs⟩ => pending_no_step hE (.inl h) hs rfl

/-- The O14 of an automatic unit has no exhaustion (B5.7.1): a control that creates a unit is at no call. Its failure is another class (B1.2), which an accepted program excludes. -/
theorem creation_never_exhausts {q : Ctl Θ X} (hq : σ.Q c = some q) {pr ow : Nat} {sh : UnitShape} (hr : request P q = some (.core (.alloc pr ow sh))) :
    ¬ ∃ s, Step P E m σ (.exhausted c) s := by
  rintro ⟨_, hs⟩
  cases hs with
  | exhausted hq' hr' => cases Option.some.inj (hq.symm.trans hq'); rw [hr] at hr'; cases hr'

/-- **A global stop adds nothing** (B1-D01; B5.9.3), whatever its kind: the configuration is kept, with the open invocations, the live activations and the pending actions of every context; no transition of any
context follows; the history of the operations, the events of each context and its O6 are those done before it. In particular no closing, O3, O7, O12, O13, unpinning nor record of completion is synthesized. -/
theorem stop_adds_nothing {a : Act Θ X} {σ' : Config (Ctl Θ X)} (h : Step P E m σ a (.stopped σ')) (hist : List (Config (Ctl Θ X) × Act Θ X)) :
    (a = .trap a.ctx ∨ a = .exhausted a.ctx) ∧ σ' = σ ∧ publicHistory ((hist ++ [(σ, a)]).map Prod.snd) = publicHistory (hist.map Prod.snd) ∧
      (∀ d, trail d (hist ++ [(σ, a)]) = trail d hist) ∧ (∀ d, entries d (hist ++ [(σ, a)]) = entries d hist) ∧ (Has Act.IsComplete (hist ++ [(σ, a)]) ↔ Has Act.IsComplete hist) ∧
      ∀ rest s, Run (Step P E m) (.stopped σ') rest s → rest = [] ∧ s = .stopped σ' := by
  have hev : ∀ d, eventAt d (σ, a) = [] := fun d => by
    cases h <;> (simp only [eventAt, eventOf]; split <;> simp)
  have htrail : ∀ d, trail d (hist ++ [(σ, a)]) = trail d hist := fun d => by
    rw [trail_append]; simp only [trail, List.flatMap_cons, List.flatMap_nil, List.append_nil, hev d]
  cases h with
  | trap =>
    refine ⟨.inl rfl, rfl, ?_, htrail, fun d => ?_, ?_, fun _ _ hr => hr.stopped⟩
    · rw [List.map_append, publicHistory_append]; exact List.append_nil _
    · unfold entries; rw [List.filterMap_append]; exact List.append_nil _
    · rw [has_snoc]; exact or_iff_left id
  | exhausted =>
    refine ⟨.inr rfl, rfl, ?_, htrail, fun d => ?_, ?_, fun _ _ hr => hr.stopped⟩
    · rw [List.map_append, publicHistory_append]; exact List.append_nil _
    · unfold entries; rw [List.filterMap_append]; exact List.append_nil _
    · rw [has_snoc]; exact or_iff_left id

end

end Ern.ControlFlow
