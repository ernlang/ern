import Ern.Corpus.ControlFlowRejoined
import Ern.Corpus.ControlFlowUsages
import Ern.Corpus.ControlFlowUnordered

/-!
# Control flow corpus: executions of a program that receives a handle on a task (test module)

* `called_used`: the precondition of a contract at a call that is reached;
* `handled_waits`, `handled_early`: two interleavings; `handled_quits`: the interruption before the publication; `handled_uses`: two uses of each contract;
* `relayed_ordered`: a task that lends again and awaits its delegate;
* `Chained`: what is computed on the operations of an execution for a chain of observed delegations (B7.39, H1).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.Corpus.ControlFlow.Paths Ern.ControlFlow Ern.ConcurrencyModel

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ys : List (Nat × Happening Θ)}

/-- The ends of created contexts, each with its place. -/
def dones (ys : List (Nat × Happening Θ)) : List (Nat × Nat) := ys.filterMap fun p => match p.2 with
  | .done c .finish _ _ _ => some (p.1, c)
  | _ => none

/-- At the place `q` the context `c` observes the end of `n`; or, for the delegators `l`, each with the place of its own observation, the last one first, it observes that of the last one. -/
def Chained (ys : List (Nat × Happening Θ)) (n : Nat) : List (Nat × Nat) → Nat → Nat → Prop
  | [], c, q => (∃ e ∈ dones ys, e.2 = n) ∧ (q, n, c) ∈ awaits ys
  | (d, q') :: l, c, q => Chained ys n l d q' ∧ (∃ e ∈ dones ys, e.2 = d ∧ q' < e.1) ∧ (q, d, c) ∈ awaits ys

instance decChained {n : Nat} : ∀ {l : List (Nat × Nat)} {c q : Nat}, Decidable (Chained ys n l c q)
  | [], _, _ => by unfold Chained; infer_instance
  | (_, _) :: _, _, _ => by unfold Chained; exact @instDecidableAnd _ _ decChained inferInstance

theorem dones_entry (hl : Lists ys H) (h : Unfolding H s) {e : Nat × Nat} (he : e ∈ dones ys) : ∃ o, H e.1 = some (.done e.2 .finish o (s e.1) (s (e.1 + 1))) := by
  obtain ⟨⟨i, y⟩, hy, hm⟩ := List.mem_filterMap.1 he
  dsimp only at hm
  split at hm
  · cases hm
    have := (hl.mem _ _).2 hy
    obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ this
    exact ⟨_, this⟩
  · cases hm

theorem awaits_entry (hl : Lists ys H) (h : Unfolding H s) {q n c : Nat} (he : (q, n, c) ∈ awaits ys) : ∃ o, H q = some (.done c (.join n) o (s q) (s (q + 1))) := by
  obtain ⟨⟨i, y⟩, hy, hm⟩ := List.mem_filterMap.1 he
  dsimp only at hm
  split at hm
  · cases hm
    have := (hl.mem _ _).2 hy
    obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ this
    exact ⟨_, this⟩
  · cases hm

theorem Chained.observed (hl : Lists ys H) (h : Unfolding H s) {n : Nat} : ∀ {l : List (Nat × Nat)} {c q : Nat}, Chained ys n l c q → Observed H s n c q
  | [], _, _, ⟨⟨e, he, hn⟩, hq⟩ => by
    obtain ⟨_, h₁⟩ := dones_entry hl h he
    obtain ⟨_, h₂⟩ := awaits_entry hl h hq
    subst hn; exact .direct h₁ h₂
  | (_, _) :: _, _, _, ⟨hc, ⟨e, he, hn, hlt⟩, hq⟩ => by
    obtain ⟨_, h₁⟩ := dones_entry hl h he
    obtain ⟨_, h₂⟩ := awaits_entry hl h hq
    subst hn; exact .through (hc.observed hl h) hlt h₁ h₂

/-- Two events in conflict of the contexts `n` and `c`, at the places `i` and `j`, are in order (S2 C33, C44–C46). -/
def Ordered (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (n c i j : Nat) : Prop := ∃ (a b : (ρ.chronicle H).Ev) (t t' : Trait), a.1 = i ∧ b.1 = j ∧ traitAt ρ H a = some t ∧ traitAt ρ H b = some t' ∧ Contact t t' ∧
  ((ρ.chronicle H).last ρ.bytes).ctx a = n ∧ ((ρ.chronicle H).last ρ.bytes).ctx b = c ∧ ((ρ.chronicle H).last ρ.bytes).HB a b

/-- What is computed for the two events. -/
def Meeting (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (n c i j : Nat) : Prop := ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e ∈ ρ.events x.2, ∃ e' ∈ ρ.events y.2, e.1 = n ∧ e'.1 = c ∧ Contact e.2 e'.2

instance (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (n c i j : Nat) : Decidable (Meeting ρ ys n c i j) := by unfold Meeting; infer_instance

theorem Meeting.ordered {ρ : Realization Θ} {n c q i j : Nat} (hm : Meeting ρ ys n c i j) (hl : Lists ys H) (h : Unfolding H s) (ho : Observed H s n c q) (hle : q ≤ j) : Ordered ρ H n c i j := by
  obtain ⟨⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e, he, e', he', hn, hc, hcc⟩ := hm
  have hx := (hl.mem _ _).2 hx
  have hy := (hl.mem _ _).2 hy
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  obtain ⟨k', hk', ek'⟩ := List.getElem_of_mem he'
  have hca : ((ρ.chronicle H).last ρ.bytes).ctx (produced hx k hk) = n := (produced_ctx (rf := ((ρ.chronicle H).last ρ.bytes).rf) (mo := ((ρ.chronicle H).last ρ.bytes).mo) hx hk).trans (by rw [ek]; exact hn)
  have hcb : ((ρ.chronicle H).last ρ.bytes).ctx (produced hy k' hk') = c := (produced_ctx (rf := ((ρ.chronicle H).last ρ.bytes).rf) (mo := ((ρ.chronicle H).last ρ.bytes).mo) hy hk').trans (by rw [ek']; exact hc)
  exact ⟨produced hx k hk, produced hy k' hk', e.2, e'.2, rfl, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) ek), (traitAt_some (e := produced hy k' hk') hy hk').trans (congrArg (fun z => some z.2) ek'), hcc, hca, hcb, ho.hb h hca hcb hle⟩

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach}

/-- **An execution with its graph, where the delegations are observed** (B7.27; B7.39, H1): `c` observes at the place `q` the end of `n`, by observed delegations; and two events of these contexts, at the places `i` and `j`, which are in conflict, are in order. -/
def Rejoined (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (l : List (Nat × Stride)) (n c q i j : Nat) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ stridesOf h = l ∧ Observed (historyOf (cfgOf h σ) (actOf h)) (fun i => (cfgOf h σ i).st) n c q ∧ Graphed ρ (historyOf (cfgOf h σ) (actOf h)) (fun i => (cfgOf h σ i).st) h.length ∧
    Ordered ρ (historyOf (cfgOf h σ) (actOf h)) n c i j

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

theorem rejoined {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs : List (Nat × Nat × Nat)) (links : List (Nat × Nat)) {l : List (Nat × Stride)} {n c q i j : Nat} (h : (roam P .typed (phrases cs) P.init []).map (·.1.reverse) = some l) (hle : q ≤ j)
    (hg : gather P 0 (phrases cs) P.init [] (fun ys => decide (FedIn ρ (fun _ => none) ys) && (decide (Chained ys n links c q) && decide (Meeting ρ ys n c i j))) = true) : Rejoined ρ P m l n c q i j := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := roam_spec h₁
  have hr : Run (Step P (Ext.empty _) m) (.running P.init) _ (.running _) := runs_run (runs_any m h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hS := (of_decide_eq_true hg.1 : FedIn ρ _ _).sources hL
  have hO := (of_decide_eq_true hg.2.1 : Chained _ n links c q).observed hL hU
  refine ⟨_, _, hr, by rw [← h₂, h₄]; rfl, hO, ?_, (of_decide_eq_true hg.2.2 : Meeting ρ _ n c i j).ordered hL hU hO hle⟩
  · obtain ⟨K, hK⟩ := depicted hU ρ (trace P P.init (tread P (phrases cs) P.init)).length
    have hc := corresponds (rf := ((ρ.chronicle _).last ρ.bytes).rf) (mo := ((ρ.chronicle _).last ρ.bytes).mo) hU (fun i hi => by unfold historyOf actOf; rw [List.getElem?_eq_none hi]; rfl) hK
    exact ⟨K, hK, hS.consistent hU, hc, hc.lifecycle⟩

end

end Ern.Corpus.ControlFlow.Events

namespace Ern.Corpus.ControlFlow.Handled

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven Ern.Corpus.ControlFlow.Events

/-! ## A task that lends in its turn what it has received -/

def inner : Func Θf Empty where
  name := 33
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 7))

def passing : Launch Θf Empty where
  site := { fn := .code 33, site := 6, args := [{ param := 0, opd := .var 10, held := 21, taken := 22 }] }
  task := 23

/-- `relay(p)`: `let k = launch inner(&mut *p); join k`. -/
def relay : Func Θf Empty where
  name := 32
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := series [passing.plan inner.sig, once (.join (.var 23))]

/-- The same entry, `start` and `join(end self)`, with this task. -/
def relayed : Program Θf Empty := { program 5 with funs := [start, finish, relay, inner] }

theorem handled_safe {v : Nat} (hv : v < 49) (m : Mach) (ρ : Roster) : SafeAccepted (weaving (manned (Φ := []) offers terms m [] ρ)) (Ext.empty (Θo [])) m (program v) := (handled_accepted hv m).accepted ρ

theorem handled_grounded (v : Nat) : (program v).Grounded := by
  refine series_grounded (Φ := []) (names := names) (fun _ => rfl) (show ∀ g ∈ (program 0).funs, g.Local by decide) (n := 2) (m := 5) ⟨fun _ h => h, fun _ h => h⟩ ?_ (by decide)
  have h : (program 0).entry.Inside (upTo 2 5) .none := by decide
  refine ⟨⟨.inl (Head.Mute.inside trivial fun o ho => ?_), nofun, trivial, trivial⟩, h.2⟩
  rcases List.mem_cons.1 ho with rfl | ho
  · exact List.not_mem_nil
  · cases List.mem_singleton.1 ho; exact trivial

/-! ### The calls that are reached -/

/-- The function that a pending call of the context `c` enters. -/
def calledBy (P : Program Θf Empty) (σ : Config (Ctl Θf Empty)) (c : Nat) : Option Nat := (σ.Q c).bind fun q => match q.phase, q.cur with
  | .entry, .run (.call cl) | .body, .run (.call cl) => (P.entering q.env cl).map fun t => t.1.name
  | _, _ => none

/-- **The precondition of the public contract holds at each call that is reached** (B4.3; B7.1), on the state of the execution. -/
theorem called_used {P : Program (Θo []) Empty} {m : Mach} {N : Concert (Θo []) Empty} {D : Roster → Dom (Θo []) Empty} (hS : SafeConcurrent N D (Ext.empty (Θo [])) m P) {l : List (Nat × Stride)} {c f : Nat} {ψ : Shared → Prop} (h : Strolled P m l fun σ => calledBy P σ c = some f ∧ ψ σ.st)
    {K : Visit} {tasks : Nat → Option (Task (Θo []) Empty)} (hK : ∀ ρ, (D ρ).pacts f = some (K.pact tasks ρ)) : ∃ ρ lam t st, (K.pact tasks ρ).pre lam c t st ∧ ψ st := by
  obtain ⟨h, σ, hr, -, hl, hψ⟩ := h
  obtain ⟨q, hq, hl⟩ := Option.bind_eq_some_iff.1 hl
  have key : ∀ {cl : Call}, q.phase.User → q.cur = .run (.call cl) → ((P.entering q.env cl).map fun t => t.1.name) = some f → ∃ ρ lam t st, (K.pact tasks ρ).pre lam c t st ∧ ψ st := fun {cl} hu hc ht => by
    obtain ⟨ρ, -, K', F, t, lam, -, h₂, -, h₃, -, -, -, h₄⟩ := concurrent_selects hS hr hq hu hc
    rw [h₂] at ht
    cases ht
    cases (hK ρ).symm.trans h₃
    exact ⟨ρ, lam, t, σ.st, h₄, hψ⟩
  split at hl
  · rename_i hp hc; exact key (by rw [hp]; trivial) hc hl
  · rename_i hp hc; exact key (by rw [hp]; trivial) hc hl
  · cases hl

/-! ## Executions -/

/-- **The terminator waits for the task** (B7.39, H1): it has asked for the C8 when the task writes and ends; then it ends the loan by its bearer, discharges the duty, and the entry reads what the task has left. -/
theorem handled_waits (m : Mach) : Realized (reference _) (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify)), (0, .launch 1 [9] []), (0, .did (.write 6 8 [1])),
      (0, .did (.write 6 9 [49])), (0, .did (.move 6 6 4 1)), (0, .did .exit), (0, .did (.derive 1 1 .observe)), (0, .did (.release 11)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [12] 5)), (0, .did (.write 13 11 [0])), (0, .did (.move 12 1 14 12)),
      (0, .did (.read 14 14)), (1, .did (.write 10 10 [0])), (1, .did (.write 9 0 [7])), (1, .finish), (0, .join 1), (0, .did (.read 14 13)), (0, .did (.release 7)), (0, .did (.write 14 15 [0])), (0, .did .exit), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 30 = some (.data [7]) ∧ σ.st.S.C.length = 2 := by
  refine charted (program_formed _) [(0, 110, 0), (1, 9, 0), (0, 21, 0)] ?_ ?_ <;> decide +kernel

/-- The task ends while `start` still prepares its result: the handle that is delivered bears the loan and the duty all the same, and the terminator observes an end that is already there. -/
theorem handled_early (m : Mach) : Realized (reference _) (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify)), (0, .launch 1 [9] []), (0, .did (.write 6 8 [1])),
      (1, .did (.write 10 10 [0])), (1, .did (.write 9 0 [7])), (1, .finish), (0, .did (.write 6 9 [49])), (0, .did (.move 6 6 4 1)), (0, .did .exit), (0, .did (.derive 1 1 .observe)), (0, .did (.release 11)), (0, .did (.derive 1 1 .modify)),
      (0, .did (.enter [12] 5)), (0, .did (.write 13 11 [0])), (0, .did (.move 12 1 14 12)), (0, .did (.read 14 14)), (0, .join 1), (0, .did (.read 14 13)), (0, .did (.release 7)), (0, .did (.write 14 15 [0])), (0, .did .exit), (0, .did (.read 0 0)),
      (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 30 = some (.data [7]) ∧ σ.st.S.C.length = 2 := by
  refine charted (program_formed _) [(0, 72, 0), (1, 9, 0), (0, 59, 0)] ?_ ?_ <;> decide +kernel

/-- **The interruption before the publication** (B7.39): `start` reads 0, ends the loan by its bearer, and delivers a handle without task nor duty; no context is created, and the terminator only takes the handle. -/
theorem handled_quits (m : Mach) : Realized (reference _) (program 0) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.release 7)), (0, .did (.write 6 8 [0])), (0, .did (.write 6 9 [0])), (0, .did (.move 6 6 4 1)), (0, .did .exit),
      (0, .did (.derive 1 1 .observe)), (0, .did (.release 8)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [9] 5)), (0, .did (.write 10 10 [0])), (0, .did (.move 9 1 11 11)), (0, .did (.read 11 13)), (0, .did .exit), (0, .did (.read 0 0)),
      (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 30 = some (.data [0]) ∧ σ.st.S.C.length = 1 := by
  refine charted (program_formed _) [(0, 100, 0)] ?_ ?_ <;> decide +kernel

/-! ### Two uses of each contract -/

/-- The state at the call of `start`, where the data is 5. -/
theorem start_ready (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify))] fun σ => calledBy (program 5) σ 0 = some 30 ∧ σ.st.V 0 = some 5 := by
  refine roamed [(0, 21, 0)] ?_
  decide +kernel

/-- The state at the call of `start`, where the data is 6. -/
theorem start_ready_other (m : Mach) : Strolled (program 6) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [6])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify))] fun σ => calledBy (program 6) σ 0 = some 30 ∧ σ.st.V 0 = some 6 := by
  refine roamed [(0, 21, 0)] ?_
  decide +kernel

/-- The state at the call of `join(end self)`, with a task that has not ended. -/
theorem finish_ready (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify)), (0, .launch 1 [9] []), (0, .did (.write 6 8 [1])),
      (0, .did (.write 6 9 [49])), (0, .did (.move 6 6 4 1)), (0, .did .exit), (0, .did (.derive 1 1 .observe)), (0, .did (.release 11)), (0, .did (.derive 1 1 .modify))] fun σ => calledBy (program 5) σ 0 = some 31 ∧ σ.st.V 4 = some 49 := by
  refine roamed [(0, 92, 0)] ?_
  decide +kernel

/-- The state at the call of `join(end self)`, without task. -/
theorem finish_ready_other (m : Mach) : Strolled (program 0) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [0])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.release 7)), (0, .did (.write 6 8 [0])), (0, .did (.write 6 9 [0])), (0, .did (.move 6 6 4 1)), (0, .did .exit),
      (0, .did (.derive 1 1 .observe)), (0, .did (.release 8)), (0, .did (.derive 1 1 .modify))] fun σ => calledBy (program 0) σ 0 = some 31 ∧ σ.st.V 4 = some 0 := by
  refine roamed [(0, 77, 0)] ?_
  decide +kernel

/-- The state before the creation of the task, where the data is 5. -/
theorem work_ready (m : Mach) : Strolled (program 5) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify))] fun σ => launchedBy (program 5) σ 0 = some (32, [(0, .desig 9 0)]) ∧ σ.st.V 0 = some 5 := by
  refine roamed [(0, 67, 0)] ?_
  decide +kernel

/-- The state before the creation of the task, where the data is 6. -/
theorem work_ready_other (m : Mach) : Strolled (program 6) m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [6])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify))] fun σ => launchedBy (program 6) σ 0 = some (32, [(0, .desig 9 0)]) ∧ σ.st.V 0 = some 6 := by
  refine roamed [(0, 67, 0)] ?_
  decide +kernel

/-! ### A delegate that is observed -/

/-- **A chain of two observed delegations** (B7.10; B7.27; B7.39, H1): the task has lent again what it has received, and awaits its delegate before it ends; the terminator awaits the task. So the write of the delegate comes before the read of the entry, which has never observed the delegate itself. In `nested_unordered` the task does not await it, and nothing orders the two accesses. -/
theorem relayed_ordered (m : Mach) : Rejoined (reference _) relayed m [(0, .did (.enter [] 5)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [3, 4] 5)), (0, .did (.write 5 5 [0])),
      (0, .did (.derive 3 0 .modify)), (0, .did (.install 7 7)), (0, .did (.read 6 7)), (0, .did (.read 7 0)), (0, .did (.derive 7 0 .observe)), (0, .did (.release 8)), (0, .did (.derive 7 0 .modify)), (0, .launch 1 [9] []), (0, .did (.write 6 8 [1])),
      (0, .did (.write 6 9 [49])), (0, .did (.move 6 6 4 1)), (0, .did .exit), (0, .did (.derive 1 1 .observe)), (0, .did (.release 11)), (0, .did (.derive 1 1 .modify)), (0, .did (.enter [12] 5)), (0, .did (.write 13 11 [0])), (0, .did (.move 12 1 14 12)),
      (0, .did (.read 14 14)), (1, .did (.write 10 10 [0])), (1, .did (.derive 9 0 .observe)), (1, .did (.release 15)), (1, .did (.derive 9 0 .modify)), (1, .launch 2 [16] []), (2, .did (.write 17 16 [0])), (2, .did (.write 16 0 [7])), (2, .finish),
      (1, .join 2), (1, .finish), (0, .join 1), (0, .did (.read 14 13)), (0, .did (.release 7)), (0, .did (.write 14 15 [0])), (0, .did .exit), (0, .did (.read 0 0)), (0, .did .exit)] 2 0 146 140 164 := by
  refine rejoined (init_of rfl fun _ => rfl) [(0, 110, 0), (1, 24, 0), (2, 9, 0), (1, 3, 0), (0, 21, 0)] [(1, 143)] ?_ (by decide) ?_ <;> decide +kernel

/-- **The preconditions of the contracts have distinct uses** (B7.1; B7.3): the same operands, on states where the data is distinct; and for the terminator, with a task or without. -/
theorem handled_uses : (∃ ρ lam t st ρ' lam' t' st', (starting.pact (concert (Φ := []) terms).tasks ρ).pre lam 0 t st ∧ (starting.pact (concert (Φ := []) terms).tasks ρ').pre lam' 0 t' st' ∧ st.V 0 = some 5 ∧ st'.V 0 = some 6) ∧
    (∃ ρ lam t st ρ' lam' t' st', (finishing.pact (concert (Φ := []) terms).tasks ρ).pre lam 0 t st ∧ (finishing.pact (concert (Φ := []) terms).tasks ρ').pre lam' 0 t' st' ∧ st.V 4 = some 49 ∧ st'.V 4 = some 0) ∧
    ∃ t st t' st', setting.Enlisted [] (setting.sense t st) 0 t st ∧ setting.Enlisted [] (setting.sense t' st') 0 t' st' ∧ st.V 0 = some 5 ∧ st'.V 0 = some 6 := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨ρ, lam, t, st, h₁, h₂⟩ := called_used (handled_accepted (v := 5) (by decide) .typed) (ψ := fun st => st.V 0 = some 5) (c := 0) (f := 30) (start_ready .typed) (K := starting) fun _ => rfl
    obtain ⟨ρ', lam', t', st', h₁', h₂'⟩ := called_used (handled_accepted (v := 6) (by decide) .typed) (ψ := fun st => st.V 0 = some 6) (c := 0) (f := 30) (start_ready_other .typed) (K := starting) fun _ => rfl
    exact ⟨ρ, lam, t, st, ρ', lam', t', st', h₁, h₁', h₂, h₂'⟩
  · obtain ⟨ρ, lam, t, st, h₁, h₂⟩ := called_used (handled_accepted (v := 5) (by decide) .typed) (ψ := fun st => st.V 4 = some 49) (c := 0) (f := 31) (finish_ready .typed) (K := finishing) fun _ => rfl
    obtain ⟨ρ', lam', t', st', h₁', h₂'⟩ := called_used (handled_accepted (v := 0) (by decide) .typed) (ψ := fun st => st.V 4 = some 0) (c := 0) (f := 31) (finish_ready_other .typed) (K := finishing) fun _ => rfl
    exact ⟨ρ, lam, t, st, ρ', lam', t', st', h₁, h₁', h₂, h₂'⟩
  · obtain ⟨t, st, h₁, -, h₂⟩ := used (handled_accepted (v := 5) (by decide) .typed) (ψ := fun st => st.V 0 = some 5) (c := 0) (f := 32) (work_ready .typed) (K := setting) rfl
    obtain ⟨t', st', h₁', -, h₂'⟩ := used (handled_accepted (v := 6) (by decide) .typed) (ψ := fun st => st.V 0 = some 6) (c := 0) (f := 32) (work_ready_other .typed) (K := setting) rfl
    exact ⟨t, st, t', st', h₁, h₁', h₂, h₂'⟩

end Ern.Corpus.ControlFlow.Handled
