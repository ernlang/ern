import Ern.Corpus.ControlFlowCharted
import Ern.Corpus.ControlFlowManned

/-!
# Control flow corpus: events that nothing orders (test module)

Executions whose graph corresponds to the history, is consistent and has a finite causal past, and where two events in conflict have no order: the program lacks the operation that would give one (B7.26–30; S2 C33, C44–C47). None of these programs is claimed to be accepted.

* `no_order`: an event is before no event of another context if its context creates none in between, has no observer of its end by then, and makes no release;
* `Graphed`: an execution with its graph, without any claim on the order of its accesses; `Astray`: two events in conflict that nothing orders;
* `early_unordered`: the borrower ends its right by an O3, and the creator writes without an awaiting; `nested_unordered`: the creator awaits a task, and not the one to which this task has lent what it had received; `flag_unordered`: a relaxed flag says that the work is done, and the creator does not await;
* `observers_unordered`: `observers_unrelated`: two contexts have observed the end of the same task: nothing orders their two awaitings, nor what they do then. This last graph has no pair in conflict: each observer is after the task.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles

/-! ## The absence of an order -/

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)}

/-- The event can give an order to the one that reads it (S2 C32.1, C40). -/
def Releasing : Trait → Prop
  | .store _ o _ | .update _ o _ _ => o = .release ∨ o = .acqRel ∨ o = .seqCst
  | _ => False

instance (t : Trait) : Decidable (Releasing t) := by unfold Releasing; split <;> infer_instance

/-- Between the places `i` and `j` the context `c` creates no context; before `j` nobody has observed its end; and it makes no release. -/
def Unlinked (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (c i j : Nat) : Prop := (∀ e ∈ makes ys, ¬ (i ≤ e.1 ∧ e.1 ≤ j ∧ e.2.1 = c)) ∧ (∀ e ∈ awaits ys, ¬ (e.1 ≤ j ∧ e.2.1 = c)) ∧ ∀ y ∈ ys, ∀ e ∈ ρ.events y.2, e.1 = c → ¬ Releasing e.2

instance (c i j : Nat) : Decidable (Unlinked ρ ys c i j) := by unfold Unlinked; infer_instance

/-- **Then nothing orders an event of `c` at `i` before one of another context at `j`** (S2 C32, C33): each path of `hb` that leaves a context goes through a creation that it makes, an observer of its end, or a release. -/
theorem no_order (hl : Lists ys H) (h : Unfolding H s) (hs : Sources ρ H) {c : Nat} {a b : (ρ.chronicle H).Ev} (hu : Unlinked ρ ys c a.1 b.1) (ha : ((ρ.chronicle H).last ρ.bytes).ctx a = c) (hb : ((ρ.chronicle H).last ρ.bytes).ctx b ≠ c) : ¬ ((ρ.chronicle H).last ρ.bytes).HB a b := by
  obtain ⟨u₁, u₂, u₃⟩ := hu
  have hso := hs.sound h
  have fwd : ∀ {x y}, ((ρ.chronicle H).last ρ.bytes).PoSw x y → (ρ.chronicle H).Before x y := fun hp => Chronicle.last_forward hso (.inl (hp.elim .inl fun h => .inr (.inl h)))
  have hle : ∀ {x y}, (ρ.chronicle H).Before x y → x.1 ≤ y.1 := fun h => h.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
  -- one step out of the context
  have out : ∀ {x y : (ρ.chronicle H).Ev}, ((ρ.chronicle H).last ρ.bytes).PoSw x y → ((ρ.chronicle H).last ρ.bytes).ctx x = c → a.1 ≤ x.1 → y.1 ≤ b.1 → ((ρ.chronicle H).last ρ.bytes).ctx y = c := fun {x y} hp hx hax hyb => by
    rcases hp with hp | ⟨u, m, hr, -⟩ | ⟨n, h₁, h₂⟩ | ⟨n, h₁, h₂⟩
    · exact (((ρ.chronicle H).last ρ.bytes).po_ctx hp).symm.trans hx
    · -- a release
      exfalso
      obtain ⟨z, hz, hk, he⟩ := Realization.event x
      have hcx : ((ρ.events z)[x.2.1]).1 = c := (congrArg Event.ctx he).symm.trans hx
      refine u₃ _ ((hl.mem _ _).1 hz) _ (List.getElem_mem hk) hcx ?_
      obtain ⟨o, k, hacc, hw, ho⟩ := hr
      have hm : (((ρ.chronicle H).last ρ.bytes).ev x).attrs = ρ.mark ((ρ.events z)[x.2.1]).2 := congrArg Event.attrs he
      unfold Graph.acc? at hacc
      rw [hm] at hacc
      generalize ((ρ.events z)[x.2.1]).2 = t at hacc
      cases t with
      | store l o' v | update l o' v v' => cases hacc; exact ho
      | load l o' v => cases hacc; exact hw.elim
      | read l v | write l v =>
        by_cases ha : AtomicLeaf Θ.ks l <;> simp [Realization.mark, ha] at hacc
      | _ => cases hacc
    · -- a creation
      exfalso
      obtain ⟨c', d, o, w, hz, -, hr⟩ := h.roles x _ h₁
      have hcx : c' = c := by
        obtain ⟨z, hz', hk, he⟩ := Realization.event x
        cases hz.symm.trans hz'
        have := actor_of (List.getElem_mem hk) fun k e => by
          have := (Realization.event_role x _ hz hk).symm.trans h₁
          rw [e] at this; cases this
        exact this.symm.trans ((congrArg Event.ctx he).symm.trans hx)
      subst hcx
      rcases hr with ⟨-, ⟨-, ps, sh, vs, rfl⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩
      · exact u₁ _ (List.mem_filterMap.2 ⟨_, (hl.mem _ _).1 hz, rfl⟩) ⟨hax, Nat.le_trans (hle (fwd (.inr (.inr (.inl ⟨n, h₁, h₂⟩))))) hyb, rfl⟩
      · cases e
      · cases e
      · cases e
    · -- an awaiting
      exfalso
      obtain ⟨c', d, o, w, hz, -, hr⟩ := h.roles x _ h₁
      have hcx : c' = c := by
        obtain ⟨z, hz', hk, he⟩ := Realization.event x
        cases hz.symm.trans hz'
        have := actor_of (List.getElem_mem hk) fun k e => by
          have := (Realization.event_role x _ hz hk).symm.trans h₁
          rw [e] at this; cases this
        exact this.symm.trans ((congrArg Event.ctx he).symm.trans hx)
      have hn : n = c := by
        rcases hr with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩ <;> cases e
        exact hcx
      subst hn
      obtain ⟨c'', d', o', w', hz', -, hr'⟩ := h.roles y _ h₂
      rcases hr' with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, rfl⟩⟩ | ⟨-, _, -, e⟩
      · cases e
      · cases e
      · cases e
        exact u₂ _ (List.mem_filterMap.2 ⟨_, (hl.mem _ _).1 hz', rfl⟩) ⟨hyb, rfl⟩
      · cases e
  have stay : ∀ {x y}, ((ρ.chronicle H).last ρ.bytes).HB x y → ((ρ.chronicle H).last ρ.bytes).ctx x = c → a.1 ≤ x.1 → y.1 ≤ b.1 → ((ρ.chronicle H).last ρ.bytes).ctx y = c := fun {x y} hxy hx hax => by
    induction hxy with
    | single hp => exact out hp hx hax
    | tail hp hq ih => exact fun hyb => out hq (ih (Nat.le_trans (hle (fwd hq)) hyb)) (Nat.le_trans hax (hle (Chronicle.trans_forward fwd hp))) hyb
  exact fun hab => hb (stay hab ha (Nat.le_refl _) (Nat.le_refl _))

instance (t : Trait) : Decidable (Writing t) := by unfold Writing; split <;> infer_instance
instance (t : Trait) : Decidable (Plain t) := by unfold Plain; split <;> infer_instance
instance (t t' : Trait) : Decidable (Contact t t') := by
  refine @instDecidableAnd _ _ (decidable_of_iff (t.leaf ≠ none ∧ t.leaf = t'.leaf) ⟨fun ⟨h, e⟩ => ?_, fun ⟨l, h, h'⟩ => ⟨by rw [h]; nofun, by rw [h, h']⟩⟩) inferInstance
  obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.1 h
  exact ⟨l, hl, e.symm.trans hl⟩

/-- **An execution with its graph** (B7.23–25; S2 C26–C34, C47): it corresponds to the history, it is consistent and has a finite causal past. Nothing is said of the order of its accesses. -/
def Graphed (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (N : Nat) : Prop := ∃ K : StepEvents (ρ.chronicle H).Ev, Depicts ρ H N K ∧ (((ρ.chronicle H).last ρ.bytes).EventConsistent ∧ ((ρ.chronicle H).last ρ.bytes).FiniteCausalPast) ∧
  Corresponds ((ρ.chronicle H).last ρ.bytes) (publicState H s N) ((publics H N).map (·.2)) K ∧ LifecycleOK ((ρ.chronicle H).last ρ.bytes) (publicState H s N) ((publics H N).map (·.2)) K

/-- **Two events of two contexts, at the places `i` and `j`, that nothing orders**: neither the first one nor any later event of its context, the loss of its right included, comes before the second one; and `clash` says if they are in conflict (S2 C33, C44–C46). -/
def Astray (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (i j : Nat) (clash : Bool) : Prop := ∃ a b : (ρ.chronicle H).Ev, ∃ t t', a.1 = i ∧ b.1 = j ∧ traitAt ρ H a = some t ∧ traitAt ρ H b = some t' ∧ (clash = true → Contact t t') ∧ ((ρ.chronicle H).last ρ.bytes).ctx a ≠ ((ρ.chronicle H).last ρ.bytes).ctx b ∧
  (∀ r : (ρ.chronicle H).Ev, ((ρ.chronicle H).last ρ.bytes).ctx r = ((ρ.chronicle H).last ρ.bytes).ctx a → i ≤ r.1 → ¬ ((ρ.chronicle H).last ρ.bytes).HB r b) ∧ ¬ ((ρ.chronicle H).last ρ.bytes).HB b a

/-- What is computed for it. -/
def Lost (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (i j : Nat) (clash : Bool) : Prop := i < j ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e ∈ ρ.events x.2, ∃ e' ∈ ρ.events y.2, e.1 ≠ e'.1 ∧ (clash = true → Contact e.2 e'.2) ∧ Unlinked ρ ys e.1 i j

instance (i j : Nat) (clash : Bool) : Decidable (Lost ρ ys i j clash) := by unfold Lost; infer_instance

theorem Lost.astray {i j : Nat} {clash : Bool} (hl : Lists ys H) (h : Unfolding H s) (hs : Sources ρ H) (ht : Lost ρ ys i j clash) : Astray ρ H i j clash := by
  obtain ⟨hlt, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e, he, e', he', hne, hc, hu⟩ := ht
  have hx := (hl.mem _ _).2 hx
  have hy := (hl.mem _ _).2 hy
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  obtain ⟨k', hk', ek'⟩ := List.getElem_of_mem he'
  have hca : ((ρ.chronicle H).last ρ.bytes).ctx (produced hx k hk) = e.1 := (produced_ctx hx hk).trans (by rw [ek])
  have hcb : ((ρ.chronicle H).last ρ.bytes).ctx (produced hy k' hk') = e'.1 := (produced_ctx hy hk').trans (by rw [ek'])
  have hfwd : ∀ {a b}, ((ρ.chronicle H).last ρ.bytes).HB a b → (ρ.chronicle H).Before a b := fun hb => Chronicle.trans_forward (fun hp => Chronicle.last_forward (hs.sound h) (.inl (hp.elim .inl fun h => .inr (.inl h)))) hb
  refine ⟨produced hx k hk, produced hy k' hk', e.2, e'.2, rfl, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) ek), (traitAt_some (e := produced hy k' hk') hy hk').trans (congrArg (fun z => some z.2) ek'), hc, by rw [hca, hcb]; exact hne, fun r hr hle => ?_, fun hb => ?_⟩
  · refine no_order hl h hs (c := e.1) ?_ (hr.trans hca) (by rw [hcb]; exact Ne.symm hne)
    exact ⟨fun z hz ⟨h₁, h₂⟩ => hu.1 z hz ⟨Nat.le_trans hle h₁, h₂⟩, hu.2⟩
  · rcases hfwd hb with h' | ⟨h', -⟩
    · exact absurd h' (Nat.lt_asymm hlt)
    · exact absurd h' (Nat.ne_of_gt hlt)

end

/-! ## Executions -/

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach}

/-- An execution of the machine `m` from the start of `P`, whose operations are `l`, with its graph, where nothing orders two events, at the places `i` and `j`. -/
def Wandered (ρ : Realization (capΘ at4 sat ends)) (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (l : List (Nat × Stride)) (i j : Nat) (clash : Bool) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ stridesOf h = l ∧ Graphed ρ (historyOf (cfgOf h σ) (actOf h)) (fun i => (cfgOf h σ i).st) h.length ∧ Astray ρ (historyOf (cfgOf h σ) (actOf h)) i j clash

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

theorem wandered {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (cs : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {i j : Nat} {clash : Bool} (h : (roam P .typed (phrases cs) P.init []).map (·.1.reverse) = some l)
    (hg : gather P 0 (phrases cs) P.init [] (fun ys => decide (FedIn ρ (fun _ => none) ys) && decide (Lost ρ ys i j clash)) = true) : Wandered ρ P m l i j clash := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := roam_spec h₁
  have hr : Run (Step P (Ext.empty _) m) (.running P.init) _ (.running _) := runs_run (runs_any m h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true] at hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hS := (of_decide_eq_true hg.1 : FedIn ρ _ _).sources hL
  refine ⟨_, _, hr, ?_, ?_, (of_decide_eq_true hg.2 : Lost ρ _ i j clash).astray hL hU hS⟩
  · rw [← h₂, h₄]; rfl
  obtain ⟨K, hK⟩ := depicted hU ρ (trace P P.init (tread P (phrases cs) P.init)).length
  have hc := corresponds (rf := ((ρ.chronicle _).last ρ.bytes).rf) (mo := ((ρ.chronicle _).last ρ.bytes).mo) hU (fun i hi => by unfold historyOf actOf; rw [List.getElem?_eq_none hi]; rfl) hK
  exact ⟨K, hK, hS.consistent hU, hc, hc.lifecycle⟩

end

end Ern.Corpus.ControlFlow.Events

namespace Ern.Corpus.ControlFlow.Unordered

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## Four executions -/

/-! ### An O3 is not an awaiting -/

/-- `early(p)`: `*p = 7; end p`. -/
def early : Func Θf Empty where
  name := 10
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := .seq (once (.write (.var 10) (datum 7))) (once (.release (.var 10)))

/-- The launch of the function `f` on `&mut o`. -/
def lending (f site : Nat) (o : Opd) (task : Nat) : Launch Θf Empty where
  site := { fn := .code f, site := site, args := [{ param := 0, opd := o, held := 20 + 10 * site, taken := 21 + 10 * site }] }
  task := task

def one : Nat → Option LVal := Roles.look [(1, .desig 0 0)]

/-- `let mut y = 5; let k = launch early(&mut y); y = 3; join k`. -/
def earlyProgram : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := one
  entry := series [once (.write (.var 1) (datum 5)), (lending 10 1 (.var 1) 22).plan early.sig, once (.write (.var 1) (datum 3)), once (.join (.var 22))]
  funs := [early]

/-- **The end of a right orders nothing** (B7.10; S2 C45): the task ends its access by an O3 after its write, and the creator writes, which the state allows; nothing orders the two writes, nor the loss of the right before the second one. -/
theorem early_unordered (m : Mach) : Wandered (reference _) earlyProgram m [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 1)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [2] []), (1, .did (.write 3 1 [0])), (1, .did (.write 2 0 [7])), (1, .did (.release 2)),
      (0, .did (.write 0 0 [3])), (1, .finish), (0, .join 1), (0, .did .exit)] 30 33 true := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 23, 0), (1, 10, 0), (0, 1, 0), (1, 2, 0), (0, 4, 0)] ?_ ?_ <;> decide +kernel

/-! ### The delegate that is not awaited -/

def inner : Func Θf Empty where
  name := 11
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 7))

/-- `outer(p)`: `launch inner(&mut *p)`. -/
def outer : Func Θf Empty where
  name := 12
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := (lending 11 2 (.var 10) 23).plan inner.sig

/-- `let mut y = 5; let k = launch outer(&mut y); join k; y`. -/
def nestedProgram : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := one
  entry := series [once (.write (.var 1) (datum 5)), (lending 12 1 (.var 1) 22).plan outer.sig, once (.join (.var 22)), once (.readV (.var 1)) (some 41)]
  funs := [inner, outer]

/-- **The completion of a task is not that of its delegate** (B7.10, B7.27): the task to which the access has been lent again has written and has ended; the creator awaits the first task only, and its read is not ordered after the write. -/
theorem nested_unordered (m : Mach) : Wandered (reference _) nestedProgram m [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 1)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [2] []), (1, .did (.write 3 1 [0])), (1, .did (.derive 2 0 .observe)),
      (1, .did (.release 4)), (1, .did (.derive 2 0 .modify)), (1, .launch 2 [5] []), (1, .finish), (2, .did (.write 6 2 [0])), (2, .did (.write 5 0 [7])), (2, .finish), (0, .join 1), (0, .did (.read 0 0)), (0, .did .exit)] 53 58 true := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 23, 0), (1, 24, 0), (2, 9, 0), (0, 5, 0)] ?_ ?_ <;> decide +kernel

/-! ### A flag that is read without synchronization -/

abbrev Φ : List Nat := [1]

/-- `marks(p, f)`: `*p = 7; end p; store relaxed f 1`. -/
def marks : Func (Θo Φ) Empty where
  name := 13
  sig := { params := [⟨.modify, leaf⟩, ⟨.observe, leaf⟩] }
  schema := { params := [10, 11] }
  body := series [once (.write (.var 10) (datum 7)), once (.release (.var 10)), once (.store (.var 11) (some .relaxed) (datum 1))]

/-- `let mut y = 5; let done = 0; let k = launch marks(&mut y, &done); if load relaxed done { y }; join k`. -/
def flagProgram : Program (Θo Φ) Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0), (2, .desig 1 1)]
  entry := series [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 0)),
    ({ site := { fn := .code 13, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }, { param := 1, opd := .var 2, held := 23, taken := 24 }] }, task := 22 } : Launch (Θo Φ) Empty).plan marks.sig,
    once (.observe (.var 2) .relaxed) (some 40), .cond (.var 40) (once (.readV (.var 1)) (some 41)) .skip, once (.join (.var 22))]
  funs := [marks]

/-- **A value that is read is not a synchronization** (B7.22, B7.23; S2 C32.1, C40): the creator reads the relaxed flag that the task has set after its write, and then the place; nothing orders the write before the read. -/
theorem flag_unordered (m : Mach) : Wandered (reference _) flagProgram m [(0, .did (.enter [] 2)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [0])), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 2)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [4, 3] []),
      (1, .did (.write 5 2 [0])), (1, .did (.write 4 0 [7])), (1, .did (.release 4)), (1, .store 1 [1]), (0, .see 1 1), (0, .did (.read 0 0)), (1, .finish), (0, .join 1), (0, .did .exit)] 35 48 true := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 28, 0), (1, 13, 0), (0, 9, 1), (1, 2, 0), (0, 3, 0)] ?_ ?_ <;> decide +kernel

/-! ### Two observers of one task -/

/-- `rest()`: a task that does nothing. -/
def rest : Func Θf Empty where
  name := 14
  sig := { params := [] }
  schema := {}
  body := .skip

/-- `follow(k)`: `join k; let z = 1`. -/
def followTask : Func Θf Empty where
  name := 15
  sig := { params := [⟨.move, leaf⟩] }
  schema := { params := [11], locals := [(12, leaf)] }
  body := series [once (.readV (.var 11)) (some 31), once (.join (.var 31)), once (.write (.var 12) (datum 1))]

/-- `let k = launch rest(); let t = k; let j = launch follow(move t); join k; w = 3; join j`. -/
def observersProgram : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0), (2, .desig 1 1)]
  entry := series [({ site := { fn := .code 14, site := 1 }, task := 22 } : Launch Θf Empty).plan rest.sig, once (.write (.var 1) (.var 22)),
    ({ site := { fn := .code 15, site := 2, args := [{ param := 0, opd := .var 1, held := 24, taken := 25 }] }, task := 23 } : Launch Θf Empty).plan followTask.sig, once (.join (.var 22)), once (.write (.var 2) (datum 3)), once (.join (.var 23))]
  funs := [rest, followTask]

/-- **Two observers of one task are not ordered** (B7.12, B7.27; S2 C32.3): each awaiting is after the end of the task, and nothing orders the two awaitings. -/
theorem observers_unordered (m : Mach) : Wandered (reference _) observersProgram m [(0, .did (.enter [] 2)), (0, .launch 1 [] []), (0, .did (.write 0 0 [1])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 3)), (0, .launch 2 [] [(0, 0)]), (1, .did (.write 2 2 [0])), (1, .finish), (2, .did (.write 4 3 [0])),
      (2, .did (.read 5 4)), (2, .join 1), (2, .did (.write 6 5 [1])), (2, .finish), (0, .join 1), (0, .did (.write 1 1 [3])), (0, .join 2), (0, .did .exit)] 45 50 false := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 27, 0), (1, 8, 0), (2, 15, 0), (0, 8, 0)] ?_ ?_ <;> decide +kernel

/-- Nor does the first awaiting, or what follows it in its context, come before what the second observer does after its own one. -/
theorem observers_unrelated (m : Mach) : Wandered (reference _) observersProgram m [(0, .did (.enter [] 2)), (0, .launch 1 [] []), (0, .did (.write 0 0 [1])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 3)), (0, .launch 2 [] [(0, 0)]), (1, .did (.write 2 2 [0])), (1, .finish), (2, .did (.write 4 3 [0])),
      (2, .did (.read 5 4)), (2, .join 1), (2, .did (.write 6 5 [1])), (2, .finish), (0, .join 1), (0, .did (.write 1 1 [3])), (0, .join 2), (0, .did .exit)] 45 53 false := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 27, 0), (1, 8, 0), (2, 15, 0), (0, 8, 0)] ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Unordered
