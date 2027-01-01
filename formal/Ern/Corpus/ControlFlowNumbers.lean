import Ern.ControlFlow.Discreet
import Ern.Corpus.ControlFlowUnordered

/-!
# Control flow corpus: a number that tells what another context has done (test module)

The kernel numbers what it creates in the order of the machine (S2 C4; S1 §74). A program that reads such a number can learn that another context has made progress, and nothing orders what it does then (B1.5; B7.26–29).

* `program`: the task writes `y`, ends its right on `y`, then pins and unpins `w`; the entry pins and unpins `z`, and tests the number of its own pin: 1 says that the task has made its O15, so its right on `y` has ended, and the entry writes `y`. `numbers_unordered`: an execution on both machines, with a graph that corresponds to it, where the two writes are in conflict and nothing orders them, nor the loss of the right of the task before the second one;
* `created`: the same with two launches of empty tasks: the number of the context that the entry creates tells whether the task has created its own; `created_unordered`;
* `no_order_from`: what a set of contexts does stays without effect on the others for `hb`, if no creation, no observation of an end and no release leaves the set;
* `numbers_outside`, `created_outside`: both programs are outside of the fragment, whatever the parts: a task pins nothing and creates no context there.

What is shown is one execution of each program, and nothing for each interleaving: no acceptance of these programs is claimed, nor that they would be a counterexample to a composition without this condition. The safe language does not expose these numbers: an identity is opaque within its sort (B1.1.4–6), and the type that enforces it is owed by Specification 4. The machine gives the number as data, so these terms can test it. The condition is sufficient, and not necessary: a task that pins and ignores the number does no harm.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles

/-! ## A set of contexts without a way out -/

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)}

/-- Between the places `i` and `j`, what the contexts of `C` create is in `C`, and so is each observer of their end; and they make no release. -/
def Enclosed (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (C : List Nat) (i j : Nat) : Prop := (∀ e ∈ makes ys, i ≤ e.1 → e.1 ≤ j → e.2.1 ∈ C → e.2.2 ∈ C) ∧ (∀ e ∈ awaits ys, e.1 ≤ j → e.2.1 ∈ C → e.2.2 ∈ C) ∧ ∀ y ∈ ys, ∀ e ∈ ρ.events y.2, e.1 ∈ C → ¬ Releasing e.2

instance (C : List Nat) (i j : Nat) : Decidable (Enclosed ρ ys C i j) := by unfold Enclosed; infer_instance

/-- **Then nothing orders an event of one of them at `i` before one of another context at `j`** (S2 C32, C33): `no_order`, for several contexts. -/
theorem no_order_from (hl : Lists ys H) (h : Unfolding H s) (hs : Sources ρ H) {C : List Nat} {a b : (ρ.chronicle H).Ev} (hu : Enclosed ρ ys C a.1 b.1) (ha : ((ρ.chronicle H).last ρ.bytes).ctx a ∈ C) (hb : ((ρ.chronicle H).last ρ.bytes).ctx b ∉ C) : ¬ ((ρ.chronicle H).last ρ.bytes).HB a b := by
  obtain ⟨u₁, u₂, u₃⟩ := hu
  have hso := hs.sound h
  have fwd : ∀ {x y}, ((ρ.chronicle H).last ρ.bytes).PoSw x y → (ρ.chronicle H).Before x y := fun hp => Chronicle.last_forward hso (.inl (hp.elim .inl fun h => .inr (.inl h)))
  have hle : ∀ {x y}, (ρ.chronicle H).Before x y → x.1 ≤ y.1 := fun h => h.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
  -- one step out of the context
  have out : ∀ {x y : (ρ.chronicle H).Ev}, ((ρ.chronicle H).last ρ.bytes).PoSw x y → ((ρ.chronicle H).last ρ.bytes).ctx x ∈ C → a.1 ≤ x.1 → y.1 ≤ b.1 → ((ρ.chronicle H).last ρ.bytes).ctx y ∈ C := fun {x y} hp hx hax hyb => by
    rcases hp with hp | ⟨u, m, hr, -⟩ | ⟨n, h₁, h₂⟩ | ⟨n, h₁, h₂⟩
    · rw [show ((ρ.chronicle H).last ρ.bytes).ctx y = _ from (((ρ.chronicle H).last ρ.bytes).po_ctx hp).symm]; exact hx
    · -- a release
      exfalso
      obtain ⟨z, hz, hk, he⟩ := Realization.event x
      have hcx : ((ρ.events z)[x.2.1]).1 ∈ C := by rw [show ((ρ.events z)[x.2.1]).1 = _ from (congrArg Event.ctx he).symm]; exact hx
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
        by_cases ha : OneUnit Θ l <;> simp [Realization.mark, ha] at hacc
      | _ => cases hacc
    · -- a creation: the event of the created context
      obtain ⟨c', d, o, w, hz, -, hr⟩ := h.roles x _ h₁
      have hcx : c' = ((ρ.chronicle H).last ρ.bytes).ctx x := by
        obtain ⟨z, hz', hk, he⟩ := Realization.event x
        cases hz.symm.trans hz'
        have := actor_of (List.getElem_mem hk) fun k e => by
          have := (Realization.event_role x _ hz hk).symm.trans h₁
          rw [e] at this; cases this
        exact this.symm.trans (congrArg Event.ctx he).symm
      rcases hr with ⟨-, ⟨e', ps, sh, vs, rfl⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩
      · cases e'
        have hy : ((ρ.chronicle H).last ρ.bytes).ctx y = (s x.1).S.C.length := by
          obtain ⟨c₂, d₂, o₂, w₂, hz₂, -, hr₂⟩ := h.roles y _ h₂
          rcases hr₂ with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨hle₂, n₂, hf, e⟩
          · cases e
          · cases e
          · cases e
          · cases e
            obtain ⟨z, hz', hk, he⟩ := Realization.event y
            cases hz₂.symm.trans hz'
            refine (congrArg Event.ctx he).trans ?_
            show ((ρ.events (.done c₂ d₂ o₂ (s y.1) (s (y.1 + 1))))[y.2.1]).1 = _
            have hk' : y.2.1 < ((ρ.beat c₂ (s y.1) (s (y.1 + 1)) d₂ o₂).all.map (c₂, ·) ++ (d₂.fresh (s y.1).S).toList.map fun n => (n, Trait.role (.start n))).length := hk
            show (((ρ.beat c₂ (s y.1) (s (y.1 + 1)) d₂ o₂).all.map (c₂, ·) ++ (d₂.fresh (s y.1).S).toList.map fun n => (n, Trait.role (.start n)))[y.2.1]'hk').1 = _
            rw [List.getElem_append_right (by rw [List.length_map]; exact hle₂)]
            have : ∀ {k : Nat} (hk : k < ((d₂.fresh (s y.1).S).toList.map fun n => (n, Trait.role (.start n))).length), (((d₂.fresh (s y.1).S).toList.map fun n => (n, Trait.role (.start n)))[k]).1 = (s x.1).S.C.length := fun {k} hk => by
              obtain ⟨n, hn, e⟩ := List.mem_map.1 (List.getElem_mem hk)
              rw [hf] at hn
              cases List.mem_singleton.1 hn; rw [← e]
            exact this _
        rw [hy]
        exact u₁ _ (List.mem_filterMap.2 ⟨_, (hl.mem _ _).1 hz, rfl⟩) hax (Nat.le_trans (hle (fwd (.inr (.inr (.inl ⟨_, h₁, h₂⟩))))) hyb) (by rw [hcx]; exact hx)
      · cases e
      · cases e
      · cases e
    · -- an awaiting: the observer
      obtain ⟨c', d, o, w, hz, -, hr⟩ := h.roles x _ h₁
      have hcx : c' = ((ρ.chronicle H).last ρ.bytes).ctx x := by
        obtain ⟨z, hz', hk, he⟩ := Realization.event x
        cases hz.symm.trans hz'
        have := actor_of (List.getElem_mem hk) fun k e => by
          have := (Realization.event_role x _ hz hk).symm.trans h₁
          rw [e] at this; cases this
        exact this.symm.trans (congrArg Event.ctx he).symm
      have hn : n = c' := by rcases hr with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, -⟩⟩ | ⟨-, _, -, e⟩ <;> cases e; rfl
      obtain ⟨c'', d', o', w', hz', -, hr'⟩ := h.roles y _ h₂
      have hcy : c'' = ((ρ.chronicle H).last ρ.bytes).ctx y := by
        obtain ⟨z, hz₁, hk, he⟩ := Realization.event y
        cases hz'.symm.trans hz₁
        have := actor_of (List.getElem_mem hk) fun k e => by
          have := (Realization.event_role y _ hz' hk).symm.trans h₂
          rw [e] at this; cases this
        exact this.symm.trans (congrArg Event.ctx he).symm
      rcases hr' with ⟨-, ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, e, rfl⟩⟩ | ⟨-, _, -, e⟩
      · cases e
      · cases e
      · cases e
        rw [← hcy]
        exact u₂ _ (List.mem_filterMap.2 ⟨_, (hl.mem _ _).1 hz', rfl⟩) hyb (by rw [show n = _ from hn, hcx]; exact hx)
      · cases e
  have stay : ∀ {x y}, ((ρ.chronicle H).last ρ.bytes).HB x y → ((ρ.chronicle H).last ρ.bytes).ctx x ∈ C → a.1 ≤ x.1 → y.1 ≤ b.1 → ((ρ.chronicle H).last ρ.bytes).ctx y ∈ C := fun {x y} hxy hx hax => by
    induction hxy with
    | single hp => exact out hp hx hax
    | tail hp hq ih => exact fun hyb => out hq (ih (Nat.le_trans (hle (fwd hq)) hyb)) (Nat.le_trans hax (hle (Chronicle.trans_forward fwd hp))) hyb
  exact fun hab => hb (stay hab ha (Nat.le_refl _) (Nat.le_refl _))

/-- What is computed: an event of `C` at `i`, one of another context at `j`, in conflict, and `C` is without a way out between them. -/
def Escaped (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (C : List Nat) (i j : Nat) : Prop := (i < j ∧ Enclosed ρ ys C i j) ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e ∈ ρ.events x.2, ∃ e' ∈ ρ.events y.2, (e.1 ∈ C ∧ e'.1 ∉ C) ∧ Contact e.2 e'.2

instance (C : List Nat) (i j : Nat) : Decidable (Escaped ρ ys C i j) := by
  unfold Escaped
  refine @instDecidableAnd _ _ inferInstance (@List.decidableBEx _ _ (fun x => @instDecidableAnd _ _ _ (@List.decidableBEx _ _ (fun y => @instDecidableAnd _ _ _ (@List.decidableBEx _ _ (fun e => @List.decidableBEx _ _ (fun e' => @instDecidableAnd _ _ _ (inferInstanceAs (Decidable (Contact e.2 e'.2)))) _) _)) _)) _)

theorem Escaped.astray {C : List Nat} {i j : Nat} (hl : Lists ys H) (h : Unfolding H s) (hs : Sources ρ H) (ht : Escaped ρ ys C i j) : Astray ρ H i j true := by
  obtain ⟨⟨hlt, hu⟩, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e, he, e', he', ⟨hin, hout⟩, hc⟩ := ht
  have hx := (hl.mem _ _).2 hx
  have hy := (hl.mem _ _).2 hy
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  obtain ⟨k', hk', ek'⟩ := List.getElem_of_mem he'
  have hca : ((ρ.chronicle H).last ρ.bytes).ctx (produced hx k hk) = e.1 := (produced_ctx hx hk).trans (by rw [ek])
  have hcb : ((ρ.chronicle H).last ρ.bytes).ctx (produced hy k' hk') = e'.1 := (produced_ctx hy hk').trans (by rw [ek'])
  have hfwd : ∀ {a b}, ((ρ.chronicle H).last ρ.bytes).HB a b → (ρ.chronicle H).Before a b := fun hb => Chronicle.trans_forward (fun hp => Chronicle.last_forward (hs.sound h) (.inl (hp.elim .inl fun h => .inr (.inl h)))) hb
  refine ⟨produced hx k hk, produced hy k' hk', e.2, e'.2, rfl, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) ek), (traitAt_some (e := produced hy k' hk') hy hk').trans (congrArg (fun z => some z.2) ek'), fun _ => hc, by rw [hca, hcb]; exact fun h => hout (h ▸ hin), fun r hr hle => ?_, fun hb => ?_⟩
  · refine no_order_from hl h hs (C := C) ?_ (by rw [hr.trans hca]; exact hin) (by rw [hcb]; exact hout)
    exact ⟨fun z hz h₁ => hu.1 z hz (Nat.le_trans hle h₁), hu.2⟩
  · rcases hfwd hb with h' | ⟨h', -⟩
    · exact absurd h' (Nat.lt_asymm hlt)
    · exact absurd h' (Nat.ne_of_gt hlt)

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {m : Mach} [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

theorem wandered_from {ρ : Realization (capΘ at4 sat ends)} (hP : InitContract P) (C : List Nat) (cs : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {i j : Nat} (h : (roam P .typed (phrases cs) P.init []).map (·.1.reverse) = some l)
    (hg : gather P 0 (phrases cs) P.init [] (fun ys => decide (FedIn ρ (fun _ => none) ys) && decide (Escaped ρ ys C i j)) = true) : Wandered ρ P m l i j true := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := roam_spec h₁
  have hr : Run (Step P (Ext.empty _) m) (.running P.init) _ (.running _) := runs_run (runs_any m h₃)
  rw [gather_eq, List.reverse_nil, List.nil_append, Bool.and_eq_true] at hg
  have hU := run_unfolding hP hr
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := tread P (phrases cs) P.init) (n := 0) (σ := P.init)
  have hL : Lists _ _ := ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩
  have hS := (of_decide_eq_true hg.1 : FedIn ρ _ _).sources hL
  refine ⟨_, _, hr, ?_, ?_, (of_decide_eq_true hg.2 : Escaped ρ _ C i j).astray hL hU hS⟩
  · rw [← h₂, h₄]; rfl
  obtain ⟨K, hK⟩ := depicted hU ρ (trace P P.init (tread P (phrases cs) P.init)).length
  have hc := corresponds (rf := ((ρ.chronicle _).last ρ.bytes).rf) (mo := ((ρ.chronicle _).last ρ.bytes).mo) hU (fun i hi => by unfold historyOf actOf; rw [List.getElem?_eq_none hi]; rfl) hK
  exact ⟨K, hK, hS.consistent hU, hc, hc.lifecycle⟩

end

end Ern.Corpus.ControlFlow.Events

namespace Ern.Corpus.ControlFlow.Numbers

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-- `tell(p, q)`: `*p = 7; end p; let o = pin q; unpin o`. -/
def tell : Func Θf Empty where
  name := 10
  sig := { params := [⟨.modify, leaf⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 11] }
  body := series [once (.write (.var 10) (datum 7)), once (.release (.var 10)), once (.pin (.var 11)) (some 12), once (.unpin (.var 11) (.var 12))]

def telling : Launch Θf Empty where
  site := { fn := .code 10, site := 1, args := [{ param := 0, opd := .var 1, held := 30, taken := 31 }, { param := 1, opd := .var 2, held := 32, taken := 33 }] }
  task := 22

/-- `y = 5; let k = launch tell(&mut y, &mut w); let n = pin z; unpin n; if n < 1 { } else { y = 3 }; join k`. -/
def program : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2)]
  entry := series [once (.write (.var 1) (datum 5)), telling.plan tell.sig, once (.pin (.var 3)) (some 24), once (.unpin (.var 3) (.var 24)), once (.pure (.below 1) [.var 24]) (some 26), .cond (.var 26) .skip (once (.write (.var 1) (datum 3))), once (.join (.var 22))]
  funs := [tell]

/-- **Two writes of `y` that nothing orders**, nor the loss of the right of the task before the second one, in a graph that corresponds to the execution, is consistent and has a finite causal past (B7.26–29; S2 C33, C44–C46). -/
theorem numbers_unordered (m : Mach) : Wandered (reference _) program m [(0, .did (.enter [] 3)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 3)), (0, .did (.release 4)), (0, .did (.derive 0 0 .modify)), (0, .did (.derive 1 1 .modify)), (0, .launch 1 [5, 6] []),
    (1, .did (.write 7 3 [0])), (1, .did (.write 5 0 [7])), (1, .did (.release 5)), (1, .did (.pin 1)), (1, .did (.unpin 1)), (1, .finish), (0, .did (.pin 2)), (0, .did (.unpin 2)), (0, .did (.write 0 0 [3])), (0, .join 1), (0, .did .exit)] 39 62 true := by
  refine wandered (init_of rfl fun _ => rfl) [(0, 32, 0), (1, 18, 0), (0, 17, 0)] ?_ ?_ <;> decide +kernel

/-- `idle()`. -/
def idle : Func Θf Empty := { name := 11, sig := {}, schema := {}, body := .skip }

def idling (k : Nat) : Launch Θf Empty := { site := { fn := .code 11, site := 2 }, task := k }

/-- `bear(p)`: `*p = 7; end p; let k = launch idle(); join k`. -/
def bear : Func Θf Empty where
  name := 10
  sig := { params := [⟨.modify, leaf⟩] }
  schema := { params := [10] }
  body := series [once (.write (.var 10) (datum 7)), once (.release (.var 10)), (idling 12).plan idle.sig, once (.join (.var 12))]

/-- `y = 5; let k = launch bear(&mut y); let n = launch idle(); join n; if n < 3 { } else { y = 3 }; join k`. -/
def created : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0)]
  entry := series [once (.write (.var 1) (datum 5)), ({ site := { fn := .code 10, site := 1, args := [{ param := 0, opd := .var 1, held := 30, taken := 31 }] }, task := 22 } : Launch Θf Empty).plan bear.sig, (idling 24).plan idle.sig, once (.join (.var 24)), once (.pure (.below 3) [.var 24]) (some 26), .cond (.var 26) .skip (once (.write (.var 1) (datum 3))), once (.join (.var 22))]
  funs := [bear, idle]

/-- **The number of a created context tells as much** (B1.5; B7.26–29; S2 C4): the entry creates the context 3, so the task has created the context 2, after the end of its right; the two writes of `y` are in conflict, and nothing orders them. -/
theorem created_unordered (m : Mach) : Wandered (reference _) created m [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [5])), (0, .did (.derive 0 0 .observe)), (0, .did (.release 1)), (0, .did (.derive 0 0 .modify)), (0, .launch 1 [2] []), (1, .did (.write 3 1 [0])), (1, .did (.write 2 0 [7])), (1, .did (.release 2)), (1, .launch 2 [] []),
    (0, .launch 3 [] []), (3, .did (.write 5 3 [0])), (3, .finish), (0, .join 3), (0, .did (.write 0 0 [3])), (2, .did (.write 4 2 [0])), (2, .finish), (1, .join 2), (1, .finish), (0, .join 1), (0, .did .exit)] 27 64 true := by
  refine wandered_from (init_of rfl fun _ => rfl) [1, 2] [(0, 20, 0), (1, 19, 0), (0, 7, 0), (3, 8, 0), (0, 12, 0), (2, 8, 0), (1, 3, 0), (0, 2, 0)] ?_ ?_ <;> decide +kernel

/-! ## Outside of the fragment -/

/-- The creations that a text makes, but in its deferred actions. -/
def creations {Θ : Contracts} {X : Type} : Plan Θ X → List Call
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => creations p ++ creations q
  | .loop p | .block _ _ p | .scope _ p => creations p
  | .launch c _ => [c]
  | _ => []

theorem creations_within {Θ : Contracts} {X : Type} {R S : Rule Θ X} : ∀ {p : Plan Θ X}, p.Within R S → ∀ c ∈ creations p, R.launch c
  | .op _ _ _ _, h, c, hc => (List.mem_append.1 hc).elim (creations_within h.2.1 c) (creations_within h.2.2 c)
  | .seq _ _, h, c, hc | .cond _ _ _, h, c, hc | .edge _ _ _, h, c, hc => (List.mem_append.1 hc).elim (creations_within h.1 c) (creations_within h.2 c)
  | .loop p, h, c, hc | .block _ _ p, h, c, hc => creations_within (p := p) h c hc
  | .scope _ _, h, c, hc => creations_within h.2 c hc
  | .launch _ _, h, c, hc => by cases List.mem_singleton.1 hc; exact h
  | .skip, _, _, hc | .exit _ _, _, _, hc | .trap, _, _, hc | .intro _ _, _, _, hc | .register _ _, _, _, hc | .call _, _, _, hc => by cases hc

/-- **Each function that the entry launches is one of a created context**, in a program of the fragment. -/
theorem creations_settled {Θ : Contracts} {X : Type} {B : Bounds} {P : Program Θ X} : ∀ {p : Plan Θ X}, p.Settles B P → ∀ c ∈ creations p, (B.day P).launch c
  | .seq p q, h, c, hc => by
    rcases h with h | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact creations_within h c hc
    · exact (List.mem_append.1 hc).elim (fun hc => (creations_within h₁ c hc : False).elim) (creations_settled h₂ c)
    · exact (List.mem_append.1 hc).elim (creations_settled h₁ c) (creations_within h₂ c)
  | .cond _ p q, h, c, hc => by
    rcases h with h | ⟨h₁, h₂⟩
    · exact creations_within h c hc
    · exact (List.mem_append.1 hc).elim (creations_settled h₁ c) (creations_settled h₂ c)
  | .block _ _ p, h, c, hc => by
    rcases h with h | h
    · exact creations_within h c hc
    · exact creations_settled h c hc
  | .scope _ p, h, c, hc => by
    rcases h with h | h
    · exact creations_within h c hc
    · exact creations_settled h.2 c hc
  | .op _ _ _ _, h, c, hc | .loop _, h, c, hc | .edge _ _ _, h, c, hc | .launch _ _, h, c, hc => creations_within h c hc
  | .skip, _, _, hc | .exit _ _, _, _, hc | .trap, _, _, hc | .intro _ _, _, _, hc | .register _ _, _, _, hc | .call _, _, _, hc => by cases hc

/-- **The first program is outside of the fragment, whatever its parts**: its task pins. -/
theorem numbers_outside (B : Bounds) : ¬ program.Discreet B := fun h => by
  have hc : (telling.call tell.sig) ∈ creations program.entry := by decide +kernel
  have ht : 10 ∈ B.tasks := creations_settled h.entry _ hc tell (.head _) (by decide +kernel)
  have := h.tasks tell (.head _) ht
  simp [tell, series, Plan.Within, once, Bounds.task, Head.Pins] at this

/-- **The second one is too**: its task creates a context. -/
theorem created_outside (B : Bounds) : ¬ created.Discreet B := fun h => by
  have hc : (({ site := { fn := .code 10, site := 1, args := [{ param := 0, opd := .var 1, held := 30, taken := 31 }] }, task := 22 } : Launch Θf Empty).call bear.sig) ∈ creations created.entry := by decide +kernel
  have ht : 10 ∈ B.tasks := creations_settled h.entry _ hc bear (.head _) (by decide +kernel)
  have hc' : ((idling 12).call idle.sig) ∈ creations bear.body := by decide +kernel
  exact creations_within (h.tasks bear (.head _) ht) _ hc'

end Ern.Corpus.ControlFlow.Numbers
