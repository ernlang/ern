import Ern.ControlFlow.Closed
import Ern.Corpus.ControlFlowDefer

/-!
# Control flow corpus: the state of a closed scope (test module)

Witnesses of B2.8.3 and B2.9.1 (`specs/ERN_Control_Flow_Specification_v0.1.md`):

* a complete closing with a unit, a selected action, an unselected one and a payload, whose six components
  hold on the landing state (`sealed_closed`), and the state just before its landing, where the
  removals are done and the continuation is not ready (`sealed_before`);
* a closing whose O13 is illegal: it stays in the execution domains and lands in no continuation
  (`never_lands`);
* the stability of a live unit and of its owner on a prefix that spares them (`unit_kept`), and the contrast of the
  O12 on this owner, where the control is coherent and still holds the due unit, whose storage is dead
  (`owner_ended`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## A complete closing (B2.8.3, B8.1) -/

/-- A scope with a unit, an action, an `errdefer`, and an ordinary exit with the payload 5. -/
def sealed : Plan Θ₂ WX :=
  .block 9 (some 30) <| .scope (cell 0 1 10) <| .seq (later 0 (put 10 6)) <| .seq (later 1 (put 10 8) true) <|
    .seq (put 10 7) (.exit 9 (some (.lit (.data [5]))))

/-- The schedules of its first transitions. The transfer departs after 13 of them, and lands after 24. -/
def sealedTo (n : Nat) : List (Nat × Obs) := path 2 sealed n (quiet 9)

/-- The transitions from the departure to the landing. -/
def sealedOn : List (Nat × Obs) := solo (frame 2 sealed) 0 11 (reached 2 sealed (sealedTo 13)) (quiet 5)

/-- The control has not resumed at a target of depth 0. -/
def Aloof (σ : Config (Ctl Θ₂ WX)) : Bool := match σ.Q 0 with
  | some ⟨_, _, _, .run .skip, k, _⟩ => decide (k ≠ [])
  | _ => true

/-- The landing of `sealed`. -/
theorem sealed_landing (m : Mach) : ∃ q₁, Landing (frame 2 sealed) wExt m 0 (reached 2 sealed (sealedTo 13))
    (some 9) [.block 9 (some 30)] (trace (frame 2 sealed) (reached 2 sealed (sealedTo 13)) sealedOn)
    (reached 2 sealed (sealedTo 24)) q₁ := by
  have hs : Runs (frame 2 sealed) m (reached 2 sealed (sealedTo 13)) sealedOn := by cases m <;> decide
  have ha : ∀ p ∈ trace (frame 2 sealed) (reached 2 sealed (sealedTo 13)) sealedOn, Aloof p.1 = true := by decide
  refine ⟨_, runs_run hs, rfl, ⟨rfl, _, rfl⟩, fun p hp q' hq' ⟨hc, x, hk⟩ => ?_⟩
  have := ha p hp
  obtain ⟨ph, env, pay, cur, k, n⟩ := q'
  simp only at hc hk; subst hc
  cases hk
  simp [Aloof, hq'] at this

/-- The premises of the general theorem hold, and it gives the six components on the landing state. On this
state, read directly: the unit 2 has been created, then freed by its own O13 after the selected action, and is
dead; the `errdefer` has not run; the names of the scope are unbound; the target has the payload 5. -/
theorem sealed_closed (m : Mach) :
    sealed.Formed [] false ∧
    (∃ q q₁, (reached 2 sealed (sealedTo 13)).Q 0 = some q ∧ (reached 2 sealed (sealedTo 24)).Q 0 = some q₁ ∧
      ClosedAt (frame 2 sealed) wExt m 0 q q₁ (some 9) [0] [.block 9 (some 30)] (hist 2 sealed (sealedTo 13))
        (trace (frame 2 sealed) (reached 2 sealed (sealedTo 13)) sealedOn) (reached 2 sealed (sealedTo 24))) ∧
    events (hist 2 sealed (sealedTo 24)) = [.enter 0 0, .create 0 2, .enroll 0 0, .enroll 0 1, .close 0,
      .start 0 0, .enter 1 100, .close 1, .retire 1, .finish 0 0, .free 0 2, .retire 0] ∧
    tags (hist 2 sealed (sealedTo 24)) = [.alloc 2, .write 2 [7], .write 2 [6], .free 2] ∧
    (reached 2 sealed (sealedTo 24)).st.S.dead 2 = true ∧
    valueOf (reached 2 sealed (sealedTo 24)) 10 = none ∧
    valueOf (reached 2 sealed (sealedTo 24)) 30 = some (.data [5]) := by
  refine ⟨by decide, ?_, by decide, by decide, by decide, rfl, rfl⟩
  obtain ⟨hl, hk⟩ := start_inv 2 (by decide) sealed m
  obtain ⟨q₁, hland⟩ := sealed_landing m
  have hs : Runs (frame 2 sealed) m (start 2 sealed) (sealedTo 13) := by cases m <;> decide
  obtain ⟨q, hq, hc, A, hA, hid⟩ : ∃ q, (reached 2 sealed (sealedTo 13)).Q 0 = some q ∧ q.cur = .leave 9 ∧
      ∃ A, q.kont = [.scope A, .block 9 (some 30)] ∧ A.id = 0 := ⟨_, rfl, rfl, _, rfl, rfl⟩
  have hd : Leaving q (some 9) [0] [.block 9 (some 30)] := by
    rw [← hid]
    exact .way (J := [.scope A]) hc hA ⟨fun κ hκ => by rw [List.mem_singleton.1 hκ]; trivial, _, _, rfl⟩
  exact ⟨q, q₁, hq, hland.control, closed_at_landing (wExt_lawful m) (wΘ_dd _) (runs_run hs) hl hk
    (frame_start sealed m 2 (by decide)).2 (starts trivial rfl rfl (by decide)) hq hd hland⟩

/-- One transition before the landing, the unit is dead and every activation is removed: the components on the
storage and on the events hold, and the continuation is not ready. `ClosedAt` is false on this state, whatever
the control that one reads there (B2.8.1, step 5; B5.6.3). -/
theorem sealed_before :
    events (hist 2 sealed (sealedTo 23)) = events (hist 2 sealed (sealedTo 24)) ∧
    (reached 2 sealed (sealedTo 23)).st.S.dead 2 = true ∧
    valueOf (reached 2 sealed (sealedTo 23)) 30 = none ∧
    ∀ q₁, (reached 2 sealed (sealedTo 23)).Q 0 = some q₁ → ∀ m q D h₀ h,
      ¬ ClosedAt (frame 2 sealed) wExt m 0 q q₁ (some 9) D [.block 9 (some 30)] h₀ h
        (reached 2 sealed (sealedTo 23)) := by
  refine ⟨by decide, by decide, rfl, ?_⟩
  rintro q₁ ⟨⟩ m q D h₀ h hcl
  cases hcl.continuation.1.1

/-! ## A closing that never lands (B1.8, B2.8.3) -/

/-- The pre-execution from the initial configuration up to the illegal O13 of `observed []`. -/
def refused : Trace Θ₂ WX :=
  .fin (trace (frame 2 (observed [])) (frame 2 (observed [])).init opening ++
    hist 2 (observed []) (whole 2 (observed []) 3)) (.running (stuck 2 (observed []) 3))

/-- The normal end of a scope whose O13 is illegal (`derived_blocks_free`): the closing is under way, and no
continuation of the execution lands, since it has no transition at all. Its prefix is a pre-execution of both
machines, which exposes the pending rejection: nothing removes it from the domains (B1.8; B2.8.3). -/
theorem never_lands :
    let P := frame 2 (observed [])
    let σ := stuck 2 (observed []) 3
    (∃ q K, σ.Q 0 = some q ∧ Leaving q none [0] K ∧ ¬ Resumed none K q ∧
      ∀ m h σ₁ q₁, ¬ Landing P wExt m 0 σ none K h σ₁ q₁) ∧
    (∀ m h s, Run (Step P wExt m) (.running σ) h s → h = [] ∧ s = .running σ) ∧
    PreExec₀ P wExt refused ∧ TypedPre P wExt refused ∧ refused.Demand P wExt 0 .reject := by
  intro P σ
  have hrej : Pending P wExt σ 0 .reject := derived_blocks_free.2.2.2.2.1
  have hend : ∀ m h s, Run (Step P wExt m) (.running σ) h s → h = [] ∧ s = .running σ := by
    intro m h s hr
    cases hr with
    | nil => exact ⟨rfl, rfl⟩
    | @cons _ a s₁ _ _ hs _ =>
      exfalso
      have hc := pending_no_step (wExt_lawful m) (.inl hrej) hs
      have hl : ControlLive σ := controlLive_run (wExt_lawful m)
        (start_inv 2 (by decide) (observed []) m).1 (runs_run (derived_blocks_free.1 m))
      have hq : σ.Q a.ctx ≠ none := by cases hs <;> simp_all [Act.ctx]
      have hlt : ¬ σ.st.S.C.length ≤ a.ctx := fun h => not_live_of_ge h ((hl _).1 hq)
      have : σ.st.S.C.length = 1 := by decide
      omega
  have pre : ∀ m, Progress P wExt m P.init refused := fun m =>
    (runs_run (frame_start (observed []) m 2 (by decide)).1).append (runs_run (derived_blocks_free.1 m))
  have hq : ∃ q A, σ.Q 0 = some q ∧ q.cur = .close none A [] ∧ A.id = 0 := ⟨_, _, rfl, rfl, rfl⟩
  obtain ⟨q, A, hq, hc, hid⟩ := hq
  have hn : ¬ Resumed none q.kont q := fun h => by have := h.1; rw [hc] at this; cases this
  refine ⟨⟨q, q.kont, hq, hid ▸ .fin hc, hn, fun m h σ₁ q₁ hl => ?_⟩, hend, ?_, ?_, ?_⟩
  · obtain ⟨-, he⟩ := hend m h _ hl.run
    cases he
    have := hl.control
    rw [hq] at this; cases this
    exact hn hl.resumed
  · exact pre .raw
  · exact ⟨frame_init _ _, pre .typed⟩
  · exact ⟨_, _, .inl ⟨rfl, rfl⟩, hrej⟩

/-! ## The frame of a control and its units (B2.9.1) -/

/-- The two forms of the adapter keep the stacks: the creation C4 changes that of no registered context, and the
termination C7 only that of the context that ends. -/
theorem wExt_keepsFrames : (wExt (at4 := [])).KeepsFrames where
  stack c x args st _ _ h d hreg hd := by
    obtain ⟨⟨-, -, -, h⟩, -, rfl⟩ := h
    cases x with
    | spawn =>
      show (spawnEff st.S c [] [(none, 0)]).stk d = st.S.stk d
      have h' : (spawnEff st.S c [] [(none, 0)]).C[d]? = st.S.C[d]? :=
        List.getElem?_append_left (lifeOf_ne_none.1 hreg)
      unfold SC.stk
      rw [h']
    | term =>
      show (termEffC st.S c).stk d = st.S.stk d
      have hdc : c ≠ d := fun h => by cases hd h.symm
      unfold SC.stk
      rw [termEffC_C_get]
      cases st.S.C[d]? with
      | none => rfl
      | some x =>
        simp only [Option.map_some, hdc, ite_false]
        split <;> rfl
  failStack _ _ _ _ _ _ h := h.elim

/-- A decidable reading of `Spares`, false on the transitions that move storage. -/
def sparesB (P : List Place) (q : Nat) : Label → Bool
  | .kernel _ (.endUse r) => decide (¬ OwnedIn P r q)
  | .kernel _ (.free r _) => decide (¬ FreedPlace P r q)
  | .kernel _ (.transfer _ _) | .spawnVal _ _ _ _ => false
  | _ => true

theorem isolated_of {q : Nat} {h : List (Config (Ctl Θ₂ WX) × Act Θ₂ WX)}
    (hs : ∀ p ∈ h, p.2.labels.length ≤ 1 ∧ p.2.labels.all (sparesB p.1.st.S.P q) = true) :
    Isolated Θ₂ q h := by
  intro p hp
  refine sparesRun_short (hs p hp).1 fun lbl hl => ?_
  have := List.all_eq_true.1 (hs p hp).2 lbl hl
  cases lbl with
  | kernel c op => cases op <;> first | trivial | (simp only [sparesB, decide_eq_true_eq] at this; exact this) |
      cases this
  | spawnVal => cases this
  | _ => trivial

/-- The schedules of the first transitions of `partly false`. The transition 3 creates the unit 4 of the outer
scope, owned by the place 1; the units 5 and 6 of the two inner ones are then created and freed; the
closing of the outer scope begins with the transition 16. -/
def partlyTo (n : Nat) : List (Nat × Obs) := path 4 (partly false) n (quiet 9)

/-- The transitions from the O14 of the unit 4 to the beginning of its closing. -/
def partlyOn : List (Nat × Obs) :=
  solo (frame 4 (partly false)) 0 14 (reached 4 (partly false) (partlyTo 2)) (quiet 9)

/-- The general theorem applies to the unit 4, with its premises proved: it stays alive with its owner through
the O13 of the two other units, until its own closing. The control is coherent at that point: it holds one live
activation, whose due unit is this one. -/
theorem unit_kept (m : Mach) :
    let σ := reached 4 (partly false) (partlyTo 16)
    tags (hist 4 (partly false) (partlyTo 16)) = [.alloc 4, .alloc 5, .free 5, .alloc 6, .free 6] ∧
    σ.st.S.flat.Usable 4 ∧ σ.st.S.flat.Usable 1 ∧
    ∃ q', σ.Q 0 = some q' ∧ q'.live.map (fun p => (p.1.id, p.1.unit.map (·.root))) = [(0, some 4)] ∧
      FrameCoherent 0 0 ((start 4 (partly false)).st.S.stk 0) (hist 4 (partly false) (partlyTo 16)) σ q' := by
  intro σ
  obtain ⟨hl, hk⟩ := start_inv 4 (by decide) (partly false) m
  have hs₀ : Runs (frame 4 (partly false)) m (start 4 (partly false)) (partlyTo 2) := by cases m <;> decide
  have hs : Runs (frame 4 (partly false)) m (reached 4 (partly false) (partlyTo 2)) partlyOn := by
    cases m <;> decide
  have hs' : Runs (frame 4 (partly false)) m (start 4 (partly false)) (partlyTo 16) := by cases m <;> decide
  obtain ⟨s₁, -, hstep, hr⟩ := Run.at (ha := []) (σ := reached 4 (partly false) (partlyTo 2)) (runs_run hs)
  have h := unit_stable (f := 1) (u := ⟨4, 4, 1⟩) (i := 0) (pl := ⟨none, .frame 1, 0⟩) (wExt_lawful m) (wΘ_dd _)
    wExt_keepsFrames hstep hr (controlLive_run (wExt_lawful m) hl (runs_run hs₀))
    (run_kInvCA (wExt_lawful m) (wΘ_dd _) (runs_run hs₀) hk) rfl (fun n h => by cases h) rfl rfl rfl
    (base := [1, 0]) (by decide) (.inl (by decide)) (isolated_of (by decide)) (isolated_of (by decide)) rfl trivial
  exact ⟨by decide, h.2.2.2 4 ⟨by decide, .inl rfl⟩, h.2.2.1, _, rfl, rfl,
    frame_coherent (wExt_lawful m) (wΘ_dd _) wExt_keepsFrames (runs_run hs') hl hk
      (frame_start (partly false) m 4 (by decide)).2 (starts trivial rfl rfl (by decide)) rfl rfl⟩

/-- The contrast (`owner_end_blocks_free`): after the O12 on the place that owns the unit, the control is as
coherent as before, and still holds the due unit; the storage of the unit is dead. The reference of the control
is not the life of the storage. The premise of the stability that fails is the isolation of the root: this O12
does not spare it, although it spares the owner itself (S1 §69). -/
theorem owner_ended (m : Mach) :
    let σ := stuck 2 (ownerEnd true) 2
    (∃ q', σ.Q 0 = some q' ∧ q'.live.map (fun p => (p.1.id, p.1.unit.map (·.root))) = [(0, some 2)] ∧
      FrameCoherent 0 0 ((start 2 (ownerEnd true)).st.S.stk 0) (hist 2 (ownerEnd true) (whole 2 (ownerEnd true) 2)) σ q') ∧
    σ.st.S.dead 2 = true ∧ ¬ σ.st.S.flat.Usable 2 ∧ σ.st.S.flat.Usable 1 ∧
    ¬ Spares σ.st.S.P 2 (.kernel 0 (.endUse 1)) ∧ Spares σ.st.S.P 1 (.kernel 0 (.endUse 1)) := by
  obtain ⟨hl, hk⟩ := start_inv 2 (by decide) (ownerEnd true) m
  refine ⟨⟨_, rfl, rfl, frame_coherent (wExt_lawful m) (wΘ_dd _) wExt_keepsFrames
    (runs_run (owner_end_blocks_free.1 m)) hl hk (frame_start (ownerEnd true) m 2 (by decide)).2
    (starts trivial rfl rfl (by decide)) rfl rfl⟩, by decide, by decide, by decide, ?_, ?_⟩
  · unfold Spares; decide
  · unfold Spares; decide

end Ern.Corpus.ControlFlow
