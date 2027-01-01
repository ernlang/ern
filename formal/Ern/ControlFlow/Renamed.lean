import Ern.ControlFlow.Displacement

/-!
# Two configurations that differ by the numbers of their identities (B1.5; P26; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5 and P26. A bijection of the identities of two configurations is carried by each transition: the same transition is there in the second one, with the same observation, and what it creates corresponds.

* `Renamed`: the relation, for the bijection `φ` of the existing identities, that the next ones prolong; `Renamed.enabled`: a request is enabled in both, or waits in both;
* `Renamed.step`, `Renamed.stops`, `Renamed.run`: the transitions, the global stops and the executions.

Before the first creation of a context, the numbers are those of the operations of the only context, and nothing is renamed: the relation is that of the configurations where a second context has existed.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {φ : Relabel} {σ σ' τ : Config (Ctl Θ Empty)}

/-- **Two configurations of the program that a renaming relates** (B1.5; S1 §49).

* `like`: the places and their structure, the contents, the stored authorities, the controls, the frames, the entries of the locks (`Likeness`), on all the identities; what a leaf stores is compared in both directions where the program reads pointer fields;
* `counts`, `next`: there are as many identities in both, and `φ` sends each one that does not exist yet on itself: the next ones correspond;
* `base`, `locks`: the identities of the declarations, and the authorities that the registered locks protect, are their own images;
* `ended`, `grants`: the same contexts are over, and the same locks are at disposal. -/
structure Renamed (P : Program Θ Empty) (B : Bounds) (φ : Relabel) (σ σ' : Config (Ctl Θ Empty)) : Prop where
  like : Likeness φ (fun a => a < σ.st.S.A.length) (fun p => p < σ.st.S.P.length) (fun _ => True) (fun _ => True) (fun _ => B.reads = true) (fun _ => True) σ σ'
  counts : σ'.st.S.A.length = σ.st.S.A.length ∧ σ'.st.S.P.length = σ.st.S.P.length ∧ σ'.st.S.nF = σ.st.S.nF
  next : (∀ a, σ.st.S.A.length ≤ a → φ.auth a = a) ∧ (∀ p, σ.st.S.P.length ≤ p → φ.place p = p) ∧ ∀ f, σ.st.S.nF ≤ f → φ.frame f = f
  base : (∀ a, P.scope.auth a → φ.auth a = a) ∧ ∀ p, P.scope.place p → φ.place p = p
  locks : ∀ y ∈ σ.st.L.reg, φ.auth y.guarded = y.guarded
  ended : ∀ c, JoinEnabled σ.st.S c ↔ JoinEnabled σ'.st.S c
  grants : ∀ e : Nat, (∀ y : SyncEntry, σ.st.L.reg[e]? = some y → y.grant = none) ↔ ∀ y : SyncEntry, σ'.st.L.reg[e]? = some y → y.grant = none

namespace Renamed

theorem epilogue (hA : Accepted Γ P) (hB : Fragment B P) (h : Renamed P B φ σ σ') : (P.epilogue : Demand Θ).over φ = P.epilogue := by
  rcases epilogue_cases P with ⟨-, e⟩ | ⟨t, ht, e⟩ <;> rw [e]
  · rfl
  · obtain ⟨h₁, h₂⟩ := hB.status t ht
    obtain ⟨h₃, h₄⟩ := hA.status t ht
    show Demand.transfer _ _ _ _ = _
    rw [h.base.1 _ h₁, h.base.1 _ h₂, h.base.2 _ h₃, h.base.2 _ h₄]

/-- The request of a context is, renamed, the one that it has there (B1.1.7; B1.5). -/
theorem asks (hA : Accepted Γ P) (hB : Fragment B P) (h : Renamed P B φ σ σ') {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) : σ'.Q c = some (q.over φ) ∧ request P (q.over φ) = (request P q).map (Req.over φ) :=
  ⟨by rw [h.like.control c trivial, hq]; rfl, request_over (h.epilogue hA hB) q⟩

/-- The two requests designate the same lock (S2 C12). -/
theorem lock (hA : Accepted Γ P) (hB : Fragment B P) (h : Renamed P B φ σ σ') (hσ : Soundly Γ P B σ) (hσ' : Soundly Γ P B σ') {c : Nat} {q : Ctl Θ Empty} {op : MutexOp (Nat × Nat)} (hq : σ.Q c = some q) (hr : request P q = some (.core (.mutex op))) (hn : ∀ m, op ≠ .create m)
    (hR : op.value.2 < σ.st.S.P.length) : lockAt Θ.L σ'.st.S σ'.st.L.reg (φ.place op.value.2) = lockAt Θ.L σ.st.S σ.st.L.reg op.value.2 := by
  obtain ⟨hq', hr'⟩ := h.asks hA hB hq
  rw [hr] at hr'
  obtain ⟨e, u, y, h₁, h₂, h₃, h₄⟩ := lock_controlled hσ hq hr hn
  obtain ⟨e', u', y', h₁', h₂', h₃', h₄'⟩ := lock_controlled (op := op.map φ.desig) hσ' hq' hr' fun m e => by cases op <;> first | exact hn _ rfl | cases e
  have hv : (op.map φ.desig).value.2 = φ.place op.value.2 := by cases op <;> rfl
  rw [hv] at h₄'
  have hg := h.like.twin.guard hσ.content.stored hσ'.content.stored (descends_of hσ.kernel) hR (fun _ _ => trivial) h₄ h₄'
  exact lockAt_same h.like.guards (by rw [h₄', h₄, hg, h.locks y (List.mem_of_getElem? h₃)])

/-- **A request is enabled in both configurations, or waits in both** (B1.3; B7.14; S2 C8, C16). -/
theorem enabled (hA : Accepted Γ P) (hB : Fragment B P) (h : Renamed P B φ σ σ') (hσ : Soundly Γ P B σ) (hσ' : Soundly Γ P B σ') (hC : 2 ≤ σ.st.S.C.length) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) : Enabled d σ.st ↔ Enabled (d.over φ) σ'.st := by
  cases d with
  | join e => exact h.ended e
  | mutex op => cases op with
    | acquire m s =>
      have hl := h.lock hA hB hσ hσ' hq hr (fun _ => nofun) ((hσ.names hA hB hC hq hr) m (.head _)).2
      obtain ⟨e, u, y, h₁, -, h₃, -⟩ := lock_controlled hσ hq hr fun _ => nofun
      replace h₁ : lockAt Θ.L σ.st.S σ.st.L.reg m.2 = some e := h₁
      replace hl : lockAt Θ.L σ'.st.S σ'.st.L.reg (φ.place m.2) = lockAt Θ.L σ.st.S σ.st.L.reg m.2 := hl
      show OptP ((lockAt Θ.L σ.st.S σ.st.L.reg m.2).bind (σ.st.L.reg[·]?)) (fun e => e.grant = none) False ↔ OptP ((lockAt Θ.L σ'.st.S σ'.st.L.reg (φ.place m.2)).bind (σ'.st.L.reg[·]?)) (fun e => e.grant = none) False
      rw [hl, h₁, Option.bind_some, Option.bind_some, h₃]
      have hg := h.grants e
      rw [h₃] at hg
      cases hy' : σ'.st.L.reg[e]? with
      | none =>
        have := congrArg (·[e]?) h.like.guards
        simp only [List.getElem?_map, hy', h₃] at this; cases this
      | some y' =>
        rw [hy'] at hg
        exact ⟨fun h' => hg.1 (fun y₁ e => by cases e; exact h') y' rfl, fun h' => hg.2 (fun y₁ e => by cases e; exact h') y rfl⟩
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- The leaves of the classes `Atomic` and `Synchronized` are their own images. -/
theorem observed (hB : Fragment B P) (h : Renamed P B φ σ σ') (hs : P.scope.Le (idsOf σ.st.S)) : ∀ l, l < σ.st.S.P.length → (Ordinary Θ (φ.place l) ↔ Ordinary Θ l) ∧ (¬ Ordinary Θ l → φ.place l = l) := fun l hl => by
  have h₁ : ¬ Ordinary Θ l → φ.place l = l := fun ho => h.base.2 l (hB.observed l ho)
  refine ⟨⟨fun ho => Classical.byContradiction fun hn => hn (h₁ hn ▸ ho), fun ho => Classical.byContradiction fun hn => ?_⟩, h₁⟩
  have h₃ := h.like.twin.trees.inj _ _ (hs.place _ (hB.observed _ hn)) hl (h.base.2 _ (hB.observed _ hn))
  rw [h₃] at hn; exact hn ho

/-- What a request does of the disposal of the locks depends on the lock that it designates only (S2 C16–C18). -/
theorem disposal_alike {st s : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w s) (hcr : ∀ m, d ≠ .mutex (.create m)) (e : Nat) : (∀ y : SyncEntry, s.L.reg[e]? = some y → y.grant = none) ↔ match d.Records st with
    | some (some i, g) => if e = i then st.L.reg[e]? = none ∨ g = none else ∀ y : SyncEntry, st.L.reg[e]? = some y → y.grant = none
    | _ => ∀ y : SyncEntry, st.L.reg[e]? = some y → y.grant = none := by
  rw [succ_grants hs hcr e]
  rcases d.Records st with _ | ⟨_ | i, g⟩
  · exact Iff.rfl
  · exact Iff.rfl
  · dsimp only
    by_cases he : e = i
    · rw [ite_eq_left he, ite_eq_left he]
      cases hy : st.L.reg[e]? with
      | none => exact ⟨fun _ => .inl rfl, fun _ y h => by cases h⟩
      | some y => exact ⟨fun h => .inr (h _ rfl), fun h y' e => by cases e; exact h.resolve_left nofun⟩
    · rw [ite_eq_right he, ite_eq_right he]

/-- **Each transition is there in the other configuration** (B1.5; P26; S1 §49; S2 C4): the same local step, or the same request, renamed, with the same observation and the same new context; and the configurations that they reach correspond by the same renaming, on the identities that it has created too. -/
theorem step (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (h : Renamed P B φ σ σ') (hσ : Arrives P σ) (hσ' : Arrives P σ') (hC : 2 ≤ σ.st.S.C.length) {a : Act Θ Empty} (hs : Step P (Ext.empty Θ) .typed σ a (.running τ)) :
    ∃ a' τ', Step P (Ext.empty Θ) .typed σ' a' (.running τ') ∧ a.Image φ a' ∧ Renamed P B φ τ τ' := by
  have hso := hσ.soundly hA hB
  have hso' := hσ'.soundly hA hB
  rcases step_shapes hs with ⟨c, q, q', hq, hc, rfl⟩ | ⟨c, q, d, o, w, rfl, hq, hr, hadm, hsu, hτ⟩
  · have hq' := (h.asks hA hB hq).1
    refine ⟨a, σ'.next c ⟨some (q'.over φ), none⟩ σ'.st, ?_, ?_, ⟨h.like.local_again q', h.counts, h.next, h.base, h.locks, h.ended, h.grants⟩⟩
    · rcases hc with ⟨rfl, ht⟩ | ⟨rfl, rfl, hp, rfl⟩
      · exact .tau hq' (by rw [tauStep_over, ht]; rfl)
      · exact .complete hq' hp
    · rcases hc with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> first | rfl | trivial
  · obtain ⟨hq', hr'⟩ := h.asks hA hB hq
    rw [hr] at hr'
    replace hr' : request P (q.over φ) = some (.core (d.over φ)) := hr'
    have hph := hso.begun (by omega) hq
    have hsc := hso.scope fun q hq => hso.begun (by omega) hq
    have hin := hso.names hA hB hC hq hr
    obtain ⟨hasks, hub, hns, hcr, h0, hum⟩ := hso.plain hB hC hq hr
    obtain ⟨g₁, g₂, g₃, -⟩ := succ_grows hsu hub
    obtain ⟨hl', hf'⟩ := hso'.legal c _ _ hq' hr'
    obtain ⟨n₁, n₂, n₃⟩ := h.counts
    have hb : φ.Blocks σ.st σ'.st d := ⟨fun j _ => by rw [n₁]; exact h.next.1 _ (Nat.le_add_right _ _), fun j _ => by rw [n₂]; exact h.next.2.1 _ (Nat.le_add_right _ _), fun _ => by rw [n₃]; exact h.next.2.2 _ (Nat.le_refl _)⟩
    have he' := (h.enabled hA hB hso hso' hC hq hr).1 (kout_ok hsu.1 hsu.2.2.1).2.1
    obtain ⟨τ', hstep, hsu', hlike⟩ := h.like.again hbl hA.grounded.funs hA.contract.disjoint (h.epilogue hA hB) hso.content hso'.content trivial hq hr hph hsu hadm hl' hf' he' hin (fun A p u hc hu y hy => by
        obtain ⟨M, K', -, -, -, -, hci, -⟩ := (hso.seated c q hq).inside
        rw [hc] at hci; exact hci.1.decl.parts u hu y hy) hub hns hcr hb (h.observed hB hsc) (fun _ _ _ _ _ => trivial) (fun _ => trivial) (fun a p u e _ _ => by subst e; exact hasks.2) (fun _ _ _ _ => trivial)
      (C' := fun _ => True) (H' := fun _ => True) (U' := fun _ => B.reads = true) (fun _ _ => trivial) (fun _ _ => trivial) fun _ hl => ⟨hl, hum hl⟩
    rw [← hτ] at hlike
    obtain ⟨g₁', g₂', g₃', -⟩ := succ_grows hsu' ((Demand.unbooted_over φ).2 hub)
    rw [Demand.mints_over] at g₁'
    rw [Demand.laid_over] at g₂'
    rw [Demand.frames_over] at g₃'
    have hcr' : ∀ m, d.over φ ≠ .mutex (.create m) := fun m e => by
      cases d with
      | mutex op => cases op with
        | create m' => exact hcr m' rfl
        | _ => cases e
      | _ => cases e
    have eA : (fun a => a < σ.st.S.A.length ∨ σ.st.S.A.length ≤ a ∧ a < τ.st.S.A.length) = fun a => a < τ.st.S.A.length := funext fun a => propext (by omega)
    have eP : (fun a => a < σ.st.S.P.length ∨ σ.st.S.P.length ≤ a ∧ a < τ.st.S.P.length) = fun a => a < τ.st.S.P.length := funext fun a => propext (by omega)
    rw [eA, eP] at hlike
    refine ⟨_, τ', hstep, ⟨rfl, rfl, rfl, rfl⟩, hlike.fewer (fun _ => id) (fun _ => id) (fun _ => id) (fun _ _ => .inl trivial), ⟨by omega, by omega, by omega⟩, ⟨fun a ha => h.next.1 a (by omega), fun p hp => h.next.2.1 p (by omega), fun f hf => h.next.2.2 f (by omega)⟩, h.base, fun y hy => ?_, fun e => ?_, fun e => ?_⟩
    · rcases entry_before hsu hy with ⟨y', hy', e⟩ | ⟨m, _, e, -⟩
      · rw [e]; exact h.locks y' hy'
      · exact absurd e (hcr m)
    · -- the ends
      have h₁ := ended_step hso.kernel hsu e
      have h₂ := ended_step hso'.kernel hsu' e
      constructor
      · intro hj
        rcases h₁.2 hj with hj | ⟨rfl, rfl⟩
        · exact h₂.1 ((h.ended e).1 hj)
        · exact joinEnabled_iff.2 (finish_effect hso'.kernel hsu').2.2.1
      · intro hj
        rcases h₂.2 hj with hj | ⟨hd, rfl⟩
        · exact h₁.1 ((h.ended e).2 hj)
        · obtain rfl : d = .finish := by cases d <;> first | rfl | cases hd
          exact joinEnabled_iff.2 (finish_effect hso.kernel hsu).2.2.1
    · -- the locks at disposal
      rw [disposal_alike hsu hcr e, disposal_alike hsu' hcr' e]
      cases d with
      | mutex op =>
        have hl := h.lock hA hB hso hso' hq hr (fun m e => hcr m (by rw [e])) (hin op.value (by cases op <;> exact .head _)).2
        obtain ⟨e₀, _, y, h₁, -, h₃, -⟩ := lock_controlled hso hq hr fun m e => hcr m (by rw [e])
        rw [h₁] at hl
        have hsome : σ.st.L.reg[e]? = none ↔ σ'.st.L.reg[e]? = none := by
          have := congrArg (·[e]?) h.like.guards
          simp only [List.getElem?_map] at this
          cases h₄ : σ.st.L.reg[e]? <;> cases h₅ : σ'.st.L.reg[e]? <;> rw [h₄, h₅] at this <;> first | exact ⟨fun _ => rfl, fun _ => rfl⟩ | cases this | exact ⟨nofun, nofun⟩
        have rec₁ : ∃ g g' : Option Nat, (Demand.mutex op : Demand Θ).Records σ.st = some (some e₀, g) ∧ ((Demand.mutex op : Demand Θ).over φ).Records σ'.st = some (some e₀, g') ∧ (g = none ↔ g' = none) := by
          cases op with
          | create m => exact absurd rfl (hcr m)
          | acquire m s => exact ⟨_, _, congrArg (fun z => some (z, _)) h₁, congrArg (fun z => some (z, _)) hl, ⟨nofun, nofun⟩⟩
          | unlock m g => exact ⟨_, _, congrArg (fun z => some (z, _)) h₁, congrArg (fun z => some (z, _)) hl, Iff.rfl⟩
          | recover m => exact ⟨_, _, congrArg (fun z => some (z, _)) h₁, congrArg (fun z => some (z, _)) hl, Iff.rfl⟩
        obtain ⟨g, g', r₁, r₂, r₃⟩ := rec₁
        rw [r₁, r₂]
        dsimp only
        split
        · rw [hsome, r₃]
        · exact h.grants e
      | _ => exact h.grants e

/-- **A global stop of the one is a global stop of the other** (B1-D01; B5.7.1): the `trap` of the text, or the exhaustion of the stack at the same call. -/
theorem stops (hA : Accepted Γ P) (hB : Fragment B P) (h : Renamed P B φ σ σ') (hσ' : Arrives P σ') {a : Act Θ Empty} {τ : Config (Ctl Θ Empty)} (hs : Step P (Ext.empty Θ) .typed σ a (.stopped τ)) : τ = σ ∧ Step P (Ext.empty Θ) .typed σ' a (.stopped σ') := by
  cases hs with
  | trap hq hu hc => exact ⟨rfl, .trap (h.asks hA hB hq).1 hu (by show Cur.over φ _ = _; rw [hc]; rfl)⟩
  | exhausted hq hr hl =>
    obtain ⟨hq', hr'⟩ := h.asks hA hB hq
    rw [hr] at hr'
    exact ⟨rfl, .exhausted hq' hr' ((hσ'.soundly hA hB).legal _ _ _ hq' hr').1⟩

/-- **Each execution from the one has its image from the other** (B1.5; B1.8; P26), step by step, for the same renaming. -/
theorem run (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) {h : Trail Θ} {s s' : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) .typed) s h s') : ∀ {σ σ' τ : Config (Ctl Θ Empty)}, s = .running σ → s' = .running τ → Renamed P B φ σ σ' → Arrives P σ → Arrives P σ' → 2 ≤ σ.st.S.C.length →
    ∃ (h' : Trail Θ) (τ' : Config (Ctl Θ Empty)), Run (Step P (Ext.empty Θ) .typed) (.running σ') h' (.running τ') ∧ (h'.length = h.length ∧ ∀ (i : Nat) (x y : Config (Ctl Θ Empty) × Act Θ Empty), h[i]? = some x → h'[i]? = some y → x.2.Image φ y.2 ∧ Renamed P B φ x.1 y.1) ∧ Renamed P B φ τ τ' := by
  induction hr with
  | nil s => rintro σ σ' τ rfl e h _ _ _; cases e; exact ⟨[], σ', .nil _, ⟨rfl, fun _ _ _ h => by cases h⟩, h⟩
  | @cons σ₁ a s₁ s₂ h hs hr ih =>
    rintro σ σ' τ e rfl hrel hσ hσ' hC
    cases e
    cases s₁ with
    | stopped ρ => obtain ⟨-, e⟩ := hr.stopped; cases e
    | running ρ =>
      obtain ⟨a', ρ', hs', him, hrel'⟩ := hrel.step hA hB hbl hσ hσ' hC hs
      have hC' : 2 ≤ ρ.st.S.C.length := by
        rcases step_shapes hs with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, _, _, _, _, hsu, _⟩
        · rw [e]; exact hC
        · have := succ_created hsu; omega
      obtain ⟨h', τ', hr', hf, hrel''⟩ := ih rfl rfl hrel' (hσ.next hs) (hσ'.next hs') hC'
      refine ⟨(σ', a') :: h', τ', .cons hs' hr', ⟨by simp [hf.1], fun i x y hx hy => ?_⟩, hrel''⟩
      cases i with
      | zero => cases hx; cases hy; exact ⟨him, hrel⟩
      | succ i => exact hf.2 i x y hx hy

end Renamed

end Ern.ControlFlow
