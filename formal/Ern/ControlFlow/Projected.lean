import Ern.ControlFlow.Assured

/-!
# The projection to one event for each public step (B8.3; B8.4, point 4; S2 C26–C28, C36–C39, C44–C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.3 and B8.4, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C51. The inherited `SafeConcurrentTrace` has one event for each public step. Its conditions follow from those of the producing history, on the complete graph.

* `step_access`: an access that the classification gives to a public step is one of its request, with the mode that it uses;
* `Enacted.loss_edge`: the first loss that a pair asks for has its event before the later one;
* `Laid`: the places of the start keep their parts; `Single` then gives one unit at most to each region;
* `projects`: **`Aim.Projects`**, where the steps have one representative.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-- **The mode of an access of the classification is the one that the request uses** (S2 C36, C39, C42, C45, C48): the ordinary read of an `Atomic` leaf uses `Modify`. -/
theorem mode_used {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {R : CtlOrders} {lbl : Label} {acc : List LeafAccess} {y : LeafAccess} (hs : Succ c d st o w st') (hl : lbl ∈ labels st c d o) (hc : classify Θ.ks Θ.L R st.kern lbl = some acc) (hy : y ∈ acc) (hmv : ¬ d.Moves) :
    (UsesModify Θ.ks st.kern lbl y ↔ d.exerts Θ y.leaf = .modify) ∧ (¬ UsesModify Θ.ks st.kern lbl y → y.mode = .observe) := by
  have ho := (label_ensured hs hl).1
  have plain : ∀ {m : Mode}, y.mode = .observe → (¬ ∃ c a ls, lbl = .kernel c (.read a ls)) → m = .observe → d.exerts Θ y.leaf = m → (UsesModify Θ.ks st.kern lbl y ↔ d.exerts Θ y.leaf = .modify) ∧ (¬ UsesModify Θ.ks st.kern lbl y → y.mode = .observe) := fun h₁ h₂ h₃ h₄ =>
    ⟨⟨fun h => h.elim (fun h => by rw [h₁] at h; cases h) fun h => absurd h.2.1 h₂, fun h => by rw [h₄, h₃] at h; cases h⟩, fun _ => h₁⟩
  have ctl : ∀ {i : Nat} {k : Events.Kind} {o : MemOrder}, acc = ctlAccess Θ.L st.kern i k o → y.mode = .observe := fun e => by obtain ⟨_, _, _, h⟩ := mem_ctlAccess (e ▸ hy); exact h
  cases d with
  | readV a p | follow a p x =>
    cases List.mem_singleton.1 hl; cases hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
    refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun _ => rfl⟩
    · rcases h with h | ⟨h, -⟩
      · cases h
      · exact ite_eq_left h
    · refine .inr ⟨Classical.byContradiction fun hn => ?_, ⟨_, _, _, rfl⟩, ho⟩
      replace h : (if AtomicLeaf Θ.ks l then Mode.modify else Mode.observe) = .modify := h
      rw [ite_eq_right hn] at h; cases h
  | write a p vs =>
    cases List.mem_singleton.1 hl; cases hc
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
    exact ⟨⟨fun _ => rfl, fun _ => .inl rfl⟩, fun h => absurd (.inl rfl) h⟩
  | store a p ord vs => cases List.mem_singleton.1 hl; cases hc; exact plain (mem_sharedWrites hy).2 (fun ⟨_, _, _, h⟩ => by cases h) rfl rfl
  | rmw a p ord f args =>
    cases o with
    | val v => cases List.mem_singleton.1 hl; cases hc; exact plain (mem_sharedWrites hy).2 (fun ⟨_, _, _, h⟩ => by cases h) rfl rfl
    | _ => cases hl
  | observe a p ord =>
    cases o with
    | val v => obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; cases hc; cases List.mem_singleton.1 hy; exact plain rfl (fun ⟨_, _, _, h⟩ => by cases h) rfl rfl
    | _ => cases hl
  | cas a p sc fl q e n =>
    cases o with
    | cas v b => obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; cases b <;> cases hc <;> cases List.mem_singleton.1 hy <;> exact plain rfl (fun ⟨_, _, _, h⟩ => by cases h) rfl rfl
    | _ => cases hl
  | mutex op =>
    cases op with
    | create m =>
      obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; cases hc
      obtain ⟨l, -, rfl⟩ := List.mem_map.1 hy
      exact ⟨⟨fun _ => rfl, fun _ => .inl rfl⟩, fun h => absurd (.inl rfl) h⟩
    | acquire | unlock | recover => obtain ⟨x, -, rfl⟩ := List.mem_map.1 hl; cases hc; exact plain (ctl rfl) (fun ⟨_, _, _, h⟩ => by cases h) rfl rfl
  | transfer | install | launch => exact absurd trivial hmv
  | value | pure => cases hl
  | _ => cases List.mem_singleton.1 hl; cases hc; cases hy

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {N : Nat}

/-- **An access of the classification is one of the request of the step** (S2 C36–C39, C42, C45, C48): with its kind, whether it is atomic, and the mode that the step uses there. -/
theorem step_access (h : Unfolding H s) (hat : ∀ i x, H i = some x → ∀ op, x.source.2.1 = .mutex op → ∀ u, controllerAt Θ.L (s i).S op.value.2 = some u → AtomicLeaf Θ.ks u) {k : Nat} {y : LeafAccess} (hy : StepAccess Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) k y) :
    ∃ hk : k < (publics H N).length, ∃ i c d o w, (publics H N)[k].1 = i ∧ H i = some (.done c d o (s i) (s (i + 1))) ∧ Succ c d (s i) o w (s (i + 1)) ∧ ctxAt ((publics H N).map (·.2)) k = c ∧
      d.Touches (s i) y.leaf ∧ (y.kind.Writes → d.Writes (s i) y.leaf) ∧ (y.order.isSome = true ↔ d.Shares Θ y.leaf) ∧ usedMode Θ.ks (publicState H s N) ((publics H N).map (·.2)) k y = d.exerts Θ y.leaf ∧ ¬ d.Moves ∧
      ∃ m ∈ (ρ.beat c (s i) (s (i + 1)) d o).all, m.leaf = some y.leaf ∧ m.class? = some (y.kind, y.order) := by
  obtain ⟨hk, acc, hc, hacc⟩ := hy
  have hk' : k < (publics H N).length := by simpa using hk
  obtain ⟨c, d, o, w, -, hx, hs, hl⟩ := publics_at h hk'
  obtain ⟨hlab, hreq, -⟩ := public_label hl
  rw [publicState_at hk', List.getElem_map] at hc
  generalize hi : (publics H N)[k].1 = i at hx hs hl hc hlab
  generalize hlb : (publics H N)[k].2 = lbl at hl hc hlab hreq
  have hmv : ¬ d.Moves := fun hmv => by
    cases d with
    | transfer | install => cases List.mem_singleton.1 hl; cases hc; cases hacc
    | launch ps sh vs =>
      have := List.mem_singleton.1 hl; subst this
      cases hb : boards (s i).S vs <;> rw [hb] at hc <;> cases hc <;> cases hacc
    | _ => exact hmv
  rcases classed (ρ := ρ) hs hmv with ⟨h₀, -⟩ | ⟨lbl', acc', h₁, h₂, -, h₃⟩
  · rw [h₀] at hl; cases hl
  rw [h₁] at hl; cases List.mem_singleton.1 hl
  cases Option.some.inj (hc.symm.trans h₂)
  obtain ⟨m, hm, hml, hmc⟩ := h₃ y hacc
  obtain ⟨g₁, g₂⟩ := beat_touches (h.kernels i) (h.kernels (i + 1)) hs (fun op e u hu => hat i _ hx op e u hu) hm hml
  obtain ⟨g₂, g₃, -⟩ := g₂ _ _ hmc
  refine ⟨hk', i, c, d, o, w, hi, hx, hs, ?_, g₁, g₂, g₃, ?_, hmv, m, hm, hml, hmc⟩
  · rw [ctxAt_eq hk, List.getElem_map, hlb]; exact hreq
  · have hu := mode_used hs (by rw [h₁]; exact .head _) h₂ hacc hmv
    have heq : UsesModifyAt Θ.ks (publicState H s N) ((publics H N).map (·.2)) k y ↔ UsesModify Θ.ks (s i).kern lbl y := by
      have hst : publicState H s N k = (s i).kern := by rw [publicState_at hk', hi]
      have hlk : ((publics H N).map (·.2))[k] = lbl := by rw [List.getElem_map, hlb]
      exact ⟨fun ⟨_, h⟩ => by rw [hst, hlk] at h; exact h, fun h => ⟨hk, by rw [hst, hlk]; exact h⟩⟩
    unfold usedMode
    by_cases hm : UsesModify Θ.ks (s i).kern lbl y
    · rw [ite_eq_left (heq.2 hm)]; exact (hu.1.1 hm).symm
    · rw [ite_eq_right fun h => hm (heq.1 h), hu.2 hm]
      cases he : d.exerts Θ y.leaf with
      | observe => rfl
      | modify => exact absurd (hu.1.2 he) hm

end

section
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop} {N : Nat} {K : StepEvents (ρ.chronicle (annals cfg acts more)).Ev}

namespace Enacted

/-- The event of a public step is one of its context, at its entry (S2 C26, C27). -/
theorem step_event (E : Enacted Γ P B t cfg acts more ρ rf mo) (hK : Depicts ρ (annals cfg acts more) N K) {k : Nat} {e : (ρ.chronicle (annals cfg acts more)).Ev} (he : K.ev k = some e) : ∃ hk : k < (publics (annals cfg acts more) N).length, (publics (annals cfg acts more) N)[k].1 = e.1 ∧
    doer acts more e.1 = some ((ρ.graph (annals cfg acts more) rf mo).ctx e) ∧ ctxAt ((publics (annals cfg acts more) N).map (·.2)) k = (ρ.graph (annals cfg acts more) rf mo).ctx e := by
  obtain ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev k e).1 he
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨c', d', o', w, -, hx', hs, hl⟩ := publics_at E.unfolding hk
  cases hx.symm.trans hx'
  rw [← h₁] at hx h₂
  have hc := (main_event (rf := rf) (mo := mo) hx h₂).1
  refine ⟨hk, h₁.symm, by rw [hc]; exact (E.records.pending E.accepted.contract E.run hx).2.1, ?_⟩
  rw [hc, ctxAt_eq (by simpa using hk), List.getElem_map]; exact (public_label hl).2.1

/-- **The event of the first loss comes before the later access** (B7.28–30; S2 C44–C46, C51.2(c, f)), for the pairs of the projection and the two criteria of C43. -/
theorem loss_edge (E : Enacted Γ P B t cfg acts more ρ rf mo) (hK : Depicts ρ (annals cfg acts more) N K) (Inc : Option Mode → Mode → Prop) {i j r : Nat} {x y : LeafAccess} {b d : (ρ.chronicle (annals cfg acts more)).Ev} (hI : Inc = IncompatModify ∨ Inc = IncompatConfined ∧ ConfinedLeaf Θ.ks x.leaf)
    (hp : ConflictPair Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) i j x y) (hr : r < j)
    (hf : FirstCompatible Inc (publicState (annals cfg acts more) (fun i => (cfg i).st) N) i (ctxAt ((publics (annals cfg acts more) N).map (·.2)) i) x.leaf (usedMode Θ.ks (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) j y) r) (hb : K.ev r = some b) (hd : K.ev j = some d) :
    (ρ.graph (annals cfg acts more) rf mo).HB b d := by
  obtain ⟨hkr, hbr, hbd, hbc⟩ := E.step_event hK hb
  obtain ⟨hkj, hdj, hdd, hdc⟩ := E.step_event hK hd
  obtain ⟨_, i', c, dm, o, w, hi', hx, -, hcj, ht, -, -, hm, -⟩ := step_access E.unfolding E.controls hp.right
  cases hi'.symm.trans hdj
  have hlt : b.1 < d.1 := by rw [← hbr, ← hdj]; exact (publics_lt hkr hkj).2 hr
  obtain ⟨hir, h₁, h₂⟩ := hf
  have h₂ := h₂ r hir (Nat.le_refl _)
  rw [publicState_next E.unfolding hkr, hbr, hm, hp.leaf] at h₁
  rw [publicState_at hkr, hbr, hm, hp.leaf] at h₂
  have hne := hp.ctx
  rw [hcj] at hne
  generalize ctxAt ((publics (annals cfg acts more) N).map (·.2)) i = cx at h₁ h₂ hne
  have hl : y.leaf < (cfg b.1).st.S.P.length := (cap_usable (E.sound b.1).kernel (fun e => by
    have h₂ : Inc (cap (cfg b.1).st.S (cfg b.1).st.L.reg _ y.leaf) _ := h₂
    rw [e] at h₂; rcases hI with rfl | ⟨rfl, -⟩
    · exact h₂
    · exact h₂ rfl)).lt
  obtain ⟨r₀, -, g₁, g₂, g₃, g₄, -, -, g₅⟩ := E.records.loss_earlier E.accepted E.fragment E.blind E.run (c := cx) hlt hx hne ht hl Inc (hI.imp_right fun ⟨h, h'⟩ => ⟨h, hp.leaf ▸ h'⟩) h₂
  have : r₀ = b.1 := by
    rcases Nat.lt_or_eq_of_le g₁ with h | h
    · exact absurd (g₃ (b.1 + 1) (Nat.le_succ _) h) h₁
    · exact h.symm
  subst this
  exact E.conveyed g₅ b d (Nat.le_refl _) hbd (Nat.le_refl _) hdd

/-- **The conditions of the projection on the pairs in conflict** (S2 C35, C43–C46, C51.2(c, d, f)). -/
theorem pairs (E : Enacted Γ P B t cfg acts more ρ rf mo) (hK : Depicts ρ (annals cfg acts more) N K) :
    ConfinedExcl Θ.ks (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) ∧ ConfinedHandoff Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K ∧
      SyncOrdered Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K ∧ HandoffOrdered Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K := by
  have h₀ : (cfg 0).st.kern = (SC.ofS3 (S3.init P.statics), [], []) := by rw [E.unrolled.start]; rfl
  have hst := E.accepted.contract.statics
  have hex : ConfinedExcl Θ.ks (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) := fun k _ l hl d d' hne h => Classical.byContradiction fun h' => by
    obtain ⟨q, hq⟩ : ∃ q, publicState (annals cfg acts more) (fun i => (cfg i).st) N k = (cfg q).st.kern := by
      unfold publicState
      cases (publics (annals cfg acts more) N)[k]? with
      | none => exact ⟨N, rfl⟩
      | some p => exact ⟨p.1, rfl⟩
    rw [hq] at h h'
    exact hne ((E.sound q).confined l hl d d' h h')
  refine ⟨hex, fun i j x y hp hcl a d _ hd => ?_, fun i j x y hp _ hs a d ha hd => .inl ?_, handoff_ordered E.unfolding hst h₀ hK ρ.orders fun i j r x y b d hp hr _ hf hb hd => E.loss_edge hK _ (.inl rfl) hp hr hf hb hd⟩
  · obtain ⟨hj, -⟩ := id hp.right
    have hal := used_allowed E.unfolding hp.right
    rw [← hp.leaf] at hal
    obtain ⟨r, hf, -, hr, hrl, -⟩ := loss_marker_confined E.unfolding.disjoint hst ((publicState_zero E.unfolding).trans h₀) (publics_run E.unfolding) (fun k hk d d' hne => hex k hk _ hcl d d' hne) hp.lt (Nat.le_of_lt hj) (Ne.symm hp.ctx) hal (allows_present (used_allowed E.unfolding hp.left))
    obtain ⟨b, hb⟩ := hK.present E.unfolding (k := r) (by simpa using hrl)
    exact ⟨r, hr, hf, b, hb, E.loss_edge hK _ (.inr ⟨rfl, hcl⟩) hp hr hf hb hd⟩
  · obtain ⟨hki, hai, had, hac⟩ := E.step_event hK ha
    obtain ⟨hkj, hdj, hdd, hdc⟩ := E.step_event hK hd
    obtain ⟨_, i₁, c₁, d₁, o₁, w₁, hi₁, hx₁, hs₁, hc₁, ht₁, hw₁, ho₁, -, -, m, hm, hml, -⟩ := step_access E.unfolding E.controls hp.left
    obtain ⟨_, i₂, c₂, d₂, o₂, w₂, hi₂, hx₂, -, hc₂, ht₂, hw₂, -⟩ := step_access E.unfolding E.controls hp.right
    cases hi₁.symm.trans hai; cases hi₂.symm.trans hdj
    have hlt : a.1 < d.1 := by rw [← hai, ← hdj]; exact (publics_lt hki hkj).2 hp.lt
    rw [← hp.leaf] at ht₂ hw₂
    refine E.conveyed (E.records.contest_earlier E.accepted E.fragment E.blind E.excludes E.run hlt hx₁ hx₂ (by show c₁ ≠ c₂; rw [← hc₁, ← hc₂]; exact hp.ctx) ht₁ ht₂ ?_ (hp.writes.imp hw₁ hw₂) (.inl fun h => ?_)) a d (Nat.le_refl _) had (Nat.le_refl _) hdd
    · rcases trait_usable (E.sound a.1).kernel (E.sound (a.1 + 1)).kernel hs₁ hm hml with h | ⟨-, h, -⟩
      · exact Nat.lt_of_lt_of_le h.lt (E.unrolled.widens (Nat.le_succ _)).len
      · exact h
    · have := Demand.Shares.atomic h
      unfold AtomicLeaf at this; rw [hs] at this; cases this

end Enacted

end

/-! ## The places of the start (B1.6; S1 §40, §72) -/

section
variable {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)}

/-- **The places of the statics and of the entry are laid as they are declared** (B1.6; S1 §72, §80), from the first O6 on; before it, the initial context prepares its parameters, and there are the statics only. -/
theorem Unrolled.laid (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) : ∀ k, Extends (enterP (S3.init P.statics) P.locals) (cfg k).st.S.P ∨ (∃ q n, (cfg k).Q 0 = some q ∧ q.phase = .prep n) ∧ (cfg k).st.S.P = (S3.init P.statics).P ∧ (cfg k).st.S.nF = (S3.init P.statics).nF
  | 0 => by rw [h.start]; exact .inr ⟨⟨bootCtl, 0, rfl, rfl⟩, rfl, rfl⟩
  | k + 1 => by
    cases ha : going acts k with
    | none => rw [h.rest k ha]; exact h.laid hA hB k
    | some a =>
      have hso := (h.arrives k).soundly hA hB
      rcases h.laid hA hB k with hx | ⟨⟨q₀, n, hq₀, hp⟩, hP, hF⟩
      · refine .inl ?_
        rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, hs, _⟩
        · rw [e]; exact hx
        · exact hx.trans (succ_extends hs)
      · -- the preparation: one context, that asks for a derivation or for its O6
        have hC := (hso.worded.entry q₀ hq₀).2.1 ⟨n, hp⟩
        have only : ∀ {c q}, (cfg k).Q c = some q → c = 0 := fun {c q} hq => by
          have := Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hso.live c).1 (by rw [hq]; nofun)); omega
        rcases step_shapes (h.step k a ha) with ⟨c, q, q', hq, hc, e⟩ | ⟨c, q, d, o, w, -, hq, hr, -, hs, e⟩
        · obtain rfl := only hq
          cases Option.some.inj (hq.symm.trans hq₀)
          exfalso
          rcases hc with ⟨-, ht⟩ | ⟨-, -, h', -⟩
          · have := (tauStep_iff.1 ht).1; rw [hp] at this; exact this
          · rw [hp] at h'; cases h'
        · obtain rfl := only hq
          obtain rfl : q₀ = q := Option.some.inj (hq₀.symm.trans hq)
          obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
          have hbn : P.born q₀ (cfg k).st.S = none := by unfold Program.born; rw [hp]
          have hrd : resumeDone P q₀ w.1 w.2 = if n < P.prep.length then { q₀ with phase := .prep (n + 1) } else { phase := .entry, env := P.entryEnv, cur := .run P.entry } := by unfold resumeDone; rw [hp]
          obtain ⟨ph, env, pay, cur, kk, nx⟩ := q₀
          simp only at hp; subst hp
          simp only [request] at hr
          split at hr
          · rename_i src rg md hget
            cases hr
            refine .inr ⟨⟨{ phase := .prep (n + 1), env := env, pay := pay, cur := cur, kont := kk, next := nx }, n + 1, ?_, rfl⟩, by rw [hS]; exact hP, by rw [hS]; exact hF⟩
            rw [e, hbn, hrd, ite_eq_left (List.getElem?_eq_some_iff.1 hget).1]; rfl
          · cases hr
            refine .inl ?_
            have : (cfg (k + 1)).st.S.P = enterP (S3.init P.statics) P.locals := by
              rw [hS]; show shapeP (cfg k).st.S.P (.frame (cfg k).st.S.nF) _ = _; rw [hP, hF]; rfl
            rw [this]; exact .refl _

/-- **A region has one atomic unit at most** (B8.3; S2 C31, C38), where no place of the start has two: a place that comes later has none. -/
theorem Unrolled.one_unit (hA : Accepted Γ P) (hB : Fragment B P) (hS : Single P) (h : Unrolled P cfg acts more) {k p l l' : Nat} (hb : ∀ q, (cfg k).Q 0 = some q → q.phase.Begun) (hl : l ∈ region (cfg k).st.S p) (hl' : l' ∈ region (cfg k).st.S p) (ha : AtomicLeaf Θ.ks l) (ha' : AtomicLeaf Θ.ks l') : l = l' := by
  have hx := (h.laid hA hB k).resolve_right fun ⟨⟨q, n, hq, hp⟩, _⟩ => hb q hq n hp
  have hsl : (S3.init P.statics).P.length = P.statics.length := by simp [S3.init, shapeP]
  have hlen : (enterP (S3.init P.statics) P.locals).length = P.statics.length + P.locals.length := by
    unfold enterP; rw [shapeP_length, hsl]; simp [LocalShape.toShape]
  have hlt : l < P.statics.length + P.locals.length := by
    have h₀ : l < (S3.init P.statics).P.length + P.locals.length := hB.observed l fun h => h.1 ha
    rwa [hsl] at h₀
  have hpl := Frames.partOf_le (mem_footprint.1 hl).2.2
  have hreg : region (cfg k).st.S p = footprint (enterP (S3.init P.statics) P.locals) p := hx.region_eq (by omega)
  rw [hreg] at hl hl'
  have h₁ := hS.once p (by omega)
  have m₁ : l ∈ (footprint (enterP (S3.init P.statics) P.locals) p).filter fun l => decide (AtomicLeaf Θ.ks l) := List.mem_filter.2 ⟨hl, decide_eq_true ha⟩
  have m₂ : l' ∈ (footprint (enterP (S3.init P.statics) P.locals) p).filter fun l => decide (AtomicLeaf Θ.ks l) := List.mem_filter.2 ⟨hl', decide_eq_true ha'⟩
  generalize (footprint (enterP (S3.init P.statics) P.locals) p).filter (fun l => decide (AtomicLeaf Θ.ks l)) = L at h₁ m₁ m₂
  match L, h₁ with
  | [x], _ => rw [List.mem_singleton.1 m₁, List.mem_singleton.1 m₂]

end

/-! ## The representative of a step (B8.3; S2 C31, C36–C39, C42, C48) -/

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- The first access that `u` selects stands for the operation. -/
theorem Beat.on_main {u : Trait → Bool} {l : List Trait} {m : Trait} (hm : m ∈ l) (hu : u m = true) : u (Beat.on u l).main = true ∧ (Beat.on u l).main ∈ l := by
  unfold Beat.on
  have hd' := trivial
  cases hd : l.dropWhile (!u ·) with
  | nil =>
    exfalso
    clear hd'
    induction l with
    | nil => cases hm
    | cons x l ih =>
      rw [List.dropWhile_cons] at hd
      split at hd
      · rename_i hx
        rcases List.mem_cons.1 hm with rfl | hm
        · rw [hu] at hx; cases hx
        · exact ih hm hd
      · cases hd
  | cons x r =>
    have hx : x ∈ l := (List.dropWhile_sublist _).subset (by rw [hd]; exact .head _)
    have := List.head_dropWhile_not (p := fun m => !u m) (l := l) (by rw [hd]; nofun)
    simp only [hd, List.head_cons] at this
    exact ⟨by simpa using this, hx⟩

/-- **An operation with an access to a unit is represented by an access to this unit** (B8.3; S2 C31, C38, C42, C48), if its region has no other one. -/
theorem main_unit (hs : Succ c d st o w st') (hmv : ¬ d.Moves) (h1 : ∀ p l l', l ∈ region st.S p → l' ∈ region st.S p → AtomicLeaf Θ.ks l → AtomicLeaf Θ.ks l' → l = l') {m : Trait} {l : Nat} (hm : m ∈ (ρ.beat c st st' d o).all) (hl : m.leaf = some l) (ha : AtomicLeaf Θ.ks l) :
    (ρ.beat c st st' d o).main.leaf = some l ∧ (ρ.beat c st st' d o).main.onUnit Θ = true := by
  have on_ : ∀ {p : Nat} {g : Nat → Trait}, (∀ l, (g l).leaf = some l ∧ ((g l).onUnit Θ = true ↔ AtomicLeaf Θ.ks l)) → m ∈ (region st.S p).map g → (Beat.on (Trait.onUnit Θ) ((region st.S p).map g)).main.leaf = some l ∧ (Beat.on (Trait.onUnit Θ) ((region st.S p).map g)).main.onUnit Θ = true := fun {p g} hg hx => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    cases (hg y).1.symm.trans hl
    obtain ⟨h₁, h₂⟩ := Beat.on_main (u := Trait.onUnit Θ) hx ((hg l).2.2 ha)
    obtain ⟨z, hz, e⟩ := List.mem_map.1 h₂
    rw [← e] at h₁ ⊢
    rw [h1 p z l hz hy ((hg z).2.1 h₁) ha]
    exact ⟨(hg l).1, (hg l).2.2 ha⟩
  have of_ : ∀ {ls : List Trait}, m ∈ (Beat.of ls).all → m ∈ ls := fun h => (Beat.of_mem h).resolve_right fun e => by rw [e] at hl; cases hl
  have one : ∀ {b : Beat}, b.before = [] → b.after = [] → m ∈ b.all → m = b.main := fun h₁ h₂ h => by unfold Beat.all at h; rw [h₁, h₂] at h; exact List.mem_singleton.1 h
  have atom : ∀ {t : Trait}, m = t → (∃ l' o v, t = .load l' o v ∨ t = .store l' o v ∨ t = .write l' v ∨ ∃ v', t = .update l' o v v') → t.leaf = some l ∧ t.onUnit Θ = true := fun e h => by
    subst e
    obtain ⟨l', o, v, rfl | rfl | rfl | ⟨v', rfl⟩⟩ := h <;> cases hl <;> exact ⟨rfl, decide_eq_true ha⟩
  have none_ : ∀ {ls : List Trait}, (∀ x ∈ ls, x.leaf = none) → m ∈ ls → False := fun h hm => by rw [h m hm] at hl; cases hl
  cases d with
  | readV a p | follow a p x =>
    cases o with
    | content vs => exact on_ (fun l => ⟨rfl, by show decide _ = true ↔ _; simp⟩) (of_ (Beat.mem_on.1 hm))
    | _ => exact (none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm).elim
  | write a p vs => exact on_ (fun l => ⟨rfl, by show decide _ = true ↔ _; simp⟩) (of_ (Beat.mem_on.1 hm))
  | store a p ord vs =>
    have hx := of_ hm
    show (Beat.of _).main.leaf = _ ∧ (Beat.of _).main.onUnit Θ = true
    -- the atomic leaves are at the end
    have hB : ∃ y r, ((((region st.S p).filter fun l => decide (AtomicLeaf Θ.ks l)).map fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)).reverse = y :: r) := by
      cases hr : (((region st.S p).filter fun l => decide (AtomicLeaf Θ.ks l)).map fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)).reverse with
      | cons y r => exact ⟨y, r, rfl⟩
      | nil =>
        exfalso
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
          have hz := of_decide_eq_true (List.mem_filter.1 hz).2
          unfold stores at hl; rw [ite_eq_right hz] at hl; cases hl; exact hz ha
        · rw [List.reverse_eq_nil_iff.1 hr] at hx; cases hx
    obtain ⟨y, r, hr⟩ := hB
    have hy : y ∈ (((region st.S p).filter fun l => decide (AtomicLeaf Θ.ks l)).map fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)) := List.mem_reverse.1 (by rw [hr]; exact .head _)
    have hmain : ∀ A : List Trait, (Beat.of (A ++ (((region st.S p).filter fun l => decide (AtomicLeaf Θ.ks l)).map fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)))).main = y := fun A => by
      unfold Beat.of; rw [List.reverse_append, hr]; rfl
    rw [hmain]
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have hza := of_decide_eq_true (List.mem_filter.1 hz).2
    have hlr : l ∈ region st.S p := by
      rcases List.mem_append.1 hx with hx | hx <;> · obtain ⟨x, hx', rfl⟩ := List.mem_map.1 hx; unfold stores at hl; split at hl <;> cases hl <;> exact (List.mem_filter.1 hx').1
    cases h1 p z l (List.mem_filter.1 hz).1 hlr hza ha
    unfold stores; rw [ite_eq_left ha]
    exact ⟨rfl, decide_eq_true ha⟩
  | observe a p ord =>
    cases o with
    | val v =>
      cases hu : unitOf (region st.S p) with
      | none => unfold Realization.beat at hm; dsimp only at hm; rw [hu] at hm; cases List.mem_singleton.1 hm; cases hl
      | some x =>
        have e : ρ.beat c st st' (.observe a p ord) (.val v) = { main := .load x ord v } := by unfold Realization.beat; dsimp only; rw [hu]
        rw [e] at hm ⊢; exact atom (one rfl rfl hm) ⟨_, _, _, .inl rfl⟩
    | _ => exact (none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm).elim
  | rmw a p ord f args =>
    cases o with
    | val v =>
      cases hu : unitOf (region st.S p) with
      | none => unfold Realization.beat at hm; dsimp only at hm; rw [hu] at hm; cases List.mem_singleton.1 hm; cases hl
      | some x =>
        have e : ρ.beat c st st' (.rmw a p ord f args) (.val v) = { main := .update x ord v (Θ.modFn f args v) } := by unfold Realization.beat; dsimp only; rw [hu]
        rw [e] at hm ⊢; exact atom (one rfl rfl hm) ⟨_, _, _, .inr (.inr (.inr ⟨_, rfl⟩))⟩
    | _ => exact (none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm).elim
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      cases hu : unitOf (region st.S p) with
      | none => unfold Realization.beat at hm; dsimp only at hm; rw [hu] at hm; cases List.mem_singleton.1 hm; cases hl
      | some x =>
        have e' : ρ.beat c st st' (.cas a p sc fl q e n) (.cas v b) = { main := if b then .update x sc v n else .load x fl v } := by unfold Realization.beat; dsimp only; rw [hu]
        rw [e'] at hm ⊢
        cases b
        · exact atom (one rfl rfl hm) ⟨_, _, _, .inl rfl⟩
        · exact atom (one rfl rfl hm) ⟨_, _, _, .inr (.inr (.inr ⟨_, rfl⟩))⟩
    | _ => exact (none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm).elim
  | mutex op =>
    cases op with
    | create | acquire | unlock | recover =>
      unfold Realization.beat at hm ⊢; dsimp only at hm ⊢
      split at hm <;> rename_i hu
      · simp [Beat.all] at hm
        first
          | exact atom hm ⟨_, .relaxed, _, .inr (.inr (.inl rfl))⟩
          | exact atom hm ⟨_, _, _, .inr (.inl rfl)⟩
          | (rcases hm with h | h <;> first | exact atom h ⟨_, .relaxed, _, .inr (.inr (.inl rfl))⟩ | exact atom h ⟨_, _, _, .inr (.inl rfl)⟩ | exact atom h ⟨_, _, _, .inr (.inr (.inr ⟨_, rfl⟩))⟩ | (rw [h] at hl; cases hl))
      · cases List.mem_singleton.1 hm; cases hl
  | transfer | install | launch => exact absurd trivial hmv
  | endV | free | exit | bootExit => exact (none_ (fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) | (cases List.mem_singleton.1 hx; rfl)) (show m ∈ shuts st st' ++ [.loss] from hm)).elim
  | alloc | enter | bootEnter => exact (none_ (fun x hx => by rcases List.mem_append.1 hx with hx | hx <;> first | (obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) | (cases List.mem_singleton.1 hx; rfl)) (show m ∈ opens st st' ++ [.loss] from hm)).elim
  | finish =>
    exact (none_ (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> rfl) (show m ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm)).elim
  | join e => exact (none_ (fun x hx => by cases List.mem_singleton.1 hx; rfl) (show m ∈ [Trait.role (.join e)] from hm)).elim
  | derive | bootDerive | release | split => exact (none_ (ls := [.loss]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm).elim
  | _ => exact (none_ (ls := [.marker]) (fun x hx => by cases List.mem_singleton.1 hx; rfl) hm).elim

end

/-! ## The statement (B8.3; B8.4, point 4) -/

section
variable {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop} {N : Nat} {K : StepEvents (ρ.chronicle (annals cfg acts more)).Ev}

namespace Enacted

/-- An access comes after the preparation of the entry (B1.6). -/
theorem begun_at (E : Enacted Γ P B t cfg acts more ρ rf mo) {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hx : annals cfg acts more i = some (.done c d o st st')) (hd : d.Unbooted) (hn : ∀ a rg m, d ≠ .bootDerive a rg m) : ∀ q, (cfg i).Q 0 = some q → q.phase.Begun := fun q₀ hq₀ n hp => by
  obtain ⟨-, -, q, hq, hr⟩ := E.records.pending E.accepted.contract E.run hx
  have hso := E.sound i
  have hC := (hso.worded.entry q₀ hq₀).2.1 ⟨n, hp⟩
  have hc : c = 0 := by
    have := Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hso.live c).1 (by show (cfg i).Q c ≠ none; rw [show (cfg i).Q c = some q from hq]; nofun)); omega
  subst hc
  obtain rfl : q₀ = q := Option.some.inj (hq₀.symm.trans hq)
  obtain ⟨ph, env, pay, cur, kk, nx⟩ := q₀
  simp only at hp; subst hp
  replace hr : request P _ = some (.core d) := hr
  simp only [request] at hr
  split at hr <;> cases hr
  · exact hn _ _ _ rfl
  · exact hd

/-- **Each unit of the projection is the one of its step** (S2 C31, C38; C51.2(b)), where a region has one atomic unit at most. -/
theorem unit_leaves (E : Enacted Γ P B t cfg acts more ρ rf mo) (hS : Single P) (hK : Depicts ρ (annals cfg acts more) N K) :
    UnitLeaf Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K := by
  -- a unit designated by the event of a step is accessed by the step
  have there : ∀ {i a u}, K.ev i = some a → (ρ.graph (annals cfg acts more) rf mo).unitOf a = some u → ∃ x, StepAccess Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) i x ∧ x.leaf = u ∧ AtomicLeaf Θ.ks u := fun {i a u} ha hu => by
    obtain ⟨⟨hau, -⟩, t', ht, hl⟩ := E.unit_atomic hu
    have hacc : (ρ.graph (annals cfg acts more) rf mo).IsAcc a := fun h => by unfold Graph.unitOf at hu; rw [h] at hu; cases hu
    obtain ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev i a).1 ha
    rw [← h₁] at hx
    have hmv : ¬ d.Moves := fun hmv => by
      have hbg := E.begun_at hx (by cases d <;> first | trivial | exact hmv.elim) (fun _ _ _ e => by subst e; exact hmv)
      obtain ⟨-, -, q, hq, hr⟩ := E.records.pending E.accepted.contract E.run hx
      obtain ⟨rfl, rfl, -, w, hs⟩ := E.unfolding.done _ _ _ _ _ _ hx
      cases ht.symm.trans (main_trait hx h₂)
      have hfx := (E.sound a.1).fixed E.fragment hbg hq hr
      cases d with
      | transfer x src x' dst =>
        have hm : (ρ.beat c (cfg a.1).st (cfg (a.1 + 1)).st (.transfer x src x' dst) o).main ∈ (Beat.of (copies (cfg a.1).st.S.P ((Demand.transfer x src x' dst : Demand Θ).conveyed (cfg a.1).st o) src dst)).all := by show (Beat.of (copies (cfg a.1).st.S.P ((Demand.transfer x src x' dst : Demand Θ).conveyed (cfg a.1).st o) src dst)).main ∈ _; unfold Beat.all; simp
        have hm := (Beat.of_mem hm).resolve_right fun e => by rw [e] at hl; cases hl
        obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
        have hxf : HXfer Θ (cfg a.1).st.S.P src dst := hs.2.1.2.1
        have hso := sources_ordinary (E.sound a.1).kernel.1.1.2 (transferPre_conveys hpre) hxf fun l l' _ h₁ h₂ h₃ => hfx.carried ⟨x, src, x', dst, rfl⟩ l l' h₁ h₂ h₃
        rcases copies_leaf hm hl with h | ⟨l₀, h, hc⟩
        · exact (hso u h).1 hau
        · have := hxf l₀ h
          rw [hc] at this
          exact this.1.2 (fun h => h.1 hau) (hso l₀ h)
      | install x b p =>
        replace hl : (if AtomicLeaf Θ.ks p then ({ before := [.write p (Θ.repr x)], main := .loss } : Beat) else { main := .write p (Θ.repr x), after := [.loss] }).main.leaf = some u := hl
        by_cases hp : AtomicLeaf Θ.ks p
        · rw [ite_eq_left hp] at hl; cases hl
        · rw [ite_eq_right hp] at hl; cases hl; exact hp hau
      | launch => cases hl
      | _ => exact hmv
    obtain ⟨x, t₂, hx₁, ht₂, hl₂, -⟩ := depicts_typed (rf := rf) (mo := mo) E.unfolding hK ha hacc fun c' d' o' s s' h => by rw [hx] at h; cases h; exact hmv
    cases ht.symm.trans ht₂
    exact ⟨x, hx₁, Option.some.inj (hl₂.symm.trans hl), hau⟩
  -- the event of a step that accesses a unit designates it
  have shown : ∀ {i a x}, K.ev i = some a → StepAccess Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) i x → AtomicLeaf Θ.ks x.leaf → (ρ.graph (annals cfg acts more) rf mo).unitOf a = some x.leaf := fun {i a x} ha hx hat => by
    obtain ⟨hk, i', c, d, o, w, hi', hH, hs, -, ht, -, -, -, hmv, m, hm, hml, -⟩ := step_access E.unfolding E.controls hx
    obtain ⟨p, hp, h₁, c', d', o', st, st', hx', h₂⟩ := (hK.ev i a).1 ha
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    rw [← h₁] at hi' hx'
    subst hi'
    cases hH.symm.trans hx'
    have hbg := E.begun_at hH (by cases d <;> first | trivial | exact ht.elim) (fun _ _ _ e => by subst e; exact ht)
    obtain ⟨g₁, g₂⟩ := main_unit hs hmv (fun p l l' => E.unrolled.one_unit E.accepted E.fragment hS hbg) hm hml hat
    have ht₀ := main_trait (ρ := ρ) hH h₂
    unfold Graph.unitOf
    rw [trait_acc ht₀]
    generalize (ρ.beat c (cfg a.1).st (cfg (a.1 + 1)).st d o).main = z at g₁ g₂
    cases z with
    | read l v | write l v => cases g₁; simp [Realization.mark, show OneUnit Θ x.leaf from ⟨hat, hS.sized _⟩, accOf]
    | load l o v | store l o v | update l o v v' => cases g₁; rfl
    | _ => cases g₁
  refine ⟨fun i j a d u ha hd hua hud => ?_, fun i j a d x y ha hd hx hy hxy hat _ => ⟨x.leaf, shown ha hx hat, by rw [hxy]; exact shown hd hy (hxy ▸ hat)⟩, fun i a u ha hu => ?_⟩
  · obtain ⟨x, hx, rfl, hat⟩ := there ha hua
    obtain ⟨y, hy, hxy, -⟩ := there hd hud
    exact ⟨x, y, hx, hy, hxy.symm, hat, hS.sized _⟩
  · obtain ⟨x, -, rfl, hat⟩ := there ha hu
    exact E.lawful.sized _ hat (hS.sized _)

/-- **The life of the storage in the projection** (S2 C27, C50, C51.2(f)), for the storage of each access. -/
theorem lifetimes (E : Enacted Γ P B t cfg acts more ρ rf mo) (hK : Depicts ρ (annals cfg acts more) N K) {lbls : List Label} : LifetimeOrdered (ρ.graph (annals cfg acts more) rf mo) (storageOf ρ (annals cfg acts more) lbls (ρ.graph (annals cfg acts more) rf mo) K) := by
  have acc : ∀ {a}, (ρ.graph (annals cfg acts more) rf mo).IsAcc a → ∃ t' l, traitAt ρ (annals cfg acts more) a = some t' ∧ t'.leaf = some l ∧ (storageOf ρ (annals cfg acts more) lbls (ρ.graph (annals cfg acts more) rf mo) K).sid a = l := fun {a} ha => by
    obtain ⟨x, hx, hk, -⟩ := Realization.event a
    have ht := traitAt_some (ρ := ρ) hx hk
    obtain ⟨l, k, ord, hl, -⟩ := mark_acc (ρ := ρ) (t := ((ρ.events x)[a.2.1]).2) (by unfold Graph.IsAcc at ha; rwa [trait_acc ht] at ha)
    exact ⟨_, l, ht, hl, by show (((traitAt ρ _ a).bind Trait.leaf).getD 0) = l; rw [ht]; show ((Trait.leaf _).getD 0) = l; rw [hl]; rfl⟩
  have life : ∀ {v b x}, ((ρ.graph (annals cfg acts more) rf mo).ev v).attrs = .validity ⟨b, x⟩ → traitAt ρ (annals cfg acts more) v = some (if b then .begins x else .ends x) := fun {v b x} h => by
    obtain ⟨z, hz, hk, he⟩ := Realization.event v
    have ht := traitAt_some (ρ := ρ) hz hk
    have h : ρ.mark ((ρ.events z)[v.2.1]).2 = .validity ⟨b, x⟩ := (congrArg Event.attrs he).symm.trans h
    rw [ht]
    generalize ((ρ.events z)[v.2.1]).2 = m at h
    cases m with
    | begins l | ends l => cases h; rfl
    | read l v | write l v => by_cases ha : OneUnit Θ l <;> simp [Realization.mark, ha] at h
    | _ => cases h
  refine ⟨fun a v ha hv => ?_, fun a v ha hv => ?_, fun w a h _ _ hne => ?_⟩
  · obtain ⟨t', l, ht, hl, hs⟩ := acc ha
    rw [hs] at hv
    exact (E.lives ht hl).1 (life (b := true) hv)
  · obtain ⟨t', l, ht, hl, hs⟩ := acc ha
    rw [hs] at hv
    exact (E.lives ht hl).2 (life (b := false) hv)
  · -- an initial write, and an access of another context
    have hw := (storageOf_init (fun _ _ he => hK.stepped he) w).1 h
    refine E.opened hw fun ha => hne ?_
    obtain ⟨_, _, h₁⟩ := hw
    obtain ⟨_, _, h₂⟩ := ha
    rw [(E.unfolding.opens_at h₁).2.1, (E.unfolding.opens_at h₂).2.1]

/-- **An acquisition that reads a disposal comes after it** (S2 C32.1, C48, C49; C51.2(f)). -/
theorem lock_edges (E : Enacted Γ P B t cfg acts more ρ rf mo) (hK : Depicts ρ (annals cfg acts more) N K) : LockEdge (ρ.graph (annals cfg acts more) rf mo) ((publics (annals cfg acts more) N).map (·.2)) K := fun e p q hpub hacq b d hb hd hrf => by
  obtain ⟨u, hmb, hrd⟩ := E.consistent.1.1 b d hrf
  -- the operation of each step
  have step : ∀ {k ev l}, K.ev k = some ev → ((publics (annals cfg acts more) N).map (·.2))[k]? = some l → ∃ c dm o, annals cfg acts more ev.1 = some (.done c dm o (cfg ev.1).st (cfg (ev.1 + 1)).st) ∧ l ∈ labels (cfg ev.1).st c dm o := fun {k ev l} hev hl => by
    obtain ⟨hk, hkv, -⟩ := E.step_event hK hev
    obtain ⟨c, dm, o, w, -, hx, -, hl'⟩ := publics_at E.unfolding hk
    rw [List.getElem?_map, List.getElem?_eq_getElem hk] at hl
    cases Option.some.inj hl
    rw [hkv] at hx hl'
    exact ⟨c, dm, o, hx, hl'⟩
  obtain ⟨tb, htb, hlb⟩ := unit_leaf hmb.1
  obtain ⟨td, htd, hld⟩ := unit_leaf hrd.1
  obtain ⟨xb, hxb⟩ := (E.accesses (rf := rf) (mo := mo) htb hlb).resolve_right (hK.stepped hb)
  obtain ⟨xd, hxd⟩ := (E.accesses (rf := rf) (mo := mo) htd hld).resolve_right (hK.stepped hd)
  -- the disposal
  obtain ⟨op, cb, ob, hHb, hop, hlk⟩ : ∃ op c o, annals cfg acts more b.1 = some (.done c (.mutex op) o (cfg b.1).st (cfg (b.1 + 1)).st) ∧ ((∃ m g, op = .unlock m g) ∨ ∃ m, op = .recover m) ∧ lockAt Θ.L (cfg b.1).st.S (cfg b.1).st.L.reg op.value.2 = some e := by
    obtain ⟨c', hc'⟩ := hpub
    have key : ∀ {l}, ((publics (annals cfg acts more) N).map (·.2))[p]? = some l → (l = .unlock c' e ∨ l = .resetLock c' e) → ∃ op c o, annals cfg acts more b.1 = some (.done c (.mutex op) o (cfg b.1).st (cfg (b.1 + 1)).st) ∧ ((∃ m g, op = .unlock m g) ∨ ∃ m, op = .recover m) ∧ lockAt Θ.L (cfg b.1).st.S (cfg b.1).st.L.reg op.value.2 = some e := fun {l} hl hor => by
      obtain ⟨c, dm, o, hx, hl'⟩ := step hb hl
      cases dm with
      | mutex op =>
        cases op with
        | create | acquire => obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl'; rcases hor with h | h <;> cases h
        | unlock m g => obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl'; rcases hor with h | h <;> cases h; exact ⟨_, _, o, hx, .inl ⟨m, g, rfl⟩, Option.mem_toList.1 hz⟩
        | recover m => obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hl'; rcases hor with h | h <;> cases h; exact ⟨_, _, o, hx, .inr ⟨m, rfl⟩, Option.mem_toList.1 hz⟩
      | observe | cas => cases o <;> first | cases hl' | (obtain ⟨z, -, rfl⟩ := List.mem_map.1 hl'; rcases hor with h | h <;> cases h)
      | rmw => cases o <;> first | (cases List.mem_singleton.1 hl'; rcases hor with h | h <;> cases h) | cases hl'
      | launch ps sh vs => have := List.mem_singleton.1 hl'; subst this; unfold launchLabel at hor; split at hor <;> rcases hor with h | h <;> cases h
      | value | pure => cases hl'
      | _ => cases List.mem_singleton.1 hl'; rcases hor with h | h <;> cases h
    rcases hc' with h | h
    · exact key h (.inl rfl)
    · exact key h (.inr rfl)
  -- the acquisition
  obtain ⟨m, sh, cd, od, hHd, hlk'⟩ : ∃ m sh c o, annals cfg acts more d.1 = some (.done c (.mutex (.acquire m sh)) o (cfg d.1).st (cfg (d.1 + 1)).st) ∧ lockAt Θ.L (cfg d.1).st.S (cfg d.1).st.L.reg m.2 = some e := by
    obtain ⟨c', hc'⟩ := hacq
    obtain ⟨c, dm, o, hx, hl'⟩ := step hd hc'
    cases dm with
    | mutex op =>
      cases op with
      | acquire m sh => obtain ⟨z, hz, h⟩ := List.mem_map.1 hl'; cases h; exact ⟨m, sh, _, o, hx, Option.mem_toList.1 hz⟩
      | _ => obtain ⟨z, -, h⟩ := List.mem_map.1 hl'; cases h
    | observe | cas => cases o <;> first | cases hl' | (obtain ⟨z, -, h⟩ := List.mem_map.1 hl'; cases h)
    | rmw => cases o <;> first | cases List.mem_singleton.1 hl' | cases hl'
    | launch ps sh vs => have := List.mem_singleton.1 hl'; unfold launchLabel at this; split at this <;> cases this
    | value | pure => cases hl'
    | _ => cases List.mem_singleton.1 hl'
  cases hHb.symm.trans hxb.entry
  cases hHd.symm.trans hxd.entry
  obtain ⟨p', ord, hp', hor, hpa, -⟩ := E.disposal_event (i := b.1) (e := e) (u := u) ⟨cb, op, ob, _, _, hHb, hop, hlk, hxb.touches⟩
  obtain ⟨q', hq', hqa, -⟩ := E.acquisition_event (j := d.1) (e := e) (u := u) ⟨cd, m, sh, od, _, _, hHd, hlk', hxd.touches⟩
  obtain ⟨t₁, h₁, h₂⟩ := unit_leaf (acc_mod hpa trivial).1
  obtain ⟨t₂, h₃, h₄⟩ := unit_leaf (acc_mod hqa trivial).1
  obtain rfl := (controller_event (e := b) (e' := p') hHb (fun _ _ _ => nofun) rfl hp' htb h₁ (by rw [hlb]; nofun) (by rw [h₂]; nofun)).1
  obtain rfl := (controller_event (e := d) (e' := q') hHd (fun _ _ _ => nofun) rfl hq' htd h₃ (by rw [hld]; nofun) (by rw [h₄]; nofun)).1
  exact .single (.inr (.inl ⟨u, b, ⟨ord, _, hpa, trivial, hor⟩, ⟨_, _, hqa, trivial, E.lawful.acquires⟩, .inl rfl, hrf⟩))

/-- **The conditions of `SafeConcurrentTrace` on each finite part of the public steps, with the complete graph** (B8.3; B8.4, point 4; S2 C51), where the steps have one representative. -/
theorem prefixes (E : Enacted Γ P B t cfg acts more ρ rf mo) (hS : Single P) (hK : Depicts ρ (annals cfg acts more) N K) :
    SafePrefix Θ.pm Θ.ks Θ.L ρ.orders (publicState (annals cfg acts more) (fun i => (cfg i).st) N) ((publics (annals cfg acts more) N).map (·.2)) (ρ.graph (annals cfg acts more) rf mo) K (storageOf ρ (annals cfg acts more) _ (ρ.graph (annals cfg acts more) rf mo) K) := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := E.pairs hK
  obtain ⟨-, -, -, g₄, g₅, g₆, g₇⟩ := corresponds_prefix E.unfolding hK rf mo rfl
  exact { run := publics_run E.unfolding, consistent := E.consistent, finitePast := E.past, ordinary := (E.steps_ensured N).1, orderLegal := E.orders, stepOrders := depicts_orders E.unfolding hK, unitLeaf := E.unit_leaves hS hK, confinedExcl := h₁, confinedHandoff := h₂, synchronized := h₃,
          inherited := (E.steps_ensured N).2, handoff := h₄, lifetime := E.lifetimes hK, spawnRole := g₄, start := g₅, complete := g₆, joinRole := g₇, lockOrder := E.lock_edges hK }

end Enacted

/-- **`Aim.Projects`** (B8.3; B8.4, point 4; S2 C51), on the programs whose steps have one representative (`Single`): the conditions on each finite part of the public steps, with the sources to come; and the inherited `SafeConcurrentTrace` on a history that ends. -/
theorem projects (hA : Accepted Γ P) (hB : Fragment B P) (hS : Single P) (hE : Aim.Established ρ) : Aim.Projects P ρ := fun t cfg acts more rf mo h he N K hK => by
  have E := Enacted.of hA hB hE h he
  have hp := E.prefixes hS hK
  refine ⟨storageOf ρ _ _ _ K, fun a t l ht hl => by show ((traitAt ρ _ a).bind Trait.leaf).getD 0 = l; rw [ht]; show (Trait.leaf t).getD 0 = l; rw [hl]; rfl, storageOf_init fun _ _ he => hK.stepped he, hp, fun hfin => ?_⟩
  exact { run := hp.run, consistent := hp.consistent, finitePast := hp.finitePast, ordinary := hp.ordinary, orderLegal := hp.orderLegal, stepOrders := hp.stepOrders, unitLeaf := hp.unitLeaf, confinedExcl := hp.confinedExcl, confinedHandoff := hp.confinedHandoff, synchronized := hp.synchronized,
          inherited := hp.inherited, handoff := hp.handoff, lifetime := hp.lifetime, lifecycle := (corresponds E.unfolding hfin hK rf mo).lifecycle, lockOrder := hp.lockOrder }

end

end Ern.ControlFlow
