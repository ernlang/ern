import Ern.ControlFlow.Shadowed

/-!
# A window without the steps on which nothing kept depends (B1.5; B7.26–29; B8.4; P26; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5, B7.26–29, B8.4 and P26.

* `Shadow.displaced`: what the relation at the end of the window says;
* `Omission.halted`: where the initial context is still alone and one of its steps is left out, no later step is kept;
* `displaces`: **`Aim.Displaces`** for an accepted program of the fragment.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {K : Nat → Prop} {φ : Relabel} {gA gP gF : Nat → Nat} {i x n k : Nat} {σ : Config (Ctl Θ Empty)}

theorem Numbering.grows {f g r : Nat → Nat} (h : Numbering f g r K i n) {j : Nat} (hij : i ≤ j) (hjn : j ≤ n) : g i ≤ g j := by
  induction hij with
  | refl => exact Nat.le_refl _
  | @step j hij ih =>
    replace hij : i ≤ j := hij
    replace hjn : j + 1 ≤ n := hjn
    refine Nat.le_trans (ih (by omega)) ?_
    show g j ≤ g (j + 1)
    by_cases hK : K j
    · rw [h.kept j hij (by omega) hK]; omega
    · rw [h.left j hij (by omega) hK]; exact Nat.le_refl _

/-- A new identity that remains has a new number. -/
theorem Numbering.fresh {f g r : Nat → Nat} (h : Numbering f g r K i n) {a : Nat} (ha : Retained f K i n a) (hn : f i ≤ a) : f i ≤ r a := by
  rcases ha with ha | ⟨j, h₁, h₂, -, h₃, h₄⟩
  · omega
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h₃
    rw [h.moved j h₁ h₂ t h₄]
    have := h.grows h₁ (Nat.le_of_lt h₂)
    rw [h.start] at this; omega

/-- The leaves that no step left out has changed, for the two ways to say it. -/
theorem unspoiled_reworks {l : Nat} (h : ∀ k, i ≤ k → k < n → ¬ K k → ¬ Reworks cfg acts k l) : Unspoiled cfg acts K (fun d S l => d.Alters S l) i n l := fun j h₁ h₂ h₃ c d o lbls new h₄ h₅ =>
  h j h₁ h₂ h₃ ⟨c, d, o, lbls, new, (Option.filter_eq_some_iff.1 h₄).1, h₅⟩

/-- **What the relation says at the end of the window** (B1.5; B8.4). -/
theorem Shadow.displaced (hk : KInvCA (cfg n).st.S) (ω : Omission cfg acts more K φ gA gP gF i x n) (hs : Shadow cfg acts more K P B φ gA gP gF i n σ) : Displaced P cfg acts more K i n φ (Survivors cfg K i n) σ := by
  have hd := descends_of hk
  refine ⟨hs.replay, hs.arrives, fun a => Iff.rfl, fun p => Iff.rfl, ⟨ω.auths.fixed, ω.places.fixed, ω.frames.fixed⟩, ⟨fun a ha hn => ⟨ω.auths.fresh ha hn, (hs.like.into a ha).2⟩, fun p hp hn => ⟨ω.places.fresh hp hn, hs.like.twin.trees.into p hp⟩⟩, ⟨hs.like.single, hs.like.twin.trees.inj⟩,
    fun c hc => ⟨hs.like.control c hc, hs.inside c hc⟩, hs.still, fun c hc => hs.like.stacks c hc, fun p hp => ?_, fun p hp => hs.like.twin.trees.region hd hp, fun l hl hr v v' hv hv' => hs.like.twin.contents l hl (unspoiled_reworks hr) v v' hv hv'⟩
  have := hs.like.twin.trees.parent p hp
  unfold parentOf at this
  rw [this]
  cases (cfg n).st.S.P[p]? <;> rfl

/-- A context that did not exist before an entry has its creation between it and any later one where it exists (B7.3; S2 C4). -/
theorem Unrolled.birth (h : Unrolled P cfg acts more) {c j : Nat} (hc : (cfg j).st.S.C.length ≤ c) (hjk : j ≤ k) (hck : c < (cfg k).st.S.C.length) : ∃ t, j ≤ t ∧ t < k ∧ Begets (annals cfg acts more) t c := by
  induction hjk with
  | refl => omega
  | @step k hjk ih =>
    replace hjk : j ≤ k := hjk
    replace hck : c < (cfg (k + 1)).st.S.C.length := hck
    by_cases hlt : c < (cfg k).st.S.C.length
    · obtain ⟨t, h₁, h₂, h₃⟩ := ih hlt; exact ⟨t, h₁, Nat.lt_succ_of_lt h₂, h₃⟩
    · refine ⟨k, hjk, Nat.lt_succ_self k, ?_⟩
      cases ha : going acts k with
      | none => rw [h.rest k ha] at hck; exact absurd hck hlt
      | some a =>
        rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨c', q, d, o, w, rfl, _, _, _, hs, _⟩
        · rw [e] at hck; exact absurd hck hlt
        · have := succ_created hs
          cases d with
          | launch ps s vs => rw [this] at hck; simp only [Demand.Creates, ite_true] at hck; exact ⟨_, _, _, _, _, _, _, h.log k _ _ _ _ _ ha, by omega⟩
          | _ => rw [this] at hck; simp only [Demand.Creates, Bool.false_eq_true, ite_false, Nat.add_zero] at hck; exact absurd hck hlt

/-- **Where the initial context is alone and one of its steps is left out, no later step is kept** (B7.3; B7.26–29): what it does follows, and so does what it creates. -/
theorem Omission.halted (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hC : (cfg x).st.S.C.length = 1) {a : Act Θ Empty} (hx : going acts x = some a) (hK : ¬ K x) : ∀ j, x ≤ j → j < n → K j → going acts j = none := by
  have hlive : ∀ {j b}, going acts j = some b → b.ctx < (cfg j).st.S.C.length := fun {j b} hb => by
    obtain ⟨q, hq⟩ := acting_control (h.step j b hb)
    have : (cfg j).st.S.Live b.ctx := (((h.arrives j).soundly hA hB).live b.ctx).1 (by rw [hq]; nofun)
    exact Classical.byContradiction fun hge => not_live_of_ge (Nat.le_of_not_lt hge) this
  have ha₀ : a.ctx = 0 := by have := hlive hx; omega
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    intro hxj hjn hKj
    cases hb : going acts j with
    | none => rfl
    | some b =>
      exfalso
      have hwj := h.who j b hb
      by_cases hb₀ : b.ctx = 0
      · rcases Nat.lt_or_eq_of_le hxj with hlt | rfl
        · exact hK (ω.closed x j ω.first hjn (.single (.own hlt (h.who x a hx) (by rw [hwj, hb₀, ha₀]))) hKj)
        · exact hK hKj
      · obtain ⟨t, h₁, h₂, h₃⟩ := h.birth (c := b.ctx) (by omega) hxj (hlive hb)
        have hKt : K t := ω.closed t j (Nat.le_trans ω.first h₁) hjn (.single (by obtain ⟨_, _, _, _, _, _, _, h₄, e⟩ := id h₃; exact .created h₂ h₄ (by rw [hwj, e]))) hKj
        have := ih t h₂ h₁ (by omega) hKt
        obtain ⟨_, _, _, _, _, _, _, h₄, -⟩ := h₃
        obtain ⟨⟨_, _, h₅⟩, -⟩ := h.logged _ _ _ _ _ _ h₄
        rw [this] at h₅; cases h₅

theorem Unrolled.widens (h : Unrolled P cfg acts more) {j : Nat} (hjk : j ≤ k) : Extends (cfg j).st.S.P (cfg k).st.S.P := by
  induction hjk with
  | refl => exact .refl _
  | @step k hjk ih =>
    refine ih.trans ?_
    cases ha : going acts k with
    | none => rw [show cfg k.succ = cfg k from h.rest k ha]; exact .refl _
    | some a =>
      rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨_, _, _, _, _, _, _, _, _, hsu, _⟩
      · rw [show cfg k.succ = _ from e]; exact .refl _
      · exact succ_extends hsu

/-- **A content that a leaf has at an entry, it had it at an earlier one**, if no step between them has changed the leaf (B1.4.2–8; B3.9.2). -/
theorem Unrolled.content (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {j l v : Nat} (hjk : j ≤ k) (hl : l < (cfg j).st.S.P.length) (hn : ∀ t, j ≤ t → t < k → ¬ Reworks cfg acts t l) : (cfg k).st.V l = some v → (cfg j).st.V l = some v := by
  induction hjk with
  | refl => exact id
  | @step k hjk ih =>
    intro hv
    replace hjk : j ≤ k := hjk
    replace hv : (cfg (k + 1)).st.V l = some v := hv
    refine ih (fun t h₁ h₂ => hn t h₁ (Nat.lt_succ_of_lt h₂)) ?_
    cases ha : going acts k with
    | none => rw [h.rest k ha] at hv; exact hv
    | some a =>
      rcases step_shapes (h.step k a ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
      · rw [e] at hv; exact hv
      · have hso := (h.arrives k).soundly hA hB
        have hso' := (h.arrives (k + 1)).soundly hA hB
        have hcl := (hso'.content.stored.vInvO l).1 (by rw [hv]; nofun)
        have hlt := Nat.lt_of_lt_of_le hl (h.widens hjk).len
        rw [← (unaltered hso.kernel hsu (((succ_extends hsu).leaf hlt).1 hcl.1) hlt (fun hal => hn k hjk (Nat.lt_succ_self k) ⟨c, d, o, _, _, (Option.filter_eq_some_iff.1 ha).1, hal⟩) hcl.2.1).2]
        exact hv

/-- **Then the window stops where this step is left out** (B1.5; B7.3; B8.4). -/
theorem Omission.frozen (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hC : (cfg x).st.S.C.length = 1) {a : Act Θ Empty} (hx : going acts x = some a) (hK : ¬ K x) (hxn : x < n) : Displaced P cfg acts more K i n φ (Survivors cfg K i n) (cfg x) := by
  have hh := ω.halted hA hB h hC hx hK
  obtain ⟨hf, -, h₄, h₅⟩ := ω.same h ω.first (Nat.le_refl _)
  have hS : ∀ m, x ≤ m → m ≤ n → Survivors cfg K i m = Survivors cfg K i x := fun m hxm => by
    induction hxm with
    | refl => exact fun _ => rfl
    | @step m hxm ih =>
      intro hmn
      replace hxm : x ≤ m := hxm
      replace hmn : m + 1 ≤ n := hmn
      show Survivors cfg K i (m + 1) = _
      rw [survivors_same (fun hk => by rw [h.rest m (hh m hxm (by omega) hk)]) fun hk => by rw [h.rest m (hh m hxm (by omega) hk)]]
      exact ih (by omega)
  have hrep : ∀ m, x ≤ m → m ≤ n → Replay P cfg acts K φ i m (cfg x) := fun m hxm => by
    induction hxm with
    | refl => exact fun _ => ω.replays hA hB h x ω.first (Nat.le_refl _)
    | @step m hxm ih => exact fun hmn => .skip (ih (by omega)) (hh m hxm hmn)
  have eA : ∀ a, (Survivors cfg K i n).auth a ↔ a < (cfg x).st.S.A.length := fun a => by rw [hS n (Nat.le_of_lt hxn) (Nat.le_refl _)]; exact h₄ a
  have eP : ∀ a, (Survivors cfg K i n).place a ↔ a < (cfg x).st.S.P.length := fun a => by rw [hS n (Nat.le_of_lt hxn) (Nat.le_refl _)]; exact h₅ a
  have hw := h.widens (Nat.le_of_lt hxn)
  have ha₀ : a.ctx = 0 := by
    obtain ⟨q, hq⟩ := acting_control (h.step x a hx)
    have hv := (((h.arrives x).soundly hA hB).live a.ctx).1 (by rw [hq]; nofun)
    have : a.ctx < (cfg x).st.S.C.length := Classical.byContradiction fun hge => not_live_of_ge (Nat.le_of_not_lt hge) hv
    omega
  -- no context has all its steps kept, but those that never exist
  have hnone : ∀ c, AllKept cfg acts more K i n c → (cfg x).st.S.C.length ≤ c ∧ (cfg n).st.S.C.length ≤ c := fun c hc => by
    have h₁ : c ≠ 0 := fun e => hK (hc x ω.first hxn (.inl (by rw [h.who x a hx, ha₀, e])))
    refine ⟨by omega, Classical.byContradiction fun hn => ?_⟩
    obtain ⟨t, h₂, h₃, h₄⟩ := h.birth (c := c) (by omega) (Nat.le_of_lt hxn) (Nat.lt_of_not_le hn)
    have := hh t h₂ h₃ (hc t (Nat.le_trans ω.first h₂) h₃ (.inr h₄))
    obtain ⟨_, _, _, _, _, _, _, h₅, -⟩ := h₄
    obtain ⟨⟨_, _, h₆⟩, -⟩ := h.logged _ _ _ _ _ _ h₅
    rw [this] at h₆; cases h₆
  have gone : ∀ {m c}, (cfg m).st.S.C.length ≤ c → (cfg m).Q c = none ∧ (cfg m).st.S.stk c = [] := fun {m c} hc => by
    obtain ⟨t, hr⟩ := h.arrives m
    have := (hA.obliged hr).1.ended.over c (not_live_of_ge hc)
    exact ⟨this.1, this.2.1⟩
  refine ⟨hrep n (Nat.le_of_lt hxn) (Nat.le_refl _), h.arrives x, fun a => Iff.rfl, fun p => Iff.rfl, ⟨ω.auths.fixed, ω.places.fixed, ω.frames.fixed⟩, ⟨fun a ha hn => ⟨ω.auths.fresh ha hn, by rw [hf.auth a ((eA a).1 ha)]; exact (eA a).1 ha⟩, fun p hp hn => ⟨ω.places.fresh hp hn, by rw [hf.place p ((eP p).1 hp)]; exact (eP p).1 hp⟩⟩,
    ⟨fun a b ha hb e => by rwa [hf.auth a ((eA a).1 ha), hf.auth b ((eA b).1 hb)] at e, fun a b ha hb e => by rwa [hf.place a ((eP a).1 ha), hf.place b ((eP b).1 hb)] at e⟩, fun c hc => ?_, fun c hc => ω.unmoved h x ω.first (Nat.le_refl _) fun j h₁ h₂ => hc j h₁ (by omega), fun c hc => ?_, fun p hp => ?_, fun p hp => ?_, fun l hl hr v v' hv hv' => ?_⟩
  · obtain ⟨h₁, h₂⟩ := hnone c hc
    rw [(gone h₁).1, (gone h₂).1]; exact ⟨rfl, fun q hq => absurd hq (by simp)⟩
  · obtain ⟨h₁, h₂⟩ := hnone c hc
    rw [(gone h₁).2, (gone h₂).2]; rfl
  · have hlt := (eP p).1 hp
    have h₁ : parentOf (cfg x).st.S.P (φ.place p) = (parentOf (cfg n).st.S.P p).map φ.place := by
      rw [hf.place p hlt, hw.parent p hlt]
      cases hpar : parentOf (cfg x).st.S.P p with
      | none => rfl
      | some r => exact congrArg some (hf.place r (WF3.parent_lt (s := (cfg x).st.S.flat) ((h.arrives x).soundly hA hB).kernel.1.1.2 hpar).2).symm
    unfold parentOf at h₁
    rw [h₁]
    cases (cfg n).st.S.P[p]? <;> rfl
  · have hlt := (eP p).1 hp
    rw [hf.place p hlt, show region (cfg n).st.S p = region (cfg x).st.S p from hw.region_eq hlt]
    exact (map_fixes fun l hl => hf.place l (mem_footprint.1 hl).1).symm
  · have hlt := (eP l).1 hl
    rw [hf.place l hlt] at hv'
    have := h.content hA hB (Nat.le_of_lt hxn) hlt (fun t h₁ h₂ => ?_) hv
    · rw [this] at hv'; exact Option.some.inj hv'
    · by_cases hKt : K t
      · rintro ⟨c, d, o, lbls, new, h₃, -⟩
        have := hh t h₁ h₂ hKt
        unfold going at this; rw [h₃] at this; cases this
      · exact hr t (Nat.le_trans ω.first h₁) h₂ hKt

/-- The owners in the same case (B1.5; S1 §40). -/
theorem Unrolled.housed_past (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) (hC : (cfg x).st.S.C.length = 1) {a : Act Θ Empty} (hx : going acts x = some a) (hK : ¬ K x) (hxn : x < n) :
    Housed φ (Survivors cfg K i n).place (Unspoiled cfg acts K (fun d S p => d.Reowns S p) i n) (cfg n).st.S (cfg x).st.S := by
  have hh := ω.halted hA hB h hC hx hK
  have hS₀ := (ω.start (B := B) hA hB h)
  have key : ∀ m, x ≤ m → m ≤ n → Housed φ (Survivors cfg K i m).place (Unspoiled cfg acts K (fun d S p => d.Reowns S p) i m) (cfg m).st.S (cfg x).st.S := fun m hxm => by
    induction hxm with
    | refl => exact fun _ => hS₀.housed
    | @step m hxm ih =>
      intro hmn
      replace hxm : x ≤ m := hxm
      replace hmn : m + 1 ≤ n := hmn
      have ih := ih (by omega)
      show Housed φ (Survivors cfg K i (m + 1)).place _ (cfg (m + 1)).st.S _
      rw [survivors_same (fun hk => by rw [h.rest m (hh m hxm (by omega) hk)]) fun hk => by rw [h.rest m (hh m hxm (by omega) hk)]]
      cases ha : going acts m with
      | none => rw [h.rest m ha]; exact fun p hp hw => ih p hp hw.prev
      | some b =>
        have hKm : ¬ K m := fun hk => by rw [hh m hxm hmn hk] at ha; cases ha
        rcases step_shapes (h.step m b ha) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, hq, hr, -, hsu, -⟩
        · rw [e]; exact fun p hp hw => ih p hp hw.prev
        · exact ih.left hsu (fun p hp => Retained.lt (f := fun k => (cfg k).st.S.P.length) (fun k => (h.counted k).places) (Nat.le_trans ω.first hxm) hp) fun p _ hw => ⟨hw.prev, hw m (Nat.le_trans ω.first hxm) (Nat.lt_succ_self m) hKm _ _ _ _ _ ha⟩
  exact key n (Nat.le_of_lt hxn) (Nat.le_refl _)

/-- **A window without the steps on which nothing kept depends** (B1.5; B7.26–29; B8.4; P26; S1 §49; S2 C4), for a recorded execution of an accepted program of the fragment; the places that remain keep their whole structure, and their owners but for a step left out that has moved them (S1 §40, §63). -/
theorem Unrolled.displaces (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (h : Unrolled P cfg acts more) : ∀ (D i n : Nat) (K : Nat → Prop), n - i = D → i ≤ n → (∀ k k', i ≤ k → k' < n → Earlier (doer acts more) (annals cfg acts more) k k' → K k' → K k) →
    ∃ φ R σ', Displaced P cfg acts more K i n φ R σ' ∧ Trees φ.place R.place (cfg n).st.S.P σ'.st.S.P ∧ Housed φ R.place (Unspoiled cfg acts K (fun d S p => d.Reowns S p) i n) (cfg n).st.S σ'.st.S := by
  intro D
  induction D using Nat.strongRecOn with
  | ind D ih =>
    intro i n K hD hin hcl
    obtain ⟨rA, gA, nA⟩ := numbering (f := fun k => (cfg k).st.S.A.length) (fun k => (h.counted k).auths) K hin
    obtain ⟨rP, gP, nP⟩ := numbering (f := fun k => (cfg k).st.S.P.length) (fun k => (h.counted k).places) K hin
    obtain ⟨rF, gF, nF⟩ := numbering (f := fun k => (cfg k).st.S.nF) (fun k => (h.counted k).frames) K hin
    -- the first step that is left out
    obtain ⟨x, h₁, h₂, h₃, h₄⟩ : ∃ x, i ≤ x ∧ x ≤ n ∧ (∀ j, i ≤ j → j < x → going acts j ≠ none → K j) ∧ (x = n ∨ x < n ∧ ¬ K x ∧ ∃ a, going acts x = some a) := by
      by_cases hex : ∃ d, i + d < n ∧ ¬ K (i + d) ∧ ∃ a, going acts (i + d) = some a
      · obtain ⟨d, ⟨g₁, g₂, g₃⟩, hmin⟩ : ∃ d, (i + d < n ∧ ¬ K (i + d) ∧ ∃ a, going acts (i + d) = some a) ∧ ∀ d' < d, ¬ (i + d' < n ∧ ¬ K (i + d') ∧ ∃ a, going acts (i + d') = some a) := by
          obtain ⟨d, hd⟩ := hex
          induction d using Nat.strongRecOn with
          | ind d ihd =>
            by_cases hd' : ∃ d' < d, i + d' < n ∧ ¬ K (i + d') ∧ ∃ a, going acts (i + d') = some a
            · obtain ⟨d', hlt, hd'⟩ := hd'; exact ihd d' hlt hd'
            · exact ⟨d, hd, fun d' hlt h' => hd' ⟨d', hlt, h'⟩⟩
        refine ⟨i + d, Nat.le_add_right _ _, Nat.le_of_lt g₁, fun j hij hjx hne => Classical.byContradiction fun hK => ?_, .inr ⟨g₁, g₂, g₃⟩⟩
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
        exact hmin t (by omega) ⟨by omega, hK, Option.ne_none_iff_exists'.1 hne⟩
      · refine ⟨n, hin, Nat.le_refl _, fun j hij hjn hne => Classical.byContradiction fun hK => hex ?_, .inl rfl⟩
        obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hij
        exact ⟨t, hjn, hK, Option.ne_none_iff_exists'.1 hne⟩
    have ω : Omission cfg acts more K ⟨rA, rP, rF⟩ gA gP gF i x n := ⟨h₁, h₂, hcl, h₃, nA, nP, nF⟩
    have hker := ((h.arrives n).soundly hA hB).kernel
    rcases h₄ with rfl | ⟨hxn, hKx, a, hax⟩
    · exact ⟨_, _, _, (ω.start (B := B) hA hB h).displaced hker ω, (ω.start (B := B) hA hB h).like.twin.trees, (ω.start (B := B) hA hB h).housed⟩
    by_cases hC : (cfg x).st.S.C.length = 1
    · have hD := ω.frozen hA hB h hC hax hKx hxn
      refine ⟨_, _, _, hD, ?_, ?_⟩
      rotate_left
      · exact h.housed_past hA hB ω hC hax hKx hxn
      have h₀ := (ω.start (B := B) hA hB h).like.twin.trees.skip (h.widens (Nat.le_of_lt hxn))
      have e : (Survivors cfg K i n).place = (Survivors cfg K i x).place := funext fun p => propext ⟨fun hp => ((ω.same h ω.first (Nat.le_refl _)).2.2.2 p).2 ?_, fun hp => retained_mono (f := fun k => (cfg k).st.S.P.length) (Nat.le_of_lt hxn) hp⟩
      · rw [e]; exact h₀
      · exact Classical.byContradiction fun hge => by
          rcases hp with hp | ⟨j, g₁, g₂, g₃, g₄, g₅⟩
          · exact hge (Nat.lt_of_lt_of_le hp (h.widens ω.first).len)
          · by_cases hxj : x ≤ j
            · have := h.rest j (ω.halted hA hB h hC hax hKx j hxj g₂ g₃)
              replace g₅ : p < (cfg (j + 1)).st.S.P.length := g₅
              replace g₄ : (cfg j).st.S.P.length ≤ p := g₄
              rw [this] at g₅; omega
            · exact hge (Nat.lt_of_lt_of_le g₅ (h.widens (by omega)).len)
    have hCx : 2 ≤ (cfg x).st.S.C.length := by
      obtain ⟨q, hq⟩ := acting_control (h.step x a hax)
      have hv := (((h.arrives x).soundly hA hB).live a.ctx).1 (by rw [hq]; nofun)
      have : a.ctx < (cfg x).st.S.C.length := Classical.byContradiction fun hge => not_live_of_ge (Nat.le_of_not_lt hge) hv
      omega
    have key : ∀ k, x ≤ k → k ≤ n → ∃ σ, Shadow cfg acts more K P B ⟨rA, rP, rF⟩ gA gP gF i k σ := fun k hxk => by
      induction hxk with
      | refl => exact fun _ => ⟨_, ω.start hA hB h⟩
      | @step k hxk ihk =>
        intro hkn
        replace hxk : x ≤ k := hxk
        replace hkn : k < n := hkn
        obtain ⟨σ, hs⟩ := ihk (Nat.le_of_lt hkn)
        have hik := Nat.le_trans h₁ hxk
        have hCk := Nat.le_trans hCx (h.contexts hxk)
        cases hak : going acts k with
        | none => exact ⟨σ, hs.idle h ω hik hkn hak⟩
        | some b =>
          by_cases hK : K k
          · rcases step_shapes (h.step k b hak) with ⟨c, q, q', hq, hc, he⟩ | ⟨c, q, d, o, w, rfl, -⟩
            · exact hs.tau hA hB h ω hik hkn hCk hK hak hq hc he
            · refine hs.done hA hB hbl h ω hCx hxk hkn hK hak fun y a' dx ox lx nx hxy hyk hKy hay => ?_
              obtain ⟨φ', R, σ', hD', -, -⟩ := ih (k - y) (by omega) y k (fun j => Earlier (doer acts more) (annals cfg acts more) j k) rfl (Nat.le_of_lt hyk) fun j j' _ _ g₁ g₂ => g₁.trans g₂
              exact ⟨φ', R, σ', hD'.facing hA hB h hyk (Nat.le_trans hCx (h.contexts hxy)) hay hak fun he => hKy (hcl y k (Nat.le_trans h₁ hxy) hkn he hK)⟩
          · exact ⟨σ, hs.left hA hB h ω hik hkn hCk hK hak⟩
    obtain ⟨σ, hs⟩ := key n h₂ (Nat.le_refl _)
    exact ⟨_, _, _, hs.displaced hker ω, hs.like.twin.trees, hs.housed⟩

/-- **`Aim.Displaces`** (B1.5; B7.26–29; B8.4; P26), under the acceptance, the fragment, and the contract of the declared operations. -/
theorem displaces (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) : Aim.Displaces P := fun _ _ _ _ ht hr i n K hin hcl =>
  let ⟨φ, R, σ', h, _, _⟩ := (hr.unrolled hA.contract ht).displaces hA hB hbl _ i n K rfl hin hcl
  ⟨φ, R, σ', h⟩

end Ern.ControlFlow
