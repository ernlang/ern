import Ern.ControlFlow.Unrolled

/-!
# Two steps that the history does not order do not interfere (B7.22; B7.26–29; B8.4; S2 C35, C43–C46)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.22, B7.26–29 and B8.4. Where the steps that do not precede a step `k` are left out, from the entry of an earlier step `x` on, the requests of the two contexts are pending in one configuration. Both are legal there, so what one takes or changes is not what the other one reads.

* `Demand.Draws`: the leaves whose content or whose stored authority a request receives;
* `Facing`: the configuration where the two requests are pending, with what it has kept;
* `Facing.quiet`: the earlier step changes no ordinary leaf that the later one reads; `Facing.kept`: nor does it disturb what such a leaf stores.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-- The leaves whose content, or whose stored authority, the request receives (B1.4.2–8; S1 §63; S2 C5). -/
def Demand.Draws (S : SC) : Demand Θ → Nat → Prop
  | .readV _ p, l | .follow _ p _, l | .transfer _ p _ _, l => l ∈ region S p
  | .launch _ s vs, l => ∃ v ∈ boards S vs, l ∈ region (Placing S (s.at S.P.length)) v.1
  | _, _ => False

/-- The region of an existing place does not depend on the locals of a new frame (S1 §40; S2 C4). -/
theorem placing_old {S : SC} {ls : LocalShape} (hs : ShapeOK S.P.length ls.toShape) {p : Nat} (hp : p < S.P.length) : region (Placing S ls) p = region S p :=
  (show Extends S.P (Placing S ls).P from launch_extends (c := 0) (ps := []) (vs := []) hs).region_eq hp

theorem Demand.Draws.grasps {st : Shared} {d : Demand Θ} {l : Nat} (h : d.Draws st.S l) (hn : ¬ d.Launches) : d.Grasps st l .observe := by
  cases d with
  | readV | follow => exact ⟨h, .inl rfl⟩
  | transfer => exact .inl h
  | launch => exact absurd trivial hn
  | _ => exact h.elim

/-- The reference of a launched value is a place that the request names (B7.5). -/
theorem Demand.Alters.old {S S' : SC} (hx : Extends S.P S'.P) {d : Demand Θ} (hin : d.Inside (idsOf S)) {l : Nat} (hs : ∀ ps s vs, d = .launch ps s vs → ShapeOK S.P.length (s.at S.P.length).toShape ∧ ShapeOK S'.P.length (s.at S'.P.length).toShape) (h : d.Alters S l) : d.Alters S' l := by
  have reg : ∀ {p}, p < S.P.length → region S' p = region S p := fun hp => hx.region_eq hp
  have on : ∀ {p}, p < S.P.length → l ∈ region S p → l ∈ region S' p := fun hp h => by rw [reg hp]; exact h
  cases d with
  | write | store | cas => exact on hin.2 h
  | rmw => exact on hin.1.2 h
  | endV => exact on hin h
  | install => exact h
  | transfer => exact h.imp (on hin.1.2) (on hin.2.2)
  | launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := h
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h₁, h₂⟩ := hs ps s vs rfl
    have hp : u.2.1 < S.P.length := (hin.2 u hu).2
    refine ⟨(u.2.1, S'.P.length + u.2.2), List.mem_map_of_mem hu, ?_⟩
    rw [placing_old h₁ hp] at hl
    rw [placing_old h₂ (Nat.lt_of_lt_of_le hp hx.len), reg hp]; exact hl
  | _ => exact h.elim

section
variable {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)}

/-- **The configuration where the requests of the steps `x` and `k` are both pending** (B7.26–29; B8.4), from that before `x` without the steps that do not precede `k`. The context of `x` has its control, that of `k` has its own at the renaming near, on identities of the correspondence `R`. The places that existed before `x` are there, at the same number; and the context of `x` has lost no capability. -/
structure Facing (Γ : Judging Θ) (P : Program Θ Empty) (B : Bounds) (σx σk σ : Config (Ctl Θ Empty)) (a c : Nat) (dx d : Demand Θ) (φ : Relabel) (R : IdSet) : Prop where
  sound : Soundly Γ P B σ
  first : ∃ q, σx.Q a = some q ∧ σ.Q a = some q ∧ request P q = some (.core dx)
  second : ∃ q, σk.Q c = some q ∧ σ.Q c = some (q.over φ) ∧ request P (q.over φ) = some (.core (d.over φ))
  inside : d.Inside R
  extends_ : Extends σx.st.S.P σ.st.S.P
  fixed : ∀ p < σx.st.S.P.length, φ.place p = p
  regions : ∀ p, R.place p → region σ.st.S (φ.place p) = (region σk.st.S p).map φ.place
  rank : ∀ l, capRank (cap σx.st.S σx.st.L.reg a l) ≤ capRank (cap σ.st.S σ.st.L.reg a l)

/-- The renaming fixes the status of the entry (B5.9.1). -/
theorem epilogue_fixed (hA : Accepted Γ P) (hB : Fragment B P) {φ : Relabel} {S : SC} {n : Nat} (hs : P.scope.Le (idsOf S)) (hf : φ.Fixes (idsOf S) n) : (P.epilogue : Demand Θ).over φ = P.epilogue := by
  rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, ht, h⟩ <;> rw [h]
  · rfl
  · obtain ⟨h₁, h₂⟩ := hB.status t ht
    obtain ⟨h₃, h₄⟩ := hA.status t ht
    show Demand.transfer _ _ _ _ = _
    rw [hf.auth _ (hs.auth _ h₁), hf.auth _ (hs.auth _ h₂), hf.place _ (hs.place _ h₃), hf.place _ (hs.place _ h₄)]

/-- **Two steps of two contexts that the history does not order face each other** (B7.26–29; B8.4), where the replay of what precedes the second one is known. -/
theorem Displaced.facing (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {x k a c : Nat} {dx d : Demand Θ} {ox o : Obs} {lx l : List Label} {nx n : Option Nat} (hxk : x < k) (hC : 2 ≤ (cfg x).st.S.C.length)
    (hx : going acts x = some (.op a (.core dx) ox lx nx)) (hk : going acts k = some (.op c (.core d) o l n)) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) x k) {φ : Relabel} {R : IdSet} {σ : Config (Ctl Θ Empty)}
    (hD : Displaced P cfg acts more (fun j => Earlier (doer acts more) (annals cfg acts more) j k) x k φ R σ) : Facing Γ P B (cfg x) (cfg k) σ a c dx d φ R := by
  have wx := h.who x _ hx
  have wk := h.who k _ hk
  have hsx := (h.arrives x).soundly hA hB
  have hsk := (h.arrives k).soundly hA hB
  have hP := hA.contract
  obtain ⟨qx, hqx, hrx⟩ : ∃ q, (cfg x).Q a = some q ∧ request P q = some (.core dx) := by
    rcases step_shapes (h.step x _ hx) with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, q, _, _, _, e, hq, hr, -⟩ <;> cases e
    exact ⟨q, hq, hr⟩
  obtain ⟨q, hq, hr⟩ : ∃ q, (cfg k).Q c = some q ∧ request P q = some (.core d) := by
    rcases step_shapes (h.step k _ hk) with ⟨_, _, _, _, ⟨e, -⟩ | ⟨e, -⟩, -⟩ | ⟨_, q, _, _, _, e, hq, hr, -⟩ <;> cases e
    exact ⟨q, hq, hr⟩
  have away : ∀ j, x ≤ j → Earlier (doer acts more) (annals cfg acts more) j k → doer acts more j ≠ some a := fun j hj he wj => by
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact hn (.trans (.single (.own hj wx wj)) he)
    · exact hn he
  obtain ⟨-, hrc, he, hrk⟩ := hD.replay.foreign hP (h.arrives x) (c := a) fun j b hj hjk hK hb e => away j hj hK (e ▸ h.who j b hb)
  have hfix : φ.Fixes (idsOf (cfg x).st.S) (cfg x).st.S.nF := ⟨fun a ha => hD.fixed.1 a ha, fun p hp => hD.fixed.2.1 p hp, hD.fixed.2.2⟩
  have hsc := hsx.scope fun q hq => hsx.begun (by omega) hq
  have hle : (idsOf (cfg x).st.S).Le R := ⟨fun a ha => (hD.auth a).2 (.inl ha), fun p hp => (hD.place p).2 (.inl hp)⟩
  have hCk : (cfg x).st.S.C.length ≤ (cfg k).st.S.C.length := h.contexts (Nat.le_of_lt hxk)
  obtain ⟨hct, hin⟩ := hD.control c fun j hj hjk hw => by
    rcases hw with hw | ⟨c', ps, s, vs, o', st, st', hb, e⟩
    · exact .single (.own hjk hw wk)
    · subst e; exact .single (.created hjk hb wk)
  refine ⟨hrc.soundly hA hB, ⟨qx, hqx, ?_, hrx⟩, ⟨q, hq, by rw [hct, hq]; rfl, by rw [request_over (epilogue_fixed hA hB hsc hfix), hr]; rfl⟩, ?_, he, hD.fixed.2.1, hD.regions, hrk⟩
  · rw [← hqx]
    refine hD.still a fun j hj hjk hK => ⟨away j hj hK, ?_⟩
    rintro ⟨c', ps, s, vs, o', st, st', hb, e⟩
    obtain ⟨-, rfl, -⟩ := h.logged j _ _ _ _ _ hb
    have h₁ : (cfg x).st.S.Live a := (hsx.live a).1 (by rw [hqx]; nofun)
    have h₂ := h.contexts hj
    have h₃ : a < (cfg x).st.S.C.length := Classical.byContradiction fun hge => not_live_of_ge (Nat.le_of_not_lt hge) h₁
    omega
  · refine asks_inside (hin q hq) (hsk.begun (by omega) hq) (fun t ht => ?_) hr
    obtain ⟨h₁, h₂⟩ := hB.status t ht
    obtain ⟨h₃, h₄⟩ := hA.status t ht
    exact ⟨⟨hle.auth _ (hsc.auth _ h₁), hle.place _ (hsc.place _ h₃)⟩, hle.auth _ (hsc.auth _ h₂), hle.place _ (hsc.place _ h₄)⟩

namespace Facing
variable {σx σk σ : Config (Ctl Θ Empty)} {a c : Nat} {dx d : Demand Θ} {φ : Relabel} {R : IdSet}

/-- What the later step reads is what its request reads here. -/
theorem draws (h : Facing Γ P B σx σk σ a c dx d φ R) (hsk : ∀ ps s vs, d = .launch ps s vs → ShapeOK σk.st.S.P.length (s.at σk.st.S.P.length).toShape ∧ ∀ v ∈ vs, v.2.1 < σk.st.S.P.length) {l : Nat} (hl : d.Draws σk.st.S l) : (d.over φ).Draws σ.st.S (φ.place l) := by
  have on : ∀ {p}, R.place p → l ∈ region σk.st.S p → φ.place l ∈ region σ.st.S (φ.place p) := fun hp h' => by rw [h.regions _ hp]; exact List.mem_map_of_mem h'
  have hin := h.inside
  cases d with
  | readV | follow => exact on hin.2 hl
  | transfer => exact on hin.1.2 hl
  | launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := hl
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h₁, h₂⟩ := hsk ps s vs rfl
    rw [placing_old h₁ (h₂ u hu)] at hl
    obtain ⟨q, -, hq, hr⟩ := h.second
    have hlg := (h.sound.legal c _ _ hq hr).1.1
    have hsh : ShapeOK σ.st.S.P.length (s.at σ.st.S.P.length).toShape := (LaunchPre.loaded hlg).locals
    have hR := (hin.2 u hu).2
    have hm := on hR hl
    have hlt : φ.place u.2.1 < σ.st.S.P.length := Nat.lt_of_le_of_lt (Frames.partOf_le (mem_footprint.1 hm).2.2) (mem_footprint.1 hm).1
    refine ⟨(φ.place u.2.1, σ.st.S.P.length + u.2.2), List.mem_map.2 ⟨_, List.mem_map_of_mem hu, rfl⟩, ?_⟩
    rw [placing_old hsh hlt]; exact hm
  | _ => exact hl.elim

/-- **The earlier step changes no ordinary leaf that the later one reads** (B7.22; B7.26–29; S2 C35, C43–C46). -/
theorem quiet (h : Facing Γ P B σx σk σ a c dx d φ R) (hac : a ≠ c) (hdx : dx.Inside (idsOf σx.st.S)) (hold : ∀ l, dx.Alters σx.st.S l → l < σx.st.S.P.length)
    (hsx : ∀ ps s vs, dx = .launch ps s vs → ShapeOK σx.st.S.P.length (s.at σx.st.S.P.length).toShape) (hsk : ∀ ps s vs, d = .launch ps s vs → ShapeOK σk.st.S.P.length (s.at σk.st.S.P.length).toShape ∧ ∀ v ∈ vs, v.2.1 < σk.st.S.P.length)
    (hone : dx.Launches → ¬ d.Launches) {l : Nat} (ho : Ordinary Θ l) (hl : d.Draws σk.st.S l) : ¬ dx.Alters σx.st.S l := by
  intro hal
  obtain ⟨q₁, -, hq₁, hr₁⟩ := h.first
  obtain ⟨q₂, -, hq₂, hr₂⟩ := h.second
  obtain ⟨hl₁, hf₁⟩ := h.sound.legal a _ _ hq₁ hr₁
  obtain ⟨hl₂, hf₂⟩ := h.sound.legal c _ _ hq₂ hr₂
  have hd := h.draws hsk hl
  rw [h.fixed l (hold l hal)] at hd
  have hal' : dx.Alters σ.st.S l := hal.old h.extends_ hdx fun ps s vs e => ⟨hsx ps s vs e, by subst e; exact (LaunchPre.loaded hl₁.1).locals⟩
  by_cases hlx : (d.over φ).Launches
  · -- the creation takes nothing of what the other context can reach
    have hnl : ¬ dx.Launches := fun h' => hone h' (by cases d <;> first | exact hlx | exact trivial)
    have hcap := grasps_cap h.sound.kernel h.sound.content.heldAtLeaf hl₁ hf₁ (hal'.grasps (fun a b p e => by subst e; exact ⟨hl₁.1.leaf, hl₁.1.usable.lt⟩) hnl)
    have hne : cap σ.st.S σ.st.L.reg a l ≠ none := fun e => by rw [e] at hcap; exact hcap
    cases hdo : d.over φ with
    | launch ps s vs =>
      rw [hdo] at hd hl₂
      obtain ⟨v, hv, hm⟩ := hd
      exact launch_excludes h.sound.kernel hl₂.1 hac hne v hv hm
    | _ => rw [hdo] at hlx; exact hlx
  · have hcap := grasps_cap h.sound.kernel h.sound.content.heldAtLeaf hl₂ hf₂ (hd.grasps hlx)
    exact h.sound.apart hq₁ hr₁ (Ne.symm hac) (fun e => by rw [e] at hcap; exact hcap) ho hal'

/-- **Nor does it disturb what a leaf stores, whatever its class is, that the later one reads or takes** (B6.3.5; B7.22; S2 C43–C46). -/
theorem kept (h : Facing Γ P B σx σk σ a c dx d φ R) (hac : a ≠ c) (hdx : dx.Inside (idsOf σx.st.S)) (hsound : Soundly Γ P B σx) (hold : ∀ l, dx.Alters σx.st.S l → l < σx.st.S.P.length)
    (hsx : ∀ ps s vs, dx = .launch ps s vs → ShapeOK σx.st.S.P.length (s.at σx.st.S.P.length).toShape) (hsk : ∀ ps s vs, d = .launch ps s vs → ShapeOK σk.st.S.P.length (s.at σk.st.S.P.length).toShape ∧ ∀ v ∈ vs, v.2.1 < σk.st.S.P.length)
    (hone : dx.Launches → ¬ d.Launches) {l : Nat} (hl : d.Draws σk.st.S l) : ¬ dx.Disturbs σx.st.S l := by
  intro hdist
  obtain ⟨q₁, hq₀, hq₁, hr₁⟩ := h.first
  obtain ⟨q₂, -, hq₂, hr₂⟩ := h.second
  obtain ⟨hl₁, hf₁⟩ := h.sound.legal a _ _ hq₁ hr₁
  obtain ⟨hl₂, hf₂⟩ := h.sound.legal c _ _ hq₂ hr₂
  have hd := h.draws hsk hl
  -- the leaf existed before the earlier step, and its context has a capability there, exclusive but for a creation
  have hmod : l < σx.st.S.P.length ∧ (dx.Launches ∧ dx.Alters σ.st.S l ∨ Access.Allows (cap σ.st.S σ.st.L.reg a l) .modify) := by
    rcases hdist with ht | ⟨x, hfr, hx⟩
    · refine ⟨hold l ht.alters, ?_⟩
      have hal := ht.alters.old h.extends_ hdx fun ps s vs e => ⟨hsx ps s vs e, by subst e; exact (LaunchPre.loaded hl₁.1).locals⟩
      by_cases hnl : dx.Launches
      · exact .inl ⟨hnl, hal⟩
      · refine .inr (grasps_cap h.sound.kernel h.sound.content.heldAtLeaf hl₁ hf₁ ?_)
        cases dx with
        | transfer | endV => exact hal
        | launch => exact absurd trivial hnl
        | _ => exact ht.elim
    · have hlf := mem_footprint.1 (hx.leaf hsound.kernel.1.1.2 hsound.content.heldAtLeaf)
      refine ⟨hlf.1, .inr ?_⟩
      obtain ⟨hl₀, hf₀⟩ := hsound.legal a _ _ hq₀ hr₁
      have hcap₀ : Access.Allows (cap σx.st.S σx.st.L.reg a l) .modify := by
        refine grasps_cap hsound.kernel hsound.content.heldAtLeaf hl₀ hf₀ ?_
        cases dx with
        | release y => cases hfr; exact hx
        | mutex op => cases op with
          | unlock m g => cases hfr; exact .inl hx
          | _ => exact hfr.elim
        | _ => exact hfr.elim
      have hrk := h.rank l
      cases hc : cap σx.st.S σx.st.L.reg a l with
      | none => rw [hc] at hcap₀; exact hcap₀.elim
      | some m =>
        rw [hc] at hcap₀ hrk
        cases m with
        | observe => exact absurd hcap₀ (by decide)
        | modify =>
          cases hc' : cap σ.st.S σ.st.L.reg a l with
          | none => rw [hc'] at hrk; exact absurd hrk (by decide)
          | some m' => rw [hc'] at hrk; cases m' <;> first | exact absurd hrk (by decide) | exact .inr rfl
  rw [h.fixed l hmod.1] at hd
  by_cases hlx : (d.over φ).Launches
  · -- the later one is a creation: it takes nothing of what the other context can reach
    have hnl : ¬ dx.Launches := fun h' => hone h' (by cases d <;> first | exact hlx | exact trivial)
    have hne : cap σ.st.S σ.st.L.reg a l ≠ none := fun e => by have := hmod.2.resolve_left fun h => hnl h.1; rw [e] at this; exact this
    cases hdo : d.over φ with
    | launch ps s vs =>
      rw [hdo] at hd hl₂
      obtain ⟨v, hv, hm⟩ := hd
      exact launch_excludes h.sound.kernel hl₂.1 hac hne v hv hm
    | _ => rw [hdo] at hlx; exact hlx
  · have hcap := grasps_cap h.sound.kernel h.sound.content.heldAtLeaf hl₂ hf₂ (hd.grasps hlx)
    have hne : cap σ.st.S σ.st.L.reg c l ≠ none := fun e => by rw [e] at hcap; exact hcap
    rcases hmod.2 with ⟨hnl, hal⟩ | hmo
    · cases dx with
      | launch ps s vs => obtain ⟨v, hv, hm⟩ := hal; exact launch_excludes h.sound.kernel hl₁.1 (Ne.symm hac) hne v hv hm
      | _ => exact hnl
    · refine no_rival h.sound.kernel h.sound.confined hac (l := l) ⟨fun e => by rw [e] at hmo; exact hmo, hne, .inl ?_⟩
      cases hc : cap σ.st.S σ.st.L.reg a l with
      | none => rw [hc] at hmo; exact hmo.elim
      | some m => rw [hc] at hmo; cases m <;> first | rfl | exact absurd hmo (by decide)

end Facing

end

end Ern.ControlFlow
