import Ern.ControlFlow.Renaming

/-!
# The construction of a created context, before its publication (B7.4; B7.5; B7.7–8; B8.3; OB-C09)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.4, B7.5, B7.7–8, B8.3. A realization creates the frame, copies each value into it, then publishes. The other contexts step in between.

* `Consigned`: the state of the creator once its protocol is over: what it yields and what it transfers; `consigned_foreign`: a step of another context keeps it, with the contents of the sources;
* `Nursery`: what the private side has physically written, leaf by leaf; `Raising`: its steps, silent for the public state, with those of the others in between;
* `raising_kept`: whatever the interleaving, the public state is the one that the others have made; no source is consumed; each private leaf has the content that its source still has;
* `raising_publishes`: the publication is a single legal C5 in the public state that is reached, which gives to the new frame what the private side has written, at the renamed places.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- The place `p` is a part of a root that the frame `f` owns itself (S1 §40, §41). -/
def AtHome (S : SC) (f p : Nat) : Prop := ∃ (r : Nat) (pl : Place), partOf S.P p r ∧ S.P[r]? = some pl ∧ pl.owner = .frame f

/-- **The creator has finished its protocol and is ready for its C4 or C5** (B7.3, steps 1 to 3; B7.4). Each yielded authority is a reservation that it has kept, or a fresh O1 from a provider that is not yielded; it covers no leaf of a source. Each value is in the storage of the frame, moves alone, is ordinary, and a provider of the frame has its own mode on it. -/
structure Consigned (Θ : Contracts) (st : Shared) (c f : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (got : List (Nat × Nat × Mode)) : Prop where
  quiet : Lockless Θ st vs
  top : (st.S.view c).top = f
  casting : Casting st c f [] [] kept got
  yields : ∀ p ∈ ps, (∃ x ∈ kept, x.1 = p ∧ ∀ v ∈ vs, ∀ l ∈ region st.S x.2, l ∉ region st.S v.2.1) ∨
    ∃ x ∈ got, x.1 = p ∧ (∃ o, o ∉ ps ∧ (∀ y, st.S.A[p]? = some y → y.origin = some o) ∧ Swayed st.S c f [p] o x.2.1) ∧ ∀ v ∈ vs, ∀ l ∈ region st.S x.2.1, l ∉ region st.S v.2.1
  values : ∀ v ∈ vs, Cargo Θ.ks.toK st.S v.2.1 ∧ (∃ a, Swayed st.S c f [] a v.2.1) ∧ AtHome st.S f v.2.1 ∧ ∀ l ∈ region st.S v.2.1, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized
  shapes : ∀ v ∈ vs, SameShape (spawnCreate st.S c (s.at st.S.P.length)).P v.2.1 (st.S.P.length + v.2.2)
  apart : vs.Pairwise fun v w => ¬ overlap st.S.P w.2.1 v.2.1

/-- What the declarations of the launched function and of the types give, at whatever numbers (B1.4.6; S1 §40, §72; S2 C5.2): a well-formed local shape, distinct root destinations, and for each value leaves of the same type and class. -/
structure Billed (Θ : Contracts) (P : List Place) (c : Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) : Prop where
  locals : ∀ n, ShapeOK n (s.at n).toShape
  roots : ∀ n, ∀ v ∈ vs, v.2.2 ∈ rootIdx (s.at n).toShape
  distinct : (vs.map (·.2.2)).Nodup
  types : ∀ S : SC, Extends P S.P → ∀ v ∈ vs, HXfer Θ (spawnCreate S c (s.at S.P.length)).P v.2.1 (S.P.length + v.2.2)

section
variable {st st' : Shared} {a c f : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {kept : List (Nat × Nat)} {got : List (Nat × Nat × Mode)}

theorem Swayed.master {S : SC} {p : Nat} (h : Swayed S c f [] a p) : Master S f a p := ⟨h.get, fun l hl j z hz za hj hlz => absurd (h.clear l hl j z hz za hj hlz) List.not_mem_nil⟩

/-- A provider with its own mode gives its context a capability on each leaf of its place (S2 C43). -/
theorem Master.capable {S : SC} {p : Nat} (h : Master S f a p) (hf : f ∈ S.stk c) : ∀ l ∈ region S p, cap S [] c l ≠ none := fun l hl => by
  obtain ⟨y, hy, ya, ym, yh, -⟩ := h.get
  have := cap_of (reg := []) (l := l) (m := .modify) (.base (c := c) (fun _ h => by cases h) hy ya (by rw [ym]; exact Mode.le_refl _) yh hf) (by rw [h.effective l hl]; exact Mode.le_refl _)
  intro e; rw [e] at this; exact this

/-- The storage that a frame owns itself stays its own (S1 §63, effect; S2 C4, C5): the owner of such a root never changes. -/
theorem atHome_step (hs : Succ a d st o w st') {p : Nat} (h : AtHome st.S f p) : AtHome st'.S f p := by
  obtain ⟨r, pl, hr, hpl, ho⟩ := h
  refine ⟨r, pl, ((succ_extends hs).partOf hr.1).2 hr, ?_, ho⟩
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hlt := lt_of_getElem? hpl
  have same : st'.S.P = st.S.P → st'.S.P[r]? = some pl := fun e => by rw [e]; exact hpl
  have grown : ∀ {hd : Holder} {ls : List (Option Nat × Option Nat × Nat)}, (shapeP st.S.P hd ls)[r]? = some pl := by
    intro hd ls; unfold shapeP; rw [List.getElem?_append_left hlt]; exact hpl
  cases d with
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | release => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
  | install => exact same (by rw [hS]; show (storeEff _ _ _).P = _; unfold storeEff; split <;> rfl)
  | transfer b src b' dst =>
    rw [hS]
    show (transferEff (st.S.view a) src dst).P[r]? = _
    rw [transfer_P_get, show (st.S.view a).P[r]? = _ from hpl]; simp [ho, heldIn]
  | alloc | bootEnter | enter => rw [hS]; exact grown
  | launch ps s vs => rw [hS]; exact (launch_owned hpl ho).1
  | mutex op =>
    cases op with
    | acquire => exact same (by rw [hS]; simp only [effS]; split <;> rfl)
    | unlock m g => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl)
    | _ => exact same (by rw [hS]; rfl)
  | _ => exact same (by rw [hS]; rfl)

/-- The shapes of the values and of their destinations agree wherever the new frame is placed (S1 §63.2; B7.6). -/
theorem shapes_step {P : List Place} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hc : st.S.stk c ≠ []) (hc' : st'.S.stk c ≠ []) (hB : Billed Θ P c s vs) {v : Nat × Nat × Nat} (hv : v ∈ vs) (hp : v.2.1 < st.S.P.length)
    (h : SameShape (spawnCreate st.S c (s.at st.S.P.length)).P v.2.1 (st.S.P.length + v.2.2)) : SameShape (spawnCreate st'.S c (s.at st'.S.P.length)).P v.2.1 (st'.S.P.length + v.2.2) := by
  have base : ∀ {T : SC}, KInvCA T → T.stk c ≠ [] → WF3 (spawnCreate T c (s.at T.P.length)).flat := fun {T} hT hl =>
    (underway_start (vs := []) hT hl (hB.locals _) nofun .nil).kernel.1.1.2
  have hR := frame_renames (a := c) (s := s) (succ_extends hs) (base hk hc) (base hk' hc')
  have hlen : (spawnCreate st.S c (s.at st.S.P.length)).P.length = st.S.P.length + s.length := by
    show (shapeP st.S.P _ (s.at st.S.P.length).toShape).length = _
    simp [shapeP, LocalShape.toShape, UnitShape.at]
  have hq : v.2.2 < s.length := by
    have := List.mem_range.1 (List.mem_filter.1 (hB.roots 0 v hv)).1
    simpa [LocalShape.toShape, UnitShape.at] using this
  have := hR.sameShape (fun h => ((base hk' hc').parent_lt h).1) (by rw [hlen]; omega) (by rw [hlen]; omega) h
  rwa [shifted_old hp, shifted_new] at this

/-- With reservations in `Observe` below it only, a provider still gives a capability on each leaf of its place (S1 §43; S2 C43). -/
theorem Swayed.capable {S : SC} {p : Nat} {R : List Nat} (h : Swayed S c f R a p) (hf : f ∈ S.stk c) (hR : ∀ r ∈ R, ∀ z, S.A[r]? = some z → z.active = true → z.mode = .observe) : ∀ l ∈ region S p, cap S [] c l ≠ none := fun l hl => by
  obtain ⟨y, hy, ya, ym, yh, hc⟩ := h.get
  have hx : Access.Allows (Access.effective S.flat a l) .observe := by
    rw [effective_eq (s := S.flat) hy ya (hc l hl), ym]
    have : ∀ m ∈ descModes S.flat a l, m = .observe := fun m hm => by
      unfold descModes at hm
      obtain ⟨j, -, hj⟩ := List.mem_filterMap.1 hm
      cases hz : S.flat.A[j]? with
      | none => rw [hz] at hj; cases hj
      | some z =>
        rw [hz] at hj; dsimp only at hj
        by_cases hj' : z.active = true ∧ l ∈ z.footprint ∧ a ∈ S.flat.ancs j
        · rw [ite_eq_left hj'] at hj; cases hj
          exact hR j (h.clear l hl j z hz hj'.1 hj'.2.2 hj'.2.1) z hz hj'.1
        · rw [ite_eq_right hj'] at hj; cases hj
    unfold effOf
    split
    · show Mode.le _ _; decide
    · split
      · next hm => exact absurd (this _ (by simpa using hm)) (by decide)
      · exact Mode.le_refl _
  have := cap_of (reg := []) (l := l) (m := .observe) (.base (c := c) (fun _ h => by cases h) hy ya (by rw [ym]; decide) yh hf) hx
  intro e; rw [e] at this; exact this

/-- **A step of another context keeps a source of the creation** (B7.2.5; B7.4), with its provider, its storage and its content, at any position of the protocol: `R` are the reservations that are still there. -/
theorem value_foreign {b p : Nat} {R : List Nat} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hL : st.L = ⟨[], []⟩) (hL' : st'.L = ⟨[], []⟩) (hs : Succ a d st o w st') (hac : a ≠ c) (hcf : ConfinedOnce Θ.ks st) (hf : f ∈ st.S.stk c) (hf' : f ∈ st'.S.stk c)
    (h₁ : Cargo Θ.ks.toK st.S p) (h₂ : Swayed st.S c f R b p) (hR : ∀ r ∈ R, ∃ z, st.S.A[r]? = some z ∧ z.holder = .frame f ∧ z.mode = .observe) (h₃ : AtHome st.S f p) (h₄ : ∀ l ∈ region st.S p, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized) :
    Cargo Θ.ks.toK st'.S p ∧ Swayed st'.S c f R b p ∧ AtHome st'.S f p ∧ (∀ l ∈ region st'.S p, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized) ∧ region st'.S p = region st.S p ∧ ∀ l ∈ region st.S p, st'.V l = st.V l := by
  have he := succ_extends hs
  have hr : region st'.S p = region st.S p := he.region_eq h₁.usable.lt
  have h₂' := swayed_foreign hk hk' hs hac h₂ hf fun r hr z hz => by obtain ⟨y, hy, h₁, -⟩ := hR r hr; cases hz.symm.trans hy; exact h₁
  have hc := h₂.capable hf fun r hr z hz _ => by obtain ⟨y, hy, -, h₁⟩ := hR r hr; cases hz.symm.trans hy; exact h₁
  -- if a reservation is still there, its mode is the same
  have hR' : ∀ r ∈ R, ∀ z, st'.S.A[r]? = some z → z.active = true → z.mode = .observe := fun r hr z hz za => by
    obtain ⟨y, hy, -, h₁⟩ := hR r hr
    rw [(succ_auth hs hy hz za).mode]; exact h₁
  have hc' : ∀ l ∈ region st'.S p, cap st'.S [] c l ≠ none := h₂'.capable hf' hR'
  refine ⟨cargo_foreign hk hk' hs hac h₁ hcf (fun l hl => (h₄ l hl).1) (by rw [hL]; exact hc) ?_, h₂', atHome_step hs h₃, by rw [hr]; exact h₄, hr, fun l hl => ?_⟩
  · obtain ⟨l, hl⟩ := exists_mem_footprint (s := st'.S.flat) hk'.1.1.2 _ p (Nat.lt_succ_self _) (Nat.lt_of_lt_of_le h₁.usable.lt he.len)
    exact ⟨l, hl, by rw [hL']; exact hc' l hl⟩
  · exact (foreign_leaf hk hk' hs hcf (Ne.symm hac) (by rw [hL]; exact hc l hl) (by rw [hL']; exact hc' l (by rw [hr]; exact hl)) (h₄ l hl).1).2.2

/-- **A step of another context keeps the origin of what the protocol has acquired** (S1 §41, §73.4; B7.4): the provider is still there, with its own mode below the acquired authority only. -/
theorem origin_foreign {b t p : Nat} {m : Mode} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : a ≠ c) (hf : f ∈ st.S.stk c) (ha : Acquired st.S f t p m) (ha' : Acquired st'.S f t p m) (h₂ : ∀ y, st.S.A[t]? = some y → y.origin = some b) (h₃ : Swayed st.S c f [t] b p) :
    (∀ y, st'.S.A[t]? = some y → y.origin = some b) ∧ Swayed st'.S c f [t] b p := by
  obtain ⟨_, ⟨y, hy, -, -, yh, -⟩, -⟩ := ha.held
  obtain ⟨_, ⟨y', hy', ya', -⟩, -⟩ := ha'.held
  have h₃' := swayed_foreign hk hk' hs hac h₃ hf fun r hr z hz => by cases List.mem_singleton.1 hr; cases hz.symm.trans hy; exact yh
  refine ⟨fun z hz => ?_, h₃'⟩
  cases hz.symm.trans hy'
  obtain ⟨u, hu, ua, -⟩ := h₃'.get
  rw [succ_origin hk hk' hs hy hz ya']
  have hanc : st.S.flat.ancs t = b :: st.S.flat.ancs b := by
    have ho := h₂ y hy
    exact chain_cons (by simp [S3.org, show st.S.flat.A[t]? = some y from hy, ho]) (hk.1.1.2.origins t y b hy ho)
  rw [hanc, List.find?_cons, show decide (st'.S.flat.Active b) = true from decide_eq_true ⟨u, hu, ua⟩]

/-- **A step of another context keeps the creator ready** (B7.2.5; B7.4), and the content of each source. The interference that is excluded is an O5 on what the protocol has reserved, and a second capability on a `Confined` leaf. -/
theorem consigned_foreign (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hL' : Lockless Θ st' vs) (hs : Succ a d st o w st') (hac : a ≠ c) (hcf : ConfinedOnce Θ.ks st) (hP4 : ∀ b q x, d = .depend b q x → x ∉ kept.map (·.1) ++ got.map (·.1))
    (hB : Billed Θ st.S.P c s vs) (h : Consigned Θ st c f ps s vs kept got) : Consigned Θ st' c f ps s vs kept got ∧ ∀ v ∈ vs, region st'.S v.2.1 = region st.S v.2.1 ∧ ∀ l ∈ region st.S v.2.1, st'.V l = st.V l := by
  have hL := h.quiet
  have hf := h.casting.frame
  have hC := casting_foreign hk hk' hs hac (by simpa using hP4) h.casting
  have he := succ_extends hs
  have hreg : ∀ {p}, p < st.S.P.length → region st'.S p = region st.S p := fun hp => he.region_eq hp
  have key : ∀ v ∈ vs, (Cargo Θ.ks.toK st'.S v.2.1 ∧ (∃ a, Swayed st'.S c f [] a v.2.1) ∧ AtHome st'.S f v.2.1 ∧ ∀ l ∈ region st'.S v.2.1, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized) ∧ region st'.S v.2.1 = region st.S v.2.1 ∧ ∀ l ∈ region st.S v.2.1, st'.V l = st.V l := fun v hv => by
    obtain ⟨h₁, ⟨b, h₂⟩, h₃, h₄⟩ := h.values v hv
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := value_foreign hk hk' (hL.empty hv) (hL'.empty hv) hs hac hcf hf hC.frame h₁ h₂ nofun h₃ h₄
    exact ⟨⟨g₁, ⟨b, g₂⟩, g₃, g₄⟩, g₅⟩
  have hlt : ∀ v ∈ vs, v.2.1 < st.S.P.length := fun v hv => (h.values v hv).1.usable.lt
  refine ⟨⟨hL', (top_same (foreign_stack hk hs (Ne.symm hac) (List.ne_nil_of_mem hf)) hf).trans h.top, hC, fun p hp => ?_, fun v hv => (key v hv).1, fun v hv => ?_, ?_⟩, fun v hv => (key v hv).2⟩
  · rcases h.yields p hp with ⟨x, hx, h₁, h₂⟩ | ⟨x, hx, h₁, ⟨b, hb, h₂, h₃⟩, h₄⟩
    · refine .inl ⟨x, hx, h₁, fun v hv l hl => ?_⟩
      rw [hreg (h.casting.yields x hx).place] at hl
      rw [(key v hv).2.1]; exact h₂ v hv l hl
    · obtain ⟨g₁, g₂⟩ := origin_foreign hk hk' hs hac hf (h.casting.acquired x hx) (hC.acquired x hx) (by rw [h₁]; exact h₂) (by rw [h₁]; exact h₃)
      rw [h₁] at g₁ g₂
      refine .inr ⟨x, hx, h₁, ⟨b, hb, g₁, g₂⟩, fun v hv l hl => ?_⟩
      rw [hreg (h.casting.acquired x hx).place] at hl
      rw [(key v hv).2.1]; exact h₄ v hv l hl
  · exact shapes_step hk hk' hs (List.ne_nil_of_mem hf) (List.ne_nil_of_mem hC.frame) hB hv (hlt v hv) (h.shapes v hv)
  · exact h.apart.imp_of_mem fun {v w} hv hw h' ⟨l, h₁, h₂⟩ => h' ⟨l, by have : l ∈ region st'.S w.2.1 := h₁; rwa [(key w hw).2.1] at this, by have : l ∈ region st'.S v.2.1 := h₂; rwa [(key v hv).2.1] at this⟩

/-- **The creation is legal where the creator is ready** (B7.3, step 4; B7.4; S2 C4, C5). -/
theorem Consigned.legal (hk : KInvCA st.S) (hB : Billed Θ st.S.P c s vs) (h : Consigned Θ st c f ps s vs kept got) : Legal c (.launch ps s vs : Demand Θ) st := by
  have hy : ∀ p ∈ ps, (∃ x ∈ kept, x.1 = p ∧ ∀ v ∈ vs, ∀ l ∈ region st.S x.2, l ∉ region st.S v.2.1) ∨
      ∃ x ∈ got, x.1 = p ∧ (∀ y o, st.S.A[p]? = some y → y.origin = some o → o ∉ ps ∧ ∃ z g, st.S.A[o]? = some z ∧ z.holder = .frame g) ∧ ∀ v ∈ vs, ∀ l ∈ region st.S x.2.1, l ∉ region st.S v.2.1 := fun p hp => (h.yields p hp).imp id fun ⟨x, hx, h₁, ⟨b, hb, h₂, h₃⟩, h₄⟩ =>
    ⟨x, hx, h₁, (fun y o hy ho => by
      cases (h₂ y hy).symm.trans ho
      obtain ⟨z, hz, -, -, zh, -⟩ := h₃.get
      exact ⟨hb, z, f, hz, zh⟩), h₄⟩
  refine casting_creates hk h.quiet h.top h.casting hy (hB.locals _) (hB.roots _) hB.distinct (fun v hv => ?_) h.apart (fun v hv => ?_) (fun v hv l hl => ((h.values v hv).2.2.2 l hl).2)
  · obtain ⟨h₁, ⟨a, h₂⟩, ⟨r, pl, hr, hpl, ho⟩, -⟩ := h.values v hv
    refine ⟨h₁, ⟨a, h₂.master⟩, h.shapes v hv, f, ?_, SC.mem_frames_of h.casting.frame, .inl rfl⟩
    rw [part_frame hk.1.1.2 hr, owner_frame hpl, ho]; rfl
  · obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.1 hv
    exact hB.types _ (.refl _) v₀ hv₀

end

/-! ## The private side (B7.7; B8.3) -/

/-- **What a construction has written before its publication** (B7.7; B8.3, C5 divisible): `begun` says that the private frame is born; each entry is a copy into the private frame: the pair of the C5, the leaf of the source, and the content that was read there. The private leaf is named by the pair and by this leaf, which its number in the published frame will reconcile (`frame_renames`). -/
structure Nursery where
  begun : Bool := false
  wrote : List ((Nat × Nat × Nat) × Nat × Option Nat) := []

/-- What the context that builds does, or what another context does meanwhile. -/
inductive Venture (Θ : Contracts) where
  | create
  | copy (v : Nat × Nat × Nat) (l : Nat)
  | other (a : Nat) (d : Demand Θ)

/-- **One step while the context `c` builds its C5** (B7.7; B7.8; B8.3): the private steps leave the public state as it is, and write physically in the private frame only; the steps of the others are the steps of the machine. `Q` is what the others respect. -/
inductive Raising (Q : Shared → Nat → Demand Θ → Shared → Prop) (c : Nat) (vs : List (Nat × Nat × Nat)) : Shared × Nursery → Venture Θ → Shared × Nursery → Prop
  | create (st : Shared) (n : Nursery) : n.begun = false → Raising Q c vs (st, n) .create (st, { n with begun := true })
  | copy (st : Shared) (n : Nursery) (v : Nat × Nat × Nat) (l : Nat) : n.begun = true → v ∈ vs → l ∈ region st.S v.2.1 → Raising Q c vs (st, n) (.copy v l) (st, { n with wrote := (v, l, st.V l) :: n.wrote })
  | other (st st' : Shared) (n : Nursery) (a : Nat) (d : Demand Θ) (o : Obs) (w : Edge × Option LVal) : a ≠ c → Succ a d st o w st' → Q st a d st' → Raising Q c vs (st, n) (.other a d) (st', n)

/-- The steps of a construction, from its start: a prefix, that the program can cut (B8.3). -/
inductive Raised (Q : Shared → Nat → Demand Θ → Shared → Prop) (c : Nat) (vs : List (Nat × Nat × Nat)) : Shared × Nursery → List (Venture Θ) → Shared × Nursery → Prop
  | nil (σ : Shared × Nursery) : Raised Q c vs σ [] σ
  | snoc {σ σ' σ'' : Shared × Nursery} {h : List (Venture Θ)} {e : Venture Θ} : Raised Q c vs σ h σ' → Raising Q c vs σ' e σ'' → Raised Q c vs σ (h ++ [e]) σ''

/-- What the others respect while a construction runs: no O5 on what the protocol has reserved (B7.2.5), at most one context with a capability on each `Confined` leaf (B7.22), and no lock is registered if a value is transferred. An accepted program gives these three facts at each of its prefixes. -/
def Tactful (Θ : Contracts) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (got : List (Nat × Nat × Mode)) (st : Shared) (_a : Nat) (d : Demand Θ) (st' : Shared) : Prop :=
  ConfinedOnce Θ.ks st ∧ Lockless Θ st' vs ∧ ∀ b q x, d = .depend b q x → x ∉ kept.map (·.1) ++ got.map (·.1)

/-- What the private side has written is what the sources still have: the copies are faithful until the publication. -/
def Verbatim (vs : List (Nat × Nat × Nat)) (σ : Shared × Nursery) : Prop := ∀ e ∈ σ.2.wrote, e.1 ∈ vs ∧ e.2.1 ∈ region σ.1.S e.1.2.1 ∧ σ.1.V e.2.1 = e.2.2

section
variable {c f : Nat} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {kept : List (Nat × Nat)} {got : List (Nat × Nat × Mode)} {σ σ' : Shared × Nursery}

/-- **The relation between the private side and the public state goes through every interleaving** (OB-C09; B8.3): the creator stays ready, no source is consumed, and the copies stay faithful. -/
theorem raising_kept (hB : Billed Θ σ.1.S.P c s vs) {h : List (Venture Θ)} (hdd : DDSound Θ.ks.toK) (hr : Raised (Tactful Θ vs kept got) c vs σ h σ') (hk : KInvCA σ.1.S) (hC : Consigned Θ σ.1 c f ps s vs kept got) (hF : Verbatim vs σ) :
    KInvCA σ'.1.S ∧ Consigned Θ σ'.1 c f ps s vs kept got ∧ Verbatim vs σ' ∧ Extends σ.1.S.P σ'.1.S.P := by
  induction hr with
  | nil => exact ⟨hk, hC, hF, .refl _⟩
  | snoc _ hs ih =>
    obtain ⟨hk₁, hC₁, hF₁, he⟩ := ih
    cases hs with
    | create st n hn => exact ⟨hk₁, hC₁, hF₁, he⟩
    | copy st n v l hn hv hl =>
      refine ⟨hk₁, hC₁, fun e he' => ?_, he⟩
      rcases List.mem_cons.1 he' with rfl | he'
      · exact ⟨hv, hl, rfl⟩
      · exact hF₁ e he'
    | other st st' n a d o w hac hs hQ =>
      obtain ⟨hcf, hL, hP⟩ := hQ
      have hk₂ : KInvCA st'.S := lrun_kInvCA hdd (succ_trace hs).restricted.run hk₁
      obtain ⟨h₁, h₂⟩ := consigned_foreign hk₁ hk₂ hL hs hac hcf hP ⟨hB.locals, hB.roots, hB.distinct, fun U hU => hB.types U (he.trans hU)⟩ hC₁
      refine ⟨hk₂, h₁, fun e he' => ?_, he.trans (succ_extends hs)⟩
      obtain ⟨g₁, g₂, g₃⟩ := hF₁ e he'
      obtain ⟨k₁, k₂⟩ := h₂ _ g₁
      exact ⟨g₁, by rw [k₁]; exact g₂, (k₂ _ g₂).trans g₃⟩

/-- The step of the machine that a stage of a construction is, if it is one: only those of the others are. -/
def Venture.public? : Venture Θ → Option (Nat × Demand Θ)
  | .other a d => some (a, d)
  | _ => none

/-- A run of the machine in which the context `c` makes no step. -/
inductive Abroad (Θ : Contracts) (c : Nat) (st : Shared) : List (Nat × Demand Θ) → Shared → Prop
  | nil : Abroad Θ c st [] st
  | snoc {h : List (Nat × Demand Θ)} {s s' : Shared} {a : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} : Abroad Θ c st h s → a ≠ c → Succ a d s o w s' → Abroad Θ c st (h ++ [(a, d)]) s'

/-- **Before the publication the public history is that of the others only** (OB-C09; B7.7; B8.3): the context that builds has made no public step, so it has consumed nothing, and it has created no context and given no `start`. This holds at every cut of the construction; what is written stays written. -/
theorem raising_public {Q : Shared → Nat → Demand Θ → Shared → Prop} {h : List (Venture Θ)} (hr : Raised Q c vs σ h σ') : Abroad Θ c σ.1 (h.filterMap Venture.public?) σ'.1 ∧ ∃ new, σ'.2.wrote = new ++ σ.2.wrote := by
  induction hr with
  | nil => exact ⟨.nil, [], rfl⟩
  | snoc _ hs ih =>
    obtain ⟨h₁, new, h₂⟩ := ih
    rw [List.filterMap_append]
    cases hs with
    | create st n hn => exact ⟨by rw [show [Venture.create (Θ := Θ)].filterMap Venture.public? = [] from rfl, List.append_nil]; exact h₁, new, h₂⟩
    | copy st n v l hn hv hl => exact ⟨by rw [show [Venture.copy (Θ := Θ) v l].filterMap Venture.public? = [] from rfl, List.append_nil]; exact h₁, (v, l, st.V l) :: new, by rw [show n.wrote = _ from h₂]; rfl⟩
    | other st st' n a d o w hac hs hQ => exact ⟨by simpa [Venture.public?] using h₁.snoc hac hs, new, h₂⟩

/-- **The publication is a single legal C5, in the public state that is reached** (OB-C09; B7.5; B7.8; B8.3), whatever the interleaving since the start of the construction. If each leaf of each source has been copied, the new frame receives at each leaf what the private side has written there; the leaves of the sources are `Moved` only then. The registries and the contents of the others do not change, and exactly one context is born. -/
theorem raising_publishes (hB : Billed Θ σ.1.S.P c s vs) (hdd : DDSound Θ.ks.toK) {h : List (Venture Θ)} (hr : Raised (Tactful Θ vs kept got) c vs σ h σ') (hk : KInvCA σ.1.S) (hC : Consigned Θ σ.1 c f ps s vs kept got) (hF : Verbatim vs σ)
    (hfull : ∀ v ∈ vs, ∀ l ∈ region σ'.1.S v.2.1, ∃ x, (v, l, x) ∈ σ'.2.wrote) :
    Legal c (.launch ps s vs : Demand Θ) σ'.1 ∧ ∀ {st' : Shared} {o : Obs} {w : Edge × Option LVal}, Succ c (.launch ps s vs : Demand Θ) σ'.1 o w st' →
      st'.L = σ'.1.L ∧ st'.S.C.length = σ'.1.S.C.length + 1 ∧
      (∀ v ∈ vs, ∀ l' ∈ region st'.S (σ'.1.S.P.length + v.2.2), ∃ l x, (v, l, x) ∈ σ'.2.wrote ∧ corr st'.S.P v.2.1 (σ'.1.S.P.length + v.2.2) l = some l') ∧
      ∀ v l x, (v, l, x) ∈ σ'.2.wrote → ∀ l', corr st'.S.P v.2.1 (σ'.1.S.P.length + v.2.2) l = some l' → st'.S.I l' = .init ∧ st'.V l' = x ∧ st'.S.I l = .moved ∧ st'.V l = none := by
  obtain ⟨hk₁, hC₁, hF₁, he⟩ := raising_kept hB hdd hr hk hC hF
  have hB₁ : Billed Θ σ'.1.S.P c s vs := ⟨hB.locals, hB.roots, hB.distinct, fun U hU => hB.types U (he.trans hU)⟩
  refine ⟨hC₁.legal hk₁ hB₁, fun {st' o w} hs => ?_⟩
  have hnd : vs.Nodup := List.Pairwise.imp (fun h e => h (by rw [e])) (List.pairwise_map.1 hB.distinct)
  have hroot : ∀ v ∈ vs, ∀ v' ∈ vs, v ≠ v' → v.2.2 ≠ v'.2.2 := by
    have key : ∀ {us : List (Nat × Nat × Nat)}, (us.map (·.2.2)).Nodup → ∀ v ∈ us, ∀ v' ∈ us, v.2.2 = v'.2.2 → v = v' := by
      intro us
      induction us with
      | nil => exact fun _ _ h => by cases h
      | cons u us ih =>
        intro hn v hv v' hv' e
        obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 hn
        rcases List.mem_cons.1 hv with hu | hv <;> rcases List.mem_cons.1 hv' with hu' | hv'
        · exact hu.trans hu'.symm
        · exact absurd (List.mem_map.2 ⟨v', hv', by rw [← hu]; exact e.symm⟩) h₁
        · exact absurd (List.mem_map.2 ⟨v, hv, by rw [← hu']; exact e⟩) h₁
        · exact ih h₂ v hv v' hv' e
    exact fun v hv v' hv' hne e => hne (key hB.distinct v hv v' hv' e)
  obtain ⟨h₁, h₂⟩ := launch_ferries hk₁ hs (fun v hv => (hC₁.values v hv).1.usable.lt) hroot hnd
  refine ⟨h₁, ?_, fun v hv l' hl' => ?_, fun v l x hx l' hc => ?_⟩
  · have hS : st'.S = launchEff σ'.1.S c ps (s.at σ'.1.S.P.length) (boards σ'.1.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
    rw [hS, launchEff_C]; exact List.length_append
  · have hk₂ : KInvCA st'.S := lrun_kInvCA hdd (succ_trace hs).restricted.run hk₁
    have hS : st'.S = launchEff σ'.1.S c ps (s.at σ'.1.S.P.length) (boards σ'.1.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
    obtain ⟨hp₁, hp₂⟩ := launch_parents σ'.1.S c ps (s.at σ'.1.S.P.length) (boards σ'.1.S vs)
    have hsh : SameShape st'.S.P v.2.1 (σ'.1.S.P.length + v.2.2) := by
      
      have hx : Extends (spawnCreate σ'.1.S c (s.at σ'.1.S.P.length)).P st'.S.P := by
        rw [hS]
        refine ⟨Nat.le_of_eq hp₁.symm, fun q _ => congrFun hp₂ q, fun q r hq h => ?_⟩
        have : q < (launchEff σ'.1.S c ps (s.at σ'.1.S.P.length) (boards σ'.1.S vs)).P.length := by
          unfold parentOf at h
          cases hq' : (launchEff σ'.1.S c ps (s.at σ'.1.S.P.length) (boards σ'.1.S vs)).P[q]? with
          | none => rw [hq'] at h; cases h
          | some => exact lt_of_getElem? hq'
        rw [hp₁] at this; exact absurd hq (Nat.not_le.2 this)
      have hlen : (spawnCreate σ'.1.S c (s.at σ'.1.S.P.length)).P.length = σ'.1.S.P.length + s.length := by
        show (shapeP σ'.1.S.P _ (s.at σ'.1.S.P.length).toShape).length = _
        simp [shapeP, LocalShape.toShape, UnitShape.at]
      have hq : v.2.2 < s.length := by
        have := List.mem_range.1 (List.mem_filter.1 (hB.roots 0 v hv)).1
        simpa [LocalShape.toShape, UnitShape.at] using this
      have := (hC₁.values v hv).1.usable.lt
      exact (hx.sameShape (by rw [hlen]; exact Nat.lt_of_lt_of_le this (Nat.le_add_right _ _)) (by rw [hlen]; omega)).2 (hC₁.shapes v hv)
    obtain ⟨l, hl⟩ := sourceOf_dst hk₂.1.1.2 hsh (Nat.lt_of_le_of_lt (partOf_le (mem_footprint.1 hl').2.2) (mem_footprint.1 hl').1) hl'
    obtain ⟨m₁, m₂⟩ := sourceOf_some hl
    have e : region st'.S v.2.1 = region σ'.1.S v.2.1 := (succ_extends hs).region_eq (hC₁.values v hv).1.usable.lt
    rw [e] at m₁
    obtain ⟨x, hx⟩ := hfull v hv l m₁
    exact ⟨l, x, hx, m₂⟩
  · obtain ⟨g₁, g₂, g₃⟩ := hF₁ _ hx
    obtain ⟨-, hlf, hp⟩ := mem_footprint.1 g₂
    obtain ⟨k₁, k₂, k₃, k₄⟩ := (h₂ v g₁ l l' hp hc).leaf hlf
    exact ⟨k₁, k₂.trans g₃, k₃, k₄⟩

end

end Ern.ControlFlow
