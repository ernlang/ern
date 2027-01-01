import Ern.ControlFlow.Contested

/-!
# What the history orders in an accepted program (B7.21–22; B7.26–30; B8.4; S2 C30, C33, C43–C49, C51.2)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.21–22, B7.26–30 and B8.4. The conclusions of the simultaneity, on the history of the producers alone: no graph is there, and no value is assumed to be justified.

* `contest_earlier`: two accesses of two contexts to one leaf, if one can write and one is not atomic;
* `loss_earlier`: where a capability of a context has excluded a later access of another one, the first loss that makes them compatible is a step of the first context, and precedes this access;
* `birth_earlier`: the creation of a leaf precedes each access to it. Its end is in `Perished`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {t : Trace Θ Empty}

/-- The initial writes take the first point, change nothing, and are those that the declarations of the program give (B1.6). -/
theorem Records.at_start {m : Mach} (hP : InitContract P) (ht : Progress P (Ext.empty Θ) m P.init t) (h : Records P t cfg acts more) {i : Nat} {x : Happening Θ} (hx : annals cfg acts more i = some x) (ho : x.Opens) : i = 0 ∧ x = .initial P.founds P.initShared ∧ cfg 0 = P.init ∧ cfg (i + 1) = cfg i := by
  cases hm : more i with
  | some y =>
    have e : annals cfg acts more i = some y := by show (more i).or _ = _; rw [hm]; rfl
    rw [hx] at e; cases e
    cases x with
    | initial ws st =>
      obtain ⟨h₁, -, h₂⟩ := h.added.initial _ _ _ hm
      obtain ⟨_, hτ⟩ := h.time
      exact ⟨h₁, (Program.opening_some.1 h₂).2, (h.proceeds hP ht).2, hτ.rest i (h.apart i _ hm)⟩
    | _ => exact ho.elim
  | none =>
    have e : annals cfg acts more i = historyOf cfg (going acts) i := by show (more i).or _ = _; rw [hm]; rfl
    rw [e] at hx
    obtain ⟨a, -, hh⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨c, d, o, rfl⟩ := happens_done hh
    exact ho.elim

/-- **What produces an entry is a pending request of its context** (B1.1.7; B7.14; B7.23–25): that of its operation, of its attempt, or of its interrupted operation. The initial writes have none. -/
theorem Records.pending (hP : InitContract P) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) {i : Nat} {x : Happening Θ} (hx : annals cfg acts more i = some x) (ho : ¬ x.Opens := by asked) :
    x.source.2.2 = (cfg i).st ∧ doer acts more i = some x.source.1 ∧ ∃ q, (cfg i).Q x.source.1 = some q ∧ request P q = some (.core x.source.2.1) := by
  have hu := h.unrolled hP ht
  cases hm : more i with
  | some y =>
    have e : annals cfg acts more i = some y := by show (more i).or _ = _; rw [hm]; rfl
    rw [hx] at e; cases e
    cases x with
    | initial => exact absurd trivial ho
    | done => exact absurd hm (h.added.only i _ _ _ _ _)
    | tried c' d v st => obtain ⟨h₁, h₂⟩ := h.added.tried i _ _ _ _ hm; exact ⟨h₁, by unfold doer; rw [hm]; rfl, h₂⟩
    | begun c' d o st st' n => obtain ⟨h₁, h₂, -⟩ := h.added.begun i _ _ _ _ _ _ hm; exact ⟨h₁, by unfold doer; rw [hm]; rfl, h₂⟩
  | none =>
    have e : annals cfg acts more i = historyOf cfg (going acts) i := by show (more i).or _ = _; rw [hm]; rfl
    rw [e] at hx
    obtain ⟨a, ha, hh⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨c, d, o, rfl⟩ := happens_done hh
    obtain ⟨⟨l, n, ha'⟩, h₁, h₂⟩ := hu.logged i c d o _ _ (e.trans hx)
    obtain ⟨q, w, hq, hr, -⟩ := hu.asked ha'
    exact ⟨h₁, hu.who i _ ha', q, hq, hr⟩

/-- **Where two entries of two contexts are not ordered, their requests face each other** (B7.26–29; B8.4; S2 C44–C46), in a configuration that keeps the whole structure of the places that remain, their owners but for a step that is left out, and the frames of the second context. -/
theorem Records.faces (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) {i j : Nat} {x y : Happening Θ} (hij : i < j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hne : x.source.1 ≠ y.source.1)
    (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j) (hox : ¬ x.Opens := by asked) (hoy : ¬ y.Opens := by asked) :
    ∃ φ R σ, Facing Γ P B (cfg i) (cfg j) σ x.source.1 y.source.1 x.source.2.1 y.source.2.1 φ R ∧ Trees φ.place R.place (cfg j).st.S.P σ.st.S.P ∧ Arrives P σ ∧
      (∀ p, R.place p ↔ p < (cfg i).st.S.P.length ∨ ∃ k, i ≤ k ∧ k < j ∧ Earlier (doer acts more) (annals cfg acts more) k j ∧ (cfg k).st.S.P.length ≤ p ∧ p < (cfg (k + 1)).st.S.P.length) ∧
      Housed φ R.place (Unspoiled cfg acts (fun k => Earlier (doer acts more) (annals cfg acts more) k j) (fun d S p => d.Reowns S p) i j) (cfg j).st.S σ.st.S ∧ σ.st.S.stk y.source.1 = ((cfg j).st.S.stk y.source.1).map φ.frame := by
  have hu := h.unrolled hA.contract ht
  obtain ⟨-, wi, qx, hqx, hrx⟩ := h.pending hA.contract ht hx
  obtain ⟨-, wj, qy, hqy, hry⟩ := h.pending hA.contract ht hy
  obtain ⟨φ, R, σ, hD, hT, hH, away, hst, hct, hep, hC⟩ := h.meeting hA hB hbl ht hij wi wj hne hn
  have hsi := (hu.arrives i).soundly hA hB
  have hsj := (hu.arrives j).soundly hA hB
  have hsc := hsi.scope fun q hq => hsi.begun (by omega) hq
  have hle : (idsOf (cfg i).st.S).Le R := ⟨fun a ha => (hD.auth a).2 (.inl ha), fun p hp => (hD.place p).2 (.inl hp)⟩
  obtain ⟨-, -, he, -⟩ := hD.replay.foreign hA.contract (hu.arrives i) (c := x.source.1) fun k b h₁ h₂ h₃ h₄ e => away k h₁ h₂ h₃ (e ▸ hu.who k b h₄)
  have hkept : ∀ k, i ≤ k → k < j → doer acts more k = some y.source.1 ∨ Begets (annals cfg acts more) k y.source.1 → Earlier (doer acts more) (annals cfg acts more) k j := fun k hik hkj hw => by
    rcases hw with hw | ⟨c', ps, s, vs, o', st, st', hb, e⟩
    · exact .single (.own hkj hw wj)
    · exact .single (.created hkj hb (by rw [e]; exact wj))
  have hin := (hD.control y.source.1 hkept).2 qy hqy
  have hCj := Nat.le_trans hC (hu.contexts (Nat.le_of_lt hij))
  refine ⟨φ, R, σ, ⟨(show Arrives P σ from hD.reached).soundly hA hB, ⟨qx, hqx, hst.trans hqx, hrx⟩, ⟨qy, hqy, by rw [hct, hqy]; rfl, by rw [request_over hep, hry]; rfl⟩, ?_, he, hD.fixed.2.1, hD.regions, hD.rank hA hu away⟩, hT, hD.reached, hD.place, hH, hD.stacks _ hkept⟩
  refine asks_inside hin (hsj.begun (by omega) hqy) (fun t ht => ?_) hry
  obtain ⟨h₁, h₂⟩ := hB.status t ht
  obtain ⟨h₃, h₄⟩ := hA.status t ht
  exact ⟨⟨hle.auth _ (hsc.auth _ h₁), hle.place _ (hsc.place _ h₃)⟩, hle.auth _ (hsc.auth _ h₂), hle.place _ (hsc.place _ h₄)⟩

/-! ## The accesses of the two requests, there -/

section
variable {φ : Relabel} {R : IdSet} {st st' : Shared} {d : Demand Θ} {l : Nat}

/-- An existing leaf that a request accesses remains with what the request names. -/
theorem Demand.Touches.remains (h : d.Touches st l) (hT : Trees φ.place R.place st.S.P st'.S.P) (hk : KInvCA st.S) (hin : d.Inside R) (hl : l < st.S.P.length) (hs : ∀ ps s vs, d = .launch ps s vs → ShapeOK st.S.P.length (s.at st.S.P.length).toShape) : R.place l := by
  cases d with
  | readV | follow | write | observe | store | cas => exact hT.region_mem hin.2 h
  | rmw => exact hT.region_mem hin.1.2 h
  | transfer => exact h.elim (hT.region_mem hin.1.2) (hT.region_mem hin.2.2)
  | install => cases h; exact hin.2.2
  | launch ps s vs =>
    obtain ⟨v, hv, hm⟩ := h.resolve_right fun h' => absurd hl (Nat.not_lt.2 h'.1)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have hR := (hin.2 u hu).2
    rw [placing_old (hs ps s vs rfl) (hT.dom _ hR)] at hm
    exact hT.region_mem hR hm
  | mutex op => exact (hT.field (descends_of hk) (hin op.value (by cases op <;> exact .head _)).2 Θ.L.controlField).2 l h
  | _ => exact h.elim

/-- The image of a request accesses the image of the leaf, and can write there if the request can. -/
theorem Demand.Touches.image (h : d.Touches st l) (hT : Trees φ.place R.place st.S.P st'.S.P) (hk : KInvCA st.S) (hin : d.Inside R) (hl : l < st.S.P.length) (hs : ∀ ps s vs, d = .launch ps s vs → ShapeOK st.S.P.length (s.at st.S.P.length).toShape) (hs' : ∀ ps s vs, d.over φ = .launch ps s vs → ShapeOK st'.S.P.length (s.at st'.S.P.length).toShape) :
    (d.over φ).Touches st' (φ.place l) ∧ (d.Writes st l → (d.over φ).Writes st' (φ.place l)) := by
  have hd := descends_of hk
  have on : ∀ {p}, R.place p → l ∈ region st.S p → φ.place l ∈ region st'.S (φ.place p) := fun hp h' => by rw [show region st'.S (φ.place _) = _ from hT.region hd hp]; exact List.mem_map_of_mem h'
  cases d with
  | readV | follow => exact ⟨on hin.2 h, False.elim⟩
  | observe => exact ⟨on hin.2 h, False.elim⟩
  | write | store | cas => exact ⟨on hin.2 h, fun _ => trivial⟩
  | rmw => exact ⟨on hin.1.2 h, fun _ => trivial⟩
  | transfer => exact ⟨h.imp (on hin.1.2) (on hin.2.2), on hin.2.2⟩
  | install => cases h; exact ⟨rfl, fun _ => trivial⟩
  | launch ps s vs =>
    obtain ⟨v, hv, hm⟩ := h.resolve_right fun h' => absurd hl (Nat.not_lt.2 h'.1)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    have hR := (hin.2 u hu).2
    rw [placing_old (hs ps s vs rfl) (hT.dom _ hR)] at hm
    refine ⟨.inl ⟨(φ.place u.2.1, st'.S.P.length + u.2.2), List.mem_map.2 ⟨_, List.mem_map_of_mem hu, rfl⟩, ?_⟩, fun hw => absurd hl (Nat.not_lt.2 hw)⟩
    rw [placing_old (hs' _ _ _ rfl) (hT.into _ hR)]; exact on hR hm
  | mutex op =>
    refine ⟨?_, fun _ => trivial⟩
    have h₁ := (hT.field hd (hin op.value (by cases op <;> exact .head _)).2 Θ.L.controlField).1
    show controllerAt Θ.L st'.S (op.map φ.desig).value.2 = some (φ.place l)
    rw [show (op.map φ.desig).value.2 = φ.place op.value.2 by cases op <;> rfl]
    unfold controllerAt; rw [h₁]
    have h : (Access.kids st.S.P op.value.2)[Θ.L.controlField]? = some l := h
    rw [h]; rfl
  | _ => exact h.elim

/-- A request accesses the same existing leaf in a state that has more places. -/
theorem Demand.Touches.grow (h : d.Touches st l) (hx : Extends st.S.P st'.S.P) (hin : d.Inside (idsOf st.S)) (hl : l < st.S.P.length) (hs : ∀ ps s vs, d = .launch ps s vs → ShapeOK st.S.P.length (s.at st.S.P.length).toShape ∧ ShapeOK st'.S.P.length (s.at st'.S.P.length).toShape) :
    d.Touches st' l ∧ (d.Writes st l → d.Writes st' l) := by
  have on : ∀ {p}, p < st.S.P.length → l ∈ region st.S p → l ∈ region st'.S p := fun hp h' => by rw [show region st'.S _ = _ from hx.region_eq hp]; exact h'
  cases d with
  | readV | follow | observe => exact ⟨on hin.2 h, False.elim⟩
  | write | store | cas => exact ⟨on hin.2 h, fun _ => trivial⟩
  | rmw => exact ⟨on hin.1.2 h, fun _ => trivial⟩
  | transfer => exact ⟨h.imp (on hin.1.2) (on hin.2.2), on hin.2.2⟩
  | install => cases h; exact ⟨rfl, fun _ => trivial⟩
  | launch ps s vs =>
    obtain ⟨v, hv, hm⟩ := h.resolve_right fun h' => absurd hl (Nat.not_lt.2 h'.1)
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
    obtain ⟨h₁, h₂⟩ := hs ps s vs rfl
    have hp : u.2.1 < st.S.P.length := (hin.2 u hu).2
    rw [placing_old h₁ hp] at hm
    refine ⟨.inl ⟨(u.2.1, st'.S.P.length + u.2.2), List.mem_map_of_mem hu, ?_⟩, fun hw => absurd hl (Nat.not_lt.2 hw)⟩
    rw [placing_old h₂ (Nat.lt_of_lt_of_le hp hx.len)]; exact on hp hm
  | mutex op =>
    refine ⟨?_, fun _ => trivial⟩
    show controllerAt Θ.L st'.S op.value.2 = some l
    unfold controllerAt; rw [hx.kids (show op.value.2 < _ from (hin op.value (by cases op <;> exact .head _)).2)]; exact h
  | _ => exact h.elim

end

/-! ## The orders (B7.21–22; B7.26–30) -/

section
variable {i j l : Nat} {x y : Happening Θ}

/-- The shape of a creation is well formed where it is pending. -/
theorem Records.shaped (hA : Accepted Γ P) (hB : Fragment B P) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hx : annals cfg acts more i = some x) : ∀ ps s vs, x.source.2.1 = .launch ps s vs → ShapeOK (cfg i).st.S.P.length (s.at (cfg i).st.S.P.length).toShape := by
  by_cases ho : x.Opens
  · obtain ⟨-, rfl, -⟩ := h.at_start hA.contract ht hx ho; intro _ _ _ e; cases e
  obtain ⟨-, -, q, hq, hr⟩ := h.pending hA.contract ht hx
  exact (((h.unrolled hA.contract ht).arrives i).soundly hA hB).shaped hq hr

/-- A leaf that remains without a step existed before it, unless it is later (B1.5). -/
theorem Unrolled.remaining (hu : Unrolled P cfg acts more) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j) (hl : l < (cfg (i + 1)).st.S.P.length)
    (hR : l < (cfg i).st.S.P.length ∨ ∃ k, i ≤ k ∧ k < j ∧ Earlier (doer acts more) (annals cfg acts more) k j ∧ (cfg k).st.S.P.length ≤ l ∧ l < (cfg (k + 1)).st.S.P.length) : l < (cfg i).st.S.P.length := by
  rcases hR with h' | ⟨k, h₁, h₂, h₃, h₄, h₅⟩
  · exact h'
  · rcases Nat.lt_or_eq_of_le h₁ with hlt | rfl
    · have := (hu.widens (show i + 1 ≤ k from hlt)).len
      omega
    · exact absurd h₃ hn

/-- A leaf that an entry accesses after another one that has accessed it, or created it, exists there, and existed before the first one if nothing orders them (B1.5; B7.5). -/
theorem Records.older (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hij : i < j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hne : x.source.1 ≠ y.source.1)
    (hty : y.source.2.1.Touches (cfg j).st l) (hl : l < (cfg (i + 1)).st.S.P.length) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j) : l < (cfg i).st.S.P.length := by
  by_cases ho : x.Opens
  · rwa [(h.at_start hA.contract ht hx ho).2.2.2] at hl
  obtain ⟨φ, R, σ, hf, hT, -, hR, -⟩ := h.faces hA hB hbl ht hij hx hy hne hn
  have hu := h.unrolled hA.contract ht
  have hlj : l < (cfg j).st.S.P.length := Nat.lt_of_lt_of_le hl (hu.widens (Nat.succ_le_of_lt hij)).len
  exact hu.remaining hn hl ((hR l).1 (hty.remains hT ((hu.arrives j).soundly hA hB).kernel hf.inside hlj (h.shaped hA hB ht hy)))

/-- **Two accesses of two contexts to one leaf are in the order of the history, if one of them can write and one of them is not atomic** (B7.22; B7.26–30; P37; S2 C30, C33, C35, C43–C46, C51.2). The leaf exists before the first access, or its step has created it. On a `Synchronized` leaf, this comes from the law of the protocols. Two atomic accesses are not concerned. -/
theorem Records.contest_earlier (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (hex : Excludes Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hij : i < j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hne : x.source.1 ≠ y.source.1)
    (htx : x.source.2.1.Touches (cfg i).st l) (hty : y.source.2.1.Touches (cfg j).st l) (hl : l < (cfg (i + 1)).st.S.P.length) (hw : x.source.2.1.Writes (cfg i).st l ∨ y.source.2.1.Writes (cfg j).st l) (hs : ¬ x.source.2.1.Shares Θ l ∨ ¬ y.source.2.1.Shares Θ l) :
    Earlier (doer acts more) (annals cfg acts more) i j := by
  refine Classical.byContradiction fun hn => ?_
  have hu := h.unrolled hA.contract ht
  have hli := h.older hA hB hbl ht hij hx hy hne hty hl hn
  obtain ⟨φ, R, σ, hf, hT, har, -⟩ := h.faces hA hB hbl ht hij hx hy hne hn
  obtain ⟨-, -, q₀, hq₀, hr₀⟩ := h.pending hA.contract ht hx
  obtain ⟨q₁, hq₁', hq₁, hr₁⟩ := hf.first
  obtain ⟨q₂, -, hq₂, hr₂⟩ := hf.second
  have hsi := (hu.arrives i).soundly hA hB
  have hsj := (hu.arrives j).soundly hA hB
  have hlj : l < (cfg j).st.S.P.length := Nat.lt_of_lt_of_le hli (hu.widens (Nat.le_of_lt hij)).len
  have hC : 2 ≤ (cfg i).st.S.C.length := hu.crowded hA hB hij (h.pending hA.contract ht hx).2.1 (h.pending hA.contract ht hy).2.1 ⟨_, hq₀⟩ (let ⟨_, _, q, hq, _⟩ := h.pending hA.contract ht hy; ⟨q, hq⟩) hne hn
  obtain ⟨t₁, w₁⟩ := htx.grow hf.extends_ (hsi.names hA hB hC hq₀ hr₀) hli fun ps s vs e => ⟨h.shaped hA hB ht hx ps s vs e, hf.sound.shaped hq₁ hr₁ ps s vs e⟩
  obtain ⟨t₂, w₂⟩ := hty.image hT hsj.kernel hf.inside hlj (h.shaped hA hB ht hy) (hf.sound.shaped hq₂ hr₂)
  rw [hf.fixed l hli] at t₂ w₂
  have hsh : y.source.2.1.Shares Θ l ↔ (y.source.2.1.over φ).Shares Θ l := by
    cases y.source.2.1 with
    | mutex op => cases op <;> exact Iff.rfl
    | _ => exact Iff.rfl
  exact hf.sound.apart_all (har.moored hA hB) hex hne hq₁ hr₁ hq₂ hr₂ hB.discreet t₁ t₂ (Nat.lt_of_lt_of_le hli hf.extends_.len) (hw.imp w₁ w₂) (hs.imp_right fun h h' => h (hsh.2 h'))

/-- **The first loss of a capability that has excluded a later access precedes this access** (B7.21; B7.29–30; S2 C44–C46). `v` is a criterion of C43: that of `Modify`, or that of `Confined` on such a leaf. The capability of the first context, at the entry `i`, is not compatible with the mode of the access at `j`; it is compatible at `j`. So there is a first entry after which it is, and it is a step of the first context, since the steps of the others never lower its capability; and it comes before `j` in the order of the history. -/
theorem Records.loss_earlier (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) {c : Nat} (hij : i < j) (hy : annals cfg acts more j = some y) (hne : c ≠ y.source.1) (hty : y.source.2.1.Touches (cfg j).st l) (hl : l < (cfg i).st.S.P.length)
    (v : Option Mode → Mode → Prop) (hv : v = IncompatModify ∨ v = IncompatConfined ∧ Θ.ks.SharedDiscipline l = some .confined) (hi : v (cap (cfg i).st.S (cfg i).st.L.reg c l) (y.source.2.1.exerts Θ l)) :
    ∃ r x, i ≤ r ∧ r < j ∧ (∀ k, i ≤ k → k ≤ r → v (cap (cfg k).st.S (cfg k).st.L.reg c l) (y.source.2.1.exerts Θ l)) ∧ ¬ v (cap (cfg (r + 1)).st.S (cfg (r + 1)).st.L.reg c l) (y.source.2.1.exerts Θ l) ∧
      annals cfg acts more r = some x ∧ (∃ d o st st', x = .done c d o st st') ∧ Earlier (doer acts more) (annals cfg acts more) r j := by
  have hu := h.unrolled hA.contract ht
  obtain ⟨-, wj, qy, hqy, hry⟩ := h.pending hA.contract ht hy
  have hsj := (hu.arrives j).soundly hA hB
  have hlj : l < (cfg j).st.S.P.length := Nat.lt_of_lt_of_le hl (hu.widens (Nat.le_of_lt hij)).len
  -- a capability that does not decrease stays incompatible
  have grow : ∀ {a b : Option Mode}, capRank a ≤ capRank b → v a (y.source.2.1.exerts Θ l) → v b (y.source.2.1.exerts Θ l) := fun {a b} hr ha => by
    rcases hv with rfl | ⟨rfl, -⟩
    · cases a with
      | none => exact ha.elim
      | some m =>
        cases b with
        | none => cases m <;> exact absurd hr (by decide)
        | some m' =>
          rcases ha with rfl | ha
          · cases m' <;> first | exact absurd hr (by decide) | exact .inl rfl
          · exact .inr ha
    · intro e; subst e
      cases a with
      | none => exact ha rfl
      | some m => cases m <;> exact absurd hr (by decide)
  have free : ∀ {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} {d : Demand Θ}, Soundly Γ P B σ → σ.Q y.source.1 = some q → request P q = some (.core d) → d.Touches σ.st l → l < σ.st.S.P.length → d.exerts Θ l = y.source.2.1.exerts Θ l → ¬ v (cap σ.st.S σ.st.L.reg c l) (y.source.2.1.exerts Θ l) := fun hs hq hr ht hl he => by
    obtain ⟨h₁, h₂⟩ := hs.free (c := c) hq hr ht hl hne
    rw [he] at h₁ h₂
    rcases hv with rfl | ⟨rfl, hd⟩
    · exact h₁
    · exact h₂ hd
  have hend := free hsj hqy hry hty hlj rfl
  -- the first entry after which it is compatible
  obtain ⟨r, h₁, h₂, h₃, h₄⟩ : ∃ r, i ≤ r ∧ r < j ∧ (∀ k, i ≤ k → k ≤ r → v (cap (cfg k).st.S (cfg k).st.L.reg c l) (y.source.2.1.exerts Θ l)) ∧ ¬ v (cap (cfg (r + 1)).st.S (cfg (r + 1)).st.L.reg c l) (y.source.2.1.exerts Θ l) := by
    refine Classical.byContradiction fun hno => hend ?_
    have key : ∀ k, i ≤ k → k ≤ j → ∀ k', i ≤ k' → k' ≤ k → v (cap (cfg k').st.S (cfg k').st.L.reg c l) (y.source.2.1.exerts Θ l) := fun k hik => by
      induction hik with
      | refl => intro _ k' h₁ h₂; cases Nat.le_antisymm h₁ h₂; exact hi
      | @step k hik ih =>
        intro hkj k' h₁ h₂
        rcases Nat.lt_or_eq_of_le h₂ with h₂ | rfl
        · exact ih (Nat.le_of_lt hkj) k' h₁ (Nat.le_of_lt_succ h₂)
        · exact Classical.byContradiction fun hx => hno ⟨k, hik, hkj, ih (Nat.le_of_lt hkj), hx⟩
    exact key j (Nat.le_of_lt hij) (Nat.le_refl _) j (Nat.le_of_lt hij) (Nat.le_refl _)
  -- it is an operation of the first context
  obtain ⟨a, ha⟩ : ∃ a, going acts r = some a := by
    cases ha : going acts r with
    | none => rw [hu.rest r ha] at h₄; exact absurd (h₃ r h₁ (Nat.le_refl _)) h₄
    | some a => exact ⟨a, rfl⟩
  have hac : a.ctx = c := Classical.byContradiction fun hac => h₄ (grow (by
    obtain ⟨t', hr'⟩ := hu.arrives r
    have hE := Ext.empty_lawful (Θ := Θ) .typed
    exact foreign_rank_trace hA.contract.disjoint hA.contract.statics (step_trace hE (hu.step r a ha)) (run_public hE hr' rfl _ (.inl rfl)) fun z hz => by rw [step_requests (hu.step r a ha) z hz]; exact hac) (h₃ r h₁ (Nat.le_refl _)))
  rcases step_shapes (hu.step r a ha) with ⟨_, _, _, _, _, e⟩ | ⟨c', q, d, o, w, rfl, hq, hr, -, -, -⟩
  · rw [e] at h₄; exact absurd (h₃ r h₁ (Nat.le_refl _)) h₄
  obtain rfl : c' = c := hac
  have hlog := hu.log r _ _ _ _ _ ha
  refine ⟨r, _, h₁, h₂, h₃, h₄, hlog, ⟨d, o, _, _, rfl⟩, Classical.byContradiction fun hn => ?_⟩
  -- where the loss and the access face each other, the capability is still there
  obtain ⟨φ, R, σ, hf, hT, -, -⟩ := h.faces hA hB hbl ht h₂ hlog hy hne hn
  obtain ⟨q₂, -, hq₂, hr₂⟩ := hf.second
  have hlr : l < (cfg r).st.S.P.length := Nat.lt_of_lt_of_le hl (hu.widens h₁).len
  obtain ⟨t₂, -⟩ := hty.image hT hsj.kernel hf.inside hlj (h.shaped hA hB ht hy) (hf.sound.shaped hq₂ hr₂)
  rw [hf.fixed l hlr] at t₂
  refine free hf.sound hq₂ hr₂ t₂ (Nat.lt_of_lt_of_le hlr hf.extends_.len) ?_ (grow (hf.rank l) (h₃ r h₁ (Nat.le_refl _)))
  cases y.source.2.1 with
  | mutex op => cases op <;> rfl
  | _ => rfl

/-- **The creation of a leaf precedes each access to it** (B7.5; B7.29; S2 C5, C51.2(f)): the access is one of its own step, or its entry is later in the order of the history. -/
theorem Records.birth_earlier (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hl₀ : (cfg i).st.S.P.length ≤ l) (hl : l < (cfg (i + 1)).st.S.P.length)
    (hty : y.source.2.1.Touches (cfg j).st l) (hlj : l < (cfg (j + 1)).st.S.P.length) : i = j ∨ Earlier (doer acts more) (annals cfg acts more) i j := by
  have hu := h.unrolled hA.contract ht
  have hij : i ≤ j := Classical.byContradiction fun hn => by have := (hu.widens (show j + 1 ≤ i by omega)).len; omega
  have ho : ¬ x.Opens := fun ho => by rw [(h.at_start hA.contract ht hx ho).2.2.2] at hl; omega
  rcases Nat.lt_or_eq_of_le hij with hij | rfl
  · refine .inr ?_
    by_cases hne : x.source.1 = y.source.1
    · exact .single (.own hij (h.pending hA.contract ht hx).2.1 (by rw [hne]; exact (h.pending hA.contract ht hy).2.1))
    · exact Classical.byContradiction fun hn => absurd (h.older hA hB hbl ht hij hx hy hne hty hl hn) (Nat.not_lt.2 hl₀)
  · exact .inl rfl

/-- **A leaf that a request accesses is usable** (S1 §§63–68; S2 C5, C36–C39), if it exists. -/
theorem Soundly.touched_usable {σ : Config (Ctl Θ Empty)} (h : Soundly Γ P B σ) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) (ht : d.Touches σ.st l) (hl : l < σ.st.S.P.length) : σ.st.S.flat.Usable l := by
  by_cases hla : d.Launches
  · obtain ⟨hpre, -⟩ := (h.legal c q d hq hr).1
    cases d with
    | launch ps s vs =>
      obtain ⟨v, hv, hm⟩ := ht.resolve_right fun h' => absurd hl (Nat.not_lt.2 h'.1)
      have hp : LaunchPre Θ.ks.toK σ.st.S c ps (s.at σ.st.S.P.length) (boards σ.st.S vs) := hpre
      generalize boards σ.st.S vs = l' at hp hv
      cases l' with
      | nil => cases hv
      | cons v' l' =>
        have hp : SpawnValPre Θ.ks.toK σ.st.S c ps (s.at σ.st.S.P.length) (v' :: l') := hp
        obtain ⟨h₁, h₂⟩ := launch_base h.kernel hp
        have h₄ := usable_of_partOf h₁.2.1 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hm).2.2 (sources_usable hp.transfers h₁ h₂ v hv)
        have hlv := SC.live_of_stk hp.creatorLive
        exact (usable_mem_congr (t := σ.st.S.flat) (F' := (σ.st.S.view c).F) fun _ => SC.mem_view_F hlv).1 (Frames.enter_usable_back (PreservationAux.view_facts h.kernel hlv).1 ((spawn_usable (ps := []) (ls := s.at σ.st.S.P.length) h.kernel hp.creatorLive _).1 h₄) hl)
    | _ => exact hla.elim
  · exact cap_usable h.kernel (Allows.ne_none (h.reach hq hr ht hla))

end

end Ern.ControlFlow
