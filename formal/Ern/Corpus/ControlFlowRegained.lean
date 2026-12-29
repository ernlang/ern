import Ern.Corpus.ControlFlowCeded

/-!
# Control flow corpus: the resumption of a caller on roles (test module)

* `Calm`: what each state of these programs satisfies: the invariants, no lock, no other live context, and dependences on active authorities only;
* `Left`: the public outcome of a call on roles (B4.3, "Outcome relations"): the pattern `q'` that the callee leaves, seen from a frame that holds nothing, the roles of `q` being kept; and nothing else changes in the state of the caller;
* `Here.resume`: the caller has its own pattern again, with what the callee has left (B4.6.1, step 5).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The invariants of the kernel and of the contents, no lock, the context `c` alone, and each dependence of a place, usable or not, on an active authority. -/
structure Calm (c : Nat) (st : Shared) : Prop where
  kernel : KInvCA st.S
  lib : st.L = ⟨[], []⟩
  alone : ∀ d, d ≠ c → st.S.stk d = []
  stored : StoredInv Θf st ∧ HeldAtLeaf st.S
  pinned : (∀ x ∈ st.S.pins, ∀ l ∈ x.leaves, l < st.S.P.length) ∧ ∀ r < st.S.P.length, ∀ x ∈ st.S.D r, st.S.flat.Active x

/-- The frame or the place has been created since the state `st`. -/
def Newer (st : Shared) : Holder → Prop
  | .frame g => st.S.nF ≤ g
  | .place o => st.S.P.length ≤ o

theorem Newer.mono {st₀ st : Shared} (hF : st₀.S.nF ≤ st.S.nF) (hP : st₀.S.P.length ≤ st.S.P.length) : ∀ {h : Holder}, Newer st h → Newer st₀ h
  | .frame _, h => Nat.le_trans hF h
  | .place _, h => Nat.le_trans hP h

/-- **What a call leaves** (B4.3; B4.7.2; S1 §79), for the roles of `q`: the pattern `q'`, whose first authorities are those of `q`; its other ones are new, and there is no other new one; what is no role is the same; and the storages of the frames that have ended, and those that they owned, are dead, without dependence. -/
structure Left (q q' : Pat) (α π α' : Nat → Nat) (c : Nat) (st st' : Shared) : Prop where
  fit : Fit q' α' π (entry st'.S c []) c
  same : ∀ j < q.A.length, α' j = α j
  new : ∀ j < q'.A.length, q.A.length ≤ j → st.S.A.length ≤ α' j
  spares : Spares q α π st st'
  only : ∀ b, st.S.A.length ≤ b → st'.S.flat.Active b → ∃ j, q'.Inner j ∧ b = α' j
  lodged : ∀ r z, st.S.P.length ≤ r → st'.S.P[r]? = some z → Newer st z.owner ∧ st'.S.D r = []
  grown : Extends st.S.P st'.S.P ∧ st.S.A.length ≤ st'.S.A.length ∧ st.S.nF ≤ st'.S.nF
  stacks : ∀ d, st'.S.stk d = st.S.stk d
  calm : Calm c st'

section
variable {p q q' : Pat} {α π α' : Nat → Nat} {st st' : Shared} {c : Nat}

theorem Here.calm (h : Here p α π st c) (hs : p.solo = true) : Calm c st := ⟨h.kernel, h.lib, h.alone hs, h.stored, h.pinned.1, h.pinned.2 hs⟩

/-! ## The pattern of the caller after the call -/

/-- The role of the caller for the role `j` that the callee leaves: a new one has the next number. -/
def back (p q : Pat) (ia : List Nat) (j : Nat) : Nat := if j < q.A.length then ia.getD j 0 else p.A.length + (j - q.A.length)

/-- The record of an authority that the callee leaves, on the roles of the caller. -/
def Pat.recast (p q : Pat) (ia iq : List Nat) (y : Authority) : Authority := { y with
  origin := y.origin.map (back p q ia)
  footprint := y.footprint.map (iq.getD · 0)
  holder := match y.holder with
    | .place k => .place (iq.getD k 0)
    | .frame n => .frame n }

/-- The first index `j`, from `m` on and below `n`, with `f j = i`. -/
def rank (f : Nat → Nat) (m n i : Nat) : Option Nat := (List.range n).find? fun j => decide (m ≤ j ∧ f j = i)

theorem rank_some {f : Nat → Nat} {m n i j : Nat} (h : rank f m n i = some j) : j < n ∧ m ≤ j ∧ f j = i :=
  ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), by simpa using List.find?_some h⟩

theorem rank_none {f : Nat → Nat} {m n i : Nat} (h : rank f m n i = none) : ∀ j < n, m ≤ j → f j ≠ i := fun j hj hm e => by
  have := List.find?_eq_none.1 h j (List.mem_range.2 hj); simp [hm, e] at this

theorem rank_of {f : Nat → Nat} {m n j : Nat} (hf : ∀ j < n, ∀ j' < n, f j = f j' → j = j') (hj : j < n) (hm : m ≤ j) : rank f m n (f j) = some j := by
  cases h : rank f m n (f j) with
  | none => exact absurd rfl (rank_none h j hj hm)
  | some j' => obtain ⟨h₁, -, h₂⟩ := rank_some h; rw [hf j' h₁ j hj h₂]

/-- **The pattern of the caller after the call.** -/
def Pat.resume (p q q' : Pat) (ia iq : List Nat) : Pat where
  ext := p.ext
  A := (p.A.mapIdx fun i y => match rank (ia.getD · 0) q.ext q.A.length i with
      | some j => match q'.A[j]? with
        | some z => p.recast q ia iq z
        | none => y
      | none => y) ++ (q'.A.drop q.A.length).map (p.recast q ia iq)
  P := p.P
  I := (List.range p.P.length).map fun r => match rank (iq.getD · 0) 0 q.P.length r with
    | some k => q'.s.I k
    | none => p.s.I r
  D := (List.range p.P.length).map fun r => match rank (iq.getD · 0) 0 q.P.length r with
    | some k => (q'.s.D k).map (back p q ia)
    | none => p.s.D r
  dead := (List.range p.P.length).map fun r => match rank (iq.getD · 0) 0 q.P.length r with
    | some k => q'.s.dead k
    | none => p.s.dead r
  solo := p.solo

/-- The callee has the same places, the same external roles, and gives nothing to its own frame. No other context has a frame. -/
def Pat.returns (q q' : Pat) : Prop := (q.solo = true ∧ q'.solo = true) ∧ (q'.P = q.P ∧ q'.ext = q.ext ∧ q.A.length ≤ q'.A.length) ∧ ∀ y ∈ q'.A, (y.active = true → y.holder ≠ .frame 1) ∧ ∀ k ∈ y.footprint, k < q'.P.length

instance (q q' : Pat) : Decidable (q.returns q') := by unfold Pat.returns; infer_instance

/-- The origins of the pattern go down. -/
def Pat.descends (p : Pat) : Prop := ∀ i < p.A.length, ∀ t ∈ p.s.org i, t < i

instance (p : Pat) : Decidable p.descends := by unfold Pat.descends; infer_instance

/-- The authorities of the caller after the call: its own ones, then the new ones. -/
def joint (α α' : Nat → Nat) (n m : Nat) : Nat → Nat := fun i => if i < n then α i else α' (m + (i - n))

theorem joint_old {n m i : Nat} (h : i < n) : joint α α' n m i = α i := ite_eq_left h
theorem joint_new {n m j : Nat} (h : m ≤ j) : joint α α' n m (n + (j - m)) = α' j := by unfold joint; rw [ite_eq_right (by omega)]; congr 1; omega

/-- **The caller goes on with its own pattern** (B4.6.1, step 5), where the roles that it had given are as the callee leaves them. -/
theorem Here.resume (h : Here p α π st c) {ys ia iq : List Nat} (hp : p.cedes q ys ia iq) (hr : q.returns q') (hd : (p.resume q q' ia iq).descends) (hl : Left q q' (fun j => α (ia.getD j 0)) (fun k => π (iq.getD k 0)) α' c st st') :
    Here (p.resume q q' ia iq) (joint α α' p.A.length q.A.length) π st' c := by
  have hced := h.cede hp
  obtain ⟨⟨hsp, -⟩, h₁, ⟨s₁, s₂, s₃, s₄⟩, ⟨r₁, r₂, r₃, r₄, r₅⟩, d₁, d₂⟩ := hp
  obtain ⟨⟨hsq, hsq'⟩, ⟨q₁, q₂, q₃⟩, q₄⟩ := hr
  have hsolo : p.solo = true := hsp hsq
  have sole : ∀ {n : Nat} {A : Prop}, (n = 1 ∨ q'.solo = false ∧ A) → n = 1 := fun h => h.resolve_right fun h => by rw [hsq'] at h; cases h.1
  have hk := h.kernel
  have hf := h.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  have hq := hl.fit
  have hk' := hl.calm.kernel
  obtain ⟨B, hB⟩ := running_stack hk h.live
  have hc : st.S.stk c ≠ [] := by rw [hB]; nofun
  have hc' : st'.S.stk c ≠ [] := by rw [hl.stacks]; exact hc
  have htop : (st'.S.view c).top = (st.S.view c).top := (SC.view_top (by rw [hl.stacks, hB])).trans rfl
  have hfr : ∀ f, f ∈ st'.S.frames ↔ f ∈ st.S.frames := fun f => by rw [SC.mem_frames, SC.mem_frames]; exact exists_congr fun d => by rw [hl.stacks]
  obtain ⟨eP, eA, eC, ep⟩ := entry_nil st'.S c
  have hPl : st.S.P.length ≤ st'.S.P.length := hl.grown.1.len
  have hiq : ∀ {k}, k < q.P.length → iq.getD k 0 < p.P.length := fun hk => (s₁ _ hk).1
  have hinj : ∀ {k k'}, k < q.P.length → k' < q.P.length → iq.getD k 0 = iq.getD k' 0 → k = k' := fun hk hk' e => ((s₁ _ hk).2 _ hk').1 e
  have lenA : (p.resume q q' ia iq).A.length = p.A.length + (q'.A.length - q.A.length) := by simp [Pat.resume]
  have oldA : ∀ {i}, i < p.A.length → (∃ j, j < q.A.length ∧ q.ext ≤ j ∧ ia.getD j 0 = i ∧ ∃ z, q'.A[j]? = some z ∧ (p.resume q q' ia iq).A[i]? = some (p.recast q ia iq z)) ∨
      ((∀ j < q.A.length, q.ext ≤ j → ia.getD j 0 ≠ i) ∧ (p.resume q q' ia iq).A[i]? = p.A[i]?) := fun {i} hi => by
    have e : (p.resume q q' ia iq).A[i]? = some (match rank (ia.getD · 0) q.ext q.A.length i with
      | some j => match q'.A[j]? with
        | some z => p.recast q ia iq z
        | none => p.A[i]
      | none => p.A[i]) := by
      show (List.mapIdx _ p.A ++ _)[i]? = _
      rw [List.getElem?_append_left (by simpa using hi), List.getElem?_mapIdx, List.getElem?_eq_getElem hi]; rfl
    cases hrk : rank (ia.getD · 0) q.ext q.A.length i with
    | none => rw [hrk] at e; exact .inr ⟨rank_none hrk, by rw [e, List.getElem?_eq_getElem hi]⟩
    | some j =>
      obtain ⟨g₁, g₂, g₃⟩ := rank_some hrk
      have hz : q'.A[j]? = some q'.A[j] := List.getElem?_eq_getElem (Nat.lt_of_lt_of_le g₁ q₃)
      rw [hrk] at e; simp only [hz] at e
      exact .inl ⟨j, g₁, g₂, g₃, _, hz, e⟩
  have newA : ∀ {j}, q.A.length ≤ j → (p.resume q q' ia iq).A[p.A.length + (j - q.A.length)]? = (q'.A[j]?).map (p.recast q ia iq) := fun {j} hj => by
    show (List.mapIdx _ p.A ++ _)[_]? = _
    rw [List.getElem?_append_right (by simp), List.length_mapIdx, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_drop, Nat.add_sub_cancel' hj]
  have cell : ∀ {r}, r < p.P.length → (∃ k < q.P.length, iq.getD k 0 = r ∧ (p.resume q q' ia iq).s.I r = q'.s.I k ∧ (p.resume q q' ia iq).s.D r = (q'.s.D k).map (back p q ia) ∧ (p.resume q q' ia iq).s.dead r = q'.s.dead k) ∨
      ((∀ k < q.P.length, iq.getD k 0 ≠ r) ∧ (p.resume q q' ia iq).s.I r = p.s.I r ∧ (p.resume q q' ia iq).s.D r = p.s.D r ∧ (p.resume q q' ia iq).s.dead r = p.s.dead r) := fun {r} hr => by
    have e₁ : (p.resume q q' ia iq).s.I r = _ := getD_range hr
    have e₂ : (p.resume q q' ia iq).s.D r = _ := getD_range hr
    have e₃ : (p.resume q q' ia iq).s.dead r = _ := getD_range hr
    rw [e₁, e₂, e₃]
    cases hrk : rank (iq.getD · 0) 0 q.P.length r with
    | none => exact .inr ⟨fun k hk => rank_none hrk k hk (Nat.zero_le _), rfl, rfl, rfl⟩
    | some k => obtain ⟨g₁, -, g₃⟩ := rank_some hrk; exact .inl ⟨k, g₁, g₃, rfl, rfl, rfl⟩
  -- the identities
  have hback : ∀ {j}, j < q'.A.length → back p q ia j < (p.resume q q' ia iq).A.length ∧ joint α α' p.A.length q.A.length (back p q ia j) = α' j := fun {j} hj => by
    unfold back
    split
    · rename_i hjl
      have := (h₁ j hjl).1
      exact ⟨by rw [lenA]; omega, (joint_old this).trans (hl.same j hjl).symm⟩
    · exact ⟨by rw [lenA]; omega, joint_new (by omega)⟩
  have hnew : ∀ {j}, q.A.length ≤ j → j < q'.A.length → st.S.A.length ≤ α' j := fun hj hj' => hl.new _ hj' hj
  have split : ∀ {i}, i < (p.resume q q' ia iq).A.length → i < p.A.length ∨ ∃ j, q.A.length ≤ j ∧ j < q'.A.length ∧ i = p.A.length + (j - q.A.length) := fun {i} hi => by
    rw [lenA] at hi
    rcases Nat.lt_or_ge i p.A.length with h' | h'
    · exact .inl h'
    · exact .inr ⟨q.A.length + (i - p.A.length), by omega, by omega, by omega⟩
  -- the records that the callee leaves
  have conv : ∀ {j z}, q.ext ≤ j → q'.A[j]? = some z → ∃ zS, st'.S.A[α' j]? = some zS ∧ zS.active = z.active ∧ (z.active = true → zS.mode = z.mode ∧ zS.origin = (z.origin.map (back p q ia)).map (joint α α' p.A.length q.A.length) ∧
      (∀ n, (p.recast q ia iq z).holder = .frame n → n = 1 ∨ (p.resume q q' ia iq).solo = false ∧ ∃ f, zS.holder = .frame f) ∧ Image π (st.S.view c).top (p.recast q ia iq z).holder zS.holder ∧ (∀ o, z.origin.map (back p q ia) = some o → o < (p.resume q q' ia iq).A.length) ∧
      ∀ l, l ∈ zS.footprint ↔ ∃ k ∈ z.footprint.map (iq.getD · 0), k < p.P.length ∧ π k = l) := fun {j z} hj hz => by
    obtain ⟨zS, e₁, e₂, e₃⟩ := hq.row j z (by rw [q₂]; exact hj) hz
    refine ⟨zS, by rw [← eA]; exact e₁, e₂, fun za => ?_⟩
    obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := e₃ za
    have hne := (q₄ z (List.mem_of_getElem? hz)).1 za
    refine ⟨k₁, ?_, ?_, ?_, fun o' e => ?_, fun l => (k₆ l).trans ?_⟩
    · rw [k₂]
      cases ho : z.origin with
      | none => rfl
      | some t => show some _ = some _; rw [(hback (k₅ t ho)).2]
    · intro n e
      cases hh : z.holder with
      | frame n' => rw [sole (k₃ n' hh)] at hh; exact absurd hh hne
      | place k => unfold Pat.recast at e; rw [hh] at e; cases e
    · cases hh : z.holder with
      | frame n' => rw [sole (k₃ n' hh)] at hh; exact absurd hh hne
      | place k => rw [hh] at k₄; unfold Pat.recast; rw [hh]; exact k₄
    · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 e; exact (hback (k₅ t ht)).1
    · constructor
      · rintro ⟨k, a₁, a₂, a₃⟩; exact ⟨_, List.mem_map.2 ⟨k, a₁, rfl⟩, hiq (by rw [← q₁]; exact a₂), a₃⟩
      · rintro ⟨_, a₁, a₂, a₃⟩
        obtain ⟨k, a₄, rfl⟩ := List.mem_map.1 a₁
        exact ⟨k, a₄, (q₄ z (List.mem_of_getElem? hz)).2 k a₄, a₃⟩
  -- an authority that no role of the callee is
  have keep : ∀ {b}, b < st.S.A.length → (∀ j, q.Inner j → b ≠ α (ia.getD j 0)) → ∀ {y : Authority}, st.S.A[b]? = some y → ∃ y', st'.S.A[b]? = some y' ∧ y'.active = y.active ∧ (y.active = true → y' = y) := fun {_} _ ho {y} hy => hl.spares.rows _ y hy ho
  have hninj : ∀ {i j}, i < p.A.length → j < q.A.length → α i = α (ia.getD j 0) → i = ia.getD j 0 := fun hi hj e => hf.injA _ hi _ (h₁ _ hj).1 e
  -- a place that no role of the callee is
  have cells : ∀ {r}, r < p.P.length → (∀ k < q.P.length, iq.getD k 0 ≠ r) → st'.S.D (π r) = st.S.D (π r) ∧ st'.S.dead (π r) = st.S.dead (π r) ∧ st'.S.I (π r) = st.S.I (π r) := fun {r} hr hn => by
    obtain ⟨e₁, e₂, e₃, -⟩ := hl.spares.cells _ (hf.lenP r hr) fun k hk e => hn k hk (hf.injP _ hr _ (hiq hk) e).symm
    exact ⟨e₁, e₂, e₃⟩
  have still : ∀ {r}, st.S.flat.Usable r → (∀ k < q.P.length, r ≠ π (iq.getD k 0)) → st'.S.flat.Usable r := fun {r} hu => by
    induction hu with
    | @frame r f z hz hd ho hf' =>
      intro hn
      have hr : r < st.S.P.length := lt_of_getElem? hz
      exact .frame ((hl.spares.spots r hr).trans hz) ((hl.spares.cells r hr hn).2.1.trans hd) ho ((hfr f).2 hf')
    | @place r o' z hz hd ho _ ih =>
      intro hn
      have hr : r < st.S.P.length := lt_of_getElem? hz
      refine .place ((hl.spares.spots r hr).trans hz) ((hl.spares.cells r hr hn).2.1.trans hd) ho (ih fun k hk e => ?_)
      exact (hced.apart r z (by rw [show (entry st.S c (ys.map α)).P = st.S.P from List.append_nil _]; exact hz) hn).2.1 k hk (by rw [ho, e])
  have frame' : ∀ {r f}, FrameOf st.S.flat r f → FrameOf st'.S.flat r f := fun {r f} hr => by
    induction hr with
    | @frame r f z hz ho => exact .frame ((hl.spares.spots r (lt_of_getElem? hz)).trans hz) ho
    | @place r o' f z hz ho _ ih => exact .place ((hl.spares.spots r (lt_of_getElem? hz)).trans hz) ho ih
  refine ⟨?_, hk', hl.calm.lib, by rw [htop]; exact (hfr _).2 h.live, fun _ => hl.calm.alone, hl.calm.stored, ⟨hl.calm.pinned.1, fun _ => hl.calm.pinned.2⟩, fun r hr x hx => let ⟨_, hy, _⟩ := hl.calm.pinned.2 r hr x hx; lt_of_getElem? hy⟩
  exact {
    base := fun hb => by rw [show (p.resume q q' ia iq).solo = p.solo from rfl, hsolo] at hb; cases hb
    down := ⟨fun i t e => hd i (by unfold S3.org at e; obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 e; exact lt_of_getElem? hy) t e, hf.down.2⟩
    lenA := fun i hi => by
      rcases split hi with h' | ⟨j, g₁, g₂, rfl⟩
      · rw [joint_old h']; exact Nat.lt_of_lt_of_le (hf.lenA i h') hl.grown.2.1
      · rw [joint_new g₁]
        have := hq.lenA j g₂
        rwa [show (entry st'.S c []).A.length = st'.S.A.length from by show (mapI _ 0 st'.S.A ++ []).length = _; simp [length_mapI]] at this
    lenP := fun r hr => Nat.lt_of_lt_of_le (hf.lenP r hr) hPl
    injP := hf.injP
    injA := fun i hi i' hi' e => by
      rcases split hi with h' | ⟨j, g₁, g₂, rfl⟩ <;> rcases split hi' with h'' | ⟨j', g₁', g₂', rfl⟩
      · rw [joint_old h', joint_old h''] at e; exact hf.injA i h' i' h'' e
      · rw [joint_old h', joint_new g₁'] at e; have := hf.lenA i h'; have := hnew g₁' g₂'; omega
      · rw [joint_old h'', joint_new g₁] at e; have := hf.lenA i' h''; have := hnew g₁ g₂; omega
      · rw [joint_new g₁, joint_new g₁'] at e; rw [hq.injA j g₂ j' g₂' e]
    extern := fun i hi => by
      obtain ⟨g₁, y, hy, ya⟩ := hf.extern i hi
      obtain ⟨y', hy', e, -⟩ := keep (hf.lenA i g₁) (fun j hj e => by
        have := hninj g₁ hj.2 e; have := (r₂ j hj.2 hj.1).1; have hi : i < p.ext := hi; omega) hy
      exact ⟨by rw [lenA]; omega, y', by rw [joint_old g₁]; exact hy', e.trans ya⟩
    row := fun i y hi hy => by
      rw [htop]
      rcases split (lt_of_getElem? hy) with h' | ⟨j, g₁, g₂, rfl⟩
      · rcases oldA h' with ⟨j, g₁, g₂, rfl, z, hz, e⟩ | ⟨hn, e⟩
        · cases e.symm.trans hy
          obtain ⟨zS, m₁, m₂, m₃⟩ := conv g₂ hz
          rw [joint_old h', ← hl.same j g₁]
          exact ⟨zS, m₁, m₂, m₃⟩
        · rw [e] at hy
          obtain ⟨zS, m₁, m₂, m₃⟩ := hf.row i y hi hy
          obtain ⟨y', k₁, k₂, k₃⟩ := keep (hf.lenA i h') (fun j hj e => hn j hj.2 hj.1 (hninj h' hj.2 e).symm) m₁
          refine ⟨y', by rw [joint_old h']; exact k₁, k₂.trans m₂, fun ya => ?_⟩
          rw [k₃ (m₂.trans ya)]
          obtain ⟨n₁, n₂, n₃, n₄, n₅, n₆⟩ := m₃ ya
          refine ⟨n₁, ?_, n₃, n₄, fun o' e => by rw [lenA]; have := n₅ o' e; omega, n₆⟩
          rw [n₂]
          cases ho : y.origin with
          | none => rfl
          | some t => show some _ = some _; rw [joint_old (n₅ t ho)]
      · rw [newA g₁] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        obtain ⟨zS, m₁, m₂, m₃⟩ := conv (Nat.le_of_not_lt fun e => by have := (r₁ j e).1; omega) hz
        rw [joint_new g₁]
        exact ⟨zS, m₁, m₂, m₃⟩
    spot := fun r y hr => by
      have hr₀ := lt_of_getElem? hr
      obtain ⟨z, g₁, g₂, g₃, g₄, g₅⟩ := hf.spot r y hr
      refine ⟨z, (hl.spares.spots _ (hf.lenP r hr₀)).trans g₁, g₂, by rw [htop]; exact g₃, ?_, fun hx => ?_⟩
      · rcases cell hr₀ with ⟨k, hk₀, rfl, -, -, e⟩ | ⟨hn, -, -, e⟩
        · obtain ⟨_, _, _, _, e', _⟩ := hq.spot k _ (List.getElem?_eq_getElem (by rw [q₁]; exact hk₀))
          rw [e, ← e', (eC _ (Nat.lt_of_lt_of_le (hf.lenP _ hr₀) hPl)).2.2]
        · rw [e, (cells hr₀ hn).2.1, g₄]
      · obtain ⟨n₁, n₂, n₃⟩ := g₅ hx
        refine ⟨?_, fun e => ?_, n₃⟩
        · by_cases hin : ∃ k < q.P.length, iq.getD k 0 = r
          · obtain ⟨k, hk₀, rfl⟩ := hin
            obtain ⟨z', e₁, -, e₂, -, e₃⟩ := hq.spot k _ (List.getElem?_eq_getElem (by rw [q₁]; exact hk₀))
            refine (entry_usable hk' hc').1 (e₃ ?_).1
            have hy' : q.P[k]? = some q.P[k] := List.getElem?_eq_getElem hk₀
            have := (s₂ k hk₀ _ hy' y hr).1.2.2
            obtain ⟨n, hyo, hn⟩ := hx
            rw [show q'.P[k]'(by rw [q₁]; exact hk₀) = q.P[k] by simp only [q₁]]
            cases ho : (q.P[k]).owner with
            | frame n' => rw [ho] at this; exact ⟨n', rfl, this.1⟩
            | place t => rw [ho, hyo] at this; cases this.2
          · exact still n₁ fun k hk₀ e => hin ⟨k, hk₀, hf.injP _ (hiq hk₀) _ hr₀ e.symm⟩
        · rw [htop] at e
          obtain ⟨g', m₁, m₂⟩ := n₁.frameOf
          exact n₂ (pframe_iff.2 (((frame' m₁).det (pframe_iff.1 e)) ▸ m₁))
    owners := hf.owners
    holders := fun i r y hi hy hh => by
      have key : ∀ {j z}, q.ext ≤ j → q'.A[j]? = some z → (p.recast q ia iq z).holder = .place r → r < p.P.length := fun {j z} hj hz e => by
        cases hh' : z.holder with
        | frame => unfold Pat.recast at e; rw [hh'] at e; cases e
        | place k =>
          unfold Pat.recast at e; rw [hh'] at e; cases e
          exact hiq (by rw [← q₁]; exact hq.holders j k z (by rw [q₂]; exact hj) hz hh')
      rcases split (lt_of_getElem? hy) with h' | ⟨j, g₁, g₂, rfl⟩
      · rcases oldA h' with ⟨j, g₁, g₂, rfl, z, hz, e⟩ | ⟨hn, e⟩
        · cases e.symm.trans hy; exact key g₂ hz hh
        · rw [e] at hy; exact hf.holders i r y hi hy hh
      · rw [newA g₁] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        exact key (Nat.le_of_not_lt fun e => by have := (r₁ j e).1; omega) hz hh
    kids := fun r t ht e => by
      rcases Nat.lt_or_ge r st.S.P.length with hr | hr
      · rw [hl.grown.1.parent r hr] at e; exact hf.kids r t ht e
      · have := hl.grown.1.fresh r _ hr e; have := hf.lenP t ht; omega
    order := hf.order
    init := fun r hr hlr => by
      rcases cell hr with ⟨k, hk₀, rfl, e, -, -⟩ | ⟨hn, e, -, -⟩
      · rw [e, ← (eC _ (Nat.lt_of_lt_of_le (hf.lenP _ hr) hPl)).1]
        refine hq.init k (by rw [q₁]; exact hk₀) fun k' hk' e' => ?_
        rw [q₁] at hk' e'
        obtain ⟨⟨e₃, -⟩, -⟩ := s₂ k' hk' _ (List.getElem?_eq_getElem hk') _ (List.getElem?_eq_getElem (hiq hk'))
        refine hlr _ (hiq hk') ?_
        show parentOf p.P _ = _
        unfold parentOf at e' ⊢
        rw [List.getElem?_eq_getElem hk'] at e'
        rw [List.getElem?_eq_getElem (hiq hk')]
        have e' : (q.P[k']).parent = some k := e'
        rw [e'] at e₃; exact e₃
      · rw [e, (cells hr hn).2.2]; exact hf.init r hr hlr
    deps := fun r hr => by
      rcases cell hr with ⟨k, hk₀, rfl, -, e, -⟩ | ⟨hn, -, e, -⟩
      · obtain ⟨a₁, a₂⟩ := hq.deps k (by rw [q₁]; exact hk₀)
        rw [(eC _ (Nat.lt_of_lt_of_le (hf.lenP _ hr) hPl)).2.1] at a₁
        rw [e]
        refine ⟨fun x => (a₁ x).trans ?_, fun i hi => ?_⟩
        · constructor
          · rintro ⟨j, hj, rfl⟩; exact ⟨_, List.mem_map.2 ⟨j, hj, rfl⟩, (hback (a₂ j hj)).2⟩
          · rintro ⟨_, hi, rfl⟩; obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; exact ⟨j, hj, (hback (a₂ j hj)).2.symm⟩
        · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi; exact (hback (a₂ j hj)).1
      · obtain ⟨a₁, a₂⟩ := hf.deps r hr
        rw [e, (cells hr hn).1]
        refine ⟨fun x => (a₁ x).trans (exists_congr fun i => and_congr_right fun hi => by rw [joint_old (a₂ i hi)]), fun i hi => by rw [lenA]; have := a₂ i hi; omega⟩
    pins := fun r hr => by
      have : st'.S.flat.pin (π r) = st.S.flat.pin (π r) := by unfold S3.pin; show st'.S.pins.any _ = st.S.pins.any _; rw [hl.spares.pins]
      rw [this]; exact hf.pins r hr
    shut := fun b y hy ya ho => by
      have hinner : ∀ {j}, q.Inner j → (p.resume q q' ia iq).Inner (ia.getD j 0) := fun {j} hj => ⟨(r₂ j hj.2 hj.1).1, by rw [lenA]; have := (h₁ j hj.2).1; omega⟩
      have hb : b < st.S.A.length := Nat.lt_of_not_le fun hge => by
        obtain ⟨j, hj, rfl⟩ := hl.only b hge ⟨y, hy, ya⟩
        have hjl : q.A.length ≤ j := Nat.le_of_not_lt fun hlt => by rw [hl.same j hlt] at hge; have := hf.lenA _ (h₁ j hlt).1; omega
        exact ho (p.A.length + (j - q.A.length)) ⟨Nat.le_trans (Nat.le_of_not_lt fun e => by have := (hf.extern _ e).1; omega) (Nat.le_add_right ..), by rw [lenA]; have := hj.2; omega⟩ (joint_new hjl).symm
      have hoq : ∀ j, q.Inner j → b ≠ α (ia.getD j 0) := fun j hj e => ho _ (hinner hj) (by rw [joint_old (h₁ j hj.2).1]; exact e)
      obtain ⟨y₀, hy₀⟩ : ∃ y, st.S.A[b]? = some y := ⟨_, List.getElem?_eq_getElem hb⟩
      obtain ⟨y', k₁, k₂, k₃⟩ := keep hb hoq hy₀
      cases k₁.symm.trans hy
      have ya₀ := k₂.symm.trans ya
      cases k₃ ya₀
      obtain ⟨n₁, n₂, n₃⟩ := hf.shut b y hy₀ ya fun i hi e => ho i ⟨hi.1, by rw [lenA]; have := hi.2; omega⟩ (by rw [joint_old hi.2]; exact e)
      refine ⟨fun t ht i hi e => ?_, by rw [htop]; exact n₂, n₃⟩
      rcases split hi.2 with h' | ⟨j, g₁, g₂, rfl⟩
      · rw [joint_old h'] at e; exact absurd (n₁ t ht i ⟨hi.1, h'⟩ e) (Pat.unlent hsolo i)
      · rw [joint_new g₁] at e; have := hnew g₁ g₂; have := hw.origins b y t hy₀ ht; omega
    apart := fun r z hz hn => by
      rcases Nat.lt_or_ge r st.S.P.length with hr | hr
      · rw [hl.spares.spots r hr] at hz
        obtain ⟨n₁, n₂, n₃⟩ := hf.apart r z hz hn
        refine ⟨by rw [htop]; exact n₁, n₂, fun x hx i hi e => ?_⟩
        rw [(hl.spares.cells r hr fun k hk₀ => hn _ (hiq hk₀)).1] at hx
        rcases split hi.2 with h' | ⟨j, g₁, g₂, rfl⟩
        · rw [joint_old h'] at e; exact absurd (n₃ x hx i ⟨hi.1, h'⟩ e) (Pat.unlent hsolo i)
        · rw [joint_new g₁] at e
          obtain ⟨_, hy, -⟩ := h.pinned.2 hsolo r hr x hx
          have := lt_of_getElem? hy; have := hnew g₁ g₂
          have : x < st.S.A.length := lt_of_getElem? hy
          omega
      · obtain ⟨e₁, e₃⟩ := hl.lodged r z hr hz
        refine ⟨fun e => ?_, fun k hk e => ?_, by rw [e₃]; nofun⟩
        · rw [e, htop] at e₁
          have := hw.frames.2.2 _ h.live
          have : (st.S.view c).top < st.S.nF := this
          have e₁ : st.S.nF ≤ (st.S.view c).top := e₁
          omega
        · rw [e] at e₁
          have e₁ : st.S.P.length ≤ π k := e₁
          have := hf.lenP k hk
          omega }

end

end Ern.Corpus.ControlFlow.Roles
