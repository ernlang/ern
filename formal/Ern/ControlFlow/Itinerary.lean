import Ern.ControlFlow.Nursery

/-!
# The committed suffix of a launch, position by position (B7.3; B7.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.3, B7.4, B7.6. The positions are those of the plan: the ends of the reservations to replace, the acquisitions, the creation, then the ends of the kept witnesses.

* `Itinerary`: the position that is reached, with what is still to do and what is acquired;
* `Warranted`: the invariant of the suffix, indexed by the position; the conditions say nothing of the success of a request;
* `Itinerary.Due`: the request at the position; `warranted_due`: it is legal; `warranted_own`, `warranted_foreign`: a step of the context leads to the next position, a step of another context keeps the position;
* `Suite`, `suite_assured`: on every interleaving, whatever its length, each request of the suffix is legal where it is issued.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- The position in the committed suffix of a launch (B7.3, steps 3 to 5): before the creation, the ends and the acquisitions that remain, with what is acquired; after it, the kept witnesses that remain. -/
inductive Itinerary where
  | before (ends : List (Nat × Nat)) (takes : List (Nat × Nat × Mode)) (got : List (Nat × Nat × Mode))
  | after (left : List (Nat × Nat × Mode))

/-- What an acquisition on the place `q` is for a source `p`: its witness, or an access to leaves that are apart (B7.3, table; B7.4). -/
def ApartFrom (S : SC) (p q : Nat) : Prop := ∀ l ∈ region S q, l ∉ region S p

/-- **The parameters of the creation** (B7.3, table; B7.4): each one is a kept reservation, or an acquired access that is not the witness of a source; the witnesses `left` are the others. -/
structure Cedes (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (got : List (Nat × Nat × Mode)) (ps : List Nat) (left : List (Nat × Nat × Mode)) : Prop where
  given : ∀ p ∈ ps, p ∈ kept.map (·.1) ∨ ∃ x ∈ got, x.1 = p ∧ ∀ v ∈ vs, v.2.1 ≠ x.2.1
  sub : left.Sublist got
  others : ∀ x ∈ left, x.1 ∉ ps

/-- **The invariant of the committed suffix before the creation** (B7.4): what remains is due; each value moves alone and is in the storage of the frame; its provider at the start of the transfers is known: the one that the frame has, or its witness, taken or to take. Nothing is said of the success of a request. -/
structure Warranted (Θ : Contracts) (st : Shared) (c f : Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (ends : List (Nat × Nat)) (takes got : List (Nat × Nat × Mode)) : Prop where
  quiet : Lockless Θ st vs
  top : (st.S.view c).top = f
  casting : Casting st c f ends takes kept got
  order : ends ≠ [] → got = []
  usable : ∀ x ∈ takes, st.S.flat.Usable x.2.1
  origins : ∀ x ∈ got, ∃ o, (∀ y, st.S.A[x.1]? = some y → y.origin = some o) ∧ Swayed st.S c f [x.1] o x.2.1
  clear : ∀ x ∈ takes, ∀ y ∈ got, ApartFrom st.S x.2.1 y.2.1
  values : ∀ v ∈ vs, Cargo Θ.ks.toK st.S v.2.1 ∧ AtHome st.S f v.2.1 ∧ ∀ l ∈ region st.S v.2.1, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized
  provided : ∀ v ∈ vs, (∃ a, Swayed st.S c f (ends.map (·.1)) a v.2.1) ∧ (∀ x ∈ takes ++ got, ApartFrom st.S v.2.1 x.2.1) ∨ ∃ x ∈ takes ++ got, x.2.1 = v.2.1 ∧ x.2.2 = .modify
  parted : ∀ v ∈ vs, (∀ x ∈ kept, ApartFrom st.S v.2.1 x.2) ∧ ∀ x ∈ takes ++ got, x.2.1 = v.2.1 ∨ ApartFrom st.S v.2.1 x.2.1
  shapes : ∀ v ∈ vs, SameShape (spawnCreate st.S c (s.at st.S.P.length)).P v.2.1 (st.S.P.length + v.2.2)
  apart : vs.Pairwise fun v w => ¬ overlap st.S.P w.2.1 v.2.1

section
variable {st st' : Shared} {a c f : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {kept ends : List (Nat × Nat)} {takes got : List (Nat × Nat × Mode)}

/-- An acquired `Modify` is itself a provider with its own mode on its place (S1 §43, §60). -/
theorem Acquired.swayed {t p : Nat} (h : Acquired st.S f t p .modify) (hf : f ∈ st.S.stk c) : Swayed st.S c f [] t p := by
  obtain ⟨ls, ⟨y, hy, ya, yo, yh, ym, rfl⟩, hls⟩ := h.held
  exact ⟨⟨y, hy, ya, ym, yh, fun l hl => (hls l).2 hl⟩, fun l _ j z _ _ hj _ => absurd hj (h.childless.not_anc _ j (Nat.lt_succ_self j)), .inr (h.secluded hf), h.place⟩

/-- After an O1 from it on the same place, a provider keeps its own mode below the acquired authority only (S1 §60, effect). -/
theorem swayed_own {b p : Nat} {m : Mode} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c (.derive b p m : Demand Θ) st o w st') (h : Swayed st.S c f [] b p) : Swayed st'.S c f [st.S.A.length] b p := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hA : st'.S.A = st.S.A ++ [⟨m, some b, region st.S p, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  have get : ∀ {j y'}, st.S.A[j]? = some y' → st'.S.A[j]? = some y' := fun hy' => by rw [hA, List.getElem?_append_left (lt_of_getElem? hy')]; exact hy'
  obtain ⟨y, hy, ya, ym, yh, yc⟩ := h.get
  have hreg := succ_region hk hs h.place
  refine ⟨⟨y, get hy, ya, ym, yh, fun l hl => yc l ((hreg l).1 hl)⟩, fun l hl j z hz za hj hlz => ?_, ?_, Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩
  · by_cases hlt : j < st.S.A.length
    · have hz₀ : st.S.A[j]? = some z := by rw [hA, List.getElem?_append_left hlt] at hz; exact hz
      refine absurd (h.clear l ((hreg l).1 hl) j z hz₀ za ?_ hlz) List.not_mem_nil
      have : st'.S.flat.ancs j = st.S.flat.ancs j := chain_congr fun i hi => by
        have hi' := Nat.lt_of_le_of_lt hi hlt
        show S3.org _ _ = S3.org _ _
        unfold S3.org
        rw [show st'.S.flat.A[i]? = st.S.flat.A[i]? from by show st'.S.A[i]? = st.S.A[i]?; rw [hA, List.getElem?_append_left hi']]
      rw [← this]; exact hj
    · have : j < st.S.A.length + 1 := by have := lt_of_getElem? hz; rw [hA] at this; simpa using this
      rw [show j = st.S.A.length by omega]; exact .head _
  · rcases h.firm with hr | hsec
    · exact .inl fun y' hy' => by cases hy'.symm.trans (get hy); exact hr y hy
    · exact .inr (secluded_own hk hk' hs hsec id ⟨y, get hy, ya⟩)

/-- The ends and the acquisitions keep the places, and what is usable (S1 §60, §62, effects). -/
theorem suffix_places (hs : Succ c d st o w st') (hd : (∃ r, d = .release r) ∨ ∃ b q m, d = .derive b q m) : st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead ∧ st'.S.C = st.S.C ∧ st'.L = st.L := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hL := hs.2.2.2.2.1
  rcases hd with ⟨r, rfl⟩ | ⟨b, q, m, rfl⟩
  · exact ⟨by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl, by rw [hS]; show (releaseEff _ _).dead = _; unfold releaseEff; split <;> rfl, by rw [hS]; rfl, hL⟩
  · exact ⟨by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, hL⟩

theorem suffix_usable (hs : Succ c d st o w st') (hd : (∃ r, d = .release r) ∨ ∃ b q m, d = .derive b q m) {p : Nat} (h : st.S.flat.Usable p) : st'.S.flat.Usable p := by
  obtain ⟨hP, hD, hC, -⟩ := suffix_places hs hd
  have hstk : ∀ c, st'.S.stk c = st.S.stk c := fun c => by unfold SC.stk; rw [hC]
  have : st'.S.frames = st.S.frames := by unfold SC.frames; rw [hC, funext hstk]
  exact (S3.Usable.congr hP this hD).2 h

/-- What the own steps of the suffix keep of the values and of the shapes. -/
theorem Warranted.steady (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hd : (∃ r, d = .release r) ∨ ∃ b q m, d = .derive b q m) (hB : Billed Θ st.S.P c s vs) (h : Warranted Θ st c f s vs kept ends takes got) :
    (∀ v ∈ vs, Cargo Θ.ks.toK st'.S v.2.1 ∧ AtHome st'.S f v.2.1 ∧ ∀ l ∈ region st'.S v.2.1, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized) ∧
      (∀ v ∈ vs, SameShape (spawnCreate st'.S c (s.at st'.S.P.length)).P v.2.1 (st'.S.P.length + v.2.2)) := by
  obtain ⟨hP, hD, hC, hL⟩ := suffix_places hs hd
  have hu : ∀ {p}, st.S.flat.Usable p → st'.S.flat.Usable p := suffix_usable hs hd
  have hreg : ∀ p, region st'.S p = region st.S p := fun p => by unfold region; rw [hP]
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨h₁, h₂, h₃⟩ := h.values v hv
    refine ⟨cargo_step hk hs h₁ ?_ (hu h₁.usable) hk', atHome_step hs h₂, by rw [hreg]; exact h₃⟩
    rcases hd with ⟨r, rfl⟩ | ⟨b, q, m, rfl⟩ <;> exact fun t ht => absurd ht List.not_mem_nil
  · have hstk := suffix_stack hk hs hd
    exact shapes_step hk hk' hs (List.ne_nil_of_mem h.casting.frame) (by rw [hstk]; exact List.ne_nil_of_mem h.casting.frame) hB hv (h.values v hv).1.usable.lt (h.shapes v hv)

/-- An own step that changes no registry keeps the locks as they are, with their invariant (S2 C23). -/
theorem _root_.Ern.ControlFlow.Lockless.steady (h : Lockless Θ st vs) (hdd : DDSound Θ.ks.toK) (hs : Succ a d st o w st') (hk : KInvCA st.S) (hL : st'.L = st.L) : Lockless Θ st' vs :=
  ⟨(trace_inv hdd (succ_trace hs).restricted hk h.1).2, h.2.imp hL.trans id⟩

/-- **An O3 of the suffix** (B7.3, step 3; S1 §62): legal at its position, and it leads to the next one. -/
theorem Warranted.release {x : Nat × Nat} (hdd : DDSound Θ.ks.toK) (hE : ReservationsEnd Θ) (hk : KInvCA st.S) (hB : Billed Θ st.S.P c s vs) (h : Warranted Θ st c f s vs kept (x :: ends) takes got) :
    Legal c (.release x.1 : Demand Θ) st ∧ (∀ {st' : Shared} {o : Obs} {w : Edge × Option LVal}, KInvCA st'.S → Succ c (.release x.1 : Demand Θ) st o w st' → Warranted Θ st' c f s vs kept ends takes got) := by
  obtain ⟨h₁, h₂⟩ := casting_release hE hk h.top h.casting
  refine ⟨h₁, fun {st' o w} hk' hs => ?_⟩
  have hd : (∃ r, (.release x.1 : Demand Θ) = .release r) ∨ ∃ b q m, (.release x.1 : Demand Θ) = .derive b q m := .inl ⟨_, rfl⟩
  obtain ⟨hP, hD, hC, hL⟩ := suffix_places hs hd
  obtain ⟨hv, hsh⟩ := h.steady hk hk' hs hd hB
  have hreg : ∀ p, region st'.S p = region st.S p := fun p => by unfold region; rw [hP]
  have hgot : got = [] := h.order (by simp)
  subst hgot
  have hap : ∀ {p q}, ApartFrom st'.S p q ↔ ApartFrom st.S p q := fun {p q} => by unfold ApartFrom; rw [hreg, hreg]
  have hu : ∀ {p}, st.S.flat.Usable p → st'.S.flat.Usable p := suffix_usable hs hd
  refine ⟨h.quiet.steady hdd hs hk hL, (top_same (suffix_stack hk hs hd) h.casting.frame).trans h.top, h₂ hk' hs, fun _ => rfl, fun y hy => hu (h.usable y hy), nofun, nofun, hv, fun v hv => ?_, fun v hv => ?_, hsh, ?_⟩
  · rcases h.provided v hv with ⟨⟨b, h₁⟩, h₂⟩ | h₁
    · exact .inl ⟨⟨b, swayed_release hk hk' hs (h.casting.due x (.head _)) h₁⟩, fun y hy => hap.2 (h₂ y hy)⟩
    · exact .inr h₁
  · obtain ⟨h₁, h₂⟩ := h.parted v hv
    exact ⟨fun y hy => hap.2 (h₁ y hy), fun y hy => (h₂ y hy).imp id hap.2⟩
  · rw [hP]; exact h.apart

/-- **An O1 of the suffix** (B7.3, step 3; S1 §60): legal at its position, and it leads to the next one. The witness of a source is from then on its provider. -/
theorem Warranted.derive {y : Nat × Nat × Mode} (hdd : DDSound Θ.ks.toK) (hk : KInvCA st.S) (hb : IdsBound st.S) (hB : Billed Θ st.S.P c s vs) (h : Warranted Θ st c f s vs kept [] (y :: takes) got) :
    Legal c (.derive y.1 y.2.1 y.2.2 : Demand Θ) st ∧ (∀ {st' : Shared} {o : Obs} {w : Edge × Option LVal}, KInvCA st'.S → Succ c (.derive y.1 y.2.1 y.2.2 : Demand Θ) st o w st' → Warranted Θ st' c f s vs kept [] takes (got ++ [(st.S.A.length, y.2.1, y.2.2)])) := by
  obtain ⟨h₁, h₂⟩ := casting_derive hk h.quiet.1 hb h.top h.casting (h.usable y (.head _))
  refine ⟨h₁, fun {st' o w} hk' hs => ?_⟩
  have hd : (∃ r, (.derive y.1 y.2.1 y.2.2 : Demand Θ) = .release r) ∨ ∃ b q m, (.derive y.1 y.2.1 y.2.2 : Demand Θ) = .derive b q m := .inr ⟨_, _, _, rfl⟩
  obtain ⟨hP, hD, hC, hL⟩ := suffix_places hs hd
  obtain ⟨hv, hsh⟩ := h.steady hk hk' hs hd hB
  have hreg : ∀ p, region st'.S p = region st.S p := fun p => by unfold region; rw [hP]
  have hap : ∀ {p q}, ApartFrom st'.S p q ↔ ApartFrom st.S p q := fun {p q} => by unfold ApartFrom; rw [hreg, hreg]
  have hu : ∀ {p}, st.S.flat.Usable p → st'.S.flat.Usable p := suffix_usable hs hd
  have sym : ∀ {S : SC} {p q}, ApartFrom S p q → ApartFrom S q p := fun h l h₁ h₂ => h l h₂ h₁
  have hyp := h.casting.providers y (.head _)
  have hpair := List.pairwise_cons.1 h.casting.apart
  have hA : st'.S.A = st.S.A ++ [⟨y.2.2, some y.1, region st.S y.2.1, .frame (st.S.view c).top, true⟩] := by rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; rfl
  refine ⟨h.quiet.steady hdd hs hk hL, (top_same (suffix_stack hk hs hd) h.casting.frame).trans h.top, h₂ hk' hs, fun hn => absurd rfl hn, fun z hz => hu (h.usable z (.tail _ hz)), fun x hx => ?_, fun x hx z hz => ?_, hv, fun v hv => ?_, fun v hv => ?_, hsh, ?_⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨o', g₁, g₂⟩ := h.origins x hx
      refine ⟨o', fun z hz => g₁ z ?_, swayed_derive hk hk' hs (h.clear y (.head _) x hx) g₂⟩
      rwa [hA, List.getElem?_append_left (h.casting.acquired x hx).lt] at hz
    · cases List.mem_singleton.1 hx
      refine ⟨y.1, fun z hz => ?_, swayed_own hk hk' hs hyp⟩
      rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hz
      cases hz; rfl
  · rcases List.mem_append.1 hz with hz | hz
    · exact hap.2 (h.clear x (.tail _ hx) z hz)
    · cases List.mem_singleton.1 hz
      exact hap.2 (sym (hpair.1 x hx).2)
  · have move : ∀ {z}, z ∈ (y :: takes) ++ got → ∃ z' ∈ takes ++ (got ++ [(st.S.A.length, y.2.1, y.2.2)]), z'.2 = z.2 := fun {z} hz => by
      rcases List.mem_append.1 hz with hz | hz
      · rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨_, List.mem_append_right _ (List.mem_append_right _ (.head _)), rfl⟩
        · exact ⟨z, List.mem_append_left _ hz, rfl⟩
      · exact ⟨z, List.mem_append_right _ (List.mem_append_left _ hz), rfl⟩
    rcases h.provided v hv with ⟨⟨b, h₁⟩, h₂⟩ | ⟨z, hz, h₁, h₂⟩
    · refine .inl ⟨⟨b, swayed_derive hk hk' hs (sym (h₂ y (.head _))) h₁⟩, fun z hz => hap.2 ?_⟩
      rcases List.mem_append.1 hz with hz | hz
      · exact h₂ z (List.mem_append_left _ (.tail _ hz))
      · rcases List.mem_append.1 hz with hz | hz
        · exact h₂ z (List.mem_append_right _ hz)
        · cases List.mem_singleton.1 hz; exact h₂ y (.head _)
    · obtain ⟨z', hz', e⟩ := move hz
      exact .inr ⟨z', hz', by rw [e]; exact h₁, by rw [e]; exact h₂⟩
  · obtain ⟨h₁, h₂⟩ := h.parted v hv
    refine ⟨fun z hz => hap.2 (h₁ z hz), fun z hz => ?_⟩
    rcases List.mem_append.1 hz with hz | hz
    · exact (h₂ z (List.mem_append_left _ (.tail _ hz))).imp id hap.2
    · rcases List.mem_append.1 hz with hz | hz
      · exact (h₂ z (List.mem_append_right _ hz)).imp id hap.2
      · cases List.mem_singleton.1 hz; exact (h₂ y (.head _)).imp id hap.2
  · rw [hP]; exact h.apart

/-- Before the creation each value has its provider at the frame, in every case (B7.3, R2; S1 §63.3): the one that it has, that of its witness to take, or its witness. -/
theorem Warranted.provider (h : Warranted Θ st c f s vs kept ends takes got) {v : Nat × Nat × Nat} (hv : v ∈ vs) : ∃ b, Swayed st.S c f (ends.map (·.1)) b v.2.1 := by
  rcases h.provided v hv with ⟨h₁, -⟩ | ⟨x, hx, h₁, h₂⟩
  · exact h₁
  · rcases List.mem_append.1 hx with hx | hx
    · exact ⟨x.1, h₁ ▸ h.casting.providers x hx⟩
    · have := (h.casting.acquired x hx)
      rw [h₂, h₁] at this
      obtain ⟨g₁, g₂, g₃, g₄⟩ := this.swayed h.casting.frame
      exact ⟨x.1, g₁, fun l hl j z hz za hj hlz => absurd (g₂ l hl j z hz za hj hlz) List.not_mem_nil, g₃, g₄⟩

/-- **The creation of the suffix** (B7.3, step 4; B7.5): the creator is ready once the ends and the acquisitions are done. -/
theorem Warranted.consigned {ps : List Nat} {left : List (Nat × Nat × Mode)} (h : Warranted Θ st c f s vs kept [] [] got) (hps : Cedes vs kept got ps left) : Consigned Θ st c f ps s vs kept got := by
  have hlt : ∀ x ∈ got, x.1 < st.S.A.length := fun x hx => (h.casting.acquired x hx).lt
  refine ⟨h.quiet, h.top, h.casting, fun p hp => ?_, fun v hv => ?_, h.shapes, h.apart⟩
  · rcases hps.given p hp with hk | ⟨x, hx, h₁, h₂⟩
    · obtain ⟨x, hx, h₁⟩ := List.mem_map.1 hk
      exact .inl ⟨x, hx, h₁, fun v hv l hl => (h.parted v hv).1 x hx l hl⟩
    · obtain ⟨o', g₁, g₂⟩ := h.origins x hx
      refine .inr ⟨x, hx, h₁, ⟨o', fun ho => ?_, by rw [← h₁]; exact g₁, by rw [← h₁]; exact g₂⟩, fun v hv l hl => ?_⟩
      · -- the provider has an active derivative, so it is no parameter
        obtain ⟨_, ⟨y, hy, ya, -⟩, -⟩ := (h.casting.acquired x hx).held
        have no : ∀ {t p : Nat} {m : Mode}, Acquired st.S f t p m → t ≠ o' := fun ha e => ha.childless x.1 y hy (e ▸ g₁ y hy)
        rcases hps.given o' ho with hk | ⟨z, hz, e, -⟩
        · obtain ⟨z, hz, e⟩ := List.mem_map.1 hk
          exact no (acquired_outstanding.2 (h.casting.yields z hz)) e
        · exact no (h.casting.acquired z hz) e
      · exact ((h.parted v hv).2 x hx).elim (fun e => absurd e.symm (h₂ v hv)) fun hap => hap l hl
  · obtain ⟨h₁, h₂, h₃⟩ := h.values v hv
    exact ⟨h₁, h.provider hv, h₂, h₃⟩

/-- **A step of another context keeps the position** (B7.4), between two replacements included: only an O5 on what the protocol has reserved is excluded, and a second capability on a `Confined` leaf. -/
theorem Warranted.foreign (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hB : Billed Θ st.S.P c s vs) (hL' : Lockless Θ st' vs) (hs : Succ a d st o w st') (hac : a ≠ c) (hcf : ConfinedOnce Θ.ks st)
    (hP4 : ∀ b q x, d = .depend b q x → x ∉ ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1))) (h : Warranted Θ st c f s vs kept ends takes got) : Warranted Θ st' c f s vs kept ends takes got := by
  have hf := h.casting.frame
  have hC := casting_foreign hk hk' hs hac hP4 h.casting
  have hR : ∀ r ∈ ends.map (·.1), ∃ z, st.S.A[r]? = some z ∧ z.holder = .frame f ∧ z.mode = .observe := fun r hr => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    obtain ⟨_, ⟨y, hy, -, -, yh, ym, -⟩, -⟩ := (h.casting.due x hx).held
    exact ⟨y, hy, yh, ym⟩
  have hreg : ∀ {p}, p < st.S.P.length → region st'.S p = region st.S p := fun hp => (succ_extends hs).region_eq hp
  have hlt : ∀ v ∈ vs, v.2.1 < st.S.P.length := fun v hv => (h.values v hv).1.usable.lt
  have hap : ∀ {p q}, p < st.S.P.length → q < st.S.P.length → (ApartFrom st'.S p q ↔ ApartFrom st.S p q) := fun hp hq => by unfold ApartFrom; rw [hreg hp, hreg hq]
  have hpl : ∀ x ∈ takes ++ got, x.2.1 < st.S.P.length := fun x hx => (List.mem_append.1 hx).elim (fun hx => (h.casting.providers x hx).place) fun hx => (h.casting.acquired x hx).place
  have key : ∀ v ∈ vs, ∃ b, Cargo Θ.ks.toK st'.S v.2.1 ∧ Swayed st'.S c f (ends.map (·.1)) b v.2.1 ∧ AtHome st'.S f v.2.1 ∧ (∀ l ∈ region st'.S v.2.1, Ordinary Θ l ∧ Θ.ks.SharedDiscipline l ≠ some .synchronized) ∧ region st'.S v.2.1 = region st.S v.2.1 ∧ ∀ l ∈ region st.S v.2.1, st'.V l = st.V l := fun v hv => by
    obtain ⟨h₁, h₂, h₃⟩ := h.values v hv
    obtain ⟨b, h₄⟩ := h.provider hv
    exact ⟨b, value_foreign hk hk' (h.quiet.empty hv) (hL'.empty hv) hs hac hcf hf hC.frame h₁ h₄ hR h₂ h₃⟩
  refine ⟨hL', (top_same (foreign_stack hk hs (Ne.symm hac) (List.ne_nil_of_mem hf)) hf).trans h.top, hC, h.order, fun x hx => ?_, fun x hx => ?_, fun x hx y hy => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, ?_⟩
  · have hp := hC.providers x hx
    have hR' : ∀ r ∈ ends.map (·.1), ∀ z, st'.S.A[r]? = some z → z.active = true → z.mode = .observe := fun r hr z hz za => by
      obtain ⟨y, hy, -, h₁⟩ := hR r hr
      rw [(succ_auth hs hy hz za).mode]; exact h₁
    obtain ⟨l, hl⟩ := exists_mem_footprint (s := st'.S.flat) hk'.1.1.2 _ x.2.1 (Nat.lt_succ_self _) hp.place
    exact usable_of_part hk'.1.1.2 (mem_footprint.1 hl).2.2 (cap_usable hk' (hp.capable hC.frame hR' l hl))
  · obtain ⟨o', g₁, g₂⟩ := h.origins x hx
    exact ⟨o', origin_foreign hk hk' hs hac hf (h.casting.acquired x hx) (hC.acquired x hx) g₁ g₂⟩
  · exact (hap (hpl x (List.mem_append_left _ hx)) (hpl y (List.mem_append_right _ hy))).2 (h.clear x hx y hy)
  · obtain ⟨-, g₁, -, g₃, g₄, -⟩ := key v hv; exact ⟨g₁, g₃, g₄⟩
  · rcases h.provided v hv with ⟨⟨b, h₁⟩, h₂⟩ | h₁
    · obtain ⟨k₁, k₂, k₃⟩ := h.values v hv
      exact .inl ⟨⟨b, (value_foreign hk hk' (h.quiet.empty hv) (hL'.empty hv) hs hac hcf hf hC.frame k₁ h₁ hR k₂ k₃).2.1⟩, fun x hx => (hap (hlt v hv) (hpl x hx)).2 (h₂ x hx)⟩
    · exact .inr h₁
  · obtain ⟨h₁, h₂⟩ := h.parted v hv
    exact ⟨fun x hx => (hap (hlt v hv) (h.casting.yields x hx).place).2 (h₁ x hx), fun x hx => (h₂ x hx).imp id (hap (hlt v hv) (hpl x hx)).2⟩
  · exact shapes_step hk hk' hs (List.ne_nil_of_mem hf) (List.ne_nil_of_mem hC.frame) hB hv (hlt v hv) (h.shapes v hv)
  · exact h.apart.imp_of_mem fun {v w} hv hw h' ⟨l, h₁, h₂⟩ => h' ⟨l, by have : l ∈ region st'.S w.2.1 := h₁; rwa [hreg (hlt w hw)] at this, by have : l ∈ region st'.S v.2.1 := h₂; rwa [hreg (hlt v hv)] at this⟩

end

/-! ## The whole suffix, on every interleaving (B7.3; B7.4) -/

/-- **The invariant at a position** (B7.4): before the creation, the one above; after it, the kept witnesses are still due, and nothing else. -/
def Itinerary.Holds (Θ : Contracts) (c f : Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (st : Shared) : Itinerary → Prop
  | .before ends takes got => Warranted Θ st c f s vs kept ends takes got
  | .after left => (st.S.view c).top = f ∧ Casting st c f [] [] [] left

/-- **The request that a position issues** (B7.3, steps 3 to 5): in the order of the plan, the ends, then the acquisitions, then one creation, then the ends of the kept witnesses. -/
inductive Itinerary.Due (Θ : Contracts) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) : Itinerary → Demand Θ → Prop
  | release (x : Nat × Nat) (ends : List (Nat × Nat)) (takes got : List (Nat × Nat × Mode)) : Due Θ s vs kept (.before (x :: ends) takes got) (.release x.1)
  | derive (y : Nat × Nat × Mode) (takes got : List (Nat × Nat × Mode)) : Due Θ s vs kept (.before [] (y :: takes) got) (.derive y.1 y.2.1 y.2.2)
  | launch (got : List (Nat × Nat × Mode)) (ps : List Nat) (left : List (Nat × Nat × Mode)) : Cedes vs kept got ps left → Due Θ s vs kept (.before [] [] got) (.launch ps s vs)
  | witness (x : Nat × Nat × Mode) (left : List (Nat × Nat × Mode)) : Due Θ s vs kept (.after (x :: left)) (.release x.1)

/-- One step while the context `c` runs its committed suffix: its own request, which leads to the next position, or a step of another context that respects `Q`. -/
inductive Pace (Q : Shared → Itinerary → Demand Θ → Shared → Prop) (c : Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) : Shared × Itinerary → Shared × Itinerary → Prop
  | release {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (x : Nat × Nat) (ends : List (Nat × Nat)) (takes got : List (Nat × Nat × Mode)) : Succ c (.release x.1 : Demand Θ) st o w st' → Pace Q c s vs kept (st, .before (x :: ends) takes got) (st', .before ends takes got)
  | derive {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (y : Nat × Nat × Mode) (takes got : List (Nat × Nat × Mode)) : Succ c (.derive y.1 y.2.1 y.2.2 : Demand Θ) st o w st' →
      Pace Q c s vs kept (st, .before [] (y :: takes) got) (st', .before [] takes (got ++ [(st.S.A.length, y.2.1, y.2.2)]))
  | launch {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (got : List (Nat × Nat × Mode)) (ps : List Nat) (left : List (Nat × Nat × Mode)) : Cedes vs kept got ps left → Succ c (.launch ps s vs : Demand Θ) st o w st' → Pace Q c s vs kept (st, .before [] [] got) (st', .after left)
  | witness {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (x : Nat × Nat × Mode) (left : List (Nat × Nat × Mode)) : Succ c (.release x.1 : Demand Θ) st o w st' → Pace Q c s vs kept (st, .after (x :: left)) (st', .after left)
  | other {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (a : Nat) (d : Demand Θ) (i : Itinerary) : a ≠ c → Succ a d st o w st' → Q st i d st' → Pace Q c s vs kept (st, i) (st', i)

/-- What is reached from a position, by any number of steps. -/
inductive Paces (Q : Shared → Itinerary → Demand Θ → Shared → Prop) (c : Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (σ : Shared × Itinerary) : Shared × Itinerary → Prop
  | refl : Paces Q c s vs kept σ σ
  | tail {σ' σ'' : Shared × Itinerary} : Paces Q c s vs kept σ σ' → Pace Q c s vs kept σ' σ'' → Paces Q c s vs kept σ σ''

/-- The authorities that the protocol has made and that are still there, at a position. -/
def Itinerary.names (kept : List (Nat × Nat)) : Itinerary → List Nat
  | .before ends _ got => ends.map (·.1) ++ (kept.map (·.1) ++ got.map (·.1))
  | .after left => left.map (·.1)

/-- What the others respect while the suffix runs (B7.2.5; B7.22): no O5 to an authority that the protocol has made; at most one context with a capability on each `Confined` leaf; and no lock is registered if a value is transferred. The first two are facts of an accepted program (`concurrent_forbears`). -/
def Forbears (Θ : Contracts) (vs : List (Nat × Nat × Nat)) (kept : List (Nat × Nat)) (st : Shared) (i : Itinerary) (d : Demand Θ) (st' : Shared) : Prop :=
  ConfinedOnce Θ.ks st ∧ Lockless Θ st' vs ∧ ∀ b q x, d = .depend b q x → x ∉ i.names kept

section
variable {c f : Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {kept : List (Nat × Nat)} {σ σ' : Shared × Itinerary}

/-- **The request at a position is legal** (B7.3; B7.4), whatever the position. -/
theorem Itinerary.legal {st : Shared} {i : Itinerary} {d : Demand Θ} (hdd : DDSound Θ.ks.toK) (hE : ReservationsEnd Θ) (hk : KInvCA st.S) (hb : IdsBound st.S) (hB : Billed Θ st.S.P c s vs) (h : i.Holds Θ c f s vs kept st) (hd : i.Due Θ s vs kept d) : Legal c d st := by
  cases hd with
  | release x ends takes got => exact (Warranted.release hdd hE hk hB h).1
  | derive y takes got => exact (Warranted.derive hdd hk hb hB h).1
  | launch got ps left hps => exact (Warranted.consigned h hps).legal hk hB
  | witness x left => exact (casting_witness hE hk h.1 h.2).1

/-- **Each request of the committed suffix is legal where it is issued, on every interleaving** (B7.3; B7.4; B7.6, third consequence): from the invariant at the boundary, whatever the own steps and the steps of the others in between, up to the last O3 of a kept witness, which does not wait for the created context. No legality is assumed. -/
theorem suite_legal (hE : ReservationsEnd Θ) (hdd : DDSound Θ.ks.toK) (hB : Billed Θ σ.1.S.P c s vs) (hk : KInvCA σ.1.S) (hb : IdsBound σ.1.S) (h : σ.2.Holds Θ c f s vs kept σ.1) (hr : Paces (Forbears Θ vs kept) c s vs kept σ σ') :
    KInvCA σ'.1.S ∧ σ'.2.Holds Θ c f s vs kept σ'.1 ∧ ∀ d : Demand Θ, σ'.2.Due Θ s vs kept d → Legal c d σ'.1 := by
  have key : KInvCA σ'.1.S ∧ IdsBound σ'.1.S ∧ Extends σ.1.S.P σ'.1.S.P ∧ σ'.2.Holds Θ c f s vs kept σ'.1 := by
    induction hr with
    | refl => exact ⟨hk, hb, .refl _, h⟩
    | tail _ hs ih =>
      obtain ⟨hk₁, hb₁, he, h₁⟩ := ih
      have hB₁ := fun {S : SC} (he : Extends σ.1.S.P S.P) => (⟨hB.locals, hB.roots, hB.distinct, fun U hU => hB.types U (he.trans hU)⟩ : Billed Θ S.P c s vs)
      have next : ∀ {b : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}, KInvCA st.S → IdsBound st.S → Succ b d st o w st' → KInvCA st'.S ∧ IdsBound st'.S := fun hk hb hs =>
        ⟨lrun_kInvCA hdd (succ_trace hs).restricted.run hk, succ_idsBound hdd hk hs hb⟩
      cases hs with
      | release x ends takes got hs => obtain ⟨g₁, g₂⟩ := next hk₁ hb₁ hs; exact ⟨g₁, g₂, he.trans (succ_extends hs), (Warranted.release hdd hE hk₁ (hB₁ he) h₁).2 g₁ hs⟩
      | derive y takes got hs => obtain ⟨g₁, g₂⟩ := next hk₁ hb₁ hs; exact ⟨g₁, g₂, he.trans (succ_extends hs), (Warranted.derive hdd hk₁ hb₁ (hB₁ he) h₁).2 g₁ hs⟩
      | launch got ps left hps hs =>
        obtain ⟨g₁, g₂⟩ := next hk₁ hb₁ hs
        have h₁ : Warranted Θ _ c f s vs kept [] [] got := h₁
        have hstk := (succ_stk hk₁ hs) c (Nat.ne_of_lt (ReparentAux.stk_lt h₁.casting.frame))
        exact ⟨g₁, g₂, he.trans (succ_extends hs), (top_same hstk h₁.casting.frame).trans h₁.top, casting_launch hk₁ hs h₁.casting hps.sub hps.others⟩
      | witness x left hs =>
        obtain ⟨g₁, g₂⟩ := next hk₁ hb₁ hs
        obtain ⟨t₁, t₂⟩ := h₁
        exact ⟨g₁, g₂, he.trans (succ_extends hs), (top_same (suffix_stack hk₁ hs (.inl ⟨_, rfl⟩)) t₂.frame).trans t₁, (casting_witness hE hk₁ t₁ t₂).2 hs⟩
      | other a d i hac hs hQ =>
        obtain ⟨g₁, g₂⟩ := next hk₁ hb₁ hs
        obtain ⟨hcf, hL, hP⟩ := hQ
        refine ⟨g₁, g₂, he.trans (succ_extends hs), ?_⟩
        cases i with
        | before ends takes got =>
          have h₁ : Warranted Θ _ c f s vs kept ends takes got := h₁
          exact h₁.foreign hk₁ g₁ (hB₁ he) hL hs hac hcf hP
        | after left =>
          obtain ⟨t₁, t₂⟩ := h₁
          exact ⟨(top_same (foreign_stack hk₁ hs (Ne.symm hac) (List.ne_nil_of_mem t₂.frame)) t₂.frame).trans t₁, casting_foreign hk₁ g₁ hs hac (by simpa [Itinerary.names] using hP) t₂⟩
  obtain ⟨g₁, g₂, he, g₃⟩ := key
  exact ⟨g₁, g₃, fun d hd => g₃ |> fun h => Itinerary.legal hdd hE g₁ g₂ ⟨hB.locals, hB.roots, hB.distinct, fun U hU => hB.types U (he.trans hU)⟩ h hd⟩

end

end Ern.ControlFlow
