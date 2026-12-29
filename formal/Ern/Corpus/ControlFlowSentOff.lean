import Ern.Corpus.ControlFlowTended

/-!
# Control flow corpus: a creation, on the pattern of its creator (test module)

* `spawn_facts`: what a C4 changes, for the creator and for the others;
* `Pat.give`: the pattern after the yields; `Here.sent`, `Among.sent`: the state after the creation contains it, and the creation touches the own things of its creator only (B7.1; B7.3; B7.5).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The pattern after the yield of the roles `ys` to the context whose frame is written `m` (B7.3; B7.5). -/
def Pat.give (p : Pat) (m : Nat) (ys : List Nat) : Pat := { p with A := mapI (fun i y => if i ∈ ys then { y with holder := .frame m } else y) 0 p.A }

section
variable {p : Pat} {α π κ : Nat → Nat} {st st' : Shared} {c m n : Nat} {ps ys : List Nat} {sh : UnitShape} {o : Obs} {w : Edge × Option LVal}

theorem Pat.give_get (i : Nat) : (p.give m ys).A[i]? = (p.A[i]?).map fun y => if i ∈ ys then { y with holder := .frame m } else y := by
  show (mapI _ 0 p.A)[i]? = _
  rw [getElem?_mapI]; simp

theorem Pat.give_len : (p.give m ys).A.length = p.A.length := by show (mapI _ 0 p.A).length = _; rw [length_mapI]

theorem Pat.give_org (i : Nat) : (p.give m ys).s.org i = p.s.org i := by
  show ((p.give m ys).A[i]?).bind _ = (p.A[i]?).bind _
  rw [Pat.give_get]
  cases p.A[i]? with
  | none => rfl
  | some y => simp only [Option.map_some, Option.bind_some]; split <;> rfl

/-- What a C4 without transfer changes (S2 C4). -/
structure Spawned (S S' : SC) (c : Nat) (ps : List Nat) (sh : UnitShape) : Prop where
  old : ∀ b < S.A.length, S'.A[b]? = (S.A[b]?).map fun y => if b ∈ ps then { y with holder := .frame S.nF } else y
  new : ∀ (b : Nat) (y : Authority), S.A.length ≤ b → S'.A[b]? = some y → y.origin = none ∧ y.holder = .frame S.nF
  auths : S.A.length ≤ S'.A.length
  places : S'.P = grafts S.P (.frame S.nF) sh
  init : ∀ l, S'.I l = if S.P.length ≤ l then .uninit else S.I l
  deps : ∀ l, S'.D l = if S.P.length ≤ l then [] else S.D l
  dead : ∀ l, S'.dead l = if S.P.length ≤ l then false else S.dead l
  pins : S'.pins = S.pins
  len : S'.C.length = S.C.length + 1
  stk : ∀ b, S'.stk b = if b < S.C.length then S.stk b else if b = S.C.length then [S.nF] else []
  life : ∀ b, lifeOf S b ≠ none → lifeOf S' b = lifeOf S b
  fresh : lifeOf S' S.C.length = some .live
  frames : ∀ f, f ∈ S'.frames ↔ f = S.nF ∨ f ∈ S.frames
  creator : c < S.C.length

theorem spawn_facts (hk : KInvCA st.S) (hc : st.S.stk c ≠ []) (hs : Succ c (.launch ps sh [] : Demand Θf) st o w st') :
    Spawned st.S st'.S c ps sh ∧ st'.V = st.V ∧ st'.L = st.L ∧ w = (.normal, some (.data [st.S.C.length])) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = spawnEff st.S c ps (sh.at st.S.P.length) := hS
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := enter_grafts st.S c ps sh
  have hAl : (entry st.S c ps).A.length = st.S.A.length := by show (mapI _ 0 st.S.A ++ []).length = _; simp [length_mapI]
  have hA : st'.S.A = mapI (fun j y => if j ∈ ps then { y with holder := .frame st.S.nF } else y) 0 st.S.A ++ (tops sh).map (fun i => ⟨.modify, none, footprint (grafts (entry st.S c ps).P (.frame st.S.nF) sh) ((entry st.S c ps).P.length + i), .frame st.S.nF, true⟩) := by
    rw [hS]; refine Eq.trans h₃ ?_
    exact congrArg (· ++ _) (List.append_nil _)
  have hlt : c < st.S.C.length := Nat.lt_of_not_le fun h => hc (by unfold SC.stk; rw [List.getElem?_eq_none h])
  have hC : st'.S.C = st.S.C ++ [⟨[st.S.nF], .live, (st.S.stk c).head?⟩] := by rw [hS]; rfl
  refine ⟨⟨fun b hb => ?_, fun b y hb hy => ?_, ?_, ?_, fun l => ?_, fun l => ?_, fun l => ?_, by rw [hS]; rfl, by rw [hC]; simp, fun b => by rw [hS]; exact PreservationAux.spawn_stk b, fun b hb => ?_, ?_, fun f => by rw [hS]; exact (PreservationAux.spawn_push hk.1.1.1 hc).mem f, hlt⟩,
    hs.2.2.2.1, hs.2.2.2.2.1, hs.2.2.2.2.2⟩
  · rw [hA, List.getElem?_append_left (by rw [length_mapI]; exact hb), getElem?_mapI]; simp
  · rw [hA, List.getElem?_append_right (by rw [length_mapI]; exact hb), List.getElem?_map] at hy
    obtain ⟨i, -, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨rfl, rfl⟩
  · rw [hA]; simp [length_mapI]
  · rw [hS]; exact h₁.trans (by rw [h₂])
  · rw [hS]; refine (h₄ l).trans ?_
    rw [h₂]; split
    · rfl
    · exact ite_eq_right ‹_›
  · rw [hS]; refine (h₅ l).trans ?_
    rw [h₂]; split
    · rfl
    · exact ite_eq_right ‹_›
  · rw [hS]; refine (h₆ l).trans ?_
    rw [h₂]; split
    · rfl
    · exact ite_eq_right ‹_›
  · have hbl := lifeOf_ne_none.1 hb
    unfold lifeOf; rw [hC, List.getElem?_append_left hbl]
  · unfold lifeOf; rw [hC, List.getElem?_append_right (Nat.le_refl _)]; simp

/-- The roles that the frame can yield: it holds them itself. -/
def Pat.holds (p : Pat) (i : Nat) : Prop := p.Inner i ∧ OptP (p.A[i]?) (fun y => y.active = true ∧ y.holder = .frame 1) False

instance Pat.decHolds (p : Pat) (i : Nat) : Decidable (p.holds i) := by unfold Pat.holds; infer_instance

theorem Pat.holds.row {i : Nat} (h : p.holds i) : ∃ y, p.A[i]? = some y ∧ y.active = true ∧ y.holder = .frame 1 := by
  obtain ⟨-, h⟩ := h
  cases hy : p.A[i]? with
  | none => rw [hy] at h; exact h.elim
  | some y => rw [hy] at h; exact ⟨y, rfl, h⟩

/-- An old place is usable after the creation exactly if it was. -/
theorem Spawned.usable {S S' : SC} (h : Spawned S S' c ps sh) (hw : WF3 S.flat) {q : Nat} (hq : q < S.P.length) : (S'.flat.Usable q ↔ S.flat.Usable q) ∧ S'.flat.pframe q = S.flat.pframe q := by
  have hold : ∀ {q}, q < S.P.length → S'.P[q]? = S.P[q]? := fun hq => by rw [h.places]; exact grafts_old hq
  have hdd : ∀ {q}, q < S.P.length → S'.dead q = S.dead q := fun hq => by rw [h.dead]; exact ite_eq_right (by omega)
  have hF : ∀ f, FrameOf S'.flat q f ↔ FrameOf S.flat q f := fun f => by
    constructor
    · intro hh
      induction hh with
      | frame h₁ h₂ => exact .frame ((hold hq).symm.trans h₁) h₂
      | place h₁ h₂ _ ih => exact .place ((hold hq).symm.trans h₁) h₂ (ih (hw.owners.2.1 _ _ _ ((hold hq).symm.trans h₁) h₂))
    · intro hh
      induction hh with
      | frame h₁ h₂ => exact .frame ((hold hq).trans h₁) h₂
      | place h₁ h₂ _ ih => exact .place ((hold hq).trans h₁) h₂ (ih (hw.owners.2.1 _ _ _ h₁ h₂))
  refine ⟨⟨fun hu => ?_, fun hu => grown_usable (fun q hq => hold hq) (fun q hq => hdd hq) (fun f hf => (h.frames f).2 (.inr hf)) hu⟩, Option.ext fun f => ?_⟩
  · clear hF
    induction hu with
    | @frame q n pl h₁ h₂ h₃ h₄ =>
      refine .frame ((hold hq).symm.trans h₁) ((hdd hq).symm.trans h₂) h₃ (((h.frames _).1 h₄).resolve_left fun e => ?_)
      have := hw.owners.1 q pl n ((hold hq).symm.trans h₁) h₃
      exact absurd (e ▸ this) (Nat.lt_irrefl _)
    | place h₁ h₂ h₃ _ ih => exact .place ((hold hq).symm.trans h₁) ((hdd hq).symm.trans h₂) h₃ (ih (hw.owners.2.1 _ _ _ ((hold hq).symm.trans h₁) h₃))
  · exact pframe_iff.trans ((hF f).trans pframe_iff.symm)

/-- **The state after a creation contains the pattern after the yields** (B7.3; B7.5; S2 C4), seen from the creator. -/
theorem Here.sent (h : Here p α π st c) (hsolo : p.solo = false) (hm : 2 ≤ m) (hys : ∀ i ∈ ys, p.holds i) (hs : Succ c (.launch (ys.map α) sh [] : Demand Θf) st o w st') : Here (p.give m ys) α π st' c := by
  have hk := h.kernel
  have hf := h.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨B, hB⟩ := running_stack hk h.live
  have hc : st.S.stk c ≠ [] := by rw [hB]; nofun
  obtain ⟨F, hV, hL, -⟩ := spawn_facts hk hc hs
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have hstk : st'.S.stk c = st.S.stk c := by rw [F.stk]; exact ite_eq_left F.creator
  have htop : (st'.S.view c).top = (st.S.view c).top := by rw [SC.view_top (hstk.trans hB)]
  have hnF : (st.S.view c).top < st.S.nF := hk.1.1.1.bound _ h.live
  have hold : ∀ {q}, q < st.S.P.length → st'.S.P[q]? = st.S.P[q]? := fun hq => by rw [F.places]; exact grafts_old hq
  have mem : ∀ i, p.Inner i → (α i ∈ ys.map α ↔ i ∈ ys) := fun i hi => ⟨fun hm => by
    obtain ⟨j, hj, e⟩ := List.mem_map.1 hm
    exact hf.injA j (hys j hj).1.2 i hi.2 e ▸ hj, List.mem_map_of_mem⟩
  have org : ∀ b < st.S.A.length, st'.S.flat.org b = st.S.flat.org b := fun b hb => by
    show (st'.S.A[b]?).bind _ = (st.S.A[b]?).bind _
    rw [F.old b hb]
    cases st.S.A[b]? with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some]; split <;> rfl
  have anc : ∀ b < st.S.A.length, st'.S.flat.ancs b = st.S.flat.ancs b := fun b hb => ancs_prefix (t := st.S.flat) (t' := st'.S.flat) org hb
  have lent : ∀ i, p.Lent i → (p.give m ys).Lent i := fun i ⟨_, hl⟩ => ⟨hsolo, by
    rw [Pat.give_get]
    cases hy : p.A[i]? with
    | none => rw [hy] at hl; exact hl
    | some y =>
      rw [hy] at hl
      show OptP (some (if i ∈ ys then _ else y)) _ _
      by_cases hi : i ∈ ys
      · rw [ite_eq_left hi]; exact ⟨hl.1, m, rfl, by omega⟩
      · rw [ite_eq_right hi]; exact hl⟩
  have lent' : ∀ i ∈ ys, (p.give m ys).Lent i := fun i hi => ⟨hsolo, by
    obtain ⟨y, hy, ya, -⟩ := (hys i hi).row
    rw [Pat.give_get, hy]
    show OptP (some (if i ∈ ys then _ else y)) _ _
    rw [ite_eq_left hi]; exact ⟨ya, m, rfl, by omega⟩⟩
  have hl' : (p.give m ys).A.length = p.A.length := Pat.give_len
  have inner : ∀ i, (p.give m ys).Inner i ↔ p.Inner i := fun i => by unfold Pat.Inner; rw [hl']; exact Iff.rfl
  have image : ∀ {hd hd' : Holder}, Image π (st.S.view c).top hd hd' → Image π (st'.S.view c).top hd hd' := fun h => by rw [htop]; exact h
  refine ⟨{
    down := ⟨fun i o e => hf.down.1 i o (by rw [← Pat.give_org (m := m) (ys := ys)]; exact e), hf.down.2⟩
    lenA := fun i hi => Nat.lt_of_lt_of_le (hf.lenA i (hl' ▸ hi)) F.auths
    injA := fun i hi j hj => hf.injA i (hl' ▸ hi) j (hl' ▸ hj)
    lenP := fun q hq => Nat.lt_of_lt_of_le (hf.lenP q hq) (by rw [F.places, grafts_len]; exact Nat.le_add_right ..)
    injP := hf.injP
    extern := fun i hi => ⟨by rw [hl']; exact (hf.extern i hi).1, by
      obtain ⟨y, hy, ya⟩ := (hf.extern i hi).2
      exact ⟨_, (F.old _ (lt_of_getElem? hy)).trans (by rw [show st.S.A[α i]? = some y from hy]; rfl), by split <;> exact ya⟩⟩
    base := fun _ o ho i hi => by
      rw [anc _ (hf.lenA o (hf.extern o ho).1)]; exact hf.base hsolo o ho i ((inner i).1 hi)
    row := fun i y' hi hy' => ?_
    spot := fun q r hr => ?_
    owners := hf.owners
    holders := fun i q y' hi hy' hh => ?_
    kids := fun r q hq hp => ?_
    order := hf.order
    init := fun q hq hlf => by rw [F.init, ite_eq_right (Nat.not_le.2 (hf.lenP q hq))]; exact hf.init q hq hlf
    deps := fun q hq => by rw [F.deps, ite_eq_right (Nat.not_le.2 (hf.lenP q hq)), hl']; exact hf.deps q hq
    pins := fun q hq => by
      have : st'.S.flat.pin (π q) = st.S.flat.pin (π q) := by unfold S3.pin; show st'.S.pins.any _ = st.S.pins.any _; rw [F.pins]
      rw [this]; exact hf.pins q hq
    shut := fun b y' hy' ya' ho => ?_
    apart := fun r z hz hn => ?_ }, hk', hL.trans h.lib, ?_, fun e => ?_, storedInv_preserved hk h.stored.2 h.stored.1 hs, ⟨fun x hx l hl => ?_, fun e => ?_⟩, fun r hr x hx => ?_⟩
  · -- the authorities
    rw [Pat.give_get] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    obtain ⟨z, hz, hza, hr⟩ := hf.row i y hi hy
    have hii : p.Inner i := ⟨hi, lt_of_getElem? hy⟩
    refine ⟨if α i ∈ ys.map α then { z with holder := .frame st.S.nF } else z, (F.old _ (lt_of_getElem? hz)).trans (by rw [hz]; rfl), ?_⟩
    by_cases hiy : i ∈ ys
    · rw [ite_eq_left hiy, ite_eq_left ((mem i hii).2 hiy)]
      refine ⟨hza, fun ya => ?_⟩
      obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hr ya
      exact ⟨k₁, k₂, fun n _ => .inr ⟨hsolo, _, rfl⟩, by
        show if m = 1 then _ else _
        rw [ite_eq_right (by omega), htop]
        exact fun e => Nat.ne_of_gt hnF (Holder.frame.inj e), by rw [hl']; exact k₅, k₆⟩
    · rw [ite_eq_right hiy, ite_eq_right fun e => hiy ((mem i hii).1 e)]
      refine ⟨hza, fun ya => ?_⟩
      obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hr ya
      exact ⟨k₁, k₂, k₃, image k₄, by rw [hl']; exact k₅, k₆⟩
  · -- the places
    obtain ⟨z, hz, h₁, h₂, h₃, h₄⟩ := hf.spot q r hr
    have hq := hf.lenP q (lt_of_getElem? hr)
    obtain ⟨u₁, u₂⟩ := F.usable hw hq
    refine ⟨z, (hold hq).trans hz, h₁, image h₂, by rw [F.dead, ite_eq_right (Nat.not_le.2 hq)]; exact h₃, fun hn => ?_⟩
    obtain ⟨g₁, g₂, g₃⟩ := h₄ hn
    exact ⟨u₁.2 g₁, by rw [u₂, htop]; exact g₂, g₃⟩
  · rw [Pat.give_get] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    by_cases hiy : i ∈ ys
    · rw [ite_eq_left hiy] at hh; cases hh
    · rw [ite_eq_right hiy] at hh; exact hf.holders i q y hi hy hh
  · -- the parts
    rcases old_or_new st.S.P.length r with hr | ⟨j, rfl⟩
    · exact hf.kids r q hq (by rw [← hp, F.places]; exact (grafts_parent_old hr).symm)
    · rw [F.places, grafts_parent_new] at hp
      obtain ⟨t, -, e⟩ := Option.map_eq_some_iff.1 hp
      have := hf.lenP q hq
      omega
  · -- the other authorities
    rcases Nat.lt_or_ge b st.S.A.length with hb | hb
    · rw [F.old b hb] at hy'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
      have hby : b ∉ ys.map α := fun e => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 e
        exact ho i ((inner i).2 (hys i hi).1) rfl
      rw [ite_eq_right hby] at ya' ⊢
      obtain ⟨g₁, g₂, g₃⟩ := hf.shut b y hy ya' fun i hi => ho i ((inner i).2 hi)
      exact ⟨fun o e i hi e' => lent i (g₁ o e i ((inner i).1 hi) e'), by rw [htop]; exact g₂, g₃⟩
    · obtain ⟨g₁, g₂⟩ := F.new b y' hb hy'
      exact ⟨fun o e => (by rw [g₁] at e; cases e), by rw [g₂, htop]; exact fun e => Nat.ne_of_gt hnF (Holder.frame.inj e), fun q _ => by rw [g₂]; nofun⟩
  · -- the other places
    rcases old_or_new st.S.P.length r with hr | ⟨j, rfl⟩
    · rw [hold hr] at hz
      obtain ⟨g₁, g₂, g₃⟩ := hf.apart r z hz hn
      refine ⟨by rw [htop]; exact g₁, g₂, fun x hx i hi e => lent i (g₃ x ?_ i ((inner i).1 hi) e)⟩
      rw [F.deps, ite_eq_right (Nat.not_le.2 hr)] at hx; exact hx
    · rw [F.places, grafts_new] at hz
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      refine ⟨by rw [htop]; exact fun e => Nat.ne_of_gt hnF (Holder.frame.inj e), fun q _ => by nofun, fun x hx => ?_⟩
      rw [F.deps, ite_eq_left (Nat.le_add_right ..)] at hx; cases hx
  · rw [htop]; exact (F.frames _).2 (.inr h.live)
  · rw [show (p.give m ys).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [F.pins] at hx
    exact Nat.lt_of_lt_of_le (h.pinned.1 x hx l hl) (by rw [F.places, grafts_len]; exact Nat.le_add_right ..)
  · rw [show (p.give m ys).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [F.deps] at hx
    split at hx
    · cases hx
    · rename_i hr
      exact Nat.lt_of_lt_of_le (h.known r (Nat.not_le.1 hr) x hx) F.auths

/-- **A creation touches the own things of its creator only** (B7.1; B7.3), and the state after it contains the pattern after the yields, with one more created context. -/
theorem Among.sent (h : Among p α π κ st c) (hsolo : p.solo = false) (hys : ∀ i ∈ ys, p.holds i) (hs : Succ c (.launch (ys.map α) sh [] : Demand Θf) st o w st') (hκ : κ n = st.S.C.length) :
    Aside c [] [] st st' ∧ Among (p.give (n + 2) ys) α π κ st' c := by
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨B, hB⟩ := running_stack hk h.here.live
  have hc : st.S.stk c ≠ [] := by rw [hB]; nofun
  obtain ⟨F, hV, hL, -⟩ := spawn_facts hk hc hs
  have htc : (st.S.view c).top ∈ st.S.stk c := by rw [hB]; exact .head _
  have hold : ∀ {q}, q < st.S.P.length → st'.S.P[q]? = st.S.P[q]? := fun hq => by rw [F.places]; exact grafts_old hq
  have ours : ∀ (i : Nat) (z : Authority), i ∈ ys → st.S.A[α i]? = some z → z.active = true → z.holder = .frame (st.S.view c).top := fun i z hi hz za => by
    obtain ⟨y, hy, ya, hh⟩ := (hys i hi).row
    obtain ⟨z', hz', -, hr⟩ := hf.row i y (hys i hi).1.1 hy
    cases hz.symm.trans hz'
    have := (hr ya).2.2.2.1
    rw [hh] at this; exact this
  have hcl : Clean st.S → Clean st'.S := fun hcl r hr hu => by
    rw [F.deps]
    split
    · rfl
    · rename_i hlt
      have hlt := Nat.not_le.1 hlt
      exact hcl r hlt fun hu' => hu ((F.usable hw hlt).1.2 hu')
  refine ⟨⟨fun b y hy ya hno => ?_, fun b y hy ya => ?_, fun r z hz => ?_, fun r hr _ => ?_, fun r _ x hx => ?_, F.pins, hL, nofun, fun b _ hb => F.life b hb, hcl, nofun⟩, h.here.sent hsolo (Nat.le_add_left ..) hys hs, fun i y n' hi hy ya hh => ?_, fun k hk₀ hne => ?_, fun o ho i hi => h.low o ho i ⟨hi.1, Nat.lt_of_lt_of_eq hi.2 Pat.give_len⟩, hcl h.clean⟩
  · rw [F.old b (lt_of_getElem? hy), hy]
    refine congrArg some (ite_eq_right fun hm => hno ?_)
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    rw [ours i y hi hy ya]; exact htc
  · rcases Nat.lt_or_ge b st.S.A.length with hb | hb
    · rw [F.old b hb] at hy
      obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
      by_cases hm : b ∈ ys.map α
      · rw [ite_eq_left hm] at ya ⊢
        exact .inr ⟨fun x e => .inr (.inr ⟨y₀, hy₀, ya, e⟩), .inr (Nat.le_refl _)⟩
      · rw [ite_eq_right hm]; exact .inl hy₀
    · obtain ⟨g₁, g₂⟩ := F.new b y hb hy
      exact .inr ⟨fun x e => (by rw [g₁] at e; cases e), by rw [g₂]; exact .inr (Nat.le_refl _)⟩
  · rcases old_or_new st.S.P.length r with hr | ⟨j, rfl⟩
    · exact .inl ((hold hr).symm.trans hz)
    · rw [F.places, grafts_new] at hz
      obtain ⟨e, -, rfl⟩ := Option.map_eq_some_iff.1 hz
      exact .inr ⟨fun hlt => absurd hlt (Nat.not_lt.2 (Nat.le_add_right ..)), .inr (Nat.le_refl _)⟩
  · have hr' := Nat.not_le.2 hr
    refine ⟨by rw [F.dead, ite_eq_right hr'], fun x => by rw [F.deps, ite_eq_right hr'], fun _ => ?_⟩
    rw [F.init, ite_eq_right hr', hV]
    exact ⟨id, id, fun _ => ⟨rfl, rfl⟩⟩
  · rw [F.deps] at hx
    split at hx
    · cases hx
    · rename_i hr; exact .inl ⟨Nat.not_le.1 hr, hx⟩
  · rw [Pat.give_get] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    have hii : p.Inner i := ⟨hi, lt_of_getElem? hy₀⟩
    obtain ⟨z, hz, hza, -⟩ := hf.row i y₀ hi hy₀
    by_cases hiy : i ∈ ys
    · rw [ite_eq_left hiy] at hh ya
      obtain rfl : n = n' := by have := Holder.frame.inj hh; omega
      refine ⟨st.S.nF, by rw [F.stk, hκ, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]; exact .head _, _, (F.old _ (lt_of_getElem? hz)).trans (by rw [hz]; rfl), ?_⟩
      show Authority.holder (if α i ∈ ys.map α then _ else _) = _
      rw [ite_eq_left (List.mem_map_of_mem hiy)]
    · rw [ite_eq_right hiy] at hh ya
      obtain ⟨f, hf', z', hz', hzh⟩ := h.yielded i y₀ n' hi hy₀ ya hh
      cases hz.symm.trans hz'
      have hlt : κ n' < st.S.C.length := Nat.lt_of_not_le fun hle => by unfold SC.stk at hf'; rw [List.getElem?_eq_none hle] at hf'; cases hf'
      refine ⟨f, by rw [F.stk, ite_eq_left hlt]; exact hf', _, (F.old _ (lt_of_getElem? hz)).trans (by rw [hz]; rfl), ?_⟩
      show Authority.holder (if α i ∈ ys.map α then _ else _) = _
      rw [ite_eq_right fun hm => hiy ?_]
      · exact hzh
      · obtain ⟨j, hj, e⟩ := List.mem_map.1 hm
        exact hf.injA j (hys j hj).1.2 i hii.2 e ▸ hj
  · obtain ⟨z, f, hz, hzo⟩ := h.far k hk₀ fun e => hne ((S3.pframe_congr (s := p.s) (s' := (p.give (n + 2) ys).s) rfl k).trans e)
    exact ⟨z, f, (hold (lt_of_getElem? hz)).trans hz, hzo⟩

end

end Ern.Corpus.ControlFlow.Roles
