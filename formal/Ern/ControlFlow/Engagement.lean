import Ern.ControlFlow.Handling
import Ern.ControlFlow.Literal

/-!
# The engagement of a literal, in the state (B5.4.1, B8.2.1; S1 §60, §62, §63, §65, §67)

From the boundary of a literal, for the sources that move alone (`Plain`) and a destination whose root is a place of the current frame, the place `P` of a result included:

* `Movable`: the value of a direct move, or of a nested production, that can go to its field: usable, `Init`, without pin, alone, of the shape and of the classes of the field. It is stated on the source and the field, before the ends of the reservations;
* `field_legal`: the O4 of such a source to a field, which can have a parent, satisfies each condition of S1 §63 and the contract. Nothing is assumed of the O4;
* `Feeds`, `Built`: what a field needs before its establishment, and what it has after it: the content that its source had, leaf by leaf, or that was read; for a reference the identity itself, stored in the leaf and anchored there;
* `Engaging`, `engaging_step`: a transition of the engagement keeps what the other fields need and what the established ones have.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The control in a line of requests -/

/-- The control is at the boundary, or beyond (B4.4.2): it performs the requests `l`, then evaluates `C`, above the continuations `K`. -/
inductive Lined (C : Plan Θ Empty) (K : List (Kont Θ Empty)) : List (Head Θ Empty × Option Nat) → Ctl Θ Empty → Prop where
  | boundary {l q} : q.cur = .run (.seq .skip (Site.line l C)) → q.kont.map Kont.bare = K.map Kont.bare → Lined C K l q
  | start {l q} : q.cur = .run (Site.line l C) → q.kont.map Kont.bare = K.map Kont.bare → Lined C K l q
  | asking {h l q} : q.cur = .run (.op h.1 h.2 .skip .skip) → q.kont.map Kont.bare = (Kont.seq (Site.line l C) :: K).map Kont.bare → Lined C K (h :: l) q
  | passed {l q} : q.cur = .run .skip → q.kont.map Kont.bare = (Kont.seq (Site.line l C) :: K).map Kont.bare → Lined C K l q

/-- The heads that an engagement issues have no alternative outcome. -/
def Head.Direct {X : Type} : Head Θ X → Prop
  | .release _ | .derive _ _ | .transfer _ _ | .install _ _ | .write _ _ => True
  | _ => False

section
variable {P : Program Θ Empty} {m : Mach} {C : Plan Θ Empty} {K : List (Kont Θ Empty)}

/-- **One transition of the context, in a line of requests** (B1.2; B5.4.1): the line is over; or a local step changes nothing but the position; or the first request is performed, and its result is bound to its name. -/
theorem lined_step {l : List (Head Θ Empty × Option Nat)} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hq : σ.Q a.ctx = some q)
    (hu : q.phase.User) (hd : ∀ h ∈ l, h.1.Direct) (hl : Lined C K l q) :
    (l = [] ∧ q.cur = .run C ∧ q.kont.map Kont.bare = K.map Kont.bare) ∨
      (a.req? = none ∧ σ'.st = σ.st ∧ ∃ q', σ'.Q a.ctx = some q' ∧ q'.phase = q.phase ∧ q'.env = q.env ∧ q'.calls = q.calls ∧ Lined C K l q') ∨
      ∃ h l' d o ls n q', l = h :: l' ∧ a = .op a.ctx (.core d) o ls n ∧ h.1.request q.env = some (.core d) ∧ Succ a.ctx d σ.st o (result σ.st.S d o) σ'.st ∧ σ'.Q a.ctx = some q' ∧ q'.phase = q.phase ∧
        q'.env = bind q.env h.2 (result σ.st.S d o).2 ∧ q'.calls = q.calls ∧ Lined C K l' q' := by
  have silent : request P q = none → a.req? = none := fun hrq => by
    cases h with
    | tau | complete => rfl
    | failed => exact (by assumption : Empty).elim
    | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [hrq] at hr₀; cases hr₀
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  cases hl with
  | @boundary l _ hcur hk =>
    simp only at hcur hk hu; subst hcur
    have hr : request P (⟨ph, env, pay, .run (.seq .skip (Site.line l C)), k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
    have ht : tauStep (⟨ph, env, pay, .run (.seq .skip (Site.line l C)), k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .run .skip, .seq (Site.line l C) :: k, n⟩ := by cases ph <;> first | exact hu.elim | rfl
    obtain ⟨q', ht', hq', hst⟩ := step_local h hq hu hr
    cases Option.some.inj (ht.symm.trans ht')
    exact .inr (.inl ⟨silent hr, hst, _, hq', rfl, rfl, rfl, .passed rfl (by rw [List.map_cons, List.map_cons, hk])⟩)
  | @start l _ hcur hk =>
    simp only at hcur hk hu; subst hcur
    cases l with
    | nil => exact .inl ⟨rfl, rfl, hk⟩
    | cons h l =>
      have hr : request P (⟨ph, env, pay, .run (Site.line (h :: l) C), k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
      have ht : tauStep (⟨ph, env, pay, .run (Site.line (h :: l) C), k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .run (.op h.1 h.2 .skip .skip), .seq (Site.line l C) :: k, n⟩ := by
        cases ph <;> first | exact hu.elim | rfl
      obtain ⟨q', ht', hq', hst⟩ := step_local (by assumption) hq hu hr
      cases Option.some.inj (ht.symm.trans ht')
      exact .inr (.inl ⟨silent hr, hst, _, hq', rfl, rfl, rfl, .asking rfl (by rw [List.map_cons, List.map_cons, hk])⟩)
  | @passed l _ hcur hk =>
    simp only at hcur hk hu; subst hcur
    cases k with
    | nil => cases hk
    | cons κ k =>
      simp only [List.map_cons, List.cons.injEq] at hk
      obtain ⟨hκ, hk⟩ := hk
      cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq] at hκ
      subst hκ
      have hr : request P (⟨ph, env, pay, .run .skip, .seq (Site.line l C) :: k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
      have ht : tauStep (⟨ph, env, pay, .run .skip, .seq (Site.line l C) :: k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .run (Site.line l C), k, n⟩ := by cases ph <;> first | exact hu.elim | rfl
      obtain ⟨q', ht', hq', hst⟩ := step_local h hq hu hr
      cases Option.some.inj (ht.symm.trans ht')
      exact .inr (.inl ⟨silent hr, hst, _, hq', rfl, rfl, rfl, .start rfl hk⟩)
  | @asking hd' l _ hcur hk =>
    simp only at hcur hk hu; subst hcur
    have ht : tauStep (⟨ph, env, pay, .run (.op hd'.1 hd'.2 .skip .skip), k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
    have hreq : request P (⟨ph, env, pay, .run (.op hd'.1 hd'.2 .skip .skip), k, n⟩ : Ctl Θ Empty) = hd'.1.request env := by cases ph <;> first | exact hu.elim | rfl
    obtain ⟨d, o, ls, fr, ha, hr, hsucc, hq'⟩ := step_performs h hq hu ht
    rw [hreq] at hr
    have hn : (result σ.st.S d o).1 = .normal := by
      have hD := hd hd' (.head _)
      obtain ⟨hd', x⟩ := hd'
      cases hd' <;> first
        | exact hD.elim
        | (simp only [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff, Req.core.injEq] at hr
           first
             | (obtain ⟨_, _, rfl⟩ := hr; cases o <;> rfl)
             | (obtain ⟨_, _, _, _, rfl⟩ := hr; cases o <;> rfl))
    have hres : resumeDone P (⟨ph, env, pay, .run (.op hd'.1 hd'.2 .skip .skip), k, n⟩ : Ctl Θ Empty) .normal (result σ.st.S d o).2 = ⟨ph, bind env hd'.2 (result σ.st.S d o).2, pay, .run .skip, k, n⟩ := by
      cases ph <;> first | exact hu.elim | rfl
    replace hq' := hq' (by intro h; cases h)
    rw [hn, hres] at hq'
    exact .inr (.inr ⟨hd', l, d, o, ls, fr, _, rfl, ha, hr, hsucc, hq', rfl, rfl, rfl, .passed rfl hk⟩)

end

/-! ## The sources and the fields -/

/-- The value at `p` can go to the field at `q` (S1 §63.1–3, §63.5–8; B1.4.5; B5.4.1): its leaves are usable, `Init` and without a pin, it moves alone, and it has the shape of the field, with the same classes and types of leaves; its contents are those of `V₀`. -/
structure Movable (Θ : Contracts) (st : Shared) (V₀ : Content) (p q : Nat) : Prop where
  place : p < st.S.P.length ∧ q < st.S.P.length
  usable : ∀ l ∈ region st.S p, st.S.flat.Usable l
  init : ∀ l ∈ region st.S p, st.S.I l = .init
  pins : ∀ l ∈ region st.S p, ¬ Θ.ks.toK.Pinned l ∧ st.S.flat.pin l = false
  plain : Plain st.S p
  shape : SameShape st.S.P p q
  kept : ∀ l ∈ region st.S p, Ordinary Θ l → st.V l = V₀ l
  alike : HXfer Θ st.S.P p q
  unsynced : Unsynced Θ st.S p ∧ Unsynced Θ st.S q

/-- The frame `f` has the exclusive right `a` on the place `p`: a fresh authority of the protocol, or the root authority of an evaluation place of its own (S1 §43, §50; B5.4.1). -/
def Sway (S : SC) (f a p : Nat) : Prop := Destined S a f p ∨ Local S f a p

section
variable {st st' : Shared} {c f : Nat} {V₀ : Content} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem Sway.sole {S : SC} {f a p : Nat} (h : Sway S f a p) : ∀ l ∈ region S p, Sole S a f l := fun _ hl => h.elim (·.sole hl) (·.sole hl)

theorem Sway.childless {S : SC} {f a p : Nat} (h : Sway S f a p) : Childless S a := h.elim (·.childless) (·.childless)

theorem Sway.lt {S : SC} {f a p : Nat} (h : Sway S f a p) : a < S.A.length ∧ p < S.P.length := by
  rcases h with h | h
  · obtain ⟨_, ⟨y, hy, -⟩, -⟩ := h.auth; exact ⟨lt_of_getElem? hy, h.place⟩
  · obtain ⟨y, hy, -⟩ := h.root; exact ⟨lt_of_getElem? hy, h.lt⟩

/-- A step that spares the right and its leaves keeps it. -/
theorem sway_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') {a p : Nat} (h : Sway st.S f a p) (hn : ¬ d.Names a ∧ ¬ d.Derives a) (hap : ∀ t ∈ d.targets, ¬ overlap st.S.P t p)
    (hf : f ∈ st'.S.frames) : Sway st'.S f a p := by
  rcases h with h | h
  · refine .inl (destined_step hk hk' hs h hf hn.1 fun l hl => ⟨fun p' b e hl' => ?_, targets_acts hap hl⟩).1
    subst e; exact hap p' (.head _) ⟨l, hl', hl⟩
  · exact .inr (local_step hk hs h hn.2 hf)

/-- A value stays movable through a step that acts on no part of it, and after which its leaves are usable. -/
theorem movable_step (hk : KInvCA st.S) (hs : Succ c d st o w st') {p q : Nat} (h : Movable Θ st V₀ p q) (hap : ∀ t ∈ d.targets, ¬ overlap st.S.P t p)
    (hu : ∀ l ∈ region st.S p, st'.S.flat.Usable l) : Movable Θ st' V₀ p q := by
  have he := succ_extends hs
  have hreg : region st'.S p = region st.S p := he.region_eq h.place.1
  have hreg' : region st'.S q = region st.S q := he.region_eq h.place.2
  have hl : ∀ l ∈ region st.S p, st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) ∧ (st.S.flat.pin l = false → st'.S.flat.pin l = false) := fun l hl => by
    obtain ⟨h₁, h₂, -⟩ := mem_footprint.1 hl
    exact untouched_step hk hs h₁ h₂ (hu l hl) (targets_acts hap hl)
  refine ⟨⟨Nat.lt_of_lt_of_le h.place.1 he.len, Nat.lt_of_lt_of_le h.place.2 he.len⟩, fun l hm => hu l (hreg ▸ hm), fun l hm => ?_, fun l hm => ?_, plain_step hk hs h.place.1 h.plain hap,
    (he.sameShape h.place.1 h.place.2).2 h.shape, fun l hm ho => ?_, hxfer_extends he h.place.1 h.place.2 h.alike, by unfold Unsynced; rw [hreg]; exact h.unsynced.1, by unfold Unsynced; rw [hreg']; exact h.unsynced.2⟩
  all_goals rw [hreg] at hm
  · rw [(hl l hm).1]; exact h.init l hm
  · exact ⟨(h.pins l hm).1, (hl l hm).2.2 (h.pins l hm).2⟩
  · rw [(hl l hm).2.1 ho]; exact h.kept l hm ho

/-- The value of `p`, at the time of `V₀`, is in the field `q`: each of its leaves is `Init`, and has the content of the corresponding leaf (S1 §63, effect; B1.4.5). -/
structure Conveyed (Θ : Contracts) (st : Shared) (V₀ : Content) (p q : Nat) : Prop where
  place : p < st.S.P.length ∧ q < st.S.P.length
  shape : SameShape st.S.P p q
  init : ∀ l ∈ region st.S q, st.S.I l = .init
  content : ∀ l₀ ∈ region st.S p, ∀ l, corr st.S.P p q l₀ = some l → Ordinary Θ l → st.V l = V₀ l₀

/-- **The O4 carries the value to the field** (S1 §63, effect; B1.4.5; B5.4.1). -/
theorem field_conveyed (hk : KInvCA st.S) {a b p q : Nat} (h : Movable Θ st V₀ p q) (hs : Succ c (.transfer a p b q : Demand Θ) st o w st') : Conveyed Θ st' V₀ p q := by
  have he := succ_extends hs
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS' : st'.S = transferEffC st.S c p q := hS
  have hreg : region st'.S q = region st.S q := he.region_eq h.place.2
  have hreg' : region st'.S p = region st.S p := he.region_eq h.place.1
  refine ⟨⟨Nat.lt_of_lt_of_le h.place.1 he.len, Nat.lt_of_lt_of_le h.place.2 he.len⟩, (he.sameShape h.place.1 h.place.2).2 h.shape, fun l hl => ?_, fun l₀ hl₀ l hc ho => ?_⟩
  · rw [hreg] at hl; rw [hS']; exact ((transfer_facts hk hpre).2.2.2.2.1 l).trans (ite_eq_left hl)
  · rw [hreg'] at hl₀
    rw [he.corr h.place.2 _ l₀ (Nat.lt_succ_self l₀) (mem_footprint.1 hl₀).1] at hc
    have ho₀ : Ordinary Θ l₀ := by
      have := h.alike l₀ hl₀; rw [hc] at this
      exact Decidable.not_not.1 fun hn => (this.1.1 hn) ho
    rw [(succ_transfer hk hs).1.1 l₀ hl₀ l hc]; exact h.kept l₀ hl₀ ho₀

/-- What a field has received goes through a step that acts on none of its leaves. -/
theorem conveyed_step (hk : KInvCA st.S) (hs : Succ c d st o w st') {p q : Nat} (h : Conveyed Θ st V₀ p q)
    (hq : ∀ l ∈ region st.S q, st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l)) : Conveyed Θ st' V₀ p q := by
  have he := succ_extends hs
  have hreg : region st'.S q = region st.S q := he.region_eq h.place.2
  have hreg' : region st'.S p = region st.S p := he.region_eq h.place.1
  refine ⟨⟨Nat.lt_of_lt_of_le h.place.1 he.len, Nat.lt_of_lt_of_le h.place.2 he.len⟩, (he.sameShape h.place.1 h.place.2).2 h.shape, fun l hl => ?_, fun l₀ hl₀ l hc ho => ?_⟩
  · rw [hreg] at hl; rw [(hq l hl).1]; exact h.init l hl
  · rw [hreg'] at hl₀
    rw [he.corr h.place.2 _ l₀ (Nat.lt_succ_self l₀) (mem_footprint.1 hl₀).1] at hc
    rw [(hq l (corr_region hk h.place.2 h.shape hl₀ hc)).2 ho]; exact h.content l₀ hl₀ l hc ho

end

/-! ## The destination -/

/-- The destination of a literal: a root place of the frame `f`, of the shape `s`, whose root authority is the origin of no authority (S1 §40, §49.7; B4.6.1). -/
structure Receives (T : ResultSlot Θ) (s : UnitShape) (f : Nat) (S : SC) : Prop where
  staged : Staged T s f S
  childless : Childless S T.auth

section
variable {T : ResultSlot Θ} {s : UnitShape} {st st' : Shared} {c f : Nat} {V₀ : Content} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem Receives.local {S : SC} (h : Receives T s f S) : Local S f T.auth T.place := ⟨h.staged.lodged.place, h.staged.lodged.alive, h.staged.lodged.root, h.childless⟩

/-- A leaf of a field is a leaf of the destination. -/
theorem Receives.field {S : SC} (h : Receives T s f S) (hk : KInvCA S) {k l : Nat} (hk₁ : k < s.length) (hl : l ∈ region S (T.place + k)) : ∃ i ∈ s.leavesOf k, l = T.place + i ∧ l ∈ region S T.place := by
  obtain ⟨i, hi, rfl⟩ := (staged_region h.staged hk.1.1.2 hk₁).1 hl
  obtain ⟨h₁, h₂, -⟩ := UnitShape.mem_leavesOf.1 hi
  exact ⟨i, hi, rfl, h.staged.mem hk.1.1.2 h₁ h₂⟩

/-- **A field is a usable destination of the frame** (S1 §43, §49.2; B5.4.1), whatever the depth of its element: through the root authority of the place. -/
theorem Receives.right (hk : KInvCA st.S) (h : Receives T s f st.S) (ht : (st.S.view c).top = f) {k : Nat} (hk₁ : k < s.length) :
    HasRight (st.S.view c) .modify (T.place + k) ∧ st.S.flat.Usable (T.place + k) := by
  obtain ⟨h₁, h₂, a, h₃, -⟩ := h.local.right hk ht
  have hlt : T.place + k < st.S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk₁ _) h.staged.grafted.fits
  refine ⟨⟨T.auth, ?_, h₁, fun l hl => ?_⟩, ?_⟩
  · obtain ⟨y, hy, -⟩ := h.local.root; exact List.mem_range.2 (lt_of_getElem? hy)
  · obtain ⟨-, -, -, hl⟩ := h.field hk hk₁ hl
    rw [show effective (st.S.view c) T.auth l = _ from h₂ l hl]; decide
  · obtain ⟨l, hl⟩ := footprint_ne (parents_before hk.1.1.2) _ (T.place + k) (Nat.le_refl _) hlt
    obtain ⟨-, -, -, hl'⟩ := h.field hk hk₁ hl
    exact usable_up hk.1.1.2 (mem_footprint.1 hl).2.2 (sole_guards hk (h.local.sole hl')).1

theorem receives_step (hk : KInvCA st.S) (hs : Succ c d st o w st') (h : Receives T s f st.S) (hn : ¬ d.Derives T.auth) (hf : f ∈ st'.S.frames) : Receives T s f st'.S :=
  ⟨staged_step hk hs h.staged hf, childless_step hs h.childless hn fun _ _ _ => h.staged.unguarded _ _⟩

/-- An exclusive right of the frame, other than the root authority of the destination, shares no leaf with it. -/
theorem Receives.apart {S : SC} (hk : KInvCA S) (h : Receives T s f S) {a p : Nat} (ha : a ≠ T.auth) (hs : Sway S f a p) {k : Nat} (hk₁ : k < s.length) : ¬ overlap S.P (T.place + k) p := by
  rintro ⟨l, hl, hl'⟩
  obtain ⟨-, -, -, hl⟩ := h.field hk hk₁ hl
  exact ha (sole_unique hk (hs.sole l hl') (h.local.sole hl))

/-- **The O4 of a movable value to a field is legal at its turn** (S1 §63.1–§63.9; B4.5.2; B5.4.1), contract included: the right on the source is exercised by the frame, the field is usable under its parent and has no `Init` leaf, the shapes correspond, the
places are apart, no pin is on the source, and nothing goes with the value. No success is assumed. -/
theorem field_legal (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (h : Receives T s f st.S) {k a p : Nat} (hk₁ : k < s.length) (hs : Sway st.S f a p)
    (hm : Movable Θ st V₀ p (T.place + k)) (hb : ∀ l ∈ region st.S (T.place + k), st.S.I l ≠ .init) : Legal c (.transfer a p T.auth (T.place + k) : Demand Θ) st := by
  have hlive : st.S.Live c := Decidable.byContradiction fun hn => by
    rw [SC.view_top_dead hn] at ht; exact SC.noFrame_not_mem (ht ▸ hf)
  obtain ⟨hr, hu⟩ := h.right hk ht hk₁
  obtain ⟨l₀, hl₀⟩ : ∃ l, l ∈ region st.S p := footprint_ne (parents_before hk.1.1.2) _ p (Nat.le_refl _) hm.place.1
  obtain ⟨⟨y, hy, ya, ym, yh, -⟩, -⟩ := hs.sole l₀ hl₀
  have hsu : st.S.flat.Usable p := usable_up hk.1.1.2 (mem_footprint.1 hl₀).2.2 (hm.usable l₀ hl₀)
  have hpre : KPre c (.transfer a p T.auth (T.place + k) : Demand Θ) st :=
    plain_transfer hk hlive ⟨List.mem_range.2 (lt_of_getElem? hy), .base hy ya (by rw [ym]; decide) (by rw [yh, ht]), fun l hl => by
      rw [show effective (st.S.view c) a l = _ from (sole_guards hk (hs.sole l hl)).2.1]; decide⟩ hsu hr hu hm.shape hm.init hb hm.pins hm.plain
  exact ⟨hpre, encap_of_no_entry hL hpre, hm.alike, fun l hl h => absurd h (hm.unsynced.1 l hl), fun l hl h => absurd h (hm.unsynced.2 l hl)⟩

end

/-! ## The requests of an engagement -/

/-- The requests of an engagement (B5.4.1). -/
def Demand.Engagement : Demand Θ → Prop
  | .release _ | .derive _ _ _ | .transfer _ _ _ _ | .install _ _ _ | .write _ _ _ => True
  | _ => False

/-- The authority is ended (S1 §62). -/
def Spent (S : SC) (a : Nat) : Prop := ∃ y, S.A[a]? = some y ∧ y.active = false

section
variable {st st' : Shared} {c f : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem engagement_stack (hs : Succ c d st o w st') (hd : d.Engagement) : st'.S.stk = st.S.stk := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  rw [hS]
  cases d <;> first | exact hd.elim | rfl

/-- An ended authority stays ended (S1 §60–§67). -/
theorem spent_step (hs : Succ c d st o w st') (hd : d.Engagement) {a : Nat} (h : Spent st.S a) : Spent st'.S a := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨y, hy, ya⟩ := h
  rw [hS]
  cases d with
  | release b =>
    obtain ⟨z, hz, -⟩ := hpre.active
    show Spent (st.S.set (releaseEff (st.S.view c) b)) a
    unfold Spent
    rw [show (st.S.set (releaseEff (st.S.view c) b)).A = (st.S.view c).A.set b { z with active := false } by rw [releaseEff_eq hz]; rfl]
    by_cases hb : b = a
    · subst hb; exact ⟨_, List.getElem?_set_self (lt_of_getElem? hz), rfl⟩
    · exact ⟨y, (List.getElem?_set_ne hb).trans hy, ya⟩
  | derive b p m => exact ⟨y, (List.getElem?_append_left (lt_of_getElem? hy)).trans hy, ya⟩
  | transfer b p b' q =>
    refine ⟨if heldIn st.S.P p y.holder then { y with holder := mvTo st.S.P p q y.holder } else y, ?_, by split <;> exact ya⟩
    show (st.S.A.map _)[a]? = _; rw [List.getElem?_map, hy]; rfl
  | install b b' p =>
    have hz := hpre.derivedHeld
    unfold OptP at hz
    split at hz
    · rename_i z hz'
      have hb : b ≠ a := fun e => by subst e; rw [show (st.S.view c).A[_]? = some y from hy] at hz'; cases hz'; rw [ya] at hz; cases hz.1
      refine ⟨y, ?_, ya⟩
      show (storeEff (st.S.view c) b p).A[a]? = _
      unfold storeEff; rw [hz']; exact (List.getElem?_set_ne hb).trans hy
    · exact hz.elim
  | write => exact ⟨y, hy, ya⟩
  | _ => exact hd.elim

/-- The O3 ends its authority (S1 §62). -/
theorem released {a : Nat} (hs : Succ c (.release a : Demand Θ) st o w st') : Spent st'.S a := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨z, hz, -⟩ := hpre.active
  refine ⟨{ z with active := false }, ?_, rfl⟩
  rw [hS]
  show (releaseEff (st.S.view c) a).A[a]? = _
  rw [releaseEff_eq hz]; exact List.getElem?_set_self (lt_of_getElem? hz)

/-- An authority stored in the leaf `q` (S1 §65; B6.3.2; B8.2.1): active and derived, of the mode `m`, on the leaves of `p`, held by `q`, which is anchored on it and `Init`. -/
structure StoredAs (m : Mode) (S : SC) (a p q : Nat) : Prop where
  auth : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = m ∧ y.holder = .place q ∧ ∀ l, l ∈ y.footprint ↔ l ∈ region S p
  anchor : a ∈ S.D q
  init : S.I q = .init
  place : p < S.P.length

/-- The `Observe` that a `&x` stores. -/
abbrev Stored (S : SC) (a p q : Nat) : Prop := StoredAs .observe S a p q

/-- **The O8 stores in the field the authority itself that the frame holds** (S1 §65; B6.3.3–4). -/
theorem install_stored {m : Mode} {a b p q : Nat} (h : ∃ ls, HeldAuth st.S a f m ls ∧ ∀ l, l ∈ ls ↔ l ∈ region st.S p) (hp : p < st.S.P.length) (hk : KInvCA st.S) (hs : Succ c (.install a b q : Demand Θ) st o w st') : StoredAs m st'.S a p q := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨ls, ⟨y, hy, ya, -, -, ym, yl⟩, hls⟩ := h
  have hS : st'.S = st.S.set (storeEff (st.S.view c) a q) := hS
  have he : storeEff (st.S.view c) a q = { st.S.view c with
      A := (st.S.view c).A.set a { y with holder := .place q }
      D := fun r => if r = q then (st.S.view c).D q ++ [a] else (st.S.view c).D r
      I := fun l => if l = q then .init else (st.S.view c).I l } := by unfold storeEff; rw [show (st.S.view c).A[a]? = some y from hy]
  refine ⟨⟨{ y with holder := .place q }, ?_, ya, ym, rfl, fun l => ?_⟩, ?_, ?_, Nat.lt_of_lt_of_le hp (succ_extends hs).len⟩
  · rw [hS, he]; exact List.getElem?_set_self (lt_of_getElem? hy)
  · rw [succ_region hk hs hp]; show l ∈ y.footprint ↔ _; rw [yl]; exact hls l
  · rw [hS, he]; show a ∈ (if q = q then _ else _); simp
  · rw [hS, he]; show (if q = q then _ else _) = _; simp

/-- **The O8 stores the reservation itself in the field** (S1 §67; B8.2.1). -/
theorem reservation_stored {a b p q : Nat} (h : Outstanding st.S f a p) (hk : KInvCA st.S) (hs : Succ c (.install a b q : Demand Θ) st o w st') : Stored st'.S a p q := install_stored h.held h.place hk hs

/-- **The O8 of a `&mut` stores the replacement in the field** (S1 §65; B6.3.2). -/
theorem replacement_stored {a b p q : Nat} (h : Destined st.S a f p) (hk : KInvCA st.S) (hs : Succ c (.install a b q : Demand Θ) st o w st') : StoredAs .modify st'.S a p q := install_stored h.auth h.place hk hs

/-- A stored authority goes through the requests of the other fields (S1 §62, §63, §65, §67). -/
theorem stored_step {m : Mode} (hk : KInvCA st.S) (hs : Succ c d st o w st') (hd : d.Engagement) {a p q : Nat} (h : StoredAs m st.S a p q) (hi : st'.S.I q = st.S.I q)
    (hn : match d with
      | .transfer _ src _ _ => ¬ partOf st.S.P q src
      | .release b | .install b _ _ => b ≠ a
      | _ => True) : StoredAs m st'.S a p q := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨⟨y, hy, ya, ym, yh, yl⟩, hD, hI, hp⟩ := h
  have key : st'.S.A[a]? = some y → a ∈ st'.S.D q → StoredAs m st'.S a p q := fun h₁ h₂ =>
    ⟨⟨y, h₁, ya, ym, yh, fun l => (yl l).trans (succ_region hk hs hp l).symm⟩, h₂, hi.trans hI, Nat.lt_of_lt_of_le hp (succ_extends hs).len⟩
  cases d with
  | release b =>
    obtain ⟨z, hz, -⟩ := hpre.active
    have hS : st'.S = st.S.set (releaseEff (st.S.view c) b) := hS
    rw [releaseEff_eq hz] at hS
    refine key ?_ ?_
    · rw [hS]; exact (List.getElem?_set_ne hn).trans hy
    · rw [hS]
      show a ∈ (if z.holder = .place q then (st.S.D q).filter (· != b) else st.S.D q)
      split
      · exact List.mem_filter.2 ⟨hD, by simpa using Ne.symm hn⟩
      · exact hD
  | derive b p' m =>
    refine key ?_ ?_
    · rw [hS]; exact (List.getElem?_append_left (lt_of_getElem? hy)).trans hy
    · rw [hS]; exact hD
  | transfer b src b' dst =>
    refine key ?_ ?_
    · rw [hS]
      show (st.S.A.map fun y => if heldIn st.S.P src y.holder then { y with holder := mvTo st.S.P src dst y.holder } else y)[a]? = _
      rw [List.getElem?_map, hy, Option.map_some, ite_eq_right (by rw [yh]; exact hn)]
    · rw [hS]
      show a ∈ (if partOf st.S.P q src then [] else st.S.D q ++ movedTo (st.S.view c) src dst q)
      rw [ite_eq_right hn]; exact List.mem_append_left _ hD
  | install b b' p' =>
    have hz := hpre.derivedHeld
    unfold OptP at hz
    split at hz
    · rename_i z hz'
      refine key ?_ ?_
      · rw [hS]; show (storeEff (st.S.view c) b p').A[a]? = _
        unfold storeEff; rw [hz']; exact (List.getElem?_set_ne hn).trans hy
      · rw [hS]; show a ∈ (storeEff (st.S.view c) b p').D q
        unfold storeEff; rw [hz']
        show a ∈ (if q = p' then st.S.D p' ++ [b] else st.S.D q)
        split
        · rename_i e; rw [← e]; exact List.mem_append_left _ hD
        · exact hD
    · exact hz.elim
  | write => exact key (by rw [hS]; exact hy) (by rw [hS]; exact hD)
  | _ => exact hd.elim

end

/-! ## What the fields need and what they have -/

/-- The operand that gives the source of the O4 of a field: the replacement of a direct move, or the evaluation place of a nested production. -/
def Feeding.given : Feeding → Option Opd
  | .move _ _ t => some (.var t)
  | .nested o => some o
  | .share _ _ | .lend _ _ _ | .copy _ _ => none

/-- The identity of the authority that the establishment of a field uses on its source: a replacement, the right of an evaluation place, or the reservation that is stored. -/
def Feeding.right (env : Env) : Feeding → Option Nat
  | .move _ _ t | .lend _ _ t => ((env t).bind LVal.desig?).map (·.1)
  | .nested o => ((o.eval env).bind LVal.desig?).map (·.1)
  | .share _ h => ((env h).bind LVal.desig?).map (·.1)
  | .copy _ _ => none

section
variable (T : ResultSlot Θ) (s : UnitShape) (f : Nat) (V₀ : Content)

/-- What a field needs before its establishment (B5.4.1; B8.2.1): the designation of its element, whose leaves are not `Init`; for an O4, an exclusive right on a movable source; for an O8, a reservation that is still due, or the replacement that the frame has just taken. An O10 needs nothing of the source: the
content is already read. -/
structure Field.Feeds (st : Shared) (env : Env) (x : Field Θ Empty) : Prop where
  into : x.into.eval env = some (.desig T.auth (T.place + x.part))
  part : x.part < s.length
  blank : ∀ k ∈ s.leavesOf x.part, st.S.I (T.place + k) ≠ .init
  moved : ∀ o, x.takes.given = some o → ∃ a p, o.eval env = some (.desig a p) ∧ a ≠ T.auth ∧ Sway st.S f a p ∧ Movable Θ st V₀ p (T.place + x.part)
  stored : ∀ o h, x.takes = .share o h → s.leaf x.part = true ∧ ∃ a p, env h = some (.desig a p) ∧ Outstanding st.S f a p
  lent : ∀ o h t, x.takes = .lend o h t → s.leaf x.part = true ∧ ∃ a p, env t = some (.desig a p) ∧ a ≠ T.auth ∧ Destined st.S a f p

/-- What a field has after its establishment (B5.4.1; B8.2.1; S1 §63, §65, §67): the value that its source had at the boundary, moved leaf by leaf; the reservation itself, or the replacement of a `&mut`, stored in its leaf; or the content that was read. -/
structure Field.Built (st : Shared) (env : Env) (x : Field Θ Empty) : Prop where
  part : x.part < s.length
  moved : ∀ o, x.takes.given = some o → ∃ a p, o.eval env = some (.desig a p) ∧ Conveyed Θ st V₀ p (T.place + x.part)
  stored : ∀ o h, x.takes = .share o h → s.leaf x.part = true ∧ ∃ a p, env h = some (.desig a p) ∧ Stored st.S a p (T.place + x.part)
  lent : ∀ o h t, x.takes = .lend o h t → s.leaf x.part = true ∧ ∃ a p, env t = some (.desig a p) ∧ StoredAs .modify st.S a p (T.place + x.part)
  copied : ∀ o y, x.takes = .copy o y → ∃ vs, env y = some (.data vs) ∧ (∀ l ∈ region st.S (T.place + x.part), st.S.I l = .init) ∧
    ∀ l ∈ region st.S (T.place + x.part), Ordinary Θ l → st.V l = assoc (region st.S (T.place + x.part)) vs l

end

section
variable {T : ResultSlot Θ} {s : UnitShape} {st st' : Shared} {c f : Nat} {V₀ : Content} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {env : Env}

/-- The leaves of a field that a request does not act on are as before. -/
theorem Receives.untouched (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Receives T s f st.S) (hf : f ∈ st'.S.frames) {k : Nat} (hk₁ : k < s.length)
    (hn : ∀ l ∈ region st.S (T.place + k), ¬ ActsOn st.S d l) : ∀ l ∈ region st.S (T.place + k), st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) := fun l hl => by
  obtain ⟨i, hi, rfl⟩ := (staged_region h.staged hk.1.1.2 hk₁).1 hl
  obtain ⟨h₁, h₂, -⟩ := UnitShape.mem_leavesOf.1 hi
  exact h.staged.untouched hk hk' hs hf h₁ h₂ (hn _ hl)

/-- A field that waits goes through a request that neither engages its right, nor acts on its source or on its element. -/
theorem feeds_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hr : Receives T s f st.S) (hf : f ∈ st'.S.frames) {x : Field Θ Empty} (h : x.Feeds T s f V₀ st env)
    (hn : ∀ a, x.takes.right env = some a → ¬ d.Engages a) (hap : ∀ a p, a ≠ T.auth → x.takes.right env = some a → Sway st.S f a p → ∀ t ∈ d.targets, ¬ overlap st.S.P t p)
    (hq : ∀ l ∈ region st.S (T.place + x.part), ¬ ActsOn st.S d l) : x.Feeds T s f V₀ st' env := by
  have hu := hr.untouched hk hk' hs hf h.part hq
  refine ⟨h.into, h.part, fun k hk₁ => ?_, fun o ho => ?_, fun o y ho => ?_, fun o y t ho => ?_⟩
  · rw [(hu _ ((staged_region hr.staged hk.1.1.2 h.part).2 ⟨k, hk₁, rfl⟩)).1]; exact h.blank k hk₁
  · obtain ⟨a, p, h₁, h₀, h₂, h₃⟩ := h.moved o ho
    have ha : x.takes.right env = some a := by
      cases ht : x.takes <;> rw [ht] at ho <;> cases ho
      · show ((env _).bind LVal.desig?).map _ = _; rw [show env _ = _ from h₁]; rfl
      · show ((Opd.eval env _).bind LVal.desig?).map _ = _; rw [h₁]; rfl
    have hap := hap a p h₀ ha h₂
    have h₂' := sway_step hk hk' hs h₂ (Demand.Engages.of_names (hn a ha)) hap hf
    refine ⟨a, p, h₁, h₀, h₂', movable_step hk hs h₃ hap fun l hl => (sole_guards hk' (h₂'.sole l ?_)).1⟩
    rw [show region st'.S p = region st.S p from (succ_extends hs).region_eq h₃.place.1]; exact hl
  · obtain ⟨h₀, a, p, h₁, h₂⟩ := h.stored o y ho
    refine ⟨h₀, a, p, h₁, outstanding_step hk hs h₂ (hn a ?_) hf⟩
    rw [ho]; show ((env y).bind LVal.desig?).map _ = _; rw [h₁]; rfl
  · obtain ⟨h₀, a, p, h₁, h₂, h₃⟩ := h.lent o y t ho
    have ha : x.takes.right env = some a := by rw [ho]; show ((env t).bind LVal.desig?).map _ = _; rw [h₁]; rfl
    have hap := hap a p h₂ ha (.inl h₃)
    refine ⟨h₀, a, p, h₁, h₂, (destined_step hk hk' hs h₃ hf (Demand.Engages.of_names (hn a ha)).1 fun l hl => ⟨fun p' b e hl' => ?_, targets_acts hap hl⟩).1⟩
    subst e; exact hap p' (.head _) ⟨l, hl', hl⟩

/-- An established field goes through a request of the engagement that neither engages its right, nor acts on its element, nor moves a place that contains it. -/
theorem built_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hd : d.Engagement) (hr : Receives T s f st.S) (hf : f ∈ st'.S.frames) {x : Field Θ Empty} (h : x.Built T s V₀ st env)
    (hn : ∀ a, x.takes.points = true → x.takes.right env = some a → ¬ d.Engages a) (hq : ∀ l ∈ region st.S (T.place + x.part), ¬ ActsOn st.S d l) : x.Built T s V₀ st' env := by
  have hu := hr.untouched hk hk' hs hf h.part hq
  have hlt : T.place + x.part < st.S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left h.part _) hr.staged.grafted.fits
  have hreg : region st'.S (T.place + x.part) = region st.S (T.place + x.part) := (succ_extends hs).region_eq hlt
  -- a stored authority stays there
  have kept : ∀ {m : Mode} {a p : Nat}, s.leaf x.part = true → x.takes.points = true → x.takes.right env = some a → StoredAs m st.S a p (T.place + x.part) → StoredAs m st'.S a p (T.place + x.part) := fun h₀ hpt ha h₂ => by
    have hself : T.place + x.part ∈ region st.S (T.place + x.part) := (staged_region hr.staged hk.1.1.2 h.part).2
      ⟨x.part, UnitShape.mem_leavesOf.2 ⟨h.part, h₀, (UnitShape.within_iff hr.staged.shape).2 (.inl rfl)⟩, rfl⟩
    refine stored_step hk hs hd h₂ (hu _ hself).1 ?_
    have hna := hn _ hpt ha
    cases d <;> first
      | exact hd.elim
      | exact hna
      | trivial
      | (rename_i b src b' dst
         exact fun hp => hq _ hself (.inl (mem_footprint.2 ⟨hlt, (mem_footprint.1 hself).2.1, hp⟩)))
  refine ⟨h.part, fun o ho => ?_, fun o y ho => ?_, fun o y t ho => ?_, fun o y ho => ?_⟩
  · obtain ⟨a, p, h₁, h₂⟩ := h.moved o ho
    exact ⟨a, p, h₁, conveyed_step hk hs h₂ hu⟩
  · obtain ⟨h₀, a, p, h₁, h₂⟩ := h.stored o y ho
    exact ⟨h₀, a, p, h₁, kept h₀ (by rw [ho]; rfl) (by rw [ho]; show ((env y).bind LVal.desig?).map _ = _; rw [h₁]; rfl) h₂⟩
  · obtain ⟨h₀, a, p, h₁, h₂⟩ := h.lent o y t ho
    exact ⟨h₀, a, p, h₁, kept h₀ (by rw [ho]; rfl) (by rw [ho]; show ((env t).bind LVal.desig?).map _ = _; rw [h₁]; rfl) h₂⟩
  · obtain ⟨vs, h₁, h₂, h₃⟩ := h.copied o y ho
    refine ⟨vs, h₁, fun l hl => ?_, fun l hl ho => ?_⟩
    · rw [hreg] at hl; rw [(hu l hl).1]; exact h₂ l hl
    · rw [hreg] at hl ⊢; rw [(hu l hl).2 ho]; exact h₃ l hl ho

/-- **The O10 of a copy gives the content that was read** (S1 §65; B1.4.5; B8.2.1). -/
theorem copy_built {q : Nat} {vs : List Nat} (hs : Succ c (.write T.auth q vs : Demand Θ) st o w st') (hq : q < st.S.P.length) :
    (∀ l ∈ region st'.S q, st'.S.I l = .init) ∧ ∀ l ∈ region st'.S q, Ordinary Θ l → st'.V l = assoc (region st'.S q) vs l := by
  have hreg : region st'.S q = region st.S q := (succ_extends hs).region_eq hq
  obtain ⟨-, hc, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨-, -, hlen, -⟩ := hs.2.1.2
  refine ⟨fun l hl => ?_, fun l hl ho => ?_⟩
  · rw [hreg] at hl; rw [hS]; exact ite_eq_left hl
  · rw [hreg] at hl ⊢; rw [hs.2.2.2.1]; show setContents Θ st.V (region st.S q) vs l = _
    unfold setContents; rw [ite_eq_left ho]
    obtain ⟨v, hv⟩ := assoc_some hlen hl
    rw [hv]; rfl

end

/-! ## The establishment of the fields (B5.4.1; B8.2.1) -/

/-- A field that replaces its reservation (B6.3.2): its designation, the names of its reservation and of its replacement, and whether the replacement is stored, for a `&mut`, or used by the O4 of a direct move. -/
structure Moving where
  src : Opd
  held : Nat
  taken : Nat
  lends : Bool

/-- What the field takes. -/
def Moving.takes (v : Moving) : Feeding := if v.lends then .lend v.src v.held v.taken else .move v.src v.held v.taken

theorem Moving.names (v : Moving) : v.takes.names = [v.held, v.taken] := by unfold Moving.takes; split <;> rfl

theorem Moving.source (v : Moving) : v.takes.source = v.src := by unfold Moving.takes; split <;> rfl

/-- The requests that remain: the O3 of the replacement `half`, whose O4 is done, then the establishment of the fields `pend`. -/
def establishing (half : Option Nat) (pend : List (Field Θ Empty)) : List (Head Θ Empty × Option Nat) :=
  half.toList.map (fun t => (.release (.var t), none)) ++ pend.flatMap fun x => x.takes.established x.into

/-- The literal `L` establishes its fields: those of `done` are established, those of `pend` wait; every reservation to replace is ended, and so is the replacement of each direct move of `done`, but `half`, whose O4 is the last request. The replacement of a `&mut` is stored: it is not ended. -/
structure Setting (L : Literal Θ Empty) (T : ResultSlot Θ) (f : Nat) (V₀ : Content) (st : Shared) (env : Env) (done pend : List (Field Θ Empty)) (half : Option Nat) : Prop where
  fields : L.fields = done ++ pend
  dest : Receives T L.shape f st.S
  apart : L.fields.Pairwise fun x y => ∀ a, x.takes.right env = some a → y.takes.right env ≠ some a
  feeds : ∀ x ∈ pend, x.Feeds T L.shape f V₀ st env
  built : ∀ x ∈ done, x.Built T L.shape V₀ st env
  spent : ∀ x ∈ done, ∀ o h t, x.takes = .move o h t → half = some t ∨ ∃ a p, env t = some (.desig a p) ∧ Spent st.S a
  ended : ∀ x ∈ L.fields, ∀ v : Moving, x.takes = v.takes → ∃ a p, env v.held = some (.desig a p) ∧ Spent st.S a
  half : ∀ t, half = some t → ∃ x ∈ done, ∃ o h, x.takes = .move o h t

theorem Feeding.right_of {env : Env} {a p : Nat} : ∀ {t : Feeding} {o : Opd}, t.given = some o → o.eval env = some (.desig a p) → t.right env = some a
  | .move _ _ t, _, h, h' => by cases h; show ((env t).bind LVal.desig?).map _ = _; rw [show env t = _ from h']; rfl
  | .nested _, _, h, h' => by cases h; show ((Opd.eval env _).bind LVal.desig?).map _ = _; rw [h']; rfl
  | .share _ _, _, h, _ | .lend _ _ _, _, h, _ | .copy _ _, _, h, _ => nomatch h

section
variable {L : Literal Θ Empty} {T : ResultSlot Θ} {st st' : Shared} {c f : Nat} {V₀ : Content} {env : Env} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

private theorem acts_targets {S : SC} {d : Demand Θ} {l : Nat} (hd : d.Engagement) (h : ActsOn S d l) : ∃ t ∈ d.targets, l ∈ region S t := by
  cases d <;> first
    | exact hd.elim
    | exact h.elim
    | exact ⟨_, .head _, h⟩
    | exact h.elim (⟨_, .head _, ·⟩) (⟨_, .tail _ (.head _), ·⟩)

theorem pairwise_all {α : Type} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) : ∀ {l : List α}, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b
  | [], _, _, h, _, _, _ => nomatch h
  | x :: l, h, a, ha, b, hb, hne => by
    obtain ⟨h₁, h₂⟩ := List.pairwise_cons.1 h
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hne
    · exact h₁ b hb'
    · exact hR _ _ (h₁ a ha')
    · exact pairwise_all hR h₂ a ha' b hb' hne

/-- The leaves of two fields are distinct (B5.4.1). -/
theorem Literal.Formed.disjoint (hL : L.Formed) : L.fields.Pairwise fun x y => ∀ i ∈ L.shape.leavesOf x.part, i ∉ L.shape.leavesOf y.part :=
  (List.pairwise_flatMap.1 hL.once).2.imp fun h i hi hi' => h i hi i hi' rfl

/-- **One request of the establishment** (B5.4.1; B8.2.1): the field at the head receives its value, or the replacement that has just been used is ended, and every other field keeps what it needs or what it has. -/
theorem setting_step (hL : L.Formed) (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hf : f ∈ st'.S.frames) {done pend : List (Field Θ Empty)} {half : Option Nat} (hi : Setting L T f V₀ st env done pend half)
    {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} (hl : establishing half pend = h :: l) (hr : h.1.request env = some (.core d)) (hs : Succ c d st o w st') :
    h.2 = none ∧ d.Engagement ∧ ∃ done' pend' half', l = establishing half' pend' ∧ Setting L T f V₀ st' env done' pend' half' := by
  have hw : WF3 st.S.flat := hk.1.1.2
  cases half with
  | some t =>
    -- the O3 of the replacement
    simp only [establishing, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, rfl⟩ := hl
    obtain ⟨x₀, hx₀, o₀, h₀, ht₀⟩ := hi.half t rfl
    simp only [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff, Req.core.injEq] at hr
    obtain ⟨⟨a, p⟩, ⟨v, hv, hv'⟩, rfl⟩ := hr
    have hv : env t = some (.desig a p) := by cases v <;> cases hv'; exact hv
    have ha₀ : x₀.takes.right env = some a := by rw [ht₀]; show ((env t).bind LVal.desig?).map _ = _; rw [hv]; rfl
    have hne : ∀ z ∈ L.fields, z ≠ x₀ → ∀ a', z.takes.right env = some a' → a ≠ a' := fun z hz e a' ha' e' =>
      pairwise_all (fun _ _ h a h₁ h₂ => h a h₂ h₁) hi.apart z hz x₀ (by rw [hi.fields]; exact List.mem_append_left _ hx₀) e a' ha' (e' ▸ ha₀)
    have hdn : ∀ z, z ∈ done → z ∈ L.fields := fun z hz => by rw [hi.fields]; exact List.mem_append_left _ hz
    refine ⟨rfl, trivial, done, pend, none, rfl, hi.fields, receives_step hk hs hi.dest id hf, hi.apart, fun z hz => ?_, fun z hz => ?_, fun z hz o h t' ht => ?_, fun z hz v ht => ?_, nofun⟩
    · refine feeds_step hk hk' hs hi.dest hf (hi.feeds z hz) (fun a' ha' e => ?_) (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ => id)
      have hp := hi.apart
      rw [hi.fields] at hp
      exact (List.pairwise_append.1 hp).2.2 x₀ hx₀ z hz a ha₀ (by rw [show a = a' from e]; exact ha')
    · refine built_step hk hk' hs trivial hi.dest hf (hi.built z hz) (fun a' ht ha' e => ?_) (fun _ _ => id)
      exact hne z (hdn z hz) (fun h => by rw [h, ht₀] at ht; cases ht) a' ha' e
    · rcases hi.spent z hz o h t' ht with e | ⟨a', p', h₁, h₂⟩
      · cases e; exact .inr ⟨a, p, hv, released hs⟩
      · exact .inr ⟨a', p', h₁, spent_step hs trivial h₂⟩
    · obtain ⟨a', p', h₁, h₂⟩ := hi.ended z hz v ht
      exact ⟨a', p', h₁, spent_step hs trivial h₂⟩
  | none =>
    cases pend with
    | nil => cases hl
    | cons x pend =>
      have hx := hi.feeds x (.head _)
      have hxL : x ∈ L.fields := by rw [hi.fields]; simp
      have hlt : T.place + x.part < st.S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx.part _) hi.dest.staged.grafted.fits
      have hrel : ∀ z, z ∈ done ∨ z ∈ pend → (∀ a, x.takes.right env = some a → z.takes.right env ≠ some a) ∧ ∀ i ∈ L.shape.leavesOf z.part, i ∉ L.shape.leavesOf x.part := by
        have h₁ := hi.apart
        have h₂ := hL.disjoint
        rw [hi.fields] at h₁ h₂
        obtain ⟨-, h₁, h₃⟩ := List.pairwise_append.1 h₁
        obtain ⟨-, h₂, h₄⟩ := List.pairwise_append.1 h₂
        rintro z (hz | hz)
        · exact ⟨fun a ha hb => h₃ z hz x (.head _) a hb ha, h₄ z hz x (.head _)⟩
        · exact ⟨(List.pairwise_cons.1 h₁).1 z hz, fun i hi hi' => (List.pairwise_cons.1 h₂).1 z hz i hi' hi⟩
      -- what the request of `x` leaves to the others
      have rest : d.Engagement → (∀ a, d.Engages a → x.takes.right env = some a) → ¬ d.Derives T.auth →
          (∀ t ∈ d.targets, t = T.place + x.part ∨ ∃ a, x.takes.right env = some a ∧ a ≠ T.auth ∧ Sway st.S f a t) → x.Built T L.shape V₀ st' env →
          ∀ half', (∀ t, half' = some t → ∃ o h, x.takes = .move o h t) → (∀ o h t, x.takes = .move o h t → half' = some t) →
          Setting L T f V₀ st' env (done ++ [x]) pend half' := by
        intro hE hen hdv htg hb half' hh₁ hh₂
        have hq : ∀ z, z ∈ done ∨ z ∈ pend → z.part < L.shape.length → ∀ l ∈ region st.S (T.place + z.part), ¬ ActsOn st.S d l := fun z hz hzp l hl ha => by
          obtain ⟨t, ht, hlt'⟩ := acts_targets hE ha
          rcases htg t ht with rfl | ⟨a, -, h₂, h₃⟩
          · obtain ⟨i, hi₁, rfl⟩ := (staged_region hi.dest.staged hw hzp).1 hl
            obtain ⟨j, hj, e⟩ := (staged_region hi.dest.staged hw hx.part).1 hlt'
            obtain rfl : i = j := by omega
            exact (hrel z hz).2 i hi₁ hj
          · exact hi.dest.apart hk h₂ h₃ hzp ⟨l, hl, hlt'⟩
        refine ⟨by rw [hi.fields]; simp, receives_step hk hs hi.dest hdv hf, hi.apart, fun z hz => ?_, fun z hz => ?_, fun z hz o h t ht => ?_, fun z hz v ht => ?_, fun t ht => ?_⟩
        · refine feeds_step hk hk' hs hi.dest hf (hi.feeds z (.tail _ hz)) (fun a ha hg => (hrel z (.inr hz)).1 a (hen a hg) ha) (fun a p h₁ h₂ h₃ t ht => ?_) (hq z (.inr hz) (hi.feeds z (.tail _ hz)).part)
          rcases htg t ht with rfl | ⟨b, g₁, -, g₃⟩
          · exact hi.dest.apart hk h₁ h₃ hx.part
          · exact apart_of_sole hk (fun e => (hrel z (.inr hz)).1 b g₁ (by rw [e]; exact h₂)) g₃.sole h₃.sole
        · rcases List.mem_append.1 hz with hz | hz
          · exact built_step hk hk' hs hE hi.dest hf (hi.built z hz) (fun a _ ha hg => (hrel z (.inl hz)).1 a (hen a hg) ha) (hq z (.inl hz) (hi.built z hz).part)
          · rw [List.mem_singleton.1 hz]; exact hb
        · rcases List.mem_append.1 hz with hz | hz
          · rcases hi.spent z hz o h t ht with e | ⟨a, p, h₁, h₂⟩
            · cases e
            · exact .inr ⟨a, p, h₁, spent_step hs hE h₂⟩
          · rw [List.mem_singleton.1 hz] at ht; exact .inl (hh₂ o h t ht)
        · obtain ⟨a, p, h₁, h₂⟩ := hi.ended z hz v ht
          exact ⟨a, p, h₁, spent_step hs hE h₂⟩
        · obtain ⟨o, h, e⟩ := hh₁ t ht
          exact ⟨x, List.mem_append_right _ (.head _), o, h, e⟩
      have hinto : (x.into.eval env).bind LVal.desig? = some (T.auth, T.place + x.part) := by rw [hx.into]; rfl
      -- an O4
      have moving : ∀ {o₁ : Opd}, x.takes.given = some o₁ → (Head.transfer o₁ x.into : Head Θ Empty).request env = some (.core d) →
          d.Engagement ∧ (∀ a, d.Engages a → x.takes.right env = some a) ∧ ¬ d.Derives T.auth ∧
            (∀ t ∈ d.targets, t = T.place + x.part ∨ ∃ a, x.takes.right env = some a ∧ a ≠ T.auth ∧ Sway st.S f a t) ∧ x.Built T L.shape V₀ st' env := by
        intro o₁ ho hr
        obtain ⟨a, p, h₁, h₂, h₃, h₄⟩ := hx.moved o₁ ho
        have ha := Feeding.right_of ho h₁
        simp only [Head.request, h₁, hinto, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
        subst hr
        refine ⟨trivial, nofun, id, fun t ht => ?_, hx.part, fun o₂ ho₂ => ?_, fun o₂ y e => ?_, fun o₂ y t e => ?_, fun o₂ y e => ?_⟩
        · rcases List.mem_cons.1 ht with rfl | ht
          · exact .inr ⟨a, ha, h₂, h₃⟩
          · exact .inl (List.mem_singleton.1 ht)
        · rw [ho] at ho₂; cases ho₂; exact ⟨a, p, h₁, field_conveyed hk h₄ hs⟩
        all_goals rw [e] at ho; cases ho
      simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_cons] at hl
      cases ht : x.takes with
      | move o₁ h₁ t =>
        rw [ht] at hl
        simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := moving (by rw [ht]; rfl) hr
        exact ⟨rfl, g₁, _, _, some t, rfl, rest g₁ g₂ g₃ g₄ g₅ _ (fun t' e => by cases e; exact ⟨_, _, ht⟩) fun o h t' e => by rw [ht] at e; cases e; rfl⟩
      | nested o₁ =>
        rw [ht] at hl
        simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := moving (by rw [ht]; rfl) hr
        exact ⟨rfl, g₁, _, _, none, rfl, rest g₁ g₂ g₃ g₄ g₅ _ nofun fun o h t' e => by rw [ht] at e; cases e⟩
      | share o₁ h₁ =>
        rw [ht] at hl
        simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨hlf, a, p, ha, hout⟩ := hx.stored o₁ h₁ ht
        have hra : x.takes.right env = some a := by rw [ht]; show ((env h₁).bind LVal.desig?).map _ = _; rw [ha]; rfl
        have hr' : (Head.install (.var h₁) x.into : Head Θ Empty).request env = some (.core (.install a T.auth (T.place + x.part))) := by
          simp only [Head.request, hinto, show (Opd.var h₁).eval env = _ from ha, Option.bind_some, LVal.desig?, Option.map_some]
        rw [hr'] at hr; cases hr
        refine ⟨rfl, trivial, _, _, none, rfl, rest trivial (fun b e => by rw [show a = b from e] at hra; exact hra) id (fun t ht => .inl (List.mem_singleton.1 ht)) ?_ _ nofun fun o h t' e => by rw [ht] at e; cases e⟩
        refine ⟨hx.part, fun o₂ e => ?_, fun o₂ y e => ?_, fun o₂ y t e => ?_, fun o₂ y e => ?_⟩
        · rw [ht] at e; cases e
        · rw [ht] at e; cases e; exact ⟨hlf, a, p, ha, reservation_stored hout hk hs⟩
        all_goals rw [ht] at e; cases e
      | lend o₁ h₁ t₁ =>
        rw [ht] at hl
        simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨hlf, a, p, ha, -, hout⟩ := hx.lent o₁ h₁ t₁ ht
        have hra : x.takes.right env = some a := by rw [ht]; show ((env t₁).bind LVal.desig?).map _ = _; rw [ha]; rfl
        have hr' : (Head.install (.var t₁) x.into : Head Θ Empty).request env = some (.core (.install a T.auth (T.place + x.part))) := by
          simp only [Head.request, hinto, show (Opd.var t₁).eval env = _ from ha, Option.bind_some, LVal.desig?, Option.map_some]
        rw [hr'] at hr; cases hr
        refine ⟨rfl, trivial, _, _, none, rfl, rest trivial (fun b e => by rw [show a = b from e] at hra; exact hra) id (fun t ht => .inl (List.mem_singleton.1 ht)) ?_ _ nofun fun o h t' e => by rw [ht] at e; cases e⟩
        refine ⟨hx.part, fun o₂ e => ?_, fun o₂ y e => ?_, fun o₂ y t e => ?_, fun o₂ y e => ?_⟩
        · rw [ht] at e; cases e
        · rw [ht] at e; cases e
        · rw [ht] at e; cases e; exact ⟨hlf, a, p, ha, replacement_stored hout hk hs⟩
        · rw [ht] at e; cases e
      | copy o₁ y₁ =>
        rw [ht] at hl
        simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        simp only [Head.request, hinto, Option.bind_some, Option.map_eq_some_iff, Option.bind_eq_some_iff, Req.core.injEq] at hr
        obtain ⟨vs, ⟨v, hv, hv'⟩, rfl⟩ := hr
        have hv : env y₁ = some (.data vs) := by cases v <;> cases hv'; exact hv
        refine ⟨rfl, trivial, _, _, none, rfl, rest trivial nofun id (fun t ht => .inl (List.mem_singleton.1 ht)) ?_ _ nofun fun o h t' e => by rw [ht] at e; cases e⟩
        refine ⟨hx.part, fun o₂ e => ?_, fun o₂ y e => ?_, fun o₂ y t e => ?_, fun o₂ y e => ?_⟩
        · rw [ht] at e; cases e
        · rw [ht] at e; cases e
        · rw [ht] at e; cases e
        · rw [ht] at e; cases e; exact ⟨vs, hv, copy_built hs hlt⟩

/-- **The O4 that the establishment asks for is legal** (S1 §63; B5.4.1), whatever the fields already established, an O8 included. -/
theorem setting_legal (hk : KInvCA st.S) (hL' : st.L = ⟨[], []⟩) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) {done pend : List (Field Θ Empty)} {half : Option Nat}
    (hi : Setting L T f V₀ st env done pend half) {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} (hl : establishing half pend = h :: l) {a p b q : Nat}
    (hr : h.1.request env = some (.core (.transfer a p b q))) : Legal c (.transfer a p b q : Demand Θ) st := by
  cases half with
  | some t =>
    simp only [establishing, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
  | none =>
    cases pend with
    | nil => cases hl
    | cons x pend =>
      have hx := hi.feeds x (.head _)
      have hinto : (x.into.eval env).bind LVal.desig? = some (T.auth, T.place + x.part) := by rw [hx.into]; rfl
      have moving : ∀ {o₁ : Opd}, x.takes.given = some o₁ → (Head.transfer o₁ x.into : Head Θ Empty).request env = some (.core (.transfer a p b q)) → Legal c (.transfer a p b q : Demand Θ) st := by
        intro o₁ ho hr
        obtain ⟨a', p', h₁, -, h₃, h₄⟩ := hx.moved o₁ ho
        simp only [Head.request, h₁, hinto, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq, Demand.transfer.injEq] at hr
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
        refine field_legal hk hL' ht hf hi.dest hx.part h₃ h₄ fun l hl => ?_
        obtain ⟨i, hi', rfl⟩ := (staged_region hi.dest.staged hk.1.1.2 hx.part).1 hl
        exact hx.blank i hi'
      simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_cons] at hl
      cases ht : x.takes <;> rw [ht] at hl <;> simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl <;> obtain ⟨rfl, -⟩ := hl
      · exact moving (by rw [ht]; rfl) hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · exact moving (by rw [ht]; rfl) hr

end

/-! ## The ends and the replacements (B5.4.1; B8.2.1) -/

/-- The replacement that a field asks for (B6.3.2), if it does. -/
def Feeding.moving : Feeding → Option Moving
  | .move o h t => some ⟨o, h, t, false⟩
  | .lend o h t => some ⟨o, h, t, true⟩
  | _ => none

theorem Feeding.moving_iff : ∀ {t : Feeding} {v : Moving}, t.moving = some v ↔ t = v.takes
  | .move o h t, v => ⟨fun e => by cases e; rfl, fun e => by obtain ⟨o', h', t', b⟩ := v; cases b <;> cases e; rfl⟩
  | .lend o h t, v => ⟨fun e => by cases e; rfl, fun e => by obtain ⟨o', h', t', b⟩ := v; cases b <;> cases e; rfl⟩
  | .share _ _, v | .copy _ _, v | .nested _, v => ⟨nofun, fun e => by obtain ⟨o', h', t', b⟩ := v; cases b <;> cases e⟩

/-- The direct moves and the `&mut` of a literal, in the order of the fields: they are replaced together (B6.3.2). -/
def Literal.moves (L : Literal Θ Empty) : List Moving := L.fields.filterMap fun x => x.takes.moving

theorem Literal.mem_moves {L : Literal Θ Empty} {v : Moving} : v ∈ L.moves ↔ ∃ x ∈ L.fields, x.takes = v.takes := by
  unfold Literal.moves
  rw [List.mem_filterMap]
  exact exists_congr fun x => and_congr_right fun _ => Feeding.moving_iff

/-- The authority that a field gives its protocol before the engagement: its reservation, or the right of its evaluation place. -/
def Feeding.gives (env : Env) : Feeding → Option Nat
  | .move _ h _ | .share _ h | .lend _ h _ => ((env h).bind LVal.desig?).map (·.1)
  | .nested o => ((o.eval env).bind LVal.desig?).map (·.1)
  | .copy _ _ => none

section
variable (L : Literal Θ Empty) (T : ResultSlot Θ) (f : Nat) (V₀ : Content) (N : Nat)

/-- What the names of a literal designate at its boundary (B5.4.1; B4.4.1; B6.3.2), under the names `env`: each field its element; each direct move and each `&mut` a provider which is neither the root authority of the destination, nor the authority of another field; its reservation and those
of the references; each nested production the right of an evaluation place of its own. Every one existed at the boundary, where `N` authorities did. -/
structure Resolved (env : Env) : Prop where
  root : T.auth < N
  into : ∀ x ∈ L.fields, x.into.eval env = some (.desig T.auth (T.place + x.part))
  moves : ∀ x ∈ L.fields, ∀ v : Moving, x.takes = v.takes → (∃ b p, v.src.eval env = some (.desig b p) ∧ b < N ∧ b ≠ T.auth ∧ ∀ y ∈ L.fields, y.takes.gives env ≠ some b) ∧ ∃ e p, env v.held = some (.desig e p) ∧ e < N
  nested : ∀ x ∈ L.fields, ∀ o, x.takes = .nested o → ∃ a p, o.eval env = some (.desig a p) ∧ a < N ∧ a ≠ T.auth
  shares : ∀ x ∈ L.fields, ∀ o h, x.takes = .share o h → ∃ a p, env h = some (.desig a p) ∧ a < N
  apart : L.fields.Pairwise fun x y => ∀ a, x.takes.gives env = some a → y.takes.gives env ≠ some a

/-- The state before the establishments (B5.4.1): the destination, with no `Init` leaf in the fields; the sources of the direct moves and of the nested productions, and the places of the `&mut`; and the reservations of the `&x`. `env` gives the designations at the boundary. -/
structure Waiting (st : Shared) (env : Env) : Prop where
  dest : Receives T L.shape f st.S
  blank : ∀ x ∈ L.fields, ∀ k ∈ L.shape.leavesOf x.part, st.S.I (T.place + k) ≠ .init
  moves : ∀ x ∈ L.fields, ∀ (v : Moving) b p, x.takes = v.takes → v.src.eval env = some (.desig b p) → p < st.S.P.length ∧ (v.lends = false → Movable Θ st V₀ p (T.place + x.part))
  nested : ∀ x ∈ L.fields, ∀ o a p, x.takes = .nested o → o.eval env = some (.desig a p) → Sway st.S f a p ∧ Movable Θ st V₀ p (T.place + x.part)
  shares : ∀ x ∈ L.fields, ∀ o h a p, x.takes = .share o h → env h = some (.desig a p) → Outstanding st.S f a p
  grown : N ≤ st.S.A.length

end

section
variable {L : Literal Θ Empty} {T : ResultSlot Θ} {st st' : Shared} {c f N : Nat} {V₀ : Content} {env : Env} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem Feeding.gives_nested {env : Env} {o : Opd} {a p : Nat} (h : o.eval env = some (.desig a p)) : (Feeding.nested o).gives env = some a := by
  show ((o.eval env).bind LVal.desig?).map _ = _; rw [h]; rfl

theorem Feeding.gives_share {env : Env} {o : Opd} {h a p : Nat} (e : env h = some (.desig a p)) : (Feeding.share o h).gives env = some a := by
  show ((env h).bind LVal.desig?).map _ = _; rw [e]; rfl

theorem Feeding.gives_move {env : Env} {o : Opd} {h t a p : Nat} (e : env h = some (.desig a p)) : (Feeding.move o h t).gives env = some a := by
  show ((env h).bind LVal.desig?).map _ = _; rw [e]; rfl

theorem Moving.gives {env : Env} {v : Moving} {a p : Nat} (e : env v.held = some (.desig a p)) : v.takes.gives env = some a := by
  unfold Moving.takes; split <;> (show ((env v.held).bind LVal.desig?).map _ = _; rw [e]; rfl)

theorem Moving.right {env : Env} {v : Moving} {a p : Nat} (e : env v.taken = some (.desig a p)) : v.takes.right env = some a := by
  unfold Moving.takes; split <;> (show ((env v.taken).bind LVal.desig?).map _ = _; rw [e]; rfl)

theorem Moving.not_share {v : Moving} {o : Opd} {h : Nat} : Feeding.share o h ≠ v.takes := by unfold Moving.takes; split <;> nofun

theorem Moving.not_nested {v : Moving} {o : Opd} : Feeding.nested o ≠ v.takes := by unfold Moving.takes; split <;> nofun

theorem Moving.of_move {o : Opd} {h t : Nat} : Feeding.move o h t = (⟨o, h, t, false⟩ : Moving).takes := rfl

theorem Moving.of_lend {o : Opd} {h t : Nat} : Feeding.lend o h t = (⟨o, h, t, true⟩ : Moving).takes := rfl

/-- An O3 or an O1 that engages none of the rights that the fields need keeps what they need (S1 §60, §62). -/
theorem waiting_step (hL : L.Formed) (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hf : f ∈ st'.S.frames) (h : Waiting L T f V₀ N st env)
    (hd : (∃ b, d = .release b) ∨ ∃ b p m, d = .derive b p m) (hr : ¬ d.Derives T.auth) (hn : ∀ x ∈ L.fields, (∀ v : Moving, x.takes ≠ v.takes) → ∀ a, x.takes.gives env = some a → ¬ d.Engages a) :
    Waiting L T f V₀ N st' env := by
  have ht : ∀ t, t ∉ d.targets := fun t => by rcases hd with ⟨b, rfl⟩ | ⟨b, p, m, rfl⟩ <;> nofun
  have ha : ∀ l, ¬ ActsOn st.S d l := fun l => by rcases hd with ⟨b, rfl⟩ | ⟨b, p, m, rfl⟩ <;> exact id
  have hu : ∀ l, l < st.S.P.length → st.S.flat.Usable l → st'.S.flat.Usable l := fun l hl hu => (succ_usable hk hs hl).2 ⟨hu, by rcases hd with ⟨b, rfl⟩ | ⟨b, p, m, rfl⟩ <;> exact id⟩
  have mv : ∀ {p q}, Movable Θ st V₀ p q → Movable Θ st' V₀ p q := fun h => movable_step hk hs h (fun t h => absurd h (ht t)) fun l hl => hu l (mem_footprint.1 hl).1 (h.usable l hl)
  refine ⟨receives_step hk hs h.dest hr hf, fun x hx k hk₁ => ?_, fun x hx v b p e e' => let ⟨g₁, g₂⟩ := h.moves x hx v b p e e'; ⟨Nat.lt_of_lt_of_le g₁ (succ_extends hs).len, fun hv => mv (g₂ hv)⟩, fun x hx o a p e e' => ?_, fun x hx o h' a p e e' => ?_, Nat.le_trans h.grown ?_⟩
  · have hp := (hL.parts x hx).1
    rw [(h.dest.untouched hk hk' hs hf hp (fun l _ => ha l) _ ((staged_region h.dest.staged hk.1.1.2 hp).2 ⟨k, hk₁, rfl⟩)).1]; exact h.blank x hx k hk₁
  · obtain ⟨h₁, h₂⟩ := h.nested x hx o a p e e'
    exact ⟨sway_step hk hk' hs h₁ (Demand.Engages.of_names (hn x hx (fun _ e₁ => Moving.not_nested (e.symm.trans e₁)) a (by rw [e]; exact Feeding.gives_nested e'))) (fun t h => absurd h (ht t)) hf, mv h₂⟩
  · exact outstanding_step hk hs (h.shares x hx o h' a p e e') (hn x hx (fun _ e₁ => Moving.not_share (e.symm.trans e₁)) a (by rw [e]; exact Feeding.gives_share e')) hf
  · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    rw [hS]
    rcases hd with ⟨b, rfl⟩ | ⟨b, p, m, rfl⟩
    · show _ ≤ (releaseEff (st.S.view c) b).A.length
      unfold releaseEff; split
      · show _ ≤ ((st.S.view c).A.set _ _).length; rw [List.length_set]; exact Nat.le_refl _
      · exact Nat.le_refl _
    · show _ ≤ (st.S.A ++ [_]).length; rw [List.length_append]; exact Nat.le_add_right _ _

/-- The replacement of `v` is taken (B5.4.1; B8.2.1): its name designates a fresh authority of the frame on the place that `v` designates. -/
def Replaced (st : Shared) (f N : Nat) (env₀ env : Env) (v : Moving) : Prop :=
  ∃ a b p, env v.taken = some (.desig a p) ∧ v.src.eval env₀ = some (.desig b p) ∧ N ≤ a ∧ a < st.S.A.length ∧ Destined st.S a f p

/-- The position of a literal between its boundary and its last establishment (B5.4.1; B8.2.1), with the requests that remain. `env₀` gives the names at the boundary, `env` those of the state. -/
inductive Engaging (L : Literal Θ Empty) (T : ResultSlot Θ) (f : Nat) (V₀ : Content) (N : Nat) (st : Shared) (env₀ env : Env) : List (Head Θ Empty × Option Nat) → Prop where
  /-- The reservations of `gone` are ended, those of `left` are still due. -/
  | ends {gone left : List Moving} : env = env₀ → L.moves = gone ++ left → Waiting L T f V₀ N st env₀ → (∀ v ∈ gone, ∃ a p, env₀ v.held = some (.desig a p) ∧ Spent st.S a) →
      Engaging L T f V₀ N st env₀ env (left.map (fun v => (.release (.var v.held), none)) ++ (L.moves.map (fun v => (.derive v.src .modify, some v.taken)) ++ establishing none L.fields))
  /-- The replacements of `got` are taken. -/
  | takes {got left : List Moving} : (∀ y, (∀ v ∈ got, v.taken ≠ y) → env y = env₀ y) → L.moves = got ++ left → Waiting L T f V₀ N st env₀ →
      (∀ v ∈ L.moves, ∃ a p, env₀ v.held = some (.desig a p) ∧ Spent st.S a) → (∀ v ∈ got, Replaced st f N env₀ env v) →
      (got.Pairwise fun v v' => ∀ a p a' p', env v.taken = some (.desig a p) → env v'.taken = some (.desig a' p') → a ≠ a') →
      Engaging L T f V₀ N st env₀ env (left.map (fun v => (.derive v.src .modify, some v.taken)) ++ establishing none L.fields)
  | sets {done pend : List (Field Θ Empty)} {half : Option Nat} : Setting L T f V₀ st env done pend half → Engaging L T f V₀ N st env₀ env (establishing half pend)

/-! ### The names -/

theorem Opd.eval_agree {env env' : Env} : ∀ {o : Opd}, (∀ x, ¬ o.Avoids x → env x = env' x) → o.eval env = o.eval env'
  | .lit _, _ => rfl
  | .var x, h => h x fun h => h rfl
  | .nth x _, h => by simp only [Opd.eval, h x fun h => h rfl]

theorem names_apart (hL : L.Formed) {x x' : Field Θ Empty} (hx : x ∈ L.fields) (hx' : x' ∈ L.fields) {y : Nat} (h : y ∈ x.takes.names) (h' : y ∈ x'.takes.names) : x = x' :=
  Classical.byContradiction fun hne =>
    pairwise_all (fun _ _ h y h₁ h₂ => h y h₂ h₁) ((List.pairwise_flatMap.1 hL.names).2.imp (S := fun x y => ∀ i ∈ x.takes.names, i ∉ y.takes.names) fun h i hi hi' => h i hi i hi' rfl) x hx x' hx' hne y h h'

/-- The name of a replacement is that of no reservation. -/
theorem taken_held (hL : L.Formed) {v : Moving} (hv : v ∈ L.moves) {x : Field Θ Empty} (hx : x ∈ L.fields) {y : Nat} (h : (∃ u : Moving, x.takes = u.takes ∧ u.held = y) ∨ ∃ o, x.takes = .share o y) : v.taken ≠ y := by
  rintro rfl
  obtain ⟨x', hx', ht⟩ := Literal.mem_moves.1 hv
  have h₁ : v.taken ∈ x'.takes.names := by rw [ht, v.names]; exact .tail _ (.head _)
  have h₂ : v.taken ∈ x.takes.names := by
    rcases h with ⟨u, h, e⟩ | ⟨_, h⟩
    · rw [h, u.names, ← e]; exact .head _
    · rw [h]; exact .head _
  obtain rfl := names_apart hL hx' hx h₁ h₂
  rcases h with ⟨u, h, e⟩ | ⟨o, h⟩
  · have := (List.pairwise_flatMap.1 hL.names).1 x' hx'
    have e' := (congrArg Feeding.names (ht.symm.trans h))
    rw [v.names, u.names, e] at e'
    rw [ht, v.names, (List.cons.inj e').1] at this
    exact (List.pairwise_cons.1 this).1 _ (.head _) rfl
  · exact Moving.not_share (h.symm.trans ht)

theorem moves_apart (hL : L.Formed) : L.moves.Pairwise fun v v' => v.taken ≠ v'.taken := by
  unfold Literal.moves
  rw [List.pairwise_filterMap]
  refine (List.pairwise_flatMap.1 hL.names).2.imp fun {x x'} h v hv v' hv' e => ?_
  have m : ∀ {x : Field Θ Empty} {v : Moving}, x.takes.moving = some v → v.taken ∈ x.takes.names := fun {_ v} h => by
    rw [Feeding.moving_iff.1 h, v.names]; exact .tail _ (.head _)
  exact h _ (m hv) _ (m hv') e

/-- The names that a designation of a field reads keep their value while the replacements are taken. -/
theorem agree_eval {env₀ : Env} {got : List Moving} (hg : ∀ v ∈ got, v ∈ L.moves) (he : ∀ y, (∀ v ∈ got, v.taken ≠ y) → env y = env₀ y) {o : Opd} (ho : ∀ y ∈ L.names, o.Avoids y) :
    o.eval env = o.eval env₀ := Opd.eval_agree fun y hy => he y fun v hv e => by
  obtain ⟨x, hx, ht⟩ := Literal.mem_moves.1 (hg v hv)
  exact hy (ho y (List.mem_flatMap.2 ⟨x, hx, by rw [ht, v.names, ← e]; exact .tail _ (.head _)⟩))

/-! ### The transitions -/

/-- **Once every replacement is taken, the fields can be established** (B5.4.1; B8.2.1). -/
theorem takes_over (hL : L.Formed) {env₀ : Env} (hR : Resolved L T N env₀) (he : ∀ y, (∀ v ∈ L.moves, v.taken ≠ y) → env y = env₀ y) (h : Waiting L T f V₀ N st env₀)
    (hs : ∀ v ∈ L.moves, ∃ a p, env₀ v.held = some (.desig a p) ∧ Spent st.S a) (hr : ∀ v ∈ L.moves, Replaced st f N env₀ env v)
    (hp : L.moves.Pairwise fun v v' => ∀ a p a' p', env v.taken = some (.desig a p) → env v'.taken = some (.desig a' p') → a ≠ a') : Setting L T f V₀ st env [] L.fields none := by
  have hev : ∀ {o : Opd}, (∀ y ∈ L.names, o.Avoids y) → o.eval env = o.eval env₀ := fun ho => agree_eval (fun _ h => h) he ho
  have hheld : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {y : Nat}, ((∃ u : Moving, x.takes = u.takes ∧ u.held = y) ∨ ∃ o, x.takes = .share o y) → env y = env₀ y := fun hx _ h => he _ fun v hv => taken_held hL hv hx h
  have hmv : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {v : Moving}, x.takes = v.takes → v ∈ L.moves := fun hx _ ht => Literal.mem_moves.2 ⟨_, hx, ht⟩
  -- the right of a field, in the names of the state
  have old : ∀ {x : Field Θ Empty}, x ∈ L.fields → (∀ v : Moving, x.takes ≠ v.takes) → ∀ {a}, x.takes.right env = some a → x.takes.gives env₀ = some a ∧ a < N := fun {x} hx hn a ha => by
    cases ht : x.takes with
    | move o h t => exact absurd (ht.trans Moving.of_move) (hn _)
    | lend o h t => exact absurd (ht.trans Moving.of_lend) (hn _)
    | share o h' =>
      rw [ht] at ha
      obtain ⟨a', p, h₁, h₂⟩ := hR.shares x hx o h' ht
      have : (Feeding.share o h').right env = some a' := by show ((env h').bind LVal.desig?).map _ = _; rw [hheld hx (.inr ⟨o, ht⟩), h₁]; rfl
      cases this.symm.trans ha; exact ⟨Feeding.gives_share h₁, h₂⟩
    | copy => rw [ht] at ha; cases ha
    | nested o =>
      rw [ht] at ha
      obtain ⟨a', p, h₁, h₂, -⟩ := hR.nested x hx o ht
      have : (Feeding.nested o).right env = some a' := by
        show ((o.eval env).bind LVal.desig?).map _ = _
        rw [hev fun y hy => by have := (hL.fixed x hx y hy).1; rw [ht] at this; exact this, h₁]; rfl
      cases this.symm.trans ha; exact ⟨Feeding.gives_nested h₁, h₂⟩
  have new : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {v : Moving}, x.takes = v.takes → ∀ {a}, x.takes.right env = some a → N ≤ a ∧ ∃ p, env v.taken = some (.desig a p) := fun {x} hx {v} ht a ha => by
    obtain ⟨a', b, p, h₁, -, h₂, -⟩ := hr _ (hmv hx ht)
    rw [ht] at ha
    cases (Moving.right h₁).symm.trans ha; exact ⟨h₂, p, h₁⟩
  refine ⟨rfl, h.dest, ?_, fun x hx => ⟨?_, (hL.parts x hx).1, h.blank x hx, fun o ho => ?_, fun o y ho => ?_, fun o y t ho => ?_⟩, nofun, nofun, fun x hx v ht => ?_, nofun⟩
  · have hp' : L.fields.Pairwise fun x x' => ∀ v v', x.takes.moving = some v → x'.takes.moving = some v' →
        ∀ a p a' p', env v.taken = some (.desig a p) → env v'.taken = some (.desig a' p') → a ≠ a' := by
      unfold Literal.moves at hp
      rw [List.pairwise_filterMap] at hp
      exact hp.imp fun h v v' e e' => h v e v' e'
    refine (hR.apart.and hp').imp_of_mem fun {x x'} hx hx' ⟨h₁, h₂⟩ a ha ha' => ?_
    by_cases hm : ∃ v : Moving, x.takes = v.takes
    · obtain ⟨v, ht⟩ := hm
      obtain ⟨g₁, p, g₂⟩ := new hx ht ha
      by_cases hm' : ∃ v : Moving, x'.takes = v.takes
      · obtain ⟨v', ht'⟩ := hm'
        obtain ⟨-, p', g₃⟩ := new hx' ht' ha'
        exact h₂ v v' (Feeding.moving_iff.2 ht) (Feeding.moving_iff.2 ht') a p a p' g₂ g₃ rfl
      · exact absurd (old hx' (fun v e => hm' ⟨v, e⟩) ha').2 (Nat.not_lt.2 g₁)
    · obtain ⟨g₁, g₂⟩ := old hx (fun v e => hm ⟨v, e⟩) ha
      by_cases hm' : ∃ v : Moving, x'.takes = v.takes
      · obtain ⟨v', ht'⟩ := hm'
        exact absurd g₂ (Nat.not_lt.2 (new hx' ht' ha').1)
      · exact h₁ a g₁ (old hx' (fun v e => hm' ⟨v, e⟩) ha').1
  · rw [hev fun y hy => (hL.fixed x hx y hy).2]; exact hR.into x hx
  · cases ht : x.takes with
    | move o₁ h₁ t =>
      rw [ht] at ho; cases ho
      obtain ⟨a, b, p, g₁, g₂, g₃, -, g₄⟩ := hr _ (hmv hx (ht.trans Moving.of_move))
      exact ⟨a, p, g₁, fun e => absurd hR.root (Nat.not_lt.2 (e ▸ g₃)), .inl g₄, (h.moves x hx _ b p (ht.trans Moving.of_move) g₂).2 rfl⟩
    | nested o₁ =>
      rw [ht] at ho; cases ho
      obtain ⟨a, p, g₁, -, g₂⟩ := hR.nested x hx _ ht
      obtain ⟨g₃, g₄⟩ := h.nested x hx _ a p ht g₁
      exact ⟨a, p, by rw [hev fun y hy => by have := (hL.fixed x hx y hy).1; rw [ht] at this; exact this]; exact g₁, g₂, g₃, g₄⟩
    | share | lend | copy => rw [ht] at ho; cases ho
  · obtain ⟨a, p, g₁, -⟩ := hR.shares x hx o y ho
    exact ⟨(hL.parts x hx).2 (by rw [ho]; rfl), a, p, by rw [hheld hx (.inr ⟨o, ho⟩)]; exact g₁, h.shares x hx o y a p ho g₁⟩
  · obtain ⟨a, b, p, g₁, g₂, g₃, -, g₄⟩ := hr _ (hmv hx (ho.trans Moving.of_lend))
    exact ⟨(hL.parts x hx).2 (by rw [ho]; rfl), a, p, g₁, fun e => absurd hR.root (Nat.not_lt.2 (e ▸ g₃)), g₄⟩
  · obtain ⟨a, p, g₁, g₂⟩ := hs _ (hmv hx ht)
    exact ⟨a, p, by rw [hheld hx (.inl ⟨v, ht, rfl⟩)]; exact g₁, g₂⟩

/-- **One request of an engagement** (B5.4.1; B8.2.1; S1 §60, §62, §63, §65, §67): the literal goes on, in the names that the request leaves. -/
theorem engaging_step (hL : L.Formed) {env₀ : Env} (hR : Resolved L T N env₀) (hk : KInvCA st.S) (hk' : KInvCA st'.S) (ht : (st.S.view c).top = f) (hf : f ∈ st'.S.frames)
    {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} (hi : Engaging L T f V₀ N st env₀ env (h :: l)) (hr : h.1.request env = some (.core d)) (hs : Succ c d st o w st') :
    d.Engagement ∧ Engaging L T f V₀ N st' env₀ (bind env h.2 (result st.S d o).2) l := by
  have sets : ∀ {done pend : List (Field Θ Empty)} {half : Option Nat}, Setting L T f V₀ st env done pend half → establishing half pend = h :: l →
      d.Engagement ∧ Engaging L T f V₀ N st' env₀ (bind env h.2 (result st.S d o).2) l := fun hi hl => by
    obtain ⟨h₁, h₂, done', pend', half', rfl, h₃⟩ := setting_step hL hk hk' hf hi hl hr hs
    exact ⟨h₂, by rw [h₁, show bind env none (result st.S d o).2 = env from rfl]; exact .sets h₃⟩
  have takes : ∀ {got left : List Moving}, (∀ y, (∀ v ∈ got, v.taken ≠ y) → env y = env₀ y) → L.moves = got ++ left → Waiting L T f V₀ N st env₀ → (∀ v ∈ L.moves, ∃ a p, env₀ v.held = some (.desig a p) ∧ Spent st.S a) →
      (∀ v ∈ got, Replaced st f N env₀ env v) → (got.Pairwise fun v v' => ∀ a p a' p', env v.taken = some (.desig a p) → env v'.taken = some (.desig a' p') → a ≠ a') →
      left.map (fun v => (.derive v.src .modify, some v.taken)) ++ establishing none L.fields = h :: l → d.Engagement ∧ Engaging L T f V₀ N st' env₀ (bind env h.2 (result st.S d o).2) l := by
    intro got left he hm hw hsp hg hp hl
    cases left with
    | nil =>
      rw [List.append_nil] at hm; subst hm
      exact sets (takes_over hL hR he hw hsp hg hp) hl
    | cons v left =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hv : v ∈ L.moves := by rw [hm]; simp
      obtain ⟨x, hx, hxt⟩ := Literal.mem_moves.1 hv
      obtain ⟨⟨b, p, h₁, h₂, h₃, h₄⟩, -⟩ := hR.moves x hx _ hxt
      have hev : v.src.eval env = some (.desig b p) := (agree_eval (fun u hu => by rw [hm]; exact List.mem_append_left _ hu) he fun y hy => by have := (hL.fixed x hx y hy).1; rw [hxt, v.source] at this; exact this).trans h₁
      simp only [Head.request, hev, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
      subst hr
      have hpl := (hw.moves x hx _ b p hxt h₁).1
      have hA : st'.S.A = st.S.A ++ [⟨.modify, some b, region st.S p, .frame (st.S.view c).top, true⟩] := by obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1; rw [hS]; rfl
      have hlen : st'.S.A.length = st.S.A.length + 1 := by rw [hA]; simp
      have hres : (result st.S (.derive b p .modify : Demand Θ) o).2 = some (.desig st.S.A.length p) := by cases o <;> rfl
      have hdis : ∀ u ∈ got, u.taken ≠ v.taken := fun u hu => by
        have := moves_apart hL
        rw [hm] at this
        exact (List.pairwise_append.1 this).2.2 u hu v (.head _)
      have hsame : ∀ u ∈ got, bind env (some v.taken) (some (.desig st.S.A.length p)) u.taken = env u.taken := fun u hu => bind_other fun e => hdis u hu (Option.some.inj e).symm
      have hnew : bind env (some v.taken) (some (.desig st.S.A.length p)) v.taken = some (.desig st.S.A.length p) := by simp [bind]
      refine ⟨trivial, ?_⟩
      show Engaging L T f V₀ N st' env₀ (bind env (some v.taken) _) _
      rw [hres]
      refine .takes (got := got ++ [v]) (fun y hy => ?_) (by rw [hm]; simp) (waiting_step hL hk hk' hs hf hw (.inr ⟨_, _, _, rfl⟩) h₃ fun y hy _ a ha e => h₄ y hy (by rw [show b = a from e]; exact ha))
        (fun u hu => ?_) (fun u hu => ?_) ?_
      · rw [bind_other fun e => hy v (by simp) (Option.some.inj e)]; exact he y fun u hu => hy u (List.mem_append_left _ hu)
      · obtain ⟨a, q, g₁, g₂⟩ := hsp u hu; exact ⟨a, q, g₁, spent_step hs trivial g₂⟩
      · rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨a, b', q, g₁, g₂, g₃, g₄, g₅⟩ := hg u hu
          exact ⟨a, b', q, (hsame u hu).trans g₁, g₂, g₃, by omega, (destined_step hk hk' hs g₅ hf (fun e => by have : b = a := e; omega) fun l _ => ⟨nofun, id⟩).1⟩
        · rw [List.mem_singleton.1 hu]
          have hD := (destined_fresh hk hk' hs hpl).1
          rw [ht] at hD
          exact ⟨_, b, p, hnew, h₁, hw.grown, by omega, hD⟩
      · refine List.pairwise_append.2 ⟨hp.imp_of_mem fun hu hu' h a q a' q' e e' => h a q a' q' ((hsame _ hu).symm.trans e) ((hsame _ hu').symm.trans e'), List.pairwise_singleton _ _, fun u hu u' hu' a q a' q' e e' => ?_⟩
        rw [List.mem_singleton.1 hu'] at e'
        cases hnew.symm.trans e'
        obtain ⟨a₁, _, q₁, g₁, -, -, g₄, -⟩ := hg u hu
        cases g₁.symm.trans ((hsame u hu).symm.trans e)
        exact Nat.ne_of_lt g₄
  generalize hl : h :: l = l₀ at hi
  cases hi with
  | sets hi => exact sets hi hl.symm
  | takes he hm hw hsp hg hp => exact takes he hm hw hsp hg hp hl.symm
  | @ends gone left he hm hw hsp =>
    subst he
    cases left with
    | nil =>
      rw [List.append_nil] at hm
      exact takes (got := []) (left := L.moves) (fun _ _ => rfl) rfl hw (by rw [hm]; exact hsp) nofun .nil hl.symm
    | cons v left =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, rfl⟩ := hl
      have hv : v ∈ L.moves := by rw [hm]; simp
      obtain ⟨x, hx, hxt⟩ := Literal.mem_moves.1 hv
      obtain ⟨-, e, p, h₁, h₂⟩ := hR.moves x hx _ hxt
      simp only [Head.request, show (Opd.var v.held).eval env = _ from h₁, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq] at hr
      subst hr
      refine ⟨trivial, .ends (gone := gone ++ [v]) rfl (by rw [hm]; simp) (waiting_step hL hk hk' hs hf hw (.inl ⟨_, rfl⟩) id fun y hy hn a ha e' => ?_) fun u hu => ?_⟩
      · refine pairwise_all (fun _ _ h a h₁ h₂ => h a h₂ h₁) hR.apart x hx y hy (fun h => hn _ (h ▸ hxt)) a ?_ ha
        rw [hxt, ← show e = a from e']; exact Moving.gives h₁
      · rcases List.mem_append.1 hu with hu | hu
        · obtain ⟨a, q, g₁, g₂⟩ := hsp u hu; exact ⟨a, q, g₁, spent_step hs trivial g₂⟩
        · rw [List.mem_singleton.1 hu]; exact ⟨e, p, h₁, released hs⟩

/-- **Each O4 of an engagement is legal at its turn** (S1 §63.1–§63.9; B5.4.1; B8.2.1), contract included, in the state that the ends, the replacements and the establishments before it have left. -/
theorem engaging_legal (hL : L.Formed) {env₀ : Env} (hR : Resolved L T N env₀) (hk : KInvCA st.S) (hlib : st.L = ⟨[], []⟩) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) {h : Head Θ Empty × Option Nat}
    {l : List (Head Θ Empty × Option Nat)} (hi : Engaging L T f V₀ N st env₀ env (h :: l)) {a p b q : Nat} (hr : h.1.request env = some (.core (.transfer a p b q))) : Legal c (.transfer a p b q : Demand Θ) st := by
  have derives : ∀ {v : Moving}, (Head.derive v.src .modify : Head Θ Empty).request env ≠ some (.core (.transfer a p b q)) := fun h => by simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
  generalize hl : h :: l = l₀ at hi
  cases hi with
  | sets hi => exact setting_legal hk hlib ht hf hi hl.symm hr
  | @takes got left he hm hw hsp hg hp =>
    cases left with
    | nil => rw [List.append_nil] at hm; subst hm; exact setting_legal hk hlib ht hf (takes_over hL hR he hw hsp hg hp) hl.symm hr
    | cons v left => simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; exact absurd hr derives
  | @ends gone left he hm hw hsp =>
    cases left with
    | nil =>
      rw [List.append_nil] at hm; subst he
      cases hmv : L.moves with
      | nil =>
        rw [hmv] at hl
        exact setting_legal hk hlib ht hf (takes_over hL hR (fun _ _ => rfl) hw (by rw [hm]; exact hsp) (by rw [hmv]; nofun) (by rw [hmv]; exact .nil)) hl.symm hr
      | cons v left => rw [hmv] at hl; simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; exact absurd hr derives
    | cons v left =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl
      obtain ⟨rfl, -⟩ := hl
      simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr

/-- When no request remains, every field is established, and every reservation and every replacement of a direct move is ended (B5.4.1; B8.2.1). -/
theorem engaging_over (hL : L.Formed) {env₀ : Env} (hR : Resolved L T N env₀) (hi : Engaging L T f V₀ N st env₀ env []) : Setting L T f V₀ st env L.fields [] none := by
  have none_left : ∀ {pend : List (Field Θ Empty)} {half : Option Nat}, [] = establishing half pend → half = none ∧ pend = [] := fun {pend half} h => by
    cases half with
    | some t => cases h
    | none =>
      cases pend with
      | nil => exact ⟨rfl, rfl⟩
      | cons x pend =>
        simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_cons] at h
        cases ht : x.takes <;> rw [ht] at h <;> cases h
  have over : Setting L T f V₀ st env [] L.fields none → L.fields = [] → Setting L T f V₀ st env L.fields [] none := fun h e => by rw [e] at h ⊢; exact ⟨by rw [e]; rfl, h.dest, h.apart, nofun, nofun, nofun, h.ended, nofun⟩
  generalize hl : ([] : List (Head Θ Empty × Option Nat)) = l₀ at hi
  cases hi with
  | sets hi =>
    obtain ⟨rfl, rfl⟩ := none_left hl
    have := hi.fields; rw [List.append_nil] at this; subst this; exact hi
  | @takes got left he hm hw hsp hg hp =>
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 hl.symm
    obtain rfl := List.map_eq_nil_iff.1 h₁
    rw [List.append_nil] at hm; subst hm
    exact over (takes_over hL hR he hw hsp hg hp) (none_left h₂.symm).2
  | @ends gone left he hm hw hsp =>
    obtain ⟨h₁, h₂⟩ := List.append_eq_nil_iff.1 hl.symm
    obtain ⟨h₂, h₃⟩ := List.append_eq_nil_iff.1 h₂
    have hmv := List.map_eq_nil_iff.1 h₂
    subst he
    exact over (takes_over hL hR (fun _ _ => rfl) hw (by rw [hmv]; nofun) (by rw [hmv]; nofun) (by rw [hmv]; exact .nil)) (none_left h₃.symm).2

end

/-! ## Along an execution -/

theorem Literal.engagement_moves {L : Literal Θ Empty} :
    L.engagement = L.moves.map (fun v => (.release (.var v.held), none)) ++ (L.moves.map (fun v => (.derive v.src .modify, some v.taken)) ++ establishing none L.fields) := by
  unfold Literal.engagement Literal.moves establishing
  simp only [Option.toList_none, List.map_nil, List.nil_append]
  generalize L.fields = l
  congr 1
  · induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, ih, List.filterMap_cons]
      obtain ⟨ev, t, k, d⟩ := x; cases t <;> rfl
  · congr 1
    induction l with
    | nil => rfl
    | cons x l ih =>
      rw [List.flatMap_cons, ih, List.filterMap_cons]
      obtain ⟨ev, t, k, d⟩ := x; cases t <;> rfl

/-- **The conditions of the preparation, at the boundary of a literal** (B5.4.1; B8.2.1). The destination is a root place of the frame `f`, whose fields have no `Init` leaf; each field designates its element; the source of each direct move, and the evaluation place of
each nested production, holds a value that can go to its field; the provider of a direct move and that of a `&mut` are not the root authority of the destination; and a nested production has an evaluation place of its own, that no other field designates. Nothing is said of the requests of
the engagement. -/
structure Literal.Prepared (L : Literal Θ Empty) (T : ResultSlot Θ) (f : Nat) (st : Shared) (env : Env) : Prop where
  dest : Receives T L.shape f st.S
  into : ∀ x ∈ L.fields, x.into.eval env = some (.desig T.auth (T.place + x.part))
  blank : ∀ x ∈ L.fields, ∀ k ∈ L.shape.leavesOf x.part, st.S.I (T.place + k) ≠ .init
  moves : ∀ x ∈ L.fields, ∀ o h t, x.takes = .move o h t → ∃ b p, o.eval env = some (.desig b p) ∧ b ≠ T.auth ∧ Movable Θ st st.V p (T.place + x.part)
  nested : ∀ x ∈ L.fields, ∀ o, x.takes = .nested o → ∃ a p, o.eval env = some (.desig a p) ∧ a ≠ T.auth ∧ Sway st.S f a p ∧ Movable Θ st st.V p (T.place + x.part)
  lends : ∀ x ∈ L.fields, ∀ o h t, x.takes = .lend o h t → ∃ b p, o.eval env = some (.desig b p) ∧ b ≠ T.auth ∧ p < st.S.P.length
  apart : L.fields.Pairwise fun x y => ∀ o o' a p a' p', x.takes = .nested o → y.takes = .nested o' → o.eval env = some (.desig a p) → o'.eval env = some (.desig a' p') → a ≠ a'
  foreign : ∀ x ∈ L.fields, ∀ y ∈ L.fields, ∀ (v : Moving) o' b p a p', x.takes = v.takes → y.takes = .nested o' → v.src.eval env = some (.desig b p) → o'.eval env = some (.desig a p') → b ≠ a

section
variable {P : Program Θ Empty} {m : Mach} {L : Literal Θ Empty} {T : ResultSlot Θ} {c f : Nat} {C : Plan Θ Empty} {K : List (Kont Θ Empty)}

/-- The configuration is inside the engagement of the literal `L`, in the context `c`, above the continuations `K`; `V₀` are the contents and `N` the number of authorities at its boundary, and `env₀` its names there. No other context has a control. -/
structure EngagedAt (L : Literal Θ Empty) (T : ResultSlot Θ) (C : Plan Θ Empty) (K : List (Kont Θ Empty)) (c f : Nat) (V₀ : Content) (N : Nat) (env₀ : Env) (σ : Config (Ctl Θ Empty)) : Prop where
  kernel : KInvCA σ.st.S
  lib : σ.st.L = ⟨[], []⟩
  stack : ∃ B, σ.st.S.stk c = f :: B
  alone : ∀ d, d ≠ c → σ.Q d = none
  pos : ∃ q l, σ.Q c = some q ∧ q.phase.User ∧ Lined C K l q ∧ Engaging L T f V₀ N σ.st env₀ q.env l

theorem EngagedAt.top {V₀ : Content} {N : Nat} {env₀ : Env} {σ : Config (Ctl Θ Empty)} (h : EngagedAt L T C K c f V₀ N env₀ σ) : (σ.st.S.view c).top = f ∧ f ∈ σ.st.S.frames := by
  obtain ⟨B, hB⟩ := h.stack
  exact ⟨SC.view_top hB, SC.mem_frames_of (c := c) (by rw [hB]; exact .head _)⟩

/-- The heads of an engagement have one outcome. -/
theorem Engaging.direct {V₀ : Content} {N : Nat} {st : Shared} {env₀ env : Env} {l : List (Head Θ Empty × Option Nat)} (h : Engaging L T f V₀ N st env₀ env l) : ∀ h ∈ l, h.1.Direct := by
  have est : ∀ {half : Option Nat} {pend : List (Field Θ Empty)}, ∀ h ∈ establishing half pend, h.1.Direct := fun {half pend} h hh => by
    rcases List.mem_append.1 hh with hh | hh
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hh; trivial
    · obtain ⟨x, -, hh⟩ := List.mem_flatMap.1 hh
      cases ht : x.takes <;> rw [ht] at hh <;> simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at hh
      · rcases hh with rfl | rfl <;> trivial
      all_goals subst hh; trivial
  intro hd hh
  cases h with
  | sets => exact est hd hh
  | takes => rcases List.mem_append.1 hh with hh | hh
             · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hh; trivial
             · exact est hd hh
  | ends =>
    rcases List.mem_append.1 hh with hh | hh
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hh; trivial
    · rcases List.mem_append.1 hh with hh | hh
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hh; trivial
      · exact est hd hh

/-- The same, with a condition `J` on the state and the requests that remain. -/
structure EngagedWith (J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop) (L : Literal Θ Empty) (T : ResultSlot Θ) (C : Plan Θ Empty) (K : List (Kont Θ Empty)) (c f : Nat) (V₀ : Content) (N : Nat) (env₀ : Env) (σ : Config (Ctl Θ Empty)) : Prop where
  kernel : KInvCA σ.st.S
  lib : σ.st.L = ⟨[], []⟩
  stack : ∃ B, σ.st.S.stk c = f :: B
  alone : ∀ d, d ≠ c → σ.Q d = none
  pos : ∃ q l, σ.Q c = some q ∧ q.phase.User ∧ Lined C K l q ∧ Engaging L T f V₀ N σ.st env₀ q.env l ∧ J σ.st q.env l

theorem EngagedWith.engaged {J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop} {V₀ : Content} {N : Nat} {env₀ : Env} {σ : Config (Ctl Θ Empty)} (h : EngagedWith J L T C K c f V₀ N env₀ σ) : EngagedAt L T C K c f V₀ N env₀ σ :=
  let ⟨q, l, h₁, h₂, h₃, h₄, _⟩ := h.pos; ⟨h.kernel, h.lib, h.stack, h.alone, q, l, h₁, h₂, h₃, h₄⟩

theorem engaged_with {V₀ : Content} {N : Nat} {env₀ : Env} {σ : Config (Ctl Θ Empty)} : EngagedWith (fun _ _ _ => True) L T C K c f V₀ N env₀ σ ↔ EngagedAt L T C K c f V₀ N env₀ σ :=
  ⟨EngagedWith.engaged, fun h => let ⟨q, l, h₁, h₂, h₃, h₄⟩ := h.pos; ⟨h.kernel, h.lib, h.stack, h.alone, q, l, h₁, h₂, h₃, h₄, trivial⟩⟩

/-- Each request of the engagement keeps the condition `J`. -/
def Lasting (J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop) (L : Literal Θ Empty) (T : ResultSlot Θ) (c f : Nat) (V₀ : Content) (N : Nat) (env₀ : Env) : Prop :=
  ∀ {st st' : Shared} {env : Env} {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}, KInvCA st.S → (st.S.view c).top = f → f ∈ st.S.frames →
    Engaging L T f V₀ N st env₀ env (h :: l) → h.1.request env = some (.core d) → d.Engagement → Succ c d st o w st' → J st env (h :: l) → J st' (bind env h.2 (result st.S d o).2) l

theorem kept_true {V₀ : Content} {N : Nat} {env₀ : Env} : Lasting (fun _ _ _ => True) L T c f V₀ N env₀ := fun _ _ _ _ _ _ _ _ => trivial

/-- **A transition inside an engagement** (B5.4.1; B8.2.1): the engagement goes on, or it is over, and its control evaluates what follows the literal. -/
theorem engaged_step_with {J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop} (hdd : DDSound Θ.ks.toK) (hL : L.Formed) {V₀ : Content} {N : Nat} {env₀ : Env} (hR : Resolved L T N env₀) (hJ : Lasting J L T c f V₀ N env₀) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : EngagedWith J L T C K c f V₀ N env₀ σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    EngagedWith J L T C K c f V₀ N env₀ σ' ∨ ∃ q, σ.Q c = some q ∧ q.phase.User ∧ q.cur = .run C ∧ q.kont.map Kont.bare = K.map Kont.bare ∧ Setting L T f V₀ σ.st q.env L.fields [] none := by
  have htop := hi.engaged.top
  obtain ⟨q, l, hq, hu, hl, he, hj⟩ := hi.pos
  have hac : a.ctx = c := Classical.byContradiction fun hac => by
    have := hi.alone _ hac
    cases h with
    | tau h | op h | failed h | complete h => exact absurd (this.symm.trans h) nofun
  subst hac
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel
  have hal : ¬ a.Launches → ∀ d, d ≠ a.ctx → σ'.Q d = none := fun hn d hd => (others_same h hn d hd).trans (hi.alone d hd)
  obtain ⟨B, hB⟩ := hi.stack
  rcases lined_step h hq hu he.direct hl with ⟨rfl, hcur, hk⟩ | ⟨hreq, hst, q', hq', hph, henv, -, hl'⟩ | ⟨hd, l', d, o, ls, n, q', rfl, ha, hr, hs, hq', hph, henv, -, hl'⟩
  · exact .inr ⟨q, hq, hu, hcur, hk, engaging_over hL hR he⟩
  · exact .inl ⟨hk', by rw [hst]; exact hi.lib, ⟨B, by rw [hst]; exact hB⟩, hal (by cases h <;> first | exact id | cases hreq), q', l, hq', hph ▸ hu, hl', by rw [hst, henv]; exact he, by rw [hst, henv]; exact hj⟩
  · have hE : d.Engagement := by
      have := he.direct hd (.head _)
      obtain ⟨hd, x⟩ := hd
      cases hd <;> first
        | exact this.elim
        | (simp only [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff, Req.core.injEq] at hr
           first
             | (obtain ⟨_, _, rfl⟩ := hr; trivial)
             | (obtain ⟨_, _, _, _, rfl⟩ := hr; trivial))
    have hB' : σ'.st.S.stk a.ctx = f :: B := by rw [engagement_stack hs hE]; exact hB
    refine .inl ⟨hk', ?_, ⟨B, hB'⟩, hal (fun hl => by rw [ha] at hl; cases d <;> first | exact hl | exact hE), q', l', hq', hph ▸ hu, hl', ?_, by rw [henv]; exact hJ hi.kernel htop.1 htop.2 he hr hE hs hj⟩
    · rw [hs.2.2.2.2.1]; cases d <;> first | exact hi.lib | exact hE.elim
    · rw [henv]; exact (engaging_step hL hR hi.kernel hk' htop.1 (SC.mem_frames_of (c := a.ctx) (by rw [hB']; exact .head _)) he hr hs).2

/-- The same without a condition on what remains. -/
theorem engaged_step (hdd : DDSound Θ.ks.toK) (hL : L.Formed) {V₀ : Content} {N : Nat} {env₀ : Env} (hR : Resolved L T N env₀) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : EngagedAt L T C K c f V₀ N env₀ σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    EngagedAt L T C K c f V₀ N env₀ σ' ∨ ∃ q, σ.Q c = some q ∧ q.phase.User ∧ q.cur = .run C ∧ q.kont.map Kont.bare = K.map Kont.bare ∧ Setting L T f V₀ σ.st q.env L.fields [] none := by
  simp only [← engaged_with] at hi ⊢; exact engaged_step_with hdd hL hR kept_true hi h

/-- The request that the control asks for inside an engagement is that of the first head that remains. -/
theorem EngagedWith.asking {J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop} {V₀ : Content} {N : Nat} {env₀ : Env} {σ : Config (Ctl Θ Empty)} (hi : EngagedWith J L T C K c f V₀ N env₀ σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    {r : Req Θ Empty} (hr : request P q = some r) (hC : q.cur ≠ .run C) : ∃ h l, h.1.request q.env = some r ∧ Engaging L T f V₀ N σ.st env₀ q.env (h :: l) ∧ J σ.st q.env (h :: l) := by
  obtain ⟨q₀, l, hq₀, hu, hl, he, hj⟩ := hi.pos
  cases Option.some.inj (hq₀.symm.trans hq)
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  cases hl with
  | boundary hcur => simp only at hcur hu; subst hcur; exfalso; cases ph <;> first | exact hu.elim | cases hr
  | @start l _ hcur =>
    simp only at hcur hu; subst hcur
    cases l with
    | nil => exact absurd rfl hC
    | cons => exfalso; cases ph <;> first | exact hu.elim | cases hr
  | passed hcur hk =>
    simp only at hcur hk hu; subst hcur; exfalso
    cases k with
    | nil => cases hk
    | cons κ k =>
      simp only [List.map_cons, List.cons.injEq] at hk
      cases κ <;> simp only [Kont.bare, reduceCtorEq, false_and] at hk
      cases ph <;> first | exact hu.elim | cases hr
  | @asking hd l _ hcur =>
    simp only at hcur hu; subst hcur
    exact ⟨hd, l, by cases ph <;> first | exact hu.elim | exact hr, he, hj⟩

/-- **The O4 that a literal asks for is legal, at each state of its engagement** (S1 §63; B5.4.1), whether it has a successor or not. -/
theorem engaged_legal (hL : L.Formed) {V₀ : Content} {N : Nat} {env₀ : Env} (hR : Resolved L T N env₀) {σ : Config (Ctl Θ Empty)} (hi : EngagedAt L T C K c f V₀ N env₀ σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q)
    {a p b r : Nat} (hr : request P q = some (.core (.transfer a p b r))) (hC : q.cur ≠ .run C) : Legal c (.transfer a p b r : Demand Θ) σ.st :=
  let ⟨_, _, h₁, h₂, _⟩ := (engaged_with.2 hi).asking hq hr hC
  engaging_legal hL hR hi.kernel hi.lib hi.top.1 hi.top.2 h₂ h₁

/-- **The engagement of a literal on every execution** (B5.4.1; B8.2.1): on each prefix it goes on, or it has been completed, with each field established, and every reservation and replacement of a direct move ended. -/
theorem engaged_run_with {J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop} (hdd : DDSound Θ.ks.toK) (hL : L.Formed) {V₀ : Content} {N : Nat} {env₀ : Env} (hR : Resolved L T N env₀) (hJ : Lasting J L T c f V₀ N env₀) {s st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) s h st) : ∀ {σ : Config (Ctl Θ Empty)}, s = .running σ → EngagedWith J L T C K c f V₀ N env₀ σ →
      ((∀ x ∈ h, EngagedWith J L T C K c f V₀ N env₀ x.1) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → EngagedWith J L T C K c f V₀ N env₀ σ') ∨
        ∃ h₁ h₂ σ₁ q, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) s h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧ (∀ x ∈ h₁, EngagedWith J L T C K c f V₀ N env₀ x.1) ∧ EngagedWith J L T C K c f V₀ N env₀ σ₁ ∧
          σ₁.Q c = some q ∧ q.phase.User ∧ q.cur = .run C ∧ q.kont.map Kont.bare = K.map Kont.bare ∧ Setting L T f V₀ σ₁.st q.env L.fields [] none := by
  induction hr with
  | nil => intro σ e hi; subst e; exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact hi⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ e hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      have hs : σ₁ = σ₀ := by cases hst <;> rfl
      subst hs
      cases hr
      exact .inl ⟨fun x hx => by rw [List.mem_singleton.1 hx]; exact hi, fun σ' h => by rcases h with h | h <;> cases h; exact hi⟩
    | running σ₁ =>
      rcases engaged_step_with hdd hL hR hJ hi hst with hi' | ⟨q, hq, hu, hcur, hk, hs⟩
      · rcases ih rfl hi' with ⟨g₁, g₂⟩ | ⟨h₁, h₂, σ₂, q, rfl, g₁, g₂, g₃, g₄⟩
        · exact .inl ⟨List.forall_mem_cons.2 ⟨hi, g₁⟩, g₂⟩
        · exact .inr ⟨(σ₀, a) :: h₁, h₂, σ₂, q, rfl, .cons hst g₁, g₂, List.forall_mem_cons.2 ⟨hi, g₃⟩, g₄⟩
      · exact .inr ⟨[], (σ₀, a) :: h, σ₀, q, rfl, .nil _, .cons hst hr, nofun, hi, hq, hu, hcur, hk, hs⟩

/-- The same without a condition on what remains. -/
theorem engaged_run (hdd : DDSound Θ.ks.toK) (hL : L.Formed) {V₀ : Content} {N : Nat} {env₀ : Env} (hR : Resolved L T N env₀) {s st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) s h st) : ∀ {σ : Config (Ctl Θ Empty)}, s = .running σ → EngagedAt L T C K c f V₀ N env₀ σ →
      ((∀ x ∈ h, EngagedAt L T C K c f V₀ N env₀ x.1) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → EngagedAt L T C K c f V₀ N env₀ σ') ∨
        ∃ h₁ h₂ σ₁ q, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) s h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧ (∀ x ∈ h₁, EngagedAt L T C K c f V₀ N env₀ x.1) ∧ EngagedAt L T C K c f V₀ N env₀ σ₁ ∧
          σ₁.Q c = some q ∧ q.phase.User ∧ q.cur = .run C ∧ q.kont.map Kont.bare = K.map Kont.bare ∧ Setting L T f V₀ σ₁.st q.env L.fields [] none := by
  simp only [← engaged_with]; exact engaged_run_with hdd hL hR kept_true hr

/-- **From the boundary of a literal** (B5.4.1; B8.2.1): the reservations are those of its protocol, all still due; with the conditions of the preparation, the engagement starts. -/
theorem engaged_start_with {J : Shared → Env → List (Head Θ Empty × Option Nat) → Prop} {i N₀ M : Nat} {B : List Nat} {au : List (Nat × Nat)} {v₀ : Env} {σ : Config (Ctl Θ Empty)} {K' : List (Kont Θ Empty)} (hL : L.Formed) (hn : (L.guarded C).Names (upTo N₀ M))
    (hi : EarlyInv (L.guarded C) c i K' f B N₀ M (L.guarded C).stages [] au v₀ σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hcur : q.cur = .run (L.guarded C).rest)
    (hk : q.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare) (hlib : σ.st.L = ⟨[], []⟩) (hal : ∀ d, d ≠ c → σ.Q d = none) (hp : L.Prepared T f σ.st q.env) (hJ : J σ.st q.env L.engagement) :
    Resolved L T σ.st.S.A.length q.env ∧ EngagedWith J L T C (.scope ((L.guarded C).act i) :: K') c f σ.st.V σ.st.S.A.length q.env σ := by
  obtain ⟨q₀, hq₀, hu, hstk, -, hpos⟩ := hi.pos
  cases Option.some.inj (hq₀.symm.trans hq)
  obtain ⟨B', hB⟩ := hi.top
  have he : EnvIn (shownBut σ.st.S au) ((L.guarded C).own v₀) q.env := by cases hpos <;> assumption
  have hau : au.map (·.1) = L.fields.filterMap Field.reserved := hi.names.trans early_reserves
  -- the reservation of a field
  have res : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {h : Nat}, x.reserved = some h → ∃ e p, (h, e) ∈ au ∧ q.env h = some (.desig e p) ∧ Outstanding σ.st.S f e p := fun hx h hr => by
    have hm₀ : h ∈ au.map (·.1) := by rw [hau]; exact List.mem_filterMap.2 ⟨_, hx, hr⟩
    obtain ⟨⟨h', e⟩, hm, rfl⟩ := List.mem_map.1 hm₀
    obtain ⟨h₁, p, h₂, h₃⟩ := hi.taken _ hm
    exact ⟨e, p, hm, (he.2 _ h₁).trans h₂, h₃⟩
  have resv : ∀ {x : Field Θ Empty} {v : Moving}, x.takes = v.takes → x.reserved = some v.held := fun {x v} ht => by
    unfold Field.reserved; rw [ht]; obtain ⟨o, h, t, b⟩ := v; cases b <;> rfl
  -- the provider of a replacement is shown
  have prov : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {v : Moving} {b p : Nat}, x.takes = v.takes → v.src.eval q.env = some (.desig b p) → b < σ.st.S.A.length ∧ b ∉ au.map (·.2) := fun {x} hx {v b p} ht hb => by
    have hm : (.ask (.derive v.src .observe) (some v.held) : SiteStage Θ Empty) ∈ L.early := List.mem_flatMap.2 ⟨x, hx, List.mem_cons_of_mem _ (by rw [ht]; unfold Moving.takes; split <;> exact .head _)⟩
    have h₁ : (Head.derive v.src .observe : Head Θ Empty).Inside (upTo N₀ M) .none := Head.Owned.plain (hn _ hm).1
    have hold : (upTo N₀ M).Le (shownBut σ.st.S au) := ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb hi.grown.1, fun hm => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact absurd hb (Nat.not_lt.2 (hi.fresh e he))⟩, fun p hp => ⟨Nat.lt_of_lt_of_le hp hi.grown.2, id⟩⟩
    have h₂ := h₁.mono hold
    have h₃ : (Head.derive v.src .observe : Head Θ Empty).Inside (shownBut σ.st.S au) ((L.guarded C).own v₀) :=
      ⟨fun o' ho' => (h₂.opds o' ho').owned fun z hz => by rw [List.mem_singleton.1 ho']; have := (hL.fixed x hx z hz).1; rw [ht, v.source] at this; exact this, h₂.lits, h₂.honest⟩
    obtain ⟨d, hd, hin⟩ := h₃.request he (r := .core (.derive b p .observe)) (by simp only [Head.request, hb, Option.bind_some, LVal.desig?, Option.map_some])
    cases hd; exact hin.1
  have hown : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {o a p}, x.takes = .nested o → o.eval q.env = some (.desig a p) → a ∉ au.map (·.2) := fun {x} hx {o a p} ht ha hm => by
    obtain ⟨a', p', h₁, -, h₂, h₃⟩ := hp.nested x hx o ht
    cases h₁.symm.trans ha
    obtain ⟨⟨h, e⟩, hm₁, rfl⟩ := List.mem_map.1 hm
    obtain ⟨-, p₁, -, hO⟩ := hi.taken _ hm₁
    obtain ⟨_, ⟨y, hy, -, -, -, ym, -⟩, -⟩ := hO.held
    obtain ⟨l, hl⟩ := footprint_ne (parents_before hi.kernel.1.1.2) _ p (Nat.le_refl _) h₂.lt.2
    obtain ⟨⟨z, hz, -, zm, -⟩, -⟩ := h₂.sole l hl
    cases hy.symm.trans hz; rw [ym] at zm; cases zm
  have gives : ∀ {x : Field Θ Empty}, x ∈ L.fields → ∀ {a}, x.takes.gives q.env = some a → (∃ h, x.reserved = some h ∧ (h, a) ∈ au) ∨ ∃ o p, x.takes = .nested o ∧ o.eval q.env = some (.desig a p) := fun {x} hx {a} ha => by
    cases ht : x.takes with
    | move o h t | lend o h t =>
      obtain ⟨e, p, h₁, h₂, -⟩ := res hx (h := h) (by unfold Field.reserved; rw [ht])
      rw [ht, show Feeding.gives _ _ = some e by show ((q.env h).bind LVal.desig?).map _ = _; rw [h₂]; rfl] at ha; cases ha; exact .inl ⟨h, by unfold Field.reserved; rw [ht], h₁⟩
    | share o h =>
      obtain ⟨e, p, h₁, h₂, -⟩ := res hx (h := h) (by unfold Field.reserved; rw [ht])
      rw [ht, Feeding.gives_share h₂] at ha; cases ha; exact .inl ⟨h, by unfold Field.reserved; rw [ht], h₁⟩
    | copy => rw [ht] at ha; cases ha
    | nested o =>
      obtain ⟨a', p, h₁, -⟩ := hp.nested x hx o ht
      rw [ht, Feeding.gives_nested h₁] at ha; cases ha; exact .inr ⟨o, p, rfl, h₁⟩
  have hR : Resolved L T σ.st.S.A.length q.env := by
    refine ⟨?_, hp.into, fun x hx v ht => ⟨?_, ?_⟩, fun x hx o ht => ?_, fun x hx o h ht => ?_, ?_⟩
    · obtain ⟨y, hy, -⟩ := hp.dest.local.root; exact lt_of_getElem? hy
    · obtain ⟨b, p, h₁, h₂⟩ : ∃ b p, v.src.eval q.env = some (.desig b p) ∧ b ≠ T.auth := by
        obtain ⟨o, h, t, b⟩ := v
        cases b with
        | false => obtain ⟨b, p, h₁, h₂, -⟩ := hp.moves x hx o h t ht; exact ⟨b, p, h₁, h₂⟩
        | true => obtain ⟨b, p, h₁, h₂, -⟩ := hp.lends x hx o h t ht; exact ⟨b, p, h₁, h₂⟩
      obtain ⟨h₃, h₄⟩ := prov hx ht h₁
      refine ⟨b, p, h₁, h₃, h₂, fun y hy e => ?_⟩
      rcases gives hy e with ⟨h', -, hm⟩ | ⟨o', p', ht', h₅⟩
      · exact h₄ (List.mem_map_of_mem (f := (·.2)) hm)
      · exact hp.foreign x hx y hy v o' b p b p' ht ht' h₁ h₅ rfl
    · obtain ⟨e, p, -, h₁, h₂⟩ := res hx (resv ht); exact ⟨e, p, h₁, h₂.lt⟩
    · obtain ⟨a, p, h₁, h₂, h₃, -⟩ := hp.nested x hx o ht; exact ⟨a, p, h₁, h₃.lt.1, h₂⟩
    · obtain ⟨e, p, -, h₁, h₂⟩ := res hx (h := h) (by unfold Field.reserved; rw [ht]); exact ⟨e, p, h₁, h₂.lt⟩
    · have hnames : L.fields.Pairwise fun x y => ∀ h, x.reserved = some h → y.reserved ≠ some h :=
        (List.pairwise_flatMap.1 hL.names).2.imp fun {x y} h z hz hz' => by
          have m : ∀ {x : Field Θ Empty}, x.reserved = some z → z ∈ x.takes.names := fun {x} h => by
            unfold Field.reserved at h
            cases ht : x.takes <;> rw [ht] at h <;> cases h <;> exact .head _
          exact h z (m hz) z (m hz') rfl
      refine (hnames.and hp.apart).imp_of_mem fun {x y} hx hy ⟨h₁, h₂⟩ a ha ha' => ?_
      rcases gives hx ha with ⟨h, g₁, g₂⟩ | ⟨o, p, g₁, g₂⟩ <;> rcases gives hy ha' with ⟨h', g₃, g₄⟩ | ⟨o', p', g₃, g₄⟩
      · have : h = h' := by
          refine Classical.byContradiction fun hne => ?_
          have := hi.distinct
          rw [List.Nodup, List.pairwise_map] at this
          exact pairwise_all (fun _ _ h => Ne.symm h) this _ g₂ _ g₄ (fun e => hne (congrArg Prod.fst e)) rfl
        exact h₁ h g₁ (this ▸ g₃)
      · exact hown hy g₃ g₄ (List.mem_map_of_mem (f := (·.2)) g₂)
      · exact hown hx g₁ g₂ (List.mem_map_of_mem (f := (·.2)) g₄)
      · exact h₂ o o' a p a p' g₁ g₃ g₂ g₄ rfl
  refine ⟨hR, hi.kernel, hlib, ⟨B', hstk.trans ?_⟩, hal, q, L.engagement, hq, hu, .boundary hcur hk, ?_, hJ⟩
  · unfold Ctl.calls; rw [calls_bare hk]; exact hB
  · rw [Literal.engagement_moves]
    refine .ends (gone := []) rfl rfl ⟨hp.dest, hp.blank, fun x hx v b p ht hb => ?_, fun x hx o a p ht ha => ?_, fun x hx o h a p ht ha => ?_, Nat.le_refl _⟩ nofun
    · obtain ⟨o, h, t, b₀⟩ := v
      cases b₀ with
      | false => obtain ⟨b', p', h₁, -, h₂⟩ := hp.moves x hx o h t ht; cases h₁.symm.trans hb; exact ⟨h₂.place.1, fun _ => h₂⟩
      | true => obtain ⟨b', p', h₁, -, h₂⟩ := hp.lends x hx o h t ht; cases h₁.symm.trans hb; exact ⟨h₂, nofun⟩
    · obtain ⟨a', p', h₁, -, h₂⟩ := hp.nested x hx o ht
      cases h₁.symm.trans ha; exact h₂
    · obtain ⟨e, p', -, h₁, h₂⟩ := res hx (h := h) (by unfold Field.reserved; rw [ht])
      cases h₁.symm.trans ha; exact h₂

/-- The same without a condition on what remains. -/
theorem engaged_start {i N₀ M : Nat} {B : List Nat} {au : List (Nat × Nat)} {v₀ : Env} {σ : Config (Ctl Θ Empty)} {K' : List (Kont Θ Empty)} (hL : L.Formed) (hn : (L.guarded C).Names (upTo N₀ M))
    (hi : EarlyInv (L.guarded C) c i K' f B N₀ M (L.guarded C).stages [] au v₀ σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hcur : q.cur = .run (L.guarded C).rest)
    (hk : q.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare) (hlib : σ.st.L = ⟨[], []⟩) (hal : ∀ d, d ≠ c → σ.Q d = none) (hp : L.Prepared T f σ.st q.env) :
    Resolved L T σ.st.S.A.length q.env ∧ EngagedAt L T C (.scope ((L.guarded C).act i) :: K') c f σ.st.V σ.st.S.A.length q.env σ := by
  rw [← engaged_with]; exact engaged_start_with hL hn hi hq hcur hk hlib hal hp trivial

/-- **The engagement of a literal in an execution of a program** (B5.4.1; B8.2.1; S1 §63), from the boundary that `Traversed` gives, under the conditions of the preparation: at each state each O4 that it asks for is legal; and on each prefix it goes on, or
it has been completed, with every field established. No success is assumed: the O1, O3, O8 and O10 of the prefix are the actual ones, and a request without successor ends the prefix. -/
theorem literal_engagement (hP : InitContract P) (hL : L.Formed) {h₀ h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {i N M : Nat} {B : List Nat} {au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)}
    {st : RunState (Ctl Θ Empty)} {K' : List (Kont Θ Empty)} (hr₀ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ)) (hone : Unlaunched h₀) (hlk : ∀ x ∈ h₀, ¬ x.2.Locks) (hn : (L.guarded C).Names (upTo N M))
    (hi : EarlyInv (L.guarded C) c i K' f B N M (L.guarded C).stages [] au v σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hcur : q.cur = .run (L.guarded C).rest)
    (hk : q.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare) (hp : L.Prepared T f σ.st q.env) (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h st) :
    let Inside := EngagedAt L T C (.scope ((L.guarded C).act i) :: K') c f σ.st.V σ.st.S.A.length q.env
    (∀ σ', Inside σ' → ∀ q', σ'.Q c = some q' → q'.cur ≠ .run C → ∀ a p b r, request P q' = some (.core (.transfer a p b r)) → Legal c (.transfer a p b r : Demand Θ) σ'.st) ∧
      (((∀ x ∈ h, Inside x.1) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → Inside σ') ∨
        ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧ (∀ x ∈ h₁, Inside x.1) ∧ Inside σ₁ ∧
          σ₁.Q c = some q₁ ∧ q₁.phase.User ∧ q₁.cur = .run C ∧ q₁.kont.map Kont.bare = (Kont.scope ((L.guarded C).act i) :: K').map Kont.bare ∧ Setting L T f σ.st.V σ₁.st q₁.env L.fields [] none) := by
  have hal := run_alone hr₀ hone σ (.inl rfl)
  have hc : c = 0 := Classical.byContradiction fun hc => by rw [hal c hc] at hq; cases hq
  obtain ⟨hR, he⟩ := engaged_start hL hn hi hq hcur hk (run_library hr₀ hlk) (fun d hd => hal d (hc ▸ hd)) hp
  exact ⟨fun σ' h' q' hq' hC a p b r hr' => engaged_legal hL hR h' hq' hr' hC, engaged_run hP.disjoint hL hR hr rfl he⟩

/-! ## What a completed literal has established (B5.4.1; B8.2.1) -/

section
variable {st : Shared} {env : Env} {V₀ : Content}

/-- **Every leaf of the fields is `Init`** when the literal is complete. -/
theorem Setting.initialized (hk : KInvCA st.S) (h : Setting L T f V₀ st env L.fields [] none) : ∀ x ∈ L.fields, ∀ k ∈ L.shape.leavesOf x.part, st.S.I (T.place + k) = .init := fun x hx k hk₁ => by
  have hb := h.built x hx
  have hl := (staged_region h.dest.staged hk.1.1.2 hb.part).2 ⟨k, hk₁, rfl⟩
  have moved : ∀ {o}, x.takes.given = some o → st.S.I (T.place + k) = .init := fun ho => by
    obtain ⟨a, p, -, h₂⟩ := hb.moved _ ho; exact h₂.init _ hl
  cases ht : x.takes with
  | move o y t => exact moved (by rw [ht]; rfl)
  | nested o => exact moved (by rw [ht]; rfl)
  | copy o y => obtain ⟨vs, -, h₂, -⟩ := hb.copied o y ht; exact h₂ _ hl
  | share o y =>
    obtain ⟨hlf, a, p, -, h₂⟩ := hb.stored o y ht
    have hlt : T.place + x.part < st.S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb.part _) h.dest.staged.grafted.fits
    rw [region_single ((h.dest.staged.leaf hb.part).2 hlf) hlt] at hl
    rw [List.mem_singleton.1 hl]; exact h₂.init
  | lend o y t =>
    obtain ⟨hlf, a, p, -, h₂⟩ := hb.lent o y t ht
    have hlt : T.place + x.part < st.S.P.length := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hb.part _) h.dest.staged.grafted.fits
    rw [region_single ((h.dest.staged.leaf hb.part).2 hlf) hlt] at hl
    rw [List.mem_singleton.1 hl]; exact h₂.init

/-- **The replacements and the reservations of the direct moves are ended, and the reservation of a reference is stored, not ended** (B8.2.1): it is active, held by its field, which is anchored on it. -/
theorem Setting.rights (h : Setting L T f V₀ st env L.fields [] none) :
    (∀ x ∈ L.fields, ∀ o y t, x.takes = .move o y t → (∃ a p, env y = some (.desig a p) ∧ Spent st.S a) ∧ ∃ a p, env t = some (.desig a p) ∧ Spent st.S a) ∧
      ∀ x ∈ L.fields, ∀ o y, x.takes = .share o y → ∃ a p, env y = some (.desig a p) ∧ Stored st.S a p (T.place + x.part) :=
  ⟨fun x hx o y t ht => ⟨h.ended x hx _ (ht.trans Moving.of_move), (h.spent x hx o y t ht).resolve_left nofun⟩, fun x hx o y ht => ((h.built x hx).stored o y ht).2⟩

/-- **The reservation of a `&mut` is ended, and its replacement is stored, not ended** (B6.3.2–3): the authority that the field holds is another identity than the one that has kept the source until the engagement. -/
theorem Setting.lent (h : Setting L T f V₀ st env L.fields [] none) : ∀ x ∈ L.fields, ∀ o y t, x.takes = .lend o y t →
    (∃ a p, env y = some (.desig a p) ∧ Spent st.S a) ∧ ∃ a p, env t = some (.desig a p) ∧ StoredAs .modify st.S a p (T.place + x.part) :=
  fun x hx o y t ht => ⟨h.ended x hx _ (ht.trans Moving.of_lend), ((h.built x hx).lent o y t ht).2⟩

end

/-! ## The interruption of a literal (B4.4.3; B5.5.1–4) -/

/-- **The reservations of a literal, on every execution of a grounded program** (B4.4.3; B5.4.1–2; B5.5.1–3): the ones of the direct moves, and the observations that the references were to store. The results of `Withdrawal` for the protocol of a site
hold for that of a literal: on a transfer that abandons it, the due list is that of the actual history, its O3 are its inverse, and the whole list is ended when the region is left. -/
theorem literal_withdrawn (hP : InitContract P) (hg : P.Grounded) (hL : L.Formed) {h₀ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}
    (hr₀ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run (L.followed C)) {st : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h st) :
    ∃ f B, σ.st.S.stk c = q.calls ++ B ∧ (σ.st.S.view c).top = f ∧ (L.guarded C).Names (upTo σ.st.S.A.length σ.st.S.P.length) ∧
      (((∀ x ∈ h, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Entering₀ (L.guarded C) q q') ∨
        ∃ h₁ h₂ σ₁, h = h₁ ++ h₂ ∧ (∀ x ∈ h₁, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧
          EarlyInv (L.guarded C) c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length [] (L.guarded C).stages [] q.env σ₁ ∧
          Traversed P m (L.guarded C) c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length (.running σ₁) h₂ st) :=
  protocol_withdrawn hP hg hL.guarded hr₀ hq hu hcur hr

/-- **No direct move is engaged by an interrupted literal** (B5.4.2; B5.5.3): before its boundary it has taken no `Modify`, so that what it was to move is where it was. -/
theorem literal_unengaged (hL : L.Formed) {i N M : Nat} {B : List Nat} {K' : List (Kont Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (he : ∀ x ∈ h, ∃ done l au v, EarlyInv (L.guarded C) c i K' f B N M done l au v x.1) {s s' : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') :
    ∀ x ∈ h, ∀ md, takesMode L.names (framesOf K').length c x md → md = .observe := no_replacement hL.guarded he hr

end

/-! ## A literal whose destination is the place of the result (B4.6.1; B5.1.3; B5.4.1) -/

section
variable {X : Type}

/-- The return of the alternative `x` whose payload is a literal established in `P`: the literal, the code of the alternative, then the leaves that remain. -/
def Literal.returning (L : Literal Θ X) (T : ResultSlot Θ) (h : Channel) (x : Alternative) (edge : Nat) (fill : List (Nat × List Nat)) : Returning Θ X where
  id := L.id
  stages := L.early
  names := L.names
  payload := L.engagement ++ [(.write (T.out h.disc) (.lit (.data [h.code x])), none)]
  fill := fill
  select := .known x edge

theorem line_append {l l' : List (Head Θ X × Option Nat)} {C : Plan Θ X} : Site.line (l ++ l') C = Site.line l (Site.line l' C) := by
  induction l with
  | nil => rfl
  | cons h l ih => exact congrArg (Plan.seq _) ih

/-- **The elaboration of this return is that of the literal, followed by the rest of the preparation and by the selection**: the results on a literal are those of this preparation. -/
theorem Literal.returning_plan {L : Literal Θ X} {T : ResultSlot Θ} {h : Channel} {x : Alternative} {edge : Nat} {fill : List (Nat × List Nat)} :
    (L.returning T h x edge fill).plan T h = L.followed (Site.line ((.write (T.out h.disc) (.lit (.data [h.code x])), none) :: fill.map fun e => (.write (T.out e.1) (.lit (.data e.2)), none)) (.exit (Returning.way T x edge) none)) := by
  show Plan.scope _ _ = Plan.scope _ _
  congr 1
  show staging L.early _ = staging L.early _
  congr 1
  show Plan.seq _ _ = Plan.seq _ _
  congr 1
  show Site.line ((L.engagement ++ [_]) ++ fill.map _ ++ []) _ = _
  rw [List.append_nil, List.append_assoc, line_append]; rfl

/-- **The formation of a return by a literal** (B4.6.1; B5.1.1–3; B5.2.2; B5.4.1): that of the literal, whose fields are elements of `P` and whose sources are elsewhere; the discriminant and the leaves that remain are established by nothing else; and no transfer
of an expression with a reservation due has the way of the return. -/
theorem Literal.returning_formed {L : Literal Θ X} {T : ResultSlot Θ} {h : Channel} {x : Alternative} {edge : Nat} {fill : List (Nat × List Nat)} (hL : L.Formed) (hd : h.disc < L.shape.length)
    (hinto : ∀ y ∈ L.fields, y.into = T.out y.part) (hsrc : ∀ y ∈ L.fields, ∀ k < L.shape.length, y.takes.source ≠ T.out k) (hname : T.name ∉ L.names)
    (hway : ∀ d ∈ departures [] L.early, d.1 = Returning.way T x edge → d.2 = []) (hfill : ∀ e ∈ fill, L.shape.leaf e.1 = true)
    (honce : ((L.fields.flatMap fun y => L.shape.leavesOf y.part) ++ (L.shape.leavesOf h.disc ++ fill.flatMap fun e => L.shape.leavesOf e.1)).Nodup)
    (hwhole : ∀ l < L.shape.length, L.shape.leaf l = true → l ∈ (L.fields.flatMap fun y => L.shape.leavesOf y.part) ++ (L.shape.leavesOf h.disc ++ fill.flatMap fun e => L.shape.leavesOf e.1))
    (hparts : ∀ k ∈ h.parts x, ∀ l ∈ L.shape.leavesOf k, l ∈ L.fields.flatMap fun y => L.shape.leavesOf y.part) : (L.returning T h x edge fill).Formed T h L.shape := by
  have hG : ((L.returning T h x edge fill).guarded T h).Formed := by
    have := hL.guarded (C := .skip)
    exact ⟨this.shape, this.evals, this.once, this.separate, _, rfl⟩
  have hlt : ∀ {k}, L.shape.leaf k = true → k < L.shape.length := fun h => by unfold UnitShape.leaf at h; exact of_decide_eq_true (Bool.and_eq_true_iff.1 h).1
  have hcov : L.engagement.flatMap (fun a => Returning.covers T L.shape a.1) = L.fields.flatMap fun y => L.shape.leavesOf y.part := by
    have e₁ : ∀ l : List (Field Θ X), (l.flatMap fun y => (y.takes.ended : List (Head Θ X × Option Nat))).flatMap (fun a => Returning.covers T L.shape a.1) = [] := fun l => List.flatMap_eq_nil_iff.2 fun a (ha : a ∈ l.flatMap fun y => (y.takes.ended : List (Head Θ X × Option Nat))) => by
      obtain ⟨y, -, ha⟩ := List.mem_flatMap.1 ha
      cases ht : y.takes <;> rw [ht] at ha <;> simp only [Feeding.ended, List.mem_singleton, List.not_mem_nil] at ha
      all_goals subst ha; rfl
    have e₂ : ∀ l : List (Field Θ X), (l.flatMap fun y => (y.takes.replaced : List (Head Θ X × Option Nat))).flatMap (fun a => Returning.covers T L.shape a.1) = [] := fun l => List.flatMap_eq_nil_iff.2 fun a (ha : a ∈ l.flatMap fun y => (y.takes.replaced : List (Head Θ X × Option Nat))) => by
      obtain ⟨y, -, ha⟩ := List.mem_flatMap.1 ha
      cases ht : y.takes <;> rw [ht] at ha <;> simp only [Feeding.replaced, List.mem_singleton, List.not_mem_nil] at ha
      all_goals subst ha; rfl
    have e₃ : ∀ l : List (Field Θ X), (∀ y ∈ l, y ∈ L.fields) → (l.flatMap fun f => (f.takes.established f.into : List (Head Θ X × Option Nat))).flatMap (fun a => Returning.covers T L.shape a.1) = l.flatMap fun y => L.shape.leavesOf y.part := by
      intro l
      induction l with
      | nil => exact fun _ => rfl
      | cons y l ih =>
        intro hl
        have hp := (hL.parts y (hl y (.head _))).1
        rw [List.flatMap_cons, List.flatMap_append, ih fun z hz => hl z (.tail _ hz), List.flatMap_cons, hinto y (hl y (.head _))]
        congr 1
        cases y.takes with
        | move o a t =>
          show Returning.covers T L.shape (.transfer _ (T.out y.part) : Head Θ X) ++ (Returning.covers T L.shape (.release _ : Head Θ X) ++ []) = _
          rw [Returning.covers_transfer hp]; exact List.append_nil _
        | share o a | lend o a t => show Returning.covers T L.shape (.install _ (T.out y.part) : Head Θ X) ++ [] = _; rw [Returning.covers_install hp, List.append_nil]
        | copy o a => show Returning.covers T L.shape (.write (T.out y.part) _ : Head Θ X) ++ [] = _; rw [Returning.covers_write hp, List.append_nil]
        | nested o => show Returning.covers T L.shape (.transfer _ (T.out y.part) : Head Θ X) ++ [] = _; rw [Returning.covers_transfer hp, List.append_nil]
    unfold Literal.engagement
    rw [List.flatMap_append, List.flatMap_append, e₁, e₂, e₃ _ fun _ h => h]; rfl
  have hasks : ((L.returning T h x edge fill).asks T).flatMap (fun a => Returning.covers T L.shape a.1) =
      (L.fields.flatMap fun y => L.shape.leavesOf y.part) ++ (L.shape.leavesOf h.disc ++ fill.flatMap fun e => L.shape.leavesOf e.1) := by
    show ((L.engagement ++ [_]) ++ fill.map _).flatMap _ = _
    rw [List.flatMap_append, List.flatMap_append, hcov, List.append_assoc]
    congr 1
    congr 1
    · show Returning.covers T L.shape (.write (T.out h.disc) _ : Head Θ X) ++ [] = _; rw [Returning.covers_write hd, List.append_nil]
    · rw [List.flatMap_map, List.flatMap_def, List.flatMap_def]
      exact congrArg List.flatten (List.map_congr_left fun e he => Returning.covers_write (hlt (hfill e he)))
  have data : ∀ {vs : List Nat} {k : Nat}, (Opd.lit (.data vs)) ≠ T.out k := nofun
  have var : ∀ {y k : Nat}, (Opd.var y) ≠ T.out k := nofun
  refine ⟨hG, fun w hw d hd' e => ?_, fun hd' y hm o ho k hk => ?_, fun a ha => ?_, hfill, by rw [hasks]; exact honce, by rw [hasks]; exact hwhole, ⟨List.mem_append_right _ (.head _), fun k hk l hl => ?_⟩⟩
  · rw [List.mem_singleton.1 hw] at e; exact hway d hd' e
  · obtain ⟨f, hf, e | ⟨a, ha, e⟩⟩ := Literal.mem_early hm
    · cases e
    · cases e
      cases ht : f.takes <;> rw [ht] at ha <;> cases ha <;> (rw [List.mem_singleton.1 ho]; have := hsrc f hf k hk; rw [ht] at this; exact this)
  · rcases List.mem_append.1 ha with ha | ha
    · have hx := engagement_heads L a ha
      have nm : ∀ {f : Field Θ X}, f ∈ L.fields → ∀ z ∈ f.takes.names, z ≠ T.name := fun hf z hz e => hname (e ▸ List.mem_flatMap.2 ⟨_, hf, hz⟩)
      unfold Literal.engagement at ha
      rcases List.mem_append.1 ha with ha | ha
      · obtain ⟨f, hf, ha⟩ := List.mem_flatMap.1 ha
        cases ht : f.takes <;> rw [ht] at ha <;> simp only [Feeding.ended, List.mem_singleton, List.not_mem_nil] at ha
        all_goals subst ha; exact ⟨fun o ho k _ => by rw [List.mem_singleton.1 ho]; exact var, hx, nofun⟩
      · rcases List.mem_append.1 ha with ha | ha
        · obtain ⟨f, hf, ha⟩ := List.mem_flatMap.1 ha
          cases ht : f.takes <;> rw [ht] at ha <;> simp only [Feeding.replaced, List.mem_singleton, List.not_mem_nil] at ha
          all_goals
            rename_i o y t
            subst ha
            refine ⟨fun o' ho k hk => ?_, hx, fun e => nm hf t (by rw [ht]; exact .tail _ (.head _)) (Option.some.inj e)⟩
            rw [List.mem_singleton.1 ho]; have := hsrc f hf k hk; rw [ht] at this; exact this
        · obtain ⟨f, hf, ha⟩ := List.mem_flatMap.1 ha
          cases ht : f.takes <;> rw [ht] at ha <;> simp only [Feeding.established, List.mem_cons, List.not_mem_nil, or_false] at ha
          · rcases ha with rfl | rfl
            · exact ⟨fun _ _ => var, hx, nofun⟩
            · exact ⟨fun o ho k _ => by rw [List.mem_singleton.1 ho]; exact var, hx, nofun⟩
          · subst ha; exact ⟨fun _ _ => var, hx, nofun⟩
          · subst ha; exact ⟨fun _ _ => var, hx, nofun⟩
          · subst ha; exact ⟨fun _ _ => var, hx, nofun⟩
          · subst ha; exact ⟨fun k hk => by have := hsrc f hf k hk; rw [ht] at this; exact this, hx, nofun⟩
    · rw [List.mem_singleton.1 ha]; exact ⟨fun _ _ => data, nofun, nofun⟩
  · show l ∈ (L.engagement ++ [_]).flatMap _
    rw [List.flatMap_append, hcov]; exact List.mem_append_left _ (hparts k hk l hl)

end

end Ern.ControlFlow
