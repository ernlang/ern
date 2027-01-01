import Ern.ControlFlow.Engagement
import Ern.ControlFlow.Storable

/-!
# The O8 of a literal, at its turn (B6.3.2–4; B8.2.1; S1 §65)

The conditions of the preparation of the pointer fields are read at the boundary of the literal: each of their leaves is vacant and admits the
representation of an authority. They reach the O8 of the field through the actual requests of the engagement, so that each clause of S1 §65 holds in the state where the O8 is asked.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {L : Literal Θ Empty} {T : ResultSlot Θ} {st st' : Shared} {c f N : Nat} {V₀ : Content} {env₀ env : Env} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- A request of an engagement is an O3 or an O1 of the first two groups, or it belongs to the establishment of the fields. -/
theorem engaging_group (hL : L.Formed) (hR : Resolved L T N env₀) {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} (hi : Engaging L T f V₀ N st env₀ env (h :: l)) :
    (∃ done pend half, Setting L T f V₀ st env done pend half ∧ establishing half pend = h :: l) ∨ (∃ o, h.1 = .release o) ∨ ∃ o, h.1 = .derive o .modify := by
  generalize hl : h :: l = l₀ at hi
  cases hi with
  | sets hi => exact .inl ⟨_, _, _, hi, rfl⟩
  | @takes got left he hm hw hsp hg hp =>
    cases left with
    | nil => rw [List.append_nil] at hm; subst hm; exact .inl ⟨_, _, _, takes_over hL hR he hw hsp hg hp, rfl⟩
    | cons v left => simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; exact .inr (.inr ⟨_, rfl⟩)
  | @ends gone left he hm hw hsp =>
    cases left with
    | nil =>
      rw [List.append_nil] at hm; subst he
      cases hmv : L.moves with
      | nil =>
        rw [hmv] at hl
        exact .inl ⟨_, _, _, takes_over hL hR (fun _ _ => rfl) hw (by rw [hm]; exact hsp) (by rw [hmv]; nofun) (by rw [hmv]; exact .nil), rfl⟩
      | cons v left => rw [hmv] at hl; simp only [List.map_nil, List.nil_append, List.map_cons, List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; exact .inr (.inr ⟨_, rfl⟩)
    | cons v left => simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl; obtain ⟨rfl, -⟩ := hl; exact .inr (.inl ⟨_, rfl⟩)

/-- **What the O8 that the establishment asks for stores, and where** (B6.3.2; S1 §65.1–4): the reservation itself for a `&x`, the fresh replacement for a `&mut`, in the leaf of the first field that waits. The frame can store it there when this leaf is vacant. -/
theorem setting_stowable (hk : KInvCA st.S) (htop : (st.S.view c).top = f) {done pend : List (Field Θ Empty)} {half : Option Nat}
    (hi : Setting L T f V₀ st env done pend half) {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} (hl : establishing half pend = h :: l) {x a q : Nat}
    (hr : h.1.request env = some (.core (.install x a q))) : ∃ y pend', pend = y :: pend' ∧ half = none ∧ l = establishing none pend' ∧ y.takes.points = true ∧ y.takes.right env = some x ∧ a = T.auth ∧ q = T.place + y.part ∧
      (Vacant st.S q → Stowable st.S c x q) := by
  cases half with
  | some t =>
    simp only [establishing, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
  | none =>
    cases pend with
    | nil => cases hl
    | cons y pend =>
      have hy := hi.feeds y (.head _)
      have hinto : (y.into.eval env).bind LVal.desig? = some (T.auth, T.place + y.part) := by rw [hy.into]; rfl
      have hlocal := hi.dest.local
      -- the conditions on the leaf and on the authority
      have key : L.shape.leaf y.part = true → ∀ {m : Mode} {p : Nat}, (∃ ls, HeldAuth st.S x f m ls ∧ ∀ l, l ∈ ls ↔ l ∈ region st.S p) → x ≠ T.auth → Vacant st.S (T.place + y.part) → Stowable st.S c x (T.place + y.part) := by
        intro hlf m p ⟨ls, ⟨z, hz, za, zo, zh, zm, zl⟩, hls⟩ hne hv
        have hmem := hi.dest.staged.mem hk.1.1.2 hy.part hlf
        have hzo : z.origin ≠ none := by first | exact zo | (rw [Option.isSome_iff_ne_none] at zo; exact zo)
        obtain ⟨r, hr, ra, -, rm, rh, -⟩ := hlocal.root
        refine ⟨⟨z, hz, za, hzo, by rw [htop]; exact zh, hlocal.clear hk hz za hzo hmem⟩, ⟨(hi.dest.staged.leaf hy.part).2 hlf, ?_⟩, hv, T.auth, [], ⟨r, hr, ra, by rw [rm]; trivial, by rw [htop]; exact rh⟩, fun h => hne (List.mem_singleton.1 h), (sole_guards hk (hlocal.sole hmem)).2.1⟩
        obtain ⟨pl, pr, h₁, h₂, h₃⟩ := WF3.ownerOf hk.1.1.2 (show partOf st.S.flat.P (T.place + y.part) T.place from ⟨(mem_footprint.1 hmem).1, (mem_footprint.1 hmem).2.2.2⟩)
        obtain ⟨pr', h₄, -, h₅⟩ := hlocal.place
        cases Option.some.inj (h₂.symm.trans h₄)
        rw [htop]; exact pframe_iff.2 (.frame h₁ (h₃.trans h₅))
      simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_cons] at hl
      cases ht : y.takes <;> rw [ht] at hl <;> simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl <;> obtain ⟨rfl, hl⟩ := hl
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · rename_i o₁ h₁
        obtain ⟨hlf, b, p, hb, hO⟩ := hy.stored o₁ h₁ ht
        simp only [Head.request, hinto, show (Opd.var h₁).eval env = _ from hb, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq, Demand.install.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        refine ⟨y, pend, rfl, rfl, hl.symm, by rw [ht]; rfl, ?_, rfl, rfl, key hlf hO.held fun e => ?_⟩
        · rw [ht]; show ((env h₁).bind LVal.desig?).map _ = _; rw [hb]; rfl
        · obtain ⟨_, ⟨z, hz, -, -, -, zm, -⟩, -⟩ := hO.held
          obtain ⟨r, hr, -, -, rm, -⟩ := hlocal.root
          rw [e, hr] at hz; cases hz; rw [rm] at zm; cases zm
      · rename_i o₁ h₁ t₁
        obtain ⟨hlf, b, p, hb, hne, hD⟩ := hy.lent o₁ h₁ t₁ ht
        simp only [Head.request, hinto, show (Opd.var t₁).eval env = _ from hb, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq, Demand.install.injEq] at hr
        obtain ⟨rfl, rfl, rfl⟩ := hr
        refine ⟨y, pend, rfl, rfl, hl.symm, by rw [ht]; rfl, ?_, rfl, rfl, key hlf hD.auth hne⟩
        · rw [ht]; show ((env t₁).bind LVal.desig?).map _ = _; rw [hb]; rfl
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr

/-- The O4 that the establishment asks for moves a value that moves alone. -/
theorem setting_moves (hk : KInvCA st.S) {done pend : List (Field Θ Empty)} {half : Option Nat} (hi : Setting L T f V₀ st env done pend half) {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)}
    (hl : establishing half pend = h :: l) {a p b q : Nat} (hr : h.1.request env = some (.core (.transfer a p b q))) : Plain st.S p ∧ st.S.flat.Usable p := by
  cases half with
  | some t =>
    simp only [establishing, Option.toList_some, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq] at hl
    obtain ⟨rfl, -⟩ := hl
    simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
  | none =>
    cases pend with
    | nil => cases hl
    | cons y pend =>
      have hy := hi.feeds y (.head _)
      have moving : ∀ {o₁ : Opd}, y.takes.given = some o₁ → (Head.transfer o₁ y.into : Head Θ Empty).request env = some (.core (.transfer a p b q)) → Plain st.S p ∧ st.S.flat.Usable p := by
        intro o₁ ho hr
        obtain ⟨a', p', h₁, -, -, h₄⟩ := hy.moved o₁ ho
        simp only [Head.request, h₁, hy.into, Option.bind_some, LVal.desig?, Option.map_some, Option.some.injEq, Req.core.injEq, Demand.transfer.injEq] at hr
        obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
        obtain ⟨l₀, hl₀⟩ : ∃ l, l ∈ region st.S p' := footprint_ne (parents_before hk.1.1.2) _ p' (Nat.le_refl _) h₄.place.1
        exact ⟨h₄.plain, usable_up hk.1.1.2 (mem_footprint.1 hl₀).2.2 (h₄.usable l₀ hl₀)⟩
      simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_cons] at hl
      cases ht : y.takes <;> rw [ht] at hl <;> simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at hl <;> obtain ⟨rfl, -⟩ := hl
      · exact moving (by rw [ht]; rfl) hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      · exact moving (by rw [ht]; rfl) hr

/-- The requests that remain determine the fields that wait. -/
theorem suffix_unique {F : List (Field Θ Empty)} : ∀ {d₁ d₂ p₁ p₂ : List (Field Θ Empty)}, F = d₁ ++ p₁ → F = d₂ ++ p₂ → establishing none p₁ = establishing none p₂ → p₁ = p₂ := by
  have ne : ∀ (m p : List (Field Θ Empty)), establishing none (m ++ p) = establishing none p → m = [] := fun m p e => by
    cases m with
    | nil => rfl
    | cons x m =>
      have := congrArg List.length e
      simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_append, List.flatMap_cons, List.length_append] at this
      have hx : (x.takes.established x.into : List (Head Θ Empty × Option Nat)).length ≠ 0 := by cases x.takes <;> nofun
      omega
  intro d₁ d₂ p₁ p₂ h₁ h₂ e
  rcases List.append_eq_append_iff.1 (h₁.symm.trans h₂) with ⟨m, -, rfl⟩ | ⟨m, -, rfl⟩
  · rw [ne m p₂ e]; rfl
  · rw [ne m p₁ e.symm]; rfl

/-- The context `c` is the only live one, and among the requests that remain, those of the fields that wait are the last ones, no other is an O8, and each pointer field that waits has a vacant leaf. -/
structure Roomed (L : Literal Θ Empty) (T : ResultSlot Θ) (c : Nat) (st : Shared) (_ : Env) (l : List (Head Θ Empty × Option Nat)) : Prop where
  sole : ∀ d, d ≠ c → st.S.stk d = []
  room : ∃ done pend pre, L.fields = done ++ pend ∧ l = pre ++ establishing none pend ∧ (∀ h ∈ pre, ∀ x a, h.1 ≠ .install x a) ∧ ∀ x ∈ pend, x.takes.points = true → Vacant st.S (T.place + x.part)

/-- **Each request of the engagement leaves the leaves of the pointer fields that wait vacant** (B6.3.2; S1 §60–§65). -/
theorem roomed_kept (hL : L.Formed) (hR : Resolved L T N env₀) : Lasting (Roomed L T c) L T c f V₀ N env₀ := by
  intro st st' env h l d o w hk ht hf hi hr hd hs ⟨hsole, done, pend, pre, e₁, e₂, hpre, hv⟩
  have keep : ∀ {q : Nat}, (∀ x a, d ≠ .install x a q) → Vacant st.S q → Vacant st'.S q := fun {q} hne hv => by
    refine vacant_step hk hs hv ?_
    cases d <;> first | exact hd.elim | trivial | skip
    · rcases engaging_group hL hR hi with ⟨_, _, _, hi, hl⟩ | ⟨o, e⟩ | ⟨o, e⟩
      · exact setting_moves hk hi hl hr
      all_goals rw [e] at hr; simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
    · intro e; subst e; exact hne _ _ rfl
  refine ⟨fun d' hd' => by rw [engagement_stack hs hd]; exact hsole d' hd', ?_⟩
  cases pre with
  | cons h₀ pre =>
    rw [List.cons_append] at e₂
    obtain ⟨rfl, rfl⟩ := List.cons.inj e₂
    refine ⟨done, pend, pre, e₁, rfl, fun h hm => hpre h (.tail _ hm), fun x hx hp => keep (fun a b e => ?_) (hv x hx hp)⟩
    subst e
    have hne := hpre h (.head _)
    obtain ⟨hd', n⟩ := h
    cases hd' <;> first | exact hne _ _ rfl | (simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr; done) | (rename_i e; cases e <;> simp [Head.request, EndOp.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr)
  | nil =>
    cases pend with
    | nil => cases e₂
    | cons x pend =>
      have hx : x ∈ L.fields := by rw [e₁]; exact List.mem_append_right _ (.head _)
      obtain ⟨pre, hest, hpre⟩ : ∃ pre, l = pre ++ establishing none pend ∧ ∀ h ∈ pre, ∀ x a, h.1 ≠ .install x a := by
        have e₂ : h :: l = x.takes.established x.into ++ establishing none pend := by
          rw [e₂]; simp only [establishing, Option.toList_none, List.map_nil, List.nil_append, List.flatMap_cons]
        cases ht : x.takes <;> rw [ht] at e₂ <;> simp only [Feeding.established, List.cons_append, List.nil_append, List.cons.injEq] at e₂
        · rename_i t
          exact ⟨[(.release (.var t), none)], e₂.2, fun h hm x a => by rw [List.mem_singleton.1 hm]; exact fun e => nomatch e⟩
        all_goals exact ⟨[], e₂.2, fun h hm => absurd hm List.not_mem_nil⟩
      refine ⟨done ++ [x], pend, pre, by rw [e₁, List.append_assoc]; rfl, hest, hpre, fun z hz hp => keep (fun a b e => ?_) (hv z (.tail _ hz) hp)⟩
      subst e
      rcases engaging_group hL hR hi with ⟨_, _, _, hi, hl⟩ | ⟨o, e⟩ | ⟨o, e⟩
      · obtain ⟨y, pend₁, rfl, rfl, -, hy, -, -, hq, -⟩ := setting_stowable hk ht hi hl hr
        have e₃ : establishing none (y :: pend₁) = establishing none (x :: pend) := hl.trans (by rw [e₂, List.nil_append])
        rw [(List.cons.inj (suffix_unique hi.fields e₁ e₃)).1] at hy hq
        have hpart : z.part = x.part := Nat.add_left_cancel hq
        have hlf := (hL.parts x hx).2 hy
        have hin : x.part ∈ L.shape.leavesOf x.part := UnitShape.mem_leavesOf.2 ⟨(hL.parts x hx).1, hlf, (UnitShape.within_iff hi.dest.staged.shape).2 (.inl rfl)⟩
        have := hL.disjoint
        rw [e₁] at this
        exact (List.pairwise_cons.1 (List.pairwise_append.1 this).2.1).1 z hz _ hin (hpart ▸ hin)
      all_goals rw [e] at hr; simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr

/-- **What the pointer fields of a literal need at its boundary** (B6.3.2; B1.4.2–5; S1 §65.2–3): each of their leaves is vacant, relies on no protocol, and admits the representation of an authority. The two last conditions are those of the program on the type of the
leaf; they do not depend on the state. -/
structure Literal.Room (L : Literal Θ Empty) (T : ResultSlot Θ) (S : SC) : Prop where
  vacant : ∀ x ∈ L.fields, x.takes.points = true → Vacant S (T.place + x.part)
  plain : ∀ x ∈ L.fields, x.takes.points = true → Θ.ks.SharedDiscipline (T.place + x.part) ≠ some .synchronized
  admits : ∀ x ∈ L.fields, x.takes.points = true → ∀ a, Ordinary Θ (T.place + x.part) → Θ.Valid (T.place + x.part) (Θ.repr a)

/-- **The O8 that the establishment asks for is legal, and it is that of the first field that waits** (S1 §65; B6.3.2). -/
theorem engaging_stows (hL : L.Formed) (hR : Resolved L T N env₀) (hk : KInvCA st.S) (hlib : st.L = ⟨[], []⟩) {B : List Nat} (hstk : st.S.stk c = f :: B) {S₀ : SC} (hroom : L.Room T S₀)
    {h : Head Θ Empty × Option Nat} {l : List (Head Θ Empty × Option Nat)} (hi : Engaging L T f V₀ N st env₀ env (h :: l)) (hj : Roomed L T c st env (h :: l)) {x a q : Nat} (hr : h.1.request env = some (.core (.install x a q))) :
    Legal c (.install x a q : Demand Θ) st ∧ ∃ y ∈ L.fields, y.takes.points = true ∧ y.takes.right env = some x ∧ a = T.auth ∧ q = T.place + y.part := by
  rcases engaging_group hL hR hi with ⟨_, _, _, hi, hl⟩ | ⟨o, e⟩ | ⟨o, e⟩
  · obtain ⟨y, pend₁, rfl, rfl, -, hy, hx, ha, hq, hs⟩ := setting_stowable hk (SC.view_top hstk) hi hl hr
    have hyL : y ∈ L.fields := by rw [hi.fields]; exact List.mem_append_right _ (.head _)
    refine ⟨?_, y, hyL, hy, hx, ha, hq⟩
    obtain ⟨hsole, done, pend, pre, e₁, e₂, hpre, hv⟩ := hj
    cases pre with
    | cons h₀ pre =>
      rw [List.cons_append] at e₂
      obtain ⟨rfl, -⟩ := List.cons.inj e₂
      have hne := hpre h (.head _)
      obtain ⟨hd', n⟩ := h
      cases hd' <;> first | exact absurd rfl (hne _ _) | (simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr; done) | (rename_i e; cases e <;> simp [Head.request, EndOp.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr)
    | nil =>
      have e₃ : establishing none (y :: pend₁) = establishing none pend := hl.trans (by rw [e₂, List.nil_append])
      have hyv := hv y (suffix_unique hi.fields e₁ e₃ ▸ .head _) hy
      subst hq
      exact (hs hyv).legal hk hlib (by rw [SC.view_top hstk]; exact topmost_alone hk hstk hsole) (hroom.plain y hyL hy) (hroom.admits y hyL hy x)
  all_goals rw [e] at hr; simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr

end

end Ern.ControlFlow
