import Ern.ControlFlow.Sound

/-!
# The entry of a judged plan (S1 §47, §72; B1.6, B2.1.4, B3.6.5)

* `framed`: the program of a plan in the entry frame of a declared shape, after a fixed prefix that initializes the provider. It has no
  static and no parameter;
* `frameFacts`: the facts of this entry;
* `Declared.run`: the program reaches this entry;
* `Declared.entered`: the state there is represented by these facts, and it satisfies the premises of the capacity.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

section
variable {Θ : Contracts}

/-- The program of the plan `D` in a frame of shape `s` with the bindings `env`: its prefix writes the scalar `v` in the provider `pr`
through the authority `a` (B2.1.4). -/
def framed (s : LocalShape) (env : Env) (a pr v : Nat) (D : Plan Θ Empty) : Program Θ Empty where
  statics := []
  initV := fun _ => none
  locals := s
  entryEnv := env
  entry := .seq (.op (.write (.lit (.desig a pr)) (.lit (.data [v]))) none .skip .skip) D

/-- The names of an entry frame: its places and its root authorities have the identities of their order (S1 §72). -/
def frameNames (s : LocalShape) : Naming where
  base i := if i = 0 then some 0 else none
  aut a := if a.site = 0 ∧ a.old = false ∧ a.ix < (Decls.rootsOf s).length then some a.ix else none
  pin _ := none

/-- The values of the names at the entry: the bindings, and the literal designations. -/
def frameVals (env : Env) : NKey → Option LVal
  | (0, x, _) => env x
  | (4, a, p) => some (.desig a p)
  | _ => none

/-- The facts of the entry of a plan in a frame of the shape of the declarations (B3.6.5), for the names `names` that designate the
authority and the place of the given identities: the places are alive and not initialized, but the provider `pr`; the authorities are the roots of the
frame, active, exclusive and held by it. -/
def frameFacts (Γ : Decls) (K : Skel) (pr : Nat) (names : List (NKey × Nat × Nat)) : List Atom :=
  .caller :: names.flatMap (fun n => [.bound n.1, .right n.1 0 ⟨0, n.2.1, false⟩, .place n.1 0 ⟨0, n.2.2, false⟩]) ++
    (spotsOf Γ K 0).flatMap (fun p => .live p :: if (Γ.kids K p).isEmpty then [.ini p (if p.ix = pr then .init else .uninit)] else []) ++
    (Decls.rootsOf (Γ.shape K 0)).zipIdx.flatMap fun r => .act ⟨0, r.2, false⟩ :: .excl ⟨0, r.2, false⟩ :: .framed ⟨0, r.2, false⟩ ::
      (Γ.leaves K ⟨0, r.1, false⟩).map (.foot ⟨0, r.2, false⟩)

/-- The state after the O6 of a frame of shape `s` from a state without static (S1 §47, §72), the initialization aside. -/
structure Opened (s : LocalShape) (S : SC) : Prop where
  P : S.P = enterP (S3.init []) s
  A : S.A = (enterEff (S3.init []) [] s).A
  D : ∀ q, S.D q = []
  dead : ∀ q, S.dead q = false
  pins : S.pins = []
  C : S.C = [⟨[1, 0], .live, none⟩]

theorem opened_enter {s : LocalShape} : Opened s (enterEffC (SC.ofS3 (S3.init [])) 0 [] s) where
  P := rfl
  A := rfl
  D q := by simp only [enterEffC, enterEff, SC.set]; split <;> rfl
  dead q := by simp only [enterEffC, enterEff, SC.set]; split <;> rfl
  pins := rfl
  C := rfl

/-- The leaves of a leaf (S1 §40). -/
theorem footprint_leaf {P : List Place} {d : Nat} (hd : isLeaf P d) (hlt : d < P.length) : footprint P d = [d] := by
  have hn : (footprint P d).Nodup := List.nodup_range.filter _
  have hm : ∀ l, l ∈ footprint P d ↔ l = d := fun l => Arena.mem_footprint_leaf hd hlt
  cases e : footprint P d with
  | nil => rw [e] at hm; exact absurd ((hm d).2 rfl) (by simp)
  | cons x l =>
    rw [e] at hm hn
    cases (hm x).1 List.mem_cons_self
    cases l with
    | nil => rfl
    | cons y l =>
      cases (hm y).1 (.tail _ List.mem_cons_self)
      exact absurd List.mem_cons_self (List.nodup_cons.1 hn).1

theorem Opened.write {s : LocalShape} {S : SC} (h : Opened s S) {t : S3} {ls : List Nat} (ht : t = S.view 0) : Opened s (S.set (write3Eff t ls)) := by
  subst ht; exact ⟨h.P, h.A, h.D, h.dead, h.pins, h.C⟩

namespace Opened
variable {s : LocalShape} {S : SC} (h : Opened s S)
include h

theorem stk (d : Nat) : S.stk d = if d = 0 then [1, 0] else [] := by
  unfold SC.stk; rw [h.C]
  cases d with
  | zero => rfl
  | succ d => rfl

theorem solo : Solo S := ⟨SC.live_of_stk (by rw [h.stk]; nofun), by rw [h.stk]; exact Nat.le_refl _, fun d hd => by rw [h.stk, ite_eq_right hd]⟩

theorem F : S.flat.F = [1, 0] := h.solo.frames.trans (h.stk 0)

theorem length : S.P.length = s.length := by rw [h.P, enterP_len]; exact Nat.zero_add _

theorem get {j : Nat} (hj : j < s.length) : S.P[j]? = some ⟨(s[j]?).bind (·.1), .frame 1, ((s[j]?).map (·.2)).getD 0⟩ := by
  have := enterP_new (s := S3.init []) hj
  rw [show (S3.init []).P.length + j = j from Nat.zero_add j] at this
  rw [h.P, this]
  simp only [LocalShape.toShape, List.getElem?_map]
  cases s[j]? <;> rfl

theorem usable {j : Nat} : S.flat.Usable j ↔ j < s.length := by
  constructor
  · intro hu; rw [← h.length]; cases hu <;> exact lt_of_getElem? ‹_›
  · intro hj; exact .frame (h.get hj) (h.dead j) rfl (by rw [h.F]; exact List.mem_cons_self)

theorem auths : S.A = (Decls.rootsOf s).map fun i => ⟨.modify, none, footprint S.P i, .frame 1, true⟩ := by
  have hr : rootIdx s.toShape = Decls.rootsOf s := by
    unfold rootIdx Decls.rootsOf; rw [toShape_length]
    refine List.filter_congr fun i _ => ?_
    simp only [LocalShape.toShape, List.getElem?_map]; cases s[i]? <;> rfl
  rw [h.A, h.P]
  simp only [enterEff, shapeOwner_toShape, hr]
  show _ ++ _ = _
  simp [S3.init, shapeP, mapI, rootIdx]

theorem auth {k : Nat} {y : Authority} : S.A[k]? = some y ↔ ∃ i, (Decls.rootsOf s)[k]? = some i ∧ y = ⟨.modify, none, footprint S.P i, .frame 1, true⟩ := by
  rw [h.auths, List.getElem?_map, Option.map_eq_some_iff]; simp only [eq_comm]

theorem parent {j : Nat} (hj : j < s.length) : parentOf S.P j = (s[j]?).bind (·.1) := by simp [parentOf, h.get hj]

theorem laid {Γ : Decls} {K : Skel} (hs : Γ.shape K 0 = s) (hok : ShapeOK 0 s.toShape) : Laid S.P (Γ.shape K 0) 0 := by
  rw [hs]
  have hp : ∀ {r x}, parentOf S.P r = some x → r < s.length ∧ x < r := fun {r x} hr => by
    have hlt : r < s.length := by
      cases e : S.P[r]? with
      | none => simp [parentOf, e] at hr
      | some => rw [← h.length]; exact lt_of_getElem? e
    refine ⟨hlt, ?_⟩
    rw [h.parent hlt] at hr
    have := shape_parent hok hlt (r := x) (by rw [← hr]; simp only [LocalShape.toShape, List.getElem?_map]; cases s[r]? <;> rfl)
    omega
  exact ⟨by rw [h.length]; omega, fun j hj => by rw [Nat.zero_add, h.parent hj]; simp, fun r x hr _ _ => ⟨Nat.zero_le _, by rw [Nat.zero_add]; exact (hp hr).1⟩,
    fun r x hr => (hp hr).2⟩

theorem top : S.flat.top = 1 := by unfold S3.top; rw [h.F]; rfl

/-- The names of the entry frame cover its state (B3.2.1). -/
theorem names {Γ : Decls} {K : Skel} {G : Rules} (hs : Γ.shape K 0 = s) (hok : ShapeOK 0 s.toShape) (hr : G.rights = (Decls.rootsOf s).length)
    (ho : ∀ j < s.length, G.outer ⟨0, j, false⟩ = false) (hk : ∀ j < s.length, Kinded Θ G (kindOf Γ K ⟨0, j, false⟩) j) :
    Names Γ K Θ G (frameNames s) S.flat where
  laid i b hb := by
    simp only [frameNames, Option.ite_none_right_eq_some, Option.some.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb; exact h.laid hs hok
  apart i j b c hb hc hn := by
    simp only [frameNames, Option.ite_none_right_eq_some] at hb hc; exact absurd (hb.1.trans hc.1.symm) hn
  autIn a i ha := by
    simp only [frameNames, Option.ite_none_right_eq_some, Option.some.injEq] at ha
    obtain ⟨⟨h₁, h₂, h₃⟩, rfl⟩ := ha
    refine ⟨mem_auths.2 ⟨?_, by omega⟩, ?_⟩
    · rw [h₁]; exact List.mem_map.2 ⟨a.ix, List.mem_range.2 (hr ▸ h₃), by cases a; simp_all⟩
    · show a.ix < S.A.length; rw [h.auths, List.length_map]; exact h₃
  autInj a b i ha hb := by
    simp only [frameNames, Option.ite_none_right_eq_some, Option.some.injEq] at ha hb
    cases a; cases b; simp_all
  auts i hi := by
    obtain ⟨y, hy, -⟩ := hi
    obtain ⟨r, hr', -⟩ := h.auth.1 hy
    exact ⟨⟨0, i, false⟩, by simp [frameNames, lt_of_getElem? hr']⟩
  plcs i hi := ⟨⟨0, i, false⟩, Naming.plc_some.2 ⟨rfl, by rw [hs]; exact h.usable.1 hi, 0, rfl, (Nat.zero_add _).symm⟩⟩
  pinIn _ _ h := nomatch h
  pinInj _ _ _ h := nomatch h
  pins o z hz := by rw [show S.flat.pins = [] from h.pins] at hz; cases hz
  unit i b hb := nomatch hb
  entry b hb j hj _ := by
    cases hb
    rw [hs] at hj
    rw [Nat.zero_add]
    exact ⟨_, _, h.get hj, rfl, by rw [h.top, ho j hj]; simp⟩
  kinds p i hp := by
    obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 hp
    simp only [frameNames, Option.ite_none_right_eq_some, Option.some.injEq] at hb
    obtain ⟨h₃, rfl⟩ := hb
    rw [h₃, hs] at h₂
    have := hk p.ix h₂
    rw [Nat.zero_add]; cases p; cases h₁; cases h₃; exact this

/-- The facts of the entry frame on the roles are those of its state (B3.6.1). -/
theorem roles {Γ : Decls} {K : Skel} {G : Rules} {t : Atom → Bool} {pr : Nat} {nm : List (NKey × Nat × Nat)} (hs : Γ.shape K 0 = s)
    (hok : ShapeOK 0 s.toShape) (hI : ∀ j < s.length, S.I j = if j = pr then .init else .uninit)
    (ht : ∀ f, t f = true ↔ f ∈ frameFacts Γ K pr nm) : Roles Γ K G (frameNames s) S.flat t := by
  have hplc : ∀ {p : Ref} {i}, (frameNames s).plc Γ K p = some i ↔ p.site = 0 ∧ p.old = false ∧ p.ix < s.length ∧ i = p.ix := fun {p i} => by
    rw [Naming.plc_some]
    constructor
    · rintro ⟨h₁, h₂, b, hb, rfl⟩
      simp only [frameNames, Option.ite_none_right_eq_some, Option.some.injEq] at hb
      obtain ⟨h₃, rfl⟩ := hb
      rw [h₃, hs] at h₂; exact ⟨h₃, h₁, h₂, Nat.zero_add _⟩
    · rintro ⟨h₁, h₂, h₃, rfl⟩
      exact ⟨h₂, by rw [h₁, hs]; exact h₃, 0, by simp [frameNames, h₁], (Nat.zero_add _).symm⟩
  have haut : ∀ {a : Ref} {i}, (frameNames s).aut a = some i ↔ (a.site = 0 ∧ a.old = false ∧ a.ix < (Decls.rootsOf s).length) ∧ a.ix = i := by
    intro a i; simp only [frameNames, Option.ite_none_right_eq_some, Option.some.injEq]
  have hA : ∀ {i : Nat} {y : Authority}, S.flat.A[i]? = some y → ∃ r, (Decls.rootsOf s)[i]? = some r ∧ y = ⟨.modify, none, footprint S.P r, .frame 1, true⟩ := h.auth.1
  have hroot : ∀ {k r}, (Decls.rootsOf s)[k]? = some r → r < s.length := fun hk =>
    List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? hk)).1
  have hget : ∀ {a : Ref}, a.site = 0 ∧ a.old = false ∧ a.ix < (Decls.rootsOf s).length →
      ∃ r, (Decls.rootsOf s)[a.ix]? = some r ∧ S.flat.A[a.ix]? = some ⟨.modify, none, footprint S.P r, .frame 1, true⟩ := fun ha =>
    ⟨_, List.getElem?_eq_getElem ha.2.2, h.auth.2 ⟨_, List.getElem?_eq_getElem ha.2.2, rfl⟩⟩
  have hz : ∀ (a : Ref), (∃ r, r ∈ (Decls.rootsOf s).zipIdx ∧ a = ⟨0, r.2, false⟩) ↔ a.site = 0 ∧ a.old = false ∧ a.ix < (Decls.rootsOf s).length := fun a => by
    constructor
    · rintro ⟨⟨r, k⟩, hr, rfl⟩; exact ⟨rfl, rfl, lt_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.1 hr)⟩
    · rintro ⟨h₁, h₂, h₃⟩
      exact ⟨(_, a.ix), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem h₃), by cases a; simp_all⟩
  have hsp : ∀ {p : Ref}, p ∈ spotsOf Γ K 0 ↔ p.site = 0 ∧ p.old = false ∧ p.ix < s.length := fun {p} => by
    simp only [spotsOf, List.mem_map, List.mem_range, hs]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨rfl, rfl, hj⟩
    · rintro ⟨h₁, h₂, h₃⟩; exact ⟨p.ix, h₃, by cases p; simp_all⟩
  have hmem : ∀ f, f ∈ frameFacts Γ K pr nm ↔ f = .caller ∨ (∃ n ∈ nm, f = .bound n.1 ∨ f = .right n.1 0 ⟨0, n.2.1, false⟩ ∨ f = .place n.1 0 ⟨0, n.2.2, false⟩) ∨
      (∃ p ∈ spotsOf Γ K 0, f = .live p ∨ (Γ.kids K p).isEmpty = true ∧ f = .ini p (if p.ix = pr then .init else .uninit)) ∨
      ∃ r ∈ (Decls.rootsOf s).zipIdx, f = .act ⟨0, r.2, false⟩ ∨ f = .excl ⟨0, r.2, false⟩ ∨ f = .framed ⟨0, r.2, false⟩ ∨
        ∃ l ∈ Γ.leaves K ⟨0, r.1, false⟩, f = .foot ⟨0, r.2, false⟩ l := fun f => by
    simp only [frameFacts, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false, List.mem_map, hs, or_assoc]
    refine or_congr_right (or_congr_right (or_congr ⟨?_, ?_⟩ ⟨?_, ?_⟩))
    · rintro ⟨p, hp, h | h⟩
      · exact ⟨p, hp, .inl h⟩
      · split at h
        · rename_i hk; exact ⟨p, hp, .inr ⟨hk, List.mem_singleton.1 h⟩⟩
        · cases h
    · rintro ⟨p, hp, h | ⟨hk, h⟩⟩
      · exact ⟨p, hp, .inl h⟩
      · exact ⟨p, hp, .inr (by rw [ite_eq_left hk]; exact List.mem_singleton.2 h)⟩
    · rintro ⟨r, hr, h | h | h | ⟨l, hl, rfl⟩⟩
      · exact ⟨r, hr, .inl h⟩
      · exact ⟨r, hr, .inr (.inl h)⟩
      · exact ⟨r, hr, .inr (.inr (.inl h))⟩
      · exact ⟨r, hr, .inr (.inr (.inr ⟨l, hl, rfl⟩))⟩
    · rintro ⟨r, hr, h | h | h | ⟨l, hl, rfl⟩⟩
      · exact ⟨r, hr, .inl h⟩
      · exact ⟨r, hr, .inr (.inl h)⟩
      · exact ⟨r, hr, .inr (.inr (.inl h))⟩
      · exact ⟨r, hr, .inr (.inr (.inr ⟨l, hl, rfl⟩))⟩
  intro f hf
  rw [ht, hmem]
  cases f with
  | act a =>
    simp only [reduceCtorEq, false_or, and_false, or_false, exists_false, Atom.act.injEq, hz, Means, haut]
    constructor
    · intro ha; obtain ⟨r, -, hr⟩ := hget ha; exact ⟨_, ⟨ha, rfl⟩, _, hr, rfl⟩
    · rintro ⟨_, ⟨ha, -⟩, -⟩; exact ha
  | excl a =>
    simp only [reduceCtorEq, false_or, and_false, or_false, exists_false, Atom.excl.injEq, hz, Means, haut]
    constructor
    · intro ha; obtain ⟨r, -, hr⟩ := hget ha; exact ⟨_, _, ⟨ha, rfl⟩, hr, rfl, rfl⟩
    · rintro ⟨_, _, ⟨ha, -⟩, -⟩; exact ha
  | framed a =>
    simp only [reduceCtorEq, false_or, and_false, or_false, exists_false, Atom.framed.injEq, hz, Means, haut]
    constructor
    · intro ha; obtain ⟨r, -, hr⟩ := hget ha; exact ⟨_, _, ⟨ha, rfl⟩, hr, rfl, by rw [h.top]⟩
    · rintro ⟨_, _, ⟨ha, -⟩, -⟩; exact ha
  | live p =>
    simp only [reduceCtorEq, false_or, and_false, or_false, exists_false, Atom.live.injEq, Means, hplc, exists_eq_right', hsp]
    exact ⟨fun hp => ⟨_, ⟨hp.1, hp.2.1, hp.2.2, rfl⟩, h.usable.2 hp.2.2⟩, fun ⟨_, ⟨h₁, h₂, h₃, _⟩, _⟩ => ⟨h₁, h₂, h₃⟩⟩
  | ini p x =>
    simp only [reduceCtorEq, false_or, or_false, and_false, exists_false, Atom.ini.injEq, Means, hplc]
    constructor
    · rintro ⟨q, hq, hk, rfl, rfl⟩
      obtain ⟨h₁, h₂, h₃⟩ := hsp.1 hq
      refine ⟨p.ix, ⟨h₁, h₂, h₃, rfl⟩, ?_, h.usable.2 h₃, hI _ h₃⟩
      have := ((h.laid hs hok).leaf_iff h₁ (by rw [hs]; exact h₃)).2 hk
      rwa [Nat.zero_add] at this
    · rintro ⟨_, ⟨h₁, h₂, h₃, rfl⟩, hl, -, rfl⟩
      refine ⟨p, hsp.2 ⟨h₁, h₂, h₃⟩, ((h.laid hs hok).leaf_iff h₁ (by rw [hs]; exact h₃)).1 (by rw [Nat.zero_add]; exact hl), rfl, hI _ h₃⟩
  | foot a l =>
    simp only [reduceCtorEq, false_or, and_false, exists_false, Atom.foot.injEq, Means, hplc, haut]
    have hft : ∀ {r : Nat}, r < s.length → (l ∈ Γ.leaves K ⟨0, r, false⟩ ↔ (l.site = 0 ∧ l.old = false ∧ l.ix < s.length) ∧ l.ix ∈ footprint S.P r) := by
      intro r hr
      have := (h.laid hs hok).footprint_iff (p := ⟨0, r, false⟩) rfl (by rw [hs]; exact hr) (l := l.ix)
      simp only [Nat.zero_add] at this
      constructor
      · intro hl
        obtain ⟨h₁, h₂, -⟩ := Decls.leaves_mem.1 hl
        obtain ⟨-, e⟩ := Decls.above_eq h₂
        have e₁ : l.site = 0 := by have := congrArg Ref.site e; exact this.symm
        have e₂ : l.old = false := by have := congrArg Ref.old e; exact this.symm
        exact ⟨⟨e₁, e₂, hs ▸ h₁⟩, this.2 ⟨l, hl, rfl⟩⟩
      · rintro ⟨⟨h₁, h₂, -⟩, hl⟩
        obtain ⟨q, hq, e⟩ := this.1 hl
        obtain ⟨-, h₄, -⟩ := Decls.leaves_mem.1 hq
        obtain ⟨-, e'⟩ := Decls.above_eq h₄
        have : l = q := by
          have e₁ := congrArg Ref.site e'; have e₂ := congrArg Ref.old e'
          cases l; cases q; simp_all
        exact this ▸ hq
    constructor
    · rintro ⟨⟨r, k⟩, hr, l', hl, rfl, rfl⟩
      have hr' := List.mk_mem_zipIdx_iff_getElem?.1 hr
      obtain ⟨h₁, h₂⟩ := (hft (hroot hr')).1 hl
      exact ⟨k, _, l.ix, ⟨⟨rfl, rfl, lt_of_getElem? hr'⟩, rfl⟩, h.auth.2 ⟨r, hr', rfl⟩, rfl, ⟨h₁.1, h₁.2.1, h₁.2.2, rfl⟩, h₂⟩
    · rintro ⟨_, y, _, ⟨⟨h₁, h₂, h₃⟩, rfl⟩, hy, -, ⟨h₄, h₅, h₆, rfl⟩, hl⟩
      obtain ⟨r, hr, rfl⟩ := hA hy
      exact ⟨(r, a.ix), List.mk_mem_zipIdx_iff_getElem?.2 hr, l, (hft (hroot hr)).2 ⟨⟨h₄, h₅, h₆⟩, hl⟩, by cases a; simp_all, rfl⟩
  | held a p =>
    simp only [reduceCtorEq, and_false, or_false, exists_false, Means, haut, false_iff]
    rintro ⟨i, y, p, -, hy, -, -, e⟩; obtain ⟨r, -, rfl⟩ := hA hy; cases e
  | org a o =>
    simp only [reduceCtorEq, and_false, or_false, exists_false, Means, haut, false_iff]
    rintro ⟨i, y, p, -, hy, -, -, e⟩; obtain ⟨r, -, rfl⟩ := hA hy; cases e
  | own i p =>
    simp only [reduceCtorEq, and_false, or_false, exists_false, Means, false_iff]
    rintro ⟨_, _, _, e, -⟩; cases e
  | dep q a =>
    simp only [reduceCtorEq, and_false, or_false, exists_false, Means, false_iff]
    rintro ⟨i, j, -, -, -, e⟩; rw [show S.flat.D i = [] from h.D i] at e; cases e
  | pinned i p =>
    simp only [reduceCtorEq, and_false, or_false, exists_false, Means, false_iff]
    rintro ⟨_, _, _, e, -⟩; cases e
  | _ => exact hf.elim

theorem noOrigin (a : Nat) : S.flat.org a = none := by
  unfold S3.org
  cases hy : S.flat.A[a]? with
  | none => rfl
  | some y => obtain ⟨_, -, rfl⟩ := h.auth.1 hy; rfl

/-- The root authority of a leaf of the entry frame writes it (S1 §67). -/
theorem writable {a pr : Nat} (ha : (Decls.rootsOf s)[a]? = some pr) (hi : I1 S.flat) :
    Write3Pre (S.view 0) a (footprint S.P pr) := by
  have hlt : pr < s.length := List.mem_range.1 (List.mem_filter.1 (List.mem_of_getElem? ha)).1
  have hA := h.auth.2 ⟨pr, ha, rfl⟩
  have he : ∀ l ∈ footprint S.P pr, effective S.flat a l = some .modify := fun l hl => by
    have hd : descModes S.flat a l = [] := by
      unfold descModes
      refine List.filterMap_eq_nil_iff.2 fun j _ => ?_
      have : S.flat.ancs j = [] := chain_none (h.noOrigin j)
      split
      · rw [this]; simp
      · rfl
    rw [effective_eq hA rfl hl, hd]; rfl
  rw [h.solo.view]
  exact ⟨fun l hl => ⟨pr, List.mem_range.2 (h.length ▸ hlt), h.usable.2 hlt, hl⟩, (.base hA rfl (Mode.le_refl _) (by rw [h.top])), he,
    fun l hl b _ hb => effective_exclusive hi (Ne.symm hb) (he l hl), fun l _ q _ _ x hx => by rw [show S.flat.D q = [] from h.D q] at hx; cases hx⟩

end Opened

/-- What the entry of a plan `D` declares (B1.6, B2.1.4, B3.6.5): the shape `s` of its frame and the class of its places, its root rights,
its bindings and names, which designate places outside of `R`, and the scalar `v` of the provider, a valid content without duty. The
places of `R` are leaves without parent. -/
structure Declared (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (R : Reserve) (s : LocalShape) (env : Env) (a v : Nat)
    (nm : List (NKey × Nat × Nat)) : Prop where
  shape : Γ.shape D.skel 0 = s
  wf : ShapeOK 0 s.toShape
  rights : G.rights = (Decls.rootsOf s).length
  own : ∀ j < s.length, G.outer ⟨0, j, false⟩ = false
  kinds : ∀ j < s.length, Kinded Θ G (kindOf Γ D.skel ⟨0, j, false⟩) j
  facts : ∀ f, f ∈ G.entry ↔ f ∈ frameFacts Γ D.skel R.prov nm
  names : ∀ n ∈ nm, n.2.1 < (Decls.rootsOf s).length ∧ n.2.2 < s.length ∧ frameVals env n.1 = some (.desig n.2.1 n.2.2)
  scalars : ∀ x vs, env x ≠ some (.data vs)
  env : TidyEnv R env
  reserved : ∀ x, R.Has x → x ∈ Decls.rootsOf s ∧ (Γ.kids D.skel ⟨0, x, false⟩).isEmpty = true
  provider : (Decls.rootsOf s)[a]? = some R.prov
  valid : Θ.Valid R.prov v
  settled : G.owes (Θ.ty R.prov) v = false

section
variable {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {R : Reserve} {s : LocalShape} {env : Env} {a v : Nat} {nm : List (NKey × Nat × Nat)}

/-- The state after the O6 of the program, and after its prefix. -/
def framed₁ (Θ : Contracts) (s : LocalShape) : Shared :=
  effect 0 (.bootEnter [] s : Demand Θ) .none ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩
def framed₂ (Θ : Contracts) (s : LocalShape) (a pr v : Nat) : Shared := effect 0 (.write a pr [v] : Demand Θ) .none (framed₁ Θ s)

/-- The configuration whose only control is `q`, in the context 0. -/
def lone (q : Ctl Θ Empty) (st : Shared) : Config (Ctl Θ Empty) := ⟨fun c => if c = 0 then some q else none, st⟩

theorem lone_next {q q' : Ctl Θ Empty} {st st' : Shared} : (lone q st).next 0 ⟨some q', none⟩ st' = lone q' st' := by
  simp only [Config.next, CtlChange.apply, lone, Config.mk.injEq, and_true]
  funext c; by_cases hc : c = 0
  · subst hc; simp
  · simp [setAt, hc]

/-- The configuration at the start of the plan. -/
def framedStart (s : LocalShape) (env : Env) (a pr v : Nat) (D : Plan Θ Empty) : Config (Ctl Θ Empty) :=
  lone ⟨.entry, env, none, .run D, [], 0⟩ (framed₂ Θ s a pr v)

variable (hP : InitContract (framed s env a R.prov v D)) (hD : Declared Γ G D R s env a v nm)
include hD

theorem Declared.enter_legal : Legal 0 (.bootEnter [] s : Demand Θ) (framed s env a R.prov v D).initShared := by
  have hk : KPre 0 (.bootEnter [] s : Demand Θ) (framed s env a R.prov v D).initShared := by
    refine ⟨by show SC.stk (SC.ofS3 (S3.init [])) 0 ≠ []; decide, fun _ h => (by cases h), hD.wf, fun _ h => (by cases h), fun q _ x y hy _ hh => ?_⟩
    obtain ⟨_, -, rfl⟩ := (opened_enter (s := s)).auth.1 hy; cases hh
  exact ⟨hk, encap_of_no_entry rfl hk, trivial⟩

theorem Declared.prov_leaf {S : SC} (h : Opened s S) : isLeaf S.P R.prov ∧ R.prov < s.length := by
  have hr := List.mem_filter.1 (hD.reserved _ (.inl rfl)).1
  have hlt : R.prov < s.length := List.mem_range.1 hr.1
  have := ((h.laid hD.shape hD.wf).leaf_iff (p := ⟨0, R.prov, false⟩) rfl (by rw [hD.shape]; exact hlt)).2 (hD.reserved _ (.inl rfl)).2
  exact ⟨by rwa [Nat.zero_add] at this, hlt⟩

theorem Declared.step₁ : Step (framed s env a R.prov v D) (.empty Θ) .typed (framed s env a R.prov v D).init
    (.op 0 (.core (.bootEnter [] s)) .none (labels (framed s env a R.prov v D).initShared 0 (.bootEnter [] s : Demand Θ) .none) none)
    (.running (lone ⟨.entry, env, none, .run (framed s env a R.prov v D).entry, [], 0⟩ (framed₁ Θ s))) := by
  have := step_core (P := framed s env a R.prov v D) (E := .empty Θ) (m := .typed) (σ := (framed s env a R.prov v D).init) (c := 0) (q := bootCtl)
    (d := .bootEnter [] s) (o := .none) trivial rfl rfl hD.enter_legal trivial id ⟨rfl, trivial⟩
  rw [show (framed s env a R.prov v D).init = lone bootCtl (framed s env a R.prov v D).initShared from rfl, lone_next] at this
  exact this

include hP in
theorem Declared.inv₁ : ContentInv Θ (framed₁ Θ s) :=
  contentInv_step hP.disjoint Ext.empty_keepsContent hD.step₁ (init_contentInv hP).1 _ (.inl rfl)

theorem Declared.write_legal (hi : ContentInv Θ (framed₁ Θ s)) : Legal 0 (.write a R.prov [v] : Demand Θ) (framed₁ Θ s) := by
  have ho : Opened s (framed₁ Θ s).S := opened_enter
  obtain ⟨hl, hlt⟩ := hD.prov_leaf ho
  have hr : region (framed₁ Θ s).S R.prov = [R.prov] := footprint_leaf hl (by rw [ho.length]; exact hlt)
  have hk : KPre 0 (.write a R.prov [v] : Demand Θ) (framed₁ Θ s) := ho.writable hD.provider hi.kernel.1.2.1.1.1
  refine ⟨hk, encap_of_no_entry rfl hk, ho.usable.2 hlt, fun l hl' hs => ?_, ?_⟩
  · rw [hr] at hl'; cases List.mem_singleton.1 hl'
    exact absurd hs (hD.kinds _ hlt).plain
  · refine ⟨by rw [hr]; rfl, fun l hl' w hw => ?_, fun l _ _ b _ hb => ?_⟩
    · rw [hr] at hl' hw; cases List.mem_singleton.1 hl'
      simp [assoc] at hw; exact hw ▸ hD.valid
    · obtain ⟨y, hy, -, -, hh⟩ := hb
      obtain ⟨_, -, rfl⟩ := ho.auth.1 hy; cases hh

/-- The program reaches the start of its plan (B1.6). -/
theorem Declared.run (hi : ContentInv Θ (framed₁ Θ s)) : ∃ h, Run (Step (framed s env a R.prov v D) (.empty Θ) .typed)
    (.running (framed s env a R.prov v D).init) h (.running (framedStart s env a R.prov v D)) := by
  have tau : ∀ {q q' : Ctl Θ Empty} {st}, tauStep q = some q' →
      Step (framed s env a R.prov v D) (.empty Θ) .typed (lone q st) (.tau 0) (.running (lone q' st)) := fun {q q' st} ht => by
    have := Step.tau (P := framed s env a R.prov v D) (E := .empty Θ) (m := .typed) (σ := lone q st) (c := 0) rfl ht
    rwa [lone_next] at this
  have hw := step_core (P := framed s env a R.prov v D) (E := .empty Θ) (m := .typed) (c := 0)
    (σ := lone ⟨.entry, env, none, .run (.op (.write (.lit (.desig a R.prov)) (.lit (.data [v]))) none .skip .skip), [.seq D], 0⟩ (framed₁ Θ s))
    (d := .write a R.prov [v]) (o := .none) trivial rfl rfl (hD.write_legal hi) trivial id ⟨rfl, trivial⟩
  rw [lone_next] at hw
  exact ⟨_, .cons hD.step₁ (.cons (tau rfl) (.cons hw (.cons (tau rfl) (.nil _))))⟩

omit hD in
theorem opened_framed₂ : Opened s (framed₂ Θ s a R.prov v).S := opened_enter.write rfl

theorem Declared.init₂ : ∀ j, (framed₂ Θ s a R.prov v).S.I j = if j = R.prov then .init else .uninit := fun j => by
  have ho : Opened s (framed₁ Θ s).S := opened_enter
  obtain ⟨hl, hlt⟩ := hD.prov_leaf ho
  have hr : region (framed₁ Θ s).S R.prov = [R.prov] := footprint_leaf hl (by rw [ho.length]; exact hlt)
  have h₁ : (framed₁ Θ s).S.I j = .uninit := by
    simp only [framed₁, effect, effS, enterEffC, enterEff, SC.set]; exact ite_eq_left (Nat.zero_le _)
  show (if j ∈ region (framed₁ Θ s).S R.prov then _ else (framed₁ Θ s).S.I j) = _
  rw [hr, h₁]; simp

/-- **The entry of the plan is represented by the declared facts** (B3.6.1, B3.6.5), established from the initial configuration of the
program: the O6 of the frame, then the prefix that initializes the provider. -/
theorem Declared.track (hi : ContentInv Θ (framed₂ Θ s a R.prov v)) :
    Track Γ G D (frameNames s) (frameVals env) D.skel.first ⟨.entry, env, none, .run D, [], 0⟩ (framed₂ Θ s a R.prov v) fun f => decide (f ∈ G.entry) := by
  have ho : Opened s (framed₂ Θ s a R.prov v).S := opened_framed₂
  have hV : ∀ l w, (framed₂ Θ s a R.prov v).V l = some w → l = R.prov ∧ w = v := fun l w hw => by
    have ho₁ : Opened s (framed₁ Θ s).S := opened_enter
    obtain ⟨hl, hlt⟩ := hD.prov_leaf ho₁
    have hr : region (framed₁ Θ s).S R.prov = [R.prov] := footprint_leaf hl (by rw [ho₁.length]; exact hlt)
    change setContents Θ (fun _ => none) (region (framed₁ Θ s).S R.prov) [v] l = some w at hw
    rw [hr] at hw
    simp only [setContents, assoc] at hw
    split at hw
    · split at hw
      · rename_i e; exact ⟨e, by simpa using hw.symm⟩
      · cases hw
    · cases hw
  have ht : ∀ f, (decide (f ∈ G.entry)) = true ↔ f ∈ frameFacts Γ D.skel R.prov nm := fun f => by rw [decide_eq_true_eq, hD.facts]
  refine ⟨⟨ho.names hD.shape hD.wf hD.rights hD.own hD.kinds, ho.roles hD.shape hD.wf (fun j _ => hD.init₂ j) ht, ⟨fun f hf => ?_, fun k τ w _ _ hk _ => ?_⟩,
    ho.solo, hi, rfl, fun l w hw => ?_, fun l i w hp hw ho' => ?_⟩, ⟨fun _ => rfl, fun _ _ => rfl⟩, rfl, first_at, ?_, fun _ _ _ h => (nomatch h), fun _ => ?_⟩
  · have hf := (ht f).1 hf
    simp only [frameFacts, List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hf
    rcases hf with ((rfl | ⟨n, hn, hf⟩) | ⟨p, hp, hf⟩) | ⟨r, hr, hf⟩
    · trivial
    · obtain ⟨h₁, h₂, h₃⟩ := hD.names n hn
      rcases hf with rfl | rfl | rfl
      · exact ⟨_, h₃⟩
      · exact ⟨_, _, h₃, rfl, by simp [frameNames, h₁]⟩
      · exact ⟨_, _, h₃, rfl, Naming.plc_some.2 ⟨rfl, by rw [hD.shape]; exact h₂, 0, rfl, (Nat.zero_add _).symm⟩⟩
    · rcases hf with rfl | hf
      · trivial
      · split at hf
        · cases List.mem_singleton.1 hf; trivial
        · cases hf
    · rcases hf with rfl | rfl | rfl | hf
      · trivial
      · trivial
      · trivial
      · obtain ⟨_, _, rfl⟩ := List.mem_map.1 hf; trivial
  · unfold frameVals at hk
    split at hk
    · exact absurd hk (hD.scalars _ _)
    · cases hk
    · cases hk
  · obtain ⟨rfl, rfl⟩ := hV l w hw; exact hD.valid
  · obtain ⟨rfl, rfl⟩ := hV i w hw
    rw [hD.settled] at ho'; cases ho'
  · intro m hm
    simp only [paired, pairC_run, List.nil_append] at hm
    have : pairK (Θ := Θ) (X := Empty) D.skel.first.kont [] = [] := by unfold pairK; split <;> simp_all
    rw [this] at hm; cases hm
  · rw [ho.stk]; exact Nat.le_refl _

include hP in
theorem Declared.inv₂ : ContentInv Θ (framed₂ Θ s a R.prov v) := by
  obtain ⟨h, hr⟩ := hD.run (hD.inv₁ hP)
  exact (contentInv_run hP.disjoint Ext.empty_keepsContent hr (init_contentInv hP).1).2 _ (.inl rfl)

include hP in
/-- **The entry of the fragment** (B1.6, B2.1.4, B3.6.5): the start of the plan satisfies the premises of the capacity, and its state is
represented by the declared facts. Nothing is assumed of the execution. -/
theorem Declared.entered (hf : D.Formed [] false) (ht : D.Tidy R) :
    Entered Γ G D R 1 (framedStart (Θ := Θ) s env a R.prov v D) ⟨.entry, env, none, .run D, [], 0⟩ := by
  have ho : Opened s (framed₂ Θ s a R.prov v).S := opened_framed₂
  have hi := hD.inv₂ hP
  obtain ⟨h, hr⟩ := hD.run (hD.inv₁ hP)
  refine ⟨⟨controlLive_run (Ext.empty_lawful _) (init_contentInv hP).2 hr, hi.kernel, fun d hd => ite_eq_right hd, rfl, trivial, rfl, rfl, ht, hD.env,
    fun _ h => (nomatch h), ⟨[0], ho.stk 0⟩, fun x hx => ?_, (hD.init₂ _).trans (ite_eq_left rfl), fun x hx => ?_⟩, rfl, hf, _, _, hD.track hi⟩
  · obtain ⟨h₁, h₂⟩ := hD.reserved x hx
    obtain ⟨h₃, h₄⟩ := List.mem_filter.1 h₁
    have hlt := List.mem_range.1 h₃
    have hl := ((ho.laid hD.shape hD.wf).leaf_iff (p := ⟨0, x, false⟩) rfl (by rw [hD.shape]; exact hlt)).2 h₂
    exact ⟨⟨_, ho.get hlt, Option.isNone_iff_eq_none.1 h₄, rfl⟩, by rwa [Nat.zero_add] at hl, ho.dead x, fun j y hy _ _ => by
      obtain ⟨_, -, rfl⟩ := ho.auth.1 hy; rfl⟩
  · obtain ⟨-, pl, o, h₁, -, h₂⟩ := supplied_iff.1 hx
    cases (show some _ = some pl from (ho.get (ho.usable.1 hx.1)).symm.trans h₁); cases h₂

include hP in
/-- The contracts of identity of the program, from guarantees that mention no execution (`Grants.of`): the class of the places whose
identity is not one of the frame. -/
theorem Declared.grants (h₁ : ∀ i j p, j < (Γ.shape D.skel (i + 1)).length → s.length ≤ p → Kinded Θ G (kindOf Γ D.skel ⟨i + 1, j, false⟩) p)
    (h₂ : ∀ i st q x, G.real i = true → Θ.Depends 0 st q x) (h₃ : ∀ i o, G.ended i = true → Θ.ks.toK.ExternalDone o) :
    Grants Γ G D (framed s env a R.prov v D) (framedStart s env a R.prov v D) :=
  .of hP.disjoint (hD.inv₂ hP).kernel (fun i j p hj hp => h₁ i j p hj (by rw [← (opened_framed₂ (Θ := Θ) (R := R) (a := a) (v := v)).length]; exact hp)) h₂ h₃

end

end

end Ern.ControlFlow
