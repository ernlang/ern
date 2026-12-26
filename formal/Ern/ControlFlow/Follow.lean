import Ern.ControlFlow.Ready

/-!
# The names and the facts on the roles after an operation (B3.2.1, B3.6.3, B3.6.4)

`Tracks`: after an operation, the names cover the live identities and the facts on the roles are those of the state. One theorem
for each effect of the kernel: `follows_write`, `follows_ending` (O12, O13), `follows_release`, `follows_derive`, `follows_split`,
`follows_transfer`, `follows_depend`, `follows_install`, `follows_pin`, `follows_unpin`, `follows_alloc`; and `follows_merging`
for the arrival at a join with common positions.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {ρ ρ' : Naming} {s s' : S3} {t : Atom → Bool}

/-- The names `ρ` and the truths `t` are those of the state `s`. -/
structure Tracks (Γ : Decls) (K : Skel) (Θ : Contracts) (G : Rules) (ρ : Naming) (s : S3) (t : Atom → Bool) : Prop where
  names : Names Γ K Θ G ρ s
  roles : Roles Γ K G ρ s t

/-- The fact `f` is on an authority, with what it says of it. -/
def Atom.auth (Γ : Decls) (K : Skel) (ρ : Naming) (top : Nat) : Atom → Option (Ref × (Authority → Prop))
  | .act a => some (a, fun _ => True)
  | .excl a => some (a, fun y => y.mode = .modify)
  | .framed a => some (a, fun y => y.holder = .frame top)
  | .held a h => some (a, fun y => ∃ p, ρ.plc Γ K h = some p ∧ y.holder = .place p)
  | .org a o => some (a, fun y => ∃ j, ρ.aut o = some j ∧ y.origin = some j)
  | .foot a l => some (a, fun y => ∃ p, ρ.plc Γ K l = some p ∧ p ∈ y.footprint)
  | _ => none

theorem means_auth {f : Atom} {a : Ref} {Q : Authority → Prop} (h : f.auth Γ K ρ s.top = some (a, Q)) :
    Means Γ K ρ s f ↔ ∃ i y, ρ.aut a = some i ∧ s.A[i]? = some y ∧ y.active = true ∧ Q y := by
  cases f <;> cases h <;> simp only [Means, S3.Active, and_true]
  · exact ⟨fun ⟨i, h, y, h', h''⟩ => ⟨i, y, h, h', h''⟩, fun ⟨i, y, h, h', h''⟩ => ⟨i, h, y, h', h''⟩⟩
  · exact ⟨fun ⟨i, y, p, h₁, h₂, h₃, h₄, h₅⟩ => ⟨i, y, h₁, h₂, h₃, p, h₄, h₅⟩, fun ⟨i, y, h₁, h₂, h₃, p, h₄, h₅⟩ => ⟨i, y, p, h₁, h₂, h₃, h₄, h₅⟩⟩
  · exact ⟨fun ⟨i, y, p, h₁, h₂, h₃, h₄, h₅⟩ => ⟨i, y, h₁, h₂, h₃, p, h₄, h₅⟩, fun ⟨i, y, h₁, h₂, h₃, p, h₄, h₅⟩ => ⟨i, y, p, h₁, h₂, h₃, h₄, h₅⟩⟩
  · exact ⟨fun ⟨i, y, p, h₁, h₂, h₃, h₄, h₅⟩ => ⟨i, y, h₁, h₂, h₃, p, h₄, h₅⟩, fun ⟨i, y, h₁, h₂, h₃, p, h₄, h₅⟩ => ⟨i, y, p, h₁, h₂, h₃, h₄, h₅⟩⟩

/-- The truths after an effect are those of the state after it, if it keeps and establishes what the operation does. -/
theorem Roles.tick (hr : Roles Γ K G ρ s t) {E : Eff}
    (h : ∀ f, f.Role Γ K G → (Means Γ K ρ' s' f ↔ (Means Γ K ρ s f ∧ (E.keep f).True t) ∨ Gains E.gain t f)) :
    Roles Γ K G ρ' s' (E.tick t) := fun f hf => by rw [Eff.tick_gains, h f hf, hr f hf]

/-- The same names stay good when no place nor authority appears, and nothing becomes live. -/
theorem Names.keep (hn : Names Γ K Θ G ρ s) (hP : s'.P = s.P) (hA : s'.A.length = s.A.length) (ht : s'.top = s.top)
    (ha : ∀ i, s'.Active i → s.Active i) (hu : ∀ i, s'.Usable i → s.Usable i) (hp : s.pins.length = s'.pins.length)
    (hpins : ∀ (o : Nat) (z : PinOb), s'.pins[o]? = some z → z.active = true → s.pins[o]? = some z ∧ (s.Usable z.place → s'.Usable z.place)) :
    Names Γ K Θ G ρ s' where
  laid i b h := by rw [hP]; exact hn.laid i b h
  apart := hn.apart
  autIn a i h := by rw [hA]; exact hn.autIn a i h
  autInj := hn.autInj
  auts i h := hn.auts i (ha i h)
  plcs i h := hn.plcs i (hu i h)
  pinIn i o h := by rw [← hp]; exact hn.pinIn i o h
  pinInj := hn.pinInj
  pins o z h h' := by
    obtain ⟨h₁, h₂⟩ := hpins o z h h'
    obtain ⟨h₃, h₄, h₅⟩ := hn.pins o z h₁ h'
    rw [hP]; exact ⟨h₃, h₄, h₂ h₅⟩
  unit i b h := by rw [hP]; exact hn.unit i b h
  entry b hb j hj h := by rw [hP, ht]; exact hn.entry b hb j hj (hu _ h)
  kinds := hn.kinds

end

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {N : NKey → Prop} {ρ : Naming} {val : NKey → Option LVal}
  {st : Shared} {t : Atom → Bool}

theorem mem_leaves {l : Ref} : l ∈ (store Γ K).filter (fun l => (Γ.kids K l).isEmpty) ↔ l ∈ store Γ K ∧ (Γ.kids K l).isEmpty = true := by
  simp [List.mem_filter]

variable (hp : Rep Γ K Θ G N ρ val st t) {env : Env} {o : Opd} {a p : Ref} {i j : Nat}
include hp

theorem Rep.names_order : ∀ q o, parentOf st.S.P q = some o → o < q := fun q o h => by
  unfold parentOf at h
  obtain ⟨pl, h₁, h₂⟩ := Option.bind_eq_some_iff.1 h
  exact (hp.wf.places q pl o h₁ h₂).choose_spec.2.1

omit hp in
/-- A fact that an effect neither ends nor establishes. -/
theorem tick_same {E : Eff} {f : Atom} {A B : Prop} (h : A ↔ B) (hk : (E.keep f).True t) (hg : ¬ Gains E.gain t f) :
    A ↔ (B ∧ (E.keep f).True t) ∨ Gains E.gain t f := by
  rw [h, and_iff_left hk, or_iff_left hg]

/-- **O10 and O11** (S1 §67, §68). -/
theorem follows_write (hr : Resolves Γ K ρ env t o a p i j) (e : Option Opd) (m : Option Bool) :
    Tracks Γ K Θ G ρ (write3Eff st.S.flat (region st.S j)) ((written Γ K G o e m).tick t) := by
  have hu : ∀ {q}, (write3Eff st.S.flat (region st.S j)).Usable q ↔ st.S.flat.Usable q :=
    fun {q} => S3.Usable.congr (s := st.S.flat) (s' := write3Eff st.S.flat (region st.S j)) rfl rfl rfl
  refine ⟨hp.names.keep rfl rfl rfl (fun _ h => h) (fun i h => hu.1 h) rfl (fun _ _ h _ => ⟨h, hu.2⟩), hp.roles.tick fun f hf => ?_⟩
  have none : ∀ {f}, (∀ l x, f ≠ .ini l x) → (∀ l, f ≠ .due l) → ¬ Gains (written Γ K G o e m).gain t f := by
    intro f h₁ h₂
    simp only [written, gains_flatMap, gains_cons, gains_nil, or_false]
    rintro ⟨l, -, ⟨h, -⟩ | ⟨h, -⟩⟩
    · exact h₁ _ _ h.symm
    · exact h₂ _ h.symm
  cases f with
  | ini l x =>
    simp only [written, gains_flatMap, gains_cons, gains_nil, or_false, Query.true_and, Query.true_fact, hr.covers, mem_leaves,
      reduceCtorEq, false_and]
    simp only [Means]
    have hin : ∀ {i'}, ρ.plc Γ K l = some i' → isLeaf st.S.P i' → (i' ∈ region st.S j ↔ Γ.Part K l p) := fun h₁ h₂ => by
      rw [← hp.names.part' h₁ hr.plc]
      exact ⟨fun h => (mem_footprint.1 h).2.2, fun h => mem_footprint.2 ⟨h.1, h₂, h⟩⟩
    constructor
    · rintro ⟨i', h₁, h₂, h₃, h₄⟩
      have h₂ : isLeaf st.S.P i' := h₂
      have h₃ := hu.1 h₃
      by_cases hc : i' ∈ region st.S j
      · have hx : x = .init := by rw [← h₄]; exact ite_eq_left hc
        subst hx
        exact .inr ⟨l, ⟨hf, (hp.names.leaf h₁).1 h₂⟩, rfl, (hp.roles.live hf).2 ⟨i', h₁, h₃⟩, (hin h₁ h₂).1 hc⟩
      · refine .inl ⟨⟨i', h₁, h₂, h₃, by rw [← h₄]; exact (ite_eq_right hc).symm⟩, ?_⟩
        split
        · exact Query.true_tt
        · rw [Query.true_not, hr.covers, ← hin h₁ h₂]; exact hc
    · rintro (⟨⟨i', h₁, h₂, h₃, h₄⟩, h₅⟩ | ⟨l', ⟨hl, h₂⟩, h₃, h₄, h₅⟩)
      · refine ⟨i', h₁, h₂, hu.2 h₃, ?_⟩
        show (if i' ∈ region st.S j then InitSt.init else st.S.I i') = x
        split
        · rename_i hc
          split at h₅
          · rename_i e; exact e.symm
          · rw [Query.true_not, hr.covers, ← hin h₁ h₂] at h₅; exact absurd hc h₅
        · exact h₄
      · cases h₃
        obtain ⟨i', h₁, h₄⟩ := (hp.roles.live hl).1 h₄
        have h₂ := (hp.names.leaf h₁).2 h₂
        exact ⟨i', h₁, h₂, hu.2 h₄, ite_eq_left ((hin h₁ h₂).2 h₅)⟩
  | live q => exact tick_same (exists_congr fun _ => and_congr_right fun _ => hu) Query.true_tt (none nofun nofun)
  | own k h => exact tick_same (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hu) Query.true_tt (none nofun nofun)
  | dep q x => exact tick_same (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hu) Query.true_tt (none nofun nofun)
  | act | excl | framed | held | org | foot | pinned => exact tick_same Iff.rfl Query.true_tt (none nofun nofun)
  | _ => exact hf.elim
/-! ## The ends (S1 §69, §70) -/

omit hp in
/-- What an O12 (`cover = false`) or an O13 on the place `r` does to the state. -/
structure Fallen (cover : Bool) (r : Nat) (s s' : S3) : Prop where
  places : s'.P = s.P
  count : s'.A.length = s.A.length
  top : s'.top = s.top
  pins : s'.pins = s.pins
  usable : ∀ q, s'.Usable q ↔ s.Usable q ∧ ¬ (FreedPlace s.P r q ∧ (cover = true ∨ ¬ partOf s.P q r))
  init : ∀ l, isLeaf s.P l → l < s.P.length → s'.I l = if cover = false ∧ partOf s.P l r then .uninit else s.I l
  deps : ∀ q, s.Usable q → s'.D q = if cover = false ∧ partOf s.P q r then [] else s.D q
  auths : ∀ (i : Nat) (z : Authority), (s'.A[i]? = some z ∧ z.active = true) ↔ (s.A[i]? = some z ∧ z.active = true) ∧
    ¬ ((∃ h, z.holder = .place h ∧ FreedPlace s.P r h) ∨ (cover = true ∧ ∃ l ∈ z.footprint, FreedPlace s.P r l))

theorem fallen_endV (hd : st.S.flat.Usable j) : Fallen false j st.S.flat (endUseEff st.S.flat j) := by
  have hne : ∀ {q}, partOf st.S.P q j → ¬ OwnedIn st.S.P j q := fun {q} hq ho => by
    obtain ⟨p₁, p₂, e₁, e₂, e₃⟩ := hp.wf.ownerOf hq
    exact EndFree.not_ownedIn_chain hp.wf hd (.inl rfl) (EndFree.ownedIn_of_owner e₁ e₂ e₃.symm ho)
  have hu : ∀ q, (endUseEff st.S.flat j).Usable q ↔ st.S.flat.Usable q ∧ ¬ OwnedIn st.S.P j q := fun q => by
    refine (EndFree.cleanup_usable _ q).trans ⟨fun h => ⟨EndFree.endUseS_usable h, fun ho => ?_⟩, fun ⟨h, ho⟩ =>
      Classical.byContradiction fun hn => ho (EndFree.owned_of_endUseS h hn)⟩
    have := EndFree.dead_false h
    simp only [endUseS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact this.2 ho
  refine ⟨rfl, by simp [endUseEff, cleanup, endUseS], rfl, rfl, fun q => (hu q).trans (and_congr_right fun _ => not_congr ?_),
    fun l hl hlt => ?_, fun q _ => by simp only [true_and]; rfl, fun i z => ?_⟩
  · simp only [Bool.false_eq_true, false_or]
    exact ⟨fun h => ⟨.inr h, fun hq => hne hq h⟩, fun ⟨h, h'⟩ => h.resolve_left h'⟩
  · simp only [true_and]
    show (if l ∈ footprint st.S.P j then InitSt.uninit else st.S.I l) = _
    have : l ∈ footprint st.S.P j ↔ partOf st.S.P l j := ⟨fun h => (mem_footprint.1 h).2.2, fun h => mem_footprint.2 ⟨hlt, hl, h⟩⟩
    simp only [this]; rfl
  · simp only [Bool.false_eq_true, false_and, or_false]
    constructor
    · rintro ⟨h, hz⟩
      obtain ⟨h₁, h₂, h₃⟩ := EndFree.endUse_active h hz
      refine ⟨⟨h₁, hz⟩, ?_⟩
      rintro ⟨q, hq, hf⟩
      rw [hq] at h₂ h₃
      exact hf.elim h₂ ((hu q).1 ((EndFree.cleanup_usable _ q).2 h₃)).2
    · rintro ⟨⟨h, hz⟩, hn⟩
      have h₂ : ¬ heldIn st.S.P j z.holder := fun h' => by
        cases hh : z.holder with
        | frame f => rw [hh] at h'; exact h'
        | place q => rw [hh] at h'; exact hn ⟨q, hh, .inl h'⟩
      have h₃ : HolderLive (endUseS st.S.flat j) z.holder := by
        have hl := hp.wf.holders _ _ h hz
        cases hh : z.holder with
        | frame f => rw [hh] at hl; exact hl
        | place q => rw [hh] at hl; exact (EndFree.cleanup_usable _ q).1 ((hu q).2 ⟨hl, fun ho => hn ⟨q, hh, .inr ho⟩⟩)
      refine ⟨?_, hz⟩
      show (cleanup (endUseS st.S.flat j)).A[i]? = some z
      have h₂' : ¬ heldIn st.S.flat.P j z.holder := h₂
      rw [EndFree.cleanup_get, EndFree.endUseS_get, h]
      simp [h₂', h₃]

theorem fallen_free : Fallen true j st.S.flat (freeEff st.S.flat j) := by
  have hu : ∀ q, (freeEff st.S.flat j).Usable q ↔ st.S.flat.Usable q ∧ ¬ FreedPlace st.S.P j q := fun q => by
    refine (EndFree.cleanup_usable _ q).trans ⟨fun h => ⟨EndFree.freeS_usable h, fun ho => ?_⟩, fun ⟨h, ho⟩ =>
      Classical.byContradiction fun hn => ho (EndFree.freed_of_freeS h hn)⟩
    have := EndFree.dead_false h
    simp only [freeS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact this.2 ho
  refine ⟨rfl, by simp [freeEff, cleanup, freeS], rfl, rfl, fun q => by simp only [true_or, and_true]; exact hu q,
    fun l _ _ => by simp only [Bool.true_eq_false, false_and, ite_false]; rfl,
    fun q _ => by simp only [Bool.true_eq_false, false_and, ite_false]; rfl, fun i z => ?_⟩
  simp only [true_and]
  constructor
  · rintro ⟨h, hz⟩
    obtain ⟨h₁, h₂, h₃⟩ := EndFree.free_active h hz
    rw [not_or] at h₂
    refine ⟨⟨h₁, hz⟩, not_or.2 ⟨?_, h₂.1⟩⟩
    rintro ⟨q, hq, hf⟩
    rw [hq] at h₃
    exact ((hu q).1 ((EndFree.cleanup_usable _ q).2 h₃)).2 hf
  · rintro ⟨⟨h, hz⟩, hn⟩
    rw [not_or] at hn
    have h₂ : ¬ ((∃ l ∈ z.footprint, FreedPlace st.S.P j l) ∨ heldIn st.S.P j z.holder) := by
      refine not_or.2 ⟨hn.2, fun h' => ?_⟩
      cases hh : z.holder with
      | frame f => rw [hh] at h'; exact h'
      | place q => rw [hh] at h'; exact hn.1 ⟨q, hh, .inl h'⟩
    have h₃ : HolderLive (freeS st.S.flat j) z.holder := by
      have hl := hp.wf.holders _ _ h hz
      cases hh : z.holder with
      | frame f => rw [hh] at hl; exact hl
      | place q => rw [hh] at hl; exact (EndFree.cleanup_usable _ q).1 ((hu q).2 ⟨hl, fun ho => hn.1 ⟨q, hh, ho⟩⟩)
    refine ⟨?_, hz⟩
    show (cleanup (freeS st.S.flat j)).A[i]? = some z
    rw [EndFree.cleanup_get, EndFree.freeS_get, h]
    have h₂' : ¬ ((∃ l, l ∈ z.footprint ∧ FreedPlace st.S.flat.P j l) ∨ heldIn st.S.flat.P j z.holder) := h₂
    simp [h₂', h₃]

/-- **O12 and O13** (S1 §69, §70), for the only choice `x` of the announced effect. -/
theorem follows_ending {A : Type} {l : List A} {c : A → Query} {cover : Bool} {sel : A → Ref → Bool} {x : A} {r : Nat} {s' : S3}
    (hx : x ∈ l) (hc : ∀ y, (c y).True t ↔ y = x) (hs : Falls Γ K ρ st.S.flat t (sel x) r)
    (hsel : cover = false → ∀ q k, ρ.plc Γ K q = some k → (sel x q = true ↔ partOf st.S.P k r)) (h : Fallen cover r st.S.flat s')
    (hpin : ∀ l, st.S.flat.Usable l → isLeaf st.S.P l → FreedPlace st.S.P r l → st.S.flat.pin l = false) :
    Tracks Γ K Θ G ρ s' ((ending Γ K l c cover sel).tick t) := by
  have hkeep : ∀ f, ((ending Γ K l c cover sel).keep f).True t ↔ ¬ (hit Γ K cover (sel x) f).True t := fun f => by
    simp only [ending, Query.true_not, Query.true_ex, Query.true_and, hc]
    exact not_congr ⟨fun ⟨y, _, e, h⟩ => e ▸ h, fun h => ⟨x, hx, rfl, h⟩⟩
  have hgain : ∀ f, Gains (ending Γ K l c cover sel).gain t f ↔ cover = false ∧ ∃ q, f = .ini q .uninit ∧ q ∈ store Γ K ∧
      (Γ.kids K q).isEmpty = true ∧ t (.live q) = true ∧ sel x q = true := fun f => by
    cases cover with
    | true => simp [ending]
    | false =>
      simp only [ending, Bool.false_eq_true, ite_false, gains_map, mem_leaves, Query.true_and, Query.true_fact, Query.true_ex, hc,
        Query.true_when, true_and]
      constructor
      · rintro ⟨q, ⟨h₁, h₂⟩, rfl, h₃, y, -, rfl, h₄⟩; exact ⟨q, rfl, h₁, h₂, h₃, h₄⟩
      · rintro ⟨q, rfl, h₁, h₂, h₃, h₄⟩; exact ⟨q, ⟨h₁, h₂⟩, rfl, h₃, x, hx, rfl, h₄⟩
  have nogain : ∀ {f}, (∀ q, f ≠ .ini q .uninit) → ¬ Gains (ending Γ K l c cover sel).gain t f := fun h h' => by
    obtain ⟨-, q, e, -⟩ := (hgain _).1 h'; exact h q e
  have hdead : ∀ {q k}, ρ.plc Γ K q = some k → st.S.flat.Usable k → (¬ (dead Γ K cover (sel x) q).True t ↔ s'.Usable k) := by
    intro q k hq hk
    rw [h.usable, and_iff_right hk, ← hs q k hq hk]
    refine not_congr ?_
    unfold dead
    cases cover with
    | true => simp
    | false =>
      rw [show partOf st.S.flat.P k r ↔ sel x q = true from (hsel rfl q k hq).symm]
      cases hsq : sel x q <;> simp
  refine ⟨hp.names.keep h.places h.count h.top (fun i ⟨z, h₁, h₂⟩ => ⟨z, ((h.auths i z).1 ⟨h₁, h₂⟩).1⟩)
    (fun i hi => ((h.usable i).1 hi).1) (by rw [h.pins]) (fun o z ho hz => ?_), hp.roles.tick fun f hf => ?_⟩
  · rw [h.pins] at ho
    refine ⟨ho, fun hu => (h.usable _).2 ⟨hu, fun hf => ?_⟩⟩
    obtain ⟨-, hl, -⟩ := hp.names.pins o z ho hz
    obtain ⟨l, hl'⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_mem (footprint_ne (P := st.S.P) hp.names_order _ _ (Nat.le_refl _) hu.lt).choose_spec)
    obtain ⟨-, h₂, h₃⟩ := mem_footprint.1 hl'
    have hul : st.S.flat.Usable l := usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) h₃ hu
    have hfl : FreedPlace st.S.P r l := by
      rcases hf.1 with hq | hq
      · exact .inl (SyncInitAux.partOf_trans hp.wf h₃ hq)
      · obtain ⟨p₁, p₂, e₁, e₂, e₃⟩ := hp.wf.ownerOf h₃
        exact .inr (EndFree.ownedIn_of_owner e₂ e₁ e₃ hq)
    have := hpin l hul h₂ hfl
    exact Bool.noConfusion ((S3.pin_iff.2 ⟨o, z, ho, hz, by rw [hl]; exact hl'⟩).symm.trans this)
  have auth : ∀ {a : Ref} {Q : Authority → Prop}, f.auth Γ K ρ st.S.flat.top = some (a, Q) →
      (hit Γ K cover (sel x) f = lost Γ K cover (sel x) a) → (∀ q, f ≠ .ini q .uninit) →
      (Means Γ K ρ s' f ↔ (Means Γ K ρ st.S.flat f ∧ ((ending Γ K l c cover sel).keep f).True t) ∨ Gains (ending Γ K l c cover sel).gain t f) := by
    intro a Q ha hh hn
    rw [or_iff_left (nogain hn), hkeep, hh, means_auth ha, means_auth (s := s') (by rw [h.top]; exact ha)]
    constructor
    · rintro ⟨i, y, h₁, h₂, h₃, h₄⟩
      obtain ⟨⟨h₂, h₃⟩, h₅⟩ := (h.auths i y).1 ⟨h₂, h₃⟩
      exact ⟨⟨i, y, h₁, h₂, h₃, h₄⟩, fun hl => h₅ ((hp.lost_iff hs h₁ h₂ h₃).1 hl)⟩
    · rintro ⟨⟨i, y, h₁, h₂, h₃, h₄⟩, h₅⟩
      obtain ⟨h₂, h₃⟩ := (h.auths i y).2 ⟨⟨h₂, h₃⟩, fun hl => h₅ ((hp.lost_iff hs h₁ h₂ h₃).2 hl)⟩
      exact ⟨i, y, h₁, h₂, h₃, h₄⟩
  cases f with
  | act a => exact auth rfl rfl fun _ => nofun
  | excl a => exact auth rfl rfl fun _ => nofun
  | framed a => exact auth rfl rfl fun _ => nofun
  | held a q => exact auth rfl rfl fun _ => nofun
  | org a b => exact auth rfl rfl fun _ => nofun
  | foot a q => exact auth rfl rfl fun _ => nofun
  | pinned k q =>
    refine tick_same ?_ ((hkeep _).2 Query.true_ff) (nogain fun _ => nofun)
    simp only [Means, h.pins]
  | live q =>
    rw [or_iff_left (nogain (f := .live q) fun _ => nofun), hkeep]
    constructor
    · rintro ⟨k, h₁, h₂⟩
      have h₃ := ((h.usable k).1 h₂).1
      exact ⟨⟨k, h₁, h₃⟩, (hdead h₁ h₃).2 h₂⟩
    · rintro ⟨⟨k, h₁, h₂⟩, h₃⟩; exact ⟨k, h₁, (hdead h₁ h₂).1 h₃⟩
  | own k q =>
    rw [or_iff_left (nogain (f := .own k q) fun _ => nofun), hkeep]
    have hr : ∀ {b}, ρ.base (k + 1) = some b → ρ.plc Γ K ⟨k + 1, 0, false⟩ = some b := fun hb =>
      Naming.plc_some.2 ⟨rfl, (hp.names.unit k _ hb).1, _, hb, rfl⟩
    simp only [Means, h.places]
    constructor
    · rintro ⟨b, pl, p, h₁, h₂, h₃, h₄⟩
      have h₂' := ((h.usable b).1 h₂).1
      exact ⟨⟨b, pl, p, h₁, h₂', h₃, h₄⟩, (hdead (hr h₁) h₂').2 h₂⟩
    · rintro ⟨⟨b, pl, p, h₁, h₂, h₃, h₄⟩, h₅⟩; exact ⟨b, pl, p, h₁, (hdead (hr h₁) h₂).1 h₅, h₃, h₄⟩
  | dep q y =>
    rw [or_iff_left (nogain (f := .dep q y) fun _ => nofun), hkeep]
    simp only [Means, hit]
    constructor
    · rintro ⟨k, b, h₁, h₂, h₃, h₄⟩
      obtain ⟨h₂, h₅⟩ := (h.usable k).1 h₂
      rw [h.deps k h₂] at h₄
      split at h₄
      · cases h₄
      · rename_i hn
        refine ⟨⟨k, b, h₁, h₂, h₃, h₄⟩, fun hg => h₅ ⟨(hs q k h₁ h₂).1 hg, ?_⟩⟩
        cases cover with
        | true => exact .inl rfl
        | false => exact .inr fun hq => hn ⟨rfl, hq⟩
    · rintro ⟨⟨k, b, h₁, h₂, h₃, h₄⟩, h₅⟩
      have hn : ¬ FreedPlace st.S.P r k := fun hf => h₅ ((hs q k h₁ h₂).2 hf)
      refine ⟨k, b, h₁, (h.usable k).2 ⟨h₂, fun h => hn h.1⟩, h₃, ?_⟩
      rw [h.deps k h₂, ite_eq_right fun h => hn (.inl h.2)]; exact h₄
  | ini q y =>
    rw [hkeep, hgain]
    simp only [Means, h.places]
    have hini : ∀ {k}, isLeaf st.S.P k → st.S.flat.Usable k → s'.I k = if cover = false ∧ partOf st.S.P k r then .uninit else st.S.I k :=
      fun h₁ h₂ => h.init _ h₁ h₂.lt
    constructor
    · rintro ⟨k, h₁, h₂, h₃, h₄⟩
      have h₃' := ((h.usable k).1 h₃).1
      rw [hini h₂ h₃'] at h₄
      split at h₄
      · rename_i hc'
        subst h₄
        exact .inr ⟨hc'.1, q, rfl, hf, (hp.names.leaf h₁).1 h₂, (hp.roles.live hf).2 ⟨k, h₁, h₃'⟩, (hsel hc'.1 q k h₁).2 hc'.2⟩
      · rename_i hc'
        refine .inl ⟨⟨k, h₁, h₂, h₃', h₄⟩, ?_⟩
        simp only [hit]
        split
        · exact (hdead h₁ h₃').2 h₃
        · rw [hs q k h₁ h₃']
          intro hfr
          refine ((h.usable k).1 h₃).2 ⟨hfr, ?_⟩
          cases cover with
          | true => exact .inl rfl
          | false => exact .inr fun hq => hc' ⟨rfl, hq⟩
    · rintro (⟨⟨k, h₁, h₂, h₃, h₄⟩, h₅⟩ | ⟨hcv, q', e, -, h₂, h₃, h₄⟩)
      · have h₆ : s'.Usable k := by
          simp only [hit] at h₅
          split at h₅
          · exact (hdead h₁ h₃).1 h₅
          · rw [hs q k h₁ h₃] at h₅; exact (h.usable k).2 ⟨h₃, fun h => h₅ h.1⟩
        refine ⟨k, h₁, h₂, h₆, ?_⟩
        rw [hini h₂ h₃]
        split
        · rename_i hc'
          simp only [hit] at h₅
          split at h₅
          · rename_i e; exact e.symm
          · rw [hs q k h₁ h₃] at h₅; exact absurd (.inl hc'.2) h₅
        · exact h₄
      · cases e
        obtain ⟨k, h₁, h₅⟩ := (hp.roles.live hf).1 h₃
        have h₂ := (hp.names.leaf h₁).2 h₂
        have h₆ := (hsel hcv q k h₁).1 h₄
        refine ⟨k, h₁, h₂, (h.usable k).2 ⟨h₅, fun hh => ?_⟩, by rw [hini h₂ h₅, ite_eq_left ⟨hcv, h₆⟩]⟩
        rcases hh.2 with h | h
        · rw [hcv] at h; cases h
        · exact h h₆
  | _ => exact hf.elim
/-! ## O3, O5 and O8 (S1 §62, §64, §65) -/

/-- An operand designates the authority `a` (B3.2.1). -/
theorem Rep.right_of (he : Gives env val) (h : (Query.ex (auths Γ K G) (onRight o)).True t) :
    ∃ a i j, (o.eval env).bind LVal.desig? = some (i, j) ∧ ρ.aut a = some i ∧ ∀ a', (onRight o a').True t ↔ a' = a :=
  resolve_right hp.names hp.keys he h

/-- **O3** (S1 §62), for an active authority. -/
theorem follows_release {i₀ : Nat} {x : Option Nat} {X : Type} (ha : ρ.aut a = some i) (hr : ∀ a', (onRight o a').True t ↔ a' = a)
    (hact : st.S.flat.Active i) :
    Tracks Γ K Θ G ρ (releaseEff st.S.flat i) ((headEff Γ K G i₀ (.release o : Head Θ X) x).tick t) := by
  obtain ⟨y, hy, ya⟩ := hact
  have hs' : (releaseEff st.S.flat i).P = st.S.flat.P ∧ (releaseEff st.S.flat i).F = st.S.flat.F ∧
      (releaseEff st.S.flat i).dead = st.S.flat.dead ∧ (releaseEff st.S.flat i).pins = st.S.flat.pins ∧
      (releaseEff st.S.flat i).I = st.S.flat.I ∧ (releaseEff st.S.flat i).A = st.S.flat.A.set i { y with active := false } ∧
      (releaseEff st.S.flat i).D = fun q => if y.holder = .place q then (st.S.D q).filter (· != i) else st.S.D q := by
    unfold releaseEff
    split
    · rename_i z hz; rw [hy] at hz; cases hz; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i hz; rw [hy] at hz; cases hz
  revert hs'
  generalize releaseEff st.S.flat i = s'
  rintro ⟨hP, hF, hd, hpins, hI, hA', hD⟩
  have hu : ∀ {q}, s'.Usable q ↔ st.S.flat.Usable q := fun {q} => S3.Usable.congr hP hF hd
  have htop : s'.top = st.S.flat.top := by unfold S3.top; rw [hF]
  have hA : ∀ (k : Nat) (z : Authority), (s'.A[k]? = some z ∧ z.active = true) ↔ (st.S.flat.A[k]? = some z ∧ z.active = true) ∧ k ≠ i := by
    intro k z
    have hlt : i < st.S.flat.A.length := lt_of_getElem? hy
    rw [hA', List.getElem?_set]
    by_cases hk : i = k
    · subst hk
      simp only [ite_true, hlt]
      exact ⟨fun ⟨h, h'⟩ => (by cases h; cases h'), fun h => absurd rfl h.2⟩
    · simp only [hk, ite_false]
      exact ⟨fun h => ⟨h, fun e => hk e.symm⟩, fun h => h.1⟩
  have nogain : ∀ f, ¬ Gains (headEff Γ K G i₀ (.release o : Head Θ X) x).gain t f := fun f => gains_nil
  refine ⟨hp.names.keep hP (by rw [hA']; simp) htop (fun k ⟨z, h₁, h₂⟩ => ⟨z, ((hA k z).1 ⟨h₁, h₂⟩).1⟩) (fun k h => hu.1 h)
    (by rw [hpins]) (fun _ _ h _ => ⟨by rw [← hpins]; exact h, hu.2⟩), hp.roles.tick fun f hf => ?_⟩
  have auth : ∀ {b : Ref} {Q : Authority → Prop}, f.auth Γ K ρ st.S.flat.top = some (b, Q) →
      ((headEff Γ K G i₀ (.release o : Head Θ X) x).keep f = .not (onRight o b)) →
      (Means Γ K ρ s' f ↔ (Means Γ K ρ st.S.flat f ∧ ((headEff Γ K G i₀ (.release o : Head Θ X) x).keep f).True t) ∨
        Gains (headEff Γ K G i₀ (.release o : Head Θ X) x).gain t f) := by
    intro b Q hb hk
    rw [or_iff_left (nogain f), hk, Query.true_not, hr, means_auth hb, means_auth (s := s') (by rw [htop]; exact hb)]
    constructor
    · rintro ⟨k, z, h₁, h₂, h₃, h₄⟩
      obtain ⟨⟨h₂, h₃⟩, h₅⟩ := (hA k z).1 ⟨h₂, h₃⟩
      exact ⟨⟨k, z, h₁, h₂, h₃, h₄⟩, fun e => h₅ (by rw [e, ha] at h₁; cases h₁; rfl)⟩
    · rintro ⟨⟨k, z, h₁, h₂, h₃, h₄⟩, h₅⟩
      obtain ⟨h₂, h₃⟩ := (hA k z).2 ⟨⟨h₂, h₃⟩, fun e => h₅ (hp.names.autInj _ _ _ h₁ (e ▸ ha))⟩
      exact ⟨k, z, h₁, h₂, h₃, h₄⟩
  cases f with
  | act a => exact auth rfl rfl
  | excl a => exact auth rfl rfl
  | framed a => exact auth rfl rfl
  | held a q => exact auth rfl rfl
  | org a b => exact auth rfl rfl
  | foot a q => exact auth rfl rfl
  | live q => exact tick_same (exists_congr fun _ => and_congr_right fun _ => hu) Query.true_tt (nogain _)
  | ini l x => exact tick_same (by simp only [Means, hP, hI, hu]) Query.true_tt (nogain _)
  | own k h => exact tick_same (by simp only [Means, hP, hu]) Query.true_tt (nogain _)
  | pinned => exact tick_same (by simp only [Means, hpins]) Query.true_tt (nogain _)
  | dep q b =>
    rw [or_iff_left (nogain _)]
    simp only [headEff, Query.true_not, Query.true_and, Query.true_fact, hr, Means, hu, hD]
    have hheld : ∀ {k}, ρ.plc Γ K q = some k → (t (.held a q) = true ↔ y.holder = .place k) := fun {k} hk => by
      rw [hp.roles.held (hp.names.autIn _ _ ha).1 (Naming.plc_store hk)]
      constructor
      · rintro ⟨i', y', p, h₁, h₂, -, h₄, h₅⟩
        rw [ha] at h₁; cases h₁; rw [hy] at h₂; cases h₂; rw [hk] at h₄; cases h₄; exact h₅
      · exact fun h => ⟨i, y, k, ha, hy, ya, hk, h⟩
    constructor
    · rintro ⟨k, j, h₁, h₂, h₃, h₄⟩
      split at h₄
      · rename_i hh
        obtain ⟨h₄, h₅⟩ := List.mem_filter.1 h₄
        refine ⟨⟨k, j, h₁, h₂, h₃, h₄⟩, ?_⟩
        rintro ⟨rfl, -⟩
        rw [ha] at h₃; cases h₃; simp at h₅
      · rename_i hh
        refine ⟨⟨k, j, h₁, h₂, h₃, h₄⟩, ?_⟩
        rintro ⟨rfl, h⟩
        exact hh ((hheld h₁).1 h)
    · rintro ⟨⟨k, j, h₁, h₂, h₃, h₄⟩, h₅⟩
      refine ⟨k, j, h₁, h₂, h₃, ?_⟩
      split
      · rename_i hh
        refine List.mem_filter.2 ⟨h₄, ?_⟩
        simp only [bne_iff_ne]
        rintro rfl
        have e := hp.names.autInj _ _ _ h₃ ha
        subst e
        exact h₅ ⟨rfl, (hheld h₁).2 hh⟩
      · exact h₄
  | _ => exact hf.elim

/-- **O5** (S1 §64). -/
theorem follows_depend {i₀ : Nat} {x : Option Nat} {X : Type} {y : Opd} {b : Ref} {k : Nat} (hr : Resolves Γ K ρ env t o a p i j)
    (hu : st.S.flat.Usable j) (hb : ρ.aut b = some k) (hy : ∀ a', (onRight y a').True t ↔ a' = b) :
    Tracks Γ K Θ G ρ (dependEff st.S.flat j k) ((headEff Γ K G i₀ (.depend o y : Head Θ X) x).tick t) := by
  have hus : ∀ {q}, (dependEff st.S.flat j k).Usable q ↔ st.S.flat.Usable q :=
    fun {q} => S3.Usable.congr (s := st.S.flat) (s' := dependEff st.S.flat j k) rfl rfl rfl
  have hgain : ∀ f, Gains (headEff Γ K G i₀ (.depend o y : Head Θ X) x).gain t f ↔ f = .dep p b := fun f => by
    simp only [headEff, gains_flatMap, gains_map, Query.true_and, hr.place, hy]
    constructor
    · rintro ⟨q, -, c, -, rfl, rfl, rfl⟩; rfl
    · rintro rfl; exact ⟨p, Naming.plc_store hr.plc, b, (hp.names.autIn _ _ hb).1, rfl, rfl, rfl⟩
  have same : ∀ {f : Atom} {A B : Prop}, (A ↔ B) → (∀ q c, f ≠ .dep q c) →
      (A ↔ (B ∧ ((headEff Γ K G i₀ (.depend o y : Head Θ X) x).keep f).True t) ∨ Gains (headEff Γ K G i₀ (.depend o y : Head Θ X) x).gain t f) :=
    fun h hn => tick_same h Query.true_tt fun h => hn _ _ ((hgain _).1 h)
  refine ⟨hp.names.keep rfl rfl rfl (fun _ h => h) (fun q h => hus.1 h) rfl (fun _ _ h _ => ⟨h, hus.2⟩), hp.roles.tick fun f hf => ?_⟩
  cases f with
  | act | excl | framed | held | org | foot | pinned => exact same Iff.rfl nofun
  | live q => exact same (exists_congr fun _ => and_congr_right fun _ => hus) nofun
  | ini l x => exact same (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) nofun
  | own k h => exact same (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) nofun
  | dep q c =>
    rw [hgain, and_iff_left (show ((headEff Γ K G i₀ (.depend o y : Head Θ X) x).keep (.dep q c)).True t from Query.true_tt)]
    simp only [Means, hus]
    constructor
    · rintro ⟨m, n, h₁, h₂, h₃, h₄⟩
      have h₄ : n ∈ if m = j then st.S.D j ++ [k] else st.S.D m := h₄
      split at h₄
      · rename_i e; subst e
        rcases List.mem_append.1 h₄ with h₄ | h₄
        · exact .inl ⟨m, n, h₁, h₂, h₃, h₄⟩
        · cases List.mem_singleton.1 h₄
          exact .inr (by rw [hp.names.plcInj h₁ hr.plc, hp.names.autInj _ _ _ h₃ hb])
      · exact .inl ⟨m, n, h₁, h₂, h₃, h₄⟩
    · rintro (⟨m, n, h₁, h₂, h₃, h₄⟩ | e)
      · refine ⟨m, n, h₁, h₂, h₃, ?_⟩
        show n ∈ if m = j then st.S.D j ++ [k] else st.S.D m
        split
        · rename_i e; subst e; exact List.mem_append_left _ h₄
        · exact h₄
      · cases e
        refine ⟨j, k, hr.plc, hu, hb, ?_⟩
        show k ∈ if j = j then st.S.D j ++ [k] else st.S.D j
        simp
  | _ => exact hf.elim
/-- **O8** (S1 §65), on a leaf. -/
theorem follows_install {i₀ : Nat} {x : Option Nat} {X : Type} {y : Opd} {b : Ref} {k : Nat} (hr : Resolves Γ K ρ env t o a p i j)
    (hu : st.S.flat.Usable j) (hlf : (Γ.kids K p).isEmpty = true) (hb : ρ.aut b = some k) (hact : st.S.flat.Active k)
    (hy : ∀ a', (onRight y a').True t ↔ a' = b) :
    Tracks Γ K Θ G ρ (storeEff st.S.flat k j) ((headEff Γ K G i₀ (.install y o : Head Θ X) x).tick t) := by
  obtain ⟨z, hz, za⟩ := hact
  have hs' : (storeEff st.S.flat k j).P = st.S.flat.P ∧ (storeEff st.S.flat k j).F = st.S.flat.F ∧
      (storeEff st.S.flat k j).dead = st.S.flat.dead ∧ (storeEff st.S.flat k j).pins = st.S.flat.pins ∧
      (storeEff st.S.flat k j).A = st.S.flat.A.set k { z with holder := .place j } ∧
      ((storeEff st.S.flat k j).D = fun q => if q = j then st.S.flat.D j ++ [k] else st.S.flat.D q) ∧
      (storeEff st.S.flat k j).I = fun l => if l = j then .init else st.S.flat.I l := by
    unfold storeEff
    split
    · rename_i z' hz'; rw [hz] at hz'; cases hz'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rename_i hz'; rw [hz] at hz'; cases hz'
  revert hs'
  generalize storeEff st.S.flat k j = s'
  rintro ⟨hP, hF, hd, hpins, hA', hD, hI⟩
  have hus : ∀ {q}, s'.Usable q ↔ st.S.flat.Usable q := fun {q} => S3.Usable.congr hP hF hd
  have htop : s'.top = st.S.flat.top := by unfold S3.top; rw [hF]
  have hlt : k < st.S.flat.A.length := lt_of_getElem? hz
  have hAk : s'.A[k]? = some { z with holder := .place j } := by rw [hA', List.getElem?_set]; simp [hlt]
  have hAn : ∀ {m}, m ≠ k → s'.A[m]? = st.S.flat.A[m]? := fun {m} hm => by
    rw [hA', List.getElem?_set]; simp [Ne.symm hm]
  have hbk : ∀ {c m}, ρ.aut c = some m → (m = k ↔ c = b) := fun hc =>
    ⟨fun e => hp.names.autInj _ _ _ hc (e ▸ hb), fun e => by rw [e, hb] at hc; cases hc; rfl⟩
  have hba := (hp.names.autIn _ _ hb).1
  have hpq : ∀ {q m}, ρ.plc Γ K q = some m → (m = j ↔ q = p) := fun hq =>
    ⟨fun e => hp.names.plcInj hq (e ▸ hr.plc), fun e => by rw [e, hr.plc] at hq; cases hq; rfl⟩
  have hgain : ∀ f, f.Role Γ K G → (Gains (headEff Γ K G i₀ (.install y o : Head Θ X) x).gain t f ↔ f = .held b p ∨ f = .dep p b ∨ f = .ini p .init) := by
    intro f hf
    simp only [headEff, gains_append, gains_flatMap, gains_map, gains_cons, gains_nil, or_false, Query.true_and, Query.true_fact, hr.place, hy]
    constructor
    · rintro (⟨c, -, ⟨q, -, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ | ⟨c', -, rfl, -⟩⟩ | ⟨q, -, ⟨rfl, -, rfl⟩ | ⟨rfl, -⟩⟩)
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact hf.elim
      · exact .inr (.inr rfl)
      · exact hf.elim
    · have hps := Naming.plc_store hr.plc
      rintro (rfl | rfl | rfl)
      · exact .inl ⟨b, hba, .inl ⟨p, hps, .inl ⟨rfl, rfl, rfl⟩⟩⟩
      · exact .inl ⟨b, hba, .inl ⟨p, hps, .inr ⟨rfl, rfl, rfl⟩⟩⟩
      · exact .inr ⟨p, hps, .inl ⟨rfl, (hp.roles.live hps).2 ⟨j, hr.plc, hu⟩, rfl⟩⟩
  have hactive : ∀ {m}, s'.Active m → st.S.flat.Active m := fun {m} ⟨w, h₁, h₂⟩ => by
    by_cases hm : m = k
    · exact hm ▸ ⟨z, hz, za⟩
    · rw [hAn hm] at h₁; exact ⟨w, h₁, h₂⟩
  refine ⟨hp.names.keep hP (by rw [hA']; simp) htop (fun _ => hactive) (fun q h => hus.1 h) (by rw [hpins])
    (fun _ _ h _ => ⟨by rw [← hpins]; exact h, hus.2⟩), hp.roles.tick fun f hf => ?_⟩
  -- the facts that do not read the holder
  have auth : ∀ {c : Ref} {Q : Authority → Prop}, f.auth Γ K ρ st.S.flat.top = some (c, Q) → (∀ w h, Q { w with holder := h } ↔ Q w) →
      (Means Γ K ρ s' f ↔ Means Γ K ρ st.S.flat f) := by
    intro c Q hc hQ
    rw [means_auth hc, means_auth (s := s') (by rw [htop]; exact hc)]
    refine exists_congr fun m => ?_
    by_cases hm : m = k
    · subst hm
      constructor
      · rintro ⟨w, h₁, h₂, h₃, h₄⟩; rw [hAk] at h₂; cases h₂; exact ⟨z, h₁, hz, za, (hQ _ _).1 h₄⟩
      · rintro ⟨w, h₁, h₂, h₃, h₄⟩; rw [hz] at h₂; cases h₂; exact ⟨_, h₁, hAk, za, (hQ _ _).2 h₄⟩
    · simp only [hAn hm]
  have same : ∀ {A B : Prop}, (A ↔ B) → ((headEff Γ K G i₀ (.install y o : Head Θ X) x).keep f).True t → f ≠ .held b p → f ≠ .dep p b → f ≠ .ini p .init →
      (A ↔ (B ∧ ((headEff Γ K G i₀ (.install y o : Head Θ X) x).keep f).True t) ∨ Gains (headEff Γ K G i₀ (.install y o : Head Θ X) x).gain t f) :=
    fun h hk h₁ h₂ h₃ => tick_same h hk fun h => by rcases (hgain _ hf).1 h with h | h | h <;> contradiction
  cases f with
  | act c => exact same (auth rfl fun _ _ => Iff.rfl) Query.true_tt nofun nofun nofun
  | excl c => exact same (auth rfl fun _ _ => Iff.rfl) Query.true_tt nofun nofun nofun
  | org c c' => exact same (auth rfl fun _ _ => Iff.rfl) Query.true_tt nofun nofun nofun
  | foot c l => exact same (auth rfl fun _ _ => Iff.rfl) Query.true_tt nofun nofun nofun
  | live q => exact same (exists_congr fun _ => and_congr_right fun _ => hus) Query.true_tt nofun nofun nofun
  | own m h => exact same (by simp only [Means, hP, hus]) Query.true_tt nofun nofun nofun
  | pinned => exact same (by simp only [Means, hpins]) Query.true_tt nofun nofun nofun
  | framed c =>
    rw [hgain _ hf, or_iff_left (by simp)]
    simp only [headEff, Query.true_not, hy]
    rw [means_auth (f := .framed c) rfl, means_auth (f := .framed c) rfl, htop]
    constructor
    · rintro ⟨m, w, h₁, h₂, h₃, h₄⟩
      by_cases hm : m = k
      · subst hm; rw [hAk] at h₂; cases h₂; cases h₄
      · rw [hAn hm] at h₂; exact ⟨⟨m, w, h₁, h₂, h₃, h₄⟩, fun e => hm ((hbk h₁).2 e)⟩
    · rintro ⟨⟨m, w, h₁, h₂, h₃, h₄⟩, h₅⟩
      exact ⟨m, w, h₁, by rw [hAn fun e => h₅ ((hbk h₁).1 e)]; exact h₂, h₃, h₄⟩
  | held c q =>
    rw [hgain _ hf]
    simp only [headEff, Query.true_not, hy, Atom.held.injEq, reduceCtorEq, or_false]
    rw [means_auth (f := .held c q) rfl, means_auth (f := .held c q) rfl]
    constructor
    · rintro ⟨m, w, h₁, h₂, h₃, q', h₄, h₅⟩
      by_cases hm : m = k
      · subst hm; rw [hAk] at h₂; cases h₂; cases h₅
        exact .inr ⟨(hbk h₁).1 rfl, (hpq h₄).1 rfl⟩
      · rw [hAn hm] at h₂; exact .inl ⟨⟨m, w, h₁, h₂, h₃, q', h₄, h₅⟩, fun e => hm ((hbk h₁).2 e)⟩
    · rintro (⟨⟨m, w, h₁, h₂, h₃, h₄⟩, h₅⟩ | ⟨rfl, rfl⟩)
      · exact ⟨m, w, h₁, by rw [hAn fun e => h₅ ((hbk h₁).1 e)]; exact h₂, h₃, h₄⟩
      · exact ⟨k, _, hb, hAk, za, j, hr.plc, rfl⟩
  | dep q c =>
    rw [hgain _ hf, and_iff_left (show ((headEff Γ K G i₀ (.install y o : Head Θ X) x).keep (.dep q c)).True t from Query.true_tt)]
    simp only [Means, hus, hD, reduceCtorEq, false_or, or_false, Atom.dep.injEq]
    constructor
    · rintro ⟨m, n, h₁, h₂, h₃, h₄⟩
      split at h₄
      · rename_i e; subst e
        rcases List.mem_append.1 h₄ with h₄ | h₄
        · exact .inl ⟨m, n, h₁, h₂, h₃, h₄⟩
        · cases List.mem_singleton.1 h₄
          exact .inr ⟨(hpq h₁).1 rfl, (hbk h₃).1 rfl⟩
      · exact .inl ⟨m, n, h₁, h₂, h₃, h₄⟩
    · rintro (⟨m, n, h₁, h₂, h₃, h₄⟩ | ⟨rfl, rfl⟩)
      · refine ⟨m, n, h₁, h₂, h₃, ?_⟩
        split
        · rename_i e; subst e; exact List.mem_append_left _ h₄
        · exact h₄
      · exact ⟨j, k, hr.plc, hu, hb, by simp⟩
  | ini q w =>
    rw [hgain _ hf]
    simp only [Means, hus, hP, hI, reduceCtorEq, false_or, Atom.ini.injEq]
    have hk : ((headEff Γ K G i₀ (.install y o : Head Θ X) x).keep (.ini q w)).True t ↔ (w = .init ∨ q ≠ p) := by
      simp only [headEff]
      split
      · rename_i e; simp [e]
      · rename_i e; rw [Query.true_not, hr.place]; simp [e]
    rw [hk]
    constructor
    · rintro ⟨m, h₁, h₂, h₃, h₄⟩
      split at h₄
      · rename_i e; exact .inr ⟨(hpq h₁).1 e, h₄.symm⟩
      · rename_i e; exact .inl ⟨⟨m, h₁, h₂, h₃, h₄⟩, .inr fun e' => e ((hpq h₁).2 e')⟩
    · rintro (⟨⟨m, h₁, h₂, h₃, h₄⟩, h₅⟩ | ⟨rfl, rfl⟩)
      · refine ⟨m, h₁, h₂, h₃, ?_⟩
        split
        · rename_i e
          rcases h₅ with h₅ | h₅
          · exact h₅.symm
          · exact absurd ((hpq h₁).1 e) h₅
        · exact h₄
      · exact ⟨j, hr.plc, (hp.names.leaf hr.plc).2 hlf, hu, by simp⟩
  | _ => exact hf.elim

/-! ## O15 and O16 (S1 §74, §75) -/

/-- The names after a pinning at the position `i₀`. -/
def Naming.pinned (ρ : Naming) (i₀ o : Nat) : Naming := { ρ with pin := fun i => if i = i₀ then some o else ρ.pin i }

omit hp in
theorem Naming.pinned_plc {i₀ o : Nat} {p : Ref} : (ρ.pinned i₀ o).plc Γ K p = ρ.plc Γ K p := rfl

/-- **O15** (S1 §74): the pinning site has no active obligation before it (B3.2.1). -/
theorem follows_pin {i₀ : Nat} (hr : Resolves Γ K ρ env t o a p i j) (hu : st.S.flat.Usable j)
    (hi : i₀ ∈ pinners K) (hv : ∀ q ∈ store Γ K, t (.pinned i₀ q) ≠ true) :
    Tracks Γ K Θ G (ρ.pinned i₀ st.S.flat.pins.length) (pinEff st.S.flat j)
      (((Eff.mk (fun f => Query.when (repinned i₀ f = false)) []).also
        { gain := (store Γ K).map fun p => (.pinned i₀ p, onPlace o p) }).tick t) := by
  have hus : ∀ {q}, (pinEff st.S.flat j).Usable q ↔ st.S.flat.Usable q :=
    fun {q} => S3.Usable.congr (s := st.S.flat) (s' := pinEff st.S.flat j) rfl rfl rfl
  have hold : ∀ {o' : Nat} {z : PinOb}, st.S.flat.pins[o']? = some z → z.active = true → ∃ k, k ≠ i₀ ∧ ρ.pin k = some o' := by
    intro o' z hz za
    obtain ⟨⟨k, hk⟩, -, hu'⟩ := hp.names.pins o' z hz za
    refine ⟨k, ?_, hk⟩
    rintro rfl
    obtain ⟨q, hq⟩ := hp.names.plcs _ hu'
    exact hv q (Naming.plc_store hq) ((hp.roles.pinned hi (Naming.plc_store hq)).2 ⟨o', z, _, hk, hz, za, hq, rfl⟩)
  have hget : ∀ {o' : Nat} {z : PinOb}, (pinEff st.S.flat j).pins[o']? = some z →
      st.S.flat.pins[o']? = some z ∨ (o' = st.S.flat.pins.length ∧ z = ⟨j, footprint st.S.P j, true⟩) := by
    intro o' z hz
    have hz : (st.S.flat.pins ++ [⟨j, footprint st.S.P j, true⟩])[o']? = some z := hz
    rw [List.getElem?_append] at hz
    split at hz
    · exact .inl hz
    · rename_i h
      have := lt_of_getElem? hz
      simp only [List.length_singleton] at this
      have e : o' = st.S.flat.pins.length := by omega
      subst e; simp at hz; exact .inr ⟨rfl, hz.symm⟩
  have hnew : (pinEff st.S.flat j).pins[st.S.flat.pins.length]? = some ⟨j, footprint st.S.P j, true⟩ := by
    show (st.S.flat.pins ++ [_])[_]? = _; simp; rfl
  have hkept : ∀ {o' : Nat} {z : PinOb}, st.S.flat.pins[o']? = some z → (pinEff st.S.flat j).pins[o']? = some z := fun h => by
    show (st.S.flat.pins ++ [_])[_]? = _
    rw [List.getElem?_append_left (lt_of_getElem? h)]; exact h
  have hpin : ∀ {k o'}, (ρ.pinned i₀ st.S.flat.pins.length).pin k = some o' ↔ (k = i₀ ∧ o' = st.S.flat.pins.length) ∨ (k ≠ i₀ ∧ ρ.pin k = some o') := by
    intro k o'
    simp only [Naming.pinned]
    split
    · rename_i e; simp [e, eq_comm]
    · rename_i e; simp [e]
  refine ⟨?_, fun g hg => ?_⟩
  · exact {
      laid := hp.names.laid, apart := hp.names.apart, autIn := hp.names.autIn, autInj := hp.names.autInj, auts := hp.names.auts
      plcs := fun q h => hp.names.plcs q (hus.1 h)
      pinIn := fun k o' h => by
        have hl : (pinEff st.S.flat j).pins.length = st.S.flat.pins.length + 1 := by simp [pinEff]
        rcases hpin.1 h with ⟨rfl, rfl⟩ | ⟨-, h⟩
        · exact ⟨hi, by omega⟩
        · have := hp.names.pinIn _ _ h; exact ⟨this.1, by omega⟩
      pinInj := fun k k' o' h h' => by
        rcases hpin.1 h with ⟨e₁, e₂⟩ | ⟨hk, h⟩ <;> rcases hpin.1 h' with ⟨e₁', e⟩ | ⟨hk', h'⟩
        · rw [e₁, e₁']
        · exact absurd (e₂ ▸ (hp.names.pinIn _ _ h').2) (Nat.lt_irrefl _)
        · exact absurd (e ▸ (hp.names.pinIn _ _ h).2) (Nat.lt_irrefl _)
        · exact hp.names.pinInj _ _ _ h h'
      pins := fun o' z hz za => by
        rcases hget hz with hz | ⟨rfl, rfl⟩
        · obtain ⟨-, h₂, h₃⟩ := hp.names.pins o' z hz za
          obtain ⟨k, hk, hk'⟩ := hold hz za
          exact ⟨⟨k, hpin.2 (.inr ⟨hk, hk'⟩)⟩, h₂, hus.2 h₃⟩
        · exact ⟨⟨i₀, hpin.2 (.inl ⟨rfl, rfl⟩)⟩, rfl, hus.2 hu⟩
      unit := hp.names.unit
      entry := fun b hb k hk h => hp.names.entry b hb k hk (hus.1 h)
      kinds := hp.names.kinds }
  · rw [Eff.tick_also]
    simp only [gains_nil, false_or, gains_map, Query.true_when, hr.place]
    have same : ∀ {A : Prop}, (A ↔ Means Γ K ρ st.S.flat g) → (∀ k q, g ≠ .pinned k q) → repinned i₀ g = false →
        ((t g = true ∧ repinned i₀ g = false ∧ (Query.tt).True t ∨ ∃ x ∈ store Γ K, Atom.pinned i₀ x = g ∧ x = p) ↔ A) := by
      intro A h hn hk
      rw [h, hp.roles g hg, or_iff_left (by rintro ⟨q, -, e, -⟩; exact hn _ _ e.symm)]
      exact ⟨fun h => h.1, fun h => ⟨h, hk, Query.true_tt⟩⟩
    cases g with
    | act | excl | framed | held | org | foot => exact same Iff.rfl nofun rfl
    | live q => exact same (exists_congr fun _ => and_congr_right fun _ => hus) nofun rfl
    | ini l x => exact same (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) nofun rfl
    | own k h => exact same (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) nofun rfl
    | dep q x => exact same (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) nofun rfl
    | pinned k q =>
      rw [hp.roles _ hg]
      simp only [Means, repinned, decide_eq_false_iff_not, Atom.pinned.injEq]
      constructor
      · rintro (⟨⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩, hk, -⟩ | ⟨q', -, ⟨rfl, rfl⟩, rfl⟩)
        · exact ⟨o', z, r, hpin.2 (.inr ⟨hk, h₁⟩), hkept h₂, h₃, h₄, h₅⟩
        · exact ⟨_, _, j, hpin.2 (.inl ⟨rfl, rfl⟩), hnew, rfl, hr.plc, rfl⟩
      · rintro ⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩
        rcases hpin.1 h₁ with ⟨rfl, rfl⟩ | ⟨hk, h₁⟩
        · rw [hnew] at h₂; cases h₂
          exact .inr ⟨q, hg.2, ⟨rfl, rfl⟩, hp.names.plcInj h₄ (h₅ ▸ hr.plc)⟩
        · rcases hget h₂ with h₂ | ⟨rfl, -⟩
          · exact .inl ⟨⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩, hk, Query.true_tt⟩
          · exact absurd (hp.names.pinIn _ _ h₁).2 (Nat.lt_irrefl _)
    | _ => exact hg.elim

/-- **O16** (S1 §75), of the obligation `n` that the key `c` gives. -/
theorem follows_unpin {i₀ : Nat} {x : Option Nat} {X : Type} {d e : Opd} {n : Nat}
    (he : ∀ k, (onOblig e k).True t ↔ ρ.pin k = some n) :
    Tracks Γ K Θ G ρ (unpinEff st.S.flat n) ((headEff Γ K G i₀ (.unpin d e : Head Θ X) x).tick t) := by
  have hus : ∀ {q}, (unpinEff st.S.flat n).Usable q ↔ st.S.flat.Usable q :=
    fun {q} => S3.Usable.congr (s := st.S.flat) (s' := unpinEff st.S.flat n) rfl rfl rfl
  have hget : ∀ {o' : Nat} {z : PinOb}, ((unpinEff st.S.flat n).pins[o']? = some z ∧ z.active = true) ↔
      (st.S.flat.pins[o']? = some z ∧ z.active = true) ∧ o' ≠ n := by
    intro o' z
    show (st.S.flat.pins.modify n _)[o']? = some z ∧ _ ↔ _
    rw [List.getElem?_modify]
    by_cases h : n = o'
    · subst h
      simp only [ite_true, Option.map_eq_map, Option.map_eq_some_iff, ne_eq, not_true, and_false, iff_false]
      rintro ⟨⟨w, -, rfl⟩, h⟩; cases h
    · simp [h, Ne.symm h]
  refine ⟨hp.names.keep rfl rfl rfl (fun _ h => h) (fun q h => hus.1 h) (by simp [unpinEff]) (fun o' z h h' => ⟨(hget.1 ⟨h, h'⟩).1.1, hus.2⟩),
    hp.roles.tick fun f hf => ?_⟩
  cases f with
  | act | excl | framed | held | org | foot => exact tick_same Iff.rfl Query.true_tt gains_nil
  | live q => exact tick_same (exists_congr fun _ => and_congr_right fun _ => hus) Query.true_tt gains_nil
  | ini l x => exact tick_same (exists_congr fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) Query.true_tt gains_nil
  | own k h => exact tick_same (exists_congr fun _ => exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) Query.true_tt gains_nil
  | dep q x => exact tick_same (exists_congr fun _ => exists_congr fun _ => and_congr_right fun _ => and_congr_left fun _ => hus) Query.true_tt gains_nil
  | pinned k q =>
    refine Iff.trans ?_ (or_iff_left gains_nil).symm
    simp only [headEff, Query.true_not, he, Means]
    constructor
    · rintro ⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩
      obtain ⟨⟨h₂, h₃⟩, h₆⟩ := hget.1 ⟨h₂, h₃⟩
      exact ⟨⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩, fun e => h₆ (by rw [h₁] at e; cases e; rfl)⟩
    · rintro ⟨⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩, h₆⟩
      obtain ⟨h₂, h₃⟩ := hget.2 ⟨⟨h₂, h₃⟩, fun e => h₆ (e ▸ h₁)⟩
      exact ⟨o', z, r, h₁, h₂, h₃, h₄, h₅⟩
  | _ => exact hf.elim
/-! ## The operations that create (S1 §60, §61, §71) -/

/-- The names after a creation at the position `i₀` (B3.2.1): the `n` new authorities from `m` on, and the places from `b` on. The
earlier identities of the site lose their names. -/
def Naming.renewed (ρ : Naming) (i₀ m n : Nat) (b : Option Nat) : Naming where
  base s := if s = i₀ + 1 then b else ρ.base s
  aut a := if a.site = i₀ + 1 then (if a.old = false ∧ a.ix < n then some (m + a.ix) else none) else ρ.aut a
  pin := ρ.pin

section
variable {i₀ m n : Nat} {b : Option Nat}

omit hp in
theorem Naming.renewed_aut (h : a.site ≠ i₀ + 1) : (ρ.renewed i₀ m n b).aut a = ρ.aut a := ite_eq_right h

omit hp in
theorem Naming.renewed_new {k : Nat} (h : k < n) : (ρ.renewed i₀ m n b).aut ⟨i₀ + 1, k, false⟩ = some (m + k) := by
  simp [Naming.renewed, h]

omit hp in
theorem Naming.renewed_site (h : a.site = i₀ + 1) (ha : (ρ.renewed i₀ m n b).aut a = some i) :
    a = ⟨i₀ + 1, a.ix, false⟩ ∧ a.ix < n ∧ i = m + a.ix := by
  simp only [Naming.renewed, h, ite_true] at ha
  split at ha
  · rename_i h'
    cases ha; cases a; simp only at h h' ⊢; subst h; exact ⟨by rw [h'.1], h'.2, trivial⟩
  · cases ha

omit hp in
theorem Naming.renewed_plc (h : p.site ≠ i₀ + 1) : (ρ.renewed i₀ m n b).plc Γ K p = ρ.plc Γ K p := by
  simp [Naming.plc, Naming.renewed, h]

omit hp in
theorem Naming.renewed_spot (h : p.site = i₀ + 1) (hb : ∀ r, b = some r → m ≤ r) {q : Nat}
    (hq : (ρ.renewed i₀ m n b).plc Γ K p = some q) : m ≤ q := by
  obtain ⟨-, -, r, hr, rfl⟩ := Naming.plc_some.1 hq
  simp only [Naming.renewed, h, ite_true] at hr
  exact Nat.le_trans (hb r hr) (Nat.le_add_right _ _)
end

/-- What a fact says of an earlier authority with the new names. -/
theorem renewed_old {i₀ n : Nat} {b : Option Nat} (hb : ∀ r, b = some r → st.S.flat.P.length ≤ r)
    (hv : ∀ q r, q.site = i₀ + 1 → ρ.plc Γ K q = some r → ¬ st.S.flat.Usable r) {top : Nat} {f : Atom} {c : Ref}
    {Q' : Authority → Prop} (h : f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length n b) top = some (c, Q')) (hc : c.site ≠ i₀ + 1) :
    ∃ Q, f.auth Γ K ρ top = some (c, Q) ∧ ∀ (i : Nat) (y : Authority), st.S.flat.A[i]? = some y → y.active = true →
      (Q' y ↔ Q y ∧ renewed (i₀ + 1) f = false) := by
  have spot : ∀ {q : Ref} {r : Nat}, q.site = i₀ + 1 → (ρ.renewed i₀ st.S.flat.A.length n b).plc Γ K q = some r → st.S.flat.P.length ≤ r := by
    intro q r hq h
    obtain ⟨-, -, r', hr, rfl⟩ := Naming.plc_some.1 h
    simp only [Naming.renewed, hq, ite_true] at hr
    exact Nat.le_trans (hb _ hr) (Nat.le_add_right _ _)
  cases f <;> cases h
  · exact ⟨_, rfl, fun _ _ _ _ => by simp [renewed, hc]⟩
  · exact ⟨_, rfl, fun _ _ _ _ => by simp [renewed, hc]⟩
  · exact ⟨_, rfl, fun _ _ _ _ => by simp [renewed, hc]⟩
  · rename_i q
    refine ⟨_, rfl, fun i y hy ya => ?_⟩
    by_cases hq : q.site = i₀ + 1
    · simp only [renewed, hq, decide_true, Bool.or_true, Bool.true_eq_false, and_false, iff_false]
      rintro ⟨r, h₁, h₂⟩
      have := hp.wf.holders _ _ hy ya
      rw [h₂] at this
      exact absurd (S3.Usable.lt this) (Nat.not_lt.2 (spot hq h₁))
    · simp only [renewed, hq, hc, decide_false, Bool.or_false, and_true, Naming.renewed_plc hq]
  · rename_i o
    refine ⟨_, rfl, fun i y hy ya => ?_⟩
    by_cases ho : o.site = i₀ + 1
    · simp only [renewed, ho, decide_true, Bool.or_true, Bool.true_eq_false, and_false, iff_false]
      rintro ⟨r, h₁, h₂⟩
      obtain ⟨-, -, rfl⟩ := Naming.renewed_site ho h₁
      have := hp.wf.origins _ _ _ hy h₂
      have := lt_of_getElem? hy
      omega
    · simp only [renewed, ho, hc, decide_false, Bool.or_false, and_true, Naming.renewed_aut ho]
  · rename_i l
    refine ⟨_, rfl, fun i y hy ya => ?_⟩
    by_cases hl : l.site = i₀ + 1
    · refine iff_of_false ?_ ?_
      · rintro ⟨r, h₁, h₂⟩
        exact absurd (hp.covered_usable hy ya h₂).1.lt (Nat.not_lt.2 (spot hl h₁))
      · rintro ⟨⟨r, h₁, h₂⟩, -⟩
        exact hv _ _ hl h₁ (hp.covered_usable hy ya h₂).1
    · simp only [renewed, hc, decide_false, and_true, Naming.renewed_plc hl]

/-- The facts on the authorities after a creation: those of the earlier ones, and those of the new ones. -/
theorem renewed_means {i₀ : Nat} {b : Option Nat} (hb : ∀ r, b = some r → st.S.flat.P.length ≤ r)
    (hv : ∀ q r, q.site = i₀ + 1 → ρ.plc Γ K q = some r → ¬ st.S.flat.Usable r) {s' : S3} {ys : List Authority}
    (hA : s'.A = st.S.flat.A ++ ys) (ht : s'.top = st.S.flat.top) {f : Atom} {c : Ref} {Q' : Authority → Prop}
    (hf : f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length b) st.S.flat.top = some (c, Q')) :
    Means Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length b) s' f ↔
      (Means Γ K ρ st.S.flat f ∧ renewed (i₀ + 1) f = false) ∨
        ∃ k y, ys[k]? = some y ∧ y.active = true ∧ c = ⟨i₀ + 1, k, false⟩ ∧ Q' y := by
  rw [means_auth (s := s') (by rw [ht]; exact hf), hA]
  have hren : c.site = i₀ + 1 → renewed (i₀ + 1) f = true := fun hc => by
    cases f <;> cases hf <;> simp [renewed, hc]
  constructor
  · rintro ⟨i, y, h₁, h₂, h₃, h₄⟩
    by_cases hc : c.site = i₀ + 1
    · obtain ⟨e, hlt, rfl⟩ := Naming.renewed_site hc h₁
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at h₂
      exact .inr ⟨c.ix, y, h₂, h₃, e, h₄⟩
    · obtain ⟨Q, hQ, hq⟩ := renewed_old hp hb hv hf hc
      rw [Naming.renewed_aut hc] at h₁
      rw [List.getElem?_append_left (hp.names.autIn _ _ h₁).2] at h₂
      obtain ⟨h₄, h₅⟩ := (hq i y h₂ h₃).1 h₄
      exact .inl ⟨(means_auth hQ).2 ⟨i, y, h₁, h₂, h₃, h₄⟩, h₅⟩
  · rintro (⟨h, h₅⟩ | ⟨k, y, h₂, h₃, rfl, h₄⟩)
    · have hc : c.site ≠ i₀ + 1 := fun hc => by rw [hren hc] at h₅; cases h₅
      obtain ⟨Q, hQ, hq⟩ := renewed_old hp hb hv hf hc
      obtain ⟨i, y, h₁, h₂, h₃, h₄⟩ := (means_auth hQ).1 h
      exact ⟨i, y, by rw [Naming.renewed_aut hc]; exact h₁, by rw [List.getElem?_append_left (lt_of_getElem? h₂)]; exact h₂, h₃,
        (hq i y h₂ h₃).2 ⟨h₄, h₅⟩⟩
    · refine ⟨st.S.flat.A.length + k, y, Naming.renewed_new (lt_of_getElem? h₂), ?_, h₃, h₄⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; exact h₂

/-- The names after a creation cover the authorities, once each. -/
theorem renewed_auts {i₀ : Nat} {b : Option Nat} (hi : i₀ < K.size) {s' : S3} {ys : List Authority} (hn : madeAt Γ K i₀ = ys.length)
    (hA : s'.A = st.S.flat.A ++ ys) (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) :
    (∀ c i, (ρ.renewed i₀ st.S.flat.A.length ys.length b).aut c = some i → c ∈ auths Γ K G ∧ i < s'.A.length) ∧
    (∀ c c' i, (ρ.renewed i₀ st.S.flat.A.length ys.length b).aut c = some i →
      (ρ.renewed i₀ st.S.flat.A.length ys.length b).aut c' = some i → c = c') ∧
    ∀ i, s'.Active i → ∃ c, (ρ.renewed i₀ st.S.flat.A.length ys.length b).aut c = some i := by
  have hl : s'.A.length = st.S.flat.A.length + ys.length := by rw [hA]; simp
  have hnew : ∀ {k}, k < ys.length → (⟨i₀ + 1, k, false⟩ : Ref) ∈ rightsOf Γ K G (i₀ + 1) := fun {k} h => by
    simp only [rightsOf, List.mem_map, List.mem_range, hn]; exact ⟨k, h, rfl⟩
  refine ⟨fun c i h => ?_, fun c c' i h h' => ?_, fun i ⟨y, h₁, h₂⟩ => ?_⟩
  · by_cases hc : c.site = i₀ + 1
    · obtain ⟨e, hlt, rfl⟩ := Naming.renewed_site hc h
      refine ⟨?_, by omega⟩
      rw [e]; exact mem_auths.2 ⟨hnew hlt, by simp only; omega⟩
    · rw [Naming.renewed_aut hc] at h
      have := hp.names.autIn _ _ h; exact ⟨this.1, by omega⟩
  · by_cases hc : c.site = i₀ + 1 <;> by_cases hc' : c'.site = i₀ + 1
    · obtain ⟨e, -, e₁⟩ := Naming.renewed_site hc h
      obtain ⟨e', -, e₂⟩ := Naming.renewed_site hc' h'
      rw [e, e', show c.ix = c'.ix by omega]
    · obtain ⟨-, -, e₁⟩ := Naming.renewed_site hc h
      rw [Naming.renewed_aut hc'] at h'
      have := (hp.names.autIn _ _ h').2; omega
    · obtain ⟨-, -, e₁⟩ := Naming.renewed_site hc' h'
      rw [Naming.renewed_aut hc] at h
      have := (hp.names.autIn _ _ h).2; omega
    · rw [Naming.renewed_aut hc] at h; rw [Naming.renewed_aut hc'] at h'; exact hp.names.autInj _ _ _ h h'
  · rw [hA] at h₁
    by_cases hi' : i < st.S.flat.A.length
    · rw [List.getElem?_append_left hi'] at h₁
      obtain ⟨c, hc⟩ := hp.names.auts i ⟨y, h₁, h₂⟩
      have hm := (hp.names.autIn _ _ hc).1
      refine ⟨c, ?_⟩
      rw [Naming.renewed_aut]; · exact hc
      intro e
      exact hv c (e ▸ (mem_auths.1 hm).1) ((hp.roles.act hm).2 ⟨i, hc, y, h₁, h₂⟩)
    · rw [List.getElem?_append_right (Nat.not_lt.1 hi')] at h₁
      exact ⟨⟨i₀ + 1, i - st.S.flat.A.length, false⟩, by rw [Naming.renewed_new (lt_of_getElem? h₁)]; congr 1; omega⟩

/-- **O1 and O2** (S1 §60, §61): the new rights `ys`, at a site without place. -/
theorem follows_rights {i₀ : Nat} (hi : i₀ < K.size) {ys : List Authority} (hn : madeAt Γ K i₀ = ys.length)
    (hsh : Γ.shape K (i₀ + 1) = []) (hpn : i₀ ∉ pinners K) (hy : ∀ y ∈ ys, y.active = true)
    (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) {l : List (Atom × Query)}
    (hl : ∀ f, f.Role Γ K G → (Gains l t f ↔ ∃ c Q, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top = some (c, Q) ∧
      ∃ k y, ys[k]? = some y ∧ c = ⟨i₀ + 1, k, false⟩ ∧ Q y)) :
    Tracks Γ K Θ G (ρ.renewed i₀ st.S.flat.A.length ys.length none) { st.S.flat with A := st.S.flat.A ++ ys }
      (((Eff.mk (fun f => Query.when (renewed (i₀ + 1) f = false)) []).also { gain := l }).tick t) := by
  have hus : ∀ {q}, S3.Usable { st.S.flat with A := st.S.flat.A ++ ys } q ↔ st.S.flat.Usable q :=
    fun {q} => S3.Usable.congr (s := st.S.flat) (s' := { st.S.flat with A := st.S.flat.A ++ ys }) rfl rfl rfl
  have hns : ∀ {q : Ref} {r}, ρ.plc Γ K q = some r → q.site ≠ i₀ + 1 := fun h e => by
    have := (Naming.plc_some.1 h).2.1; rw [e, hsh] at this; exact absurd this (Nat.not_lt_zero _)
  have hplc : ∀ q, (ρ.renewed i₀ st.S.flat.A.length ys.length none).plc Γ K q = ρ.plc Γ K q := fun q => by
    by_cases hq : q.site = i₀ + 1
    · simp [Naming.plc, hq, hsh]
    · exact Naming.renewed_plc hq
  have hbase : ∀ {s b}, (ρ.renewed i₀ st.S.flat.A.length ys.length none).base s = some b → ρ.base s = some b := fun {s b} h => by
    simp only [Naming.renewed] at h; split at h
    · cases h
    · exact h
  obtain ⟨h₁, h₂, h₃⟩ := renewed_auts (b := none) (s' := { st.S.flat with A := st.S.flat.A ++ ys }) hp hi hn rfl hv
  refine ⟨?_, fun f hf => ?_⟩
  · exact {
      laid := fun s b h => hp.names.laid s b (hbase h)
      apart := fun s s' b c h h' => hp.names.apart s s' b c (hbase h) (hbase h')
      autIn := h₁, autInj := h₂, auts := h₃
      plcs := fun q h => by obtain ⟨p, hp'⟩ := hp.names.plcs q (hus.1 h); exact ⟨p, by rw [hplc]; exact hp'⟩
      pinIn := hp.names.pinIn, pinInj := hp.names.pinInj
      pins := fun o z h h' => let ⟨a, b, c⟩ := hp.names.pins o z h h'; ⟨a, b, hus.2 c⟩
      unit := fun s b h => hp.names.unit s b (hbase h)
      entry := fun b h j hj hu => hp.names.entry b (hbase h) j hj (hus.1 hu)
      kinds := fun q r h => hp.names.kinds q r (by rw [← hplc]; exact h) }
  · rw [Eff.tick_also]
    simp only [gains_nil, false_or, Query.true_when, Query.true_tt, and_true]
    rw [hl f hf, hp.roles f hf]
    have auth : ∀ {c Q}, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top = some (c, Q) →
        ((Means Γ K ρ st.S.flat f ∧ renewed (i₀ + 1) f = false ∨ ∃ c Q, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top = some (c, Q) ∧
          ∃ k y, ys[k]? = some y ∧ c = ⟨i₀ + 1, k, false⟩ ∧ Q y) ↔
          Means Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) { st.S.flat with A := st.S.flat.A ++ ys } f) := by
      intro c Q h
      rw [renewed_means hp (b := none) (s' := { st.S.flat with A := st.S.flat.A ++ ys }) (fun _ h => nomatch h) (fun q r hq h => absurd hq (hns h)) rfl rfl h]
      refine or_congr Iff.rfl ?_
      constructor
      · rintro ⟨c', Q', h', k, y, g₁, g₂, g₃⟩
        rw [h] at h'; cases h'
        exact ⟨k, y, g₁, hy y (List.mem_of_getElem? g₁), g₂, g₃⟩
      · rintro ⟨k, y, g₁, -, g₂, g₃⟩; exact ⟨c, Q, h, k, y, g₁, g₂, g₃⟩
    have other : (∀ c Q, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top ≠ some (c, Q)) →
        ((Means Γ K ρ st.S.flat f ∧ renewed (i₀ + 1) f = false) ↔ Means Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) { st.S.flat with A := st.S.flat.A ++ ys } f) →
        ((Means Γ K ρ st.S.flat f ∧ renewed (i₀ + 1) f = false ∨ ∃ c Q, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top = some (c, Q) ∧
          ∃ k y, ys[k]? = some y ∧ c = ⟨i₀ + 1, k, false⟩ ∧ Q y) ↔
          Means Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) { st.S.flat with A := st.S.flat.A ++ ys } f) := by
      intro hn h
      rw [← h]; exact or_iff_left fun ⟨c, Q, h, _⟩ => hn c Q h
    cases f with
    | act => exact auth rfl
    | excl => exact auth rfl
    | framed => exact auth rfl
    | held => exact auth rfl
    | org => exact auth rfl
    | foot => exact auth rfl
    | live q =>
      refine other (fun _ _ => nofun) ?_
      simp only [Means, hplc, hus, renewed]
      exact and_iff_left_of_imp fun ⟨r, h, _⟩ => decide_eq_false (hns h)
    | ini q w =>
      refine other (fun _ _ => nofun) ?_
      simp only [Means, hplc, hus, renewed]
      exact and_iff_left_of_imp fun ⟨r, h, _⟩ => decide_eq_false (hns h)
    | own k q =>
      refine other (fun _ _ => nofun) ?_
      have hk : ∀ {r}, ρ.base (k + 1) = some r → k ≠ i₀ := fun h e => by
        have := (hp.names.unit k _ h).1; rw [e, hsh] at this; exact absurd this (Nat.not_lt_zero _)
      simp only [Means, hplc, hus, renewed, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨r, pl, r', g₁, g₂, g₃, g₄, g₅⟩, g₆, -⟩
        exact ⟨r, pl, r', by simp only [Naming.renewed]; rw [ite_eq_right g₆]; exact g₁, g₂, g₃, g₄, g₅⟩
      · rintro ⟨r, pl, r', g₁, g₂, g₃, g₄, g₅⟩
        have g₁ := hbase g₁
        exact ⟨⟨r, pl, r', g₁, g₂, g₃, g₄, g₅⟩, fun e => hk g₁ (by omega), hns g₄⟩
    | dep q c =>
      refine other (fun _ _ => nofun) ?_
      simp only [Means, hplc, hus, renewed, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor
      · rintro ⟨⟨r, k, g₁, g₂, g₃, g₄⟩, -, g₅⟩
        exact ⟨r, k, g₁, g₂, by rw [Naming.renewed_aut g₅]; exact g₃, g₄⟩
      · rintro ⟨r, k, g₁, g₂, g₃, g₄⟩
        have hc : c.site ≠ i₀ + 1 := fun hc => by
          obtain ⟨-, -, rfl⟩ := Naming.renewed_site hc g₃
          obtain ⟨y, hy, -⟩ := hp.i3 r g₂ _ g₄
          have := lt_of_getElem? hy; omega
        rw [Naming.renewed_aut hc] at g₃
        exact ⟨⟨r, k, g₁, g₂, g₃, g₄⟩, hns g₁, hc⟩
    | pinned k q =>
      refine other (fun _ _ => nofun) ?_
      simp only [Means, hplc, renewed, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      exact and_iff_left_of_imp fun ⟨o, z, r, g₁, _, _, g₂, _⟩ =>
        ⟨hns g₂, fun e => hpn ((show k = i₀ by omega) ▸ (hp.names.pinIn _ _ g₁).1)⟩
    | _ => exact hf.elim

/-- **O14** (S1 §71): the places and the root authority of the new unit, at the position `i₀` whose site has no live place. -/
theorem follows_alloc {i₀ : Nat} (hi : i₀ < K.size) {u : UnitDecl} (hd : (K.declAt i₀).bind (·.unit) = some u) {k : Access.K} {pr : Nat}
    (hst : AllocStatic k st.S.flat pr j (u.shape.at st.S.flat.P.length)) (hr : Resolves Γ K ρ env t u.owner a p i j)
    (hpn : i₀ ∉ pinners K) (hsh : Γ.shape K (i₀ + 1) = u.shape) (hn : madeAt Γ K i₀ = 1)
    (hkd : ∀ q < u.shape.length, Kinded Θ G (kindOf Γ K ⟨i₀ + 1, q, false⟩) (st.S.flat.P.length + q))
    (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) (hv' : ∀ c ∈ spotsOf Γ K (i₀ + 1), t (.live c) ≠ true) :
    Tracks Γ K Θ G (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length))
      (allocEff st.S.flat j (u.shape.at st.S.flat.P.length)) ((creating Γ K G i₀ u).tick t) := by
  have hsl : (u.shape.at st.S.flat.P.length).length = u.shape.length := by simp [UnitShape.at]
  have hshape : ∀ q : Nat, ((u.shape.at st.S.flat.P.length).toShape[q]?).bind (fun e : Option Nat × Option Nat × Nat => e.1) =
      ((u.shape[q]?).bind fun e : Option Nat × Nat => e.1).map (st.S.flat.P.length + ·) := by
    intro q; simp only [LocalShape.toShape, UnitShape.at, List.getElem?_map]; cases u.shape[q]? <;> rfl
  have hroots : Decls.rootsOf u.shape = [0] := by
    rw [← Alloc.rootIdx_eq hst]
    simp only [Decls.rootsOf, rootIdx, Alloc.length_toShape, hsl]
    refine List.filter_congr fun q _ => ?_
    rw [hshape]; cases (u.shape[q]?).bind (fun e : Option Nat × Nat => e.1) <;> rfl
  have hpos : 0 < u.shape.length := hsl ▸ Alloc.len_pos hst
  have hw' := Alloc.wf3 hst hp.wf
  have hPl : (allocP st.S.flat j (u.shape.at st.S.flat.P.length)).length = st.S.flat.P.length + u.shape.length := by rw [Alloc.allocP_len, hsl]
  have huow : st.S.flat.Usable j := hst.ownerUsable
  generalize hs' : allocEff st.S.flat j (u.shape.at st.S.flat.P.length) = s' at *
  have hP : s'.P = allocP st.S.flat j (u.shape.at st.S.flat.P.length) := by rw [← hs']; rfl
  have hA : s'.A = st.S.flat.A ++ [⟨.modify, none, footprint s'.P st.S.flat.P.length, .place j, true⟩] := by
    rw [← hs', Alloc.allocEff_A hst]; rfl
  have hu : ∀ {q}, s'.Usable q ↔ (q < st.S.flat.P.length ∧ st.S.flat.Usable q) ∨ (st.S.flat.P.length ≤ q ∧ q < st.S.flat.P.length + u.shape.length) := by
    intro q
    constructor
    · intro h
      have := h.lt; rw [hP, hPl] at this
      by_cases hq : q < st.S.flat.P.length
      · exact .inl ⟨hq, Alloc.usable_back hp.wf (hs' ▸ h) hq⟩
      · exact .inr ⟨Nat.not_lt.1 hq, this⟩
    · rw [← hs']
      rintro (⟨-, h⟩ | ⟨h₁, h₂⟩)
      · exact Alloc.usable_old h
      · exact Alloc.usable_new huow h₁ (hsl.symm ▸ h₂)
  have hvp : ∀ q r, q.site = i₀ + 1 → ρ.plc Γ K q = some r → ¬ st.S.flat.Usable r := fun q r hq h hu => by
    have := Naming.plc_some.1 h
    refine hv' q ?_ ((hp.roles.live (Naming.plc_store h)).2 ⟨r, h, hu⟩)
    simp only [spotsOf, List.mem_map, List.mem_range]
    exact ⟨q.ix, hq ▸ this.2.1, by cases q; simp only at hq this ⊢; rw [hq, this.1]⟩
  have hspot : ∀ {q r}, (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)).plc Γ K q = some r ↔
      (q.site ≠ i₀ + 1 ∧ ρ.plc Γ K q = some r) ∨ (∃ n < u.shape.length, q = ⟨i₀ + 1, n, false⟩ ∧ r = st.S.flat.P.length + n) := by
    intro q r
    by_cases hq : q.site = i₀ + 1
    · rw [Naming.plc_some, hq, hsh]
      simp only [Naming.renewed, ite_true, ne_eq, not_true, false_and, false_or, Option.some.injEq]
      constructor
      · rintro ⟨h₁, h₂, _, rfl, rfl⟩; exact ⟨q.ix, h₂, by cases q; simp only at hq h₁ ⊢; rw [hq, h₁], rfl⟩
      · rintro ⟨n, h₁, rfl, rfl⟩; exact ⟨rfl, h₁, _, rfl, rfl⟩
    · rw [Naming.renewed_plc hq]
      constructor
      · exact fun h => .inl ⟨hq, h⟩
      · rintro (⟨-, h⟩ | ⟨n, -, rfl, -⟩)
        · exact h
        · exact absurd rfl hq
  have hold : ∀ {q r}, ρ.plc Γ K q = some r → r < st.S.flat.P.length := fun h => by
    obtain ⟨-, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
    have := (hp.names.laid _ _ hb).le; omega
  have hpar : ∀ {q}, q < st.S.flat.P.length → parentOf s'.P q = parentOf st.S.flat.P q := fun h => by rw [hP]; exact Alloc.parentOf_lt h
  have hparn : ∀ {n}, n < u.shape.length → parentOf s'.P (st.S.flat.P.length + n) = ((u.shape[n]?).bind (·.1)).map (st.S.flat.P.length + ·) := fun h => by
    rw [hP, Alloc.parentOf_new (hsl.symm ▸ h), hshape]
  have hparg : ∀ {q r}, st.S.flat.P.length ≤ q → parentOf s'.P q = some r → st.S.flat.P.length ≤ r := fun h h' => by
    rw [hP] at h'; exact (Alloc.parentOf_ge hst.shapeOK h h').1
  have hroot : ∀ {n}, n < u.shape.length → partOf s'.P (st.S.flat.P.length + n) st.S.flat.P.length := fun {n} h => by
    have hlt : st.S.flat.P.length + n < s'.P.length := by rw [hP, hPl]; omega
    obtain ⟨r, h₁, h₂⟩ := exists_rootPlace hw' _ _ (Nat.lt_succ_self _) hlt
    have hr : st.S.flat.P.length ≤ r := by
      rcases h₂.2 with rfl | h₂
      · omega
      · rw [hP] at h₂; exact Alloc.chain_ge hst.shapeOK _ _ (Nat.lt_succ_self _) (Nat.le_add_right _ _) r h₂
    rw [hP] at h₁
    rw [Alloc.root_unique_new hst hr h₁] at h₂; exact h₂
  have hget : ∀ {q}, q < st.S.flat.P.length → s'.P[q]? = st.S.flat.P[q]? := fun h => by rw [hP]; exact Alloc.allocP_lt h
  have hgetn : ∀ {n}, n < u.shape.length → ∃ pl, s'.P[st.S.flat.P.length + n]? = some pl ∧ pl.owner = .place j := fun h => by
    rw [hP]; exact ⟨_, Alloc.allocP_new (hsl.symm ▸ h), rfl⟩
  have hlaid : ∀ {s b}, (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)).base s = some b →
      (s ≠ i₀ + 1 ∧ ρ.base s = some b ∧ b + (Γ.shape K s).length ≤ st.S.flat.P.length) ∨ (s = i₀ + 1 ∧ b = st.S.flat.P.length) := fun {s b} h => by
    simp only [Naming.renewed] at h
    split at h
    · rename_i e; cases h; exact .inr ⟨e, rfl⟩
    · rename_i e; exact .inl ⟨e, h, (hp.names.laid _ _ h).le⟩
  have hpartn : ∀ {q r}, q < st.S.flat.P.length → (partOf s'.P q r ↔ partOf st.S.flat.P q r) := fun h => by rw [hP]; exact Alloc.partOf_old h
  have hfpo : ∀ {q l}, q < st.S.flat.P.length → (l ∈ footprint s'.P q ↔ l ∈ footprint st.S.flat.P q) := fun h => by
    rw [hP]; exact Alloc.footprint_old hst.shapeOK h _
  obtain ⟨h₁, h₂, h₃⟩ := renewed_auts (b := some st.S.flat.P.length) (s' := s')
    (ys := [⟨.modify, none, footprint s'.P st.S.flat.P.length, .place j, true⟩]) hp hi hn hA hv
  have hnames : Names Γ K Θ G (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)) s' := {
    laid := fun s b h => by
      rcases hlaid h with ⟨-, h, hle⟩ | ⟨rfl, rfl⟩
      · have := hp.names.laid s b h
        refine ⟨by rw [hP, hPl]; omega, fun q hq => by rw [hpar (by omega)]; exact this.parent q hq, fun r x hr h₁ h₂ => ?_, fun r x hr => ?_⟩
        · by_cases hrl : r < st.S.flat.P.length
          · rw [hpar hrl] at hr; exact this.closed r x hr h₁ h₂
          · have := hparg (Nat.not_lt.1 hrl) hr; omega
        · unfold parentOf at hr
          obtain ⟨pl, e₁, e₂⟩ := Option.bind_eq_some_iff.1 hr
          exact (hw'.places r pl x e₁ e₂).choose_spec.2.1
      · refine ⟨by rw [hP, hPl, hsh]; omega, fun q hq => by rw [hsh] at hq ⊢; exact hparn hq, fun r x hr h₁ h₂ => ?_, fun r x hr => ?_⟩
        · unfold parentOf at hr
          obtain ⟨pl, e₁, e₂⟩ := Option.bind_eq_some_iff.1 hr
          have := lt_of_getElem? e₁
          have hlt := (hw'.places r pl x e₁ e₂).choose_spec.2.1
          rw [hP, hPl] at this; rw [hsh]; omega
        · unfold parentOf at hr
          obtain ⟨pl, e₁, e₂⟩ := Option.bind_eq_some_iff.1 hr
          exact (hw'.places r pl x e₁ e₂).choose_spec.2.1
    apart := fun s r b c h h' hne => by
      rcases hlaid h with ⟨-, h, hle⟩ | ⟨rfl, rfl⟩ <;> rcases hlaid h' with ⟨-, h', hle'⟩ | ⟨rfl, rfl⟩
      · exact hp.names.apart _ _ _ _ h h' hne
      · exact .inl hle
      · exact .inr hle'
      · exact absurd rfl hne
    autIn := h₁, autInj := h₂, auts := h₃
    plcs := fun q h => by
      rcases hu.1 h with ⟨-, h⟩ | ⟨h₁, h₂⟩
      · obtain ⟨c, hc⟩ := hp.names.plcs q h
        exact ⟨c, hspot.2 (.inl ⟨fun e => hvp c q e hc h, hc⟩)⟩
      · exact ⟨⟨i₀ + 1, q - st.S.flat.P.length, false⟩, hspot.2 (.inr ⟨_, by omega, rfl, by omega⟩)⟩
    pinIn := fun m o h => by rw [show s'.pins = st.S.flat.pins by rw [← hs']; rfl]; exact hp.names.pinIn m o h
    pinInj := hp.names.pinInj
    pins := fun o z h h' => by
      rw [show s'.pins = st.S.flat.pins by rw [← hs']; rfl] at h
      obtain ⟨g₁, g₂, g₃⟩ := hp.names.pins o z h h'
      refine ⟨g₁, ?_, hu.2 (.inl ⟨g₃.lt, g₃⟩)⟩
      rw [g₂]
      unfold footprint
      have hnil : ((List.range u.shape.length).map (st.S.flat.P.length + ·)).filter
          (fun l => decide (isLeaf s'.P l ∧ partOf s'.P l z.place)) = [] := List.filter_eq_nil_iff.2 fun l hl => ?_
      · rw [show s'.P.length = st.S.flat.P.length + u.shape.length by rw [hP, hPl], List.range_add, List.filter_append, hnil,
          List.append_nil]
        refine List.filter_congr fun l hl => ?_
        have hl := List.mem_range.1 hl
        refine decide_eq_decide.2 ?_
        rw [hP]; exact and_congr (Alloc.isLeaf_old hst.shapeOK hl).symm (Alloc.partOf_old hl).symm
      · obtain ⟨n, -, rfl⟩ := List.mem_map.1 hl
        simp only [decide_eq_true_eq, not_and]
        rintro - ⟨-, h | h⟩
        · have := g₃.lt; omega
        · rw [hP] at h
          have := Alloc.chain_ge hst.shapeOK _ _ (Nat.lt_succ_self _) (Nat.le_add_right _ _) _ h
          have := g₃.lt; omega
    unit := fun m b h => by
      rcases hlaid h with ⟨-, h, hle⟩ | ⟨e, rfl⟩
      · obtain ⟨g₁, g₂, o, g₃⟩ := hp.names.unit m b h
        exact ⟨g₁, fun q hq => (hpartn (by omega)).2 (g₂ q hq), o, fun q hq => by rw [hget (by omega)]; exact g₃ q hq⟩
      · cases Nat.succ.inj e
        rw [hsh]; exact ⟨hpos, fun q hq => hroot hq, j, fun q hq => hgetn hq⟩
    entry := fun b h q hq huq => by
      rcases hlaid h with ⟨-, h, hle⟩ | ⟨e, -⟩
      · rcases hu.1 huq with ⟨-, huq⟩ | ⟨h₁, -⟩
        · rw [hget (by omega), show s'.top = st.S.flat.top by rw [← hs']; rfl]; exact hp.names.entry b h q hq huq
        · omega
      · cases e
    kinds := fun q r h => by
      rcases hspot.1 h with ⟨-, h⟩ | ⟨n, hn, rfl, rfl⟩
      · exact hp.names.kinds q r h
      · exact hkd n hn }
  refine ⟨hnames, fun f hf => ?_⟩
  have hD : ∀ {q}, q < st.S.flat.P.length → s'.D q = st.S.flat.D q := fun h => by
    rw [← hs']; exact ite_eq_right (Nat.not_le.2 h)
  have hDn : ∀ {q}, st.S.flat.P.length ≤ q → s'.D q = [] := fun h => by rw [← hs']; exact ite_eq_left h
  have hI : ∀ {q}, q < st.S.flat.P.length → s'.I q = st.S.flat.I q := fun h => by
    rw [← hs']; exact ite_eq_right (Nat.not_le.2 h)
  have hIn : ∀ {q}, st.S.flat.P.length ≤ q → s'.I q = .uninit := fun h => by rw [← hs']; exact ite_eq_left h
  have hLf : ∀ {q}, q < st.S.flat.P.length → (isLeaf s'.P q ↔ isLeaf st.S.flat.P q) := fun h => by
    rw [hP]; exact Alloc.isLeaf_old hst.shapeOK h
  have htick : (creating Γ K G i₀ u).tick t f = true ↔ (t f = true ∧ renewed (i₀ + 1) f = false) ∨
      (∃ n < u.shape.length, f = .live ⟨i₀ + 1, n, false⟩ ∨ (f = .ini ⟨i₀ + 1, n, false⟩ .uninit ∧ (Γ.kids K ⟨i₀ + 1, n, false⟩).isEmpty = true)) ∨
      f = .own i₀ p ∨ f = .act ⟨i₀ + 1, 0, false⟩ ∨ f = .excl ⟨i₀ + 1, 0, false⟩ ∨ f = .held ⟨i₀ + 1, 0, false⟩ p ∨
      ∃ l ∈ Γ.leaves K ⟨i₀ + 1, 0, false⟩, f = .foot ⟨i₀ + 1, 0, false⟩ l := by
    have hk : f.key = none := by cases f <;> first | rfl | exact hf.elim
    unfold creating
    rw [Eff.tick_also]
    simp only [Eff.also, gains_nil, false_or, gains_append, Query.true_when, Query.true_and, Query.true_tt, and_true, rebinds, hk,
      Option.any_none]
    refine or_congr Iff.rfl ?_
    rw [or_iff_right (by
      simp only [gains_flatMap]
      rintro ⟨x, hx, h⟩
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 (lasts_sub hx)
      exact gains_nil h)]
    simp only [gains_flatMap, gains_map, gains_cons, gains_nil, or_false, Query.true_when, hr.place, hroots, List.zipIdx_cons,
      List.zipIdx_nil, List.mem_singleton, exists_eq_left, Query.true_tt, and_true]
    simp only [gains_append, gains_map, gains_cons, gains_nil, or_false, hr.place, Query.true_tt, and_true]
    constructor
    · rintro (((⟨q, hq, rfl | ⟨rfl, h⟩⟩ | ⟨h, -, rfl, rfl⟩) | ((((rfl | rfl) | ⟨h, -, rfl, rfl⟩) | ⟨c, -, rfl, -⟩) | ⟨l, hl, rfl⟩)) | ⟨x, -, rfl | rfl | ⟨rfl, -⟩⟩)
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
        exact .inl ⟨n, hsh ▸ List.mem_range.1 hn, .inl rfl⟩
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hq
        exact .inl ⟨n, hsh ▸ List.mem_range.1 hn, .inr ⟨rfl, h⟩⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inr (.inr (.inl rfl))))
      · exact hf.elim
      · exact .inr (.inr (.inr (.inr (.inr ⟨l, hl, rfl⟩))))
      all_goals exact hf.elim
    · have hps := Naming.plc_store hr.plc
      have hq : ∀ {n}, n < u.shape.length → (⟨i₀ + 1, n, false⟩ : Ref) ∈ spotsOf Γ K (i₀ + 1) := fun h =>
        List.mem_map.2 ⟨_, List.mem_range.2 (hsh ▸ h), rfl⟩
      rintro (⟨n, hn, rfl | ⟨rfl, h⟩⟩ | rfl | rfl | rfl | rfl | ⟨l, hl, rfl⟩)
      · exact .inl (.inl (.inl ⟨_, hq hn, .inl rfl⟩))
      · exact .inl (.inl (.inl ⟨_, hq hn, .inr ⟨rfl, h⟩⟩))
      · exact .inl (.inl (.inr ⟨p, hps, rfl, rfl⟩))
      · exact .inl (.inr (.inl (.inl (.inl (.inl rfl)))))
      · exact .inl (.inr (.inl (.inl (.inl (.inr rfl)))))
      · exact .inl (.inr (.inl (.inl (.inr ⟨p, hps, rfl, rfl⟩))))
      · exact .inl (.inr (.inr ⟨l, hl, rfl⟩))
  have hroot0 : (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)).plc Γ K ⟨i₀ + 1, 0, false⟩ = some st.S.flat.P.length :=
    hspot.2 (.inr ⟨0, hpos, rfl, rfl⟩)
  have hpsite : p.site ≠ i₀ + 1 := fun e => hvp _ _ e hr.plc huow
  have hplc : ∀ {q r}, r < st.S.flat.P.length → ((ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)).plc Γ K q = some r ↔
      q.site ≠ i₀ + 1 ∧ ρ.plc Γ K q = some r) := fun {q r} h => by
    rw [hspot]; exact or_iff_left fun ⟨n, _, _, e⟩ => by omega
  rw [htick, hp.roles f hf]
  have auth : ∀ {c Q'}, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)) st.S.flat.top = some (c, Q') → ∀ {R : Prop},
      (R ↔ c = ⟨i₀ + 1, 0, false⟩ ∧ Q' ⟨.modify, none, footprint s'.P st.S.flat.P.length, .place j, true⟩) →
      ((Means Γ K ρ st.S.flat f ∧ renewed (i₀ + 1) f = false ∨ R) ↔ Means Γ K (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)) s' f) := by
    intro c Q' h R hR
    refine (or_congr Iff.rfl (hR.trans ⟨fun ⟨h₁, h₂⟩ => ⟨0, _, rfl, rfl, h₁, h₂⟩, ?_⟩)).trans (renewed_means hp (b := some st.S.flat.P.length)
      (s' := s') (ys := [⟨.modify, none, footprint s'.P st.S.flat.P.length, .place j, true⟩]) (fun r h => by cases h; exact Nat.le_refl _) hvp hA
      (by rw [← hs']; rfl) h).symm
    rintro ⟨k, y, g₁, -, g₂, g₃⟩
    have : k = 0 := by have := lt_of_getElem? g₁; simp at this; exact this
    subst this; cases g₁; exact ⟨g₂, g₃⟩
  cases f with
  | act c => exact auth rfl (by simp)
  | excl c => exact auth rfl (by simp)
  | framed c => exact auth rfl (by simp)
  | org c d => exact auth rfl (by simp)
  | held c q =>
    refine auth rfl ?_
    simp only [reduceCtorEq, false_and, or_self, and_false, exists_false, false_or, Atom.held.injEq, or_false, Holder.place.injEq]
    refine and_congr_right fun _ => ⟨fun e => ⟨j, (hplc huow.lt).2 ⟨e ▸ hpsite, e ▸ hr.plc⟩, rfl⟩, fun ⟨r, h₁, h₂⟩ => ?_⟩
    subst h₂; exact hp.names.plcInj ((hplc huow.lt).1 h₁).2 hr.plc
  | foot c l =>
    refine auth rfl ?_
    simp only [reduceCtorEq, false_and, or_self, and_false, exists_false, false_or, Atom.foot.injEq]
    constructor
    · rintro ⟨l', h, rfl, rfl⟩
      obtain ⟨r, h₁, h₂⟩ := hnames.leaf_of hroot0 h
      exact ⟨rfl, r, h₁, h₂⟩
    · rintro ⟨rfl, r, h₁, h₂⟩
      obtain ⟨l', h₃, h₄⟩ := (hnames.footprint hroot0).1 h₂
      exact ⟨l, hnames.plcInj h₁ h₄ ▸ h₃, rfl, rfl⟩
  | live q =>
    simp only [reduceCtorEq, false_and, or_self, and_false, exists_false, Atom.live.injEq, or_false, renewed, decide_eq_false_iff_not]
    simp only [Means]
    constructor
    · rintro (⟨⟨r, h₁, h₂⟩, h₃⟩ | ⟨n, hn, rfl⟩)
      · exact ⟨r, hspot.2 (.inl ⟨h₃, h₁⟩), hu.2 (.inl ⟨h₂.lt, h₂⟩)⟩
      · exact ⟨_, hspot.2 (.inr ⟨n, hn, rfl, rfl⟩), hu.2 (.inr ⟨by omega, by omega⟩)⟩
    · rintro ⟨r, h₁, h₂⟩
      rcases hspot.1 h₁ with ⟨h₃, h₁⟩ | ⟨n, hn, rfl, rfl⟩
      · rcases hu.1 h₂ with ⟨-, h₂⟩ | ⟨h₂, -⟩
        · exact .inl ⟨⟨r, h₁, h₂⟩, h₃⟩
        · have := hold h₁; omega
      · exact .inr ⟨n, hn, rfl⟩
  | ini q x =>
    simp only [reduceCtorEq, or_self, and_false, exists_false, false_or, Atom.ini.injEq, or_false, renewed, decide_eq_false_iff_not]
    simp only [Means]
    constructor
    · rintro (⟨⟨r, h₁, h₂, h₃, h₄⟩, h₅⟩ | ⟨n, hn, ⟨rfl, rfl⟩, h⟩)
      · exact ⟨r, hspot.2 (.inl ⟨h₅, h₁⟩), (hLf h₃.lt).2 h₂, hu.2 (.inl ⟨h₃.lt, h₃⟩), by rw [hI h₃.lt]; exact h₄⟩
      · have h₁ := hspot.2 (.inr ⟨n, hn, rfl, rfl⟩)
        exact ⟨_, h₁, (hnames.leaf h₁).2 h, hu.2 (.inr ⟨by omega, by omega⟩), hIn (by omega)⟩
    · rintro ⟨r, h₁, h₂, h₃, h₄⟩
      rcases hspot.1 h₁ with ⟨h₅, h₁'⟩ | ⟨n, hn, rfl, rfl⟩
      · have hlt := hold h₁'
        rcases hu.1 h₃ with ⟨-, h₃⟩ | ⟨h₃, -⟩
        · exact .inl ⟨⟨r, h₁', (hLf hlt).1 h₂, h₃, by rw [← hI hlt]; exact h₄⟩, h₅⟩
        · omega
      · rw [hIn (by omega)] at h₄
        exact .inr ⟨n, hn, ⟨rfl, h₄.symm⟩, (hnames.leaf h₁).1 h₂⟩
  | dep q c =>
    simp only [reduceCtorEq, false_and, or_self, and_false, exists_false, or_false, renewed, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    simp only [Means]
    constructor
    · rintro ⟨⟨r, k, h₁, h₂, h₃, h₄⟩, h₅, h₆⟩
      exact ⟨r, k, hspot.2 (.inl ⟨h₅, h₁⟩), hu.2 (.inl ⟨h₂.lt, h₂⟩), by rw [Naming.renewed_aut h₆]; exact h₃, by rw [hD h₂.lt]; exact h₄⟩
    · rintro ⟨r, k, h₁, h₂, h₃, h₄⟩
      rcases hu.1 h₂ with ⟨hlt, h₂⟩ | ⟨hle, -⟩
      · rw [hD hlt] at h₄
        have hc : c.site ≠ i₀ + 1 := fun hc => by
          obtain ⟨-, -, rfl⟩ := Naming.renewed_site hc h₃
          obtain ⟨y, hy, -⟩ := hp.i3 r h₂ _ h₄
          have := lt_of_getElem? hy; omega
        rw [Naming.renewed_aut hc] at h₃
        obtain ⟨h₅, h₁⟩ := (hplc hlt).1 h₁
        exact ⟨⟨r, k, h₁, h₂, h₃, h₄⟩, h₅, hc⟩
      · rw [hDn hle] at h₄; cases h₄
  | own m q =>
    simp only [reduceCtorEq, false_and, or_self, and_false, exists_false, false_or, Atom.own.injEq, or_false, renewed, Bool.or_eq_false_iff,
      decide_eq_false_iff_not]
    simp only [Means]
    constructor
    · rintro (⟨⟨r, pl, r', h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇⟩ | ⟨rfl, rfl⟩)
      · exact ⟨r, pl, r', by simp only [Naming.renewed]; rw [ite_eq_right h₆]; exact h₁, hu.2 (.inl ⟨h₂.lt, h₂⟩),
          by rw [hget h₂.lt]; exact h₃, hspot.2 (.inl ⟨h₇, h₄⟩), h₅⟩
      · obtain ⟨pl, h₁, h₂⟩ := hgetn hpos
        exact ⟨_, pl, j, by simp [Naming.renewed], hu.2 (.inr ⟨Nat.le_refl _, by omega⟩), h₁, (hplc huow.lt).2 ⟨hpsite, hr.plc⟩, h₂⟩
    · rintro ⟨r, pl, r', h₁, h₂, h₃, h₄, h₅⟩
      rcases hlaid h₁ with ⟨h₆, h₁, hle⟩ | ⟨e, rfl⟩
      · have hlt : r < st.S.flat.P.length := by have := (hp.names.unit m r h₁).1; omega
        have h₂ : st.S.flat.Usable r := by rcases hu.1 h₂ with ⟨-, h⟩ | ⟨h, -⟩
                                           · exact h
                                           · omega
        rw [hget hlt] at h₃
        have hlt' := hp.wf.owners.2.1 r pl r' h₃ h₅
        obtain ⟨h₇, h₄⟩ := (hplc hlt').1 h₄
        exact .inl ⟨⟨r, pl, r', h₁, h₂, h₃, h₄, h₅⟩, h₆, h₇⟩
      · obtain ⟨pl', h₆, h₇⟩ := hgetn hpos
        rw [Nat.add_zero, h₃] at h₆; cases h₆
        rw [h₅] at h₇; cases h₇
        exact .inr ⟨by omega, hp.names.plcInj ((hplc huow.lt).1 h₄).2 hr.plc⟩
  | pinned m q =>
    simp only [reduceCtorEq, false_and, or_self, and_false, exists_false, or_false, renewed, Bool.or_eq_false_iff, decide_eq_false_iff_not]
    simp only [Means, show s'.pins = st.S.flat.pins by rw [← hs']; rfl]
    constructor
    · rintro ⟨⟨o, z, r, h₁, h₂, h₃, h₄, h₅⟩, h₆, -⟩
      exact ⟨o, z, r, h₁, h₂, h₃, hspot.2 (.inl ⟨h₆, h₄⟩), h₅⟩
    · rintro ⟨o, z, r, h₁, h₂, h₃, h₄, h₅⟩
      have hlt := (hp.names.pins o z h₂ h₃).2.2.lt
      rw [h₅] at hlt
      obtain ⟨h₆, h₄⟩ := (hplc hlt).1 h₄
      exact ⟨⟨o, z, r, h₁, h₂, h₃, h₄, h₅⟩, h₆, fun e => hpn ((show m = i₀ by omega) ▸ (hp.names.pinIn _ _ h₁).1)⟩
  | _ => exact hf.elim

/-! ## O4 (S1 §63) -/

omit hp in
/-- The correspondence of an O4 between named places is that of their names. -/
theorem Names.corr {s : S3} (hn : Names Γ K Θ G ρ s) {p p' h : Ref} {j j' r q : Nat} (hp : ρ.plc Γ K p = some j) (hp' : ρ.plc Γ K p' = some j')
    (hh : ρ.plc Γ K h = some r) (hpart : Γ.Part K h p) :
    Access.corr s.P j j' r = some q ↔ ∃ h', Γ.corr K p p' h = some h' ∧ ρ.plc Γ K h' = some q := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 hp
  obtain ⟨h₁', h₂', c, hc, rfl⟩ := Naming.plc_some.1 hp'
  obtain ⟨g₁, g₂, d, hd, rfl⟩ := Naming.plc_some.1 hh
  have hs : p.site = h.site := by have := (Decls.above_eq hpart).2; rw [this]
  rw [← hs, hb] at hd; cases hd
  obtain ⟨e₁, e₂⟩ := (hn.laid _ _ hb).corr_eq (hn.laid _ _ hc) rfl h₂ rfl h₂' _ h (Nat.lt_succ_self _) hs.symm (g₁.trans h₁.symm) (hs ▸ g₂)
  rw [e₁, Option.map_eq_some_iff]
  refine exists_congr fun h' => and_congr_right fun he => ?_
  obtain ⟨k₁, k₂, k₃⟩ := e₂ h' he
  rw [Naming.plc_some, k₁]
  constructor
  · rintro rfl; exact ⟨k₂.trans h₁', k₃, c, hc, rfl⟩
  · rintro ⟨-, -, c', hc', e⟩; rw [hc] at hc'; cases hc'; exact e.symm

/-- **O4** (S1 §63), between two places of the same shape, without a common leaf, whose destination does not die with the source. -/
theorem follows_transfer {d : Opd} {a' p' : Ref} {i' j' : Nat} (hr : Resolves Γ K ρ env t o a p i j) (hr' : Resolves Γ K ρ env t d a' p' i' j')
    (hus : st.S.flat.Usable j) (hud : st.S.flat.Usable j') (hsh : SameShape st.S.flat.P j j') (hdis : ¬ overlap st.S.flat.P j j')
    (haf : (transferEff st.S.flat j j').Usable j') :
    Tracks Γ K Θ G ρ (transferEff st.S.flat j j') ((transferring Γ K G o d).tick t) := by
  have hu : ∀ {q}, (transferEff st.S.flat j j').Usable q ↔ st.S.flat.Usable q :=
    ⟨transfer_usable_back hp.wf hus, transfer_usable_fwd hp.wf haf⟩
  have hpar : ∀ q, parentOf (transferEff st.S.flat j j').P q = parentOf st.S.flat.P q := fun q => by rw [transfer_parentOf]
  have hown : ∀ {q : Nat} {pl : Place}, (transferEff st.S.flat j j').P[q]? = some pl ↔ ∃ pl₀, st.S.flat.P[q]? = some pl₀ ∧
      pl = if heldIn st.S.flat.P j pl₀.owner then { pl₀ with owner := mvTo st.S.flat.P j j' pl₀.owner } else pl₀ := fun {q pl} => by
    rw [transfer_P_get, Option.map_eq_some_iff]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hnodd : ∀ {q}, partOf st.S.flat.P q j → ¬ partOf st.S.flat.P q j' := fun {q} h₁ h₂ => by
    obtain ⟨l, hl⟩ := footprint_ne (P := st.S.flat.P) hp.names_order _ _ (Nat.le_refl _) h₁.1
    obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hl
    exact hdis ⟨l, mem_footprint.2 ⟨g₁, g₂, SyncInitAux.partOf_trans hp.wf g₃ h₁⟩, mem_footprint.2 ⟨g₁, g₂, SyncInitAux.partOf_trans hp.wf g₃ h₂⟩⟩
  -- a corresponding place exists for each part, and is a part of the destination
  have hcorr : ∀ {r}, partOf st.S.flat.P r j → ∃ q, Access.corr st.S.flat.P j j' r = some q := fun {r} h => by
    have := hsh.1 r (List.mem_range.2 h.1) h
    cases hc : Access.corr st.S.flat.P j j' r with
    | none => rw [hc] at this; exact this.elim
    | some q => exact ⟨q, rfl⟩
  have hpart' : ∀ {h h' : Ref}, Γ.corr K p p' h = some h' → Γ.Part K h p → ∀ {r}, ρ.plc Γ K h = some r → ∃ q, ρ.plc Γ K h' = some q ∧ partOf st.S.flat.P q j' := by
    intro h h' hc hpt r hr₀
    obtain ⟨q, hq⟩ := hcorr ((hp.names.part' hr₀ hr.plc).2 hpt)
    obtain ⟨h'', e, hq'⟩ := (hp.names.corr hr.plc hr'.plc hr₀ hpt).1 hq
    rw [hc] at e; cases e
    exact ⟨q, hq', corr_partOf hp.wf hud.lt _ _ _ (Nat.lt_succ_self _) hq⟩
  -- the queries of the announced effect
  have hout : ∀ h, (Query.ex (Γ.above K h) fun p => onPlace o p).True t ↔ Γ.Part K h p := fun h => by
    simp only [Query.true_ex, hr.place]
    exact ⟨fun ⟨q, hq, e⟩ => e ▸ hq, fun hq => ⟨p, hq, rfl⟩⟩
  have hto : ∀ h h', (Query.ex (pairs Γ K) fun t => if goes Γ K t.1 t.2 h h' then Query.and (onPlace o t.1) (onPlace d t.2) else .ff).True t ↔
      Γ.Part K h p ∧ Γ.corr K p p' h = some h' := fun h h' => by
    simp only [Query.true_ex, Query.true_ite, Query.true_and, hr.place, hr'.place, Query.true_ff, pairs, List.mem_flatMap, List.mem_map, goes,
      Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨x, -, hx⟩
      split at hx
      · rename_i hg; obtain ⟨rfl, rfl⟩ := hx; exact hg
      · exact hx.elim
    · rintro ⟨h₁, h₂⟩
      exact ⟨(p, p'), ⟨p, Naming.plc_store hr.plc, p', Naming.plc_store hr'.plc, rfl⟩, by rw [ite_eq_left ⟨h₁, h₂⟩]; exact ⟨rfl, rfl⟩⟩
  -- where a holder or an owner goes
  have move : ∀ {x : Holder} {q : Ref} {r : Nat}, ρ.plc Γ K q = some r → (∀ z, x = .place z → ∃ h, ρ.plc Γ K h = some z) →
      ((if heldIn st.S.flat.P j x then mvTo st.S.flat.P j j' x else x) = .place r ↔
        (x = .place r ∧ ¬ Γ.Part K q p) ∨ ∃ h z, ρ.plc Γ K h = some z ∧ x = .place z ∧ Γ.Part K h p ∧ Γ.corr K p p' h = some q) := by
    intro x q r hq hx
    cases x with
    | frame f => simp [heldIn]
    | place z =>
      obtain ⟨h, hh⟩ := hx z rfl
      by_cases hz : partOf st.S.flat.P z j
      · have hpt := (hp.names.part' hh hr.plc).1 hz
        obtain ⟨z', hz'⟩ := hcorr hz
        rw [ite_eq_left (show heldIn st.S.flat.P j (.place z) from hz)]
        simp only [mvTo, hz', Option.getD_some, Holder.place.injEq]
        constructor
        · rintro rfl
          obtain ⟨h', e₁, e₂⟩ := (hp.names.corr hr.plc hr'.plc hh hpt).1 hz'
          exact .inr ⟨h, z, hh, rfl, hpt, hp.names.plcInj hq e₂ ▸ e₁⟩
        · rintro (⟨rfl, hn⟩ | ⟨h', z₂, h₁, rfl, h₂, h₃⟩)
          · exact absurd ((hp.names.part' hq hr.plc).1 hz) hn
          · cases hp.names.plcInj hh h₁
            have := (hp.names.corr hr.plc hr'.plc hh hpt).2 ⟨q, h₃, hq⟩
            rw [hz'] at this; cases this; rfl
      · rw [ite_eq_right (show ¬ heldIn st.S.flat.P j (.place z) from hz)]
        constructor
        · intro e; cases e; exact .inl ⟨rfl, fun h => hz ((hp.names.part' hq hr.plc).2 h)⟩
        · rintro (⟨e, -⟩ | ⟨h', z₂, h₁, e, h₂, -⟩)
          · exact e
          · cases e; exact absurd ((hp.names.part' h₁ hr.plc).2 h₂) hz
  -- what the authorities and the places name, with their holders and owners
  have hholder : ∀ {i : Nat} {y : Authority}, st.S.flat.A[i]? = some y → y.active = true → ∀ z, y.holder = .place z → ∃ h, ρ.plc Γ K h = some z :=
    fun hy ya z hz => hp.names.plcs z (by have := hp.wf.holders _ _ hy ya; rw [hz] at this; exact this)
  have howner : ∀ {q : Nat} {pl : Place}, st.S.flat.P[q]? = some pl → st.S.flat.Usable q → ∀ z, pl.owner = .place z → ∃ h, ρ.plc Γ K h = some z := by
    intro q pl hpl hq z hz
    refine hp.names.plcs z ?_
    cases hq with
    | frame h _ h' _ => rw [hpl] at h; cases h; rw [hz] at h'; cases h'
    | place h _ h' hu => rw [hpl] at h; cases h; rw [hz] at h'; cases h'; exact hu
  have hA : ∀ {i : Nat} {y : Authority}, (transferEff st.S.flat j j').A[i]? = some y ↔ ∃ y₀, st.S.flat.A[i]? = some y₀ ∧
      y = if heldIn st.S.flat.P j y₀.holder then { y₀ with holder := mvTo st.S.flat.P j j' y₀.holder } else y₀ := fun {i y} => by
    rw [transfer_A_get, Option.map_eq_some_iff]; exact exists_congr fun _ => and_congr_right fun _ => eq_comm
  have hact : ∀ {i}, (transferEff st.S.flat j j').Active i ↔ st.S.flat.Active i := fun {i} => by
    constructor
    · rintro ⟨y, h, ya⟩
      obtain ⟨y₀, h₀, rfl⟩ := hA.1 h
      exact ⟨y₀, h₀, by split at ya <;> exact ya⟩
    · rintro ⟨y, h, ya⟩
      exact ⟨_, hA.2 ⟨y, h, rfl⟩, by split <;> exact ya⟩
  refine ⟨?_, hp.roles.tick fun f hf => ?_⟩
  · exact {
      laid := fun s b h => by
        have := hp.names.laid s b h
        exact ⟨by rw [transfer_len]; exact this.le, fun q hq => by rw [hpar]; exact this.parent q hq,
          fun r x hr => this.closed r x (by rw [← hpar]; exact hr), fun r x hr => this.order r x (by rw [← hpar]; exact hr)⟩
      apart := hp.names.apart
      autIn := fun c m h => by have := hp.names.autIn c m h; exact ⟨this.1, by simpa [transferEff] using this.2⟩
      autInj := hp.names.autInj, auts := fun m h => hp.names.auts m (hact.1 h), plcs := fun q h => hp.names.plcs q (hu.1 h)
      pinIn := hp.names.pinIn, pinInj := hp.names.pinInj
      pins := fun o z h h' => by
        obtain ⟨g₁, g₂, g₃⟩ := hp.names.pins o z h h'
        exact ⟨g₁, by rw [transfer_footprint]; exact g₂, hu.2 g₃⟩
      unit := fun m b h => by
        obtain ⟨g₁, g₂, x, g₃⟩ := hp.names.unit m b h
        refine ⟨g₁, fun q hq => (transfer_partOf _ _ _ _ _).2 (g₂ q hq), if partOf st.S.flat.P x j then (Access.corr st.S.flat.P j j' x).getD j' else x, fun q hq => ?_⟩
        obtain ⟨pl, e₁, e₂⟩ := g₃ q hq
        refine ⟨_, hown.2 ⟨pl, e₁, rfl⟩, ?_⟩
        rw [e₂]
        by_cases hx : partOf st.S.flat.P x j
        · rw [ite_eq_left (show heldIn st.S.flat.P j (.place x) from hx), ite_eq_left hx]; rfl
        · rw [ite_eq_right (show ¬ heldIn st.S.flat.P j (.place x) from hx), ite_eq_right hx]; exact e₂
      entry := fun b h q hq huq => by
        obtain ⟨pl, f, e₁, e₂, e₃⟩ := hp.names.entry b h q hq (hu.1 huq)
        exact ⟨pl, f, hown.2 ⟨pl, e₁, by rw [e₂]; rfl⟩, e₂, e₃⟩
      kinds := hp.names.kinds }
  -- the facts on an authority that do not read its holder
  have auth : ∀ {c : Ref} {Q : Authority → Prop}, f.auth Γ K ρ st.S.flat.top = some (c, Q) → (∀ w h, Q { w with holder := h } ↔ Q w) →
      (Means Γ K ρ (transferEff st.S.flat j j') f ↔ Means Γ K ρ st.S.flat f) := by
    intro c Q hc hQ
    rw [means_auth hc, means_auth (s := transferEff st.S.flat j j') hc]
    constructor
    · rintro ⟨m, w, h₁, h₂, h₃, h₄⟩
      obtain ⟨y₀, h₀, rfl⟩ := hA.1 h₂
      split at h₃ <;> rename_i hh
      · rw [ite_eq_left hh] at h₄; exact ⟨m, y₀, h₁, h₀, h₃, (hQ _ _).1 h₄⟩
      · rw [ite_eq_right hh] at h₄; exact ⟨m, y₀, h₁, h₀, h₃, h₄⟩
    · rintro ⟨m, w, h₁, h₂, h₃, h₄⟩
      refine ⟨m, _, h₁, hA.2 ⟨w, h₂, rfl⟩, ?_⟩
      split
      · exact ⟨h₃, (hQ _ _).2 h₄⟩
      · exact ⟨h₃, h₄⟩
  have hgain : ∀ g, g.Role Γ K G → (Gains (transferring Γ K G o d).gain t g ↔
      (∃ c h h', g = .held c h' ∧ t (.held c h) = true ∧ h ∈ store Γ K ∧ Γ.Part K h p ∧ Γ.corr K p p' h = some h') ∨
      (∃ c h h', g = .dep h' c ∧ t (.dep h c) = true ∧ h ∈ store Γ K ∧ Γ.Part K h p ∧ Γ.corr K p p' h = some h') ∨
      (∃ m h h', g = .own m h' ∧ t (.own m h) = true ∧ h ∈ store Γ K ∧ Γ.Part K h p ∧ Γ.corr K p p' h = some h') ∨
      ∃ l, (Γ.kids K l).isEmpty = true ∧ t (.live l) = true ∧ ((g = .ini l .init ∧ Γ.Part K l p') ∨ (g = .ini l .moved ∧ Γ.Part K l p))) := by
    intro g hg
    simp only [transferring, gains_append, gains_flatMap, gains_map, gains_cons, gains_nil, or_false, Query.true_and, Query.true_fact, mem_leaves,
      hr'.covers, hto, hout, Query.true_ex (φ := fun h => Query.and _ _)]
    constructor
    · rintro ((⟨c, hc, (⟨h', hh', rfl, h, hh, h₁, h₂, h₃⟩ | ⟨b, -, rfl, -⟩) | ⟨h', hh', rfl, h, hh, h₁, h₂, h₃⟩⟩ |
        ⟨m, hm, h', hh', rfl, h, hh, h₁, h₂, h₃⟩) | ⟨l, ⟨hl, hl'⟩, ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, -⟩⟩)
      · exact .inl ⟨c, h, h', rfl, h₁, hh, h₂, h₃⟩
      · exact hg.elim
      · exact .inr (.inl ⟨c, h, h', rfl, h₁, hh, h₂, h₃⟩)
      · exact .inr (.inr (.inl ⟨m, h, h', rfl, h₁, hh, h₂, h₃⟩))
      · exact .inr (.inr (.inr ⟨l, hl', h₁, .inl ⟨rfl, h₂⟩⟩))
      · exact .inr (.inr (.inr ⟨l, hl', h₁, .inr ⟨rfl, h₂⟩⟩))
      · exact hg.elim
    · rintro (⟨c, h, h', rfl, h₁, hh, h₂, h₃⟩ | ⟨c, h, h', rfl, h₁, hh, h₂, h₃⟩ | ⟨m, h, h', rfl, h₁, hh, h₂, h₃⟩ | ⟨l, hl', h₁, ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩⟩)
      · exact .inl (.inl ⟨c, hg.1, .inl (.inl ⟨h', hg.2, rfl, h, hh, h₁, h₂, h₃⟩)⟩)
      · exact .inl (.inl ⟨c, hg.1, .inr ⟨h', hg.2, rfl, h, hh, h₁, h₂, h₃⟩⟩)
      · exact .inl (.inr ⟨m, hg.1, h', hg.2, rfl, h, hh, h₁, h₂, h₃⟩)
      · exact .inr ⟨l, ⟨hg, hl'⟩, .inl ⟨rfl, h₁, h₂⟩⟩
      · exact .inr ⟨l, ⟨hg, hl'⟩, .inr (.inl ⟨rfl, h₁, h₂⟩)⟩
  rw [hgain f hf]
  cases f with
  | act c => rw [auth rfl fun _ _ => Iff.rfl]; simp [transferring]
  | excl c => rw [auth rfl fun _ _ => Iff.rfl]; simp [transferring]
  | org c c' => rw [auth rfl fun _ _ => Iff.rfl]; simp [transferring]
  | foot c l => rw [auth rfl fun _ _ => Iff.rfl]; simp [transferring]
  | live q =>
    have : Means Γ K ρ (transferEff st.S.flat j j') (.live q) ↔ Means Γ K ρ st.S.flat (.live q) := by simp only [Means, hu]
    rw [this]; simp [transferring]
  | pinned m q =>
    have : Means Γ K ρ (transferEff st.S.flat j j') (.pinned m q) ↔ Means Γ K ρ st.S.flat (.pinned m q) := Iff.rfl
    rw [this]; simp [transferring]
  | framed c =>
    have : Means Γ K ρ (transferEff st.S.flat j j') (.framed c) ↔ Means Γ K ρ st.S.flat (.framed c) := by
      rw [means_auth (f := .framed c) rfl, means_auth (f := .framed c) rfl]
      constructor
      · rintro ⟨m, w, h₁, h₂, h₃, h₄⟩
        obtain ⟨y₀, h₀, rfl⟩ := hA.1 h₂
        by_cases hh : heldIn st.S.flat.P j y₀.holder
        · rw [ite_eq_left hh] at h₄
          cases hy : y₀.holder with
          | frame f => rw [hy] at hh; exact hh.elim
          | place z => rw [hy] at h₄; cases h₄
        · rw [ite_eq_right hh] at h₃ h₄; exact ⟨m, y₀, h₁, h₀, h₃, h₄⟩
      · rintro ⟨m, w, h₁, h₂, h₃, h₄⟩
        refine ⟨m, _, h₁, hA.2 ⟨w, h₂, rfl⟩, ?_⟩
        rw [ite_eq_right (by rw [h₄]; exact id)]; exact ⟨h₃, h₄⟩
    rw [this]; simp [transferring]
  | held c q =>
    simp only [transferring, Query.true_not, hout, Atom.held.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false]
    have hca := hf.1
    rw [means_auth (f := .held c q) rfl, means_auth (f := .held c q) rfl]
    constructor
    · rintro ⟨m, w, h₁, h₂, h₃, r, h₄, h₅⟩
      obtain ⟨y₀, h₀, rfl⟩ := hA.1 h₂
      have ya : y₀.active = true := by split at h₃ <;> exact h₃
      have := (move h₄ (hholder h₀ ya)).1 (by split at h₅ <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;> exact h₅)
      rcases this with ⟨e, hn⟩ | ⟨h, z, k₁, k₂, k₃, k₄⟩
      · exact .inl ⟨⟨m, y₀, h₁, h₀, ya, r, h₄, e⟩, hn⟩
      · exact .inr ⟨c, h, q, ⟨rfl, rfl⟩, (hp.roles.held hca (Naming.plc_store k₁)).2 ⟨m, y₀, z, h₁, h₀, ya, k₁, k₂⟩, Naming.plc_store k₁, k₃, k₄⟩
    · rintro (⟨⟨m, y₀, h₁, h₀, ya, r, h₄, e⟩, hn⟩ | ⟨_, h, _, ⟨rfl, rfl⟩, h₁, h₂, h₃, h₄⟩)
      · refine ⟨m, _, h₁, hA.2 ⟨y₀, h₀, rfl⟩, by split <;> exact ya, r, h₄, ?_⟩
        have := (move h₄ (hholder h₀ ya)).2 (.inl ⟨e, hn⟩)
        split at this <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;> exact this
      · obtain ⟨m, y₀, z, k₁, k₂, k₃, k₄, k₅⟩ := (hp.roles.held hca h₂).1 h₁
        obtain ⟨r, k₆, -⟩ := hpart' h₄ h₃ k₄
        refine ⟨m, _, k₁, hA.2 ⟨y₀, k₂, rfl⟩, by split <;> exact k₃, r, k₆, ?_⟩
        have := (move k₆ (hholder k₂ k₃)).2 (.inr ⟨h, z, k₄, k₅, h₃, h₄⟩)
        split at this <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;> exact this
  | own m q =>
    simp only [transferring, Query.true_not, hout, Atom.own.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or, or_false]
    simp only [Means]
    constructor
    · rintro ⟨b, pl, r, h₁, h₂, h₃, h₄, h₅⟩
      obtain ⟨pl₀, h₀, rfl⟩ := hown.1 h₃
      have h₂ := hu.1 h₂
      have := (move h₄ (howner h₀ h₂)).1 (by split at h₅ <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;> exact h₅)
      rcases this with ⟨e, hn⟩ | ⟨h, z, k₁, k₂, k₃, k₄⟩
      · exact .inl ⟨⟨b, pl₀, r, h₁, h₂, h₀, h₄, e⟩, hn⟩
      · exact .inr ⟨m, h, q, ⟨rfl, rfl⟩, (hp.roles.own hf.1 (Naming.plc_store k₁)).2 ⟨b, pl₀, z, h₁, h₂, h₀, k₁, k₂⟩, Naming.plc_store k₁, k₃, k₄⟩
    · rintro (⟨⟨b, pl₀, r, h₁, h₂, h₀, h₄, e⟩, hn⟩ | ⟨_, h, _, ⟨rfl, rfl⟩, h₁, h₂, h₃, h₄⟩)
      · refine ⟨b, _, r, h₁, hu.2 h₂, hown.2 ⟨pl₀, h₀, rfl⟩, h₄, ?_⟩
        have := (move h₄ (howner h₀ h₂)).2 (.inl ⟨e, hn⟩)
        split at this <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;> exact this
      · obtain ⟨b, pl₀, z, k₁, k₂, k₃, k₄, k₅⟩ := (hp.roles.own hf.1 h₂).1 h₁
        obtain ⟨r, k₆, -⟩ := hpart' h₄ h₃ k₄
        refine ⟨b, _, r, k₁, hu.2 k₂, hown.2 ⟨pl₀, k₃, rfl⟩, k₆, ?_⟩
        have := (move k₆ (howner k₃ k₂)).2 (.inr ⟨h, z, k₄, k₅, h₃, h₄⟩)
        split at this <;> rename_i hh <;> simp only [hh, ite_true, ite_false] <;> exact this
  | dep q c =>
    simp only [transferring, Query.true_not, hout, Atom.dep.injEq, reduceCtorEq, false_and, and_false, exists_false, false_or, or_false]
    simp only [Means, hu]
    have hD : ∀ {r x}, x ∈ (transferEff st.S.flat j j').D r ↔ ¬ partOf st.S.flat.P r j ∧ (x ∈ st.S.flat.D r ∨
        ∃ z, partOf st.S.flat.P z j ∧ Access.corr st.S.flat.P j j' z = some r ∧ x ∈ st.S.flat.D z) := by
      intro r x
      show x ∈ (if partOf st.S.flat.P r j then [] else st.S.flat.D r ++ movedTo st.S.flat j j' r) ↔ _
      split
      · rename_i h; simp [h]
      · rename_i h
        simp only [List.mem_append, movedTo, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq, h, not_false_eq_true, true_and]
        exact or_congr Iff.rfl (exists_congr fun z => ⟨fun h => ⟨h.1.2.1, h.1.2.2, h.2⟩, fun h => ⟨⟨h.1.1, h.1, h.2.1⟩, h.2.2⟩⟩)
    constructor
    · rintro ⟨r, k, h₁, h₂, h₃, h₄⟩
      obtain ⟨hn, h₄ | ⟨z, k₁, k₂, k₃⟩⟩ := hD.1 h₄
      · exact .inl ⟨⟨r, k, h₁, h₂, h₃, h₄⟩, fun h => hn ((hp.names.part' h₁ hr.plc).2 h)⟩
      · obtain ⟨h, k₄, k₅⟩ := hp.names.part_of hr.plc k₁
        obtain ⟨h', e₁, e₂⟩ := (hp.names.corr hr.plc hr'.plc k₄ k₅).1 k₂
        cases hp.names.plcInj h₁ e₂
        exact .inr ⟨c, h, q, ⟨rfl, rfl⟩, (hp.roles.dep (Naming.plc_store k₄) hf.1).2
          ⟨z, k, k₄, usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) k₁ hus, h₃, k₃⟩, Naming.plc_store k₄, k₅, e₁⟩
    · rintro (⟨⟨r, k, h₁, h₂, h₃, h₄⟩, hn⟩ | ⟨_, h, _, ⟨rfl, rfl⟩, h₁, h₂, h₃, h₄⟩)
      · exact ⟨r, k, h₁, h₂, h₃, hD.2 ⟨fun h => hn ((hp.names.part' h₁ hr.plc).1 h), .inl h₄⟩⟩
      · obtain ⟨z, k, k₁, k₂, k₃, k₄⟩ := (hp.roles.dep h₂ hf.1).1 h₁
        obtain ⟨r, k₅, k₆⟩ := hpart' h₄ h₃ k₁
        exact ⟨r, k, k₅, usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) k₆ hud, k₃, hD.2 ⟨fun h => hnodd h k₆,
          .inr ⟨z, (hp.names.part' k₁ hr.plc).2 h₃, (hp.names.corr hr.plc hr'.plc k₁ h₃).2 ⟨_, h₄, k₅⟩, k₄⟩⟩⟩
  | ini l x =>
    simp only [Atom.ini.injEq, reduceCtorEq, false_and, exists_false, false_or]
    simp only [Means, hu]
    have hlf : ∀ {r}, isLeaf (transferEff st.S.flat j j').P r ↔ isLeaf st.S.flat.P r := fun {r} => by
      unfold isLeaf; rw [transfer_len]; simp only [hpar]
    have hin : ∀ {q : Ref} {m r}, ρ.plc Γ K q = some m → ρ.plc Γ K l = some r → isLeaf st.S.flat.P r → (r ∈ footprint st.S.flat.P m ↔ Γ.Part K l q) :=
      fun h₁ h₂ h₃ => by
        rw [← hp.names.part' h₂ h₁]
        exact ⟨fun h => (mem_footprint.1 h).2.2, fun h => mem_footprint.2 ⟨h.1, h₃, h⟩⟩
    have hk : ((transferring Γ K G o d).keep (.ini l x)).True t ↔ ¬ Γ.Part K l p ∧ (x ≠ .init → ¬ Γ.Part K l p') := by
      simp only [transferring]
      split
      · rename_i e; rw [Query.true_not, hout]; simp [e]
      · rename_i e; rw [Query.true_not, Query.true_or, hout, hr'.covers]; simp [e]
    rw [hk]
    have hI : ∀ r, (transferEff st.S.flat j j').I r = if r ∈ footprint st.S.flat.P j' then .init else if r ∈ footprint st.S.flat.P j then .moved else st.S.flat.I r :=
      fun _ => rfl
    constructor
    · rintro ⟨r, h₁, h₂, h₃, h₄⟩
      have h₂ := hlf.1 h₂
      rw [hI] at h₄
      split at h₄
      · rename_i h
        exact .inr ⟨l, (hp.names.leaf h₁).1 h₂, (hp.roles.live hf).2 ⟨r, h₁, h₃⟩, .inl ⟨⟨rfl, h₄.symm⟩, (hin hr'.plc h₁ h₂).1 h⟩⟩
      · rename_i h
        split at h₄
        · rename_i h'
          exact .inr ⟨l, (hp.names.leaf h₁).1 h₂, (hp.roles.live hf).2 ⟨r, h₁, h₃⟩, .inr ⟨⟨rfl, h₄.symm⟩, (hin hr.plc h₁ h₂).1 h'⟩⟩
        · rename_i h'
          exact .inl ⟨⟨r, h₁, h₂, h₃, h₄⟩, fun h => h' ((hin hr.plc h₁ h₂).2 h), fun _ h'' => h ((hin hr'.plc h₁ h₂).2 h'')⟩
    · rintro (⟨⟨r, h₁, h₂, h₃, h₄⟩, h₅, h₆⟩ | ⟨_, h₁, h₂, ⟨⟨rfl, rfl⟩, h₃⟩ | ⟨⟨rfl, rfl⟩, h₃⟩⟩)
      · refine ⟨r, h₁, hlf.2 h₂, h₃, ?_⟩
        rw [hI]
        split
        · rename_i h
          exact Classical.byContradiction fun hn => h₆ (fun e => hn e.symm) ((hin hr'.plc h₁ h₂).1 h)
        · rw [ite_eq_right fun h => h₅ ((hin hr.plc h₁ h₂).1 h)]; exact h₄
      · obtain ⟨r, k₁, k₂⟩ := (hp.roles.live hf).1 h₂
        have k₃ := (hp.names.leaf k₁).2 h₁
        exact ⟨r, k₁, hlf.2 k₃, k₂, by rw [hI, ite_eq_left ((hin hr'.plc k₁ k₃).2 h₃)]⟩
      · obtain ⟨r, k₁, k₂⟩ := (hp.roles.live hf).1 h₂
        have k₃ := (hp.names.leaf k₁).2 h₁
        have k₄ := (hin hr.plc k₁ k₃).2 h₃
        refine ⟨r, k₁, hlf.2 k₃, k₂, ?_⟩
        rw [hI, ite_eq_right fun h => hdis ⟨r, k₄, h⟩, ite_eq_left k₄]
  | _ => exact hf.elim

/-! ## The arrival at a join with common positions (B3.2.1, B3.5.6) -/

/-- The names after the arrival at the join `j₀` whose common positions have the names `xs`: an authority that such a name designates
takes its position. No identity changes. -/
def Naming.merged (ρ : Naming) (Γ : Decls) (K : Skel) (G : Rules) (t : Atom → Bool) (j₀ : Nat) (xs : List Nat) : Naming :=
  { ρ with aut := fun c => if c ∈ auths Γ K G then ((auths Γ K G).find? fun r => (becomes j₀ xs r c).holds true t).bind ρ.aut else none }

omit hp in
theorem true_named {xs : List Nat} {r : Ref} : (named xs r).True t ↔ ∃ x ∈ xs, t (.right (nVar x) 0 r) = true := by
  simp [named]

omit hp in
theorem becomes_inv {j₀ : Nat} {xs : List Nat} {r c : Ref} (h : (becomes j₀ xs r c).True t) :
    (c.site = j₀ + 1 ∧ ∃ x, xs[c.ix]? = some x ∧ t (.right (nVar x) 0 r) = true ∧ ¬ (named (xs.take c.ix) r).True t) ∨
      (c.site ≠ j₀ + 1 ∧ c = r ∧ ¬ (named xs r).True t) := by
  unfold becomes at h
  split at h
  · rename_i hc
    split at h
    · rename_i x hx
      rw [Query.true_and, Query.true_not, Query.true_fact] at h
      exact .inl ⟨hc, x, hx, h⟩
    · exact absurd h Query.true_ff
  · rename_i hc
    split at h
    · rename_i e; exact .inr ⟨hc, e, Query.true_not.1 h⟩
    · exact absurd h Query.true_ff

/-- Two authorities do not take the same name. -/
theorem becomes_unique {j₀ : Nat} {xs : List Nat} {r r' c : Ref} (h : (becomes j₀ xs r c).True t) (h' : (becomes j₀ xs r' c).True t) : r = r' := by
  rcases becomes_inv h with ⟨hc, x, hx, h₁, -⟩ | ⟨hc, rfl, -⟩ <;> rcases becomes_inv h' with ⟨hc', x', hx', h₁', -⟩ | ⟨hc', e, -⟩
  · rw [hx] at hx'; cases hx'
    obtain ⟨v, y, e₁, e₂, e₃⟩ := hp.keys.right _ _ _ h₁
    obtain ⟨v', y', e₁', e₂', e₃'⟩ := hp.keys.right _ _ _ h₁'
    rw [e₁] at e₁'; cases e₁'; rw [e₂] at e₂'; cases e₂'
    exact hp.names.autInj _ _ _ e₃ e₃'
  · exact absurd hc hc'
  · exact absurd hc' hc
  · exact e

omit hp in
/-- An authority takes one name. -/
theorem becomes_once {j₀ : Nat} {xs : List Nat} {r c c' : Ref} (ho : c.old = c'.old) (h : (becomes j₀ xs r c).True t)
    (h' : (becomes j₀ xs r c').True t) : c = c' := by
  rcases becomes_inv h with ⟨hc, x, hx, h₁, h₂⟩ | ⟨hc, e, h₂⟩ <;> rcases becomes_inv h' with ⟨hc', x', hx', h₁', h₂'⟩ | ⟨hc', e', h₂'⟩
  · have hle : ∀ {k k' : Nat} {y : Nat}, xs[k]? = some y → t (.right (nVar y) 0 r) = true → ¬ (named (xs.take k') r).True t → k' ≤ k := by
      intro k k' y hy ht hn
      refine Nat.not_lt.1 fun hlt => hn (true_named.2 ⟨y, List.mem_of_getElem? (i := k) ?_, ht⟩)
      rw [List.getElem?_take, ite_eq_left hlt]; exact hy
    have e : c.ix = c'.ix := Nat.le_antisymm (hle hx' h₁' h₂) (hle hx h₁ h₂')
    cases c; cases c'; simp only at hc hc' ho e; subst ho e; rw [hc, hc']
  · exact absurd (true_named.2 ⟨x, List.mem_of_getElem? hx, h₁⟩) h₂'
  · exact absurd (true_named.2 ⟨x', List.mem_of_getElem? hx', h₁'⟩) h₂
  · rw [e, e']

omit hp in
theorem first_of {xs : List Nat} {P : Nat → Prop} : (∃ x ∈ xs, P x) → ∃ k x, xs[k]? = some x ∧ P x ∧ ∀ y ∈ xs.take k, ¬ P y := by
  induction xs with
  | nil => rintro ⟨x, hx, -⟩; cases hx
  | cons y xs ih =>
    rintro ⟨x, hx, h⟩
    by_cases hy : P y
    · exact ⟨0, y, rfl, hy, by simp⟩
    · obtain ⟨k, z, h₁, h₂, h₃⟩ := ih ⟨x, (List.mem_cons.1 hx).resolve_left (fun e => hy (e ▸ h)), h⟩
      refine ⟨k + 1, z, by simpa using h₁, h₂, fun w hw => ?_⟩
      rcases List.mem_cons.1 (List.take_succ_cons ▸ hw) with rfl | hw
      · exact hy
      · exact h₃ w hw

theorem merged_aut {j₀ : Nat} {xs : List Nat} {c : Ref} {i : Nat} : (ρ.merged Γ K G t j₀ xs).aut c = some i ↔
    c ∈ auths Γ K G ∧ ∃ r, (becomes j₀ xs r c).True t ∧ ρ.aut r = some i := by
  simp only [Naming.merged]
  split
  · rename_i hc
    simp only [hc, true_and, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, h₁, h₂⟩; exact ⟨r, List.find?_some (p := fun r => (becomes j₀ xs r c).holds true t) h₁, h₂⟩
    · rintro ⟨r, h₁, h₂⟩
      cases hf : (auths Γ K G).find? fun r => (becomes j₀ xs r c).holds true t with
      | none => exact absurd h₁ (List.find?_eq_none.1 hf r (hp.names.autIn _ _ h₂).1)
      | some r' => exact ⟨r', rfl, becomes_unique hp h₁ (List.find?_some (p := fun r => (becomes j₀ xs r c).holds true t) hf) ▸ h₂⟩
  · rename_i hc; simp [hc]

/-- **The arrival at a join with the common positions `xs`** (B3.2.1, B3.5.6), when each active authority of such a position takes one
again. The facts on the names follow. -/
theorem follows_merging {j₀ : Nat} (hj : j₀ < K.size) {xs : List Nat} (hm : madeAt Γ K j₀ = xs.length)
    (hv : ∀ c ∈ rightsOf Γ K G (j₀ + 1), t (.act c) = true → (named xs c).True t) :
    Tracks Γ K Θ G (ρ.merged Γ K G t j₀ xs) st.S.flat ((merging Γ K G j₀ xs).tick t) ∧
      Keys Γ K Θ G N (ρ.merged Γ K G t j₀ xs) val ((merging Γ K G j₀ xs).tick t) ∧
      (∀ l, (merging Γ K G j₀ xs).tick t (.due l) = t (.due l)) ∧ (merging Γ K G j₀ xs).tick t .caller = t .caller := by
  have hsite : ∀ {c}, c ∈ auths Γ K G → c.site = j₀ + 1 → c ∈ rightsOf Γ K G (j₀ + 1) := fun h e => e ▸ (mem_auths.1 h).1
  have hold : ∀ {c}, c ∈ auths Γ K G → c.old = false := fun {c} h => by
    have := (mem_auths.1 h).1
    unfold rightsOf at this
    split at this <;> obtain ⟨k, -, rfl⟩ := List.mem_map.1 this <;> rfl
  have hlt : ∀ {c}, c ∈ rightsOf Γ K G (j₀ + 1) → c.ix < xs.length := fun h => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 h
    exact hm ▸ List.mem_range.1 hk
  -- an authority that keeps its name
  have hkeep : ∀ {c}, c.site ≠ j₀ + 1 → ∀ r, (becomes j₀ xs r c).True t ↔ r = c ∧ ¬ (named xs c).True t := fun {c} hc r => by
    unfold becomes
    rw [ite_eq_right hc]
    split
    · rename_i e; subst e; simp
    · rename_i e; simp [Ne.symm e]
  have hauts : ∀ a : Ref, (if a.site = j₀ + 1 then Query.ff else Query.not (named xs a)).True t ↔ a.site ≠ j₀ + 1 ∧ ¬ (named xs a).True t := fun a => by
    split <;> simp [*]
  have hkp : ∀ f, ((merging Γ K G j₀ xs).keep f).True t ↔ ∀ a ∈ f.auts, a.site ≠ j₀ + 1 ∧ ¬ (named xs a).True t := fun f => by
    simp only [merging, Query.true_all, hauts]
  have hself : ∀ {c i}, ρ.aut c = some i → c.site ≠ j₀ + 1 → ¬ (named xs c).True t → (ρ.merged Γ K G t j₀ xs).aut c = some i := fun h h₁ h₂ =>
    (merged_aut hp).2 ⟨(hp.names.autIn _ _ h).1, _, (hkeep h₁ _).2 ⟨rfl, h₂⟩, h⟩
  have hnamed : ∀ {r i}, ρ.aut r = some i → st.S.flat.Active i → ∃ c, (ρ.merged Γ K G t j₀ xs).aut c = some i ∧ (becomes j₀ xs r c).True t := by
    intro r i hr hi
    have hra := (hp.names.autIn _ _ hr).1
    by_cases hn : (named xs r).True t
    · obtain ⟨x, hx, htx⟩ := true_named.1 hn
      have : ∃ k x, xs[k]? = some x ∧ t (.right (nVar x) 0 r) = true ∧ ¬ (named (xs.take k) r).True t := by
        obtain ⟨k, y, h₁, h₂, h₃⟩ := first_of (P := fun x => t (.right (nVar x) 0 r) = true) ⟨x, hx, htx⟩
        exact ⟨k, y, h₁, h₂, fun h => by obtain ⟨z, hz, hz'⟩ := true_named.1 h; exact h₃ z hz hz'⟩
      obtain ⟨k, x, h₁, h₂, h₃⟩ := this
      have hc : (⟨j₀ + 1, k, false⟩ : Ref) ∈ auths Γ K G := mem_auths.2
        ⟨List.mem_map.2 ⟨k, List.mem_range.2 (hm ▸ lt_of_getElem? h₁), rfl⟩, by simp only; omega⟩
      have hb : (becomes j₀ xs r ⟨j₀ + 1, k, false⟩).True t := by simp [becomes, h₁, h₂, h₃]
      exact ⟨_, (merged_aut hp).2 ⟨hc, r, hb, hr⟩, hb⟩
    · have hs : r.site ≠ j₀ + 1 := fun e => hn (hv r (hsite hra e) ((hp.roles.act hra).2 ⟨i, hr, hi⟩))
      exact ⟨r, hself hr hs hn, (hkeep hs r).2 ⟨rfl, hn⟩⟩
  -- a fact on one authority, with its new name
  have hmeans : ∀ {c : Ref} {Q : Nat → Prop}, (∃ i, (ρ.merged Γ K G t j₀ xs).aut c = some i ∧ Q i) ↔ c ∈ auths Γ K G ∧
      ∃ r, (becomes j₀ xs r c).True t ∧ ∃ i, ρ.aut r = some i ∧ Q i := fun {c Q} => by
    constructor
    · rintro ⟨i, h, hQ⟩; obtain ⟨h₁, r, h₂, h₃⟩ := (merged_aut hp).1 h; exact ⟨h₁, r, h₂, i, h₃, hQ⟩
    · rintro ⟨h₁, r, h₂, i, h₃, hQ⟩; exact ⟨i, (merged_aut hp).2 ⟨h₁, r, h₂, h₃⟩, hQ⟩
  -- the facts that the arrival establishes
  have hgains : ∀ f, Gains (merging Γ K G j₀ xs).gain t f ↔ (∃ c ∈ rightsOf Γ K G (j₀ + 1), ∃ r ∈ auths Γ K G, (becomes j₀ xs r c).True t ∧
      ((f = .act c ∧ t (.act r) = true) ∨ (f = .excl c ∧ t (.excl r) = true) ∨ (f = .framed c ∧ t (.framed r) = true) ∨
        (∃ k ∈ nPay :: bindable K G, ∃ i ∈ List.range (width Γ K + 1), f = .right k i c ∧ t (.right k i r) = true) ∨
        ∃ h ∈ store Γ K, (f = .held c h ∧ t (.held r h) = true) ∨ (f = .foot c h ∧ t (.foot r h) = true) ∨ (f = .dep h c ∧ t (.dep h r) = true))) ∨
      ∃ c ∈ auths Γ K G, ∃ c' ∈ auths Γ K G, (c.site = j₀ + 1 ∨ c'.site = j₀ + 1) ∧ ∃ r ∈ auths Γ K G, (becomes j₀ xs r c).True t ∧
        ∃ r' ∈ auths Γ K G, (becomes j₀ xs r' c').True t ∧ ((f = .via c c' ∧ t (.via r r') = true) ∨ (f = .org c c' ∧ t (.org r r') = true)) := by
    intro f
    have hite : ∀ {p : Prop} [Decidable p] {l : List (Atom × Query)}, Gains (if p then l else []) t f ↔ p ∧ Gains l t f := by
      intro p _ l; split <;> simp [*]
    simp only [merging, gains_append, gains_flatMap, gains_map, gains_cons, gains_nil, or_false, Query.true_ex, Query.true_and, Query.true_fact,
      hite, List.cons_append]
    refine or_congr (exists_congr fun c => and_congr_right fun hc => ?_) (exists_congr fun c => and_congr_right fun hc =>
      exists_congr fun c' => and_congr_right fun hc' => and_congr_right fun _ => ?_)
    · constructor
      · rintro (⟨rfl, r, hr, h₁, h₂⟩ | ⟨rfl, r, hr, h₁, h₂⟩ | ⟨rfl, r, hr, h₁, h₂⟩ | ⟨k, hk, i, hi, rfl, r, hr, h₁, h₂⟩ |
          ⟨h, hh, ⟨rfl, r, hr, h₁, h₂⟩ | ⟨rfl, r, hr, h₁, h₂⟩ | ⟨rfl, r, hr, h₁, h₂⟩⟩)
        · exact ⟨r, hr, h₁, .inl ⟨rfl, h₂⟩⟩
        · exact ⟨r, hr, h₁, .inr (.inl ⟨rfl, h₂⟩)⟩
        · exact ⟨r, hr, h₁, .inr (.inr (.inl ⟨rfl, h₂⟩))⟩
        · exact ⟨r, hr, h₁, .inr (.inr (.inr (.inl ⟨k, hk, i, hi, rfl, h₂⟩)))⟩
        · exact ⟨r, hr, h₁, .inr (.inr (.inr (.inr ⟨h, hh, .inl ⟨rfl, h₂⟩⟩)))⟩
        · exact ⟨r, hr, h₁, .inr (.inr (.inr (.inr ⟨h, hh, .inr (.inl ⟨rfl, h₂⟩)⟩)))⟩
        · exact ⟨r, hr, h₁, .inr (.inr (.inr (.inr ⟨h, hh, .inr (.inr ⟨rfl, h₂⟩)⟩)))⟩
      · rintro ⟨r, hr, h₁, ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ | ⟨k, hk, i, hi, rfl, h₂⟩ | ⟨h, hh, ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩ | ⟨rfl, h₂⟩⟩⟩
        · exact .inl ⟨rfl, r, hr, h₁, h₂⟩
        · exact .inr (.inl ⟨rfl, r, hr, h₁, h₂⟩)
        · exact .inr (.inr (.inl ⟨rfl, r, hr, h₁, h₂⟩))
        · exact .inr (.inr (.inr (.inl ⟨k, hk, i, hi, rfl, r, hr, h₁, h₂⟩)))
        · exact .inr (.inr (.inr (.inr ⟨h, hh, .inl ⟨rfl, r, hr, h₁, h₂⟩⟩)))
        · exact .inr (.inr (.inr (.inr ⟨h, hh, .inr (.inl ⟨rfl, r, hr, h₁, h₂⟩)⟩)))
        · exact .inr (.inr (.inr (.inr ⟨h, hh, .inr (.inr ⟨rfl, r, hr, h₁, h₂⟩)⟩)))
    · constructor
      · rintro (⟨rfl, r, hr, h₁, r', hr', h₂, h₃⟩ | ⟨rfl, r, hr, h₁, r', hr', h₂, h₃⟩)
        · exact ⟨r, hr, h₁, r', hr', h₂, .inl ⟨rfl, h₃⟩⟩
        · exact ⟨r, hr, h₁, r', hr', h₂, .inr ⟨rfl, h₃⟩⟩
      · rintro ⟨r, hr, h₁, r', hr', h₂, ⟨rfl, h₃⟩ | ⟨rfl, h₃⟩⟩
        · exact .inl ⟨rfl, r, hr, h₁, r', hr', h₂, h₃⟩
        · exact .inr ⟨rfl, r, hr, h₁, r', hr', h₂, h₃⟩
  -- the facts on no authority
  have plain : ∀ f, f.auts = [] → (merging Γ K G j₀ xs).tick t f = t f := fun f hf => by
    refine Bool.eq_iff_iff.2 ?_
    rw [Eff.tick_gains, hkp, hf, and_iff_left (by simp)]
    refine or_iff_left fun h => ?_
    rcases (hgains f).1 h with ⟨c, -, r, -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, -, _, -, rfl, -⟩ | ⟨_, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩⟩⟩ |
      ⟨c, -, c', -, -, r, -, -, r', -, -, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ <;> cases hf
  have hplc : ∀ q, (ρ.merged Γ K G t j₀ xs).plc Γ K q = ρ.plc Γ K q := fun _ => rfl
  -- a fact on one authority
  have one : ∀ (φ : Ref → Atom) (Q : Nat → Prop), (∀ c, (φ c).auts = [c]) → (∀ c, (φ c).Role Γ K G → c ∈ auths Γ K G) →
      (∀ c, Means Γ K (ρ.merged Γ K G t j₀ xs) st.S.flat (φ c) ↔ ∃ i, (ρ.merged Γ K G t j₀ xs).aut c = some i ∧ Q i) →
      (∀ c, Means Γ K ρ st.S.flat (φ c) ↔ ∃ i, ρ.aut c = some i ∧ Q i) → ∀ c, (φ c).Role Γ K G →
      (∀ r ∈ auths Γ K G, (φ r).Role Γ K G) →
      (Gains (merging Γ K G j₀ xs).gain t (φ c) ↔ c ∈ rightsOf Γ K G (j₀ + 1) ∧ ∃ r ∈ auths Γ K G, (becomes j₀ xs r c).True t ∧ t (φ r) = true) →
      ((merging Γ K G j₀ xs).tick t (φ c) = true ↔ Means Γ K (ρ.merged Γ K G t j₀ xs) st.S.flat (φ c)) := by
    intro φ Q hau hro hm' hm₀ c hc hr hg
    have hca := hro c hc
    rw [Eff.tick_gains, hg, hkp, hau, hm', hmeans, hp.roles _ hc]
    simp only [List.mem_singleton, forall_eq, hca, true_and]
    by_cases hs : c.site = j₀ + 1
    · rw [or_iff_right (fun h => h.2.1 hs)]
      constructor
      · rintro ⟨-, r, hra, h₁, h₂⟩; exact ⟨r, h₁, (hm₀ r).1 ((hp.roles _ (hr r hra)).1 h₂)⟩
      · rintro ⟨r, h₁, i, h₂, h₃⟩
        have hra := (hp.names.autIn _ _ h₂).1
        exact ⟨hsite hca hs, r, hra, h₁, (hp.roles _ (hr r hra)).2 ((hm₀ r).2 ⟨i, h₂, h₃⟩)⟩
    · rw [or_iff_left (fun h => by obtain ⟨k, -, rfl⟩ := List.mem_map.1 h.1; exact hs rfl), hm₀]
      constructor
      · rintro ⟨h, -, h₂⟩; exact ⟨c, (hkeep hs c).2 ⟨rfl, h₂⟩, h⟩
      · rintro ⟨r, h₁, h₂⟩; obtain ⟨rfl, h₃⟩ := (hkeep hs r).1 h₁; exact ⟨h₂, hs, h₃⟩
  refine ⟨⟨?_, fun f hf => ?_⟩, ⟨fun f hf => ?_, fun k τ w hk hτ hw ho => ?_⟩, fun l => plain _ rfl, plain _ rfl⟩
  · exact { hp.names with
      autIn := fun c i h => ⟨((merged_aut hp).1 h).1, by obtain ⟨-, r, -, h⟩ := (merged_aut hp).1 h; exact (hp.names.autIn _ _ h).2⟩
      autInj := fun c c' i h h' => by
        obtain ⟨h₁, r, h₂, h₃⟩ := (merged_aut hp).1 h
        obtain ⟨h₁', r', h₂', h₃'⟩ := (merged_aut hp).1 h'
        cases hp.names.autInj _ _ _ h₃ h₃'
        exact becomes_once ((hold h₁).trans (hold h₁').symm) h₂ h₂'
      auts := fun i hi => by
        obtain ⟨r, hr⟩ := hp.names.auts i hi
        obtain ⟨c, hc, -⟩ := hnamed hr hi
        exact ⟨c, hc⟩ }
  · cases f with
    | act c =>
      refine one .act (fun i => st.S.flat.Active i) (fun _ => rfl) (fun _ h => h) (fun _ => Iff.rfl) (fun _ => Iff.rfl) c hf (fun _ h => h) ?_
      rw [hgains]
      simp only [Atom.act.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false]
      constructor
      · rintro ⟨_, hc, r, hr, hb, rfl, ht⟩; exact ⟨hc, r, hr, hb, ht⟩
      · rintro ⟨hc, r, hr, hb, ht⟩; exact ⟨_, hc, r, hr, hb, rfl, ht⟩
    | excl c =>
      refine one .excl (fun i => ∃ y, st.S.flat.A[i]? = some y ∧ y.active = true ∧ y.mode = .modify) (fun _ => rfl) (fun _ h => h) (fun _ => exists_congr fun _ => exists_and_left) (fun _ => exists_congr fun _ => exists_and_left) c hf (fun _ h => h) ?_
      rw [hgains]
      simp only [Atom.excl.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨_, hc, r, hr, hb, rfl, ht⟩; exact ⟨hc, r, hr, hb, ht⟩
      · rintro ⟨hc, r, hr, hb, ht⟩; exact ⟨_, hc, r, hr, hb, rfl, ht⟩
    | framed c =>
      refine one .framed (fun i => ∃ y, st.S.flat.A[i]? = some y ∧ y.active = true ∧ y.holder = .frame st.S.flat.top) (fun _ => rfl) (fun _ h => h) (fun _ => exists_congr fun _ => exists_and_left) (fun _ => exists_congr fun _ => exists_and_left) c hf (fun _ h => h) ?_
      rw [hgains]
      simp only [Atom.framed.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨_, hc, r, hr, hb, rfl, ht⟩; exact ⟨hc, r, hr, hb, ht⟩
      · rintro ⟨hc, r, hr, hb, ht⟩; exact ⟨_, hc, r, hr, hb, rfl, ht⟩
    | held c q =>
      refine one (.held · q) (fun i => ∃ y p, st.S.flat.A[i]? = some y ∧ y.active = true ∧ ρ.plc Γ K q = some p ∧ y.holder = .place p) (fun _ => rfl) (fun _ h => h.1) (fun _ => by simp only [Means, exists_and_left, hplc]) (fun _ => by simp only [Means, exists_and_left]) c hf (fun _ h => ⟨h, hf.2⟩) ?_
      rw [hgains]
      simp only [Atom.held.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨_, hc, r, hr, hb, h, hh, ⟨rfl, rfl⟩, ht⟩; exact ⟨hc, r, hr, hb, ht⟩
      · rintro ⟨hc, r, hr, hb, ht⟩; exact ⟨_, hc, r, hr, hb, _, hf.2, ⟨rfl, rfl⟩, ht⟩
    | foot c q =>
      refine one (.foot · q) (fun i => ∃ y p, st.S.flat.A[i]? = some y ∧ y.active = true ∧ ρ.plc Γ K q = some p ∧ p ∈ y.footprint) (fun _ => rfl) (fun _ h => h.1) (fun _ => by simp only [Means, exists_and_left, hplc]) (fun _ => by simp only [Means, exists_and_left]) c hf (fun _ h => ⟨h, hf.2⟩) ?_
      rw [hgains]
      simp only [Atom.foot.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨_, hc, r, hr, hb, h, hh, ⟨rfl, rfl⟩, ht⟩; exact ⟨hc, r, hr, hb, ht⟩
      · rintro ⟨hc, r, hr, hb, ht⟩; exact ⟨_, hc, r, hr, hb, _, hf.2, ⟨rfl, rfl⟩, ht⟩
    | dep q c =>
      have m : ∀ (ρ' : Naming), ρ'.base = ρ.base → ∀ c, (Means Γ K ρ' st.S.flat (.dep q c) ↔ ∃ i, ρ'.aut c = some i ∧ ∃ r, ρ.plc Γ K q = some r ∧ st.S.flat.Usable r ∧ i ∈ st.S.flat.D r) := by
        intro ρ' he c
        have : ρ'.plc Γ K q = ρ.plc Γ K q := by unfold Naming.plc; rw [he]
        simp only [Means, this]
        exact ⟨fun ⟨r, i, h₁, h₂, h₃, h₄⟩ => ⟨i, h₃, r, h₁, h₂, h₄⟩, fun ⟨i, h₃, r, h₁, h₂, h₄⟩ => ⟨r, i, h₁, h₂, h₃, h₄⟩⟩
      refine one (.dep q ·) (fun i => ∃ r, ρ.plc Γ K q = some r ∧ st.S.flat.Usable r ∧ i ∈ st.S.flat.D r) (fun _ => rfl) (fun _ h => h.1)
        (m _ rfl) (m _ rfl) c hf (fun _ h => ⟨h, hf.2⟩) ?_
      rw [hgains]
      simp only [Atom.dep.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or]
      constructor
      · rintro ⟨_, hc, r, hr, hb, h, hh, ⟨rfl, rfl⟩, ht⟩; exact ⟨hc, r, hr, hb, ht⟩
      · rintro ⟨hc, r, hr, hb, ht⟩; exact ⟨_, hc, r, hr, hb, _, hf.2, ⟨rfl, rfl⟩, ht⟩
    | org c c' =>
      rw [Eff.tick_gains, hgains, hkp, hp.roles _ hf]
      simp only [Atom.org.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Atom.auts, List.mem_cons, List.not_mem_nil,
        forall_eq_or_imp, forall_eq]
      have horg : ∀ (ρ' : Naming) c c', Means Γ K ρ' st.S.flat (.org c c') ↔ ∃ i, ρ'.aut c = some i ∧ ∃ i', ρ'.aut c' = some i' ∧
          ∃ y, st.S.flat.A[i]? = some y ∧ y.active = true ∧ y.origin = some i' := fun ρ' c c' =>
        ⟨fun ⟨i, y, i', h₁, h₂, h₃, h₄, h₅⟩ => ⟨i, h₁, i', h₄, y, h₂, h₃, h₅⟩, fun ⟨i, h₁, i', h₄, y, h₂, h₃, h₅⟩ => ⟨i, y, i', h₁, h₂, h₃, h₄, h₅⟩⟩
      rw [horg, horg, hmeans]
      constructor
      · rintro (⟨⟨i, h₁, i', h₂, h₃⟩, ⟨h₄, h₅⟩, h₆, h₇⟩ | ⟨_, hc, _, hc', hs, r, hr, hb, r', hr', hb', ⟨rfl, rfl⟩, ht⟩)
        · exact ⟨hf.1, c, (hkeep h₄ c).2 ⟨rfl, h₅⟩, i, h₁, i', hself h₂ h₆ h₇, h₃⟩
        · obtain ⟨i, h₁, i', h₂, h₃⟩ := (horg ρ r r').1 ((hp.roles (.org r r') ⟨hr, hr'⟩).1 ht)
          exact ⟨hf.1, r, hb, i, h₁, i', (merged_aut hp).2 ⟨hc', r', hb', h₂⟩, h₃⟩
      · rintro ⟨-, r, hb, i, h₁, i', h₂, h₃⟩
        obtain ⟨-, r', hb', g₂⟩ := (merged_aut hp).1 h₂
        by_cases hs : c.site = j₀ + 1 ∨ c'.site = j₀ + 1
        · have hr := (hp.names.autIn _ _ h₁).1
          have hr' := (hp.names.autIn _ _ g₂).1
          exact .inr ⟨c, hf.1, c', hf.2, hs, r, hr, hb, r', hr', hb', ⟨rfl, rfl⟩, (hp.roles (.org r r') ⟨hr, hr'⟩).2 ((horg ρ r r').2 ⟨i, h₁, i', g₂, h₃⟩)⟩
        · have hs₁ := (not_or.1 hs).1
          have hs₂ := (not_or.1 hs).2
          obtain ⟨rfl, hn⟩ := (hkeep hs₁ r).1 hb
          obtain ⟨rfl, hn'⟩ := (hkeep hs₂ r').1 hb'
          exact .inl ⟨⟨i, h₁, i', g₂, h₃⟩, ⟨hs₁, hn⟩, hs₂, hn'⟩
    | live | ini | own | pinned => rw [plain _ rfl]; exact hp.roles _ hf
    | _ => exact hf.elim
  · by_cases ha : f.auts = []
    · rw [plain _ ha] at hf
      have := hp.keys.says f hf
      cases f <;> first | exact this | cases ha
    · cases f with
      | right k j c =>
        rw [Eff.tick_gains, hgains, hkp] at hf
        simp only [Atom.right.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Atom.auts, List.mem_singleton, forall_eq] at hf
        rcases hf with ⟨hf, h₁, h₂⟩ | ⟨_, hc, r, hr, hb, k', -, i, -, ⟨rfl, rfl, rfl⟩, ht⟩
        · obtain ⟨v, x, e₁, e₂, e₃⟩ := hp.keys.right _ _ _ hf
          exact ⟨v, x, e₁, e₂, hself e₃ h₁ h₂⟩
        · obtain ⟨v, x, e₁, e₂, e₃⟩ := hp.keys.right _ _ _ ht
          refine ⟨v, x, e₁, e₂, (merged_aut hp).2 ⟨mem_auths.2 ?_, r, hb, e₃⟩⟩
          obtain ⟨k, -, rfl⟩ := List.mem_map.1 hc
          exact ⟨hc, by simp only; omega⟩
      | _ => first | trivial | exact absurd rfl ha
  · rw [plain _ rfl]; exact hp.keys.owing k τ w hk hτ hw ho
end
end Ern.ControlFlow
