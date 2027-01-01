import Ern.ControlFlow.Traced

/-!
# The loss of a capability has its own event (B7.21; B7.23–25; B7.29; S2 C5, C28, C43–C46, C48)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.21 and B7.23–29, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C28 and C43–C46. The capability of a context on a leaf is that of S2 C43, on the leaf that is asked for: the leaf that an operation accesses and the one whose capability it takes can be distinct.

* `loss_shown`: an operation that lowers a capability of some context on some leaf has the event `Trait.loss`; the operations that have none lower no capability;
* `loss_once`: it has one such event;
* `loss_position`: this event comes after each access of its operation and before each lifecycle role, but in the release of a lock, where it comes before the atomic store that publishes it (S2 C48);
* `unlock_keeps`: this release does not lower the capability of its context on the controller, the only leaf that it accesses; `loss_strict`: so a loss that ends the period of an access of the same step always comes strictly after this access.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-! ## A release and the right on the controller (B7.21; S2 C17.4, C22.6, C43) -/

section
variable {s : SC} {reg : SyncReg} {e : SyncEntry} {c g : Nat}

private theorem granted_other {j : Nat} (h : j ≠ g) : (prospectiveUnlock s c g).A[j]? = s.A[j]? := by
  show (releaseEff (s.view c) g).A[j]? = _
  unfold releaseEff; split
  · exact List.getElem?_set_ne (Ne.symm h)
  · rfl

private theorem granted_off {y : Authority} (h : (prospectiveUnlock s c g).A[g]? = some y) : y.active = false := by
  replace h : (releaseEff (s.view c) g).A[g]? = some y := h
  unfold releaseEff at h; split at h
  · rename_i x hx; rw [List.getElem?_set_self (lt_of_getElem? hx)] at h; cases h; rfl
  · rename_i hx; rw [hx] at h; cases h

private theorem granted_eff {x l : Nat} {m : Mode} (hx : x ≠ g) (h : Access.Allows (effective s.flat x l) m) : Access.Allows (effective (prospectiveUnlock s c g).flat x l) m := by
  have := release_eff_mono (t := s.view c) (a := g) hx (by rw [effective_of_A (t := s.view c) (t' := s.flat) rfl]; exact h)
  rwa [effective_of_A (t := releaseEff (s.view c) g) (t' := (prospectiveUnlock s c g).flat) rfl] at this

/-- **After the release of a grant, an authority outside of the protection of the locks that still permits an observation of a leaf is the one that had `Modify` there before it, if there was one** (S2 C17, C21, C43; S1 §43, §50, §51): two authorities have not an effective mode together where one has `Modify`, and the origin of the grant is the protected one. -/
private theorem granted_same (hk : KInvCA s) (hk' : KInvCA (prospectiveUnlock s c g)) (he : e ∈ reg) (hp : ReleasePre (s.view c) g) (hg : OptP (s.A[g]?) (fun y => y.origin = some e.guarded ∧ ∀ l, l ∈ y.footprint ↔ l ∈ s.flat.afp e.guarded) False)
    {x y l : Nat} (hx : effective s.flat x l = some .modify) (hy : NotGuarded (prospectiveUnlock s c g) reg y) (hyl : Access.Allows (effective (prospectiveUnlock s c g).flat y l) .observe) : y = x ∧ x ≠ g := by
  obtain ⟨⟨-, hw⟩, ⟨⟨hI, hI2, -⟩, -⟩, -⟩ := hk.1
  obtain ⟨-, ⟨⟨hI', -⟩, -⟩, -⟩ := hk'.1
  by_cases hxg : x = g
  · exfalso
    subst hxg
    obtain ⟨z, hz, hza, hzl, hzm, -⟩ := eff_modify hx
    replace hz : s.A[x]? = some z := hz
    obtain ⟨w, hw', hwa, hwl, hwn⟩ := eff_present (allows_present hyl)
    have hyx : y ≠ x := fun e => by subst e; rw [granted_off hw'] at hwa; cases hwa
    rw [show (prospectiveUnlock s c x).flat.A[y]? = s.A[y]? from granted_other hyx] at hw'
    rw [hz] at hg
    obtain ⟨ho, hf⟩ : z.origin = some e.guarded ∧ ∀ l, l ∈ z.footprint ↔ l ∈ s.flat.afp e.guarded := hg
    obtain ⟨v, hv, hvm, hvf, hva⟩ := hI2 x z e.guarded hz ho
    have hlt := hw.origins x z e.guarded hz ho
    have hne : e.guarded ≠ x := Nat.ne_of_lt hlt
    have horg : ∀ i o, s.flat.org i = some o → o < i := fun i o h => by
      unfold S3.org at h
      obtain ⟨z', hz', h⟩ := Option.bind_eq_some_iff.1 h
      exact hw.origins i z' o hz' h
    have hanc : s.flat.ancs x = e.guarded :: s.flat.ancs e.guarded := chain_cons (by unfold S3.org; rw [show s.flat.A[x]? = some z from hz]; exact ho) hlt
    have hv' : (prospectiveUnlock s c x).A[e.guarded]? = some v := (granted_other hne).trans hv
    have hvl : v.mode = .modify := by rw [hzm] at hvm; rcases hvm with h | h <;> first | cases h | exact h | exact h.symm
    -- the other authority is related to the grant
    by_cases h₁ : x ∈ s.flat.ancs y
    · exact hp.noActiveDesc y (List.mem_range.2 (lt_of_getElem? hw')) h₁ ⟨w, hw', hwa⟩
    · by_cases h₂ : y ∈ s.flat.ancs x
      · rw [hanc] at h₂
        rcases List.mem_cons.1 h₂ with rfl | h₂
        · exact hy e he ⟨v, hv', hva hza⟩ rfl
        · refine hwn (Access.mem_descModes.2 ⟨e.guarded, v, hv', hva hza, hvf l hzl, ?_, hvl⟩)
          have : (prospectiveUnlock s c x).flat.ancs = s.flat.ancs := by
            funext j; unfold S3.ancs
            rw [show (prospectiveUnlock s c x).flat.org = s.flat.org from (release_org (s.view c) x)]
          rw [this]; exact h₂
      · have := (hI x y z w l (Ne.symm hyx) hz hw' hza hwa hzl hwl h₁ h₂).1
        rw [hzm] at this; cases this
  · refine ⟨Classical.byContradiction fun hne => ?_, hxg⟩
    have := ConcurrencyModel.allows_modify (granted_eff (c := c) (m := .modify) hxg (by rw [hx]; exact .inr rfl))
    exact allows_present hyl (effective_exclusive hI' (Ne.symm hne) this)

/-- The attribution in `Modify` of such an authority stays (S2 C43). -/
private theorem granted_attr (hk : KInvCA s) (hk' : KInvCA (prospectiveUnlock s c g)) (he : e ∈ reg) (hp : ReleasePre (s.view c) g) (hg : OptP (s.A[g]?) (fun y => y.origin = some e.guarded ∧ ∀ l, l ∈ y.footprint ↔ l ∈ s.flat.afp e.guarded) False)
    {x : Nat} {m : Mode} (h : CapAttr s reg c x m) : m = .modify → CapAttr (prospectiveUnlock s c g) reg c x .observe → CapAttr (prospectiveUnlock s c g) reg c x .modify := by
  have hP : (prospectiveUnlock s c g).P = s.P := by show (releaseEff (s.view c) g).P = _; unfold releaseEff; split <;> rfl
  induction h with
  | @base x m y f hn hy ha hm hf hin =>
    rintro rfl h'
    have hxg : x ≠ g := fun e' => by
      subst e'
      cases h' with
      | base _ h₁ h₂ => rw [granted_off h₁] at h₂; cases h₂
      | held _ h₁ h₂ => rw [granted_off h₁] at h₂; cases h₂
    exact .base h'.notGuarded ((granted_other hxg).trans hy) ha hm hf hin
  | @held x p b m y hn hy ha hm hh hb hc ih =>
    rintro rfl h'
    have hxg : x ≠ g := fun e' => by
      subst e'
      cases h' with
      | base _ h₁ h₂ => rw [granted_off h₁] at h₂; cases h₂
      | held _ h₁ h₂ => rw [granted_off h₁] at h₂; cases h₂
    have hy' := (granted_other (c := c) hxg).trans hy
    have hng := h'.notGuarded
    cases h' with
    | base _ h₁ _ _ h₂ => rw [hy'] at h₁; cases h₁; rw [hh] at h₂; cases h₂
    | @held _ _ b' _ _ _ h₁ _ _ h₂ hb' hc' =>
      rw [hy'] at h₁; cases h₁; rw [hh] at h₂; cases h₂
      have hw := hk.1.1.2
      have hu : s.flat.Usable p := by have := hw.holders x _ hy ha; rw [hh] at this; exact this
      obtain ⟨l, hl⟩ := exists_mem_footprint hw (s.flat.P.length - p + 1) p (by omega) hu.lt
      obtain ⟨rfl, hbg⟩ := granted_same hk hk' he hp hg (ConcurrencyModel.allows_modify (hc l hl)) hb'.notGuarded (hc' l (by rw [hP]; exact hl))
      exact .held hng hy' ha hm hh (ih rfl hb') fun l hl => granted_eff hbg (hc l (by rw [hP] at hl; exact hl))

/-- **A release lowers no capability of its context on a leaf that this context can still observe after it** (B7.21; S2 C17.4, C22.6, C43). -/
theorem release_keeps (hk : KInvCA s) (hk' : KInvCA (prospectiveUnlock s c g)) (he : e ∈ reg) (hp : ReleasePre (s.view c) g) (hg : OptP (s.A[g]?) (fun y => y.origin = some e.guarded ∧ ∀ l, l ∈ y.footprint ↔ l ∈ s.flat.afp e.guarded) False)
    {l : Nat} (hl : Access.Allows (cap (prospectiveUnlock s c g) reg c l) .observe) : capRank (cap s reg c l) ≤ capRank (cap (prospectiveUnlock s c g) reg c l) := by
  cases hc : cap s reg c l with
  | none => exact Nat.zero_le _
  | some m =>
    cases m with
    | observe =>
      cases h : cap (prospectiveUnlock s c g) reg c l with
      | none => rw [h] at hl; exact hl.elim
      | some m => cases m <;> decide
    | modify =>
      obtain ⟨x, -, hx, hxl⟩ := cap_modify hc
      have key : cap (prospectiveUnlock s c g) reg c l = some .modify := by
        obtain ⟨m, y, -, hy, hyl⟩ := cap_present (allows_present hl)
        cases m with
        | modify => exact ConcurrencyModel.allows_modify (cap_of hy hyl)
        | observe =>
          obtain ⟨rfl, hxg⟩ := granted_same hk hk' he hp hg (ConcurrencyModel.allows_modify hxl) hy.notGuarded hyl
          exact ConcurrencyModel.allows_modify (cap_of (granted_attr hk hk' he hp hg hx rfl hy) (granted_eff hxg hxl))
      rw [key]; exact Nat.le_refl _

end

/-! ## Which operations lower a capability (S2 C43, C45) -/

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- **An acquisition lowers no capability** (S2 C16, C43, C45): the authority that gives the grant is protected, so it gives none to a context, and its ancestors have no effective mode there while it is active. -/
theorem acquire_keeps {i : Nat} {s s' : SC × SyncReg × ArenaReg} (hk : KInvCA s.1) (h : LStep Θ.ks Θ.L (.acquire c i) s s') {a l : Nat} : capRank (cap s.1 s.2.1 a l) ≤ capRank (cap s'.1 s'.2.1 a l) := by
  cases h with
  | @acquire s reg ar _ _ st₁ ha =>
    have hw : WF3 s.flat := hk.1.1.2
    obtain ⟨e, hei, hauth, hpre, rfl⟩ := ha
    have he : e ∈ reg := List.mem_of_getElem? hei
    have hreg : ∀ e' ∈ reg.set i { e with grant := some s.A.length }, ∃ e₀ ∈ reg, e₀.guarded = e'.guarded := fun e' he' => by
      rcases List.mem_or_eq_of_mem_set he' with h | h
      · exact ⟨e', h, rfl⟩
      · exact ⟨e, he, by rw [h]⟩
    obtain ⟨x, hx, hxa⟩ := hpre.active
    have hxm : x.mode = .modify := by
      have := hpre.mode; unfold OptP at this; rw [show (s.view c).A[e.guarded]? = some x from hx] at this
      rcases this with h | h
      · cases h
      · exact h
    refine cap_transport (s' := deriveSyncEff s c e.guarded) (reg' := reg.set i { e with grant := some s.A.length }) hw (fun f hf => hf) (fun p _ => rfl) (fun u m y hu hy => ⟨y, ?_, rfl, rfl, rfl⟩)
      (fun u m hu => notGuarded_addAuth rfl hreg hu.lt hu.notGuarded) (fun u m l hu hal => ?_) l
    · show (deriveEff (s.view c) e.guarded ((s.view c).afp e.guarded) .modify).A[u]? = some y
      rw [deriveEff, addAuth_lt hu.lt]; exact hy
    · have hug : u ≠ e.guarded := fun h' => hu.notGuarded e he hauth.1 h'
      have hafp : (s.view c).afp e.guarded = x.footprint := by unfold S3.afp; rw [show (s.view c).A[e.guarded]? = some x from hx]
      have := addModify_keep (t := s.flat) (hd := .frame (s.view c).top) (region := (s.view c).afp e.guarded) hx hxa hxm (fun l hl => hafp ▸ hl) hu.lt hug hal
      rw [effective_of_A (t := (deriveSyncEff s c e.guarded).flat) (t' := s.flat.addAuth ⟨.modify, some e.guarded, (s.view c).afp e.guarded, .frame (s.view c).top, true⟩) rfl]
      exact this

/-- **An operation that lowers a capability has the event of its loss** (B7.23–25; S2 C45, L1), on whatever leaf: the operations without this event, that is the ordinary and the atomic accesses, an acquisition, a recovery, a C8, an O5 and the pins, lower none. -/
theorem loss_shown (hk : KInvCA st.S) (hs : Succ c d st o w st') {a l : Nat} (h : Lowers st st' a l) : Trait.loss ∈ (ρ.beat c st st' d o).all := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hL : st'.L = effL st d := hs.2.2.2.2.1
  have same : st'.S.A = st.S.A → st'.S.P = st.S.P → st'.S.C = st.S.C → (∀ e' ∈ st'.L.reg, ∃ e ∈ st.L.reg, e.guarded = e'.guarded) → False := fun h₁ h₂ h₃ h₄ => absurd h (Nat.not_lt.2 (cap_same hk.1.1.2 h₁ h₂ h₃ h₄ a l))
  have grants : ∀ {i x : Option Nat}, ∀ e' ∈ SyncReg.grants st.L.reg i x, ∃ e ∈ st.L.reg, e.guarded = e'.guarded := fun {i x} e' he' => by
    unfold SyncReg.grants at he'
    split at he'
    · rename_i i' e₀ h₀
      obtain ⟨j, -, h₀⟩ := Option.bind_eq_some_iff.1 h₀
      obtain ⟨e₁, h₁, h₂⟩ := Option.map_eq_some_iff.1 h₀
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h₂
      rcases List.mem_or_eq_of_mem_set he' with h | h
      · exact ⟨e', h, rfl⟩
      · exact ⟨_, List.mem_of_getElem? h₁, by rw [h]⟩
    · exact ⟨e', he', rfl⟩
  have inert : st'.S.A = st.S.A → st'.S.P = st.S.P → st'.S.C = st.S.C → st'.L = st.L → Trait.loss ∈ (ρ.beat c st st' d o).all := fun h₁ h₂ h₃ h₄ => (same h₁ h₂ h₃ fun e he => ⟨e, h₄ ▸ he, rfl⟩).elim
  cases d with
  | derive | bootDerive | release | split => exact .head _
  | endV | free | exit | bootExit | alloc | enter | bootEnter | finish => exact List.mem_append_right _ (.head _)
  | transfer => exact List.mem_append_right _ (.tail _ (.head _))
  | install => exact Realization.install_mem.2 (.inr rfl)
  | launch => exact List.mem_append_left _ (List.mem_append_right _ (.head _))
  | mutex op =>
    cases op with
    | create m => unfold Realization.beat; dsimp only; split <;> simp [Beat.all]
    | unlock m g => unfold Realization.beat; dsimp only; split <;> simp [Beat.all]
    | recover m => exact (same (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hL]; exact grants)).elim
    | acquire m sh =>
      have hl := succ_trace hs
      cases hi : lockAt Θ.L st.S st.L.reg m.2 with
      | none => have h₀ : OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => AcquireLegal Θ.L st.S st.L.reg c i) False := hpre; rw [hi] at h₀; exact h₀.elim
      | some i =>
        rw [show labels st c (.mutex (.acquire m sh)) o = [.acquire c i] by simp [labels, hi]] at hl
        cases hl with
        | cons _ hst hn => cases hn; exact absurd h (Nat.not_lt.2 (acquire_keeps hk hst))
  | cas => refine inert ?_ ?_ ?_ (by rw [hL]; rfl) <;> · rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)
  | _ => exact inert (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hL]; rfl)

/-- The events of an operation that has a loss, around it. -/
private theorem loss_parts (h : Trait.loss ∈ (ρ.beat c st st' d o).all) : ∃ A B, (ρ.beat c st st' d o).all = A ++ .loss :: B ∧ .loss ∉ A ∧ .loss ∉ B ∧ (∀ m ∈ A, m.role? = none) ∧ ((¬ d.Unlocks ∧ ∀ m ∈ B, m.leaf = none) ∨ d.Unlocks ∧ A = []) := by
  have copy : ∀ {P : List Place} {V : Content} {x y : Nat}, Trait.loss ∉ copies P V x y := fun {P V x y} h => by
    obtain ⟨l, -, h⟩ := List.mem_flatMap.1 h
    split at h
    · simp at h
    · cases h
  have life : Trait.loss ∉ opens st st' ∧ Trait.loss ∉ shuts st st' := by
    constructor <;> · intro h; obtain ⟨l, -, h⟩ := List.mem_map.1 h; cases h
  have none_ : ∀ {ls : List Trait}, Trait.loss ∉ ls → Trait.loss ∈ (Beat.of ls).all → False := fun h h' => h ((Beat.of_mem h').resolve_right nofun)
  -- the loss is the last event
  have last : ∀ {A : List Trait}, ¬ d.Unlocks → (ρ.beat c st st' d o).all = A ++ [.loss] → .loss ∉ A → (∀ m ∈ A, m.role? = none) → ∃ A B, (ρ.beat c st st' d o).all = A ++ .loss :: B ∧ .loss ∉ A ∧ .loss ∉ B ∧ (∀ m ∈ A, m.role? = none) ∧ ((¬ d.Unlocks ∧ ∀ m ∈ B, m.leaf = none) ∨ d.Unlocks ∧ A = []) :=
    fun {A} hu h₁ h₂ h₃ => ⟨A, [], h₁, h₂, nofun, h₃, .inl ⟨hu, nofun⟩⟩
  cases d with
  | derive | bootDerive | release | split => exact last (A := []) id rfl nofun nofun
  | endV | free | exit | bootExit => exact last id rfl life.2 fun m hm => opens_role (.inr hm)
  | alloc | enter | bootEnter => exact last id rfl life.1 fun m hm => opens_role (.inl hm)
  | finish => exact ⟨shuts st st', [.role (.complete c)], rfl, life.2, by simp, fun m hm => opens_role (.inr hm), .inl ⟨id, fun m hm => by cases List.mem_singleton.1 hm; rfl⟩⟩
  | transfer a src a' dst =>
    have ha : (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).after = [] := by unfold Beat.of; split <;> rfl
    have he : (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).all = (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).before ++ [(Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).main] := by unfold Beat.all; rw [ha]
    refine last (A := (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).all) id (by rw [he, List.append_assoc]; rfl) (none_ copy) fun m hm => ?_
    rcases Beat.of_mem hm with h | rfl
    · exact copies_role h
    · rfl
  | install x a p => exact last (A := [.write p (Θ.repr x)]) id Realization.install_all (by simp) fun m hm => by cases List.mem_singleton.1 hm; rfl
  | launch ps sh vs =>
    refine ⟨opens st st' ++ vs.flatMap fun v => copies st'.S.P ((Demand.launch ps sh vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2), [.role (.spawn st.S.C.length)], List.append_assoc _ _ _, fun h => ?_, by simp, fun m hm => ?_, .inl ⟨id, fun m hm => by cases List.mem_singleton.1 hm; rfl⟩⟩
    · rcases List.mem_append.1 h with h | h
      · exact life.1 h
      · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; exact copy h
    · rcases List.mem_append.1 hm with h | h
      · exact opens_role (.inl h)
      · obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; exact copies_role h
  | mutex op =>
    cases op with
    | create m =>
      cases hu : controllerAt Θ.L st.S m.2 with
      | none => exact last (A := []) id (by unfold Realization.beat; dsimp only; rw [hu]; rfl) nofun nofun
      | some u => exact last (A := [.write u ρ.free]) id (by unfold Realization.beat; dsimp only; rw [hu]; rfl) (by simp) fun m hm => by cases List.mem_singleton.1 hm; rfl
    | unlock m g =>
      cases hu : controllerAt Θ.L st.S m.2 with
      | none => exact ⟨[], [], by unfold Realization.beat; dsimp only; rw [hu]; rfl, nofun, nofun, nofun, .inr ⟨trivial, rfl⟩⟩
      | some u => exact ⟨[], [.store u ρ.orders.rel ρ.free], by unfold Realization.beat; dsimp only; rw [hu]; rfl, nofun, by simp, nofun, .inr ⟨trivial, rfl⟩⟩
    | acquire m sh | recover m => exfalso; unfold Realization.beat at h; dsimp only at h; split at h <;> simp [Beat.all] at h
  | readV a p | follow a p _ =>
    exfalso
    cases o with
    | content vs => exact none_ (fun h => by obtain ⟨l, -, h⟩ := List.mem_map.1 h; cases h) (Beat.mem_on.1 h)
    | _ => cases List.mem_singleton.1 h
  | write a p vs => exact (none_ (fun h => by obtain ⟨l, -, h⟩ := List.mem_map.1 h; cases h) (Beat.mem_on.1 h)).elim
  | store a p ord vs =>
    refine (none_ (fun h => ?_) h).elim
    rcases List.mem_append.1 h with h | h <;> · obtain ⟨l, -, h⟩ := List.mem_map.1 h; unfold stores at h; split at h <;> cases h
  | observe | rmw => exfalso; cases o <;> first | (cases List.mem_singleton.1 h; done) | (unfold Realization.beat at h; dsimp only at h; split at h <;> cases List.mem_singleton.1 h)
  | cas => exfalso; cases o <;> first | (cases List.mem_singleton.1 h; done) | (rename_i v b; unfold Realization.beat at h; dsimp only at h; split at h <;> cases b <;> cases List.mem_singleton.1 h)
  | _ => cases List.mem_singleton.1 h

/-- **The losses of one operation are one point** (S2 C45). -/
theorem loss_once {i j : Nat} (hi : (ρ.beat c st st' d o).all[i]? = some .loss) (hj : (ρ.beat c st st' d o).all[j]? = some .loss) : i = j := by
  obtain ⟨A, B, h, hA, hB, -⟩ := loss_parts (List.mem_of_getElem? hi)
  have only : ∀ {k}, (ρ.beat c st st' d o).all[k]? = some .loss → k = A.length := fun {k} hk => by
    rw [h] at hk
    rcases Nat.lt_trichotomy k A.length with g | g | g
    · rw [List.getElem?_append_left g] at hk; exact absurd (List.mem_of_getElem? hk) hA
    · exact g
    · rw [List.getElem?_append_right (Nat.le_of_lt g)] at hk
      obtain ⟨n, hn⟩ : ∃ n, k - A.length = n + 1 := ⟨k - A.length - 1, by omega⟩
      rw [hn, List.getElem?_cons_succ] at hk; exact absurd (List.mem_of_getElem? hk) hB
  exact (only hi).trans (only hj).symm

/-- **Where the loss is in its operation** (B7.21; B7.23–25; S2 C5, C28, C45, C47, C48): after each access; but before the only one in the release of a lock, whose atomic store publishes the loss; and before each lifecycle role, `spawn` and `complete` included. -/
theorem loss_position {i j : Nat} {m : Trait} (hi : (ρ.beat c st st' d o).all[i]? = some .loss) (hj : (ρ.beat c st st' d o).all[j]? = some m) :
    (m.leaf ≠ none → ¬ d.Unlocks ∧ j < i ∨ d.Unlocks ∧ i < j) ∧ (m.role? ≠ none → i < j) := by
  obtain ⟨A, B, h, -, -, hr, hl⟩ := loss_parts (List.mem_of_getElem? hi)
  have hA : (ρ.beat c st st' d o).all[A.length]? = some .loss := by rw [h, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  obtain rfl := loss_once hi hA
  rw [h] at hj
  rcases Nat.lt_trichotomy j A.length with g | rfl | g
  · rw [List.getElem?_append_left g] at hj
    have hm := List.mem_of_getElem? hj
    refine ⟨fun _ => hl.elim (fun h => .inl ⟨h.1, g⟩) fun h => ?_, fun h => absurd (hr m hm) h⟩
    rw [h.2] at hm; cases hm
  · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hj
    cases hj; exact ⟨fun h => absurd rfl h, fun h => absurd rfl h⟩
  · refine ⟨fun hn => hl.elim (fun h => ?_) fun h => .inr ⟨h.1, g⟩, fun _ => g⟩
    rw [List.getElem?_append_right (Nat.le_of_lt g)] at hj
    obtain ⟨n, hn'⟩ : ∃ n, j - A.length = n + 1 := ⟨j - A.length - 1, by omega⟩
    rw [hn', List.getElem?_cons_succ] at hj
    exact absurd (h.2 m (List.mem_of_getElem? hj)) hn

/-- **The release of a lock does not lower the capability of its context on the controller** (B7.21; S2 C17.4, C22.6, C43), which is the only leaf that it accesses: the context keeps a right of its own on it. -/
theorem unlocked_keeps {i : Nat} {s s' : SC × SyncReg × ArenaReg} (hk : KInvCA s.1) (hk' : KInvCA s'.1) (hb : LibInv Θ.L s) (hr : RightsReadFree Θ.ks Θ.L s (.unlock c i)) (h : LStep Θ.ks Θ.L (.unlock c i) s s') {e : SyncEntry} (he : s.2.1[i]? = some e) {u : Nat} (hu : ControlOf Θ.L s.1 e = some u) :
    capRank (cap s.1 s.2.1 c u) ≤ capRank (cap s'.1 s'.2.1 c u) := by
  cases h with
  | @unlock s reg ar _ _ st₁ ho =>
    obtain ⟨e', g, hei, hlive, hgr, hp, -, -, rfl⟩ := ho
    replace he : reg[i]? = some e := he
    rw [he] at hei; cases hei
    have hmem : e ∈ reg := List.mem_of_getElem? he
    have hgo := ((syncState_part.1 hb.1).1.1.1 e hmem).grant hlive g hgr
    have hr : CtrlRightFree Θ.L (prospectiveUnlock s c g, reg) e c := by
      have hr : OptP (reg[i]?) (fun e => OptP e.grant (fun g => OptP (s.A[g]?) (fun y => HolderRightFree (s, reg) c y.holder) False ∧ CtrlRightFree Θ.L (s, reg) e c ∧ CtrlRightFree Θ.L (prospectiveUnlock s c g, reg) e c) False) False := hr
      rw [he] at hr
      have hr : OptP e.grant (fun g => OptP (s.A[g]?) (fun y => HolderRightFree (s, reg) c y.holder) False ∧ CtrlRightFree Θ.L (s, reg) e c ∧ CtrlRightFree Θ.L (prospectiveUnlock s c g, reg) e c) False := hr
      rw [hgr] at hr; exact hr.2.2
    -- the controller is the same one after the release
    have hne : e.guarded ≠ g := fun h' => by
      cases hz : s.A[g]? with
      | none => rw [hz] at hgo; exact hgo
      | some z => rw [hz] at hgo; have := hk.1.1.2.origins g z e.guarded hz hgo.1; omega
    have hP : (prospectiveUnlock s c g).P = s.P := by show (releaseEff (s.view c) g).P = _; unfold releaseEff; split <;> rfl
    have hctl : ControlOf Θ.L (prospectiveUnlock s c g) e = some u := by
      rw [← hu]; unfold ControlOf; rw [granted_other hne, hP]
    refine Nat.le_trans (release_keeps hk hk' hmem hp hgo (cap_covers_ctl hk'.1.1.1 hr hctl)) (cap_same hk'.1.1.2 rfl rfl rfl (fun e₁ h₁ => ?_) c u)
    rcases List.mem_or_eq_of_mem_set h₁ with h | h
    · exact ⟨e₁, h, rfl⟩
    · exact ⟨e, hmem, by rw [h]⟩

theorem unlock_keeps (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hb : LibInv Θ.L st.kern) {m g : Nat × Nat} (hs : Succ c (.mutex (.unlock m g) : Demand Θ) st o w st') {u : Nat} (hu : controllerAt Θ.L st.S m.2 = some u) : ¬ Lowers st st' c u := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  have hl := succ_trace hs
  cases hi : lockAt Θ.L st.S st.L.reg m.2 with
  | none => have h₀ : OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => UnlockPre Θ.L st.S st.L.reg c i ∧ (st.L.reg[i]?).bind (·.grant) = some g.1) False := hpre; rw [hi] at h₀; exact h₀.elim
  | some i =>
    obtain ⟨e, he, hg⟩ := lockAt_some hi
    rw [show labels st c (.mutex (.unlock m g) : Demand Θ) o = [.unlock c i] by simp [labels, hi]] at hl
    cases hl with
    | cons henc hst hn => cases hn; exact Nat.not_lt.2 (unlocked_keeps hk hk' hb henc.2.2 hst he ((controller_of hg).trans hu))

/-- **A loss that ends the period of an access of the same step comes strictly after it** (S2 C45, L1; C46, case `r = i`). -/
theorem loss_strict (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hb : LibInv Θ.L st.kern) (hs : Succ c d st o w st') {l i j : Nat} {m : Trait} (h : Lowers st st' c l) (hj : (ρ.beat c st st' d o).all[j]? = some m) (hm : m.leaf = some l) (hi : (ρ.beat c st st' d o).all[i]? = some .loss) : j < i := by
  rcases (loss_position hi hj).1 (by rw [hm]; nofun) with ⟨-, hlt⟩ | ⟨hu, -⟩
  · exact hlt
  · exfalso
    cases d with
    | mutex op =>
      cases op with
      | unlock m' g =>
        cases hu' : controllerAt Θ.L st.S m'.2 with
        | none =>
          have : m = .loss := by
            have := List.mem_of_getElem? hj
            unfold Realization.beat at this; dsimp only at this; rw [hu'] at this
            exact List.mem_singleton.1 this
          rw [this] at hm; cases hm
        | some u =>
          have := List.mem_of_getElem? hj
          unfold Realization.beat at this; dsimp only at this; rw [hu'] at this
          simp [Beat.all] at this
          rcases this with rfl | rfl <;> cases hm
          exact unlock_keeps hk hk' hb hs hu' h
      | _ => exact hu
    | _ => exact hu

end

/-- The event of a successful operation at one of its positions (B7.23–25). -/
theorem event_at {H : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {i c k : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hx : H i = some (.done c d o st st')) {m : Trait} (hk : (ρ.beat c st st' d o).all[k]? = some m) :
    ∃ e : (ρ.chronicle H).Ev, e.1 = i ∧ e.2.1 = k ∧ traitAt ρ H e = some m ∧ (ρ.graph H rf mo).ctx e = c := by
  have he : (ρ.events (.done c d o st st'))[k]? = some (c, m) := by
    show ((ρ.beat c st st' d o).all.map (c, ·) ++ _)[k]? = _
    rw [List.getElem?_append_left (by rw [List.length_map]; exact (List.getElem?_eq_some_iff.1 hk).1), List.getElem?_map, hk]; rfl
  obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 he
  exact ⟨produced hx k hl, rfl, rfl, by rw [traitAt_some (e := produced hx k hl) hx hl]; exact congrArg (fun z => some z.2) he, by rw [produced_ctx, he]⟩

end Ern.ControlFlow
