import Ern.ControlFlow.Echoes

/-!
# What a legal request holds, and what it excludes (B7.22; S2 C22.6, C43–C46)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.22, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C22.6 and C43–C46. A legal request exercises its rights without a live `guarded`, so its context has a capability on each leaf that it reaches.

* `Demand.Grasps`: the leaves that a request reaches, each one with the mode in which it reaches it; `grasps_cap`: the capability of its context;
* `Rival`, `no_rival`: two capabilities that no state gives to two contexts; `Rival.grow`: a capability that does not decrease stays a rival.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **The leaves that a request reaches, with a mode of its access** (S2 C36, C39, C42–C45; S1 §§60–75). A mode `Modify` allows the other one. The sources of a creation are apart: they are judged in the states that its transfers leave. -/
def Demand.Grasps (st : Shared) : Demand Θ → Nat → Mode → Prop
  | .readV _ p, l, m | .follow _ p _, l, m => l ∈ region st.S p ∧ (m = .observe ∨ AtomicLeaf Θ.ks l)
  | .write _ p _, l, _ | .endV p, l, _ | .free p _, l, _ | .install _ _ p, l, _ => l ∈ region st.S p
  | .observe _ p _, l, m | .store _ p _ _, l, m | .rmw _ p _ _ _, l, m | .cas _ p _ _ _ _ _, l, m => l ∈ region st.S p ∧ m = .observe
  | .transfer _ src _ dst, l, _ => l ∈ region st.S src ∨ l ∈ region st.S dst
  | .release a, l, _ => HeldBy st.S a l
  | .mutex (.create m), l, _ => controllerAt Θ.L st.S m.2 = some l
  | .mutex (.unlock m g), l, md => HeldBy st.S g.1 l ∨ controllerAt Θ.L st.S m.2 = some l ∧ md = .observe
  | .mutex (.acquire m _), l, md | .mutex (.recover m), l, md => controllerAt Θ.L st.S m.2 = some l ∧ md = .observe
  | _, _, _ => False

section
variable {st : Shared} {c : Nat} {d : Demand Θ}

private theorem allows_le {e : Option Mode} {m : Mode} (h : Access.Allows e .modify) : Access.Allows e m := by
  rw [ConcurrencyModel.allows_modify h]; cases m <;> decide

private theorem right_cap (hk : KInvCA st.S) {p l : Nat} (h : HasRightFree (st.S, st.L.reg) c .modify p) (hl : l ∈ region st.S p) (m : Mode) : Access.Allows (cap st.S st.L.reg c l) m := by
  obtain ⟨a, -, hx, ha⟩ := h
  exact allows_le (cap_covers_of hk.1.1.1 hx (ha l hl))

private theorem controller_cap (hk : KInvCA st.S) {e : SyncEntry} {l : Nat} (h : CtrlRightFree Θ.L (st.S, st.L.reg) e c) (hl : ControlOf Θ.L st.S e = some l) : Access.Allows (cap st.S st.L.reg c l) .observe := by
  unfold CtrlRightFree at h; rw [hl] at h
  obtain ⟨a, -, hx, he⟩ := h
  exact cap_covers_of hk.1.1.1 hx (allows_observe he)

/-- **The context of a legal request has a capability on each leaf that the request reaches** (S2 C22.6, C43), whether this request waits or not. -/
theorem grasps_cap (hk : KInvCA st.S) (hh : HeldAtLeaf st.S) (hl : Legal c d st) (hf : ¬ Fails c d st) {l : Nat} {m : Mode} (h : d.Grasps st l m) : Access.Allows (cap st.S st.L.reg c l) m := by
  obtain ⟨hpre, henc, hcon⟩ := hl
  have free : ∀ (he : Enabled d st) (o : Obs), Shape st.S d o → ∀ lbl ∈ labels st c d o, RightsReadFree Θ.ks Θ.L st.kern lbl := fun he o ho lbl hm => (henc he o ho lbl hm).2.2
  have held : ∀ {a}, OptP (st.S.A[a]?) (fun y => HolderRightFree (st.S, st.L.reg) c y.holder) False → HeldBy st.S a l → Access.Allows (cap st.S st.L.reg c l) m := by
    rintro a h₁ hb
    have hlf := hb.leaf hk.1.1.2 hh
    obtain ⟨y, hy, -, -, hho⟩ := hb
    rw [hy] at h₁
    have h₁ : HolderRightFree (st.S, st.L.reg) c y.holder := h₁
    rw [hho] at h₁
    exact right_cap hk h₁ hlf m
  cases d with
  | readV a p | follow a p s =>
    have hx : ExerFree st.S st.L.reg c a .observe := free trivial (.content (List.replicate (region st.S p).length 0)) (by simp [Shape]) _ (.head _)
    rcases h with ⟨h₁, rfl | h₂⟩
    · exact cap_covers_of hk.1.1.1 hx (allows_observe (hpre.effectivePresent l h₁))
    · obtain ⟨h₃, h₄⟩ := hcon.2.2.1 l h₁ h₂
      exact allows_le (cap_covers_of hk.1.1.1 (exerFree_modify hk.1.2.1.1.1 hk.1.1.2 h₃ rfl hx) (by show Access.Allows (effective (st.S.view c) a l) _; rw [h₄]; exact Or.inr rfl))
  | write a p vs =>
    have hx : ExerFree st.S st.L.reg c a .modify := free trivial .none rfl _ (.head _)
    exact allows_le (cap_covers_of hk.1.1.1 hx (by show Access.Allows (effective (st.S.view c) a l) _; rw [hpre.effectiveModify l h]; exact Or.inr rfl))
  | endV p => exact right_cap hk (free trivial .none rfl _ (.head _)).1 h m
  | free p a => exact right_cap hk (free trivial .none rfl _ (.head _)).1 h m
  | install x a p => exact right_cap hk (free trivial .none rfl _ (.head _)).1 h m
  | transfer a src a' dst =>
    obtain ⟨o, ho⟩ := relays_inhabited (Demand.relayed st.S (.transfer a src a' dst : Demand Θ))
    have := free trivial o ho _ (.head _)
    exact h.elim (fun h => right_cap hk this.1 h m) fun h => right_cap hk this.2.1 h m
  | release a => exact held (free trivial .none rfl _ (.head _)) h
  | store a p ord vs =>
    obtain ⟨h₁, rfl⟩ := h
    have hx : ExerFree st.S st.L.reg c a .observe := free trivial .none rfl _ (.head _)
    exact cap_covers_of hk.1.1.1 hx (allows_observe (hpre.o11.effectivePresent l h₁))
  | rmw a p ord f args =>
    obtain ⟨h₁, rfl⟩ := h
    have hx : ExerFree st.S st.L.reg c a .observe := free trivial (.val 0) trivial _ (.head _)
    exact cap_covers_of hk.1.1.1 hx (allows_observe ((hpre 0).o11.effectivePresent l h₁))
  | observe a p ord =>
    obtain ⟨h₁, rfl⟩ := h
    have hu : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord) False := hpre
    cases hr : unitOf (region st.S p) with
    | none => rw [hr] at hu; exact hu.elim
    | some l' =>
      rw [hr] at hu
      rw [unitOf_eq hr] at h₁; cases List.mem_singleton.1 h₁
      have hx : ExerFree st.S st.L.reg c a .observe := free trivial (.val 0) trivial (.readShared c a l ord 0) (by simp [labels, hr])
      exact cap_covers_of hk.1.1.1 hx (allows_observe (hu.read.effectivePresent l (.head _)))
  | cas a p sc fl q e n =>
    obtain ⟨h₁, rfl⟩ := h
    have hu : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l fl) False := hpre.2
    cases hr : unitOf (region st.S p) with
    | none => rw [hr] at hu; exact hu.elim
    | some l' =>
      rw [hr] at hu
      rw [unitOf_eq hr] at h₁; cases List.mem_singleton.1 h₁
      have hx : ExerFree st.S st.L.reg c a .observe := free trivial (.cas 0 false) trivial (.cas c a l sc fl (.failure 0)) (by simp [labels, hr])
      exact cap_covers_of hk.1.1.1 hx (allows_observe (hu.read.effectivePresent l (.head _)))
  | mutex op =>
    have entry : ∀ {i m' : Nat}, lockAt Θ.L st.S st.L.reg m' = some i → controllerAt Θ.L st.S m' = some l → ∃ e, st.L.reg[i]? = some e ∧ ControlOf Θ.L st.S e = some l := fun hi hc => by
      obtain ⟨e, he, hg⟩ := lockAt_some hi
      exact ⟨e, he, (controller_of hg).trans hc⟩
    cases op with
    | create m' =>
      cases hg : guardOf Θ.L st.S m'.2 with
      | none => simp only [KPre, hg] at hpre; exact hpre.elim
      | some g =>
        have : NewMutexRightFree Θ.L (st.S, st.L.reg) c g := (free trivial .none rfl (.newMutex c g) (by simp [labels, hg])).2
        unfold NewMutexRightFree at this
        simp only at this
        rw [show ControlOf Θ.L st.S ⟨g, none⟩ = some l from (controller_of (e := ⟨g, none⟩) hg).trans h] at this
        obtain ⟨a, -, hx, he, -⟩ := this
        exact allows_le (cap_covers_of hk.1.1.1 hx (by show Access.Allows (effective (st.S.view c) a l) _; rw [he]; exact Or.inr rfl))
    | acquire m' s =>
      obtain ⟨h₁, rfl⟩ := h
      cases hi : lockAt Θ.L st.S st.L.reg m'.2 with
      | none => simp only [KPre, hi] at hpre; exact hpre.elim
      | some i =>
        obtain ⟨e, he, hc⟩ := entry hi h₁
        have := hcon.1
        rw [hi, Option.bind_some, he] at this
        exact controller_cap hk this hc
    | unlock m' g =>
      cases hi : lockAt Θ.L st.S st.L.reg m'.2 with
      | none => simp only [KPre, hi] at hpre; exact hpre.elim
      | some i =>
        simp only [KPre, hi] at hpre
        obtain ⟨e, he, -⟩ := lockAt_some hi
        have hr := free trivial .none rfl (.unlock c i) (by simp [labels, hi])
        have hr : OptP (st.L.reg[i]?) (fun e => OptP e.grant (fun g => OptP (st.S.A[g]?) (fun y => HolderRightFree (st.S, st.L.reg) c y.holder) False ∧ CtrlRightFree Θ.L (st.S, st.L.reg) e c ∧ CtrlRightFree Θ.L (prospectiveUnlock st.S c g, st.L.reg) e c) False) False := hr
        have hgr : e.grant = some g.1 := by have := hpre.2; rw [he, Option.bind_some] at this; exact this
        rw [he] at hr
        simp only [OptP] at hr
        rw [hgr] at hr
        rcases h with h | ⟨h₁, rfl⟩
        · exact held hr.1 h
        · obtain ⟨e', he', hc⟩ := entry hi h₁
          cases Option.some.inj (he.symm.trans he')
          exact controller_cap hk hr.2.1 hc
    | recover m' =>
      obtain ⟨h₁, rfl⟩ := h
      cases hi : lockAt Θ.L st.S st.L.reg m'.2 with
      | none => simp only [KPre, hi] at hpre; exact hpre.elim
      | some i =>
        obtain ⟨e, he, hc⟩ := entry hi h₁
        have hr := (free trivial .none rfl (.resetLock c i) (by simp [labels, hi])).2
        have hr : OptP (st.L.reg[i]?) (fun e => CtrlRightFree Θ.L (st.S, st.L.reg) e c) False := hr
        rw [he] at hr
        exact controller_cap hk hr hc
  | _ => exact h.elim

/-! ## Two contexts in one state (S2 C35, C43–C46) -/

/-- **Two capabilities on one leaf that exclude each other** (S2 C43–C46): both are present, and one is `Modify`, or the leaf is `Confined`. -/
def Rival (ks : KShared) (l : Nat) (v v' : Option Mode) : Prop := v ≠ none ∧ v' ≠ none ∧ (v = some .modify ∨ v' = some .modify ∨ ks.SharedDiscipline l = some .confined)

/-- **No state gives them to two contexts** (S2 C45, L2; C51.2(c)). -/
theorem no_rival (hk : KInvCA st.S) (hcf : ConfinedOnce Θ.ks st) {c' l : Nat} (hne : c ≠ c') : ¬ Rival Θ.ks l (cap st.S st.L.reg c l) (cap st.S st.L.reg c' l) := by
  have excl : ∀ {a b : Nat}, a ≠ b → cap st.S st.L.reg a l = some .modify → cap st.S st.L.reg b l ≠ none → False := fun {a b} hab ha hb => by
    obtain ⟨x, -, hx, he⟩ := cap_modify ha
    obtain ⟨m, y, -, hy, he'⟩ := cap_present hb
    exact capAttr_compat hk.1.1.1.nodup hk.1.2.1.1.1 hk.1.1.2 hab hx rfl y l m (ConcurrencyModel.allows_modify he) hy he'
  rintro ⟨h₁, h₂, h | h | h⟩
  · exact excl hne h h₂
  · exact excl hne.symm h h₁
  · exact hne (hcf l h c c' h₁ h₂)

/-- A capability that does not decrease stays a rival. -/
theorem Rival.grow {ks : KShared} {l : Nat} {v v₁ v' : Option Mode} (h : Rival ks l v v') (hr : capRank v ≤ capRank v₁) : Rival ks l v₁ v' := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  have e : v₁ ≠ none := fun e => by
    subst e; cases v with
    | none => exact h₁ rfl
    | some m => cases m <;> simp [capRank] at hr
  refine ⟨e, h₂, h₃.imp_left fun h => ?_⟩
  subst h
  cases v₁ with
  | none => exact absurd rfl e
  | some m => cases m with
    | modify => rfl
    | observe => simp [capRank] at hr

theorem Rival.symm {ks : KShared} {l : Nat} {v v' : Option Mode} (h : Rival ks l v v') : Rival ks l v' v := ⟨h.2.1, h.1, or_left_comm.1 h.2.2⟩

end

end Ern.ControlFlow
