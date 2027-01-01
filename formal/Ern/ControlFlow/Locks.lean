import Ern.ControlFlow.Signals
import Ern.ConcurrencyModel.SyncContract

/-!
# Locks: acquisition, release, abandonment and recovery (B7.19–21; S2 C12–C25)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.19–21, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C12–C25. The soundness of the synchronization contract is that of Spec 2 (`realizability`); this is its use by the requests of a plan.

* `acquire_ready`: with a live entry, no recorded grant and a right on the controller, the acquisition is legal and enabled: the conditions of the derivation follow from the invariants, the own mode with an empty footprint included; `acquire_waits`: with a recorded grant, active or not, the legal request waits;
* `acquire_gain`: what a success gives: the fresh grant, exercisable with its own mode on each protected leaf, where no other context has a capability;
* `unlock_effect`, `release_occupies`: a release ends the grant and records none, in one step; an O3 of the grant alone leaves the entry occupied;
* `Protects`: the invariant of the protected contents, asked where the entry is available;
* `Mounted`, `mounted_legal`: the construction, from facts of the state;
* `recover_effect`, `concurrent_recovery`: a recovery, and what the discipline adds to it;
* `load_class`, `ordinary_atomic`, `cas_orders`, `cas_failure`, `cas_success`: the classes of the accesses;
* `concurrent_locks`: the registries of an accepted program.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {st st' : Shared} {c i : Nat} {e : SyncEntry} {m g : Nat × Nat} {s : UnitShape} {o : Obs} {w : Edge × Option LVal}

/-- **The acquisition of an available lock is legal and enabled** (B7.19–20; S2 C14–C16): the three facts of the library, on an actual state, give each condition of the derivation of the grant. The shape of the protected place is that of the declaration. -/
theorem acquire_ready (hk : KInvCA st.S) (hl : LibInv Θ.L st.kern) (hi : lockAt Θ.L st.S st.L.reg m.2 = some i) (he : st.L.reg[i]? = some e) (hv : e.Live st.S) (hn : e.grant = none) (hc : CtrlRightFree Θ.L (st.S, st.L.reg) e c)
    (hs : ((guardOf Θ.L st.S m.2).bind (pointee st.S s)).isSome) : Legal c (.mutex (.acquire m s) : Demand Θ) st ∧ Enabled (.mutex (.acquire m s) : Demand Θ) st := by
  have hcr : CtrlRight Θ.L st.S e (st.S.view c).top := ctrlRight_of_free hc
  obtain ⟨h₁, h₂⟩ := realizability (ks := Θ.ks) hk.1 hl.1.1 hl.1.2 ⟨e, List.mem_of_getElem? he, rfl, hv, hn, hcr⟩
  have hpre : KPre c (.mutex (.acquire m s) : Demand Θ) st := by
    show OptP (lockAt Θ.L st.S st.L.reg m.2) _ False
    rw [hi]
    exact ⟨e, he, hv, hcr, ⟨h₂.mode, h₂.chainActive, h₂.leaves, h₂.frameLive⟩, fun _ => ⟨h₂.modeOK, h₂.exclusive⟩⟩
  have hb : (lockAt Θ.L st.S st.L.reg m.2).bind (st.L.reg[·]?) = some e := by rw [hi]; exact he
  refine ⟨⟨hpre, ?_, by show OptP _ _ False; rw [hb]; exact hc, hs⟩, by show OptP _ _ False; rw [hb]; exact hn⟩
  intro _ o _ lbl hlb
  have hlb : lbl ∈ (lockAt Θ.L st.S st.L.reg m.2).toList.map (.acquire c ·) := hlb
  rw [hi] at hlb
  cases List.mem_singleton.1 hlb
  refine ⟨trivial, ?_, ?_⟩
  · intro j _
    cases hj : st.kern.2.1[j]? with
    | none => trivial
    | some x =>
      intro hx
      cases hct : ControlOf Θ.L st.kern.1 x with
      | none => trivial
      | some ctl =>
        intro hf
        have hf : (st.L.reg[i]?).bind (ControlOf Θ.L st.S) = some ctl := hf
        rw [he] at hf
        exact .inl (hl.1.1.ctlUnique i j e x ctl he hj hv hx hf hct)
  · show OptP (st.L.reg[i]?) _ False
    rw [he]
    exact ⟨hc, e, List.mem_of_getElem? he, rfl, hv, hn, hc⟩

/-- **A legal acquisition waits exactly while a grant is recorded** (B7.19–20; S2 C16.2), active or not: an abandoned grant blocks too. A right that is missing is illegal before that. -/
theorem acquire_waits (hi : lockAt Θ.L st.S st.L.reg m.2 = some i) (he : st.L.reg[i]? = some e) : Enabled (.mutex (.acquire m s) : Demand Θ) st ↔ e.grant = none := by
  show OptP ((lockAt Θ.L st.S st.L.reg m.2).bind (st.L.reg[·]?)) _ False ↔ _
  rw [show (lockAt Θ.L st.S st.L.reg m.2).bind (st.L.reg[·]?) = some e by rw [hi]; exact he]; exact Iff.rfl

/-- The registry after a record on an entry that exists. -/
theorem grants_get {reg : SyncReg} {i : Nat} {e : SyncEntry} {x : Option Nat} (he : reg[i]? = some e) : SyncReg.grants reg (some i) x = reg.set i { e with grant := x } := by
  unfold SyncReg.grants; simp [he]

/-- **What a successful acquisition gives** (B7.19–20; S2 C15, C16, C43, C45): the entry records a fresh grant, which derives from its `guarded` and covers the same leaves. The current frame of the context holds it, exercises it, and has its own mode on each protected leaf; no other context has any capability there. The contents do not change. With an empty footprint the grant is there too, and excludes nobody from any leaf. -/
theorem acquire_gain (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c (.mutex (.acquire m s) : Demand Θ) st o w st') :
    ∃ i e, lockAt Θ.L st.S st.L.reg m.2 = some i ∧ st.L.reg[i]? = some e ∧ e.grant = none ∧ guardOf Θ.L st.S m.2 = some e.guarded ∧
      st'.S.A = st.S.A ++ [⟨.modify, some e.guarded, st.S.flat.afp e.guarded, .frame (st.S.view c).top, true⟩] ∧ st'.L.reg = st.L.reg.set i { e with grant := some st.S.A.length } ∧ st'.V = st.V ∧
      (st'.S.view c).ExercisableAt st.S.A.length .modify ∧ ∀ l ∈ st.S.flat.afp e.guarded, effective st'.S.flat st.S.A.length l = some .modify ∧ ∀ reg d, d ≠ c → cap st'.S reg d l = none := by
  obtain ⟨hpre, hen, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases hi : lockAt Θ.L st.S st.L.reg m.2 with
  | none => rw [show KPre c (.mutex (.acquire m s) : Demand Θ) st = OptP (lockAt Θ.L st.S st.L.reg m.2) _ False from rfl, hi] at hpre; exact hpre.elim
  | some i =>
    obtain ⟨e, he, hg⟩ := lockAt_some hi
    have hn : e.grant = none := (acquire_waits hi he).1 hen
    have hS : st'.S = deriveSyncEff st.S c e.guarded := by rw [hS]; simp only [effS]; rw [hg]
    have hA : st'.S.A = st.S.A ++ [⟨.modify, some e.guarded, st.S.flat.afp e.guarded, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
    have hL : st'.L.reg = st.L.reg.set i { e with grant := some st.S.A.length } := by
      rw [hs.2.2.2.2.1]; show SyncReg.grants _ (lockAt Θ.L st.S st.L.reg m.2) _ = _; rw [hi]; exact grants_get he
    have hC : st'.S.C = st.S.C := by rw [hS]; rfl
    have hstk : ∀ d, st'.S.stk d = st.S.stk d := fun d => by unfold SC.stk; rw [hC]
    have hlive : st.S.Live c := by
      rw [show KPre c (.mutex (.acquire m s) : Demand Θ) st = OptP (lockAt Θ.L st.S st.L.reg m.2) _ False from rfl, hi] at hpre
      obtain ⟨_, _, _, _, hind, _⟩ := hpre
      exact SC.live_of_top_mem hind.2.2.2
    have htop : (st'.S.view c).top = (st.S.view c).top := by
      obtain ⟨f, l, hsc⟩ := List.exists_cons_of_ne_nil (hk.1.1.1.nonempty c hlive)
      rw [SC.view_top hsc, SC.view_top ((hstk c).trans hsc)]
    have hget : st'.S.A[st.S.A.length]? = some ⟨.modify, some e.guarded, st.S.flat.afp e.guarded, .frame (st.S.view c).top, true⟩ := by rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hx : (st'.S.view c).ExercisableAt st.S.A.length .modify := .base hget rfl (Mode.le_refl _) (by rw [htop])
    refine ⟨i, e, rfl, he, hn, hg, hA, hL, hs.2.2.2.1, hx, fun l hl => ?_⟩
    have heff : effective st'.S.flat st.S.A.length l = some .modify := by
      refine (effective_iff hget rfl hl).1 fun j hj => ?_
      obtain ⟨z, hz, -, hja, -⟩ := outstandingUse_iff.1 hj
      have h₁ := lt_of_getElem? hz
      have h₂ := chain_lt hja
      rw [hA] at h₁; simp at h₁; omega
    refine ⟨heff, fun reg d hd => ?_⟩
    refine Classical.byContradiction fun hc => ?_
    obtain ⟨m', x, hxu, hxe⟩ := cap_reached hc
    have hne : st'.S.stk c ≠ [] := by
      have := SC.live_of_exercisable hx
      exact hk'.1.1.1.nonempty c this
    exact attr_compat hk'.1.1.1.nodup hk'.1.2.1.1.1 hk'.1.1.2 hd.symm (attr_of_exercisable hne hx) rfl x l m' heff hxu hxe

/-- **What a release changes** (B7.21; S2 C17): the recorded grant ends and the entry records none, by the same step; the rights on the controller hold before, and in the state after the end of the grant. The contents do not change: the order that the publication needs is a matter of the events. -/
theorem unlock_effect (hs : Succ c (.mutex (.unlock m g) : Demand Θ) st o w st') :
    ∃ i e, lockAt Θ.L st.S st.L.reg m.2 = some i ∧ st.L.reg[i]? = some e ∧ e.grant = some g.1 ∧ ReleasePre (st.S.view c) g.1 ∧ CtrlRight Θ.L st.S e (st.S.view c).top ∧ CtrlRight Θ.L (prospectiveUnlock st.S c g.1) e (st.S.view c).top ∧
      st'.S = prospectiveUnlock st.S c g.1 ∧ st'.L.reg = st.L.reg.set i { e with grant := none } ∧ st'.V = st.V := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases hi : lockAt Θ.L st.S st.L.reg m.2 with
  | none => rw [show KPre c (.mutex (.unlock m g) : Demand Θ) st = OptP (lockAt Θ.L st.S st.L.reg m.2) _ False from rfl, hi] at hpre; exact hpre.elim
  | some i =>
    rw [show KPre c (.mutex (.unlock m g) : Demand Θ) st = OptP (lockAt Θ.L st.S st.L.reg m.2) _ False from rfl, hi] at hpre
    obtain ⟨⟨e, g', he, -, hg', hr, h₁, h₂⟩, hsame⟩ := hpre
    cases he.symm.trans (show st.L.reg[i]? = some e from he)
    rw [he] at hsame
    cases hg'.symm.trans (show e.grant = some g.1 from hsame)
    refine ⟨i, e, rfl, he, hg', hr, h₁, h₂, hS, ?_, hs.2.2.2.1⟩
    rw [hs.2.2.2.2.1]; show SyncReg.grants _ (lockAt Θ.L st.S st.L.reg m.2) _ = _; rw [hi]; exact grants_get he

/-- **An O3 of the grant alone leaves the entry occupied** (B7.21; S2 C16.2, C17): no registry changes, so the entry still records the grant, inactive now, and each acquisition waits. This holds of the end of the frame that holds it too. -/
theorem release_occupies {r : Demand Θ} (hr : ∀ op, r ≠ .mutex op) (hs : Succ c r st o w st') : st'.L = st.L := by
  rw [hs.2.2.2.2.1]
  cases r with
  | mutex op => exact absurd rfl (hr op)
  | _ => rfl

end

/-! ## The invariant of the protected contents (B7.19–20; B7.1) -/

section
variable {S : SC} {reg : SyncReg} {ar : ArenaReg} {c i l : Nat} {e : SyncEntry}

/-- **While a lock is available no context has a capability on what it protects** (B7.19–20; S2 C21.5, C22, C43): each covering authority is its `guarded`, that the abstraction excludes from every ordinary route, or an origin of it, that it suspends there. -/
theorem available_isolated (hk : KInvCA S) (hl : LibInv Θ.L (S, reg, ar)) (he : e ∈ reg) (hv : e.Live S) (hn : e.grant = none) (hm : l ∈ S.flat.afp e.guarded) (c : Nat) : cap S reg c l = none := by
  refine Classical.byContradiction fun hc => ?_
  obtain ⟨m, x, -, hx, hxe⟩ := cap_present hc
  obtain ⟨z, hz, za, hzl, -⟩ := eff_present (allows_present hxe)
  obtain ⟨g, hg, ga⟩ := hv
  have gm : g.mode = .modify := by
    have := hl.1.1.guarded e he ⟨g, hg, ga⟩
    rw [show S.A[e.guarded]? = some g from hg] at this; exact this.1
  have hgl : l ∈ g.footprint := by unfold S3.afp at hm; rw [hg] at hm; exact hm
  have hng : x ≠ e.guarded := by
    have hf : NotGuarded S reg x := by cases hx with | base h => exact h | held h => exact h
    exact hf e he ⟨g, hg, ga⟩
  have hno : NoCoveringDesc S e.guarded := hl.1.2 e he ⟨g, hg, ga⟩ hn
  by_cases h₁ : e.guarded ∈ S.flat.ancs x
  · exact hno x (List.mem_range.2 (lt_of_getElem? (show S.A[x]? = some z from hz))) ⟨h₁, ⟨z, hz, za⟩, l, by unfold S3.afp; rw [show S.flat.A[x]? = some z from hz]; exact hzl, hm⟩
  · by_cases h₂ : x ∈ S.flat.ancs e.guarded
    · have := (effective_iff (show S.A[x]? = some z from hz) za hzl).2.1 ⟨e.guarded, g, hg, outstandingUse_iff.2 ⟨g, hg, ga, h₂, hgl⟩, gm⟩
      rw [show effective S.flat x l = none from this] at hxe; exact hxe
    · have := (hk.1.2.1.1.1 e.guarded x g z l (Ne.symm hng) hg hz ga za hgl hzl h₁ h₂).1
      rw [gm] at this; cases this

end

section
variable {st st' : Shared} {a i l : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {e : SyncEntry}

/-- **Nobody changes the protected contents while the lock is available** (B7.19–20; S2 C22.6, C45): the request of any context, the owner of the lock included, alters no protected ordinary leaf, since it would exercise a right there. A by-value creation is judged on its sources, which hold no such leaf. -/
theorem available_still (hk : KInvCA st.S) (hs : Succ a d st o w st') (hv : ∀ c, cap st.S st.L.reg c l = none) (ho : Ordinary Θ l) (hsend : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ boards st.S vs, l ∉ region (Placing st.S (s.at st.S.P.length)) v.1) : ¬ d.Alters st.S l := by
  obtain ⟨hpre, he, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hF := hk.1.1.1
  have free : ∀ {b m}, ExerFree st.S st.L.reg a b m → Access.Allows (effective st.S.flat b l) m → False := fun hx h => by
    have := cap_covers_of hF hx h
    rw [hv a] at this; exact this
  have right : ∀ {q}, HasRightFree (st.S, st.L.reg) a .modify q → l ∉ region st.S q := fun ⟨b, _, hx, h⟩ hl => free hx (h l hl)
  have enc : ∀ {lbl}, lbl ∈ labels st a d o → RightsReadFree Θ.ks Θ.L st.kern lbl := fun hm => (hs.2.1.1 he o hs.1 _ hm).2.2
  cases d <;> first | exact id | skip
  case write b p vs =>
    intro hl
    exact free (enc (List.mem_singleton.2 rfl)) (by rw [show effective st.S.flat b l = _ from hpre.effectiveModify l hl]; exact .inr rfl)
  case endV p => exact right (enc (List.mem_singleton.2 rfl)).1
  case store b p ord vs =>
    intro hl
    exact free (m := .observe) (enc (List.mem_singleton.2 rfl)) (allows_observe (hpre.o11.effectivePresent l hl))
  case rmw b p ord f args =>
    intro hl
    obtain ⟨l', sz, al, hr, hd, -⟩ := (hpre 0).discipline
    have hl : l ∈ region st.S p := hl
    rw [hr] at hl
    cases List.mem_singleton.1 hl
    exact ho.1 (by unfold AtomicLeaf; rw [hd]; rfl)
  case cas b p sc fl q e n =>
    intro hl
    have hl : l ∈ region st.S p := hl
    have h := hpre.2
    cases hu : unitOf (region st.S p) with
    | none => rw [hu] at h; exact h
    | some l' =>
      rw [hu] at h
      rw [unitOf_eq hu] at hl
      cases List.mem_singleton.1 hl
      obtain ⟨sz, al, hd⟩ := h.atomic
      exact ho.1 (by unfold AtomicLeaf; rw [hd]; rfl)
  case transfer b src b' dst =>
    have h := enc (List.mem_singleton.2 rfl)
    exact fun hl => hl.elim (right h.1) (right h.2.1)
  case install x b p =>
    have h := enc (List.mem_singleton.2 rfl)
    intro e
    have e : l = p := e
    subst e
    exact right h.1 (mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩)
  case launch ps s vs => exact fun ⟨v, hm, hl⟩ => hsend ps s vs rfl v hm hl

end

/-- **The invariant of the protected contents**, asked where the entry is available (B7.19–20; B7.1): `I` speaks of the contents of the protected leaves. While the lock is held, its holder can break it, and has to restore it before the release. -/
def Protects (I : List (Option Nat) → Prop) (i : Nat) (st : Shared) : Prop := OptP (st.L.reg[i]?) (fun e => e.Live st.S → e.grant = none → I ((st.S.flat.afp e.guarded).map st.V)) True

section
variable {st st' : Shared} {a c i : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {e : SyncEntry} {I : List (Option Nat) → Prop}

/-- What the holder of a fresh grant finds (B7.19–20): the invariant, on the contents that it reads through its grant. -/
theorem protects_gain (h : Protects I i st) (he : st.L.reg[i]? = some e) (hv : e.Live st.S) (hn : e.grant = none) (hV : st'.V = st.V) : I ((st.S.flat.afp e.guarded).map st'.V) := by
  unfold Protects at h; rw [he] at h
  rw [hV]; exact h hv hn

/-- What the release owes (B7.21): the invariant, before the entry is available again. An abandoned grant leaves nothing to rely on. -/
theorem protects_release {m g : Nat × Nat} (hs : Succ c (.mutex (.unlock m g) : Demand Θ) st o w st') (hi : lockAt Θ.L st.S st.L.reg m.2 = some i) (he : st.L.reg[i]? = some e) (hI : I ((st'.S.flat.afp e.guarded).map st.V)) : Protects I i st' := by
  obtain ⟨i', e', h₁, h₂, -, -, -, -, -, h₃, h₄⟩ := unlock_effect hs
  cases hi.symm.trans h₁
  cases he.symm.trans h₂
  unfold Protects
  rw [h₃, List.getElem?_set_self (lt_of_getElem? he), h₄]
  exact fun _ _ => hI

/-- **Every other step keeps the invariant of an available lock** (B7.19–20; B7.1), the entry being the same before and after. -/
theorem protects_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hl : LibInv Θ.L st.kern) (hs : Succ a d st o w st') (he : st.L.reg[i]? = some e) (he' : st'.L.reg[i]? = some e) (hord : ∀ l ∈ st.S.flat.afp e.guarded, Ordinary Θ l)
    (hsend : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ boards st.S vs, ∀ l ∈ st.S.flat.afp e.guarded, l ∉ region (Placing st.S (s.at st.S.P.length)) v.1) (h : Protects I i st) : Protects I i st' := by
  unfold Protects at h ⊢
  rw [he] at h; rw [he']
  intro hv hn
  have hel := List.mem_of_getElem? he
  obtain ⟨z, hz, za⟩ := hv
  have hlt : e.guarded < st.S.A.length := hl.1.1.regBound e hel
  obtain ⟨y, hy, ya⟩ := active_before hs hlt ⟨z, hz, za⟩
  have hfp := (succ_auth hs hy hz za).footprint
  have hafp : st'.S.flat.afp e.guarded = st.S.flat.afp e.guarded := by unfold S3.afp; rw [hz, hy]; exact hfp
  rw [hafp]
  have hI := h ⟨y, hy, ya⟩ hn
  have hV : (st.S.flat.afp e.guarded).map st'.V = (st.S.flat.afp e.guarded).map st.V := List.map_congr_left fun l hm => by
    have hcap := available_isolated hk hl hel ⟨y, hy, ya⟩ hn hm
    have hly : l ∈ y.footprint := by unfold S3.afp at hm; rw [hy] at hm; exact hm
    obtain ⟨h₁, h₂⟩ := hk.1.1.2.footprints _ y hy l hly
    exact (unaltered hk hs h₂ h₁ (available_still hk hs hcap (hord l hm) fun ps s vs e v hv => hsend ps s vs e v hv l hm) (covered_usable hk' (show st'.S.A[e.guarded]? = some z from hz) za (hfp ▸ hly)).2.2).2
  rw [hV]; exact hI

end

/-! ## The construction (B7.19; S2 C12, C13) -/

/-- **A lock value in place, before its registration** (B7.19; S2 C12, C13), in the reference layout: the value `m` is a local of the frame `f`, with its root authority `a`, from which nothing derives; its slot `h` stores one derived authority, `g`, on a separate storage, that the value can own, but not the slot; nothing derives from it; its controller `l` is an initialized `Atomic` leaf that can be shared. No live entry has `g`. These are facts of the state, one by one: none of them is a condition of the operation itself. -/
structure Mounted (Θ : Contracts) (st : Shared) (f m h l g a : Nat) : Prop where
  value : Local st.S f a m
  slot : slotAt Θ.L st.S m = some h
  control : controllerAt Θ.L st.S m = some l
  leaf : isLeaf st.S.P l
  guard : ∃ y, st.S.A[g]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.origin ≠ none ∧ y.holder = .place h ∧ StoredOK st.S.P y ∧ ∀ x ∈ y.footprint, x ∉ region st.S m
  only : ∀ j z, st.S.A[j]? = some z → z.active = true → z.holder = .place h → j = g
  untouched : Childless st.S g
  init : ∀ x ∈ region st.S m, st.S.I x = .init
  fresh : ∀ e ∈ st.L.reg, e.Live st.S → e.guarded ≠ g
  arenas : st.L.ar = []
  shared : Θ.ks.toK.SharedMutable l
  atomic : AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l

section
variable {st : Shared} {c f h l a : Nat} {m : Nat × Nat} {g : Nat}

/-- **The registration of a lock value in place is legal** (B7.19; S2 C13, C22): each of the eleven conditions follows, whatever other locks are registered. It creates no right, and the protected contents have to satisfy their invariant from there on. -/
theorem mounted_legal (hk : KInvCA st.S) (hl : LibInv Θ.L st.kern) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.stk c) (h₀ : Mounted Θ st f m.2 h l g a) : Legal c (.mutex (.create m) : Demand Θ) st := by
  obtain ⟨y, hy, ya, ym, yo, yh, ys, yd⟩ := h₀.guard
  have hw : WF3 st.S.flat := hk.1.1.2
  have hfr := SC.mem_frames_of hf
  have hslot : parentOf st.S.P h = some m.2 := by
    have := List.mem_of_getElem? h₀.slot
    simpa [kids] using (List.mem_filter.1 this).2
  have hctl : parentOf st.S.P l = some m.2 := by
    have := List.mem_of_getElem? h₀.control
    simpa [kids] using (List.mem_filter.1 this).2
  have hguard : guardOf Θ.L st.S m.2 = some g := by
    unfold guardOf; rw [h₀.slot]
    show stored st.S h = some g
    have hg : HeldBy st.S g h := ⟨y, hy, ya, yo, yh⟩
    unfold stored
    cases hs : (List.range st.S.A.length).find? fun x => decide (HeldBy st.S x h) with
    | none => exact absurd (decide_eq_true hg) (List.find?_eq_none.1 hs g (List.mem_range.2 (lt_of_getElem? hy)))
    | some x =>
      obtain ⟨z, hz, za, -, zh⟩ : HeldBy st.S x h := of_decide_eq_true (List.find?_some (p := fun x => decide (HeldBy st.S x h)) hs)
      exact congrArg some (h₀.only x z hz za zh)
  have hco : ControlOf Θ.L st.S ⟨g, none⟩ = some l := (controller_of (e := ⟨g, none⟩) hguard).trans h₀.control
  have hmo : mutexOf st.S g = some m.2 := by unfold mutexOf; rw [hy, Option.map_some, yh]; exact hslot
  have hu : st.S.flat.Usable m.2 := h₀.value.usable hfr
  have part : ∀ {x}, parentOf st.S.P x = some m.2 → partOf st.S.P x m.2 := fun {x} hx => ⟨by
    unfold parentOf at hx
    cases hp : st.S.P[x]? with
    | none => rw [hp] at hx; cases hx
    | some => exact lt_of_getElem? hp, .inr (by rw [chain_cons hx (hw.parent_lt hx).1]; exact .head _)⟩
  have hum : ∀ {x}, partOf st.S.P x m.2 → st.S.flat.Usable x := fun hx => usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) hx hu
  have hlm : l ∈ region st.S m.2 := mem_footprint.2 ⟨(part hctl).1, h₀.leaf, part hctl⟩
  obtain ⟨xa, xe, -⟩ := h₀.value.right hk ht
  have hxg : (st.S.view c).ExercisableAt g .modify := .held hy ya (by rw [ym]; exact Mode.le_refl _) yh xa fun x hx => by
    rw [show effective (st.S.view c) a x = effective st.S.flat a x from rfl, xe x (footprint_sub (s := st.S.flat) hw (part hslot) hx)]; exact .inr rfl
  obtain ⟨-, -, hsole⟩ := sole_guards_base (S := st.S) ⟨hk.1.1.1, hk.1.1.2, hk.1.2.1.1.1, hk.1.2.1.1.2.1, hk.1.2.1.1.2.2.1, hk.1.2.1.2.2, hk.2.1, hk.2.2⟩ (h₀.value.sole hlm)
  have hal : a < st.S.A.length := by obtain ⟨z, hz, -⟩ := h₀.value.root; exact lt_of_getElem? hz
  -- a live entry has another controller, since it has another guarded authority
  have hctlu : ∀ e ∈ st.L.reg, e.Live st.S → ControlOf Θ.L st.S e ≠ some l := fun e he hv hc => by
    obtain ⟨z, hz, za⟩ := hv
    unfold ControlOf at hc
    rw [show st.S.A[e.guarded]? = some z from hz, Option.map_some] at hc
    cases zh : z.holder with
    | frame n => rw [zh] at hc; cases hc
    | place h' =>
      rw [zh] at hc; dsimp only at hc
      cases hp : parentOf st.S.P h' with
      | none => rw [hp] at hc; cases hc
      | some m' =>
        rw [hp] at hc; dsimp only at hc
        split at hc
        · rename_i hs
          have hl' : parentOf st.S.P l = some m' := by simpa [kids] using (List.mem_filter.1 (List.mem_of_getElem? hc)).2
          cases hctl.symm.trans hl'
          cases (show slotAt Θ.L st.S m.2 = some h' from hs).symm.trans h₀.slot
          exact h₀.fresh e he ⟨z, hz, za⟩ (h₀.only _ z hz za zh)
        · cases hc
  have hcov : NoCoveringDesc st.S g := fun j _ ⟨hj, _⟩ => h₀.untouched.not_anc _ j (Nat.lt_succ_self j) hj
  have hfa : NotGuarded st.S st.L.reg a := by
    obtain ⟨z, hz, -, -, -, zh, -⟩ := h₀.value.root; exact frame_unguarded hl ⟨z, hz, zh⟩
  have hfg : NotGuarded st.S st.L.reg g := fun e he hv e' => h₀.fresh e he hv e'.symm
  have hpre : NewMutexPre Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g := by
    refine ⟨?_, hxg, ?_, ?_, ?_, ?_, ?_, h₀.fresh, ?_, ?_, hcov, ?_⟩
    · rw [hy]; exact ⟨ya, ym, by rw [yh]; exact hum (part hslot)⟩
    · rw [hco]; exact ⟨hum (part hctl), h₀.leaf⟩
    · rw [hmo]; intro x hx; unfold S3.afp at hx; rw [show st.S.flat.A[g]? = some y from hy] at hx; exact yd x hx
    · rw [hmo]; exact h₀.init
    · rw [hy]; exact fun _ => ys
    · rw [hco]; exact h₀.shared
    · rw [h₀.arenas]; exact List.not_mem_nil
    · rw [hco]; exact hctlu
    · rw [hco]; exact ⟨a, List.mem_range.2 hal, xa, xe l hlm, fun b _ hb => hsole b hb⟩
  have hxf : ExerFree st.S st.L.reg c a .modify := by
    cases xa with
    | base h₁ h₂ h₃ h₄ => exact .base hfa h₁ h₂ h₃ h₄
    | held h₁ _ _ h₄ => obtain ⟨z, hz, -, -, -, zh, -⟩ := h₀.value.root; cases hz.symm.trans h₁; rw [zh] at h₄; cases h₄
  refine ⟨by show OptP (guardOf Θ.L st.S m.2) _ False; rw [hguard]; exact hpre, ?_, by show OptP (controllerAt Θ.L st.S m.2) _ False; rw [h₀.control]; exact h₀.atomic⟩
  intro _ o _ lbl hlb
  have hlb : lbl ∈ (guardOf Θ.L st.S m.2).toList.map (.newMutex c ·) := hlb
  rw [hguard] at hlb
  cases List.mem_singleton.1 hlb
  refine ⟨trivial, ?_, ?_, ?_⟩
  · intro j _
    cases hj : st.kern.2.1[j]? with
    | none => trivial
    | some x =>
      intro hx
      cases hct : ControlOf Θ.L st.kern.1 x with
      | none => trivial
      | some ctl =>
        intro hf
        have hf : ControlOf Θ.L st.S ⟨g, none⟩ = some ctl := hf
        cases hco.symm.trans hf
        exact absurd hct (hctlu x (List.mem_of_getElem? hj) hx)
  · exact .held hfg hy ya (by rw [ym]; exact Mode.le_refl _) yh hxf fun x hx => by
      rw [show effective st.kern.1.flat a x = _ from xe x (footprint_sub (s := st.S.flat) hw (part hslot) hx)]; exact .inr rfl
  · show OptP (ControlOf Θ.L st.S ⟨g, none⟩) _ False
    rw [hco]; exact ⟨a, List.mem_range.2 hal, hxf, xe l hlm, fun b _ hb => hsole b hb⟩

end

/-! ## Recovery (B7.21; S2 C18, C48) -/

section
variable {st st' : Shared} {c : Nat} {m : Nat × Nat} {o : Obs} {w : Edge × Option LVal}

/-- **What a recovery changes, and what it asks** (B7.21; S2 C18): the entry records no grant any more, whatever it recorded before; no right, no content changes. The context exercises `Modify` on the `guarded` authority, no active derivative of it covers a protected leaf, and it has a right on the controller. With an empty footprint the second condition says nothing of a grant that is still active. -/
theorem recover_effect (hs : Succ c (.mutex (.recover m) : Demand Θ) st o w st') :
    ∃ i e, lockAt Θ.L st.S st.L.reg m.2 = some i ∧ st.L.reg[i]? = some e ∧ (st.S.view c).ExercisableAt e.guarded .modify ∧ NoCoveringDesc st.S e.guarded ∧ CtrlRight Θ.L st.S e (st.S.view c).top ∧
      st'.S = st.S ∧ st'.L.reg = st.L.reg.set i { e with grant := none } ∧ st'.V = st.V := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases hi : lockAt Θ.L st.S st.L.reg m.2 with
  | none => rw [show KPre c (.mutex (.recover m) : Demand Θ) st = OptP (lockAt Θ.L st.S st.L.reg m.2) _ False from rfl, hi] at hpre; exact hpre.elim
  | some i =>
    rw [show KPre c (.mutex (.recover m) : Demand Θ) st = OptP (lockAt Θ.L st.S st.L.reg m.2) _ False from rfl, hi] at hpre
    obtain ⟨e, he, h₁, h₂, -, h₃⟩ := hpre
    refine ⟨i, e, rfl, he, h₁, h₂, h₃, hS, ?_, hs.2.2.2.1⟩
    rw [hs.2.2.2.2.1]; show SyncReg.grants _ (lockAt Θ.L st.S st.L.reg m.2) _ = _; rw [hi]; exact grants_get he

/-- **In an accepted program a recovery erases no acquisition that is still in force** (B7.21; S2 C48): the recorded grant, if there is one, has ended, even where it protects no leaf. The operation itself does not ask for it. -/
theorem concurrent_recovery {N : Concert Θ Empty} {D : Roster → Dom Θ Empty} {μ : Mach} {P : Program Θ Empty} (hS : SafeConcurrent N D (Ext.empty Θ) μ P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) μ) (.running P.init) h (.running σ))
    {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hreq : request P q = some (.core (.mutex (.recover m)))) {i g : Nat} {e : SyncEntry} (hi : lockAt Θ.L σ.st.S σ.st.L.reg m.2 = some i) (he : σ.st.L.reg[i]? = some e) (hg : e.grant = some g) : ¬ σ.st.S.flat.Active g := by
  obtain ⟨ρ, -, -, h⟩ := concurrent_orderly hS hr hq hreq
  exact h i e g hi he hg

end

/-! ## The classes of the accesses (B7.22; S2 C35–C42) -/

section
variable {st st' : Shared} {c a p : Nat} {o : Obs} {w : Edge × Option LVal}

/-- **An atomic load** (B7.22, first row; S2 C37, C40): one `Atomic` leaf, initialized, with an order of its row; an exercise in `Observe` is enough. -/
theorem load_class {ord : MemOrder} (h : Legal c (.observe a p ord : Demand Θ) st) : ∃ l, region st.S p = [l] ∧ AtomicLeaf Θ.ks l ∧ st.S.I l = .init ∧ LoadOrderOK ord ∧ (st.S.view c).ExercisableAt a .observe := by
  have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord) False := h.1
  cases hu : unitOf (region st.S p) with
  | none => rw [hu] at h₀; exact h₀.elim
  | some l =>
    rw [hu] at h₀
    obtain ⟨sz, al, hd⟩ := h₀.atomic
    exact ⟨l, unitOf_eq hu, by unfold AtomicLeaf; rw [hd]; rfl, h₀.read.init l (.head _), h₀.order, h₀.read.exercisable⟩

/-- **An ordinary access to an `Atomic` leaf asks for the exclusive right** (B7.22; S2 C36, C42): `Modify`, exercisable and effective there, for a read as for a write. -/
theorem ordinary_atomic {l : Nat} (hl : l ∈ region st.S p) (hat : AtomicLeaf Θ.ks l) : (Legal c (.readV a p : Demand Θ) st → (st.S.view c).ExercisableAt a .modify ∧ effective (st.S.view c) a l = some .modify) ∧
    ∀ vs, Legal c (.write a p vs : Demand Θ) st → (st.S.view c).ExercisableAt a .modify ∧ effective (st.S.view c) a l = some .modify :=
  ⟨fun h => h.2.2.2.2.1 l hl hat, fun _ h => ⟨(h.1 : Write3Pre _ _ _).exercisable, (h.1 : Write3Pre _ _ _).effectiveModify l hl⟩⟩

/-- **The two orders of a CAS are checked apart, whatever the branch** (B7.22, second and third rows; S2 C39, C40): that of a read-modify-write for the success, that of a load for the failure. An order that is out of its row is a static refusal, on the branch that is not taken too. -/
theorem cas_orders {sc fl : MemOrder} {q : Θ.CmpOp} {e n : Nat} (h : Legal c (.cas a p sc fl q e n : Demand Θ) st) : RMWOrderOK sc ∧ LoadOrderOK fl ∧ ∃ l, region st.S p = [l] ∧ AtomicLeaf Θ.ks l := by
  obtain ⟨h₁, h₂⟩ : CasOrdersOK sc fl ∧ OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l fl) False := h.1
  cases hu : unitOf (region st.S p) with
  | none => rw [hu] at h₂; exact h₂.elim
  | some l =>
    rw [hu] at h₂
    obtain ⟨sz, al, hd⟩ := h₂.atomic
    exact ⟨h₁.1, h₂.order, l, unitOf_eq hu, by unfold AtomicLeaf; rw [hd]; rfl⟩

/-- **A CAS that fails is a load** (B7.22; S2 C37, C39): it changes nothing, gives no right, records no grant, and goes to the failure branch with the value read. This holds of a spurious failure too. -/
theorem cas_failure {sc fl : MemOrder} {q : Θ.CmpOp} {e n v : Nat} (hs : Succ c (.cas a p sc fl q e n : Demand Θ) st (.cas v false) w st') : st' = st ∧ w = (.casFailure, some (.data [v])) := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨S', V', L'⟩ := st'
  refine ⟨?_, hs.2.2.2.2.2⟩
  have h₁ : S' = st.S := hS
  have h₂ : V' = st.V := hs.2.2.2.1
  have h₃ : L' = st.L := hs.2.2.2.2.1
  rw [h₁, h₂, h₃]

/-- **A CAS that succeeds is one read-modify-write** (B7.22; S2 C39): the same step reads and modifies, on the same leaf; it keeps the rights, and records no grant. -/
theorem cas_success {sc fl : MemOrder} {q : Θ.CmpOp} {e n v : Nat} (hs : Succ c (.cas a p sc fl q e n : Demand Θ) st (.cas v true) w st') : st'.S.A = st.S.A ∧ st'.L = st.L ∧ w = (.normal, some (.data [v])) ∧ ∃ l, region st.S p = [l] ∧ st'.S.I l = .init := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  obtain ⟨-, -, l, hl, -⟩ := cas_orders (Θ := Θ) (c := c) (a := a) (p := p) (st := st) (sc := sc) (fl := fl) (q := q) (e := e) (n := n) ⟨(kout_ok hs.1 hs.2.2.1).1, hs.2.1⟩
  have hS : st'.S = writeSharedCEff st.S c (region st.S p) := hS
  refine ⟨by rw [hS]; rfl, hs.2.2.2.2.1, hs.2.2.2.2.2, l, hl, ?_⟩
  rw [hS]; show (if l ∈ region st.S p then InitSt.init else _) = _
  exact ite_eq_left (by rw [hl]; exact .head _)

end

/-! ## On each accepted prefix (B7.19–20; S2 C21, C22) -/

/-- **The registries are coherent at each prefix of an accepted program** (B7.19–20; S2 C21, C22, C51.1): its public history is an encapsulated one, so each live entry has its `guarded` in place and its own controller, whether its value has moved or not; an available entry has no covering derivative; and each registered identity exists, that of a dead entry included. -/
theorem concurrent_locks {N : Concert Θ Empty} {D : Roster → Dom Θ Empty} {μ : Mach} {P : Program Θ Empty} (hS : SafeConcurrent N D (Ext.empty Θ) μ P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) μ) (.running P.init) h (.running σ)) :
    (∃ lbls, EncapsulatedTrace Θ.pm Θ.ks Θ.L P.initShared.kern lbls σ.st.kern) ∧ SyncInv Θ.L σ.st.S σ.st.L.reg σ.st.L.ar ∧ GrantDiscipline σ.st.S σ.st.L.reg ∧ ∀ e ∈ σ.st.L.reg, e.guarded < σ.st.S.A.length := by
  have hf := (hS.accepted fun _ => none).formed
  have ht := run_public (Ext.empty_lawful μ) hr rfl _ (.inl rfl)
  have hl := (trace_inv hf.disjoint ht.restricted (init_contentInv hf).1.kernel (init_library hf)).2
  exact ⟨⟨_, ht⟩, hl.1.1, hl.1.2, hl.1.1.regBound⟩

end Ern.ControlFlow
