import Ern.ControlFlow.ObsResults
import Ern.MemoryModel.Access.Rename.Derived

/-!
# Renaming of the identities of authorities

Exploratory formalization of the design text of the evaluation model, section B1.5, P26, with
the renamings of `specs/ERN_Memory_Model_Specification_v0.1.md` §49, last paragraph, and the
operation `derive` of §60 run by a context (C2). The design text is not normative; the frozen
specifications prevail.

* `swapRen`: the transposition of two identities, a renaming of §49.
* `SCRen`: two states of the reference related by a renaming of the identities of authorities;
  it is the relation `SRel` of §49 on the kernel components, places not renamed, with the same
  contexts. `SCRen.active`, `SCRen.mem_D`, `SCRen.auth`: it keeps the validity, the dependencies,
  the holders, the modes and the origins.
* `IdMarks`, `EnvRen`, `StoreRen`, `Res.renIds`, `ThreadRen`, `EStateRen`, `CfgRen`, `CfgEquiv`:
  the renaming on the environments, the logical store, the results and the configurations of the
  instance. The environments and the store hold numbers: the variables and the leaves that hold
  an identity of authority are a datum, `IdMarks`; a number at another position is not renamed.
  The registries are required equal and the programs are not renamed: a renaming that moves an
  identity a registry or a program holds is outside the fragment.
* `IdsBound`: named premise, the origins and the dependencies of a state name authorities of
  the state.
* `derive_two_orders`, `scRen_swap`, `derive_orders_cfgRen`: two `derive` taken in both orders
  from one state lead to two states that differ by the order of the two new authorities, and to
  two configurations related by the transposition of the two new identities.

Nothing here is used by the composition of the safety or by the coherence of the logical store.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Rename Ern.ConcurrencyModel

/-! ## The transposition of two identities (Spec 1 §49, last paragraph) -/

/-- The transposition of `i` and `j`. -/
def swapNat (i j x : Nat) : Nat := if x = i then j else if x = j then i else x

theorem swapNat_left (i j : Nat) : swapNat i j i = j := by
  unfold swapNat
  simp only [↓reduceIte]

theorem swapNat_right (i j : Nat) : swapNat i j j = i := by
  unfold swapNat
  if h : j = i then simp only [h, ↓reduceIte] else simp only [h, ↓reduceIte]

theorem swapNat_of_ne {i j x : Nat} (hi : x ≠ i) (hj : x ≠ j) : swapNat i j x = x := by
  unfold swapNat
  simp only [hi, hj, ↓reduceIte]

theorem swapNat_swapNat (i j x : Nat) : swapNat i j (swapNat i j x) = x := by
  if hi : x = i then
    subst hi
    rw [swapNat_left, swapNat_right]
  else if hj : x = j then
    subst hj
    rw [swapNat_right, swapNat_left]
  else
    rw [swapNat_of_ne hi hj, swapNat_of_ne hi hj]

/-- The transposition of two identities as a renaming (Spec 1 §49, last paragraph). -/
def swapRen (i j : Nat) : Ren :=
  ⟨swapNat i j, swapNat i j, swapNat_swapNat i j, swapNat_swapNat i j⟩

/-! ## The renaming on the states of the reference (B1.5, P26; Spec 1 §49) -/

/-- Two states of the reference related by a renaming `α` of the identities of authorities
(B1.5, P26; Spec 1 §49, last paragraph; C2): the same contexts, and the kernel components
related by `SRel`, places not renamed. The index of an authority, its origin and the
dependencies are renamed; the holders, the modes, the footprints and the pinning obligations are
kept. -/
structure SCRen (α : Ren) (s s' : SC) : Prop where
  C : s'.C = s.C
  rel : SRel Ren.id α s.flat s'.flat

/-- **B1.5, P26**: the renaming keeps the validity of an authority. -/
theorem SCRen.active {α : Ren} {s s' : SC} (h : SCRen α s s') (x : Nat) :
    s'.flat.Active (α.f x) ↔ s.flat.Active x := h.rel.active x

/-- **B1.5, P26**: the renaming keeps the dependencies of a place. -/
theorem SCRen.mem_D {α : Ren} {s s' : SC} (h : SCRen α s s') (q x : Nat) :
    α.f x ∈ s'.D q ↔ x ∈ s.D q := h.rel.mem_D q x

theorem holder_ren_id (o : Holder) : o.ren Ren.id = o := by cases o <;> rfl

theorem place_ren_id (pl : Place) : pl.ren Ren.id = pl := by
  obtain ⟨p, o, k⟩ := pl
  cases p <;> cases o <;> rfl

/-- **B1.5, P26**: the renamed authority has the same holder, mode and validity, and the renamed
origin. -/
theorem SCRen.auth {α : Ren} {s s' : SC} (h : SCRen α s s') {x : Nat} {y : Authority}
    (hy : s.A[x]? = some y) :
    ∃ y', s'.A[α.f x]? = some y' ∧ y'.holder = y.holder ∧ y'.mode = y.mode ∧
      y'.origin = y.origin.map α.f ∧ y'.active = y.active := by
  have hr := h.rel.A x
  have hy' : s.flat.A[x]? = some y := hy
  rw [hy'] at hr
  show ∃ y', s'.flat.A[α.f x]? = some y' ∧ _
  generalize s'.flat.A[α.f x]? = z at hr
  cases hr with
  | some hr' => exact ⟨_, rfl, hr'.holder.trans (holder_ren_id _), hr'.mode, hr'.origin, hr'.active⟩

/-- Named premise (Spec 1 §42, §44, §49.5): the origins of the authorities of the state and its
dependencies name authorities of the state. -/
structure IdsBound (s : SC) : Prop where
  origin : ∀ (x : Nat) (y : Authority) (o : Nat), s.A[x]? = some y → y.origin = some o →
    o < s.A.length
  deps : ∀ q x, x ∈ s.D q → x < s.A.length

theorem authRel_self {α : Ren} {y : Authority} (h : y.origin.map α.f = y.origin) :
    AuthRel Ren.id α y y :=
  ⟨rfl, h.symm, by rw [show y.footprint.map Ren.id.f = y.footprint from List.map_id' _],
    (holder_ren_id _).symm, rfl⟩

/-- **B1.5, P26; Spec 1 §49**: a state with two more authorities, whose origins are authorities
of the state, and the state with the same two authorities in the other order are related by the
transposition of the two new identities. The premise `IdsBound` says that no origin and no
dependency of the state names one of the two new identities. -/
theorem scRen_swap {s : SC} (hb : IdsBound s) {y₁ y₂ : Authority} {a₁ a₂ : Nat}
    (ho₁ : y₁.origin = some a₁) (ho₂ : y₂.origin = some a₂) (h₁ : a₁ < s.A.length)
    (h₂ : a₂ < s.A.length) :
    SCRen (swapRen s.A.length (s.A.length + 1)) { s with A := s.A ++ [y₁, y₂] }
      { s with A := s.A ++ [y₂, y₁] } := by
  have hfix : ∀ x, x < s.A.length → swapNat s.A.length (s.A.length + 1) x = x :=
    fun x hx => swapNat_of_ne (Nat.ne_of_lt hx) (Nat.ne_of_lt (Nat.lt_succ_of_lt hx))
  have hl : ∀ ys : List Authority, (s.A ++ ys).length = s.A.length + ys.length :=
    fun ys => List.length_append
  have g0 : ∀ u v : Authority, (s.A ++ [u, v])[s.A.length]? = some u := fun u v => by
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  have g1 : ∀ u v : Authority, (s.A ++ [u, v])[s.A.length + 1]? = some v := fun u v => by
    rw [List.getElem?_append_right (Nat.le_succ _),
      (Nat.add_sub_cancel_left s.A.length 1 : s.A.length.succ - s.A.length = 1)]
    rfl
  refine ⟨rfl, ⟨rfl, rfl, ⟨rfl, fun q => ?_, fun _ _ => rfl⟩, fun _ => rfl,
    ?_, fun x => ?_, fun x hx => ?_, fun q => ?_, fun _ => rfl, fun o => ?_⟩⟩
  · show s.P[q]? = (s.P[q]?).map (Place.ren Ren.id)
    cases s.P[q]? with
    | none => rfl
    | some pl => exact congrArg some (place_ren_id pl).symm
  · show (s.A ++ [y₂, y₁]).length = (s.A ++ [y₁, y₂]).length
    rw [hl, hl]
    rfl
  · show Option.Rel _ ((s.A ++ [y₁, y₂])[x]?)
      ((s.A ++ [y₂, y₁])[swapNat s.A.length (s.A.length + 1) x]?)
    if hx : x < s.A.length then
      rw [hfix x hx, List.getElem?_append_left hx, List.getElem?_append_left hx,
        List.getElem?_eq_getElem hx]
      refine .some (authRel_self ?_)
      cases ho : s.A[x].origin with
      | none => rfl
      | some o =>
        exact congrArg some (hfix o (hb.origin x _ o (List.getElem?_eq_getElem hx) ho))
    else if hx0 : x = s.A.length then
      subst hx0
      rw [swapNat_left, g0, g1]
      exact .some (authRel_self (by rw [ho₁]; exact congrArg some (hfix a₁ h₁)))
    else if hx1 : x = s.A.length + 1 then
      subst hx1
      rw [swapNat_right, g1, g0]
      exact .some (authRel_self (by rw [ho₂]; exact congrArg some (hfix a₂ h₂)))
    else
      have hge : s.A.length + 2 ≤ x := by omega
      rw [swapNat_of_ne hx0 hx1, List.getElem?_eq_none (by rw [hl]; exact hge),
        List.getElem?_eq_none (by rw [hl]; exact hge)]
      exact .none
  · have hx' : s.A.length + 2 ≤ x := (hl [y₁, y₂]) ▸ hx
    exact swapNat_of_ne (by omega) (by omega)
  · show (s.D q).Perm ((s.D q).map (swapNat s.A.length (s.A.length + 1)))
    rw [show (s.D q).map (swapNat s.A.length (s.A.length + 1)) = s.D q from
      (List.map_congr_left fun x hx => hfix x (hb.deps q x hx)).trans (List.map_id' _)]
  · show Option.Rel _ (s.pins[o]?) (s.pins[o]?)
    cases s.pins[o]? with
    | none => exact .none
    | some ob =>
      exact .some ⟨rfl, by rw [show ob.leaves.map Ren.id.f = ob.leaves from List.map_id' _], rfl⟩

/-! ## Two `derive` in both orders (Spec 1 §60; C2) -/

/-- The authority a successful `derive` of context `c` adds (Spec 1 §60, `ok` effect; C2): of
origin `a`, footprint `rg` and mode `m`, held by the current frame of `c`, active. -/
def derivedAuth (s : SC) (c a : Nat) (rg : List Nat) (m : Mode) : Authority :=
  ⟨m, some a, rg, .frame (s.view c).top, true⟩

/-- **Spec 1 §60; C2**: a successful `derive` of context `c` has a source of the state, `c` is
live, and the state after it is the state with the new authority, of the next identity. -/
theorem derive_ok {k : K} {s s' : SC} {c a : Nat} {rg : List Nat} {m : Mode}
    (h : opStepC k (.derive a rg m) c s (.ok s')) :
    a < s.A.length ∧ s.Live c ∧ s' = { s with A := s.A ++ [derivedAuth s c a rg m] } := by
  have hl := opStepC_live h
  obtain ⟨o₃, hR, ho⟩ := h
  cases o₃ with
  | ok t =>
    obtain ⟨hp, rfl⟩ := Guarded.ok_iff.1 hR
    cases ho
    obtain ⟨y, hy, -⟩ := hp.active
    exact ⟨(List.getElem?_eq_some_iff.1 hy).1, hl, rfl⟩
  | reject => cases ho
  | fail => cases ho

/-- The current frame of a live context depends on the contexts only (C2). -/
theorem view_top_congr {s t : SC} (hC : t.C = s.C) {c : Nat} (hl : s.Live c) :
    (t.view c).top = (s.view c).top := by
  have e1 : t.stk = s.stk := by funext d; unfold SC.stk; rw [hC]
  have e2 : t.frames = s.frames := by unfold SC.frames; rw [e1, hC]
  have hl' : t.Live c := by unfold SC.Live at hl ⊢; rw [hC]; exact hl
  unfold S3.top SC.view
  simp only [hl, hl', ↓reduceIte, e1, e2]

/-- The authority a `derive` adds depends on the contexts of the state only (C2). -/
theorem derivedAuth_congr {s t : SC} (hC : t.C = s.C) {c : Nat} (hl : s.Live c) (a : Nat)
    (rg : List Nat) (m : Mode) : derivedAuth t c a rg m = derivedAuth s c a rg m := by
  unfold derivedAuth
  rw [view_top_congr hC hl]

/-- **Two `derive` in both orders: the states** (B1.5, P26; Spec 1 §60; C2). If `derive` of
context `c₁` then `derive` of context `c₂` succeed from a state, and the same two operations
succeed in the other order from the same state, then the two sources are authorities of the
state, and the two last states are the state with the two new authorities, in the order of the
steps. The identity of the authority of `c₁` is the first new one in one order and the second in
the other. Neither the distinctness of the contexts nor the disjointness of the sources is
used. -/
theorem derive_two_orders {k : K} {s s₁ s₁₂ s₂ s₂₁ : SC} {c₁ c₂ a₁ a₂ : Nat} {rg₁ rg₂ : List Nat}
    {m₁ m₂ : Mode} (h₁ : opStepC k (.derive a₁ rg₁ m₁) c₁ s (.ok s₁))
    (h₁₂ : opStepC k (.derive a₂ rg₂ m₂) c₂ s₁ (.ok s₁₂))
    (h₂ : opStepC k (.derive a₂ rg₂ m₂) c₂ s (.ok s₂))
    (h₂₁ : opStepC k (.derive a₁ rg₁ m₁) c₁ s₂ (.ok s₂₁)) :
    a₁ < s.A.length ∧ a₂ < s.A.length ∧
    s₁₂ = { s with A := s.A ++ [derivedAuth s c₁ a₁ rg₁ m₁, derivedAuth s c₂ a₂ rg₂ m₂] } ∧
    s₂₁ = { s with A := s.A ++ [derivedAuth s c₂ a₂ rg₂ m₂, derivedAuth s c₁ a₁ rg₁ m₁] } := by
  obtain ⟨ha₁, hl₁, rfl⟩ := derive_ok h₁
  obtain ⟨ha₂, hl₂, rfl⟩ := derive_ok h₂
  obtain ⟨-, -, rfl⟩ := derive_ok h₁₂
  obtain ⟨-, -, rfl⟩ := derive_ok h₂₁
  refine ⟨ha₁, ha₂, ?_, ?_⟩
  · show SC.mk _ _ _ _ _ _ _ _ = SC.mk _ _ _ _ _ _ _ _
    have e : derivedAuth { s with A := s.A ++ [derivedAuth s c₁ a₁ rg₁ m₁] } c₂ a₂ rg₂ m₂ =
        derivedAuth s c₂ a₂ rg₂ m₂ :=
      derivedAuth_congr (t := { s with A := s.A ++ [derivedAuth s c₁ a₁ rg₁ m₁] }) (s := s) rfl
        hl₂ _ _ _
    rw [e, List.append_assoc]
    rfl
  · show SC.mk _ _ _ _ _ _ _ _ = SC.mk _ _ _ _ _ _ _ _
    have e : derivedAuth { s with A := s.A ++ [derivedAuth s c₂ a₂ rg₂ m₂] } c₁ a₁ rg₁ m₁ =
        derivedAuth s c₁ a₁ rg₁ m₁ :=
      derivedAuth_congr (t := { s with A := s.A ++ [derivedAuth s c₂ a₂ rg₂ m₂] }) (s := s) rfl
        hl₁ _ _ _
    rw [e, List.append_assoc]
    rfl

/-! ## The renaming on the configurations of the instance (B1.5, P26) -/

/-- The positions that hold an identity of authority (B1.5, P26): the variables of the
environment of each context, and the leaves of the logical store. An environment and the store
hold numbers; a number at a position that is not marked is not renamed. -/
structure IdMarks where
  env : Nat → Nat → Bool
  store : Nat → Bool

/-- Two environments related by the renaming, on the marked variables (B1.5, P26). -/
def EnvRen (α : Ren) (mk : Nat → Bool) (e e' : Env) : Prop :=
  ∀ x, e' x = if mk x = true then α.f (e x) else e x

/-- Two logical stores related by the renaming, on the marked leaves (B1.5, P26); a marked leaf
holds an identity as its own number. -/
def StoreRen (α : Ren) (mk : Nat → Bool) (V V' : VStore) : Prop :=
  ∀ l, V' l = if mk l = true then (V l).map α.f else V l

/-- A result of identities renamed (B1.5, P26; B1.4.1.3). It applies to a result whose
identities are authorities, as that of `derive`. -/
def Res.renIds (α : Ren) : Res → Res
  | .ids ns => .ids (ns.map α.f)
  | r => r

/-- Two control states related by the renaming (B1.5, P26): the same control, and the
environments related. The programs are not renamed. -/
structure ThreadRen {I : OpInterface} (α : Ren) (mk : Nat → Bool) (th th' : Thread I) :
    Prop where
  focus : th'.focus = th.focus
  kont : th'.kont = th.kont
  trapped : th'.trapped = th.trapped
  env : EnvRen α mk th.env th'.env

/-- Two states of the instance related by the renaming (B1.5, P26): the states of the reference
by `SCRen`, the same registries, the stores by `StoreRen`. -/
structure EStateRen (α : Ren) (mk : IdMarks) (st st' : EState) : Prop where
  sc : SCRen α st.1.1 st'.1.1
  regs : st'.1.2 = st.1.2
  store : StoreRen α mk.store st.2 st'.2

section Config

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- Two configurations of the instance related by the renaming `α` (B1.5, P26), for the marked
positions `mk`. -/
structure CfgRen (α : Ren) (mk : IdMarks) (cfg cfg' : Config (obsInterface ks L K T D)) :
    Prop where
  st : EStateRen α mk cfg.st cfg'.st
  thr : ∀ c, Option.Rel (ThreadRen α (mk.env c)) (cfg.thr c) (cfg'.thr c)

/-- Two configurations are equivalent (B1.5, P26), for the marked positions `mk`: a renaming of
the identities of authorities that fixes the first `n₀` ones, those of the initial state, sends
one to the other. -/
def CfgEquiv (n₀ : Nat) (mk : IdMarks) (cfg cfg' : Config (obsInterface ks L K T D)) : Prop :=
  ∃ α : Ren, (∀ x, x < n₀ → α.f x = x) ∧ CfgRen α mk cfg cfg'

end Config

/-! ## The control state after a step with a result (B1.4.1.3) -/

section Threads

variable {I : OpInterface}

/-- The variable the request a control state is in front of binds its result to. -/
def Thread.binder (th : Thread I) : Option Nat :=
  match th.focus with
  | .run (.op _ _ x _) => x
  | .run (.spawn _ _ _ x) => x
  | _ => none

/-- The environment after a step with a result: the result is bound to the binder. -/
theorem resStep_env (th : Thread I) (res : Res) :
    (th.resStep res).env = th.env.bindRes th.binder res := by
  obtain ⟨f, k, e, t⟩ := th
  cases f with
  | run p => cases p <;> rfl
  | ret =>
    cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl
  | xfer _ =>
    cases k with
    | nil => rfl
    | cons a k => cases a <;> rfl

/-- The control after a step with a result does not depend on the result. -/
theorem resStep_ctl (th : Thread I) (res res' : Res) :
    (th.resStep res').focus = (th.resStep res).focus ∧
    (th.resStep res').kont = (th.resStep res).kont ∧
    (th.resStep res').trapped = (th.resStep res).trapped := by
  obtain ⟨f, k, e, t⟩ := th
  cases f with
  | run p => cases p <;> exact ⟨rfl, rfl, rfl⟩
  | ret =>
    cases k with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons a k => cases a <;> exact ⟨rfl, rfl, rfl⟩
  | xfer _ =>
    cases k with
    | nil => exact ⟨rfl, rfl, rfl⟩
    | cons a k => cases a <;> exact ⟨rfl, rfl, rfl⟩

/-- A control state in front of a request that creates no context has no context to create. -/
theorem child_none_of_head {th : Thread I} {r : I.Req} {h : Option (Handler I)}
    (hh : th.head = .req r h) (hk : I.kind r ≠ .create) : th.child = none := by
  obtain ⟨f, k, e, t⟩ := th
  cases f with
  | run p =>
    cases p with
    | spawn req hd body x =>
      cases t with
      | true => cases hh
      | false =>
        have e' : (req e).1 = r := by injection hh
        exact absurd (e' ▸ (req e).2) hk
    | _ => rfl
  | ret => rfl
  | xfer _ => rfl

variable {P : RealParams I} {R : ResultFn I}

/-- An operation step is the step of the interface from the control state of its context. -/
theorem estep_op_inv {cfg cfg' : Config I} {c : Nat} {r : I.Req} {o : I.Obs r} {w : Nat}
    (h : EStep P R cfg (.op c r o w) cfg') :
    ∃ th hd, cfg.thr c = some th ∧ th.head = .req r hd ∧ I.step r c o cfg.st cfg'.st ∧
      cfg' = cfg.afterRes c th cfg'.st (R r c o cfg.st cfg'.st) := by
  cases h with
  | op hth hh hst _ _ hcfg =>
    subst hcfg
    exact ⟨_, _, hth, hh, hst, rfl⟩

/-- The control states after an operation step that creates no context. -/
theorem afterRes_thr {cfg : Config I} {c : Nat} {th : Thread I} {st' : I.State} {res : Res}
    (ht : cfg.thr c = some th) (hch : th.child = none) :
    (cfg.afterRes c th st' res).thr c = some (th.resStep res) ∧
    ∀ d, d ≠ c → (cfg.afterRes c th st' res).thr d = cfg.thr d := by
  have e : (cfg.afterRes c th st' res).threads = setT c (th.resStep res) cfg.threads := by
    unfold Config.afterRes
    rw [hch]
    rfl
  exact ⟨by unfold Config.thr; rw [e]; exact getT_setT_self ht,
    fun d hd => by unfold Config.thr; rw [e]; exact getT_setT_ne hd _⟩

end Threads

/-- The binding of a result of one identity, renamed, on an environment the renaming fixes on
its marked variables, into a marked variable. -/
theorem envRen_bindRes {α : Ren} {mk : Nat → Bool} {e : Env} {b : Option Nat} {v : Nat}
    (he : ∀ x, mk x = true → α.f (e x) = e x) (hb : ∀ y, b = some y → mk y = true) :
    EnvRen α mk (e.bindRes b (.ids [v])) (e.bindRes b (.ids [α.f v])) := by
  have base : ∀ x, e x = if mk x = true then α.f (e x) else e x := fun x => by
    cases hm : mk x with
    | true => simp only [↓reduceIte, he x hm]
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
  intro x
  cases b with
  | none => exact base x
  | some y =>
    show (e.set y (α.f v)) x = if mk x = true then α.f ((e.set y v) x) else (e.set y v) x
    unfold Env.set
    if hxy : x = y then
      subst hxy
      simp only [↓reduceIte, hb x rfl]
    else
      simp only [hxy, ↓reduceIte]
      exact base x

/-! ## Two `derive` in both orders: the configurations (B1.5, P26; Spec 1 §60) -/

section Orders

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-- **Spec 1 §60; C2; B1.4.1.3**: a successful step of the instance for `derive` is the step of
the reference; it keeps the registries and the logical store, and its result is the next
identity of authority. -/
theorem obsStep_derive {c a : Nat} {rg : List Nat} {m : Mode}
    {o : OObs ks K (.kernel (.derive a rg m) ())} {st st' : EState}
    (h : (obsInterface ks L K T D).step (.kernel (.derive a rg m) ()) c o st st') :
    opStepC ks.toK (.derive a rg m) c st.1.1 (.ok st'.1.1) ∧ st'.1.2 = st.1.2 ∧ st'.2 = st.2 ∧
      obsResult ks L K T D (.kernel (.derive a rg m) ()) c o st st' = .ids [st.1.1.A.length] := by
  obtain ⟨-, hl, hv⟩ := h
  have hl' : LStep ks L (.kernel c (.derive a rg m)) st.1 st'.1 := hl
  obtain ⟨⟨s, reg, ar⟩, V⟩ := st
  obtain ⟨⟨s', reg', ar'⟩, V'⟩ := st'
  cases hl' with
  | kernel hop => exact ⟨hop, rfl, hv, rfl⟩

/-- **Two `derive` of two contexts in both orders: the configurations** (B1.5, P26; Spec 1
§60; C2). From one configuration, let `derive` of context `c₁` then `derive` of another context
`c₂` be two steps, and the same two operations in the other order be two steps. Under the
premise `IdsBound` on the state, if the variable each operation binds its result to is marked,
and if the marked variables and the marked leaves hold authorities of the state, then the two
last configurations are related by the transposition of the two new identities, which fixes the
authorities of the state. The disjointness of the sources is not used: both orders are
premises. -/
theorem derive_orders_cfgRen {P : RealParams (obsInterface ks L K T D)} {mk : IdMarks}
    {cfg cfg₁ cfg₁₂ cfg₂ cfg₂₁ : Config (obsInterface ks L K T D)} {c₁ c₂ : Nat} (hne : c₁ ≠ c₂)
    {a₁ a₂ : Nat} {rg₁ rg₂ : List Nat} {m₁ m₂ : Mode}
    {o₁ o₁' : OObs ks K (.kernel (.derive a₁ rg₁ m₁) ())}
    {o₂ o₂' : OObs ks K (.kernel (.derive a₂ rg₂ m₂) ())} {w₁ w₁' w₂ w₂' : Nat}
    (h₁ : EStep P (obsResult ks L K T D) cfg (.op c₁ (.kernel (.derive a₁ rg₁ m₁) ()) o₁ w₁) cfg₁)
    (h₁₂ : EStep P (obsResult ks L K T D) cfg₁ (.op c₂ (.kernel (.derive a₂ rg₂ m₂) ()) o₂ w₂)
      cfg₁₂)
    (h₂ : EStep P (obsResult ks L K T D) cfg (.op c₂ (.kernel (.derive a₂ rg₂ m₂) ()) o₂' w₂')
      cfg₂)
    (h₂₁ : EStep P (obsResult ks L K T D) cfg₂ (.op c₁ (.kernel (.derive a₁ rg₁ m₁) ()) o₁' w₁')
      cfg₂₁)
    (hb : IdsBound cfg.st.1.1)
    (hmk₁ : ∀ th y, cfg.thr c₁ = some th → th.binder = some y → mk.env c₁ y = true)
    (hmk₂ : ∀ th y, cfg.thr c₂ = some th → th.binder = some y → mk.env c₂ y = true)
    (henv : ∀ c th x, cfg.thr c = some th → mk.env c x = true →
      th.env x < cfg.st.1.1.A.length)
    (hV : ∀ l v, mk.store l = true → cfg.st.2 l = some v → v < cfg.st.1.1.A.length) :
    CfgRen (swapRen cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1)) mk cfg₁₂ cfg₂₁ := by
  have hfix : ∀ x, x < cfg.st.1.1.A.length →
      swapNat cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1) x = x :=
    fun x hx => swapNat_of_ne (Nat.ne_of_lt hx) (Nat.ne_of_lt (Nat.lt_succ_of_lt hx))
  have hk : ∀ (a : Nat) (rg : List Nat) (m : Mode),
      (obsInterface ks L K T D).kind (.kernel (.derive a rg m) ()) ≠ .create :=
    fun _ _ _ h => by cases h
  obtain ⟨th₁, hd₁, ht₁, hh₁, hs₁, e₁⟩ := estep_op_inv h₁
  obtain ⟨th₂, hd₂, ht₂, hh₂, hs₂, e₂⟩ := estep_op_inv h₂
  obtain ⟨u₂, hu₂, hut₂, -, hs₁₂, e₁₂⟩ := estep_op_inv h₁₂
  obtain ⟨u₁, hu₁, hut₁, -, hs₂₁, e₂₁⟩ := estep_op_inv h₂₁
  have hc₁ := child_none_of_head hh₁ (hk _ _ _)
  have hc₂ := child_none_of_head hh₂ (hk _ _ _)
  have t₁ := afterRes_thr (st' := cfg₁.st)
    (res := obsResult ks L K T D _ c₁ o₁ cfg.st cfg₁.st) ht₁ hc₁
  rw [← e₁] at t₁
  have t₂ := afterRes_thr (st' := cfg₂.st)
    (res := obsResult ks L K T D _ c₂ o₂' cfg.st cfg₂.st) ht₂ hc₂
  rw [← e₂] at t₂
  have eu₂ : u₂ = th₂ := Option.some.inj (hut₂.symm.trans ((t₁.2 c₂ hne.symm).trans ht₂))
  have eu₁ : u₁ = th₁ := Option.some.inj (hut₁.symm.trans ((t₂.2 c₁ hne).trans ht₁))
  subst eu₂ eu₁
  have t₁₂ := afterRes_thr (st' := cfg₁₂.st)
    (res := obsResult ks L K T D _ c₂ o₂ cfg₁.st cfg₁₂.st) hut₂ hc₂
  rw [← e₁₂] at t₁₂
  have t₂₁ := afterRes_thr (st' := cfg₂₁.st)
    (res := obsResult ks L K T D _ c₁ o₁' cfg₂.st cfg₂₁.st) hut₁ hc₁
  rw [← e₂₁] at t₂₁
  obtain ⟨k₁, r₁, v₁, q₁⟩ := obsStep_derive hs₁
  obtain ⟨k₂, r₂, v₂, q₂⟩ := obsStep_derive hs₂
  obtain ⟨k₁₂, r₁₂, v₁₂, q₁₂⟩ := obsStep_derive hs₁₂
  obtain ⟨k₂₁, r₂₁, v₂₁, q₂₁⟩ := obsStep_derive hs₂₁
  obtain ⟨ha₁, ha₂, s₁₂, s₂₁⟩ := derive_two_orders k₁ k₁₂ k₂ k₂₁
  have n₁ : cfg₁.st.1.1.A.length = cfg.st.1.1.A.length + 1 := by
    rw [(derive_ok k₁).2.2]
    exact List.length_append
  have n₂ : cfg₂.st.1.1.A.length = cfg.st.1.1.A.length + 1 := by
    rw [(derive_ok k₂).2.2]
    exact List.length_append
  rw [q₁] at t₁
  rw [q₂] at t₂
  rw [q₁₂, n₁] at t₁₂
  rw [q₂₁, n₂] at t₂₁
  have hfixe : ∀ c th, cfg.thr c = some th → ∀ x, mk.env c x = true →
      swapNat cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1) (th.env x) = th.env x :=
    fun c th ht x hx => hfix _ (henv c th x ht hx)
  refine ⟨⟨?_, ?_, fun l => ?_⟩, fun c => ?_⟩
  · rw [s₁₂, s₂₁]
    exact scRen_swap hb rfl rfl ha₁ ha₂
  · exact (r₂₁.trans r₂).trans (r₁₂.trans r₁).symm
  · rw [v₁₂, v₁, v₂₁, v₂]
    cases hm : mk.store l with
    | false => simp only [Bool.false_eq_true, ↓reduceIte]
    | true =>
      simp only [↓reduceIte]
      cases hv : cfg.st.2 l with
      | none => rfl
      | some v => exact congrArg some (hfix v (hV l v hm hv)).symm
  · if hc1 : c = c₁ then
      subst hc1
      rw [(t₁₂.2 c hne).trans t₁.1, t₂₁.1]
      refine .some ⟨(resStep_ctl _ _ _).1, (resStep_ctl _ _ _).2.1, (resStep_ctl _ _ _).2.2, ?_⟩
      rw [resStep_env, resStep_env]
      have h := envRen_bindRes (α := swapRen cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1))
        (e := u₁.env) (v := cfg.st.1.1.A.length) (hfixe c u₁ ht₁) (fun y hy => hmk₁ u₁ y ht₁ hy)
      rw [show (swapRen cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1)).f cfg.st.1.1.A.length =
        cfg.st.1.1.A.length + 1 from swapNat_left _ _] at h
      exact h
    else if hc2 : c = c₂ then
      subst hc2
      rw [t₁₂.1, (t₂₁.2 c (fun h => hne h.symm)).trans t₂.1]
      refine .some ⟨(resStep_ctl _ _ _).1, (resStep_ctl _ _ _).2.1, (resStep_ctl _ _ _).2.2, ?_⟩
      rw [resStep_env, resStep_env]
      have h := envRen_bindRes (α := swapRen cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1))
        (e := u₂.env) (v := cfg.st.1.1.A.length + 1) (hfixe c u₂ ht₂)
        (fun y hy => hmk₂ u₂ y ht₂ hy)
      rw [show (swapRen cfg.st.1.1.A.length (cfg.st.1.1.A.length + 1)).f
        (cfg.st.1.1.A.length + 1) = cfg.st.1.1.A.length from swapNat_right _ _] at h
      exact h
    else
      rw [(t₁₂.2 c hc2).trans (t₁.2 c hc1), (t₂₁.2 c hc1).trans (t₂.2 c hc2)]
      cases ht : cfg.thr c with
      | none => exact .none
      | some th =>
        refine .some ⟨rfl, rfl, rfl, fun x => ?_⟩
        cases hm : mk.env c x with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]
        | true =>
          simp only [↓reduceIte]
          exact (hfixe c th ht x hm).symm

end Orders

end Ern.ControlFlow
