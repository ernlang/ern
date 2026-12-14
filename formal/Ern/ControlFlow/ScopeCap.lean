import Ern.ControlFlow.ScopeRefInv

/-!
# Structured control: the capacity invariant

Exploratory formalization of the capacity rule of B2.1.4 of the control flow design text on the
structured machine, for any operation interface: with a size `sz` for the roots of units and a
size `us` for allocation requests, every program still to run (the focus, a pending sequence, the
body of a loop, an action registered or still to run) has its demand `apeak` within the capacity
`cap` above the sizes of the units under it.

* `usum`, `KCap`, `FCap`: the invariant;
* `cap_ctl`, `cap_fail`, `cap_op`, `cap_scope`, `cap_free`: its preservation by the steps;
* `cap_head`: in front of the allocation request of a scope, the size of the request fits above
  the units.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Demand (B2.1.4) -/

section Demand

variable (us : I.Req → Nat)

theorem apeak_eq (p : SProg I) : p.apeak us = max (p.peak us) (p.apeakDefers us) := rfl

/-- A program that registers nothing at its own level has no demand of actions (B2.1.4). -/
theorem apeakDefers_of_nil : ∀ (p : SProg I), p.topDefers = [] → p.apeakDefers us = 0
  | .seq p q, h => by
    simp only [SProg.topDefers, List.append_eq_nil_iff] at h
    simp only [SProg.apeakDefers, apeakDefers_of_nil p h.1, apeakDefers_of_nil q h.2, Nat.max_self]
  | .defer _ _, h => by simp only [SProg.topDefers] at h; cases h
  | .skip, _ => rfl
  | .op _ _ _ _, _ => rfl
  | .ite _ _ _, _ => rfl
  | .loop _, _ => rfl
  | .xfer _ _, _ => rfl
  | .block _ _, _ => rfl
  | .scope _ _ _ _, _ => rfl

theorem apeak_of_nil {p : SProg I} (h : p.topDefers.isEmpty = true) : p.apeak us = p.peak us := by
  rw [apeak_eq, apeakDefers_of_nil us p (List.isEmpty_iff.1 h), Nat.max_zero]

theorem apeak_seq {p q : SProg I} : (SProg.seq p q).apeak us = max (p.apeak us) (q.apeak us) := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers]
  omega

theorem apeak_block {n : Nat} {b : SProg I} : (SProg.block n b).apeak us = b.apeak us := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers, Nat.max_zero]

theorem apeak_loop {b : SProg I} : (SProg.loop b).apeak us = b.apeak us := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers, Nat.max_zero]

theorem apeak_defer {f : DeferFilter} {a : SProg I} : (SProg.defer f a).apeak us = a.apeak us := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers, Nat.zero_max]

theorem apeak_ite {b : Env → Bool} {p q : SProg I} :
    (SProg.ite b p q).apeak us = max (p.peak us) (q.peak us) := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers, Nat.max_zero]

theorem apeak_op {req : Env → ReqOf I .plain} {w : Env → Nat} {x : Option Nat} {h : SHandler I} :
    (SProg.op req w x h).apeak us = h.peak us := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers, Nat.max_zero]

theorem apeak_scope {a : ReqOf I .plain} {x : Nat} {h : SHandler I} {b : SProg I} :
    (SProg.scope a x h b).apeak us = max (us a.1 + b.apeak us) (h.peak us) := by
  simp only [apeak_eq, SProg.peak, SProg.apeakDefers, Nat.max_zero]

end Demand

/-! ## The invariant (B2.1.4) -/

/-- The sum of the sizes of the units of a continuation, for the size `sz` of their roots. -/
def usum (sz : Nat → Nat) (k : List (SKont I)) : Nat := ((kunits k).map sz).sum

theorem usum_seq {sz : Nat → Nat} {q : SProg I} {k : List (SKont I)} :
    usum sz (.seq q :: k) = usum sz k := rfl

theorem usum_loop {sz : Nat → Nat} {b : SProg I} {k : List (SKont I)} :
    usum sz (.loop b :: k) = usum sz k := rfl

theorem usum_nonunit {sz : Nat → Nat} {kd : AKind} {id : Nat} {k : List (SKont I)}
    (h : ∀ r, kd ≠ .unit r) {x : SKont I} (hx : x.idOf = some (kd, id)) :
    usum sz (x :: k) = usum sz k := by
  unfold usum kunits
  cases x with
  | seq _ => cases hx
  | loop _ => cases hx
  | act _ _ _ _ => cases hx; rw [itemsOf_act, unitsOf_nonunit h]
  | closing _ _ _ _ => cases hx; rw [itemsOf_closing, unitsOf_nonunit h]

/-- **The capacity condition of a continuation** (B2.1.4): above the units under it, the demand
of every pending sequence and loop body, and of every registered action or action still to run
of an activation, with the units of that activation included, is within `cap`. -/
def KCap (us : I.Req → Nat) (sz : Nat → Nat) (cap : Nat) : List (SKont I) → Prop
  | [] => True
  | .seq q :: k => usum sz k + q.apeak us ≤ cap ∧ KCap us sz cap k
  | .loop b :: k => usum sz k + b.apeak us ≤ cap ∧ KCap us sz cap k
  | .act kd acts id bd :: k =>
    (∀ fa ∈ acts, usum sz (.act kd acts id bd :: k) + fa.2.apeak us ≤ cap) ∧ KCap us sz cap k
  | .closing kd rest res id :: k =>
    (∀ a ∈ rest, usum sz (.closing kd rest res id :: k) + a.apeak us ≤ cap) ∧ KCap us sz cap k

/-- **The capacity condition of a control state** (B2.1.4): its continuation satisfies `KCap`,
and a running program has its demand within `cap` above all the units of the continuation. -/
def FCap (us : I.Req → Nat) (sz : Nat → Nat) (cap : Nat) (th : SThread I) : Prop :=
  KCap us sz cap th.kont ∧
    match th.focus with
    | .run p => usum sz th.kont + p.apeak us ≤ cap
    | _ => True

/-- `KCap` reads the sizes of the units of the continuation only. -/
theorem kcap_congr {us : I.Req → Nat} {sz sz' : Nat → Nat} {cap : Nat} :
    ∀ {k : List (SKont I)}, (∀ r ∈ kunits k, sz' r = sz r) →
      KCap us sz cap k → KCap us sz' cap k
  | [], _, h => h
  | .seq q :: k, he, h => by
    have hu : usum sz' k = usum sz k := by
      unfold usum; congr 1; exact List.map_congr_left he
    exact ⟨by rw [hu]; exact h.1, kcap_congr he h.2⟩
  | .loop b :: k, he, h => by
    have hu : usum sz' k = usum sz k := by
      unfold usum; congr 1; exact List.map_congr_left he
    exact ⟨by rw [hu]; exact h.1, kcap_congr he h.2⟩
  | .act kd acts id bd :: k, he, h => by
    have hu : usum sz' (.act kd acts id bd :: k) = usum sz (.act kd acts id bd :: k) := by
      unfold usum; congr 1; exact List.map_congr_left he
    have he' : ∀ r ∈ kunits k, sz' r = sz r := fun r hr => he r (by
      rw [kunits_act]
      cases kd with
      | unit u => exact List.mem_cons_of_mem _ hr
      | root => exact hr
      | iter => exact hr
      | block _ => exact hr)
    exact ⟨fun fa hfa => by rw [hu]; exact h.1 fa hfa, kcap_congr he' h.2⟩
  | .closing kd rest res id :: k, he, h => by
    have hu : usum sz' (.closing kd rest res id :: k) = usum sz (.closing kd rest res id :: k) := by
      unfold usum; congr 1; exact List.map_congr_left he
    have he' : ∀ r ∈ kunits k, sz' r = sz r := fun r hr => he r (by
      rw [kunits_closing]
      cases kd with
      | unit u => exact List.mem_cons_of_mem _ hr
      | root => exact hr
      | iter => exact hr
      | block _ => exact hr)
    exact ⟨fun a ha => by rw [hu]; exact h.1 a ha, kcap_congr he' h.2⟩

/-- Registering an action keeps `KCap` when its demand fits above the units of the continuation
(B2.7.1): the activation that receives it is under sequence items only. -/
theorem register_kcap {us : I.Req → Nat} {sz : Nat → Nat} {cap : Nat} {fa : DeferFilter × SProg I} :
    ∀ (k : List (SKont I)) {k' : List (SKont I)}, register fa k = some k' →
      KCap us sz cap k → usum sz k + fa.2.apeak us ≤ cap →
      KCap us sz cap k' ∧ usum sz k' = usum sz k
  | [], _, h, _, _ => by cases h
  | .seq q :: k, _, h, hk, hfa => by
    simp only [register, Option.map_eq_some_iff] at h
    obtain ⟨k₁, hr, rfl⟩ := h
    obtain ⟨h₁, h₂⟩ := register_kcap k hr hk.2 hfa
    exact ⟨⟨by rw [h₂]; exact hk.1, h₁⟩, h₂⟩
  | .loop _ :: _, _, h, _, _ => by cases h
  | .act kd acts id bd :: k, _, h, hk, hfa => by
    cases h
    refine ⟨⟨fun x hx => ?_, hk.2⟩, rfl⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact hfa
    · exact hk.1 x hx
  | .closing _ _ _ _ :: _, _, h, _, _ => by cases h

/-! ## Preservation by the steps -/

/-- The capacity condition of a control state that runs no program is that of its continuation. -/
theorem fcap_of {us : I.Req → Nat} {sz : Nat → Nat} {cap : Nat} {th : SThread I}
    (hk : KCap us sz cap th.kont) (hf : ∀ p, th.focus ≠ .run p) : FCap us sz cap th := by
  refine ⟨hk, ?_⟩
  split
  · rename_i p hp; exact absurd hp (hf p)
  · trivial

theorem ne_run_ret {p : SProg I} : (SFocus.ret : SFocus I) ≠ .run p := fun h => by cases h

theorem ne_run_xfer {t : Target} {cls : ExitClass} {p : SProg I} :
    (SFocus.xfer t cls : SFocus I) ≠ .run p := fun h => by cases h

/-- **Control steps keep the capacity condition** (B2.1.4; B2.4 to B2.8.1), when the deferred
actions are at the level of the statements of an activation (`DtP`). -/
theorem cap_ctl {us : I.Req → Nat} {sz : Nat → Nat} {cap : Nat} {th th' : SThread I}
    (hd : Forms DtP th) (hc : FCap us sz cap th) (h : th.ctlStep = some th') :
    FCap us sz cap th' := by
  obtain ⟨hk, hf⟩ := hc
  have hfo := hd.focus
  cases ctlStep_shape h with
  | skip _ => exact fcap_of hk fun _ => ne_run_ret
  | @seq p q hfp =>
    have h' : usum sz th.kont + (SProg.seq p q).apeak us ≤ cap := by rw [hfp] at hf; exact hf
    rw [apeak_seq] at h'
    exact ⟨⟨by omega, hk⟩, by show usum sz th.kont + p.apeak us ≤ cap; omega⟩
  | @ite b p q hfp =>
    have h' : usum sz th.kont + (SProg.ite b p q).apeak us ≤ cap := by rw [hfp] at hf; exact hf
    rw [hfp] at hfo
    have hdt : (SProg.ite b p q).deferTop = true := hfo.1
    simp only [SProg.deferTop, Bool.and_eq_true] at hdt
    rw [apeak_ite] at h'
    refine ⟨hk, ?_⟩
    show usum sz th.kont + (if b th.env then p else q).apeak us ≤ cap
    split
    · rw [apeak_of_nil us hdt.1.1.1]; omega
    · rw [apeak_of_nil us hdt.1.1.2]; omega
  | xfer _ => exact fcap_of hk fun _ => ne_run_xfer
  | @block n b hfp =>
    have h' : usum sz th.kont + (SProg.block n b).apeak us ≤ cap := by rw [hfp] at hf; exact hf
    rw [apeak_block] at h'
    have hu : usum sz (SKont.act (.block n) [] th.fresh b :: th.kont) = usum sz th.kont :=
      usum_nonunit (fun r e => by cases e) (x := .act (.block n) [] th.fresh b) rfl
    exact ⟨⟨fun _ hx => (by cases hx), hk⟩,
      by show usum sz _ + b.apeak us ≤ cap; rw [hu]; exact h'⟩
  | @loop b hfp =>
    have h' : usum sz th.kont + (SProg.loop b).apeak us ≤ cap := by rw [hfp] at hf; exact hf
    rw [apeak_loop] at h'
    have hu : usum sz (SKont.act .iter [] th.fresh b :: .loop b :: th.kont) = usum sz th.kont :=
      usum_nonunit (fun r e => by cases e) (x := .act .iter [] th.fresh b) rfl
    exact ⟨⟨fun _ hx => (by cases hx), h', hk⟩,
      by show usum sz _ + b.apeak us ≤ cap; rw [hu]; exact h'⟩
  | @defer f a k hfp hr =>
    have h' : usum sz th.kont + (SProg.defer f a).apeak us ≤ cap := by rw [hfp] at hf; exact hf
    rw [apeak_defer] at h'
    exact fcap_of (register_kcap th.kont hr hk h').1 fun _ => ne_run_ret
  | @retSeq q k _ hk' =>
    rw [hk'] at hk
    exact ⟨hk.2, by show usum sz k + q.apeak us ≤ cap; exact hk.1⟩
  | @retAct kd acts id bd k hfr hk' =>
    rw [hk'] at hk
    refine fcap_of ⟨fun a ha => ?_, hk.2⟩ fun _ => by
      show th.focus ≠ _; rw [hfr]; exact ne_run_ret
    obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 ha
    exact hk.1 fa (List.mem_filter.1 hfa).1
  | @retStart kd a rest res id k _ hk' =>
    rw [hk'] at hk
    have hu : usum sz (SKont.act .root [] th.fresh a :: .closing kd rest res id :: k) =
        usum sz (SKont.closing kd (a :: rest) res id :: k) :=
      usum_nonunit (fun r e => by cases e) (x := .act .root [] th.fresh a) rfl
    refine ⟨⟨fun _ hx => (by cases hx), fun b hb => hk.1 b (List.mem_cons_of_mem _ hb), hk.2⟩, ?_⟩
    show usum sz _ + a.apeak us ≤ cap
    rw [hu]; exact hk.1 a List.mem_cons_self
  | @retEnd kd res id k th₁ _ hk' hnu hres =>
    rw [hk'] at hk
    have hk₂ := hk.2
    cases hres with
    | @doneIter b k' =>
      have hu : usum sz (SKont.act .iter [] th.fresh b :: .loop b :: k') = usum sz k' :=
        usum_nonunit (fun r e => by cases e) (x := .act .iter [] th.fresh b) rfl
      exact ⟨⟨fun _ hx => (by cases hx), hk₂.1, hk₂.2⟩,
        by show usum sz _ + b.apeak us ≤ cap; rw [hu]; exact hk₂.1⟩
    | doneOther _ => exact fcap_of hk₂ fun _ => ne_run_ret
    | brk => exact fcap_of hk₂.2 fun _ => ne_run_ret
    | @next _ b k' =>
      have hu : usum sz (SKont.act .iter [] th.fresh b :: .loop b :: k') = usum sz k' :=
        usum_nonunit (fun r e => by cases e) (x := .act .iter [] th.fresh b) rfl
      exact ⟨⟨fun _ hx => (by cases hx), hk₂.1, hk₂.2⟩,
        by show usum sz _ + b.apeak us ≤ cap; rw [hu]; exact hk₂.1⟩
    | named => exact fcap_of hk₂.2 fun _ => ne_run_xfer
    | blockHit => exact fcap_of hk₂ fun _ => ne_run_ret
    | blockMiss _ => exact fcap_of hk₂ fun _ => ne_run_xfer
    | unit => exact fcap_of hk₂ fun _ => ne_run_xfer
  | @xferSeq t cls q k hfx hk' =>
    rw [hk'] at hk
    exact fcap_of hk.2 fun _ => by show th.focus ≠ _; rw [hfx]; exact ne_run_xfer
  | @xferAct t cls kd acts id bd k _ hk' _ =>
    rw [hk'] at hk
    refine fcap_of ⟨fun a ha => ?_, hk.2⟩ fun _ => ne_run_ret
    obtain ⟨fa, hfa, rfl⟩ := List.mem_map.1 ha
    exact hk.1 fa (List.mem_filter.1 hfa).1

/-- **A failure step keeps the capacity condition** (B2.1.4; B1.3.4): the failure continuation of
an operation or of a scope registers nothing at its own level, and its demand is part of the demand
of the construct. -/
theorem cap_fail {S : ScopeOps I} {us : I.Req → Nat} {sz : Nat → Nat} {cap : Nat}
    {th : SThread I} {r : I.Req} {h : SHandler I} (hd : Forms DtP th)
    (hc : FCap us sz cap th) (hh : th.head S = .req r (some h)) :
    FCap us sz cap (th.failStep h) := by
  obtain ⟨hk, hf⟩ := hc
  have hfo := hd.focus
  cases h with
  | trap => exact ⟨hk, hf⟩
  | cont p =>
    refine ⟨hk, ?_⟩
    show usum sz th.kont + p.apeak us ≤ cap
    obtain ⟨-, ⟨req, w, x, hfp, -⟩ | ⟨a, x, b, hfp, -⟩⟩ := head_handler hh
    · have h' : usum sz th.kont + (SProg.op req w x (.cont p)).apeak us ≤ cap := by
        rw [hfp] at hf; exact hf
      rw [hfp] at hfo
      have hdt : (SProg.op req w x (.cont p)).deferTop = true := hfo.1
      simp only [SProg.deferTop, SHandler.deferTop, Bool.and_eq_true] at hdt
      rw [apeak_op] at h'
      rw [apeak_of_nil us hdt.1]
      exact h'
    · have h' : usum sz th.kont + (SProg.scope a x (.cont p) b).apeak us ≤ cap := by
        rw [hfp] at hf; exact hf
      rw [hfp] at hfo
      have hdt : (SProg.scope a x (.cont p) b).deferTop = true := hfo.1
      simp only [SProg.deferTop, SHandler.deferTop, Bool.and_eq_true] at hdt
      rw [apeak_scope] at h'
      rw [apeak_of_nil us hdt.1.1]
      show usum sz th.kont + p.peak us ≤ cap
      have : (SHandler.cont p).peak us = p.peak us := rfl
      omega

/-- **In front of the allocation request of a scope** (B2.1.4), the size of the request fits within
`cap` above all the units of the continuation. -/
theorem cap_head {us : I.Req → Nat} {sz : Nat → Nat} {cap : Nat} {th : SThread I}
    {a : ReqOf I .plain} {x : Nat} {h : SHandler I} {b : SProg I}
    (hc : FCap us sz cap th) (hf : th.focus = .run (.scope a x h b)) :
    usum sz th.kont + us a.1 ≤ cap := by
  have h' : usum sz th.kont + (SProg.scope a x h b).apeak us ≤ cap := by
    have := hc.2; rw [hf] at this; exact this
  rw [apeak_scope] at h'
  omega

/-- **The opening of a scope keeps the capacity condition** (B2.1.4): its body runs above its unit
`n`, of size `us a`, and the units of the continuation keep their sizes. -/
theorem cap_scope {us : I.Req → Nat} {sz sz' : Nat → Nat} {cap : Nat}
    {th : SThread I} {a : ReqOf I .plain} {x : Nat} {h : SHandler I} {b : SProg I} {n : Nat}
    (hc : FCap us sz cap th) (hf : th.focus = .run (.scope a x h b))
    (hsz : ∀ r ∈ kunits th.kont, sz' r = sz r) (hnew : sz' n = us a.1) :
    FCap us sz' cap { th with
      focus := .run b, env := th.env.set x n,
      kont := .act (.unit n) [] th.fresh b :: th.kont, fresh := th.fresh + 1 } := by
  have h' : usum sz th.kont + (SProg.scope a x h b).apeak us ≤ cap := by
    have := hc.2; rw [hf] at this; exact this
  rw [apeak_scope] at h'
  have hu : usum sz' th.kont = usum sz th.kont := by
    unfold usum; congr 1; exact List.map_congr_left hsz
  have hk := kcap_congr hsz hc.1
  refine ⟨⟨fun _ hx => (by cases hx), hk⟩, ?_⟩
  show sz' n + usum sz' th.kont + b.apeak us ≤ cap
  rw [hnew, hu]
  omega

/-- **The terminal request of a unit keeps the capacity condition** (B2.1.4, B2.8.1): the item of
the unit is removed and the units under it keep their sizes. -/
theorem cap_free {us : I.Req → Nat} {sz sz' : Nat → Nat} {cap : Nat}
    {th : SThread I} {u : Nat} {res : ARes} {id : Nat} {k : List (SKont I)}
    (hc : FCap us sz cap th) (hk : th.kont = .closing (.unit u) [] res id :: k)
    (hsz : ∀ r ∈ kunits k, sz' r = sz r) :
    FCap us sz' cap { th with focus := res.after, kont := k } := by
  have hk₁ := hc.1
  rw [hk] at hk₁
  cases res with
  | done => exact fcap_of (kcap_congr hsz hk₁.2) fun _ => ne_run_ret
  | going t cls => exact fcap_of (kcap_congr hsz hk₁.2) fun _ => ne_run_xfer

/-- An operation keeps the capacity condition when the units keep their sizes (B2.1.4). -/
theorem cap_op {us : I.Req → Nat} {sz sz' : Nat → Nat} {cap : Nat}
    {th : SThread I} {x : Option Nat} {v : Nat} (hc : FCap us sz cap th)
    (hsz : ∀ r ∈ kunits th.kont, sz' r = sz r) :
    FCap us sz' cap { th with focus := .ret, env := th.env.bind x v } :=
  fcap_of (kcap_congr hsz hc.1) fun _ => ne_run_ret

/-- The capacity condition at the start of a program of demand within `cap` (B2.1.4). -/
theorem cap_start {us : I.Req → Nat} {sz : Nat → Nat} {cap : Nat} {p : SProg I}
    (h : p.apeak us ≤ cap) : FCap us sz cap (SThread.start p) :=
  ⟨⟨fun _ hx => (by cases hx), trivial⟩, by show 0 + p.apeak us ≤ cap; omega⟩

end Ern.ControlFlow
