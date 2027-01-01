import Ern.ControlFlow.Invocations

/-!
# What a reservation keeps (B4.4.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.4.4. An authority of own mode `Observe` that is active at both ends of an interval of an
execution, whatever the contexts that act, was active in between, with the same footprint (`reservation_active`): no transition
reactivates it, the O6 and the O8 only change its holder, and its end by an O3, by the O7 of its frame or by the death of its
holder is final. On each leaf that it covers, during this interval:

* the leaf is usable, and no authority has the effective mode `Modify` (`reservation_guards`);
* its initialization is kept, unless an O11 has written it (`reservation_keeps`);
* its content in `V`, if it is an ordinary leaf, is kept under the same exception. An O11 needs `Observe` only, and a leaf of
  the `Confined` discipline is ordinary, so the exception is necessary; a leaf without shared discipline receives no O11
  (`reservation_content`).

Nothing is said of a storage that the leaf owns, of the content of an Atomic leaf, or beyond the end of the reservation.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The leaves on which a request acts -/

/-- The request writes, ends, moves, fills or pins the leaf `l` (S1 §63, §65, §67–§70, §74), by the places that it names. A creation C5 moves its sources (S2 C5). An operation of a mutex writes
the controller of the value that it designates, an Atomic leaf outside `V` whose initialization it keeps: this relation, which reads the places and the contents, has no part for it, and
`mutex_reaches` says what it exercises there. -/
def ActsOn (S : SC) : Demand Θ → Nat → Prop
  | .write _ p _, l | .store _ p _ _, l | .rmw _ p _ _ _, l | .cas _ p _ _ _ _ _, l | .endV p, l | .pin _ p, l | .install _ _ p, l => l ∈ region S p
  | .transfer _ src _ dst, l => l ∈ region S src ∨ l ∈ region S dst
  | .launch _ s vs, l => ∃ v ∈ boards S vs, l ∈ region (Placing S (s.at S.P.length)) v.1
  | _, _ => False

/-- The transfers of a C5 change no pin (S1 §63). -/
theorem transfers_pins (c : Nat) : ∀ (vs : List (Nat × Nat)) (S : SC), (transfersEff c S vs).pins = S.pins
  | [], _ => rfl
  | v :: vs, S => (transfers_pins c vs (transferEffC S c v.1 v.2)).trans rfl

/-- **A leaf that a step does not touch, and that is usable after it, is as before** (S1 §60–§75; B1.4.5): its initialization, its content if it is
ordinary, and the absence of a pin on it. -/
theorem untouched_step {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S)
    (h : Succ c r st o w st') {l : Nat} (hlt : l < st.S.P.length) (hlf : isLeaf st.S.P l) (hu' : st'.S.flat.Usable l) (hn : ¬ ActsOn st.S r l) :
    st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) ∧ (st.S.flat.pin l = false → st'.S.flat.pin l = false) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok h.1 h.2.2.1
  have hV := h.2.2.2.1
  have written : ∀ {ls vs : List Nat}, l ∉ ls → setContents Θ st.V ls vs l = st.V l := fun hl => by
    unfold setContents; rw [assoc_none hl]; split <;> rfl
  have dropped : ∀ {e : List Nat}, l ∉ e → dropContents st.S (effS st.S c r o) e st.V l = st.V l := fun he => by
    unfold dropContents
    exact ite_eq_right fun h => h.elim he fun hd => hd.2.2 (by rw [← hS]; exact hu')
  have pins : st'.S.pins = st.S.pins → (st.S.flat.pin l = false → st'.S.flat.pin l = false) := fun e h => by
    unfold S3.pin at h ⊢; rw [show st'.S.flat.pins = st.S.flat.pins from e]; exact h
  cases r with
  | value | pure | readV | follow | observe | join =>
    exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl, pins (by rw [hS]; rfl)⟩
  | derive | split | depend | bootDerive => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl, pins (by rw [hS]; rfl)⟩
  | pin a p =>
    refine ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl, fun h => ?_⟩
    rw [hS]; show (st.S.pins ++ [_]).any _ = false
    rw [List.any_append, show st.S.pins.any _ = false from h]
    have hn : l ∉ footprint (st.S.view c).P p := hn
    simpa using hn
  | unpin a p t =>
    refine ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl, fun h => ?_⟩
    rw [hS]; show (st.S.pins.modify t fun ob => { ob with active := false }).any _ = false
    have h : ∀ ob ∈ st.S.pins, (ob.active && ob.leaves.contains l) = false := by
      simp only [S3.pin, List.any_eq_false, Bool.not_eq_true] at h; exact h
    rw [List.any_eq_false]
    intro ob hob
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hob
    rw [List.getElem?_modify] at hi
    obtain ⟨ob₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hi
    have := h ob₀ (List.mem_of_getElem? h₀)
    split
    · simp
    · simpa using this
  | launch ps s vs =>
    have hd : ∀ v ∈ boards st.S vs, l ∉ region (Placing st.S (s.at st.S.P.length)) v.1 ∧ l ∉ region (Placing st.S (s.at st.S.P.length)) v.2 := fun v hv => by
      refine ⟨fun h => hn ⟨v, hv, h⟩, fun h => ?_⟩
      have h₁ := launch_beyond hpre v hv
      have h₂ : v.2 ≤ l := (mem_footprint.1 h).2.2.2.elim (fun e => Nat.le_of_eq e.symm) fun h => Nat.le_of_lt (chain_lt h)
      omega
    have hc : st'.V l = st.V l := by
      rw [hV]; exact carry_same (S₀ := Placing st.S (s.at st.S.P.length)) (S := spawnCreate st.S c (s.at st.S.P.length)) rfl rfl fun v hv => ⟨launch_fresh hk hpre hlt v hv, (hd v hv).1⟩
    have made : ∀ ps, (spawnEff st.S c ps (s.at st.S.P.length)).I l = st.S.I l := fun _ => ite_eq_right (Nat.not_le.2 hlt)
    rw [show effS st.S c (.launch ps s vs : Demand Θ) o = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) from rfl] at hS
    revert hd hS
    cases boards st.S vs with
    | nil => exact fun hS hd => ⟨by rw [hS]; exact made ps, fun _ => hc, pins (by rw [hS]; rfl)⟩
    | cons v w =>
      refine fun hS hd => ⟨?_, fun _ => hc, pins ?_⟩
      · rw [hS]; exact (transfers_init (S := spawnCreate st.S c (s.at st.S.P.length)) hd).trans (made [])
      · rw [hS]; exact transfers_pins c (v :: w) (spawnCreate st.S c (s.at st.S.P.length))
  | mutex op =>
    have e : ∀ (s : S3) b, (releaseEff s b).I = s.I ∧ (releaseEff s b).pins = s.pins := fun s b => by unfold releaseEff; split <;> exact ⟨rfl, rfl⟩
    cases op with
    | create | recover => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; rfl, pins (by rw [hS]; rfl)⟩
    | acquire m s => refine ⟨?_, fun _ => by rw [hV]; rfl, pins ?_⟩ <;> rw [hS] <;> simp only [effS] <;> split <;> rfl
    | unlock m g => exact ⟨by rw [hS]; exact congrFun (e _ _).1 l, fun _ => by rw [hV]; rfl, pins (by rw [hS]; exact (e _ _).2)⟩
  | release b =>
    have e : ∀ s : S3, (releaseEff s b).I = s.I ∧ (releaseEff s b).pins = s.pins := fun s => by unfold releaseEff; split <;> exact ⟨rfl, rfl⟩
    exact ⟨by rw [hS]; exact congrFun (e _).1 l, fun _ => by rw [hV]; rfl, pins (by rw [hS]; exact (e _).2)⟩
  | write b p vs => exact ⟨by rw [hS]; exact ite_eq_right hn, fun _ => by rw [hV]; exact written hn, pins (by rw [hS]; rfl)⟩
  | store b p ord vs => exact ⟨by rw [hS]; exact ite_eq_right hn, fun _ => by rw [hV]; exact written hn, pins (by rw [hS]; rfl)⟩
  | rmw b p ord f args => exact ⟨by rw [hS]; exact ite_eq_right hn, fun _ => by rw [hV]; rfl, pins (by rw [hS]; rfl)⟩
  | cas b p sc fl f e n =>
    refine ⟨?_, fun _ => by rw [hV]; rfl, pins (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))⟩
    rw [hS]
    cases o with
    | cas v b => cases b with
      | false => rfl
      | true => exact ite_eq_right hn
    | _ => exact h.1.elim
  | transfer b src b' dst =>
    have h₁ : l ∉ region st.S src := fun h => hn (.inl h)
    have h₂ : l ∉ region st.S dst := fun h => hn (.inr h)
    refine ⟨by rw [hS]; exact (ite_eq_right h₂).trans (ite_eq_right h₁), fun _ => ?_, pins (by rw [hS]; rfl)⟩
    rw [hV]; show moveContents st.S src dst st.V l = _
    unfold moveContents
    cases e : sourceOf st.S src dst l with
    | none => exact ite_eq_right h₁
    | some l₀ => exact absurd (mem_footprint.2 ⟨hlt, hlf, corr_partOf (s := st.S.flat) hk.1.1.2 hpre.dstUsable.lt _ _ _ (Nat.lt_succ_self _) (sourceOf_some e).2⟩) h₂
  | install x b p =>
    have hl : l ≠ p := fun e => hn (by
      show l ∈ region st.S p
      rw [e]; exact mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩)
    have e : (storeEff (st.S.view c) x p).pins = st.S.pins := by unfold storeEff; split <;> rfl
    refine ⟨?_, fun _ => by rw [hV]; exact written (by simpa using hl), pins (by rw [hS]; exact e)⟩
    rw [hS]; show (storeEff (st.S.view c) x p).I l = _
    unfold storeEff; split
    · exact ite_eq_right hl
    · rfl
  | endV p => exact ⟨by rw [hS]; exact ite_eq_right hn, fun _ => by rw [hV]; exact dropped hn, pins (by rw [hS]; rfl)⟩
  | free p b => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; exact dropped List.not_mem_nil, pins (by rw [hS]; rfl)⟩
  | bootExit | exit | finish => exact ⟨by rw [hS]; rfl, fun _ => by rw [hV]; exact dropped List.not_mem_nil, pins (by rw [hS]; rfl)⟩
  | alloc | bootEnter | enter => exact ⟨by rw [hS]; exact ite_eq_right (Nat.not_le.2 hlt), fun _ => by rw [hV]; rfl, pins (by rw [hS]; rfl)⟩

/-! ## At a state -/

/-- `a` is an active authority of own mode `Observe` that covers the leaf `l` (B4.4.1, B4.4.4). -/
def Reserves (S : SC) (a l : Nat) : Prop := ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = .observe ∧ l ∈ y.footprint

/-- An authority derived from one of own mode `Observe` has own mode `Observe` (S1 §51). -/
theorem ancs_observe {s : S3} (h2 : I2 s) {a : Nat} {y : Authority} (hy : s.A[a]? = some y) (hm : y.mode = .observe) :
    ∀ n j z, j < n → s.A[j]? = some z → a ∈ s.ancs j → z.mode = .observe
  | 0, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, z, hj, hz, ha => by
    obtain ⟨o, ho, hlt, ha⟩ := mem_chain ha
    have ho : z.origin = some o := by simpa [S3.org, hz] using ho
    obtain ⟨x, hx, hle, -, -⟩ := h2 j z o hz ho
    have hxm : x.mode = .observe := by
      rcases ha with rfl | ha
      · exact (Option.some.inj (hy.symm.trans hx)) ▸ hm
      · exact ancs_observe h2 hy hm n o x (by omega) hx ha
    rw [hxm] at hle; cases hz' : z.mode <;> simp_all [Mode.le]

/-- A reserved leaf is usable, and no authority has the effective mode `Modify` on it, in each state between the phases of a creation too (B4.4.4; S1 §43, §50, §51, §57; S2 C5). -/
theorem reserved_guards_base {S : SC} (hk : TransferPreserveAux.KBase S) {a l : Nat} (h : Reserves S a l) :
    S.flat.Usable l ∧ ∀ b, effective S.flat b l ≠ some .modify := by
  obtain ⟨y, hy, ya, ym, yl⟩ := h
  obtain ⟨-, hw, h1, h2, -, hnd, -⟩ := hk
  refine ⟨Decidable.byContradiction fun hu => ?_, fun b hb => ?_⟩
  · obtain ⟨hl, hlf⟩ := hw.footprints a y hy l yl
    exact hnd a y hy ya l hu l (mem_footprint.2 ⟨hl, hlf, hl, .inl rfl⟩) yl
  · obtain ⟨z, hz, za, zl, zm, h0⟩ := eff_modify hb
    by_cases hab : a = b
    · subst hab; cases Option.some.inj (hy.symm.trans hz); rw [ym] at zm; cases zm
    by_cases hba : b ∈ S.flat.ancs a
    · have := mem_descModes hy ya yl hba
      rw [h0] at this; cases this
    by_cases hba' : a ∈ S.flat.ancs b
    · rw [ancs_observe h2 hy ym _ b z (Nat.lt_succ_self b) hz hba'] at zm; cases zm
    · rw [(h1 a b y z l hab hy hz ya za yl zl hba' hba).2] at zm; cases zm

/-- A reserved leaf is outside every place on which a context has an exercisable right to modify, in each state between the phases of a creation too (S1 §43; S2 C5). -/
theorem Reserves.not_modified_base {S : SC} (hk : TransferPreserveAux.KBase S) {a l c p : Nat} (h : Reserves S a l) (hp : HasRight (S.view c) .modify p) :
    l ∉ region S p := fun hl => by
  obtain ⟨b, -, -, hb⟩ := hp
  have hb : Ern.MemoryModel.Access.Allows (effective S.flat b l) .modify := hb l hl
  exact (reserved_guards_base hk h).2 b (by
    unfold Ern.MemoryModel.Access.Allows OptP at hb; split at hb
    · rename_i e he; rw [he]; cases e
      · exact absurd hb (by decide)
      · rfl
    · exact hb.elim)

/-- The invariants of a state are those of the phases of a creation, with the anchor orders (S1 §57; S2 C20). -/
theorem base_of_inv {S : SC} (hk : KInvCA S) : TransferPreserveAux.KBase S := by
  obtain ⟨⟨⟨hfr, hw⟩, ⟨⟨h1, h2, h3, -⟩, -, hnd⟩, -⟩, -⟩ := id hk
  exact ⟨hfr, hw, h1, h2, h3, hnd, hk.2.1, hk.2.2⟩

/-- **A reserved leaf is usable, and no authority has the effective mode `Modify` on it** (B4.4.4; S1 §43, §50, §51, §57). -/
theorem reserved_guards {S : SC} (hk : KInvCA S) {a l : Nat} (h : Reserves S a l) :
    S.flat.Usable l ∧ ∀ b, effective S.flat b l ≠ some .modify := reserved_guards_base (base_of_inv hk) h

/-- A reserved leaf is outside every place on which a context has an exercisable right to modify (S1 §43). -/
theorem Reserves.not_modified {S : SC} (hk : KInvCA S) {a l c p : Nat} (h : Reserves S a l) (hp : HasRight (S.view c) .modify p) :
    l ∉ region S p := h.not_modified_base (base_of_inv hk) hp

/-- **A reserved leaf is outside every source of a creation** (B4.4.4; B7.5; S2 C5, item 1): the creator exercises `Modify` on it at its phase. -/
theorem Reserves.not_sent {k : K} {fin : S3} {c a l : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, Reserves S a l → ValTransfersPre k fin c S vs → TransferPreserveAux.KBase S →
    (∀ v ∈ vs, TransferPreserveAux.FrameOwned S.P v.2) → ∀ v ∈ vs, l ∉ region S v.1
  | v :: vs, S, h, ⟨hp, hrest⟩, hk, hown, w, hw => by
    rcases List.mem_cons.1 hw with rfl | hw
    · exact h.not_modified_base hk hp.srcRight
    · have hlen : (transferEffC S c v.1 v.2).P.length = S.P.length := transfer_len (S.view c) v.1 v.2
      have hpar : parentOf (transferEffC S c v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view c) v.1 v.2
      have h' : Reserves (transferEffC S c v.1 v.2) a l := by
        obtain ⟨y, hy, ya, ym, yl⟩ := h
        have hA : (transferEffC S c v.1 v.2).A[a]? = some (if heldIn S.P v.1 y.holder then { y with holder := mvTo S.P v.1 v.2 y.holder } else y) := by
          show (transferEff (S.view c) v.1 v.2).A[a]? = _
          rw [transfer_A_get, show (S.view c).A[a]? = some y from hy]; rfl
        refine ⟨_, hA, ?_, ?_, ?_⟩ <;> split <;> assumption
      have := h'.not_sent hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) w hw
      unfold region at this ⊢
      rwa [footprint_congr hlen hpar] at this

/-- `Reserves.not_sent` for the sources of a launch (B7.5). -/
theorem Reserves.not_boarded {k : K} {S : SC} {c a l : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} (hk : KInvCA S) (h : Reserves S a l) (hp : LaunchPre k S c ps ls vs) :
    ∀ v ∈ vs, l ∉ region (Placing S ls) v.1 := by
  intro v hv
  cases vs with
  | nil => cases hv
  | cons w vs =>
    have hp : SpawnValPre k S c ps ls (w :: vs) := hp
    obtain ⟨hb, hown⟩ := launch_base hk hp
    refine Reserves.not_sent (a := a) (S := spawnCreate S c ls) ?_ hp.transfers hb hown v hv
    obtain ⟨y, hy, ya, ym, yl⟩ := h
    refine ⟨y, ?_, ya, ym, yl⟩
    show (enterEff (S.view c) [] ls).A[a]? = _
    have hlt : a < (S.view c).A.length := lt_of_getElem? hy
    simp only [enterEff]
    rw [List.getElem?_append_left (by rw [length_mapI]; exact hlt), getElem?_mapI, show (S.view c).A[a]? = some y from hy]
    simp

/-! ## Along a step -/

/-- The step writes the leaf `l` by an O11 (S1 §68; S2 C39): a shared store, an RMW, or the success of a CAS. -/
def SharedWrite (S : SC) : Demand Θ → Obs → Nat → Prop
  | .store _ p _ _, _, l | .rmw _ p _ _ _, _, l | .cas _ p _ _ _ _ _, .cas _ true, l => l ∈ region S p
  | _, _, _ => False

/-- An O11 writes no leaf without a shared discipline (S2 C35, C39). -/
theorem Succ.shared_discipline {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (h : Succ c r st o w st')
    {l : Nat} (hl : SharedWrite st.S r o l) : Θ.ks.SharedDiscipline l ≠ none := by
  have hpre := (kout_ok h.1 h.2.2.1).1
  cases r with
  | store a p ord vs => exact hpre.discipline.1 l hl
  | rmw a p ord f args =>
    obtain ⟨l', sz, al, hr, hd, -⟩ := (hpre 0).discipline
    have hl : l ∈ region st.S p := hl
    rw [hr, List.mem_singleton] at hl; rw [hl, hd]; nofun
  | cas a p sc fl f e n =>
    cases o with
    | cas v b => cases b with
      | false => exact hl.elim
      | true =>
        have hp := hpre.2
        cases hu : unitOf (region st.S p) with
        | none => rw [hu] at hp; exact hp.elim
        | some l' =>
          rw [hu] at hp
          have hl : l ∈ region st.S p := hl
          rw [unitOf_eq hu, List.mem_singleton] at hl
          obtain ⟨sz, al, hd⟩ := hp.atomic
          rw [hl, hd]; nofun
    | _ => exact hl.elim
  | _ => exact hl.elim

/-- **One step keeps what a reservation covers** (B4.4.4), whatever its context: the initialization of the leaf, unless the step is an O11 on
it, and its content, under the same exception, if the reservation is still active after the step. -/
theorem reserved_step {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S)
    (hk' : KInvCA st'.S) (h : Succ c r st o w st') {a l : Nat} (ha : Reserves st.S a l) (ha' : Reserves st'.S a l)
    (hn : ¬ SharedWrite st.S r o l) : st'.S.I l = st.S.I l ∧ (Ordinary Θ l → st'.V l = st.V l) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok h.1 h.2.2.1
  obtain ⟨hlt, hlf⟩ : l < st.S.P.length ∧ isLeaf st.S.P l := by
    obtain ⟨y, hy, -, -, yl⟩ := ha; exact hk.1.1.2.footprints a y hy l yl
  by_cases hx : ActsOn st.S r l
  · -- an O10, an O4, an O8, an O12 and an O15 need a `Modify` that the reservation excludes; the failure of a CAS changes nothing
    have out : ∀ {p}, HasRight (st.S.view c) .modify p → l ∉ region st.S p := fun hp => ha.not_modified hk hp
    cases r with
    | launch ps s vs => obtain ⟨v, hv, hl⟩ := hx; exact absurd hl (ha.not_boarded hk hpre v hv)
    | write b p vs => exact absurd (hpre.effectiveModify l hx) ((reserved_guards hk ha).2 b)
    | store => exact absurd hx hn
    | rmw => exact absurd hx hn
    | cas b p sc fl f e n =>
      cases o with
      | cas v b => cases b with
        | false => exact ⟨by rw [hS]; rfl, fun _ => by rw [h.2.2.2.1]; rfl⟩
        | true => exact absurd hx hn
      | _ => exact h.1.elim
    | endV p => exact absurd hx (out hpre.right)
    | pin b p => exact absurd hx (out hpre.right)
    | install x b p => exact absurd hx (out hpre.right)
    | transfer b src b' dst => exact (hx.elim (out hpre.srcRight) (out hpre.dstRight)).elim
    | _ => exact hx.elim
  · have := untouched_step hk h hlt hlf (reserved_guards hk' ha').1 hx
    exact ⟨this.1, this.2.1⟩

/-! ## Along an execution -/

/-- The transition writes the leaf `l` by an O11. -/
def Act.SharedWrite (S : SC) (l : Nat) : Act Θ X → Prop
  | .op _ (.core d) o _ _ => ControlFlow.SharedWrite S d o l
  | _ => False

section
variable {P : Program Θ Empty} {m : Mach}

/-- **An authority that is active at both ends of an interval was active in between** (B4.4.4; S1 §42, §58), with the same mode
and the same footprint, whatever this footprint is, the empty one included: the identity is enough. -/
theorem reservation_active {s s₁ s' : RunState (Ctl Θ Empty)} {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr₁ : Run (Step P (Ext.empty Θ) m) s h₁ s₁) (hr₂ : Run (Step P (Ext.empty Θ) m) s₁ h₂ s') {a : Nat} {y : Authority}
    (hy : (stateAt s).A[a]? = some y) (ha' : (stateAt s').flat.Active a) :
    ∃ z, (stateAt s₁).A[a]? = some z ∧ z.active = true ∧ z.mode = y.mode ∧ z.footprint = y.footprint := by
  obtain ⟨z, hz, hm, hf, -⟩ := (run_counted (Ext.empty_lawful m) hr₁).2 a y hy
  obtain ⟨z', hz', za⟩ := (run_counted (Ext.empty_lawful m) hr₂).2.active_back ha' (lt_of_getElem? hz)
  obtain rfl := Option.some.inj (hz.symm.trans hz')
  exact ⟨z, hz, za, hm, hf⟩

/-- **What a reservation guarantees during its interval** (B4.4.4): at each state between two ends where `a` is active, `a` still
covers the leaf with its own mode `Observe`, the leaf is usable, and no authority has the effective mode `Modify` on it. -/
theorem reservation_guards (hdd : DDSound Θ.ks.toK) {s s₁ s' : RunState (Ctl Θ Empty)}
    {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s))
    (hr₁ : Run (Step P (Ext.empty Θ) m) s h₁ s₁) (hr₂ : Run (Step P (Ext.empty Θ) m) s₁ h₂ s') {a l : Nat}
    (ha : Reserves (stateAt s) a l) (ha' : (stateAt s').flat.Active a) :
    Reserves (stateAt s₁) a l ∧ (stateAt s₁).flat.Usable l ∧ ∀ b, effective (stateAt s₁).flat b l ≠ some .modify := by
  obtain ⟨y, hy, -, ym, yl⟩ := ha
  obtain ⟨z, hz, za, zm, zf⟩ := reservation_active hr₁ hr₂ hy ha'
  have h : Reserves (stateAt s₁) a l := ⟨z, hz, za, zm.trans ym, zf ▸ yl⟩
  exact ⟨h, reserved_guards (run_kInvCA (Ext.empty_lawful m) hdd hr₁ hk) h⟩

/-- **What a reservation keeps** (B4.4.4): over an interval at both ends of which `a` is active, the initialization of a leaf that `a`
covers is the same at both ends, and so is its content in `V` if the leaf is ordinary, unless the history has an O11 on this
leaf. The contexts that act are arbitrary; the steps may be entries, installations, nested exits and the ends of other
storage. The interval can be cut at any state (`reservation_guards`), so this holds at each state of it. -/
theorem reservation_keeps (hdd : DDSound Θ.ks.toK) {s s' : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s)) (hr : Run (Step P (Ext.empty Θ) m) s h s') {a l : Nat}
    (ha : Reserves (stateAt s) a l) (ha' : (stateAt s').flat.Active a) :
    ((stateAt s').I l = (stateAt s).I l ∧ (Ordinary Θ l → (sharedAt s').V l = (sharedAt s).V l)) ∨
      ∃ x ∈ h, x.2.SharedWrite x.1.st.S l := by
  have e : ∀ s : RunState (Ctl Θ Empty), (sharedAt s).S = stateAt s := fun s => by cases s <;> rfl
  induction hr with
  | nil => exact .inl ⟨rfl, fun _ => rfl⟩
  | @cons σ a₀ s₁ s₂ h hs hr ih =>
    have hr₁ : Run (Step P (Ext.empty Θ) m) (.running σ) [(σ, a₀)] s₁ := .cons hs (.nil _)
    have hk₁ := run_kInvCA (Ext.empty_lawful m) hdd hr₁ hk
    have h₁ := (reservation_guards hdd hk hr₁ hr ha ha').1
    rcases ih hk₁ h₁ ha' with ⟨h₂, h₃⟩ | ⟨x, hx, hw⟩
    · by_cases hw : a₀.SharedWrite σ.st.S l
      · exact .inr ⟨_, List.mem_cons_self, hw⟩
      · left
        have : (stateAt s₁).I l = σ.st.S.I l ∧ (Ordinary Θ l → (sharedAt s₁).V l = σ.st.V l) := by
          cases hs with
          | tau | complete | trap | exhausted => exact ⟨rfl, fun _ => rfl⟩
          | failed => exact (by assumption : Empty).elim
          | @op c q r o out _ _ _ hout =>
            cases r with
            | ext x => exact x.elim
            | core d =>
              obtain ⟨res, hs, -⟩ := hout
              exact reserved_step hk hk₁ hs ha h₁ hw
        exact ⟨h₂.trans this.1, fun ho => (h₃ ho).trans (this.2 ho)⟩
    · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hw⟩

/-- **The content of a leaf without shared discipline is kept**, without exception (B4.4.4; S2 C35, C39): no O11 writes it. -/
theorem reservation_content (hdd : DDSound Θ.ks.toK) {s s' : RunState (Ctl Θ Empty)}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hk : KInvCA (stateAt s)) (hr : Run (Step P (Ext.empty Θ) m) s h s') {a l : Nat}
    (ha : Reserves (stateAt s) a l) (ha' : (stateAt s').flat.Active a) (hl : Θ.ks.SharedDiscipline l = none) :
    (stateAt s').I l = (stateAt s).I l ∧ (sharedAt s').V l = (sharedAt s).V l := by
  have ho : Ordinary Θ l := by unfold Ordinary AtomicLeaf; rw [hl]; exact ⟨by simp, by simp⟩
  rcases reservation_keeps hdd hk hr ha ha' with h | ⟨x, hx, hw⟩
  · exact ⟨h.1, h.2 ho⟩
  · exfalso
    obtain ⟨σ, a₀⟩ := x
    obtain ⟨s₁, hs⟩ : ∃ s₁, Step P (Ext.empty Θ) m σ a₀ s₁ := by
      clear ha ha' hk
      induction hr with
      | nil => cases hx
      | cons hs _ ih =>
        rcases List.mem_cons.1 hx with e | hx
        · cases e; exact ⟨_, hs⟩
        · exact ih hx
    cases hs with
    | tau | complete | trap | exhausted | failed => exact hw
    | @op c q r o out _ _ _ hout =>
      cases r with
      | ext x => exact x.elim
      | core d => obtain ⟨res, hs, -⟩ := hout; exact hs.shared_discipline hw hl

end

end Ern.ControlFlow
