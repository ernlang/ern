import Ern.ControlFlow.Boot
import Ern.ControlFlow.Places

/-!
# Storage identities, content occurrences and validity (B3.9.2)

Four notions are kept apart:

* a storage identity is the index of a place; it is usable or not (`S3.Usable`);
* a content occurrence is the pair of a transition and a leaf where the content of a leaf was established
  (`Occ`, `occAt`). It is an analysis token, not a component of the state;
* the eligibility of a leaf is its membership in the content domain (`ContentLeaf`);
* the end occurrence of a role (B3.5.5) belongs to the designation of ends, not to this module.

`succ_usable` gives the exact set of identities that each represented operation ends (`Dies`); no operation
revives one (`dead_stays`), whether or not it had a content. `ValidityOnce` and `IdsBound` follow on every
history from an initial configuration (`run_validityOnce`, `run_idsBound`).

The transitions of an extension keep these facts by the obligation `Ext.KeepsIds` of its provider.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The identities that a step ends -/

/-- The storage identities that a successful step ends, read on its operands and on the state before it
(B3.9.2): the storage owned, directly or transitively, by the value of an O12 (S1 §69); the freed root, its
parts and the storage that they own transitively for an O13 (S1 §70); the places of the popped frame, owned
storage included, for the exit of the entry or of a call (S1 §73). No other represented operation ends one. -/
def Dies (S : SC) (c : Nat) : Demand Θ → Nat → Prop
  | .endV p, q => OwnedIn S.P p q
  | .free p _, q => FreedPlace S.P p q
  | .bootExit, q | .exit, q => FrameOf S.flat q ((S.stk c).headD 0)
  | _, _ => False

private theorem usable_frames {s : S3} {F' : Frames} {q f : Nat} (h : s.Usable q) (hf : FrameOf s q f)
    (hm : f ∈ F') : ({ s with F := F' } : S3).Usable q := by
  induction h with
  | @frame q g pl hpl hd ho _ =>
    have := hf.det (.frame hpl ho); subst this
    exact .frame hpl hd ho hm
  | @place q o pl hpl hd ho _ ih =>
    refine .place hpl hd ho (ih ?_)
    cases hf with
    | frame hpl' ho' => rw [hpl] at hpl'; cases hpl'; rw [ho] at ho'; cases ho'
    | place hpl' ho' hf' => rw [hpl] at hpl'; cases hpl'; rw [ho] at ho'; cases ho'; exact hf'

/-- The usability of the existing places after a successful operation (S1 §40, §§60–75; B3.9.2): those that
were usable and that the step does not end. In particular an O4 ends no identity, whatever becomes of the
contents, and an O12 does not end the place that it designates (`endV_keeps`). -/
theorem succ_usable {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (h : Succ c r st o w st') {q : Nat} (hq : q < st.S.P.length) :
    st'.S.flat.Usable q ↔ st.S.flat.Usable q ∧ ¬ Dies st.S c r q := by
  obtain ⟨hsh, -, hout, -, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have none : (st'.S.flat.Usable q ↔ st.S.flat.Usable q) → ¬ Dies st.S c r q →
      (st'.S.flat.Usable q ↔ st.S.flat.Usable q ∧ ¬ Dies st.S c r q) := fun h hn => by simp [h, hn]
  have same : ∀ {t : S3}, st'.S = st.S.set t → t.P = st.S.P → t.dead = st.S.dead →
      (st'.S.flat.Usable q ↔ st.S.flat.Usable q) := fun e hP hd => by
    rw [e]; exact PreservationAux.set_usable_iff hP hd
  have view : ∀ {q}, st.S.Live c → ((st.S.view c).Usable q ↔ st.S.flat.Usable q) := fun hl =>
    usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hl
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, EnterPreC st.S c ps ls → st'.S = enterEffC st.S c ps ls →
      (st'.S.flat.Usable q ↔ st.S.flat.Usable q) := by
    intro ps ls hpre hS
    have hl : st.S.Live c := SC.live_of_stk hpre.callerLive
    have hwv : WF3 (st.S.view c) := (PreservationAux.view_facts hk hl).1
    have hpush := PreservationAux.enter_push (ps := ps) (ls := ls) hk.1.1.1 hpre.callerLive
    have : st'.S.flat.Usable q ↔ (enterEff (st.S.view c) ps ls).Usable q := by
      rw [hS]
      refine usable_mem_congr (t := enterEff (st.S.view c) ps ls)
        (F' := (enterEffC st.S c ps ls).frames) fun f => ?_
      rw [hpush.mem f]
      show _ ↔ f ∈ st.S.nF :: (st.S.view c).F
      rw [List.mem_cons, SC.mem_view_F hl]
    rw [this, ← view hl]
    exact ⟨fun h => enter_usable_back hwv h hq, enter_usable_old⟩
  cases r with
  | value | pure | readV | follow | observe | join => exact none (by rw [hS]; exact Iff.rfl) id
  | write | store | rmw | bootDerive | derive | split | depend | pin | unpin =>
    exact none (same hS rfl rfl) id
  | cas a p sc fl f e n =>
    refine none ?_ id
    cases o with
    | cas v b => cases b with
      | false => rw [hS]; exact Iff.rfl
      | true => exact same hS rfl rfl
    | _ => exact hsh.elim
  | release a =>
    refine none (same hS ?_ ?_) id <;> (unfold releaseEff; split <;> rfl)
  | install x a p =>
    refine none (same (t := storeEff (st.S.view c) x p) hS ?_ ?_) id <;> (unfold storeEff; split <;> rfl)
  | transfer a src a' dst =>
    exact none (by rw [hS]; exact (transfer_facts hk hpre).2.2.2.1 q) id
  | alloc pr ow s =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.ownerRight
    have hwv : WF3 (st.S.view c) := (PreservationAux.view_facts hk hl).1
    refine none ?_ id
    have hS' : st'.S = st.S.set (allocEff (st.S.view c) ow (s.at st.S.P.length)) := hS
    rw [hS', PreservationAux.set_usable (t := allocEff (st.S.view c) ow (s.at st.S.P.length))
      fun f => SC.mem_view_F hl, ← view hl]
    exact ⟨fun h => Alloc.usable_back hwv h hq, Alloc.usable_old⟩
  | bootEnter ps ls => exact none (entered hpre hS) id
  | enter ps s => exact none (entered hpre hS) id
  | endV p =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    have hS' : st'.S = st.S.set (endUseEff (st.S.view c) p) := hS
    rw [hS', endV_usable hl, ← view hl]
    refine ⟨fun h => ⟨EndFree.endUseS_usable h, fun hn => ?_⟩, fun ⟨h, hn⟩ =>
      Decidable.byContradiction fun h' => hn (EndFree.owned_of_endUseS h h')⟩
    have := EndFree.dead_false h
    simp only [endUseS, Bool.or_eq_false_iff, decide_eq_false_iff_not] at this
    exact this.2 hn
  | free p a =>
    have hl : st.S.Live c := SC.live_of_hasRight hpre.right
    have hS' : st'.S = st.S.set (freeEff (st.S.view c) p) := hS
    rw [hS', free_usable hl, view hl]; exact Iff.rfl
  | bootExit | exit =>
    have hS' : st'.S = exitEffC st.S c := hS
    have hnd := hk.1.1.1.nodup
    have hp := exitEffC_pop hnd hpre.hasCaller
    have hf : ∀ f, f ∈ (exitEffC st.S c).frames ↔ f ∈ st.S.frames ∧ f ≠ (st.S.stk c).headD 0 := by
      intro f
      have hc := hp.stk_c
      have hcn : (st.S.stk c).Nodup := SC.stk_nodup hnd c
      refine ⟨fun h => ⟨exit_frames_sub hnd hpre.hasCaller h, fun e => ?_⟩, fun ⟨h, hne⟩ => ?_⟩
      · obtain ⟨d, hd⟩ := SC.mem_frames.1 h
        rw [hp.stk d] at hd
        split at hd
        · rw [hc] at hcn; exact (List.nodup_cons.1 hcn).1 (e ▸ hd)
        · rename_i hdc
          have h₁ : f ∈ st.S.stk c := by rw [hc, e]; exact List.mem_cons_self ..
          exact hdc (ReparentAux.stk_unique hnd hd h₁)
      · obtain ⟨d, hd⟩ := SC.mem_frames.1 h
        refine SC.mem_frames.2 ⟨d, ?_⟩
        rw [hp.stk d]; split
        · rename_i hdc; subst hdc; rw [hc] at hd
          exact (List.mem_cons.1 hd).resolve_left hne
        · exact hd
    rw [hS']
    constructor
    · intro h
      have hu : st.S.flat.Usable q := S3.Usable.mono (s' := (exitEffC st.S c).flat) (s := st.S.flat) rfl
        (fun f h => ((hf f).1 h).1) (fun _ h => h) h
      refine ⟨hu, fun hd => ?_⟩
      obtain ⟨f, hff, hm⟩ := h.frameOf
      have : FrameOf st.S.flat q f := (FrameOf.congr (s := st.S.flat) (s' := (exitEffC st.S c).flat) rfl).1 hff
      exact ((hf f).1 hm).2 (this.det hd)
    · rintro ⟨hu, hn⟩
      obtain ⟨f, hff, hm⟩ := hu.frameOf
      have := usable_frames (F' := (exitEffC st.S c).frames) hu hff
        ((hf f).2 ⟨hm, fun e => hn (show FrameOf _ _ _ from e ▸ hff)⟩)
      exact (S3.Usable.congr (s := { st.S.flat with F := (exitEffC st.S c).frames })
        (s' := (exitEffC st.S c).flat) rfl rfl rfl).2 this

/-- An O12 does not end the validity of the place that it designates, nor of its parts (B3.9.2; S1 §69): its
leaves become `Uninit` and stay usable. -/
theorem endV_keeps {c p : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (h : Succ c (.endV p : Demand Θ) st o w st') {q : Nat} (hq : partOf st.S.P q p) :
    st.S.flat.Usable q ∧ st'.S.flat.Usable q := by
  have hpre : EndUsePre Θ.ks.toK (st.S.view c) p := (kout_ok h.1 h.2.2.1).1
  have hl : st.S.Live c := SC.live_of_hasRight hpre.right
  have hwv := (PreservationAux.view_facts hk hl).1
  have hu : (st.S.view c).Usable q := usable_of_partOf hwv _ q p (Nat.lt_succ_self q) hq hpre.usable
  have hf := PreservationAux.view_usable_flat hl hu
  refine ⟨hf, (succ_usable hk h hf.lt).2 ⟨hf, fun hd => ?_⟩⟩
  obtain ⟨plq, plp, hplq, hplp, ho⟩ := hwv.ownerOf hq
  refine EndFree.not_ownedIn_chain hwv hpre.usable (.inl rfl) ?_
  cases (show OwnedIn (st.S.view c).P p q from hd) with
  | direct hpl hpo hpart => rw [hplq] at hpl; cases hpl; exact .direct hplp (ho.symm.trans hpo) hpart
  | step hpl hpo hs => rw [hplq] at hpl; cases hpl; exact .step hplp (ho.symm.trans hpo) hs

/-- The identities that a successful operation creates are new ones (B3.9.2: no epoch of a dead identity): the
places after it are those before it, then places that no earlier designation names. -/
theorem succ_grow {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') : GrowS st.S st'.S := lrun_grow (succ_trace h).restricted.run

/-! ## `IdsBound` (B3.9.2; `B1-R03`) -/

/-- `IdsBound` (B3.9.2; `B1-R03`): every origin named by an authority, active or not, and every anchor of a
place, usable or not, is the identity of an existing authority. -/
structure IdsBound (S : SC) : Prop where
  origin : ∀ (b : Nat) (y : Authority) (a : Nat), S.A[b]? = some y → y.origin = some a → a < S.A.length
  deps : ∀ q, ∀ x ∈ S.D q, x < S.A.length

/-- Its first clause is a consequence of the inherited well-formedness (S1 §49.5). -/
theorem idsBound_of_deps {S : SC} (hk : KInvCA S) (h : ∀ q, ∀ x ∈ S.D q, x < S.A.length) : IdsBound S :=
  ⟨fun b y a hy ho => Nat.lt_trans (hk.1.1.2.origins b y a hy ho) (lt_of_getElem? hy), h⟩

/-- A successful operation keeps the bounds (B3.9.2; S1 §§60–75): O1, O2, O6 and O14 append authorities, O4
moves the anchors with the value, O5 and O8 add an existing one, and the exit replaces an anchor by an origin
of its chain. -/
theorem succ_idsBound (hdd : DDSound Θ.ks.toK) {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs}
    {w : Edge × Option LVal} (hk : KInvCA st.S) (h : Succ c r st o w st') (hb : IdsBound st.S) :
    IdsBound st'.S := by
  refine idsBound_of_deps (lrun_kInvCA hdd (succ_trace h).restricted.run hk) ?_
  obtain ⟨hsh, -, hout, -, -, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have keep : st.S.A.length ≤ st'.S.A.length →
      (∀ q, ∀ x ∈ st'.S.D q, (∃ q', x ∈ st.S.D q') ∨ x < st.S.A.length) →
      ∀ q, ∀ x ∈ st'.S.D q, x < st'.S.A.length := fun hl hd q x hx =>
    Nat.lt_of_lt_of_le ((hd q x hx).elim (fun ⟨q', h⟩ => hb.deps q' x h) id) hl
  have quiet : ∀ {t : S3}, st'.S = st.S.set t → st.S.A.length ≤ t.A.length → t.D = st.S.D →
      ∀ q, ∀ x ∈ st'.S.D q, x < st'.S.A.length := fun e hl hd =>
    keep (by rw [e]; exact hl) fun q x hx => .inl ⟨q, by rw [e] at hx; rw [← hd]; exact hx⟩
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, st'.S = enterEffC st.S c ps ls →
      ∀ q, ∀ x ∈ st'.S.D q, x < st'.S.A.length := by
    intro ps ls hS
    have hS' : st'.S = enterEffC st.S c ps ls := hS
    refine keep (by rw [hS']; simp [enterEffC, SC.set, SC.view, SC.flat, enterEff, length_mapI]) fun q x hx => .inl ⟨q, ?_⟩
    rw [hS'] at hx
    replace hx : x ∈ if st.S.P.length ≤ q then [] else st.S.D q := hx
    split at hx
    · cases hx
    · exact hx
  cases r with
  | value | pure | readV | follow | observe | join => rw [hS]; exact hb.deps
  | write | store | rmw | pin | unpin => exact quiet hS (Nat.le_refl _) rfl
  | bootDerive | derive | split =>
    exact quiet hS (by simp [deriveEff, S3.addAuth, splitEff, SC.view, SC.flat]) rfl
  | cas a p sc fl f e n =>
    cases o with
    | cas v b => cases b with
      | false => rw [hS]; exact hb.deps
      | true => exact quiet hS (Nat.le_refl _) rfl
    | _ => exact hsh.elim
  | release a =>
    obtain ⟨x₀, hx₀, -⟩ := hpre.active
    have hS' : st'.S = st.S.set (releaseEff (st.S.view c) a) := hS
    rw [releaseEff_eq hx₀] at hS'
    refine keep (by rw [hS']; simp [SC.set, SC.view, SC.flat]) fun q x hx => .inl ⟨q, ?_⟩
    rw [hS'] at hx
    replace hx : x ∈ if x₀.holder = .place q then (st.S.D q).filter (· != a) else st.S.D q := hx
    split at hx
    · exact (List.mem_filter.1 hx).1
    · exact hx
  | install z a p =>
    have hdh := hpre.derivedHeld
    obtain ⟨y, hy⟩ : ∃ y, (st.S.view c).A[z]? = some y := by
      cases e : (st.S.view c).A[z]? with
      | none => rw [e] at hdh; exact hdh.elim
      | some y => exact ⟨y, rfl⟩
    have hS' : st'.S = st.S.set (storeEff (st.S.view c) z p) := hS
    unfold storeEff at hS'; rw [hy] at hS'
    refine keep (by rw [hS']; simp [SC.set, SC.view, SC.flat]) fun q x hx => ?_
    rw [hS'] at hx
    replace hx : x ∈ if q = p then st.S.D p ++ [z] else st.S.D q := hx
    split at hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl ⟨p, hx⟩
      · rw [List.mem_singleton.1 hx]; exact .inr (lt_of_getElem? hy)
    · exact .inl ⟨q, hx⟩
  | depend a p z =>
    obtain ⟨y, hy, -⟩ := hpre.anchorActive
    have hS' : st'.S = st.S.set (dependEff (st.S.view c) p z) := hS
    refine keep (by rw [hS']; exact Nat.le_refl _) fun q x hx => ?_
    rw [hS'] at hx
    replace hx : x ∈ if q = p then st.S.D p ++ [z] else st.S.D q := hx
    split at hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl ⟨p, hx⟩
      · rw [List.mem_singleton.1 hx]; exact .inr (lt_of_getElem? hy)
    · exact .inl ⟨q, hx⟩
  | transfer a src a' dst =>
    have hS' : st'.S = st.S.set (transferEff (st.S.view c) src dst) := hS
    refine keep (by rw [hS']; simp [SC.set, SC.view, SC.flat, transferEff]) fun q x hx => .inl ?_
    rw [hS'] at hx
    replace hx : x ∈ if partOf st.S.P q src then [] else st.S.D q ++ movedTo (st.S.view c) src dst q := hx
    split at hx
    · cases hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact ⟨q, hx⟩
      · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hx; exact ⟨r, hr⟩
  | alloc pr ow s =>
    have hS' : st'.S = st.S.set (allocEff (st.S.view c) ow (s.at st.S.P.length)) := hS
    refine keep (by rw [hS']; simp [SC.set, SC.view, SC.flat, allocEff]) fun q x hx => .inl ⟨q, ?_⟩
    rw [hS'] at hx
    replace hx : x ∈ if st.S.P.length ≤ q then [] else st.S.D q := hx
    split at hx
    · cases hx
    · exact hx
  | bootEnter ps ls => exact entered hS
  | enter ps s => exact entered hS
  | endV p =>
    have hS' : st'.S = st.S.set (endUseEff (st.S.view c) p) := hS
    refine keep (by rw [hS']; simp [SC.set, SC.view, SC.flat, endUseEff, endUseS, cleanup])
      fun q x hx => .inl ⟨q, ?_⟩
    rw [hS'] at hx
    replace hx : x ∈ if partOf st.S.P q p then [] else st.S.D q := hx
    split at hx
    · cases hx
    · exact hx
  | free p a =>
    exact quiet (t := freeEff (st.S.view c) p) hS (by simp [SC.view, SC.flat, freeEff, freeS, cleanup]) rfl
  | bootExit | exit =>
    have hS' : st'.S = exitEffC st.S c := hS
    refine keep (by rw [hS']; simp [exitEffC, SC.set, SC.view, SC.flat, exitEff, length_mapI]) fun q x hx => ?_
    rw [hS'] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 (show x ∈ (st.S.D q).map fun x =>
      (firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x)).getD x from hx)
    cases e : firstSurv (st.S.view c) (st.S.view c).F.tail (z :: (st.S.view c).ancs z) with
    | none => exact .inl ⟨q, hz⟩
    | some y =>
      rcases List.mem_cons.1 (List.mem_of_find?_eq_some e) with rfl | hy
      · exact .inl ⟨q, hz⟩
      · exact .inr (Nat.lt_trans (chain_lt hy) (hb.deps q z hz))

/-- The bounds hold in every initial state (S1 §47; B1.6): no dependency is declared there. -/
theorem init_idsBound {P : Program Θ X} (hP : InitContract P) : IdsBound P.initShared.S :=
  idsBound_of_deps (init_contentInv hP).1.kernel fun _ _ h => by cases h

/-! ## The contents that a step establishes, transports and removes (B3.9.1–2) -/

variable (Θ) in
/-- The content that the step itself establishes on the leaf `l`, if any: the value of an ordinary write, or the
passive representation that an O8 installs (B1.4.2–5; B3.9.1). -/
def establishes (S : SC) : Demand Θ → Nat → Option Nat
  | .write _ p vs, l | .store _ p _ vs, l => assoc (region S p) vs l
  | .install x _ p, l => if l = p then some (Θ.repr x) else none
  | _, _ => none

/-- The leaf whose content the step transports to the leaf `l`, if any: the corresponding source leaf of an
O4 (S1 §63.2; B3.9.1). -/
def movedFrom (S : SC) : Demand Θ → Nat → Option Nat
  | .transfer _ src _ dst, l => sourceOf S src dst l
  | _, _ => none

/-- The leaves that a step leaves without content while their storage lives (B3.9.2): those of the place of an
O12 and those of the source of an O4. -/
def Empties (S : SC) : Demand Θ → Nat → Prop
  | .endV p, l => l ∈ region S p
  | .transfer _ src _ _, l => l ∈ region S src
  | _, _ => False

/-- The content of an eligible leaf after a step (B3.9.1): the one that the step establishes, else the one that
it transports, else the one that the leaf had. No content is made from an authority identity, except the
representation that an O8 establishes. -/
theorem succ_content {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') (hs' : StoredInv Θ st') {l : Nat} (hl : ContentLeaf Θ st'.S l) :
    st'.V l = match establishes Θ st.S r l with
      | some v => some v
      | none => match movedFrom st.S r l with
        | some l₀ => st.V l₀
        | none => st.V l := by
  have hne := (hs'.vInvO l).2 hl
  have ho := hl.2.2.2
  have hV := h.2.2.2.1
  have drop : ∀ {S S' : SC} {e : List Nat}, dropContents S S' e st.V l ≠ none →
      dropContents S S' e st.V l = st.V l := fun h => by
    unfold dropContents at h ⊢; split at h <;> simp_all
  rw [hV] at hne ⊢
  cases r with
  | write a p vs | store a p ord vs =>
    show setContents Θ st.V (region st.S p) vs l = _
    unfold setContents establishes movedFrom
    simp only [ho, ite_true]
    cases assoc (region st.S p) vs l <;> rfl
  | install x a p =>
    show setContents Θ st.V [p] [Θ.repr x] l = _
    unfold setContents establishes movedFrom
    simp only [ho, ite_true, assoc]
    by_cases e : l = p <;> simp [e]
  | transfer a src a' dst =>
    replace hne : moveContents st.S src dst st.V l ≠ none := hne
    show moveContents st.S src dst st.V l = _
    unfold moveContents at hne ⊢
    simp only [establishes, movedFrom]
    cases e : sourceOf st.S src dst l with
    | some l₀ => rfl
    | none => rw [e] at hne; dsimp only at hne ⊢; split at hne <;> simp_all
  | endV p => exact drop hne
  | free p a => exact drop hne
  | bootExit | exit => exact drop hne
  | _ => rfl

/-- The eligible leaves after a step (B3.9.2): a leaf enters the content domain only by a content that the step
establishes or transports there. -/
theorem succ_eligible {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') (hs : StoredInv Θ st) (hs' : StoredInv Θ st') {l : Nat}
    (hl : ContentLeaf Θ st'.S l) (hn : ¬ ContentLeaf Θ st.S l) :
    establishes Θ st.S r l ≠ none ∨ ∃ l₀, movedFrom st.S r l = some l₀ ∧ ContentLeaf Θ st.S l₀ := by
  have hV := succ_content h hs' hl
  have hne := (hs'.vInvO l).2 hl
  cases e : establishes Θ st.S r l with
  | some v => exact .inl (by simp)
  | none =>
    simp only [e] at hV
    cases e' : movedFrom st.S r l with
    | some l₀ => simp only [e'] at hV; exact .inr ⟨l₀, rfl, (hs.vInvO l₀).1 (hV ▸ hne)⟩
    | none => simp only [e'] at hV; exact absurd ((hs.vInvO l).1 (hV ▸ hne)) hn

/-- The leaves that leave the content domain at a step (B3.9.2): those whose storage the step ends, and those
that it empties. A leaf of the second kind keeps its identity (`endV_keeps`, `succ_usable`). -/
theorem succ_loses {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (h : Succ c r st o w st') (hs : StoredInv Θ st) (hs' : StoredInv Θ st') {l : Nat}
    (hl : ContentLeaf Θ st.S l) :
    ¬ ContentLeaf Θ st'.S l ↔ Dies st.S c r l ∨ Empties st.S r l := by
  have hlt : l < st.S.P.length := hl.2.1.lt
  have hu := succ_usable hk h hlt
  have hpre := (kout_ok h.1 h.2.2.1).1
  have hV := h.2.2.2.1
  have hS := (kout_ok h.1 h.2.2.1).2.2.2
  have hv := (hs.vInvO l).2 hl
  rw [← not_congr (hs'.vInvO l), Decidable.not_not, hV]
  have kept : ∀ {x : Option Nat}, x ≠ none → (x = none ↔ (False ∨ False)) := fun h => by simp [h]
  have dying : ∀ e : List Nat, dropContents st.S (effS st.S c r o) e st.V l = none ↔
      Dies st.S c r l ∨ l ∈ e := fun e => by
    have : Dying st.S (effS st.S c r o) l ↔ Dies st.S c r l := by
      rw [← hS]; unfold Dying; rw [hu]; simp [hl.1, hl.2.1]
    rw [← this]; unfold dropContents
    by_cases h₁ : l ∈ e <;> by_cases h₂ : Dying st.S (effS st.S c r o) l <;> simp [h₁, h₂, hv]
  cases r with
  | write a p vs | store a p ord vs | install x a p =>
    refine kept ?_
    show setContents Θ st.V _ _ l ≠ none
    unfold setContents
    split
    · cases assoc _ _ l <;> simp [hv]
    · exact hv
  | transfer a src a' dst =>
    show moveContents st.S src dst st.V l = none ↔ False ∨ l ∈ region st.S src
    unfold moveContents
    have hsrc : ∀ l₀, sourceOf st.S src dst l = some l₀ → l ∈ region st.S dst := fun l₀ e => by
      obtain ⟨h₁, h₂⟩ := sourceOf_some e
      have hw : WF3 st.S.flat := hk.1.1.2
      exact mem_footprint.2 ⟨hlt, hl.1, corr_partOf (s := st.S.flat) hw hpre.dstUsable.lt
        _ _ _ (Nat.lt_succ_self _) h₂⟩
    cases e : sourceOf st.S src dst l with
    | some l₀ => exact absurd hl.2.2.1 (hpre.dstNotInit l (hsrc l₀ e))
    | none => simp [hv]
  | endV p => exact dying _
  | free p a => rw [show Empties st.S (.free p a : Demand Θ) l = (l ∈ ([] : List Nat)) by simp [Empties]]; exact dying _
  | bootExit => rw [show Empties st.S (.bootExit : Demand Θ) l = (l ∈ ([] : List Nat)) by simp [Empties]]; exact dying _
  | exit => rw [show Empties st.S (.exit : Demand Θ) l = (l ∈ ([] : List Nat)) by simp [Empties]]; exact dying _
  | _ => exact kept hv

/-! ## Records of a history (B3.9.2) -/

/-- A record of a history (B1.1.8–9): the element of the enriched history, with the shared components before and
after it. -/
structure Rec (Θ : Contracts) (X : Type) where
  act : Act Θ X
  pre : Shared
  post : Shared

/-- The shared components of a state of a run; a stop keeps them (B1-D01). -/
def sharedAt : RunState (Ctl Θ X) → Shared
  | .running σ | .stopped σ => σ.st

/-- The records of a history that ends with the shared components `e`. -/
def records : List (Config (Ctl Θ X) × Act Θ X) → Shared → List (Rec Θ X)
  | [], _ => []
  | (σ, a) :: h, e => ⟨a, σ.st, match h with
      | [] => e
      | (σ', _) :: _ => σ'.st⟩ :: records h e

theorem records_cons {Step : Config (Ctl Θ X) → Act Θ X → RunState (Ctl Θ X) → Prop}
    {s₁ s₂ : RunState (Ctl Θ X)} {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run Step s₁ h s₂) :
    records ((σ, a) :: h) (sharedAt s₂) = ⟨a, σ.st, sharedAt s₁⟩ :: records h (sharedAt s₂) := by
  cases hr <;> rfl

/-- The represented operation of a record, with its actual observation. -/
def Rec.demand (r : Rec Θ X) : Option (Demand Θ × Obs) := match r.act with
  | .op _ (.core d) o _ _ => some (d, o)
  | _ => none

/-- The leaves that a step writes, with its actual observation (B1.4.2–8): the region of an ordinary, shared or
read-modify-write access, and that of a comparison that succeeds. -/
def Writes (S : SC) : Demand Θ → Obs → Nat → Prop
  | .write _ p _, _, l | .store _ p _ _, _, l | .rmw _ p _ _ _, _, l | .cas _ p _ _ _ _ _, .cas _ true, l =>
      l ∈ region S p
  | _, _, _ => False

/-- The leaf where an O8 installs an authority. -/
def Installs : Demand Θ → Nat → Prop
  | .install _ _ p, l => l = p
  | _, _ => False

variable (Θ) in
/-- `FixesV` (B3.9.2; `B1-R03`): the step fixes the content of the ordinary leaf `l`, by an actual write, by a
transport to `l`, by the installation of an authority, or because `l` enters the content domain. -/
def FixesV (r : Rec Θ X) (l : Nat) : Prop :=
  Ordinary Θ l ∧ ((∃ d o, r.demand = some (d, o) ∧
      (Writes r.pre.S d o l ∨ movedFrom r.pre.S d l ≠ none ∨ Installs d l)) ∨
    (ContentLeaf Θ r.post.S l ∧ ¬ ContentLeaf Θ r.pre.S l))

variable (Θ) in
/-- `ReadsVO` (B3.9.2; `B1-R03`): the step reads the content of the eligible leaf `l`, by an O9 of its region or
as the source of a transport. -/
def ReadsVO (r : Rec Θ X) (l : Nat) : Prop :=
  ContentLeaf Θ r.pre.S l ∧ ∃ d o, r.demand = some (d, o) ∧
    ((∃ a p, (d = .readV a p ∨ ∃ s, d = .follow a p s) ∧ l ∈ region r.pre.S p) ∨ ∃ l', movedFrom r.pre.S d l' = some l)

variable (Θ) in
/-- `InvalidatesV` (B3.9.2; `B1-R03`): the leaf `l` leaves the content domain. -/
def InvalidatesV (r : Rec Θ X) (l : Nat) : Prop := ContentLeaf Θ r.pre.S l ∧ ¬ ContentLeaf Θ r.post.S l

variable (Θ) in
/-- The step fixes, reads or invalidates the content of `l` (B3.9.2; `B1-R03`). -/
def Touches (r : Rec Θ X) (l : Nat) : Prop := FixesV Θ r l ∨ ReadsVO Θ r l ∨ InvalidatesV Θ r l

variable (Θ) in
/-- `EndsValidityV` (B3.9.2; `B1-R03`): the step ends the storage of the eligible leaf `l`. An O12 of `l` and an
O4 from `l` do not (`endV_keeps`, `succ_usable`). -/
def EndsValidityV (r : Rec Θ X) (l : Nat) : Prop :=
  ContentLeaf Θ r.pre.S l ∧ ¬ r.post.S.flat.Usable l

variable (Θ) in
/-- `ValidityOnce.ends` (B3.9.2; `B1-R03`): after the step that ends the validity of a leaf, no step touches its
content. There is no condition on the birth of a leaf: B3.9.2 does not adopt it. -/
structure ValidityOnce (rs : List (Rec Θ X)) : Prop where
  ends : ∀ (i j : Nat) (r r' : Rec Θ X), i < j → rs[i]? = some r → rs[j]? = some r' → ∀ l,
    EndsValidityV Θ r l → ¬ Touches Θ r' l

/-! ## Along an execution -/

/-- What the provider of an extension owes to B3.9.2: its transitions revive no dead identity and keep the bounds.
It is owed by each instance and established by none here (`Obligations`). -/
structure Ext.KeepsIds (E : Ext Θ X) : Prop where
  dead : ∀ c x args st o out, KInvCA st.S → E.Succ c x args st o out →
    ∀ q < st.S.P.length, out.st.S.flat.Usable q → st.S.flat.Usable q
  failDead : ∀ c x args st lbls st', KInvCA st.S → E.FailTo c x args st lbls st' →
    ∀ q < st.S.P.length, st'.S.flat.Usable q → st.S.flat.Usable q
  bound : ∀ c x args st o out, KInvCA st.S → IdsBound st.S → E.Succ c x args st o out → IdsBound out.st.S
  failBound : ∀ c x args st lbls st', KInvCA st.S → IdsBound st.S → E.FailTo c x args st lbls st' →
    IdsBound st'.S

/-- The extension without any form owes nothing (B1.7). -/
theorem Ext.empty_keepsIds : (Ext.empty Θ).KeepsIds :=
  ⟨fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim⟩

section
variable {P : Program Θ X} {E : Ext Θ X} {m : Mach}

/-- No transition revives an identity, creates one under an existing index or breaks the bounds (B3.9.2). -/
theorem step_ids (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds) {σ : Config (Ctl Θ X)}
    {a : Act Θ X} {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) (hk : KInvCA σ.st.S) :
    KInvCA (sharedAt s).S ∧ GrowS σ.st.S (sharedAt s).S ∧
    (∀ q < σ.st.S.P.length, (sharedAt s).S.flat.Usable q → σ.st.S.flat.Usable q) ∧
    (IdsBound σ.st.S → IdsBound (sharedAt s).S) := by
  refine ⟨?_, ?_⟩
  · cases s with
    | running σ' => exact lrun_kInvCA hdd (step_trace hE h).restricted.run hk
    | stopped σ' => cases h <;> exact hk
  refine ⟨?_, ?_⟩
  · cases s with
    | running σ' => exact lrun_grow (step_trace hE h).restricted.run
    | stopped σ' => cases h <;> exact .refl _
  cases h with
  | tau | complete | trap | exhausted => exact ⟨fun _ _ h => h, id⟩
  | failed _ _ hf => exact ⟨hI.failDead _ _ _ _ _ _ hk hf, fun hb => hI.failBound _ _ _ _ _ _ hk hb hf⟩
  | @op c q r o out _ _ _ hout =>
    cases r with
    | core d =>
      obtain ⟨res, hs, -⟩ := hout
      exact ⟨fun q hq hu => ((succ_usable hk hs hq).1 hu).1, succ_idsBound hdd hk hs⟩
    | ext x args => exact ⟨hI.dead _ _ _ _ _ _ hk hout, fun hb => hI.bound _ _ _ _ _ _ hk hb hout⟩

/-- A step touches the content of usable leaves only (B1.4.2–5, revalidation of the designated place; S1 §63.1,
§65.2), up to the leaves that it creates. -/
theorem step_touches (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds) {σ : Config (Ctl Θ X)}
    {a : Act Θ X} {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) (hk : KInvCA σ.st.S) {l : Nat}
    (hl : l < σ.st.S.P.length) (ht : Touches Θ ⟨a, σ.st, sharedAt s⟩ l) : σ.st.S.flat.Usable l := by
  have hw : WF3 σ.st.S.flat := hk.1.1.2
  have part : ∀ {p}, σ.st.S.flat.Usable p → l ∈ region σ.st.S p → σ.st.S.flat.Usable l := fun hp hm =>
    usable_of_partOf hw _ l _ (Nat.lt_succ_self l) (mem_footprint.1 hm).2.2 hp
  rcases ht with ⟨-, ⟨d, o, hd, hf⟩ | ⟨hf, -⟩⟩ | ⟨hf, -⟩ | ⟨hf, -⟩
  · -- the operands of the operation are usable before it
    cases h with
    | tau | complete | trap | exhausted | failed => cases hd
    | @op c q r o' out _ _ _ hout =>
      cases r with
      | ext => cases hd
      | core d' =>
        cases hd
        obtain ⟨res, hs, -⟩ := hout
        have hc := hs.2.1.2
        have hpre := (kout_ok hs.1 hs.2.2.1).1
        have view : ∀ {q}, σ.st.S.Live c → (σ.st.S.view c).Usable q → σ.st.S.flat.Usable q := fun hl h =>
          PreservationAux.view_usable_flat hl h
        cases d with
        | write a p vs | store a p ord vs | rmw a p ord f args =>
          rcases hf with hf | hf | hf
          · exact part hc.1 hf
          · exact absurd rfl hf
          · exact hf.elim
        | cas a p sc fl q e n =>
          rcases hf with hf | hf | hf
          · refine part hc.1 ?_
            unfold Writes at hf; split at hf <;> first
              | exact hf.elim
              | (rename_i h₁ _; cases h₁; done)
              | (rename_i h₁ _; cases h₁; exact hf)
          · exact absurd rfl hf
          · exact hf.elim
        | transfer a src a' dst =>
          rcases hf with hf | hf | hf
          · exact hf.elim
          · cases e : sourceOf σ.st.S src dst l with
            | none => exact absurd e hf
            | some l₀ =>
              have hlive := SC.live_of_hasRight hpre.srcRight
              have hp : partOf σ.st.S.P l dst := corr_partOf (s := σ.st.S.flat) hw hpre.dstUsable.lt _ _ _
                (Nat.lt_succ_self _) (sourceOf_some e).2
              exact usable_of_partOf hw _ l _ (Nat.lt_succ_self l) hp (view hlive hpre.dstUsable)
          · exact hf.elim
        | install x a p =>
          rcases hf with hf | hf | hf
          · exact hf.elim
          · exact absurd rfl hf
          · cases hf; exact view (SC.live_of_hasRight hpre.right) hpre.usable
        | _ =>
          rcases hf with hf | hf | hf
          · first | exact hf.elim | (unfold Writes at hf; split at hf <;> simp_all)
          · exact absurd rfl hf
          · exact hf.elim
  · exact (step_ids hdd hE hI h hk).2.2.1 l hl hf.2.1
  · exact hf.2.1
  · exact hf.2.1

/-- The independent result on dead identities (B3.9.2): an identity that exists and is not usable stays so in
every record of every later history, on both machines, whether or not it had a content when it ended. -/
theorem dead_stays (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} (hr : Run (Step P E m) s h s')
    (hk : KInvCA (sharedAt s).S) {q : Nat} (hq : q < (sharedAt s).S.P.length)
    (hd : ¬ (sharedAt s).S.flat.Usable q) :
    (∀ r ∈ records h (sharedAt s'), q < r.pre.S.P.length ∧ ¬ r.pre.S.flat.Usable q ∧
      ¬ r.post.S.flat.Usable q ∧ ¬ Touches Θ r q) ∧ ¬ (sharedAt s').S.flat.Usable q := by
  induction hr with
  | nil => exact ⟨fun _ h => (by cases h), hd⟩
  | @cons σ a s₁ s₂ h hs hr ih =>
    obtain ⟨hk', hg, hu, -⟩ := step_ids hdd hE hI hs hk
    have hd' : ¬ (sharedAt s₁).S.flat.Usable q := fun h => hd (hu q hq h)
    obtain ⟨h₁, h₂⟩ := ih hk' (Nat.lt_of_lt_of_le hq hg.len) hd'
    refine ⟨fun r hm => ?_, h₂⟩
    rw [records_cons hr] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨hq, hd, hd', fun ht => hd (step_touches hdd hE hI hs hk hq ht)⟩
    · exact h₁ r hm

/-- Every storage identity ends at most once (B3.9.2), eligible or not: after the record where `q` stops being
usable, it is usable in no record and no record touches it. The entry invariant is the inherited one. -/
theorem ends_once (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} (hr : Run (Step P E m) s h s')
    (hk : KInvCA (sharedAt s).S) : ∀ (i j : Nat) (r r' : Rec Θ X), i < j → (records h (sharedAt s'))[i]? = some r →
      (records h (sharedAt s'))[j]? = some r' → ∀ q, r.pre.S.flat.Usable q → ¬ r.post.S.flat.Usable q →
      ¬ r'.pre.S.flat.Usable q ∧ ¬ r'.post.S.flat.Usable q ∧ ¬ Touches Θ r' q := by
  induction hr with
  | nil => intro i j r r' _ h; simp [records] at h
  | @cons σ a s₁ s₂ h hs hr ih =>
    obtain ⟨hk', hg, -, -⟩ := step_ids hdd hE hI hs hk
    intro i j r r' hij hi hj q hu hd
    rw [records_cons hr] at hi hj
    cases j with
    | zero => exact absurd hij (Nat.not_lt_zero _)
    | succ j =>
      rw [List.getElem?_cons_succ] at hj
      cases i with
      | zero =>
        rw [List.getElem?_cons_zero] at hi; cases hi
        exact ((dead_stays hdd hE hI hr hk' (Nat.lt_of_lt_of_le hu.lt hg.len) hd).1 r'
          (List.mem_of_getElem? hj)).2
      | succ i =>
        rw [List.getElem?_cons_succ] at hi
        exact ih hk' i j r r' (Nat.lt_of_succ_lt_succ hij) hi hj q hu hd

/-- `ValidityOnce.ends` from any state with the inherited invariant (B3.9.2): the preservation form, for the
histories that start at an intermediate state. -/
theorem validityOnce_of (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} (hr : Run (Step P E m) s h s')
    (hk : KInvCA (sharedAt s).S) : ValidityOnce Θ (records h (sharedAt s')) :=
  ⟨fun i j r r' hij hi hj l he =>
    (ends_once hdd hE hI hr hk i j r r' hij hi hj l he.1.2.1 he.2).2.2⟩

/-- `IdsBound` in every record, from any state with the inherited invariant and the bounds (B3.9.2). -/
theorem idsBound_of (hdd : DDSound Θ.ks.toK) (hE : E.Lawful m) (hI : E.KeepsIds)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} (hr : Run (Step P E m) s h s')
    (hk : KInvCA (sharedAt s).S) (hb : IdsBound (sharedAt s).S) :
    (∀ r ∈ records h (sharedAt s'), IdsBound r.pre.S ∧ IdsBound r.post.S) ∧ IdsBound (sharedAt s').S := by
  induction hr with
  | nil => exact ⟨fun _ h => (by cases h), hb⟩
  | @cons σ a s₁ s₂ h hs hr ih =>
    obtain ⟨hk', -, -, hb'⟩ := step_ids hdd hE hI hs hk
    obtain ⟨h₁, h₂⟩ := ih hk' (hb' hb)
    refine ⟨fun r hm => ?_, h₂⟩
    rw [records_cons hr] at hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨hb, hb' hb⟩
    · exact h₁ r hm

end

/-- `ValidityOnce.ends` on every history of a program without extension head, from its initial configuration, on
both machines (B3.9.2; `B1-R03`). -/
theorem run_validityOnce {P : Program Θ Empty} {m : Mach} (hP : InitContract P)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) : ValidityOnce Θ (records h (sharedAt s)) :=
  validityOnce_of hP.disjoint (Ext.empty_lawful m) Ext.empty_keepsIds hr (init_contentInv hP).1.kernel

/-- `IdsBound` on every history of a program without extension head, from its initial configuration, on both
machines (B3.9.2; `B1-R03`). -/
theorem run_idsBound {P : Program Θ Empty} {m : Mach} (hP : InitContract P)
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {s : RunState (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) :
    (∀ r ∈ records h (sharedAt s), IdsBound r.pre.S ∧ IdsBound r.post.S) ∧ IdsBound (sharedAt s).S :=
  idsBound_of hP.disjoint (Ext.empty_lawful m) Ext.empty_keepsIds hr (init_contentInv hP).1.kernel
    (init_idsBound hP)

/-! ## Content occurrences (B3.9.2) -/

/-- A content occurrence (B3.9.2): the index of the record that established the content, none for a declared
initial content, and the leaf where it was established. It is a token of the history: two occurrences on the
same leaf have the same storage identity. -/
abbrev Occ := Option Nat × Nat

variable (Θ) in
/-- The occurrences of the eligible leaves after the record `r` of index `i`: a new one where the record
establishes a content, the one of the source where it transports a content, the previous one elsewhere. A leaf
that is not eligible has none. -/
def occStep (i : Nat) (r : Rec Θ X) (f : Nat → Option Occ) (l : Nat) : Option Occ :=
  if ContentLeaf Θ r.post.S l then
    match r.demand with
    | none => f l
    | some (d, _) => match establishes Θ r.pre.S d l with
      | some _ => some (some i, l)
      | none => match movedFrom r.pre.S d l with
        | some l₀ => f l₀
        | none => f l
  else none

variable (Θ) in
/-- The occurrences after the records `rs`, the first of index `i`, from the occurrences `f`. -/
def occFrom : Nat → List (Rec Θ X) → (Nat → Option Occ) → Nat → Option Occ
  | _, [], f => f
  | i, r :: rs, f => occFrom (i + 1) rs (occStep Θ i r f)

variable (Θ) in
/-- The occurrences at the end of a history that starts with the shared components `st₀`. -/
def occAt (st₀ : Shared) (rs : List (Rec Θ X)) : Nat → Option Occ :=
  occFrom Θ 0 rs fun l => if ContentLeaf Θ st₀.S l then some (none, l) else none

variable (Θ) in
/-- The content `v` is the one of the occurrence `t` (B3.9.2, actual value origin): the declared initial content
of its leaf, or the content that its record established there. -/
def OccValue (st₀ : Shared) (rs : List (Rec Θ X)) (t : Occ) (v : Option Nat) : Prop := match t with
  | (none, l₀) => v = st₀.V l₀
  | (some i, l₀) => ∃ r d o w, rs[i]? = some r ∧ r.demand = some (d, o) ∧
      establishes Θ r.pre.S d l₀ = some w ∧ v = some w

variable (Θ) in
/-- The occurrences `f` describe the contents of `st` (B3.9.2). -/
structure OccOK (st₀ : Shared) (rs : List (Rec Θ X)) (f : Nat → Option Occ) (st : Shared) : Prop where
  eligible : ∀ l, f l ≠ none ↔ ContentLeaf Θ st.S l
  value : ∀ l t, f l = some t → OccValue Θ st₀ rs t (st.V l)

private theorem OccValue.mono {st₀ : Shared} {rs : List (Rec Θ X)} {t : Occ} {v : Option Nat}
    (h : OccValue Θ st₀ rs t v) (r : Rec Θ X) : OccValue Θ st₀ (rs ++ [r]) t v := by
  obtain ⟨i, l₀⟩ := t
  cases i with
  | none => exact h
  | some i =>
    obtain ⟨r', d, o, w, hi, hd⟩ := h
    exact ⟨r', d, o, w, by rw [List.getElem?_append_left (lt_of_getElem? hi)]; exact hi, hd⟩

section
variable {P : Program Θ Empty} {m : Mach}

/-- The occurrences follow a transition (B3.9.1–2). -/
theorem occOK_step {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty}
    {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) (hi : ContentInv Θ σ.st) {st₀ : Shared}
    {rs : List (Rec Θ Empty)} {f : Nat → Option Occ} (hf : OccOK Θ st₀ rs f σ.st) :
    OccOK Θ st₀ (rs ++ [⟨a, σ.st, sharedAt s⟩]) (occStep Θ rs.length ⟨a, σ.st, sharedAt s⟩ f) (sharedAt s) := by
  have quiet : ∀ {r : Rec Θ Empty}, r.demand = none → r.post = σ.st →
      OccOK Θ st₀ (rs ++ [r]) (occStep Θ rs.length r f) σ.st := fun {r} hd hp => by
    have e : ∀ l, occStep Θ rs.length r f l = f l := fun l => by
      unfold occStep; rw [hd, hp]
      by_cases hl : ContentLeaf Θ σ.st.S l
      · simp [hl]
      · simp only [hl, ite_false]
        exact (Decidable.not_not.1 fun hn => hl ((hf.eligible l).1 hn)).symm
    exact ⟨fun l => by rw [e]; exact hf.eligible l, fun l t ht => (hf.value l t (by rw [← e]; exact ht)).mono r⟩
  cases h with
  | tau | complete | trap | exhausted => exact quiet rfl rfl
  | @failed _ _ x => exact x.elim
  | @op c q r o out _ _ _ hout =>
    cases r with
    | ext x => exact x.elim
    | core d =>
      obtain ⟨res, hs, -⟩ := hout
      obtain ⟨hs', -⟩ := storedInv_preserved hi.kernel hi.heldAtLeaf hi.stored hs
      show OccOK Θ st₀ (rs ++ [⟨.op c (.core d) o out.lbls (out.fresh.map Prod.fst), σ.st, out.st⟩])
        (occStep Θ rs.length ⟨.op c (.core d) o out.lbls (out.fresh.map Prod.fst), σ.st, out.st⟩ f) out.st
      generalize hr : (⟨.op c (.core d) o out.lbls (out.fresh.map Prod.fst), σ.st, out.st⟩ : Rec Θ Empty) = r
      have hd : r.demand = some (d, o) := by rw [← hr]; rfl
      have hpre : r.pre = σ.st := by rw [← hr]
      have hpost : r.post = out.st := by rw [← hr]
      have step : ∀ l, ContentLeaf Θ out.st.S l → ∃ t, occStep Θ rs.length r f l = some t ∧
          OccValue Θ st₀ (rs ++ [r]) t (out.st.V l) := fun l hl => by
        have hV := succ_content hs hs' hl
        have hne := (hs'.vInvO l).2 hl
        have old : ∀ {l₀}, out.st.V l = σ.st.V l₀ → ∃ t, f l₀ = some t ∧
            OccValue Θ st₀ (rs ++ [r]) t (out.st.V l) := fun {l₀} e => by
          obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1
            ((hf.eligible l₀).2 ((hi.stored.vInvO l₀).1 (e ▸ hne)))
          exact ⟨t, ht, e ▸ (hf.value l₀ t ht).mono r⟩
        unfold occStep
        rw [hd, hpost, hpre]
        simp only [hl, ite_true]
        cases e : establishes Θ σ.st.S d l with
        | some v =>
          simp only [e] at hV
          exact ⟨_, rfl, r, d, o, v, by simp, hd, by rw [hpre]; exact e, hV⟩
        | none =>
          simp only [e] at hV
          cases e' : movedFrom σ.st.S d l with
          | some l₀ => simp only [e'] at hV; exact old hV
          | none => simp only [e'] at hV; exact old hV
      refine ⟨fun l => ⟨fun h => ?_, fun h => ?_⟩, fun l t ht => ?_⟩
      · refine Decidable.byContradiction fun hn => h ?_
        unfold occStep; rw [hpost]; simp [hn]
      · obtain ⟨t, ht, -⟩ := step l h; rw [ht]; simp
      · by_cases hl : ContentLeaf Θ out.st.S l
        · obtain ⟨t', ht', hv⟩ := step l hl
          rw [ht] at ht'; cases ht'; exact hv
        · unfold occStep at ht; rw [hpost] at ht; simp [hl] at ht

/-- Along every history of a program without extension head, on both machines (B3.9.2): the eligible leaves are
those with an occurrence, and the content of each is the one that its occurrence established, declared at the
start or established by an actual operation of the history. -/
theorem run_occurrences (hP : InitContract P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    {s : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h s) :
    OccOK Θ P.initShared (records h (sharedAt s)) (occAt Θ P.initShared (records h (sharedAt s))) (sharedAt s) := by
  have key : ∀ {s₁ s₂ : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)},
      Run (Step P (Ext.empty Θ) m) s₁ h s₂ → ∀ rs f, ContentInv Θ (sharedAt s₁) →
      OccOK Θ P.initShared rs f (sharedAt s₁) →
      OccOK Θ P.initShared (rs ++ records h (sharedAt s₂)) (occFrom Θ rs.length (records h (sharedAt s₂)) f)
        (sharedAt s₂) := by
    intro s₁ s₂ h hr
    induction hr with
    | nil => intro rs f _ hf; simpa [records, occFrom] using hf
    | @cons σ a s₁ s₂ h hs hr ih =>
      intro rs f hi hf
      have hi' : ContentInv Θ (sharedAt s₁) := by
        cases s₁ with
        | running σ' => exact contentInv_step hP.disjoint Ext.empty_keepsContent hs hi σ' (.inl rfl)
        | stopped σ' => exact contentInv_step hP.disjoint Ext.empty_keepsContent hs hi σ' (.inr rfl)
      have := ih (rs ++ [⟨a, σ.st, sharedAt s₁⟩]) _ hi' (occOK_step hs hi hf)
      rw [records_cons hr]
      simpa [occFrom, List.append_assoc] using this
  have := key hr [] (fun l => if ContentLeaf Θ P.initShared.S l then some (none, l) else none)
    (init_contentInv hP).1 ⟨fun l => by
      show _ ↔ ContentLeaf Θ P.initShared.S l
      by_cases hl : ContentLeaf Θ P.initShared.S l <;> simp [hl], fun l t ht => by
      split at ht
      · cases ht; exact rfl
      · cases ht⟩
  simpa [occAt] using this

end

end Ern.ControlFlow
