import Ern.ControlFlow.Likeness

/-!
# The locks do not move in a program of the fragment (B7.19–21; S2 C12, C13, C22.3; S1 §63)

`specs/ERN_Control_Flow_Specification_v0.md`, B7.19–21, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C12, C13 and C22.3. A mutex value can be moved as a whole, with its controller. The fragment has no move of an `Atomic` leaf, so the slot and the controller of each registered lock stay where they are, from the registration on.

* `sources_ordinary`: no source of a transfer of the fragment has a leaf of the classes `Atomic` or `Synchronized`;
* `Moored`: the controller of each registered lock is of the class `Atomic`; `moored_step`: each request keeps it;
* `slot_kept`: what the slot of a registered lock stores after a request was stored there before it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **No source of a transfer has such a leaf** (B3.9.1, `HXfer`; S1 §63): its correspondent would be another leaf of the same class and the same type; the one of a creation is a fresh leaf besides. -/
theorem sources_ordinary {S : SC} {c src dst : Nat} (hw : WF3 S.flat) (hc : Conveys S c src dst) (hx : HXfer Θ S.P src dst) (hf : ∀ l l', l' ∈ region S dst → ¬ Ordinary Θ l → ¬ Ordinary Θ l' → Θ.ty l = Θ.ty l' → l = l') : ∀ l ∈ region S src, Ordinary Θ l := by
  intro l hl
  refine Classical.byContradiction fun ho => ?_
  have h₀ := mem_footprint.1 hl
  have h₁ := hx l hl
  have h₂ := hc.sameShape.1 l (List.mem_range.2 h₀.1) h₀.2.2
  cases he : corr S.P src dst l with
  | none => rw [he] at h₂; exact h₂.elim
  | some l' =>
    rw [he] at h₁
    have hl' : l' ∈ region S dst := (SyncInitAux.corr_leaf' (t := S.flat) hw hc.dstUsable.lt hc.sameShape hl he).1
    cases hf l l' hl' ho (h₁.1.1 ho) h₁.2
    exact hc.dstNotInit l hl' (hc.srcInit l hl)

section
variable {L : MutexLayout} {S : SC} {reg : SyncReg} {e : SyncEntry} {src dst c q : Nat}

/-- The slot of a registered lock is in no source without its controller (S2 C22.3). -/
theorem slot_outside (hw : WF3 S.flat) (hs : SyncPart L S reg) (hx : TransferExcl L (S, reg) src) (he : e ∈ reg) (hq : HeldBy S e.guarded q) (ho : ∀ l ∈ region S src, Ordinary Θ l) (hm : ∀ u, ControlOf L S e = some u → ¬ Ordinary Θ u) : q ∉ region S src := by
  intro hin
  obtain ⟨y, hy, ya, -, yh⟩ := hq
  have hl : e.Live S := ⟨y, hy, ya⟩
  have h₁ := (hs.1.1 e he).control hl
  cases hu : ControlOf L S e with
  | none => rw [hu] at h₁; exact h₁
  | some u =>
    rw [hu] at h₁
    obtain ⟨y', q', m, hy', yh', hp, hk, hku⟩ := SyncPreserveAux.controlOf_spec hu
    cases Option.some.inj (hy.symm.trans hy')
    rw [yh] at yh'; cases yh'
    have h₂ := (hx e he hl).1
    unfold slotOf at h₂
    rw [show (S, reg).1.A[e.guarded]? = some y from hy, Option.map_some, yh] at h₂
    have hqs := (mem_footprint.1 hin).2.2
    have hne : q ≠ src := fun e => h₂ (e ▸ ⟨hqs.1, .inl rfl⟩)
    have hms : partOf S.P m src := SyncInitAux.partOf_parent (t := S.flat) hw hqs hne hp
    have hup : parentOf S.P u = some m := by simpa using (List.mem_filter.1 (List.mem_of_getElem? hku)).2
    have hum : partOf S.P u m := ⟨h₁.1.lt, .inr (by rw [chain_cons hup (WF3.parent_lt (s := S.flat) hw hup).1]; exact List.mem_cons_self ..)⟩
    exact hm u hu (ho u (mem_footprint.2 ⟨h₁.1.lt, h₁.2, SyncInitAux.partOf_trans (t := S.flat) hw hum hms⟩))

/-- **A list of transfers leaves the slot of a registered lock where it is** (S2 C5, C22.3; S1 §63), if no source has a leaf of these classes. -/
theorem slot_stays {k : K} {fin : S3} : ∀ {vs : List (Nat × Nat)} {st : Shared}, ValTransfersPre k fin c st.S vs → EncapVals L reg c st.S vs → TransferPreserveAux.KBase st.S → SyncPart L st.S reg → (∀ v ∈ vs, TransferPreserveAux.FrameOwned st.S.P v.2) → (∀ v ∈ vs, HXfer Θ st.S.P v.1 v.2) →
    (∀ v ∈ vs, ∀ l l', l' ∈ region st.S v.2 → ¬ Ordinary Θ l → ¬ Ordinary Θ l' → Θ.ty l = Θ.ty l' → l = l') → HeldAtLeaf st.S → StoredInv Θ st → e ∈ reg → (∀ u, ControlOf L st.S e = some u → ¬ Ordinary Θ u) → HeldBy st.S e.guarded (broughtFrom st.S vs q) → Undrained st.S vs q → broughtFrom st.S vs q = q
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | v :: vs, st, ⟨hp, hrest⟩, ⟨hx, hxs⟩, hk, hs, hown, hxf, hf, hL, hI, he, hm, h, hn => by
    have hc := valTransfer_conveys hp (hown v (.head _))
    have ho := sources_ordinary hk.2.1 hc (hxf v (.head _)) (hf v (.head _))
    have hk₁ := valTransfer_base hk hp (hown v (.head _))
    have hwv := (TransferPreserveAux.view_facts_base hk hc.live).1
    have hlen : (transferEffC st.S c v.1 v.2).P.length = st.S.P.length := transfer_len (st.S.view c) v.1 v.2
    have hpar : parentOf (transferEffC st.S c v.1 v.2).P = parentOf st.S.P := transfer_parentOf (st.S.view c) v.1 v.2
    have hout := slot_outside (Θ := Θ) hk.2.1 hs hx he h ho hm
    have hnone : sourceOf st.S v.1 v.2 (broughtFrom st.S vs q) = none := by
      cases hso : sourceOf st.S v.1 v.2 (broughtFrom st.S vs q) with
      | none => rfl
      | some r =>
        have : r ∈ region st.S v.1 := List.mem_of_find?_eq_some hso
        simp only [broughtFrom, hso, Option.getD_some] at hout
        exact absurd this hout
    have hsame : broughtFrom st.S (v :: vs) q = broughtFrom st.S vs q := by simp only [broughtFrom, hnone, Option.getD_none]
    rw [hsame] at h ⊢
    have h₁ : HeldBy (transferEffC st.S c v.1 v.2) e.guarded (broughtFrom st.S vs q) := (conveyed_held hk.2.1 hwv hc hL hI.holderInit).2 ⟨by rw [hnone]; exact h, hn.2⟩
    have hs₁ := SyncInitAux.transfer_syncState (c := c) hc.sameShape hc.dstNotInit hc.dstUsable.lt hx hk.2.1 hk₁.2.1 hs
    have hreg : ∀ p, region (transferEffC st.S c v.1 v.2) p = region st.S p := fun p => by unfold region; exact footprint_congr hlen hpar p
    have hcont : ∀ u, ControlOf L (transferEffC st.S c v.1 v.2) e = some u → ¬ Ordinary Θ u := fun u hu => by
      obtain ⟨y, hy, ya, -, -⟩ := id h
      have hl : e.Live st.S := ⟨y, hy, ya⟩
      have h₂ := (hs.1.1 e he).control hl
      cases hv : ControlOf L st.S e with
      | none => rw [hv] at h₂; exact h₂.elim
      | some ctl =>
        rw [hv] at h₂
        rcases SyncInitAux.transfer_ctl_cases (c := c) hc.sameShape hc.dstNotInit hc.dstUsable.lt hx hk.2.1 hs.1 hs.2.2.2 he hl hv with ⟨hin, -⟩ | ⟨h₃, -, -⟩
        · exact absurd (ho ctl (mem_footprint.2 ⟨h₂.1.lt, h₂.2, hin⟩)) (hm ctl hv)
        · rw [h₃] at hu; cases hu; exact hm _ hv
    obtain ⟨hI₁, hL₁⟩ := storedInv_conveyed (st' := ⟨transferEffC st.S c v.1 v.2, moveContents st.S v.1 v.2 st.V, st.L⟩) hk.2.1 hwv hc (hxf v (.head _)) rfl rfl hL hI
    have ih := slot_stays (st := ⟨transferEffC st.S c v.1 v.2, moveContents st.S v.1 v.2 st.V, st.L⟩) hrest hxs hk₁ hs₁ (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) (fun w hw => (hxf w (.tail _ hw)).congr hlen hpar) (fun w hw l l' hl => hf w (.tail _ hw) l l' (hreg w.2 ▸ hl)) hL₁ hI₁ he hcont
      (by show HeldBy _ _ (broughtFrom (transferEffC st.S c v.1 v.2) vs q); rw [broughtFrom_congr hlen hpar]; exact h₁) ((undrained_congr hlen hpar vs q).2 hn.1)
    exact (broughtFrom_congr hlen hpar vs q).symm.trans ih

end

/-- **What the fragment says of a request that moves values** (B3.9.1; B7.5): two leaves of the classes `Atomic` and `Synchronized` have distinct types, if it is an O4; and they all exist. -/
structure Fixed (Θ : Contracts) (st : Shared) (d : Demand Θ) : Prop where
  carried : (∃ a s a' t, d = .transfer a s a' t) → ∀ l l', ¬ Ordinary Θ l → ¬ Ordinary Θ l' → Θ.ty l = Θ.ty l' → l = l'
  observed : ∀ l, ¬ Ordinary Θ l → l < st.S.P.length

section
variable {st st' : Shared} {c q : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {e : SyncEntry}

variable (Θ) in
/-- **The controller of each registered lock is of the class `Atomic`** (S2 C13.6; B7.19), as long as its slot stores the authority that it protects. -/
def Moored (st : Shared) : Prop := ∀ e ∈ st.L.reg, ∀ q, HeldBy st.S e.guarded q → ∀ u, ControlOf Θ.L st.S e = some u → AtomicLeaf Θ.ks u

/-- **What the slot of a registered lock stores after a request was stored there before it** (B7.19–21; S2 C12, C22.3), and no transfer of the request fills it. -/
theorem slot_kept (hk : KInvCA st.S) (hi : ContentInv Θ st) (hl : LibInv Θ.L st.kern) (hs : Succ c d st o w st') (hns : ¬ d.Stores) (hf : Fixed Θ st d) (hm : Moored Θ st) (he : e ∈ st.L.reg) (h : HeldBy st'.S e.guarded q) :
    HeldBy st.S e.guarded q ∧ broughtFrom (d.where_ st.S) (d.carries st.S) q = q := by
  obtain ⟨h₁, h₂, -⟩ := succ_held hk hi hs hns h
  replace hm : ∀ u, ControlOf Θ.L st.S e = some u → ¬ Ordinary Θ u := fun u hu ho => ho.1 (hm e he _ h₁ u hu)
  suffices hb : broughtFrom (d.where_ st.S) (d.carries st.S) q = q from ⟨hb ▸ h₁, hb⟩
  have hw := hk.1.1.2
  obtain ⟨hpart, -⟩ := syncState_part.1 hl.1
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hr := (succ_trace hs).restricted
  cases d with
  | transfer a src a' dst =>
    have hx : TransferExcl Θ.L (st.S, st.L.reg) src := by cases hr with | cons he _ _ => exact he
    have hc := transferPre_conveys hpre
    have hxf : HXfer Θ st.S.P src dst := hs.2.1.2.1
    have ho := sources_ordinary hw hc hxf fun l l' _ h₁ h₂ h₃ => hf.carried ⟨a, src, a', dst, rfl⟩ l l' h₁ h₂ h₃
    have hout := slot_outside (Θ := Θ) hw hpart hx he h₁ ho hm
    show (sourceOf st.S src dst q).getD q = q
    cases hso : sourceOf st.S src dst q with
    | none => rfl
    | some r =>
      have h₃ : r ∈ region st.S src := List.mem_of_find?_eq_some hso
      have : r ∉ region st.S src := by have := hout; simp only [Demand.where_, Demand.carries, broughtFrom, hso, Option.getD_some] at this; exact this
      exact absurd h₃ this
  | launch ps s vs =>
    show broughtFrom (Placing st.S (s.at st.S.P.length)) (boards st.S vs) q = q
    replace h₁ : HeldBy st.S e.guarded (broughtFrom (Placing st.S (s.at st.S.P.length)) (boards st.S vs) q) := h₁
    replace h₂ : Undrained (Placing st.S (s.at st.S.P.length)) (boards st.S vs) q := h₂
    have hxf : ∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2 := hs.2.1.2.1
    have hen : EncapVals Θ.L st.L.reg c (spawnCreate st.S c (s.at st.S.P.length)) (boards st.S vs) := by
      cases hb : boards st.S vs with
      | nil => trivial
      | cons v l =>
        have hr : RestrictedTrace Θ.ks Θ.L st.kern [launchLabel c ps (s.at st.S.P.length) (boards st.S vs)] st'.kern := hr
        rw [hb] at hr
        cases hr with | cons he _ _ => exact he
    have hdst : ∀ v ∈ boards st.S vs, st.S.P.length ≤ v.2 := fun v hv => by obtain ⟨x, -, rfl⟩ := List.mem_map.1 hv; exact Nat.le_add_right _ _
    replace hpre : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := hpre
    generalize s.at st.S.P.length = ls at hpre h₁ h₂ hxf hen
    cases hb : boards st.S vs with
    | nil => rfl
    | cons v l =>
      rw [hb] at hpre h₁ h₂ hxf hen hdst
      have hp : SpawnValPre Θ.ks.toK st.S c ps ls (v :: l) := hpre
      obtain ⟨hb₀, hown⟩ := launch_base hk hp
      have hlive : st.S.Live c := SC.live_of_stk hp.creatorLive
      obtain ⟨g₁, g₂⟩ := storedInv_fresh (st' := ⟨spawnCreate st.S c ls, st.V, st.L⟩) (ps := []) hk hlive hp.localsOK rfl (fun _ => rfl) rfl (fun q => spawn_usable hk hp.creatorLive q) rfl hi.heldAtLeaf hi.stored
      have hpart' : SyncPart Θ.L (spawnCreate st.S c ls) st.L.reg := SyncInitAux.facts_syncState (SyncInitAux.spawnEff_facts (ps := []) (fun _ h => absurd h List.not_mem_nil) hp.localsOK) (SyncInitAux.spawn_init (ps := []) hp.localsOK) hw hb₀.2.1 hpart
      have hheld : HeldBy (spawnCreate st.S c ls) e.guarded (broughtFrom (Placing st.S ls) (v :: l) q) := by
        obtain ⟨y, hy, ya, yo, yh⟩ := h₁
        refine ⟨y, ?_, ya, yo, yh⟩
        show (mapI _ 0 st.S.A ++ _)[e.guarded]? = _
        rw [List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, hy]; simp
      have hcg := broughtFrom_congr (S := Placing st.S ls) (S' := spawnCreate st.S c ls) rfl rfl (v :: l) q
      have hug := undrained_congr (S := Placing st.S ls) (S' := spawnCreate st.S c ls) rfl rfl (v :: l) q
      refine hcg.symm.trans (slot_stays (st := ⟨spawnCreate st.S c ls, st.V, st.L⟩) hp.transfers hen hb₀ hpart' hown hxf (fun w hwm l₁ l₂ hl₂ _ h₂ _ => ?_) g₂ g₁ he (fun u hu => ?_) (hcg.symm ▸ hheld) (hug.2 h₂))
      · have := partOf_le (mem_footprint.1 hl₂).2.2
        have := hdst w hwm
        have := hf.observed l₂ h₂
        omega
      · have hlv : e.Live st.S := let ⟨y, hy, ya, _⟩ := h₁; ⟨y, hy, ya⟩
        have h₃ : OptP (ControlOf Θ.L st.S e) (fun ctl => st.S.flat.Usable ctl ∧ isLeaf st.S.P ctl) False := (hpart.1.1 e he).control hlv
        cases hv : ControlOf Θ.L st.S e with
        | none => rw [hv] at h₃; exact h₃.elim
        | some u₀ =>
          have hfc := SyncInitAux.spawnEff_facts (reg := st.L.reg) (s := st.S) (c := c) (ps := []) (ls := ls) (fun _ h => absurd h List.not_mem_nil) hp.localsOK
          have := SyncPreserveAux.ctl_same_eq hw hfc.pskel (Nat.lt_of_lt_of_le (hpart.1.1 e he).bound hfc.skel.len) hfc.hold hv
          rw [show ControlOf Θ.L (spawnEff st.S c [] ls) e = some u from hu] at this
          cases this; exact hm _ hv
  | install => exact absurd trivial hns
  | _ => rfl

/-- The controller of a lock whose slot has not moved is the same (S2 C12; S1 §57). -/
theorem control_kept (hk : KInvCA st.S) (hi : HeldAtLeaf st.S) (hs : Succ c d st o w st') {e' : SyncEntry} (hg : e'.guarded = e.guarded) (h : HeldBy st.S e.guarded q) (h' : HeldBy st'.S e.guarded q) : ControlOf Θ.L st'.S e' = ControlOf Θ.L st.S e := by
  have hx := succ_extends hs
  have hlt : q < st.S.P.length := (mem_footprint.1 (h.leaf hk.1.1.2 hi)).1
  obtain ⟨y, hy, -, -, yh⟩ := h
  obtain ⟨y', hy', -, -, yh'⟩ := h'
  unfold ControlOf
  rw [hg, hy, hy', Option.map_some, Option.map_some, yh, yh']
  dsimp only
  rw [hx.parent q hlt]
  cases hp : parentOf st.S.P q with
  | none => rfl
  | some m =>
    have hm : m < st.S.P.length := (WF3.parent_lt (s := st.S.flat) hk.1.1.2 hp).2
    dsimp only
    rw [hx.kids hm]

/-- The entries after a request protect the same authorities, but for the one of a registration (S2 C13, C16–C18). -/
theorem entry_before (hs : Succ c d st o w st') {e' : SyncEntry} (he : e' ∈ st'.L.reg) : (∃ e ∈ st.L.reg, e'.guarded = e.guarded) ∨ ∃ m g, d = .mutex (.create m) ∧ guardOf Θ.L st.S m.2 = some g ∧ e' = ⟨g, none⟩ := by
  by_cases hd : ∃ m, d = .mutex (.create m)
  · obtain ⟨m, rfl⟩ := hd
    rw [hs.2.2.2.2.1] at he
    replace he : e' ∈ (match guardOf Θ.L st.S m.2 with | some g => (⟨st.L.reg ++ [(⟨g, none⟩ : SyncEntry)], st.L.ar⟩ : Admin) | none => st.L).reg := he
    cases hg : guardOf Θ.L st.S m.2 with
    | none => rw [hg] at he; exact .inl ⟨e', he, rfl⟩
    | some g =>
      rw [hg] at he
      rcases List.mem_append.1 he with h | h
      · exact .inl ⟨e', h, rfl⟩
      · exact .inr ⟨m, g, rfl, hg, List.mem_singleton.1 h⟩
  · have hm := succ_guards hs fun m e => hd ⟨m, e⟩
    have : e'.guarded ∈ st'.L.reg.map (·.guarded) := List.mem_map_of_mem he
    rw [hm] at this
    obtain ⟨e, he, h⟩ := List.mem_map.1 this
    exact .inl ⟨e, he, h.symm⟩

/-- **Each request keeps it** (B7.19–21; S2 C12, C13, C22.3). -/
theorem Moored.step (h : Moored Θ st) (hk : KInvCA st.S) (hi : ContentInv Θ st) (hl : LibInv Θ.L st.kern) (hs : Succ c d st o w st') (hf : Fixed Θ st d) : Moored Θ st' := by
  intro e' he' q hq u hu
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  rcases entry_before hs he' with ⟨e, he, hg⟩ | ⟨m, g, rfl, hg, rfl⟩
  · rw [hg] at hq
    have hq₀ : HeldBy st.S e.guarded q := by
      by_cases hns : d.Stores
      · cases d with
        | install x a p =>
          obtain ⟨y, hy, ya, yo, yh⟩ := hq
          have hpre : StorePreC st.S c x p := hpre
          have hd := hpre.derivedHeld
          rw [hS] at hy
          have hne : e.guarded ≠ x := fun hx => by
            cases hz : (st.S.view c).A[x]? with
            | none => rw [hz] at hd; exact hd
            | some z =>
              rw [hz] at hd
              have hz' : st.S.A[e.guarded]? = some z := hx ▸ hz
              have := ((syncState_part.1 hl.1).1.1.1 e he).guarded ⟨z, hz', hd.1⟩
              rw [show st.kern.1.A[e.guarded]? = some z from hz'] at this
              have hu := this.2
              rw [hd.2.2] at hu; exact hu
          replace hy : (storeEff (st.S.view c) x p).A[e.guarded]? = some y := hy
          unfold storeEff at hy
          split at hy
          · exact ⟨y, by rw [← hy]; exact (List.getElem?_set_ne (Ne.symm hne)).symm, ya, yo, yh⟩
          · exact ⟨y, hy, ya, yo, yh⟩
        | _ => exact hns.elim
      · exact (slot_kept hk hi hl hs hns hf h he hq).1
    rw [control_kept hk hi.heldAtLeaf hs hg hq₀ hq] at hu
    exact h e he q hq₀ u hu
  · have hc := hs.2.1.2
    rw [show st'.S = st.S from hS] at hu
    rw [controller_of (e := ⟨g, none⟩) hg] at hu
    have hc : OptP (controllerAt Θ.L st.S m.2) (fun l => AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l) False := hc
    rw [hu] at hc
    exact hc.1

end

end Ern.ControlFlow
