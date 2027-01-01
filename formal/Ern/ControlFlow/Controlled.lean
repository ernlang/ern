import Ern.ControlFlow.Traced

/-!
# Nothing else modifies the controller of a registered lock (B7.19–21; B7.28; S2 C13, C16–C18, C22.4, C48)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.19–21 and B7.28, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C22.4 and C48.

* `controller_kept`: a legal request that is no operation of a mutex writes no controller of a live lock: C22.4 accepts only a move of the whole value, that the fragment excludes, or the end of the lock, and no write ends it;
* `Soundly.apart_control`: so two contexts have not both a pending request, one on a lock and the other one that writes its controller outside the protocol.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-- **A legal request that is no operation of a mutex writes no controller of a live lock** (B1.1.6; S2 C22.4, C48). -/
theorem controller_kept {st : Shared} {c e u : Nat} {d : Demand Θ} {y : SyncEntry} (hk : KInvCA st.S) (hl : Legal c d st) (hy : st.L.reg[e]? = some y) (hv : y.Live st.S) (hu : ControlOf Θ.L st.S y = some u) (hlt : u < st.S.P.length) (hmx : ∀ op, d ≠ .mutex op) (hsrc : ∀ a s a' t, d = .transfer a s a' t → u ∉ region st.S s)
    (ht : d.Touches st u) (hw : d.Writes st u) : False := by
  have henc := hl.2.1
  -- C22.4 on this lock, for a label of the request
  have key : ∀ {o lbl}, Enabled d st → Shape st.S d o → lbl ∈ labels st c d o → ActualFootprint Θ.pm Θ.L st.kern lbl u → (∀ i, ¬ ProtocolStepOf i lbl) → ¬ WholeValueMove Θ.L (st.S, st.L.reg) y lbl → y.Live (effS st.S c d o) → False := fun {o lbl} he hs hm hf hp hwm hnv => by
    have h := (henc he o hs lbl hm).2.1 e (List.mem_range.2 (lt_of_getElem? hy))
    rw [show st.kern.2.1[e]? = some y from hy] at h
    have h := h hv
    rw [show ControlOf Θ.L st.kern.1 y = some u from hu] at h
    rcases h hf with h | h | h
    · exact hp _ h
    · exact hwm h
    · exact h hnv
  cases d with
  | write a p vs => exact key (o := .none) trivial rfl (.head _) ht (fun _ => id) id hv
  | store a p ord vs => exact key (o := .none) trivial rfl (.head _) ht (fun _ => id) id hv
  | rmw a p ord f args => exact key (o := .val 0) trivial trivial (.head _) ht (fun _ => id) id hv
  | cas a p sc fl q x n =>
    have hp : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l fl) False := (hl.1 : CasOrdersOK sc fl ∧ _).2
    cases hx : unitOf (region st.S p) with
    | none => rw [hx] at hp; exact hp
    | some l =>
      have : u = l := by have ht : u ∈ region st.S p := ht; rw [unitOf_eq hx] at ht; exact List.mem_singleton.1 ht
      exact key (o := .cas 0 false) (lbl := .cas c a l sc fl (.failure 0)) trivial trivial (by show _ ∈ (unitOf _).toList.map _; rw [hx]; exact .head _) this (fun _ => id) id hv
  | install x a p =>
    refine key (o := .none) trivial rfl (.head _) ht (fun _ => id) id ?_
    obtain ⟨z, hz, za⟩ := hv
    show ∃ z', (storeEffC st.S c x p).A[y.guarded]? = some z' ∧ z'.active = true
    unfold storeEffC storeEff
    show ∃ z', (match st.S.A[x]? with | some y => _ | none => _ : S3).A[y.guarded]? = some z' ∧ _
    cases hx : st.S.A[x]? with
    | none => exact ⟨z, hz, za⟩
    | some z₀ =>
      show ∃ z', (st.S.A.set x _)[y.guarded]? = some z' ∧ _
      rw [List.getElem?_set]
      by_cases he : x = y.guarded
      · rw [ite_eq_left he, ite_eq_left (lt_of_getElem? hx)]
        have hz : st.S.A[y.guarded]? = some z := hz
        rw [← he, hx] at hz; cases hz
        exact ⟨_, rfl, za⟩
      · rw [ite_eq_right he]; exact ⟨z, hz, za⟩
  | transfer a src a' dst =>
    obtain ⟨o, ho⟩ := relays_inhabited (Demand.relayed st.S (.transfer a src a' dst : Demand Θ))
    refine key (o := o) trivial ho (.head _) ht (fun _ => id) (fun h => hsrc _ _ _ _ rfl ?_) ?_
    · -- the controller is a part of the value that moves
      obtain ⟨-, hm⟩ := h
      have hleaf : isLeaf st.S.P u := ht.elim (fun h => (mem_footprint.1 h).2.1) fun h => (mem_footprint.1 h).2.1
      unfold ControlOf at hu; unfold mutexOf at hm
      split at hu
      · rename_i h' e'
        rw [show (st.S.A[y.guarded]?).map (·.holder) = some (.place h') from e'] at hm
        dsimp only at hm
        cases hp : parentOf st.S.P h' with
        | none => rw [hp] at hu; cases hu
        | some m =>
          rw [hp] at hu hm
          dsimp only at hu
          split at hu
          · have hpu := (mem_kids.1 (List.mem_of_getElem? hu)).2
            refine mem_footprint.2 ⟨hlt, hleaf, hlt, .inr ?_⟩
            rw [chain_cons hpu (descends_of hk _ _ hpu)]
            have hm : partOf st.S.P m src := hm
            rcases hm.2 with e | h
            · rw [e]; exact .head _
            · exact .tail _ h
          · cases hu
      · cases hu
    · obtain ⟨z, hz, za⟩ := hv
      show ∃ z', (st.S.A.map _)[y.guarded]? = some z' ∧ _
      rw [List.getElem?_map, show st.S.A[y.guarded]? = some z from hz]
      exact ⟨_, rfl, by dsimp only; split <;> exact za⟩
  | launch ps s vs => exact absurd hlt (Nat.not_lt.2 hw)
  | mutex op => exact hmx op rfl
  | _ => exact hw.elim

section
variable {σ : Config (Ctl Θ Empty)} {c c' u : Nat} {q q' : Ctl Θ Empty} {d : Demand Θ} {op : MutexOp (Nat × Nat)}

/-- **Two contexts have not both a pending request, one on a registered lock and the other one that writes its controller outside the protocol** (B7.19–21; B7.28; S2 C22.4, C48). -/
theorem Soundly.apart_control (h : Soundly Γ P B σ) (hm : Moored Θ σ.st) (hB : Fragment B P) (hb : ∀ q, σ.Q 0 = some q → q.phase.Begun) (hq : σ.Q c = some q) (hr : request P q = some (.core (.mutex op))) (hn : ∀ m, op ≠ .create m) (hu : controllerAt Θ.L σ.st.S op.value.2 = some u)
    (hq' : σ.Q c' = some q') (hr' : request P q' = some (.core d)) (hmx : ∀ op', d ≠ .mutex op') (ht : d.Touches σ.st u) (hw : d.Writes σ.st u) : False := by
  obtain ⟨e, u', y, he, hu', hy, hg⟩ := lock_controlled h hq hr hn
  cases Option.some.inj (hu.symm.trans hu')
  obtain ⟨s, -, hs⟩ := guard_slot hg
  obtain ⟨z, hz, za, -, -⟩ := id hs
  have hcu : ControlOf Θ.L σ.st.S y = some u := (controller_of hg).trans hu
  have hau := (hm y (List.mem_of_getElem? hy) s hs u hcu).1
  refine controller_kept h.kernel (h.legal _ _ _ hq' hr').1 hy ⟨z, hz, za⟩ hcu (mem_kids.1 (List.mem_of_getElem? hu)).1 hmx (fun a s a' t e' hus => ?_) ht hw
  subst e'
  obtain ⟨hp, -, hx, -⟩ := (h.legal _ _ _ hq' hr').1
  exact (sources_ordinary h.kernel.1.1.2 (transferPre_conveys hp) hx (fun l l' hl' h₁ h₂ => (h.fixed hB hb hq' hr').carried ⟨a, s, a', t, rfl⟩ l l' h₁ h₂) u hus).1 hau

end

/-! ## A live lock keeps its controller (S2 C12, C13, C21, C22.3) -/

section
variable {st st' : Shared} {c e : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {y : SyncEntry}

/-- A registered lock stays registered, at the same rank, for the same authority (S2 C13, C16–C18). -/
theorem entry_after (hs : Succ c d st o w st') (hy : st.L.reg[e]? = some y) : ∃ y', st'.L.reg[e]? = some y' ∧ y'.guarded = y.guarded := by
  by_cases hd : ∃ m, d = .mutex (.create m)
  · obtain ⟨m, rfl⟩ := hd
    rw [hs.2.2.2.2.1]
    show ∃ y', (match guardOf Θ.L st.S m.2 with | some g => (⟨st.L.reg ++ [(⟨g, none⟩ : SyncEntry)], st.L.ar⟩ : Admin) | none => st.L).reg[e]? = some y' ∧ _
    cases guardOf Θ.L st.S m.2 with
    | none => exact ⟨y, hy, rfl⟩
    | some g => exact ⟨y, by show (st.L.reg ++ _)[e]? = _; rw [List.getElem?_append_left (lt_of_getElem? hy)]; exact hy, rfl⟩
  · have := congrArg (fun l : List Nat => l[e]?) (succ_guards hs fun m e' => hd (Exists.intro m e'))
    simp only [List.getElem?_map, hy, Option.map_some] at this
    exact Option.map_eq_some_iff.1 this

/-- **A lock that lives after a request lived before it, stored in the same slot** (S2 C12, C13, C21, C22.3; S1 §63, §65, §73). -/
theorem slot_ahead (hk : KInvCA st.S) (hi : ContentInv Θ st) (hl : LibInv Θ.L st.kern) (hl' : LibInv Θ.L st'.kern) (hs : Succ c d st o w st') (hf : Fixed Θ st d) (hm : Moored Θ st) (hy : y ∈ st.L.reg) {q : Nat} (hq : HeldBy st.S y.guarded q) {y' : SyncEntry} (hy' : y' ∈ st'.L.reg) (hg : y'.guarded = y.guarded) (hv : y'.Live st'.S) :
    HeldBy st'.S y.guarded q := by
  obtain ⟨⟨hok, -⟩, -⟩ := (syncState_part.1 hl'.1).1
  obtain ⟨z, hz, za, zo, zh⟩ := id hq
  -- it is stored somewhere after the request
  obtain ⟨z', hz', za'⟩ := id hv
  rw [hg] at hz'
  have hgu := (hok y' hy').guarded hv
  rw [show st'.kern.1.A[y'.guarded]? = some z' by rw [hg]; exact hz'] at hgu
  have hsv := succ_auth hs hz hz' za'
  have zo' : z'.origin ≠ none := by
    rcases hsv.origin with e | ⟨hp, hsu, -, e⟩
    · rw [e]; exact zo
    · rw [e]
      obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
      have horg : (st.S.view c).org y.guarded ≠ none := by unfold S3.org; rw [show (st.S.view c).A[y.guarded]? = some z from hz]; exact zo
      cases d with
      | bootExit | exit => exact hpre.origins _ (List.mem_range.2 (lt_of_getElem? hz)) hsu horg
      | finish => exact (show TermPre _ _ _ from hpre).origins _ (List.mem_range.2 (lt_of_getElem? hz)) hsu horg
      | _ => exact hp.elim
  obtain ⟨q', hq'⟩ : ∃ q', HeldBy st'.S y.guarded q' := by
    have hgu := hgu.2
    cases hh : z'.holder with
    | frame f => rw [hh] at hgu; exact hgu.elim
    | place q' => exact ⟨q', z', hz', za', zo', hh⟩
  have same : HeldBy st.S y.guarded q' → HeldBy st'.S y.guarded q := fun h => by
    obtain ⟨x, hx, -, -, hh⟩ := h
    cases Option.some.inj (hx.symm.trans hz); rw [hh] at zh; cases zh; exact hq'
  by_cases hns : d.Stores
  · -- the stored authority is one of a frame
    cases d with
    | install x a p =>
      obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
      have hd := (show StorePreC _ _ _ _ from hpre).derivedHeld
      refine same ?_
      by_cases hx : x = y.guarded
      · subst hx
        rw [show (st.S.view c).A[y.guarded]? = some z from hz] at hd
        exact absurd (zh.symm.trans hd.2.2) nofun
      · obtain ⟨x', hx', ha', ho', hh'⟩ := hq'
        refine ⟨x', ?_, ha', ho', hh'⟩
        rw [hS] at hx'
        have : (storeEff (st.S.view c) x p).A[y.guarded]? = some x' := hx'
        unfold storeEff at this
        split at this
        · rw [List.getElem?_set_ne hx] at this; exact this
        · exact this
    | _ => exact hns.elim
  · exact same (slot_kept hk hi hl hs hns hf hm hy hq').1

/-- So its controller is the same. -/
theorem control_ahead (hk : KInvCA st.S) (hi : ContentInv Θ st) (hl : LibInv Θ.L st.kern) (hl' : LibInv Θ.L st'.kern) (hs : Succ c d st o w st') (hf : Fixed Θ st d) (hm : Moored Θ st) (hy : y ∈ st.L.reg) (hvo : ∃ q, HeldBy st.S y.guarded q) {y' : SyncEntry} (hy' : y' ∈ st'.L.reg) (hg : y'.guarded = y.guarded) (hv : y'.Live st'.S) :
    ControlOf Θ.L st'.S y' = ControlOf Θ.L st.S y ∧ ∃ q, HeldBy st'.S y'.guarded q := by
  obtain ⟨q, hq⟩ := hvo
  have h := slot_ahead hk hi hl hl' hs hf hm hy hq hy' hg hv
  exact ⟨control_kept hk hi.heldAtLeaf hs hg hq h, q, by rw [hg]; exact h⟩

end

section
variable {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {t : Trace Θ Empty} {i j u : Nat} {x y : Happening Θ} {op : MutexOp (Nat × Nat)}

/-- **Two entries of two contexts that the history does not order, with a leaf that both access, meet with these accesses** (B7.22; B7.26–29; B8.4): the two requests are pending in one configuration, where both access the leaf, and write there if they did. -/
theorem Records.encounter (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hij : i < j) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hne : x.source.1 ≠ y.source.1)
    (htx : x.source.2.1.Touches (cfg i).st u) (hty : y.source.2.1.Touches (cfg j).st u) (hl : u < (cfg (i + 1)).st.S.P.length) (hn : ¬ Earlier (doer acts more) (annals cfg acts more) i j) :
    ∃ σ φ q₁ q₂, Arrives P σ ∧ (∀ q, σ.Q 0 = some q → q.phase.Begun) ∧ σ.Q x.source.1 = some q₁ ∧ request P q₁ = some (.core x.source.2.1) ∧ σ.Q y.source.1 = some q₂ ∧ request P q₂ = some (.core (y.source.2.1.over φ)) ∧
      x.source.2.1.Touches σ.st u ∧ (x.source.2.1.Writes (cfg i).st u → x.source.2.1.Writes σ.st u) ∧ (y.source.2.1.over φ).Touches σ.st u ∧ (y.source.2.1.Writes (cfg j).st u → (y.source.2.1.over φ).Writes σ.st u) := by
  have hu := h.unrolled hA.contract ht
  have hli := h.older hA hB hbl ht hij hx hy hne hty hl hn
  obtain ⟨φ, R, σ, hf, hT, har, -⟩ := h.faces hA hB hbl ht hij hx hy hne hn
  obtain ⟨-, wi, q₀, hq₀, hr₀⟩ := h.pending hA.contract ht hx
  obtain ⟨-, wj, qy, hqy, -⟩ := h.pending hA.contract ht hy
  obtain ⟨q₁, hq₁', hq₁, hr₁⟩ := hf.first
  obtain ⟨q₂, -, hq₂, hr₂⟩ := hf.second
  have hlj : u < (cfg j).st.S.P.length := Nat.lt_of_lt_of_le hli (hu.widens (Nat.le_of_lt hij)).len
  have hC : 2 ≤ (cfg i).st.S.C.length := hu.crowded hA hB hij wi wj ⟨_, hq₀⟩ ⟨_, hqy⟩ hne hn
  obtain ⟨t₁, w₁⟩ := htx.grow hf.extends_ (((hu.arrives i).soundly hA hB).names hA hB hC hq₀ hr₀) hli fun ps s vs e => ⟨h.shaped hA hB ht hx ps s vs e, hf.sound.shaped hq₁ hr₁ ps s vs e⟩
  obtain ⟨t₂, w₂⟩ := hty.image hT ((hu.arrives j).soundly hA hB).kernel hf.inside hlj (h.shaped hA hB ht hy) (hf.sound.shaped hq₂ hr₂)
  rw [hf.fixed u hli] at t₂ w₂
  have hlen : ∀ {c q}, σ.Q c = some q → c < σ.st.S.C.length := fun {c q} hq => Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hf.sound.live c).1 (by rw [hq]; nofun))
  refine ⟨σ, φ, q₁, _, har, fun q hq => hf.sound.begun ?_ hq, hq₁, hr₁, hq₂, hr₂, t₁, w₁, t₂, w₂⟩
  have := hlen hq₁
  have := hlen hq₂
  omega

theorem Records.controls (hA : Accepted Γ P) (hB : Fragment B P) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hx : annals cfg acts more i = some x) : ∀ op, x.source.2.1 = .mutex op → ∀ u, controllerAt Θ.L (cfg i).st.S op.value.2 = some u → OneUnit Θ u := fun op e u hu => by
  have hu' := h.unrolled hA.contract ht
  have ho : ¬ x.Opens := fun ho => by rw [ho.request] at e; cases e
  obtain ⟨-, -, q, hq, hr⟩ := h.pending hA.contract ht hx
  rw [e] at hr
  exact ((hu'.arrives i).soundly hA hB).controller ((hu'.arrives i).moored hA hB) hq hr hu

/-- **An operation on a lock and a write of its controller outside the protocol are in the order of the history** (B7.19–21; B7.28; S2 C22.4, C46, C48), in whichever order they come: at the first registration, or after the end of the lock. -/
theorem Records.control_earlier (hA : Accepted Γ P) (hB : Fragment B P) (hbl : Blind Θ) (ht : Progress P (Ext.empty Θ) .typed P.init t) (h : Records P t cfg acts more) (hx : annals cfg acts more i = some x) (hy : annals cfg acts more j = some y) (hop : x.source.2.1 = .mutex op) (hn : ∀ m, op ≠ .create m)
    (hu : controllerAt Θ.L (cfg i).st.S op.value.2 = some u) (hmx : ∀ op', y.source.2.1 ≠ .mutex op') (hty : y.source.2.1.Touches (cfg j).st u) (hwy : y.source.2.1.Writes (cfg j).st u) (hl : u < (cfg (j + 1)).st.S.P.length) (hne : x.source.1 ≠ y.source.1) :
    (i < j → Earlier (doer acts more) (annals cfg acts more) i j) ∧ (j < i → Earlier (doer acts more) (annals cfg acts more) j i) := by
  have hun := h.unrolled hA.contract ht
  have hcr : ∀ {φ : Relabel}, ∃ op', (Demand.mutex op : Demand Θ).over φ = .mutex op' ∧ ∀ m, op' ≠ .create m := fun {φ} => by
    cases op with
    | create m => exact absurd rfl (hn m)
    | _ => exact ⟨_, rfl, nofun⟩
  have hmx' : ∀ {φ : Relabel} op', y.source.2.1.over φ ≠ .mutex op' := fun {φ} op' e => by
    generalize y.source.2.1 = d at hmx e
    cases d <;> first | exact hmx _ rfl | cases e
  constructor
  · intro hij
    refine Classical.byContradiction fun hno => ?_
    have hui : u < (cfg i).st.S.P.length := (mem_kids.1 (List.mem_of_getElem? hu)).1
    obtain ⟨σ, φ, q₁, q₂, har, hb, hq₁, hr₁, hq₂, hr₂, t₁, -, t₂, w₂⟩ := h.encounter hA hB hbl ht hij hx hy hne (by rw [hop]; exact hu) hty (Nat.lt_of_lt_of_le hui (hun.widens (Nat.le_succ i)).len) hno
    rw [hop] at hr₁ t₁
    exact (har.soundly hA hB).apart_control (har.moored hA hB) hB hb hq₁ hr₁ hn t₁ hq₂ hr₂ hmx' t₂ (w₂ hwy)
  · intro hji
    refine Classical.byContradiction fun hno => ?_
    obtain ⟨σ, φ, q₁, q₂, har, hb, hq₁, hr₁, hq₂, hr₂, t₁, w₁, t₂, -⟩ := h.encounter hA hB hbl ht hji hy hx (Ne.symm hne) hty (by rw [hop]; exact hu) hl hno
    obtain ⟨op', e, hn'⟩ := hcr (φ := φ)
    rw [hop, e] at hr₂ t₂
    exact (har.soundly hA hB).apart_control (har.moored hA hB) hB hb hq₂ hr₂ hn' t₂ hq₁ hr₁ hmx t₁ (w₁ hwy)

theorem Unrolled.minted (h : Unrolled P cfg acts more) {a b : Nat} (hab : a ≤ b) : (cfg a).st.S.A.length ≤ (cfg b).st.S.A.length := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (h.counted _).auths

/-- The authority that a registered lock protects, dead once, stays dead (S1 §44). -/
theorem Unrolled.active_back (h : Unrolled P cfg acts more) {a b g : Nat} (hab : a ≤ b) (hg : g < (cfg a).st.S.A.length) (ha : (cfg b).st.S.flat.Active g) : (cfg a).st.S.flat.Active g := by
  induction hab with
  | refl => exact ha
  | @step b hab ih =>
    replace hab : a ≤ b := hab
    refine ih ?_
    replace ha : (cfg (b + 1)).st.S.flat.Active g := ha
    cases he : going acts b with
    | none => rw [h.rest b he] at ha; exact ha
    | some z =>
      rcases step_shapes (h.step b z he) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
      · rw [e] at ha; exact ha
      · obtain ⟨z', hz', za'⟩ := ha
        have hlt : g < (cfg b).st.S.A.length := Nat.lt_of_lt_of_le hg (h.minted hab)
        have hz : (cfg b).st.S.A[g]? = some (cfg b).st.S.A[g] := List.getElem?_eq_getElem hlt
        exact ⟨_, hz, (succ_auth hsu hz hz' za').active⟩

/-- **A live lock has the same controller at each entry since its registration** (B7.19–21; S2 C12, C21, C22.3). -/
theorem Unrolled.control_fixed (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) {a b e : Nat} {y y' : SyncEntry} (hab : a ≤ b) (hy : (cfg a).st.L.reg[e]? = some y) (hq : ∃ q, HeldBy (cfg a).st.S y.guarded q) (hy' : (cfg b).st.L.reg[e]? = some y') (hv : y'.Live (cfg b).st.S) :
    y'.guarded = y.guarded ∧ ControlOf Θ.L (cfg b).st.S y' = ControlOf Θ.L (cfg a).st.S y ∧ ∃ q, HeldBy (cfg b).st.S y'.guarded q := by
  induction hab generalizing y' with
  | refl => cases Option.some.inj (hy.symm.trans hy'); exact ⟨rfl, rfl, hq⟩
  | @step b hab ih =>
    replace hab : a ≤ b := hab
    replace hy' : (cfg (b + 1)).st.L.reg[e]? = some y' := hy'
    replace hv : y'.Live (cfg (b + 1)).st.S := hv
    show y'.guarded = y.guarded ∧ ControlOf Θ.L (cfg (b + 1)).st.S y' = _ ∧ ∃ q, HeldBy (cfg (b + 1)).st.S y'.guarded q
    -- the lock is registered before the step
    have hreg : ∃ y₁, (cfg b).st.L.reg[e]? = some y₁ := by
      clear ih hy' hv
      induction hab with
      | refl => exact ⟨y, hy⟩
      | @step b hab ih =>
        obtain ⟨y₁, hy₁⟩ := ih
        show ∃ y₁, (cfg (b + 1)).st.L.reg[e]? = some y₁
        cases he : going acts b with
        | none => rw [h.rest b he]; exact ⟨y₁, hy₁⟩
        | some z =>
          rcases step_shapes (h.step b z he) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
          · rw [e]; exact ⟨y₁, hy₁⟩
          · obtain ⟨y₂, h₂, -⟩ := entry_after hsu hy₁; exact ⟨y₂, h₂⟩
    obtain ⟨y₁, hy₁⟩ := hreg
    have hso := (h.arrives b).soundly hA hB
    cases he : going acts b with
    | none =>
      rw [h.rest b he] at hy' hv ⊢
      exact ih hy' hv
    | some z =>
      rcases step_shapes (h.step b z he) with ⟨_, _, _, _, _, e'⟩ | ⟨c, q, d, o, w, rfl, hq', hr, _, hsu, _⟩
      · rw [e'] at hy' hv ⊢; exact ih hy' hv
      · obtain ⟨y₂, h₂, hg₂⟩ := entry_after hsu hy₁
        cases Option.some.inj (hy'.symm.trans h₂)
        have hlt := ((syncState_part.1 hso.library.1).1.1.1 y₁ (List.mem_of_getElem? hy₁)).bound
        have hv₁ : y₁.Live (cfg b).st.S := by
          have hv := hv; unfold SyncEntry.Live at hv ⊢; rw [hg₂] at hv
          exact h.active_back (Nat.le_succ b) hlt hv
        obtain ⟨g₁, g₂, g₃⟩ := ih hy₁ hv₁
        obtain ⟨hm, hbg⟩ := (h.arrives b).moorings hA hB
        have hb := hbg.resolve_right fun e' => by rw [e'] at hy₁; cases hy₁
        obtain ⟨g₄, g₅⟩ := control_ahead hso.kernel hso.content hso.library ((h.arrives (b + 1)).soundly hA hB).library hsu (hso.fixed hB hb hq' hr) hm (List.mem_of_getElem? hy₁) g₃ (List.mem_of_getElem? hy') hg₂ hv
        exact ⟨hg₂.trans g₁, g₄.trans g₂, g₅⟩

/-- A registered lock stays registered. -/
theorem Unrolled.registered (h : Unrolled P cfg acts more) {a b e : Nat} {y : SyncEntry} (hab : a ≤ b) (hy : (cfg a).st.L.reg[e]? = some y) : ∃ y', (cfg b).st.L.reg[e]? = some y' ∧ y'.guarded = y.guarded := by
  induction hab with
  | refl => exact ⟨y, hy, rfl⟩
  | @step b hab ih =>
    obtain ⟨y₁, hy₁, hg₁⟩ := ih
    show ∃ y₁, (cfg (b + 1)).st.L.reg[e]? = some y₁ ∧ _
    cases he : going acts b with
    | none => rw [h.rest b he]; exact ⟨y₁, hy₁, hg₁⟩
    | some z =>
      rcases step_shapes (h.step b z he) with ⟨_, _, _, _, _, e⟩ | ⟨c, q, d, o, w, rfl, _, _, _, hsu, _⟩
      · rw [e]; exact ⟨y₁, hy₁, hg₁⟩
      · obtain ⟨y₂, h₂, hg₂⟩ := entry_after hsu hy₁; exact ⟨y₂, h₂, hg₂.trans hg₁⟩

/-- **A live lock is stored in its slot** (S2 C12, C13, C21): from its registration on. -/
theorem Unrolled.held (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) : ∀ {k e : Nat} {y : SyncEntry}, (cfg k).st.L.reg[e]? = some y → y.Live (cfg k).st.S → ∃ q, HeldBy (cfg k).st.S y.guarded q
  | 0, e, y, hy, _ => by rw [h.start] at hy; cases hy
  | k + 1, e, y, hy, hv => by
    have hso := (h.arrives k).soundly hA hB
    cases he : going acts k with
    | none => rw [h.rest k he] at hy hv ⊢; exact h.held hA hB hy hv
    | some z =>
      rcases step_shapes (h.step k z he) with ⟨_, _, _, _, _, e'⟩ | ⟨c, q, d, o, w, rfl, hq', hr, _, hsu, _⟩
      · rw [e'] at hy hv ⊢; exact h.held hA hB hy hv
      · cases hy₁ : (cfg k).st.L.reg[e]? with
        | some y₁ =>
          obtain ⟨y₂, h₂, hg₂⟩ := entry_after hsu hy₁
          cases Option.some.inj (hy.symm.trans h₂)
          have hlt := ((syncState_part.1 hso.library.1).1.1.1 y₁ (List.mem_of_getElem? hy₁)).bound
          have hv₁ : y₁.Live (cfg k).st.S := by
            have hv := hv; unfold SyncEntry.Live at hv ⊢; rw [hg₂] at hv
            exact h.active_back (Nat.le_succ k) hlt hv
          obtain ⟨hm, hbg⟩ := (h.arrives k).moorings hA hB
          have hb := hbg.resolve_right fun e' => by rw [e'] at hy₁; cases hy₁
          exact (control_ahead hso.kernel hso.content hso.library ((h.arrives (k + 1)).soundly hA hB).library hsu (hso.fixed hB hb hq' hr) hm (List.mem_of_getElem? hy₁) (h.held hA hB hy₁ hv₁) (List.mem_of_getElem? hy) hg₂ hv).2
        | none =>
          -- the step registers it
          by_cases hd : ∃ m, d = .mutex (.create m)
          · obtain ⟨m, rfl⟩ := hd
            have hS : (cfg (k + 1)).st.S = (cfg k).st.S := (kout_ok hsu.1 hsu.2.2.1).2.2.2
            rw [hsu.2.2.2.2.1] at hy
            replace hy : (match guardOf Θ.L (cfg k).st.S m.2 with | some g => (⟨(cfg k).st.L.reg ++ [(⟨g, none⟩ : SyncEntry)], (cfg k).st.L.ar⟩ : Admin) | none => (cfg k).st.L).reg[e]? = some y := hy
            cases hg : guardOf Θ.L (cfg k).st.S m.2 with
            | none => rw [hg] at hy; exact absurd (hy₁.symm.trans hy) nofun
            | some g =>
              rw [hg] at hy
              replace hy : ((cfg k).st.L.reg ++ [(⟨g, none⟩ : SyncEntry)])[e]? = some y := hy
              rw [List.getElem?_append_right (List.getElem?_eq_none_iff.1 hy₁)] at hy
              have := List.mem_singleton.1 (List.mem_of_getElem? hy)
              subst this
              obtain ⟨q, -, hq⟩ := guard_slot hg
              rw [hS]; exact ⟨q, hq⟩
          · have := congrArg (fun l : List Nat => l[e]?) (succ_guards hsu fun m e' => hd (Exists.intro m e'))
            simp only [List.getElem?_map, hy, hy₁] at this; cases this

end

end Ern.ControlFlow
