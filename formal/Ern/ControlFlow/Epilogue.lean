import Ern.ControlFlow.Operate

/-!
# The end of the entry invocation of a judged plan (S1 §73; B3.6.3, B3.7.3)

`ready_exit`: at the completed plan, the guaranteed obligations of the exit make the O7 legal.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

/-- A usable place whose frame survives is usable without the other ones (S1 §40). -/
theorem usable_in {s : S3} {F' : Frames} {q f : Nat} (h : s.Usable q) (hf : FrameOf s q f) (hm : f ∈ F') : ({ s with F := F' } : S3).Usable q := by
  induction h with
  | @frame q g pl hpl hd ho _ => have := hf.det (.frame hpl ho); subst this; exact .frame hpl hd ho hm
  | @place q o pl hpl hd ho _ ih =>
    refine .place hpl hd ho (ih ?_)
    cases hf with
    | frame hpl' ho' => rw [hpl] at hpl'; cases hpl'; rw [ho] at ho'; cases ho'
    | place hpl' ho' hf' => rw [hpl] at hpl'; cases hpl'; rw [ho] at ho'; cases ho'; exact hf'

/-- With one frame left, every anchor is in the frame of its place. -/
theorem exit_order {S : SC} {f g : Nat} (hnd : S.frames.Nodup) (hs : S.stk 0 = [f, g]) (ha : ∀ d, d ≠ 0 → S.stk d = []) (hl : S.Live 0)
    (hv : S.view 0 = S.flat) :
    AnchorOrderHeldC (exitEffC S 0) := by
  have hpop := exitEffC_pop (s := S) (c := 0) hnd (by rw [hs]; nofun)
  have hstk0 : (exitEffC S 0).stk 0 = [g] := by have := hpop.stk 0; simpa [hs] using this
  have hstk : ∀ d, d ≠ 0 → (exitEffC S 0).stk d = [] := fun d hd => by have := hpop.stk d; rw [this, ite_eq_right hd]; exact ha d hd
  have hF : S.flat.F.tail = [g] := by
    have h : Solo S := ⟨hl, by rw [hs]; exact Nat.le_refl _, ha⟩
    show S.frames.tail = _; rw [h.frames, hs]; rfl
  have hfr : (exitEffC S 0).frames = [g] := by
    have h : Solo (exitEffC S 0) := ⟨SC.live_of_stk (by rw [hstk0]; nofun), by rw [hstk0]; exact Nat.le_succ _, hstk⟩
    rw [h.frames, hstk0]
  have hA : ∀ j : Nat, (exitEffC S 0).flat.A[j]? = (S.flat.A[j]?).map (exitG S.flat [g] j) := fun j => by
    show (mapI (exitG (S.view 0) (S.view 0).F.tail) 0 (S.view 0).A)[j]? = _
    rw [hv, hF, getElem?_mapI, Nat.zero_add]
  have hP : (exitEffC S 0).flat.P = S.flat.P := rfl
  have hF' : (exitEffC S 0).flat.F = [g] := hfr
  -- what stays active survives
  have hact : ∀ {j : Nat} {y : Authority}, (exitEffC S 0).flat.A[j]? = some y → y.active = true → Survives S.flat [g] j := fun {j y} h ya => by
    rw [hA] at h
    obtain ⟨y₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 h
    unfold exitG at ya
    split at ya
    · assumption
    · cases ya
  have hsurv : ∀ {j}, Survives S.flat [g] j → ∃ y₀ y, S.flat.A[j]? = some y₀ ∧ (exitEffC S 0).flat.A[j]? = some y ∧ y.holder = y₀.holder ∧
      (y₀.origin = none ∧ y.origin = none ∨ y₀.origin ≠ none ∧ y.origin = firstSurv S.flat [g] (S.flat.ancs j)) := fun {j} h => by
    cases h₀ : S.flat.A[j]? with
    | none => unfold Survives at h; rw [h₀] at h; exact h.elim
    | some y₀ =>
      refine ⟨y₀, exitG S.flat [g] j y₀, rfl, by rw [hA, h₀]; rfl, ?_, ?_⟩
      · unfold exitG; rw [ite_eq_left h]; split <;> rfl
      · unfold exitG; rw [ite_eq_left h]
        cases ho : y₀.origin with
        | none => exact .inl ⟨rfl, ho⟩
        | some o => exact .inr ⟨nofun, rfl⟩
  have horg : ∀ {j a}, Survives S.flat [g] j → (exitEffC S 0).flat.org j = some a → a < j ∧ Survives S.flat [g] a := fun {j a} h ho => by
    obtain ⟨y₀, y, h₀, h₁, -, h₂⟩ := hsurv h
    simp only [S3.org, h₁, Option.bind_some] at ho
    rcases h₂ with ⟨-, h₂⟩ | ⟨-, h₂⟩
    · rw [h₂] at ho; cases ho
    · rw [h₂] at ho; exact ⟨chain_lt (firstSurv_some ho).1, (firstSurv_some ho).2⟩
  have hroot : ∀ n x, x < n → Survives S.flat [g] x → Survives S.flat [g] ((exitEffC S 0).flat.effAnchor x) := by
    intro n
    induction n with
    | zero => exact fun x h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro x hx hs
      cases ho : (exitEffC S 0).flat.org x with
      | none => rw [show (exitEffC S 0).flat.effAnchor x = x by simp only [S3.effAnchor, S3.ancs, chain_none ho, List.getLastD_nil]]; exact hs
      | some a =>
        obtain ⟨hlt, ha'⟩ := horg hs ho
        rw [show (exitEffC S 0).flat.effAnchor x = (exitEffC S 0).flat.effAnchor a by simp only [S3.effAnchor, S3.ancs, chain_cons ho hlt, List.getLastD_cons]]
        exact ih a (by omega) ha'
  intro q hq x y hy ya hh
  obtain ⟨y₀, z, h₀, h₁, h₂, -⟩ := hsurv (hroot _ x (Nat.lt_succ_self _) (hact hy ya))
  have hs' := hroot _ x (Nat.lt_succ_self _) (hact hy ya)
  have hframe : (exitEffC S 0).flat.hframe z.holder = some g := by
    unfold Survives at hs'; rw [h₀] at hs'
    obtain ⟨-, hs'⟩ := hs'
    rw [h₂]
    cases hx : y₀.holder with
    | frame h => rw [hx] at hs'; exact congrArg some (List.mem_singleton.1 hs')
    | place p =>
      rw [hx] at hs'
      obtain ⟨h, g₁, g₂⟩ := S3.Usable.frameOf hs'
      cases List.mem_singleton.1 g₂
      exact pframe_iff.2 ((FrameOf.congr (s := { S.flat with F := [g] }) (s' := (exitEffC S 0).flat) rfl).2 g₁)
  obtain ⟨h, g₁, g₂⟩ := S3.Usable.frameOf hq
  rw [hF'] at g₂; cases List.mem_singleton.1 g₂
  unfold EffAnchorOKC
  have h₁ : (exitEffC S 0).A[(exitEffC S 0).flat.effAnchor x]? = some z := h₁
  rw [h₁]; simp only [OptP]; rw [hframe]; simp only; rw [pframe_iff.2 g₁]
  exact ⟨by rw [hfr]; exact List.mem_singleton_self _, .inl rfl⟩

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {N : NKey → Prop} {ρ : Naming} {val : NKey → Option LVal}
  {st : Shared} {t : Atom → Bool}

/-- **O7** (S1 §73; B3.7.3), at the completed plan of an invocation with a caller. -/
theorem ready_exit (hp : Rep Γ K Θ G N ρ val st t) (hc : t .caller = true → 2 ≤ (st.S.stk 0).length)
    (hd : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k)
    (h : ∀ c ∈ exiting Γ K G, c.2.True t) : Legal 0 (.bootExit : Demand Θ) st := by
  simp only [exiting, List.forall_mem_cons] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := h
  have hv := hp.solo.view
  obtain ⟨f, g, hstk⟩ : ∃ f g, st.S.stk 0 = [f, g] := by
    have h₁ := hc (Query.true_fact.1 h₁)
    have h₂ := hp.solo.short
    match hk : st.S.stk 0, h₁, h₂ with
    | [f, g], _, _ => exact ⟨f, g, rfl⟩
  have hF : st.S.flat.F = [f, g] := hp.solo.frames.trans hstk
  have htop : st.S.flat.top = f := by unfold S3.top; rw [hF]; rfl
  have hfg : f ≠ g := by have := hp.framesC.nodup; rw [hp.solo.frames, hstk] at this; intro e; simp [e] at this
  have hdead : ∀ m r, partOf st.S.flat.P m r → st.S.flat.dead m = st.S.flat.dead r := fun _ _ => hp.wf.deadOf
  -- a place stays usable when it is not in the current frame
  have hus : ∀ {q}, st.S.flat.Usable q → (S3.Usable { st.S.flat with F := [g] } q ↔ st.S.flat.pframe q ≠ some f) := fun {q} hq => by
    constructor
    · intro h e
      obtain ⟨h', k₁, k₂⟩ := S3.Usable.frameOf h
      cases List.mem_singleton.1 k₂
      have := (FrameOf.congr (s := st.S.flat) (s' := { st.S.flat with F := [g] }) rfl).1 k₁
      rw [pframe_iff.2 this] at e; exact hfg (Option.some.inj e).symm
    · intro h
      obtain ⟨h', k₁, k₂⟩ := hq.frameOf
      rw [hF] at k₂
      simp only [List.mem_cons, List.not_mem_nil, or_false] at k₂
      rcases k₂ with rfl | rfl
      · exact absurd (pframe_iff.2 k₁) h
      · exact usable_in hq k₁ (List.mem_singleton_self _)
  have hback : ∀ {q}, S3.Usable { st.S.flat with F := [g] } q → st.S.flat.Usable q := fun {q} h =>
    S3.Usable.mono (s' := { st.S.flat with F := [g] }) (s := st.S.flat) rfl (fun x hx => by rw [hF]; exact List.mem_cons_of_mem _ hx) (fun _ h => h) h
  have hhome : ∀ {q : Ref} {k}, ρ.plc Γ K q = some k → st.S.flat.Usable k → ((home Γ K G q).True t ↔ st.S.flat.pframe k = some f) := fun hq hk => by
    rw [home_iff hp.names hp.roles hdead hq hk, htop, pframe_iff]
  -- an authority survives when its holder is not in the current frame
  have hsur : ∀ {a : Ref} {i : Nat} {y : Authority}, ρ.aut a = some i → st.S.flat.A[i]? = some y → y.active = true →
      (Survives st.S.flat [g] i ↔ ¬ (homeR Γ K G a).True t) := fun {a i y} ha hy ya => by
    rw [homeR_iff hp.names hp.roles hdead hp.wf.holders ha hy ya, htop]
    unfold Survives; rw [hy]
    have hl := hp.wf.holders _ _ hy ya
    show (y.active = true ∧ _) ↔ _
    rw [and_iff_right ya]
    cases hh : y.holder with
    | frame h' =>
      rw [hh] at hl
      have hl : h' ∈ st.S.flat.F := hl
      rw [hF] at hl
      show h' ∈ [g] ↔ some h' ≠ some f
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl ⊢
      constructor
      · rintro rfl e; exact hfg (Option.some.inj e).symm
      · intro h; exact hl.resolve_left fun e => h (congrArg some e)
    | place p => rw [hh] at hl; exact hus hl
  have hstays : ∀ {a : Ref}, a ∈ auths Γ K G → t (.act a) = true → ¬ (homeR Γ K G a).True t → ∃ i, ρ.aut a = some i ∧ Survives st.S.flat [g] i := fun ha h₁ h₂ => by
    obtain ⟨i, hi, y, hy, ya⟩ := (hp.roles.act ha).1 h₁
    exact ⟨i, hi, (hsur hi hy ya).2 h₂⟩
  have hfound : ∀ {l : List Nat} {z}, z ∈ l → Survives st.S.flat [g] z → firstSurv st.S.flat [g] l ≠ none := fun hz hs e => firstSurv_none e _ hz hs
  have hFt : (st.S.view 0).F.tail = [g] := by rw [hv, hF]; rfl
  have hends : ∀ {q}, st.S.flat.Usable q → st.S.flat.pframe q = some f → Θ.EndAdmissible ⟨0, st⟩ (partAt st q) .exit := fun {q} hq hqf => by
    obtain ⟨p, hpq⟩ := hp.names.plcs q hq
    refine hp.may_end hd hpq fun l hl hdue => ?_
    obtain ⟨k, hk, hkq⟩ := hp.names.leaf_of hpq hl
    have hpt := (mem_footprint.1 hkq).2.2
    have huk := usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hpt hq
    have hfk : st.S.flat.pframe k = some f := by
      obtain ⟨p₁, p₂, e₁, e₂, e₃⟩ := hp.wf.ownerOf hpt
      rw [← pframe_eq_of_owner e₁ e₂ e₃.symm]; exact hqf
    have := Query.true_all.1 h₅ l (Naming.plc_store hk)
    rw [Query.true_not, Query.true_and, Query.true_fact, hhome hk huk] at this
    exact this ⟨hdue, hfk⟩
  have hpre : ExitPreC Θ.ks.toK st.S 0 := by
    refine ⟨by rw [hstk]; nofun, ?_, ?_, ?_, ?_⟩
    · rw [hFt, hv]
      intro q _ hq x hx
      have hq₀ := hback hq
      obtain ⟨p, hpq⟩ := hp.names.plcs q hq₀
      obtain ⟨y, hy, ya⟩ := hp.i3 q hq₀ x hx
      obtain ⟨b, hb⟩ := hp.names.auts x ⟨y, hy, ya⟩
      have hba := (hp.names.autIn _ _ hb).1
      have hps := Naming.plc_store hpq
      have := Query.true_all.1 h₂ p hps
      rw [Query.true_imp, Query.true_and, Query.true_fact, Query.true_not, hhome hpq hq₀, Query.true_all] at this
      have := this ⟨(hp.roles.live hps).2 ⟨q, hpq, hq₀⟩, (hus hq₀).1 hq⟩ b hba
      rw [Query.true_imp, Query.true_fact, Query.true_ex] at this
      obtain ⟨c, hca, h⟩ := this ((hp.roles.dep hps hba).2 ⟨q, x, hpq, hq₀, hb, hx⟩)
      rw [Query.true_and, Query.true_and, Query.true_fact, Query.true_not] at h
      obtain ⟨i, hi, hs⟩ := hstays hca h.2.1 h.2.2
      rcases (chain_iff hp.names hp.roles hp.origins hb ⟨y, hy, ya⟩ hi).1 h.1 with e | e
      · exact hfound (e ▸ List.mem_cons_self) hs
      · exact hfound (List.mem_cons_of_mem _ e) hs
    · rw [hFt, hv]
      intro a _ hsa hoa
      cases hy : st.S.flat.A[a]? with
      | none => unfold Survives at hsa; rw [hy] at hsa; exact hsa.elim
      | some y =>
        have ya : y.active = true := by unfold Survives at hsa; rw [hy] at hsa; exact hsa.1
        obtain ⟨b, hb⟩ := hp.names.auts a ⟨y, hy, ya⟩
        have hba := (hp.names.autIn _ _ hb).1
        have := Query.true_all.1 h₃ b hba
        rw [Query.true_imp, Query.true_and, Query.true_and, Query.true_fact, Query.true_not, Query.true_ex] at this
        obtain ⟨c, hca, h⟩ := this ⟨(hp.roles.act hba).2 ⟨a, hb, y, hy, ya⟩, (hsur hb hy ya).1 hsa,
          (derived_iff hp.names hp.roles hp.origins hb hy ya).2 (by simpa [S3.org, hy] using hoa)⟩
        rw [Query.true_and, Query.true_and, Query.true_fact, Query.true_not] at h
        obtain ⟨i, hi, hs⟩ := hstays hca h.2.1 h.2.2
        obtain ⟨a', i', e₁, -, e₂, e₃⟩ := (desc_iff hp.names hp.roles hp.origins hba).1 h.1
        rw [hb] at e₁; cases e₁; rw [hi] at e₂; cases e₂
        exact hfound e₃ hs
    · rw [hFt, hv]
      intro q _ hq hnq l hl
      have hqf : st.S.flat.pframe q = some f := Classical.byContradiction fun h => hnq ((hus hq).2 h)
      obtain ⟨k₁, k₂, k₃⟩ := mem_footprint.1 hl
      have hul := usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) k₃ hq
      have hlf : st.S.flat.pframe l = some f := by
        obtain ⟨p₁, p₂, e₁, e₂, e₃⟩ := hp.wf.ownerOf k₃
        rw [← pframe_eq_of_owner e₁ e₂ e₃.symm]; exact hqf
      obtain ⟨p, hpl⟩ := hp.names.plcs l hul
      have hps := Naming.plc_store hpl
      have := Query.true_all.1 h₄ p (List.mem_filter.2 ⟨hps, (hp.names.leaf hpl).1 k₂⟩)
      simp only [Query.true_imp, Query.true_and, Query.true_fact, Query.true_when, Query.true_all, Query.true_not, hhome hpl hul] at this
      obtain ⟨g₁, g₂⟩ := this ⟨(hp.roles.live hps).2 ⟨l, hpl, hul⟩, hlf⟩
      refine ⟨Bool.eq_false_iff.2 fun hpin => ?_, (hp.names.kinds _ _ hpl).fixed g₁⟩
      obtain ⟨o, z, hz, za, hlz⟩ := S3.pin_iff.1 hpin
      obtain ⟨⟨n, hn⟩, hle, -⟩ := hp.names.pins o z hz za
      rw [hle] at hlz
      obtain ⟨p', hpp, hpn⟩ := (hp.names.part hpl).1 (mem_footprint.1 hlz).2.2
      exact g₂ n (hp.names.pinIn _ _ hn).1 p' hpp ((hp.roles.pinned (hp.names.pinIn _ _ hn).1 (Naming.plc_store hpn)).2 ⟨o, z, _, hn, hz, za, hpn, rfl⟩)
    · exact exit_order hp.framesC.nodup hstk hp.solo.alone hp.solo.live hv
  have hk : KPre 0 (.bootExit : Demand Θ) st := hpre
  refine ⟨hk, encap_of_no_entry hp.lib hk, fun q hq hen => ?_⟩
  rcases hen with hen | ⟨h₁, h₂⟩
  · exact hen.elim
  · refine hends h₁ (Classical.byContradiction fun hn => h₂ ?_)
    have hpop := exitEffC_pop (s := st.S) (c := 0) hp.framesC.nodup hpre.hasCaller
    have hF' : (exitEffC st.S 0).frames = [g] := by
      have h0 : (exitEffC st.S 0).stk 0 = [g] := by have := hpop.stk 0; simpa [hstk] using this
      have h : Solo (exitEffC st.S 0) := ⟨SC.live_of_stk (by rw [h0]; nofun), by rw [h0]; exact Nat.le_succ _, fun d hd => by
        have := hpop.stk d; rw [this, ite_eq_right hd]; exact hp.solo.alone d hd⟩
      rw [h.frames, h0]
    exact (S3.Usable.congr (s := { st.S.flat with F := [g] }) (s' := (exitEffC st.S 0).flat) rfl hF' rfl).2 ((hus h₁).2 hn)

end

end Ern.ControlFlow
