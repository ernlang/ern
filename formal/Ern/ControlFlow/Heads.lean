import Ern.ControlFlow.Follow

/-!
# The obligations of the operations on the authorities and the places give the legality of their request (B3.6.3, B3.6.6)

The operations whose clauses read an anchor, the state after their effect, or what they end: O2, O3, O4, O5, O8, O12, O13, O15 and
O16. The other ones are in `Ern.ControlFlow.Ready`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Anchors with one context (S1 §44; S2 C3) -/

/-- With at most two frames in one context, the frame of an anchor is that of a place or its caller, if it is the current one only
when that of the place is. -/
theorem Solo.anchor {S : SC} (hs : Solo S) (hf : FramesC S) {x i : Nat} {z : Authority} (hz : S.flat.A[S.flat.effAnchor x]? = some z)
    (hl : HolderLive S.flat z.holder) (hu : S.flat.Usable i) (h : S.flat.hframe z.holder = some S.flat.top → S.flat.pframe i = some S.flat.top) :
    EffAnchorOKC S x (S.flat.pframe i) := by
  obtain ⟨f', hf', hm'⟩ := hu.frameOf
  obtain ⟨g, hg, hm⟩ : ∃ g, S.flat.hframe z.holder = some g ∧ g ∈ S.flat.F := by
    cases hh : z.holder with
    | frame g => rw [hh] at hl; exact ⟨g, rfl, hl⟩
    | place p => rw [hh] at hl; obtain ⟨g, h₁, h₂⟩ := S3.Usable.frameOf hl; exact ⟨g, pframe_iff.2 h₁, h₂⟩
  have hpf : S.flat.pframe i = some f' := pframe_iff.2 hf'
  unfold EffAnchorOKC
  have hz' : S.A[S.flat.effAnchor x]? = some z := hz
  rw [hz']; simp only [OptP]; rw [hg]; simp only; rw [hpf]
  show S.ancestorC g f'
  refine ⟨hm', ?_⟩
  have hF : S.flat.F = S.stk 0 := hs.frames
  have hfr : S.frames = S.stk 0 := hs.frames
  rw [hF] at hm hm'
  have hlen := hs.short
  cases hk : S.stk 0 with
  | nil => rw [hk] at hm; cases hm
  | cons a l =>
    have ht : S.flat.top = a := by unfold S3.top; rw [hF, hk]; rfl
    rw [hk] at hm hm' hlen
    cases l with
    | nil => rw [List.mem_singleton.1 hm, List.mem_singleton.1 hm']; exact .inl rfl
    | cons b l =>
      have hl : l = [] := by simp only [List.length_cons] at hlen; exact List.length_eq_zero_iff.1 (by omega)
      subst hl
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm hm'
      rcases hm with rfl | rfl
      · have := h (by rw [hg, ht]); rw [hpf, ht] at this; exact .inl (Option.some.inj this).symm
      · rcases hm' with rfl | rfl
        · refine .inr ?_
          have hnd : f' ≠ g := by have := hf.nodup; rw [hfr, hk] at this; intro e; simp [e] at this
          have hpar : S.parC f' = some g := by
            unfold SC.parC SC.ctxOf
            have h0 : 0 < S.C.length := by
              have := hs.live; unfold SC.Live at this
              cases hc : S.C[0]? with
              | none => rw [hc] at this; exact this.elim
              | some _ => exact lt_of_getElem? hc
            obtain ⟨n, hn⟩ : ∃ n, S.C.length = n + 1 := ⟨S.C.length - 1, by omega⟩
            rw [hn, List.range_succ_eq_map, List.find?_cons, show (S.stk 0).contains f' = true by rw [hk]; simp]
            simp only [Option.bind_some, hk, parIn, ite_true, List.head?_cons, Option.some_or]
          have hlt := (hf.parent f' (by rw [hfr, hk]; simp) g hpar).2
          rw [chain_cons hpar hlt]; exact List.mem_cons_self
        · exact .inl rfl

/-- The position of a unit (B2.1.1): its shape, its root authorities, and that it is no pinning site. -/
theorem unit_site {Γ : Decls} {K : Skel} {n : Nat} {u : UnitDecl} (h : (K.declAt n).bind (·.unit) = some u) :
    n < K.size ∧ Γ.shape K (n + 1) = u.shape ∧ madeAt Γ K n = (Decls.rootsOf u.shape).length ∧ n ∉ pinners K := by
  obtain ⟨d, hd, hu⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨(List.mem_range.1 (List.mem_filter.1 (mem_unitSites.2 ⟨d, u, hd, hu⟩)).1), by simp [Decls.shape, h], ?_, fun hp => ?_⟩
  · unfold madeAt
    unfold Skel.declAt at hd
    split at hd
    · rename_i hs; rw [hs]; simp only; rw [h]; rfl
    · rename_i hs; rw [hs]; simp only; rw [h]; rfl
    · cases hd
  · have := (List.mem_filter.1 hp).2
    unfold Skel.declAt at hd
    split at hd
    · rename_i hs; rw [hs] at this; cases this
    · rename_i hs; rw [hs] at this; cases this
    · cases hd

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {N : NKey → Prop} {ρ : Naming} {val : NKey → Option LVal}
  {st : Shared} {t : Atom → Bool} (hp : Rep Γ K Θ G N ρ val st t) {env : Env} (he : Gives env val)
include hp

theorem Rep.framesC : FramesC st.S := hp.inv.kernel.1.1.1

/-- `anchorOK` gives the order of the anchors (S1 §44). -/
theorem Rep.anchor {x q : Ref} {i : Nat} (hx : x ∈ auths Γ K G) (hq : ρ.plc Γ K q = some i) (hu : st.S.flat.Usable i)
    (h : (anchorOK Γ K G x q).True t) : ∃ a, ρ.aut x = some a ∧ st.S.flat.Active a ∧ EffAnchorOKC st.S a (st.S.flat.pframe i) := by
  obtain ⟨a, z, h₁, h₂, h₃, h₄, h₅⟩ := anchor_sound hp.names hp.roles (fun _ _ => hp.wf.deadOf) hp.origins hp.wf.holders hx hq hu h
  exact ⟨a, h₁, h₂, hp.solo.anchor hp.framesC h₃ (hp.wf.holders _ _ h₃ h₄) hu h₅⟩

/-- The authority that an operand designates (B3.2.1), for a clause read for each role that it may designate. -/
theorem forRight_of {o : Opd} {a : Ref} {i : Nat} (ha : ρ.aut a = some i) (hr : ∀ a', (onRight o a').True t ↔ a' = a) {φ : Ref → Query} :
    (forRight Γ K G o φ).True t ↔ (φ a).True t := by
  simp only [forRight, Query.true_all, Query.true_imp, hr]
  exact ⟨fun h => h a (hp.names.autIn _ _ ha).1 rfl, fun h _ _ e => e ▸ h⟩

/-! ## O5, O15 and O16 (S1 §64, §74, §75) -/

include he in
/-- **O5** (S1 §64), for a real dependency (S1 §64.2; B3.2.2). -/
theorem ready_depend {X : Type} {i : Nat} {d y : Opd} (h : ∀ c ∈ demands Γ K G i (.depend d y : Head Θ X), c.2.True t)
    (hreal : G.real i = true → ∀ q x, (∃ a, (d.eval env).bind LVal.desig? = some (a, q)) → (∃ p, (y.eval env).bind LVal.desig? = some (x, p)) →
      Θ.Depends 0 st q x) :
    ∃ r, (Head.depend d y : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧
      ∃ a p i₁ j b k, r = .depend i₁ j k ∧ Resolves Γ K ρ env t d a p i₁ j ∧ ρ.aut b = some k ∧ (∀ a', (onRight y a').True t ↔ a' = b) := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := h
  obtain ⟨a, p, i₁, j, hr, hu, hg⟩ := hp.modifying he h₀
  obtain ⟨b, k, q, hb, hbk, hy⟩ := hp.right_of he h₁
  rw [hr.forPlace, forRight_of hp hbk hy] at h₂
  obtain ⟨k', e, hact, hanc⟩ := hp.anchor (hp.names.autIn _ _ hbk).1 hr.plc hu h₂
  rw [hbk] at e; cases e
  have hk : KPre 0 (.depend i₁ j k : Demand Θ) st := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hp.solo.view]
    · exact hu
    · exact Grounds.right hg
    · exact hact
    · exact hanc
  exact ⟨.depend i₁ j k, by simp [Head.request, hr.eval, hb], ⟨hk, encap_of_no_entry hp.lib hk,
    hreal (Query.true_when.1 h₃) _ _ ⟨_, hr.eval⟩ ⟨_, hb⟩⟩, a, p, i₁, j, b, k, rfl, hr, hbk, hy⟩

include he in
/-- **O15** (S1 §74). -/
theorem ready_pin {X : Type} {i : Nat} {d : Opd} (h : ∀ c ∈ demands Γ K G i (.pin d : Head Θ X), c.2.True t) :
    ∃ r, (Head.pin d : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧
      ∃ a p i₁ j, r = .pin i₁ j ∧ Resolves Γ K ρ env t d a p i₁ j ∧ st.S.flat.Usable j := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨a, p, i₁, j, hr, hu, hg⟩ := hp.modifying he h.1
  have hk : KPre 0 (.pin i₁ j : Demand Θ) st := by
    refine ⟨?_, ?_⟩ <;> rw [hp.solo.view]
    · exact hu
    · exact Grounds.right hg
  exact ⟨.pin i₁ j, by simp [Head.request, hr.eval], ⟨hk, encap_of_no_entry hp.lib hk, trivial⟩, a, p, i₁, j, rfl, hr, hu⟩

include he in
/-- **O16** (S1 §75), whose obligation is ended (S1 §75; `Rules.ended`). -/
theorem ready_unpin {X : Type} {i : Nat} {d e : Opd} (h : ∀ c ∈ demands Γ K G i (.unpin d e : Head Θ X), c.2.True t)
    (hend : ∀ k o, G.ended k = true → ρ.pin k = some o → Θ.ks.toK.ExternalDone o) :
    ∃ r, (Head.unpin d e : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ i₁ j n, r = .unpin i₁ j n ∧
      ∀ k, (onOblig e k).True t ↔ ρ.pin k = some n := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, -⟩ := h
  obtain ⟨a, p, i₁, j, hr, hu, hg⟩ := hp.modifying he h₀
  obtain ⟨k, hkp, h₁⟩ := Query.true_ex.1 h₁
  -- the obligation that the operand holds
  have value : ∀ {m}, (onOblig e m).True t → ∃ n, e.eval env = some (.data [n]) ∧ ρ.pin m = some n := by
    intro m hm
    cases e with
    | var x =>
      obtain ⟨o, h₁, h₂⟩ := hp.keys.oblig _ _ (Query.true_fact.1 hm)
      exact ⟨o, (he.1 x).symm.trans h₁, h₂⟩
    | _ => exact absurd hm Query.true_ff
  obtain ⟨n, hn, hpn⟩ := value h₁
  have h₂ := Query.true_imp.1 (Query.true_all.1 h₂ k hkp) h₁
  rw [Query.true_and, Query.true_when, hr.forPlace, Query.true_fact, hp.roles.pinned hkp (Naming.plc_store hr.plc)] at h₂
  obtain ⟨hended, o, z, r, g₁, g₂, g₃, g₄, g₅⟩ := h₂
  rw [hpn] at g₁; cases g₁; rw [hr.plc] at g₄; cases g₄
  have hk : KPre 0 (.unpin i₁ j n : Demand Θ) st := by
    refine ⟨?_, ?_, ?_, hend k n hended hpn⟩ <;> rw [hp.solo.view] <;> simp only [g₂, OptP]
    · exact g₃
    · rw [g₅]; exact hu
    · rw [g₅]; exact Grounds.right hg
  refine ⟨.unpin i₁ j n, by simp [Head.request, hr.eval, hn, LVal.one?], ⟨hk, encap_of_no_entry hp.lib hk, ?_⟩, i₁, j, n, rfl, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · show OptP (st.S.pins[n]?) _ _
    have : st.S.pins[n]? = some z := g₂
    rw [this]; exact g₅
  · obtain ⟨n', e₁, e₂⟩ := value hm
    rw [hn] at e₁; cases e₁; exact e₂
  · cases hp.names.pinInj _ _ _ hm hpn; exact h₁

/-! ## O12, O13 and O3 (S1 §62, §69, §70) -/

theorem Rep.falls_parts {p : Ref} {j : Nat} (hj : ρ.plc Γ K p = some j) : Falls Γ K ρ st.S.flat t (partsOf Γ K p) j :=
  fun _ _ hq hu => gone_parts hp.names hp.roles hp.wf hj hq hu

theorem Rep.falls_unit {n r : Nat} (hb : ρ.base (n + 1) = some r) : Falls Γ K ρ st.S.flat t (ofUnit n) r :=
  fun _ _ hq hu => gone_unit hp.names hp.roles hp.wf hb hq hu

omit hp in
/-- What ends with `j`: an active authority is inactive after the end if and only if it ends, and its descendants with it. -/
theorem Rep.kept {cover : Bool} {r : Nat} {s' : S3} (hf : Fallen cover r st.S.flat s')
    (h : ∀ (k a : Nat) (y z : Authority), st.S.flat.A[k]? = some y → y.active = true → st.S.flat.A[a]? = some z → z.active = true →
      a ∈ st.S.flat.ancs k →
      ((∃ h, z.holder = .place h ∧ FreedPlace st.S.P r h) ∨ (cover = true ∧ ∃ l ∈ z.footprint, FreedPlace st.S.P r l)) →
      ((∃ h, y.holder = .place h ∧ FreedPlace st.S.P r h) ∨ (cover = true ∧ ∃ l ∈ y.footprint, FreedPlace st.S.P r l))) :
    ∀ a, ∀ k, st.S.flat.Active a → ¬ s'.Active a → a ∈ st.S.flat.ancs k → ¬ s'.Active k := by
  rintro a k ⟨z, hz, za⟩ hna hak ⟨y, hy, ya⟩
  obtain ⟨⟨hy, -⟩, hn⟩ := (hf.auths k y).1 ⟨hy, ya⟩
  refine hn (h k a y z hy ya hz za hak (Classical.byContradiction fun hl => hna ?_))
  obtain ⟨h₁, h₂⟩ := (hf.auths a z).2 ⟨⟨hz, za⟩, hl⟩
  exact ⟨z, h₁, h₂⟩

include he in
/-- **O12** (S1 §69; B2.3.2, B3.3.2): of the plan or inserted, with the designated providers `R`. -/
theorem ready_endV (hd : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k)
    {R : Ref → Ref → Query} {own : Bool} {o : Opd} (h : ∀ c ∈ endObls Γ K G R own (.endV o), c.2.True t) :
    ∃ a p i j, Resolves Γ K ρ env t o a p i j ∧ Legal 0 (.endV j : Demand Θ) st ∧ st.S.flat.Usable j ∧
      ∀ l, st.S.flat.Usable l → isLeaf st.S.P l → FreedPlace st.S.P j l → st.S.flat.pin l = false := by
  simp only [endObls, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨⟨⟨⟨h₀, h₁⟩, h₂⟩, h₃, -⟩, -⟩ := h
  obtain ⟨a, p, i, j, hr, hu, hg⟩ := hp.modifying he h₀
  have hps := Naming.plc_store hr.plc
  have haa := (hp.names.autIn _ _ hr.aut).1
  have hall : ∀ c ∈ Ern.ControlFlow.endable Γ K G false (partsOf Γ K p) a, c.2.True t := by
    intro c hc
    by_cases hd : c.1 = .descendant
    · have := h₂ (c.1, .imp (.and (onPlace o p) (onRight o a)) c.2) (List.mem_flatMap.2 ⟨p, hps, List.mem_flatMap.2 ⟨a, haa,
        List.mem_map.2 ⟨c, List.mem_filter.2 ⟨hc, decide_eq_true hd⟩, rfl⟩⟩⟩)
      rw [Query.true_imp, Query.true_and, hr.place, hr.right] at this
      exact this ⟨rfl, rfl⟩
    · have hc' : c ∈ Ern.ControlFlow.endable Γ K G false (partsOf Γ K p) ⟨0, 0, false⟩ := by
        simp only [Ern.ControlFlow.endable, List.mem_cons, List.not_mem_nil, or_false] at hc ⊢
        rcases hc with rfl | rfl | rfl | rfl
        · exact absurd rfl hd
        · exact absurd rfl hd
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr rfl))
      have := h₁ (c.1, .imp (onPlace o p) c.2) (List.mem_filter.2 ⟨List.mem_flatMap.2 ⟨p, hps, List.mem_map.2 ⟨c, hc', rfl⟩⟩, decide_eq_true hd⟩)
      rw [Query.true_imp, hr.place] at this
      exact this rfl
  have hact : st.S.flat.Active i := by have := hg.2.1; cases this with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
  have hfa := hp.falls_parts hr.plc
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hp.endable hfa hr.aut hact hall
  have hfall := fallen_endV hp hu
  have husS : ∀ q, (endUseS st.S.flat j).Usable q ↔ (endUseEff st.S.flat j).Usable q := fun q => (EndFree.cleanup_usable _ q).symm
  have hafter : ∀ {q}, (endUseS st.S.flat j).Usable q → st.S.flat.Usable q ∧ (FreedPlace st.S.P j q → partOf st.S.P q j) := fun {q} h => by
    have := (hfall.usable q).1 ((husS q).1 h)
    exact ⟨this.1, fun hf => Classical.byContradiction fun hn => this.2 ⟨hf, .inr hn⟩⟩
  have hending : ∀ {l}, EndingLeaf st.S.flat j l → isLeaf st.S.P l ∧ st.S.flat.Usable l ∧ FreedPlace st.S.P j l := by
    rintro l (hl | ⟨h₁, h₂, h₃⟩)
    · obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hl
      exact ⟨g₂, usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) g₃ hu, .inl g₃⟩
    · refine ⟨h₁, h₂, Classical.byContradiction fun hn => h₃ ((husS l).2 ((hfall.usable l).2 ⟨h₂, fun h => hn h.1⟩))⟩
  have hheld : ∀ {y : Authority} {k : Nat}, st.S.flat.A[k]? = some y → y.active = true → (∃ h, y.holder = .place h ∧ FreedPlace st.S.P j h) →
      heldIn st.S.flat.P j y.holder ∨ ¬ HolderLive (endUseS st.S.flat j) y.holder := by
    rintro y k hy ya ⟨h, hh, hf⟩
    rw [hh]
    by_cases hq : partOf st.S.P h j
    · exact .inl hq
    · exact .inr fun hl => hq ((hafter hl).2 hf)
  have hpre : EndUsePre Θ.ks.toK st.S.flat j := by
    refine ⟨hu, Grounds.right hg, ⟨i, hg.1, hg, fun k _ => ?_⟩, fun x _ k _ => Rep.kept hfall e₂ x k, fun q _ hq x hx => ?_, fun l _ hl => ?_⟩
    · cases hy : st.S.flat.A[k]? with
      | none => exact .inr (by unfold EndUseAccessOK; rw [hy]; trivial)
      | some y =>
        by_cases hc : RightChain st.S.flat i k
        · exact .inl hc
        · refine .inr ?_
          unfold EndUseAccessOK; rw [hy]
          rintro ya hoy ⟨l, hl, hel⟩
          exact hheld hy ya ((e₁ k y hy ya hoy ⟨l, hl, (hending hel).2.2⟩).resolve_left hc)
    · obtain ⟨hqu, hqp⟩ := hafter hq
      have hx : x ∈ (if partOf st.S.flat.P q j then [] else st.S.flat.D q) := hx
      split at hx
      · cases hx
      · rename_i hnp
        have hnf : ¬ FreedPlace st.S.P j q := fun hf => hnp (hqp hf)
        obtain ⟨y, hy, ya⟩ := hp.i3 q hqu x hx
        obtain ⟨g₁, g₂⟩ := e₃ q hqu hnf x hx y hy
        unfold EndUseAnchorOK; rw [hy]
        refine ⟨fun hh => ?_, fun hroot => ?_, ?_⟩
        · cases hh' : y.holder with
          | frame f => rw [hh'] at hh; exact hh
          | place z => rw [hh'] at hh; exact g₁ (.inl ⟨z, hh', .inl hh⟩)
        · obtain ⟨hoy, l, hl, hly⟩ := hroot
          obtain ⟨q', hq', hlq⟩ := (hp.names.footprint hr.plc).1 hl
          exact g₂ rfl hoy q' (decide_eq_true (Decls.leaves_mem.1 hq').2.1) l hlq (mem_footprint.1 hl).2.1 hly
        · have hl := hp.wf.holders _ _ hy ya
          cases hh' : y.holder with
          | frame f => rw [hh'] at hl; exact hl
          | place z =>
            rw [hh'] at hl
            exact (husS z).2 ((hfall.usable z).2 ⟨hl, fun hf => g₁ (.inl ⟨z, hh', hf.1⟩)⟩)
    · obtain ⟨g₁, g₂, g₃⟩ := hending hl; exact e₄ l g₂ g₁ g₃
  have hk : KPre 0 (.endV j : Demand Θ) st := by show EndUsePre _ (st.S.view 0) j; rw [hp.solo.view]; exact hpre
  refine ⟨a, p, i, j, hr, ⟨hk, encap_of_no_entry hp.lib hk, fun q hq hen => ?_⟩, hu, fun l g₁ g₂ g₃ => (e₄ l g₁ g₂ g₃).1⟩
  rw [hr.forPlace] at h₃
  rcases hen with hen | ⟨h₁, h₂⟩
  · exact hp.discharged hfa hd h₃ (usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hen hu) (.inl hen)
  · refine hp.discharged hfa hd h₃ h₁ (Classical.byContradiction fun hn => h₂ ?_)
    have : (st.S.set (endUseEff (st.S.view 0) j)).flat.Usable q ↔ _ := endV_usable hp.solo.live
    refine this.2 ?_
    rw [hp.solo.view]
    exact (husS q).2 ((hfall.usable q).2 ⟨h₁, fun h => hn h.1⟩)

include he in
/-- **O3** (S1 §62; B3.7.3): of the plan or inserted, with the designated providers `R`. -/
theorem ready_release (hd : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k)
    (hd' : ∀ pt a k, Θ.EndAdmissible pt (.authority a) k)
    {R : Ref → Ref → Query} {own : Bool} {o : Opd} (h : ∀ c ∈ endObls Γ K G R own (.release o), c.2.True t) :
    ∃ a i, (∃ j, (o.eval env).bind LVal.desig? = some (i, j)) ∧ ρ.aut a = some i ∧ (∀ a', (onRight o a').True t ↔ a' = a) ∧ st.S.flat.Active i ∧
      Legal 0 (.release i : Demand Θ) st := by
  simp only [endObls, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -⟩ := h
  obtain ⟨a, i, j, hv, ha, hr⟩ := hp.right_of he h₀
  rw [forRight_of hp ha hr] at h₁ h₂ h₃ h₄ h₅
  have haa := (hp.names.autIn _ _ ha).1
  rw [Query.true_and, Query.true_fact, hp.roles.act haa] at h₁
  obtain ⟨⟨i', e, y, hy, ya⟩, h₁⟩ := h₁
  rw [ha] at e; cases e
  have hoy := (derived_iff hp.names hp.roles hp.origins ha hy ya).1 h₁
  have hheld : ∀ {q : Ref} {k}, ρ.plc Γ K q = some k → t (.held a q) = true → y.holder = .place k := by
    intro q k hq hh
    obtain ⟨i', y', p, g₁, g₂, -, g₃, g₄⟩ := (hp.roles.held haa (Naming.plc_store hq)).1 hh
    rw [ha] at g₁; cases g₁; rw [hy] at g₂; cases g₂; rw [hq] at g₃; cases g₃; exact g₄
  have hpre : ReleasePre st.S.flat i := by
    refine ⟨⟨y, hy, ya⟩, by rw [hy]; exact hoy, ?_, fun k _ hk hka => ?_, fun q _ hq hdq => ?_⟩
    · rw [hy]
      simp only [Query.true_or, Query.true_fact, Query.true_ex, Query.true_and] at h₂
      rcases h₂ with h₂ | ⟨q, hq, h₂, b, hb, -, h₃⟩
      · obtain ⟨i', y', g₁, g₂, -, g₃⟩ := (hp.roles.framed haa).1 h₂
        rw [ha] at g₁; cases g₁; rw [hy] at g₂; cases g₂
        simp only [OptP]; rw [g₃]; rfl
      · obtain ⟨i', y', p, g₁, g₂, -, g₃, g₄⟩ := (hp.roles.held haa hq).1 h₂
        rw [ha] at g₁; cases g₁; rw [hy] at g₂; cases g₂
        simp only [OptP]; rw [g₄]
        rw [grounds, Query.true_and, Query.true_all] at h₃
        obtain ⟨ib, hib, -⟩ := exer_sound hp.names hp.roles hp.origins hb h₃.1
        exact Grounds.right (grounds_sound hp.names hp.roles hp.origins hib g₃ h₃.1 h₃.2)
    · obtain ⟨c, hc⟩ := hp.names.auts k hka
      have hca := (hp.names.autIn _ _ hc).1
      have := Query.true_all.1 h₃ c hca
      rw [Query.true_not, Query.true_and, Query.true_fact, hp.roles.act hca, desc_iff hp.names hp.roles hp.origins hca] at this
      exact this ⟨⟨k, hc, hka⟩, k, i, hc, hka, ha, hk⟩
    · obtain ⟨p, hpq⟩ := hp.names.plcs q hq
      have hps := Naming.plc_store hpq
      have := Query.true_all.1 h₄ p hps
      rw [Query.true_imp, Query.true_fact, Query.true_fact, hp.roles.dep hps haa] at this
      rw [hy]; exact congrArg some (hheld hpq (this ⟨q, i, hpq, hq, ha, hdq⟩))
  have hk : KPre 0 (.release i : Demand Θ) st := by show ReleasePre (st.S.view 0) i; rw [hp.solo.view]; exact hpre
  refine ⟨a, i, ⟨j, hv⟩, ha, hr, ⟨y, hy, ya⟩, hk, encap_of_no_entry hp.lib hk, ?_⟩
  show Θ.EndAdmissible ⟨0, st⟩ (carrier st i) (.release i)
  unfold carrier
  have hy' : st.S.A[i]? = some y := hy
  rw [hy']
  cases hh : y.holder with
  | frame f => obtain ⟨m, og, fp, hd, ac⟩ := y; simp only at hh; subst hh; exact hd' _ _ _
  | place q =>
    have hl := hp.wf.holders _ _ hy ya
    rw [hh] at hl
    obtain ⟨p, hpq⟩ := hp.names.plcs q hl
    have hps := Naming.plc_store hpq
    have := Query.true_all.1 h₅ p hps
    rw [Query.true_imp, Query.true_fact, hp.roles.held haa hps] at this
    have := this ⟨i, y, q, ha, hy, ya, hpq, hh⟩
    simp only [Query.true_all, Query.true_not, Query.true_fact] at this
    obtain ⟨m, og, fp, hd'', ac⟩ := y; simp only at hh; subst hh
    exact hp.may_end hd hpq this

/-- **O13** (S1 §70; B2.1.5, B2.1.6): of the unit of the position `n`, whose first place is `r`, through its root authority. -/
theorem ready_free (hd : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k)
    (hf : G.freeable = true → ∀ p a, Θ.ks.toK.Deallocable p ∧ Θ.ks.toK.FreeCompat p a) {n r i : Nat} (hb : ρ.base (n + 1) = some r)
    (ha : ∀ k, ρ.aut ⟨n + 1, 0, false⟩ = some k → k = i) (h : ∀ c ∈ freeing Γ K G n, c.2.True t) :
    Legal 0 (.free r i : Demand Θ) st ∧ st.S.flat.Usable r ∧
      ∀ l, st.S.flat.Usable l → isLeaf st.S.P l → FreedPlace st.S.P r l → st.S.flat.pin l = false := by
  simp only [freeing, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨⟨h₀, h₁, h₂, h₃, -⟩, hall⟩ := h
  have hpos := (hp.names.unit _ _ hb).1
  -- the first place of the shape is its root
  have hpar0 : parentOf st.S.flat.P r = none := by
    cases hx : parentOf st.S.flat.P r with
    | none => rfl
    | some x =>
      have := (hp.names.laid _ _ hb).parent 0 hpos
      rw [Nat.add_zero, hx] at this
      obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 this.symm
      have := (hp.names.laid _ _ hb).order r x hx; omega
  have hsh0 : ((Γ.shape K (n + 1))[0]?).bind (·.1) = none := by
    have := (hp.names.laid _ _ hb).parent 0 hpos
    rw [Nat.add_zero, hpar0] at this
    exact Option.map_eq_none_iff.1 this.symm
  have hix : (Decls.rootsOf (Γ.shape K (n + 1))).headD 0 = 0 := by
    unfold Decls.rootsOf
    obtain ⟨m, hm⟩ : ∃ m, (Γ.shape K (n + 1)).length = m + 1 := ⟨(Γ.shape K (n + 1)).length - 1, by omega⟩
    rw [hm, List.range_succ_eq_map, List.filter_cons_of_pos (by rw [hsh0]; rfl)]; rfl
  rw [hix] at h₀ h₂
  have hplc : ρ.plc Γ K ⟨n + 1, 0, false⟩ = some r := Naming.plc_some.2 ⟨rfl, hpos, r, hb, rfl⟩
  have hu : st.S.flat.Usable r := by
    obtain ⟨r', e, hu⟩ := (hp.roles.live (Naming.plc_store hplc)).1 h₀; rw [hplc] at e; cases e; exact hu
  have hra : (⟨n + 1, 0, false⟩ : Ref) ∈ auths Γ K G := by
    obtain ⟨d, u, hd', hu'⟩ := mem_unitSites.1 (shape_unit hpos)
    obtain ⟨g₁, g₂, g₃, -⟩ := unit_site (Γ := Γ) (K := K) (n := n) (u := u) (by rw [hd']; exact hu')
    refine mem_auths.2 ⟨List.mem_map.2 ⟨0, List.mem_range.2 ?_, rfl⟩, by simp only; omega⟩
    rw [g₃, ← g₂]
    unfold Decls.rootsOf
    exact List.length_pos_of_mem (List.mem_filter.2 ⟨List.mem_range.2 hpos, by rw [hsh0]; rfl⟩)
  rw [grounds, Query.true_and, Query.true_all] at h₂
  obtain ⟨k, hk, hx⟩ := exer_sound hp.names hp.roles hp.origins hra h₂.1
  have e := ha k hk; subst e
  have hg := grounds_sound hp.names hp.roles hp.origins hk hplc h₂.1 h₂.2
  have hact : st.S.flat.Active k := by cases hx with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
  have hfa := hp.falls_unit hb
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hp.endable hfa hk hact hall
  have hfall := fallen_free hp (j := r)
  have husS : ∀ q, (freeS st.S.flat r).Usable q ↔ (freeEff st.S.flat r).Usable q := fun q => (EndFree.cleanup_usable _ q).symm
  have hafter : ∀ {q}, (freeS st.S.flat r).Usable q ↔ st.S.flat.Usable q ∧ ¬ FreedPlace st.S.P r q := fun {q} => by
    rw [husS, hfall.usable]; simp only [true_or, and_true]; rfl
  obtain ⟨h₄, h₅⟩ := hf (Query.true_when.1 h₁) r k
  have hown : OwnedRoot st.S.flat r := by
    obtain ⟨-, -, o, g⟩ := hp.names.unit _ _ hb
    obtain ⟨pl, g₁, g₂⟩ := g 0 hpos
    rw [Nat.add_zero] at g₁
    unfold OwnedRoot; rw [g₁]
    refine ⟨?_, by rw [g₂]; rfl⟩
    unfold parentOf at hpar0; rw [g₁] at hpar0; exact hpar0
  have hdis : ∀ {q}, st.S.flat.Usable q → FreedPlace st.S.P r q → Θ.EndAdmissible ⟨0, st⟩ (partAt st q) (.free r) := fun h₁ h₂ =>
    hp.discharged hfa hd h₃ h₁ h₂
  have hending : ∀ {l}, FreedLeaf st.S.flat r l → isLeaf st.S.P l ∧ st.S.flat.Usable l ∧ FreedPlace st.S.P r l := by
    rintro l (hl | ⟨g₁, g₂, g₃⟩)
    · obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 hl
      exact ⟨g₂, usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) g₃ hu, .inl g₃⟩
    · exact ⟨g₁, g₂, Classical.byContradiction fun hn => g₃ (hafter.2 ⟨g₂, hn⟩)⟩
  have hpre : FreePre Θ.ks.toK st.S.flat r k := by
    refine ⟨hown, h₄, h₅, Grounds.right hg, ⟨k, hg.1, hg, fun m _ => ?_⟩, fun x _ m _ => Rep.kept hfall e₂ x m, fun q _ hq x hx => ?_, fun l _ hl => ?_⟩
    · cases hy : st.S.flat.A[m]? with
      | none => exact .inr (by unfold FreeAccessOK; rw [hy]; trivial)
      | some y =>
        by_cases hc : RightChain st.S.flat k m
        · exact .inl hc
        · refine .inr ?_
          unfold FreeAccessOK; rw [hy]
          rintro ya hoy ⟨l, hl, hel⟩
          obtain ⟨h, hh, hf⟩ := (e₁ m y hy ya hoy ⟨l, hl, (hending hel).2.2⟩).resolve_left hc
          rw [hh]; exact .inr fun hl => (hafter.1 hl).2 hf
    · obtain ⟨hqu, hnf⟩ := hafter.1 hq
      obtain ⟨y, hy, ya⟩ := hp.i3 q hqu x hx
      obtain ⟨g₁, -⟩ := e₃ q hqu hnf x hx y hy
      unfold FreeAnchorOK; rw [hy]
      rw [not_or] at g₁
      refine ⟨fun h => g₁.2 ⟨rfl, h⟩, fun hh => ?_, ?_⟩
      · cases hh' : y.holder with
        | frame f => rw [hh'] at hh; exact hh
        | place z => rw [hh'] at hh; exact g₁.1 ⟨z, hh', .inl hh⟩
      · have hl := hp.wf.holders _ _ hy ya
        cases hh' : y.holder with
        | frame f => rw [hh'] at hl; exact hl
        | place z => rw [hh'] at hl; exact hafter.2 ⟨hl, fun hf => g₁.1 ⟨z, hh', hf⟩⟩
    · obtain ⟨g₁, g₂, g₃⟩ := hending hl; exact e₄ l g₂ g₁ g₃
  have hk' : KPre 0 (.free r k : Demand Θ) st := by show FreePre _ (st.S.view 0) r k; rw [hp.solo.view]; exact hpre
  refine ⟨⟨hk', encap_of_no_entry hp.lib hk', fun q hq hen => ?_⟩, hu, fun l g₁ g₂ g₃ => (e₄ l g₁ g₂ g₃).1⟩
  rcases hen with hen | ⟨g₁, g₂⟩
  · exact hdis (usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hen hu) (.inl hen)
  · refine hdis g₁ (Classical.byContradiction fun hn => g₂ ?_)
    have : (st.S.set (freeEff (st.S.view 0) r)).flat.Usable q ↔ _ := free_usable hp.solo.live
    refine this.2 ⟨by rw [hp.solo.view]; exact g₁, hn⟩

/-! ## O4 (S1 §63) -/

omit hp in
theorem Names.kids {s : S3} (hn : Names Γ K Θ G ρ s) {p : Ref} {i : Nat} (h : ρ.plc Γ K p = some i) :
    (Access.kids s.P i).length = (Γ.kids K p).length := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 h
  rw [(hn.laid _ _ hb).kids_eq rfl h₂, List.length_map]

omit hp in
/-- A named corresponding place is a corresponding place. -/
theorem Names.corr_some {s : S3} (hn : Names Γ K Θ G ρ s) {p p' h h' : Ref} {j j' r : Nat} (hp : ρ.plc Γ K p = some j) (hp' : ρ.plc Γ K p' = some j')
    (hh : ρ.plc Γ K h = some r) (hpart : Γ.Part K h p) (hc : Γ.corr K p p' h = some h') :
    ∃ q, ρ.plc Γ K h' = some q ∧ Access.corr s.P j j' r = some q := by
  obtain ⟨h₁, h₂, b, hb, rfl⟩ := Naming.plc_some.1 hp
  obtain ⟨h₁', h₂', c, hc', rfl⟩ := Naming.plc_some.1 hp'
  obtain ⟨g₁, g₂, d, hd, rfl⟩ := Naming.plc_some.1 hh
  have hs : p.site = h.site := by have := (Decls.above_eq hpart).2; rw [this]
  rw [← hs, hb] at hd; cases hd
  obtain ⟨e₁, e₂⟩ := (hn.laid _ _ hb).corr_eq (hn.laid _ _ hc') rfl h₂ rfl h₂' _ h (Nat.lt_succ_self _) hs.symm (g₁.trans h₁.symm) (hs ▸ g₂)
  obtain ⟨k₁, k₂, k₃⟩ := e₂ h' hc
  exact ⟨c + h'.ix, Naming.plc_some.2 ⟨k₂.trans h₁', k₁ ▸ k₃, c, k₁ ▸ hc', rfl⟩, by rw [e₁, hc]; rfl⟩

omit hp in
/-- A place that no part of the source owns stays usable. -/
theorem transfer_spares {s : S3} {src dst q : Nat} (h : s.Usable q) (hn : ¬ OwnedIn s.P src q) : (transferEff s src dst).Usable q := by
  induction h with
  | @frame q f pl hpl hd ho hf => exact .frame (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn]) hd ho hf
  | @place q o pl hpl hd ho _ ih =>
    have hno : ¬ partOf s.P o src := fun h => hn (.direct hpl ho h)
    exact .place (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, hno]) hd ho (ih fun h => hn (.step hpl ho h))

omit hp in
theorem SameSkel.origins {s s' : S3} (h : SameSkel s s') (ho : Origins s) : Origins s' := by
  refine ⟨fun b y a hb hoy => ?_, h.i2 ho.act⟩
  obtain ⟨y₀, hy₀, e⟩ := h.get hb
  simp only [skel, Prod.mk.injEq] at e
  exact ho.lt b y₀ a hy₀ (e.2.1 ▸ hoy)

omit hp in
/-- An operation that keeps the contexts and the next frame keeps the only context. -/
theorem Solo.set {S : SC} (h : Solo S) (s' : S3) : Solo (S.set s') := ⟨h.live, h.short, h.alone⟩

omit hp in
theorem framesC_set {S : SC} (h : FramesC S) {s' : S3} (hn : s'.nF = S.nF) : FramesC (S.set s') :=
  ⟨h.initial, h.nonempty, h.nodup, fun f hf => by show f < s'.nF; rw [hn]; exact h.bound f hf, h.rooted, h.parent⟩

/-- An O4 leaves the holders of the active authorities live. -/
theorem transfer_holders {j j' : Nat} (hu : ∀ {q}, (transferEff st.S.flat j j').Usable q ↔ st.S.flat.Usable q) (hu' : st.S.flat.Usable j')
    (hsh : SameShape st.S.flat.P j j') : ∀ (a : Nat) (y : Authority), (transferEff st.S.flat j j').A[a]? = some y → y.active = true →
      HolderLive (transferEff st.S.flat j j') y.holder := by
  intro a y hy ya
  rw [transfer_A_get] at hy
  obtain ⟨y₀, h₀, rfl⟩ := Option.map_eq_some_iff.1 hy
  have ya₀ : y₀.active = true := by split at ya <;> exact ya
  have hl := hp.wf.holders _ _ h₀ ya₀
  split
  · rename_i hh
    cases hx : y₀.holder with
    | frame f => rw [hx] at hh; exact hh.elim
    | place r =>
      rw [hx] at hh
      have hs := hsh.1 r (List.mem_range.2 hh.1) hh
      simp only [mvTo]
      cases hc : Access.corr st.S.flat.P j j' r with
      | none => rw [hc] at hs; exact hs.elim
      | some q =>
        exact hu.2 (usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) (corr_partOf hp.wf hu'.lt _ _ _ (Nat.lt_succ_self _) hc) hu')
  · cases hx : y₀.holder with
    | frame f => rw [hx] at hl; exact hl
    | place r => rw [hx] at hl; exact hu.2 hl

include he in
/-- **O4** (S1 §63; B3.9.1). -/
theorem ready_transfer {X : Type} {i : Nat} {o d : Opd} (h : ∀ c ∈ demands Γ K G i (.transfer o d : Head Θ X), c.2.True t) :
    ∃ r, (Head.transfer o d : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j a' p' i₂ j', r = .transfer i₁ j i₂ j' ∧
      Resolves Γ K ρ env t o a p i₁ j ∧ Resolves Γ K ρ env t d a' p' i₂ j' ∧ (∀ l ∈ region st.S j ++ region st.S j', Ordinary Θ l) ∧
      Tracks Γ K Θ G ρ (transferEff st.S.flat j j') ((transferring Γ K G o d).tick t) := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨⟨h₀, h₀'⟩, hsh, hty, hus, hin, hni, hdesc, hpin, -, hao, hah, hself, hst, -⟩ := h
  obtain ⟨a, p, i₁, j, hr, hu, hg⟩ := hp.modifying he h₀
  obtain ⟨a', p', i₂, j', hr', hu', hg'⟩ := hp.modifying he h₀'
  rw [hr.forPlace, hr'.forPlace, Query.true_when] at hsh hty
  rw [hr.forPlace, hr'.forPlace, Query.true_not, gone_parts hp.names hp.roles hp.wf hr.plc hr'.plc hu', not_or] at hus
  rw [hr.leafAll] at hin
  rw [hr'.leafAll] at hni
  obtain ⟨hsh₁, hsh₂, hsh₃⟩ := hsh
  simp only [List.all_eq_true, Option.any_eq_true, List.any_eq_true, decide_eq_true_eq] at hsh₁ hsh₂ hsh₃
  have hps := Naming.plc_store hr.plc
  have hmem : ∀ {h q : Ref} {r}, ρ.plc Γ K h = some r → Γ.Part K h q → h ∈ Γ.parts K q := fun h₁ h₂ => by
    have := Naming.plc_some.1 h₁
    refine Decls.parts_mem.2 ⟨?_, h₂⟩
    have e : _ = _ := (Decls.above_eq h₂).2
    rw [show _ = _ from congrArg Ref.site e]; exact this.2.1
  have hsame : SameShape st.S.flat.P j j' := by
    refine ⟨fun r _ hr₀ => ?_, fun z _ hz => ?_⟩
    · obtain ⟨h, h₁, h₂⟩ := hp.names.part_of hr.plc hr₀
      obtain ⟨h', h₃, h₄⟩ := hsh₁ h (hmem h₁ h₂)
      obtain ⟨q, h₅, h₆⟩ := hp.names.corr_some hr.plc hr'.plc h₁ h₂ h₃
      rw [h₆]
      show (Access.kids _ q).length = (Access.kids _ r).length
      rw [hp.names.kids h₅, hp.names.kids h₁]; exact h₄
    · obtain ⟨h', h₁, h₂⟩ := hp.names.part_of hr'.plc hz
      obtain ⟨h, h₃, h₄⟩ := hsh₂ h' (hmem h₁ h₂)
      have hpt := (Decls.parts_mem.1 h₃).2
      obtain ⟨r, h₅⟩ : ∃ r, ρ.plc Γ K h = some r := by
        obtain ⟨g₁, g₂, b, hb, -⟩ := Naming.plc_some.1 hr.plc
        have hs := (Decls.above_eq hpt).2
        exact ⟨b + h.ix, Naming.plc_some.2 ⟨(congrArg Ref.old hs).symm.trans g₁, by rw [← congrArg Ref.site hs]; exact (Decls.parts_mem.1 h₃).1, b,
          by rw [← congrArg Ref.site hs]; exact hb, rfl⟩⟩
      have h₆ := (hp.names.corr hr.plc hr'.plc h₅ hpt).2 ⟨h', h₄, h₁⟩
      have h₇ := (hp.names.part' h₅ hr.plc).2 hpt
      exact ⟨r, List.mem_range.2 h₇.1, h₇, h₆⟩
  have hdis : ¬ overlap st.S.flat.P j j' := by
    rintro ⟨l, hl, hl'⟩
    obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
    obtain ⟨q', hq', hql'⟩ := (hp.names.footprint hr'.plc).1 hl'
    cases hp.names.plcInj hql hql'
    exact hsh₃ q (hmem hql (Decls.leaves_mem.1 hq).2.1) (hmem hql (Decls.leaves_mem.1 hq').2.1)
  have haf : (transferEff st.S.flat j j').Usable j' := transfer_spares hu' hus.2
  have htr := follows_transfer hp hr hr' hu hu' hsame hdis haf
  have hT : ∀ q, (onPlace d q).True ((transferring Γ K G o d).tick t) ↔ (onPlace d q).True t := by
    intro q
    unfold onPlace
    cases compOf d with
    | none => exact Iff.rfl
    | some c =>
      simp only [Option.elim_some, Query.true_fact, Eff.tick_gains]
      refine ⟨fun h => h.elim (·.1) fun h => ?_, fun h => .inl ⟨h, Query.true_tt⟩⟩
      simp [transferring] at h
  have hu₁ : ∀ {q}, (transferEff st.S.flat j j').Usable q ↔ st.S.flat.Usable q := ⟨transfer_usable_back hp.wf hu, transfer_usable_fwd hp.wf haf⟩
  have hdead : ∀ m r, partOf (transferEff st.S.flat j j').P m r → (transferEff st.S.flat j j').dead m = (transferEff st.S.flat j j').dead r :=
    fun m r hm => hp.wf.deadOf ((transfer_partOf _ _ _ _ _).1 hm)
  have hor := SameSkel.origins (transfer_skel st.S.flat j j') hp.origins
  have hhl := transfer_holders hp hu₁ hu' hsame
  have hflat : (transferEffC st.S 0 j j').flat = transferEff st.S.flat j j' := by unfold transferEffC; rw [hp.solo.view]; rfl
  have hsolo : Solo (transferEffC st.S 0 j j') := hp.solo.set _
  have hfrm : FramesC (transferEffC st.S 0 j j') := framesC_set hp.framesC rfl
  -- the anchors in the resulting state
  have hanc : ∀ {x q : Ref} {m n : Nat}, ρ.aut x = some n → ρ.plc Γ K q = some m → st.S.flat.Usable m →
      (anchorOK Γ K G x q).True ((transferring Γ K G o d).tick t) → EffAnchorOKC (transferEffC st.S 0 j j') n ((transferEffC st.S 0 j j').flat.pframe m) := by
    intro x q m n hx hq hm hok
    obtain ⟨n', z, e₁, e₂, e₃, e₄, e₅⟩ := anchor_sound htr.names htr.roles hdead hor hhl (hp.names.autIn _ _ hx).1 hq (hu₁.2 hm) hok
    rw [hx] at e₁; cases e₁
    exact hsolo.anchor hfrm (by rw [hflat]; exact e₃) (by rw [hflat]; exact hhl _ _ e₃ e₄) (by rw [hflat]; exact hu₁.2 hm) (by rw [hflat]; exact e₅)
  have hinit : ∀ {q : Ref} {x : InitSt} {r : Nat}, ρ.plc Γ K q = some r → t (.ini q x) = true → st.S.I r = x := fun hq h => by
    obtain ⟨r', e, -, -, h⟩ := (hp.roles.ini (Naming.plc_store hq)).1 h; rw [hq] at e; cases e; exact h
  have hact : st.S.flat.Active i₁ := by have := hg.2.1; cases this with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
  have hpre : TransferPreC Θ.ks.toK st.S 0 j j' := by
    have hv := hp.solo.view
    refine ⟨by rw [hv]; exact hu, by rw [hv]; exact hu', by rw [hv]; exact Grounds.right hg, by rw [hv]; exact Grounds.right hg', by rw [hv]; exact hsame,
      fun l hl => ?_, fun l hl => ?_, by rw [hv]; exact hdis, ⟨i₁, ?_, ?_, fun m _ hm => ?_⟩, fun l hl => ?_, fun x hx => ?_, fun q hq x hx => ?_,
      fun x _ hx q _ hq => ?_, ?_, by rw [hv]; exact haf⟩
    · rw [hv] at hl ⊢
      obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
      exact hinit hql (Query.true_fact.1 (hin q hq))
    · rw [hv] at hl ⊢
      obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr'.plc).1 hl
      have := hni q hq
      rw [Query.true_not, Query.true_fact] at this
      exact fun e => this ((hp.roles.ini (Naming.plc_store hql)).2 ⟨l, hql, (mem_footprint.1 hl).2.1,
        usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hl).2.2 hu', e⟩)
    · rw [hv]; exact hg.1
    · rw [hv]; exact hg
    · rw [hv] at hm ⊢
      unfold ActiveDerivedOutside at hm
      cases hy : st.S.flat.A[m]? with
      | none => rw [hy] at hm; exact hm.elim
      | some y =>
        rw [hy] at hm
        obtain ⟨ya, hoy, hnh, l, hly, hl⟩ := hm
        obtain ⟨c, hc⟩ := hp.names.auts m ⟨y, hy, ya⟩
        have hca := (hp.names.autIn _ _ hc).1
        obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
        rw [hr.forPlace, hr.forRight hp.names] at hdesc
        have := Query.true_all.1 hdesc c hca
        simp only [Query.true_imp, Query.true_and, Query.true_or, Query.true_fact, Query.true_ex] at this
        rcases this ⟨⟨(hp.roles.act hca).2 ⟨m, hc, y, hy, ya⟩, (derived_iff hp.names hp.roles hp.origins hc hy ya).2 hoy⟩, q, hq,
          (hp.roles.foot hca (Naming.plc_store hql)).2 ⟨m, y, l, hc, hy, ya, hql, hly⟩⟩ with this | ⟨q', hq', this⟩
        · exact (chain_iff hp.names hp.roles hp.origins hr.aut hact hc).1 this
        · exfalso
          obtain ⟨g₁, g₂⟩ := Decls.parts_mem.1 hq'
          have hs := (Decls.above_eq g₂).2
          have hst : q' ∈ store Γ K := by
            obtain ⟨k₁, k₂, k₃⟩ := mem_store.1 hps
            have e : q'.site = p.site := (congrArg Ref.site hs).symm
            exact mem_store.2 ⟨e ▸ k₁, e ▸ g₁, (congrArg Ref.old hs).symm.trans k₃⟩
          obtain ⟨m', y', r, k₁, k₂, -, k₃, k₄⟩ := (hp.roles.held hca hst).1 this
          rw [hc] at k₁; cases k₁; rw [hy] at k₂; cases k₂
          exact hnh (by rw [k₄]; exact (hp.names.part' k₃ hr.plc).2 g₂)
    · rw [hv] at hl ⊢
      obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
      rw [hr.forPlace] at hpin
      have := Query.true_all.1 hpin q hq
      simp only [Query.true_and, Query.true_when, Query.true_all, Query.true_not, Query.true_fact] at this
      refine ⟨(hp.names.kinds _ _ hql).fixed this.1, Bool.eq_false_iff.2 fun hpn => ?_⟩
      obtain ⟨n, z, hz, za, hlz⟩ := S3.pin_iff.1 hpn
      obtain ⟨⟨m, hm⟩, hle, -⟩ := hp.names.pins n z hz za
      rw [hle] at hlz
      obtain ⟨q', k₁, k₂⟩ := (hp.names.part hql).1 (mem_footprint.1 hlz).2.2
      exact this.2 m (hp.names.pinIn _ _ hm).1 q' k₁ ((hp.roles.pinned (hp.names.pinIn _ _ hm).1 (Naming.plc_store k₂)).2 ⟨n, z, _, hm, hz, za, k₂, rfl⟩)
    · rw [hv] at hx ⊢
      simp only [movedDeps, List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
      obtain ⟨q, ⟨-, hq⟩, hx⟩ := hx
      refine hp.i3 q ?_ x hx
      rcases hq with hq | ⟨-, hq⟩
      · exact usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hq hu
      · exact hq
    · rw [hflat] at hq
      have hx : x ∈ (transferEffC st.S 0 j j').flat.D q := hx
      rw [hflat] at hx
      have hq₀ := hu₁.1 hq
      obtain ⟨c, hc⟩ := hp.names.plcs q hq₀
      have hxa : st.S.flat.Active x := by
        have hx : x ∈ (if partOf st.S.flat.P q j then [] else st.S.flat.D q ++ movedTo st.S.flat j j' q) := hx
        split at hx
        · cases hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact hp.i3 q hq₀ x hx
          · simp only [movedTo, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hx
            obtain ⟨r, ⟨-, hrj, -⟩, hx⟩ := hx
            exact hp.i3 r (usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hrj hu) x hx
      obtain ⟨b, hb⟩ := hp.names.auts x hxa
      have hba := (hp.names.autIn _ _ hb).1
      have hcs := Naming.plc_store hc
      have hao := Query.true_subst.1 hao
      have := Query.true_all.1 (Query.true_all.1 hao c hcs) b hba
      rw [Query.true_imp, Query.true_and, Query.true_fact, Query.true_fact, htr.roles.live hcs, htr.roles.dep hcs hba] at this
      exact hanc hb hc hq₀ (this ⟨⟨q, hc, hq⟩, q, x, hc, hq, hb, hx⟩)
    · rw [hv] at hx hq ⊢
      cases hy' : (transferEff st.S.flat j j').A[x]? with
      | none => trivial
      | some y' =>
        intro ya' hh'
        rw [transfer_A_get] at hy'
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
        have ya : y.active = true := by split at ya' <;> exact ya'
        obtain ⟨b, hb⟩ := hp.names.auts x ⟨y, hy, ya⟩
        have hba := (hp.names.autIn _ _ hb).1
        have hq₀ := hu₁.1 hq
        obtain ⟨c, hc⟩ := hp.names.plcs q hq₀
        have hcs := Naming.plc_store hc
        unfold AnchorMoves at hx; rw [hy] at hx
        have hx : HolderMoves st.S.flat j y.holder := hx
        rw [hr.forPlace] at hah
        have := Query.true_all.1 hah b hba
        rw [Query.true_imp, Query.true_ex] at this
        have h₁ := this (by
          cases hh : y.holder with
          | frame f => rw [hh] at hx; exact hx.elim
          | place z =>
            rw [hh] at hx
            have hl := hp.wf.holders _ _ hy ya
            rw [hh] at hl
            obtain ⟨e, he⟩ := hp.names.plcs z hl
            refine ⟨e, Naming.plc_store he, ?_⟩
            rw [Query.true_and, Query.true_fact, hp.roles.held hba (Naming.plc_store he)]
            exact ⟨⟨x, y, z, hb, hy, ya, he, hh⟩, (gone_parts hp.names hp.roles hp.wf hr.plc he hl).2 hx⟩)
        have h₁ := Query.true_all.1 (Query.true_subst.1 h₁) c hcs
        rw [Query.true_imp, Query.true_fact, htr.roles.held hba hcs] at h₁
        have h₂ := hanc hb hc hq₀ (h₁ ⟨x, _, q, hb, by rw [transfer_A_get, hy]; rfl, ya', hc, hh'⟩)
        rw [hflat] at h₂; exact h₂
    · rw [hv]
      intro x _ hx hsl
      unfold SelfLock at hsl
      cases hy' : (transferEff st.S.flat j j').A[x]? with
      | none => rw [hy'] at hsl; exact hsl.elim
      | some y' =>
        rw [hy'] at hsl
        obtain ⟨ya', l, hly, hll⟩ := hsl
        rw [transfer_A_get] at hy'
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
        rw [hy] at hx
        have hx : heldIn st.S.flat.P j y.holder := hx
        have ya : y.active = true := by split at ya' <;> exact ya'
        obtain ⟨b, hb⟩ := hp.names.auts x ⟨y, hy, ya⟩
        have hba := (hp.names.autIn _ _ hb).1
        cases hh : y.holder with
        | frame f => rw [hh] at hx; exact hx
        | place z =>
          rw [hh] at hx
          have hz := hsame.1 z (List.mem_range.2 hx.1) hx
          cases hcz : Access.corr st.S.flat.P j j' z with
          | none => rw [hcz] at hz; exact hz
          | some q =>
            have hqj := corr_partOf hp.wf hu'.lt _ _ _ (Nat.lt_succ_self _) hcz
            obtain ⟨c, hc, hcp⟩ := hp.names.part_of hr'.plc hqj
            have hcs := Naming.plc_store hc
            have hheq : (if heldIn st.S.flat.P j y.holder then { y with holder := mvTo st.S.flat.P j j' y.holder } else y).holder = .place q := by
              rw [ite_eq_left (by rw [hh]; exact hx), hh]; simp [mvTo, hcz]
            have hself := Query.true_subst.1 hself
            simp only [forPlace, Query.true_all, Query.true_imp, hT, hr'.place, Query.true_fact, Query.true_not] at hself
            have h₁ := hself p' (Naming.plc_store hr'.plc) rfl c (hmem hc hcp) b hba ((htr.roles.held hba hcs).2
              ⟨x, _, q, hb, by rw [transfer_A_get, hy]; rfl, ya', hc, hheq⟩)
            rw [hheq] at hll
            have hll : l ∈ footprint (transferEff st.S.flat j j').P q := hll
            obtain ⟨e, he₁, he₂⟩ := (htr.names.footprint hc).1 hll
            exact h₁ e he₁ ((htr.roles.foot hba (Naming.plc_store he₂)).2 ⟨x, _, l, hb, by rw [transfer_A_get, hy]; rfl, ya', he₂, hly⟩)
  have hk : KPre 0 (.transfer i₁ j i₂ j' : Demand Θ) st := hpre
  rw [Query.true_and, hr.leafAll, hr'.leafAll] at hst
  have hord : ∀ l ∈ region st.S j ++ region st.S j', Ordinary Θ l := by
    intro l hl
    have key : ∀ {q r}, q ∈ Γ.leaves K r → ρ.plc Γ K q = some l → (∀ l ∈ Γ.leaves K r, (Query.when (G.atomic (kindOf Γ K l) = false)).True t) → Ordinary Θ l := by
      intro q r hq hql hs
      have hkd := hp.names.kinds _ _ hql
      refine ⟨fun ha => ?_, hkd.plain⟩
      have := Query.true_when.1 (hs q hq)
      rw [hkd.atomic.2 ha] at this; cases this
    rcases List.mem_append.1 hl with hl | hl
    · obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl; exact key hq hql hst.1
    · obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr'.plc).1 hl; exact key hq hql hst.2
  refine ⟨.transfer i₁ j i₂ j', by simp [Head.request, hr.eval, hr'.eval], ⟨hk, encap_of_no_entry hp.lib hk, ?_, hp.no_protocol hr.plc,
    hp.no_protocol hr'.plc⟩, a, p, i₁, j, a', p', i₂, j', rfl, hr, hr', hord, htr⟩
  intro l hl
  obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
  have hqp := (Decls.leaves_mem.1 hq).2.1
  have hq' := List.all_eq_true.1 hty q hq
  cases hc : Access.corr st.S.P j j' l with
  | none => trivial
  | some l' =>
    obtain ⟨q', k₁, k₂⟩ := (hp.names.corr hr.plc hr'.plc hql hqp).1 hc
    have hl' : l' ∈ region st.S j' := by
      have hpt := corr_partOf (s := st.S.flat) hp.wf hu'.lt _ _ _ (Nat.lt_succ_self _) hc
      refine mem_footprint.2 ⟨hpt.1, ?_, hpt⟩
      have := hsh₁ q (hmem hql hqp)
      obtain ⟨q'', k₃, k₄⟩ := this
      rw [k₁] at k₃; cases k₃
      have h₀ := (Decls.leaves_mem.1 hq).2.2
      refine (hp.names.leaf k₂).2 ?_
      rw [List.isEmpty_iff_length_eq_zero] at h₀ ⊢
      omega
    refine ⟨iff_of_false (fun h => h (hord l (List.mem_append_left _ hl))) (fun h => h (hord l' (List.mem_append_right _ hl'))), ?_⟩
    rw [← (hp.names.kinds _ _ hql).ty, ← (hp.names.kinds _ _ k₂).ty]
    have := hq' ; rw [k₁] at this
    simpa using this

/-! ## O8 (S1 §65) -/

include he in
/-- **O8** (S1 §65; B3.9.1), in the state after its effect for the last clauses. -/
theorem ready_install {X : Type} {i : Nat} {y d : Opd} (hs : ∀ l a, G.stores (Θ.ty l) = true → Θ.Valid l (Θ.repr a))
    (h : ∀ c ∈ demands Γ K G i (.install y d : Head Θ X), c.2.True t) :
    ∃ r, (Head.install y d : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j b k, r = .install k i₁ j ∧
      Resolves Γ K ρ env t d a p i₁ j ∧ ρ.aut b = some k ∧ (∀ a', (onRight y a').True t ↔ a' = b) ∧ Ordinary Θ j ∧
      (Γ.kids K p).isEmpty = true ∧ st.S.flat.Usable j ∧
      ∀ x, Tracks Γ K Θ G ρ (storeEff st.S.flat k j) ((headEff Γ K G i (.install y d : Head Θ X) x).tick t) := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := h
  obtain ⟨a, p, i₁, j, hr, hu, hg⟩ := hp.modifying he h₀
  obtain ⟨b, k, q, hb, hbk, hy⟩ := hp.right_of he h₁
  have hps := Naming.plc_store hr.plc
  have hba := (hp.names.autIn _ _ hbk).1
  rw [forRight_of hp hbk hy, Query.true_and, Query.true_fact, hp.roles.framed hba] at h₂
  obtain ⟨⟨k', z, e, hz, za, hh⟩, hder⟩ := h₂
  rw [hbk] at e; cases e
  have hoz := (derived_iff hp.names hp.roles hp.origins hbk hz za).1 hder
  rw [hr.forPlace, Query.true_when] at h₃
  obtain ⟨hlf, hna, hstr⟩ := h₃
  rw [hr.forPlace] at h₄
  rw [forRight_of hp hbk hy] at h₅ h₆
  rw [hr.forPlace] at h₆
  obtain ⟨k', e, hact, hanc⟩ := hp.anchor hba hr.plc hu h₆
  rw [hbk] at e; cases e
  have htr : ∀ x, Tracks Γ K Θ G ρ (storeEff st.S.flat k j) ((headEff Γ K G i (.install y d : Head Θ X) x).tick t) := fun x =>
    follows_install hp hr hu hlf hbk hact hy
  have ht := htr none
  have hleaf := (hp.names.leaf hr.plc).2 hlf
  have hkd := hp.names.kinds _ _ hr.plc
  -- the state after the effect
  have hsk : SameSkel st.S.flat (storeEff st.S.flat k j) := by
    unfold storeEff
    split
    · rename_i z' hz'
      refine ⟨by simp, fun m => ?_⟩
      simp only [List.getElem?_set]
      split
      · rename_i e; subst e; simp only [lt_of_getElem? hz', ite_true, hz']; rfl
      · rfl
    · exact ⟨rfl, fun _ => rfl⟩
  have hPF : (storeEff st.S.flat k j).P = st.S.flat.P ∧ (storeEff st.S.flat k j).F = st.S.flat.F ∧ (storeEff st.S.flat k j).dead = st.S.flat.dead ∧
      (storeEff st.S.flat k j).nF = st.S.flat.nF := by unfold storeEff; split <;> exact ⟨rfl, rfl, rfl, rfl⟩
  have hu₁ : ∀ {q}, (storeEff st.S.flat k j).Usable q ↔ st.S.flat.Usable q := fun {q} => S3.Usable.congr hPF.1 hPF.2.1 hPF.2.2.1
  have hdead : ∀ m r, partOf (storeEff st.S.flat k j).P m r → (storeEff st.S.flat k j).dead m = (storeEff st.S.flat k j).dead r := by
    rw [hPF.1, hPF.2.2.1]; exact fun m r hm => hp.wf.deadOf hm
  have hor := SameSkel.origins hsk hp.origins
  have hhl : ∀ (c : Nat) (w : Authority), (storeEff st.S.flat k j).A[c]? = some w → w.active = true → HolderLive (storeEff st.S.flat k j) w.holder := by
    intro c w hw wa
    have hA : (storeEff st.S.flat k j).A = st.S.flat.A.set k { z with holder := .place j } := by
      unfold storeEff; split
      · rename_i z' hz'; rw [hz] at hz'; cases hz'; rfl
      · rename_i hz'; rw [hz] at hz'; cases hz'
    rw [hA, List.getElem?_set] at hw
    split at hw
    · split at hw
      · cases hw; exact hu₁.2 hu
      · cases hw
    · have := hp.wf.holders _ _ hw wa
      cases hx : w.holder with
      | frame f => rw [hx] at this; show f ∈ _; rw [hPF.2.1]; exact this
      | place r => rw [hx] at this; exact hu₁.2 this
  have hflat : (storeEffC st.S 0 k j).flat = storeEff st.S.flat k j := by
    unfold storeEffC; rw [hp.solo.view]
    unfold storeEff; split <;> rfl
  have hsolo : Solo (storeEffC st.S 0 k j) := hp.solo.set _
  have hfrm : FramesC (storeEffC st.S 0 k j) := framesC_set hp.framesC (by rw [hp.solo.view]; exact hPF.2.2.2)
  have hT : ∀ f, f.key ≠ none → ((headEff Γ K G i (.install y d : Head Θ X) none).tick t f = true ↔ t f = true) := by
    intro f hf
    rw [Eff.tick_gains]
    constructor
    · rintro (h | h)
      · exact h.1
      · obtain ⟨g, hg, rfl, -⟩ := h
        exfalso
        simp only [headEff, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
        obtain (⟨_, -, ⟨_, -, rfl | rfl⟩ | ⟨_, -, rfl⟩⟩ | ⟨_, -, rfl | rfl⟩) := hg <;> exact hf rfl
    · intro h
      refine .inl ⟨h, ?_⟩
      cases f <;> first | exact absurd rfl hf | exact Query.true_tt
  have hTp : ∀ q, (onPlace d q).True ((headEff Γ K G i (.install y d : Head Θ X) none).tick t) ↔ q = p := fun q => by
    rw [← hr.place]; unfold onPlace
    cases compOf d with
    | none => exact Iff.rfl
    | some c => exact hT _ nofun
  have hTr : ∀ c, (onRight d c).True ((headEff Γ K G i (.install y d : Head Θ X) none).tick t) ↔ c = a := fun c => by
    rw [← hr.right]; unfold onRight
    cases compOf d with
    | none => exact Iff.rfl
    | some c => exact hT _ nofun
  have hv := hp.solo.view
  have hpre : StorePreC st.S 0 k j := by
    refine ⟨?_, by rw [hv]; exact hu, by rw [hv]; exact hleaf, by rw [hv]; exact Grounds.right hg, fun m _ => ?_, fun l hl => ?_, by rw [hv]; exact hanc,
      ?_, fun q hq x w hw wa hh' => ?_⟩
    · rw [hv, hz]; exact ⟨za, hoz, hh⟩
    · rw [hv]
      cases hw : st.S.flat.A[m]? with
      | none => trivial
      | some w =>
        intro wa hwh
        obtain ⟨c, hc⟩ := hp.names.auts m ⟨w, hw, wa⟩
        have hca := (hp.names.autIn _ _ hc).1
        have := Query.true_all.1 h₄ c hca
        rw [Query.true_not, Query.true_fact, hp.roles.held hca hps] at this
        exact this ⟨m, w, j, hc, hw, wa, hr.plc, hwh⟩
    · rw [hv] at hl ⊢
      simp only [S3.afp, hz] at hl
      have hul := (hp.covered_usable hz za hl).1
      obtain ⟨q', hq'⟩ := hp.names.plcs l hul
      have hqs := Naming.plc_store hq'
      have := Query.true_all.1 h₅ q' hqs
      rw [Query.true_imp, Query.true_fact, hr.forPlace, Query.true_not, gone_parts hp.names hp.roles hp.wf hr.plc hq' hul, hp.roles.foot hba hqs] at this
      have := not_or.1 (this ⟨k, z, l, hbk, hz, za, hq', hl⟩)
      refine ⟨fun h => this.1 (mem_footprint.1 h).2.2, fun q _ ho h => this.2 ?_⟩
      obtain ⟨p₁, p₂, e₁, e₂, e₃⟩ := hp.wf.ownerOf (mem_footprint.1 h).2.2
      exact EndFree.ownedIn_of_owner e₂ e₁ e₃ ho
    · rw [hv]
      have h₇ := Query.true_subst.1 h₇
      simp only [forRight, forPlace, Query.true_all, Query.true_imp, hTr, hTp] at h₇
      have h₇ := h₇ a (hp.names.autIn _ _ hr.aut).1 rfl p hps rfl
      rw [grounds, Query.true_and, Query.true_all] at h₇
      exact Grounds.right (grounds_sound ht.names ht.roles hor hr.aut hr.plc h₇.1 h₇.2)
    · have hw : (storeEffC st.S 0 k j).flat.A[x]? = some w := hw
      rw [hflat] at hq hw ⊢
      have hq₀ := hu₁.1 hq
      obtain ⟨c, hc⟩ := hp.names.plcs q hq₀
      have hcs := Naming.plc_store hc
      obtain ⟨e, he⟩ := ht.names.auts x ⟨w, hw, wa⟩
      have hea := (hp.names.autIn _ _ he).1
      have h₈ := Query.true_subst.1 h₈
      have := Query.true_all.1 (Query.true_all.1 h₈ c hcs) e hea
      rw [Query.true_imp, Query.true_fact, ht.roles.held hea hcs] at this
      obtain ⟨n', z', e₁, e₂, e₃, e₄, e₅⟩ := anchor_sound ht.names ht.roles hdead hor hhl hea hc hq (this ⟨x, w, q, he, hw, wa, hc, hh'⟩)
      rw [he] at e₁; cases e₁
      have := hsolo.anchor hfrm (x := x) (i := q) (by rw [hflat]; exact e₃) (by rw [hflat]; exact hhl _ _ e₃ e₄) (by rw [hflat]; exact hq)
        (by rw [hflat]; exact e₅)
      rw [hflat] at this; exact this
  have hk : KPre 0 (.install k i₁ j : Demand Θ) st := hpre
  have hord : Ordinary Θ j := ⟨fun h => (by rw [hkd.atomic.2 h] at hna; cases hna), hkd.plain⟩
  exact ⟨.install k i₁ j, by simp [Head.request, hr.eval, hb], ⟨hk, encap_of_no_entry hp.lib hk, hp.no_protocol hr.plc,
    fun _ => hs j k (hkd.ty ▸ hstr)⟩, a, p, i₁, j, b, k, rfl, hr, hbk, hy, hord, hlf, hu, htr⟩

/-! ## O2 (S1 §61) -/

include he in
/-- The places that the operands of a region designate. -/
theorem places_of : ∀ {r : List Opd}, (∀ o ∈ r, (Query.ex (store Γ K) (onPlace o)).True t) → ∃ ps, placesOf env r = some ps ∧
    Along (fun o q => ∃ p, ρ.plc Γ K p = some q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) r ps
  | [], _ => ⟨[], rfl, .nil⟩
  | o :: r, h => by
    obtain ⟨p, a, q, h₁, h₂, h₃⟩ := resolve_place hp.names hp.keys he (h o List.mem_cons_self)
    obtain ⟨ps, h₄, h₅⟩ := places_of (r := r) fun o' ho => h o' (List.mem_cons_of_mem _ ho)
    exact ⟨q :: ps, by simp [placesOf, h₁, h₄], .cons ⟨p, h₂, h₃⟩ h₅⟩

include he in
theorem regions_of : ∀ {rs : List (List Opd)}, (∀ o ∈ rs.flatten, (Query.ex (store Γ K) (onPlace o)).True t) → ∃ ps, regionsOf env rs = some ps ∧
    Along (Along fun o q => ∃ p, ρ.plc Γ K p = some q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) rs ps
  | [], _ => ⟨[], rfl, .nil⟩
  | r :: rs, h => by
    obtain ⟨ps, h₁, h₂⟩ := places_of hp he (r := r) fun o ho => h o (List.mem_append_left _ ho)
    obtain ⟨qs, h₃, h₄⟩ := regions_of (rs := rs) fun o ho => h o (List.mem_append_right _ ho)
    exact ⟨ps :: qs, by simp [regionsOf, h₁, h₃], .cons h₂ h₄⟩

omit hp in
theorem Along.mem' {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : Along R l m) {b : β} (hb : b ∈ m) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases hb
  | cons h _ ih =>
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨a, h₁, h₂⟩ := ih hb; exact ⟨a, List.mem_cons_of_mem _ h₁, h₂⟩

omit hp in
theorem Along.get {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : Along R l m) : l.length = m.length ∧
    ∀ (k : Nat) (a : α) (b : β), l[k]? = some a → m[k]? = some b → R a b := by
  induction h with
  | nil => exact ⟨rfl, nofun⟩
  | cons h _ ih =>
    refine ⟨by simp [ih.1], fun k a b h₁ h₂ => ?_⟩
    cases k with
    | zero => cases h₁; cases h₂; exact h
    | succ k => exact ih.2 k a b (by simpa using h₁) (by simpa using h₂)

include he in
/-- **O2** (S1 §61). -/
theorem ready_split {X : Type} {i : Nat} {d : Opd} {rs : List (List Opd)} (h : ∀ c ∈ demands Γ K G i (.split d rs : Head Θ X), c.2.True t) :
    ∃ r, (Head.split d rs : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j ps, r = .split i₁ j ps ∧
      Resolves Γ K ρ env t d a p i₁ j ∧ st.S.flat.Usable j ∧ st.S.flat.Active i₁ ∧
      Along (Along fun o q => ∃ p, ρ.plc Γ K p = some q ∧ st.S.flat.Usable q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) rs ps := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨⟨h₀, h₁⟩, h₂, h₃, h₄, -⟩ := h
  obtain ⟨a, p, i₁, j, hr⟩ := resolved_sound hp.names hp.keys he h₀
  rw [hr.forPlace, Query.true_fact, hp.roles.live (Naming.plc_store hr.plc)] at h₂
  obtain ⟨j', e, hu⟩ := h₂
  rw [hr.plc] at e; cases e
  rw [hr.forRight hp.names] at h₃
  have hx := exercise_sound hp.names hp.roles hp.origins hr.aut h₃
  have hact : st.S.flat.Active i₁ := by cases hx with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
  have hob : ∀ o ∈ rs.flatten, (Query.ex (store Γ K) (onPlace o)).True t ∧ (forPlace Γ K o fun p => .fact (.live p)).True t ∧
      (forRight Γ K G d fun a => leafAll Γ K o fun l => allows Γ K G .modify a l).True t := fun o ho =>
    ⟨h₁ (.operand, _) (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_self⟩), h₁ (.usable, _) (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_of_mem _ List.mem_cons_self⟩),
      h₁ (.right, _) (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)⟩
  obtain ⟨ps, hreq, hal⟩ := regions_of hp he fun o ho => (hob o ho).1
  -- a place of a region
  have place : ∀ {o : Opd} {q : Nat}, o ∈ rs.flatten → (∃ p, ρ.plc Γ K p = some q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) →
      ∃ p, ρ.plc Γ K p = some q ∧ (∀ p', (onPlace o p').True t ↔ p' = p) ∧ st.S.flat.Usable q ∧ ∀ l ∈ Γ.leaves K p, (allows Γ K G .modify a l).True t := by
    rintro o q ho ⟨p, h₁, h₂⟩
    obtain ⟨-, g₂, g₃⟩ := hob o ho
    have fp : ∀ {φ : Ref → Query}, (forPlace Γ K o φ).True t ↔ (φ p).True t := fun {φ} => by
      simp only [forPlace, Query.true_all, Query.true_imp, h₂]
      exact ⟨fun h => h p (Naming.plc_store h₁) rfl, fun h _ _ e => e ▸ h⟩
    rw [fp, Query.true_fact, hp.roles.live (Naming.plc_store h₁)] at g₂
    obtain ⟨q', e, hu⟩ := g₂
    rw [h₁] at e; cases e
    rw [hr.forRight hp.names] at g₃
    unfold leafAll at g₃
    rw [fp, Query.true_all] at g₃
    exact ⟨p, h₁, h₂, hu, g₃⟩
  have leaf : ∀ {k : Nat} {r : List Nat} {l : Nat}, ps[k]? = some r → l ∈ r.flatMap (region st.S) → ∃ r₀ o p q, rs[k]? = some r₀ ∧ o ∈ r₀ ∧ ρ.plc Γ K p = some q ∧
      (∀ p', (onPlace o p').True t ↔ p' = p) ∧ l ∈ region st.S q ∧ ∀ l ∈ Γ.leaves K p, (allows Γ K G .modify a l).True t := by
    intro k r l hk hl
    obtain ⟨q, hq, hlq⟩ := List.mem_flatMap.1 hl
    obtain ⟨hlen, hget⟩ := hal.get
    obtain ⟨r₀, hr₀⟩ : ∃ r₀, rs[k]? = some r₀ := ⟨_, List.getElem?_eq_getElem (by rw [hlen]; exact lt_of_getElem? hk)⟩
    obtain ⟨o, ho, hoq⟩ := (hget k r₀ r hr₀ hk).mem' hq
    obtain ⟨p', g₁, g₂, g₃, g₄⟩ := place (List.mem_flatten.2 ⟨r₀, List.mem_of_getElem? hr₀, ho⟩) hoq
    exact ⟨r₀, o, p', q, hr₀, ho, g₁, g₂, hlq, g₄⟩
  have hmod : ∀ {k : Nat} {r : List Nat} {l : Nat}, ps[k]? = some r → l ∈ r.flatMap (region st.S) → effective st.S.flat i₁ l = some .modify := by
    intro k r l hk hl
    obtain ⟨r₀, o, p', q, -, -, g₁, -, g₂, g₃⟩ := leaf hk hl
    exact allows_modify (allows_place hp.names hp.roles hp.origins hr.aut g₁ g₃ l g₂)
  have hsub : ∀ {r' : List Nat}, r' ∈ splitRegions st.S ps → ∃ (k : Nat) (r : List Nat), ps[k]? = some r ∧ r' = r.flatMap (region st.S) := fun h => by
    obtain ⟨r, h₁, rfl⟩ := List.mem_map.1 h
    obtain ⟨k, hk⟩ := List.getElem?_of_mem h₁
    exact ⟨k, r, hk, rfl⟩
  have hpre : SplitPre Θ.ks.toK st.S.flat i₁ (splitRegions st.S ps) := by
    refine ⟨hact, hx, fun r' hr' l hl => ?_, fun r' hr' l hl => ?_, ?_, fun r' hr' l hl m _ hm => ?_⟩
    · obtain ⟨k, r, hk, rfl⟩ := hsub hr'; exact hmod hk hl
    · obtain ⟨k, r, hk, rfl⟩ := hsub hr'
      have := hmod hk hl
      obtain ⟨x, hx, -, hxl, -⟩ := effective_some this
      exact ⟨by simp only [S3.afp, hx]; exact hxl, by rw [this]; nofun⟩
    · unfold splitRegions
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro k k' hk hk' hlt
      refine .inl fun l hl hl' => ?_
      obtain ⟨r₀, o, p₁, q, g₁, g₂, g₃, g₄, g₅, -⟩ := leaf (List.getElem?_eq_getElem hk) hl
      obtain ⟨r₀', o', p₁', q', g₁', g₂', g₃', g₄', g₅', -⟩ := leaf (List.getElem?_eq_getElem hk') hl'
      have h₄ := Query.true_all.1 h₄ (r₀, k) (List.mem_zipIdx_iff_getElem?.2 g₁)
      have h₄ := Query.true_all.1 h₄ (r₀', k') (List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 g₁', decide_eq_true hlt⟩)
      have h₄ := Query.true_all.1 (Query.true_all.1 h₄ o g₂) o' g₂'
      obtain ⟨e, he₁, he₂⟩ := (hp.names.footprint g₃).1 g₅
      simp only [leafAll, forPlace, Query.true_all, Query.true_imp, g₄] at h₄
      have h₄ := h₄ p₁ (Naming.plc_store g₃) rfl e he₁
      rw [Query.true_not] at h₄
      refine h₄ (Query.true_ex.2 ⟨p₁', ?_, (g₄' p₁').2 rfl⟩)
      obtain ⟨e', he₁', he₂'⟩ := (hp.names.footprint g₃').1 g₅'
      cases hp.names.plcInj he₂ he₂'
      exact (Decls.leaves_mem.1 he₁').2.1
    · obtain ⟨k, r, hk, rfl⟩ := hsub hr'
      have hm₁ := hmod hk hl
      obtain ⟨x, -, -, -, he⟩ := effective_some hm₁
      unfold DistribExcl at hm
      cases hy : st.S.flat.A[m]? with
      | none => rw [hy] at hm; exact hm
      | some y =>
        rw [hy] at hm
        obtain ⟨ya, hma, hly, hmo⟩ := hm
        have : Mode.modify ∈ descModes st.S.flat i₁ l := mem_descModes.2 ⟨m, y, hy, ya, hly, hma, hmo⟩
        unfold effOf at he
        split at he
        · rename_i e; rw [e] at this; cases this
        · simp at he
  have hk : KPre 0 (.split i₁ j ps : Demand Θ) st := by show SplitPre _ (st.S.view 0) _ _; rw [hp.solo.view]; exact hpre
  have hal' : Along (Along fun o q => ∃ p, ρ.plc Γ K p = some q ∧ st.S.flat.Usable q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) rs ps := by
    have lift : ∀ {r : List Opd} {qs : List Nat}, (∀ o ∈ r, o ∈ rs.flatten) → Along (fun o q => ∃ p, ρ.plc Γ K p = some q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) r qs →
        Along (fun o q => ∃ p, ρ.plc Γ K p = some q ∧ st.S.flat.Usable q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) r qs := by
      intro r qs hsub h
      induction h with
      | nil => exact .nil
      | cons h _ ih =>
        obtain ⟨p, g₁, g₂, g₃, -⟩ := place (hsub _ List.mem_cons_self) h
        exact .cons ⟨p, g₁, g₃, g₂⟩ (ih fun o ho => hsub o (List.mem_cons_of_mem _ ho))
    have all : ∀ {l : List (List Opd)} {qs : List (List Nat)}, (∀ r ∈ l, r ∈ rs) → Along (Along fun o q => ∃ p, ρ.plc Γ K p = some q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) l qs →
        Along (Along fun o q => ∃ p, ρ.plc Γ K p = some q ∧ st.S.flat.Usable q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) l qs := by
      intro l qs hsub h
      induction h with
      | nil => exact .nil
      | cons h _ ih =>
        exact .cons (lift (fun o ho => List.mem_flatten.2 ⟨_, hsub _ List.mem_cons_self, ho⟩) h) (ih fun r hr => hsub r (List.mem_cons_of_mem _ hr))
    exact all (fun _ h => h) hal
  refine ⟨.split i₁ j ps, by simp [Head.request, hr.eval, hreq], ⟨hk, encap_of_no_entry hp.lib hk, hu, fun r hr' q hq => ?_⟩, a, p, i₁, j, ps, rfl, hr, hu, hact, hal'⟩
  obtain ⟨r₀, -, h₁⟩ := hal'.mem' hr'
  obtain ⟨o, -, p', -, h₂, -⟩ := h₁.mem' hq
  exact h₂

end
end Ern.ControlFlow
