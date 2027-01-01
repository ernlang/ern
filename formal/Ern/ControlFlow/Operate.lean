import Ern.ControlFlow.Track

/-!
# The operations of a judged plan (B3.6.3, B3.6.4, B3.9.1)

* `Backed`: the guarantees on the operation of a position that the judgment cannot read from the types: its domain, and a real
  dependency for the demand that it emits (S1 §64.2);
* `Rep.head`: the guaranteed obligations of an operation of the plan give a formed, legal and covered request, and every success
  is represented by the truths after the announced effect of its issue.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {ρ : Naming} {val : NKey → Option LVal} {env : Env} {st : Shared} {t : Atom → Bool}

/-- The guarantees on the operation `h` of the position `i` in the state `st` (B1.4.1, B1.4.6–8; S1 §64.2). -/
structure Backed (Θ : Contracts) (G : Rules) (i : Nat) (h : Head Θ Empty) (env : Env) (st : Shared) : Prop where
  value : ∀ τ v, h = .value τ v → G.domain i = true → Θ.LocalOK τ v
  pure : ∀ f args vs, h = .pure f args → G.domain i = true → G.AllOf Θ (G.args i) vs →
    let as := vs.map fun v => LVal.data [v]
    Θ.pureDom f as ∧ Θ.LocalOK (Θ.pureTy f) (Θ.pureFn f as) ∧ ∃ rs, Θ.pureFn f as = .data rs ∧ G.AllOf Θ (G.out i) rs
  rmw : ∀ a o f args vs, h = .rmw a o f args → G.domain i = true → G.AllOf Θ (G.args i) vs →
    let as := vs.map fun v => LVal.data [v]
    Θ.modDom f as ∧ ∀ l v, Θ.Valid l v → Θ.Valid l (Θ.modFn f as v) ∧
      ∃ rs, Θ.modRes f as v (Θ.modFn f as v) = .data rs ∧ G.AllOf Θ (G.out i) rs
  cas : ∀ a s f c e n v, h = .cas a s f c e n → G.domain i = true → G.AllOf Θ (G.args i) [v] → Θ.cmpDom c v
  real : ∀ d y a q x, h = .depend d y → h.request env = some (.core (.depend a q x)) → G.real i = true → Θ.Depends 0 st q x

/-- The effect of an operation on its issue (B3.6.4): on the failure branch of a CAS, the observed value only. -/
def issueEff (Γ : Decls) (K : Skel) (G : Rules) (i : Nat) (h : Head Θ Empty) (x : Option Nat) (w : Edge) : Eff := match w with
  | .normal => headEff Γ K G i h x
  | .casFailure => match h with
    | .cas d _ _ _ _ _ => giving x (ofPlace Γ K G d) {}
    | _ => {}

/-- The position of an operation of the plan. -/
theorem op_site {i : Nat} {h : Head Θ Empty} {x : Option Nat} {a f : Plan Θ Empty} (hi : D.sub i = some (.op h x a f)) :
    D.skel.sub i = some (.op h.skel x a.skel f.skel) ∧ i < D.skel.size ∧ Γ.shape D.skel (i + 1) = [] ∧ i ∉ unitSites D.skel ∧
      D.headAt i = some h := by
  have hs : D.skel.sub i = some (.op h.skel x a.skel f.skel) := by rw [D.sub_skel, hi]; rfl
  have hd : D.skel.declAt i = none := by unfold Skel.declAt; rw [hs]
  refine ⟨hs, by have := Plan.sub_size hi; simp only [Plan.skel, Skel.size] at this; omega, by simp [Decls.shape, hd], fun hu => ?_, by unfold Plan.headAt; rw [hi]⟩
  obtain ⟨d, u, h₁, -⟩ := mem_unitSites.1 hu
  rw [hd] at h₁; cases h₁

/-- Nothing of an earlier execution of a site stays (B3.2.1). -/
theorem vacant_true {K : Skel} {s : Nat} (h : (vacant Γ K G s).2.True t) : (∀ c ∈ rightsOf Γ K G s, t (.act c) ≠ true) ∧
    (∀ c ∈ spotsOf Γ K s, t (.live c) ≠ true) ∧ ∀ p ∈ store Γ K, t (.pinned (s - 1) p) ≠ true := by
  simpa only [vacant, Query.true_and, Query.true_all, Query.true_not, Query.true_fact] using h

/-- What an operation does to the names of the plan: it keeps those of the units, and renews at most the obligation of its own site. -/
structure Renews (K : Skel) (ρ ρ' : Naming) (i : Nat) (h : Head Θ Empty) (st : Shared) : Prop where
  units : KeepsUnits K ρ ρ'
  pins : ∀ k o, ρ'.pin k = some o → ρ.pin k = some o ∨ (k = i ∧ o = st.S.pins.length ∧ ∃ d, h = .pin d)

theorem Renews.refl {K : Skel} {i : Nat} {h : Head Θ Empty} : Renews K ρ ρ i h st := ⟨.refl ρ, fun _ _ h => .inl h⟩

theorem Renews.renewed {K : Skel} {i m n : Nat} {b : Option Nat} {h : Head Θ Empty} (hi : i ∉ unitSites K) : Renews K ρ (ρ.renewed i m n b) i h st :=
  ⟨keepsUnits_renewed hi, fun _ _ h => .inl h⟩

theorem noUncovered {d : Demand Θ} (hr : (h : Head Θ Empty).request env = some (.core d)) (hc : Covered Θ st.S d) :
    NoUncoveredAt .typed 0 (fun e s => e = env ∧ s = st) h := by
  rintro e s ⟨rfl, rfl⟩ r hr' _ _ _ _ _
  rw [hr] at hr'; cases hr'; exact hc

variable (hG : G.Sound Θ) (hp : Rep Γ D.skel Θ G D.Read ρ val st t) (he : Gives env val)
include hG hp he

/-- **An end of rights** of the plan or inserted (B3.5.1, B3.7.3), with the designated providers `R`: legal, and represented after its
success. -/
theorem Rep.finish {R : Ref → Ref → Query} {own : Bool} {e : EndOp} (ho : ∀ c ∈ endObls Γ D.skel G R own e, c.2.True t) :
    ∃ d, e.request env = some d ∧ Legal 0 d st ∧ d.Inner ∧ ¬ Fails 0 d st ∧ (∀ S o, result S d o = (.normal, none)) ∧ Covered Θ st.S d ∧
      ∀ ob w st', Succ 0 d st ob w st' → ∀ (i : Nat) (x : Option Nat), Rep Γ D.skel Θ G D.Read ρ val st'
        ((headEff Γ D.skel G i (.fin e : Head Θ Empty) x).tick t) := by
  cases e with
  | release o =>
    obtain ⟨a, i, ⟨j, hv⟩, ha, hr, hact, hl⟩ := ready_release hp he hG.ends hG.releases ho
    exact ⟨.release i, by simp [EndOp.request, hv], hl, trivial, id, fun _ _ => rfl, trivial, fun ob w st' hs' i₀ x => advance_release (i₀ := i₀) (X := Empty) hG hp hs' ha hr hact x⟩
  | endV o =>
    obtain ⟨a, p, i, j, hr, hl, hu, hpin⟩ := ready_endV hp he hG.ends ho
    refine ⟨.endV j, by simp [EndOp.request, hr.eval], hl, trivial, id, fun _ _ => rfl, trivial, fun ob w st' hs' i₀ x => ?_⟩
    obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs'
    have h₁ : st'.S = st.S.set (endUseEff (st.S.view 0) j) := h₁
    have hflat : st'.S.flat = endUseEff st.S.flat j := by rw [h₁, hp.solo.view]; exact flat_set rfl
    refine advance_ending hG hp hs' trivial hflat (Naming.plc_store hr.plc) (fun q => hr.place q) (hp.falls_parts hr.plc)
      (fun _ q k hq => (decide_eq_true_iff).trans (hp.names.part' hq hr.plc).symm) (fallen_endV hp hu) hpin fun m v hm => ?_
    rw [h₂] at hm
    have hm : (if m ∈ region st.S j ∨ _ then none else st.V m) = some v := hm
    split at hm
    · cases hm
    · exact hm

/-- **An operation of the plan** (B3.6.3, B3.6.4, B3.9.1): its guaranteed obligations give a formed, legal and covered request without
the failure of an O14, and the state after each success on the typed machine is represented by the truths after the announced effect
of its issue. -/
theorem Rep.head {i : Nat} {h : Head Θ Empty} {x : Option Nat} {a f : Plan Θ Empty} (hi : D.sub i = some (.op h x a f))
    (ho : ∀ c ∈ demands Γ D.skel G i h, c.2.True t) (hf : Backed Θ G i h env st)
    (hend : ∀ k o, G.ended k = true → ρ.pin k = some o → Θ.ks.toK.ExternalDone o) :
    ∃ d, h.request env = some (.core d) ∧ Legal 0 d st ∧ ¬ Fails 0 d st ∧ NoUncoveredAt .typed 0 (fun e s => e = env ∧ s = st) h ∧
      ∀ ob w st', Adm .typed d st ob → Succ 0 d st ob w st' → ∃ ρ', Rep Γ D.skel Θ G D.Read ρ' (bound val x w.2) st'
        ((issueEff Γ D.skel G i h x w.1).tick t) ∧ Renews D.skel ρ ρ' i h st := by
  obtain ⟨hs, hlt, hsh, hnu, hhd⟩ := op_site (Γ := Γ) hi
  have hread : ∀ o ∈ h.reads, o.In D.Read := fun o ho => Plan.read_opd hi (by simp only [Plan.readsAt, hi]; exact ho)
  have hnp : (∀ d, h.skel ≠ .pin d) → i ∉ pinners D.skel := fun hn hm => by
    have := (List.mem_filter.1 hm).2
    rw [hs] at this
    split at this
    · rename_i e; simp only [Option.some.injEq, Skel.op.injEq] at e; exact hn _ e.1
    · cases this
  cases h with
  | ext y => exact y.elim
  | join d => exact absurd (ho (.unsupported, .ff) (by simp [demands])) Query.true_ff
  | follow d s => exact absurd (ho (.unsupported, .ff) (by simp [demands])) Query.true_ff
  | mutex op => exact absurd (ho (.unsupported, .ff) (by simp [demands])) Query.true_ff
  | value τ v =>
    have hdm : G.domain i = true := Query.true_when.1 (ho (.contract, _) (by simp only [demands]; exact List.mem_singleton_self _))
    refine ⟨.value τ v, rfl, ⟨trivial, encap_of_no_entry hp.lib trivial, hf.value τ v rfl hdm⟩, id, noUncovered rfl trivial, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw := (succ_parts hs').2.2.1
    rw [show w.1 = .normal by rw [hw]; rfl]
    exact hp.told hG hs' trivial rfl rfl (v := v) (by rw [hw]; rfl) (tells_lit v)
  | pure g args =>
    simp only [demands, List.forall_mem_cons] at ho
    obtain ⟨h₁, h₂, -⟩ := ho
    obtain ⟨vs, h₃, h₄⟩ := scalars_sound hp h₂ he
    have hdm := Query.true_when.1 h₁
    obtain ⟨g₁, g₂, rs, g₃, g₄⟩ := hf.pure g args vs rfl hdm h₄
    have hreq : (Head.pure g args : Head Θ Empty).request env = some (.core (.pure g (vs.map fun v => .data [v]))) := by simp [Head.request, h₃]
    refine ⟨_, hreq, ⟨trivial, encap_of_no_entry hp.lib trivial, g₁, g₂, by rw [g₃]; exact projects_data⟩, id, noUncovered hreq trivial, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, some (Θ.pureFn g (vs.map fun v => .data [v]))) := (succ_parts hs').2.2.1
    rw [show w.1 = .normal by rw [hw]]
    exact hp.told hG hs' trivial rfl rfl (v := .data rs) (by rw [hw, g₃]) (tells_types hG g₄)
  | readV d =>
    obtain ⟨r, h₁, h₂⟩ := ready_readV hp he ho
    simp only [demands, List.forall_mem_append] at ho
    obtain ⟨a, p, i₁, j, hr, -⟩ := hp.reaching he ho.1
    have h₃ : (Head.readV d : Head Θ Empty).request env = some (.core (.readV i₁ j)) := by simp [Head.request, hr.eval]
    rw [h₃] at h₁; cases h₁
    refine ⟨_, h₃, h₂, id, noUncovered h₃ trivial, fun ob w st' had hs' => ⟨ρ, ?_, .refl⟩⟩
    obtain ⟨hsh', had⟩ := had
    cases ob with
    | content vs =>
      have hw : w = (.normal, some (.data vs)) := (succ_parts hs').2.2.1
      rw [show w.1 = .normal by rw [hw]]
      refine hp.told hG hs' trivial rfl rfl (v := .data vs) (by rw [hw]) (tells_place hG hp hr hsh' fun l hl v hv => ?_)
      obtain ⟨g₁, g₂⟩ := had l hl
      by_cases hol : Ordinary Θ l
      · have := g₁ hol; rw [hv] at this; exact ⟨hp.valid l v this.symm, fun _ => this.symm⟩
      · exact ⟨g₂ hol v hv, fun h => absurd h hol⟩
    | _ => exact hsh'.elim
  | write d e =>
    obtain ⟨r, h₁, h₂⟩ := ready_write hp he hG.valid ho
    simp only [demands, List.forall_mem_append, List.forall_mem_cons] at ho
    obtain ⟨h₀, -, -, h₄, h₅, -⟩ := ho
    obtain ⟨a, p, i₁, j, hr, hu, -⟩ := hp.modifying he h₀
    obtain ⟨vs, h₆, h₇⟩ := hp.writes he hG.valid hr h₄ fun l hl _ => hp.unheld hr h₅ l hl
    have h₃ : (Head.write d e : Head Θ Empty).request env = some (.core (.write i₁ j vs)) := by simp [Head.request, hr.eval, h₆, LVal.data?]
    rw [h₃] at h₁; cases h₁
    refine ⟨_, h₃, h₂, id, noUncovered h₃ trivial, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1
    rw [hw]
    exact advance_write hG hp he hs' trivial rfl rfl hr (hread e (by simp [Head.reads])) h₆ h₇ _
  | endV d =>
    obtain ⟨r, h₁, h₂, -, h₃, h₄, h₅, h₆⟩ := hp.finish hG he (own := false) (e := .endV d) ho
    have hreq : (Head.endV d : Head Θ Empty).request env = some (.core r) := by
      obtain ⟨t', g₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
      simp [Head.request, g₁]
    refine ⟨r, hreq, h₂, h₃, noUncovered hreq h₅, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw := (succ_parts hs').2.2.1
    rw [h₄] at hw; rw [hw]
    exact h₆ ob w st' hs' i x
  | release d =>
    obtain ⟨r, h₁, h₂, -, h₃, h₄, h₅, h₆⟩ := hp.finish hG he (own := true) (e := .release d) ho
    have hreq : (Head.release d : Head Θ Empty).request env = some (.core r) := by
      obtain ⟨t', g₁, rfl⟩ := Option.map_eq_some_iff.1 h₁
      simp [Head.request, g₁]
    refine ⟨r, hreq, h₂, h₃, noUncovered hreq h₅, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw := (succ_parts hs').2.2.1
    rw [h₄] at hw; rw [hw]
    exact h₆ ob w st' hs' i x
  | fin e =>
    obtain ⟨r, h₁, h₂, -, h₃, h₄, h₅, h₆⟩ := hp.finish hG he (own := true) (e := e) ho
    have hreq : (Head.fin e : Head Θ Empty).request env = some (.core r) := by simp [Head.request, h₁]
    refine ⟨r, hreq, h₂, h₃, noUncovered hreq h₅, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw := (succ_parts hs').2.2.1
    rw [h₄] at hw; rw [hw]
    exact h₆ ob w st' hs' i x
  | observe d ord =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, l, rfl, hr, hl, hat⟩ := ready_observe hp he ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' had hs' => ⟨ρ, ?_, .refl⟩⟩
    obtain ⟨hsh', had⟩ := had
    cases ob with
    | val v =>
      have hw : w = (.normal, some (.data [v])) := (succ_parts hs').2.2.1
      rw [show w.1 = .normal by rw [hw]]
      refine hp.told hG hs' trivial rfl rfl (v := .data [v]) (by rw [hw]) (tells_place hG hp hr (by rw [hl]; rfl) fun l' hl' v' hv => ?_)
      rw [hl] at hl' hv; cases List.mem_singleton.1 hl'
      simp only [assoc, ite_true, Option.some.injEq] at hv; subst hv
      exact ⟨had l (by rw [hl]; exact List.mem_singleton_self _), fun h => absurd hat h.1⟩
    | _ => exact hsh'.elim
  | store d ord e =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, l, vs, rfl, hr, hl, hat, hu, h₆⟩ := ready_store hp he hG.valid ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1
    rw [hw]
    exact advance_write hG hp he hs' trivial rfl rfl hr (hread e (by simp [Head.reads])) h₆ h₂.2.2.2.2 _
  | rmw d ord g args =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, l, vs, rfl, hr, hl, hat, hu, h₆, h₇⟩ := ready_rmw hp he (fun vs h h' =>
      ⟨(hf.rmw d ord g args vs rfl h h').1, fun l v hv => ((hf.rmw d ord g args vs rfl h h').2 l v hv).1⟩) ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' had hs' => ⟨ρ, ?_, .refl⟩⟩
    obtain ⟨hsh', had⟩ := had
    cases ob with
    | val v =>
      have hv := had l (by rw [hl]; exact List.mem_singleton_self _)
      obtain ⟨-, rs, h₈, h₉⟩ := (hf.rmw d ord g args vs rfl h₇ h₆).2 l v hv
      have hw : w = (.normal, some (Θ.modRes g (vs.map fun v => .data [v]) v (Θ.modFn g (vs.map fun v => .data [v]) v))) := (succ_parts hs').2.2.1
      rw [show w.1 = .normal by rw [hw]]
      exact advance_modify hG hp hs' trivial rfl rfl hr hl hat none (G.settles i) (v := .data rs) (by rw [hw, h₈]) (tells_types hG h₉)
    | _ => exact hsh'.elim
  | cas d sc fl g e n =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, l, ve, vn, rfl, hr, hl, hat, hu, h₆⟩ := ready_cas hp he hG.valid (fun v h h' => hf.cas d sc fl g e n v rfl h h') ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' had hs' => ⟨ρ, ?_, .refl⟩⟩
    obtain ⟨hsh', had⟩ := had
    cases ob with
    | cas v b =>
      have htell : ∀ k, Tells Γ D.skel Θ G ρ t k (some (.data [v])) (ofPlace Γ D.skel G d k) := tells_place hG hp hr (by rw [hl]; rfl) fun l' hl' v' hv => by
        rw [hl] at hl' hv; cases List.mem_singleton.1 hl'
        simp only [assoc, ite_true, Option.some.injEq] at hv; subst hv
        exact ⟨had.1 l (by rw [hl]; exact List.mem_singleton_self _), fun h => absurd hat h.1⟩
      have hw : w = (if b then .normal else .casFailure, some (.data [v])) := (succ_parts hs').2.2.1
      cases b with
      | true =>
        rw [show w.1 = .normal by rw [hw]; rfl]
        exact advance_modify hG hp hs' trivial rfl rfl hr hl hat (some n) (G.settles i) (v := .data [v]) (by rw [hw]) htell
      | false =>
        rw [show w.1 = .casFailure by rw [hw]; rfl]
        exact hp.told hG hs' trivial rfl rfl (v := .data [v]) (by rw [hw]) htell
    | _ => exact hsh'.elim
  | derive d m =>
    obtain ⟨r, h₁, h₂⟩ := ready_derive hp he ho
    simp only [demands, List.forall_mem_append, List.forall_mem_cons] at ho
    obtain ⟨h₀, -, -, -, -, -, h₇, -⟩ := ho
    obtain ⟨a, p, i₁, j, hr⟩ := resolved_sound hp.names hp.keys he h₀
    have h₃ : (Head.derive d m : Head Θ Empty).request env = some (.core (.derive i₁ j m)) := by simp [Head.request, hr.eval]
    rw [h₃] at h₁; cases h₁
    have hact : st.S.flat.Active i₁ := by have : DerivePre (st.S.view 0) _ _ _ := h₂.1; rw [hp.solo.view] at this; exact this.active
    refine ⟨_, h₃, h₂, id, noUncovered h₃ trivial, fun ob w st' _ hs' => ⟨ρ.renewed i st.S.flat.A.length 1 none, ?_, .renewed hnu⟩⟩
    have hw : w = (.normal, some (.desig st.S.A.length j)) := (succ_parts hs').2.2.1
    rw [show w.1 = .normal by rw [hw]]
    exact advance_derive (X := Empty) hG hp hs' ⟨hlt, hsh, by unfold madeAt; rw [hs]; rfl, hnp nofun, hnu⟩ hr hact (vacant_true h₇).1 x
  | split d rs =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, ps, rfl, hr, hu, hact, hal⟩ := ready_split hp he ho
    simp only [demands, List.forall_mem_append, List.forall_mem_cons] at ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' _ hs' => ⟨ρ.renewed i st.S.flat.A.length rs.length none, ?_, .renewed hnu⟩⟩
    have hw : w = (.normal, some (.desigs (splitDesigs st.S.A.length j ps))) := (succ_parts hs').2.2.1
    rw [show w.1 = .normal by rw [hw]]
    exact advance_split (X := Empty) hG hp hs' ⟨hlt, hsh, by unfold madeAt; rw [hs]; rfl, hnp nofun, hnu⟩ hr hact hal (vacant_true ho.2.2.2.2.1).1 x
  | transfer o d =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, a', p', i₂, j', rfl, hr, hr', hord, htr⟩ := ready_transfer hp he ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ hord, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1
    rw [hw]
    exact advance_transfer (i₀ := i) (X := Empty) hG hp hs' hr hr' htr x
  | depend d y =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, b, k, rfl, hr, hb, hy⟩ := ready_depend hp he ho fun hrl q x ⟨a, h₃⟩ ⟨p, h₄⟩ =>
      hf.real d y a q x rfl (by simp [Head.request, h₃, h₄]) hrl
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1
    rw [hw]
    have hu : st.S.flat.Usable j := by have : DependPreC st.S 0 _ _ := h₂.1; have := this.usable; rw [hp.solo.view] at this; exact this
    exact advance_depend (i₀ := i) (X := Empty) hG hp hs' hr hu hb hy x
  | install y d =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, b, k, rfl, hr, hb, hy, hord, hlf, hu, htr⟩ := ready_install hp he hG.stores ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ hord, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1
    rw [hw]
    exact advance_install (i₀ := i) (X := Empty) hG hp hs' hr hord (htr x)
  | pin d =>
    obtain ⟨r, h₁, h₂, a, p, i₁, j, rfl, hr, hu⟩ := ready_pin hp he ho
    simp only [demands, List.forall_mem_append, List.forall_mem_cons] at ho
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' _ hs' => ⟨ρ.pinned i st.S.flat.pins.length, ?_, .refl ρ, fun k o hk => ?_⟩⟩
    · have hw : w = (.normal, some (.data [st.S.pins.length])) := (succ_parts hs').2.2.1
      rw [show w.1 = .normal by rw [hw]]
      refine advance_pin (X := Empty) hG hp hs' (List.mem_filter.2 ⟨List.mem_range.2 hlt, by rw [hs]; rfl⟩) hr hu ?_ x
      have := (vacant_true ho.2.1).2.2
      simpa using this
    · simp only [Naming.pinned] at hk
      split at hk
      · rename_i e; cases hk; exact .inr ⟨e, rfl, d, rfl⟩
      · exact .inl hk
  | unpin d e =>
    obtain ⟨r, h₁, h₂, i₁, j, n, rfl, hn⟩ := ready_unpin hp he ho hend
    refine ⟨_, h₁, h₂, id, noUncovered h₁ trivial, fun ob w st' _ hs' => ⟨ρ, ?_, .refl⟩⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1
    rw [hw]
    exact advance_unpin (d := d) (i₀ := i) (X := Empty) hG hp hs' hn x

end

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {D : Plan Θ Empty} {ρ : Naming} {val : NKey → Option LVal} {n : Node} {q : Ctl Θ Empty}
  {st : Shared} {t : Atom → Bool}

/-! ## The control has a step (B1.2, B2.1.4) -/

/-- A static update of the lexical activation has its dynamic one. -/
theorem onLexical_of {f : Frm → Option Frm} {g : Activation Θ Empty → Activation Θ Empty} : ∀ {k k' : List SKont} {K : List (Kont Θ Empty)},
    KontAt D k K → D.skel.onLex f k = some k' → ∃ K', onLexical g K = some K' := by
  intro k k' K h
  induction h generalizing k' with
  | nil => intro h; cases h
  | seq _ _ ih | loop _ _ ih | block _ _ ih =>
    intro h
    obtain ⟨k₁, g₁, -⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨K₁, g₂⟩ := ih g₁
    exact ⟨_, by simp only [onLexical, g₂]; rfl⟩
  | @scope F A k K hF _ ih =>
    intro h
    unfold Skel.onLex at h
    rw [hF.decl] at h
    simp only at h
    unfold onLexical
    split at h <;> rename_i hr
    · obtain ⟨k₁, g₁, -⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨K₁, g₂⟩ := ih g₁
      exact ⟨_, by rw [ite_eq_left hr, g₂]; rfl⟩
    · exact ⟨_, by rw [ite_eq_right hr]⟩
  | closing => intro h; cases h

theorem capture_some {env : Env} : ∀ {l : List (Nat × Opd)}, (∀ p ∈ l, ∃ v, p.2.eval env = some v) → ∃ vs, capture env l = some vs
  | [], _ => ⟨[], rfl⟩
  | (x, o) :: l, h => by
    obtain ⟨v, h₁⟩ := h _ List.mem_cons_self
    obtain ⟨vs, h₂⟩ := capture_some (l := l) fun p hp => h p (List.mem_cons_of_mem _ hp)
    exact ⟨(x, v) :: vs, by simp only [capture, h₂, Option.bind_eq_some_iff]; exact ⟨v, h₁, rfl⟩⟩

/-- The control at a node without local step is at an operation, at an O14, in a closing with a demand, at a stop, or has completed
its plan (B1.2, B2.8.1). -/
theorem Track.still (hT : Track Γ G D ρ val n q st t) (ho : ∀ c ∈ D.obls Γ G n, c.2.True t) (hu : q.phase.User) (ht : tauStep q = none) :
    q.Done ∨ q.cur = .run .trap ∨ (∃ h x a f i, q.cur = .run (.op h x a f) ∧ n.cur = .run i ∧ ∃ a₀ f₀, D.sub i = some (.op h x a₀ f₀)) ∨
      (∃ i A p u, q.cur = .opening A p ∧ n.cur = .opening i ∧ A.decl.unit = some u ∧ FrmAt D ⟨i, [], [], false⟩ A) ∨
      (∃ w F A e t₀ t', q.cur = .close w A (.fin e :: t') ∧ n.cur = .close w F (.fin e :: t₀)) ∨
      ∃ w F A u, q.cur = .close w A [] ∧ n.cur = .close w F [] ∧ A.unit = some u ∧ FrmAt D F A := by
  have hcur := tauCur_none hu ht
  have hsh : ∀ φ, (Clause.form, φ) ∈ shaped Γ D.skel G D.testAt n → φ.True t := fun φ h => ho _ (mem_shaped h)
  obtain ⟨hc, hk⟩ := hT.at_
  obtain ⟨s, ks⟩ := n
  obtain ⟨ph, env, pay, cur, K, nx⟩ := q
  have henv := hT.env
  simp only at hc hk hcur hu henv
  have bnd : ∀ {o : Opd}, (boundAt Γ D.skel G o).True t → ∃ v, o.eval env = some v := fun h => by
    obtain ⟨v, hv⟩ := hT.rep.keys.boundAt h; exact ⟨v, (henv.eval _).symm.trans hv⟩
  cases hc with
  | @run _ p hc => cases p with
    | skip =>
      cases K with
      | nil => exact .inl ⟨rfl, rfl⟩
      | cons κ K => cases hk <;> cases hcur
    | call cl =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      cases Plan.placed_inv hr hp
      exact absurd (hsh _ (by simp only [shaped, hi', Plan.skel]; exact List.mem_singleton_self _)) Query.true_ff
    | launch cl x =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      cases Plan.placed_inv hr hp
      exact absurd (hsh _ (by simp only [shaped, hi', Plan.skel]; exact List.mem_singleton_self _)) Query.true_ff
    | trap => exact .inr (.inl rfl)
    | op h x a f =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      obtain ⟨a₀, b₀, rfl, -, -⟩ := Plan.placed_inv hr hp
      exact .inr (.inr (.inl ⟨h, x, a, f, i, rfl, rfl, a₀, b₀, hi⟩))
    | seq | loop | block | edge => cases K <;> cases hcur
    | cond c a b =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      obtain ⟨a₀, b₀, rfl, -, -⟩ := Plan.placed_inv hr hp
      have := hsh _ (by simp only [shaped, hi', Plan.skel]; exact List.mem_singleton_self _)
      rw [show D.testAt i = some c by unfold Plan.testAt; rw [hi]] at this
      obtain ⟨vs, h₁, h₂⟩ := hT.rep.keys.fitsAt this
      match vs, h₂ with
      | [v], _ =>
        have : testOf env c = some (decide (v ≠ 0)) := by unfold testOf; rw [← henv.eval, h₁]; rfl
        cases K <;> simp [tauCur, this] at hcur
      | _ :: _ :: _, h => exact h.2.elim
      | [], h => exact h.elim
    | exit w o =>
      cases o with
      | none => cases K <;> cases hcur
      | some o =>
        obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
        cases Plan.placed_inv hr hp
        obtain ⟨v, hv⟩ := bnd (hsh _ (by simp only [shaped, hi', Plan.skel]; exact List.mem_singleton_self _))
        cases K <;> simp [tauCur, hv] at hcur
    | scope d p =>
      unfold tauStep at ht
      rw [ite_eq_left (show Phase.User ph from hu)] at ht; cases ht
    | intro x o =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      cases Plan.placed_inv hr hp
      have := hsh _ (by simp only [shaped, hi', Plan.skel]; exact List.mem_singleton_self _)
      rw [Query.true_and, Query.true_when] at this
      obtain ⟨v, hv⟩ := bnd this.1
      have h₂ := this.2
      simp only [Skel.succ, hi', Plan.skel] at h₂
      split at h₂
      · rename_i k' hk'
        obtain ⟨K', h₃⟩ := onLexical_of (g := (·.introduce x)) hk hk'
        cases K <;> simp [tauCur, hv, h₃] at hcur
      · exact absurd rfl h₂
    | register a p =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      cases Plan.placed_inv hr hp
      have := hsh _ (by simp only [shaped, hi', Plan.skel]; exact List.mem_singleton_self _)
      rw [Query.true_and, Query.true_when, Query.true_all] at this
      obtain ⟨vs, hv⟩ := capture_some (env := env) (l := a.prep) fun p hp => bnd (this.1 p hp)
      obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.1 this.2
      obtain ⟨K', h₃⟩ := onLexical_of (g := (·.enroll ⟨a, vs, p⟩)) hk hk'
      cases K <;> simp [tauCur, hv, h₃] at hcur
  | launch hr hw =>
    unfold tauStep at ht
    rw [ite_eq_left (show Phase.User ph from hu)] at ht; cases ht
  | leave w =>
    cases hk with
    | nil => exact absurd (hsh _ (by simp only [shaped]; exact List.mem_singleton_self _)) Query.true_ff
    | closing => exact absurd (hsh _ (by simp only [shaped]; exact List.mem_singleton_self _)) Query.true_ff
    | seq | loop | scope => cases hcur
    | @block i ℓ x p _ _ hi hk =>
      simp only [tauCur] at hcur
      split at hcur <;> cases hcur
  | @opening i A p hF hi =>
    cases hu' : A.decl.unit with
    | none => cases K <;> simp [tauCur, hu'] at hcur
    | some u => exact .inr (.inr (.inr (.inl ⟨i, A, _, u, rfl, rfl, hu', hF⟩)))
  | @close w F A t₀ t' hF ht' =>
    cases ht' with
    | nil =>
      cases hu' : A.unit with
      | none => cases K <;> simp [tauCur, hu'] at hcur
      | some u => exact .inr (.inr (.inr (.inr (.inr ⟨w, F, A, u, rfl, rfl, hu', hF⟩))))
    | cons ha ht' =>
      cases ha with
      | fin e => exact .inr (.inr (.inr (.inr (.inl ⟨w, F, A, e, _, _, rfl, rfl⟩))))
      | act hr => cases K <;> cases hcur

/-- With its obligations guaranteed, a node is no call (B3.6.3). -/
theorem obls_no_call (ho : ∀ c ∈ D.obls Γ G n, c.2.True t) :
    ∀ i, n.cur = .run i → D.skel.sub i ≠ some .call := fun i hi hs => by
  have : (Clause.form, Query.ff) ∈ shaped Γ D.skel G D.testAt n := by
    unfold shaped; rw [hi]; simp only [hs]; exact List.mem_singleton_self _
  exact absurd (ho _ (mem_shaped this)) Query.true_ff

/-! ## The operations of a control (B1.2, B3.6.4) -/

/-- The guarantees on the demand of a control at a node (B1.4.1, B1.4.6–8, B2.1.4; S1 §64.2, §71, §75): that of its operation, the
classes of the places of a new unit, the end of the obligation that its position creates, and a provider with room. -/
structure Served (Γ : Decls) (G : Rules) (D : Plan Θ Empty) (P : Program Θ Empty) (n : Node) (q : Ctl Θ Empty) (st : Shared) : Prop where
  backed : ∀ i h, n.cur = .run i → D.headAt i = some h → Backed Θ G i h q.env st
  kinds : ∀ i, n.cur = .opening i → ∀ j < (Γ.shape D.skel (i + 1)).length, Kinded Θ G (kindOf Γ D.skel ⟨i + 1, j, false⟩) (st.S.P.length + j)
  ended : ∀ i d, n.cur = .run i → D.headAt i = some (.pin d) → G.ended i = true → Θ.ks.toK.ExternalDone st.S.pins.length
  room : ∀ pr ow s, request P q = some (.core (.alloc pr ow s)) → KPre 0 (.alloc pr ow s : Demand Θ) st ∧ ¬ Fails 0 (.alloc pr ow s : Demand Θ) st

/-- The announced effect of an operation is that of its issue. -/
theorem edgeEff_op {i : Nat} {k : List SKont} {h : Head Θ Empty} {x : Option Nat} {a f : Plan Θ Empty} (hi : D.sub i = some (.op h x a f)) {w : Edge} :
    edgeEff Γ D.skel G D.headAt ⟨.run i, k⟩ (match w with | .normal => .ok | .casFailure => .alt) = issueEff Γ D.skel G i h x w := by
  obtain ⟨hs, -, -, -, hhd⟩ := op_site (Γ := Γ) hi
  unfold edgeEff
  simp only [hs, hhd]
  cases w with
  | normal => rfl
  | casFailure => cases h <;> rfl

/-- An effect that announces nothing on the caller keeps this fact. -/
theorem caller_kept {E : Eff} (h : ∀ g ∈ E.gain, g.1 ≠ .caller) (hc : E.tick t .caller = true) : t .caller = true := by
  rcases Eff.tick_gains.1 hc with h' | ⟨g, hg, e, -⟩
  · exact h'.1
  · exact absurd e (h g hg)

theorem giving_caller {x : Option Nat} {g : NKey → List (Atom × Query)} {E : Eff} (hg : ∀ k, ∀ e ∈ g k, e.1 ≠ .caller) (hE : ∀ e ∈ E.gain, e.1 ≠ .caller) :
    ∀ e ∈ (giving x g E).gain, e.1 ≠ .caller := by
  cases x with
  | none => exact hE
  | some n =>
    intro e he
    simp only [giving, Eff.also, forget, List.nil_append, List.mem_append] at he
    exact he.elim (hg _ e) (hE e)

theorem place_caller {K : Skel} {d : Opd} (k : NKey) : ∀ e ∈ ofPlace Γ K G d k, e.1 ≠ .caller := fun e he => by
  simp only [ofPlace, List.mem_cons, List.mem_append, List.mem_map] at he
  rcases he with (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> nofun

theorem types_caller {K : Skel} {ts : List Nat} (k : NKey) : ∀ e ∈ ofTypes Γ K G ts k, e.1 ≠ .caller := fun e he => by
  simp only [ofTypes, List.mem_cons, List.mem_map] at he
  rcases he with rfl | rfl | ⟨_, -, rfl⟩ <;> nofun

theorem key_caller {l : List (Atom × Query)} (h : ∀ e ∈ l, e.1.key = none ∧ e.1 ≠ .caller) : ∀ e ∈ l, e.1 ≠ .caller := fun e he => (h e he).2

theorem written_caller {K : Skel} {o : Opd} {e : Option Opd} {m : Option Bool} : ∀ g ∈ (written Γ K G o e m).gain, g.1 ≠ .caller := fun g hg => by
  simp only [written, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨_, -, rfl | rfl⟩ := hg <;> nofun

theorem ending_caller {K : Skel} {A : Type} {l : List A} {c : A → Query} {cover : Bool} {sel : A → Ref → Bool} :
    ∀ g ∈ (ending Γ K l c cover sel).gain, g.1 ≠ .caller := fun g hg => by
  simp only [ending] at hg
  split at hg
  · cases hg
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hg; nofun

theorem newRight_caller {K : Skel} {n : Ref} {m : Mode} {og ft : Ref → Query} : ∀ g ∈ newRight Γ K G n m og ft, g.1 ≠ .caller := fun g hg => by
  simp only [newRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ((((rfl | rfl) | hg) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)
  · nofun
  · nofun
  · split at hg
    · cases List.mem_singleton.1 hg; nofun
    · cases hg
  · nofun
  · nofun

/-- No operation announces a caller. -/
theorem head_caller {K : Skel} {i : Nat} {h : Head Θ Empty} {x : Option Nat} {w : Edge} : ∀ g ∈ (issueEff Γ K G i h x w).gain, g.1 ≠ .caller := by
  have none : ∀ e ∈ ({} : Eff).gain, e.1 ≠ .caller := fun _ h => nomatch h
  have also : ∀ {k : Atom → Query} {E : Eff}, (∀ e ∈ E.gain, e.1 ≠ .caller) → ∀ e ∈ ((Eff.mk k []).also E).gain, e.1 ≠ .caller := fun h e he =>
    h e (by simpa [Eff.also] using he)
  cases w with
  | casFailure => cases h <;> first | exact none | exact giving_caller place_caller none
  | normal =>
    cases h with
    | value τ v => exact giving_caller (fun k e he => by
        simp only [ofLit, List.mem_cons, List.mem_append, List.mem_map] at he
        rcases he with (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> nofun) none
    | pure => exact giving_caller types_caller none
    | readV | observe => exact giving_caller place_caller none
    | write | store => exact written_caller
    | rmw => exact giving_caller types_caller written_caller
    | cas => exact giving_caller place_caller written_caller
    | endV => exact ending_caller
    | fin e => cases e with
      | endV => exact ending_caller
      | release => exact fun _ h => nomatch h
    | release | follow | mutex => exact fun _ h => nomatch h
    | derive d m =>
      refine also (giving_caller (fun k e he => ?_) newRight_caller)
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
      rcases he with (rfl | rfl) | ⟨_, -, rfl⟩ <;> nofun
    | split d rs =>
      refine also (giving_caller (fun k e he => ?_) fun e he => ?_)
      · simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at he
        rcases he with rfl | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩ <;> nofun
      · obtain ⟨_, -, he⟩ := List.mem_flatMap.1 he; exact newRight_caller e he
    | transfer o d =>
      intro e he
      simp only [issueEff, headEff, transferring, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain ((⟨_, -, (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩⟩ | ⟨_, -, _, -, rfl⟩) | ⟨_, -, rfl | rfl | rfl⟩) := he <;> nofun
    | depend d y =>
      intro e he
      simp only [issueEff, headEff, List.mem_flatMap, List.mem_map] at he
      obtain ⟨_, -, _, -, rfl⟩ := he; nofun
    | install y d =>
      intro e he
      simp only [issueEff, headEff, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
      obtain (⟨_, -, ⟨_, -, rfl | rfl⟩ | ⟨_, -, rfl⟩⟩ | ⟨_, -, rfl | rfl⟩) := he <;> nofun
    | pin d =>
      refine also (giving_caller (fun k e he => ?_) fun e he => ?_)
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
        rcases he with (rfl | rfl) | ⟨_, -, rfl⟩ <;> nofun
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; nofun
    | unpin => exact fun _ h => nomatch h
    | join => exact none
    | ext y => exact y.elim

theorem creating_caller {K : Skel} {i : Nat} {u : UnitDecl} : ∀ g ∈ (creating Γ K G i u).gain, g.1 ≠ .caller := fun g hg => by
  simp only [creating, Eff.also, rebinds, List.nil_append, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with ⟨p, hp, h⟩ | ((⟨_, -, rfl | rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, (((rfl | rfl) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩⟩) | ⟨_, -, rfl | rfl | rfl⟩
  · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (lasts_sub hp); cases h
  all_goals nofun

theorem mem_obls {c : Obl} (h : c ∈ (match n.cur with
    | .run i => (D.headAt i).elim [] (demands Γ D.skel G i)
    | .opening i => ((D.skel.declAt i).bind (·.unit)).elim [] fun u => creation Γ D.skel G i u n.kont
    | .close _ _ (.fin e :: _) => endObls Γ D.skel G recorded true e
    | .close _ A [] => if A.made then freeing Γ D.skel G A.pos else []
    | .done => if n.kont = [] then exiting Γ D.skel G else []
    | _ => [])) : c ∈ D.obls Γ G n := by
  simp only [Plan.obls, oblsAt, List.cons_append, List.mem_cons, List.mem_append]
  exact .inr (.inr h)

theorem Joined.bound {m : Pair Θ Empty} (h : Joined ρ val m) (x : Option Nat) (res : Option LVal) : Joined ρ (bound val x res) m := by
  have : ∀ k, (∀ y, k ≠ nVar y) → Ern.ControlFlow.bound val x res k = val k := fun k hk => by
    unfold Ern.ControlFlow.bound given'
    split
    · exact ite_eq_right fun ⟨y, _, e⟩ => hk y e
    · rfl
  exact h.congr (fun r _ y => this _ (by simp [nCap, nVar])) (this _ (by simp [nKept, nVar]))

theorem bound_pay (x : Option Nat) (res : Option LVal) : Ern.ControlFlow.bound val x res nPay = val nPay := by
  unfold Ern.ControlFlow.bound given'
  split
  · exact ite_eq_right fun ⟨y, _, e⟩ => by simp [nPay, nVar] at e
  · rfl

theorem stk_kept {d : Demand Θ} {st' : Shared} {ob : Obs} {w : Edge × Option LVal} (hp : Rep Γ D.skel Θ G D.Read ρ val st t) (hs : Succ 0 d st ob w st')
    (hd : d.Inner) : st'.S.stk 0 = st.S.stk 0 := by
  have := succ_stk hp.inv.kernel hs
  cases d <;> first | exact this 0 | exact hd.elim

/-- **The demand of a control without local step** (B1.2, B3.6.3, B3.6.4): with the guaranteed obligations of its node, it is formed,
legal, without the failure of an O14, and each of its successes on the typed machine follows an edge whose announced effect gives the
truths of the state after it. -/
theorem Track.request {P : Program Θ Empty} (hT : Track Γ G D ρ val n q st t) (hG : G.Sound Θ) (hS : Served Γ G D P n q st)
    (ho : ∀ c ∈ D.obls Γ G n, c.2.True t) (hu : q.phase.User) (ht : tauStep q = none) (hnt : q.cur ≠ .run .trap) (hnd : ¬ q.Done) :
    ∃ d, Ern.ControlFlow.request P q = some (.core d) ∧ Legal 0 d st ∧ ¬ Fails 0 d st ∧ ∀ ob w st', Adm .typed d st ob → Succ 0 d st ob w st' →
      ∃ e ∈ D.skel.succ n, ∃ ρ' val', Track Γ G D ρ' val' e.2 (resumeDone P q w.1 w.2) st' ((edgeEff Γ D.skel G D.headAt n e.1).tick t) := by
  rcases hT.still ho hu ht with h | h | ⟨h, x, a, f, i, hc, hn, a₀, f₀, hi⟩ | ⟨i, A, p, u, hc, hn, hAu, hF⟩ | ⟨wy, F, A, e, t₀, t', hc, hn⟩ | ⟨wy, F, A, u, hc, hn, hAu, hF⟩
  · exact absurd h hnd
  · exact absurd h hnt
  · -- an operation of the plan
    obtain ⟨hs, -, -, -, hhd⟩ := op_site (Γ := Γ) hi
    obtain ⟨d, h₁, h₂, h₃, -, h₄⟩ := hT.rep.head hG hT.env hi (fun c hc' => ho c (mem_obls (by rw [hn]; simp only; rw [hhd]; exact hc')))
      (hS.backed i h hn hhd) hT.ended
    have hreq : Ern.ControlFlow.request P q = some (.core d) := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      cases hc; cases ph <;> first | exact h₁ | exact hu.elim
    have hin : d.Inner := by
      have hnj : ∀ k, d ≠ .join k := by
        rintro k rfl
        cases h with
        | join => exact absurd (ho (.unsupported, .ff) (mem_obls (by rw [hn]; simp only; rw [hhd]; simp [demands]))) Query.true_ff
        | fin e =>
          cases e <;>
            (simp only [Head.request, EndOp.request, Option.map_map, Option.map_eq_some_iff] at h₁; obtain ⟨_, -, h⟩ := h₁; cases h)
        | _ => simp [Head.request, Option.bind_eq_some_iff] at h₁
      have hnb := head_not_boot h₁
      have hnc := head_not_call h₁
      have hns := head_stays h₁
      have hnm : ∀ op, d ≠ .mutex op := by
        rintro op rfl
        cases h with
        | mutex => exact absurd (ho (.unsupported, .ff) (mem_obls (by rw [hn]; simp only; rw [hhd]; simp [demands]))) Query.true_ff
        | fin e =>
          cases e <;>
            (simp only [Head.request, EndOp.request, Option.map_map, Option.map_eq_some_iff] at h₁; obtain ⟨_, -, h⟩ := h₁; cases h)
        | _ => simp [Head.request, Option.bind_eq_some_iff] at h₁
      cases d <;> first
        | trivial | exact absurd rfl (hnj _) | exact absurd rfl (hnm _) | exact absurd trivial hnb | exact absurd rfl (hnc.1 _ _) | exact absurd rfl hnc.2 | exact absurd hns id
    refine ⟨d, hreq, h₂, h₃, fun ob w st' had hs' => ?_⟩
    obtain ⟨ρ', h₅, h₆⟩ := h₄ ob w st' had hs'
    have hw := (succ_parts hs').2.2.1
    rcases hT.at_.done (P := P) (S := st.S) (o := ob) (obls_no_call ho) hu hreq with ⟨-, -, hnn, -⟩ | ⟨-, -, hnn⟩ | ⟨e, he, hat, -, hiss⟩
    · rw [hnn] at hn; cases hn
    · rw [hnn] at hn; cases hn
    rw [← hw] at hat hiss
    refine ⟨e, he, ρ', bound val x w.2, ?_⟩
    obtain ⟨s, ks⟩ := n
    simp only at hn; subst hn
    have hk : e.2.kont = ks := by
      simp only [Skel.succ, hs] at he
      rcases List.mem_cons.1 he with rfl | he
      · rfl
      · split at he
        · cases List.mem_singleton.1 he; rfl
        · cases he
    rw [show edgeEff Γ D.skel G D.headAt ⟨.run i, ks⟩ e.1 = issueEff Γ D.skel G i h x w.1 from hiss ▸ edgeEff_op (w := w.1) hi]
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc; subst hc
    have hq : resumeDone P ⟨ph, env, pay, .run (.op h x a f), k, nx⟩ w.1 w.2 =
        ⟨ph, bind env x w.2, pay, .run (match w.1 with | .normal => .skip | .casFailure => a), k, nx⟩ := by
      cases ph <;> first | rfl | exact hu.elim
    rw [hq] at hat ⊢
    exact ⟨h₅, hT.env.bind x w.2, (bound_pay x w.2).trans hT.pay, hat, fun m hm => ((hT.joined m (by
        simpa [paired, hk] using hm)).bound x w.2).keeps hT.rep.names h₆.units,
      fun k' o hk' ho' => by
        rcases h₆.pins k' o ho' with h | ⟨rfl, rfl, d', rfl⟩
        · exact hT.ended k' o hk' h
        · exact hS.ended _ d' rfl hhd hk',
      fun hc' => by rw [stk_kept hT.rep hs' hin]; exact hT.caller (caller_kept head_caller hc')⟩
  · -- the O14 of an automatic unit
    have hd : (D.skel.declAt i).bind (·.unit) = some u := by have := hF.decl; simp only at this; rw [this]; exact hAu
    obtain ⟨hlt, hsh, -, -⟩ := unit_site (Γ := Γ) hd
    have hcr : ∀ c ∈ creation Γ D.skel G i u n.kont, c.2.True t := fun c hc' => ho c (mem_obls (by rw [hn]; simp only; rw [hd]; exact hc'))
    simp only [creation, List.forall_mem_append, List.forall_mem_cons] at hcr
    obtain ⟨⟨h₁, h₂⟩, -, -, -, h₆, -⟩ := hcr
    obtain ⟨a₁, p₁, i₁, j₁, hr₁, -⟩ := hT.rep.modifying hT.env h₁
    obtain ⟨a₂, p₂, i₂, j₂, hr₂, -⟩ := hT.rep.modifying hT.env h₂
    have hurq : u.request q.env = some (.alloc j₁ j₂ u.shape : Demand Θ) := by simp [UnitDecl.request, hr₁.eval, hr₂.eval]
    have hreq : Ern.ControlFlow.request P q = some (.core (.alloc j₁ j₂ u.shape)) := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc hurq; subst hc
      cases ph <;> first | exact hu.elim | (show (A.decl.unit.bind (·.request env)).map Req.core = _; rw [hAu]; simp [hurq])
    obtain ⟨g₁, g₂⟩ := hS.room _ _ _ hreq
    refine ⟨_, hreq, ⟨g₁, encap_of_no_entry hT.rep.lib g₁, trivial⟩, g₂, fun ob w st' _ hs' => ?_⟩
    have hw : w = (.normal, some (.desig st.S.A.length st.S.P.length)) := (succ_parts hs').2.2.1
    rcases hT.at_.done (P := P) (S := st.S) (o := ob) (obls_no_call ho) hu hreq with ⟨-, -, hnn, -⟩ | ⟨-, -, hnn⟩ | ⟨e, he, hat, -, -⟩
    · rw [hnn] at hn; cases hn
    · rw [hnn] at hn; cases hn
    rw [← (succ_parts hs').2.2.1] at hat
    obtain ⟨hv₁, hv₂, -⟩ := vacant_true h₆
    have hkd : ∀ q < u.shape.length, Kinded Θ G (kindOf Γ D.skel ⟨i + 1, q, false⟩) (st.S.P.length + q) := fun q hq =>
      hS.kinds i hn q (by rw [hsh]; exact hq)
    have hrep := advance_alloc hG hT.rep hs' hd hr₂ hkd hv₁ hv₂
    have hiu : i ∈ unitSites D.skel := by obtain ⟨d, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hd; exact mem_unitSites.2 ⟨d, u, h₁, h₂⟩
    refine ⟨e, he, ρ.renewed i st.S.flat.A.length 1 (some st.S.flat.P.length), parted val u.parts st.S.flat.A.length st.S.flat.P.length, ?_⟩
    have hsn := single_of ho
    have hfp := frames_paired hT.at_
    obtain ⟨s, ks⟩ := n
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hn hc; subst hn hc
    have hdc : D.skel.declAt i = some A.decl := hF.decl
    simp only [Skel.succ, hdc, hAu, Option.isNone_some, Bool.false_eq_true, ite_false, Option.isSome_some, List.mem_singleton] at he
    subst he
    have heff : edgeEff Γ D.skel G D.headAt ⟨.opening i, ks⟩ .ok = creating Γ D.skel G i u := by simp only [edgeEff, hd]
    have hcd : A.created env w.2 = some (u.designate env st.S.A.length st.S.P.length, ⟨st.S.P.length, st.S.A.length, j₂⟩) := by
      rw [hw]; simp [Activation.created, hAu, hr₂.eval, LVal.desig?]
    have hq : resumeDone P ⟨ph, env, pay, .opening A p, k, nx⟩ w.1 w.2 = ⟨ph, u.designate env st.S.A.length st.S.P.length, pay, .run p,
        .scope { A with unit := some ⟨st.S.P.length, st.S.A.length, j₂⟩ } :: k, nx⟩ := by
      cases ph <;> first | exact hu.elim | simp only [resumeDone, hcd]
    rw [hq] at hat ⊢
    rw [heff]
    have hpv : ∀ k, (∀ y, k ≠ nVar y) → parted val u.parts st.S.flat.A.length st.S.flat.P.length k = val k := fun k hk => by
      unfold parted; split
      · exact absurd rfl (hk _)
      · rfl
    refine ⟨hrep, hT.env.parted, (hpv _ (by simp [nPay, nVar])).trans hT.pay, hat, fun m hm => ?_, fun k o hk' ho' => hT.ended k o hk' ho',
      fun hc' => by rw [stk_kept hT.rep hs' trivial]; exact hT.caller (caller_kept creating_caller hc')⟩
    have hm : m ∈ ({ frm := ⟨i, [], [], true⟩, act := { A with unit := some ⟨st.S.P.length, st.S.A.length, j₂⟩ } } : Pair Θ Empty) :: pairK ks k := by
      simpa [paired, pairK] using hm
    rcases List.mem_cons.1 hm with rfl | hm
    · refine ⟨fun u' h => ?_, fun c h => absurd (show c ∈ List.zip [] A.acts from h) (by simp), nofun⟩
      cases h
      exact ⟨by simp [Naming.renewed]; rfl, fun k hk => by
        have := Naming.renewed_new (ρ := ρ) (i₀ := i) (m := st.S.flat.A.length) (n := 1) (b := some st.S.flat.P.length) (k := 0) Nat.zero_lt_one
        rw [this] at hk; cases hk; rfl⟩
    · have hj := hT.joined m (List.mem_append_right _ hm)
      have hne : m.frm.pos + 1 ≠ i + 1 := fun e => by
        have := hsn.1
        rw [← hfp] at this
        simp only [paired, pairC, List.cons_append, List.nil_append, List.map_cons, List.map_map, List.nodup_cons] at this
        exact this.1 (List.mem_map.2 ⟨m, hm, Nat.succ.inj e⟩)
      refine ⟨fun u' h => ?_, (hj.congr (fun r _ y => hpv _ (by simp [nCap, nVar])) (hpv _ (by simp [nKept, nVar]))).caps,
        (hj.congr (fun r _ y => hpv _ (by simp [nCap, nVar])) (hpv _ (by simp [nKept, nVar]))).kept⟩
      obtain ⟨k₁, k₂⟩ := hj.unit u' h
      exact ⟨by simp only [Naming.renewed]; rw [ite_eq_right hne]; exact k₁, fun k hk => k₂ k (by rw [Naming.renewed_aut hne] at hk; exact hk)⟩
  · -- an end of rights of a closing
    obtain ⟨d, h₁, h₂, hin, h₃, h₄, -, h₅⟩ := hT.rep.finish hG hT.env (own := true) (e := e) (R := recorded)
      fun c hc' => ho c (mem_obls (by rw [hn]; exact hc'))
    have hreq : Ern.ControlFlow.request P q = some (.core d) := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc h₁; subst hc
      cases ph <;> first | exact hu.elim | (show (e.request env).map Req.core = _; rw [h₁]; rfl)
    refine ⟨d, hreq, h₂, h₃, fun ob w st' _ hs' => ?_⟩
    have hw : w = (.normal, none) := (succ_parts hs').2.2.1.trans (h₄ _ _)
    rcases hT.at_.done (P := P) (S := st.S) (o := ob) (obls_no_call ho) hu hreq with ⟨-, -, hnn, -⟩ | ⟨-, -, hnn⟩ | ⟨e', he, hat, -, -⟩
    · rw [hnn] at hn; cases hn
    · rw [hnn] at hn; cases hn
    rw [← (succ_parts hs').2.2.1] at hat
    refine ⟨e', he, ρ, val, ?_⟩
    obtain ⟨s, ks⟩ := n
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hn hc; subst hn hc
    simp only [Skel.succ, List.mem_singleton] at he
    subst he
    have hq : resumeDone P ⟨ph, env, pay, .close wy A (.fin e :: t'), k, nx⟩ w.1 w.2 = ⟨ph, env, pay, .close wy A t', k, nx⟩ := by
      cases ph <;> first | exact hu.elim | rfl
    rw [hq] at hat ⊢
    exact ⟨h₅ ob w st' hs' 0 none, hT.env, hT.pay, hat, fun m hm => hT.joined m (by simpa [paired, pairC, todos] using hm), hT.ended,
      fun hc' => by
        rw [stk_kept hT.rep hs' hin]
        exact hT.caller (caller_kept (head_caller (i := 0) (h := .fin e) (x := none) (w := .normal)) hc')⟩
  · -- the O13 of an automatic unit
    have hmd : F.made = true := by rw [hF.made, hAu]; rfl
    have hpr : ({ frm := F, act := A, caps := [] } : Pair Θ Empty) ∈ paired n q := by
      unfold paired; rw [hn, hc]; exact List.mem_append_left _ (by simp [pairC, todos])
    obtain ⟨hb, ha⟩ := (hT.joined _ hpr).unit u hAu
    obtain ⟨hl, hur, hpin⟩ := ready_free hT.rep hG.ends hG.freeable hb ha fun c hc' => ho c (mem_obls (by rw [hn]; simp only [hmd, ite_true]; exact hc'))
    have hreq : Ern.ControlFlow.request P q = some (.core (.free u.root u.auth)) := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc; subst hc
      cases ph <;> first | exact hu.elim | (show A.unit.map _ = _; rw [hAu]; rfl)
    refine ⟨_, hreq, hl, id, fun ob w st' _ hs' => ?_⟩
    obtain ⟨h₁, h₂, h₃, -, -⟩ := succ_parts hs'
    rcases hT.at_.done (P := P) (S := st.S) (o := ob) (obls_no_call ho) hu hreq with ⟨-, -, hnn, -⟩ | ⟨-, -, hnn⟩ | ⟨e, he, hat, -, -⟩
    · rw [hnn] at hn; cases hn
    · rw [hnn] at hn; cases hn
    rw [← h₃] at hat
    have h₁ : st'.S = st.S.set (freeEff (st.S.view 0) u.root) := h₁
    have hflat : st'.S.flat = freeEff st.S.flat u.root := by rw [h₁, hT.rep.solo.view]; exact flat_set rfl
    have hrep := advance_ending hG hT.rep hs' trivial hflat (l := [()]) (c := fun _ => .tt) (cover := true) (sel := fun _ => ofUnit F.pos) (x := ())
      (List.mem_singleton_self _) (fun _ => ⟨fun _ => rfl, fun _ => Query.true_tt⟩) (hT.rep.falls_unit hb) (fun h => nomatch h) (fallen_free hT.rep) hpin
      fun m v hm => by
        rw [h₂] at hm
        have hm : (if m ∈ ([] : List Nat) ∨ _ then none else st.V m) = some v := hm
        split at hm
        · cases hm
        · exact hm
    refine ⟨e, he, ρ, val, ?_⟩
    have hold := hT.joined
    obtain ⟨s, ks⟩ := n
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hn hc; subst hn hc
    simp only [Skel.succ, hmd, ite_true, List.mem_singleton] at he
    subst he
    have heff : edgeEff Γ D.skel G D.headAt ⟨.close wy F [], ks⟩ .ok = ending Γ D.skel [()] (fun _ => .tt) true (fun _ => ofUnit F.pos) := by
      simp only [edgeEff, hmd, ite_true]
    have hq : resumeDone P ⟨ph, env, pay, .close wy A [], k, nx⟩ w.1 w.2 = ⟨ph, env, pay, .close wy { A with unit := none } [], k, nx⟩ := by
      cases ph <;> first | exact hu.elim | rfl
    rw [hq] at hat ⊢
    rw [heff]
    refine ⟨hrep, hT.env, hT.pay, hat, fun m hm => ?_, hT.ended, fun hc' => by
      rw [stk_kept hT.rep hs' trivial]; exact hT.caller (caller_kept ending_caller hc')⟩
    have hm : m ∈ ({ frm := { F with made := false }, act := { A with unit := none }, caps := [] } : Pair Θ Empty) :: pairK ks k := by
      simpa [paired, pairC, todos] using hm
    rcases List.mem_cons.1 hm with rfl | hm
    · exact ⟨nofun, nofun, nofun⟩
    · exact hold m (List.mem_append_right _ hm)

end
end Ern.ControlFlow
