import Ern.ControlFlow.Bindings

/-!
# The obligations of a point give the legality of its request (B1.1.6, B3.6.3, B3.6.6)

* `Rep`: a state whose names, roles, values and contents have the facts of the judgment;
* `ready_*`: for each operation of the plan, the obligations that the judgment guarantees give a formed and legal request.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## One context (S2 C2, C3) -/

/-- Only the context 0 has frames, at most two (S1 §39): the entry frame and that of its caller. -/
structure Solo (S : SC) : Prop where
  live : S.Live 0
  short : (S.stk 0).length ≤ 2
  alone : ∀ d, d ≠ 0 → S.stk d = []

theorem Solo.frames {S : SC} (h : Solo S) : S.frames = S.stk 0 := by
  have hlt : 0 < S.C.length := by
    have := h.live; unfold SC.Live at this
    cases hc : S.C[0]? with
    | none => rw [hc] at this; exact this.elim
    | some _ => exact lt_of_getElem? hc
  obtain ⟨n, hn⟩ : ∃ n, S.C.length = n + 1 := ⟨S.C.length - 1, by omega⟩
  unfold SC.frames
  rw [hn, List.range_succ_eq_map, List.flatMap_cons]
  have : (List.map Nat.succ (List.range n)).flatMap S.stk = [] :=
    List.flatMap_eq_nil_iff.2 fun d hd => by obtain ⟨e, -, rfl⟩ := List.mem_map.1 hd; exact h.alone _ (Nat.succ_ne_zero _)
  rw [this, List.append_nil]

/-- The view of the only context is the state (S2 C2). -/
theorem Solo.view {S : SC} (h : Solo S) : S.view 0 = S.flat := by
  have : (S.view 0).F = S.frames := by
    rw [SC.view_F_live h.live, h.frames]
    have : (S.stk 0).filter (fun f => decide (f ∉ S.stk 0)) = [] := List.filter_eq_nil_iff.2 fun f hf => by simp [hf]
    rw [this, List.append_nil]
  rw [SC.view_eq, this]; rfl

/-! ## The represented points -/

/-- A state represented by the truths `t` under the names `ρ` and the values `val` (B3.6.1). -/
structure Rep (Γ : Decls) (K : Skel) (Θ : Contracts) (G : Rules) (N : NKey → Prop) (ρ : Naming) (val : NKey → Option LVal)
    (st : Shared) (t : Atom → Bool) : Prop where
  names : Names Γ K Θ G ρ st.S.flat
  roles : Roles Γ K G ρ st.S.flat t
  keys : Keys Γ K Θ G N ρ val t
  solo : Solo st.S
  inv : ContentInv Θ st
  lib : st.L = ⟨[], []⟩
  valid : ∀ l v, st.V l = some v → Θ.Valid l v
  due : ∀ l i v, ρ.plc Γ K l = some i → st.V i = some v → G.owes (Θ.ty i) v = true → t (.due l) = true

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {N : NKey → Prop} {ρ : Naming} {val : NKey → Option LVal}
  {st : Shared} {t : Atom → Bool}

theorem Rep.wf (h : Rep Γ K Θ G N ρ val st t) : WF3 st.S.flat := h.inv.kernel.1.1.2
theorem Rep.i1 (h : Rep Γ K Θ G N ρ val st t) : I1 st.S.flat := h.inv.kernel.1.2.1.1.1
theorem Rep.i2 (h : Rep Γ K Θ G N ρ val st t) : I2 st.S.flat := h.inv.kernel.1.2.1.1.2.1
theorem Rep.i3 (h : Rep Γ K Θ G N ρ val st t) : I3 st.S.flat := h.inv.kernel.1.2.1.1.2.2.1
theorem Rep.origins (h : Rep Γ K Θ G N ρ val st t) : Origins st.S.flat := ⟨h.wf.origins, h.i2⟩

theorem Rules.Belongs.valid (hv : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v) {τ v l : Nat} (h : G.Belongs Θ τ v)
    (hl : Θ.ty l = τ) : Θ.Valid l v := by
  rcases h with h | ⟨l', h₁, h₂⟩
  · exact hv l v (hl ▸ h)
  · exact (Θ.ty_law l' l (h₁.trans hl.symm) v).1.1 h₂

/-- The values of a list of leaves, taken by position. -/
theorem allOf_assoc {f g : Ref → Nat} : ∀ {ls : List Ref} {vs : List Nat}, G.AllOf Θ (ls.map g) vs →
    vs.length = ls.length ∧ ∀ l v, assoc (ls.map f) vs l = some v → ∃ q ∈ ls, f q = l ∧ G.Belongs Θ (g q) v
  | [], [], _ => ⟨rfl, nofun⟩
  | q :: ls, v :: vs, h => by
    obtain ⟨h₁, h₂⟩ := allOf_assoc (f := f) (ls := ls) h.2
    refine ⟨by simp [h₁], fun l w hw => ?_⟩
    simp only [List.map_cons, assoc] at hw
    split at hw
    · rename_i e; cases hw; exact ⟨q, List.mem_cons_self, e.symm, h.1⟩
    · obtain ⟨q', hq, h₃⟩ := h₂ l w hw; exact ⟨q', List.mem_cons_of_mem _ hq, h₃⟩
  | [], _ :: _, h | _ :: _, [], h => h.elim

theorem allows_modify {s : S3} {a l : Nat} (h : Access.Allows (effective s a l) .modify) : effective s a l = some .modify := by
  cases he : effective s a l with
  | none => rw [he] at h; exact h.elim
  | some m => rw [he] at h; rcases h with h | h
              · cases h
              · rw [h]

theorem allows_some {s : S3} {a l : Nat} {m : Mode} (h : Access.Allows (effective s a l) m) : effective s a l ≠ none := by
  intro he; rw [he] at h; exact h.elim

variable (hp : Rep Γ K Θ G N ρ val st t) {env : Env} (he : Gives env val)
include hp

omit hp in
/-- The leaves of a usable place are usable. -/
theorem Rep.leaf_usable {p l : Nat} (hu : st.S.flat.Usable p) (hl : l ∈ region st.S p) : LeafOfUsable st.S.flat l :=
  ⟨p, List.mem_range.2 hu.lt, hu, hl⟩

theorem Rep.deps {p l : Nat} (hu : st.S.flat.Usable p) (hl : l ∈ region st.S p) : DepsValid st.S.flat l := by
  obtain ⟨-, -, hpl⟩ := mem_footprint.1 hl
  have hul : st.S.flat.Usable l := usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hpl hu
  exact fun q _ hq x hx => hp.i3 q (usable_of_part hp.wf hq hul) x hx

theorem Rep.no_protocol {c a : Nat} {p : Ref} {j : Nat} (hj : ρ.plc Γ K p = some j) :
    ProtocolOK (Θ := Θ) st c a (region st.S j) := fun l hl hs => by
  obtain ⟨q, -, hq⟩ := (hp.names.footprint hj).1 hl
  exact absurd hs (hp.names.kinds _ _ hq).plain

/-- A content that owes nothing may end (B2.3.2, B3.7.3). -/
theorem Rep.may_end (hd : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) →
      Θ.EndAdmissible pt (.place q ls) k) {p : Ref} {j : Nat} (hj : ρ.plc Γ K p = some j)
    (h : ∀ l ∈ Γ.leaves K p, t (.due l) ≠ true) {pt : EndPoint} {k : Boundary} : Θ.EndAdmissible pt (partAt st j) k := by
  refine hd _ _ _ _ fun x hx v hv => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
  obtain ⟨q, hq, hql⟩ := (hp.names.footprint hj).1 hl
  cases ho : G.owes (Θ.ty l) v with
  | false => rfl
  | true => exact absurd (hp.due _ _ _ hql hv ho) (h q hq)

/-- What the access in `Observe` gives (S1 §66.1, §66.2). -/
theorem Rep.reaching {R : Ref → Ref → Query} {o : Opd} (he : Gives env val) (h : ∀ c ∈ reaching Γ K G R o, c.2.True t) :
    ∃ a p i j, Resolves Γ K ρ env t o a p i j ∧ st.S.flat.Usable j ∧ st.S.flat.ExercisableAt i .observe ∧
      ∀ l ∈ region st.S j, Access.Allows (effective st.S.flat i l) .observe := by
  simp only [Ern.ControlFlow.reaching, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := h
  obtain ⟨a, p, i, j, hr⟩ := resolved_sound hp.names hp.keys he h₀
  rw [hr.forPlace, Query.true_fact, hp.roles.live (Naming.plc_store hr.plc)] at h₁
  rw [hr.forRight hp.names] at h₂ h₃
  rw [hr.leafAll] at h₃
  obtain ⟨j', hj', hu⟩ := h₁
  rw [hr.plc] at hj'; cases hj'
  exact ⟨a, p, i, j, hr, hu, exercise_sound hp.names hp.roles hp.origins hr.aut h₂,
    allows_place hp.names hp.roles hp.origins hr.aut hr.plc h₃⟩

/-- What the access in `Modify` gives (S1 §43). -/
theorem Rep.modifying {R : Ref → Ref → Query} {o : Opd} (he : Gives env val) (h : ∀ c ∈ modifying Γ K G R o, c.2.True t) :
    ∃ a p i j, Resolves Γ K ρ env t o a p i j ∧ st.S.flat.Usable j ∧ Grounds st.S.flat .modify j i := by
  simp only [Ern.ControlFlow.modifying, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := h
  obtain ⟨a, p, i, j, hr⟩ := resolved_sound hp.names hp.keys he h₀
  rw [hr.forPlace, Query.true_fact, hp.roles.live (Naming.plc_store hr.plc)] at h₁
  rw [hr.forRight hp.names] at h₂ h₃
  rw [hr.leafAll] at h₃
  obtain ⟨j', hj', hu⟩ := h₁
  rw [hr.plc] at hj'; cases hj'
  exact ⟨a, p, i, j, hr, hu, grounds_sound hp.names hp.roles hp.origins hr.aut hr.plc h₂ h₃⟩

/-- An operand gives contents of the types `ts` (B1.4.2–5). -/
theorem Rep.fits (he : Gives env val) {e : Opd} {ts : List Nat} (h : (fitsAt G e ts).True t) :
    ∃ vs, e.eval env = some (.data vs) ∧ G.AllOf Θ ts vs := by
  unfold fitsAt at h
  split at h
  · exact ⟨_, rfl, Rules.validAll_allOf (Query.true_when.1 h)⟩
  · obtain ⟨vs, h₁, h₂⟩ := hp.keys.fits _ _ (Query.true_fact.1 h)
    exact ⟨vs, by rw [← he.eval]; exact h₁, h₂⟩
  · exact absurd h Query.true_ff

/-! ## O9, O10, O1 and O3 -/

include he in
/-- **O9** (S1 §66; S2 C42; B1.4.6). -/
theorem ready_readV {X : Type} {i : Nat} {d : Opd} (h : ∀ c ∈ demands Γ K G i (.readV d : Head Θ X), c.2.True t) :
    ∃ r, (Head.readV d : Head Θ X).request env = some (.core r) ∧ Legal 0 r st := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, -⟩ := h
  obtain ⟨a, p, i, j, hr, hu, hx, ha⟩ := hp.reaching he h₀
  have hinit : ∀ l ∈ region st.S j, st.S.I l = .init := fun l hl => by
    unfold filled at h₁
    rw [hr.leafAll] at h₁
    obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
    obtain ⟨l', hl', -, -, h⟩ := (hp.roles.ini (Naming.plc_store hql)).1 (Query.true_fact.1 (h₁ q hq))
    rw [hql] at hl'; cases hl'; exact h
  have hk : KPre 0 (.readV i j : Demand Θ) st := by
    show Read3Pre (st.S.view 0) i (region st.S j)
    rw [hp.solo.view]
    exact ⟨fun l => Rep.leaf_usable hu, hinit, hx, fun l hl => allows_some (ha l hl), fun l => hp.deps hu⟩
  refine ⟨.readV i j, by simp [Head.request, hr.eval], hk, encap_of_no_entry hp.lib hk, hu, hp.no_protocol hr.plc, ?_, ?_⟩
  · intro l hl hat
    obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
    unfold ordinary at h₂
    rw [hr.forPlace, Query.true_imp, Query.true_when, hr.forRight hp.names, Query.true_and, hr.leafAll] at h₂
    obtain ⟨g₁, g₂⟩ := h₂ (List.any_eq_true.2 ⟨q, hq, (hp.names.kinds _ _ hql).atomic.2 hat⟩)
    rw [hp.solo.view]
    exact ⟨exercise_sound hp.names hp.roles hp.origins hr.aut g₁,
      allows_modify (allows_place hp.names hp.roles hp.origins hr.aut hr.plc g₂ l hl)⟩
  · intro l hl ho
    obtain ⟨-, hleaf, hpl⟩ := mem_footprint.1 hl
    have hc : ContentLeaf Θ st.S l := ⟨hleaf, usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hpl hu, hinit l hl, ho⟩
    cases hv : st.V l with
    | none => exact absurd hv ((hp.inv.stored.vInvO l).2 hc)
    | some v => exact hp.valid l v hv

/-- The contents of a write are those of the leaves of its place, and keep the stored authorities (B1.4.2–5). -/
theorem Rep.writes {o e : Opd} {a p : Ref} {i j : Nat} (he : Gives env val)
    (hv : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v) (hr : Resolves Γ K ρ env t o a p i j)
    (h : (typed Γ K G o e).2.True t) (hc : ∀ l ∈ region st.S j, Ordinary Θ l → ∀ b, ¬ HeldBy st.S b l) :
    ∃ vs, e.eval env = some (.data vs) ∧ WriteOK (Θ := Θ) st.S (region st.S j) vs := by
  unfold typed at h
  rw [hr.forPlace] at h
  obtain ⟨vs, h₁, h₂⟩ := hp.fits he h
  obtain ⟨b, h₃, h₄⟩ := hp.names.footprint_eq hr.plc
  obtain ⟨h₅, h₆⟩ := allOf_assoc (f := fun l => b + l.ix) h₂
  have hrg : region st.S j = (Γ.leaves K p).map fun l => b + l.ix := h₄
  refine ⟨vs, h₁, by rw [hrg, h₅, List.length_map], fun l _ v hv' => ?_, fun l hl ho b _ hb => absurd hb (hc l hl ho b)⟩
  rw [hrg] at hv'
  obtain ⟨q, hq, rfl, hb⟩ := h₆ l v hv'
  exact hb.valid hv (hp.names.kinds _ _ (h₃ q hq)).ty.symm

theorem Rep.unheld {o : Opd} {a p : Ref} {i j : Nat} (hr : Resolves Γ K ρ env t o a p i j) (h : (unheld Γ K G o).2.True t) :
    ∀ l ∈ region st.S j, ∀ b, ¬ HeldBy st.S b l := by
  rintro l hl b ⟨y, hy, ya, hoy, hh⟩
  obtain ⟨q, hq, hql⟩ := (hp.names.footprint hr.plc).1 hl
  obtain ⟨c, hc⟩ := hp.names.auts b ⟨y, hy, ya⟩
  have hca := (hp.names.autIn _ _ hc).1
  unfold Ern.ControlFlow.unheld at h
  rw [hr.leafAll] at h
  have := Query.true_all.1 (h q hq) c hca
  rw [Query.true_not, Query.true_and, Query.true_fact] at this
  exact this ⟨(hp.roles.held hca (Naming.plc_store hql)).2 ⟨b, y, l, hc, hy, ya, hql, hh⟩,
    (derived_iff hp.names hp.roles hp.origins hc hy ya).2 hoy⟩

include he in
/-- **O10** (S1 §67; B1.4.2–5). -/
theorem ready_write {X : Type} (hv : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v) {i : Nat} {d e : Opd}
    (h : ∀ c ∈ demands Γ K G i (.write d e : Head Θ X), c.2.True t) :
    ∃ r, (Head.write d e : Head Θ X).request env = some (.core r) ∧ Legal 0 r st := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, -, -, h₁, h₂, -⟩ := h
  obtain ⟨a, p, i, j, hr, hu, hg⟩ := hp.modifying he h₀
  obtain ⟨vs, h₃, h₄⟩ := hp.writes he hv hr h₁ fun l hl _ => hp.unheld hr h₂ l hl
  have hmod : ∀ l ∈ region st.S j, effective st.S.flat i l = some .modify := fun l hl => allows_modify (hg.2.2 l hl)
  have hk : KPre 0 (.write i j vs : Demand Θ) st := by
    show Write3Pre (st.S.view 0) i (region st.S j)
    rw [hp.solo.view]
    exact ⟨fun l => Rep.leaf_usable hu, hg.2.1, hmod, fun l hl b _ hb => effective_exclusive hp.i1 (Ne.symm hb) (hmod l hl),
      fun l => hp.deps hu⟩
  exact ⟨.write i j vs, by simp [Head.request, hr.eval, h₃, LVal.data?], hk, encap_of_no_entry hp.lib hk, hu,
    hp.no_protocol hr.plc, h₄⟩

include he in
/-- **O1** (S1 §60). -/
theorem ready_derive {X : Type} {i : Nat} {d : Opd} {m : Mode} (h : ∀ c ∈ demands Γ K G i (.derive d m : Head Θ X), c.2.True t) :
    ∃ r, (Head.derive d m : Head Θ X).request env = some (.core r) ∧ Legal 0 r st := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := h
  obtain ⟨a, p, i, j, hr⟩ := resolved_sound hp.names hp.keys he h₀
  rw [hr.forPlace, Query.true_fact, hp.roles.live (Naming.plc_store hr.plc)] at h₁
  rw [hr.forRight hp.names] at h₂ h₃
  rw [hr.leafAll] at h₃
  obtain ⟨j', hj', hu⟩ := h₁
  rw [hr.plc] at hj'; cases hj'
  have hx := exercise_sound hp.names hp.roles hp.origins hr.aut h₂
  have hal := allows_place hp.names hp.roles hp.origins hr.aut hr.plc h₃
  have hact : st.S.flat.Active i := by cases hx with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
  obtain ⟨y, hy, ya⟩ := hact
  have hin : ∀ l ∈ region st.S j, l ∈ y.footprint := fun l hl => by
    cases he : effective st.S.flat i l with
    | none => exact absurd he (allows_some (hal l hl))
    | some m' => obtain ⟨z, hz, -, hl, -⟩ := effective_some he; rw [hy] at hz; cases hz; exact hl
  have hne : st.S.flat.F ≠ [] := hp.wf.frames.1
  have hk : KPre 0 (.derive i j m : Demand Θ) st := by
    show DerivePre (st.S.view 0) i (region st.S j) m
    rw [hp.solo.view]
    refine ⟨⟨y, hy, ya⟩, hx, hp.i2.ancs_active ⟨y, hy, ya⟩, fun l hl => ?_, fun l hl => ?_, hal, fun b hb => ?_, top_mem hne⟩
    · obtain ⟨g₁, g₂, -⟩ := mem_footprint.1 hl; exact ⟨g₁, g₂⟩
    · simp only [S3.afp, hy]; exact hin l hl
    · cases hz : st.S.flat.A[b]? with
      | none => trivial
      | some z =>
        rintro za hnb ⟨l, hl, hlz⟩
        have hnb := (not_or.1 (mt List.mem_cons.2 hnb))
        exact (new_vs_old hp.i1 hy ya (hin l hl) (hal l hl) hz za hlz hnb.1 hnb.2).symm
  exact ⟨.derive i j m, by simp [Head.request, hr.eval], hk, encap_of_no_entry hp.lib hk, hu⟩

/-! ## The ends (S1 §62, §69, §70) -/

/-- What the selection `sel` ends, among the live identities: the places of a unit rooted in `r` or the parts of `r`, and the storage
that they own. -/
def Falls (Γ : Decls) (K : Skel) (ρ : Naming) (s : S3) (t : Atom → Bool) (sel : Ref → Bool) (r : Nat) : Prop :=
  ∀ q j, ρ.plc Γ K q = some j → s.Usable j → ((gone Γ K sel q).True t ↔ FreedPlace s.P r j)

theorem Rep.covered_usable {i l : Nat} {y : Authority} (hy : st.S.flat.A[i]? = some y) (ya : y.active = true)
    (hl : l ∈ y.footprint) : st.S.flat.Usable l ∧ isLeaf st.S.P l := by
  obtain ⟨h₁, h₂⟩ := hp.wf.footprints _ _ hy l hl
  refine ⟨Classical.byContradiction fun hn => ?_, h₂⟩
  exact hp.inv.kernel.1.2.1.2.2 _ _ hy ya l hn l (mem_footprint.2 ⟨h₁, h₂, h₁, .inl rfl⟩) hl

theorem Rep.lost_iff {cover : Bool} {sel : Ref → Bool} {r : Nat} (hs : Falls Γ K ρ st.S.flat t sel r) {a : Ref} {i : Nat}
    {y : Authority} (ha : ρ.aut a = some i) (hy : st.S.flat.A[i]? = some y) (ya : y.active = true) :
    (lost Γ K cover sel a).True t ↔ (∃ h, y.holder = .place h ∧ FreedPlace st.S.P r h) ∨
      (cover = true ∧ ∃ l ∈ y.footprint, FreedPlace st.S.P r l) := by
  have haa := (hp.names.autIn _ _ ha).1
  unfold lost
  rw [Query.true_or]
  refine or_congr ?_ ?_
  · rw [Query.true_ex]
    constructor
    · rintro ⟨h, hh, h₁⟩
      rw [Query.true_and, Query.true_fact, hp.roles.held haa hh] at h₁
      obtain ⟨⟨i', y', p, e₁, e₂, -, e₃, e₄⟩, h₂⟩ := h₁
      rw [ha] at e₁; cases e₁; rw [hy] at e₂; cases e₂
      have hu : st.S.flat.Usable p := by have := hp.wf.holders _ _ hy ya; rw [e₄] at this; exact this
      exact ⟨p, e₄, (hs _ _ e₃ hu).1 h₂⟩
    · rintro ⟨p, h₁, h₂⟩
      have hu : st.S.flat.Usable p := by have := hp.wf.holders _ _ hy ya; rw [h₁] at this; exact this
      obtain ⟨q, hq⟩ := hp.names.plcs p hu
      refine ⟨q, Naming.plc_store hq, ?_⟩
      rw [Query.true_and, Query.true_fact, hp.roles.held haa (Naming.plc_store hq)]
      exact ⟨⟨i, y, p, ha, hy, ya, hq, h₁⟩, (hs _ _ hq hu).2 h₂⟩
  · cases cover with
    | false => simp
    | true =>
      simp only [ite_true, Query.true_ex, true_and]
      constructor
      · rintro ⟨l, hl, h₁⟩
        rw [Query.true_and, Query.true_fact, hp.roles.foot haa hl] at h₁
        obtain ⟨⟨i', y', p, e₁, e₂, -, e₃, e₄⟩, h₂⟩ := h₁
        rw [ha] at e₁; cases e₁; rw [hy] at e₂; cases e₂
        exact ⟨p, e₄, (hs _ _ e₃ (hp.covered_usable hy ya e₄).1).1 h₂⟩
      · rintro ⟨p, h₁, h₂⟩
        have hu := (hp.covered_usable hy ya h₁).1
        obtain ⟨q, hq⟩ := hp.names.plcs p hu
        refine ⟨q, Naming.plc_store hq, ?_⟩
        rw [Query.true_and, Query.true_fact, hp.roles.foot haa (Naming.plc_store hq)]
        exact ⟨⟨i, y, p, ha, hy, ya, hq, h₁⟩, (hs _ _ hq hu).2 h₂⟩

/-- What the obligations of an end give on the state, for the places `FreedPlace r` that it ends (S1 §69, §70): the active derived
authorities on them, the descendants of what ends, the anchors of what stays, and the pins. -/
theorem Rep.endable {cover : Bool} {sel : Ref → Bool} {r : Nat} {g : Ref} {ig : Nat} (hs : Falls Γ K ρ st.S.flat t sel r)
    (hg : ρ.aut g = some ig) (hga : st.S.flat.Active ig) (h : ∀ c ∈ endable Γ K G cover sel g, c.2.True t) :
    (∀ (k : Nat) (y : Authority), st.S.flat.A[k]? = some y → y.active = true → y.origin ≠ none →
      (∃ l ∈ y.footprint, FreedPlace st.S.P r l) → RightChain st.S.flat ig k ∨ ∃ h, y.holder = .place h ∧ FreedPlace st.S.P r h) ∧
    (∀ (k a : Nat) (y z : Authority), st.S.flat.A[k]? = some y → y.active = true → st.S.flat.A[a]? = some z → z.active = true →
      a ∈ st.S.flat.ancs k →
      ((∃ h, z.holder = .place h ∧ FreedPlace st.S.P r h) ∨ (cover = true ∧ ∃ l ∈ z.footprint, FreedPlace st.S.P r l)) →
      ((∃ h, y.holder = .place h ∧ FreedPlace st.S.P r h) ∨ (cover = true ∧ ∃ l ∈ y.footprint, FreedPlace st.S.P r l))) ∧
    (∀ q, st.S.flat.Usable q → ¬ FreedPlace st.S.P r q → ∀ x ∈ st.S.D q, ∀ y, st.S.flat.A[x]? = some y →
      ¬ ((∃ h, y.holder = .place h ∧ FreedPlace st.S.P r h) ∨ (cover = true ∧ ∃ l ∈ y.footprint, FreedPlace st.S.P r l)) ∧
      (cover = false → y.origin = none → ∀ q', sel q' = true → ∀ l, ρ.plc Γ K q' = some l → isLeaf st.S.P l → l ∉ y.footprint)) ∧
    ∀ l, st.S.flat.Usable l → isLeaf st.S.P l → FreedPlace st.S.P r l → st.S.flat.pin l = false ∧ ¬ Θ.ks.toK.Pinned l := by
  simp only [Ern.ControlFlow.endable, List.forall_mem_cons, Query.true_all, Query.true_imp, Query.true_and, Query.true_or,
    Query.true_not, Query.true_fact, Query.true_ex, Query.true_when, List.mem_filter] at h
  obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h
  have name : ∀ {k : Nat} {y : Authority}, st.S.flat.A[k]? = some y → y.active = true → ∃ c, ρ.aut c = some k ∧
      c ∈ auths Γ K G ∧ t (.act c) = true := fun hy ya => by
    obtain ⟨c, hc⟩ := hp.names.auts _ ⟨_, hy, ya⟩
    have := (hp.names.autIn _ _ hc).1
    exact ⟨c, hc, this, (hp.roles.act this).2 ⟨_, hc, _, hy, ya⟩⟩
  refine ⟨fun k y hy ya hoy ⟨l, hl, hfl⟩ => ?_, fun k a y z hy ya hz za hak hza => ?_, fun q hu hnq x hx y hy => ?_,
    fun l hu hleaf hfl => ?_⟩
  · obtain ⟨c, hc, hca, hct⟩ := name hy ya
    obtain ⟨hul, hleaf⟩ := hp.covered_usable hy ya hl
    obtain ⟨q, hq⟩ := hp.names.plcs l hul
    have := h₁ c hca ⟨hct, (derived_iff hp.names hp.roles hp.origins hc hy ya).2 hoy, q,
      ⟨Naming.plc_store hq, (hp.names.leaf hq).1 hleaf⟩, (hp.roles.foot hca (Naming.plc_store hq)).2 ⟨k, y, l, hc, hy, ya, hq, hl⟩,
      (hs _ _ hq hul).2 hfl⟩
    refine this.imp (chain_iff hp.names hp.roles hp.origins hg hga hc).1 fun h => ?_
    rcases (hp.lost_iff hs hc hy ya).1 h with h | ⟨h, -⟩
    · exact h
    · cases h
  · obtain ⟨c, hc, hca, hct⟩ := name hy ya
    obtain ⟨e, he, hea, -⟩ := name hz za
    refine (hp.lost_iff hs hc hy ya).1 (Classical.byContradiction fun hn => ?_)
    exact h₂ c hca ⟨hct, hn⟩ e hea ⟨(hp.lost_iff hs he hz za).2 hza, (desc_iff hp.names hp.roles hp.origins hca).2
      ⟨k, a, hc, ⟨y, hy, ya⟩, he, hak⟩⟩
  · obtain ⟨y', hy', ya⟩ := hp.i3 q hu x hx
    rw [hy] at hy'; cases hy'
    obtain ⟨c, hc, hca, hct⟩ := name hy ya
    obtain ⟨p, hpq⟩ := hp.names.plcs q hu
    have hps := Naming.plc_store hpq
    have hng : ¬ (gone Γ K sel p).True t := fun h => hnq ((hs _ _ hpq hu).1 h)
    have hns : sel p = false := Bool.eq_false_iff.2 fun h => hng (by simp [gone, h])
    have hdep : t (.dep p c) = true := (hp.roles.dep hps hca).2 ⟨q, x, hpq, hu, hc, hx⟩
    have hlive : t (.live p) = true := (hp.roles.live hps).2 ⟨q, hpq, hu⟩
    have := h₃ p hps ⟨hlive, by cases cover with
      | true => exact hng
      | false => simpa [dead, hns] using hng⟩ c hca ⟨hdep, by cases cover with
      | true => exact Query.true_ff
      | false => exact hng⟩
    refine ⟨fun h => this (.inl ((hp.lost_iff hs hc hy ya).2 h)), fun hcov hoy q' hq' l hl hleaf hly => this (.inr ?_)⟩
    subst hcov
    simp only [Bool.false_eq_true, ite_false, Query.true_and, Query.true_not, Query.true_ex, List.mem_filter, Bool.and_eq_true,
      Query.true_fact]
    exact ⟨fun hd => (derived_iff hp.names hp.roles hp.origins hc hy ya).1 hd hoy, q', ⟨Naming.plc_store hl, hq',
      (hp.names.leaf hl).1 hleaf⟩, (hp.roles.foot hca (Naming.plc_store hl)).2 ⟨x, y, l, hc, hy, ya, hl, hly⟩⟩
  · obtain ⟨q, hq⟩ := hp.names.plcs l hu
    obtain ⟨g₁, g₂⟩ := h₄ q ⟨Naming.plc_store hq, (hp.names.leaf hq).1 hleaf⟩ ((hs _ _ hq hu).2 hfl)
    refine ⟨Bool.eq_false_iff.2 fun hpin => ?_, (hp.names.kinds _ _ hq).fixed g₁⟩
    obtain ⟨o, z, hz, za, hlz⟩ := S3.pin_iff.1 hpin
    obtain ⟨⟨n, hn⟩, hle, -⟩ := hp.names.pins o z hz za
    rw [hle] at hlz
    obtain ⟨p, hpp, hpn⟩ := (hp.names.part hq).1 (mem_footprint.1 hlz).2.2
    exact g₂ n (hp.names.pinIn _ _ hn).1 p hpp ((hp.roles.pinned (hp.names.pinIn _ _ hn).1 (Naming.plc_store hpn)).2
      ⟨o, z, _, hn, hz, za, hpn, rfl⟩)

/-- What ends has no outstanding duty (B2.3.2, B3.7.3). -/
theorem Rep.discharged {sel : Ref → Bool} {r : Nat} (hs : Falls Γ K ρ st.S.flat t sel r)
    (hd : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k)
    (h : (discharged Γ K sel).2.True t) {q : Nat} (hu : st.S.flat.Usable q) (hq : FreedPlace st.S.P r q) {pt : EndPoint}
    {k : Boundary} : Θ.EndAdmissible pt (partAt st q) k := by
  obtain ⟨p, hpq⟩ := hp.names.plcs q hu
  refine hp.may_end hd hpq fun l hl hdue => ?_
  obtain ⟨j, hj, hjq⟩ := hp.names.leaf_of hpq hl
  obtain ⟨-, -, hpart⟩ := mem_footprint.1 hjq
  have huj : st.S.flat.Usable j := usable_of_partOf hp.wf _ _ _ (Nat.lt_succ_self _) hpart hu
  have hfj : FreedPlace st.S.P r j := by
    rcases hq with hq | hq
    · exact .inl (SyncInitAux.partOf_trans hp.wf hpart hq)
    · obtain ⟨p₁, p₂, e₁, e₂, e₃⟩ := hp.wf.ownerOf hpart
      exact .inr (EndFree.ownedIn_of_owner e₂ e₁ e₃ hq)
  unfold Ern.ControlFlow.discharged at h
  have := Query.true_all.1 h l (Naming.plc_store hj)
  rw [Query.true_not, Query.true_and, Query.true_fact] at this
  exact this ⟨hdue, (hs _ _ hj huj).2 hfj⟩

/-! ## The local operations and the Atomic ones (S1 §68; S2 C35–C40; B1.4.6–8) -/

/-- The operands give scalars of the declared types (B1.4.6). -/
theorem scalars_sound {os : List Opd} {ts : List Nat} (h : (scalars G os ts).2.True t) (he : Gives env val) :
    ∃ vs, evalAll env os = some (vs.map fun v => .data [v]) ∧ G.AllOf Θ ts vs := by
  simp only [scalars, Query.true_and, Query.true_when, Query.true_all] at h
  obtain ⟨hl, h⟩ := h
  induction os generalizing ts with
  | nil => cases ts with
    | nil => exact ⟨[], rfl, trivial⟩
    | cons => cases hl
  | cons o os ih => cases ts with
    | nil => cases hl
    | cons τ ts =>
      obtain ⟨vs, h₁, h₂⟩ := ih (by simpa using hl) fun a ha => h a (List.mem_cons_of_mem _ ha)
      obtain ⟨ws, h₃, h₄⟩ := hp.fits he (h (o, τ) List.mem_cons_self)
      obtain ⟨w, rfl⟩ : ∃ w, ws = [w] := by
        match ws, h₄ with
        | [w], _ => exact ⟨w, rfl⟩
        | _ :: _ :: _, h => exact h.2.elim
        | [], h => exact h.elim
      exact ⟨w :: vs, by simp [evalAll, h₁, h₃], h₄.1, h₂⟩

/-- A place that the judgment accepts for an Atomic operation is one leaf of this class, of a physical size and `SharedMutable`. -/
theorem Rep.atomicLeaf {o : Opd} {a p : Ref} {i j : Nat} (hr : Resolves Γ K ρ env t o a p i j) (h : (atomicLeaf Γ K G o).2.True t) :
    ∃ l q, region st.S j = [l] ∧ Γ.leaves K p = [q] ∧ ρ.plc Γ K q = some l ∧ Θ.ks.toK.SharedMutable l ∧ ¬ ZeroAtomic Θ.ks l ∧
      AtomicLeaf Θ.ks l ∧ ∃ sz al, Θ.ks.SharedDiscipline l = some (.atomic sz al) ∧ sz ≠ 0 := by
  unfold Ern.ControlFlow.atomicLeaf at h
  rw [hr.forPlace] at h
  split at h
  · rename_i q hq
    obtain ⟨h₁, h₂, h₃⟩ := Query.true_when.1 h
    obtain ⟨b, h₄, h₅⟩ := hp.names.footprint_eq hr.plc
    rw [hq] at h₄ h₅
    have hql := h₄ q List.mem_cons_self
    have hkd := hp.names.kinds _ _ hql
    have hat := hkd.atomic.1 h₁
    have hnz := hkd.sized h₃
    refine ⟨b + q.ix, q, h₅, hq, hql, hkd.shared h₂, hnz, hat, ?_⟩
    unfold AtomicLeaf at hat
    obtain ⟨d, h₆, h₇⟩ := Option.map_eq_some_iff.1 hat
    cases d with
    | atomic sz al => exact ⟨sz, al, h₆, fun e => hnz ⟨al, by rw [h₆, e]⟩⟩
    | _ => cases h₇
  · exact absurd h Query.true_ff

include he in
/-- The read of an Atomic leaf through its designated authority (S2 C37). -/
theorem Rep.readShared {o : Opd} {R : Ref → Ref → Query} (h₀ : ∀ c ∈ Ern.ControlFlow.reaching Γ K G R o, c.2.True t)
    (h₁ : (filled Γ K o).2.True t) (h₂ : (Ern.ControlFlow.atomicLeaf Γ K G o).2.True t) : ∃ a p i j l q, Resolves Γ K ρ env t o a p i j ∧ st.S.flat.Usable j ∧
      region st.S j = [l] ∧ Γ.leaves K p = [q] ∧ ρ.plc Γ K q = some l ∧ AtomicLeaf Θ.ks l ∧ (∀ ord, LoadOrderOK ord → ReadSharedPre Θ.ks st.S 0 i l ord) ∧
      ∀ v ord, RMWOrderOK ord → WriteSharedCPre Θ.ks st.S 0 i [l] (some ord) (.rmw v) := by
  obtain ⟨a, p, i, j, hr, hu, hx, ha⟩ := hp.reaching he h₀
  obtain ⟨l, q, hl, hq, hql, hs, hz, hat, sz, al, hd, hsz⟩ := hp.atomicLeaf hr h₂
  have hlj : l ∈ region st.S j := by rw [hl]; exact List.mem_cons_self
  have hinit : st.S.I l = .init := by
    unfold filled at h₁
    rw [hr.leafAll] at h₁
    obtain ⟨l', hl', -, -, h⟩ := (hp.roles.ini (Naming.plc_store hql)).1 (Query.true_fact.1 (h₁ q (by rw [hq]; exact List.mem_cons_self)))
    rw [hql] at hl'; cases hl'; exact h
  have hv := hp.solo.view
  refine ⟨a, p, i, j, l, q, hr, hu, hl, hq, hql, hat, fun ord ho => ⟨?_, hs, ⟨sz, al, hd⟩, hz, ho⟩, fun v ord ho => ⟨?_, ⟨l, sz, al, rfl, hd, hsz, ho⟩, fun _ l' hl' => ?_⟩⟩
  · rw [hv]
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, hx, fun l' hl' => ?_, fun l' hl' => ?_⟩ <;> cases List.mem_singleton.1 hl'
    · exact Rep.leaf_usable hu hlj
    · exact hinit
    · exact allows_some (ha l hlj)
    · exact hp.deps hu hlj
  · rw [hv]
    refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, hx, fun l' hl' => ?_, fun l' hl' => ?_⟩ <;> cases List.mem_singleton.1 hl'
    · exact Rep.leaf_usable hu hlj
    · exact hs
    · exact allows_some (ha l hlj)
    · exact hp.deps hu hlj
  · cases List.mem_singleton.1 hl'; rw [hv]; exact hinit

include he in
/-- **The observation of an Atomic leaf** (S2 C37). -/
theorem ready_observe {X : Type} {i : Nat} {d : Opd} {ord : MemOrder} (h : ∀ c ∈ demands Γ K G i (.observe d ord : Head Θ X), c.2.True t) :
    ∃ r, (Head.observe d ord : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j l, r = .observe i₁ j ord ∧
      Resolves Γ K ρ env t d a p i₁ j ∧ region st.S j = [l] ∧ AtomicLeaf Θ.ks l := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := h
  obtain ⟨a, p, i₁, j, l, q, hr, hu, hl, -, -, hat, hrd, -⟩ := hp.readShared he h₀ h₁ h₂
  have hk : KPre 0 (.observe i₁ j ord : Demand Θ) st := by
    show OptP (unitOf (region st.S j)) _ _
    rw [hl]; exact hrd ord (Query.true_when.1 h₃)
  exact ⟨.observe i₁ j ord, by simp [Head.request, hr.eval], ⟨hk, encap_of_no_entry hp.lib hk, hu⟩, a, p, i₁, j, l, rfl, hr, hl, hat⟩

include he in
/-- **An unconditional RMW** (B1.4.6–8; S2 C39), in its contract. -/
theorem ready_rmw {X : Type} {i : Nat} {d : Opd} {ord : MemOrder} {f : Θ.ModOp} {args : List Opd}
    (hc : ∀ vs, G.domain i = true → G.AllOf Θ (G.args i) vs → Θ.modDom f (vs.map fun v => .data [v]) ∧
      ∀ l v, Θ.Valid l v → Θ.Valid l (Θ.modFn f (vs.map fun v => .data [v]) v))
    (h : ∀ c ∈ demands Γ K G i (.rmw d ord f args : Head Θ X), c.2.True t) :
    ∃ r, (Head.rmw d ord f args : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j l vs, r = .rmw i₁ j ord f (vs.map fun v => .data [v]) ∧
      Resolves Γ K ρ env t d a p i₁ j ∧ region st.S j = [l] ∧ AtomicLeaf Θ.ks l ∧ st.S.flat.Usable j ∧ G.AllOf Θ (G.args i) vs ∧ G.domain i = true := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, -⟩ := h
  obtain ⟨a, p, i₁, j, l, q, hr, hu, hl, -, -, hat, -, hwr⟩ := hp.readShared he h₀ h₁ h₂
  obtain ⟨hdm, hord⟩ := Query.true_when.1 h₄
  obtain ⟨vs, h₅, h₆⟩ := scalars_sound hp h₃ he
  obtain ⟨h₇, h₈⟩ := hc vs hdm h₆
  have hk : KPre 0 (.rmw i₁ j ord f (vs.map fun v => .data [v]) : Demand Θ) st := fun v => by rw [hl]; exact hwr v ord hord
  exact ⟨.rmw i₁ j ord f _, by simp [Head.request, hr.eval, h₅], ⟨hk, encap_of_no_entry hp.lib hk, hu, h₇, fun l _ v hv => h₈ l v hv⟩,
    a, p, i₁, j, l, vs, rfl, hr, hl, hat, hu, h₆, hdm⟩

include he in
/-- **A CAS** (B1.4.6–8; S2 C39, C40), in its contract. -/
theorem ready_cas {X : Type} {i : Nat} {d e n : Opd} {sc fl : MemOrder} {q : Θ.CmpOp} (hv : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v)
    (hc : ∀ v, G.domain i = true → G.AllOf Θ (G.args i) [v] → Θ.cmpDom q v)
    (h : ∀ c ∈ demands Γ K G i (.cas d sc fl q e n : Head Θ X), c.2.True t) :
    ∃ r, (Head.cas d sc fl q e n : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j l ve vn, r = .cas i₁ j sc fl q ve vn ∧
      Resolves Γ K ρ env t d a p i₁ j ∧ region st.S j = [l] ∧ AtomicLeaf Θ.ks l ∧ st.S.flat.Usable j ∧ n.eval env = some (.data [vn]) := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, -⟩ := h
  obtain ⟨a, p, i₁, j, l, q', hr, hu, hl, hq, hql, hat, hrd, -⟩ := hp.readShared he h₀ h₁ h₂
  obtain ⟨hdm, hord⟩ := Query.true_when.1 h₅
  obtain ⟨vs, h₆, h₇⟩ := scalars_sound hp h₄ he
  obtain ⟨ve, rfl, h₈⟩ : ∃ v, vs = [v] ∧ e.eval env = some (.data [v]) := by
    simp only [evalAll, Option.bind_eq_some_iff, Option.map_some, Option.some.injEq] at h₆
    obtain ⟨w, h₆, h₉⟩ := h₆
    match vs, h₉ with
    | [v], h₉ => simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h₉; exact ⟨v, rfl, h₉ ▸ h₆⟩
  unfold typed at h₃
  rw [hr.forPlace] at h₃
  obtain ⟨ws, h₉, h₁₀⟩ := hp.fits he h₃
  unfold typesOf at h₁₀; rw [hq] at h₁₀
  obtain ⟨vn, rfl, hvn⟩ : ∃ v, ws = [v] ∧ G.Belongs Θ (G.ty (kindOf Γ K q')) v := by
    match ws, h₁₀ with
    | [v], h => exact ⟨v, rfl, h.1⟩
    | _ :: _ :: _, h => exact h.2.elim
    | [], h => exact h.elim
  have hk : KPre 0 (.cas i₁ j sc fl q ve vn : Demand Θ) st := by
    refine ⟨hord, ?_⟩
    rw [hl]; exact hrd fl (by have := hord.2; cases fl <;> first | trivial | exact this.elim)
  refine ⟨.cas i₁ j sc fl q ve vn, by simp [Head.request, hr.eval, h₈, h₉, LVal.one?], ⟨hk, encap_of_no_entry hp.lib hk, hu, hc ve hdm h₇, fun l' hl' => ?_⟩,
    a, p, i₁, j, l, ve, vn, rfl, hr, hl, hat, hu, h₉⟩
  rw [hl] at hl'; cases List.mem_singleton.1 hl'
  exact hvn.valid hv (hp.names.kinds _ _ hql).ty.symm

include he in
/-- **The write of an Atomic leaf** (S1 §68; S2 C35, C38–C40). -/
theorem ready_store {X : Type} {i : Nat} {d e : Opd} {ord : Option MemOrder} (hv : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v)
    (h : ∀ c ∈ demands Γ K G i (.store d ord e : Head Θ X), c.2.True t) :
    ∃ r, (Head.store d ord e : Head Θ X).request env = some (.core r) ∧ Legal 0 r st ∧ ∃ a p i₁ j l vs, r = .store i₁ j ord vs ∧
      Resolves Γ K ρ env t d a p i₁ j ∧ region st.S j = [l] ∧ AtomicLeaf Θ.ks l ∧ st.S.flat.Usable j ∧ e.eval env = some (.data vs) := by
  simp only [demands, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨h₀, h₁, h₂, h₃, -⟩ := h
  obtain ⟨a, p, i₁, j, hr, hu, hx, ha⟩ := hp.reaching he h₀
  obtain ⟨l, q, hl, hq, hql, hs, hz, hat, sz, al, hd, hsz⟩ := hp.atomicLeaf hr h₁
  have hlj : l ∈ region st.S j := by rw [hl]; exact List.mem_cons_self
  have hnord : ∀ l' ∈ region st.S j, Ordinary Θ l' → ∀ b, ¬ HeldBy st.S b l' := fun l' hl' ho => by
    rw [hl] at hl'; cases List.mem_singleton.1 hl'; exact absurd hat ho.1
  obtain ⟨vs, h₄, h₅⟩ := hp.writes he hv hr h₂ hnord
  have hk : KPre 0 (.store i₁ j ord vs : Demand Θ) st := by
    refine ⟨?_, ?_, fun h => absurd rfl h⟩
    · rw [hp.solo.view]
      refine ⟨fun l' => Rep.leaf_usable hu, fun l' hl' => ?_, hx, fun l' hl' => allows_some (ha l' hl'), fun l' => hp.deps hu⟩
      rw [hl] at hl'; cases List.mem_singleton.1 hl'; exact hs
    · rw [hl]
      refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, ?_, fun _ => Query.true_when.1 h₃, fun h => absurd hat (h l List.mem_cons_self), fun h => ?_⟩
      · cases List.mem_singleton.1 hl'; rw [hd]; nofun
      · cases List.mem_singleton.1 hl'; exact hz
      · exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_refl 1)
      · exact absurd ⟨h.1, fun l' hl' l'' hl'' => by rw [List.mem_singleton.1 hl', List.mem_singleton.1 hl'']⟩ h.2
  exact ⟨.store i₁ j ord vs, by simp [Head.request, hr.eval, h₄, LVal.data?], ⟨hk, encap_of_no_entry hp.lib hk, hu, hp.no_protocol hr.plc, h₅⟩,
    a, p, i₁, j, l, vs, rfl, hr, hl, hat, hu, h₄⟩

end
end Ern.ControlFlow
