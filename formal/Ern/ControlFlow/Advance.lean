import Ern.ControlFlow.Heads

/-!
# The represented point after an operation (B3.6.3, B3.6.4, B3.7.3)

For each operation whose obligations are guaranteed, the state after its success is represented by the truths after its announced
effect, with its result in the announced name. The duty of a content is announced as soon as the content has it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

theorem flat_set {S : SC} {s : S3} (h : s.F = S.frames) : (S.set s).flat = s := by cases s; subst h; rfl

/-- The names of the units and their root authorities keep what they designate, or lose it. -/
def KeepsUnits (K : Skel) (ρ ρ' : Naming) : Prop := ∀ n ∈ unitSites K, ρ'.base (n + 1) = ρ.base (n + 1) ∧
  ∀ k, ρ'.aut ⟨n + 1, 0, false⟩ = some k → ρ.aut ⟨n + 1, 0, false⟩ = some k

theorem KeepsUnits.refl {K : Skel} (ρ : Naming) : KeepsUnits K ρ ρ := fun _ _ => ⟨rfl, fun _ h => h⟩

theorem KeepsUnits.trans {K : Skel} {ρ ρ' ρ'' : Naming} (h : KeepsUnits K ρ ρ') (h' : KeepsUnits K ρ' ρ'') : KeepsUnits K ρ ρ'' :=
  fun n hn => ⟨(h' n hn).1.trans (h n hn).1, fun k hk => (h n hn).2 k ((h' n hn).2 k hk)⟩

/-- What the judgment reads of the contracts by type is guaranteed (B1.1.6, B3.6.1), without the operations of a plan. -/
structure Rules.Sound (Θ : Contracts) (G : Rules) : Prop where
  valid : ∀ l v, G.valid (Θ.ty l) v = true → Θ.Valid l v
  ends : ∀ pt q ls k, (∀ x ∈ ls, ∀ v, x.2 = some v → G.owes (Θ.ty x.1) v = false) → Θ.EndAdmissible pt (.place q ls) k
  releases : ∀ pt a k, Θ.EndAdmissible pt (.authority a) k
  mayOwe : ∀ t v, G.owes t v = true → G.mayOwe t = true
  stores : ∀ l a, G.stores (Θ.ty l) = true → Θ.Valid l (Θ.repr a)
  quiet : ∀ l a, G.quiet (Θ.ty l) = true → G.owes (Θ.ty l) (Θ.repr a) = false
  freeable : G.freeable = true → ∀ p a, Θ.ks.toK.Deallocable p ∧ Θ.ks.toK.FreeCompat p a
  disjoint : DDSound Θ.ks.toK

section
variable {Γ : Decls} {K : Skel} {Θ : Contracts} {G : Rules} {N : NKey → Prop} {ρ : Naming} {val : NKey → Option LVal}
  {st st' : Shared} {t : Atom → Bool} (hG : G.Sound Θ) (hp : Rep Γ K Θ G N ρ val st t) {env : Env} (he : Gives env val)

/-- A demand of the user code inside one invocation: its context keeps its frames (B1.6, B4.6.1). -/
def Demand.Inner : Demand Θ → Prop
  | .bootDerive _ _ _ | .bootEnter _ _ | .bootExit | .enter _ _ | .exit | .join _ | .launch _ _ _ | .finish | .mutex _ => False
  | _ => True

include hG hp in
/-- The represented point after a demand, from its names, its values, its contents and its duties. -/
theorem Rep.next {r : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st o w st') (hr : r.Inner) {ρ' : Naming}
    {val' : NKey → Option LVal} {t' : Atom → Bool} (htr : Tracks Γ K Θ G ρ' st'.S.flat t') (hk : Keys Γ K Θ G N ρ' val' t')
    (hv : ∀ l v, st'.V l = some v → Θ.Valid l v)
    (hd : ∀ l i v, ρ'.plc Γ K l = some i → st'.V i = some v → G.owes (Θ.ty i) v = true → t' (.due l) = true) :
    Rep Γ K Θ G N ρ' val' st' t' := by
  have hstk : ∀ d, st'.S.stk d = st.S.stk d := by
    have := succ_stk hp.inv.kernel hs
    cases r <;> first | exact this | exact hr.elim
  obtain ⟨h₁, h₂⟩ := storedInv_preserved hp.inv.kernel hp.inv.heldAtLeaf hp.inv.stored hs
  have hi : ContentInv Θ st' := ⟨lrun_kInvCA hG.disjoint (succ_trace hs).restricted.run hp.inv.kernel, h₂, h₁⟩
  refine ⟨htr.names, htr.roles, hk, ⟨?_, by rw [hstk]; exact hp.solo.short, fun d hd => by rw [hstk]; exact hp.solo.alone d hd⟩, hi, ?_, hv, hd⟩
  · exact SC.live_of_stk (by rw [hstk]; exact hp.framesC.nonempty 0 hp.solo.live)
  · obtain ⟨-, -, -, -, h, -⟩ := hs; rw [h]; cases r <;> first | exact hp.lib | exact hr.elim

/-- The state after a successful demand (B1.1.6): the declared effects on the kernel state and the contents. -/
theorem succ_parts {r : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st o w st') :
    st'.S = effS st.S 0 r o ∧ st'.V = effV st.S 0 st.V r o ∧ w = result st.S r o ∧ Legal 0 r st ∧ Shape st.S r o := by
  obtain ⟨h₁, h₂, h₃, h₄, -, h₅⟩ := hs
  obtain ⟨h₆, -, -, h₇⟩ := kout_ok h₁ h₃
  exact ⟨h₇, h₄, h₅, ⟨h₆, h₂⟩, h₁⟩

include hp in
/-- The facts on the names after an effect that ends none, and establishes no one. -/
theorem Rep.keys_same {ρ' : Naming} {E : Eff} (hE : ∀ e ∈ E.gain, e.1.key = none) (hk : ∀ f, f.key ≠ none → (E.keep f).True t)
    (h₁ : ρ'.aut = ρ.aut) (h₂ : ρ'.base = ρ.base) (h₃ : ρ'.pin = ρ.pin) : Keys Γ K Θ G N ρ' val (E.tick t) := by
  have hplc : ∀ q, ρ'.plc Γ K q = ρ.plc Γ K q := fun q => by unfold Naming.plc; rw [h₂]
  refine ⟨fun f hf => ?_, fun k τ v hk' hτ hv ho => Eff.tick_gains.2 (.inl ⟨hp.keys.owing k τ v hk' hτ hv ho, hk _ nofun⟩)⟩
  rcases Eff.tick_gains.1 hf with ⟨hf, -⟩ | ⟨e, he, rfl, -⟩
  · have := hp.keys.says f hf
    cases f <;> first | trivial | (simp only [Atom.Says, h₁, hplc, h₃] at this ⊢; exact this)
  · have := hE e he
    generalize e.1 = f at this ⊢
    cases f <;> first | trivial | cases this

/-! ## Results (B1.2, B1.4.1) -/

/-- The values of the names after a result: a completion without a value binds nothing (`bind`). -/
def bound (val : NKey → Option LVal) (x : Option Nat) (res : Option LVal) : NKey → Option LVal := match res with
  | some v => given' val x (some v)
  | none => val

include he in
theorem Gives.bind (x : Option Nat) (res : Option LVal) : Gives (bind env x res) (bound val x res) := by
  cases res with
  | none => cases x <;> exact he
  | some v =>
    cases x with
    | none => exact ⟨fun y => by simp [bound, given', Ern.ControlFlow.bind, he.1], fun a p => by simp [bound, given', he.2]⟩
    | some n =>
      refine ⟨fun y => ?_, fun a p => ?_⟩
      · simp only [bound, given', Ern.ControlFlow.bind]
        by_cases h : y = n
        · subst h; simp
        · have : ¬ ∃ m, some n = some m ∧ nVar y = nVar m := by
            rintro ⟨m, e', e⟩; cases e'; simp only [nVar, Prod.mk.injEq, true_and, and_true] at e; exact h e
          rw [ite_eq_right this, ite_eq_right h, he.1]
      · have : ¬ ∃ m, some n = some m ∧ nLit a p = nVar m := by rintro ⟨m, -, e⟩; simp [nLit, nVar] at e
        simp only [bound, given']; rw [ite_eq_right this, he.2]

/-- The values of the leaves of a place belong to their types, when those that the state gives do. -/
theorem allOf_read {f : Ref → Nat} {g : Ref → Nat} : ∀ {ls : List Ref} {vs : List Nat}, (∀ a ∈ ls, ∀ b ∈ ls, f a = f b → a = b) → ls.Nodup →
    vs.length = ls.length → (∀ l ∈ ls, ∀ v, assoc (ls.map f) vs (f l) = some v → G.Belongs Θ (g l) v) → G.AllOf Θ (ls.map g) vs
  | [], [], _, _, _, _ => trivial
  | l :: ls, v :: vs, hi, hn, hl, h => by
    refine ⟨h l List.mem_cons_self v (by simp [assoc]), allOf_read (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
      (List.nodup_cons.1 hn).2 (by simpa using hl) fun a ha w hw => h a (List.mem_cons_of_mem _ ha) w ?_⟩
    have : f a ≠ f l := fun e => (List.nodup_cons.1 hn).1 (hi a (List.mem_cons_of_mem _ ha) l List.mem_cons_self e ▸ ha)
    simp only [List.map_cons, assoc]; rw [ite_eq_right this]; exact hw
  | [], _ :: _, _, _, h, _ | _ :: _, [], _, _, h, _ => by cases h

theorem leaves_nodup {p : Ref} : (Γ.leaves K p).Nodup := by
  unfold Decls.leaves Decls.parts
  refine ((List.Pairwise.filter _ ?_).filter _)
  rw [List.pairwise_map]
  refine List.nodup_range.imp fun h e => h ?_
  exact congrArg Ref.ix e

/-- The announcement of a result with the effect of its operation. -/
theorem giving_facts {ρ' : Naming} {s' : S3} {E : Eff} {x : Option Nat} {g : NKey → List (Atom × Query)} {v : LVal} (htr : Tracks Γ K Θ G ρ' s' (E.tick t))
    (hk : Keys Γ K Θ G N ρ' val (E.tick t)) (hE : ∀ e ∈ E.gain, e.1.key = none) (ht : ∀ k, Tells Γ K Θ G ρ' t k (some v) (g k)) :
    Tracks Γ K Θ G ρ' s' ((giving x g E).tick t) ∧ Keys Γ K Θ G N ρ' (bound val x (some v)) ((giving x g E).tick t) ∧
      ∀ f, f.key = none → (giving x g E).tick t f = E.tick t f := by
  have hg : ∀ f, f.key = none → (giving x g E).tick t f = E.tick t f := fun f hf =>
    tick_giving (fun n e he => by rw [(ht (nVar n)).key e he]; nofun) hf
  refine ⟨⟨htr.names, fun f hf => ?_⟩, hk.giving hE fun n _ => ht _, hg⟩
  rw [hg f (by cases f <;> first | rfl | exact hf.elim)]; exact htr.roles f hf

/-- The facts on a literal hold of it (B1.4.1). -/
theorem tells_lit (v : LVal) (k : NKey) : Tells Γ K Θ G ρ t k (some v) (ofLit Γ K G v k) where
  key e he := by
    simp only [ofLit, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> rfl
  says f hf := by
    simp only [ofLit, gains_cons, gains_append, gains_map] at hf
    rcases hf with (⟨rfl, -⟩ | ⟨ts, -, rfl, hf⟩) | ⟨_, -, rfl, -⟩
    · exact ⟨v, rfl⟩
    · unfold fitsAt at hf
      split at hf
      · rename_i e; cases e; exact ⟨_, rfl, Rules.validAll_allOf (Query.true_when.1 hf)⟩
      · rename_i e; cases e
      · exact absurd hf Query.true_ff
    · trivial
  owing τ w hτ hv ho := by
    cases hv
    simp only [ofLit, gains_cons, gains_append, gains_map]
    exact .inr ⟨τ, hτ, rfl, Query.true_when.2 ho⟩

include hG in
theorem unsure_true {τ w : Nat} (ho : G.owes τ w = true) : (unsure G τ).True t := by
  unfold unsure; rw [hG.mayOwe τ w ho]; exact Query.true_any

include hG in
/-- The facts on a result of declared types hold of it (B1.4.6, B3.7.3). -/
theorem tells_types {ts vs : List Nat} (h : G.AllOf Θ ts vs) (k : NKey) : Tells Γ K Θ G ρ t k (some (.data vs)) (ofTypes Γ K G ts k) where
  key e he := by
    simp only [ofTypes, List.mem_cons, List.mem_map] at he
    rcases he with rfl | rfl | ⟨_, -, rfl⟩ <;> rfl
  says f hf := by
    simp only [ofTypes, gains_cons, gains_map] at hf
    rcases hf with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨_, -, rfl, -⟩
    · exact ⟨_, rfl⟩
    · exact ⟨vs, rfl, h⟩
    · trivial
  owing τ w hτ hv ho := by
    simp only [ofTypes, gains_cons, gains_map]
    exact .inr (.inr ⟨τ, hτ, rfl, unsure_true hG ho⟩)

include hG hp in
/-- The facts on the contents that a read or an observation gives hold of them (S1 §66.3; B1.4.6–8, B3.7.3). -/
theorem tells_place {o : Opd} {a p : Ref} {i j : Nat} (hr : Resolves Γ K ρ env t o a p i j) {vs : List Nat} (hl : vs.length = (region st.S j).length)
    (hv : ∀ l ∈ region st.S j, ∀ v, assoc (region st.S j) vs l = some v → Θ.Valid l v ∧ (Ordinary Θ l → st.V l = some v)) (k : NKey) :
    Tells Γ K Θ G ρ t k (some (.data vs)) (ofPlace Γ K G o k) where
  key e he := by
    simp only [ofPlace, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with (rfl | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> rfl
  says f hf := by
    simp only [ofPlace, gains_cons, gains_append, gains_map, Query.true_ex, Query.true_and, Query.true_when, hr.place] at hf
    rcases hf with (⟨rfl, -⟩ | ⟨ts, -, rfl, p', -, rfl, rfl⟩) | ⟨_, -, rfl, -⟩
    · exact ⟨_, rfl⟩
    · refine ⟨vs, rfl, ?_⟩
      obtain ⟨b, h₁, h₂⟩ := hp.names.footprint_eq hr.plc
      have h₂ : region st.S j = (Γ.leaves K p').map fun l => b + l.ix := h₂
      refine allOf_read (f := fun l => b + l.ix) (fun x hx y hy e => hp.names.plcInj (h₁ x hx) (e ▸ h₁ y hy)) leaves_nodup
        (by rw [hl, h₂, List.length_map]) fun l hm v h => ?_
      rw [h₂] at hv
      exact .inr ⟨b + l.ix, (hp.names.kinds _ _ (h₁ l hm)).ty.symm, (hv _ (List.mem_map.2 ⟨l, hm, rfl⟩) v h).1⟩
    · trivial
  owing τ w hτ hvw ho := by
    cases hvw
    simp only [ofPlace, gains_cons, gains_append, gains_map, Query.true_ex, Query.true_and, hr.place]
    refine .inr ⟨τ, hτ, rfl, p, Naming.plc_store hr.plc, rfl, ?_⟩
    obtain ⟨b, h₁, h₂⟩ := hp.names.footprint_eq hr.plc
    have h₂ : region st.S j = (Γ.leaves K p).map fun l => b + l.ix := h₂
    rw [h₂, List.length_map] at hl
    match hq : Γ.leaves K p, hl with
    | [q], _ =>
      simp only
      have hql := h₁ q (by rw [hq]; exact List.mem_cons_self)
      have hkd := hp.names.kinds _ _ hql
      split
      · rename_i e
        rw [Query.true_fact]
        have hord : Ordinary Θ (b + q.ix) := ⟨fun h => by rw [hkd.atomic.2 h] at e; exact absurd e.2 nofun, hkd.plain⟩
        have hr₁ : region st.S j = [b + q.ix] := by rw [h₂, hq]; rfl
        refine hp.due q _ w hql ((hv (b + q.ix) (by rw [hr₁]; exact List.mem_cons_self) w (by rw [hr₁]; simp [assoc])).2 hord) ?_
        rw [← hkd.ty, e.1]; exact ho
      · exact unsure_true hG ho

/-! ## The operations without effect on the authorities and the places -/

include hG hp in
/-- An operation that changes neither the authorities, the places nor the contents (B1.4.1, B1.4.6–8). -/
theorem Rep.told {r : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st o w st') (hr : r.Inner) (hS : effS st.S 0 r o = st.S)
    (hV : effV st.S 0 st.V r o = st.V) {x : Option Nat} {g : NKey → List (Atom × Query)} {v : LVal} (hw : w.2 = some v)
    (ht : ∀ k, Tells Γ K Θ G ρ t k (some v) (g k)) : Rep Γ K Θ G N ρ (bound val x w.2) st' ((giving x g {}).tick t) := by
  obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs
  rw [hS] at h₁; rw [hV] at h₂
  obtain ⟨g₁, g₂, g₃⟩ := giving_facts (N := N) (val := val) (x := x) (E := {}) (s' := st'.S.flat) (by rw [Eff.tick_none, h₁]; exact ⟨hp.names, hp.roles⟩)
    (by rw [Eff.tick_none]; exact hp.keys) (fun _ h => nomatch h) ht
  rw [hw]
  exact hp.next hG hs hr g₁ g₂ (by rw [h₂]; exact hp.valid) fun l i v h₃ h₄ h₅ => by
    rw [g₃ _ rfl, Eff.tick_none]; rw [h₂] at h₄; exact hp.due l i v h₃ h₄ h₅

/-! ## The writes (B1.4.2–5, B3.7.3) -/

theorem mem_foldl_new {t : List Nat} : ∀ {l acc : List (List Nat)}, t ∈ l ∨ t ∈ acc →
    t ∈ l.foldl (fun l t => if t ∈ l then l else l ++ [t]) acc
  | [], _, h => h.elim nofun id
  | x :: l, acc, h => by
    refine mem_foldl_new (l := l) ?_
    rcases h with h | h
    · rcases List.mem_cons.1 h with rfl | h
      · refine .inr (show t ∈ if t ∈ acc then acc else acc ++ [t] from ?_); split
        · assumption
        · exact List.mem_append_right _ List.mem_cons_self
      · exact .inl h
    · refine .inr (show t ∈ if x ∈ acc then acc else acc ++ [x] from ?_); split
      · exact h
      · exact List.mem_append_left _ h

/-- The type of each leaf is among those whose duty is announced. -/
theorem mem_singles {q : Ref} (h : q ∈ store Γ K) : G.ty (kindOf Γ K q) ∈ singles Γ K G := by
  unfold singles shapes
  refine List.mem_filterMap.2 ⟨[G.ty (kindOf Γ K q)], mem_foldl_new (.inl ?_), rfl⟩
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, h, rfl⟩))

include hG hp he in
/-- The announced duty of a written leaf covers that of its new content (B3.7.3). -/
theorem dueOf_sound {e : Opd} (hN : e.In N) {vs : List Nat} (hv : e.eval env = some (.data vs)) {ls : List Ref} (hl : vs.length = ls.length) {f : Ref → Nat}
    {q : Ref} (hq : q ∈ ls) (hqs : q ∈ store Γ K) {v : Nat} (ha : assoc (ls.map f) vs (f q) = some v)
    (ho : G.owes (G.ty (kindOf Γ K q)) v = true) : (dueOf Γ K G (some e) q).True t := by
  have one : ∀ {w}, vs = [w] → v = w := fun {w} h => by
    subst h
    match ls, hl with
    | [q'], _ => cases List.mem_singleton.1 hq; simp [assoc] at ha; exact ha.symm
  unfold dueOf
  simp only
  split
  · rename_i w h
    cases h; cases hv
    exact Query.true_when.2 (one rfl ▸ ho)
  · rename_i x h
    cases h
    rw [Query.true_or, Query.true_and, Query.true_not, Query.true_fact, Query.true_fact]
    have hx : val (nVar x) = some (.data vs) := (he.1 x).trans hv
    match vs, hx with
    | [w], hx => exact .inl (hp.keys.owing _ _ w hN (mem_singles hqs) hx (one rfl ▸ ho))
    | [], hx => exact .inr ⟨fun h => by obtain ⟨ws, h₁, h₂⟩ := hp.keys.fits _ _ h; rw [hx] at h₁; cases h₁; exact h₂, unsure_true hG ho⟩
    | _ :: _ :: _, hx => exact .inr ⟨fun h => by obtain ⟨ws, h₁, h₂⟩ := hp.keys.fits _ _ h; rw [hx] at h₁; cases h₁; exact h₂.2, unsure_true hG ho⟩
  · exact unsure_true hG ho

include hp in
/-- A content is on a usable, initialized and ordinary leaf (B1.1.5). -/
theorem Rep.content {l v : Nat} (h : st.V l = some v) : ContentLeaf Θ st.S l := (hp.inv.stored.vInvO l).1 (by rw [h]; nofun)

include hp in
theorem Rep.in_region {o : Opd} {a p q : Ref} {i j m : Nat} (hr : Resolves Γ K ρ env t o a p i j) (hq : ρ.plc Γ K q = some m) (hl : isLeaf st.S.P m) :
    m ∈ region st.S j ↔ Γ.Part K q p := by
  rw [← hp.names.part' hq hr.plc]
  exact ⟨fun h => (mem_footprint.1 h).2.2, fun h => mem_footprint.2 ⟨h.1, hl, h⟩⟩

theorem written_gain {o : Opd} {e : Option Opd} {m : Option Bool} : ∀ g ∈ (written Γ K G o e m).gain, g.1.key = none := fun g hg => by
  simp only [written, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hg
  obtain ⟨_, -, rfl | rfl⟩ := hg <;> rfl

theorem written_keep {o : Opd} {e : Option Opd} {m : Option Bool} : ∀ f, f.key ≠ none → ((written Γ K G o e m).keep f).True t := fun f hf => by
  cases f <;> first | exact absurd rfl hf | exact Query.true_tt

include hG hp he in
/-- **O10 and the write of an Atomic leaf**, after their success (B1.4.2–5). -/
theorem advance_write {r : Demand Θ} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st ob w st') (hin : r.Inner) {o e : Opd} {a p : Ref} {i j : Nat}
    {vs : List Nat} (hS : effS st.S 0 r ob = st.S.set (write3Eff (st.S.view 0) (region st.S j)))
    (hV : effV st.S 0 st.V r ob = setContents Θ st.V (region st.S j) vs) (hr : Resolves Γ K ρ env t o a p i j) (hN : e.In N)
    (hv : e.eval env = some (.data vs)) (hw : WriteOK (Θ := Θ) st.S (region st.S j) vs) (m : Option Bool) :
    Rep Γ K Θ G N ρ val st' ((written Γ K G o (some e) m).tick t) := by
  obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs
  rw [hS, hp.solo.view] at h₁
  rw [hV] at h₂
  have hflat : st'.S.flat = write3Eff st.S.flat (region st.S j) := by rw [h₁]; exact flat_set rfl
  have hset := setContents_eq (Θ := Θ) (V := st.V) (ls := region st.S j) (vs := vs) hw.1
  refine hp.next hG hs hin (by rw [hflat]; exact follows_write hp hr _ _)
    (hp.keys_same written_gain written_keep rfl rfl rfl) (fun l v h => ?_) fun q k v hq h ho => ?_
  · rw [h₂] at h
    by_cases hl : l ∈ region st.S j ∧ Ordinary Θ l
    · rw [(hset l).1 hl.1 hl.2] at h; exact hw.2.1 l hl.1 v h
    · rw [(hset l).2 (Classical.not_and_iff_not_or_not.1 hl)] at h; exact hp.valid l v h
  · have hqs := Naming.plc_store hq
    rw [h₂] at h
    rw [Eff.tick_gains]
    by_cases hl : k ∈ region st.S j ∧ Ordinary Θ k
    · rw [(hset k).1 hl.1 hl.2] at h
      obtain ⟨b, g₁, g₂⟩ := hp.names.footprint_eq hr.plc
      have g₂ : region st.S j = (Γ.leaves K p).map fun l => b + l.ix := g₂
      obtain ⟨q', hq', hqk⟩ := (hp.names.footprint hr.plc).1 hl.1
      cases hp.names.plcInj hq hqk
      have hk := hp.names.kinds _ _ hq
      have hkb : k = b + q.ix := by have := g₁ q hq'; rw [hq] at this; exact Option.some.inj this
      refine .inr ⟨(.due q, _), List.mem_flatMap.2 ⟨q, mem_leaves.2 ⟨hqs, (Decls.leaves_mem.1 hq').2.2⟩, List.mem_cons_of_mem _ List.mem_cons_self⟩, rfl, ?_⟩
      rw [Query.true_and, hr.covers]
      refine ⟨(Decls.leaves_mem.1 hq').2.1, dueOf_sound hG hp he hN hv (f := fun l => b + l.ix) (by rw [hw.1, g₂, List.length_map]) hq' hqs ?_ (hk.ty ▸ ho)⟩
      rw [← g₂, ← hkb]; exact h
    · rw [(hset k).2 (Classical.not_and_iff_not_or_not.1 hl)] at h
      have hc := hp.content h
      refine .inl ⟨hp.due q k v hq h ho, ?_⟩
      simp only [written]
      split
      · exact Query.true_tt
      · rw [Query.true_not, hr.covers, ← hp.in_region hr hq hc.1]
        exact fun h => hl ⟨h, hc.2.2.2⟩

include hG hp in
/-- The write of an RMW or of a CAS that succeeds, on one Atomic leaf: it is outside the contents (B1.4.6–8). -/
theorem advance_modify {r : Demand Θ} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st ob w st') (hin : r.Inner) {o : Opd} {a p : Ref} {i j l : Nat}
    (hS : effS st.S 0 r ob = st.S.set (write3Eff (st.S.view 0) (region st.S j))) (hV : effV st.S 0 st.V r ob = st.V)
    (hr : Resolves Γ K ρ env t o a p i j) (hl : region st.S j = [l]) (hat : AtomicLeaf Θ.ks l) (e : Option Opd) (m : Option Bool)
    {x : Option Nat} {g : NKey → List (Atom × Query)} {v : LVal} (hw : w.2 = some v) (ht : ∀ k, Tells Γ K Θ G ρ t k (some v) (g k)) :
    Rep Γ K Θ G N ρ (bound val x w.2) st' ((giving x g (written Γ K G o e m)).tick t) := by
  obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs
  rw [hS, hp.solo.view] at h₁
  rw [hV] at h₂
  have hflat : st'.S.flat = write3Eff st.S.flat (region st.S j) := by rw [h₁]; exact flat_set rfl
  obtain ⟨g₁, g₂, g₃⟩ := giving_facts (N := N) (val := val) (x := x) (s' := st'.S.flat) (by rw [hflat]; exact follows_write hp hr e m)
    (hp.keys_same written_gain written_keep rfl rfl rfl) written_gain ht
  rw [hw]
  refine hp.next hG hs hin g₁ g₂ (by rw [h₂]; exact hp.valid) fun q k v hq h ho => ?_
  rw [h₂] at h
  have hc := hp.content h
  rw [g₃ _ rfl, Eff.tick_gains]
  refine .inl ⟨hp.due q k v hq h ho, ?_⟩
  simp only [written]
  split
  · exact Query.true_tt
  · rw [Query.true_not, hr.covers, ← hp.in_region hr hq hc.1, hl]
    exact fun h => hc.2.2.2.1 (List.mem_singleton.1 h ▸ hat)

/-! ## O3, O5, O8, O4 and O16 -/

include hG hp in
/-- **O3**, after its success (S1 §62): the contents stay (B1.1.5). -/
theorem advance_release {o : Opd} {a : Ref} {i i₀ : Nat} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 (.release i : Demand Θ) st ob w st') (ha : ρ.aut a = some i)
    (hr : ∀ a', (onRight o a').True t ↔ a' = a) (hact : st.S.flat.Active i) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N ρ val st' ((headEff Γ K G i₀ (.release o : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (releaseEff (st.S.view 0) i) := h₁
  have h₂ : st'.V = st.V := h₂
  have hflat : st'.S.flat = releaseEff st.S.flat i := by
    rw [h₁, hp.solo.view]; exact flat_set (by unfold releaseEff; split <;> rfl)
  exact hp.next hG hs trivial (by rw [hflat]; exact follows_release hp ha hr hact)
    (hp.keys_same (fun _ h => nomatch h) (fun f hf => by cases f <;> first | exact absurd rfl hf | exact Query.true_tt) rfl rfl rfl)
    (by rw [h₂]; exact hp.valid) fun q k v hq h ho => Eff.tick_gains.2 (.inl ⟨hp.due q k v hq (h₂ ▸ h) ho, Query.true_tt⟩)

include hG hp in
/-- **O5**, after its success (S1 §64). -/
theorem advance_depend {o y : Opd} {a p b : Ref} {i j k i₀ : Nat} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 (.depend i j k : Demand Θ) st ob w st')
    (hr : Resolves Γ K ρ env t o a p i j) (hu : st.S.flat.Usable j) (hb : ρ.aut b = some k) (hy : ∀ a', (onRight y a').True t ↔ a' = b) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N ρ val st' ((headEff Γ K G i₀ (.depend o y : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (dependEff (st.S.view 0) j k) := h₁
  have h₂ : st'.V = st.V := h₂
  have hflat : st'.S.flat = dependEff st.S.flat j k := by rw [h₁, hp.solo.view]; exact flat_set rfl
  refine hp.next hG hs trivial (by rw [hflat]; exact follows_depend hp hr hu hb hy)
    (hp.keys_same (fun e he => ?_) (fun f hf => Query.true_tt) rfl rfl rfl)
    (by rw [h₂]; exact hp.valid) fun q k v hq h ho => Eff.tick_gains.2 (.inl ⟨hp.due q k v hq (h₂ ▸ h) ho, Query.true_tt⟩)
  simp only [headEff, List.mem_flatMap, List.mem_map] at he
  obtain ⟨_, -, _, -, rfl⟩ := he; rfl

include hG hp in
/-- **O16**, after its success (S1 §75). -/
theorem advance_unpin {d e : Opd} {i j n i₀ : Nat} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 (.unpin i j n : Demand Θ) st ob w st')
    (he : ∀ k, (onOblig e k).True t ↔ ρ.pin k = some n) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N ρ val st' ((headEff Γ K G i₀ (.unpin d e : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, -, -, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (unpinEff (st.S.view 0) n) := h₁
  have h₂ : st'.V = st.V := h₂
  have hflat : st'.S.flat = unpinEff st.S.flat n := by rw [h₁, hp.solo.view]; exact flat_set rfl
  exact hp.next hG hs trivial (by rw [hflat]; exact follows_unpin hp he)
    (hp.keys_same (fun _ h => nomatch h) (fun f hf => by cases f <;> first | exact absurd rfl hf | exact Query.true_tt) rfl rfl rfl)
    (by rw [h₂]; exact hp.valid) fun q k v hq h ho => Eff.tick_gains.2 (.inl ⟨hp.due q k v hq (h₂ ▸ h) ho, Query.true_tt⟩)

include hG hp in
/-- **O8**, after its success (S1 §65; B3.9.1): the target has the passive representation of the authority. -/
theorem advance_install {y d : Opd} {a p : Ref} {i j k i₀ : Nat} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 (.install k i j : Demand Θ) st ob w st')
    (hr : Resolves Γ K ρ env t d a p i j) (hord : Ordinary Θ j) {X : Type} {x : Option Nat}
    (htr : Tracks Γ K Θ G ρ (storeEff st.S.flat k j) ((headEff Γ K G i₀ (.install y d : Head Θ X) x).tick t)) :
    Rep Γ K Θ G N ρ val st' ((headEff Γ K G i₀ (.install y d : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, -, hl, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (storeEff (st.S.view 0) k j) := h₁
  have h₂ : st'.V = setContents Θ st.V [j] [Θ.repr k] := h₂
  have hflat : st'.S.flat = storeEff st.S.flat k j := by rw [h₁, hp.solo.view]; exact flat_set (by unfold storeEff; split <;> rfl)
  have hV : ∀ l, st'.V l = if l = j then some (Θ.repr k) else st.V l := fun l => by
    rw [h₂]; unfold setContents
    by_cases hlj : l = j
    · subst hlj; simp [hord, assoc]
    · simp [assoc, hlj]
  refine hp.next hG hs trivial (by rw [hflat]; exact htr) (hp.keys_same (fun e he => ?_) (fun f hf => ?_) rfl rfl rfl) (fun l v h => ?_)
    fun q m v hq h ho => ?_
  · simp only [headEff, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain (⟨_, -, ⟨_, -, rfl | rfl⟩ | ⟨_, -, rfl⟩⟩ | ⟨_, -, rfl | rfl⟩) := he <;> rfl
  · cases f <;> first | exact absurd rfl hf | exact Query.true_tt
  · rw [hV] at h; split at h
    · rename_i e; subst e; cases h; exact hl.2.2.2 hord
    · exact hp.valid l v h
  · rw [hV] at h
    have hqs := Naming.plc_store hq
    rw [Eff.tick_gains]
    split at h
    · rename_i e; subst e; cases h
      cases hp.names.plcInj hq hr.plc
      have hk := hp.names.kinds _ _ hq
      refine .inr ⟨(.due p, ?_), ?_, rfl, ?_⟩
      · exact if G.quiet (G.ty (kindOf Γ K p)) then .ff else .and (onPlace d p) (dueOf Γ K G none p)
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨p, hqs, List.mem_cons_of_mem _ List.mem_cons_self⟩)
      · split
        · rename_i hqt
          rw [hG.quiet m k (hk.ty ▸ hqt)] at ho; cases ho
        · rw [Query.true_and, hr.place]
          exact ⟨rfl, unsure_true hG (hk.ty ▸ ho)⟩
    · rename_i e
      refine .inl ⟨hp.due q m v hq h ho, ?_⟩
      simp only [headEff]
      split
      · exact Query.true_tt
      · rw [Query.true_not, hr.place]; rintro rfl; rw [hr.plc] at hq; cases hq; exact e rfl

include hG hp in
/-- **O4**, after its success (S1 §63; B3.9.1): the contents and their duties go to the corresponding leaves. -/
theorem advance_transfer {o d : Opd} {a p a' p' : Ref} {i j i' j' i₀ : Nat} {ob : Obs} {w : Edge × Option LVal}
    (hs : Succ 0 (.transfer i j i' j' : Demand Θ) st ob w st') (hr : Resolves Γ K ρ env t o a p i j) (hr' : Resolves Γ K ρ env t d a' p' i' j')
    (htr : Tracks Γ K Θ G ρ (transferEff st.S.flat j j') ((transferring Γ K G o d).tick t)) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N ρ val st' ((headEff Γ K G i₀ (.transfer o d : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, -, hl, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (transferEff (st.S.view 0) j j') := h₁
  have h₂ : st'.V = moveContents st.S j j' st.V := h₂
  have hflat : st'.S.flat = transferEff st.S.flat j j' := by rw [h₁, hp.solo.view]; exact flat_set rfl
  have hst := (storedInv_preserved hp.inv.kernel hp.inv.heldAtLeaf hp.inv.stored hs).1
  have hV : ∀ l, st'.V l = match sourceOf st.S j j' l with | some l₀ => st.V l₀ | none => if l ∈ region st.S j then none else st.V l := fun l => by rw [h₂]; rfl
  refine hp.next hG hs trivial (by rw [hflat]; exact htr) (hp.keys_same (fun e he => ?_) (fun f hf => ?_) rfl rfl rfl) (fun l v h => ?_)
    fun q m v hq h ho => ?_
  · simp only [headEff, transferring, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    obtain ((⟨_, -, (⟨_, -, rfl⟩ | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩⟩ | ⟨_, -, _, -, rfl⟩) | ⟨_, -, rfl | rfl | rfl⟩) := he <;> rfl
  · cases f <;> first | exact absurd rfl hf | exact Query.true_tt
  · rw [hV] at h
    split at h
    · rename_i l₀ hs₀
      obtain ⟨g₁, g₂⟩ := sourceOf_some hs₀
      have := hl.2.2.1 l₀ g₁
      rw [show Access.corr st.S.P j j' l₀ = some l from g₂] at this
      exact (Θ.ty_law l₀ l this.2 v).1.1 (hp.valid l₀ v h)
    · split at h
      · cases h
      · exact hp.valid l v h
  · have hqs := Naming.plc_store hq
    have hlf : isLeaf st'.S.P m := ((hst.vInvO m).1 (by rw [h]; nofun)).1
    have hlf : isLeaf (transferEff st.S.flat j j').P m := by rw [← hflat]; exact hlf
    have hkq := (htr.names.leaf hq).1 hlf
    have hlf₀ := (hp.names.leaf hq).2 hkq
    rw [hV] at h
    show (transferring Γ K G o d).tick t (.due q) = true
    rw [Eff.tick_gains]
    split at h
    · rename_i l₀ hs₀
      obtain ⟨g₁, g₂⟩ := sourceOf_some hs₀
      have hty := hl.2.2.1 l₀ g₁
      rw [show Access.corr st.S.P j j' l₀ = some m from g₂] at hty
      obtain ⟨q₀, k₁, k₂⟩ := (hp.names.footprint hr.plc).1 g₁
      have hq₀p := (Decls.leaves_mem.1 k₁).2.1
      obtain ⟨q', k₃, k₄⟩ := (hp.names.corr hr.plc hr'.plc k₂ hq₀p).1 g₂
      cases hp.names.plcInj hq k₄
      refine .inr ⟨(.due q, _), List.mem_append_right _ (List.mem_flatMap.2 ⟨q, mem_leaves.2 ⟨hqs, hkq⟩,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩), rfl, ?_⟩
      rw [Query.true_ex]
      refine ⟨q₀, mem_leaves.2 ⟨Naming.plc_store k₂, (Decls.leaves_mem.1 k₁).2.2⟩, ?_⟩
      rw [Query.true_and, Query.true_fact, Query.true_ex]
      refine ⟨hp.due q₀ l₀ v k₂ h (hty.2 ▸ ho), (p, p'), List.mem_flatMap.2 ⟨p, Naming.plc_store hr.plc, List.mem_map.2 ⟨p', Naming.plc_store hr'.plc, rfl⟩⟩, ?_⟩
      rw [ite_eq_left (by simp [goes, hq₀p, k₃]), Query.true_and, hr.place, hr'.place]; exact ⟨rfl, rfl⟩
    · split at h
      · cases h
      · rename_i hnr
        refine .inl ⟨hp.due q m v hq h ho, ?_⟩
        simp only [transferring, Query.true_not, Query.true_ex, hr.place]
        rintro ⟨q', hq', rfl⟩
        exact hnr ((hp.in_region hr hq hlf₀).2 hq')

/-! ## O12 and O13 (S1 §69, §70) -/

theorem ending_gain {A : Type} {l : List A} {c : A → Query} {cover : Bool} {sel : A → Ref → Bool} :
    ∀ g ∈ (ending Γ K l c cover sel).gain, g.1.key = none := fun g hg => by
  simp only [ending] at hg
  split at hg
  · cases hg
  · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hg; rfl

theorem ending_keep {A : Type} {l : List A} {c : A → Query} {cover : Bool} {sel : A → Ref → Bool} :
    ∀ f, f.key ≠ none → ((ending Γ K l c cover sel).keep f).True t := fun f hf => by
  simp only [ending, Query.true_not, Query.true_ex, Query.true_and]
  rintro ⟨x, -, -, h⟩
  cases f <;> first | exact absurd rfl hf | exact absurd h Query.true_ff

include hG hp in
/-- **O12 and O13**, after their success: the contents that end are removed (B1.1.5, B1.4.5). -/
theorem advance_ending {r : Demand Θ} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st ob w st') (hin : r.Inner) {s' : S3} (hflat : st'.S.flat = s')
    {A : Type} {l : List A} {c : A → Query} {cover : Bool} {sel : A → Ref → Bool} {x : A} {q₀ : Nat}
    (hx : x ∈ l) (hc : ∀ y, (c y).True t ↔ y = x) (hfa : Falls Γ K ρ st.S.flat t (sel x) q₀)
    (hsel : cover = false → ∀ q k, ρ.plc Γ K q = some k → (sel x q = true ↔ partOf st.S.P k q₀)) (h : Fallen cover q₀ st.S.flat s')
    (hpin : ∀ l, st.S.flat.Usable l → isLeaf st.S.P l → FreedPlace st.S.P q₀ l → st.S.flat.pin l = false)
    (hV : ∀ m v, st'.V m = some v → st.V m = some v) :
    Rep Γ K Θ G N ρ val st' ((ending Γ K l c cover sel).tick t) := by
  have hst := (storedInv_preserved hp.inv.kernel hp.inv.heldAtLeaf hp.inv.stored hs).1
  refine hp.next hG hs hin (by rw [hflat]; exact follows_ending hp hx hc hfa hsel h hpin) (hp.keys_same ending_gain ending_keep rfl rfl rfl)
    (fun m v hv => hp.valid m v (hV m v hv)) fun q m v hq hv ho => Eff.tick_gains.2 (.inl ⟨hp.due q m v hq (hV m v hv) ho, ?_⟩)
  -- a leaf that keeps a content does not end
  obtain ⟨h₁, h₂, h₃, -⟩ := (hst.vInvO m).1 (by rw [hv]; nofun)
  rw [hflat] at h₂
  have h₃ : st'.S.flat.I m = .init := h₃
  rw [hflat] at h₃
  have h₁ : isLeaf st'.S.flat.P m := h₁
  rw [hflat, h.places] at h₁
  obtain ⟨h₄, h₅⟩ := (h.usable m).1 h₂
  rw [h.init m h₁ h₄.lt] at h₃
  simp only [ending, Query.true_not, Query.true_ex, Query.true_and, hc]
  rintro ⟨y, -, rfl, hg⟩
  have hg := (hfa q m hq h₄).1 hg
  split at h₃
  · cases h₃
  · rename_i hn
    refine h₅ ⟨hg, ?_⟩
    cases cover with
    | true => exact .inl rfl
    | false => exact .inr fun h => hn ⟨rfl, h⟩

/-! ## O1, O2, O15 and O14 (S1 §60, §61, §71, §74) -/

include hp in
/-- The facts on the names after a creation at the position `i₀` (B3.2.1). -/
theorem Rep.keys_renewed {i₀ m n : Nat} {b : Option Nat} {E : Eff} (hE : ∀ e ∈ E.gain, e.1.key = none) (hk : ∀ f, f.key ≠ none → (E.keep f).True t) :
    Keys Γ K Θ G N (ρ.renewed i₀ m n b) val (((Eff.mk (fun f => Query.when (renewed (i₀ + 1) f = false)) []).also E).tick t) := by
  refine ⟨fun f hf => ?_, fun k τ v hk' hτ hv ho => ?_⟩
  · rw [Eff.tick_also] at hf
    simp only [gains_nil, false_or, Query.true_when] at hf
    rcases hf with ⟨hf, hr, -⟩ | ⟨e, he, rfl, -⟩
    · have := hp.keys.says f hf
      cases f with
      | right k j a =>
        obtain ⟨v, x, h₁, h₂, h₃⟩ := this
        exact ⟨v, x, h₁, h₂, by rw [Naming.renewed_aut (of_decide_eq_false hr)]; exact h₃⟩
      | place k j p =>
        obtain ⟨v, x, h₁, h₂, h₃⟩ := this
        exact ⟨v, x, h₁, h₂, by rw [Naming.renewed_plc (of_decide_eq_false hr)]; exact h₃⟩
      | _ => exact this
    · have := hE e he
      generalize e.1 = f at this ⊢
      cases f <;> first | trivial | cases this
  · rw [Eff.tick_also]
    exact .inl ⟨hp.keys.owing k τ v hk' hτ hv ho, show (Query.when (false = false)).True t from Query.true_when.2 rfl, hk _ nofun⟩

theorem keepsUnits_renewed {i₀ m n : Nat} {b : Option Nat} (h : i₀ ∉ unitSites K) : KeepsUnits K ρ (ρ.renewed i₀ m n b) := fun u hu => by
  have : u ≠ i₀ := fun e => h (e ▸ hu)
  have hne : u + 1 ≠ i₀ + 1 := by omega
  exact ⟨by simp only [Naming.renewed]; exact ite_eq_right hne, fun k hk => by rw [Naming.renewed_aut hne] at hk; exact hk⟩

theorem newRight_key {n : Ref} {m : Mode} {og ft : Ref → Query} : ∀ g ∈ newRight Γ K G n m og ft, g.1.key = none := fun g hg => by
  simp only [newRight, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hg
  rcases hg with ((((rfl | rfl) | hg) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩)
  · rfl
  · rfl
  · split at hg
    · cases List.mem_singleton.1 hg; rfl
    · cases hg
  · rfl
  · rfl

include hp in
/-- The facts on a new right (S1 §60, §61): those of an authority of this mode, origin and footprint, held by the current frame. -/
theorem gains_right {i₀ m n k : Nat} (hn : st.S.flat.A.length = m) (hsh : Γ.shape K (i₀ + 1) = []) {og ft : Ref → Query} {md : Mode} {a : Ref} {i : Nat} {fp : List Nat}
    (ha : ρ.aut a = some i) (has : a.site ≠ i₀ + 1) (hog : ∀ c, (og c).True t ↔ c = a)
    (hft : ∀ l ∈ store Γ K, (Γ.kids K l).isEmpty = true → ((ft l).True t ↔ ∃ q, ρ.plc Γ K l = some q ∧ q ∈ fp))
    (hfp : ∀ q ∈ fp, isLeaf st.S.P q) {f : Atom} (hf : f.Role Γ K G) :
    Gains (newRight Γ K G ⟨i₀ + 1, k, false⟩ md og ft) t f ↔ ∃ c Q, f.auth Γ K (ρ.renewed i₀ m n none) st.S.flat.top = some (c, Q) ∧
      c = ⟨i₀ + 1, k, false⟩ ∧ Q ⟨md, some i, fp, .frame st.S.flat.top, true⟩ := by
  have hplc : ∀ q, (ρ.renewed i₀ m n none).plc Γ K q = ρ.plc Γ K q := fun q => by
    by_cases hq : q.site = i₀ + 1
    · simp [Naming.plc, hq, hsh]
    · exact Naming.renewed_plc hq
  have hmd : Gains (if md = .modify then [(Atom.excl ⟨i₀ + 1, k, false⟩, Query.tt)] else []) t f ↔ md = .modify ∧ f = .excl ⟨i₀ + 1, k, false⟩ := by
    split <;> simp [*, eq_comm]
  simp only [newRight, gains_append, gains_cons, gains_nil, or_false, gains_map, Query.true_tt, and_true, mem_leaves, hog, hmd]
  cases f with
  | act c => simp only [Atom.act.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, Atom.auth, Option.some.injEq, Prod.mk.injEq]
             exact ⟨fun e => ⟨_, _, ⟨rfl, rfl⟩, e.symm, trivial⟩, fun ⟨_, _, ⟨h₁, _⟩, h₂, _⟩ => (h₁.trans h₂).symm⟩
  | excl c => simp only [Atom.excl.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Atom.auth, Option.some.injEq, Prod.mk.injEq]
              exact ⟨fun e => ⟨_, _, ⟨rfl, rfl⟩, e.2, e.1⟩, fun ⟨_, _, ⟨h₁, h₃⟩, h₂, h₄⟩ => ⟨by subst h₃; exact h₄, h₁.trans h₂⟩⟩
  | framed c => simp only [Atom.framed.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Atom.auth, Option.some.injEq, Prod.mk.injEq]
                exact ⟨fun e => ⟨_, _, ⟨rfl, rfl⟩, e.symm, rfl⟩, fun ⟨_, _, ⟨h₁, _⟩, h₂, _⟩ => (h₁.trans h₂).symm⟩
  | held c q =>
    simp only [reduceCtorEq, false_and, and_false, exists_false, or_false, Atom.auth, Option.some.injEq, Prod.mk.injEq, false_iff]
    rintro ⟨_, Q, ⟨_, rfl⟩, -, q', -, h⟩; cases h
  | org c d =>
    simp only [Atom.org.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Atom.auth, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨d', -, ⟨rfl, rfl⟩, rfl⟩
      exact ⟨_, _, ⟨rfl, rfl⟩, rfl, i, by rw [Naming.renewed_aut has]; exact ha, rfl⟩
    · rintro ⟨_, Q, ⟨rfl, rfl⟩, rfl, j, h₁, h₂⟩
      cases h₂
      refine ⟨d, hf.2, ⟨rfl, rfl⟩, ?_⟩
      by_cases hd : d.site = i₀ + 1
      · obtain ⟨-, -, e⟩ := Naming.renewed_site hd h₁
        have := (hp.names.autIn _ _ ha).2; omega
      · rw [Naming.renewed_aut hd] at h₁; exact hp.names.autInj _ _ _ h₁ ha
  | foot c l =>
    simp only [Atom.foot.injEq, reduceCtorEq, false_and, and_false, exists_false, or_false, false_or, Atom.auth, Option.some.injEq, Prod.mk.injEq]
    constructor
    · rintro ⟨l', ⟨h₁, h₂⟩, ⟨rfl, rfl⟩, h₃⟩
      obtain ⟨q, h₄, h₅⟩ := (hft _ h₁ h₂).1 h₃
      exact ⟨_, _, ⟨rfl, rfl⟩, rfl, q, by rw [hplc]; exact h₄, h₅⟩
    · rintro ⟨_, Q, ⟨rfl, rfl⟩, rfl, q, h₁, h₂⟩
      rw [hplc] at h₁
      have hk := (hp.names.leaf h₁).1 (hfp q h₂)
      exact ⟨l, ⟨hf.2, hk⟩, ⟨rfl, rfl⟩, (hft l hf.2 hk).2 ⟨q, h₁, h₂⟩⟩
  | _ => simp [Atom.auth]

/-- The position `i₀` is that of an operation that creates `n` authorities (B3.2.1). -/
structure Creates (Γ : Decls) (K : Skel) (i₀ n : Nat) : Prop where
  lt : i₀ < K.size
  shape : Γ.shape K (i₀ + 1) = []
  made : madeAt Γ K i₀ = n
  pin : i₀ ∉ pinners K
  unit : i₀ ∉ unitSites K

include hp in
theorem Rep.named_leaf {l : Ref} {p : Ref} {j : Nat} (hj : ρ.plc Γ K p = some j) (hl : l ∈ store Γ K) (hk : (Γ.kids K l).isEmpty = true) :
    Γ.Part K l p ↔ ∃ q, ρ.plc Γ K l = some q ∧ q ∈ region st.S j := by
  constructor
  · intro h
    have e : p.site = l.site := by rw [(Decls.above_eq h).2]
    exact hp.names.leaf_of hj (Decls.leaves_mem.2 ⟨e ▸ (mem_store.1 hl).2.1, h, hk⟩)
  · rintro ⟨q, h₁, h₂⟩; exact (hp.names.part' h₁ hj).1 (mem_footprint.1 h₂).2.2

include hG hp in
/-- The new rights of an O1 or an O2, after its success, with its designations (S1 §60, §61; B3.2.1). -/
theorem advance_rights {r : Demand Θ} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 r st ob w st') (hin : r.Inner) {i₀ : Nat} {ys : List Authority}
    (hc : Creates Γ K i₀ ys.length) (hflat : st'.S.flat = { st.S.flat with A := st.S.flat.A ++ ys }) (hV : st'.V = st.V) (hy : ∀ y ∈ ys, y.active = true)
    (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) {l : List (Atom × Query)} (hk : ∀ g ∈ l, g.1.key = none)
    (hl : ∀ f, f.Role Γ K G → (Gains l t f ↔ ∃ c Q, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top = some (c, Q) ∧
      ∃ k y, ys[k]? = some y ∧ c = ⟨i₀ + 1, k, false⟩ ∧ Q y))
    {x : Option Nat} {g : NKey → List (Atom × Query)} {v : LVal} (hw : w.2 = some v)
    (ht : ∀ k, Tells Γ K Θ G (ρ.renewed i₀ st.S.flat.A.length ys.length none) t k (some v) (g k)) :
    Rep Γ K Θ G N (ρ.renewed i₀ st.S.flat.A.length ys.length none) (bound val x w.2) st'
      (((Eff.mk (fun f => Query.when (renewed (i₀ + 1) f = false)) []).also (giving x g { gain := l })).tick t) := by
  rw [Eff.tick_giving_also, hw]
  have hE : ∀ e ∈ ((Eff.mk (fun f => Query.when (renewed (i₀ + 1) f = false)) []).also { gain := l }).gain, e.1.key = none := fun e he =>
    hk e (by simpa [Eff.also] using he)
  obtain ⟨g₁, g₂, g₃⟩ := giving_facts (N := N) (val := val) (x := x) (g := g) (v := v) (s' := st'.S.flat)
    (by rw [hflat]; exact follows_rights hp hc.lt hc.made hc.shape hc.pin hy hv hl) (hp.keys_renewed hk fun _ _ => Query.true_tt) hE ht
  refine hp.next hG hs hin g₁ g₂ (by rw [hV]; exact hp.valid) fun q k u hq h ho => ?_
  have hns : q.site ≠ i₀ + 1 := fun e => by
    have := (Naming.plc_some.1 hq).2.1; rw [e, hc.shape] at this; exact absurd this (Nat.not_lt_zero _)
  rw [g₃ _ rfl, Eff.tick_also]
  rw [Naming.renewed_plc hns] at hq
  exact .inl ⟨hp.due q k u hq (hV ▸ h) ho, Query.true_when.2 (decide_eq_false hns), Query.true_tt⟩

include hp in
theorem Rep.site_ne {i₀ i : Nat} {a : Ref} (ha : ρ.aut a = some i) (hact : st.S.flat.Active i) (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) :
    a.site ≠ i₀ + 1 := fun e => by
  have hm := (hp.names.autIn _ _ ha).1
  exact hv a (e ▸ (mem_auths.1 hm).1) ((hp.roles.act hm).2 ⟨i, ha, hact⟩)

include hG hp in
/-- **O1**, after its success (S1 §60). -/
theorem advance_derive {d : Opd} {m : Mode} {a p : Ref} {i j i₀ : Nat} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 (.derive i j m : Demand Θ) st ob w st')
    (hc : Creates Γ K i₀ 1) (hr : Resolves Γ K ρ env t d a p i j) (hact : st.S.flat.Active i)
    (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N (ρ.renewed i₀ st.S.flat.A.length 1 none) (bound val x w.2) st' ((headEff Γ K G i₀ (.derive d m : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (deriveEff (st.S.view 0) i (region st.S j) m) := h₁
  have hflat : st'.S.flat = { st.S.flat with A := st.S.flat.A ++ [⟨m, some i, region st.S j, .frame st.S.flat.top, true⟩] } := by
    rw [h₁, hp.solo.view]; exact flat_set rfl
  refine advance_rights hG hp (ys := [⟨m, some i, region st.S j, .frame st.S.flat.top, true⟩]) (v := .desig st.S.flat.A.length j) hs trivial hc hflat h₂
    (fun y hy => by cases List.mem_singleton.1 hy; rfl) hv newRight_key (fun f hf => ?_) (by rw [h₃]; rfl) fun k => ?_
  · rw [gains_right hp (m := st.S.flat.A.length) (n := 1) (k := 0) rfl hc.shape hr.aut (hp.site_ne hr.aut hact hv) hr.right
      (fun l hl hk => by rw [hr.covers]; exact hp.named_leaf hr.plc hl hk) (fun q hq => (mem_footprint.1 hq).2.1) hf]
    refine exists_congr fun c => exists_congr fun Q => and_congr_right fun _ => ⟨fun ⟨h, h'⟩ => ⟨0, _, rfl, h, h'⟩, ?_⟩
    rintro ⟨k, y, e, h, h'⟩
    have : k = 0 := by have := lt_of_getElem? e; simp at this; exact this
    subst this; cases e; exact ⟨h, h'⟩
  · refine ⟨fun e he => ?_, fun f hf => ?_, fun _ _ _ h => nomatch h⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
      rcases he with (rfl | rfl) | ⟨_, -, rfl⟩ <;> rfl
    · simp only [gains_append, gains_cons, gains_nil, or_false, gains_map, hr.place] at hf
      rcases hf with (⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨q, -, rfl, rfl⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, _, rfl, rfl, Naming.renewed_new (Nat.zero_lt_one)⟩
      · refine ⟨_, _, rfl, rfl, ?_⟩
        rw [Naming.renewed_plc]; · exact hr.plc
        intro e; have := (Naming.plc_some.1 hr.plc).2.1; rw [e, hc.shape] at this; exact absurd this (Nat.not_lt_zero _)

include hG hp in
/-- **O2**, after its success (S1 §61). -/
theorem advance_split {d : Opd} {rs : List (List Opd)} {a p : Ref} {i j i₀ : Nat} {ps : List (List Nat)} {ob : Obs} {w : Edge × Option LVal}
    (hs : Succ 0 (.split i j ps : Demand Θ) st ob w st') (hc : Creates Γ K i₀ rs.length) (hr : Resolves Γ K ρ env t d a p i j) (hact : st.S.flat.Active i)
    (hal : Along (Along fun o q => ∃ p, ρ.plc Γ K p = some q ∧ st.S.flat.Usable q ∧ ∀ p', (onPlace o p').True t ↔ p' = p) rs ps)
    (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N (ρ.renewed i₀ st.S.flat.A.length rs.length none) (bound val x w.2) st' ((headEff Γ K G i₀ (.split d rs : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (splitEff (st.S.view 0) i (splitRegions st.S ps)) := h₁
  let ys := (splitRegions st.S ps).map fun r => (⟨.modify, some i, r, .frame st.S.flat.top, true⟩ : Authority)
  have hflat : st'.S.flat = { st.S.flat with A := st.S.flat.A ++ ys } := by rw [h₁, hp.solo.view]; exact flat_set rfl
  obtain ⟨hlen, hget⟩ := hal.get
  have hyl : ys.length = rs.length := by simp [ys, splitRegions, hlen]
  have hys : ∀ (k : Nat) (y : Authority), ys[k]? = some y ↔ ∃ r, ps[k]? = some r ∧ y = ⟨.modify, some i, r.flatMap (region st.S), .frame st.S.flat.top, true⟩ := by
    intro k y
    simp only [ys, splitRegions, List.getElem?_map, Option.map_map, Option.map_eq_some_iff, Function.comp]
    exact exists_congr fun r => and_congr_right fun _ => eq_comm
  have hns : ∀ {q : Ref} {k}, ρ.plc Γ K q = some k → q.site ≠ i₀ + 1 := fun h e => by
    have := (Naming.plc_some.1 h).2.1; rw [e, hc.shape] at this; exact absurd this (Nat.not_lt_zero _)
  have key := advance_rights hG hp (x := x) (ys := ys) (i₀ := i₀) (l := rs.zipIdx.flatMap fun r => newRight Γ K G ⟨i₀ + 1, r.2, false⟩ .modify (onRight d) fun l => Query.ex r.1 fun o => covers Γ K o l)
    (g := fun k => (.bound k, .tt) :: rs.zipIdx.flatMap fun r => (.right k (r.2 + 1) ⟨i₀ + 1, r.2, false⟩, .tt) ::
      (store Γ K).map fun p => (.place k (r.2 + 1) p, match r.1 with | [o] => onPlace o p | _ => onPlace d p))
    (v := .desigs (splitDesigs st.S.flat.A.length j ps)) hs trivial (hyl.symm ▸ hc) hflat h₂
    (fun y hy => by obtain ⟨r, -, rfl⟩ := List.mem_map.1 hy; rfl) hv
    (fun g hg => by obtain ⟨r, -, hg⟩ := List.mem_flatMap.1 hg; exact newRight_key g hg) (fun f hf => ?_) (by rw [h₃]; rfl) fun k => ?_
  · rw [hyl] at key; exact key
  · rw [gains_flatMap]
    have one : ∀ (r : List Opd) (k : Nat), rs[k]? = some r → ∀ qs, ps[k]? = some qs → (Gains (newRight Γ K G ⟨i₀ + 1, k, false⟩ .modify (onRight d) fun l => Query.ex r fun o => covers Γ K o l) t f ↔
        ∃ c Q, f.auth Γ K (ρ.renewed i₀ st.S.flat.A.length ys.length none) st.S.flat.top = some (c, Q) ∧ c = ⟨i₀ + 1, k, false⟩ ∧
          Q ⟨.modify, some i, qs.flatMap (region st.S), .frame st.S.flat.top, true⟩) := by
      intro r k hk qs hqs
      refine gains_right hp rfl hc.shape hr.aut (hp.site_ne hr.aut hact hv) hr.right (fun l hl hkl => ?_) (fun q hq => ?_) hf
      · have hrel := hget k r qs hk hqs
        simp only [Query.true_ex, covers]
        constructor
        · rintro ⟨o, ho, p', hp', ho'⟩
          obtain ⟨q, hq, p'', g₁, -, g₂⟩ := hrel.mem ho
          cases (g₂ p').1 ho'
          obtain ⟨m, g₃, g₄⟩ := (hp.named_leaf g₁ hl hkl).1 hp'
          exact ⟨m, g₃, List.mem_flatMap.2 ⟨q, hq, g₄⟩⟩
        · rintro ⟨m, g₃, g₄⟩
          obtain ⟨q, hq, g₄⟩ := List.mem_flatMap.1 g₄
          obtain ⟨o, ho, p', g₁, -, g₂⟩ := hrel.mem' hq
          exact ⟨o, ho, p', (hp.named_leaf g₁ hl hkl).2 ⟨m, g₃, g₄⟩, (g₂ p').2 rfl⟩
      · obtain ⟨_, -, h⟩ := List.mem_flatMap.1 hq; exact (mem_footprint.1 h).2.1
    constructor
    · rintro ⟨⟨r, k⟩, hrk, hg⟩
      have hk := List.mem_zipIdx_iff_getElem?.1 hrk
      obtain ⟨qs, hqs⟩ : ∃ qs, ps[k]? = some qs := ⟨_, List.getElem?_eq_getElem (hlen ▸ lt_of_getElem? hk)⟩
      obtain ⟨c, Q, g₁, g₂, g₃⟩ := (one r k hk qs hqs).1 hg
      exact ⟨c, Q, g₁, k, _, (hys _ _).2 ⟨qs, hqs, rfl⟩, g₂, g₃⟩
    · rintro ⟨c, Q, g₁, k, y, hk, g₂, g₃⟩
      obtain ⟨qs, hqs, rfl⟩ := (hys _ _).1 hk
      obtain ⟨r, hr₀⟩ : ∃ r, rs[k]? = some r := ⟨_, List.getElem?_eq_getElem (hlen ▸ lt_of_getElem? hqs)⟩
      exact ⟨(r, k), List.mem_zipIdx_iff_getElem?.2 hr₀, (one r k hr₀ qs hqs).2 ⟨c, Q, g₁, g₂, g₃⟩⟩
  · refine ⟨fun e he => ?_, fun f hf => ?_, fun _ _ _ h => nomatch h⟩
    · simp only [List.mem_cons, List.mem_flatMap, List.mem_map] at he
      rcases he with rfl | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩ <;> rfl
    · have hsd : ∀ (k : Nat) (qs : List Nat), ps[k]? = some qs → (splitDesigs st.S.flat.A.length j ps)[k]? =
          some (st.S.flat.A.length + k, match qs with | [q] => q | _ => j) := fun k qs h => by
        simp only [splitDesigs, List.getElem?_map, List.getElem?_zipIdx, h, Option.map_some, Nat.zero_add]
        rfl
      simp only [gains_cons, gains_flatMap, gains_map] at hf
      rcases hf with ⟨rfl, -⟩ | ⟨⟨r, k'⟩, hrk, ⟨rfl, -⟩ | ⟨q, -, rfl, hq⟩⟩
      · exact ⟨_, rfl⟩
      all_goals
        have hk := List.mem_zipIdx_iff_getElem?.1 hrk
        obtain ⟨qs, hqs⟩ : ∃ qs, ps[k']? = some qs := ⟨_, List.getElem?_eq_getElem (hlen ▸ lt_of_getElem? hk)⟩
      · exact ⟨_, _, rfl, hsd k' qs hqs, Naming.renewed_new (by rw [hyl]; exact lt_of_getElem? hk)⟩
      · refine ⟨_, _, rfl, hsd k' qs hqs, ?_⟩
        have hrel := hget k' r qs hk hqs
        have fin : ∀ {k}, ρ.plc Γ K q = some k → (ρ.renewed i₀ st.S.flat.A.length ys.length none).plc Γ K q = some k := fun h => by
          rw [Naming.renewed_plc (hns h)]; exact h
        cases hrel with
        | nil => cases (hr.place q).1 hq; exact fin hr.plc
        | cons h₁ h₂ =>
          cases h₂ with
          | nil => obtain ⟨p', g₁, -, g₂⟩ := h₁; cases (g₂ q).1 hq; exact fin g₁
          | cons => cases (hr.place q).1 hq; exact fin hr.plc

include hG hp in
/-- **O15**, after its success (S1 §74): the site has one active obligation, that of the result. -/
theorem advance_pin {d : Opd} {a p : Ref} {i j i₀ : Nat} {ob : Obs} {w : Edge × Option LVal} (hs : Succ 0 (.pin i j : Demand Θ) st ob w st')
    (hi : i₀ ∈ pinners K) (hr : Resolves Γ K ρ env t d a p i j) (hu : st.S.flat.Usable j) (hv : ∀ q ∈ store Γ K, t (.pinned i₀ q) ≠ true) {X : Type} (x : Option Nat) :
    Rep Γ K Θ G N (ρ.pinned i₀ st.S.flat.pins.length) (bound val x w.2) st' ((headEff Γ K G i₀ (.pin d : Head Θ X) x).tick t) := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (pinEff (st.S.view 0) j) := h₁
  have h₂ : st'.V = st.V := h₂
  have hflat : st'.S.flat = pinEff st.S.flat j := by rw [h₁, hp.solo.view]; exact flat_set rfl
  have h₃ : w.2 = some (.data [st.S.flat.pins.length]) := by rw [h₃]; rfl
  unfold headEff
  simp only
  rw [Eff.tick_giving_also, h₃]
  have hE : ∀ e ∈ ((Eff.mk (fun f => Query.when (repinned i₀ f = false)) []).also
      { gain := (store Γ K).map fun p => (.pinned i₀ p, onPlace d p) }).gain, e.1.key = none := fun e he => by
    simp only [Eff.also, List.nil_append, List.mem_map] at he
    obtain ⟨_, -, rfl⟩ := he; rfl
  have hkeys : Keys Γ K Θ G N (ρ.pinned i₀ st.S.flat.pins.length) val (((Eff.mk (fun f => Query.when (repinned i₀ f = false)) []).also
      { gain := (store Γ K).map fun p => (.pinned i₀ p, onPlace d p) }).tick t) := by
    refine ⟨fun f hf => ?_, fun k τ v hk hτ hv ho => ?_⟩
    · rw [Eff.tick_also] at hf
      rcases hf with ⟨hf, hk, -⟩ | hf | ⟨e, he, rfl, -⟩
      · have := hp.keys.says f hf
        cases f with
        | oblig k m =>
          obtain ⟨o, e₁, e₂⟩ := this
          have hm : m ≠ i₀ := of_decide_eq_false (Query.true_when.1 hk)
          exact ⟨o, e₁, by simp only [Naming.pinned]; rw [ite_eq_right hm]; exact e₂⟩
        | _ => exact this
      · exact absurd hf gains_nil
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; trivial
    · rw [Eff.tick_also]
      exact .inl ⟨hp.keys.owing k τ v hk hτ hv ho, show (Query.when (false = false)).True t from Query.true_when.2 rfl, Query.true_tt⟩
  have htell : ∀ k, Tells Γ K Θ G (ρ.pinned i₀ st.S.flat.pins.length) t k (some (.data [st.S.flat.pins.length]))
      ([(.bound k, .tt), (.oblig k i₀, .tt)] ++ (singles Γ K G).map fun t => (.owing k t, unsure G t)) := by
    refine fun k => ⟨fun e he => ?_, fun f hf => ?_, fun τ u hτ hv ho => ?_⟩
    · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at he
      rcases he with (rfl | rfl) | ⟨_, -, rfl⟩ <;> rfl
    · simp only [gains_append, gains_cons, gains_nil, or_false, gains_map] at hf
      rcases hf with (⟨rfl, -⟩ | ⟨rfl, -⟩) | ⟨_, -, rfl, -⟩
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl, by simp [Naming.pinned]⟩
      · trivial
    · simp only [gains_append, gains_map]
      exact .inr ⟨τ, hτ, rfl, unsure_true hG ho⟩
  obtain ⟨g₁, g₂, g₃⟩ := giving_facts (x := x) (s' := st'.S.flat) (by rw [hflat]; exact follows_pin hp hr hu hi hv) hkeys hE htell
  refine hp.next hG hs trivial g₁ g₂ (by rw [h₂]; exact hp.valid) fun q k u hq h ho => ?_
  rw [g₃ _ rfl, Eff.tick_also]
  exact .inl ⟨hp.due q k u hq (h₂ ▸ h) ho, show (Query.when (false = false)).True t from Query.true_when.2 rfl, Query.true_tt⟩

/-! ### O14 -/

theorem bind_some (env : Env) (x : Nat) (v : LVal) : Ern.ControlFlow.bind env (some x) (some v) = fun m => if m = x then some v else env m := rfl

theorem lasts_cons {κ A : Type} [DecidableEq κ] {p : κ × A} {l : List (κ × A)} :
    lasts (p :: l) = if l.any fun q => decide (q.1 = p.1) then lasts l else p :: lasts l := rfl

/-- Names bound one after the other: the last binding of a name holds (B2.7.1). -/
theorem install_last : ∀ {vs : List (Nat × LVal)} {env : Env} {x : Nat},
    install env vs x = match pick (lasts vs) x with | some v => some v | none => env x
  | [], _, _ => rfl
  | (y, v) :: vs, env, x => by
    have ih := install_last (vs := vs) (env := bind env (some y) (some v)) (x := x)
    show install (bind env (some y) (some v)) vs x = _
    rw [ih, bind_some, lasts_cons]
    by_cases hy : (vs.any fun q => decide (q.1 = y)) = true
    · rw [ite_eq_left hy]
      cases hp : pick (lasts vs) x with
      | some w => rfl
      | none =>
        have : x ≠ y := fun e => by
          subst e
          obtain ⟨p, hp', e⟩ := List.any_eq_true.1 hy
          obtain ⟨q, h₁, h₂⟩ := lasts_key (List.mem_map.2 ⟨p, hp', of_decide_eq_true e⟩)
          have := pick_lasts h₁; rw [h₂, hp] at this; cases this
        simp [this]
    · rw [ite_eq_right hy]
      by_cases hx : x = y
      · subst hx
        have : pick (lasts vs) x = none := pick_lasts_none fun h => hy (by
          obtain ⟨p, hp, e⟩ := List.mem_map.1 h; exact List.any_eq_true.2 ⟨p, hp, by simp [e]⟩)
        rw [this]; simp [pick]
      · have : pick ((y, v) :: lasts vs) x = pick (lasts vs) x := by
          unfold pick; rw [List.find?_cons, decide_eq_false (Ne.symm hx)]
        rw [this]; cases pick (lasts vs) x <;> simp [hx]

theorem lasts_maps {κ κ' A B : Type} [DecidableEq κ] [DecidableEq κ'] {h : κ → κ'} (hi : ∀ a b, h a = h b → a = b) {f : A → B} :
    ∀ {l : List (κ × A)}, lasts (l.map fun p => (h p.1, f p.2)) = (lasts l).map fun p => (h p.1, f p.2)
  | [] => rfl
  | p :: l => by
    have : ((l.map fun p => (h p.1, f p.2)).any fun q => decide (q.1 = h p.1)) = l.any fun q => decide (q.1 = p.1) := by
      rw [List.any_map]; exact congrArg (List.any l) (funext fun q => decide_eq_decide.2 ⟨hi _ _, congrArg h⟩)
    simp only [List.map_cons, lasts, this]
    split
    · exact lasts_maps hi
    · rw [List.map_cons, lasts_maps hi]

theorem lasts_map {κ A B : Type} [DecidableEq κ] {f : A → B} {l : List (κ × A)} : lasts (l.map fun p => (p.1, f p.2)) = (lasts l).map fun p => (p.1, f p.2) :=
  lasts_maps (h := id) (fun _ _ e => e)

theorem pick_maps {κ κ' A B : Type} [DecidableEq κ] [DecidableEq κ'] {h : κ → κ'} (hi : ∀ a b, h a = h b → a = b) {f : A → B} {k : κ} :
    ∀ {l : List (κ × A)}, pick (l.map fun p => (h p.1, f p.2)) (h k) = (pick l k).map f
  | [] => rfl
  | p :: l => by
    unfold pick
    rw [List.map_cons, List.find?_cons, List.find?_cons]
    by_cases e : p.1 = k
    · simp [e]
    · have : h p.1 ≠ h k := fun e' => e (hi _ _ e')
      simp only [e, this, decide_false]; exact pick_maps hi

theorem pick_map {κ A B : Type} [DecidableEq κ] {f : A → B} {k : κ} {l : List (κ × A)} : pick (l.map fun p => (p.1, f p.2)) k = (pick l k).map f :=
  pick_maps (h := id) (fun _ _ e => e)

/-- The values of the names after an O14 with the parts `ps` (B2.1.3, B2.1.4). -/
def parted (val : NKey → Option LVal) (ps : List (Nat × Nat)) (a r : Nat) (k : NKey) : Option LVal :=
  match k with
  | (0, x, 0) => match pick (lasts ps) x with
    | some i => some (.desig a (r + i))
    | none => val k
  | _ => val k

include he in
theorem Gives.parted {u : UnitDecl} {a r : Nat} : Gives (u.designate env a r) (parted val u.parts a r) := by
  refine ⟨fun x => ?_, fun a p => he.2 a p⟩
  show (match pick (lasts u.parts) x with | some i => some (LVal.desig a (r + i)) | none => val (nVar x)) = install env (u.parts.map fun p => (p.1, .desig a (r + p.2))) x
  rw [install_last, lasts_map (f := fun i => LVal.desig a (r + i)), pick_map (f := fun i => LVal.desig a (r + i))]
  cases pick (lasts u.parts) x with
  | none => exact he.1 x
  | some i => rfl

include hG hp in
/-- **O14**, after its success (S1 §71; B2.1.4), for the unit `u` of the position `i₀`. -/
theorem advance_alloc {i₀ : Nat} {u : UnitDecl} {a p : Ref} {pr i j : Nat} {ob : Obs} {w : Edge × Option LVal}
    (hs : Succ 0 (.alloc pr j u.shape : Demand Θ) st ob w st') (hd : (K.declAt i₀).bind (·.unit) = some u) (hr : Resolves Γ K ρ env t u.owner a p i j)
    (hkd : ∀ q < u.shape.length, Kinded Θ G (kindOf Γ K ⟨i₀ + 1, q, false⟩) (st.S.P.length + q))
    (hv : ∀ c ∈ rightsOf Γ K G (i₀ + 1), t (.act c) ≠ true) (hv' : ∀ c ∈ spotsOf Γ K (i₀ + 1), t (.live c) ≠ true) :
    Rep Γ K Θ G N (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)) (parted val u.parts st.S.flat.A.length st.S.flat.P.length) st'
      ((creating Γ K G i₀ u).tick t) := by
  obtain ⟨h₁, h₂, h₃, hl, -⟩ := succ_parts hs
  have h₁ : st'.S = st.S.set (allocEff (st.S.view 0) j (u.shape.at st.S.P.length)) := h₁
  have h₂ : st'.V = st.V := h₂
  have hflat : st'.S.flat = allocEff st.S.flat j (u.shape.at st.S.flat.P.length) := by rw [h₁, hp.solo.view]; exact flat_set rfl
  have hst : AllocStatic Θ.ks.toK st.S.flat pr j (u.shape.at st.S.flat.P.length) := by
    have : AllocStatic Θ.ks.toK (st.S.view 0) pr j (u.shape.at st.S.P.length) := hl.1
    rw [hp.solo.view] at this; exact this
  obtain ⟨hlt, hsh, hmd, hpn⟩ := unit_site (Γ := Γ) hd
  have hm1 : madeAt Γ K i₀ = 1 := by
    rw [hmd, ← hst.oneRoot]
    simp only [Decls.rootsOf, rootIdx, Alloc.length_toShape]
    rw [show (u.shape.at st.S.flat.P.length).length = u.shape.length by simp [UnitShape.at]]
    refine congrArg List.length (List.filter_congr fun q _ => ?_)
    simp only [LocalShape.toShape, UnitShape.at, List.getElem?_map]
    cases h : u.shape[q]? with
    | none => rfl
    | some e => cases e with | mk e₁ e₂ => cases e₁ <;> rfl
  have htr := follows_alloc hp hlt hd hst hr hpn hsh hm1 hkd hv hv'
  have hst' := (storedInv_preserved hp.inv.kernel hp.inv.heldAtLeaf hp.inv.stored hs).1
  have htk : ∀ f, (creating Γ K G i₀ u).tick t f = true ↔ (t f = true ∧ renewed (i₀ + 1) f = false ∧
      (f.key.any fun k => decide (k ∈ (u.parts.map fun p => (nVar p.1, Origin.none)).map (·.1))) = false) ∨ Gains (creating Γ K G i₀ u).gain t f := fun f => by
    rw [Eff.tick_gains]
    simp only [creating, Eff.also, rebinds, Query.true_and, Query.true_when, Query.true_tt, and_true]
  have hbase : ∀ {q : Ref} {m : Nat}, m < st.S.flat.P.length → (ρ.renewed i₀ st.S.flat.A.length 1 (some st.S.flat.P.length)).plc Γ K q = some m → q.site ≠ i₀ + 1 := by
    intro q m hm hq hs
    obtain ⟨-, -, r, hb, e⟩ := Naming.plc_some.1 hq
    simp only [Naming.renewed, hs, ite_true, Option.some.injEq] at hb; omega
  -- a name that is not one of the parts keeps its value
  have hval : ∀ {k}, k ∉ (u.parts.map fun p => (nVar p.1, Origin.none)).map (·.1) → parted val u.parts st.S.flat.A.length st.S.flat.P.length k = val k := by
    intro k hk
    unfold parted
    split
    · rename_i x
      rw [pick_lasts_none fun h => hk ?_]
      obtain ⟨p, hp, e⟩ := List.mem_map.1 h
      exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨p, hp, rfl⟩, by simp [nVar, e]⟩
    · rfl
  have hpart : ∀ {p : Nat × Nat}, p ∈ lasts u.parts → parted val u.parts st.S.flat.A.length st.S.flat.P.length (nVar p.1) =
      some (.desig st.S.flat.A.length (st.S.flat.P.length + p.2)) := fun {p} h => by
    show (match pick (lasts u.parts) p.1 with | some i => some (LVal.desig st.S.flat.A.length (st.S.flat.P.length + i)) | none => val (nVar p.1)) = _
    rw [pick_lasts h]
  refine hp.next hG hs trivial (by rw [hflat]; exact htr) ⟨fun f hf => ?_, fun k τ v hk hτ hv ho => ?_⟩ (by rw [h₂]; exact hp.valid) fun q m v hq h ho => ?_
  · rcases (htk f).1 hf with ⟨hf, hrn, hk⟩ | hf
    · have key : ∀ {k}, f.key = some k → parted val u.parts st.S.flat.A.length st.S.flat.P.length k = val k := fun {k} e => hval fun h => by
        rw [e] at hk; simp only [Option.any_some, decide_eq_false_iff_not] at hk; exact hk h
      have := hp.keys.says f hf
      cases f with
      | right k j a =>
        obtain ⟨v, x, e₁, e₂, e₃⟩ := this
        exact ⟨v, x, (key rfl).trans e₁, e₂, by rw [Naming.renewed_aut (of_decide_eq_false hrn)]; exact e₃⟩
      | place k j p =>
        obtain ⟨v, x, e₁, e₂, e₃⟩ := this
        exact ⟨v, x, (key rfl).trans e₁, e₂, by rw [Naming.renewed_plc (of_decide_eq_false hrn)]; exact e₃⟩
      | bound k => obtain ⟨v, e₁⟩ := this; exact ⟨v, (key rfl).trans e₁⟩
      | fits k ts => obtain ⟨v, e₁, e₂⟩ := this; exact ⟨v, (key rfl).trans e₁, e₂⟩
      | oblig k m => obtain ⟨v, e₁, e₂⟩ := this; exact ⟨v, (key rfl).trans e₁, e₂⟩
      | _ => trivial
    · cases hfk : f.key with
      | none => cases f <;> first | trivial | cases hfk
      | some k =>
        have : ∃ p ∈ lasts u.parts, f = .bound (nVar p.1) ∨ f = .right (nVar p.1) 0 ⟨i₀ + 1, 0, false⟩ ∨ (f = .place (nVar p.1) 0 ⟨i₀ + 1, p.2, false⟩ ∧ p.2 < u.shape.length) := by
          simp only [creating, Eff.also, rebinds, List.nil_append, gains_append, gains_flatMap, gains_map, gains_cons, gains_nil, or_false, Query.true_when] at hf
          rcases hf with ⟨p, hp', h⟩ | ((⟨q, -, h | h⟩ | ⟨q, -, h, -⟩) | ⟨r, -, (((h | h) | ⟨q, -, h, -⟩) | ⟨q, -, h, -⟩) | ⟨q, -, h, -⟩⟩) | ⟨p, hp', h | h | h⟩
          · obtain ⟨y, -, rfl⟩ := List.mem_map.1 (lasts_sub hp'); exact absurd h gains_nil
          · rw [← h.1] at hfk; cases hfk
          · rw [← h.1] at hfk; cases hfk
          · rw [← h] at hfk; cases hfk
          · rw [← h.1] at hfk; cases hfk
          · rw [← h.1] at hfk; cases hfk
          · rw [← h] at hfk; cases hfk
          · rw [← h] at hfk; cases hfk
          · rw [← h] at hfk; cases hfk
          · exact ⟨p, hp', .inl h.1.symm⟩
          · exact ⟨p, hp', .inr (.inl h.1.symm)⟩
          · exact ⟨p, hp', .inr (.inr ⟨h.1.symm, h.2⟩)⟩
        obtain ⟨p, hp', rfl | rfl | ⟨rfl, hlt'⟩⟩ := this
        · exact ⟨_, hpart hp'⟩
        · exact ⟨_, _, hpart hp', rfl, Naming.renewed_new Nat.zero_lt_one⟩
        · exact ⟨_, _, hpart hp', rfl, Naming.plc_some.2 ⟨rfl, by rw [hsh]; exact hlt', _, by simp [Naming.renewed], rfl⟩⟩
  · have hk' : k ∉ (u.parts.map fun p => (nVar p.1, Origin.none)).map (·.1) := fun h => by
      rw [List.map_map] at h
      obtain ⟨p, hp', e⟩ := lasts_key (l := u.parts) (k := k.2.1) (by
        obtain ⟨p, hp', rfl⟩ := List.mem_map.1 h; exact List.mem_map.2 ⟨p, hp', rfl⟩)
      have : k = nVar p.1 := by obtain ⟨q, -, rfl⟩ := List.mem_map.1 h; rw [e]; rfl
      rw [this, hpart hp'] at hv; cases hv
    rw [hval hk'] at hv
    exact (htk _).2 (.inl ⟨hp.keys.owing k τ v hk hτ hv ho, rfl, by simp only [Atom.key, Option.any_some]; exact decide_eq_false hk'⟩)
  · have hc := (hst'.vInvO m).1 (by rw [h]; nofun)
    have hm : m < st.S.flat.P.length := Nat.lt_of_not_le fun hle => by
      have hi : st'.S.flat.I m = .init := hc.2.2.1
      rw [hflat] at hi
      have hi : (if st.S.flat.P.length ≤ m then InitSt.uninit else st.S.flat.I m) = .init := hi
      rw [ite_eq_left hle] at hi; cases hi
    have hs := hbase hm hq
    rw [Naming.renewed_plc hs] at hq
    exact (htk _).2 (.inl ⟨hp.due q m v hq (h₂ ▸ h) ho, decide_eq_false hs, rfl⟩)

end
end Ern.ControlFlow
