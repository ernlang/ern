import Ern.ControlFlow.Classed

/-!
# The order of the pairs in conflict (B7.26–30; S2 C44–C47, C51)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.26–30, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C44–C47, C51.2(c), (d), (f).

* `Unfolding.opens_first`: each initial write comes before each operation (B1.6);
* `hb_launch`, `hb_complete`: the two orders that a program without lock and without synchronizing access has between contexts: from the creator, up to its creation, to the created context; from a context to what an observer of its completion does after the observation;
* `Observed`, `Observed.hb`: the second one along a chain of observed delegations;
* `hb_disposed`: the third one, from a release of a mutex to the acquisition that reads it;
* `lifetime_ordered`: the condition `LifetimeOrdered` of C51 reduces to the pairs of distinct contexts, which a protocol has to order: the identity of the storage, or its freshness, gives no edge; the initial writes have theirs;
* `synchronized_ordered`: the condition on the leaves of the class `Synchronized`, where no right orders the accesses: one edge of the named protocol for each pair;
* `handoff_ordered`, `confined_ordered`: the loss that a pair in conflict asks for is there, before the later access, as a step of the earlier context (S2 C45, L1, L2), and the conditions of C51 on these pairs reduce to one edge for each of them, from that loss to the later access. This is what the protocol gives.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- **From the creator to the created context** (B7.26, first row; S2 C32.2, C47): each event of the creator up to its creation, the losses and the constructions included, comes before each event of the created context. -/
theorem hb_launch (h : Unfolding H s) {i c : Nat} {ps : List Nat} {sh : UnitShape} {vs : List (Nat × Nat × Nat)} {o : Obs} (hi : H i = some (.done c (.launch ps sh vs) o (s i) (s (i + 1)))) {a b : (ρ.chronicle H).Ev}
    (ha : (ρ.graph H rf mo).ctx a = c) (hle : a.1 ≤ i) (hb : (ρ.graph H rf mo).ctx b = (s i).S.C.length) : (ρ.graph H rf mo).HB a b := by
  obtain ⟨p, q, -, -, -, -, -, -, hsw, h₁, h₂⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) h hi rfl
  have hpq : (ρ.graph H rf mo).HB p q := .single (.inr hsw)
  have hap : (ρ.graph H rf mo).HB a q := by
    rcases h₁ a ha hle with rfl | hpo
    · exact hpq
    · exact .trans (.single (.inl hpo)) hpq
  rcases h₂ b hb with rfl | hpo
  · exact hap
  · exact .tail hap (.inl hpo)

/-- **From an ended context to the observer** (B7.27, second row; S2 C32.3, C47): each event of a context, its losses and the ends of its C7 included, comes before what an observer of its completion does from the observation on. -/
theorem hb_complete (h : Unfolding H s) {t q c n : Nat} {o o' : Obs} (ht : H t = some (.done n .finish o (s t) (s (t + 1)))) (hq : H q = some (.done c (.join n) o' (s q) (s (q + 1)))) {a b : (ρ.chronicle H).Ev}
    (ha : (ρ.graph H rf mo).ctx a = n) (hb : (ρ.graph H rf mo).ctx b = c) (hle : q ≤ b.1) : (ρ.graph H rf mo).HB a b := by
  obtain ⟨p, r, -, hr, -, hcr, -, -, hsw, h₁, h₂⟩ := restituted (rf := rf) (mo := mo) (ρ := ρ) h ht hq
  have hpr : (ρ.graph H rf mo).HB p r := .single (.inr hsw)
  have har : (ρ.graph H rf mo).HB a r := by
    rcases h₁ a ha with rfl | hpo
    · exact hpr
    · exact .trans (.single (.inl hpo)) hpr
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact .tail har (.inl (h₂ b hb hlt))
  · -- a C8 has one event
    have : b = r := by
      refine ev_ext (heq.symm.trans hr.symm) ?_
      have one : ∀ e : (ρ.chronicle H).Ev, e.1 = q → e.2.1 = 0 := fun e he => by
        obtain ⟨x, hx, hk, -⟩ := Realization.event e
        rw [he] at hx; cases hq.symm.trans hx
        exact Nat.lt_one_iff.1 hk
      rw [one b heq.symm, one r hr]
    rw [this]; exact har

/-- A context that exists later has been created in between (S2 C4). -/
theorem Unfolding.creation (h : Unfolding H s) {k i c : Nat} (hki : k ≤ i) (hc : c < (s i).S.C.length) (hk : (s k).S.C.length ≤ c) : ∃ a a' ps sh vs o, k ≤ a ∧ a < i ∧ H a = some (.done a' (.launch ps sh vs) o (s a) (s (a + 1))) ∧ (s a).S.C.length = c := by
  induction hki with
  | refl => omega
  | @step i hki ih =>
    replace hki : k ≤ i := hki
    replace hc : c < (s (i + 1)).S.C.length := hc
    by_cases hci : c < (s i).S.C.length
    · obtain ⟨a, a', ps, sh, vs, o, h₁, h₂, h₃⟩ := ih hci
      exact ⟨a, a', ps, sh, vs, o, h₁, Nat.lt_succ_of_lt h₂, h₃⟩
    · rcases h.step i with ⟨a', d, o, w, hH, hs⟩ | ⟨e, -⟩
      · have hcr := succ_created hs
        by_cases hd : d.Creates
        · rw [ite_eq_left hd] at hcr
          cases d with
          | launch ps sh vs => exact ⟨i, a', ps, sh, vs, o, hki, Nat.lt_succ_self i, hH, by omega⟩
          | _ => exact absurd hd (by simp [Demand.Creates])
        · rw [ite_eq_right hd] at hcr; omega
      · rw [e] at hc; exact absurd hc hci

/-- An initial write is a write of the initial context, and is not atomic (B1.6; S2 C31). -/
theorem Unfolding.opens_at (h : Unfolding H s) {ws : List (Nat × Nat)} {st : Shared} {a : (ρ.chronicle H).Ev} (hx : H a.1 = some (.initial ws st)) : a.1 = 0 ∧ (ρ.graph H rf mo).ctx a = 0 ∧ (ρ.graph H rf mo).sync? a = none ∧ ∃ l v, (l, v) ∈ ws ∧ ρ.Material l ∧ traitAt ρ H a = some (.write l v) := by
  obtain ⟨x, hx', hk, -⟩ := Realization.event a
  cases hx.symm.trans hx'
  obtain ⟨⟨l, v⟩, hm, e⟩ := List.mem_map.1 (show (ρ.events (.initial ws st))[a.2.1] ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
  obtain ⟨hm, hM⟩ := List.mem_filter.1 hm
  refine ⟨(h.initial _ _ _ hx).1, by rw [graph_ctx hx hk, ← e], (Realization.event_role a _ hx hk).trans (by rw [← e]; rfl), l, v, hm, of_decide_eq_true hM, by rw [traitAt_some hx hk, ← e]⟩

/-- **Each initial write comes before every operation, attempt and interrupted phase, in `hb`** (B1.6; B7.26; S2 C28, C31–C33): in the initial context by its order; in another one through its creation, whose creator has this order before it. The interleaving gives none of it, and two initial writes are out of this statement. -/
theorem Unfolding.opens_first (h : Unfolding H s) {ws : List (Nat × Nat)} {st : Shared} {a : (ρ.chronicle H).Ev} (hx : H a.1 = some (.initial ws st)) : ∀ {b : (ρ.chronicle H).Ev}, b.1 ≠ 0 → (ρ.graph H rf mo).HB a b := by
  obtain ⟨ha, hca, -⟩ := h.opens_at (rf := rf) (mo := mo) hx
  have key : ∀ (n : Nat) (b : (ρ.chronicle H).Ev), (ρ.graph H rf mo).ctx b < n → b.1 ≠ 0 → (ρ.graph H rf mo).HB a b := fun n => by
    induction n with
    | zero => intro b hb; omega
    | succ n ih =>
      intro b hb hb₀
      by_cases hc : (ρ.graph H rf mo).ctx b = 0
      · exact .single (.inl ⟨hca.trans hc.symm, .inl (by omega)⟩)
      -- the creation of its context
      have hC : (s 0).S.C.length = 1 := by
        obtain ⟨-, -, -, ⟨statics, hS⟩, -⟩ := h.initial _ _ _ hx
        rw [← ha, hS]; rfl
      obtain ⟨k, a', ps, sh, vs, o, hk, h₁, h₂⟩ : ∃ k a' ps sh vs o, k ≤ b.1 ∧ H k = some (.done a' (.launch ps sh vs) o (s k) (s (k + 1))) ∧ (s k).S.C.length = (ρ.graph H rf mo).ctx b := by
        rcases event_context (rf := rf) (mo := mo) h b with hl | ⟨h₁, -, c, ps, sh, vs, o, h₂⟩
        · obtain ⟨k, a', ps, sh, vs, o, -, g₁, g₂, g₃⟩ := h.creation (Nat.zero_le b.1) (Nat.lt_of_not_le fun h' => not_live_of_ge h' hl) (by rw [hC]; omega)
          exact ⟨k, a', ps, sh, vs, o, Nat.le_of_lt g₁, g₂, g₃⟩
        · exact ⟨b.1, c, ps, sh, vs, o, Nat.le_refl _, h₂, h₁.symm⟩
      have hk₀ : k ≠ 0 := fun e => by rw [e, ← ha, hx] at h₁; cases h₁
      obtain ⟨-, -, hlv, -⟩ := h.done _ _ _ _ _ _ h₁
      have hlt : a' < (s k).S.C.length := Nat.lt_of_not_le fun h' => not_live_of_ge h' hlv
      obtain ⟨p, q, hp, -, hcp, -, -, -, -⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) h h₁ rfl
      exact .trans (ih p (by omega) (by omega)) (hb_launch h h₁ hcp (Nat.le_of_eq hp) h₂.symm)
  exact fun {b} hb => key _ b (Nat.lt_succ_self _) hb

/-- Two initial writes are on two leaves, in the order of these leaves (B1.6): one is not before the other and after it, and none is on the unit of the other. -/
theorem Unfolding.opens_apart (h : Unfolding H s) {ws : List (Nat × Nat)} {st : Shared} {a b : (ρ.chronicle H).Ev} (ha : H a.1 = some (.initial ws st)) (hb : b.1 = a.1) {l l' v v' : Nat} (hl : traitAt ρ H a = some (.write l v)) (hl' : traitAt ρ H b = some (.write l' v')) : (a.2.1 < b.2.1 ↔ l < l') ∧ (l = l' → a = b) := by
  obtain ⟨-, -, -, -, -, hs⟩ := h.initial _ _ _ ha
  obtain ⟨x, hx, hk, -⟩ := Realization.event a
  cases ha.symm.trans hx
  obtain ⟨y, hy, hk', -⟩ := Realization.event b
  rw [hb] at hy; cases ha.symm.trans hy
  rw [traitAt_some ha hk] at hl
  rw [traitAt_some (e := b) (by rw [hb]; exact ha) hk'] at hl'
  have hs : (ρ.events (.initial ws st)).Pairwise fun x y => ∀ l l' v v', x.2 = .write l v → y.2 = .write l' v' → l < l' :=
    List.pairwise_map.2 ((hs.sublist List.filter_sublist).imp fun h _ _ _ _ e e' => by cases e; cases e'; exact h)
  have hs := List.pairwise_iff_getElem.1 hs
  have lt : ∀ {i j : Nat} (hi : i < (ρ.events (.initial ws st)).length) (hj : j < (ρ.events (.initial ws st)).length) {l l' v v'}, (ρ.events (.initial ws st))[i].2 = .write l v → (ρ.events (.initial ws st))[j].2 = .write l' v' → i < j → l < l' := fun {_ _} hi hj {_ _ _ _} e e' hij => hs _ _ hi hj hij _ _ _ _ e e'
  have e₁ := Option.some.inj hl
  have e₂ := Option.some.inj hl'
  refine ⟨⟨lt hk hk' e₁ e₂, fun hlt => ?_⟩, fun e => ?_⟩
  · rcases Nat.lt_trichotomy a.2.1 b.2.1 with g | g | g
    · exact g
    · simp only [g] at e₁; rw [e₁] at e₂; cases e₂; omega
    · have := lt hk' hk e₂ e₁ g; omega
  · refine ev_ext hb.symm ?_
    rcases Nat.lt_trichotomy a.2.1 b.2.1 with g | g | g
    · have := lt hk hk' e₁ e₂ g; omega
    · exact g
    · have := lt hk' hk e₂ e₁ g; omega

/-- **The observed delegations** (B7.10; B7.27; B7.39, H1): at the entry `q` the context `c` has observed the completion of `n`; or it has observed that of a context which, before it ended, had itself observed that of `n` in this way. It follows the actual observations: neither the creation of a context, nor its parent, nor an end of a right counts. -/
inductive Observed (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (n : Nat) : Nat → Nat → Prop where
  | direct {t q c : Nat} {o o' : Obs} : H t = some (.done n .finish o (s t) (s (t + 1))) → H q = some (.done c (.join n) o' (s q) (s (q + 1))) → Observed H s n c q
  | through {d q' t q c : Nat} {o o' : Obs} : Observed H s n d q' → q' < t → H t = some (.done d .finish o (s t) (s (t + 1))) → H q = some (.done c (.join d) o' (s q) (s (q + 1))) → Observed H s n c q

/-- **What a delegate has done comes before what follows the last observation** (B7.27, second row; B7.39, H1; S2 C32.3, C47): each event of `n`, its accesses, its losses and the ends of its C7 included, comes before each event of `c` from the observation on. By induction on the observed delegations: `po` to each `complete`, `sw` to each C8, `po` to the next `complete`. -/
theorem Observed.hb (h : Unfolding H s) {n c q : Nat} (hc : Observed H s n c q) : ∀ {a b : (ρ.chronicle H).Ev}, (ρ.graph H rf mo).ctx a = n → (ρ.graph H rf mo).ctx b = c → q ≤ b.1 → (ρ.graph H rf mo).HB a b := by
  induction hc with
  | direct ht hq => exact fun ha hb hle => hb_complete h ht hq ha hb hle
  | through _ hlt ht hq ih =>
    intro a b ha hb hle
    obtain ⟨p, hp, hcp, -⟩ := completed_last (rf := rf) (mo := mo) (ρ := ρ) h ht
    exact .trans (ih ha hcp (by rw [hp]; exact Nat.le_of_lt hlt)) (hb_complete h ht hq hcp hb hle)

/-- The operations that put a mutex at disposal: C17 and C18, with their order in the realization (S2 C17, C18, C48). -/
def Disposes (ρ : Realization Θ) (m : Nat) (d : Demand Θ) (o : MemOrder) : Prop := (∃ v g, d = .mutex (.unlock (v, m) g) ∧ o = ρ.orders.rel) ∨ ∃ v, d = .mutex (.recover (v, m)) ∧ o = ρ.orders.reset

/-- **From a release to the next holder** (B7.28, third row; S2 C17, C18, C48, C49): `x` is the store of a release or of a recovery of the mutex `m`, or a member of its release sequence, and the acquisition of `m'` on the same controller reads it. Then each event of the context that released, up to the release, comes before each event of the one that acquires, from the acquisition on: the accesses under the grant and the loss of the grant, before the gain and the accesses under the new one. A recovery orders the events of the context that recovers, and nothing of the former holder: that asks for its own chain. -/
theorem hb_disposed {i j c c' m m' u : Nat} {v' : Nat} {s' : UnitShape} {d : Demand Θ} {ord : MemOrder} {o o' : Obs} (hi : H i = some (.done c d o (s i) (s (i + 1)))) (hd : Disposes ρ m d ord) (hp : ReleaseOrder ord)
    (hj : H j = some (.done c' (.mutex (.acquire (v', m') s')) o' (s j) (s (j + 1)))) (ha : AcquireOrder ρ.orders.acq) (hu : controllerAt Θ.L (s i).S m = some u) (hu' : controllerAt Θ.L (s j).S m' = some u)
    {x : (ρ.chronicle H).Ev} {a b : (ρ.chronicle H).Ev} (hx : ∀ p, p.1 = i → (ρ.graph H rf mo).acc? p = some (.atomic u ord (.write ρ.free)) → (ρ.graph H rf mo).RSMember u p x) (hr : ∀ q, q.1 = j → (ρ.graph H rf mo).acc? q = some (.atomic u ρ.orders.acq (.rmw ρ.free ρ.busy)) → rf x q)
    (hac : (ρ.graph H rf mo).ctx a = c) (hai : a.1 ≤ i) (hbc : (ρ.graph H rf mo).ctx b = c') (hbj : j ≤ b.1) : (ρ.graph H rf mo).HB a b := by
  -- the event of the release is the last one of its entry
  obtain ⟨B, hB⟩ : ∃ B, ρ.beat c (s i) (s (i + 1)) d o = { before := B, main := .store u ord ρ.free } := by
    rcases hd with ⟨v, g, rfl, rfl⟩ | ⟨v, rfl, rfl⟩
    · exact ⟨[.loss], by simp [Realization.beat, hu]⟩
    · exact ⟨[], by simp [Realization.beat, hu]⟩
  have hf : d.fresh (s i).S = none := by rcases hd with ⟨v, g, rfl, -⟩ | ⟨v, rfl, -⟩ <;> rfl
  have hA : ρ.beat c' (s j) (s (j + 1)) (.mutex (.acquire (v', m') s')) o' = { before := [], main := .update u ρ.orders.acq ρ.free ρ.busy, after := [.marker] } := by simp [Realization.beat, hu']
  have hlen : (ρ.events (.done c d o (s i) (s (i + 1)))).length = B.length + 1 := by
    show ((ρ.beat c (s i) (s (i + 1)) d o).all.map (c, ·) ++ (d.fresh (s i).S).toList.map fun n => (n, Trait.role (.start n))).length = _
    rw [hB, hf]; simp [Beat.all]
  have hlen' : 0 < (ρ.events (.done c' (.mutex (.acquire (v', m') s')) o' (s j) (s (j + 1)))).length := by
    show 0 < ((ρ.beat c' (s j) (s (j + 1)) (.mutex (.acquire (v', m') s')) o').all.map (c', ·) ++ _).length
    rw [hA]; simp [Beat.all]
  let p := produced hi B.length (by rw [hlen]; exact Nat.lt_succ_self _)
  let q := produced hj 0 hlen'
  have acc : ∀ {e : (ρ.chronicle H).Ev} {t : Trait}, traitAt ρ H e = some t → (ρ.graph H rf mo).acc? e = accOf (ρ.mark t) := fun {e t} ht => by
    obtain ⟨x, hx, hk, he⟩ := Realization.event e
    rw [traitAt_some hx hk] at ht
    exact acc_of (by rw [← Option.some.inj ht]; exact congrArg Event.attrs he)
  have hpa : (ρ.graph H rf mo).acc? p = some (.atomic u ord (.write ρ.free)) := by
    rw [acc (main_trait (e := p) hi (by rw [hB]; rfl)), hB]; rfl
  have hqa : (ρ.graph H rf mo).acc? q = some (.atomic u ρ.orders.acq (.rmw ρ.free ρ.busy)) := by
    rw [acc (main_trait (e := q) hj (by rw [hA]; rfl)), hA]; rfl
  have hpc := (main_event (rf := rf) (mo := mo) (e := p) hi (by rw [hB]; rfl)).1
  have hqc := (main_event (rf := rf) (mo := mo) (e := q) hj (by rw [hA]; rfl)).1
  refine (locked (p := p) (x := x) (q := q) (u := u) ⟨ord, _, hpa, trivial, hp⟩ ⟨_, _, hqa, trivial, ha⟩ (hx p rfl hpa) (hr q rfl hqa)).2 a b ?_ ?_
  · rcases Nat.lt_or_eq_of_le hai with hlt | heq
    · exact .inr ⟨hac.trans hpc.symm, .inl hlt⟩
    · obtain ⟨x, hx₁, hk, -⟩ := Realization.event a
      rw [heq] at hx₁
      cases hi.symm.trans hx₁
      rw [hlen] at hk
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | he
      · exact .inr ⟨hac.trans hpc.symm, .inr ⟨heq, hlt⟩⟩
      · exact .inl (ev_ext heq he)
  · rcases Nat.lt_or_eq_of_le hbj with hlt | heq
    · exact .inr ⟨hqc.trans hbc.symm, .inl hlt⟩
    · rcases Nat.eq_zero_or_pos b.2.1 with he | hpos
      · exact .inl (ev_ext heq.symm he)
      · exact .inr ⟨hqc.trans hbc.symm, .inr ⟨heq, hpos⟩⟩

/-- **The condition of C51 on the lives of the storage, reduced to what a protocol has to give** (B7.28; S2 C51): within one context, the order of its events gives it; between two contexts, an edge has to be shown, for the birth as for the end. The history gives which one comes first, and no edge: neither a fresh identity nor the same address orders anything. -/
theorem lifetime_ordered (h : Unfolding H s) (htests : ∀ i c d v st, H i = some (.tried c d v st) → ∀ t ∈ ρ.tests st d v, ∀ l, t.leaf = some l → st.S.flat.Usable l) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {lbls : List Label} {K : StepEvents (ρ.chronicle H).Ev}
    (hcross : ∀ a v l t, traitAt ρ H a = some t → t.leaf = some l → (ρ.graph H rf mo).ctx a ≠ (ρ.graph H rf mo).ctx v → (traitAt ρ H v = some (.begins l) → (ρ.chronicle H).Before v a → (ρ.graph H rf mo).HB v a) ∧ (traitAt ρ H v = some (.ends l) → (ρ.chronicle H).Before a v → (ρ.graph H rf mo).HB a v)) :
    LifetimeOrdered (ρ.graph H rf mo) (storageOf ρ H lbls (ρ.graph H rf mo) K) := by
  have mark : ∀ e : (ρ.chronicle H).Ev, ∃ t, traitAt ρ H e = some t ∧ ((ρ.graph H rf mo).ev e).attrs = ρ.mark t := fun e => by
    obtain ⟨x, hx, hk, he⟩ := Realization.event e
    exact ⟨_, traitAt_some hx hk, congrArg Event.attrs he⟩
  have access : ∀ a : (ρ.chronicle H).Ev, (ρ.graph H rf mo).IsAcc a → ∃ t l, traitAt ρ H a = some t ∧ t.leaf = some l ∧ (storageOf ρ H lbls (ρ.graph H rf mo) K).sid a = l := fun a ha => by
    obtain ⟨t, ht, hm⟩ := mark a
    unfold Graph.IsAcc Graph.acc? at ha
    rw [hm] at ha
    have : ∃ l, t.leaf = some l := by cases t <;> first | exact ⟨_, rfl⟩ | exact absurd rfl ha
    obtain ⟨l, hl⟩ := this
    exact ⟨t, l, ht, hl, by show ((traitAt ρ H a).bind Trait.leaf).getD 0 = l; rw [ht]; show (t.leaf).getD 0 = l; rw [hl]; rfl⟩
  have bound : ∀ (v : (ρ.chronicle H).Ev) b x, ((ρ.graph H rf mo).ev v).attrs = .validity ⟨b, x⟩ → traitAt ρ H v = some (if b then .begins x else .ends x) := fun v b x hv => by
    obtain ⟨t, ht, hm⟩ := mark v
    rw [hm] at hv
    rw [ht]
    cases t with
    | begins l => cases hv; rfl
    | ends l => cases hv; rfl
    | read l v | write l v => by_cases h : OneUnit Θ l <;> simp [Realization.mark, h] at hv
    | _ => cases hv
  have within : ∀ {a b : (ρ.chronicle H).Ev}, (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx b → (ρ.chronicle H).Before a b → (ρ.graph H rf mo).HB a b := fun hc hb => .single (.inl ⟨hc, hb⟩)
  refine ⟨fun a v ha hv => ?_, fun a v ha hv => ?_, fun w a hw ha _ hne => ?_⟩
  · obtain ⟨t, l, ht, hl, hsid⟩ := access a ha
    have hb := bound v true _ hv
    rw [hsid] at hb
    have hbf := (within_life h htests ht hl).1 v hb
    by_cases hc : (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx v
    · exact within hc.symm hbf
    · exact (hcross a v l t ht hl hc).1 hb hbf
  · obtain ⟨t, l, ht, hl, hsid⟩ := access a ha
    have hb := bound v false _ hv
    rw [hsid] at hb
    have hbf := (within_life h htests ht hl).2 v hb
    by_cases hc : (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx v
    · exact within hc hbf
    · exact (hcross a v l t ht hl hc).2 hb hbf
  · -- an initial write
    have hw := (Bool.and_eq_true _ _ ▸ (show (startsWith (H w.1) ((ρ.graph H rf mo).acc? w) && _) = true from hw)).1
    obtain ⟨ws, st, hx⟩ : Opening ρ H w := by
      unfold startsWith at hw
      split at hw
      · rename_i h' _; exact ⟨_, _, h'⟩
      · rename_i h' _; exact ⟨_, _, h'⟩
      · cases hw
    refine h.opens_first hx fun h₀ => hne ?_
    rw [(h.opens_at (rf := rf) (mo := mo) hx).2.1, (h.opens_at (rf := rf) (mo := mo) (a := a) (by rw [h₀, ← (h.initial _ _ _ hx).1]; exact hx)).2.1]

section
variable {N : Nat} {K : StepEvents (ρ.chronicle H).Ev} {statics : Statics}

/-- The first public step starts from the first state. -/
theorem publicState_zero (h : Unfolding H s) : publicState H s N 0 = (s 0).kern := by
  have quiet : ∀ j, j ≤ N → (∀ i, i < j → publicAt H i = []) → (s j).kern = (s 0).kern := fun j _ hq => kern_still h (Nat.zero_le _) fun m _ hm => hq m hm
  unfold publicState
  cases he : (publics H N)[0]? with
  | none =>
    refine quiet N (Nat.le_refl _) fun i hi => ?_
    rcases publicAt_length (H := H) i with e | ⟨l, e⟩
    · exact e
    · have : (i, l) ∈ publics H N := publics_mem.2 ⟨hi, by show (i, l) ∈ publicAt H i; rw [e]; exact .head _⟩
      rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.1 (List.getElem?_eq_none_iff.1 he))] at this; cases this
  | some p =>
    obtain ⟨hk, hp⟩ := List.getElem?_eq_some_iff.1 he
    have hN := (publics_mem.1 (List.getElem_mem hk)).1
    rw [hp] at hN
    refine quiet p.1 (Nat.le_of_lt hN) fun i hi => ?_
    rcases publicAt_length (H := H) i with e | ⟨l, e⟩
    · exact e
    · exfalso
      have : (i, l) ∈ publics H N := publics_mem.2 ⟨Nat.lt_trans hi hN, by show (i, l) ∈ publicAt H i; rw [e]; exact .head _⟩
      obtain ⟨q, hq, e'⟩ := List.getElem_of_mem this
      have := (publics_lt hq hk).1 (by rw [e', hp]; exact hi)
      omega

/-- The later access of a pair is covered by a capability that allows the mode it uses (S2 C36, C42, C43, 12a). -/
theorem used_allowed (h : Unfolding H s) {R : CtlOrders} {j : Nat} {y : LeafAccess} (hy : StepAccess Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) j y) :
    MemoryModel.Access.Allows (cap (publicState H s N j).1 (publicState H s N j).2.1 (ctxAt ((publics H N).map (·.2)) j) y.leaf) (usedMode Θ.ks (publicState H s N) ((publics H N).map (·.2)) j y) := by
  obtain ⟨hj, acc, hc, hy⟩ := hy
  obtain ⟨he, hs⟩ := publics_run (N := N) h j hj
  have hk : KInvCA (publicState H s N j).1 := by
    have hj' : j < (publics H N).length := by simpa using hj
    rw [publicState_at hj']; exact h.kernels _
  rw [ctxAt_eq hj]
  unfold usedMode
  split
  · rename_i hu
    obtain ⟨_, hu⟩ := hu
    exact cap_of_usesModify hk he hs hc hy hu
  · exact cap_covers hk.1.1.1 he hs hc y hy

/-- **The conditions of C51 on the exclusive pairs, reduced to one edge** (B7.28–30; S2 C44–C46, C51.2(f)): the loss exists before the later access, as a step of the earlier context; what remains is an edge from the event of this loss to the later access. The run starts from an initial state with empty registries. -/
theorem handoff_ordered (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) (hK : Depicts ρ H N K) (R : CtlOrders)
    (hedge : ∀ i j r x y b d, ConflictPair Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) i j x y → r < j → ctxAt ((publics H N).map (·.2)) r = ctxAt ((publics H N).map (·.2)) i →
      FirstCompatible IncompatModify (publicState H s N) i (ctxAt ((publics H N).map (·.2)) i) x.leaf (usedMode Θ.ks (publicState H s N) ((publics H N).map (·.2)) j y) r → K.ev r = some b → K.ev j = some d → (ρ.graph H rf mo).HB b d) :
    HandoffOrdered Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := fun i j x y hp hx _ a d _ hd => by
  obtain ⟨hj, -⟩ := id hp.right
  have hal := used_allowed h hp.right
  rw [← hp.leaf] at hal
  obtain ⟨r, hf, -, hr, hrl, hreq⟩ := loss_marker_modify h.disjoint hst ((publicState_zero h).trans h₀) (publics_run h) hp.lt (Nat.le_of_lt hj) (Ne.symm hp.ctx) hal hx
  obtain ⟨b, hb⟩ := hK.present h (k := r) (by simpa using hrl)
  exact ⟨r, hr, hf, b, hb, hedge i j r x y b d hp hr ((ctxAt_eq hrl).trans hreq) hf hb hd⟩

/-- **The same for the leaves of the class `Confined`** (B7.22; S2 C35, C43, C46, C51.2(c)), with its own criterion, from the exclusion of the capabilities of two contexts. -/
theorem confined_ordered (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) (hK : Depicts ρ H N K) (R : CtlOrders) (hex : ConfinedExcl Θ.ks (publicState H s N) ((publics H N).map (·.2)))
    (hedge : ∀ i j r x y b d, ConflictPair Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) i j x y → r < j → ctxAt ((publics H N).map (·.2)) r = ctxAt ((publics H N).map (·.2)) i →
      FirstCompatible IncompatConfined (publicState H s N) i (ctxAt ((publics H N).map (·.2)) i) x.leaf (usedMode Θ.ks (publicState H s N) ((publics H N).map (·.2)) j y) r → K.ev r = some b → K.ev j = some d → (ρ.graph H rf mo).HB b d) :
    ConfinedHandoff Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := fun i j x y hp hcl a d _ hd => by
  obtain ⟨hj, -⟩ := id hp.right
  have hal := used_allowed h hp.right
  rw [← hp.leaf] at hal
  obtain ⟨r, hf, -, hr, hrl, hreq⟩ := loss_marker_confined h.disjoint hst ((publicState_zero h).trans h₀) (publics_run h) (fun k hk d d' hne => hex k hk _ hcl d d' hne) hp.lt (Nat.le_of_lt hj) (Ne.symm hp.ctx) hal (allows_present (used_allowed h hp.left))
  obtain ⟨b, hb⟩ := hK.present h (k := r) (by simpa using hrl)
  exact ⟨r, hr, hf, b, hb, hedge i j r x y b d hp hr ((ctxAt_eq hrl).trans hreq) hf hb hd⟩

/-- **The condition of C51 on the leaves of the class `Synchronized`, reduced to what the named protocol gives** (B1.4.6–8; B7.22; B7.28; S2 C35, C44, C52, C51.2(d)). Under shared rights there is no loss between the two accesses, so the order cannot come from the rights: for each such pair the protocol has to give one edge, from an event of the first
context, at its access or after it, to one of the second context, at its access or before it: a publication that the other one observes (`hb_disposed`, `hb_launch`, `hb_complete`). The interleaving gives which access comes first, and no edge. -/
theorem synchronized_ordered (R : CtlOrders)
    (hedge : ∀ i j x y a d, ConflictPair Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) i j x y → ¬ ExclusivePair Θ.ks (publicState H s N) ((publics H N).map (·.2)) i j x y → SyncLeaf Θ.ks x.leaf → K.ev i = some a → K.ev j = some d →
      ∃ p q, (p = a ∨ (ρ.graph H rf mo).po a p) ∧ (q = d ∨ (ρ.graph H rf mo).po q d) ∧ (ρ.graph H rf mo).HB p q) :
    SyncOrdered Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := fun i j x y hp hx hs a d ha hd => by
  obtain ⟨p, q, h₁, h₂, h₃⟩ := hedge i j x y a d hp hx hs ha hd
  refine .inl ?_
  have h₄ : (ρ.graph H rf mo).HB a q := by
    rcases h₁ with rfl | h₁
    · exact h₃
    · exact .trans (.single (.inl h₁)) h₃
  rcases h₂ with rfl | h₂
  · exact h₄
  · exact .tail h₄ (.inl h₂)

end

end Ern.ControlFlow
