import Ern.ControlFlow.Coherent
import Ern.ControlFlow.Losses

/-!
# Where an operation empties a leaf of the class `Synchronized` (B1.4.5–8; B8.3; Appendix A, P35, P36; S1 §§63, 69; S2 C5, C26–C28, C33)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.4.5–8, B8.3 and P36, `ObservedEffectsCovered` and `VSource`. `Unsettles` says of an event that it is an obstacle to the sources that come before it. Here are its positions in the entry of the operation, for every history (`Unfolding`), without acceptance and without fragment. Several events of one entry can be such obstacles, for one loss of content only: the first one is that of the loss.

* `Unfolding.read_unobstructed`: no event of the entry of a read, up to this read, is an obstacle on its leaf: neither a birth, nor the copy of another leaf. `Unfolding.read_within`, `Unfolding.eligible_outside`, `Unfolding.original_outside`: in the clauses `last` of `Eligible` and `Original`, only the other entries are left. That a source exists is another obligation, and nothing here gives it;
* `Unfolding.emptied_from`: the first obstacle of an operation that leaves a leaf without content, and its place among the copies; `Unfolding.emptied_last`: the last event of the producer is one in each case; `Unfolding.ended_alone`: for an O12, this event can be the only one;
* `Unsettles.excludes`, `Unfolding.emptied_source`: what this does to the sources, with the `hb` edges that it needs: the order of the history gives none between two contexts;
* `unsettles_begun`: in an operation that the program stops in its phases, only the writes and the ends that it has made count.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-! ## The sources of a creation -/

/-- The sources of a list of transfers have no leaf beyond `N`, if each authority on such a leaf is held by a frame that is not the current one of the context (S1 §43; S2 C5, item 1). -/
theorem sources_before {k : K} {fin : S3} {c N f : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs → (∃ t r, T.stk c = t :: r ∧ t ≠ f) → (∀ (j : Nat) (z : Authority), T.A[j]? = some z → z.holder = .frame f ∨ ∀ l ∈ z.footprint, l < N) →
    ∀ v ∈ vs, ∀ l ∈ footprint T.P v.1, l < N
  | v :: vs, T, ⟨hp, hrest⟩, ⟨t, r, ht, hf⟩, hA, w, hw, l, hl => by
    rcases List.mem_cons.1 hw with rfl | hw
    · obtain ⟨g, -, hx, hall⟩ := hp.srcRight
      obtain ⟨y, hy, -, yl, -⟩ := eff_present (allows_present (hall l hl))
      refine (hA g y hy).resolve_left (fun h => ?_) l yl
      cases hx with
      | base hz _ _ hh =>
        cases Option.some.inj (hz.symm.trans hy)
        rw [h, SC.view_top ht] at hh; cases hh; exact hf rfl
      | held hz _ _ hh => cases Option.some.inj (hz.symm.trans hy); rw [h] at hh; cases hh
    · refine sources_before (T := transferEffC T c v.1 v.2) hrest ⟨t, r, ht, hf⟩ (fun j z hz => ?_) w hw l (by rw [show footprint (transferEffC T c v.1 v.2).P w.1 = _ from transfer_footprint T.flat v.1 v.2 w.1]; exact hl)
      have hz : (transferEff (T.view c) v.1 v.2).A[j]? = some z := hz
      rw [transfer_A_get] at hz
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hz
      rcases hA j x hx with h | h
      · exact .inl (by rw [ite_eq_right (by rw [h]; exact id)]; exact h)
      · exact .inr (by split <;> exact h)

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- **Each source of a legal creation existed before it** (S1 §43; S2 C4, C5, item 1): the creator has no right on the places of the new frame, not even between the phases. -/
theorem launch_sources (hk : KInvCA st.S) (hs : Succ c d st o w st') : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, v.2.1 < st.S.P.length := by
  rintro ps s vs rfl v hv
  have hp : LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).1
  obtain ⟨fin, htr⟩ := hp.loaded.transfers
  obtain ⟨hb₁, hb₂⟩ := hp.loaded.base hk
  have hvb : (v.2.1, st.S.P.length + v.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv
  obtain ⟨t, r, htr'⟩ := List.exists_cons_of_ne_nil hp.loaded.live
  have hlt : c < st.S.C.length := Nat.lt_of_not_le fun hge => hp.loaded.live (by unfold SC.stk; rw [List.getElem?_eq_none hge])
  have hstk : (spawnCreate st.S c (s.at st.S.P.length)).stk c = t :: r := by rw [spawnCreate, PreservationAux.spawn_stk, ite_eq_left hlt]; exact htr'
  obtain ⟨l, hl⟩ := exists_mem_footprint (s := (spawnCreate st.S c (s.at st.S.P.length)).flat) hb₁.2.1 _ v.2.1 (Nat.lt_succ_self _) (phases_usable htr hb₁ hb₂ _ hvb).1.lt
  refine Nat.lt_of_le_of_lt (Frames.partOf_le (mem_footprint.1 hl).2.2) (sources_before (f := st.S.nF) htr ⟨t, r, hstk, fun e => current_old hk hp.loaded.live ((SC.view_top htr').trans e)⟩ (fun j z hz => ?_) _ hvb l hl)
  rcases launch_auth (ps := []) (vs := []) hz with ⟨y, hy, hu, -⟩ | ⟨-, hn⟩
  · exact .inr fun l hl => (hk.1.1.2.footprints j y hy l (hu.footprint ▸ hl)).1
  · exact .inl hn.holder

/-! ## The copy of one leaf -/

/-- **The operation conveys the content of the leaf `l` to the leaf `l'`** (B8.3; S1 §63.2; S2 C5): the corresponding leaf of the destination of an O4, or of one destination of a C5. -/
def Sends (st st' : Shared) : Demand Θ → Nat → Nat → Prop
  | .transfer _ src _ dst, l, l' => l ∈ region st.S src ∧ corr st.S.P src dst l = some l'
  | .launch _ _ vs, l, l' => ∃ v ∈ vs, l ∈ region st'.S v.2.1 ∧ corr st'.S.P v.2.1 (st.S.P.length + v.2.2) l = some l'
  | _, _, _ => False

/-- The copy of a leaf among those of its transfer: its read, then at once the write of its counterpart. -/
theorem copies_at {P : List Place} {V : Content} {src dst l : Nat} (hsh : SameShape P src dst) (h : l ∈ footprint P src) :
    ∃ l' A B, corr P src dst l = some l' ∧ copies P V src dst = A ++ .read l ((V l).getD 0) :: .write l' ((V l).getD 0) :: B := by
  have hc := hsh.1 l (List.mem_range.2 (mem_footprint.1 h).1) (mem_footprint.1 h).2.2
  cases hcr : corr P src dst l with
  | none => rw [hcr] at hc; exact hc.elim
  | some l' =>
    obtain ⟨s, t, e⟩ := List.append_of_mem h
    let f : Nat → List Trait := fun l => match corr P src dst l with
      | some l' => [.read l ((V l).getD 0), .write l' ((V l).getD 0)]
      | none => []
    refine ⟨l', s.flatMap f, t.flatMap f, rfl, ?_⟩
    show (footprint P src).flatMap f = _
    rw [e, List.flatMap_append, List.flatMap_cons, show f l = [.read l ((V l).getD 0), .write l' ((V l).getD 0)] by simp only [f, hcr]]
    rfl

/-- **A leaf that an O4 or a C5 leaves without content has its copy in the operation** (B8.3; S1 §63; S2 C5): the read of the conveyed value, then at once the write of the corresponding leaf. -/
theorem sent_at (hs : Succ c d st o w st') {l : Nat} (hl : Empties st.S d l) (hd : ∀ p, d ≠ .endV p) :
    ∃ l' A B, Sends st st' d l l' ∧ (ρ.beat c st st' d o).all = A ++ .read l ((d.conveyed st o l).getD 0) :: .write l' ((d.conveyed st o l).getD 0) :: B := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | endV p => exact absurd rfl (hd p)
  | transfer a src a' dst =>
    obtain ⟨l', A, B, h₁, h₂⟩ := copies_at (V := (Demand.transfer a src a' dst : Demand Θ).conveyed st o) (transferPre_conveys hpre).sameShape hl
    refine ⟨l', A, B ++ [.loss], ⟨hl, h₁⟩, ?_⟩
    rw [Realization.transfer_all, (Beat.of_all.resolve_right fun h => by rw [h₂] at h; exact absurd h.1 (by simp)), h₂]
    simp
  | launch ps s vs =>
    obtain ⟨v, hv, hl⟩ := hl
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
    have hl' : l ∈ region st'.S x.2.1 := by rw [hS]; show l ∈ footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P x.2.1; rw [footprint_congr hp₁ hp₂]; exact hl
    obtain ⟨l', A, B, h₁, h₂⟩ := copies_at (V := (Demand.launch ps s vs : Demand Θ).conveyed st o) (launch_shape hs hx) hl'
    obtain ⟨s₁, t, e⟩ := List.append_of_mem hx
    refine ⟨l', opens st st' ++ (s₁.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ A, B ++ (t.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss, .role (.spawn st.S.C.length)], ⟨x, hx, hl', h₁⟩, ?_⟩
    show (opens st st' ++ (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss]) ++ [.role (.spawn st.S.C.length)] = _
    have e' : (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) = (s₁.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ (copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) x.2.1 (st.S.P.length + x.2.2) ++ t.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) := by
      conv => lhs; arg 2; rw [e]
      rw [List.flatMap_append, List.flatMap_cons]
    rw [e', h₂]
    simp
  | _ => exact hl.elim

end

/-! ## The positions in a history -/

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- An event of a finished operation is one of its phases, at its position, or the first one of the context that it creates, after them. -/
theorem entry_at {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.done c d o st st')) {e : (ρ.chronicle H).Ev} (he : e.1 = i) {m : Trait} (hm : traitAt ρ H e = some m) :
    ((ρ.beat c st st' d o).all[e.2.1]? = some m ∧ (ρ.graph H rf mo).ctx e = c) ∨ (ρ.beat c st st' d o).all.length ≤ e.2.1 ∧ ∃ n, d.fresh st.S = some n ∧ m = .role (.start n) ∧ (ρ.graph H rf mo).ctx e = n := by
  subst he
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  cases hi.symm.trans hx
  have hc := graph_ctx (rf := rf) (mo := mo) hi hk
  rw [traitAt_some hi hk] at hm
  have hE : ρ.events (.done c d o st st') = (ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n)) := rfl
  rcases Nat.lt_or_ge e.2.1 (ρ.beat c st st' d o).all.length with hlt | hge
  · have hg : (ρ.events (.done c d o st st'))[e.2.1] = (c, (ρ.beat c st st' d o).all[e.2.1]) := by simp only [hE]; rw [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map]
    exact .inl ⟨by rw [List.getElem?_eq_getElem hlt]; exact (congrArg (fun z => some z.2) hg).symm.trans hm, hc.trans (congrArg Prod.fst hg)⟩
  · refine .inr ⟨hge, ?_⟩
    have hk' : e.2.1 < ((ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n))).length := hk
    have hg : ∃ n, d.fresh st.S = some n ∧ (ρ.events (.done c d o st st'))[e.2.1] = (n, .role (.start n)) := by
      simp only [hE]
      rw [List.getElem_append_right (by rw [List.length_map]; exact hge)]
      obtain ⟨n, hn, e'⟩ := List.mem_map.1 (List.getElem_mem (l := (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n))) (n := e.2.1 - ((ρ.beat c st st' d o).all.map (c, ·)).length) (by rw [List.length_append] at hk'; rw [List.length_map] at hk' ⊢; omega))
      exact ⟨n, by simpa using hn, e'.symm⟩
    obtain ⟨n, hn, hg⟩ := hg
    exact ⟨n, hn, Option.some.inj (hm.symm.trans (congrArg (fun z => some z.2) hg)), hc.trans (congrArg Prod.fst hg)⟩

/-- The event at a position of the phases of a finished operation, with its context. -/
theorem entry_event {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.done c d o st st')) {j : Nat} {m : Trait} (hj : (ρ.beat c st st' d o).all[j]? = some m) :
    ∃ e : (ρ.chronicle H).Ev, e.1 = i ∧ e.2.1 = j ∧ traitAt ρ H e = some m ∧ (ρ.graph H rf mo).ctx e = c := by
  obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.1 hj
  have hE : ρ.events (.done c d o st st') = (ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n)) := rfl
  have hk : j < (ρ.events (.done c d o st st')).length := by rw [hE, List.length_append, List.length_map]; omega
  have hg : (ρ.events (.done c d o st st'))[j] = (c, m) := by simp only [hE]; rw [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map, he]
  exact ⟨produced hi j hk, rfl, rfl, (traitAt_some (e := produced hi j hk) hi hk).trans (congrArg (fun z => some z.2) hg), (produced_ctx hi hk).trans (congrArg Prod.fst hg)⟩

/-- **Up to a read, nothing of its own entry acts on the leaf that it reads** (B1.4.6–8; B8.3; P36; S2 C26, C28), in each history: for a leaf that an O4 or a C5 conveys, neither the births, nor the copies of the other leaves, nor the read itself. An operation writes no leaf that it reads and has no access if it ends one, reads each one once, and empties a leaf after its read only. The operation can be finished, or stopped in its phases. -/
theorem Unfolding.read_unobstructed (h : Unfolding H s) {r e : (ρ.chronicle H).Ev} {l v : Nat} (hr : traitAt ρ H r = some (.read l v)) (he : e.1 = r.1) (hle : e.2.1 ≤ r.2.1) : ¬ Unsettles ρ H l e := by
  obtain ⟨j, k⟩ := e
  dsimp only at he; subst he
  rcases (trait_cases h hr).2 with ⟨c, d, u, -, ht⟩ | ⟨c, d, o, st', w, hop, hs, ht⟩ | ⟨n, e'⟩ | ⟨_, _, _, -, -, -, e'⟩
  · obtain ⟨y, o, e', -⟩ := ρ.loads _ _ _ _ ht; cases e'
  · have hk := h.kernels r.1
    have hk' : KInvCA st'.S := lrun_kInvCA h.disjoint (succ_trace hs).restricted.run hk
    -- an event of the entry that is no role is one of this operation
    have own : ∀ {m}, traitAt ρ H ⟨r.1, k⟩ = some m → m.role? = none → m ∈ (ρ.beat c (s r.1) st' d o).all := fun {m} hm hn => by
      rcases (trait_cases h hm).2 with ⟨c', d', u, h', -⟩ | ⟨c', d', o', s', w', hop', -, ht'⟩ | ⟨n, e'⟩ | ⟨_, _, _, h', -⟩
      · rcases hop with ⟨h, -⟩ | ⟨n, h, -⟩ <;> cases h'.symm.trans h
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := hop.unique hop'; exact List.mem_of_getElem? ht'
      · rw [e'] at hn; cases hn
      · rcases hop with ⟨h, -⟩ | ⟨n, h, -⟩ <;> cases h'.symm.trans h
    rintro (⟨v', hw⟩ | hw | ⟨_, _, _, _, _, _, _, hw⟩)
    · exact (single_reads hk hk' hs (launch_sources hk hs) (List.mem_of_getElem? ht)).2 v' (own hw rfl)
    · cases ((trait_validity (own hw rfl) (l := l)).2 rfl).2 _ (List.mem_of_getElem? ht)
    · exact absurd (hw r v rfl hr) (Nat.not_lt.2 hle)
  · cases e'
  · cases e'

/-- In one entry, what comes after a read comes after it for `hb` too (S2 C28, C32.2): it is of the same context, or it is the first event of the context that the operation creates. -/
theorem Unfolding.read_then (h : Unfolding H s) {r e : (ρ.chronicle H).Ev} {l v : Nat} (hr : traitAt ρ H r = some (.read l v)) (he : r.1 = e.1) (hlt : r.2.1 < e.2.1) : (ρ.graph H rf mo).HB r e := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event r
  obtain ⟨y, hy, hk', -⟩ := Realization.event e
  rw [← he] at hy
  cases hx.symm.trans hy
  have hcr := graph_ctx (rf := rf) (mo := mo) hx hk
  have hce := graph_ctx (rf := rf) (mo := mo) (he ▸ hx) hk'
  have one : ∀ {c : Nat} {ms : List Trait}, ρ.events x = ms.map (c, ·) → (ρ.graph H rf mo).HB r e := fun {c ms} hm => by
    have key : ∀ k (hk : k < (ρ.events x).length), ((ρ.events x)[k]).1 = c := fun k hk => by simp only [hm]; rw [List.getElem_map]
    exact .single (.inl ⟨hcr.trans ((key _ hk).trans ((key _ hk').symm.trans hce.symm)), .inr ⟨he, hlt⟩⟩)
  cases x with
  | initial ws st =>
    obtain ⟨⟨_, _⟩, -, e'⟩ := List.mem_map.1 (show _ ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
    rw [traitAt_some hx hk, ← e'] at hr; cases hr
  | tried c d u st => exact one (c := c) rfl
  | begun c d o st st' n => exact one (c := c) rfl
  | done c d o st st' =>
    have hr₁ := (entry_at (rf := rf) (mo := mo) hx rfl hr).resolve_right fun ⟨_, _, _, e', _⟩ => by cases e'
    have ht : ∃ m, traitAt ρ H e = some m := ⟨_, traitAt_some (he ▸ hx) hk'⟩
    obtain ⟨m, ht⟩ := ht
    rcases entry_at (rf := rf) (mo := mo) hx he.symm ht with ⟨-, hc⟩ | ⟨-, n, hn, rfl, hc⟩
    · exact .single (.inl ⟨hr₁.2.trans hc.symm, .inr ⟨he, hlt⟩⟩)
    · obtain ⟨e₁, e₂, -, -⟩ := h.done _ _ _ _ _ _ hx
      subst e₁; subst e₂
      cases d with
      | launch ps sh vs =>
        cases hn
        obtain ⟨p, q, -, hq, -, -, -, -, hsw, hp, hb⟩ := transmitted (rf := rf) (mo := mo) h hx rfl
        have hrp : (ρ.graph H rf mo).HB r q := by
          rcases hp r hr₁.2 (Nat.le_refl _) with rfl | hpo
          · exact .single (.inr hsw)
          · exact .tail (.single (.inl hpo)) (.inr hsw)
        rcases hb e hc with rfl | hpo
        · exact hrp
        · exact .tail hrp (.inl hpo)
      | _ => cases hn

/-- **No obstacle of its own entry comes before a read in `hb`** (P35; P36, `VSource`; S2 C33, C34.5), for each `rf` and `mo` that leave `hb` irreflexive: this part of the clause `last` of `Eligible` and of `Original` is there. -/
theorem Unfolding.read_within (h : Unfolding H s) (hirr : (ρ.graph H rf mo).HbIrrefl) {r x : (ρ.chronicle H).Ev} {l v : Nat} (hr : traitAt ρ H r = some (.read l v)) (hx : x.1 = r.1) (hxr : (ρ.graph H rf mo).HB x r) : ¬ Unsettles ρ H l x :=
  h.read_unobstructed hr hx (Nat.le_of_not_lt fun hlt => hirr r ((h.read_then hr hx.symm hlt).trans hxr))

/-- **The eligibility of a source for a read, those of the transfers included, is a matter of the other entries** (B8.3; P35; P36, `VSource`). It says nothing of the existence of a source. -/
theorem Unfolding.eligible_outside (h : Unfolding H s) (hirr : (ρ.graph H rf mo).HbIrrefl) {r w : (ρ.chronicle H).Ev} {l v v' : Nat} (hr : traitAt ρ H r = some (.read l v)) :
    Eligible ρ H (ρ.graph H rf mo) l v' w r ↔ traitAt ρ H w = some (.write l v') ∧ (ρ.graph H rf mo).HB w r ∧ ∀ x, x.1 ≠ r.1 → Unsettles ρ H l x → (ρ.graph H rf mo).HB w x → ¬ (ρ.graph H rf mo).HB x r :=
  ⟨fun e => ⟨e.writes, e.before, fun x _ hu => e.last x hu⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun x hu hw hxr => (Decidable.em (x.1 = r.1)).elim (fun hx => h.read_within hirr hr hx hxr hu) fun hx => h₃ x hx hu hw hxr⟩⟩

/-- `Unfolding.eligible_outside` for the declaration of a content without byte (B1.6; P35; P36). -/
theorem Unfolding.original_outside (h : Unfolding H s) (hirr : (ρ.graph H rf mo).HbIrrefl) {r : (ρ.chronicle H).Ev} {l v v' : Nat} (hr : traitAt ρ H r = some (.read l v)) :
    Original ρ H (ρ.graph H rf mo) l v' r ↔ (∃ ws st, H 0 = some (.initial ws st) ∧ (l, v') ∈ ws) ∧ ¬ ρ.Material l ∧ ∀ x, x.1 ≠ r.1 → Unsettles ρ H l x → ¬ (ρ.graph H rf mo).HB x r :=
  ⟨fun e => ⟨e.declared, e.bare, fun x _ hu => e.last x hu⟩, fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun x hu hxr => (Decidable.em (x.1 = r.1)).elim (fun hx => h.read_within hirr hr hx hxr hu) fun hx => h₃ x hx hu hxr⟩⟩

/-- **The first obstacle of an operation that leaves a leaf without content** (B1.4.5; B8.3; P36, `ObservedEffectsCovered`; S1 §§63, 69; S2 C5, C26, C28), for each history: an event `x` of the producer, from which on, and not before, each event of the entry is one.

* For an O4 and a C5: the read `r` of the leaf conveys the value, `x` is the write of the corresponding leaf, at the very next position, and both come before the loss, before the publication and before the first event of the created context;
* for an O12, that reads nothing: the first event of the entry. The end of a value leaves a place that can be used again, so that the operation can have no event of validity. -/
theorem Unfolding.emptied_from (h : Unfolding H s) {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.done c d o st st')) {l : Nat} (hl : Empties st.S d l) :
    ∃ x : (ρ.chronicle H).Ev, x.1 = i ∧ (ρ.graph H rf mo).ctx x = c ∧ (∀ e : (ρ.chronicle H).Ev, e.1 = i → (Unsettles ρ H l e ↔ x.2.1 ≤ e.2.1)) ∧
      ((∃ p, d = .endV p ∧ x.2.1 = 0) ∨ ∃ (r : (ρ.chronicle H).Ev) (l' v : Nat), r.1 = i ∧ (ρ.graph H rf mo).ctx r = c ∧ x.2.1 = r.2.1 + 1 ∧ Sends st st' d l l' ∧ v = (d.conveyed st o l).getD 0 ∧ traitAt ρ H r = some (.read l v) ∧ traitAt ρ H x = some (.write l' v) ∧
        ∀ e m, e.1 = i → traitAt ρ H e = some m → m = .loss ∨ m.role? ≠ none → x.2.1 < e.2.1) := by
  obtain ⟨rfl, rfl, -, w, hs⟩ := h.done _ _ _ _ _ _ hi
  have hk := h.kernels i
  by_cases hd : ∃ p, d = .endV p
  · obtain ⟨p, rfl⟩ := hd
    have hall : (ρ.beat c (s i) (s (i + 1)) (.endV p) o).all = shuts (s i) (s (i + 1)) ++ [.loss] := rfl
    obtain ⟨m, hm⟩ : ∃ m, (ρ.beat c (s i) (s (i + 1)) (.endV p) o).all[0]? = some m := by rw [hall]; cases shuts (s i) (s (i + 1)) <;> exact ⟨_, rfl⟩
    obtain ⟨x, h₁, h₂, -, h₄⟩ := entry_event (rf := rf) (mo := mo) hi hm
    refine ⟨x, h₁, h₄, fun e he => ⟨fun _ => by rw [h₂]; exact Nat.zero_le _, fun _ => .inr (.inr ⟨_, _, _, _, _, by rw [he]; exact hi, hl, fun r v hr ht => ?_⟩)⟩, .inl ⟨p, rfl, h₂⟩⟩
    rcases entry_at (rf := rf) (mo := mo) hi (hr.trans he) ht with ⟨h', -⟩ | ⟨-, _, -, h', -⟩
    · rcases List.mem_append.1 (hall ▸ List.mem_of_getElem? h') with h' | h'
      · obtain ⟨_, -, e'⟩ := List.mem_map.1 h'; cases e'
      · cases List.mem_singleton.1 h'
    · cases h'
  · have hk' := h.kernels (i + 1)
    obtain ⟨l', A, B, hS, hall⟩ := sent_at (ρ := ρ) hs hl fun p e => hd ⟨p, e⟩
    have hr : (ρ.beat c (s i) (s (i + 1)) d o).all[A.length]? = some (.read l ((d.conveyed (s i) o l).getD 0)) := by rw [hall, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hx : (ρ.beat c (s i) (s (i + 1)) d o).all[A.length + 1]? = some (.write l' ((d.conveyed (s i) o l).getD 0)) := by rw [hall, List.getElem?_append_right (Nat.le_succ _), show A.length + 1 - A.length = 1 by omega]; rfl
    obtain ⟨r, r₁, r₂, r₃, r₄⟩ := entry_event (rf := rf) (mo := mo) hi hr
    obtain ⟨x, x₁, x₂, x₃, x₄⟩ := entry_event (rf := rf) (mo := mo) hi hx
    refine ⟨x, x₁, x₄, fun e he => ⟨fun hu => ?_, fun hle => .inr (.inr ⟨_, _, _, _, _, by rw [he]; exact hi, hl, fun r' v' hr' ht => ?_⟩)⟩, .inr ⟨r, l', _, r₁, r₄, by rw [x₂, r₂], hS, rfl, r₃, x₃, fun e m he hm hmm => ?_⟩⟩
    · rw [x₂]; exact Nat.lt_of_not_le fun hle => h.read_unobstructed r₃ (he.trans r₁.symm) (by rw [r₂]; exact hle) hu
    · -- the leaf is read once
      have h' := ((entry_at (rf := rf) (mo := mo) hi (hr'.trans he) ht).resolve_right fun ⟨_, _, _, e', _⟩ => by cases e').1
      have once := List.pairwise_iff_getElem.1 (single_reads hk hk' hs (launch_sources hk hs) (List.mem_of_getElem? hr)).1
      obtain ⟨g₁, e₁⟩ := List.getElem?_eq_some_iff.1 h'
      obtain ⟨g₂, e₂⟩ := List.getElem?_eq_some_iff.1 hr
      have : r'.2.1 = A.length := by
        rcases Nat.lt_trichotomy r'.2.1 A.length with g | g | g
        · exact absurd e₂ (once _ _ g₁ g₂ g l v' _ e₁)
        · exact g
        · exact absurd e₁ (once _ _ g₂ g₁ g l _ v' e₂)
      omega
    · rw [x₂]
      rcases entry_at (rf := rf) (mo := mo) hi he hm with ⟨h', -⟩ | ⟨h', -⟩
      · -- the loss of this operation is after its accesses, and before its role
        have hlo : Trait.loss ∈ (ρ.beat c (s i) (s (i + 1)) d o).all := by
          cases d with
          | transfer => rw [Realization.transfer_all]; exact List.mem_append_right _ (.head _)
          | launch => exact List.mem_append_left _ (List.mem_append_right _ (.head _))
          | endV p => exact absurd ⟨p, rfl⟩ hd
          | _ => exact hl.elim
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem hlo
        have hj' : (ρ.beat c (s i) (s (i + 1)) d o).all[j]? = some .loss := by rw [List.getElem?_eq_getElem hj, ej]
        have hw : A.length + 1 < j := by
          rcases (loss_position hj' hx).1 nofun with ⟨-, g⟩ | ⟨g, -⟩
          · exact g
          · cases d <;> first | exact hl.elim | exact g.elim
        rcases hmm with rfl | hmm
        · rw [← loss_once hj' h']; exact hw
        · exact Nat.lt_trans hw ((loss_position hj' h').2 hmm)
      · exact Nat.lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hx).1 h'

/-- **At the latest at the last event of the producer in the step** (B1.4.5; B8.3; P36; S2 C26, C28), an O4, a C5 and an O12 have emptied each leaf that they leave without content. The first event of a created context is not of the producer, and is no witness. -/
theorem Unfolding.emptied_last (h : Unfolding H s) {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.done c d o st st')) {l : Nat} (hl : Empties st.S d l) :
    ∃ x : (ρ.chronicle H).Ev, x.1 = i ∧ (ρ.graph H rf mo).ctx x = c ∧ (∀ e : (ρ.chronicle H).Ev, e.1 = i → (ρ.graph H rf mo).ctx e = c → e.2.1 ≤ x.2.1) ∧ Unsettles ρ H l x := by
  obtain ⟨x, h₁, h₂, h₃, -⟩ := h.emptied_from (ρ := ρ) (rf := rf) (mo := mo) hi hl
  have hlv := (h.done _ _ _ _ _ _ hi).2.2.1
  -- the events of the producer are those of the phases
  have own : ∀ e : (ρ.chronicle H).Ev, e.1 = i → (ρ.graph H rf mo).ctx e = c → e.2.1 < (ρ.beat c st st' d o).all.length := fun e he hc => by
    obtain ⟨y, hy, hk, -⟩ := Realization.event e
    rcases entry_at (rf := rf) (mo := mo) hi he (traitAt_some hy hk) with ⟨h', -⟩ | ⟨-, n, hn, -, hc'⟩
    · exact (List.getElem?_eq_some_iff.1 h').1
    · obtain rfl : n = c := hc'.symm.trans hc
      cases d <;> cases hn
      exact absurd (lifeOf_ne_none.1 (show lifeOf st.S st.S.C.length ≠ none by rw [live_iff_life.1 hlv]; nofun)) (Nat.lt_irrefl _)
  have hx := own x h₁ h₂
  obtain ⟨y, y₁, y₂, -, y₄⟩ := entry_event (rf := rf) (mo := mo) hi (List.getElem?_eq_getElem (show (ρ.beat c st st' d o).all.length - 1 < (ρ.beat c st st' d o).all.length by omega))
  exact ⟨y, y₁, y₄, fun e he hc => by have := own e he hc; omega, (h₃ y y₁).2 (by omega)⟩

/-- **The only event of an O12 that ends no validity** (S1 §69; S2 C26, C27) is its loss, and it has emptied each leaf of the place. -/
theorem Unfolding.ended_alone (h : Unfolding H s) {i c p : Nat} {o : Obs} {st st' : Shared} (hi : H i = some (.done c (.endV p) o st st')) (hn : dying st st' = []) :
    ∃ x : (ρ.chronicle H).Ev, x.1 = i ∧ traitAt ρ H x = some .loss ∧ (∀ e : (ρ.chronicle H).Ev, e.1 = i → e = x) ∧ ∀ l ∈ region st.S p, Unsettles ρ H l x := by
  have hall : (ρ.beat c st st' (.endV p) o).all = [.loss] := by show shuts st st' ++ [.loss] = _; unfold shuts; rw [hn]; rfl
  obtain ⟨x, h₁, h₂, h₃, -⟩ := entry_event (rf := fun _ _ => False) (mo := fun _ _ => False) hi (show (ρ.beat c st st' (.endV p) o).all[0]? = some .loss by rw [hall]; rfl)
  have one : ∀ e : (ρ.chronicle H).Ev, e.1 = i → e = x := fun e he => by
    obtain ⟨y, hy, hk, -⟩ := Realization.event e
    rcases entry_at (rf := fun _ _ => False) (mo := fun _ _ => False) hi he (traitAt_some hy hk) with ⟨h', -⟩ | ⟨-, _, hn, -⟩
    · have := (List.getElem?_eq_some_iff.1 h').1
      rw [hall] at this
      exact ev_ext (he.trans h₁.symm) (by have : e.2.1 < 1 := this; omega)
    · cases hn
  refine ⟨x, h₁, h₃, one, fun l hl => ?_⟩
  obtain ⟨y, y₁, -, -, hy⟩ := h.emptied_last (ρ := ρ) (rf := fun _ _ => False) (mo := fun _ _ => False) hi (l := l) hl
  exact one y y₁ ▸ hy

/-- **What an obstacle excludes** (P35; P36, `VSource`; S2 C33, C52): after it for `hb`, no write that comes before it for `hb` is a source, and neither is the declaration of a content without byte. The order of the history does not stand for these edges. -/
theorem Unsettles.excludes {G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat} {l : Nat} {x r : (ρ.chronicle H).Ev} (hx : Unsettles ρ H l x) (hr : G.HB x r) : (∀ w v, G.HB w x → ¬ Eligible ρ H G l v w r) ∧ ∀ v, ¬ Original ρ H G l v r :=
  ⟨fun _ _ hw e => e.last x hx hw hr, fun _ e => e.last x hx hr⟩

/-- **The source that a transfer has used is none after it** (B1.4.5–8; B8.3; P35; P36, `VSource`, the occurrences; S2 C33, C52), for each graph on the events of the history: the read `r` of a leaf by an O4 or a C5 has the event `x` just after it, in the operation, such that a source of `r` is no source of an observation `r'` that comes after `x` for `hb`, whatever the value is: neither a write, nor the declaration. -/
theorem Unfolding.emptied_source (h : Unfolding H s) {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.done c d o st st')) {l : Nat} (hl : Empties st.S d l) (hd : ∀ p, d ≠ .endV p) :
    ∃ (r x : (ρ.chronicle H).Ev) (v : Nat), r.1 = i ∧ x.1 = i ∧ x.2.1 = r.2.1 + 1 ∧ traitAt ρ H r = some (.read l v) ∧ (ρ.graph H rf mo).po r x ∧
      ∀ r', (ρ.graph H rf mo).HB x r' → (∀ w v', (ρ.graph H rf mo).HB w r → ¬ Eligible ρ H (ρ.graph H rf mo) l v' w r') ∧ ∀ v', ¬ Original ρ H (ρ.graph H rf mo) l v' r' := by
  obtain ⟨x, h₁, h₂, h₃, ⟨p, rfl, -⟩ | ⟨r, l', v, h₄, h₅, h₆, -, -, h₇, -⟩⟩ := h.emptied_from (ρ := ρ) (rf := rf) (mo := mo) hi hl
  · exact absurd rfl (hd p)
  have hpo : (ρ.graph H rf mo).po r x := ⟨h₅.trans h₂.symm, .inr ⟨h₄.trans h₁.symm, by omega⟩⟩
  refine ⟨r, x, v, h₄, h₁, h₆, h₇, hpo, fun r' hr' => ?_⟩
  have hx := ((h₃ x h₁).2 (Nat.le_refl _)).excludes hr'
  exact ⟨fun w v' hw => hx.1 w v' (.tail hw (.inl hpo)), hx.2⟩

/-- **In an operation that the program stops in its phases** (B7.5; B7.12; B8.3), only the writes and the ends of the prefix that it has made are obstacles, each one on its own leaf: the operation is not completed here. No entry comes after it (`Unfolding.begun`), and the events of its prefix stay. -/
theorem unsettles_begun {e : (ρ.chronicle H).Ev} {c n : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (he : H e.1 = some (.begun c d o st st' n)) {l : Nat} :
    Unsettles ρ H l e ↔ (∃ v, traitAt ρ H e = some (.write l v)) ∨ traitAt ρ H e = some (.ends l) :=
  ⟨fun hu => hu.imp id fun hu => hu.resolve_right fun ⟨_, _, _, _, _, h', _⟩ => (by cases he.symm.trans h'), fun hu => hu.imp id .inl⟩

end

end Ern.ControlFlow
