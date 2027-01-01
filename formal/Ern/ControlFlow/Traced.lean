import Ern.ControlFlow.Perished

/-!
# The accesses of the events and those of the requests (B7.5; B7.22–25; S2 C27, C30, C36–C39, C42, C48)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.5 and B7.22–25. The orders of the history are stated on the leaves that a request accesses; the graph has the events that the producers make. This is the link.

* `beat_touches`: each access event of an operation is on a leaf that its request accesses; it writes only where the request can write, and it is atomic exactly where the request accesses the leaf as an atomic unit;
* `Unfolding.accesses`: the same for each event of a history, with its producer: a success, an attempt, or an interrupted phase.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- A copy reads a leaf of its source, or writes a leaf of its destination, without order (S1 §63). -/
theorem copies_kind {S : SC} {V : Content} {src dst l : Nat} {m : Trait} (hw : WF3 S.flat) (hd : dst < S.P.length) (hs : SameShape S.P src dst) (h : m ∈ copies S.P V src dst) (hl : m.leaf = some l) :
    (l ∈ footprint S.P src ∧ m.class? = some (.read, none)) ∨ l ∈ footprint S.P dst ∧ m.class? = some (.write, none) := by
  obtain ⟨l₀, h₀, h⟩ := List.mem_flatMap.1 h
  split at h
  · rename_i l' hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> cases hl
    · exact .inl ⟨h₀, rfl⟩
    · exact .inr ⟨(SyncInitAux.corr_leaf' (t := S.flat) hw hd hs h₀ hc).1, rfl⟩
  · cases h

/-- The destination of each transfer of a creation is a new place (S2 C5). -/
theorem launch_dst {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') {v : Nat × Nat × Nat} (hv : v ∈ vs) : st.S.P.length + v.2.2 < st'.S.P.length := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hvb : (v.2.1, st.S.P.length + v.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv
  have hl := (show LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs) from hpre).loaded
  obtain ⟨fin, htr⟩ := hl.transfers
  obtain ⟨hb₁, hb₂⟩ := hl.base hk
  have := (phases_usable htr hb₁ hb₂ _ hvb).2.lt
  rw [hS]; exact Nat.lt_of_lt_of_eq this (launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)).1.symm

/-- **The access events of an operation are accesses of its request** (B7.5; B7.23–25; S2 C27, C30, C36–C39, C42, C48), if the controller of a mutex operation is of the class `Atomic`. -/
theorem beat_touches (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hat : ∀ op, d = .mutex op → ∀ u, controllerAt Θ.L st.S op.value.2 = some u → AtomicLeaf Θ.ks u) {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) {l : Nat} (hml : m.leaf = some l) :
    d.Touches st l ∧ ∀ k ord, m.class? = some (k, ord) → (k.Writes → d.Writes st l) ∧ (ord.isSome = true ↔ d.Shares Θ l) ∧ (ord.isSome = true → AtomicLeaf Θ.ks l) := by
  have hw : WF3 st.S.flat := hk.1.1.2
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have of_ : ∀ {ls : List Trait} {φ : Prop}, (m ∈ ls → φ) → m ∈ (Beat.of ls).all → φ := fun h hm => by
    rcases Beat.of_mem hm with hm | rfl
    · exact h hm
    · cases hml
  have ends : ∀ {ls : List Trait} {t : Trait}, t.leaf = none → (∀ x ∈ ls, x.leaf = none) → m ∈ ls ++ [t] → False := fun ht h hm => by
    rcases List.mem_append.1 hm with hm | hm
    · rw [h m hm] at hml; cases hml
    · cases List.mem_singleton.1 hm; rw [ht] at hml; cases hml
  cases d with
  | readV a p | follow a p s =>
    cases o with
    | content vs =>
      refine of_ (fun hx => ?_) (Beat.mem_on.1 hm)
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      cases hml
      exact ⟨hy, fun k ord e => by cases e; exact ⟨False.elim, ⟨nofun, False.elim⟩, nofun⟩⟩
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | write a p vs =>
    refine of_ (fun hx => ?_) (Beat.mem_on.1 hm)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    cases hml
    exact ⟨hy, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨nofun, False.elim⟩, nofun⟩⟩
  | store a p ord' vs =>
    refine of_ (fun hx => ?_) hm
    have hy : ∃ y ∈ region st.S p, ∃ v, m = stores Θ ord' y v := by
      rcases List.mem_append.1 hx with hx | hx <;> · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, (List.mem_filter.1 hy).1, _, rfl⟩
    obtain ⟨y, hy, v, rfl⟩ := hy
    unfold stores at hml ⊢
    split at hml <;> rename_i ha <;> cases hml
    · rw [ite_eq_left ha]
      exact ⟨hy, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨fun _ => ha, fun _ => rfl⟩, fun _ => ha⟩⟩
    · rw [ite_eq_right ha]
      exact ⟨hy, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨nofun, fun h => absurd h ha⟩, nofun⟩⟩
  | observe a p ord' =>
    cases o with
    | val v =>
      have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord') False := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        rw [hu] at h₀
        cases List.mem_singleton.1 hm; cases hml
        obtain ⟨sz, al, hd⟩ := h₀.atomic
        have ha : AtomicLeaf Θ.ks l := by unfold AtomicLeaf; rw [hd]; rfl
        exact ⟨show l ∈ region st.S p by rw [unitOf_eq hu]; exact .head _, fun k ord e => by cases e; exact ⟨False.elim, ⟨fun _ => ha, fun _ => rfl⟩, fun _ => ha⟩⟩
      · cases List.mem_singleton.1 hm; cases hml
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | rmw a p ord' f args =>
    cases o with
    | val v =>
      have h₀ : ∀ v, WriteSharedCPre Θ.ks st.S c a (region st.S p) (some ord') (.rmw v) := hpre
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        cases List.mem_singleton.1 hm; cases hml
        have ha : AtomicLeaf Θ.ks l := by
          obtain ⟨l', sz, al, hl, hd, -⟩ := (h₀ 0).discipline
          rw [unitOf_eq hu] at hl; cases hl
          unfold AtomicLeaf; rw [hd]; rfl
        exact ⟨show l ∈ region st.S p by rw [unitOf_eq hu]; exact .head _, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨fun _ => ha, fun _ => rfl⟩, fun _ => ha⟩⟩
      · cases List.mem_singleton.1 hm; cases hml
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l fl) False := (hpre : CasOrdersOK sc fl ∧ _).2
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        rw [hu] at h₀
        cases List.mem_singleton.1 hm
        have : u = l := by cases b <;> cases hml <;> rfl
        subst this
        obtain ⟨sz, al, hd⟩ := h₀.atomic
        have ha : AtomicLeaf Θ.ks u := by unfold AtomicLeaf; rw [hd]; rfl
        exact ⟨show u ∈ region st.S p by rw [unitOf_eq hu]; exact .head _, fun k ord e => by cases b <;> cases e <;> exact ⟨fun _ => trivial, ⟨fun _ => ha, fun _ => rfl⟩, fun _ => ha⟩⟩
      · cases List.mem_singleton.1 hm; cases hml
    | _ => exact (ends (ls := []) rfl nofun hm).elim
  | transfer a src a' dst =>
    have hp : TransferPreC Θ.ks.toK st.S c src dst := hpre
    have h₂ := PreservationAux.view_usable_flat (SC.live_of_hasRight hp.srcRight) hp.dstUsable
    refine of_ (fun hx => ?_) ((Realization.transfer_mem hm).resolve_right fun e => by rw [e] at hml; cases hml)
    rcases copies_kind (S := st.S) hw h₂.lt hp.sameShape hx hml with ⟨h, e'⟩ | ⟨h, e'⟩
    · exact ⟨.inl h, fun k ord e => by rw [e'] at e; cases e; exact ⟨False.elim, ⟨nofun, False.elim⟩, nofun⟩⟩
    · exact ⟨.inr h, fun k ord e => by rw [e'] at e; cases e; exact ⟨fun _ => h, ⟨nofun, False.elim⟩, nofun⟩⟩
  | install x a p =>
    rcases Realization.install_mem.1 hm with rfl | rfl <;> cases hml
    exact ⟨rfl, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨nofun, False.elim⟩, nofun⟩⟩
  | endV | free | exit | bootExit => exact (ends rfl (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) hm).elim
  | alloc | enter | bootEnter => exact (ends rfl (fun x hx => by obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx; rfl) hm).elim
  | finish =>
    have hm : m ∈ shuts st st' ++ [.loss, .role (.complete c)] := hm
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; cases hml
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> cases hml
  | join e => cases List.mem_singleton.1 (show m ∈ [Trait.role (.join e)] from hm); cases hml
  | mutex op =>
    have hat := hat op rfl
    cases op with
    | create | acquire | unlock | recover =>
      unfold Realization.beat at hm; dsimp only at hm
      split at hm
      · rename_i u hu
        have ha := hat u hu
        simp [Beat.all] at hm
        first
          | (subst hm; cases hml; exact ⟨hu, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨nofun, False.elim⟩, nofun⟩⟩)
          | (subst hm; cases hml; exact ⟨hu, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨fun _ => ha, fun _ => rfl⟩, fun _ => ha⟩⟩)
          | (rcases hm with rfl | rfl <;> first
              | (cases hml; done)
              | (cases hml; exact ⟨hu, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨nofun, False.elim⟩, nofun⟩⟩)
              | (cases hml; exact ⟨hu, fun k ord e => by cases e; exact ⟨fun _ => trivial, ⟨fun _ => ha, fun _ => rfl⟩, fun _ => ha⟩⟩))
      · cases List.mem_singleton.1 hm; cases hml
  | launch ps s vs =>
    replace hm := (Realization.launch_mem hm).resolve_right fun e => by rw [e] at hml; cases hml
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · obtain ⟨y, -, rfl⟩ := List.mem_map.1 h; cases hml
      · obtain ⟨v, hv, h⟩ := List.mem_flatMap.1 h
        have hvb : (v.2.1, st.S.P.length + v.2.2) ∈ boards st.S vs := List.mem_map_of_mem (f := fun v : Nat × Nat × Nat => (v.2.1, st.S.P.length + v.2.2)) hv
        obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
        have hlen : st'.S.P.length = st.S.P.length + s.length := (succ_grows hs trivial).2.1
        have hsh := launch_shape hs hv
        have hdst := launch_dst hk hs hv
        rcases copies_kind (S := st'.S) hk'.1.1.2 hdst hsh h hml with ⟨h, e'⟩ | ⟨h, e'⟩
        · refine ⟨.inl ⟨_, hvb, ?_⟩, fun k ord e => by rw [e'] at e; cases e; exact ⟨False.elim, ⟨nofun, False.elim⟩, nofun⟩⟩
          have h : l ∈ footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P v.2.1 := by rw [hS] at h; exact h
          rw [footprint_congr hp₁ hp₂] at h
          exact h
        · have hge : st.S.P.length ≤ l := Nat.le_trans (Nat.le_add_right _ _) (Frames.partOf_le (mem_footprint.1 h).2.2)
          have := (mem_footprint.1 h).1
          exact ⟨.inr ⟨hge, by omega⟩, fun k ord e => by rw [e'] at e; cases e; exact ⟨fun _ => hge, ⟨nofun, False.elim⟩, nofun⟩⟩
    · cases List.mem_singleton.1 h; cases hml
  | _ => exact (ends (ls := []) rfl nofun hm).elim

end

/-! ## In a history (B7.23–25; B8.3) -/

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- **What an access event says of its producer** (B7.22–25; S2 C27, C30, C38): `x` is the producer of its entry, whose request accesses the leaf `l`, in the state of this entry. -/
structure Accessing (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) (a : (ρ.chronicle H).Ev) (l : Nat) (x : Happening Θ) : Prop where
  entry : H a.1 = some x
  state : x.source.2.2 = s a.1
  ctx : (ρ.graph H rf mo).ctx a = x.source.1
  touches : x.source.2.1.Touches (s a.1) l
  writes : (ρ.graph H rf mo).Writes a → x.source.2.1.Writes (s a.1) l
  atomic : (ρ.graph H rf mo).Atomic a ↔ x.source.2.1.Shares Θ l
  exists_ : (∀ n c d o st st', x ≠ .begun c d o st st' n) → l < (s (a.1 + 1)).S.P.length

/-- What an initial write does (B1.6). -/
theorem Opening.write (h : Unfolding H s) {a : (ρ.chronicle H).Ev} (ho : Opening ρ H a) : ∃ l v, traitAt ρ H a = some (.write l v) := by
  obtain ⟨ws, st, hx⟩ := ho
  obtain ⟨-, -, -, l, v, -, -, ht⟩ := h.opens_at (rf := fun _ _ => False) (mo := fun _ _ => False) hx
  exact ⟨l, v, ht⟩

theorem Accessing.asked {a : (ρ.chronicle H).Ev} {l : Nat} {x : Happening Θ} (h : Accessing ρ H s rf mo a l x) : ¬ x.Opens := Happening.asked h.touches

macro_rules | `(tactic| asked) => `(tactic| exact Accessing.asked (by assumption))

/-- **Each access event is an access of the request of its producer** (B7.22–25; S2 C27, C30, C38, C42, C48): a success, an attempt, or an interrupted phase; or it is an initial write, which no request makes (B1.6). The controllers of the locks are of the class `Atomic`. -/
theorem Unfolding.accesses (h : Unfolding H s) (hρ : ρ.Lawful) (hat : ∀ i x, H i = some x → ∀ op, x.source.2.1 = .mutex op → ∀ u, controllerAt Θ.L (s i).S op.value.2 = some u → AtomicLeaf Θ.ks u) {a : (ρ.chronicle H).Ev} {t : Trait} {l : Nat} (ha : traitAt ρ H a = some t) (hl : t.leaf = some l) :
    (∃ x, Accessing ρ H s rf mo a l x) ∨ Opening ρ H a := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event a
  have hctx := graph_ctx (rf := rf) (mo := mo) hx hk
  have ht : (ρ.events x)[a.2.1].2 = t := by rw [traitAt_some hx hk] at ha; exact Option.some.inj ha
  obtain ⟨k, ord, hc⟩ : ∃ k ord, t.class? = some (k, ord) := by cases t <;> first | exact ⟨_, _, rfl⟩ | cases hl
  obtain ⟨h₁, h₂, -, -⟩ := access_attrs (rf := rf) (mo := mo) ha hc
  have hwr : (ρ.graph H rf mo).Writes a → k.Writes := fun ⟨k', h, h'⟩ => by rw [h₁] at h; cases h; exact h'
  -- an event of an operation, whole or interrupted
  have whole : ∀ {c d o st' w}, Succ c d (s a.1) o w st' → t ∈ (ρ.beat c (s a.1) st' d o).all → (∀ op, d = .mutex op → ∀ u, controllerAt Θ.L (s a.1).S op.value.2 = some u → AtomicLeaf Θ.ks u) →
      d.Touches (s a.1) l ∧ ((ρ.graph H rf mo).Writes a → d.Writes (s a.1) l) ∧ ((ρ.graph H rf mo).Atomic a ↔ d.Shares Θ l) := fun hs hm hat => by
    obtain ⟨g₁, g₂⟩ := beat_touches (h.kernels a.1) (lrun_kInvCA h.disjoint (succ_trace hs).restricted.run (h.kernels a.1)) hs hat hm hl
    obtain ⟨g₂, g₃, -⟩ := g₂ k ord hc
    exact ⟨g₁, fun hw => g₂ (hwr hw), h₂.trans g₃⟩
  have hat := hat a.1 x hx
  by_cases ho : x.Opens
  · cases x with
    | initial ws st => exact .inr ⟨ws, st, hx⟩
    | _ => exact ho.elim
  refine .inl ?_
  cases x with
  | initial => exact absurd trivial ho
  | tried c d v st =>
    obtain ⟨rfl, hs', -⟩ := h.tried _ _ _ _ _ hx
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (show _ ∈ (ρ.tests (s a.1) d v).map (c, ·) from List.getElem_mem hk)
    rw [← e] at ht; dsimp only at ht; subst ht
    obtain ⟨m', sh, u, o, rfl, hu, rfl⟩ := hρ.probes _ _ _ _ hm
    cases hl; cases hc
    have hau := hat _ rfl _ hu
    refine ⟨_, hx, rfl, by rw [hctx, ← e]; rfl, hu, fun hw => (hwr hw).elim, h₂.trans ⟨fun _ => hau, fun _ => rfl⟩, fun _ => ?_⟩
    rw [hs']
    exact (mem_kids.1 (List.mem_of_getElem? hu)).1
  | begun c d o st st' n =>
    obtain ⟨rfl, -, -, ⟨w, hs⟩, -⟩ := h.begun _ _ _ _ _ _ _ hx
    obtain ⟨m, hm, e⟩ := List.mem_map.1 (show _ ∈ ((ρ.beat c (s a.1) st' d o).before.take n).map (c, ·) from List.getElem_mem hk)
    rw [← e] at ht; dsimp only at ht; subst ht
    obtain ⟨g₁, g₂, g₃⟩ := whole hs (List.mem_append_left _ (List.mem_of_mem_take hm)) hat
    exact ⟨_, hx, rfl, by rw [hctx, ← e]; rfl, g₁, g₂, g₃, fun hn => absurd rfl (hn _ _ _ _ _ _)⟩
  | done c d o st st' =>
    obtain ⟨rfl, rfl, -, w, hs⟩ := h.done _ _ _ _ _ _ hx
    rcases List.mem_append.1 (show _ ∈ (ρ.beat c (s a.1) (s (a.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s a.1).S).toList.map fun n => (n, Trait.role (.start n)) from List.getElem_mem hk) with hm | hm
    · obtain ⟨m, hm, e⟩ := List.mem_map.1 hm
      rw [← e] at ht; dsimp only at ht; subst ht
      obtain ⟨g₁, g₂, g₃⟩ := whole hs hm hat
      refine ⟨_, hx, rfl, by rw [hctx, ← e]; rfl, g₁, g₂, g₃, fun _ => ?_⟩
      rcases trait_usable (h.kernels a.1) (h.kernels (a.1 + 1)) hs hm hl with hu | ⟨-, hu, -⟩
      · exact Nat.lt_of_lt_of_le hu.lt (h.places (Nat.le_succ _))
      · exact hu
    · obtain ⟨n, -, e⟩ := List.mem_map.1 hm
      rw [← e] at ht; dsimp only at ht; subst ht; cases hl

end

end Ern.ControlFlow
