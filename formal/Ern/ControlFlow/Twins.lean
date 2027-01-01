import Ern.ControlFlow.Aftermath

/-!
# Two states that the same request makes evolve (B1.5; B1.1.5; B3.9.1; S1 §49, §63)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5. The same request, renamed, in two states: the second one has less storage, and has not seen some steps of others. What the two states say of one leaf agrees as long as no such step has touched it.

* `Twin`: the relation: the places; the contents, on the leaves `C`; what is stored, on the leaves `H` where nothing else has been brought, and on the leaves `U` that nothing else has disturbed;
* `Trees.brought`, `Trees.undrained`: where a content comes from is the same leaf in the two states;
* `Twin.step`: the relation after the same request; `Twin.left`: after a step of the first state only.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

theorem assoc_over {f : Nat → Nat} {l : Nat} : ∀ {ls vs : List Nat}, (∀ a ∈ ls, f l = f a → l = a) → assoc (ls.map f) vs (f l) = assoc ls vs l
  | [], _, _ => rfl
  | a :: ls, [], _ => rfl
  | a :: ls, v :: vs, h => by
    simp only [List.map_cons, assoc]
    by_cases e : l = a
    · rw [ite_eq_left e, ite_eq_left (by rw [e])]
    · rw [ite_eq_right e, ite_eq_right fun e' => e (h a (.head _) e'), assoc_over fun b hb => h b (.tail _ hb)]

theorem find_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a ∈ l, p a = q a) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by simp only [List.find?_cons, h a (.head _), find_congr fun b hb => h b (.tail _ hb)]

namespace Trees
variable {f : Nat → Nat} {R : Nat → Prop} {S S' : SC}

theorem source (h : Trees f R S.P S'.P) (hd : Descends S.P) {src dst l : Nat} (hs : R src) (ht : R dst) (hl : R l) :
    sourceOf S' (f src) (f dst) (f l) = (sourceOf S src dst l).map f ∧ ∀ x, sourceOf S src dst l = some x → R x := by
  have hreg : Ern.ControlFlow.region S' (f src) = (Ern.ControlFlow.region S src).map f := h.region hd hs
  refine ⟨?_, fun x hx => h.region_mem hs (sourceOf_some hx).1⟩
  unfold sourceOf
  rw [hreg, List.find?_map]
  congr 1
  refine find_congr fun a ha => ?_
  have hR := h.region_mem hs ha
  obtain ⟨h₁, h₂⟩ := h.corr hd hs ht _ a (Nat.lt_succ_self a) hR
  simp only [Function.comp, decide_eq_decide]
  rw [h₁]
  constructor
  · intro e
    obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 e
    rw [hx, h.inj x l (h₂ x hx) hl e]
  · intro e; rw [e]; rfl

/-- The renaming of a list of transfers. -/
def pairs (f : Nat → Nat) (vs : List (Nat × Nat)) : List (Nat × Nat) := vs.map fun v => (f v.1, f v.2)

theorem brought (h : Trees f R S.P S'.P) (hd : Descends S.P) {l : Nat} (hl : R l) : ∀ {vs : List (Nat × Nat)}, (∀ v ∈ vs, R v.1 ∧ R v.2) → broughtFrom S' (pairs f vs) (f l) = f (broughtFrom S vs l) ∧ R (broughtFrom S vs l)
  | [], _ => ⟨rfl, hl⟩
  | v :: vs, hv => by
    obtain ⟨h₁, h₂⟩ := h.brought hd hl (vs := vs) fun w hw => hv w (.tail _ hw)
    obtain ⟨h₃, h₄⟩ := h.source hd (hv v (.head _)).1 (hv v (.head _)).2 h₂
    show (sourceOf S' (f v.1) (f v.2) (broughtFrom S' (pairs f vs) (f l))).getD (broughtFrom S' (pairs f vs) (f l)) = f ((sourceOf S v.1 v.2 (broughtFrom S vs l)).getD (broughtFrom S vs l)) ∧ R ((sourceOf S v.1 v.2 (broughtFrom S vs l)).getD (broughtFrom S vs l))
    rw [h₁, h₃]
    cases e : sourceOf S v.1 v.2 (broughtFrom S vs l) with
    | none => exact ⟨rfl, h₂⟩
    | some x => exact ⟨rfl, h₄ x e⟩

theorem undrained (h : Trees f R S.P S'.P) (hd : Descends S.P) {l : Nat} (hl : R l) : ∀ {vs : List (Nat × Nat)}, (∀ v ∈ vs, R v.1 ∧ R v.2) → (Undrained S' (pairs f vs) (f l) ↔ Undrained S vs l)
  | [], _ => Iff.rfl
  | v :: vs, hv => by
    have hv' : ∀ w ∈ vs, R w.1 ∧ R w.2 := fun w hw => hv w (.tail _ hw)
    obtain ⟨h₁, h₂⟩ := h.brought hd hl hv'
    obtain ⟨h₃, -⟩ := h.source hd (hv v (.head _)).1 (hv v (.head _)).2 h₂
    have hreg : Ern.ControlFlow.region S' (f v.1) = (Ern.ControlFlow.region S v.1).map f := h.region hd (hv v (.head _)).1
    show (Undrained S' (pairs f vs) (f l) ∧ (sourceOf S' (f v.1) (f v.2) (broughtFrom S' (pairs f vs) (f l)) = none → broughtFrom S' (pairs f vs) (f l) ∉ Ern.ControlFlow.region S' (f v.1))) ↔ _
    rw [h.undrained hd hl hv', h₁, h₃, hreg, Option.map_eq_none_iff]
    refine and_congr_right fun _ => imp_congr_right fun _ => not_congr ?_
    rw [List.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => h.inj a _ (h.region_mem (hv v (.head _)).1 ha) h₂ e ▸ ha, fun ha => ⟨_, ha, rfl⟩⟩

end Trees

/-- **Two states of which the second one has not seen some steps** (B1.5; B1.1.5; B3.9.1), under the renaming `φ` of the places `R`.

* `trees`: the places of the second one are those of `R`;
* `contents`: on the leaves `C`, a content that both have is the same;
* `arrived`: on the leaves `H`, two stored authorities are the same;
* `stored`, `storing`: on the leaves `U`, what one stores the other one stores, if the storage of the leaf lives there. -/
structure Twin (φ : Relabel) (R C H U : Nat → Prop) (st st' : Shared) : Prop where
  trees : Trees φ.place R st.S.P st'.S.P
  contents : ∀ l, R l → C l → ∀ v v', st.V l = some v → st'.V (φ.place l) = some v' → v = v'
  arrived : ∀ l, R l → H l → ∀ x y, HeldBy st.S x l → HeldBy st'.S y (φ.place l) → y = φ.auth x
  stored : ∀ l, R l → U l → st'.S.flat.Usable (φ.place l) → ∀ x, HeldBy st.S x l → HeldBy st'.S (φ.auth x) (φ.place l)
  storing : ∀ l, R l → U l → st.S.flat.Usable l → ∀ y, HeldBy st'.S y (φ.place l) → ∃ x, HeldBy st.S x l ∧ y = φ.auth x

theorem descends_of {S : SC} (hk : KInvCA S) : Descends S.P := by
  intro q r h
  obtain ⟨pl, hpl, hr⟩ := Option.bind_eq_some_iff.1 h
  exact (hk.1.1.2.places q pl r hpl hr).choose_spec.2.1

theorem Trees.reread {f : Nat → Nat} {R : Nat → Prop} {P P' Q Q' : List Place} (h : Trees f R P P') (e₁ : Q.length = P.length) (e₂ : parentOf Q = parentOf P) (e₃ : Q'.length = P'.length) (e₄ : parentOf Q' = parentOf P') : Trees f R Q Q' where
  dom p hp := by rw [e₁]; exact h.dom p hp
  into p hp := by rw [e₃]; exact h.into p hp
  onto q hq := h.onto q (by rw [← e₃]; exact hq)
  inj := h.inj
  parent p hp := by rw [e₂, e₄]; exact h.parent p hp
  up p q hp e := h.up p q hp (by rw [← e₂]; exact e)
  down p q hp e := h.down p q hp (by rw [← e₂]; exact e)
  rigid p q hp e := h.rigid p q hp (by rw [← e₂]; exact e)

section
variable {φ : Relabel} {R C H U : Nat → Prop} {st st' s s' : Shared} {c : Nat} {d : Demand Θ} {o o' : Obs} {w w' : Edge × Option LVal}

/-- The places after the same request (S1 §71, §72; S2 C4). -/
theorem Trees.after (h : Trees φ.place R st.S.P st'.S.P) (hk : KInvCA st.S) (hks : KInvCA s.S) (hs : Succ c d st o w s) (hs' : Succ c (d.over φ) st' o' w' s') (hd : d.Unbooted) (hnew : ∀ j < d.laid.length, φ.place (st.S.P.length + j) = st'.S.P.length + j) :
    Trees φ.place (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) s.S.P s'.S.P := by
  obtain ⟨-, h₁, -, h₂⟩ := succ_grows hs hd
  obtain ⟨-, h₃, -, h₄⟩ := succ_grows hs' ((Demand.unbooted_over φ).2 hd)
  rw [Demand.laid_over] at h₃ h₄
  refine h.grow (descends_of hk) (succ_extends hs) (succ_extends hs') h₁ h₃ hnew fun j hj => ⟨d.laid.up j, h₂ j hj, h₄ j hj, fun i hi => ?_⟩
  have : st.S.P.length + i < st.S.P.length + j := descends_of hks _ _ ((h₂ j hj).trans (by rw [hi]; rfl))
  omega

/-- The transfers of a request are between the places that it designates and those that it creates. -/
theorem Trees.moves (h : Trees φ.place R st.S.P st'.S.P) (hk : KInvCA st.S) (hks : KInvCA s.S) (hs : Succ c d st o w s) (hs' : Succ c (d.over φ) st' o' w' s') (hd : d.Unbooted) (hnew : ∀ j < d.laid.length, φ.place (st.S.P.length + j) = st'.S.P.length + j)
    {RA : Nat → Prop} (hin : d.Inside ⟨RA, R⟩ ∨ ∃ pr ow u, d = .alloc pr ow u) :
    (d.over φ).carries st'.S = Trees.pairs φ.place (d.carries st.S) ∧ ∀ l, (R l ∨ st.S.P.length ≤ l ∧ l < s.S.P.length) →
      (broughtFrom ((d.over φ).where_ st'.S) ((d.over φ).carries st'.S) (φ.place l) = φ.place (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∧ (R (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∨ st.S.P.length ≤ broughtFrom (d.where_ st.S) (d.carries st.S) l ∧ broughtFrom (d.where_ st.S) (d.carries st.S) l < s.S.P.length) ∧
          (Undrained ((d.over φ).where_ st'.S) ((d.over φ).carries st'.S) (φ.place l) ↔ Undrained (d.where_ st.S) (d.carries st.S) l)) := by
  have hdd := descends_of hk
  have plain : d.carries st.S = [] → (d.over φ).carries st'.S = [] → (d.over φ).carries st'.S = Trees.pairs φ.place (d.carries st.S) ∧ ∀ l, (R l ∨ st.S.P.length ≤ l ∧ l < s.S.P.length) →
      (broughtFrom ((d.over φ).where_ st'.S) ((d.over φ).carries st'.S) (φ.place l) = φ.place (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∧ (R (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∨ st.S.P.length ≤ broughtFrom (d.where_ st.S) (d.carries st.S) l ∧ broughtFrom (d.where_ st.S) (d.carries st.S) l < s.S.P.length) ∧
          (Undrained ((d.over φ).where_ st'.S) ((d.over φ).carries st'.S) (φ.place l) ↔ Undrained (d.where_ st.S) (d.carries st.S) l)) := fun e₁ e₂ => by
    rw [e₁, e₂]
    exact ⟨rfl, fun l hl => ⟨rfl, hl, Iff.rfl⟩⟩
  cases d with
  | transfer a src a' dst =>
    have hi := hin.resolve_right nofun
    refine ⟨rfl, fun l hl => ?_⟩
    have hsame : s.S.P.length = st.S.P.length := (succ_grows hs hd).2.1
    have hR : R l := hl.resolve_right (by omega)
    have hv : ∀ v ∈ [(src, dst)], R v.1 ∧ R v.2 := fun v hv => by cases List.mem_singleton.1 hv; exact ⟨hi.1.2, hi.2.2⟩
    obtain ⟨h₁, h₂⟩ := h.brought hdd hR hv
    exact ⟨h₁, .inl h₂, h.undrained hdd hR hv⟩
  | launch ps u vs =>
    have hi := hin.resolve_right nofun
    obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    obtain ⟨-, -, -, hS'⟩ := kout_ok hs'.1 hs'.2.2.1
    have ht := h.after hk hks hs hs' hd hnew
    obtain ⟨e₁, e₂⟩ := launch_parents st.S c ps (u.at st.S.P.length) (boards st.S vs)
    obtain ⟨e₃, e₄⟩ := launch_parents st'.S c (ps.map φ.auth) (u.at st'.S.P.length) (boards st'.S (vs.map fun v => (φ.auth v.1, φ.place v.2.1, v.2.2)))
    have hr : Trees φ.place (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) (Placing st.S (u.at st.S.P.length)).P (Placing st'.S (u.at st'.S.P.length)).P :=
      ht.reread (by rw [hS]; exact e₁.symm) (by rw [hS]; exact e₂.symm) (by rw [hS']; exact e₃.symm) (by rw [hS']; exact e₄.symm)
    have hlen : s.S.P.length = st.S.P.length + u.length := (succ_grows hs hd).2.1
    -- the destinations are places of the new frame
    have hdst : ∀ v ∈ vs, v.2.2 < u.length := fun v hv => by
      have hv : (v.2.1, st.S.P.length + v.2.2) ∈ boards st.S vs := List.mem_map.2 ⟨v, hv, rfl⟩
      cases hb : boards st.S vs with
      | nil => rw [hb] at hv; cases hv
      | cons w ws =>
        have hp : LaunchPre Θ.ks.toK st.S c ps (u.at st.S.P.length) (boards st.S vs) := hpre
        rw [hb] at hv hp
        obtain ⟨i, hi, e⟩ := (show SpawnValPre Θ.ks.toK st.S c ps _ (w :: ws) from hp).freshDst _ hv
        have hi := List.mem_range.1 (List.mem_filter.1 hi).1
        rw [shape_at_length] at hi
        have e : st.S.P.length + v.2.2 = st.S.P.length + i := e
        omega
    have hpairs : ((Demand.launch ps u vs : Demand Θ).over φ).carries st'.S = Trees.pairs φ.place ((Demand.launch ps u vs : Demand Θ).carries st.S) := by
      show boards st'.S (vs.map _) = Trees.pairs φ.place (boards st.S vs)
      unfold boards Trees.pairs
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun v hv => ?_
      show (φ.place v.2.1, st'.S.P.length + v.2.2) = (φ.place v.2.1, φ.place (st.S.P.length + v.2.2))
      rw [hnew _ (hdst v hv)]
    refine ⟨hpairs, fun l hl => ?_⟩
    have hv : ∀ v ∈ boards st.S vs, (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) v.1 ∧ (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) v.2 := fun v hv => by
      obtain ⟨v, hv', rfl⟩ := List.mem_map.1 hv
      have hv := hv'
      exact ⟨.inl (hi.2 v hv).2, .inr ⟨Nat.le_add_right .., by have := hdst v hv; show st.S.P.length + v.2.2 < _; omega⟩⟩
    have hdp : Descends (Placing st.S (u.at st.S.P.length)).P := fun q r e => descends_of hks q r (by rw [hS]; exact (congrFun e₂ q).trans e)
    obtain ⟨h₁, h₂⟩ := hr.brought hdp hl hv
    rw [hpairs]
    exact ⟨h₁, h₂, hr.undrained hdp hl hv⟩
  | _ => exact plain rfl rfl

/-- The request creates a context. -/
def Demand.Launches : Demand Θ → Prop
  | .launch _ _ _ => True
  | _ => False

/-- A content comes from storage that lives (S1 §63.1, §70, §73). -/
theorem brought_usable (hk : KInvCA st.S) (hs : Succ c d st o w s) {q : Nat} (hq : q < st.S.P.length) (hu : s.S.flat.Usable q) : st.S.flat.Usable (broughtFrom (d.where_ st.S) (d.carries st.S) q) := by
  have hq₀ : st.S.flat.Usable q := ((succ_usable hk hs hq).1 hu).1
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | transfer a src a' dst =>
    show st.S.flat.Usable ((sourceOf st.S src dst q).getD q)
    cases e : sourceOf st.S src dst q with
    | none => exact hq₀
    | some r =>
      have hlive := SC.live_of_hasRight hpre.srcRight
      exact usable_of_partOf hk.1.1.2 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 (sourceOf_some e).1).2.2 (PreservationAux.view_usable_flat hlive hpre.srcUsable)
  | launch ps u vs =>
    have hf := launch_fresh hk hpre hq
    show st.S.flat.Usable (broughtFrom (Placing st.S (u.at st.S.P.length)) (boards st.S vs) q)
    generalize boards st.S vs = l at hf
    have : broughtFrom (Placing st.S (u.at st.S.P.length)) l q = q := by
      induction l with
      | nil => rfl
      | cons v l ih =>
        have ih := ih fun w hw => hf w (.tail _ hw)
        show (sourceOf _ v.1 v.2 (broughtFrom _ l q)).getD (broughtFrom _ l q) = q
        rw [ih, hf v (.head _)]; rfl
    rw [this]; exact hq₀
  | _ => exact hq₀

/-- The places that the transfers of a creation take are usable before it (S2 C5.2; S1 §63.1). -/
theorem sources_usable {k : K} {fin : S3} {c : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, ValTransfersPre k fin c S vs → TransferPreserveAux.KBase S → (∀ v ∈ vs, TransferPreserveAux.FrameOwned S.P v.2) → ∀ v ∈ vs, S.flat.Usable v.1
  | v :: vs, S, ⟨hp, hrest⟩, hk, hown, w, hw => by
    have hc := valTransfer_conveys hp (hown v (.head _))
    rcases List.mem_cons.1 hw with rfl | hw
    · exact PreservationAux.view_usable_flat hc.live hc.srcUsable
    · have := sources_usable hrest (valTransfer_base hk hp (hown v (.head _))) (fun w hw => TransferPreserveAux.transfer_frameOwned (hown w (.tail _ hw))) w hw
      exact ((conveyed_facts (TransferPreserveAux.view_facts_base hk hc.live).1 hc).2.2.2.1 w.1).1 this

/-- The same for the leaf of a new place, where a creation has brought a content (S2 C5). -/
theorem brought_lives (hk : KInvCA st.S) (hs : Succ c d st o w s) (hd : d.Unbooted) {q : Nat} (hu : s.S.flat.Usable q) (hb : broughtFrom (d.where_ st.S) (d.carries st.S) q < st.S.P.length) : st.S.flat.Usable (broughtFrom (d.where_ st.S) (d.carries st.S) q) := by
  by_cases hq : q < st.S.P.length
  · exact brought_usable hk hs hq hu
  · obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
    cases d with
    | transfer a src a' dst => have h₁ := hu.lt; have h₂ := (succ_grows hs hd).2.1; simp only [Demand.laid, List.length_nil] at h₂; exact absurd (show q < s.S.P.length from h₁) (by omega)
    | launch ps u vs =>
      have key : ∀ vs' : List (Nat × Nat), broughtFrom (Placing st.S (u.at st.S.P.length)) vs' q = q ∨ ∃ v ∈ vs', broughtFrom (Placing st.S (u.at st.S.P.length)) vs' q ∈ region (Placing st.S (u.at st.S.P.length)) v.1 := by
        intro vs'
        induction vs' with
        | nil => exact .inl rfl
        | cons v l ih =>
          show (sourceOf _ v.1 v.2 (broughtFrom _ l q)).getD (broughtFrom _ l q) = q ∨ ∃ w ∈ v :: l, (sourceOf _ v.1 v.2 (broughtFrom _ l q)).getD (broughtFrom _ l q) ∈ _
          cases e : sourceOf (Placing st.S (u.at st.S.P.length)) v.1 v.2 (broughtFrom (Placing st.S (u.at st.S.P.length)) l q) with
          | none => exact ih.imp_right fun ⟨w, hw, h⟩ => ⟨w, .tail _ hw, h⟩
          | some r => exact .inr ⟨v, .head _, (sourceOf_some e).1⟩
      show st.S.flat.Usable (broughtFrom (Placing st.S (u.at st.S.P.length)) (boards st.S vs) q)
      replace hb : broughtFrom (Placing st.S (u.at st.S.P.length)) (boards st.S vs) q < st.S.P.length := hb
      replace hpre : LaunchPre Θ.ks.toK st.S c ps (u.at st.S.P.length) (boards st.S vs) := hpre
      rcases key (boards st.S vs) with h | ⟨v, hv, h⟩
      · exact absurd (h ▸ hb) hq
      · generalize boards st.S vs = l at hb hpre hv h ⊢
        cases l with
        | nil => cases hv
        | cons v' l' =>
          have hp : SpawnValPre Θ.ks.toK st.S c ps (u.at st.S.P.length) (v' :: l') := hpre
          obtain ⟨h₁, h₂⟩ := launch_base hk hp
          have h₃ := sources_usable hp.transfers h₁ h₂ v hv
          have h₄ := usable_of_partOf h₁.2.1 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 h).2.2 h₃
          have hl := SC.live_of_stk hp.creatorLive
          have h₅ := (spawn_usable (ps := []) (ls := u.at st.S.P.length) hk hp.creatorLive _).1 h₄
          exact (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hl).1 (enter_usable_back (PreservationAux.view_facts hk hl).1 h₅ hb)
    | _ => exact absurd hb hq

/-- **The relation after the same request** (B1.5; B1.1.5; B3.9.1; S1 §60–§75; S2 C4–C7, C16–C18), in two states that satisfy the inherited invariants. `C'`, `H'` and `U'` are leaves whose content comes, in this step, from `C`, `H` and `U`. The request stores no authority; and it frees no unit, if some leaf is in `U'`. -/
theorem Twin.step (h : Twin φ R C H U st st') (hk : KInvCA st.S) (hks : KInvCA s.S) (hk' : KInvCA st'.S) (hi : ContentInv Θ st) (hi' : ContentInv Θ st') (hj : StoredInv Θ s) (hj' : StoredInv Θ s') (hs : Succ c d st o w s) (hs' : Succ c (d.over φ) st' o' w' s')
    (hd : d.Unbooted) (hns : ¬ d.Stores) (hnew : ∀ j < d.laid.length, φ.place (st.S.P.length + j) = st'.S.P.length + j) {RA : Nat → Prop} (hin : d.Inside ⟨RA, R⟩ ∨ ∃ pr ow u, d = .alloc pr ow u)
    (hra : ∀ x l, HeldBy st.S x l → RA x) (hai : ∀ x y, RA x → RA y → φ.auth x = φ.auth y → x = y) {C' H' U' : Nat → Prop} (hC : ∀ l, C' l → C (broughtFrom (d.where_ st.S) (d.carries st.S) l)) (hH : ∀ l, H' l → H (broughtFrom (d.where_ st.S) (d.carries st.S) l))
    (hU : ∀ l, U' l → U (broughtFrom (d.where_ st.S) (d.carries st.S) l) ∧ ¬ d.Unmakes) :
    Twin φ (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) C' H' U' s s' := by
  have hdd := descends_of hk
  have ht := h.trees.after hk hks hs hs' hd hnew
  obtain ⟨-, hbr⟩ := h.trees.moves hk hks hs hs' hd hnew hin
  have hns' : ¬ (d.over φ).Stores := by cases d <;> first | exact id | exact hns
  -- a leaf that has a content, or stores something, is an existing place
  have old : ∀ {l}, (R l ∨ st.S.P.length ≤ l) → l < st.S.P.length → R l := fun h hl => h.resolve_right (Nat.not_le.2 hl)
  have held_old : ∀ {x l}, HeldBy st.S x l → l < st.S.P.length := fun {x l} ⟨y, hy, ya, _, hh⟩ => by have := hk.1.1.2.holders x y hy ya; rw [hh] at this; exact this.lt
  have frees : ∀ {x}, RA x → ((d.over φ).Frees (φ.auth x) ↔ d.Frees x) := by
    intro x hx
    cases d with
    | release a => exact ⟨fun e => hai x a hx (hin.resolve_right nofun) e, fun e => congrArg φ.auth e⟩
    | mutex op => cases op with
      | unlock m g => exact ⟨fun e => hai x g.1 hx ((hin.resolve_right nofun) g (.tail _ (.head _))).1 e, fun e => congrArg φ.auth e⟩
      | _ => exact Iff.rfl
    | _ => exact Iff.rfl
  refine ⟨ht, fun l hl hc v v' hv hv' => ?_, fun l hl hh x y hx hy => ?_, fun l hl hu hu₁ x hx => ?_, fun l hl hu hu₁ y hy => ?_⟩
  · obtain ⟨h₁, h₂, -⟩ := hbr l hl
    have e := succ_content hs hj ((hj.vInvO l).1 (by rw [hv]; nofun))
    have e' := succ_content hs' hj' ((hj'.vInvO _).1 (by rw [hv']; nofun))
    rw [hv] at e; rw [hv'] at e'
    -- what the step itself establishes
    have est : ∀ (p : Nat) (vs : List Nat), R p → R l ∨ st.S.P.length ≤ l → assoc (region st'.S (φ.place p)) vs (φ.place l) = assoc (region st.S p) vs l := fun p vs hp hl' => by
      have hreg : region st'.S (φ.place p) = (region st.S p).map φ.place := h.trees.region hdd hp
      rw [hreg]
      exact assoc_over fun a ha e => ht.inj l a hl (.inl (h.trees.region_mem hp ha)) e
    have moved : ∀ (e : v = v' → False), establishes Θ st.S d l = none → establishes Θ st'.S (d.over φ) (φ.place l) = none → False := fun hne e₁ e₂ => by
      rw [e₁] at e; rw [e₂] at e'
      have g : st.V (broughtFrom (d.where_ st.S) (d.carries st.S) l) = some v := by
        rw [← movedFrom_brought]; simp only at e; cases hm : movedFrom st.S d l <;> (rw [hm] at e; exact e.symm)
      have g' : st'.V (φ.place (broughtFrom (d.where_ st.S) (d.carries st.S) l)) = some v' := by
        rw [← h₁, ← movedFrom_brought]; simp only at e'; cases hm : movedFrom st'.S (d.over φ) (φ.place l) <;> (rw [hm] at e'; exact e'.symm)
      have hlt := ((hi.stored.vInvO _).1 (by rw [g]; nofun : st.V _ ≠ none)).2.1.lt
      exact hne (h.contents _ (old (h₂.imp_right And.left) hlt) (hC l hc) v v' g g')
    refine Classical.byContradiction fun hne => ?_
    cases d with
    | write a p vs | store a p ord vs =>
      have hp : R p := (hin.resolve_right nofun).2
      have e₀ := est p vs hp (hl.imp_right And.left)
      cases ha : assoc (region st.S p) vs l with
      | none => exact moved hne ha (e₀.trans ha)
      | some u =>
        simp only [establishes] at e; rw [ha] at e
        simp only [establishes, Demand.over] at e'; rw [e₀, ha] at e'
        cases e; cases e'; exact hne rfl
    | install => exact hns trivial
    | _ => exact moved hne rfl rfl
  · obtain ⟨h₁, h₂, -⟩ := hbr l hl
    obtain ⟨g₁, -⟩ := succ_held hk hi hs hns hx
    obtain ⟨g₂, -⟩ := succ_held hk' hi' hs' hns' hy
    rw [h₁] at g₂
    exact h.arrived _ (old (h₂.imp_right And.left) (held_old g₁)) (hH l hh) x y g₁ g₂
  · obtain ⟨h₁, h₂, h₃⟩ := hbr l hl
    obtain ⟨hu', hnf⟩ := hU l hu
    obtain ⟨g₁, g₂, g₃⟩ := succ_held hk hi hs hns hx
    have hnf' : ¬ (d.over φ).Unmakes := by cases d <;> first | exact id | exact hnf
    have hR := old (h₂.imp_right And.left) (held_old g₁)
    refine succ_holds hk' hi' hs' hns' hnf' hu₁ (fun p e hm => ?_) (by rw [h₁]; exact h.stored _ hR hu' (by rw [← h₁]; exact brought_lives hk' hs' ((Demand.unbooted_over φ).2 hd) hu₁ (by rw [h₁]; exact h.trees.into _ hR)) x g₁) (h₃.2 g₂) (fun e => g₃ ((frees (hra x _ g₁)).1 e))
    cases d with
    | endV p₀ =>
      cases e
      have hp : R p₀ := hin.resolve_right nofun
      have hRl : R l := hl.resolve_right fun ⟨h₄, h₅⟩ => by have := (succ_grows hs hd).2.1; simp only [Demand.laid, List.length_nil] at this; omega
      rw [show region st'.S (φ.place p₀) = (region st.S p₀).map φ.place from h.trees.region hdd hp] at hm
      obtain ⟨a, ha, e⟩ := List.mem_map.1 hm
      cases h.trees.inj a l (h.trees.region_mem hp ha) hRl e
      rw [(kout_ok hs.1 hs.2.2.1).2.2.2] at hx
      exact (endV_held hx).2 (mem_footprint.1 ha).2.2
    | _ => cases e
  · obtain ⟨h₁, h₂, h₃⟩ := hbr l hl
    obtain ⟨hu', hnf⟩ := hU l hu
    obtain ⟨g₁, g₂, g₃⟩ := succ_held hk' hi' hs' hns' hy
    rw [h₁] at g₁
    have hlt' : φ.place (broughtFrom (d.where_ st.S) (d.carries st.S) l) < st'.S.P.length := by
      obtain ⟨z, hz, za, -, hh⟩ := g₁
      have := hk'.1.1.2.holders y z hz za; rw [hh] at this; exact this.lt
    have hR := h₂.resolve_right fun ⟨h₄, h₅⟩ => by
      obtain ⟨j, e⟩ := Nat.exists_eq_add_of_le h₄
      have := (succ_grows hs hd).2.1
      rw [e, hnew j (by omega)] at hlt'; omega
    obtain ⟨x, hx, rfl⟩ := h.storing _ hR hu' (brought_lives hk hs hd hu₁ (h.trees.dom _ hR)) y g₁
    refine ⟨x, succ_holds hk hi hs hns hnf hu₁ (fun p e hm => ?_) hx (h₃.1 g₂) (fun e => g₃ ((frees (hra x _ hx)).2 e)), rfl⟩
    subst e
    have hp : R p := hin.resolve_right nofun
    rw [(kout_ok hs'.1 hs'.2.2.1).2.2.2] at hy
    refine (endV_held hy).2 ?_
    have : φ.place l ∈ region st'.S (φ.place p) := by rw [show region st'.S (φ.place p) = (region st.S p).map φ.place from h.trees.region hdd hp]; exact List.mem_map_of_mem hm
    exact (mem_footprint.1 this).2.2

/-- The request brings content to the leaf (S1 §63). -/
def Demand.Fills (S : SC) : Demand Θ → Nat → Prop
  | .transfer _ _ _ dst, l => l ∈ region S dst
  | _, _ => False

/-- The request takes a value from the leaf, puts one there by a transfer, or ends the one that it has (S1 §63, §69; S2 C5). -/
def Demand.Takes (S : SC) : Demand Θ → Nat → Prop
  | .transfer _ src _ dst, l => l ∈ region S src ∨ l ∈ region S dst
  | .endV p, l => l ∈ region S p
  | .launch _ s vs, l => ∃ v ∈ boards S vs, l ∈ region (Placing S (s.at S.P.length)) v.1
  | _, _ => False

/-- The request changes what the leaf stores: it takes its value, or ends an authority that the leaf stores. -/
def Demand.Disturbs (S : SC) (d : Demand Θ) (l : Nat) : Prop := d.Takes S l ∨ ∃ x, d.Frees x ∧ HeldBy S x l

/-- An existing leaf that a request does not fill keeps its own content; and it is not emptied, if the request does not take its value. -/
theorem brought_same (hk : KInvCA st.S) (hs : Succ c d st o w s) {l : Nat} (hl : l < st.S.P.length) (hn : ¬ d.Fills st.S l) :
    broughtFrom (d.where_ st.S) (d.carries st.S) l = l ∧ (¬ d.Takes st.S l → Undrained (d.where_ st.S) (d.carries st.S) l) := by
  obtain ⟨hpre, -, -, -⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | transfer a src a' dst =>
    have hlive := SC.live_of_hasRight hpre.srcRight
    have hd : dst < st.S.P.length := hpre.dstUsable.lt
    have e : sourceOf st.S src dst l = none := by
      cases e : sourceOf st.S src dst l with
      | none => rfl
      | some r =>
        obtain ⟨h₁, h₂⟩ := sourceOf_some e
        exact absurd (SyncInitAux.corr_leaf' (t := st.S.flat) hk.1.1.2 hd hpre.sameShape h₁ h₂).1 hn
    refine ⟨by show (sourceOf st.S src dst l).getD l = l; rw [e]; rfl, fun ha => ⟨trivial, fun _ hm => ha (.inl hm)⟩⟩
  | launch ps u vs =>
    have hf := launch_fresh hk hpre hl
    have key : ∀ vs' : List (Nat × Nat), (∀ v ∈ vs', sourceOf (Placing st.S (u.at st.S.P.length)) v.1 v.2 l = none) → broughtFrom (Placing st.S (u.at st.S.P.length)) vs' l = l ∧
        ((∀ v ∈ vs', l ∉ region (Placing st.S (u.at st.S.P.length)) v.1) → Undrained (Placing st.S (u.at st.S.P.length)) vs' l) := by
      intro vs'
      induction vs' with
      | nil => exact fun _ => ⟨rfl, fun _ => trivial⟩
      | cons v l' ih =>
        intro hf
        obtain ⟨h₁, h₂⟩ := ih fun w hw => hf w (.tail _ hw)
        refine ⟨?_, fun ha => ⟨h₂ fun w hw => ha w (.tail _ hw), fun _ => by rw [h₁]; exact ha v (.head _)⟩⟩
        show (sourceOf _ v.1 v.2 (broughtFrom _ l' l)).getD (broughtFrom _ l' l) = l
        rw [h₁, hf v (.head _)]; rfl
    exact ⟨(key _ hf).1, fun ha => (key _ hf).2 fun v hv hm => ha ⟨v, hv, hm⟩⟩
  | _ => exact ⟨rfl, fun _ => trivial⟩

theorem Demand.Fills.takes {S : SC} {l : Nat} (h : d.Fills S l) : d.Takes S l := by cases d <;> first | exact h.elim | exact .inr h

theorem Demand.Takes.alters {S : SC} {l : Nat} (h : d.Takes S l) : d.Alters S l := by cases d <;> first | exact h.elim | exact h

/-- **The relation after a step of the first state only** (B1.5): on the leaves that this step has not changed, filled, or disturbed. The request stores no authority; and it frees no unit, if some leaf is in `U'`. -/
theorem Twin.left (h : Twin φ R C H U st st') (hk : KInvCA st.S) (hi : ContentInv Θ st) (hj : StoredInv Θ s) (hs : Succ c d st o w s) (hns : ¬ d.Stores)
    {C' H' U' : Nat → Prop} (hC : ∀ l, R l → C' l → C l ∧ ¬ d.Alters st.S l) (hH : ∀ l, R l → H' l → H l ∧ ¬ d.Fills st.S l) (hU : ∀ l, R l → U' l → U l ∧ ¬ d.Disturbs st.S l ∧ ¬ d.Unmakes) : Twin φ R C' H' U' s st' where
  trees := h.trees.skip (succ_extends hs)
  contents l hl hc v v' hv hv' := by
    obtain ⟨h₁, h₂⟩ := hC l hl hc
    have hcl := (hj.vInvO l).1 (by rw [hv]; nofun)
    have hlt := h.trees.dom l hl
    have := (unaltered hk hs (((succ_extends hs).leaf hlt).1 hcl.1) hlt h₂ hcl.2.1).2
    exact h.contents l hl h₁ v v' (this ▸ hv) hv'
  arrived l hl hh x y hx hy := by
    obtain ⟨h₁, h₂⟩ := hH l hl hh
    have g := (succ_held hk hi hs hns hx).1
    rw [(brought_same hk hs (h.trees.dom l hl) h₂).1] at g
    exact h.arrived l hl h₁ x y g hy
  stored l hl hu hu₁ x hx := by
    obtain ⟨h₁, h₂, -⟩ := hU l hl hu
    have g := (succ_held hk hi hs hns hx).1
    rw [(brought_same hk hs (h.trees.dom l hl) fun hf => h₂ (.inl hf.takes)).1] at g
    exact h.stored l hl h₁ hu₁ x g
  storing l hl hu hu₁ y hy := by
    obtain ⟨h₁, h₂, h₃⟩ := hU l hl hu
    have hlt := h.trees.dom l hl
    have hb := brought_same hk hs hlt fun hf => h₂ (.inl hf.takes)
    obtain ⟨x, hx, e⟩ := h.storing l hl h₁ ((succ_usable hk hs hlt).1 hu₁).1 y hy
    refine ⟨x, succ_holds hk hi hs hns h₃ hu₁ (fun p e hm => ?_) (by rw [hb.1]; exact hx) (hb.2 fun ha => h₂ (.inl ha)) (fun hf => h₂ (.inr ⟨x, hf, hx⟩)), e⟩
    subst e; exact h₂ (.inl hm)

/-- Fewer leaves. -/
theorem Twin.fewer (h : Twin φ R C H U st st') {C' H' U' : Nat → Prop} (hC : ∀ l, C' l → C l) (hH : ∀ l, H' l → H l) (hU : ∀ l, U' l → U l) : Twin φ R C' H' U' st st' :=
  ⟨h.trees, fun l hl hc => h.contents l hl (hC l hc), fun l hl hh => h.arrived l hl (hH l hh), fun l hl hu => h.stored l hl (hU l hu), fun l hl hu => h.storing l hl (hU l hu)⟩

end

end Ern.ControlFlow
