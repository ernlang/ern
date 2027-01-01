import Ern.ControlFlow.Twins

/-!
# Who owns a storage, in two states that the same request makes evolve (B1.5; B2.1.4; B3.9.2; S1 §40, §63, §71)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5, B2.1.4 and B3.9.2. A unit belongs to the place that owns it, or to a frame; a transfer gives the units that its source owns to its destination. The end of a storage follows this chain.

* `ownerAfter`, `succ_owners`: the owner of a place after a request;
* `Housed`: the owners of the places of two states correspond, on the places that no other step has given to another owner; `Housed.step`, `Housed.left`;
* `Housed.chain`: then the storages that a place or a frame owns correspond (`OwnedIn`, `FrameOf`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

def Relabel.holder (φ : Relabel) : Holder → Holder
  | .frame f => .frame (φ.frame f)
  | .place p => .place (φ.place p)

/-- The owner after the transfers `vs`, one after the other (S1 §63; S2 C5). -/
def ownerAfter (P : List Place) : List (Nat × Nat) → Holder → Holder
  | [], h => h
  | v :: vs, h => ownerAfter P vs (if heldIn P v.1 h then mvTo P v.1 v.2 h else h)

theorem heldIn_congr {P P' : List Place} (hl : P'.length = P.length) (hp : parentOf P' = parentOf P) (q : Nat) : ∀ h : Holder, heldIn P' q h ↔ heldIn P q h
  | .frame _ => Iff.rfl
  | .place r => by show partOf P' r q ↔ partOf P r q; unfold Access.partOf; rw [hl, hp]

theorem mvTo_congr {P P' : List Place} (hl : P'.length = P.length) (hp : parentOf P' = parentOf P) (src dst : Nat) (h : Holder) : mvTo P' src dst h = mvTo P src dst h := by
  cases h with
  | frame => rfl
  | place r => show Holder.place _ = Holder.place _; rw [corr_congr hl hp]

theorem ownerAfter_congr {P P' : List Place} (hl : P'.length = P.length) (hp : parentOf P' = parentOf P) : ∀ (vs : List (Nat × Nat)) (h : Holder), ownerAfter P' vs h = ownerAfter P vs h
  | [], _ => rfl
  | v :: vs, h => by
    simp only [ownerAfter, mvTo_congr hl hp, ownerAfter_congr hl hp vs]
    congr 1
    by_cases hh : heldIn P v.1 h
    · rw [ite_eq_left hh, ite_eq_left ((heldIn_congr hl hp v.1 h).2 hh)]
    · rw [ite_eq_right hh, ite_eq_right fun h' => hh ((heldIn_congr hl hp v.1 h).1 h')]

theorem ownerAfter_frame {P : List Place} {f : Nat} : ∀ vs : List (Nat × Nat), ownerAfter P vs (.frame f) = .frame f
  | [] => rfl
  | v :: vs => by simp only [ownerAfter]; rw [ite_eq_right (show ¬ heldIn P v.1 (.frame f) from id)]; exact ownerAfter_frame vs

/-- The owner of a place, if it exists. -/
def ownerOf (P : List Place) (p : Nat) : Option Holder := (P[p]?).map (·.owner)

/-- Who owns the storage that a request creates (S1 §71, §72; S2 C4). -/
def Demand.houses (S : SC) : Demand Θ → Holder
  | .alloc _ ow _ => .place ow
  | _ => .frame S.nF

theorem transfer_owner {S : SC} {c src dst p : Nat} : ownerOf (transferEffC S c src dst).P p = (ownerOf S.P p).map fun h => if heldIn S.P src h then mvTo S.P src dst h else h := by
  unfold ownerOf
  show ((S.P.map _)[p]?).map _ = _
  rw [List.getElem?_map, Option.map_map, Option.map_map]
  congr 1
  exact funext fun pl => by
    show (if heldIn S.P src pl.owner then ({ pl with owner := mvTo S.P src dst pl.owner } : Place) else pl).owner = if heldIn S.P src pl.owner then mvTo S.P src dst pl.owner else pl.owner
    split <;> rfl

theorem transfers_owner {c p : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, ownerOf (transfersEff c S vs).P p = (ownerOf S.P p).map (ownerAfter S.P vs)
  | [], S => by show _ = Option.map id _; rw [Option.map_id]; rfl
  | v :: vs, S => by
    have hlen : (transferEffC S c v.1 v.2).P.length = S.P.length := transfer_len (S.view c) v.1 v.2
    have hpar : parentOf (transferEffC S c v.1 v.2).P = parentOf S.P := transfer_parentOf (S.view c) v.1 v.2
    show ownerOf (transfersEff c (transferEffC S c v.1 v.2) vs).P p = _
    rw [transfers_owner, transfer_owner, Option.map_map]
    congr 1
    exact funext fun h => ownerAfter_congr hlen hpar vs _

theorem shape_owner {P : List Place} {hd : Holder} {u : UnitShape} {n p : Nat} : ownerOf (shapeP P hd (u.at n).toShape) p = if p < P.length then ownerOf P p else if p < P.length + u.length then some hd else none := by
  unfold ownerOf shapeP
  by_cases h : p < P.length
  · rw [List.getElem?_append_left h, ite_eq_left h]
  · rw [List.getElem?_append_right (Nat.le_of_not_lt h), ite_eq_right h, List.getElem?_map]
    by_cases h' : p < P.length + u.length
    · rw [ite_eq_left h', List.getElem?_range (by rw [shape_at_length]; omega)]
      show some (shapeOwner _ _ _) = _
      unfold shapeOwner LocalShape.toShape
      rw [List.getElem?_map]
      cases (u.at n)[p - P.length]? <;> rfl
    · rw [ite_eq_right h', List.getElem?_eq_none (by rw [List.length_range, shape_at_length]; omega)]; rfl

section
variable {st st' s s' : Shared} {c : Nat} {d : Demand Θ} {o o' : Obs} {w w' : Edge × Option LVal}

/-- **Who owns each place after a request** (S1 §60–§75; S2 C4–C7): an existing one keeps its owner, that a transfer moves with the value; a new one has the owner of the request. -/
theorem succ_owners (hs : Succ c d st o w s) (hd : d.Unbooted) (p : Nat) : ownerOf s.S.P p = if p < st.S.P.length then (ownerOf st.S.P p).map (ownerAfter (d.where_ st.S).P (d.carries st.S)) else if p < s.S.P.length then some (d.houses st.S) else none := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hlen := (succ_grows hs hd).2.1
  have none_ : ∀ {Q : List Place}, ¬ p < Q.length → ownerOf Q p = none := fun h => by unfold ownerOf; rw [List.getElem?_eq_none (Nat.le_of_not_lt h)]; rfl
  have same : s.S.P = st.S.P → d.carries st.S = [] → ownerOf s.S.P p = if p < st.S.P.length then (ownerOf st.S.P p).map (ownerAfter (d.where_ st.S).P (d.carries st.S)) else if p < s.S.P.length then some (d.houses st.S) else none := fun e e' => by
    rw [e, e']
    split
    · show _ = Option.map id _; rw [Option.map_id]; rfl
    · rename_i h; exact none_ h
  have grown : ∀ {hd' : Holder} {u : UnitShape}, s.S.P = shapeP st.S.P hd' (u.at st.S.P.length).toShape → d.laid.length = u.length → d.carries st.S = [] → d.houses st.S = hd' → ownerOf s.S.P p = if p < st.S.P.length then (ownerOf st.S.P p).map (ownerAfter (d.where_ st.S).P (d.carries st.S)) else if p < s.S.P.length then some (d.houses st.S) else none := fun {hd' u} e e₁ e₂ e₃ => by
    rw [e₂, e₃, hlen, e₁, e, shape_owner]
    split
    · show _ = Option.map id _; rw [Option.map_id]; rfl
    · rfl
  cases d with
  | bootEnter => exact hd.elim
  | alloc pr ow u => exact grown (hd' := .place ow) (by rw [hS]; rfl) rfl rfl rfl
  | enter ps u => exact grown (hd' := .frame st.S.nF) (by rw [hS]; rfl) rfl rfl rfl
  | transfer a src a' dst =>
    have e : s.S.P.length = st.S.P.length := hlen
    rw [e, hS, show (effS st.S c (.transfer a src a' dst : Demand Θ) o) = transferEffC st.S c src dst from rfl, transfer_owner]
    split
    · rfl
    · rename_i h; rw [none_ h]; rfl
  | launch ps u vs =>
    have e : s.S.P = (transfersEff c (spawnCreate st.S c (u.at st.S.P.length)) (boards st.S vs)).P := by
      rw [hS]
      show (launchEff st.S c ps (u.at st.S.P.length) (boards st.S vs)).P = _
      cases boards st.S vs <;> rfl
    rw [e, transfers_owner, show (spawnCreate st.S c (u.at st.S.P.length)).P = shapeP st.S.P (.frame st.S.nF) (u.at st.S.P.length).toShape from rfl, shape_owner, ← e, hlen, show (Demand.launch ps u vs : Demand Θ).laid.length = u.length from rfl]
    split
    · rfl
    · split
      · exact congrArg some (ownerAfter_frame _)
      · rfl
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)) rfl
  | release a => exact same (by rw [hS]; show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl) rfl
  | install x a p => exact same (by rw [hS]; show (storeEff _ _ _).P = _; unfold storeEff; split <;> rfl) rfl
  | mutex op =>
    refine same ?_ rfl
    rw [hS]
    cases op with
    | acquire m s => simp only [effS]; split <;> rfl
    | unlock m g => show (releaseEff _ _).P = _; unfold releaseEff; split <;> rfl
    | _ => rfl
  | _ => exact same (by rw [hS]; rfl) rfl

/-- The same for an existing place, whatever the request is, the O6 of the entry included. -/
theorem succ_owner (hs : Succ c d st o w s) {p : Nat} (hp : p < st.S.P.length) : ownerOf s.S.P p = (ownerOf st.S.P p).map (ownerAfter (d.where_ st.S).P (d.carries st.S)) := by
  by_cases hd : d.Unbooted
  · rw [succ_owners hs hd, ite_eq_left hp]
  · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    cases d with
    | bootEnter ps ls =>
      rw [hS]
      show ownerOf (shapeP st.S.P _ _) p = Option.map id _
      rw [Option.map_id]
      unfold ownerOf shapeP; rw [List.getElem?_append_left hp]; rfl
    | _ => exact absurd trivial hd

/-- **The owners of the places `W` correspond** (B1.5; S1 §40), under the renaming `φ` of the places `R`: a place owned by a place or by a frame is, renamed, owned by the image; and this owner is one of `R`. -/
def Housed (φ : Relabel) (R W : Nat → Prop) (S S' : SC) : Prop := ∀ p, R p → W p → ∃ h, ownerOf S.P p = some h ∧ ownerOf S'.P (φ.place p) = some (φ.holder h) ∧ ∀ o, h = .place o → R o

/-- The request gives the storage `p` to another owner, with the value that owns it (S1 §63). -/
def Demand.Reowns (d : Demand Θ) (S : SC) (p : Nat) : Prop := ∃ o, ownerOf S.P p = some (.place o) ∧ ∃ v ∈ d.carries S, partOf (d.where_ S).P o v.1

theorem ownerAfter_same {P : List Place} {h : Holder} : ∀ {vs : List (Nat × Nat)}, (∀ v ∈ vs, ¬ heldIn P v.1 h) → ownerAfter P vs h = h
  | [], _ => rfl
  | v :: vs, hn => by simp only [ownerAfter]; rw [ite_eq_right (hn v (.head _))]; exact ownerAfter_same fun w hw => hn w (.tail _ hw)

variable {φ : Relabel} {R W W' : Nat → Prop}

/-- After a step of the first state only (B1.5). -/
theorem Housed.left (h : Housed φ R W st.S st'.S) (hs : Succ c d st o w s) (hR : ∀ p, R p → p < st.S.P.length) (hW : ∀ p, R p → W' p → W p ∧ ¬ d.Reowns st.S p) : Housed φ R W' s.S st'.S := fun p hp hw => by
  obtain ⟨h₁, h₂⟩ := hW p hp hw
  obtain ⟨hd', g₁, g₂, g₃⟩ := h p hp h₁
  refine ⟨hd', ?_, g₂, g₃⟩
  rw [succ_owner hs (hR p hp), g₁]
  refine congrArg some (ownerAfter_same fun v hv hh => h₂ ?_)
  cases hd' with
  | frame => exact hh.elim
  | place o => exact ⟨o, g₁, v, hv, hh⟩

/-- One transfer of the two, then all of them. -/
theorem ownerAfter_over {P P' : List Place} (hT : Trees φ.place R P P') (hdd : Descends P) : ∀ {vs : List (Nat × Nat)} {h : Holder}, (∀ v ∈ vs, R v.1 ∧ R v.2) → (∀ o, h = .place o → R o) →
    ownerAfter P' (Trees.pairs φ.place vs) (φ.holder h) = φ.holder (ownerAfter P vs h) ∧ ∀ o, ownerAfter P vs h = .place o → R o
  | [], _, _, hh => ⟨rfl, hh⟩
  | v :: vs, h, hv, hh => by
    obtain ⟨h₁, h₂⟩ := hv v (.head _)
    have key : (if heldIn P' (φ.place v.1) (φ.holder h) then mvTo P' (φ.place v.1) (φ.place v.2) (φ.holder h) else φ.holder h) = φ.holder (if heldIn P v.1 h then mvTo P v.1 v.2 h else h) ∧ ∀ o, (if heldIn P v.1 h then mvTo P v.1 v.2 h else h) = .place o → R o := by
      cases h with
      | frame f => exact ⟨rfl, fun o e => by cases e⟩
      | place r =>
        have hr := hh r rfl
        have hiff : heldIn P' (φ.place v.1) (φ.holder (.place r)) ↔ heldIn P v.1 (.place r) := hT.partOf hdd h₁ _ r (Nat.lt_succ_self r) hr
        by_cases hi : heldIn P v.1 (.place r)
        · rw [ite_eq_left hi, ite_eq_left (hiff.2 hi)]
          obtain ⟨e₁, e₂⟩ := hT.corr hdd h₁ h₂ _ r (Nat.lt_succ_self r) hr
          show Holder.place ((corr P' (φ.place v.1) (φ.place v.2) (φ.place r)).getD (φ.place v.2)) = Holder.place (φ.place ((corr P v.1 v.2 r).getD v.2)) ∧ ∀ o, Holder.place ((corr P v.1 v.2 r).getD v.2) = .place o → R o
          rw [e₁]
          cases hc : corr P v.1 v.2 r with
          | none => exact ⟨rfl, fun o e => by cases e; exact h₂⟩
          | some x => exact ⟨rfl, fun o e => by cases e; exact e₂ x hc⟩
        · rw [ite_eq_right hi, ite_eq_right fun h' => hi (hiff.1 h')]; exact ⟨rfl, hh⟩
    show ownerAfter P' (Trees.pairs φ.place vs) (if heldIn P' (φ.place v.1) (φ.holder h) then mvTo P' (φ.place v.1) (φ.place v.2) (φ.holder h) else φ.holder h) = _ ∧ _
    rw [key.1]
    exact ownerAfter_over hT hdd (fun w hw => hv w (.tail _ hw)) key.2

/-- The places where the transfers of a request take place correspond too (S2 C4, C5). -/
theorem Trees.staged (h : Trees φ.place R st.S.P st'.S.P) (hk : KInvCA st.S) (hks : KInvCA s.S) (hs : Succ c d st o w s) (hs' : Succ c (d.over φ) st' o' w' s') (hd : d.Unbooted) (hnew : ∀ j < d.laid.length, φ.place (st.S.P.length + j) = st'.S.P.length + j)
    {RA : Nat → Prop} (hin : d.Inside ⟨RA, R⟩ ∨ ∃ pr ow u, d = .alloc pr ow u) (hcar : d.carries st.S ≠ []) :
    Trees φ.place (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) (d.where_ st.S).P ((d.over φ).where_ st'.S).P ∧ Descends (d.where_ st.S).P ∧ ∀ v ∈ d.carries st.S, (R v.1 ∨ st.S.P.length ≤ v.1 ∧ v.1 < s.S.P.length) ∧ (R v.2 ∨ st.S.P.length ≤ v.2 ∧ v.2 < s.S.P.length) := by
  have hlen : s.S.P.length = st.S.P.length + d.laid.length := (succ_grows hs hd).2.1
  cases d with
  | transfer a src a' dst =>
    have hi := hin.resolve_right nofun
    have e : (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) = R := funext fun p => propext ⟨fun h' => h'.resolve_right fun ⟨h₁, h₂⟩ => by rw [hlen] at h₂; simp only [Demand.laid, List.length_nil] at h₂; omega, .inl⟩
    rw [e]
    exact ⟨h, descends_of hk, fun v hv => by cases List.mem_singleton.1 hv; exact ⟨.inl hi.1.2, .inl hi.2.2⟩⟩
  | launch ps u vs =>
    have hi := hin.resolve_right nofun
    obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    obtain ⟨-, -, -, hS'⟩ := kout_ok hs'.1 hs'.2.2.1
    have ht := h.after hk hks hs hs' hd hnew
    obtain ⟨e₁, e₂⟩ := launch_parents st.S c ps (u.at st.S.P.length) (boards st.S vs)
    obtain ⟨e₃, e₄⟩ := launch_parents st'.S c (ps.map φ.auth) (u.at st'.S.P.length) (boards st'.S (vs.map fun v => (φ.auth v.1, φ.place v.2.1, v.2.2)))
    refine ⟨ht.reread (by rw [hS]; exact e₁.symm) (by rw [hS]; exact e₂.symm) (by rw [hS']; exact e₃.symm) (by rw [hS']; exact e₄.symm), fun q r e => descends_of hks q r (by rw [hS]; exact (congrFun e₂ q).trans e), fun v hv => ?_⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    refine ⟨.inl (hi.2 x hx).2, .inr ⟨Nat.le_add_right .., ?_⟩⟩
    cases hb : boards st.S vs with
    | nil => rw [show ((Demand.launch ps u vs : Demand Θ).carries st.S) = boards st.S vs from rfl, hb] at hv; cases hv
    | cons w' ws =>
      have hp : LaunchPre Θ.ks.toK st.S c ps (u.at st.S.P.length) (boards st.S vs) := hpre
      rw [show ((Demand.launch ps u vs : Demand Θ).carries st.S) = boards st.S vs from rfl, hb] at hv
      rw [hb] at hp
      obtain ⟨i, hi, e⟩ := (show SpawnValPre Θ.ks.toK st.S c ps _ (w' :: ws) from hp).freshDst _ hv
      have hi := List.mem_range.1 (List.mem_filter.1 hi).1
      rw [shape_at_length] at hi
      have e : st.S.P.length + x.2.2 = st.S.P.length + i := e
      show st.S.P.length + x.2.2 < _
      rw [hlen]; show _ < st.S.P.length + u.length
      omega
  | _ => exact absurd rfl hcar

/-- **After the same request** (B1.5; S1 §63, §71, §72; S2 C4, C5). -/
theorem Housed.step (h : Housed φ R W st.S st'.S) (hT : Trees φ.place R st.S.P st'.S.P) (hk : KInvCA st.S) (hks : KInvCA s.S) (hs : Succ c d st o w s) (hs' : Succ c (d.over φ) st' o' w' s') (hd : d.Unbooted) (hnew : ∀ j < d.laid.length, φ.place (st.S.P.length + j) = st'.S.P.length + j) (hfr : 0 < d.frames → φ.frame st.S.nF = st'.S.nF)
    {RA : Nat → Prop} (hin : d.Inside ⟨RA, R⟩) (hW : ∀ p, R p → W' p → W p) : Housed φ (fun p => R p ∨ st.S.P.length ≤ p ∧ p < s.S.P.length) W' s.S s'.S := by
  have hd' := (Demand.unbooted_over φ).2 hd
  have hlen : s.S.P.length = st.S.P.length + d.laid.length := (succ_grows hs hd).2.1
  have hlen' : s'.S.P.length = st'.S.P.length + d.laid.length := by have := (succ_grows hs' hd').2.1; rwa [Demand.laid_over] at this
  have hpairs : (d.over φ).carries st'.S = Trees.pairs φ.place (d.carries st.S) := (hT.moves hk hks hs hs' hd hnew (.inl hin)).1
  rintro p (hp | ⟨h₁, h₂⟩) hw
  · obtain ⟨hd₀, g₁, g₂, g₃⟩ := h p hp (hW p hp hw)
    rw [succ_owners hs hd, ite_eq_left (hT.dom p hp), g₁, succ_owners hs' hd', ite_eq_left (hT.into p hp), g₂]
    by_cases hcar : d.carries st.S = []
    · rw [hpairs, hcar]
      exact ⟨hd₀, rfl, rfl, fun o e => .inl (g₃ o e)⟩
    · obtain ⟨t₁, t₂, t₃⟩ := hT.staged hk hks hs hs' hd hnew (.inl hin) hcar
      obtain ⟨e₁, e₂⟩ := ownerAfter_over (h := hd₀) t₁ t₂ t₃ fun o e => .inl (g₃ o e)
      rw [hpairs]
      exact ⟨_, rfl, congrArg some e₁, e₂⟩
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h₁
    have hj : j < d.laid.length := by omega
    rw [succ_owners hs hd, ite_eq_right (by omega), ite_eq_left h₂, hnew j hj, succ_owners hs' hd', ite_eq_right (by omega), ite_eq_left (by omega)]
    refine ⟨_, rfl, ?_, ?_⟩
    · cases d with
      | alloc => rfl
      | enter | launch => exact congrArg (fun f => some (Holder.frame f)) (hfr Nat.one_pos).symm
      | _ => simp only [Demand.laid, List.length_nil] at hj; omega
    · cases d with
      | alloc pr ow u => rintro o e; cases e; exact .inl hin.2
      | _ => rintro o e; cases e

end

end Ern.ControlFlow
