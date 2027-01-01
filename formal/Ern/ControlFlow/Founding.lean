import Ern.ControlFlow.Handover

/-!
# What the initial contents give to the observations (B1.4.6–8; B1.6; B1.8; P35, P36; S2 C31, C34)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.6, Appendix A, P35 and P36; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C31, C34, C38. For each producing history with a consistent graph, whatever `rf` and `mo` are:

* `founds_unit`: on an atomic unit, the initial write is the first modification;
* `unit_source`: each read of a unit has one source, on this unit, with the value that is read;
* `failed_reads`: a comparison that fails reads the unit and does not modify it; `update_source`: a read-modify-write reads the modification immediately before it; `update_founded`: this is the initial write exactly as long as no other modification comes in between;
* `opening_eligible`: on a leaf of the class `Synchronized`, the initial write is eligible exactly as long as nothing has acted on the content since, before the observation in `hb`;
* `Records.founded`, `Records.unfounded`: the recorded histories of a program have its initial writes, and no history without them is recorded.

These statements ask for no acceptance and no typed observation.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- **The initial write of a unit is its first modification** (B1.6; S2 C31, C34.2, C34.4): `mo` is total there, and follows `hb`. -/
theorem founds_unit (h : Unfolding H s) (hc : (ρ.graph H rf mo).EventConsistent) {a w : (ρ.chronicle H).Ev} {u : Nat} (ha : Opening ρ H a) (hm : (ρ.graph H rf mo).ModOn a u) (hw : (ρ.graph H rf mo).ModOn w u) : w = a ∨ mo a w := by
  by_cases hne : w = a
  · exact .inl hne
  refine .inr (((hc.2.1.2 u).2.2 a w hm hw (Ne.symm hne)).resolve_right fun hw' => ?_)
  obtain ⟨ws, st, hx⟩ := id ha
  by_cases ho : Opening ρ H w
  · -- two initial writes are on two units
    obtain ⟨l, v, ha'⟩ := ha.write h
    obtain ⟨l', v', hw₁⟩ := ho.write h
    obtain ⟨t₁, h₁, e₁⟩ := unit_leaf hm.1
    obtain ⟨t₂, h₂, e₂⟩ := unit_leaf hw.1
    cases h₁.symm.trans ha'; cases h₂.symm.trans hw₁; cases e₁; cases e₂
    obtain ⟨_, _, hx'⟩ := ho
    exact hne ((h.opens_apart hx ((h.initial _ _ _ hx').1.trans (h.initial _ _ _ hx).1.symm) ha' hw₁).2 rfl).symm
  · refine hc.2.2.2.1 _ _ (h.opens_first hx fun h₀ => ho ⟨ws, st, ?_⟩) (.inr (.single (.inr (.inl hw'))))
    rw [h₀, ← (h.initial _ _ _ hx).1]; exact hx

/-- **Each read of a unit has one source** (S2 C31, C34.1): a modification of the same unit, which leaves the value that is read. -/
theorem unit_source (hc : (ρ.graph H rf mo).EventConsistent) {r : (ρ.chronicle H).Ev} {u v : Nat} (hr : (ρ.graph H rf mo).ReadOn r u) (hv : (ρ.graph H rf mo).valR r = some v) :
    ∃ w, rf w r ∧ (ρ.graph H rf mo).ModOn w u ∧ (ρ.graph H rf mo).valW w = some v ∧ ∀ w', rf w' r → w' = w := by
  obtain ⟨h₁, h₂, h₃⟩ := hc.1
  obtain ⟨⟨w, hw⟩, hu⟩ := h₂ r u hr
  obtain ⟨u', hm, hr'⟩ := h₁ w r hw
  cases hr.1.symm.trans hr'.1
  obtain ⟨v', e, e'⟩ := h₃ w r hw
  cases hv.symm.trans e'
  exact ⟨w, hw, hm, e, fun w' hw' => hu w' w hw' hw⟩

/-- **A comparison that fails reads its unit and modifies nothing** (B7.17–18; S2 C31, C38, C41): neither a unit, nor the state. -/
theorem failed_reads (h : Unfolding H s) {i c a p e n : Nat} {sc fl : MemOrder} {q : Θ.CmpOp} {v : Nat} {st st' : Shared} (hi : H i = some (.done c (.cas a p sc fl q e n) (.cas v false) st st')) {x : (ρ.chronicle H).Ev} (hx : x.1 = i) :
    (∀ u, ¬ (ρ.graph H rf mo).ModOn x u) ∧ (∀ t, traitAt ρ H x = some t → t = .marker ∨ ∃ u, unitOf (region st.S p) = some u ∧ t = .load u fl v) ∧ st'.V = st.V := by
  have key : ∀ t, traitAt ρ H x = some t → t = .marker ∨ ∃ u, unitOf (region st.S p) = some u ∧ t = .load u fl v := fun t ht => by
    subst hx
    obtain ⟨y, hy, hk, -⟩ := Realization.event x
    cases hi.symm.trans hy
    rw [traitAt_some hi hk] at ht
    cases ht
    have hm := List.getElem_mem hk
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨m, hm, e'⟩ := List.mem_map.1 hm
      rw [← e']
      unfold Realization.beat at hm
      dsimp only at hm
      split at hm
      · rename_i u hu
        cases List.mem_singleton.1 (show m ∈ [Trait.load u fl v] from hm)
        exact .inr ⟨u, hu, rfl⟩
      · cases List.mem_singleton.1 (show m ∈ [Trait.marker] from hm); exact .inl rfl
    · obtain ⟨m, hm, -⟩ := List.mem_map.1 hm; cases hm
  refine ⟨fun u hu => ?_, key, ?_⟩
  · obtain ⟨t, ht, -⟩ := unit_leaf hu.1
    obtain ⟨k, hk, hw⟩ := hu.2
    unfold Graph.kind? at hk
    rw [trait_acc ht] at hk
    rcases key t ht with rfl | ⟨u', -, rfl⟩ <;> cases hk
    exact hw
  · obtain ⟨-, -, -, w, hs⟩ := h.done _ _ _ _ _ _ hi
    exact hs.2.2.2.1

/-- **A read-modify-write reads the modification immediately before it** (S2 C31, C34.3), on its unit, with the value that it finds. -/
theorem update_source (hc : (ρ.graph H rf mo).EventConsistent) {r : (ρ.chronicle H).Ev} {u v v' : Nat} {o : MemOrder} (hr : traitAt ρ H r = some (.update u o v v')) :
    ∃ w, rf w r ∧ (ρ.graph H rf mo).ModOn w u ∧ (ρ.graph H rf mo).valW w = some v ∧ mo w r ∧ (∀ x, ¬ (mo w x ∧ mo x r)) ∧ ∀ w', rf w' r → w' = w := by
  have hacc : (ρ.graph H rf mo).acc? r = some (.atomic u o (.rmw v v')) := trait_acc hr
  have hk : (ρ.graph H rf mo).kind? r = some .rmw := by unfold Graph.kind?; rw [hacc]; rfl
  have hu : (ρ.graph H rf mo).unitOf r = some u := by unfold Graph.unitOf; rw [hacc]
  obtain ⟨w, h₁, h₂, h₃, h₄⟩ := unit_source hc (r := r) (u := u) (v := v) ⟨hu, _, hk, trivial⟩ (by unfold Graph.valR; rw [hacc])
  obtain ⟨h₅, h₆⟩ := hc.2.2.1 w r hk ⟨_, _, _, hacc⟩ h₁
  exact ⟨w, h₁, h₂, h₃, h₅, h₆, h₄⟩

/-- **It reads the initial write exactly as long as no other modification comes in between** (B1.6; S2 C34.2, C34.3). -/
theorem update_founded (h : Unfolding H s) (hc : (ρ.graph H rf mo).EventConsistent) {a r : (ρ.chronicle H).Ev} {u v v' : Nat} {o : MemOrder} (ha : Opening ρ H a) (hm : (ρ.graph H rf mo).ModOn a u) (hr : traitAt ρ H r = some (.update u o v v')) :
    rf a r ↔ ∀ x, (ρ.graph H rf mo).ModOn x u → mo x r → x = a := by
  obtain ⟨w, h₁, h₂, -, h₅, h₆, h₄⟩ := update_source hc hr
  refine ⟨fun hf x hx hxr => ?_, fun hx => hx w h₂ h₅ ▸ h₁⟩
  cases h₄ a hf
  exact (founds_unit h hc ha hm hx).resolve_right fun hax => h₆ x ⟨hax, hxr⟩

/-- **The initial write of a leaf is an eligible source exactly as long as nothing has acted on the content since** (B1.4.6–8; B1.6; P35; P36, `VSource`; S2 C52): no write, no end of validity and no operation that empties the leaf comes before the observation in `hb`, but the write itself. The next life of the storage, and the next occurrence, have other sources. -/
theorem opening_eligible (h : Unfolding H s) (hirr : (ρ.graph H rf mo).HbIrrefl) {a r : (ρ.chronicle H).Ev} {l v : Nat} (ha : Opening ρ H a) (hw : traitAt ρ H a = some (.write l v)) (hr : ¬ Opening ρ H r) :
    Eligible ρ H (ρ.graph H rf mo) l v a r ↔ ∀ x, Unsettles ρ H l x → ¬ Opening ρ H x → ¬ (ρ.graph H rf mo).HB x r := by
  obtain ⟨ws, st, hx⟩ := id ha
  have h₀ := (h.initial _ _ _ hx).1
  have later : ∀ {y : (ρ.chronicle H).Ev}, ¬ Opening ρ H y → (ρ.graph H rf mo).HB a y := fun {y} hy => h.opens_first hx fun e => hy ⟨ws, st, by rw [e, ← h₀]; exact hx⟩
  refine ⟨fun he x hu hn => he.last x hu (later hn), fun hn => ⟨hw, later hr, fun x hu hax => ?_⟩⟩
  by_cases ho : Opening ρ H x
  · -- an initial write of the leaf is this one
    obtain ⟨_, _, hx'⟩ := id ho
    obtain ⟨l', v', hw'⟩ := ho.write h
    rcases hu with ⟨v₁, e⟩ | e | ⟨_, _, _, _, _, e, -⟩
    · cases hw'.symm.trans e
      have := (h.opens_apart hx ((h.initial _ _ _ hx').1.trans h₀.symm) hw hw').2 rfl
      subst this
      exact absurd hax (hirr _)
    · cases hw'.symm.trans e
    · cases hx'.symm.trans e
  · exact hn x hu ho

end

/-! ## The initial writes of a recorded history (B1.6; B1.8) -/

section
variable {Θ : Contracts} {P : Program Θ Empty} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ}

/-- **Each declared content of an observed leaf with a storage has its initial write**, in each recorded history (B1.6). -/
theorem Records.founded (h : Records P t cfg acts more) {l v : Nat} (hl : l < P.statics.length) (hv : P.initObs l = some v) (hM : ρ.Material l) : ∃ a : (ρ.chronicle (annals cfg acts more)).Ev, Opening ρ (annals cfg acts more) a ∧ traitAt ρ (annals cfg acts more) a = some (.write l v) := by
  have hm : (l, v) ∈ P.founds := Program.mem_founds.2 ⟨hl, hv⟩
  have h₀ : annals cfg acts more 0 = some (.initial P.founds P.initShared) := by
    show (more 0).or _ = _
    rw [h.opens _ (Program.opening_some.2 ⟨fun e => by rw [e] at hm; exact absurd hm List.not_mem_nil, rfl⟩)]; rfl
  have he : ((0 : Nat), Trait.write l v) ∈ ρ.events (.initial P.founds P.initShared) := List.mem_map.2 ⟨(l, v), List.mem_filter.2 ⟨hm, decide_eq_true hM⟩, rfl⟩
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem he
  exact ⟨produced h₀ k hk, ⟨_, _, h₀⟩, (traitAt_some (ρ := ρ) (e := produced h₀ k hk) h₀ hk).trans (congrArg (fun z => some z.2) e)⟩

/-- **A history without the initial writes of the declarations is no history of the program** (B1.6; B1.8), whatever its graph is: neither if they are all missing, nor if the first entry has others. -/
theorem Records.unfounded (hf : P.founds ≠ []) (hn : more 0 ≠ some (.initial P.founds P.initShared)) : ¬ Records P t cfg acts more := fun h => hn (h.opens _ (Program.opening_some.2 ⟨hf, rfl⟩))

end

end Ern.ControlFlow
