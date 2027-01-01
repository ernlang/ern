import Ern.ControlFlow.Ordered

/-!
# The source of a content and the order of its effects (B7.28–30; B8.3; S2 C44–C46)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.28–30 (row of the effects) and the entry `B1-R08`; Appendix A, P36, where the names `EffectHandoff` and `VCoherent` are, without a formula. The contents `V` are those of the ordinary leaves. The `VSource` of the specification is another object: the source of a `Synchronized` observation (P35, P36); it is not defined here.

* `fix_event`: each change of a content by an operation has its event in this very operation: a write of the leaf, the read that a transfer makes of a leaf that it empties, or the end of its validity. The stores O8 and the constructions of a creation are among them;
* `LastFixed`, `content_source`: each ordinary content comes from the last operation that has acted on it, or from the initial state;
* `read_content`: an ordinary read observes the content of its source;
* `EffectHandoff`, `effect_handoff`: the condition that the effect of the source comes before the read, reduced to the pairs of distinct contexts: this is what the protocol gives.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-- The traits by which an operation acts on the content of the leaf `l` (S2 C27, C36). -/
def Trait.Fixes (l : Nat) (m : Trait) : Prop := (∃ v, m = .write l v) ∨ (∃ v, m = .read l v) ∨ m = .ends l

/-- A copy writes each leaf that corresponds to a leaf of its source (S1 §63.2; B7.5, phase 2). -/
theorem copies_write {P : List Place} {V : Content} {src dst l l₀ : Nat} (h : l₀ ∈ footprint P src) (hc : corr P src dst l₀ = some l) : Trait.write l ((V l₀).getD 0) ∈ copies P V src dst :=
  List.mem_flatMap.2 ⟨l₀, h, by rw [hc]; exact .tail _ (.head _)⟩

/-- A copy reads each leaf of its source. -/
theorem copies_read {P : List Place} {V : Content} {src dst l : Nat} (hsh : SameShape P src dst) (h : l ∈ footprint P src) : ∃ v, Trait.read l v ∈ copies P V src dst := by
  obtain ⟨h₁, -, h₂⟩ := mem_footprint.1 h
  have := hsh.1 l (List.mem_range.2 h₁) h₂
  cases hc : corr P src dst l with
  | none => rw [hc] at this; exact this.elim
  | some l' => exact ⟨_, List.mem_flatMap.2 ⟨l, h, by rw [hc]; exact .head _⟩⟩

/-- What the transfers of a C5 leave empty where they put nothing (B1.4.5). -/
theorem carry_empty {c : Nat} {S₀ : SC} {l : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC} {V : Content}, S.P.length = S₀.P.length → parentOf S.P = parentOf S₀.P →
    (∀ v ∈ vs, sourceOf S₀ v.1 v.2 l = none) → V l = none → carryContents c S vs V l = none
  | [], _, _, _, _, _, h => h
  | v :: vs, S, V, hl, hp, hn, h => by
    show carryContents c (transferEffC S c v.1 v.2) vs (moveContents S v.1 v.2 V) l = none
    refine carry_empty (S₀ := S₀) (vs := vs) (S := transferEffC S c v.1 v.2) (V := moveContents S v.1 v.2 V) ((transfer_len (S.view c) v.1 v.2).trans hl) ((transfer_parentOf (S.view c) v.1 v.2).trans hp) (fun w hw => hn w (.tail _ hw)) ?_
    unfold moveContents; rw [sourceOf_congr hl hp, hn v (.head _)]
    show (if l ∈ region S v.1 then none else V l) = none
    split
    · rfl
    · exact h

section
variable {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- **Each effect on a content has its event** (B7.28–30; `B1-R08`; S2 C27, C36): the write of the leaf, the read of a leaf that a transfer empties, or the end of the validity of the leaf, in the operation that has the effect. An O12 on a place that stays valid has no access and ends no validity: the marker of its step stands for it. -/
theorem fix_event (hs : Succ c d st o w st') {l : Nat} (hne : st'.V l ≠ st.V l) : (∃ m ∈ (ρ.beat c st st' d o).all, m.Fixes l ∧ (∀ v, st'.V l = some v → ∃ v', m = .write l v')) ∨ ∃ p, d = .endV p ∧ l ∈ region st.S p ∧ st'.V l = none := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hV : st'.V = effV st.S c st.V d o := hs.2.2.2.1
  rw [hV] at hne ⊢
  -- a leaf whose validity ends
  have shut : effV st.S c st.V d o l = none → Dying st.S st'.S l → (∀ x ∈ shuts st st', x ∈ (ρ.beat c st st' d o).all) → (∃ m ∈ (ρ.beat c st st' d o).all, m.Fixes l ∧ (∀ v, effV st.S c st.V d o l = some v → ∃ v', m = .write l v')) ∨ ∃ p, d = .endV p ∧ l ∈ region st.S p ∧ effV st.S c st.V d o l = none := fun h₁ h₂ h₃ =>
    .inl ⟨.ends l, h₃ _ (List.mem_map_of_mem (List.mem_filter.2 ⟨List.mem_range.2 h₂.2.1.lt, decide_eq_true h₂⟩)), .inr (.inr rfl), fun v hv => by rw [h₁] at hv; cases hv⟩
  have dropped : ∀ {S' : SC} {ls : List Nat}, dropContents st.S S' ls st.V l ≠ st.V l → dropContents st.S S' ls st.V l = none ∧ (l ∈ ls ∨ Dying st.S S' l) := fun {S' ls} h => by
    unfold dropContents at h ⊢
    split at h
    · rename_i hd; exact ⟨ite_eq_left hd, hd⟩
    · exact absurd rfl h
  -- a leaf that a write reaches
  have wrote : ∀ {ls vs : List Nat}, setContents Θ st.V ls vs l ≠ st.V l → Ordinary Θ l ∧ l ∈ ls := fun {ls vs} h => by
    unfold setContents at h
    split at h
    · rename_i ho
      refine ⟨ho, Decidable.byContradiction fun hl => h ?_⟩
      rw [assoc_none hl]; rfl
    · exact absurd rfl h
  cases d with
  | write a p vs =>
    obtain ⟨ho, hl⟩ := wrote hne
    exact .inl ⟨_, Beat.mem_on.2 (Beat.mem_of (List.mem_map_of_mem (f := fun l => Trait.write l ((assoc (region st.S p) vs l).getD 0)) hl)), .inl ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
  | store a p ord vs =>
    obtain ⟨ho, hl⟩ := wrote hne
    have e : stores Θ ord l ((assoc (region st.S p) vs l).getD 0) = .write l ((assoc (region st.S p) vs l).getD 0) := ite_eq_right ho.1
    exact .inl ⟨_, Beat.mem_of (List.mem_append_left _ (List.mem_map_of_mem (f := fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)) (List.mem_filter.2 ⟨hl, decide_eq_true ho.1⟩))), .inl ⟨_, e⟩, fun _ _ => ⟨_, e⟩⟩
  | install x a p =>
    obtain ⟨ho, hl⟩ := wrote hne
    cases List.mem_singleton.1 hl
    exact .inl ⟨.write l (Θ.repr x), Realization.install_mem.2 (.inl rfl), .inl ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
  | endV p =>
    obtain ⟨h₁, h₂⟩ := dropped hne
    rcases h₂ with hl | h₂
    · exact .inr ⟨p, rfl, hl, h₁⟩
    · exact shut h₁ (by rw [hS]; exact h₂) fun x hx => List.mem_append_left _ hx
  | free p a | bootExit | exit | finish =>
    obtain ⟨h₁, h₂⟩ := dropped hne
    refine shut h₁ ?_ fun x hx => List.mem_append_left _ hx
    rw [hS]; exact h₂.resolve_left List.not_mem_nil
  | transfer a src a' dst =>
    refine .inl ?_
    have hne : moveContents st.S src dst st.V l ≠ st.V l := hne
    suffices h : ∃ m ∈ (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o) src dst)).all, m.Fixes l ∧ ∀ v, moveContents st.S src dst st.V l = some v → ∃ v', m = .write l v' from h.imp fun m hm => ⟨Realization.transfer_in hm.1, hm.2⟩
    cases e : sourceOf st.S src dst l with
    | some l₀ =>
      obtain ⟨h₁, h₂⟩ := sourceOf_some e
      exact ⟨_, Beat.mem_of (copies_write h₁ h₂), .inl ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
    | none =>
      unfold moveContents at hne ⊢
      rw [e] at hne ⊢
      dsimp only at hne ⊢
      split at hne
      · rename_i hl
        obtain ⟨v, hv⟩ := copies_read (V := (Demand.transfer a src a' dst : Demand Θ).conveyed st o) (hpre : TransferPreC Θ.ks.toK st.S c src dst).sameShape hl
        exact ⟨_, Beat.mem_of hv, .inr (.inl ⟨v, rfl⟩), fun v h => by rw [ite_eq_left hl] at h; cases h⟩
      · exact absurd rfl hne
  | launch ps sh vs =>
    refine .inl ?_
    have hne : carryContents c (spawnCreate st.S c (sh.at st.S.P.length)) (boards st.S vs) st.V l ≠ st.V l := hne
    show ∃ m ∈ (ρ.beat c st st' (.launch ps sh vs) o).all, m.Fixes l ∧ ∀ v, carryContents c (spawnCreate st.S c (sh.at st.S.P.length)) (boards st.S vs) st.V l = some v → ∃ v', m = .write l v'
    obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (sh.at st.S.P.length) (boards st.S vs)
    have hS : st'.S = launchEff st.S c ps (sh.at st.S.P.length) (boards st.S vs) := hS
    have hp₁ : st'.S.P.length = (spawnCreate st.S c (sh.at st.S.P.length)).P.length := by rw [hS]; exact hp₁
    have hp₂ : parentOf st'.S.P = parentOf (spawnCreate st.S c (sh.at st.S.P.length)).P := by rw [hS]; exact hp₂
    have reach : ∀ v ∈ vs, ∀ m ∈ copies st'.S.P ((Demand.launch ps sh vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2), m ∈ (ρ.beat c st st' (.launch ps sh vs) o).all := fun v hv m hm =>
      List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨v, hv, hm⟩)))
    by_cases hw : ∃ v ∈ vs, sourceOf (spawnCreate st.S c (sh.at st.S.P.length)) v.2.1 (st.S.P.length + v.2.2) l ≠ none
    · obtain ⟨v, hv, h⟩ := hw
      cases e : sourceOf (spawnCreate st.S c (sh.at st.S.P.length)) v.2.1 (st.S.P.length + v.2.2) l with
      | none => exact absurd e h
      | some l₀ =>
        rw [← sourceOf_congr hp₁ hp₂] at e
        obtain ⟨h₁, h₂⟩ := sourceOf_some e
        exact ⟨_, reach v hv _ (copies_write h₁ h₂), .inl ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩
    · have hw : ∀ v ∈ boards st.S vs, sourceOf (spawnCreate st.S c (sh.at st.S.P.length)) v.1 v.2 l = none := fun v hv => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        exact Decidable.byContradiction fun h => hw ⟨u, hu, h⟩
      by_cases hr : ∃ v ∈ boards st.S vs, l ∈ region (spawnCreate st.S c (sh.at st.S.P.length)) v.1
      · obtain ⟨v, hv, hl⟩ := hr
        obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
        rw [show region (spawnCreate st.S c (sh.at st.S.P.length)) u.2.1 = region st'.S u.2.1 from (footprint_congr hp₁ hp₂ _).symm] at hl
        obtain ⟨x, hx⟩ := copies_read (V := (Demand.launch ps sh vs : Demand Θ).conveyed st o) (launch_shape hs hu) hl
        refine ⟨_, reach u hu _ hx, .inr (.inl ⟨x, rfl⟩), fun v' h => ?_⟩
        by_cases h₀ : st.V l = none
        · exact absurd (by rw [h₀, carry_empty rfl rfl hw h₀]) hne
        · rw [(carry_kept (S₀ := spawnCreate st.S c (sh.at st.S.P.length)) rfl rfl hw h₀).2 ⟨_, hv, by rw [show region (spawnCreate st.S c (sh.at st.S.P.length)) u.2.1 = region st'.S u.2.1 from (footprint_congr hp₁ hp₂ _).symm]; exact hl⟩] at h
          cases h
      · exact absurd (carry_same (S₀ := spawnCreate st.S c (sh.at st.S.P.length)) rfl rfl fun v hv => ⟨hw v hv, fun h => hr ⟨v, hv, h⟩⟩) hne
  | _ => exact absurd rfl hne

end

/-! ## In a history -/

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ}

/-- The entry `j` acts on the content of the leaf `l` (S2 C44; Appendix A, P36, the fixing history of `VCoherent`): it changes it, or it writes the leaf. -/
def FixedAt (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (l j : Nat) : Prop :=
  (s (j + 1)).V l ≠ (s j).V l ∨ ∃ a : (ρ.chronicle H).Ev, a.1 = j ∧ ∃ v, traitAt ρ H a = some (.write l v)

/-- **The source of the ordinary content that the entry `i` finds in the leaf `l`** (B7.28–30; Appendix A, P36, the fixing history of `VCoherent`): the last entry that acts on it. This is an order of the history, and no maximality for `hb`. -/
structure LastFixed (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (l i j : Nat) : Prop where
  before : j < i
  fixed : FixedAt ρ H s l j
  last : ∀ k, j < k → k < i → ¬ FixedAt ρ H s l k

theorem LastFixed.unique {l i j j' : Nat} (h : LastFixed ρ H s l i j) (h' : LastFixed ρ H s l i j') : j = j' := by
  rcases Nat.lt_trichotomy j j' with hlt | heq | hgt
  · exact absurd h'.fixed (h.last _ hlt h'.before)
  · exact heq
  · exact absurd h.fixed (h'.last _ hgt h.before)

/-- **Each content has its source** (B7.28–30; Appendix A, P36, `SourceOK`, for the ordinary contents): the last entry that acts on the leaf, which leaves this very content; or, without any, the initial state. -/
theorem content_source (l i : Nat) : (∃ j, LastFixed ρ H s l i j ∧ (s i).V l = (s (j + 1)).V l) ∨ (∀ k, k < i → ¬ FixedAt ρ H s l k) ∧ (s i).V l = (s 0).V l := by
  induction i with
  | zero => exact .inr ⟨fun k h => absurd h (Nat.not_lt_zero _), rfl⟩
  | succ i ih =>
    by_cases hf : FixedAt ρ H s l i
    · exact .inl ⟨i, ⟨Nat.lt_succ_self _, hf, fun k h₁ h₂ => absurd h₂ (by omega)⟩, rfl⟩
    · have he : (s (i + 1)).V l = (s i).V l := Decidable.byContradiction fun h => hf (.inl h)
      rcases ih with ⟨j, hj, hv⟩ | ⟨hn, hv⟩
      · refine .inl ⟨j, ⟨Nat.lt_succ_of_lt hj.before, hj.fixed, fun k h₁ h₂ => ?_⟩, he.trans hv⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with h | rfl
        · exact hj.last k h₁ h
        · exact hf
      · refine .inr ⟨fun k h => ?_, he.trans hv⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h | rfl
        · exact hn k h
        · exact hf

/-- **The effect of the source comes before the read** (`B1-R08`, `EffectHandoff`; S2 C44–C46). This is the part of the condition of P36 that a read needs: for each read of a leaf, an event of the source that acts on this leaf precedes it. The order in both directions, for each effect and each access: `ContentCoherent.ordained`. -/
def EffectHandoff (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) : Prop :=
  ∀ (b : (ρ.chronicle H).Ev) (l v j : Nat), traitAt ρ H b = some (.read l v) → LastFixed ρ H s l b.1 j → ∀ a : (ρ.chronicle H).Ev, a.1 = j → (∃ m, traitAt ρ H a = some m ∧ m.Fixes l) → (ρ.graph H rf mo).HB a b

/-- **The condition on the effects, reduced to the pairs of distinct contexts** (B7.28–30; S2 C44–C46): within one context the order of the events gives it. -/
theorem effect_handoff {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}
    (hcross : ∀ (a b : (ρ.chronicle H).Ev) (l v : Nat), traitAt ρ H b = some (.read l v) → LastFixed ρ H s l b.1 a.1 → (∃ m, traitAt ρ H a = some m ∧ m.Fixes l) → (ρ.graph H rf mo).ctx a ≠ (ρ.graph H rf mo).ctx b → (ρ.graph H rf mo).HB a b) : EffectHandoff ρ H s rf mo := by
  rintro b l v j hb hj a rfl ha
  by_cases hc : (ρ.graph H rf mo).ctx a = (ρ.graph H rf mo).ctx b
  · exact .single (.inl ⟨hc, .inl hj.before⟩)
  · exact hcross a b l v hb hj ha hc

/-- **An ordinary read observes the content of the state, which is that of its source** (B1.4.6–8; B7.28–30): the read of an O9, and that of a transfer, have the value that the state holds on an ordinary leaf. -/
theorem read_content (h : Unfolding H s) (hadm : ∀ i c d o st', Operates H s i c d o st' → ∃ m, Adm m d (s i) o) {b : (ρ.chronicle H).Ev} {l v x : Nat} (hb : traitAt ρ H b = some (.read l v)) (ho : Ordinary Θ l) (hv : (s b.1).V l = some x) : x = v := by
  rcases (trait_cases h hb).2 with ⟨c, d, u, -, ht⟩ | ⟨c, d, o, st', w, hx, hs, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩
  · obtain ⟨y, o, e, -⟩ := ρ.loads _ _ _ _ ht; cases e
  · have hm := List.mem_of_getElem? ht
    obtain ⟨m, ha⟩ := hadm _ _ _ _ _ hx
    have copy : ∀ {P src dst}, Trait.read l v ∈ copies P (d.conveyed (s b.1) o) src dst → x = v := fun hm => by
      obtain ⟨y, -, hm⟩ := List.mem_flatMap.1 hm
      split at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with e | e
        · cases e; rw [conveyed_some hv]; rfl
        · cases e
      · cases hm
    have of_ : ∀ {ls : List Trait}, Trait.read l v ∈ (Beat.of ls).all → Trait.read l v ∈ ls := fun h => (Beat.of_mem h).resolve_right nofun
    have none_ : ∀ {ls : List Trait}, (∀ y ∈ ls, ∀ l v, y ≠ .read l v) → Trait.read l v ∉ ls := fun h hm => h _ hm l v rfl
    cases d with
    | readV a p | follow a p _ =>
      cases o with
      | content vs =>
        obtain ⟨y, hy, e⟩ := List.mem_map.1 (of_ (Beat.mem_on.1 hm))
        cases e
        rw [(ha.2 l hy).1 ho, hv]; rfl
      | _ => exact absurd hm (none_ fun y hy => by cases List.mem_singleton.1 hy; nofun)
    | transfer a src a' dst => exact copy (of_ ((Realization.transfer_mem hm).resolve_right nofun))
    | launch ps sh vs =>
      rcases List.mem_append.1 ((Realization.launch_mem hm).resolve_right nofun) with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · obtain ⟨y, -, e⟩ := List.mem_map.1 hm; cases e
        · obtain ⟨u, -, hm⟩ := List.mem_flatMap.1 hm; exact copy hm
      · cases List.mem_singleton.1 hm
    | write a p vs => obtain ⟨y, -, e⟩ := List.mem_map.1 (of_ (Beat.mem_on.1 hm)); cases e
    | store a p ord vs =>
      exfalso
      rcases List.mem_append.1 (of_ hm) with hm | hm <;> · obtain ⟨y, -, e⟩ := List.mem_map.1 hm; unfold stores at e; split at e <;> cases e
    | endV | free | exit | bootExit =>
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨y, -, e⟩ := List.mem_map.1 hm; cases e
      · cases List.mem_singleton.1 hm
    | alloc | enter | bootEnter =>
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨y, -, e⟩ := List.mem_map.1 hm; cases e
      · cases List.mem_singleton.1 hm
    | finish =>
      rcases List.mem_append.1 (show Trait.read l v ∈ shuts _ _ ++ [.loss, .role (.complete c)] from hm) with hm | hm
      · obtain ⟨y, -, e⟩ := List.mem_map.1 hm; cases e
      · simp at hm
    | observe | rmw =>
      exfalso
      cases o with
      | val u => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases List.mem_singleton.1 hm
      | _ => cases List.mem_singleton.1 hm
    | cas =>
      exfalso
      cases o with
      | cas u b => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> · cases b <;> cases List.mem_singleton.1 hm
      | _ => cases List.mem_singleton.1 hm
    | mutex op =>
      exfalso
      cases op <;> · unfold Realization.beat at hm; dsimp only at hm; split at hm <;> simp [Beat.all] at hm
    | install => rcases Realization.install_mem.1 hm with h | h <;> cases h
    | _ => cases List.mem_singleton.1 hm
  · cases e
  · cases e

end

end Ern.ControlFlow
