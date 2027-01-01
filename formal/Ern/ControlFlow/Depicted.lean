import Ern.ControlFlow.Lifespan

/-!
# The link with the inherited correspondence (B7.23–25; B8.3; S2 C26–C28, C32)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.23–25 and B8.3. The inherited correspondence of Spec 2 gives one event to each step of a labelled run, and the two markers of each context. The events of the phases are finer: this is the projection.

* `public_label`: an operation has one public label at most, of its own context, and which operations have a label of the lifecycle;
* `publics`: the public steps of the first entries of a history, in their order; `publics_run`: they are a run of the inherited rules, encapsulated, through the states of the history;
* `Depicts`: the data of the inherited correspondence: the main event of each public step, the first event of each created context and the completion of each context that ends;
* `depicted`: on a finite history these data exist and satisfy K1–K4, in both directions, for any `rf` and `mo`; `Unfolding.cut` and `publics_grow`: each history, finite or infinite, gives its finite prefixes, one within the other.

The accesses that are not the main event of their step, the attempts, the births and the ends belong to no step of this projection: they are in the graph only (B8.3).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-- The label of the creation of a context (S2 C4, C5). -/
def Label.Launches (l : Label) : Prop := (∃ c' ps ls, l = .spawn c' ps ls) ∨ ∃ c' ps ls vs, l = .spawnVal c' ps ls vs

section
variable {st : Shared} {c : Nat} {d : Demand Θ} {o : Obs}

/-- **The public label of an operation** (B1.1.8–9; B7.23–25): one at most, requested by the context that acts. It is the creation of a context, a C7 or a C8 exactly when the operation is. -/
theorem public_label {l : Label} (h : l ∈ labels st c d o) : labels st c d o = [l] ∧ l.requester = c ∧
    (Label.Launches l → ∃ ps s vs, d = .launch ps s vs) ∧ (∀ c' e, l = .join c' e → d = .join e) ∧ (∀ c', l = .terminate c' → d = .finish) := by
  have one : ∀ {l' : Label}, labels st c d o = [l'] → l'.requester = c → (Label.Launches l' → ∃ ps s vs, d = .launch ps s vs) → (∀ c' e, l' = .join c' e → d = .join e) → (∀ c', l' = .terminate c' → d = .finish) → labels st c d o = [l] ∧ l.requester = c ∧
      (Label.Launches l → ∃ ps s vs, d = .launch ps s vs) ∧ (∀ c' e, l = .join c' e → d = .join e) ∧ (∀ c', l = .terminate c' → d = .finish) := fun h₁ h₂ h₃ h₄ h₅ => by
    rw [h₁] at h; cases List.mem_singleton.1 h; exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  have opt : ∀ {x : Option Nat} {f : Nat → Label}, labels st c d o = x.toList.map f → (∀ i, (f i).requester = c ∧ ¬ Label.Launches (f i) ∧ (∀ c' e, f i ≠ .join c' e) ∧ ∀ c', f i ≠ .terminate c') → labels st c d o = [l] ∧ l.requester = c ∧
      (Label.Launches l → ∃ ps s vs, d = .launch ps s vs) ∧ (∀ c' e, l = .join c' e → d = .join e) ∧ (∀ c', l = .terminate c' → d = .finish) := fun {x f} h₁ hf => by
    cases x with
    | none => rw [h₁] at h; cases h
    | some i => exact one h₁ (hf i).1 (fun h => absurd h (hf i).2.1) (fun _ _ h => absurd h ((hf i).2.2.1 _ _)) fun _ h => absurd h ((hf i).2.2.2 _)
  have nl : ∀ {l' : Label}, (∀ c' ps ls, l' ≠ .spawn c' ps ls) → (∀ c' ps ls vs, l' ≠ .spawnVal c' ps ls vs) → ¬ Label.Launches l' := fun h₁ h₂ h => by
    rcases h with ⟨_, _, _, h⟩ | ⟨_, _, _, _, h⟩
    · exact h₁ _ _ _ h
    · exact h₂ _ _ _ _ h
  cases d with
  | value | pure => cases h
  | launch ps s vs =>
    refine one (l' := launchLabel c ps (s.at st.S.P.length) (boards st.S vs)) rfl ?_ (fun _ => ⟨_, _, _, rfl⟩) ?_ ?_
    all_goals cases hb : boards st.S vs <;> simp [launchLabel, Label.requester]
  | finish => exact one rfl rfl (fun h => absurd h (nl nofun nofun)) nofun fun _ _ => rfl
  | join e => exact one rfl rfl (fun h => absurd h (nl nofun nofun)) (fun _ _ h => by cases h; rfl) nofun
  | observe a p ord => cases o <;> first | exact opt rfl fun i => ⟨rfl, nl nofun nofun, nofun, nofun⟩ | cases h
  | cas a p sc fl q e n => cases o <;> first | exact opt rfl fun i => ⟨rfl, nl nofun nofun, nofun, nofun⟩ | cases h
  | rmw a p ord f args => cases o <;> first | exact one rfl rfl (fun h => absurd h (nl nofun nofun)) nofun nofun | cases h
  | mutex op => cases op <;> exact opt rfl fun i => ⟨rfl, nl nofun nofun, nofun, nofun⟩
  | _ => exact one rfl rfl (fun h => absurd h (nl nofun nofun)) nofun nofun

end

/-! ## The public steps of a history -/

/-- The public step of an entry, if it has one. -/
def publicAt (H : Nat → Option (Happening Θ)) (i : Nat) : List (Nat × Label) := match H i with
  | some (.done c d o st _) => (labels st c d o).map (i, ·)
  | _ => []

/-- **The public steps of the first `N` entries** (B1.1.8–9), in their order. -/
def publics (H : Nat → Option (Happening Θ)) (N : Nat) : List (Nat × Label) := (List.range N).flatMap (publicAt H)

/-- The first `N` entries of a history. -/
def cut (H : Nat → Option (Happening Θ)) (N : Nat) : Nat → Option (Happening Θ) := fun i => if i < N then H i else none

/-- The state in which the `k`-th public step is taken; the last one after them. -/
def publicState (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (N k : Nat) : SC × SyncReg × ArenaReg := (((publics H N)[k]?).elim (s N) fun p => s p.1).kern

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {N : Nat}

theorem publicAt_mem {i : Nat} {p : Nat × Label} (h : p ∈ publicAt H i) : p.1 = i ∧ ∃ c d o st st', H i = some (.done c d o st st') ∧ p.2 ∈ labels st c d o := by
  unfold publicAt at h
  split at h
  · rename_i c d o st st' hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 h
    exact ⟨rfl, c, d, o, st, st', hx, hl⟩
  · cases h

theorem publics_mem {p : Nat × Label} : p ∈ publics H N ↔ p.1 < N ∧ p ∈ publicAt H p.1 := by
  unfold publics
  rw [List.mem_flatMap]
  exact ⟨fun ⟨i, hi, hp⟩ => by obtain rfl := (publicAt_mem hp).1; exact ⟨List.mem_range.1 hi, hp⟩, fun ⟨h, hp⟩ => ⟨p.1, List.mem_range.2 h, hp⟩⟩

theorem publicAt_length (i : Nat) : publicAt H i = [] ∨ ∃ l, publicAt H i = [(i, l)] := by
  cases h : publicAt H i with
  | nil => exact .inl rfl
  | cons p r =>
    right
    have hp : p ∈ publicAt H i := by rw [h]; exact .head _
    obtain ⟨hi, c, d, o, st, st', hx, hl⟩ := publicAt_mem hp
    refine ⟨p.2, ?_⟩
    rw [← h]; unfold publicAt; rw [hx]
    show (labels st c d o).map (i, ·) = _
    rw [(public_label hl).1]; rfl

/-- The public steps follow the order of the entries. -/
theorem publics_sorted : (publics H N).Pairwise fun a b => a.1 < b.1 := by
  unfold publics
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => ?_, List.pairwise_lt_range.imp fun {i j} hij a ha b hb => ?_⟩
  · rcases publicAt_length (H := H) i with h | ⟨l, h⟩ <;> rw [h]
    · exact .nil
    · exact List.pairwise_singleton _ _
  · rw [(publicAt_mem ha).1, (publicAt_mem hb).1]; exact hij

theorem publics_lt {i j : Nat} (hi : i < (publics H N).length) (hj : j < (publics H N).length) : (publics H N)[i].1 < (publics H N)[j].1 ↔ i < j := by
  have h := List.pairwise_iff_getElem.1 (publics_sorted (H := H) (N := N))
  refine ⟨fun hlt => Nat.lt_of_not_le fun hle => ?_, h i j hi hj⟩
  rcases Nat.lt_or_eq_of_le hle with hlt' | rfl
  · exact Nat.lt_asymm hlt (h j i hj hi hlt')
  · exact Nat.lt_irrefl _ hlt

/-- **The projections of the prefixes are within one another** (B7.23–25): the public steps of more entries extend those of fewer. -/
theorem publics_grow {M : Nat} (h : N ≤ M) : publics H N <+: publics H M := by
  induction h with
  | refl => exact List.prefix_refl _
  | @step M _ ih => exact ih.trans ⟨publicAt H M, by unfold publics; rw [List.range_succ, List.flatMap_append]; simp⟩

theorem publics_cut {M : Nat} (h : N ≤ M) : publics (cut H M) N = publics H N := by
  have : ∀ l : List Nat, (∀ i ∈ l, i < M) → l.flatMap (publicAt (cut H M)) = l.flatMap (publicAt H) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons a l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih fun i hi => hl i (.tail _ hi)]
      congr 1
      unfold publicAt cut; rw [ite_eq_left (hl a (.head _))]
  exact this _ fun i hi => Nat.lt_of_lt_of_le (List.mem_range.1 hi) h

/-- **A finite prefix of a history is a history** (B7.23–25), finite or infinite as the whole may be. -/
theorem Unfolding.cut (h : Unfolding H s) (N : Nat) : Unfolding (cut H N) fun i => s (min i N) := by
  have hc : ∀ {i x}, Ern.ControlFlow.cut H N i = some x → i < N ∧ H i = some x := fun {i x} hx => by
    unfold Ern.ControlFlow.cut at hx; split at hx
    · exact ⟨‹_›, hx⟩
    · cases hx
  refine ⟨by simpa using h.kernel, h.disjoint, fun i c d o st st' hx => ?_, fun i c d v st hx => ?_, fun i c d o st st' n hx => ?_, fun i hx => ?_, fun i ws st hx => ?_⟩
  · obtain ⟨hi, hx⟩ := hc hx
    show st = s (min i N) ∧ st' = s (min (i + 1) N) ∧ _
    rw [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi]; exact h.done _ _ _ _ _ _ hx
  · obtain ⟨hi, hx⟩ := hc hx
    show st = s (min i N) ∧ s (min (i + 1) N) = s (min i N) ∧ _
    rw [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi]; exact h.tried _ _ _ _ _ hx
  · obtain ⟨hi, hx⟩ := hc hx
    show st = s (min i N) ∧ s (min (i + 1) N) = s (min i N) ∧ _
    rw [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi]
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.begun _ _ _ _ _ _ _ hx
    refine ⟨h₁, h₂, h₃, h₄, fun j hj => ?_⟩
    unfold Ern.ControlFlow.cut
    split
    · exact h₅ j hj
    · rfl
  · show s (min (i + 1) N) = s (min i N)
    by_cases hi : i < N
    · rw [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi]
      exact h.idle i (by unfold Ern.ControlFlow.cut at hx; rwa [ite_eq_left hi] at hx)
    · rw [Nat.min_eq_right (Nat.le_of_not_lt hi), Nat.min_eq_right (by omega)]
  · obtain ⟨hi, hx⟩ := hc hx
    show i = 0 ∧ st = s (min i N) ∧ s (min (i + 1) N) = s (min i N) ∧ (∃ statics, (s (min i N)).S = _) ∧ (∀ w ∈ ws, w.1 < (s (min i N)).S.P.length) ∧ _
    rw [Nat.min_eq_left (Nat.le_of_lt hi), Nat.min_eq_left hi]; exact h.initial _ _ _ hx

/-- Entries without public step keep the kernel and the registries (B1.1.8–9). -/
theorem kern_still (h : Unfolding H s) {i j : Nat} (hij : i ≤ j) (hq : ∀ m, i ≤ m → m < j → publicAt H m = []) : (s j).kern = (s i).kern := by
  induction hij with
  | refl => rfl
  | @step j hij ih =>
    rw [← ih fun m h₁ h₂ => hq m h₁ (Nat.lt_succ_of_lt h₂)]
    rcases h.step j with ⟨c, d, o, w, hx, hs⟩ | ⟨e, -⟩
    · have hl : labels (s j) c d o = [] := by
        have := hq j hij (Nat.lt_succ_self _)
        unfold publicAt at this; rw [hx] at this
        exact List.map_eq_nil_iff.1 this
      have ht := succ_trace hs
      rw [hl] at ht
      have same : ∀ {a b}, EncapsulatedTrace Θ.pm Θ.ks Θ.L a [] b → b = a := fun h => by cases h; rfl
      exact same ht
    · rw [e]

theorem publicState_at {k : Nat} (hk : k < (publics H N).length) : publicState H s N k = (s (publics H N)[k].1).kern := by
  unfold publicState; rw [List.getElem?_eq_getElem hk]; rfl

/-- A public step: its entry, its operation and its label. -/
theorem publics_at (h : Unfolding H s) {k : Nat} (hk : k < (publics H N).length) : ∃ c d o w, (publics H N)[k].1 < N ∧ H (publics H N)[k].1 = some (.done c d o (s (publics H N)[k].1) (s ((publics H N)[k].1 + 1))) ∧
    Succ c d (s (publics H N)[k].1) o w (s ((publics H N)[k].1 + 1)) ∧ (publics H N)[k].2 ∈ labels (s (publics H N)[k].1) c d o := by
  obtain ⟨hN, hp⟩ := publics_mem.1 (List.getElem_mem hk)
  obtain ⟨-, c, d, o, st, st', hx, hl⟩ := publicAt_mem hp
  obtain ⟨rfl, rfl, -, w, hs⟩ := h.done _ _ _ _ _ _ hx
  exact ⟨c, d, o, w, hN, hx, hs, hl⟩

theorem publics_index {i : Nat} {l : Label} {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : i < N) (hx : H i = some (.done c d o st st')) (hl : l ∈ labels st c d o) : ∃ k, ∃ hk : k < (publics H N).length, (publics H N)[k] = (i, l) := by
  have : (i, l) ∈ publics H N := publics_mem.2 ⟨hi, by show (i, l) ∈ publicAt H i; unfold publicAt; rw [hx]; exact List.mem_map.2 ⟨l, hl, rfl⟩⟩
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem this
  exact ⟨k, hk, e⟩

/-- The state after a public step is that of the next one: nothing public is between two that follow each other. -/
theorem publicState_next (h : Unfolding H s) {k : Nat} (hk : k < (publics H N).length) : publicState H s N (k + 1) = (s ((publics H N)[k].1 + 1)).kern := by
  have hN := (publics_mem.1 (List.getElem_mem hk)).1
  -- no public step between two that follow each other
  have none_of : ∀ j, (publics H N)[k].1 + 1 ≤ j → j ≤ N → (∀ hk' : k + 1 < (publics H N).length, j ≤ (publics H N)[k + 1].1) → (s j).kern = (s ((publics H N)[k].1 + 1)).kern := fun j h₁ h₂ h₃ => by
    refine kern_still h h₁ fun m hm₁ hm₂ => ?_
    rcases publicAt_length (H := H) m with e | ⟨l, e⟩
    · exact e
    exfalso
    have : (m, l) ∈ publics H N := publics_mem.2 ⟨Nat.lt_of_lt_of_le hm₂ h₂, by show (m, l) ∈ publicAt H m; rw [e]; exact .head _⟩
    obtain ⟨q, hq, e'⟩ := List.getElem_of_mem this
    have hkq : k < q := (publics_lt hk hq).1 (by rw [e']; exact hm₁)
    have hk' : k + 1 < (publics H N).length := Nat.lt_of_le_of_lt hkq hq
    have h₄ := h₃ hk'
    have h₅ : (publics H N)[q].1 = m := by rw [e']
    rcases Nat.lt_or_eq_of_le (show k + 1 ≤ q from hkq) with h₆ | h₆
    · have := (publics_lt hk' hq).2 h₆; omega
    · subst h₆; omega
  unfold publicState
  by_cases hk' : k + 1 < (publics H N).length
  · rw [List.getElem?_eq_getElem hk']
    exact none_of _ ((publics_lt hk hk').2 (Nat.lt_succ_self _)) (Nat.le_of_lt (publics_mem.1 (List.getElem_mem hk')).1) fun _ => Nat.le_refl _
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk')]
    exact none_of N hN (Nat.le_refl _) fun h' => absurd h' hk'

/-- **The projection is a run of the inherited rules, encapsulated** (B1.1.8–9; B7.23–25; S2 C22, C51.1): each public step goes from its state to that of the next one. -/
theorem publics_run (h : Unfolding H s) : EncapRun Θ.pm Θ.ks Θ.L (publicState H s N) ((publics H N).map (·.2)) := by
  intro k hk
  have hk : k < (publics H N).length := by simpa using hk
  obtain ⟨c, d, o, w, hN, hx, hs, hl⟩ := publics_at h hk
  have ht := succ_trace hs
  rw [(public_label hl).1] at ht
  rw [publicState_at hk, publicState_next h hk, List.getElem_map]
  cases ht with
  | cons he hs' hn => cases hn; exact ⟨he, hs'⟩

/-! ## The data of the inherited correspondence -/

/-- **The data of the inherited correspondence** (B7.23–25; B8.3; S2 C26–C28): the event of a public step is the main one of its operation; the markers of a context are its first event and its completion. -/
structure Depicts (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (N : Nat) (K : StepEvents (ρ.chronicle H).Ev) : Prop where
  ev : ∀ k e, K.ev k = some e ↔ ∃ p, (publics H N)[k]? = some p ∧ e.1 = p.1 ∧ ∃ c d o st st', H p.1 = some (.done c d o st st') ∧ e.2.1 = (ρ.beat c st st' d o).before.length
  start : ∀ c e, K.start c = some e ↔ ((ρ.chronicle H).bare ρ.bytes).sync? e = some (.start c)
  complete : ∀ c e, K.complete c = some e ↔ ((ρ.chronicle H).bare ρ.bytes).sync? e = some (.complete c)

/-- No public step has an initial write (B1.6; S2 C31). -/
theorem Depicts.stepped {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) {k : Nat} {e : (ρ.chronicle H).Ev} (he : K.ev k = some e) : ¬ Opening ρ H e := by
  rintro ⟨ws, st, h⟩
  obtain ⟨p, -, h₁, c, d, o, st, st', hx, -⟩ := (hK.ev k e).1 he
  rw [h₁, hx] at h; cases h

/-- The place of a lifecycle role in its operation (S2 C28): the main event for `spawn` and `join`; the event after it for `complete`. -/
theorem role_position {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {k : Nat} (hk : k < (ρ.beat c st st' d o).all.length) {r : SyncRole Nat} (hr : ((ρ.beat c st st' d o).all[k]).role? = some r) :
    k = (ρ.beat c st st' d o).before.length ∨ d = .finish ∧ k = (ρ.beat c st st' d o).before.length + 1 := by
  have main : ∀ {b : List Trait} {x : Trait} {k : Nat} (hk : k < (b ++ [x]).length), (∀ y ∈ b, y.role? = none) → ((b ++ [x])[k]).role? = some r → k = b.length := fun {b x k} hk hb h => by
    rcases Nat.lt_or_ge k b.length with hlt | hge
    · rw [List.getElem_append_left hlt, hb _ (List.getElem_mem hlt)] at h; cases h
    · simp at hk; omega
  rcases Realization.beat_role (List.getElem_mem hk) hr with ⟨-, ps, sh, vs, rfl⟩ | ⟨-, rfl⟩ | ⟨e, -, rfl⟩
  · exact .inl (main (b := opens st st' ++ (vs.flatMap fun v => copies st'.S.P ((Demand.launch ps sh vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss]) (x := .role (.spawn st.S.C.length)) hk (fun y hy => by
      by_cases hx : y = .loss
      · rw [hx]; rfl
      replace hy := (List.mem_append.1 hy).resolve_right fun h => hx (List.mem_singleton.1 h)
      rcases List.mem_append.1 hy with hy | hy
      · exact opens_role (.inl hy)
      · obtain ⟨v, -, hy⟩ := List.mem_flatMap.1 hy; exact copies_role hy) hr)
  · right
    refine ⟨rfl, ?_⟩
    have hk : k < ((shuts st st' ++ [Trait.loss]) ++ [Trait.role (.complete c)]).length := by simpa [Realization.beat, Beat.all] using hk
    have hr : (((shuts st st' ++ [Trait.loss]) ++ [Trait.role (.complete c)])[k]).role? = some r := by
      have e : (ρ.beat c st st' (.finish : Demand Θ) o).all = (shuts st st' ++ [Trait.loss]) ++ [Trait.role (.complete c)] := by simp [Realization.beat, Beat.all]
      rw [← hr]; congr 1; simp only [e]
    have := main hk (fun y hy => by
      rcases List.mem_append.1 hy with hy | hy
      · exact opens_role (.inr hy)
      · cases List.mem_singleton.1 hy; rfl) hr
    rw [this]; simp [Realization.beat]
  · exact .inl (main (b := []) (x := .role (.join e)) hk nofun hr)

/-- **Where a lifecycle role is** (S2 C28): `spawn` and then `start` in the creation, `complete` in the C7, `join` in the C8, each at its place. -/
theorem role_at (h : Unfolding H s) {e : (ρ.chronicle H).Ev} {r : SyncRole Nat} (hr : ((ρ.chronicle H).bare ρ.bytes).sync? e = some r) :
    ∃ c d o w, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) ∧ Succ c d (s e.1) o w (s (e.1 + 1)) ∧
      ((∃ ps sh vs, d = .launch ps sh vs ∧ (r = .spawn (s e.1).S.C.length ∧ e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length ∨ r = .start (s e.1).S.C.length ∧ e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length + 1)) ∨
        (d = .finish ∧ r = .complete c ∧ e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length + 1) ∨ ∃ x, d = .join x ∧ r = .join x ∧ e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length) := by
  obtain ⟨c, d, o, w, hx, hs, hcl⟩ := h.roles e _ hr
  refine ⟨c, d, o, w, hx, hs, ?_⟩
  obtain ⟨x, hx', hk, -⟩ := Realization.event e
  cases hx.symm.trans hx'
  have hrole := (Realization.event_role e _ hx hk).symm.trans hr
  rcases hcl with ⟨hlt, hcl⟩ | ⟨hge, n, hn, rfl⟩
  · have hr' : (((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all)[e.2.1]'hlt).role? = some r := by
      have hk' : e.2.1 < ((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s e.1).S).toList.map fun n => (n, Trait.role (.start n))).length := hk
      have hrole : (((ρ.beat c (s e.1) (s (e.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s e.1).S).toList.map fun n => (n, Trait.role (.start n)))[e.2.1]'hk').2.role? = some r := hrole
      rwa [List.getElem_append_left (by rw [List.length_map]; exact hlt), List.getElem_map] at hrole
    have hpos := role_position hlt hr'
    rcases hcl with ⟨rfl, ps, sh, vs, rfl⟩ | ⟨rfl, rfl⟩ | ⟨x, rfl, rfl⟩
    · exact .inl ⟨ps, sh, vs, rfl, .inl ⟨rfl, hpos.resolve_right fun h => by cases h.1⟩⟩
    · refine .inr (.inl ⟨rfl, rfl, ?_⟩)
      rcases hpos with hp | hp
      · -- the main event of a C7 is its loss
        exfalso
        have : (((ρ.beat c (s e.1) (s (e.1 + 1)) (.finish : Demand Θ) o).all)[e.2.1]'hlt) = .loss := by
          have e' : ∀ {b : List Trait} {x : Trait} {a : List Trait} {k : Nat} (hk : k < (b ++ x :: a).length), k = b.length → (b ++ x :: a)[k] = x := fun hk hb => by subst hb; simp
          exact e' (b := shuts (s e.1) (s (e.1 + 1))) hlt hp
        rw [this] at hr'; cases hr'
      · exact hp.2
    · exact .inr (.inr ⟨x, rfl, rfl, hpos.resolve_right fun h => by cases h.1⟩)
  · cases d with
    | launch ps sh vs =>
      cases hn
      refine .inl ⟨ps, sh, vs, rfl, .inr ⟨rfl, ?_⟩⟩
      have hk : e.2.1 < ((ρ.beat c (s e.1) (s (e.1 + 1)) (.launch ps sh vs) o).all.map (c, ·) ++ [((s e.1).S.C.length, Trait.role (.start (s e.1).S.C.length))]).length := hk
      have ha : (ρ.beat c (s e.1) (s (e.1 + 1)) (.launch ps sh vs : Demand Θ) o).all.length = (ρ.beat c (s e.1) (s (e.1 + 1)) (.launch ps sh vs : Demand Θ) o).before.length + 1 := by unfold Beat.all; rw [List.length_append]; rfl
      rw [List.length_append, List.length_map] at hk
      simp only [List.length_cons, List.length_nil] at hk
      omega
    | _ => cases hn

/-- **`start` and `complete` are the roles of one event for each context** (S2 C28): a context is created once, and it ends once. -/
theorem role_unique (h : Unfolding H s) {a b : (ρ.chronicle H).Ev} {r : SyncRole Nat} (ha : ((ρ.chronicle H).bare ρ.bytes).sync? a = some r) (hb : ((ρ.chronicle H).bare ρ.bytes).sync? b = some r) (hr : ∀ e, r ≠ .join e) : a = b := by
  -- the later of two entries is not one more occurrence
  have key : ∀ {a b : (ρ.chronicle H).Ev}, ((ρ.chronicle H).bare ρ.bytes).sync? a = some r → ((ρ.chronicle H).bare ρ.bytes).sync? b = some r → ¬ a.1 < b.1 := fun {a b} ha hb hlt => by
    obtain ⟨c₁, d₁, o₁, w₁, h₁, hs₁, hr₁⟩ := role_at h ha
    obtain ⟨c₂, d₂, o₂, w₂, h₂, hs₂, hr₂⟩ := role_at h hb
    have created : ∀ {ps sh vs ps' sh' vs'}, d₁ = .launch ps sh vs → d₂ = .launch ps' sh' vs' → (s a.1).S.C.length = (s b.1).S.C.length → False := fun e₁ e₂ e => by
      have h₃ := (h.lives (show a.1 + 1 ≤ b.1 from hlt)).1
      rw [succ_created hs₁, e₁] at h₃
      simp [Demand.Creates] at h₃; omega
    rcases hr₁ with ⟨ps, sh, vs, e₁, hr₁⟩ | ⟨e₁, rfl, -⟩ | ⟨x, -, e, -⟩
    · rcases hr₂ with ⟨ps', sh', vs', e₂, hr₂⟩ | ⟨-, e, -⟩ | ⟨x, -, e, -⟩
      · rcases hr₁ with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hr₂ with ⟨e, -⟩ | ⟨e, -⟩ <;> first | cases e; done | exact created e₁ e₂ (by injection e)
      · rcases hr₁ with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e] at e' <;> cases e'
      · exact hr x e
    · rcases hr₂ with ⟨_, _, _, -, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨e₂, e, -⟩ | ⟨x, -, e, -⟩
      · cases e
      · cases e
      · cases e; subst e₁; subst e₂
        have hl := (h.lives (show a.1 + 1 ≤ b.1 from hlt)).2 _ (finish_effect (h.kernels a.1) hs₁).2.2.1
        obtain ⟨-, ⟨f, p, hf, -⟩, -⟩ := finish_effect (h.kernels b.1) hs₂
        exact not_live_of_done hl (SC.live_of_stk (by rw [hf]; nofun))
      · cases e
    · exact hr x e
  have heq : a.1 = b.1 := Nat.le_antisymm (Nat.le_of_not_lt (key hb ha)) (Nat.le_of_not_lt (key ha hb))
  refine ev_ext heq ?_
  obtain ⟨c₁, d₁, o₁, w₁, h₁, hs₁, hr₁⟩ := role_at h ha
  obtain ⟨c₂, d₂, o₂, w₂, h₂, hs₂, hr₂⟩ := role_at h hb
  obtain ⟨ka, hka⟩ : ∃ k, k = a.2.1 := ⟨_, rfl⟩
  obtain ⟨kb, hkb⟩ : ∃ k, k = b.2.1 := ⟨_, rfl⟩
  rw [← hka] at hr₁ ⊢
  rw [← hkb] at hr₂ ⊢
  rw [← heq] at h₂ hr₂
  cases h₁.symm.trans h₂
  rcases hr₁ with ⟨ps, sh, vs, rfl, hr₁⟩ | ⟨rfl, rfl, e₁⟩ | ⟨x, -, e, -⟩
  · rcases hr₂ with ⟨_, _, _, -, hr₂⟩ | ⟨e, -⟩ | ⟨x, -, e, -⟩
    · rcases hr₁ with ⟨rfl, e₁⟩ | ⟨rfl, e₁⟩ <;> rcases hr₂ with ⟨e, e₂⟩ | ⟨e, e₂⟩ <;> first | exact e₁.trans e₂.symm | cases e
    · cases e
    · exact absurd e (hr x)
  · rcases hr₂ with ⟨_, _, _, e, -⟩ | ⟨-, -, e₂⟩ | ⟨x, -, e, -⟩
    · cases e
    · exact e₁.trans e₂.symm
    · cases e
  · exact absurd e (hr x)

/-- The main event of an operation: it is there, it is one of the context that acts, and it has the role of its operation. -/
theorem main_event {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {e : (ρ.chronicle H).Ev} {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hx : H e.1 = some (.done c d o st st')) (hp : e.2.1 = (ρ.beat c st st' d o).before.length) :
    (ρ.graph H rf mo).ctx e = c ∧ (ρ.graph H rf mo).sync? e = (ρ.beat c st st' d o).main.role? := by
  have hall : (ρ.beat c st st' d o).before.length < (ρ.beat c st st' d o).all.length := by unfold Beat.all; simp
  have hlen : (ρ.events (.done c d o st st')).length = ((ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n))).length := rfl
  have hk : e.2.1 < (ρ.events (.done c d o st st')).length := by rw [hp, hlen, List.length_append, List.length_map]; omega
  have hev : (ρ.events (.done c d o st st'))[e.2.1] = (c, (ρ.beat c st st' d o).main) := by
    have : ∀ k (hk : k < ((ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n))).length), k = (ρ.beat c st st' d o).before.length → ((ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n)))[k] = (c, (ρ.beat c st st' d o).main) := fun k hk e => by
      subst e
      rw [List.getElem_append_left (by rw [List.length_map]; exact hall), List.getElem_map]
      congr 1; unfold Beat.all; simp
    exact this _ hk hp
  exact ⟨by rw [graph_ctx hx hk, hev], (Realization.event_role e _ hx hk).trans (by rw [hev])⟩

/-- **The conditions of the inherited correspondence that go from the steps to the events** (B7.23–25; B8.3; S2 C26–C28, C32, C47), for the first entries of any history, with the graph of the whole one: the context and the order of the events of the steps, and the roles of the lifecycle. -/
theorem corresponds_prefix (h : Unfolding H s) {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) {lbls : List Label} (hl : lbls = (publics H N).map (·.2)) :
    (∀ i (h : i < lbls.length) e, K.ev i = some e → (ρ.graph H rf mo).ctx e = lbls[i].requester) ∧ (∀ i j e, K.ev i = some e → K.ev j = some e → i = j) ∧
      (∀ i j (hi : i < lbls.length) (hj : j < lbls.length) a b, i < j → lbls[i].requester = lbls[j].requester → K.ev i = some a → K.ev j = some b → (ρ.graph H rf mo).po a b) ∧
      (∀ s' c, ConcurrencyModel.Creates (publicState H s N) lbls s' c → ∀ e, K.ev s' = some e → (ρ.graph H rf mo).sync? e = some (.spawn c)) ∧
      (∀ c x, K.start c = some x → (ρ.graph H rf mo).ctx x = c ∧ (ρ.graph H rf mo).sync? x = some (.start c) ∧ ∀ j (h : j < lbls.length) d, lbls[j].requester = c → K.ev j = some d → (ρ.graph H rf mo).po x d) ∧
      (∀ c x, K.complete c = some x → (ρ.graph H rf mo).ctx x = c ∧ (ρ.graph H rf mo).sync? x = some (.complete c) ∧ ∀ j (h : j < lbls.length) d, lbls[j].requester = c → K.ev j = some d → (ρ.graph H rf mo).po d x) ∧
      ∀ q (h : q < lbls.length) c d e, lbls[q] = .join c d → K.ev q = some e → (ρ.graph H rf mo).sync? e = some (.join d) := by
  subst hl
  -- the event of the `k`-th public step
  have at_ : ∀ {k e}, K.ev k = some e → ∃ hk : k < (publics H N).length, e.1 = (publics H N)[k].1 ∧ ∃ c d o w, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) ∧ Succ c d (s e.1) o w (s (e.1 + 1)) ∧ labels (s e.1) c d o = [(publics H N)[k].2] ∧ (publics H N)[k].2.requester = c ∧
      e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length ∧ (ρ.graph H rf mo).ctx e = c ∧ (ρ.graph H rf mo).sync? e = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).main.role? ∧ publicState H s N k = (s e.1).kern := fun {k e} he => by
    obtain ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev k e).1 he
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨c', d', o', w, -, hx', hs, hl⟩ := publics_at h hk
    cases hx.symm.trans hx'
    have hst := publicState_at (s := s) hk
    rw [← h₁] at hx hs hl h₂ hst
    exact ⟨hk, h₁, c, d, o, w, hx, hs, (public_label hl).1, (public_label hl).2.1, h₂, (main_event hx h₂).1, (main_event hx h₂).2, hst⟩
  have lab : ∀ {k} (hk : k < ((publics H N).map (·.2)).length), ((publics H N).map (·.2))[k] = ((publics H N)[k]'(by simpa using hk)).2 := fun hk => List.getElem_map _
  refine ⟨fun k hk e he => ?_, fun i j e hi hj => ?_, fun i j hi hj a b hij hreq ha hb => ?_, fun k n hc e he => ?_, fun c x hx => ?_, fun c x hx => ?_, fun q hq c n e hl he => ?_⟩
  · obtain ⟨_, -, c, d, o, w, -, -, -, hreq, -, hctx, -⟩ := at_ he
    rw [hctx, lab hk, hreq]
  · obtain ⟨hki, h₁, -⟩ := at_ hi
    obtain ⟨hkj, h₂, -⟩ := at_ hj
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · have := (publics_lt hki hkj).2 hlt; omega
    · exact heq
    · have := (publics_lt hkj hki).2 hgt; omega
  · obtain ⟨hki, h₁, c₁, d₁, o₁, w₁, -, -, -, r₁, -, x₁, -⟩ := at_ ha
    obtain ⟨hkj, h₂, c₂, d₂, o₂, w₂, -, -, -, r₂, -, x₂, -⟩ := at_ hb
    rw [lab hi, lab hj] at hreq
    have := (publics_lt hki hkj).2 hij
    exact ⟨x₁.trans (r₁.symm.trans (hreq.trans (r₂.trans x₂.symm))), .inl (by omega)⟩
  · obtain ⟨hk, hl, rfl⟩ := hc
    obtain ⟨hk', h₁, c, d, o, w, hx, hs, hlab, -, -, -, hrole, hst⟩ := at_ he
    rw [lab hk] at hl
    obtain ⟨ps, sh, vs, rfl⟩ := (public_label (d := d) (l := (publics H N)[k].2) (by rw [hlab]; exact .head _)).2.2.1 hl
    rw [hrole, hst]; rfl
  · have hx := (hK.start c x).1 hx
    obtain ⟨c', d, o, w, hx', hs, ⟨ps, sh, vs, rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨-, e, -⟩ | ⟨_, -, e, -⟩⟩ := role_at h hx <;> cases e
    obtain ⟨p, q, hp, hq, hcp, hcq, hrp, hrq, -, -, hlater⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) h hx' rfl
    have hxq : x = q := role_unique h hx hrq nofun
    subst hxq
    refine ⟨hcq, hrq, fun j hj d' hreq hd' => ?_⟩
    obtain ⟨hk, h₁, c₁, d₁, o₁, w₁, hx₁, hs₁, hlab, r₁, hp₁, x₁, hr₁, -⟩ := at_ hd'
    rw [lab hj, r₁] at hreq
    rcases hlater d' (by rw [x₁, hreq]) with rfl | hpo
    · exfalso
      cases hx'.symm.trans hx₁
      rw [hrq] at hr₁; cases hr₁
    · exact hpo
  · have hx := (hK.complete c x).1 hx
    obtain ⟨c', d, o, w, hx', hs, ⟨ps, sh, vs, rfl, ⟨e, -⟩ | ⟨e, -⟩⟩ | ⟨rfl, e, hpx⟩ | ⟨_, -, e, -⟩⟩ := role_at h hx <;> cases e
    obtain ⟨p, hp, hcp, hrp, hlast⟩ := completed_last (rf := rf) (mo := mo) (ρ := ρ) h hx'
    have hxp : x = p := role_unique h hx hrp nofun
    subst hxp
    refine ⟨hcp, hrp, fun j hj d' hreq hd' => ?_⟩
    obtain ⟨hk, h₁, c₁, d₁, o₁, w₁, hx₁, hs₁, hlab, r₁, hp₁, x₁, hr₁, -⟩ := at_ hd'
    rw [lab hj, r₁] at hreq
    rcases hlast d' (by rw [x₁, hreq]) with rfl | hpo
    · exfalso
      cases hx'.symm.trans hx₁
      omega
    · exact hpo
  · obtain ⟨hk, h₁, c₁, d₁, o₁, w₁, hx₁, hs₁, hlab, r₁, hp₁, x₁, hr₁, -⟩ := at_ he
    rw [lab hq] at hl
    obtain rfl := (public_label (d := d₁) (l := (publics H N)[q].2) (by rw [hlab]; exact .head _)).2.2.2.1 c n hl
    exact hr₁

/-- **The projection of a finite history satisfies the inherited correspondence** (B7.23–25; B8.3; S2 C26–C28, C32, C47): K1–K4 in both directions, for the run of its public steps and for any `rf` and `mo`. -/
theorem corresponds (h : Unfolding H s) (hfin : ∀ i, N ≤ i → H i = none) {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) :
    Corresponds (ρ.graph H rf mo) (publicState H s N) ((publics H N).map (·.2)) K := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := corresponds_prefix h hK rf mo rfl
  have lab : ∀ {k} (hk : k < ((publics H N).map (·.2)).length), ((publics H N).map (·.2))[k] = ((publics H N)[k]'(by simpa using hk)).2 := fun hk => List.getElem_map _
  -- the event of a public step of an entry
  have of_ : ∀ {e : (ρ.chronicle H).Ev} {c d o} {l : Label}, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) → l ∈ labels (s e.1) c d o → e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length → ∃ k, ∃ hk : k < (publics H N).length, (publics H N)[k] = (e.1, l) ∧ K.ev k = some e := fun {e c d o l} hx hl hp => by
    have hN : e.1 < N := Nat.lt_of_not_le fun hle => by rw [hfin _ hle] at hx; cases hx
    obtain ⟨k, hk, e'⟩ := publics_index hN hx hl
    exact ⟨k, hk, e', (hK.ev k e).2 ⟨_, List.getElem?_eq_getElem hk, by rw [e'], c, d, o, _, _, by rw [e']; exact hx, hp⟩⟩
  have launchOf : ∀ {st : Shared} {c ps sh vs o}, Label.Launches (launchLabel c ps (sh.at st.S.P.length) (boards st.S vs)) ∧ launchLabel c ps (sh.at st.S.P.length) (boards st.S vs) ∈ labels st c (.launch ps sh vs : Demand Θ) o := fun {st c ps sh vs o} =>
    ⟨by cases boards st.S vs with
      | nil => exact .inl ⟨_, _, _, rfl⟩
      | cons => exact .inr ⟨_, _, _, _, rfl⟩, .head _⟩
  -- a creation that a role shows
  have creation : ∀ {e : (ρ.chronicle H).Ev} {c n ps sh vs o}, H e.1 = some (.done c (.launch ps sh vs) o (s e.1) (s (e.1 + 1))) → n = (s e.1).S.C.length → ∃ k, ConcurrencyModel.Creates (publicState H s N) ((publics H N).map (·.2)) k n ∧ (e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) (.launch ps sh vs) o).before.length → K.ev k = some e) := fun {e c n ps sh vs o} hx hn => by
    have hN : e.1 < N := Nat.lt_of_not_le fun hle => by rw [hfin _ hle] at hx; cases hx
    have hL := launchOf (st := s e.1) (c := c) (ps := ps) (sh := sh) (vs := vs) (o := o)
    obtain ⟨k, hk, e'⟩ := publics_index hN hx hL.2
    refine ⟨k, ⟨by simpa using hk, by rw [lab (by simpa using hk)]; rw [e']; exact hL.1, ?_⟩, fun hp => (hK.ev k e).2 ⟨_, List.getElem?_eq_getElem hk, by rw [e'], c, _, o, _, _, by rw [e']; exact hx, hp⟩⟩
    rw [publicState_at hk, e']; exact hn
  refine ⟨g₁, g₂, g₃, g₄, g₅, g₆, g₇, fun e n hr => ?_, fun e n hr => ?_, fun e n hr => ?_, fun e n hr => ?_⟩
  · obtain ⟨c', d, o, w, hx', hs, ⟨ps, sh, vs, rfl, ⟨e', hp⟩ | ⟨e', -⟩⟩ | ⟨-, e', -⟩ | ⟨_, -, e', -⟩⟩ := role_at h hr <;> cases e'
    obtain ⟨k, hc, hev⟩ := creation hx' rfl
    exact ⟨k, hc, hev hp⟩
  · refine ⟨(hK.start n e).2 hr, ?_⟩
    obtain ⟨c', d, o, w, hx', hs, ⟨ps, sh, vs, rfl, ⟨e', hp⟩ | ⟨e', -⟩⟩ | ⟨-, e', -⟩ | ⟨_, -, e', -⟩⟩ := role_at h hr <;> cases e'
    obtain ⟨k, hc, -⟩ := creation hx' rfl
    exact ⟨k, hc⟩
  · refine ⟨(hK.complete n e).2 hr, ?_⟩
    obtain ⟨c', d, o, w, hx', hs, ⟨ps, sh, vs, rfl, ⟨e', hp⟩ | ⟨e', -⟩⟩ | ⟨rfl, e', -⟩ | ⟨_, -, e', -⟩⟩ := role_at h hr <;> cases e'
    have hN : e.1 < N := Nat.lt_of_not_le fun hle => by rw [hfin _ hle] at hx'; cases hx'
    obtain ⟨k, hk, e'⟩ := publics_index (l := .terminate n) hN hx' (.head _)
    exact ⟨k, by simpa using hk, by rw [lab (by simpa using hk)]; rw [e']⟩
  · obtain ⟨c', d, o, w, hx', hs, ⟨ps, sh, vs, rfl, ⟨e', hp⟩ | ⟨e', -⟩⟩ | ⟨-, e', -⟩ | ⟨_, rfl, e', hp⟩⟩ := role_at h hr <;> cases e'
    obtain ⟨k, hk, e', hev⟩ := of_ (l := .join c' n) hx' (.head _) hp
    exact ⟨k, by simpa using hk, c', by rw [lab (by simpa using hk)]; rw [e'], hev⟩

/-- **The data of the correspondence exist** (B7.23–25; S2 C26–C28) for the first entries of each history: the main event of each public step, and the markers, which are one event for each context. -/
theorem depicted (h : Unfolding H s) (ρ : Realization Θ) (N : Nat) : ∃ K, Depicts ρ H N K := by
  have one : ∀ {A : Type} (P : A → Prop), (∀ a b, P a → P b → a = b) → ∃ o : Option A, ∀ a, o = some a ↔ P a := fun P hP => by
    by_cases hex : ∃ a, P a
    · obtain ⟨a, ha⟩ := hex
      exact ⟨some a, fun b => ⟨fun e => by cases e; exact ha, fun hb => congrArg some (hP a b ha hb)⟩⟩
    · exact ⟨none, fun a => ⟨nofun, fun ha => absurd ⟨a, ha⟩ hex⟩⟩
  let P : Nat → (ρ.chronicle H).Ev → Prop := fun k e => ∃ p, (publics H N)[k]? = some p ∧ e.1 = p.1 ∧ ∃ c d o st st', H p.1 = some (.done c d o st st') ∧ e.2.1 = (ρ.beat c st st' d o).before.length
  have hP : ∀ k a b, P k a → P k b → a = b := by
    rintro k a b ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ ⟨p', hp', h₁', c', d', o', st₁, st₁', hx', h₂'⟩
    cases hp.symm.trans hp'; cases hx.symm.trans hx'
    exact ev_ext (h₁.trans h₁'.symm) (h₂.trans h₂'.symm)
  have hev := fun k => one (P k) (hP k)
  have hst := fun c => one (fun e : (ρ.chronicle H).Ev => ((ρ.chronicle H).bare ρ.bytes).sync? e = some (.start c)) fun a b ha hb => role_unique h ha hb nofun
  have hco := fun c => one (fun e : (ρ.chronicle H).Ev => ((ρ.chronicle H).bare ρ.bytes).sync? e = some (.complete c)) fun a b ha hb => role_unique h ha hb nofun
  exact ⟨⟨fun k => (hev k).choose, fun c => (hst c).choose, fun c => (hco c).choose⟩, fun k => (hev k).choose_spec, fun c => (hst c).choose_spec, fun c => (hco c).choose_spec⟩

/-- Each public step has its event in the projection (S2 C27; the presence that Q4 asks). -/
theorem Depicts.present (h : Unfolding H s) {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) {k : Nat} (hk : k < (publics H N).length) : ∃ e, K.ev k = some e := by
  obtain ⟨c, d, o, w, hN, hx, hs, hl⟩ := publics_at h hk
  have hlen : (ρ.beat c (s (publics H N)[k].1) (s ((publics H N)[k].1 + 1)) d o).before.length < (ρ.events (.done c d o (s (publics H N)[k].1) (s ((publics H N)[k].1 + 1)))).length := by
    show _ < ((ρ.beat c (s (publics H N)[k].1) (s ((publics H N)[k].1 + 1)) d o).all.map (c, ·) ++ _).length
    rw [List.length_append, List.length_map]; unfold Beat.all; simp; omega
  exact ⟨produced hx _ hlen, (hK.ev k _).2 ⟨_, List.getElem?_eq_getElem hk, rfl, c, d, o, _, _, hx, rfl⟩⟩

end

end Ern.ControlFlow
