import Ern.MemoryModel.Access.Lemmas

/-!
# The induction on the possessions (TS-020, TS-023)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-020 and TS-023; S1 §38 (the state is finite), §40 and §49.2–3 (the ownership chains).

* `Owns s q r`: a part of the value at `q` owns the storage `r` directly (S1 §40);
* `Depth`: the length of the chain of owners of a place, up to a frame. Each usable place has one, it is below the number of the places (`depth_lt`), and a storage is strictly deeper than the value that owns it;
* `possession_induction`: the induction on the strictly owned storages of a usable place. It says nothing of a cycle of aliases;
* `Moves`: the transfer criterion of a value with its possessions: the local conditions of each one, as a finite derivation;
* `recursive_moves`: **the conditional transfer of a recursive value** (TS-023, `Node`): if each value of the family has the local conditions, and owns only values of the family, then each usable one has the whole criterion. The copy of the owner is not assumed.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel.Access

variable {s : S3}

/-- A part of the value at `q` owns the storage `r` directly (S1 §40). -/
def Owns (s : S3) (q r : Nat) : Prop := ∃ pl o, s.P[r]? = some pl ∧ pl.owner = .place o ∧ partOf s.P o q

/-- The number of the owners between a place and a frame (S1 §40). -/
inductive Depth (s : S3) : Nat → Nat → Prop where
  | frame {q f : Nat} {pl : Place} : s.P[q]? = some pl → pl.owner = .frame f → Depth s q 0
  | place {q o n : Nat} {pl : Place} : s.P[q]? = some pl → pl.owner = .place o → Depth s o n → Depth s q (n + 1)

theorem Depth.det : ∀ {q n m : Nat}, Depth s q n → Depth s q m → n = m
  | _, _, _, .frame _ _, .frame _ _ => rfl
  | _, _, _, .frame h o, .place h' o' _ => by rw [h] at h'; cases h'; rw [o] at o'; cases o'
  | _, _, _, .place h o _, .frame h' o' => by rw [h] at h'; cases h'; rw [o] at o'; cases o'
  | _, _, _, .place h o hd, .place h' o' hd' => by rw [h] at h'; cases h'; rw [o] at o'; cases o'; rw [hd.det hd']

/-- A usable place has a finite chain of owners (S1 §40, §49.3). -/
theorem usable_depth {q : Nat} (h : s.Usable q) : ∃ n, Depth s q n := by
  induction h with
  | frame h _ o _ => exact ⟨0, .frame h o⟩
  | place h _ o _ ih => exact ih.elim fun n hn => ⟨n + 1, .place h o hn⟩

/-- At each smaller depth there is a place. -/
theorem depth_below : ∀ {q n : Nat}, Depth s q n → ∀ k ≤ n, ∃ r, r < s.P.length ∧ Depth s r k
  | q, _, .frame h o, k, hk => by obtain rfl : k = 0 := by omega
                                  exact ⟨q, lt_of_getElem? h, .frame h o⟩
  | q, n + 1, .place h o hd, k, hk => by
    by_cases he : k = n + 1
    · subst he; exact ⟨q, lt_of_getElem? h, .place h o hd⟩
    · exact depth_below hd k (by omega)

/-- **The chain is shorter than the number of the places** (S1 §38: the state is finite): two places of one chain are distinct, since their depths are. -/
theorem depth_lt {q n : Nat} (h : Depth s q n) : n < s.P.length := by
  have hex : ∀ k, ∃ r, k ≤ n → r < s.P.length ∧ Depth s r k := fun k => by
    by_cases hk : k ≤ n
    · exact (depth_below h k hk).elim fun r hr => ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h => absurd h hk⟩
  let f : Nat → Nat := fun k => Classical.choose (hex k)
  have hf : ∀ k ≤ n, f k < s.P.length ∧ Depth s (f k) k := fun k hk => Classical.choose_spec (hex k) hk
  have hn : ((List.range (n + 1)).map f).Nodup := List.pairwise_map.2 (List.nodup_range.imp_of_mem fun {a b} ha hb hab e => hab ((hf a (by have := List.mem_range.1 ha; omega)).2.det (e ▸ (hf b (by have := List.mem_range.1 hb; omega)).2)))
  have := hn.length_le_of_subset (l₂ := List.range s.P.length) fun x hx => by
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (hf k (by have := List.mem_range.1 hk; omega)).1
  simp only [List.length_map, List.length_range] at this; omega

/-- The parts of a value have its owner (S1 §49.2), so its depth. -/
theorem part_depth (hw : WF3 s) : ∀ {n q o : Nat}, partOf s.P o q → Depth s q n → Depth s o n := by
  intro n q o hp hd
  obtain ⟨po, pq, hpo, hpq, h⟩ := hw.ownerOf hp
  cases hd with
  | frame hq ho => rw [hpq] at hq; cases hq; exact .frame hpo (h.trans ho)
  | place hq ho hd => rw [hpq] at hq; cases hq; exact .place hpo (h.trans ho) hd

/-- A storage is one step deeper than the value that owns it: the descent never comes back to an owner (TS-023). -/
theorem owns_depth (hw : WF3 s) {q r n : Nat} (h : Owns s q r) (hd : Depth s q n) : Depth s r (n + 1) := by
  obtain ⟨pl, o, hpl, ho, hp⟩ := h
  exact .place hpl ho (part_depth hw hp hd)

/-- **The induction on the possessions of a usable place** (TS-023: "Descent among strict owned descendants cannot revisit an owner and reduces the number remaining"): a property that each value has if the storages that it owns directly have it. The state is finite, and the ownership chains are well founded (S1 §38, §49.3). -/
theorem possession_induction (hw : WF3 s) {C : Nat → Prop} (step : ∀ q, s.Usable q → (∀ r, Owns s q r → s.Usable r → C r) → C q) {p : Nat} (hp : s.Usable p) : C p := by
  have key : ∀ k q n, s.P.length ≤ n + k → Depth s q n → s.Usable q → C q := by
    intro k
    induction k with
    | zero => intro q n h hd; exact absurd (depth_lt hd) (by omega)
    | succ k ih => intro q n h hd hu; exact step q hu fun r ho hr => ih r (n + 1) (by omega) (owns_depth hw ho hd) hr
  obtain ⟨n, hn⟩ := usable_depth hp
  exact key s.P.length p n (by omega) hn hp

/-! ## The transfer criterion (TS-020, TS-023) -/

/-- **The transfer criterion of the value at `q` with its possessions** (TS-020: "permission for everything changing control, including carried accesses and possessions"): its local conditions `L`, and the criterion of each storage that it owns. It is a finite derivation: nothing is concluded from a cycle. -/
inductive Moves (s : S3) (L : Nat → Prop) : Nat → Prop where
  | intro {q : Nat} : L q → (∀ r, Owns s q r → s.Usable r → Moves s L r) → Moves s L q

/-- Each storage that the value owns, directly or not, has the local conditions. -/
theorem Moves.owned {L : Nat → Prop} {p : Nat} (h : Moves s L p) : L p ∧ ∀ r, OwnedIn s.P p r → s.Usable r → L r := by
  have key : ∀ r, OwnedIn s.P p r → s.Usable r → Moves s L r := by
    intro r hr
    induction hr with
    | @direct q o pl hpl ho hp => intro hu; cases h with | intro _ h => exact h q ⟨pl, o, hpl, ho, hp⟩ hu
    | @step q o pl hpl ho _ ih =>
      intro hu
      have huo : s.Usable o := by
        cases hu with
        | frame h _ ho' _ => rw [hpl] at h; cases h; rw [ho] at ho'; cases ho'
        | place h _ ho' hu => rw [hpl] at h; cases h; rw [ho] at ho'; cases ho'; exact hu
      cases ih huo with | intro _ h => exact h q ⟨pl, o, hpl, ho, huo.lt, .inl rfl⟩ hu
  refine ⟨?_, fun r hr hu => ?_⟩
  · cases h with | intro h _ => exact h
  · cases key r hr hu with | intro h _ => exact h

/-- **The conditional transfer of a recursive value** (TS-023, `Node`). `N` is the family of the values of the recursive type: each usable one has the local conditions, and each storage that it owns is again a value of the family. Then each usable one has the whole criterion, by descent in its strictly owned storages. The premises are on one
value at a time: none of them is the criterion, nor a copy of an owner. -/
theorem recursive_moves (hw : WF3 s) {L N : Nat → Prop} (hL : ∀ q, N q → s.Usable q → L q) (hN : ∀ q r, N q → Owns s q r → s.Usable r → N r) {p : Nat} (hp : s.Usable p) (h : N p) : Moves s L p :=
  possession_induction hw (C := fun q => N q → Moves s L q) (fun q hu ih hq => .intro (hL q hq hu) fun r ho hr => ih r ho hr (hN q r hq ho hr)) hp h

/-- A possession without the local conditions defeats the criterion, at any depth (TS-020, TS-023: "Compare an added field with mandatory affinity to the origin"). -/
theorem blocked_moves {L : Nat → Prop} {p r : Nat} (hr : OwnedIn s.P p r) (hu : s.Usable r) (hn : ¬ L r) : ¬ Moves s L p := fun h => hn (h.owned.2 r hr hu)

end Ern.TypeSystem
