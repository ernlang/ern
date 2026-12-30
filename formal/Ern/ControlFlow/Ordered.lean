import Ern.ControlFlow.Classed

/-!
# The order of the pairs in conflict (B7.26–30; S2 C44–C47, C51)

`specs/ERN_Control_Flow_Specification_v0.md`, B7.26–30, and `specs/ERN_Concurrency_Model_Specification_v0.md`, C44–C47, C51.2(c), (d), (f).

* `hb_launch`, `hb_complete`: the two orders that a program without lock and without synchronizing access has between contexts: from the creator, up to its creation, to the created context; from a context to what an observer of its completion does after the observation;
* `loss_step`: the loss that a pair in conflict asks for is there, before the later access, and it is a step of the earlier context (S2 C45, L1, L2);
* `handoff_ordered`, `confined_ordered`: the conditions of C51 on these pairs reduce to one edge for each of them, from that loss to the later access. This is what the protocol gives.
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
    (hedge : ∀ i j r x y b d, ConflictPair Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) i j x y → i ≤ r → r < j → ctxAt ((publics H N).map (·.2)) r = ctxAt ((publics H N).map (·.2)) i →
      ¬ IncompatModify (cap (publicState H s N (r + 1)).1 (publicState H s N (r + 1)).2.1 (ctxAt ((publics H N).map (·.2)) i) x.leaf) (usedMode Θ.ks (publicState H s N) ((publics H N).map (·.2)) j y) → K.ev r = some b → K.ev j = some d → (ρ.graph H rf mo).HB b d) :
    HandoffOrdered Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := fun i j x y hp hx _ a d _ hd => by
  obtain ⟨hj, -⟩ := id hp.right
  have hal := used_allowed h hp.right
  rw [← hp.leaf] at hal
  obtain ⟨r, hf, -, hr, hrl, hreq⟩ := loss_marker_modify h.disjoint hst ((publicState_zero h).trans h₀) (publics_run h) hp.lt (Nat.le_of_lt hj) (Ne.symm hp.ctx) hal hx
  obtain ⟨b, hb⟩ := hK.present h (k := r) (by simpa using hrl)
  exact ⟨r, hr, hf, b, hb, hedge i j r x y b d hp hf.1 hr ((ctxAt_eq hrl).trans hreq) hf.2.1 hb hd⟩

/-- **The same for the leaves of the class `Confined`** (B7.22; S2 C35, C43, C46, C51.2(c)), with its own criterion, from the exclusion of the capabilities of two contexts. -/
theorem confined_ordered (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) (hK : Depicts ρ H N K) (R : CtlOrders) (hex : ConfinedExcl Θ.ks (publicState H s N) ((publics H N).map (·.2)))
    (hedge : ∀ i j r x y b d, ConflictPair Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) i j x y → i ≤ r → r < j → ctxAt ((publics H N).map (·.2)) r = ctxAt ((publics H N).map (·.2)) i →
      cap (publicState H s N (r + 1)).1 (publicState H s N (r + 1)).2.1 (ctxAt ((publics H N).map (·.2)) i) x.leaf = none → K.ev r = some b → K.ev j = some d → (ρ.graph H rf mo).HB b d) :
    ConfinedHandoff Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := fun i j x y hp hcl a d _ hd => by
  obtain ⟨hj, -⟩ := id hp.right
  have hal := used_allowed h hp.right
  rw [← hp.leaf] at hal
  obtain ⟨r, hf, -, hr, hrl, hreq⟩ := loss_marker_confined h.disjoint hst ((publicState_zero h).trans h₀) (publics_run h) (fun k hk d d' hne => hex k hk _ hcl d d' hne) hp.lt (Nat.le_of_lt hj) (Ne.symm hp.ctx) hal (allows_present (used_allowed h hp.left))
  obtain ⟨b, hb⟩ := hK.present h (k := r) (by simpa using hrl)
  exact ⟨r, hr, hf, b, hb, hedge i j r x y b d hp hf.1 hr ((ctxAt_eq hrl).trans hreq) (Decidable.byContradiction hf.2.1) hb hd⟩

end

end Ern.ControlFlow
