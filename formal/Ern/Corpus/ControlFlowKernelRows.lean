import Ern.ControlFlow.Coherent
import Ern.Corpus.ControlFlowCarriedLoss
import Ern.Corpus.ControlFlowCutShort
import Ern.Corpus.ControlFlowIsolated
import Ern.Corpus.ControlFlowSequenced

/-!
# Control flow corpus: pinned destinations, moved diagnostics, private stops and reused storage (test module)

The rows HC-02, HC-10, HC-11, HC-13 and HC-14 of C.1, with the checks of D.8.2, on scripts of the machine.

* HC-02: `pinned_source`, `pinned_destination`, `two_pins`: a pin on the source prevents the final O4; a pin on the destination does not, and prevents the exit of the frame that owns it up to the O16 of each pin. An ordinary write is legal in between. That the external use is over is an attestation of the contract (`ExternalDone`);
* HC-10: `moved_diagnostic`: the move of a dependent value moves its dependence, and the loan that it anchors on cannot end; an independent one: `stored_ends`, whose first case isolates S1 §62.2 by an observation of the holder;
* HC-11: `short_refused`: a creation of two values whose second destination is not there is refused as a whole, and no value has moved; `stopped_between`: a global stop between the two transfers: the first value has been moved, nothing is published. The withdrawals of an interrupted preparation: `spreading`; a signal during a creation: `cancelled_forwards` and `cancelled_late`. OB-C14 is about the transition of S2, OB-C09 about the prefixes of a protocol, OB-C24 about the traces of the programs: none is discharged here;
* HC-13: `intervals_ordered`, `intervals_apart`: two identities on the same bytes, with the end of the first one and the birth of the second one: in order through C7 and C8, and without any order although the first storage has ended before;
* HC-14: `built_first`: each write of a creation comes before its publication; `published_first`: in the other order, the created context can read what is not written, a race. The move itself, with a neighbour: `Combined.crossed_first`, `crossed_between` and `crossed_last`; the cut after the construction: `cut_construction`; the loss of the contents alone: `erased_excluded`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Rows

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted

/-! ## HC-02 -/

/-- The caller has D, the place 1, without content, and does `w` on it; it yields the right `r`, the authority 2, to a frame that builds 9 in its local P, the place 2, and does `v`; then the final O4 and the O7. -/
def handing (w v l : List Act₁) : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .enter [] [Scripts.cell], .none)] ++ w ++ [(0, .derive 1 1 .modify, .none), (0, .enter [2] [Scripts.cell], .none), (0, .write 3 2 [9], .none)] ++ v ++ l

def arriving : List Act₁ := [(0, .transfer 3 2 2 1, .none), (0, .exit, .none)]

/-- **HC-02, the source** (S1 §63.5; B4.6): the complete result is pinned: the final O4 is refused, and for this reason: without the pin it is legal. -/
theorem pinned_source : Did (handing [] [(0, .pin 3 2, .none)] []) (fun st => ¬ TransferPreC Θf.ks.toK st.S 0 2 1 ∧ st.S.flat.pin 2 = true) ∧ Did (handing [] [] []) (fun st => TransferPreC Θf.ks.toK st.S 0 2 1) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- **HC-02, the destination** (S1 §63, §73.3, §75; S2 C6): D is pinned before `r` is derived. The delivery and the exit of the called frame are legal; D has the content 9 and is still pinned; the caller reads it. It cannot exit before the O16, and can after. -/
theorem pinned_destination : Did (handing [(0, .pin 1 1, .none)] [] arriving) (fun st => (st.S.I 1 = .init ∧ st.S.flat.pin 1 = true) ∧ ¬ ExitPreC Θf.ks.toK st.S 0) ∧
    Did (handing [(0, .pin 1 1, .none)] [] (arriving ++ [(0, .readV 1 1, .content [9]), (0, .unpin 1 1 0, .none)])) (fun st => ExitPreC Θf.ks.toK st.S 0) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- **HC-02, two pins and a write between them** (S1 §67, §75; D.8.2): an ordinary write of the pinned D is legal; the end of one pin leaves the other one, and the exit waits for both. -/
theorem two_pins : Did (handing [(0, .pin 1 1, .none), (0, .pin 1 1, .none)] [] (arriving ++ [(0, .write 1 1 [4], .none), (0, .unpin 1 1 0, .none)])) (fun st => st.S.flat.pin 1 = true ∧ ¬ ExitPreC Θf.ks.toK st.S 0) ∧
    Did (handing [(0, .pin 1 1, .none), (0, .pin 1 1, .none)] [] (arriving ++ [(0, .write 1 1 [4], .none), (0, .unpin 1 1 0, .none), (0, .unpin 1 1 1, .none), (0, .readV 1 1, .content [4])])) (fun st => st.S.flat.pin 1 = false ∧ ExitPreC Θf.ks.toK st.S 0) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## HC-10 -/

/-- Y, H, Z and W are the places 0 to 3. The slot H stores the loan `d0`, the authority 4; the task has received `d1`, the authority 5, which derives from it, and `Modify` on Z, the authority 6. It attaches Z to `d1`, and ends; the creator observes it, and does `t`. -/
def noting (t : List Act₁) : List Act₁ := [(0, .bootEnter [] [Scripts.cell, Scripts.cell, Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .write 2 2 [6], .none), (0, .derive 0 0 .modify, .none), (0, .install 4 1 1, .none), (0, .derive 4 0 .modify, .none), (0, .derive 2 2 .modify, .none), (0, .launch [5, 6] [] [], .none), (1, .write 5 0 [7], .none), (1, .depend 6 2 5, .none), (1, .finish, .none), (0, .join 1, .none)] ++ t

/-- **HC-10, a diagnostic that moves** (S1 §62.4, §63, §64; B7.39, H2): Z depends on the loan that the holder keeps, after the completion of the task; the effective right on the holder is there, and no authority descends from the loan. Moved to W, the value has the same dependence there, and the O3 of the loan is still refused; it is legal once this value has ended. -/
theorem moved_diagnostic : Did (noting [(0, .transfer 2 2 3 3, .none)]) (fun st => (HasRight (st.S.view 0) .modify 1 ∧ ∀ j ∈ List.range st.S.A.length, 4 ∈ st.S.flat.ancs j → ¬ st.S.flat.Active j) ∧ (st.S.D 2 = [] ∧ st.S.D 3 = [4]) ∧ ¬ ReleasePre (st.S.view 0) 4) ∧
    Did (noting [(0, .transfer 2 2 3 3, .none), (0, .endV 3, .none)]) (fun st => st.S.D 3 = [] ∧ ReleasePre (st.S.view 0) 4) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## HC-11 -/

/-- Two values, 5 and 6, in the places 0 and 1. -/
def paired₂ : List Act₁ := [(0, .bootEnter [] [Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none)]

/-- The creation that moves both. -/
abbrev sending₂ : Act₁ := (0, .launch [] [Scripts.cell, Scripts.cell] [(0, 0, 0), (1, 1, 1)], .none)

/-- **HC-11, a destination that is not there** (B7.4; S2 C5): the new frame has one place, for two values. The creation is refused, and it is one operation: both sources keep their contents. With two places it is legal. -/
theorem short_refused : Did paired₂ (fun st => ¬ Scripts.Creates 0 [] [Scripts.cell] [(0, 0, 0), (1, 1, 1)] st ∧ ¬ Scripts.Creates 0 [] [Scripts.cell] [(0, 0, 0), (1, 1, 0)] st ∧ (st.V 0, st.V 1) = (some 5, some 6) ∧ (st.S.I 0, st.S.I 1) = (.init, .init) ∧ Scripts.Creates 0 [] [Scripts.cell, Scripts.cell] [(0, 0, 0), (1, 1, 1)] st) := did (by decide +kernel)

/-- **HC-11, a global stop between the two transfers** (B7.7–8, last row; B8.3; B1-D01): the history has the births, and the read and the write of the first value; there is neither `spawn` nor `start`, and nothing of the second value. The public state is that before the creation. -/
theorem stopped_between : Did paired₂ (Doable sending₂) ∧ Unfolding (Severed.cutAt paired₂ sending₂ 4) (stateAt paired₂ (origin [] blank)) ∧ ((Severed.cutAt paired₂ sending₂ 4 3).map (reference Θf).events = some [(0, .begins 2), (0, .begins 3), (0, .read 0 5), (0, .write 2 5)]) ∧ (stateAt paired₂ (origin [] blank) 3).S.C.length = 1 := by
  have h : Did paired₂ (Doable sending₂) := did (by decide +kernel)
  exact ⟨h, Severed.cut_unfolding h, by decide +kernel, by decide +kernel⟩

/-! ## HC-13 -/

/-- The end of the life of the place `l` at the entry `i`, by the context `c`, and the birth of the place `l'` at the entry `j`, by the context `d`, on the same bytes, with `φ` of the two events. -/
def Intervals (ρ : Realization Θf) (H : Nat → Option (Happening Θf)) (c i l d j l' : Nat) (φ : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) : Prop := ρ.bytes l = ρ.bytes l' ∧ ∃ e b : (ρ.chronicle H).Ev, (e.1 = i ∧ b.1 = j) ∧ (traitAt ρ H e = some (.ends l) ∧ traitAt ρ H b = some (.begins l')) ∧ (((ρ.chronicle H).last ρ.bytes).ctx e = c ∧ ((ρ.chronicle H).last ρ.bytes).ctx b = d) ∧ φ e b

/-- What is computed for it. -/
def Spanning (ρ : Realization Θf) (ys : List (Nat × Happening Θf)) (c i l d j l' : Nat) : Prop := ρ.bytes l = ρ.bytes l' ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ (c, Trait.ends l) ∈ ρ.events x.2 ∧ (d, Trait.begins l') ∈ ρ.events y.2

instance (ρ : Realization Θf) (ys : List (Nat × Happening Θf)) (c i l d j l' : Nat) : Decidable (Spanning ρ ys c i l d j l') := by unfold Spanning; infer_instance

theorem Spanning.intervals {ρ : Realization Θf} {H : Nat → Option (Happening Θf)} {ys : List (Nat × Happening Θf)} {c i l d j l' : Nat} (hL : Lists ys H) (h : Spanning ρ ys c i l d j l') {φ : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}
    (hφ : ∀ e b, e.1 = i → b.1 = j → ((ρ.chronicle H).last ρ.bytes).ctx e = c → ((ρ.chronicle H).last ρ.bytes).ctx b = d → φ e b) : Intervals ρ H c i l d j l' φ := by
  obtain ⟨hb, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, he, he'⟩ := h
  have hx := (hL.mem _ _).2 hx
  have hy := (hL.mem _ _).2 hy
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  obtain ⟨k', hk', ek'⟩ := List.getElem_of_mem he'
  have hca : ((ρ.chronicle H).last ρ.bytes).ctx (produced hx k hk) = c := (produced_ctx hx hk).trans (congrArg Prod.fst ek)
  have hcb : ((ρ.chronicle H).last ρ.bytes).ctx (produced hy k' hk') = d := (produced_ctx hy hk').trans (congrArg Prod.fst ek')
  exact ⟨hb, produced hx k hk, produced hy k' hk', ⟨rfl, rfl⟩, ⟨(traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) ek), (traitAt_some (e := produced hy k' hk') hy hk').trans (congrArg (fun z => some z.2) ek')⟩, ⟨hca, hcb⟩, hφ _ _ rfl rfl hca hcb⟩

/-- The storage 2 ends, then the storage 3 is born on the same byte; between them, `w`. -/
def reusing (w : List Act₁) : List Act₁ := filling ++ [(1, .free 2 2, .none)] ++ w ++ refilling

/-- **HC-13, the two intervals in order** (S1 §70, §83; S2 C27, C32.3, C50, C51.2(f); B7.29): the first context ends its storage, then completes; the creator observes it before the next birth. The end of the first validity comes before the birth of the second one for `hb`. -/
theorem intervals_ordered : Went [] blank (reusing [(1, .finish, .none), (0, .join 1, .none)]) fun H _ => Intervals recycling H 1 6 2 0 9 3 fun e b => ((recycling.chronicle H).last recycling.bytes).HB e b := by
  have h : pass (reusing [(1, .finish, .none), (0, .join 1, .none)]) (origin [] blank) 0 [] (fun ys _ => decide (Spanning recycling ys 1 6 2 0 9 3) && decide (LinkedIn (makes ys) (finishers ys) (awaits ys) (hands recycling ys) 1 6 0 9)) = true := by decide +kernel
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := Θf) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  refine ⟨h₁, (of_decide_eq_true h₂.1 : Spanning recycling _ 1 6 2 0 9 3).intervals pass_lists fun e b he hb hc hd => ?_⟩
  exact (linked_of ⟨.inl rfl, .inl rfl⟩ pass_lists hU (of_decide_eq_true h₂.2)).hb hU (fun w r h h' => ⟨h, h'⟩) hc (Nat.le_of_eq he) hd (Nat.le_of_eq hb.symm)

/-- **HC-13, disjoint lives without order** (S2 C27, C50; D.8.2): the first storage has ended before the birth of the second one, in the state; no edge says it, in any direction. The race of the two writes is another verdict: `reused_bytes`. -/
theorem intervals_apart : Went [] blank (reusing []) fun H _ => Intervals recycling H 1 6 2 0 7 3 fun e b => ¬ ((recycling.chronicle H).last recycling.bytes).HB e b ∧ ¬ ((recycling.chronicle H).last recycling.bytes).HB b e := by
  have h : pass (reusing []) (origin [] blank) 0 [] (fun ys _ => decide (Spanning recycling ys 1 6 2 0 7 3) && (decide (FedIn recycling (fun _ => none) ys) && decide (Unlinked recycling ys 1 6 7))) = true := by decide +kernel
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := Θf) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  have hS := (of_decide_eq_true h₂.2.1 : FedIn recycling _ _).sources pass_lists
  refine ⟨h₁, (of_decide_eq_true h₂.1 : Spanning recycling _ 1 6 2 0 7 3).intervals pass_lists fun e b he hb hc hd => ⟨no_order pass_lists hU hS (c := 1) ?_ hc (by rw [hd]; decide), fun h => ?_⟩⟩
  · rw [he, hb]; exact of_decide_eq_true h₂.2.2
  · rcases Chronicle.trans_forward (fun hp => Chronicle.last_forward (hS.sound hU) (.inl (hp.elim .inl fun h => .inr (.inl h)))) h with h' | ⟨h', -⟩ <;> omega

/-! ## HC-14 -/

/-- **HC-14, the construction comes first** (S2 C5, C47; B7.5, B7.23–25): in each creation, whatever the realization, each write of a value has its event before the one that publishes the new context. -/
theorem built_first {Θ : Contracts} {ρ : Realization Θ} {c : Nat} {st st' : Shared} {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} {o : Obs} {i j l v n : Nat} (h₁ : (ρ.beat c st st' (.launch ps s vs) o).all[i]? = some (.write l v)) (h₂ : (ρ.beat c st st' (.launch ps s vs) o).all[j]? = some (.role (.spawn n))) : i < j := by
  have e : (ρ.beat c st st' (.launch ps s vs) o).all = (ρ.beat c st st' (.launch ps s vs) o).before ++ [.role (.spawn st.S.C.length)] := rfl
  rw [e] at h₁ h₂
  have hi : i < (ρ.beat c st st' (.launch ps s vs) o).before.length := Nat.lt_of_not_le fun h => by
    rw [List.getElem?_append_right h] at h₁
    have := List.mem_of_getElem? h₁
    cases List.mem_singleton.1 this
  refine Nat.lt_of_lt_of_le hi (Nat.le_of_not_lt fun h => ?_)
  rw [List.getElem?_append_left h] at h₂
  rcases List.mem_append.1 (show Trait.role (.spawn n) ∈ (opens st st' ++ vs.flatMap fun v => copies st'.S.P ((Demand.launch ps s vs : Demand Θ).conveyed st o) v.2.1 (st.S.P.length + v.2.2)) ++ [.loss] from List.mem_of_getElem? h₂) with h | h
  · rcases List.mem_append.1 h with h | h
    · obtain ⟨y, -, e⟩ := List.mem_map.1 h; cases e
    · obtain ⟨x, -, h⟩ := List.mem_flatMap.1 h
      obtain ⟨l₀, -, h⟩ := List.mem_flatMap.1 h
      split at h
      · simp at h
      · cases h
  · cases List.mem_singleton.1 h

/-- **HC-14, a publication before the construction** (S2 C5, C47): with the write of the value after `spawn`, the read of the created context is not after it, and the pair is a race. The twin writes first. -/
theorem published_first : (let G := (Witness.lg (k := 1) (u := 1) 4 [Witness.sy 0 (.spawn 1), pw 0, Witness.sy 1 (.start 1), pr 1] [] []).toGraph
      G.EventConsistent ∧ ¬ G.HB 1 3 ∧ G.Race 1 3) ∧
    let G := (Witness.lg (k := 1) (u := 1) 4 [pw 0, Witness.sy 0 (.spawn 1), Witness.sy 1 (.start 1), pr 1] [] []).toGraph
    G.EventConsistent ∧ G.HB 0 3 ∧ ∀ a b, ¬ G.Race a b := by
  constructor <;> decide +kernel

end Ern.Corpus.ControlFlow.Rows
