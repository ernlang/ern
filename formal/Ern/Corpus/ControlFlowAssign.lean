import Ern.ControlFlow.Assign
import Ern.Corpus.ControlFlowSource

/-!
# Control flow corpus: designations and assignments (test module)

Witnesses of B1.4.2–5, B1.5 and B3.3.2 (`specs/ERN_Control_Flow_Specification_v0.1.md`) on elaborated source
constructions, with their positive twins:

* a target with a base, an index and a control: the order of the evaluations, the two outcomes of the control, and
  a base that is rejected before it (`index_checked`, `base_rejected`);
* an assignment whose content reads the old one, a destination that dies while the content is evaluated, an O4
  towards an `Init` destination, and one protocol for the two initialization states;
* an old content whose termination duty is still due (`due_kept`), under a contract where duties move with their
  content, are discharged by a declared operation, and forbid the end of what carries them (`owed`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

set_option maxRecDepth 20000

/-- An evaluation bound to the name `x`, in a scope and a region without storage. -/
abbrev bnd (x : Nat) (s : Src Θ₂) : Bound Θ₂ := ⟨{ id := 60 + x }, x, { id := 71 }, s⟩

/-! ## An index and its control (B1.4.2–5, B1.5) -/

/-- A scope with a unit of two elements after their root, owned by the place 1, designated by the name `x`. -/
abbrev grid (i x : Nat) : Layout :=
  { id := i, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), [(none, 0), (some 0, 0), (some 0, 0)], [(x, 0)]⟩ }

/-- The element of the name `x` at the index `i`, read from a place, under the control that the index is below 2 and
its declared outcome `els`. -/
def element (x : Nat) (i : Src Θ₂) (els : Stmt Θ₂) : Desig Θ₂ :=
  ⟨bnd 40 (.name x), [.index (bnd 41 i) (some ⟨3, { id := 72 }, .pure (.below 2) [0] (.cons 0 (.name 41) .nil), els⟩)
    (.at 2) { id := 73 } 42 { id := 74 }]⟩

/-- The two elements receive 5 and 6; the place 2 receives the index `v`; the element at this index receives 8, and a
refused index writes 9 in the place 4. The base is designated by an evaluation that writes the place 4 first. -/
def indexed (v : Nat) (els : Stmt Θ₂) : Stmt Θ₂ :=
  .block (grid 1 30) <| .seq (.place 31 30) <| .seq (ev (wr 1 v)) <|
    Assign.stmt ⟨{ element 31 (rd 1) els with base := bnd 40 (.bind none (wr 2 1) (.name 31)) },
      bnd 43 (.bind none (wr 2 2) (sc 8)), .preserve, { id := 75 }, wrS 42 (.name 43)⟩

/-- With the index 1 the write is on the second element, and the declared outcome is not evaluated; with the index 2,
out of the sequence, the declared outcome writes the place 4 and no request designates an element. The base is
evaluated before the index, the index before its control, and the content after the whole designation. A
`trap` is another declared outcome: the program stops there. -/
theorem index_checked :
    Shows (indexed 1 (ev (wr 2 9))) [alloc 5, write 2 [1], write 4 [1], read 2 [1], write 4 [2], write 7 [8],
      free 5, exit] ∧
    Shows (indexed 2 (ev (wr 2 9))) [alloc 5, write 2 [2], write 4 [1], read 2 [2], write 4 [9], free 5, exit] ∧
    Shows (indexed 2 .trap) [alloc 5, write 2 [2], write 4 [1], read 2 [2]] := by
  decide +kernel

/-- The same element without its control. -/
def unchecked (v : Nat) : Stmt Θ₂ :=
  .block (grid 1 30) <| .seq (.place 31 30) <| .seq (ev (wr 1 v)) <|
    Assign.stmt ⟨⟨bnd 40 (.name 31), [.index (bnd 41 (rd 1)) none (.at 2) { id := 73 } 42 { id := 74 }]⟩,
      bnd 43 (sc 8), .preserve, { id := 75 }, wrS 42 (.name 43)⟩

/-- The base reads the place 2, `Uninit`, before the index and its control. -/
def unreadBase : Stmt Θ₂ :=
  .block (grid 1 30) <| .seq (.place 31 30) <|
    Assign.stmt ⟨{ element 31 (sc 2) (ev (wr 2 9)) with base := bnd 40 (.bind none (rd 1) (.name 31)) },
      bnd 43 (sc 8), .preserve, { id := 75 }, wrS 42 (.name 43)⟩

/-- Without a control the projection at an index out of its domain is rejected before any demand on memory. A
rejection of the base stays a rejection: the declared outcome of the control does not replace it. -/
theorem base_rejected :
    (Shows (unchecked 1) [alloc 5, write 2 [1], read 2 [1], write 7 [8], free 5, exit] ∧
      Shows (unchecked 2) [alloc 5, write 2 [2], read 2 [2]] ∧
      Heads (progOf (unchecked 2)) (last (unchecked 2)) (.pure (.at 2) [.desig 5 5, .data [2]]) ∧
      Pending (progOf (unchecked 2)) wExt (last (unchecked 2)) 0 .reject) ∧
    Shows unreadBase [alloc 5] ∧ Unread unreadBase 2 2 := by
  have hh : Heads (progOf (unchecked 2)) (last (unchecked 2)) (.pure (.at 2) [.desig 5 5, .data [2]]) := rfl
  refine ⟨⟨by decide +kernel, by decide +kernel, hh, ?_⟩, by decide +kernel, unread_of rfl rfl (by decide +kernel)⟩
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hh
  exact ⟨q, _, hq, hr, fun hl => absurd hl.2.2.1 (by decide)⟩

/-! ## The three cases of an assignment (B3.3.2) -/

/-- `x = f(x)` on the place 2: `x` holds `v`, the content tests its old value for zero, and the replacement is `k`. -/
def renewed (v : Nat) (k : Case Θ₂) : Stmt Θ₂ :=
  .seq (ev (wr 1 v)) <| Assign.stmt ⟨⟨bnd 40 (.name 1), []⟩, bnd 43 (zero (rd 1)), k, { id := 75 },
    wrS 40 (.name 43)⟩

/-- The end prescribed by a replacement, an O12 of the destination. -/
abbrev ended : Case Θ₂ := .reset { id := 76 } (fin 40)

/-- The content is evaluated on the old value, before the end that a replacement prescribes; a preserving write has
no O12. -/
theorem content_before_end :
    Shows (renewed 0 ended) [write 2 [0], read 2 [0], endV 2, write 2 [1], exit] ∧
    Shows (renewed 0 .preserve) [write 2 [0], read 2 [0], write 2 [1], exit] := by
  decide +kernel

/-- The assignment of 7 to the place 2, which holds `v` or is `Uninit`. -/
def assigned (v : Option Nat) : Stmt Θ₂ :=
  .seq (v.elim .nop fun v => ev (wr 1 v)) <| Assign.stmt ⟨⟨bnd 40 (.name 1), []⟩, bnd 43 (sc 7), ended,
    { id := 75 }, wrS 40 (.name 43)⟩

/-- The place 4 receives `v`; when it is not 0, the place 2 is initialized. The assignment to the place 2 reads the
place 4 to decide the end of the old content. -/
def controlled (v : Nat) : Stmt Θ₂ :=
  .seq (ev (wr 2 v)) <| .seq (.ite 5 (.test (ev (rd 2))) (ev (wr 1 3)) .nop) <|
    Assign.stmt ⟨⟨bnd 40 (.name 1), []⟩, bnd 43 (sc 7), .tested 6 { id := 77 } (rd 2) { id := 76 } (fin 40),
      { id := 75 }, wrS 40 (.name 43)⟩

/-- One protocol is valid in the two initialization states of the destination. A control is an operation of the plan,
whose observation is a request, and the end is performed on its true branch only. -/
theorem uniform_or_controlled :
    Shows (assigned none) [endV 2, write 2 [7], exit] ∧
    Shows (assigned (some 3)) [write 2 [3], endV 2, write 2 [7], exit] ∧
    Shows (controlled 0) [write 4 [0], read 4 [0], read 4 [0], write 2 [7], exit] ∧
    Shows (controlled 1) [write 4 [1], read 4 [1], write 2 [3], read 4 [1], endV 2, write 2 [7], exit] := by
  decide +kernel

/-- The destination is a part of the unit of the scope, owned by the place 2; the evaluation of the content ends the
place of the name `x`. -/
def dying (x : Nat) (k : Case Θ₂) : Stmt Θ₂ :=
  .block (room 1 2 30) <| .seq (.place 31 30) <| Assign.stmt ⟨⟨bnd 40 (.name 31), []⟩,
    bnd 43 (.bind none (fin x) (sc 7)), k, { id := 75 }, wrS 40 (.name 43)⟩

/-- The end of the owner makes the destination unusable while the content is evaluated: the designation is kept, the
write on it is formed and rejected, and so is the end that a replacement prescribes. The end of another place
is the twin. -/
theorem destination_dies :
    (Shows (dying 1 .init) [alloc 5, endV 2] ∧ ¬ (last (dying 1 .init)).st.S.flat.Usable 5 ∧
      Heads (progOf (dying 1 .init)) (last (dying 1 .init)) (.write 5 5 [7]) ∧
      Pending (progOf (dying 1 .init)) wExt (last (dying 1 .init)) 0 .reject) ∧
    (Shows (dying 1 ended) [alloc 5, endV 2] ∧
      Heads (progOf (dying 1 ended)) (last (dying 1 ended)) (.endV 5) ∧
      Pending (progOf (dying 1 ended)) wExt (last (dying 1 ended)) 0 .reject) ∧
    Shows (dying 2 .init) [alloc 5, endV 4, write 5 [7], free 5, exit] := by
  have h₁ : Heads (progOf (dying 1 .init)) (last (dying 1 .init)) (.write 5 5 [7]) := rfl
  have h₂ : Heads (progOf (dying 1 ended)) (last (dying 1 ended)) (.endV 5) := rfl
  have u₁ : ¬ LeafOfUsable ((last (dying 1 .init)).st.S.view 0) 5 := by decide +kernel
  have u₂ : ¬ ((last (dying 1 ended)).st.S.view 0).Usable 5 := by decide +kernel
  exact ⟨⟨by decide +kernel, by decide +kernel, h₁, reject_of h₁ fun h => u₁ (h.usable 5 (by decide +kernel))⟩,
    ⟨by decide +kernel, h₂, reject_of h₂ fun h => u₂ h.usable⟩, by decide +kernel⟩

/-- The place 2 holds 3; the new content is prepared in the place 4 and moved. -/
def moved (k : Case Θ₂) : Stmt Θ₂ :=
  .seq (ev (wr 1 3)) <| Assign.stmt ⟨⟨bnd 40 (.name 1), []⟩, bnd 43 (.bind none (wr 2 7) (.name 2)), k, { id := 75 },
    .op .transfer (.cons 0 (.name 43) (.cons 1 (.name 40) .nil))⟩

/-- An O4 towards an `Init` destination is rejected (S1 §63.3). The replacement prepares, ends, then moves. -/
theorem transfer_to_init :
    (Shows (moved .init) [write 2 [3], write 4 [7]] ∧
      Heads (progOf (moved .init)) (last (moved .init)) (.transfer 4 4 2 2) ∧ (last (moved .init)).st.S.I 2 = .init ∧
      Pending (progOf (moved .init)) wExt (last (moved .init)) 0 .reject) ∧
    Shows (moved ended) [write 2 [3], write 4 [7], endV 2, transfer 4 2, exit] := by
  have h : Heads (progOf (moved .init)) (last (moved .init)) (.transfer 4 4 2 2) := rfl
  have hn : ¬ TransferPreC (Θ₂).ks.toK (last (moved .init)).st.S 0 4 2 := by decide +kernel
  exact ⟨⟨by decide +kernel, h, by decide +kernel, reject_of h hn⟩, by decide +kernel⟩

/-! ## The values behind the order (B1.4.2–5, B2.4.2) -/

/-- The names of a destination are spared by the rest of the assignment: `kept` applies to its plan. -/
theorem destination_spared :
    ((Assign.stmt ⟨⟨bnd 40 (.name 1), []⟩, bnd 43 (zero (rd 1)), ended, { id := 75 }, wrS 40 (.name 43)⟩).elab
      (X := WX) [] none [0, 1, 2]).isSome ∧
    ∀ t ∈ ((Stmt.block { id := 103 } (.seq (.decl 43 (.leaf { id := 71 } (zero (rd 1)))) (ended.before
      (.leaf { id := 75 } (wrS 40 (.name 43)))))).elab (X := WX) [] none [40, 0, 1, 2]), t.1.Spares (nameVar 40) := by
  decide +kernel

/-! ## A termination duty (B2.3.2, B3.7.3) -/

/-- A termination contract with duties. The content 99 of a leaf is a value whose duty is due, whatever the size of
its type: the leaf records the phase of the protocol, not its bytes. A place that owns a live root owes the end
of this storage, even if it is `Uninit`. No end is admissible for a place that owes one of the two. A release
does not concern a duty. -/
def owed : EndPoint → EndPart → Boundary → Prop
  | _, _, .release _ | _, .authority _, _ => True
  | ⟨_, st⟩, .place q ls, _ => (∀ l ∈ ls, l.2 ≠ some 99) ∧
      ∀ r ∈ List.range st.S.P.length, OptP (st.S.P[r]?) (fun p => p.owner = .place q) False → ¬ st.S.flat.Usable r

instance (e : EndPoint) (p : EndPart) (k : Boundary) : Decidable (owed e p k) := by
  unfold owed; split <;> infer_instance

/-- The contracts of the witnesses with these duties. -/
abbrev dueΘ : Contracts := capΘ [] (fun _ _ _ => True) owed

namespace Due

abbrev set (x v : Nat) : Stmt dueΘ :=
  .leaf { id := 70 } (.op .write (.cons 0 (.name x) (.cons 1 (.value (some 1) (.data [v])) .nil)))
abbrev stop (x : Nat) : Stmt dueΘ := .leaf { id := 71 } (.op .endV (.cons 0 (.name x) .nil))
abbrev shift (x y : Nat) : Stmt dueΘ := .leaf { id := 72 } (.op .transfer (.cons 0 (.name x) (.cons 1 (.name y) .nil)))

/-- The entry frame: the provider 0, the places 1 and 2 of one leaf, the place 3 with the leaves 4 and 5, and the
place 6 of a type without bytes (code 1). The name `n` designates the place `n`; the authorities 0 to 4 are
those of the places 0, 1, 2, 3 and 6. The place 0 is initialized first. -/
def prog (c : Stmt dueΘ) : Program dueΘ Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (none, 0), (some 3, 0), (some 3, 0), (none, 1)]
  entryEnv := fun n => [.desig 0 0, .desig 1 1, .desig 2 2, .desig 3 3, .desig 3 4, .desig 3 5, .desig 4 6][n / 2]?.bind
    fun v => if n % 2 = 0 then some v else none
  entry := .seq (((set 0 1).elab [] none [0]).map (·.1) |>.getD .trap)
    (((c.elab [] none [0, 1, 2, 3, 4, 5, 6]).map (·.1)).getD .trap)

/-- The schedule of context 0 alone, up to its first request that is not ready or to `n` transitions. -/
def follow (P : Program dueΘ Empty) : Nat → Config (Ctl dueΘ Empty) → List (Nat × Obs)
  | 0, _ => []
  | n + 1, σ => if Ready P .typed 0 .none σ then (0, .none) :: follow P n (advance P 0 .none σ).2 else []

abbrev plan (c : Stmt dueΘ) : List (Nat × Obs) := follow (prog c) 200 (prog c).init
abbrev last (c : Stmt dueΘ) : Config (Ctl dueΘ Empty) := after (prog c) (prog c).init (plan c)

/-- The construction is accepted, and its schedule is a prefix of an execution on both machines. -/
def Reached (c : Stmt dueΘ) : Prop := (c.elab (X := Empty) [] none [0, 1, 2, 3, 4, 5, 6]).isSome = true ∧
  ∀ m ∈ [Mach.typed, .raw], Runs (prog c) m (prog c).init (plan c)

instance (c : Stmt dueΘ) : Decidable (Reached c) := by unfold Reached; infer_instance

/-- The program ends normally. -/
def Ends (c : Stmt dueΘ) : Prop := Reached c ∧ ((last c).Q 0).map (·.phase) = some .completed

instance (c : Stmt dueΘ) : Decidable (Ends c) := by unfold Ends; infer_instance

/-- The schedule stops at the O12 of the place `p`, whose kernel preconditions hold; the termination contract refuses
it, so the request is rejected and pending (B1.2, B2.3.2). -/
def Refuses (c : Stmt dueΘ) (p : Nat) : Prop := Reached c ∧
  ((last c).Q 0).bind (request (prog c)) = some (.core (.endV p)) ∧ KPre 0 (.endV p : Demand dueΘ) (last c).st ∧
  Pending (prog c) (Ext.empty _) (last c) 0 .reject

theorem refuses_of {c : Stmt dueΘ} {p : Nat} (h : Reached c)
    (hr : ((last c).Q 0).bind (request (prog c)) = some (.core (.endV p)))
    (hk : EndUsePre dueΘ.ks.toK ((last c).st.S.view 0) p)
    (hn : ∃ q ∈ List.range (last c).st.S.P.length, Ended (last c).st.S 0 (.endV p : Demand dueΘ) q ∧
      ¬ owed ⟨0, (last c).st⟩ (partAt (last c).st q) (.endV p)) : Refuses c p := by
  refine ⟨h, hr, hk, ?_⟩
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
  obtain ⟨r, h₁, h₂, h₃⟩ := hn
  exact ⟨q, _, hq, hr, fun hl => h₃ (hl.2.2 r h₁ h₂)⟩

instance (c p : Nat) (S : SC) (q : Nat) : Decidable (Ended S c (.endV p : Demand dueΘ) q) := by
  unfold Ended; infer_instance

/-- The assignment of 7 to the place 1, whose old content is a value with a due duty; the operation declared to
discharge it, the write of 0, runs before if `d`. -/
def replacing (d : Bool) : Stmt dueΘ :=
  .seq (set 1 99) <| .seq (if d then set 1 0 else .nop) <|
    Assign.stmt ⟨⟨⟨{ id := 60 }, 40, { id := 61 }, .name 1⟩, []⟩, ⟨{ id := 62 }, 41, { id := 63 },
      .value (some 1) (.data [7])⟩, .reset { id := 64 } (.op .endV (.cons 0 (.name 40) .nil)), { id := 65 },
      .op .write (.cons 0 (.name 40) (.cons 1 (.name 41) .nil))⟩

/-- B3.3.2, step 4: the end of an old content whose duty is due is refused, and the new content is not established;
the twin discharges the duty first and ends normally. -/
theorem due_kept : (Refuses (replacing false) 1 ∧ (last (replacing false)).st.V 1 = some 99) ∧
    Ends (replacing true) :=
  ⟨⟨refuses_of (by decide +kernel) rfl (by decide +kernel) ⟨1, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩

/-- An O4 moves the duty with the content (B3.7.3): the end of the source is admissible, that of the destination is
not until the discharge. -/
theorem due_moves : Refuses (.seq (set 1 99) (.seq (shift 1 2) (.seq (stop 1) (stop 2)))) 2 ∧
    Ends (.seq (set 1 99) (.seq (shift 1 2) (.seq (stop 1) (.seq (set 2 0) (stop 2))))) :=
  ⟨refuses_of (by decide +kernel) rfl (by decide +kernel) ⟨2, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel⟩

/-- A partial value, whose first leaf is `Uninit`: the duty of its second leaf forbids the end of the whole. A value of
a type without bytes carries a duty in the same way. -/
theorem due_partial : (Refuses (.seq (set 5 99) (stop 3)) 3 ∧
      (last (.seq (set 5 99) (stop 3))).st.S.I 4 = .uninit ∧ Ends (.seq (set 5 99) (.seq (set 5 0) (stop 3)))) ∧
    Refuses (.seq (set 6 99) (stop 6)) 6 ∧ Ends (.seq (set 6 99) (.seq (set 6 0) (stop 6))) :=
  ⟨⟨refuses_of (by decide +kernel) rfl (by decide +kernel) ⟨5, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel, by decide +kernel⟩,
    refuses_of (by decide +kernel) rfl (by decide +kernel) ⟨6, by decide +kernel, by decide +kernel,
      by decide +kernel⟩, by decide +kernel⟩

/-- A scope whose unit is owned by the place 1, which stays `Uninit`, and what follows it. -/
def owning (c d : Stmt dueΘ) : Stmt dueΘ :=
  .seq (.block { id := 1, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), [(none, 0)], [(30, 0)]⟩ } c) d

/-- An `Uninit` owner owes the end of its storage: an O12 of it, which the kernel admits and which would end this
storage, is refused while the unit is live. The O13 of the scope discharges it (B2.8.1, step 4). -/
theorem due_owner : (Refuses (owning (stop 1) .nop) 1 ∧
      (last (owning (stop 1) .nop)).st.S.I 1 = .uninit) ∧ Ends (owning .nop (stop 1)) :=
  ⟨⟨refuses_of (by decide +kernel) rfl (by decide +kernel) ⟨1, by decide +kernel, by decide +kernel,
    by decide +kernel⟩, by decide +kernel⟩, by decide +kernel⟩

end Due

end Ern.Corpus.ControlFlow
