import Ern.Corpus.ControlFlowSequenced

/-!
# Control flow corpus: one condition at a time, for a stored loan, a pin, a signal and an access class (test module)

* the end of a loan that a handle stores, where one of the conditions of S1 §62 fails, after the task has been observed (B7.39; B8.2.4);
* a pin, and the frame that would end with it (CF-T33, B7.16–18);
* a signal, and an acquisition that waits (CF-T35, B7.14–15);
* the classes of the accesses and their orders (CF-T51, HC-08, B7.22).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripted

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events

/-! ## The end of a stored loan (B7.39, H1 and H2; B8.2.4, « Handle inside a consumed closure ») -/

/-- Y, H and Z are the places 0, 1 and 2. The slot H stores the loan `d0`, the authority 3; the task has received `d1`, the authority 4, which derives from it, and `Modify` on Z, the authority 5. The creator does `w` before the creation; the task writes 7 in Y, does `t`, and ends; the creator has observed it. -/
def stored (w t : List Act₁) : List Act₁ := [(0, .bootEnter [] [Scripts.cell, Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .write 2 2 [6], .none), (0, .derive 0 0 .modify, .none), (0, .install 3 1 1, .none), (0, .derive 3 0 .modify, .none), (0, .derive 2 2 .modify, .none)] ++ w ++
  [(0, .launch [4, 5] [] [], .none), (1, .write 4 0 [7], .none)] ++ t ++ [(1, .finish, .none), (0, .join 1, .none)]

/-- The four conditions of S1 §62 on the end of `d0`: it is active; its holder is exercised in `Modify`; no active authority descends from it; no usable place but H depends on it. -/
def Held₁ (st : Shared) : Prop := HasRight (st.S.view 0) .modify 1
def Childless₁ (st : Shared) : Prop := ∀ j ∈ List.range st.S.A.length, 3 ∈ st.S.flat.ancs j → ¬ st.S.flat.Active j
def Unanchored₁ (st : Shared) : Prop := ∀ q ∈ List.range st.S.P.length, st.S.flat.Usable q → 3 ∈ st.S.D q → q = 1

instance (st : Shared) : Decidable (Held₁ st) := by unfold Held₁; infer_instance
instance (st : Shared) : Decidable (Childless₁ st) := by unfold Childless₁; infer_instance
instance (st : Shared) : Decidable (Unanchored₁ st) := by unfold Unanchored₁; infer_instance

/-- **The same C8 succeeds in each case, and the O3 of `d0` is refused by one condition only** (B7.39; B8.2.4): an observation of the holder that the creator has kept; a right that the task has derived and stored in Z by O8; a dependence of Z that the task has attached, and that its C7 has given to `d0`. No context but the creator lives. If the task leaves in Z a content that is independent of the loan, `d0` ends. -/
theorem stored_ends : Did (stored [(0, .derive 1 1 .observe, .none)] []) (fun st => (st.S.flat.Active 3 ∧ Childless₁ st ∧ Unanchored₁ st) ∧ ¬ Held₁ st ∧ ¬ ReleasePre (st.S.view 0) 3) ∧
    Did (stored [] [(1, .derive 4 0 .observe, .none), (1, .install 6 5 2, .none)]) (fun st => (st.S.flat.Active 3 ∧ Held₁ st ∧ Unanchored₁ st) ∧ ¬ Childless₁ st ∧ ¬ ReleasePre (st.S.view 0) 3) ∧
    Did (stored [] [(1, .depend 5 2 4, .none)]) (fun st => (st.S.flat.Active 3 ∧ Held₁ st ∧ Childless₁ st) ∧ ¬ Unanchored₁ st ∧ ¬ ReleasePre (st.S.view 0) 3) ∧
    Orders (reference Θf) (stored [] [(1, .write 5 2 [8], .none)] ++ [(0, .release 3, .none), (0, .readV 0 0, .content [7]), (0, .readV 2 2, .content [8])]) (fun st => ¬ st.S.flat.Active 3) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel), orders (by decide +kernel)⟩

/-- E, the place 1, is the environment of a closure that stores the loan. The task lends again to the context 2, which writes 7 and ends its right; `b` says if the task observes it. Then a frame consumes the closure: it takes E in its own local by an O4, ends the loan by the holder, and returns. -/
def consumed (b : Bool) : List Act₁ := [(0, .bootEnter [] [Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .install 2 1 1, .none), (0, .derive 2 0 .modify, .none), (0, .launch [3] [] [], .none), (1, .derive 3 0 .modify, .none), (1, .launch [4] [] [], .none), (2, .write 4 0 [7], .none), (2, .release 4, .none)] ++
  (if b then [(2, .finish, .none), (1, .join 2, .none)] else []) ++
  [(1, .finish, .none), (0, .join 1, .none), (0, .derive 1 1 .modify, .none), (0, .enter [5] [Scripts.cell], .none), (0, .transfer 5 1 6 2, .none), (0, .release 2, .none), (0, .exit, .none), (0, .readV 0 0, .content [7])]

/-- **A loan in a consumed closure, with a delegate** (B7.39, H1; B8.2.4): the rights suffice for the end of the loan in both cases, and it is legal. Without the observation of the delegate, its write is a data race with the read that follows; with it, they are in order. -/
theorem consumed_delegate : Races (reference Θf) (consumed false) 8 17 ∧ Clears (reference Θf) (consumed true) 8 19 :=
  ⟨races (by decide +kernel), clears [(1, 11)] 2 0 13 (by decide) (by decide +kernel)⟩

/-! ## A pin, and a request to stop (CF-T33, B5-T18; B7.16–18) -/

/-- **CF-T33** (B7.18, last rows; S1 §73, §75): a request to stop ends no pin: the frame of the pinned local cannot end. The O16, for which the contract attests that the external access is over, ends the pin; then the frame ends. -/
theorem pinned_local : Did ([(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .enter [] [Scripts.cell], .none), (0, .write 1 1 [6], .none), (0, .pin 1 1, .none)] : List Act₁) (fun st => ¬ ExitPreC Θf.ks.toK st.S 0 ∧ UnpinPre Θf.ks.toK (st.S.view 0) 0) ∧
    Did ([(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .enter [] [Scripts.cell], .none), (0, .write 1 1 [6], .none), (0, .pin 1 1, .none), (0, .unpin 1 1 0, .none), (0, .exit, .none)] : List Act₁) (fun st => ¬ st.S.flat.Usable 1) :=
  ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-! ## A signal, and an acquisition that waits (CF-T35; B7.14–15) -/

/-- The controller of the lock is the place 2, and the token is the place 3. -/
abbrev Θt : Contracts := capΘ [2, 3] (fun _ _ _ => True) dueF
abbrev Act₃ := Deed [2, 3] (fun _ _ _ => True) dueF

/-- The entry makes the lock, whose protected storage is the place 4, and a token. The contexts 1 and 2 share both; 1 acquires the lock, with the grant 7. -/
def waiting₁ : List Act₃ := [(0, .bootEnter [] [Scripts.cell, (some 0, 0), (some 0, 0), Scripts.cell], .none), (0, .write 0 0 [0, 0], .none), (0, .write 1 3 [0], .none), (0, .alloc 0 0 [Scripts.cell], .none), (0, .write 2 4 [5], .none), (0, .derive 2 4 .modify, .none), (0, .install 3 0 1, .none), (0, .mutex (.create (0, 0)), .none), (0, .derive 0 0 .observe, .none), (0, .derive 0 0 .observe, .none),
  (0, .derive 1 3 .observe, .none), (0, .launch [4] [] [], .none), (0, .launch [5, 6] [] [], .none), (1, .mutex (.acquire (4, 0) [Scripts.cell]), .none)]

/-- What 2 asks for: the lock, and nothing else. -/
abbrev asks : Act₃ := (2, .mutex (.acquire (5, 0) [Scripts.cell]), .none)

/-- **CF-T35** (B7.15; B7.18): 2 waits for the lock when the creator signals its token. The signal changes nothing of the wait: the request is still legal, and still not enabled. Only the release by 1 enables it. Then 2 makes the control that comes after, and its load can read the publication, or miss it: nothing orders the store before it. -/
theorem signal_and_wait : Did waiting₁ (Awaiting asks) ∧ Did (waiting₁ ++ [asks, (0, .store 1 3 (some .release) [1], .none)]) (Awaiting asks) ∧
    Did (waiting₁ ++ [asks, (0, .store 1 3 (some .release) [1], .none), (1, .mutex (.unlock (4, 0) (7, 4)), .none), asks, (2, .observe 6 3 .acquire, .val 1)]) (fun st => st.L.reg.map (·.grant) = [some 8]) ∧
    Did (waiting₁ ++ [asks, (0, .store 1 3 (some .release) [1], .none), (1, .mutex (.unlock (4, 0) (7, 4)), .none), asks, (2, .observe 6 3 .acquire, .val 0)]) (fun st => st.L.reg.map (·.grant) = [some 8]) :=
  ⟨did (by decide +kernel), did (by decide +kernel), did (by decide +kernel), did (by decide +kernel)⟩

/-! ## The classes of the accesses (CF-T51, HC-08; B7.22) -/

/-- **The orders of a comparison are checked before its branch is known** (B7.22; S2 C40): `release` and `acq_rel` are no orders of a failure, whatever the order of the success, and a comparison that has them is refused even if it would succeed. The order of the success is checked apart. -/
theorem comparison_orders : (∀ sc, ¬ CasOrdersOK sc .release ∧ ¬ CasOrdersOK sc .acqRel) ∧ CasOrdersOK .relaxed .acquire ∧ CasOrdersOK .acqRel .relaxed ∧
    ∀ {st : Shared} {c a p e n : Nat} {sc : MemOrder} {q : Θt.CmpOp}, ¬ Legal c (.cas a p sc .release q e n : Demand Θt) st :=
  ⟨fun sc => by cases sc <;> decide, by decide, by decide, fun h => (cas_orders h).2.1⟩

/-- The token, the place 3, has the content 0. -/
def token : List Act₃ := [(0, .bootEnter [] [Scripts.cell, (some 0, 0), (some 0, 0), Scripts.cell], .none), (0, .write 1 3 [0], .none)]

/-- **A failure and a success on one leaf** (B7.22; S2 C37, C39), with a relaxed success and an `acquire` failure: the failure expects 1 and reads 0, and changes nothing; the success expects 0, reads it and stores 4, which a load reads then. -/
theorem comparison_branches (q : Θt.CmpOp) : Did (token ++ [(0, .cas 1 3 .relaxed .acquire q 1 4, .cas 0 false), (0, .observe 1 3 .acquire, .val 0)]) (fun _ => True) ∧ Did (token ++ [(0, .cas 1 3 .relaxed .acquire q 0 4, .cas 0 true), (0, .observe 1 3 .acquire, .val 4)]) (fun _ => True) := by
  cases q <;> exact ⟨did (by decide +kernel), did (by decide +kernel)⟩

/-- Four leaves: 0 and 3 are `Atomic`, 1 is `Synchronized`, and 2 is `Atomic` without any byte. The contract gives `comp` for a composite store. -/
def mixed (comp : List Nat → Option (List Nat)) : KShared :=
  { capK [] (fun _ _ _ => True) with SharedDiscipline := fun l => if l = 0 ∨ l = 3 then some (.atomic 4 4) else if l = 1 then some .synchronized else if l = 2 then some (.atomic 0 1) else none, CompositeContract := comp }

/-- **The leaves of a write** (HC-08; B7.22; S2 C38–C39). An RMW takes one `Atomic` leaf: it is refused with a `Synchronized` one beside, whatever its order, and accepted alone. A store of no leaf has no order; with one, it is refused. A store of an `Atomic` leaf has an order of its row; one of a `Synchronized` leaf has none. Two `Atomic` leaves, or a leaf without any byte, are refused; one `Atomic` leaf
and one `Synchronized` leaf need a composite contract. -/
theorem write_classes : (∀ comp ord v, ¬ WriteDisciplineOK (mixed comp) [0, 1] ord (.rmw v)) ∧ (∀ comp v, WriteDisciplineOK (mixed comp) [0] (some .relaxed) (.rmw v)) ∧
    (WriteDisciplineOK (mixed fun _ => none) [] none .store ∧ ¬ WriteDisciplineOK (mixed fun _ => none) [] (some .release) .store) ∧
    (WriteDisciplineOK (mixed fun _ => none) [0] (some .release) .store ∧ ¬ WriteDisciplineOK (mixed fun _ => none) [0] (some .acquire) .store ∧ ¬ WriteDisciplineOK (mixed fun _ => none) [0] none .store) ∧
    (WriteDisciplineOK (mixed fun _ => none) [1] none .store ∧ ¬ WriteDisciplineOK (mixed fun _ => none) [1] (some .release) .store) ∧ (∀ ord, ¬ WriteDisciplineOK (mixed fun _ => some [0, 3]) [0, 3] ord .store) ∧ (∀ ord, ¬ WriteDisciplineOK (mixed fun _ => none) [2] ord .store) ∧
    ¬ WriteDisciplineOK (mixed fun _ => none) [0, 1] (some .release) .store ∧ WriteDisciplineOK (mixed fun _ => some [1, 0]) [0, 1] (some .release) .store := by
  refine ⟨fun _ _ _ ⟨_, _, _, h, _⟩ => (by cases h), fun _ _ => ⟨0, 4, 4, rfl, rfl, by decide, trivial⟩, by decide, by decide, by decide, fun ord => ?_, fun ord => ?_, by decide, by decide⟩
  · rcases ord with _ | o
    · decide
    · cases o <;> decide
  · rcases ord with _ | o
    · decide
    · cases o <;> decide

/-! ## A `Confined` leaf (B7.22) -/

/-- The leaf 0 is `Confined`. -/
def closed₀ : KShared := { capK [] (fun _ _ _ => True) with SharedDiscipline := fun l => if l = 0 then some .confined else none }

/-- The entry yields a right on the leaf 0, in the mode `md`. -/
def yielding (md : Mode) : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 md, .none), (0, .launch [1] [] [], .none)]

theorem attr_live {S : SC} {reg : SyncReg} {c u : Nat} {md : Mode} (h : CapAttr S reg c u md) : S.Live c := by
  induction h with
  | base _ _ _ _ _ hf => exact SC.live_of_stk (List.ne_nil_of_mem hf)
  | held _ _ _ _ _ _ _ ih => exact ih

/-- With at most two contexts, it is enough to look at both. -/
theorem confined_two {st : Shared} (hn : st.S.C.length ≤ 2) (h : cap st.S st.L.reg 0 0 = none ∨ cap st.S st.L.reg 1 0 = none) : ConfinedOnce closed₀ st := fun l hl c c' hc hc' => by
  have h₀ : l = 0 := Decidable.byContradiction fun hne => by
    have hl : (if l = 0 then some Discipline.confined else none) = some .confined := hl
    rw [ite_eq_right hne] at hl; cases hl
  subst h₀
  have lt : ∀ {c}, cap st.S st.L.reg c 0 ≠ none → c < 2 := fun {c} hc => by
    obtain ⟨m, x, -, hx, -⟩ := cap_present hc
    exact Nat.lt_of_lt_of_le (lifeOf_ne_none.1 (by rw [live_iff_life.1 (attr_live hx)]; nofun)) hn
  have h₁ := lt hc
  have h₂ := lt hc'
  rcases h with h | h
  · have e : ∀ {c}, c < 2 → cap st.S st.L.reg c 0 ≠ none → c = 1 := fun {c} hlt hc => (show c = 0 ∨ c = 1 by omega).resolve_left fun e => hc (e ▸ h)
    rw [e h₁ hc, e h₂ hc']
  · have e : ∀ {c}, c < 2 → cap st.S st.L.reg c 0 ≠ none → c = 0 := fun {c} hlt hc => (show c = 0 ∨ c = 1 by omega).resolve_right fun e => hc (e ▸ h)
    rw [e h₁ hc, e h₂ hc']

/-- **B7.22** (S2 C35): an observation of a `Confined` leaf that is yielded leaves an observation to the creator: two contexts have a capability at once, and the discipline refuses it, whereas the kernel accepts the creation. In `Modify`, the creator has none as long as the task has not given it back, and it has one after. -/
theorem confined_leaf : Did (yielding .observe) (fun st => (cap st.S st.L.reg 0 0 ≠ none ∧ cap st.S st.L.reg 1 0 ≠ none) ∧ ¬ ConfinedOnce closed₀ st) ∧ Did (yielding .modify) (fun st => cap st.S st.L.reg 0 0 = none ∧ ConfinedOnce closed₀ st) ∧
    Did (yielding .modify ++ [(1, .finish, .none), (0, .join 1, .none)]) (fun st => cap st.S st.L.reg 0 0 = some .modify ∧ ConfinedOnce closed₀ st) := by
  have H₁ : Did (yielding .observe) (fun st => cap st.S st.L.reg 0 0 ≠ none ∧ cap st.S st.L.reg 1 0 ≠ none) := did (by decide +kernel)
  have H₂ : Did (yielding .modify) (fun st => cap st.S st.L.reg 0 0 = none ∧ st.S.C.length ≤ 2) := did (by decide +kernel)
  have H₃ : Did (yielding .modify ++ [(1, .finish, .none), (0, .join 1, .none)]) (fun st => (cap st.S st.L.reg 0 0 = some .modify ∧ cap st.S st.L.reg 1 0 = none) ∧ st.S.C.length ≤ 2) := did (by decide +kernel)
  exact ⟨⟨H₁.1, H₁.2, fun h => absurd (h 0 rfl 0 1 H₁.2.1 H₁.2.2) (by decide)⟩, ⟨H₂.1, H₂.2.1, confined_two H₂.2.2 (.inl H₂.2.1)⟩, H₃.1, H₃.2.1.1, confined_two H₃.2.2 (.inr H₃.2.1.2)⟩

end Ern.Corpus.ControlFlow.Scripted
