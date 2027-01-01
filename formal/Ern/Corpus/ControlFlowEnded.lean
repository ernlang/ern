import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: the end of the entry (test module)

B1.6, B5.9.1–2, on both machines: an entry that delivers a status with a channel to the base; three statuses that are not autonomous, for a duty, for a dependency and for a stored authority of their payload, which no acceptance allows; and a pin of the base after a normal end. The accepted
program is in `Ern/Corpus/ControlFlowHosted.lean`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## An entry with a status (B1.6; B5.9.1; B5-T16) -/

/-- The place where the entry prepares its status: the pair 8, through its root authority 8. -/
abbrev TS : ResultSlot Θk := slotAt 8 8

/-- The status is the pair 3 of the base, with the result authority 4. -/
def status : Status := { a := 8, p := 8, r := 4, d := 3, shape := pair, channel := some twoWay }

/-- The base has two places, the device 2 and the pair 3. The boot derives the authority 4 on this pair and the authority 5 on the device, and yields both to the entry, whose frame has a provider, a slot and the pair 8. The name 10 designates the device, and 7 the slot. -/
def hosted (p : PlanK) (fs : List FuncK) : Program Θk Empty where
  statics := [((none, none, 0), false), ((none, none, 0), false), ((none, none, 0), true), ((none, none, 0), false), ((some 3, none, 0), false), ((some 3, none, 0), false)]
  initV := fun _ => none
  initObs := fun l => if l = 2 then some 0 else none
  prep := [(3, [4, 5], .modify), (2, [2], .observe)]
  params := [4, 5]
  locals := Func.joined 6 [leaf, leaf, pair]
  entryEnv := fun n => if n = 10 then some (.desig 5 2) else if n = 7 then some (.desig 7 7) else none
  entry := .block 90 none (.scope { id := 1 } p)
  funs := fs
  status := some status

/-- `return ::Err(5)`. -/
abbrev failing (v : Nat) : PlanK := (builds TS .failure v 0).plan TS twoWay

/-- `try ask(io); return ::Ok(1)`, with the storage of the call in the frame of the entry. -/
def trying : PlanK := .seq (once (.write (.lit (.desig 6 6)) (datum 0))) (.seq
  (tries TS { asking 70 with storage := ⟨.lit (.desig 6 6), .lit (.desig 7 7), pair, [(70, 0), (71, 1), (72, 2)]⟩ } [] 1) ((builds TS .success 1 0).plan TS twoWay))

/-- B5-T16, B5.9.1: the entry propagates the error of `ask` to its status by `try`: the delivery to the base by the authority 4, the O7 of the entry, then the record of the completion. -/
theorem status_error (m : Mach) : Walked (hosted trying [ask]) m [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .write 6 6 [0], .open 3, .derive 5 2 .observe, .derive 9 11 .modify, .enter [10, 11] 4, .write 12 14 [0],
      .swap 2 false, .write 13 17 [5], .write 13 16 [2], .move 13 15 11 11, .exit, .read 9 12, .move 9 13 8 10, .write 8 9 [2], .free 11, .move 8 8 4 3,
      .exit] (fun σ => standing σ = some (.completed, [0], 0) ∧ pair.locate σ.st.S.P 3 1 = some 4 ∧ σ.st.V 4 = some 2 ∧ σ.st.V 5 = some 5) := by
  refine walked 82 [false] ?_
  decide +kernel

/-- The same program on a success. -/
theorem status_success (m : Mach) : Walked (hosted trying [ask]) m [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .write 6 6 [0], .open 3, .derive 5 2 .observe, .derive 9 11 .modify, .enter [10, 11] 4, .write 12 14 [0],
      .swap 2 true, .write 13 17 [1], .write 13 16 [7], .move 13 15 11 11, .exit, .read 9 12, .free 11, .write 8 10 [1], .write 8 9 [7], .move 8 8 4 3, .exit] (fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.V 4 = some 7) := by
  refine walked 82 [true] ?_
  decide +kernel

/-- B5-T16: the payload has a due duty. The delivery and the O7 of the entry are legal, since the base survives; the status is not autonomous (`owing_never`). -/
theorem status_owing (m : Mach) : Walked (hosted (failing 99) []) m [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .write 8 10 [99], .write 8 9 [2], .move 8 8 4 3,
      .exit] (fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.V 5 = some 99) := by
  refine walked 25 [] ?_
  decide +kernel

/-- The payload depends on the device. -/
def attached : PlanK := .seq (failing' (once (.depend (.lit (.desig 8 10)) (.var 10)))) .skip where
  failing' (p : PlanK) : PlanK := steps [once (.write (.lit (.desig 8 10)) (datum 5)), p, once (.write (.lit (.desig 8 9)) (datum 2)), .exit ⟨90, .error, 0⟩ none]

/-- B5-T16: the payload depends on the device: after the O7 its anchor is a root of the base. -/
theorem status_attached (m : Mach) : Walked (hosted attached []) m [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .write 8 10 [5], .depend 10 5, .write 8 9 [2], .move 8 8 4 3,
      .exit] (fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.S.D 5 ≠ []) := by
  refine walked 24 [] ?_
  decide +kernel

/-- The payload contains an authority on the device. -/
def storing : PlanK := steps [once (.derive (.var 10) .observe) (some 50), once (.install (.var 50) (.lit (.desig 8 10))), once (.write (.lit (.desig 8 9)) (datum 2)), .exit ⟨90, .error, 0⟩ none]

/-- B5-T16: the payload contains an active authority on the device. -/
theorem status_holding (m : Mach) : Walked (hosted storing []) m [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .derive 5 2 .observe, .install 9 10, .write 8 9 [2], .move 8 8 4 3,
      .exit] (fun σ => standing σ = some (.completed, [0], 0) ∧ ∃ y ∈ σ.st.S.A, y.active = true ∧ y.holder = .place 5) := by
  refine walked 22 [] ?_
  decide +kernel

/-- What an autonomous status satisfies on its payload, the part 5 of the base (B1.6; B5.9.1): no due duty, no anchor, and no authority. -/
theorem autonomous_part {st : Shared} (h : Autonomous (Θ := Θk) st 3) (hp : partOf st.S.P 5 3) (hu : st.S.flat.Usable 5) : owed ⟨0, st⟩ (partAt st 5) .exit ∧ st.S.D 5 = [] ∧ ∀ y ∈ st.S.A, y.active = true → y.holder ≠ .place 5 := by
  obtain ⟨h₁, h₂, h₃⟩ := h.bare 5 (.inl hp) hu
  refine ⟨h₁ 0 .exit, h₂, fun y hy => ?_⟩
  obtain ⟨a, ha⟩ := List.getElem?_of_mem hy
  exact h₃ a y ha

/-- A program whose status is not autonomous in the base, after the O7 of its entry, is accepted in no domain of facts. -/
theorem status_never {P : Program Θk Empty} {m : Mach} {l : List Event} (hs : P.status = some status) (h : Walked P m l fun σ => standing σ = some (.completed, [0], 0) ∧ (partOf σ.st.S.P 5 3 ∧ σ.st.S.flat.Usable 5) ∧
    ¬ (owed ⟨0, σ.st⟩ (partAt σ.st 5) .exit ∧ σ.st.S.D 5 = [] ∧ ∀ y ∈ σ.st.S.A, y.active = true → y.holder ≠ .place 5)) (D : Dom Θk Empty) (hb : P.Bars false true := by decide) : ¬ SafeAccepted D (Ext.empty Θk) m P := fun hS => by
  obtain ⟨h, σ, hr, -, hst, ⟨hp, hu⟩, hn⟩ := h
  obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.1 hst
  exact hn (autonomous_part (accepted_status hS hs hr (hb.unlaunched hr) hq (.inr (congrArg Prod.fst hq'))).1 hp hu)

/-- The first condition that fails is the absence of a due duty, on the payload, which is a part of the status. -/
theorem owing_never (m : Mach) (D : Dom Θk Empty) : ¬ SafeAccepted D (Ext.empty Θk) m (hosted (failing 99) []) := status_never (l := [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .write 8 10 [99], .write 8 9 [2], .move 8 8 4 3, .exit]) rfl (by
  refine walked 25 [] ?_
  decide +kernel) D

/-- The first condition that fails is the absence of a dependency. -/
theorem attached_never (m : Mach) (D : Dom Θk Empty) : ¬ SafeAccepted D (Ext.empty Θk) m (hosted attached []) := status_never (l := [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .write 8 10 [5], .depend 10 5, .write 8 9 [2], .move 8 8 4 3, .exit]) rfl (by
  refine walked 24 [] ?_
  decide +kernel) D

/-- The first condition that fails is the absence of a stored authority. -/
theorem holding_never (m : Mach) (D : Dom Θk Empty) : ¬ SafeAccepted D (Ext.empty Θk) m (hosted storing []) := status_never (l := [.boot 3 [4, 5] .modify, .boot 2 [2] .observe, .enter [4, 5] 5, .derive 5 2 .observe, .install 9 10, .write 8 9 [2], .move 8 8 4 3, .exit]) rfl (by
  refine walked 22 [] ?_
  decide +kernel) D

/-! ## A pin of the base (B5.9.2) -/

/-- The entry pins the place 0 of the base, through an authority that the boot has derived, and ends. -/
def anchoring : Program Θk Empty where
  statics := [((none, none, 0), true)]
  initV := fun l => if l = 0 then some 1 else none
  prep := [(0, [0], .modify)]
  params := [1]
  locals := []
  entryEnv := fun n => if n = 10 then some (.desig 1 0) else none
  entry := once (.pin (.var 10)) (some 11)

/-- B5.9.2, complement of CF-T61: the terminal configuration is normal, and a pin of the base is active: a normal end is not the absence of external commitments. The base survives the O7 of the entry, so S1 §73.3 says nothing of this leaf. The part of CF-T61 with a live child is not here. -/
theorem base_pinned (m : Mach) : Walked (anchoring) m [.boot 0 [0] .modify, .enter [1] 0, .pin 0, .exit] (fun σ => standing σ = some (.completed, [0], 0) ∧ σ.st.S.pins.map (·.active) = [true]) := by
  refine walked 5 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
