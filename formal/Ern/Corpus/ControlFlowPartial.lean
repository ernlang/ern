import Ern.ControlFlow.Composition
import Ern.Corpus.ControlFlowCutShort

/-!
# Control flow corpus: a read that is cut, with the content of the machine and with another one (test module)

* `torn_content`: for any program, an ordinary leaf that an interrupted read has read has the content of the state (B1.4.6–8; B8.3; S1 O9.3);
* `torn_accepted`, `torn_refused`: a read of two leaves with the contents 5 and 6, cut after the first one. The observation 5, 6 is one of the program; the observation 7, 6 is none, and everything else is the same: the request is pending, the operation could succeed, and nothing follows.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Partial

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Events

/-- **A cut read reads the contents of the machine** (B1.4.6–8; B8.3). -/
theorem torn_content {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} (h : Attended P m cfg acts more) {i c a p n : Nat} {vs : List Nat} {st st' : Shared} (hi : more i = some (.begun c (.readV a p) (.content vs) st st' n)) {l : Nat}
    (hl : l ∈ region st.S p) (ho : Ordinary Θ l) : assoc (region st.S p) vs l = st.V l := ((h.seen _ _ _ _ _ _ _ hi).2 l hl).1 ho

/-- A place with two leaves, and its contents. -/
def paired : List (Deed [] (fun _ _ _ => True) fun _ _ _ => True) := [(0, .bootEnter [] [(none, 0), (some 0, 0), (some 0, 0)], .none), (0, .write 0 0 [5, 6], .none)]

/-- The configuration where the initial context reads this place. -/
def reading : Config (Ctl (capΘ [] (fun _ _ _ => True) fun _ _ _ => True) Empty) := ⟨fun c => if c = 0 then some { phase := .entry, env := Roles.look [(1, .desig 0 0)], cur := .run (once (.readV (.var 1))) } else none, stateAt paired (origin [] blank) 2⟩

/-- The read of the values `vs`, cut after its first access. -/
def torn (vs : List Nat) (i : Nat) : Option (Happening (capΘ [] (fun _ _ _ => True) fun _ _ _ => True)) := if i = 0 then some (.begun 0 (.readV 0 0) (.content vs) reading.st (effect (Θ := capΘ [] (fun _ _ _ => True) fun _ _ _ => True) 0 (.readV 0 0) (.content vs) reading.st) 1) else none

/-- What the two readings have in common (B7.12; B7.23–25). -/
theorem torn_common (P : Program (capΘ [] (fun _ _ _ => True) fun _ _ _ => True) Empty) (v : Nat) : ∀ i c d o st st' n, torn [v, 6] i = some (.begun c d o st st' n) → st = reading.st ∧ (∃ q, reading.Q c = some q ∧ request P q = some (.core d)) ∧ (∃ w, Succ c d st o w st') := by
  have hd : Doable (at4 := []) (sat := fun _ _ _ => True) (ends := fun _ _ _ => True) (0, .readV 0 0, .content [5, 6]) reading.st := by decide +kernel
  intro i c d o st st' n h
  unfold torn at h
  split at h <;> cases h
  refine ⟨rfl, ⟨_, rfl, rfl⟩, _, ?_, hd.legal.2, ((kout_agrees (o := .content [v, 6]) ?_ hd.2.2.1).1 hd.legal.1 hd.2.2.2.2.not_fails _).2 rfl, rfl, rfl, rfl⟩ <;> rfl

/-- The events of the two readings: the first leaf, with the value that is observed. -/
theorem torn_events : (torn [5, 6] 0).map (reference _).events = some [(0, .read 1 5)] ∧ (torn [7, 6] 0).map (reference _).events = some [(0, .read 1 7)] := by decide +kernel

theorem torn_accepted (P : Program (capΘ [] (fun _ _ _ => True) fun _ _ _ => True) Empty) : Attended P .raw (fun _ => reading) (fun _ => none) (torn [5, 6]) := by
  have hc := torn_common P 5
  refine ⟨fun _ _ _ => rfl, fun i c d v st h => ?_, fun i c d o st st' n h => ?_, fun i c d o st st' h => ?_, fun i c d o st st' n h => ?_, fun i ws st h => ?_⟩
  · unfold torn at h; split at h <;> cases h
  · obtain ⟨h₁, h₂, h₃⟩ := hc _ _ _ _ _ _ _ h
    refine ⟨h₁, h₂, h₃, fun j hj => ⟨rfl, show (if j = 0 then _ else none) = none from ite_eq_right (by omega)⟩⟩
  · unfold torn at h; split at h <;> cases h
  · unfold torn at h
    split at h <;> cases h
    exact adm_of_check (by decide +kernel : AdmCheck .raw _ _ _ _)
  · unfold torn at h; split at h <;> cases h

/-- **A cut read cannot invent a content** (B1.4.6–8; S1 O9.3). -/
theorem torn_refused (P : Program (capΘ [] (fun _ _ _ => True) fun _ _ _ => True) Empty) : ¬ Attended P .raw (fun _ => reading) (fun _ => none) (torn [7, 6]) := fun h => by
  have := torn_content h (i := 0) (st := reading.st) (p := 0) rfl (l := 1) (by decide +kernel) (by decide +kernel)
  revert this; decide +kernel

end Ern.Corpus.ControlFlow.Partial
