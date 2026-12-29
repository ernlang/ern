import Ern.Corpus.ControlFlowBase
import Ern.Corpus.ControlFlowForce

/-!
# Control flow corpus: the evaluation of an execution of context 0 (test module)

* `playing`: `n` transitions of context 0 alone, in one pass, with the observation `v` for each observed Atomic leaf and the content of `V` for each ordinary read;
* `playing_run`: a result is the end of an execution of the machine.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {at4 : List Nat}

/-- What the next request of context 0 observes. -/
def peeked (P : Program (wΘ at4) Empty) (v : Nat) (σ : Config (Ctl (wΘ at4) Empty)) : Obs := match σ.Q 0 with
  | none => .none
  | some q => match tauStep q, request P q with
    | none, some (.core (.readV _ p)) | none, some (.core (.follow _ p _)) => .content ((region σ.st.S p).map fun l => (σ.st.V l).getD 0)
    | none, some (.core (.observe _ _ _)) => .val v
    | _, _ => .none

/-- `n` transitions of context 0 alone, if each is ready. -/
def playing (P : Program (wΘ at4) Empty) (m : Mach) (v : Nat) : Nat → Config (Ctl (wΘ at4) Empty) → Option (Config (Ctl (wΘ at4) Empty))
  | 0, σ => some σ
  | n + 1, σ => if Ready P m 0 (peeked P v σ) σ then
      force (advance P 0 (peeked P v σ) σ).2.st fun st => playing P m v n ⟨(advance P 0 (peeked P v σ) σ).2.Q, st⟩
    else none

theorem playing_run {P : Program (wΘ at4) Empty} {m : Mach} {v : Nat} : ∀ {n : Nat} {σ σ' : Config (Ctl (wΘ at4) Empty)}, playing P m v n σ = some σ' →
    ∃ h, Run (Step P (Ext.empty (wΘ at4)) m) (.running σ) h (.running σ')
  | 0, _, _, h => by cases h; exact ⟨[], .nil _⟩
  | n + 1, σ, σ', h => by
    unfold playing at h
    split at h
    · rename_i hr
      rw [Force.eq] at h
      obtain ⟨h', hr'⟩ := playing_run h
      exact ⟨_ :: h', .cons (advance_step hr) hr'⟩
    · cases h

/-- Each configuration of this execution is the result of fewer transitions. -/
theorem playing_seen {P : Program (wΘ at4) Empty} {m : Mach} {v : Nat} : ∀ {n : Nat} {σ σ' : Config (Ctl (wΘ at4) Empty)}, playing P m v n σ = some σ' →
    ∃ h, Run (Step P (Ext.empty (wΘ at4)) m) (.running σ) h (.running σ') ∧ ∀ x ∈ h, ∃ k < n, playing P m v k σ = some x.1
  | 0, _, _, h => by cases h; exact ⟨[], .nil _, nofun⟩
  | n + 1, σ, σ', h => by
    unfold playing at h
    split at h
    · rename_i hr
      rw [Force.eq] at h
      obtain ⟨h', hr', hk⟩ := playing_seen h
      refine ⟨_ :: h', .cons (advance_step hr) hr', fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨0, Nat.succ_pos _, rfl⟩
      · obtain ⟨k, hk', e⟩ := hk x hx
        exact ⟨k + 1, Nat.succ_lt_succ hk', by unfold playing; rw [ite_eq_left hr, Force.eq]; exact e⟩
    · cases h

/-- The transitions of this execution. -/
def played (P : Program (wΘ at4) Empty) (v : Nat) : Nat → Config (Ctl (wΘ at4) Empty) → List (Act (wΘ at4) Empty)
  | 0, _ => []
  | n + 1, σ => (advance P 0 (peeked P v σ) σ).1 :: force (advance P 0 (peeked P v σ) σ).2.st fun st => played P v n ⟨(advance P 0 (peeked P v σ) σ).2.Q, st⟩

theorem playing_acts {P : Program (wΘ at4) Empty} {m : Mach} {v : Nat} : ∀ {n : Nat} {σ σ' : Config (Ctl (wΘ at4) Empty)}, playing P m v n σ = some σ' →
    ∃ h, Run (Step P (Ext.empty (wΘ at4)) m) (.running σ) h (.running σ') ∧ h.map Prod.snd = played P v n σ
  | 0, _, _, h => by cases h; exact ⟨[], .nil _, rfl⟩
  | n + 1, σ, σ', h => by
    unfold playing at h
    split at h
    · rename_i hr
      rw [Force.eq] at h
      obtain ⟨h', hr', e⟩ := playing_acts h
      exact ⟨_ :: h', .cons (advance_step hr) hr', by unfold played; rw [Force.eq, List.map_cons, e]⟩
    · cases h

end Ern.Corpus.ControlFlow
