import Ern.Corpus.ControlFlowPaths

/-!
# Control flow corpus: the executions of a program with several contexts (test module)

A schedule gives the context of each group of transitions (B1.1.7). `stroll` computes it, if each transition is ready; `Strolled` says that it is an execution of the machine, gives its operations, each with its context, and what holds of its last configuration. It only proposes a schedule: the acceptance of a program says nothing of which one is taken.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Paths

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- A readable form of the operations: those of one context (`Event`), the O2, and those of the concurrency (S2 C4, C5, C7, C8, C13, C16–C18, C37–C40). -/
inductive Stride where
  | did (e : Event)
  | launch (d : Nat) (ps : List Nat) (vs : List (Nat × Nat))
  | finish
  | join (d : Nat)
  | see (p v : Nat)
  | store (p : Nat) (vs : List Nat)
  | create (p : Nat)
  | acquire (p : Nat)
  | unlock (p g : Nat)
  | recover (p : Nat)
  | split (a : Nat) (rs : List (List Nat))
deriving DecidableEq, Repr

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

def strideOf (S : SC) (d : Demand (capΘ at4 sat ends)) (o : Obs) : Stride := match d with
  | .launch ps _ vs => .launch S.C.length ps (vs.map fun v => (v.1, v.2.1))
  | .finish => .finish
  | .join d => .join d
  | .observe _ p _ => .see p (match o with | .val v => v | _ => 0)
  | .store _ p _ vs => .store p vs
  | .mutex (.create m) => .create m.2
  | .mutex (.acquire m _) => .acquire m.2
  | .mutex (.unlock m g) => .unlock m.2 g.1
  | .mutex (.recover m) => .recover m.2
  | .split a _ rs => .split a rs
  | d => .did (eventOf d o)

/-- The operations of a history, in order, each with its context: the values and the pure operations are left out. -/
def stridesOf (h : List (Config (Ctl (capΘ at4 sat ends) Empty) × Act (capΘ at4 sat ends) Empty)) : List (Nat × Stride) := h.filterMap fun p => match p.2 with
  | .op _ (.core (.pure _ _)) _ _ _ | .op _ (.core (.value _ _)) _ _ _ => none
  | .op c (.core d) o _ _ => some (c, strideOf p.1.st.S d o)
  | .trap c => some (c, .did .trap)
  | .exhausted c => some (c, .did .exhausted)
  | _ => none

/-- The observation of the next request of the context `c`: the contents of its place in the state. -/
def expects (P : Program (capΘ at4 sat ends) Empty) (c : Nat) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Obs := match σ.Q c with
  | none => .none
  | some q => match tauStep q, request P q with
    | none, some (.core (.readV _ p)) | none, some (.core (.follow _ p _)) => .content ((region σ.st.S p).map fun l => (σ.st.V l).getD 0)
    | none, some (.core (.observe _ p _)) | none, some (.core (.rmw _ p _ _ _)) => .val (((region σ.st.S p).head?.bind σ.st.V).getD 0)
    | _, _ => .none

/-- The state after a transition, in evaluated form if the transition is an operation: a local one leaves it as it is. -/
def refresh {Θ : Contracts} {β : Type} (a : Act Θ Empty) (st : Shared) (k : Shared → β) : β := match a with
  | .op _ (.core (.pure _ _)) _ _ _ | .op _ (.core (.value _ _)) _ _ _ => k st
  | .op _ _ _ _ _ => force st k
  | _ => k st

theorem refresh_eq {Θ : Contracts} {β : Type} (a : Act Θ Empty) (st : Shared) (k : Shared → β) : refresh a st k = k st := by
  unfold refresh; split <;> first | rfl | exact Force.eq _ _

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- These transitions in one pass, if each is ready, with their operations, the last one first, and the last configuration. -/
def stroll (P : Program (capΘ at4 sat ends) Empty) (m : Mach) : List Nat → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Stride) → Option (List (Nat × Stride) × Config (Ctl (capΘ at4 sat ends) Empty))
  | [], σ, l => some (l, σ)
  | c :: cs, σ, l => if Ready P m c (expects P c σ) σ then
      refresh (advance P c (expects P c σ) σ).1 (advance P c (expects P c σ) σ).2.st fun st => stroll P m cs ⟨(advance P c (expects P c σ) σ).2.Q, st⟩ (stridesOf [(σ, (advance P c (expects P c σ) σ).1)] ++ l)
    else none

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
theorem strides_one (x : Config (Ctl (capΘ at4 sat ends) Empty) × Act (capΘ at4 sat ends) Empty) : (stridesOf [x]).reverse = stridesOf [x] := by
  unfold stridesOf; simp only [List.filterMap_cons, List.filterMap_nil]; split <;> rfl

/-- The transitions of the contexts `cs`, one for each. -/
def paces (P : Program (capΘ at4 sat ends) Empty) : List Nat → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Obs)
  | [], _ => []
  | c :: cs, σ => (c, expects P c σ) :: paces P cs (advance P c (expects P c σ) σ).2

theorem stroll_spec {P : Program (capΘ at4 sat ends) Empty} {m : Mach} : ∀ {cs : List Nat} {σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)} {l l' : List (Nat × Stride)}, stroll P m cs σ l = some (l', σ') →
    Runs P m σ (paces P cs σ) ∧ l'.reverse = l.reverse ++ stridesOf (trace P σ (paces P cs σ)) ∧ after P σ (paces P cs σ) = σ'
  | [], σ, σ', l, l', h => by cases h; exact ⟨trivial, by simp [paces, trace, stridesOf], rfl⟩
  | c :: cs, σ, σ', l, l', h => by
    unfold stroll at h
    split at h
    · rename_i hr
      rw [refresh_eq] at h
      obtain ⟨h₁, h₂, h₃⟩ := stroll_spec h
      refine ⟨⟨hr, h₁⟩, ?_, h₃⟩
      rw [h₂, List.reverse_append, strides_one, List.append_assoc]
      congr 1
      show _ = stridesOf ((σ, _) :: trace P _ _)
      unfold stridesOf
      rw [← List.filterMap_append]; rfl
    · cases h

/-- **An execution of the machine `m`** (B1.1.7) from the start of `P`, whose operations are `l`, and whose last configuration satisfies `φ`. -/
def Strolled (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (l : List (Nat × Stride)) (φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ stridesOf h = l ∧ φ σ

/-- The contexts of a schedule by groups. -/
def rounds (l : List (Nat × Nat)) : List Nat := l.flatMap fun x => List.replicate x.2 x.1

/-- One pass of the schedule on the machine with typed observations decides it for both machines. -/
theorem strolled {P : Program (capΘ at4 sat ends) Empty} {m : Mach} (cs : List (Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (stroll P .typed (rounds cs) P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Strolled P m l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := stroll_spec h₁
  simp only [Prod.mk.injEq] at h₂
  refine ⟨_, _, runs_run (runs_any m h₃), ?_, by rw [h₅]; exact of_decide_eq_true h₂.2⟩
  rw [← h₂.1, h₄]; rfl

end

end Ern.Corpus.ControlFlow.Paths
