import Ern.ControlFlow.Sequential
import Ern.Corpus.ControlFlowComplete
import Ern.Corpus.ControlFlowForce
import Ern.Corpus.ControlFlowClauses
import Ern.ControlFlow.Outcomes

/-!
# Control flow corpus: the executions of a program that can fail (test module)

An execution of context 0 alone, for any contracts of the witnesses, whose exchanges with a shared cell succeed or fail as the witness chooses (B1.4.6–8; B1.1.7): `Walked` says that it is one of the machine, gives its operations, and what holds of its last
configuration. `Stopped` says besides that the next request is refused.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Paths

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- A readable form of the operations: the authorities and the places that they name, and the answer of an exchange. -/
inductive Event where
  | enter (ps : List Nat) (n : Nat)
  | exit
  | read (a p : Nat)
  | write (a p : Nat) (vs : List Nat)
  | swap (p : Nat) (b : Bool)
  | endV (p : Nat)
  | derive (a p : Nat) (m : Mode)
  | boot (a : Nat) (ls : List Nat) (m : Mode)
  | release (a : Nat)
  | move (a p b q : Nat)
  | depend (q x : Nat)
  | install (x p : Nat)
  | open (n : Nat)
  | free (p : Nat)
  | pin (p : Nat)
  | unpin (p : Nat)
  | trap
  | exhausted
  | other
deriving DecidableEq, Repr

/-- The requests of this form are among those whose conditions are listed (`Calls.Listed`). -/
def Event.listed : Event → Bool
  | .enter _ _ | .exit | .read _ _ | .write _ _ _ | .endV _ | .derive _ _ _ | .release _ | .move _ _ _ _ | .depend _ _ | .install _ _ | .open _ | .free _ => true
  | _ => false

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

def eventOf (d : Demand (capΘ at4 sat ends)) (o : Obs) : Event := match d with
  | .bootEnter ps ls => .enter ps ls.length
  | .enter ps s => .enter ps s.length
  | .bootExit | .exit => .exit
  | .readV a p | .follow a p _ => .read a p
  | .write a p vs => .write a p vs
  | .cas _ p _ _ _ _ _ => .swap p (match o with | .cas _ b => b | _ => false)
  | .endV p => .endV p
  | .derive a p m => .derive a p m
  | .bootDerive a ls m => .boot a ls m
  | .release a => .release a
  | .transfer a p b q => .move a p b q
  | .depend _ q x => .depend q x
  | .install x _ p => .install x p
  | .alloc _ _ s => .open s.length
  | .free p _ => .free p
  | .pin _ p => .pin p
  | .unpin _ p _ => .unpin p
  | _ => .other

/-- The operations of a history, in order: the values and the pure operations are left out. -/
def eventsOf (h : List (Config (Ctl (capΘ at4 sat ends) Empty) × Act (capΘ at4 sat ends) Empty)) : List Event := h.filterMap fun p => match p.2 with
  | .op _ (.core (.pure _ _)) _ _ _ | .op _ (.core (.value _ _)) _ _ _ => none
  | .op _ (.core d) o _ _ => some (eventOf d o)
  | .trap _ => some .trap
  | .exhausted _ => some .exhausted
  | _ => none

/-- The observation of the next request of context 0: the contents of an ordinary leaf, or the next chosen answer of an exchange; with the answers that remain. -/
def foresee (P : Program (capΘ at4 sat ends) Empty) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) (a : List Bool) : Obs × List Bool := match σ.Q 0 with
  | none => (.none, a)
  | some q => match tauStep q, request P q with
    | none, some (.core (.readV _ p)) | none, some (.core (.follow _ p _)) => (.content ((region σ.st.S p).map fun l => (σ.st.V l).getD 0), a)
    | none, some (.core (.cas _ _ _ _ _ e _)) => (match a with | true :: _ => .cas e true | _ => .cas 0 false, a.tail)
    | _, _ => (.none, a)

/-- The schedule of `n` transitions of context 0 alone, with the answers `a`. -/
def schedule (P : Program (capΘ at4 sat ends) Empty) : Nat → List Bool → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Obs)
  | 0, _, _ => []
  | n + 1, a, σ => (0, (foresee P σ a).1) :: schedule P n (foresee P σ a).2 (advance P 0 (foresee P σ a).1 σ).2

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

/-- These transitions in one pass, if each is ready: the operations, the last one first, before those of `l`, and the last configuration. -/
def walk (P : Program (capΘ at4 sat ends) Empty) (m : Mach) : Nat → List Bool → Config (Ctl (capΘ at4 sat ends) Empty) → List Event → Option (List Event × Config (Ctl (capΘ at4 sat ends) Empty))
  | 0, _, σ, l => some (l, σ)
  | n + 1, a, σ, l => if Ready P m 0 (foresee P σ a).1 σ then
      force (advance P 0 (foresee P σ a).1 σ).2.st fun st => walk P m n (foresee P σ a).2 ⟨(advance P 0 (foresee P σ a).1 σ).2.Q, st⟩ (eventsOf [(σ, (advance P 0 (foresee P σ a).1 σ).1)] ++ l)
    else none

theorem walk_spec {P : Program (capΘ at4 sat ends) Empty} {m : Mach} : ∀ {n : Nat} {a : List Bool} {σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)} {l l' : List Event}, walk P m n a σ l = some (l', σ') →
    Runs P m σ (schedule P n a σ) ∧ l'.reverse = l.reverse ++ eventsOf (trace P σ (schedule P n a σ)) ∧ after P σ (schedule P n a σ) = σ'
  | 0, a, σ, σ', l, l', h => by cases h; exact ⟨trivial, by simp [schedule, trace, eventsOf], rfl⟩
  | n + 1, a, σ, σ', l, l', h => by
    unfold walk at h
    split at h
    · rename_i hr
      rw [Force.eq] at h
      obtain ⟨h₁, h₂, h₃⟩ := walk_spec h
      refine ⟨⟨hr, h₁⟩, ?_, h₃⟩
      have hm : ∀ x : Config (Ctl (capΘ at4 sat ends) Empty) × Act (capΘ at4 sat ends) Empty, (eventsOf [x]).reverse = eventsOf [x] := fun x => by
        unfold eventsOf; simp only [List.filterMap_cons, List.filterMap_nil]; split <;> rfl
      rw [h₂, List.reverse_append, hm, List.append_assoc]
      congr 1
      show _ = eventsOf ((σ, _) :: trace P _ _)
      unfold eventsOf
      rw [← List.filterMap_append]; rfl
    · cases h

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- What the machine with typed observations can do, the machine with raw observations can do too (B1.8). -/
theorem ready_any {P : Program (capΘ at4 sat ends) Empty} {c : Nat} {o : Obs} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} (h : Ready P .typed c o σ) (m : Mach) : Ready P m c o σ := by
  cases m with
  | typed => exact h
  | raw =>
    unfold Ready at h ⊢
    split at h
    · exact h
    · split at h
      · trivial
      · split at h
        · refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, ?_, h.2.2.2.2.2⟩
          have ha := h.2.2.2.2.1
          unfold AdmCheck at ha ⊢
          split at ha
          · exact ha
          · exact ha
          · exact ⟨nofun, ha.2⟩
          all_goals first | exact ha | exact fun h => (nomatch h)
        · exact h
        · exact h

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
theorem runs_any {P : Program (capΘ at4 sat ends) Empty} (m : Mach) : ∀ {ts : List (Nat × Obs)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)}, Runs P .typed σ ts → Runs P m σ ts
  | [], _, _ => trivial
  | _ :: _, _, h => ⟨ready_any h.1 m, runs_any m h.2⟩

/-- **An execution of the machine `m`** (B1.1.7) from the start of `P`, whose operations are `l`, and whose last configuration satisfies `φ`. -/
def Walked (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (l : List Event) (φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ eventsOf h = l ∧ φ σ

/-- One pass of `n` transitions of context 0 of the machine with typed observations, with the answers `a`, decides it for both machines. -/
theorem walked {P : Program (capΘ at4 sat ends) Empty} {m : Mach} (n : Nat) (a : List Bool) {l : List Event} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (walk P .typed n a P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Walked P m l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := walk_spec h₁
  simp only [Prod.mk.injEq] at h₂
  refine ⟨_, _, runs_run (runs_any m h₃), ?_, by rw [h₅]; exact of_decide_eq_true h₂.2⟩
  rw [← h₂.1, h₄]; rfl

/-- The pending request of context 0. -/
def pending (P : Program (capΘ at4 sat ends) Empty) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Option (Demand (capΘ at4 sat ends)) := match (σ.Q 0).bind (request P) with
  | some (.core d) => some d
  | _ => none

/-- The pending request of context 0 is `k`, and the first of its conditions that fails is `x`, in the order of Spec 1 (`conditions`): the previous ones hold. -/
def Refuses (P : Program (capΘ at4 sat ends) Empty) (k : Event) (x : Calls.At) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Prop :=
  (pending P σ).map (eventOf · .none) = some k ∧ ((pending P σ).bind fun d => Calls.firstOf (Calls.conditions σ.st.S 0 d)) = some x

instance (P : Program (capΘ at4 sat ends) Empty) (k : Event) (x : Calls.At) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Decidable (Refuses P k x σ) := by unfold Refuses; infer_instance

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- It is a refusal (B1.3). -/
theorem Refuses.rejects {P : Program (capΘ at4 sat ends) Empty} {k : Event} {x : Calls.At} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} (h : Refuses P k x σ) (hl : ∀ d, pending P σ = some d → Calls.Listed d) : Pending P (Ext.empty _) σ 0 .reject := by
  obtain ⟨d, hd, hf⟩ := Option.bind_eq_some_iff.1 h.2
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hf
  have hy' := List.find?_some hy
  have hl := hl d hd
  unfold pending at hd
  split at hd
  · rename_i d' hr
    cases hd
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
    refine ⟨q, _, hq, hr, fun hleg => ?_⟩
    have := (Calls.conditions_iff hl).2 hleg.1 y (List.mem_of_find?_eq_some hy)
    rw [this] at hy'; cases hy'
  · cases hd

/-- The pending request of context 0 is `k`; all the conditions of Spec 1 on it hold, and the termination contract refuses the end of a place that it ends (B2.3.2). -/
def Owes (P : Program (capΘ at4 sat ends) Empty) (k : Event) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Prop :=
  (pending P σ).map (eventOf · .none) = some k ∧ OptP (pending P σ) (fun d => Calls.firstOf (Calls.conditions σ.st.S 0 d) = none ∧ ¬ EndsMet 0 d σ.st) False

instance (P : Program (capΘ at4 sat ends) Empty) (k : Event) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Decidable (Owes P k σ) := by unfold Owes; infer_instance

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
theorem legal_ends {d : Demand (capΘ at4 sat ends)} {st : Shared} (h : Legal 0 d st) : EndsMet 0 d st := by
  cases d with
  | endV p => exact fun q hq => (Classical.em (Ended st.S 0 (.endV p : Demand (capΘ at4 sat ends)) q)).elim (fun he => .inl (h.2.2 q hq he)) .inr
  | free p a => exact fun q hq => (Classical.em (Ended st.S 0 (.free p a : Demand (capΘ at4 sat ends)) q)).elim (fun he => .inl (h.2.2 q hq he)) .inr
  | exit => exact fun q hq => (Classical.em (Ended st.S 0 (.exit : Demand (capΘ at4 sat ends)) q)).elim (fun he => .inl (h.2.2 q hq he)) .inr
  | finish => exact fun q hq => (Classical.em (Ended st.S 0 (.finish : Demand (capΘ at4 sat ends)) q)).elim (fun he => .inl (h.2.2 q hq he)) .inr
  | bootExit => exact fun q hq => (Classical.em (Ended st.S 0 (.bootExit : Demand (capΘ at4 sat ends)) q)).elim (fun he => .inl (h.2.2 q hq he)) .inr
  | release a => exact h.2.2
  | _ => trivial

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- It is a refusal (B1.3). -/
theorem Owes.rejects {P : Program (capΘ at4 sat ends) Empty} {k : Event} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} (h : Owes P k σ) : Pending P (Ext.empty _) σ 0 .reject := by
  obtain ⟨-, h⟩ := h
  cases hp : pending P σ with
  | none => rw [hp] at h; exact h.elim
  | some d =>
    rw [hp] at h
    unfold pending at hp
    split at hp
    · rename_i d' hr
      cases hp
      obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
      exact ⟨q, _, hq, hr, fun hleg => h.2 (legal_ends hleg)⟩
    · cases hp

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- **A program without launch that reaches a refused request is accepted in no domain of facts** (B1.7, B4.8), whatever its contracts are. -/
theorem never_accepted {P : Program (capΘ at4 sat ends) Empty} {m : Mach} {l : List Event} {k : Event} {x : Calls.At} (h : Walked P m l (Refuses P k x)) (hk : k.listed = true) (D : Dom (capΘ at4 sat ends) Empty) (hb : P.Bars false true := by decide) :
    ¬ SafeAccepted D (Ext.empty _) m P := fun hS => by
  obtain ⟨h, σ, hr, -, hx⟩ := h
  refine (accepted_run hS hr (hb.unlaunched hr) (c := 0)).1 (hx.rejects fun d hd => ?_)
  have := hx.1; rw [hd] at this
  cases Option.some.inj this
  cases d <;> first | trivial | cases hk

/-- Context 0 is at a call whose O6 is legal. -/
def AtCall (P : Program (capΘ at4 sat ends) Empty) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Prop := σ.st.L.reg = [] ∧ σ.st.L.ar = [] ∧ match pending P σ with
  | some (.enter ps s) => Check 0 (.enter ps s : Demand (capΘ at4 sat ends)) σ.st.S σ.st.V
  | _ => False

instance (P : Program (capΘ at4 sat ends) Empty) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Decidable (AtCall P σ) := by
  unfold AtCall
  have h₁ : Decidable (σ.st.L.reg = []) := decidable_of_iff (σ.st.L.reg.isEmpty = true) List.isEmpty_iff
  have h₂ : Decidable (σ.st.L.ar = []) := decidable_of_iff (σ.st.L.ar.isEmpty = true) List.isEmpty_iff
  have h₃ : Decidable (match pending P σ with | some (.enter ps s) => Check 0 (.enter ps s : Demand (capΘ at4 sat ends)) σ.st.S σ.st.V | _ => False) := by split <;> infer_instance
  infer_instance

/-- **An execution that the exhaustion of the stack stops** (B5.7.1; B1-D01): its operations are `l`, the stop follows them, and the configuration, which is kept, satisfies `φ`. -/
def Exhausted (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (l : List Event) (φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop) : Prop :=
  ∃ h σ, Run (Step P (Ext.empty _) m) (.running P.init) (h ++ [(σ, .exhausted 0)]) (.stopped σ) ∧ eventsOf (h ++ [(σ, .exhausted 0)]) = l ++ [.exhausted] ∧ φ σ

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- **At a call whose O6 is legal the stack can be exhausted** (B5.7.1): the execution goes on by the global stop, which adds no operation and keeps the configuration. -/
theorem Walked.exhausts {P : Program (capΘ at4 sat ends) Empty} {m : Mach} {l : List Event} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} (h : Walked P m l fun σ => AtCall P σ ∧ φ σ) : Exhausted P m l φ := by
  obtain ⟨h, σ, hr, hl, ⟨h₁, h₂, h₃⟩, hφ⟩ := h
  refine ⟨h, σ, hr.append (.cons ?_ (.nil _)), by unfold eventsOf at hl ⊢; rw [List.filterMap_append, hl]; rfl, hφ⟩
  split at h₃
  · rename_i ps s hp
    unfold pending at hp
    split at hp
    · rename_i d hr'
      cases hp
      obtain ⟨q, hq, hr'⟩ := Option.bind_eq_some_iff.1 hr'
      refine .exhausted hq hr' (legal_of_checks (show σ.st.L = ⟨[], []⟩ from ?_) h₃ trivial)
      obtain ⟨⟨S, V, ⟨r, a⟩⟩, hx⟩ : ∃ st, st = σ.st := ⟨_, rfl⟩
      rw [← hx] at h₁ h₂ ⊢
      cases h₁; cases h₂; rfl
    · cases hp
  · exact h₃.elim

/-- One pass decides it. -/
theorem exhausted {P : Program (capΘ at4 sat ends) Empty} {m : Mach} (n : Nat) (a : List Bool) {l : List Event} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (walk P .typed n a P.init []).map (fun t => (t.1.reverse, decide (AtCall P t.2 ∧ φ t.2))) = some (l, true)) : Exhausted P m l φ := (walked n a h).exhausts

/-- The value of a name of the current activation of context 0. -/
def seenAt (σ : Config (Ctl (capΘ at4 sat ends) Empty)) (x : Nat) : Option LVal := (σ.Q 0).bind (·.env x)

/-- The phase, the stack and the number of open calls of context 0. -/
def standing (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Option (Phase × List Nat × Nat) := (σ.Q 0).map fun q => (q.phase, σ.st.S.stk 0, q.depth)

end

end Ern.Corpus.ControlFlow.Paths
