import Ern.Corpus.ControlFlowArenas

/-!
# Control flow corpus: the executions of a program with arenas (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.1.7–9 and B1.3, for the programs whose compound forms are those of `arenas`.

* `move`: one transition of context 0, if its conditions hold: a represented operation beside the registry of the arenas, which its conditions do not read (`beside`), a success of the library, or its declared failure; `move_step`: it is one of the machine;
* `Administered`: an execution of the machine from the start of a program, with its actual projection to the inherited transitions (`run_public`), the administrations of its public history in order, and its last configuration;
* `Declines`: the pending request, and the first of its conditions that fails; `Declines.rejects`: it is a refusal.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Arenas

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The represented operations beside the registry -/

/-- The state without the registry of the arenas. -/
def aside (st : Shared) : Shared := ⟨st.S, st.V, ⟨st.L.reg, []⟩⟩

/-- The demand is one of a context alone, and no operation of a mutex: neither a creation, nor an end of context (B7.3, B7.11, B7.19–21). -/
def Lone : Demand Θk → Prop
  | .launch _ _ _ | .finish | .mutex _ => False
  | _ => True

instance (d : Demand Θk) : Decidable (Lone d) := by cases d <;> unfold Lone <;> infer_instance

theorem Lone.stays {d : Demand Θk} (h : Lone d) : d.Stays := by cases d <;> first | exact h.elim | trivial

/-- **The administrations change no condition of a represented operation** (S1 §46; B1.1.6): the kernel and the safe interface do not read the registry of the arenas. What an administration forbids comes from its authority. -/
theorem beside {c : Nat} {d : Demand Θk} {st : Shared} (hd : Lone d) (hL : st.L.reg = []) (h : Legal c d (aside st)) : Legal c d st := by
  obtain ⟨S, V, reg, ar⟩ := st
  simp only at hL; subst hL
  have hen : Enabled d (⟨S, V, ⟨[], ar⟩⟩ : Shared) → Enabled d (aside ⟨S, V, ⟨[], ar⟩⟩) := by cases d <;> first | exact id | exact hd.elim
  have he : Encap c d (⟨S, V, ⟨[], ar⟩⟩ : Shared) := fun hn o hs lbl hl => by
    cases d <;> first | exact hd.elim | skip
    all_goals
      obtain ⟨h₁, -, h₃⟩ := h.2.1 (hen hn) o hs lbl hl
      refine ⟨?_, fun _ hi => absurd (List.mem_range.1 hi) (Nat.not_lt_zero _), ?_⟩
      · cases o <;> simp only [labels, List.mem_singleton, List.not_mem_nil, List.mem_map] at hl <;>
          first | exact hl.elim | (subst hl; exact h₁) | (obtain ⟨_, -, rfl⟩ := hl; exact h₁)
      · cases o <;> simp only [labels, List.mem_singleton, List.not_mem_nil, List.mem_map] at hl <;>
          first | exact hl.elim | (subst hl; exact h₃) | (obtain ⟨_, -, rfl⟩ := hl; exact h₃)
  have hk : KPre c d (⟨S, V, ⟨[], ar⟩⟩ : Shared) := by cases d <;> first | exact h.1 | exact hd.elim
  refine ⟨hk, he, ?_⟩
  have hr := h.2.2
  cases d with
  | readV | follow => exact ⟨hr.1, no_protocol, hr.2.2⟩
  | write | store => exact ⟨hr.1, no_protocol, hr.2.2⟩
  | transfer => exact ⟨hr.1, no_protocol, no_protocol⟩
  | install => exact ⟨no_protocol, hr.2⟩
  | release a => exact hr
  | launch | finish | mutex => exact hd.elim
  | _ => exact hr

/-! ## One transition -/

/-- A transition of context 0 of the machine with typed observations, for the observation `o`, if its conditions hold. -/
def move (P : Program Θk AX) (o : Obs) (σ : Config (Ctl Θk AX)) : Option (Act Θk AX × Config (Ctl Θk AX)) := match σ.Q 0 with
  | none => none
  | some q => match tauStep q with
    | some q' => some (.tau 0, σ.next 0 ⟨some q', none⟩ σ.st)
    | none => match request P q with
      | some (.core d) => if Lone d ∧ σ.st.L.reg.isEmpty = true ∧ (Check 0 d σ.st.S σ.st.V ∧ EndsMet 0 d (aside σ.st)) ∧ Enabled d σ.st ∧ AdmCheck .typed d σ.st.S σ.st.V o ∧ Provided 0 d σ.st.S then
          some (.op 0 (.core d) o (labels σ.st 0 d o) none, σ.next 0 ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect 0 d o σ.st)) else none
      | some (.ext x args) => match denotes 0 x args σ.st.S with
        | none => none
        | some lbl => if σ.st.L.reg.isEmpty = true ∧ Suits σ.st lbl ∧ Can σ.st lbl then
              some (.op 0 (.ext x args) .none [lbl] none, σ.next 0 ⟨some (resumeDone P q .normal (handle σ.st lbl)), none⟩ (outOf σ.st lbl (gives σ.st lbl)).st)
            else if Suits σ.st lbl ∧ Lacks σ.st lbl then some (.failed 0 (.ext x args) [], σ.next 0 ⟨some (resumeFail q), none⟩ σ.st) else none
      | none => if q.phase = .returned then some (.complete, σ.next 0 ⟨some { q with phase := .completed }, none⟩ σ.st) else none

theorem adm_any {m : Mach} {d : Demand Θk} {S : SC} {V : Content} {o : Obs} (h : AdmCheck .typed d S V o) : AdmCheck m d S V o := by
  cases m with
  | typed => exact h
  | raw =>
    unfold AdmCheck at h ⊢
    split at h
    · exact h
    · exact h
    · exact ⟨nofun, h.2⟩
    all_goals first | exact h | exact fun h => (nomatch h)

/-- **It is a transition of the machine**, with either kind of observations (B1.1.7–9, B1.2). -/
theorem move_step {P : Program Θk AX} {m : Mach} {o : Obs} {σ σ' : Config (Ctl Θk AX)} {a : Act Θk AX} (h : move P o σ = some (a, σ')) : Step P arenas m σ a (.running σ') := by
  unfold move at h
  split at h
  · cases h
  · rename_i q hq
    split at h
    · rename_i q' ht
      cases h; exact .tau hq ht
    · split at h
      · rename_i d hr
        split at h
        · rename_i hc
          cases h
          obtain ⟨h₀, h₁, ⟨h₂, h₃⟩, h₄, h₅, h₆⟩ := hc
          have hL : σ.st.L.reg = [] := List.isEmpty_iff.1 h₁
          have hl : Legal 0 d (aside σ.st) := legal_of_checks (by show Admin.mk σ.st.L.reg [] = _; rw [hL]) h₂ h₃
          exact step_core h₀.stays hq hr (beside h₀ hL hl) h₄ h₆.not_fails (adm_of_check (adm_any h₅))
        · cases h
      · rename_i x args hr
        split at h
        · cases h
        · rename_i lbl hd
          split at h
          · rename_i hc
            cases h
            obtain ⟨h₁, h₂, h₃⟩ := hc
            have ha := administers_can h₃
            have := Step.op (P := P) (E := arenas) (m := m) (o := .none) (out := outOf σ.st lbl (gives σ.st lbl)) hq hr rfl ⟨rfl, lbl, _, hd, h₂, ⟨ha, encapsulated (List.isEmpty_iff.1 h₁) ha⟩, rfl⟩
            rwa [brings_ext hr] at this
          · split at h
            · rename_i hc
              cases h
              exact .failed hq hr ⟨⟨lbl, hd, hc.1, administers_lacks hc.2⟩, rfl, rfl⟩
            · cases h
      · split at h
        · rename_i hp
          cases h; exact .complete hq hp
        · cases h

/-! ## An execution -/

/-- The contents that the next request of context 0 observes. -/
def seen (P : Program Θk AX) (σ : Config (Ctl Θk AX)) : Obs := match σ.Q 0 with
  | none => .none
  | some q => match tauStep q, request P q with
    | none, some (.core (.readV _ p)) | none, some (.core (.follow _ p _)) => .content ((region σ.st.S p).map fun l => (σ.st.V l).getD 0)
    | _, _ => .none

/-- What an administration shows: the inherited label of a success, or an issue whose region is not available. -/
inductive Note where
  | created (p a : Nat)
  | issued (i : Nat) (rg : List Nat) (d : Nat)
  | cleared (i : Nat)
  | lacked
deriving DecidableEq, Repr

/-- The administrations among the inherited labels of context 0. -/
def noteOf : Label → Option Note
  | .newArena 0 p a => some (.created p a)
  | .issue 0 i rg d => some (.issued i rg d)
  | .reset 0 i => some (.cleared i)
  | _ => none

/-- The administrations of an element of the history: they are read on its inherited labels, except the failure, which has none. -/
def notesOf : Act Θk AX → List Note
  | .failed _ _ _ => [.lacked]
  | a => a.labels.filterMap noteOf

instance : Force Arena.ArenaEntry where
  force E k := match E with
    | ⟨a, b, c, d⟩ => force a fun a => force b fun b => force c fun c => force (d.map (·.1)) fun d₁ => force (d.map (·.2)) fun d₂ => k ⟨a, b, c, d₁.zip d₂⟩
  eq E k := by
    obtain ⟨a, b, c, d⟩ := E
    simp only [Force.eq]
    congr 2
    induction d with
    | nil => rfl
    | cons x d ih => simp [ih]

/-- `n` transitions in one pass, with the administrations, the last one first, before those of `l`. -/
def pace (P : Program Θk AX) : Nat → Config (Ctl Θk AX) → List Note → Option (List Note × Config (Ctl Θk AX))
  | 0, σ, l => some (l, σ)
  | n + 1, σ, l => match move P (seen P σ) σ with
    | none => none
    | some (a, σ') => force σ'.st fun st => force st.L.ar fun ar => pace P n ⟨σ'.Q, ⟨st.S, st.V, ⟨st.L.reg, ar⟩⟩⟩ ((notesOf a).reverse ++ l)

theorem pace_run {P : Program Θk AX} {m : Mach} : ∀ {n : Nat} {σ σ' : Config (Ctl Θk AX)} {l l' : List Note}, pace P n σ l = some (l', σ') →
    ∃ h, Run (Step P arenas m) (.running σ) h (.running σ') ∧ l'.reverse = l.reverse ++ (h.map Prod.snd).flatMap notesOf
  | 0, _, _, _, _, h => by cases h; exact ⟨[], .nil _, by simp⟩
  | n + 1, σ, σ', l, l', h => by
    unfold pace at h
    split at h
    · cases h
    · rename_i a σ₁ ha
      rw [Force.eq, Force.eq] at h
      obtain ⟨h', hr, hl⟩ := pace_run (m := m) h
      exact ⟨(σ, a) :: h', .cons (move_step ha) hr, by simp [hl]⟩

/-- **An execution of the machine `m`** from the start of `P` (B1.1.7), and its projection: its public history is a run of inherited transitions of the safe abstraction (B1.1.8–9; S2 C51), its administrations are `l`, and its last configuration satisfies `φ`. -/
def Administered (P : Program Θk AX) (m : Mach) (l : List Note) (φ : Config (Ctl Θk AX) → Prop) : Prop :=
  ∃ h σ, Run (Step P arenas m) (.running P.init) h (.running σ) ∧ EncapsulatedTrace Θk.pm Θk.ks Θk.L P.init.st.kern (publicHistory (h.map Prod.snd)) σ.st.kern ∧ (h.map Prod.snd).flatMap notesOf = l ∧ φ σ

theorem administered {P : Program Θk AX} {m : Mach} (n : Nat) {l : List Note} {φ : Config (Ctl Θk AX) → Prop} [DecidablePred φ]
    (h : (pace P n P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Administered P m l φ := by
  obtain ⟨⟨l', σ⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h', hr, hl⟩ := pace_run (m := m) h₁
  simp only [Prod.mk.injEq] at h₂
  exact ⟨h', σ, hr, run_public (arenas_lawful m) hr rfl σ (.inl rfl), by rw [← h₂.1, hl]; rfl, of_decide_eq_true h₂.2⟩

/-! ## A refusal -/

/-- The pending request of context 0. -/
def asks (P : Program Θk AX) (σ : Config (Ctl Θk AX)) : Option (Req Θk AX) := (σ.Q 0).bind (request P)

/-- The pending request of context 0 is a represented operation `k`, or an administration `n`, and the first of its conditions that fails is `x`, in the order of Spec 1. -/
def Declines (P : Program Θk AX) (k : Event ⊕ Note) (x : Calls.At) (σ : Config (Ctl Θk AX)) : Prop := match asks P σ, k with
  | some (.core d), .inl e => eventOf d .none = e ∧ Calls.firstOf (Calls.conditions σ.st.S 0 d) = some x
  | some (.ext y args), .inr n => OptP (denotes 0 y args σ.st.S) (fun lbl => noteOf lbl = some n ∧ Calls.firstOf (demands σ.st lbl) = some x) False
  | _, _ => False

instance (P : Program Θk AX) (k : Event ⊕ Note) (x : Calls.At) (σ : Config (Ctl Θk AX)) : Decidable (Declines P k x σ) := by unfold Declines; split <;> infer_instance

/-- **It is a refusal** (B1.3): the request is illegal. -/
theorem Declines.rejects {P : Program Θk AX} {k : Event ⊕ Note} {x : Calls.At} {σ : Config (Ctl Θk AX)} (h : Declines P k x σ) (hl : ∀ e, k = .inl e → e.listed = true) : Pending P arenas σ 0 .reject := by
  unfold Declines at h
  have fails : ∀ {l : List (Calls.At × Bool)}, Calls.firstOf l = some x → ¬ ∀ t ∈ l, t.2 = true := fun hf ha => by
    obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hf
    have := List.find?_some hy
    rw [ha y (List.mem_of_find?_eq_some hy)] at this; cases this
  split at h
  · rename_i d e hr
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
    have hk : Calls.Listed d := by
      have := hl e rfl; rw [← h.1] at this
      cases d <;> first | trivial | cases this
    exact ⟨q, _, hq, hr, fun hleg => fails h.2 ((Calls.conditions_iff hk).2 hleg.1)⟩
  · rename_i y args n hr
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
    cases hd : denotes 0 y args σ.st.S with
    | none => rw [hd] at h; exact h.elim
    | some lbl =>
      rw [hd] at h
      exact ⟨q, _, hq, hr, fun hleg => fails h.2 (legal_demands hd hleg)⟩
  · exact h.elim

end Ern.Corpus.ControlFlow.Arenas
