import Ern.ControlFlow.Complete
import Ern.Corpus.ControlFlowDefer
import Ern.Corpus.ControlFlowDerive

/-!
# Control flow corpus: a derived plan with all the local forms (test module)

* `rel_of_path`: the configurations of a complete path whose observations are the only admissible ones form a relation
  of `derive_complete`;
* `turning`: a loop of two turns, each with its automatic unit, a `defer`, an `errdefer`, an O4 and an authority that
  each closing ends. It has a derivation from its concrete start, and it runs to the end of the program;
* the same plan without the end of the authority on the edge of the first turn has no derivation from this start,
  in any fact domain that represents it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {X : Type}

/-- `o` is the only observation that both machines allow for `r`: it has none, a transfer of ordinary leaves included, or it reads one ordinary leaf. -/
def Sole (r : Demand (capΘ at4 sat ends)) (st : Shared) (o : Obs) : Prop :=
  match r, o with
  | .readV _ p, .content [v] | .follow _ p _, .content [v] => ∃ l ∈ region st.S p, region st.S p = [l] ∧ Ordinary (capΘ at4 sat ends) l ∧ st.V l = some v
  | .readV _ _, _ | .follow _ _ _, _ | .observe _ _ _, _ | .rmw _ _ _ _ _, _ | .cas _ _ _ _ _ _ _, _ => False
  | .transfer a x b y, o => Demand.relayed st.S (.transfer a x b y : Demand (capΘ at4 sat ends)) = [] ∧ o = .none
  | .launch ps s vs, o => Demand.relayed st.S (.launch ps s vs : Demand (capΘ at4 sat ends)) = [] ∧ o = .none
  | _, o => o = .none

instance (l : Nat) : Decidable (Ordinary (capΘ at4 sat ends) l) := by unfold Ordinary; infer_instance

instance (r : Demand (capΘ at4 sat ends)) (st : Shared) (o : Obs) : Decidable (Sole r st o) := by
  unfold Sole; split <;> infer_instance

theorem Sole.eq {r : Demand (capΘ at4 sat ends)} {st : Shared} {o o' : Obs} {m : Mach} (h : Sole r st o) (ha : Adm m r st o') :
    o' = o := by
  obtain ⟨hs, hv⟩ := ha
  cases r with
  | readV a p | follow a p s =>
    cases o with
    | content vs =>
      match vs, h with
      | [v], ⟨l, hl, hr, ho, hV⟩ =>
        cases o' with
        | content vs' =>
          have hv := (hv l hl).1 ho
          simp only [Shape, hr, List.length_singleton] at hs
          match vs', hs with
          | [v'], _ =>
            rw [hr, hV] at hv
            simp only [assoc, ite_true, Option.some.injEq] at hv
            rw [hv]
        | _ => exact hs.elim
    | _ => exact h.elim
  | observe | rmw | cas => exact h.elim
  | transfer | launch =>
    obtain ⟨h₁, rfl⟩ := h
    cases o' with
    | none => rfl
    | content => exact absurd h₁ hs.1
    | _ => exact hs.elim
  | _ => exact (show o' = .none from hs).trans (show o = .none from h).symm

/-- `Ctl.Done`, decided. -/
def isDone (q : Ctl (capΘ at4 sat ends) X) : Bool := match q.cur, q.kont with
  | .run .skip, [] => true
  | _, _ => false

theorem isDone_iff {q : Ctl (capΘ at4 sat ends) X} : isDone q = true ↔ q.Done := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  unfold isDone Ctl.Done
  constructor
  · intro h; split at h
    · rename_i h₁ h₂; exact ⟨h₁, h₂⟩
    · cases h
  · rintro ⟨h₁, h₂⟩; simp only at h₁ h₂; subst h₁; subst h₂; rfl

/-- The control evaluates a call or a launch, decided. -/
def isCall (q : Ctl (capΘ at4 sat ends) X) : Bool := match q.cur with
  | .run (.call _) | .run (.launch _ _) => true
  | _ => false

/-- The control of context 0 is in user code, its plan is not completed, and its head, if it is a request, is no call nor launch, is covered
and has the only observation `o`. -/
def Fixed (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) (o : Obs) : Prop :=
  match σ.Q 0 with
  | none => False
  | some q => q.phase.User ∧ isDone q = false ∧ match tauStep q, request P q with
    | some _, _ => True
    | none, some (.core d) => Sole d σ.st o ∧ Covered (capΘ at4 sat ends) σ.st.S d ∧ isCall q = false
    | none, _ => False

instance (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) (o : Obs) : Decidable (Fixed P σ o) := by
  unfold Fixed; split
  · infer_instance
  · refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)
    split <;> infer_instance

/-- The control of context 0 has completed its plan. -/
def Finished (σ : Config (Ctl (capΘ at4 sat ends) X)) : Prop :=
  match σ.Q 0 with
  | none => False
  | some q => q.phase.User ∧ isDone q = true

instance (σ : Config (Ctl (capΘ at4 sat ends) X)) : Decidable (Finished σ) := by unfold Finished; split <;> infer_instance

variable [A : Adapter at4 X sat ends]

/-- Along the schedule, each transition is that of context 0, is ready, and has the only observation of its head, which
is covered; at its end the plan is completed. -/
def Firm (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) : List (Nat × Obs) → Prop
  | [] => Finished σ
  | t :: ts => t.1 = 0 ∧ Ready P .typed 0 t.2 σ ∧ Fixed P σ t.2 ∧ Firm P (advance P 0 t.2 σ).2 ts

instance decFirm [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] (P : Program (capΘ at4 sat ends) X) : ∀ (σ : Config (Ctl (capΘ at4 sat ends) X)) (ts : List (Nat × Obs)), Decidable (Firm P σ ts)
  | σ, [] => inferInstanceAs (Decidable (Finished σ))
  | σ, t :: ts =>
    haveI := decFirm P (advance P 0 t.2 σ).2 ts
    inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The configurations of a schedule. -/
def along (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) : List (Nat × Obs) → List (Config (Ctl (capΘ at4 sat ends) X))
  | [] => [σ]
  | t :: ts => σ :: along P (advance P 0 t.2 σ).2 ts

/-- The controls and the states of the configurations of a schedule. -/
def OnPath (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) (ts : List (Nat × Obs)) (q : Ctl (capΘ at4 sat ends) X) (st : Shared) : Prop :=
  ∃ σ' ∈ along P σ ts, σ'.Q 0 = some q ∧ σ'.st = st

theorem along_head (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) (ts : List (Nat × Obs)) : σ ∈ along P σ ts := by
  cases ts <;> simp [along]

/-- Each configuration of a firm schedule is its last one, or its step is the only one of context 0. -/
theorem firm_at {P : Program (capΘ at4 sat ends) X} : ∀ {ts : List (Nat × Obs)} {σ σ' : Config (Ctl (capΘ at4 sat ends) X)}, Firm P σ ts →
    σ' ∈ along P σ ts → Finished σ' ∨
      ∃ o, Ready P .typed 0 o σ' ∧ Fixed P σ' o ∧ (advance P 0 o σ').2 ∈ along P σ ts
  | [], σ, σ', h, hm => by
    simp only [along, List.mem_singleton] at hm; subst hm; exact .inl h
  | t :: ts, σ, σ', ⟨_, hr, hf, h⟩, hm => by
    simp only [along, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact .inr ⟨t.2, hr, hf, List.mem_cons_of_mem _ (along_head P _ ts)⟩
    · rcases firm_at h hm with h | ⟨o, h₁, h₂, h₃⟩
      · exact .inl h
      · exact .inr ⟨o, h₁, h₂, List.mem_cons_of_mem _ h₃⟩

/-- The configurations of a complete path whose observations are the only admissible ones form a relation of
`derive_complete`, with no interference. The path is an execution: no bound is involved. -/
theorem rel_of_path {P : Program (capΘ at4 sat ends) X} {σ : Config (Ctl (capΘ at4 sat ends) X)} {ts : List (Nat × Obs)} (h : Firm P σ ts) :
    SafeRel P .typed 0 (fun _ s s' => s' = s) (OnPath P σ ts) := by
  have user : ∀ {q st}, OnPath P σ ts q st → q.phase.User := by
    rintro q st ⟨σ', hm, hq, -⟩
    rcases firm_at h hm with h | ⟨o, -, h, -⟩
    · simp only [Finished, hq] at h; exact h.1
    · simp only [Fixed, hq] at h; exact h.1
  have head : ∀ {q st}, OnPath P σ ts q st → ¬ q.Done → ∃ σ' o, σ'.Q 0 = some q ∧ σ'.st = st ∧
      Ready P .typed 0 o σ' ∧ Fixed P σ' o ∧ (advance P 0 o σ').2 ∈ along P σ ts := by
    rintro q st ⟨σ', hm, hq, hst⟩ hd
    rcases firm_at h hm with h | ⟨o, h₁, h₂, h₃⟩
    · simp only [Finished, hq] at h; exact absurd (isDone_iff.1 h.2) hd
    · exact ⟨σ', o, hq, hst, h₁, h₂, h₃⟩
  have core : ∀ {q st r}, OnPath P σ ts q st → ¬ q.Done → request P q = some (.core r) → ∃ o,
      Sole r st o ∧ Covered (capΘ at4 sat ends) st.S r ∧ Legal 0 r st ∧ ¬ Fails 0 r st ∧
        OnPath P σ ts (resumeDone P q (result st.S r o).1 (result st.S r o).2) (effect 0 r o st) := by
    intro q st r hq hd hr
    have hu := user hq
    obtain ⟨σ', o, hq', rfl, h₁, h₂, h₃⟩ := head hq hd
    have ht : tauStep q = none := by
      rcases request_head hr with h | ⟨n, h⟩
      · exact h.1
      · rw [h] at hu; exact hu.elim
    simp only [Fixed, hq', ht, hr] at h₂
    simp only [Ready, hq', ht, hr] at h₁
    obtain ⟨e₁, e₂, hc, he, ho, hp⟩ := h₁
    have hL : σ'.st.L = ⟨[], []⟩ := by
      rw [show σ'.st.L = ⟨σ'.st.L.reg, σ'.st.L.ar⟩ from rfl, List.isEmpty_iff.1 e₁, List.isEmpty_iff.1 e₂]
    have hst : r.Stays := by
      rcases born_cases hr σ'.st.S with ⟨-, h⟩ | ⟨c, x, t, -, hc, -⟩
      · cases r <;> first | trivial | exact absurd rfl (h _ _ _) | exact hd ⟨(finish_end hr).2.1, (finish_end hr).2.2⟩
      · have := h₂.2.2.2.2; simp [isCall, hc] at this
    refine ⟨o, h₂.2.2.1, h₂.2.2.2.1, legal_of_checks hL hc.1 hc.2, hp.not_fails, _, h₃, ?_, ?_⟩ <;>
    · simp only [advance, hq', ht, hr, born_none hr hst, hst.retires]; rfl
  refine ⟨user, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro q st st' h rfl; exact h
  · intro q q' st hq ht
    have hd : ¬ q.Done := by
      rintro ⟨h₁, h₂⟩
      obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 ht
      · rw [h₁] at h; cases h
      · rw [h₁, h₂] at h; cases h
    obtain ⟨σ', o, hq', rfl, -, -, h₃⟩ := head hq hd
    refine ⟨_, h₃, ?_, ?_⟩ <;>
    · simp only [advance, hq', ht]; rfl
  · intro q st r o w st' hq hd hr ha hs
    obtain ⟨o', h₁, -, -, -, h⟩ := core hq hd hr
    obtain rfl := h₁.eq ha
    obtain ⟨h₂, -, h₃, h₄, h₅, rfl⟩ := hs
    have : st' = effect 0 r o st := by
      obtain ⟨S, V, L⟩ := st'
      simp only at h₃ h₄ h₅
      obtain ⟨-, -, -, h₃⟩ := kout_ok h₂ h₃
      rw [h₃, h₄, h₅]; rfl
    rw [this]; exact h
  · intro q st hq hd
    obtain ⟨σ', o, hq', rfl, -, h₂, -⟩ := head hq hd
    cases ht : tauStep q with
    | some q' => exact .inr (.inl ⟨_, rfl⟩)
    | none =>
      simp only [Fixed, hq', ht] at h₂
      cases hr : request P q with
      | none => rw [hr] at h₂; exact h₂.2.2.elim
      | some r =>
        cases r with
        | ext x args => rw [hr] at h₂; exact h₂.2.2.elim
        | core r => obtain ⟨_, _, _, h₃, h₄, _⟩ := core hq hd hr; exact .inr (.inr ⟨r, rfl, h₃, h₄⟩)
  · intro q st h x alt fail hq hc env st' he r hr o w st'' _ _
    obtain ⟨rfl, rfl⟩ := he
    have hd : ¬ q.Done := fun hd => by rw [hd.1] at hc; cases hc
    have hu := user hq
    have hr' : request P q = some (.core r) := by
      rw [← hr]
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc; subst hc
      cases ph <;> first | exact hu.elim | rfl
    obtain ⟨-, -, h, -⟩ := core hq hd hr'
    exact h
  · intro q st hq
    suffices h : isCall q ≠ true from ⟨fun cl hc => h (by simp [isCall, hc]), fun cl x hc => h (by simp [isCall, hc])⟩
    intro hc
    have hd : ¬ q.Done := fun hd => by simp [isCall, hd.1] at hc
    obtain ⟨σ', o, hq', -, -, h₂, -⟩ := head hq hd
    have ht : tauStep q = none := by
      cases ht : tauStep q with
      | none => rfl
      | some q' =>
        unfold isCall at hc
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 ht <;> split at hc <;> first | (cases hc; done) | (rename_i h'; rw [h'] at h; cases h)
    simp only [Fixed, hq', ht] at h₂
    have h₃ := h₂.2.2
    split at h₃
    · contradiction
    · exact absurd (hc.symm.trans h₃.2.2) nofun
    · exact h₃.elim

/-- The configuration of a firm schedule where the plan is completed is the last one. -/
theorem firm_done {P : Program (capΘ at4 sat ends) X} : ∀ {ts : List (Nat × Obs)} {σ σ' : Config (Ctl (capΘ at4 sat ends) X)},
    Firm P σ ts → σ' ∈ along P σ ts → Finished σ' → σ' = after P σ ts
  | [], σ, σ', _, hm, _ => by simpa [along, after] using hm
  | t :: ts, σ, σ', ⟨h₀, _, hf, h⟩, hm, hd => by
    simp only [along, List.mem_cons] at hm
    rcases hm with rfl | hm
    · unfold Finished at hd
      unfold Fixed at hf
      split at hd
      · exact hd.elim
      · rename_i q hq
        rw [hq] at hf
        exact absurd hd.2 (by simp [hf.2.1])
    · have := firm_done h hm hd
      rw [this]; simp only [after, h₀]

/-- A firm schedule that starts in the user code of the entry stays out of the body of a created context (B1.6; B7.5). -/
theorem firm_phase {P : Program (capΘ at4 sat ends) X} : ∀ {ts : List (Nat × Obs)} {σ σ' : Config (Ctl (capΘ at4 sat ends) X)}, Firm P σ ts → (∀ q, σ.Q 0 = some q → q.phase ≠ .body) →
    σ' ∈ along P σ ts → ∀ q, σ'.Q 0 = some q → q.phase ≠ .body
  | [], σ, σ', _, h₀, hm => by simp only [along, List.mem_singleton] at hm; subst hm; exact h₀
  | t :: ts, σ, σ', ⟨_, _, hf, h⟩, h₀, hm => by
    simp only [along, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact h₀
    refine firm_phase h (fun q' hq' hb => ?_) hm
    unfold Fixed at hf
    split at hf
    · exact hf.elim
    rename_i q hq
    obtain ⟨-, hd, hf⟩ := hf
    cases ht : tauStep q with
    | some q₁ =>
      simp only [advance, hq, ht, Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      subst hq'; exact h₀ q hq ((tauStep_phase ht).symm.trans hb)
    | none =>
      rw [ht] at hf
      cases hr : request P q with
      | none => rw [hr] at hf; exact hf.elim
      | some r =>
        cases r with
        | ext => rw [hr] at hf; exact hf.elim
        | core d =>
          rw [hr] at hf
          have hst : d.Stays := by
            rcases born_cases hr σ.st.S with ⟨-, h⟩ | ⟨c, x, t, -, hc, -⟩
            · cases d <;> first | trivial | exact absurd rfl (h _ _ _) | exact absurd (isDone_iff.2 ⟨(finish_end hr).2.1, (finish_end hr).2.2⟩) (by simp [hd])
            · have := hf.2.2; simp [isCall, hc] at this
          simp only [advance, hq, ht, hr, born_none hr hst, hst.retires, Config.next, CtlChange.apply, setAt_same] at hq'
          cases hq'; exact h₀ q hq (resume_body (P := P) (.done _ _) hb)

/-- A program without preparation nor status is accepted (B1.7) when the only path of its user code is complete, from its O6 to its
O7. This acceptance comes from an execution of the program. It is not a result of the static judgment. -/
theorem accepted_of_path {P : Program (capΘ at4 sat ends) X} {ts : List (Nat × Obs)} (hs : P.Sited) (hP : InitContract P) (hp : P.prep = [])
    (h₁ : Ready P .typed 0 .none P.init) (h : Firm P (advance P 0 .none P.init).2 ts)
    (h₂ : Ready P .typed 0 .none (after P (advance P 0 .none P.init).2 ts)) (hst : P.status = none := by rfl) :
    SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) A.ext .typed P := by
  have hQ : P.init.Q 0 = some bootCtl := rfl
  have ht : tauStep (bootCtl : Ctl (capΘ at4 sat ends) X) = none := rfl
  have hr : request P (bootCtl : Ctl (capΘ at4 sat ends) X) = some (.core (.bootEnter P.params P.locals)) := by
    simp [request, bootCtl, hp]
  have hg : resumeDone P (bootCtl : Ctl (capΘ at4 sat ends) X) = fun _ _ => ⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ := by
    funext e r; simp [resumeDone, bootCtl, hp]
  have he : (advance P 0 .none P.init).2.Q 0 = some ⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ ∧
      (advance P 0 .none P.init).2.st = effect 0 (.bootEnter P.params P.locals : Demand (capΘ at4 sat ends)) .none P.init.st := by
    simp only [advance, hQ, ht, hr, hg]; exact ⟨rfl, rfl⟩
  have legal : ∀ {σ : Config (Ctl (capΘ at4 sat ends) X)} {q r}, Ready P .typed 0 .none σ → σ.Q 0 = some q → tauStep q = none →
      request P q = some (.core r) → Legal 0 r σ.st := by
    intro σ q r h hq ht hr
    simp only [Ready, hq, ht, hr] at h
    obtain ⟨e₁, e₂, hc, -⟩ := h
    exact legal_of_checks (by
      rw [show σ.st.L = ⟨σ.st.L.reg, σ.st.L.ar⟩ from rfl, List.isEmpty_iff.1 e₁, List.isEmpty_iff.1 e₂]) hc.1 hc.2
  refine SafeAccepted.of_rel hst hs (rel_of_path h) _ _ hP ⟨_, _, ⟨_, along_head _ _ _, he.1, rfl⟩, rfl, rfl⟩
    (B := fun _ _ pt => pt = ⟨fun _ => none, none, P.initShared⟩) ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rintro n pt st' rfl rfl; rfl
  · intro n src rg md h; simp [hp] at h
  · rintro pt rfl
    refine ⟨legal h₁ hQ ht hr, fun o w st' hs => ?_⟩
    obtain ⟨h₂, -, h₃, h₄, h₅, rfl⟩ := hs
    have : st' = effect 0 (.bootEnter P.params P.locals : Demand (capΘ at4 sat ends)) .none P.initShared := by
      obtain ⟨S, V, L⟩ := st'
      simp only at h₃ h₄ h₅
      obtain ⟨-, -, -, h₃⟩ := kout_ok h₂ h₃
      rw [h₃, h₄, h₅]; rfl
    exact ⟨_, ⟨_, along_head _ _ _, he.1, he.2.trans this.symm⟩, rfl, rfl, rfl, trivial, rfl⟩
  · rw [hst]
    rintro pt ⟨q, ⟨σ', hm, hq, hst'⟩, hc, -, -, hk₀, -⟩
    have hk : q.kont = [] := by
      cases hq' : q.kont with
      | nil => rfl
      | cons => rw [hq'] at hk₀; exact hk₀.elim
    clear hk₀
    have hu : q.phase.User := (rel_of_path h).user ⟨σ', hm, hq, rfl⟩
    have hd : σ' = after P (advance P 0 .none P.init).2 ts := firm_done h hm (by
      simp only [Finished, hq]; exact ⟨hu, isDone_iff.2 ⟨hc, hk⟩⟩)
    subst hd; rw [← hst']
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc hk; subst hc; subst hk
    have ht : tauStep (⟨ph, env, pay, .run .skip, [], nx⟩ : Ctl (capΘ at4 sat ends) X) = none := by
      cases ph <;> first | exact hu.elim | rfl
    cases ph with
    | entry => exact legal h₂ hq ht (by rw [show request P _ = some (.core P.epilogue) from rfl, epilogue_none hst])
    | body => exact absurd rfl (firm_phase h (fun q h' => by rw [he.1] at h'; cases h'; nofun) hm _ hq)
    | _ => exact hu.elim

end

/-! ## Loop, unit, `defer`, `errdefer` and O4 -/

/-- A loop whose turns each open a scope with an automatic unit (30, owned by the place 3), register a `defer` that
reads the unit and an `errdefer` that writes the place 3, derive an observation 20 of the place 2, read the place 2
through it, and move the place 1 to the unit. A turn that reads 1 leaves the loop with the reason `Error`; the
other one goes on, and the place 2 is written before the next turn. `first` is the end of the authority 20
on the normal edge of the scope. -/
def turning (first : List ((Option Way × Pos) × EndOp)) : Plan Θ₂ WX :=
  line [put 1 5, put 2 0,
    .block 9 none (.loop (line [
      .scope { id := 0, unit := some ⟨.var 0, .var 3, [(none, 0)], [(30, 0)]⟩, names := [20, 30, 40],
               ends := first ++ [((some ⟨9, .error, 0⟩, .last), .release (.var 20))] }
        (line [later 0 (look 30), later 1 (put 3 7) true, obs 2 20, look 20 (some 40), mv 1 30,
          .cond (.var 40) (.exit ⟨9, .error, 0⟩ none) .skip]),
      put 2 1, put 1 6])),
    put 2 3]

/-- The end of the authority on the normal edge. -/
abbrev firstEnd : List ((Option Way × Pos) × EndOp) := [((none, .last), .release (.var 20))]

/-- The observations up to the closing of the first turn, without its O3, and those of the whole path. -/
def oneTurn : List Obs := [.none, .none, .none, .none, .content [0], .none, .content [5], .none]
def twoTurn : List Obs :=
  oneTurn ++ [.none, .none, .none, .none, .none, .content [1], .none, .none, .content [6], .none, .none, .none]

/-- The plan with the end of the authority on both edges has a derivation from its start, with nothing left to
discharge and no transfer out of it (B1.7, B3.6). It runs to the end of the program: two turns, two units, two
authorities, each ended once; the `errdefer` runs in the second closing only. -/
theorem turning_derived :
    (∃ (A : (Dom.all (Θ := Θ₂) (X := WX) (fun _ s s' => s' = s) fun _ _ _ _ _ => True).Fact) (Out : Outs _),
      A [] ⟨(frame 4 (turning firstEnd)).entryEnv, none, (start 4 (turning firstEnd)).st⟩ ∧
      Derives (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) wExt .typed 0 A (.run (turning firstEnd)) Out [] ∧
      ∀ w, Out (some w) = none) ∧
    Ends 4 (turning firstEnd) (twoTurn ++ [.none])
      [.write 1 [5], .write 2 [0],
        .alloc 4, .derive 2, .read 2 [0], .transfer 1 4, .read 4 [5], .release 5, .free 4, .write 2 [1], .write 1 [6],
        .alloc 5, .derive 2, .read 2 [1], .transfer 1 5, .write 3 [7], .read 5 [6], .release 7, .free 5,
        .write 2 [3]] := by
  have hq := (frame_start (turning firstEnd) .typed 4 (by decide)).2
  have hR := rel_of_path (P := frame 4 (turning firstEnd)) (σ := start 4 (turning firstEnd))
    (ts := path 4 (turning firstEnd) 200 twoTurn) (by decide +kernel)
  obtain ⟨Out, h₁, h₂, -⟩ := derive_complete hR wExt (fun _ _ _ _ _ => True) (turning firstEnd)
    ⟨_, _, ⟨_, along_head _ _ _, hq, rfl⟩, rfl, rfl⟩
  exact ⟨⟨_, Out, ⟨_, ⟨_, along_head _ _ _, hq, rfl⟩, rfl, rfl, rfl, trivial, rfl⟩, h₁, h₂⟩, by decide +kernel⟩

theorem turning_head : Heads (frame 4 (turning [])) (halt 4 (turning []) oneTurn) (.write 2 2 [1]) := rfl

theorem turning_right : ¬ Write3Pre ((halt 4 (turning []) oneTurn).st.S.view 0) 2
    (region (halt 4 (turning []) oneTurn).st.S 2) := by decide +kernel

/-- After the first turn of the plan without the end of the authority on the normal edge, the write of the place 2 is
pending and it is illegal through the root (S1 §67). -/
theorem turning_stuck : Meets 4 (turning []) oneTurn (.write 2 2 [1]) ∧
    Pending (frame 4 (turning [])) wExt (halt 4 (turning []) oneTurn) 0 .reject :=
  ⟨⟨by decide, fun m => by cases m <;> decide +kernel, turning_head⟩, reject_of turning_head turning_right⟩

/-- Without this end the plan has no derivation from the same start, in any fact domain that represents it, on either
machine (B1.7). -/
theorem turning_end_needed (m : Mach) (D : Dom Θ₂ WX) (A : D.Fact) (Out : Outs D) (O : List D.Ob)
    (hp : D.γ A 0 [] ⟨(frame 4 (turning [])).entryEnv, none, (start 4 (turning [])).st⟩) :
    ¬ (Derives D wExt m 0 A (.run (turning [])) Out O ∧ Settled D O) :=
  underivable (by decide) turning_stuck.1 turning_stuck.2 (by simp) (by decide +kernel) (by decide +kernel) m D A Out O hp

end Ern.Corpus.ControlFlow
