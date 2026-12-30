import Ern.Corpus.ControlFlowHeard

/-!
# Control flow corpus: the executions of a program that registers a lock (test module)

`Ready` decides a transition where no lock is registered. Here the registry can have entries: the requirements of S2 C22 are computed on the step itself, and the operations of a lock value have their own conditions (B7.19–21; S2 C13–C18, C22).

* `Fenced`, `fenced_encap`: the encapsulation of a request, computed; `Bolted`: the conditions of the operations of a lock value;
* `Apt`, `apt_step`: a transition of the machine; `wend`, `wended`: an execution, by one pass.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Paths

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- The labels and the effect of the request do not depend on what it observes. -/
def Blunt {Θ : Contracts} : Demand Θ → Prop
  | .observe _ _ _ | .rmw _ _ _ _ _ | .cas _ _ _ _ _ _ _ => False
  | _ => True

instance {Θ : Contracts} (d : Demand Θ) : Decidable (Blunt d) := by unfold Blunt; split <;> infer_instance

/-- The requirements of S2 C22 for a request that does not observe, on its only step. -/
def Fenced (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Prop := ∀ lbl ∈ labels st c d .none, EncapStep (capΘ at4 sat ends).pm (capΘ at4 sat ends).ks (capΘ at4 sat ends).L st.kern lbl (effS st.S c d .none, (effL st d).reg, (effL st d).ar)

instance (L : MutexLayout) (st : SC × SyncReg × ArenaReg) (lbl : Label) : Decidable (RestrictedStep L st lbl) := by unfold RestrictedStep; split <;> infer_instance

instance (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Decidable (Fenced c d st) := by
  unfold Fenced EncapStep
  exact @List.decidableBAll _ _ (fun lbl => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

theorem fenced_encap {c : Nat} {d : Demand (capΘ at4 sat ends)} {st : Shared} (hb : Blunt d) (h : Fenced c d st) : Encap c d st := fun _ o _ lbl hl => by
  have h₁ : labels st c d o = labels st c d .none := by cases d <;> first | exact hb.elim | rfl | (rename_i op; cases op <;> rfl)
  have h₂ : effS st.S c d o = effS st.S c d .none := by cases d <;> first | exact hb.elim | rfl | (rename_i op; cases op <;> rfl)
  rw [h₂]; exact h lbl (h₁ ▸ hl)

instance (S : SC) (c g : Nat) : Decidable (AcquireIndependent S c g) := by unfold AcquireIndependent; infer_instance
instance (S : SC) (c g : Nat) : Decidable (AcquireGrantSensitive S c g) := by unfold AcquireGrantSensitive; infer_instance

/-- The conditions of the operations of a lock value (S2 C13, C16, C17). A recovery is outside this tool. -/
def Bolted (c : Nat) (op : MutexOp (Nat × Nat)) (st : Shared) : Prop := match op with
  | .create m => OptP (guardOf mutexLayout st.S m.2) (fun g => NewMutexPre (capΘ at4 sat ends).ks.toK mutexLayout st.L.ar st.S st.L.reg c g) False ∧ OptP (controllerAt mutexLayout st.S m.2) (· ∈ at4) False
  | .acquire m s => OptP ((lockAt mutexLayout st.S st.L.reg m.2).bind (st.L.reg[·]?)) (fun e => (e.Live st.S ∧ CtrlRight mutexLayout st.S e (st.S.view c).top ∧ AcquireIndependent st.S c e.guarded ∧ (e.grant = none → AcquireGrantSensitive st.S c e.guarded)) ∧ CtrlRightFree mutexLayout (st.S, st.L.reg) e c) False ∧
      ((guardOf mutexLayout st.S m.2).bind (pointee st.S s)).isSome
  | .unlock m g => OptP ((lockAt mutexLayout st.S st.L.reg m.2).bind (st.L.reg[·]?)) (fun e => e.Live st.S ∧ e.grant = some g.1 ∧ ReleasePre (st.S.view c) g.1 ∧ CtrlRight mutexLayout st.S e (st.S.view c).top ∧ CtrlRight mutexLayout (prospectiveUnlock st.S c g.1) e (st.S.view c).top) False
  | .recover _ => False

instance (c : Nat) (op : MutexOp (Nat × Nat)) (st : Shared) : Decidable (Bolted (at4 := at4) (sat := sat) (ends := ends) c op st) := by unfold Bolted; split <;> infer_instance

/-- What a request needs where locks are registered: its conditions on the state and on the contents, and its encapsulation. -/
def Bound (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Prop := (Blunt d ∧ Fenced c d st) ∧ match d with
  | .mutex op => Bolted (at4 := at4) (sat := sat) (ends := ends) c op st
  | d => Check c d st.S st.V ∧ EndsMet c d st

instance [∀ e p k, Decidable (ends e p k)] (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Decidable (Bound c d st) := by unfold Bound; refine @instDecidableAnd _ _ inferInstance ?_; split <;> infer_instance

theorem legal_bound {c : Nat} {d : Demand (capΘ at4 sat ends)} {st : Shared} (h : Bound c d st) : Legal c d st := by
  obtain ⟨⟨hb, hf⟩, h⟩ := h
  have he := fenced_encap hb hf
  -- the conditions of an ordinary request do not read the registry
  have plain : Check c d st.S st.V → EndsMet c d { st with L := ⟨[], []⟩ } → Legal c d { st with L := ⟨[], []⟩ } := legal_of_checks (st := { st with L := ⟨[], []⟩ }) rfl
  cases d with
  | mutex op =>
    cases op with
    | create m =>
      obtain ⟨h₁, h₂⟩ := h
      refine ⟨h₁, he, ?_⟩
      show OptP (controllerAt mutexLayout st.S m.2) _ False
      cases hc : controllerAt mutexLayout st.S m.2 with
      | none => rw [hc] at h₂; exact h₂.elim
      | some l =>
        rw [hc] at h₂
        have hd := disc4 (sat := sat) (ends := ends) (show l ∈ at4 from h₂)
        exact ⟨by unfold AtomicLeaf; rw [hd]; rfl, fun ⟨al, h'⟩ => by rw [hd] at h'; cases h'⟩
    | acquire m s =>
      obtain ⟨h₁, h₂⟩ := h
      cases hi : lockAt mutexLayout st.S st.L.reg m.2 with
      | none => rw [hi] at h₁; exact h₁.elim
      | some i =>
        cases hr : st.L.reg[i]? with
        | none => rw [hi, Option.bind_some, hr] at h₁; exact h₁.elim
        | some e =>
          rw [hi, Option.bind_some, hr] at h₁
          obtain ⟨⟨g₁, g₂, g₃, g₄⟩, g₅⟩ := h₁
          refine ⟨?_, he, ?_, h₂⟩
          · show OptP (lockAt mutexLayout st.S st.L.reg m.2) _ False
            rw [hi]; exact ⟨e, hr, g₁, g₂, g₃, g₄⟩
          · show OptP ((lockAt mutexLayout st.S st.L.reg m.2).bind (st.L.reg[·]?)) _ False
            rw [hi, Option.bind_some, hr]; exact g₅
    | unlock m g =>
      have h : OptP ((lockAt mutexLayout st.S st.L.reg m.2).bind (st.L.reg[·]?)) (fun e => e.Live st.S ∧ e.grant = some g.1 ∧ ReleasePre (st.S.view c) g.1 ∧ CtrlRight mutexLayout st.S e (st.S.view c).top ∧ CtrlRight mutexLayout (prospectiveUnlock st.S c g.1) e (st.S.view c).top) False := h
      cases hi : lockAt mutexLayout st.S st.L.reg m.2 with
      | none => rw [hi] at h; exact h.elim
      | some i =>
        cases hr : st.L.reg[i]? with
        | none => rw [hi, Option.bind_some, hr] at h; exact h.elim
        | some e =>
          rw [hi, Option.bind_some, hr] at h
          obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h
          refine ⟨?_, he, trivial⟩
          show OptP (lockAt mutexLayout st.S st.L.reg m.2) _ False
          rw [hi]
          exact ⟨⟨e, g.1, hr, g₁, g₂, g₃, g₄, g₅⟩, by rw [hr]; exact g₂⟩
    | recover m => exact h.elim
  | endV p | free p a | bootExit | exit | finish => exact ⟨h.1, he, fun q hq hz => (h.2 q hq).resolve_right (· hz)⟩
  | release a => exact ⟨h.1, he, h.2⟩
  | _ => obtain ⟨g₁, -, g₂⟩ := plain h.1 trivial; exact ⟨g₁, he, g₂⟩

/-! ## The transitions -/

/-- The transition of the context `c` with the observation `o` is one of the machine, with or without a registered lock. -/
def Apt (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (c : Nat) (o : Obs) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Prop := Ready P m c o σ ∨ OptP (σ.Q c) (fun q => tauStep q = none ∧ match request P q with
  | some (.core d) => Bound c d σ.st ∧ Enabled d σ.st ∧ AdmCheck m d σ.st.S σ.st.V o ∧ Provided c d σ.st.S
  | _ => False) False

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

instance (P : Program (capΘ at4 sat ends) Empty) (m : Mach) (c : Nat) (o : Obs) (σ : Config (Ctl (capΘ at4 sat ends) Empty)) : Decidable (Apt P m c o σ) := by
  unfold Apt
  refine @instDecidableOr _ _ inferInstance ?_
  cases σ.Q c with
  | none => exact .isFalse id
  | some q => exact @instDecidableAnd _ _ (decidable_of_iff _ Option.isNone_iff_eq_none) (by split <;> infer_instance)

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
theorem apt_step {P : Program (capΘ at4 sat ends) Empty} {m : Mach} {c : Nat} {o : Obs} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} (h : Apt P m c o σ) : Step P (Ext.empty _) m σ (advance P c o σ).1 (.running (advance P c o σ).2) := by
  rcases h with h | h
  · exact advance_step h
  · cases hq : σ.Q c with
    | none => rw [hq] at h; exact h.elim
    | some q =>
      rw [hq] at h
      obtain ⟨ht, h⟩ := h
      split at h
      · rename_i d hr
        obtain ⟨h₁, h₂, h₃, h₄⟩ := h
        have : advance P c o σ = (.op c (.core d) o (labels σ.st c d o) ((P.born q σ.st.S).map Prod.fst), σ.next c ⟨if d.retires then none else some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), P.born q σ.st.S⟩ (effect c d o σ.st)) := by
          simp [advance, hq, ht, hr]
        rw [this]; exact step_native hq hr (legal_bound h₁) h₂ h₄.not_fails (adm_of_check h₃)
      · exact h.elim

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
/-- What the machine with typed observations can do, the machine with raw observations can do too (B1.8). -/
theorem apt_any {P : Program (capΘ at4 sat ends) Empty} {c : Nat} {o : Obs} {σ : Config (Ctl (capΘ at4 sat ends) Empty)} (h : Apt P .typed c o σ) (m : Mach) : Apt P m c o σ := by
  refine h.imp (fun h => ready_any h m) fun h => ?_
  cases hq : σ.Q c with
  | none => rw [hq] at h; exact h
  | some q =>
    rw [hq] at h
    refine ⟨h.1, ?_⟩
    have h := h.2
    revert h
    split
    · rename_i d hr
      rintro ⟨h₁, h₂, h₃, h₄⟩
      refine ⟨h₁, h₂, ?_, h₄⟩
      unfold AdmCheck at h₃ ⊢
      cases m with
      | typed => exact h₃
      | raw =>
        split at h₃
        · exact h₃
        · exact h₃
        · exact ⟨nofun, h₃.2⟩
        all_goals first | exact h₃ | exact fun h => (nomatch h)
    · exact id

/-- The transitions of the schedule in one pass, if each is one of the machine, with their operations, the last one first, and the last configuration. -/
def wend (P : Program (capΘ at4 sat ends) Empty) (m : Mach) : List (Nat × Nat) → Config (Ctl (capΘ at4 sat ends) Empty) → List (Nat × Stride) → Option (List (Nat × Stride) × Config (Ctl (capΘ at4 sat ends) Empty))
  | [], σ, l => some (l, σ)
  | x :: xs, σ, l => if Apt P m x.1 (hears P x σ) σ then
      refresh (advance P x.1 (hears P x σ) σ).1 (advance P x.1 (hears P x σ) σ).2.st fun st => wend P m xs ⟨(advance P x.1 (hears P x σ) σ).2.Q, st⟩ (stridesOf [(σ, (advance P x.1 (hears P x σ) σ).1)] ++ l)
    else none

/-- Such a pass is an execution, on both machines. -/
theorem wend_spec {P : Program (capΘ at4 sat ends) Empty} (m : Mach) : ∀ {xs : List (Nat × Nat)} {σ σ' : Config (Ctl (capΘ at4 sat ends) Empty)} {l l' : List (Nat × Stride)}, wend P .typed xs σ l = some (l', σ') →
    Run (Step P (Ext.empty _) m) (.running σ) (trace P σ (tread P xs σ)) (.running (after P σ (tread P xs σ))) ∧ l'.reverse = l.reverse ++ stridesOf (trace P σ (tread P xs σ)) ∧ after P σ (tread P xs σ) = σ'
  | [], σ, σ', l, l', h => by cases h; exact ⟨.nil _, by simp [tread, trace, stridesOf], rfl⟩
  | x :: xs, σ, σ', l, l', h => by
    unfold wend at h
    split at h
    · rename_i hr
      rw [refresh_eq] at h
      obtain ⟨h₁, h₂, h₃⟩ := wend_spec m h
      refine ⟨.cons (apt_step (apt_any hr m)) h₁, ?_, h₃⟩
      rw [h₂, List.reverse_append, strides_one, List.append_assoc]
      congr 1
      show _ = stridesOf ((σ, _) :: trace P _ _)
      unfold stridesOf
      rw [← List.filterMap_append]; rfl
    · cases h

/-- One pass of the schedule on the machine with typed observations decides it for both machines. -/
theorem wended {P : Program (capΘ at4 sat ends) Empty} {m : Mach} (cs : List (Nat × Nat × Nat)) {l : List (Nat × Stride)} {φ : Config (Ctl (capΘ at4 sat ends) Empty) → Prop} [DecidablePred φ]
    (h : (wend P .typed (phrases cs) P.init []).map (fun t => (t.1.reverse, decide (φ t.2))) = some (l, true)) : Strolled P m l φ := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h₃, h₄, h₅⟩ := wend_spec m h₁
  simp only [Prod.mk.injEq] at h₂
  refine ⟨_, _, h₃, ?_, by rw [h₅]; exact of_decide_eq_true h₂.2⟩
  rw [← h₂.1, h₄]; rfl

end

end Ern.Corpus.ControlFlow.Paths
