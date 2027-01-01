import Ern.ControlFlow.Verify
import Ern.ControlFlow.Order
import Ern.Corpus.ControlFlowBoot

/-!
# Control flow corpus: the second judgment and its correctness (test module)

Witnesses for the judgments (`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.7):

* `wD`: a finite fact domain, which is an instance for the tests and not the domain of B3. A fact lists
  the possible shared states, the known bindings, and the names bound to some scalar;
* `full`: one program whose entry reaches every represented form: `value`, `pure`, `readV`, `write`,
  `store`, `rmw`, `observe`, `endV`, `cas` with its two branches, sequence, conditional with an
  impossible alternative, repetition with a structured transfer, and creation followed by the
  observation C8, whose request waits while the child lives;
* `full_derived`, `full_secured`, `full_reaches`: its derivation without outstanding obligation, and the conclusion of
  `judge_run` on every finite prefix of its executions, with the rely established from the program;
* `spin_secured`: the same inside a divergent loop;
* `uninit_not_derivable`: the O9 contrast on an `Uninit` leaf, for every fact domain;
* `full_accepted`, `claimed_derivation`, `derived_not_accepted`: the second judgment is not the third one.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The instance of the fact domain -/

/-- The contracts of this module: the leaf 1 is Atomic. -/
abbrev Θ₃ : Contracts := wΘ [1]

/-- A finite fact: the possible shared states, the known bindings, the names bound to some scalar, and
whether a transfer carries a scalar. -/
structure WFact where
  sts : List Shared
  known : List (Nat × LVal) := []
  scal : List Nat := []
  pay : Bool := false

/-- The interpretation of a finite fact. It mentions no request. -/
def WFact.Holds (A : WFact) (pt : Point) : Prop :=
  pt.st ∈ A.sts ∧ (∀ p ∈ A.known, pt.env p.1 = some p.2) ∧
    (∀ x ∈ A.scal, ∃ v, pt.env x = some (.data [v])) ∧
    if A.pay then ∃ v, pt.pay = some (.data [v]) else pt.pay = none

section
variable (at4 : List Nat)

/-- The interference allowed around `c`: another context may end (C7). -/
def wRely (c : Nat) (st st' : Shared) : Prop :=
  st' = st ∨ ∃ d, d ≠ c ∧ wChk at4 d .term [] st ∧
    st' = (wOut (at4 := at4) d .term [] st).st

/-- The obligation of the two phases of the adapter at their position (B1.7, last row): a creation installs
the control of a live child under a new identity; a termination withdraws the control of the context,
which is no longer live. -/
def wDuty (c : Nat) (x : WX) (_ : List LVal) (st : Shared) (out : Out (wΘ at4) WX) :
    Prop :=
  match x with
  | .spawn => out.fresh = some (st.S.C.length, childCtl) ∧ out.st.S.Live st.S.C.length ∧
      out.retire = false
  | .term => out.retire = true ∧ ¬ out.st.S.Live c

/-- The instance: an obligation is a claim, discharged by its proof. -/
def wD : FactDom (wΘ at4) WX where
  Fact := WFact
  γ A _ pt := A.Holds pt
  rely := wRely at4
  Ob := Prop
  Holds p := p
  Duty := wDuty at4

end

/-! ## The program -/

/-- The plans in sequence. -/
def sequence : List (Plan Θ₃ WX) → Plan Θ₃ WX
  | [] => .skip
  | p :: ps => .seq p (sequence ps)

/-- An operation without failure branch. -/
def op₀ (h : Head Θ₃ WX) (x : Option Nat) : Plan Θ₃ WX := .op h x .skip .skip

/-- The repetition of the entry: observe the Atomic leaf until its value is zero, and transfer it to the
enclosing target. -/
def await : Plan Θ₃ WX := .block 0 (some 9) (.loop (.seq (op₀ (.observe (.var 1) .acquire) (some 10))
  (.seq (op₀ (.pure .isZero [.var 10]) (some 11)) (.cond (.var 11) (.exit 0 (some (.var 10))) .skip))))

/-- The last operation of the entry: a CAS whose failure branch evaluates a literal. -/
def attempt : Plan Θ₃ WX := .op (.cas (.var 1) .acqRel .acquire true (.lit (.data [6])) (.lit (.data [9])))
  (some 7) (op₀ (.value (some 1) (.data [0])) (some 8)) .skip

/-- The entry. The names 0, 1 and 2 are the designations of the ordinary static leaf, of the Atomic static
leaf, and of a local place. -/
def fullEntry : Plan Θ₃ WX := sequence [
  op₀ (.value (some 1) (.data [3])) (some 3),
  op₀ (.readV (.var 0)) (some 4),
  op₀ (.pure .isZero [.var 3]) (some 5),
  .cond (.var 4) .skip .trap,
  op₀ (.write (.var 2) (.lit (.data [7]))) none,
  op₀ (.store (.var 1) (some .release) (.lit (.data [5]))) none,
  op₀ (.rmw (.var 1) .acqRel () [.lit (.data [1])]) (some 6),
  await,
  op₀ (.endV (.var 2)) none,
  op₀ (.ext .spawn []) (some 12),
  op₀ (.join (.var 12)) none,
  attempt]

/-- The bindings that the entry receives. -/
def env₃ : List (Nat × LVal) := [(0, .desig 2 0), (1, .desig 3 1), (2, .desig 4 2)]

/-- The program: an ordinary static leaf with the content 5, an Atomic static leaf with the content 0, one right on each, and
a local place of the entry. -/
def full : Program Θ₃ WX where
  statics := [((none, none, 0), true), ((none, none, 0), true)]
  initV := fun l => if l = 0 then some 5 else none
  initObs := fun l => if l = 1 then some 0 else none
  prep := [(0, [0], .modify), (1, [1], .modify)]
  params := [2, 3]
  locals := [(none, 0)]
  entryEnv := fun n => match n with
    | 0 => some (.desig 2 0) | 1 => some (.desig 3 1) | 2 => some (.desig 4 2) | _ => none
  entry := fullEntry

/-! ## The shared states of the entry -/

/-- After the boot control: two derivations O1 and the entry O6. -/
def f₀ : Shared := effect 0 (.bootEnter [2, 3] [(none, 0)] : Demand Θ₃) .none
  (effect 0 (.bootDerive 1 [1] .modify : Demand Θ₃) .none
    (effect 0 (.bootDerive 0 [0] .modify : Demand Θ₃) .none full.initShared))
/-- After the write of the local place. -/
def f₁ : Shared := effect 0 (.write 4 2 [7] : Demand Θ₃) .none f₀
/-- After the store without read. -/
def f₂ : Shared := effect 0 (.store 3 1 (some .release) [5] : Demand Θ₃) .none f₁
/-- After the RMW: its effect does not depend on the observed value. -/
def f₃ : Shared := effect 0 (.rmw 3 1 .acqRel () [.data [1]] : Demand Θ₃) .none f₂
/-- After the end of the value of the local place. -/
def f₄ : Shared := effect 0 (.endV 2 : Demand Θ₃) .none f₃
/-- After the creation of the child. -/
def f₅ : Shared := (wOut (at4 := [1]) 0 .spawn [] f₄).st
/-- After the end of the child. -/
def f₆ : Shared := (wOut (at4 := [1]) 1 .term [] f₅).st
/-- After a CAS that writes. -/
def f₇ : Shared := effect 0 (.cas 3 1 .acqRel .acquire true 6 9 : Demand Θ₃) (.cas 6 true) f₆

/-- The boot control of `full` leads to the entry in the state `f₀`. -/
theorem full_open : Runs full .typed full.init (silent [0, 0, 0]) ∧
    (after full full.init (silent [0, 0, 0])).st = f₀ := ⟨by decide, rfl⟩

/-! ## Stability -/

section
variable {at4 : List Nat} {m : Mach}

/-- Without another live context, the allowed interference changes nothing. -/
theorem alone_stable {A : WFact} (h : ∀ st ∈ A.sts, ∀ d, d ≠ 0 → ¬ st.S.Live d) :
    Stable (wD at4) 0 A := by
  rintro pt st' ⟨hs, hp⟩ hr
  have : st' = pt.st := by
    rcases hr with rfl | ⟨d, hd, ⟨-, -, -, ht⟩, -⟩
    · rfl
    · refine absurd (SC.live_of_stk fun h0 => ?_) (h _ hs d hd)
      have := ht.initialOnly
      rw [h0] at this; cases this
  subst this; exact ⟨hs, hp⟩

theorem single_stable {A : WFact} (h : ∀ st ∈ A.sts, st.S.C.length = 1) : Stable (wD at4) 0 A :=
  alone_stable fun st hs d hd => not_live_of_ge (by rw [h st hs]; omega)

/-! ## Derivations of sequences -/

/-- The exits of a construct that only completes normally. -/
def only (B : WFact) : Exits (wD at4)
  | .normal => some B
  | .transfer _ => none

theorem holds_bind {A B : WFact} {env : Env} {pay : Option LVal} {st st' : Shared} {x : Option Nat}
    {w : Option LVal} (h : A.Holds ⟨env, pay, st⟩) (hs : st' ∈ B.sts)
    (hk : ∀ p ∈ B.known, p ∈ A.known ∧ some p.1 ≠ x ∨ x = some p.1 ∧ w = some p.2)
    (hc : ∀ y ∈ B.scal, y ∈ A.scal ∧ some y ≠ x ∨ x = some y ∧ ∃ v, w = some (.data [v]))
    (hp : B.pay = A.pay) : B.Holds ⟨bind env x w, pay, st'⟩ := by
  obtain ⟨-, h₁, h₂, h₃⟩ := h
  have hne : ∀ {y : Nat}, some y ≠ x → bind env x w y = env y := by
    intro y hy
    cases x with
    | none => rfl
    | some n =>
      cases w with
      | none => rfl
      | some v => simp only [ControlFlow.bind]; rw [ite_eq_right fun (h : y = n) => hy (congrArg some h)]
  refine ⟨hs, fun p hp => ?_, fun y hy => ?_, by rw [hp]; exact h₃⟩
  · rcases hk p hp with ⟨ha, hx⟩ | ⟨rfl, rfl⟩
    · exact (hne hx).trans (h₁ p ha)
    · simp [ControlFlow.bind]
  · rcases hc y hy with ⟨ha, hx⟩ | ⟨rfl, v, rfl⟩
    · obtain ⟨v, hv⟩ := h₂ y ha
      exact ⟨v, (hne hx).trans hv⟩
    · exact ⟨v, by simp [ControlFlow.bind]⟩

/-- A request that changes nothing in the shared state (B1.4). -/
def Still : Demand (wΘ at4) → Prop
  | .value _ _ | .pure _ _ | .readV _ _ | .observe _ _ _ | .join _ => True
  | _ => False

theorem still_mem {d : Demand (wΘ at4)} {o : Obs} {st : Shared} {l : List Shared} (h : Still d) : effect 0 d o st ∈ st :: l := by
  cases d <;> first | exact h.elim | exact .head _

/-- The same for a result `w` that the fact determines. -/
theorem holds_det {A B : WFact} {env : Env} {pay : Option LVal} {st st' : Shared} {x : Option Nat}
    (w : Option LVal) (h : A.Holds ⟨env, pay, st⟩) (hs : st' ∈ B.sts)
    (hk : ∀ p ∈ B.known, p ∈ A.known ∧ some p.1 ≠ x ∨ x = some p.1 ∧ w = some p.2)
    (hc : ∀ y ∈ B.scal, y ∈ A.scal ∧ some y ≠ x) (hp : B.pay = A.pay) :
    B.Holds ⟨ControlFlow.bind env x w, pay, st'⟩ :=
  holds_bind h hs hk (fun y hy => .inl (hc y hy)) hp

/-- An operation with a single next state, whose request does not depend on an unknown binding. -/
theorem core_one {A B : WFact} {h : Head (wΘ at4) WX} {x : Option Nat}
    {d : Demand (wΘ at4)} {st : Shared} (hA : A.sts = [st])
    (hreq : ∀ env, (∀ p ∈ A.known, env p.1 = some p.2) → h.request env = some (.core d))
    (hL : st.L = ⟨[], []⟩) (hc : Check 0 d st.S st.V)
    (hB : ∀ env pay o, A.Holds ⟨env, pay, st⟩ → Adm m d st o → (result st.S d o).1 = .normal ∧
      B.Holds ⟨bind env x (result st.S d o).2, pay, effect 0 d o st⟩) :
    CoreOK (wD at4) m 0 A h x (fun e => match e with | .normal => some B | .casFailure => none) := by
  refine coreOK_iff.2 fun pt hp => ?_
  obtain ⟨env, pay, st₁⟩ := pt
  obtain rfl : st₁ = st := by have := hp.1; rw [hA] at this; exact List.mem_singleton.1 this
  refine ⟨d, hreq _ hp.2.1, legal_of_check hL hc, fun o ho _ => ⟨B, ?_, ?_⟩⟩
  · rw [(hB env pay o hp ho).1]
  · exact (hB env pay o hp ho).2

/-- The rows of the operations and Sequence together (B1.7): an operation without failure branch, then the
rest. -/
theorem op_then {A B : WFact} {h : Head (wΘ at4) WX} {x : Option Nat} {q : Plan (wΘ at4) WX}
    {Out : Exits (wD at4)} {o : List Prop} (hA : Stable (wD at4) 0 A) (hB : Stable (wD at4) 0 B)
    (hc : CoreOK (wD at4) m 0 A h x
      (fun e => match e with | .normal => some B | .casFailure => none))
    (hq : Judge (wD at4) wExt m 0 B q Out o) (hb : h.Basic := by trivial) :
    Judge (wD at4) wExt m 0 A (.seq (.op h x .skip .skip) q) Out o := by
  refine .seq (O₁ := only B) (o₁ := []) hA (.core (O := []) (O' := []) hA hb (fun _ => hc) ?_ ?_) ?_ ?_
  · rintro _ ⟨⟩; exact ⟨hB, rfl⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩; exact hq
  · rintro ℓ _ ⟨⟩

end

/-- While the child lives, the allowed interference is its end; afterwards nothing changes. -/
theorem child_stable {A : WFact} (hA : A.sts = [f₅, f₆]) : Stable (wD [1]) 0 A := by
  rintro pt st' ⟨hs, hp⟩ hr
  have : st' ∈ [f₅, f₆] := by
    rcases hr with rfl | ⟨d, hd, ⟨-, -, -, ht⟩, rfl⟩
    · rw [← hA]; exact hs
    · have hl : pt.st.S.Live d := SC.live_of_stk fun h0 => by
        have := ht.initialOnly
        rw [h0] at this; cases this
      rw [hA] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
      match d, hd with
      | 1, _ =>
        rcases hs with h | h
        · rw [h]; exact .inr rfl
        · rw [h] at hl; exact absurd hl (by decide)
      | n + 2, _ =>
        refine absurd hl (not_live_of_ge ?_)
        rcases hs with h | h <;> rw [h]
        · show 2 ≤ n + 2; omega
        · show 2 ≤ n + 2; omega
  exact ⟨by rw [hA]; exact this, hp⟩

/-! ## The derivation of the entry -/

/-- The facts at the points of the entry. -/
def A₀ : WFact := { sts := [f₀], known := env₃ }
def A₁ : WFact := { sts := [f₀], known := (3, .data [3]) :: env₃ }
def A₂ : WFact := { sts := [f₀], known := (4, .data [5]) :: (3, .data [3]) :: env₃ }
def A₃ : WFact := { sts := [f₀], known := (5, .data [0]) :: (4, .data [5]) :: env₃ }
def A₄ : WFact := { sts := [f₁], known := env₃ }
def A₅ : WFact := { sts := [f₂], known := env₃ }
/-- The RMW result is some scalar; the fact on the state is the same for every observation. -/
def A₆ : WFact := { sts := [f₃], known := env₃, scal := [6] }
/-- The inductive fact of the repetition. -/
def A₇ : WFact := { sts := [f₃], known := env₃ }
def A₈ : WFact := { sts := [f₃], known := env₃, scal := [10] }
def A₉ : WFact := { sts := [f₃], known := env₃, scal := [10, 11] }
/-- The fact of the transfer: its payload is some scalar. -/
def A₁₀ : WFact := { sts := [f₃], known := env₃, pay := true }
def A₁₁ : WFact := { sts := [f₃], known := env₃, scal := [9] }
def A₁₂ : WFact := { sts := [f₄], known := env₃ }
/-- Between the creation and the observation of the end, the child lives or has ended. -/
def A₁₃ : WFact := { sts := [f₅, f₆], known := (12, .data [1]) :: env₃ }
def A₁₄ : WFact := { sts := [f₆], known := env₃ }
/-- After the failure of the CAS: the state is unchanged. -/
def A₁₅ : WFact := { sts := [f₆], known := env₃, scal := [7] }
/-- The exit of the entry, after both branches of the CAS. -/
def A₁₆ : WFact := { sts := [f₆, f₇], known := env₃, scal := [7] }

theorem dead₆ : ∀ st ∈ [f₆, f₇], ∀ d, d ≠ 0 → ¬ st.S.Live d := by
  intro st hs d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  match d, hd with
  | 1, _ => rcases hs with rfl | rfl <;> decide
  | n + 2, _ =>
    refine not_live_of_ge ?_
    rcases hs with rfl | rfl
    · show 2 ≤ n + 2; omega
    · show 2 ≤ n + 2; omega

theorem one {A : WFact} {st : Shared} (h : A.sts = [st]) (hl : st.S.C.length = 1) :
    Stable (wD [1]) 0 A :=
  single_stable fun st' hs => by rw [h, List.mem_singleton] at hs; subst hs; exact hl
theorem s₀ {A : WFact} (h : A.sts = [f₀]) : Stable (wD [1]) 0 A := one h rfl
theorem s₃ {A : WFact} (h : A.sts = [f₃]) : Stable (wD [1]) 0 A := one h rfl
theorem s₆ {A : WFact} (h : ∀ st ∈ A.sts, st ∈ [f₆, f₇]) : Stable (wD [1]) 0 A :=
  alone_stable fun st hs => dead₆ st (h st hs)

variable {m : Mach}

/-- The reading of a pure test on a name bound to some scalar: its operand is bound at every point of the
fact, with a value that depends on the point. -/
theorem isZero_ok : CoreOK (wD [1]) m 0 A₈ (.pure .isZero [.var 10]) (some 11)
    (fun e => match e with | .normal => some A₉ | .casFailure => none) := by
  refine coreOK_iff.2 fun pt hp => ?_
  obtain ⟨env, pay, st⟩ := pt
  obtain ⟨v, hv⟩ := hp.2.2.1 10 (by decide)
  obtain rfl : st = f₃ := List.mem_singleton.1 hp.1
  simp only at hv
  refine ⟨.pure .isZero [.data [v]], by simp [Head.request, evalAll, Opd.eval, hv],
    legal_of_check rfl ⟨trivial, rfl, projects_data⟩, fun o _ _ => ⟨A₉, rfl, ?_⟩⟩
  have kn : ∀ p ∈ A₉.known, p ∈ A₈.known ∧ some p.1 ≠ some 11 := by decide
  refine holds_bind hp (still_mem trivial) (fun p hp => .inl (kn p hp)) (fun y hy => ?_) rfl
  simp only [A₉, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl
  · exact .inl ⟨by decide, by decide⟩
  · exact .inr ⟨rfl, _, rfl⟩

/-- The row Repetition with its exit (B1.7): the backedge and the entry have the same fact, and the
transfer carries its own to the target, which binds the payload. -/
theorem await_derived : Judge (wD [1]) wExt m 0 A₆ await (only A₁₁) [] := by
  have hloop : Judge (wD [1]) wExt m 0 A₇
      (.loop (.seq (op₀ (.observe (.var 1) .acquire) (some 10))
        (.seq (op₀ (.pure .isZero [.var 10]) (some 11))
          (.cond (.var 11) (.exit 0 (some (.var 10))) .skip))))
      (fun e => match e with | .transfer 0 => some A₁₀ | _ => none) [] := by
    refine .loop (O₁ := fun e => match e with
      | .normal => some A₉ | .transfer 0 => some A₁₀ | _ => none) (s₃ rfl) ?_ ?_ ?_
    · refine op_then (B := A₈) (s₃ rfl) (s₃ rfl) (core_one (d := .observe 3 1 .acquire) rfl
        (fun env h => by simp [Head.request, Opd.eval, h (1, .desig 3 1) (by decide), LVal.desig?])
        rfl (by decide) fun env pay o h ho => ?_) ?_
      · cases o with
        | val v =>
          have kn : ∀ p ∈ A₈.known, p ∈ A₇.known ∧ some p.1 ≠ some 10 := by decide
          refine ⟨rfl, holds_bind h (still_mem trivial) (fun p hp => .inl (kn p hp)) (fun y hy => ?_) rfl⟩
          obtain rfl : y = 10 := List.mem_singleton.1 hy
          exact .inr ⟨rfl, v, rfl⟩
        | _ => exact ho.1.elim
      · refine op_then (B := A₉) (s₃ rfl) (s₃ rfl) isZero_ok ?_
        refine .cond (side := fun _ => some A₉) (O := []) (o₁ := []) (o₂ := []) (s₃ rfl)
          (fun _ pt hp => ?_) ?_ ?_
        · obtain ⟨v, hv⟩ := hp.2.2.1 11 (by decide)
          exact ⟨_, A₉, by simp only [testOf, Opd.eval, hv]; rfl, rfl, hp⟩
        · rintro _ ⟨⟩
          refine .exit (B := A₁₀) (s₃ rfl) (s₃ rfl) rfl fun pt hp => ?_
          obtain ⟨v, hv⟩ := hp.2.2.1 10 (by decide)
          refine ⟨some (.data [v]), ?_, (fun h => by cases h), hp.1, hp.2.1,
            (fun _ h => by cases h), v, rfl⟩
          rintro _ ⟨⟩; exact ⟨hv, by simp⟩
        · rintro _ ⟨⟩; exact .skip (s₃ rfl) rfl
    · rintro _ ⟨⟩ pt hp
      exact ⟨hp.1, hp.2.1, (fun _ h => by cases h), hp.2.2.2⟩
    · intro ℓ B hB
      cases ℓ with
      | zero => exact ⟨B, hB, .refl B⟩
      | succ n => cases hB
  refine .conseq (A' := A₇) (o := []) (O₁ := only A₁₁)
    (fun pt hp => ⟨hp.1, hp.2.1, (fun _ h => by cases h), hp.2.2.2⟩)
    (.block (s₃ rfl) hloop ?_ ?_ ?_) (.refl _) (fun _ h => h)
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
    refine ⟨A₁₁, rfl, s₃ rfl, fun pt hp => ?_⟩
    obtain ⟨hs, hk, -, v, hv⟩ := hp
    have hk' : ∀ p ∈ A₁₁.known, p.1 ≠ 9 := by decide
    refine ⟨hs, fun p hp => ?_, fun y hy => ?_, rfl⟩
    · simp only [hv, ControlFlow.bind, ite_eq_right (hk' p hp)]; exact hk p hp
    · obtain rfl : y = 9 := List.mem_singleton.1 hy
      exact ⟨v, by simp [hv, ControlFlow.bind]⟩
  · intro ℓ B hℓ hB
    cases ℓ with
    | zero => exact absurd rfl hℓ
    | succ n => cases hB

/-- The row "Calls, actions and creation" (B1.7) on the creation C4 of the adapter: legality on the whole
fact, and the duty of the installation at its position. -/
theorem spawn_ok : ExtOK (wD [1]) wExt m 0 A₁₂ .spawn [] (some 12)
    (fun z vs => match z, vs with | .spawn, [] => some A₁₂ | _, _ => none)
    (fun e => match e with | .normal => some A₁₃ | .casFailure => none) none := by
  have key : ∀ {y : WX} {vs : List LVal} {B : WFact},
      (match y, vs with | .spawn, [] => some A₁₂ | _, _ => none) = some B →
        y = .spawn ∧ vs = [] ∧ B = A₁₂ := by
    intro y vs B h
    cases y <;> cases vs <;> cases h; exact ⟨rfl, rfl, rfl⟩
  have hl : wChk [1] 0 .spawn [] f₄ := by decide
  refine ⟨fun pt hp => ⟨[], A₁₂, rfl, rfl, hp⟩, fun y vs B pt hB hp => ?_,
    fun y vs B pt o out hB hp _ hs => ?_, fun _ _ _ _ _ _ _ _ h => h.elim⟩
  · obtain ⟨rfl, rfl, rfl⟩ := key hB
    rw [List.mem_singleton.1 hp.1]; exact hl
  · obtain ⟨rfl, rfl, rfl⟩ := key hB
    obtain ⟨env, pay, st⟩ := pt
    obtain rfl : st = f₄ := List.mem_singleton.1 hp.1
    obtain ⟨-, -, rfl⟩ := hs
    refine ⟨⟨rfl, (by decide : f₅.S.Live f₄.S.C.length), rfl⟩, fun _ => ⟨A₁₃, rfl, ?_⟩⟩
    exact holds_det (some (.data [1])) hp (.head _) (by decide) (by decide) rfl

/-- B1.3: the observation C8 of the child. The request is legal while the child lives and after its
end, and the only state that the success leads to is the one after the end. -/
theorem join_ok : CoreOK (wD [1]) m 0 A₁₃ (.join (.var 12)) none
    (fun e => match e with | .normal => some A₁₄ | .casFailure => none) := by
  refine coreOK_iff.2 fun pt hp => ?_
  obtain ⟨env, pay, st⟩ := pt
  have hs : st = f₅ ∨ st = f₆ := by simpa [A₁₃] using hp.1
  have h12 : env 12 = some (.data [1]) := hp.2.1 (12, .data [1]) (.head _)
  refine ⟨.join 1, by simp [Head.request, Opd.eval, h12, LVal.one?], ?_, fun o _ he => ?_⟩
  · rcases hs with rfl | rfl
    · exact legal_of_check rfl (by decide : Check 0 (.join 1) f₅.S f₅.V)
    · exact legal_of_check rfl (by decide : Check 0 (.join 1) f₆.S f₆.V)
  · rcases hs with rfl | rfl
    · exact absurd he (by decide : ¬ Enabled (.join 1 : Demand Θ₃) f₅)
    · exact ⟨A₁₄, rfl, hp.2.1 |> fun h => ⟨.head _, fun p hp => h p (.tail _ hp),
        fun _ h => (by cases h), hp.2.2.2⟩⟩

/-- Row `rmw`/`cas` (B1.7): both branches of the CAS are covered, each with the observed value that
it binds and its own effect. -/
theorem attempt_derived : Judge (wD [1]) wExt m 0 A₁₄ attempt (only A₁₆) [] := by
  refine .core (O := []) (O' := []) (post := fun e => match e with
    | .normal => some A₁₆ | .casFailure => some A₁₅) (s₆ (by simp [A₁₄])) trivial (fun _ => ?_) ?_ ?_
  · refine coreOK_iff.2 fun pt hp => ?_
    obtain ⟨env, pay, st⟩ := pt
    obtain rfl : st = f₆ := List.mem_singleton.1 hp.1
    have h1 : env 1 = some (.desig 3 1) := hp.2.1 (1, .desig 3 1) (by decide)
    refine ⟨.cas 3 1 .acqRel .acquire true 6 9,
      by simp [Head.request, Opd.eval, h1, LVal.desig?, LVal.one?],
      legal_of_check rfl (by decide : Check 0 (.cas 3 1 .acqRel .acquire true 6 9) f₆.S f₆.V),
      fun o ho _ => ?_⟩
    have kn : ∀ p ∈ env₃, p ∈ A₁₄.known ∧ some p.1 ≠ some 7 := by decide
    cases o with
    | cas v b =>
      have hsc : ∀ y ∈ [7], y ∈ A₁₄.scal ∧ some y ≠ some 7 ∨ some 7 = some y ∧
          ∃ v', some (LVal.data [v]) = some (.data [v']) := fun y hy => by
        obtain rfl := List.mem_singleton.1 hy; exact .inr ⟨rfl, v, rfl⟩
      cases b with
      | true => exact ⟨A₁₆, rfl, holds_bind hp (.tail _ (.head _)) (fun p hp => .inl (kn p hp)) hsc rfl⟩
      | false => exact ⟨A₁₅, rfl, holds_bind hp (.head _) (fun p hp => .inl (kn p hp)) hsc rfl⟩
    | _ => exact ho.1.elim
  · rintro _ ⟨⟩; exact ⟨s₆ (by simp [A₁₆]), rfl⟩
  · rintro _ ⟨⟩
    refine .core (O := []) (O' := []) (post := fun e => match e with
      | .normal => some A₁₆ | .casFailure => none) (s₆ (by simp [A₁₅])) trivial (fun _ => ?_) ?_ ?_
    · refine core_one (d := .value (some 1) (.data [0])) rfl (fun _ _ => rfl) rfl (by decide)
        fun env pay o h _ => ⟨rfl, ?_⟩
      exact holds_det (some (.data [0])) h (still_mem trivial) (by decide) (by decide) rfl
    · rintro _ ⟨⟩; exact ⟨s₆ (by simp [A₁₆]), rfl⟩
    · rintro _ ⟨⟩

/-- The premises of `judge_run` for `full`: a derivation of its entry, without outstanding obligation, for the
observations of either machine. It uses every row of the table of B1.7. -/
theorem full_derived : Judge (wD [1]) wExt m 0 A₀ fullEntry (only A₁₆) [] := by
  have e0 : ∀ {env : Env}, (∀ p ∈ env₃, env p.1 = some p.2) → env 0 = some (.desig 2 0) :=
    fun h => h (0, .desig 2 0) (by decide)
  have e1 : ∀ {env : Env}, (∀ p ∈ env₃, env p.1 = some p.2) → env 1 = some (.desig 3 1) :=
    fun h => h (1, .desig 3 1) (by decide)
  have e2 : ∀ {env : Env}, (∀ p ∈ env₃, env p.1 = some p.2) → env 2 = some (.desig 4 2) :=
    fun h => h (2, .desig 4 2) (by decide)
  refine op_then (B := A₁) (s₀ rfl) (s₀ rfl) (core_one (d := .value (some 1) (.data [3])) rfl
    (fun _ _ => rfl) rfl (by decide) fun env pay o h _ =>
      ⟨rfl, holds_det (some (.data [3])) h (.head _) (by decide) (by decide) rfl⟩) ?_
  refine op_then (B := A₂) (s₀ rfl) (s₀ rfl) (core_one (d := .readV 2 0) rfl
    (fun env h => by simp [Head.request, Opd.eval, h (0, .desig 2 0) (by decide), LVal.desig?])
    rfl (by decide) fun env pay o h ho => ?_) ?_
  · cases o with
    | content vs =>
      obtain ⟨h1, h2⟩ := ho
      have hr : region f₀.S 0 = [0] := by decide
      simp only [Shape, hr, List.length_singleton] at h1
      match vs, h1 with
      | [v], _ =>
        have := (h2 0 (by decide)).1 (by decide)
        rw [hr] at this
        have hv : some v = some 5 := this
        cases hv
        exact ⟨rfl, holds_det (some (.data [5])) h (.head _) (by decide) (by decide) rfl⟩
    | _ => exact ho.1.elim
  refine op_then (B := A₃) (s₀ rfl) (s₀ rfl) (core_one (d := .pure .isZero [.data [3]]) rfl
    (fun env h => by simp [Head.request, evalAll, Opd.eval, h (3, .data [3]) (by decide)])
    rfl (by decide) fun env pay o h _ =>
      ⟨rfl, holds_det (some (.data [0])) h (.head _) (by decide) (by decide) rfl⟩) ?_
  refine .seq (O₁ := only A₃) (o₁ := []) (o₂ := []) (s₀ rfl)
    (.cond (side := fun b => if b then some A₃ else none) (O := []) (o₁ := []) (o₂ := []) (s₀ rfl)
      (fun _ pt hp => ⟨true, A₃, ?_, rfl, hp⟩) ?_ ?_) ?_ ?_
  · simp [testOf, Opd.eval, hp.2.1 (4, .data [5]) (by decide), LVal.one?]
  · rintro _ ⟨⟩; exact .skip (s₀ rfl) rfl
  · rintro _ ⟨⟩
  rotate_left
  · rintro _ _ ⟨⟩
  rintro _ ⟨⟩
  refine op_then (B := A₄) (s₀ rfl) (one rfl rfl) (core_one (d := .write 4 2 [7]) rfl
    (fun env h => by simp [Head.request, Opd.eval, h (2, .desig 4 2) (by decide), LVal.desig?, LVal.data?])
    rfl (by decide) fun env pay o h _ => ⟨rfl, holds_det none h (.head _) (by decide) (by decide) rfl⟩) ?_
  refine op_then (B := A₅) (one rfl rfl) (one rfl rfl)
    (core_one (d := .store 3 1 (some .release) [5]) rfl
      (fun env h => by simp [Head.request, Opd.eval, e1 h, LVal.desig?, LVal.data?])
      rfl (by decide) fun env pay o h _ =>
        ⟨rfl, holds_det none h (.head _) (by decide) (by decide) rfl⟩) ?_
  refine op_then (B := A₆) (one rfl rfl) (s₃ rfl)
    (core_one (d := .rmw 3 1 .acqRel () [.data [1]]) rfl
      (fun env h => by simp [Head.request, evalAll, Opd.eval, e1 h, LVal.desig?])
      rfl (by decide) fun env pay o h ho => ?_) ?_
  · cases o with
    | val v =>
      have kn : ∀ p ∈ env₃, p ∈ A₅.known ∧ some p.1 ≠ some 6 := by decide
      refine ⟨rfl, holds_bind h (.head _) (fun p hp => .inl (kn p hp)) (fun y hy => ?_) rfl⟩
      obtain rfl : y = 6 := List.mem_singleton.1 hy
      exact .inr ⟨rfl, v, rfl⟩
    | _ => exact ho.1.elim
  refine .seq (O₁ := only A₁₁) (o₁ := []) (o₂ := []) (s₃ rfl) await_derived ?_ (by rintro _ _ ⟨⟩)
  rintro _ ⟨⟩
  refine op_then (B := A₁₂) (s₃ rfl) (one rfl rfl) (core_one (d := .endV 2) rfl
    (fun env h => by simp [Head.request, Opd.eval, e2 h, LVal.desig?])
    rfl (by decide) fun env pay o h _ => ⟨rfl, holds_det none h (.head _) (by decide) (by decide) rfl⟩) ?_
  refine .seq (O₁ := only A₁₃) (o₁ := []) (o₂ := []) (one rfl rfl)
    (.ext (O := []) (O₁ := []) (O₂ := []) (one rfl rfl) ?_ (fun _ => spawn_ok) ?_ ?_ ?_)
    ?_ (by rintro _ _ ⟨⟩)
  · intro y vs B hB
    cases y <;> cases vs <;> cases hB; exact one rfl rfl
  · rintro _ ⟨⟩; exact ⟨child_stable rfl, rfl⟩
  · rintro _ ⟨⟩
  · rintro _ ⟨⟩
  rintro _ ⟨⟩
  refine op_then (B := A₁₄) (child_stable rfl) (s₆ (by simp [A₁₄])) join_ok ?_
  refine .seq (O₁ := only A₁₆) (o₁ := []) (o₂ := []) (s₆ (by simp [A₁₄])) attempt_derived ?_
    (by rintro _ _ ⟨⟩)
  rintro _ ⟨⟩; exact .skip (s₆ (by simp [A₁₆])) rfl

/-! ## The rely, from the program -/

/-- Every context other than the initial one runs the body of the children of the adapter. -/
def Kids {at4 : List Nat} (σ : Config (Ctl (wΘ at4) WX)) : Prop :=
  ∀ d, d ≠ 0 → ∀ q, σ.Q d = some q → q = childCtl

/-- Whatever the plans of the initial context of a program without functions, a transition of another context is the end of a child. -/
theorem step_kids {at4 : List Nat} {P : Program (wΘ at4) WX}
    {σ σ' : Config (Ctl (wΘ at4) WX)} {a : Act (wΘ at4) WX}
    (hP : P.funs = []) (h : Step P wExt m σ a (.running σ')) (hk : Kids σ) :
    Kids σ' ∧ (a.ctx ≠ 0 → wRely at4 0 σ.st σ'.st) := by
  have other : ∀ {c d : Nat} {ch : CtlChange (Ctl (wΘ at4) WX)} {st : Shared}
      {q : Ctl (wΘ at4) WX}, d ≠ c → ch.fresh = none → (σ.next c ch st).Q d = some q →
        σ.Q d = some q := by
    intro c d ch st q hd hf hq
    rwa [next_other hd (by rw [hf]; rintro _ _ ⟨⟩)] at hq
  cases h with
  | @tau c q q' hq ht =>
    have hc : c = 0 := Decidable.byContradiction fun hc => by
      rw [hk c hc q hq] at ht; cases ht
    subst hc
    exact ⟨fun d hd q hq => hk d hd q (other hd rfl hq), fun h => absurd rfl h⟩
  | complete => exact ⟨fun d hd q hq => hk d hd q (other hd rfl hq), fun h => absurd rfl h⟩
  | failed _ _ hf => exact hf.elim
  | @op c q r o out hq hr ho hout =>
    by_cases hc : c = 0
    · subst hc
      refine ⟨fun d hd q' hq' => ?_, fun h => absurd rfl h⟩
      cases r with
      | core _ =>
        obtain ⟨-, -, -, -, hf, -⟩ := hout
        exact hk d hd q' (other hd (by show P.brings q σ.st.S out = none; unfold Program.brings; rw [hf, born_funless hP hr]; rfl) hq')
      | ext x args =>
        obtain ⟨-, -, rfl⟩ := hout
        rw [brings_ext hr] at hq'
        cases x with
        | term => exact hk d hd q' (other hd rfl hq')
        | spawn =>
          by_cases he : d = σ.st.S.C.length
          · subst he
            have : some childCtl = some q' := by
              rw [← hq']; simp [Config.next, CtlChange.apply, setAt, wOut]
            cases this; rfl
          · refine hk d hd q' ?_
            rwa [next_other hd (by rintro _ _ ⟨⟩; exact Ne.symm he)] at hq'
    · have hq₀ := hk c hc q hq
      subst hq₀
      have hr' : r = .ext .term [] := by cases hr; rfl
      subst hr'
      obtain ⟨hw, -, rfl⟩ := hout
      rw [brings_ext hr]
      refine ⟨fun d hd q' hq' => ?_, fun _ => .inr ⟨c, hc, hw, rfl⟩⟩
      by_cases he : d = c
      · subst he; simp [Config.next, CtlChange.apply, setAt, wOut] at hq'
      · exact hk d hd q' (other he rfl hq')

/-- The premise on the other contexts (B1.7), for every execution of a program over the adapter. -/
theorem kids_respect {at4 : List Nat} {P : Program (wΘ at4) WX}
    {h : List (Config (Ctl (wΘ at4) WX) × Act (wΘ at4) WX)}
    {s s' : RunState (Ctl (wΘ at4) WX)} (hP : P.funs = []) (hr : Run (Step P wExt m) s h s') :
    ∀ σ, s = .running σ → Kids σ → Respects (wD at4) 0 h s' := by
  induction hr with
  | nil => intros; trivial
  | @cons σ a s₁ s₂ h hst hr ih =>
    rintro _ ⟨⟩ hk
    cases hr with
    | nil => rintro hc σ' rfl; exact (step_kids hP hst hk).2 hc
    | cons hst' hr' =>
      exact ⟨(step_kids hP hst hk).2, ih _ rfl (step_kids hP hst hk).1⟩

/-! ## The executions of `full` -/

/-- The configuration that starts the entry of `full`. -/
def full₀ : Config (Ctl Θ₃ WX) := after full full.init (silent [0, 0, 0])

theorem full_entry : Entry (wD [1]) wExt m 0 A₀ fullEntry (only A₁₆) full₀ where
  derived := ⟨[], full_derived, fun _ h => by cases h⟩
  live c := by
    match c with
    | 0 => exact ⟨fun _ => (by decide : f₀.S.Live 0), fun _ h => by cases h⟩
    | n + 1 => exact ⟨fun h => absurd rfl h, fun h => absurd h (not_live_of_ge (by
        show 1 ≤ n + 1; omega))⟩
  control := ⟨_, rfl, trivial, rfl, rfl, .head _, by decide, (fun _ h => by cases h), rfl⟩

/-- `full` (B1.7): on every finite prefix of every execution of its entry, for either machine and
any schedule, the request of the initial context is formed and legal and its exits have their facts.
No premise concerns the prefix: the rely comes from the program (`kids_respect`). -/
theorem full_secured {h : List (Config (Ctl Θ₃ WX) × Act Θ₃ WX)} {σ : Config (Ctl Θ₃ WX)}
    (hr : Run (Step full wExt m) (.running full₀) h (.running σ)) {q : Ctl Θ₃ WX}
    (hq : σ.Q 0 = some q) (hu : q.phase.User) :
    Secured (wD [1]) wExt full 0 (only A₁₆) σ q :=
  judge_run (wExt_lawful m) full_entry hr (kids_respect rfl hr _ rfl fun d hd q hq => by
    match d, hd with
    | n + 1, _ => cases hq) hq hu

/-- `full`: no prefix exposes an illegal request of the initial context, the epilogue included. -/
theorem full_no_reject {h : List (Config (Ctl Θ₃ WX) × Act Θ₃ WX)} {σ : Config (Ctl Θ₃ WX)}
    (hr : Run (Step full wExt m) (.running full₀) h (.running σ)) : ¬ Pending full wExt σ 0 .reject := by
  have hloc := run_local (D := wD [1]) (wExt_lawful m) hr rfl .refl (full_entry (m := m)).live (full_entry (m := m)).registered
    (kids_respect rfl hr _ rfl fun d hd q hq => by
      match d, hd with
      | n + 1, _ => cases hq) _ rfl
  refine judge_no_reject (D := wD [1]) rfl (wExt_lawful m) full_entry ?_ (fun q hq hb => by
    obtain ⟨q₀, hq₀, hb₀⟩ := localRun_body (wExt_lawful m) (full_entry (m := m)).live hloc hq hb
    cases hq₀; cases hb₀) hloc
  rintro _ ⟨⟩ ⟨env, pay, st⟩ hp
  have hs : st = f₆ ∨ st = f₇ := by simpa [A₁₆] using hp.1
  rcases hs with rfl | rfl
  · exact legal_of_check rfl (by decide : Check 0 .bootExit f₆.S f₆.V)
  · exact legal_of_check rfl (by decide : Check 0 .bootExit f₇.S f₇.V)

/-- The schedule up to the observation C8, with one iteration that observes 6 and one that observes 0. -/
def toJoin : List (Nat × Obs) := solo full 0 80 full₀
  [.none, .content [5], .none, .none, .none, .val 5, .val 6, .none, .val 0, .none, .none, .none]
/-- The end of the child, then the rest of the entry, the epilogue and the record of completion. -/
def fromJoin (os : List Obs) : List (Nat × Obs) :=
  (1, .none) :: solo full 0 40 (after full full₀ (toJoin ++ [(1, .none)])) (.none :: os ++ [.none, .none])

/-- Non-vacuity: the prefixes of `full` reach every represented form. The observation C8 waits,
legal, while the child lives; it is kept by the end of the child, then succeeds; both branches of
the CAS are reached, and the program ends normally. -/
theorem full_reaches :
    Runs full .typed full₀ toJoin ∧
    issued 0 (trace full full₀ toJoin) = [.value (some 1) (.data [3]), .readV (.var 0),
      .pure .isZero [.var 3], .write (.var 2) (.lit (.data [7])),
      .store (.var 1) (some .release) (.lit (.data [5])), .rmw (.var 1) .acqRel () [.lit (.data [1])],
      .observe (.var 1) .acquire, .pure .isZero [.var 10], .observe (.var 1) .acquire,
      .pure .isZero [.var 10], .endV (.var 2), .ext .spawn []] ∧
    Pending full wExt (after full full₀ toJoin) 0 .waiting ∧
    Pending full wExt (after full full₀ (toJoin ++ [(1, .none)])) 0 .ok ∧
    (∀ os ∈ [[Obs.cas 6 true], [Obs.cas 5 false, .none]],
      Runs full .typed full₀ (toJoin ++ fromJoin os) ∧
      ((after full full₀ (toJoin ++ fromJoin os)).Q 0).map (·.phase) = some .completed) ∧
    issued 0 (trace full full₀ (toJoin ++ fromJoin [.cas 5 false, .none])) =
      issued 0 (trace full full₀ (toJoin ++ fromJoin [.cas 6 true])) ++ [.value (some 1) (.data [0])] := by
  refine ⟨by decide, rfl, ⟨_, .core (.join 1), rfl, rfl, legal_of_check rfl (by decide), ?_⟩,
    ⟨_, .core (.join 1), rfl, rfl, legal_of_check rfl (by decide), ?_⟩, by decide, rfl⟩
  · show ¬ Enabled (.join 1 : Demand Θ₃) (after full full₀ toJoin).st; decide
  · exact ⟨(by decide : Enabled (.join 1 : Demand Θ₃) (after full full₀ (toJoin ++ [(1, .none)])).st), id⟩

/-! ## The O9 contrast on an `Uninit` leaf -/

/-- An entry that reads the second static leaf of `closed`, which is `Uninit`. -/
def readFirst : Program Θ₂ WX := closed 0 (.op (.readV (.var 1)) none .skip .skip)
/-- The shared state at its start, for any entry of `closed`. -/
def g₀ : Shared := (from₀ readFirst (silent [0, 0, 0])).st
/-- The fact that describes exactly this state, with the designation of the leaf. -/
def G₀ : WFact := { sts := [g₀], known := [(1, .desig 3 1)] }
/-- The state and the fact after the initialization of the leaf by O10. -/
def g₁ : Shared := effect 0 (.write 3 1 [4] : Demand Θ₂) .none g₀
def G₁ : WFact := { sts := [g₁], known := [(1, .desig 3 1)] }

/-- The O9 contrast (B1.7; S1 §66.1). The entry is reached from the initial configuration, at a point
where the leaf is `Uninit` and every other condition of O9 holds. In every fact domain, for every extension, no derivation of the read
from a fact whose interpretation contains this point discharges its obligations: the reached state
is the counterexample to the legality that the rule requires. In particular, none exists without
obligation. -/
theorem uninit_not_derivable :
    Runs readFirst .typed readFirst.init (silent [0, 0, 0]) ∧
    ∃ q, (from₀ readFirst (silent [0, 0, 0])).Q 0 = some q ∧ q.cur = .run readFirst.entry ∧
      OnlyInitFails (Θ := Θ₂) 0 3 1 g₀ ∧
      ∀ (D : FactDom Θ₂ WX) (E : Ext Θ₂ WX) (m : Mach) (A : D.Fact) (Out : Exits D),
        D.γ A 0 ⟨q.env, q.pay, g₀⟩ → (∀ O, Judge D E m 0 A readFirst.entry Out O → ¬ Discharged D O) ∧
          ¬ Judge D E m 0 A readFirst.entry Out [] := by
  have hu : OnlyInitFails (Θ := Θ₂) 0 3 1 g₀ := onlyInit_of_check rfl (by decide)
  refine ⟨by decide, _, rfl, rfl, hu, fun D E m A Out hp => ?_⟩
  have key : ∀ O, Judge D E m 0 A readFirst.entry Out O → ¬ Discharged D O := fun O hj =>
    not_derivable hp (fun r hr hl => by
      cases hr; exact hu.illegal hl) hj
  exact ⟨key, fun hj => key [] hj fun _ h => by cases h⟩

/-- Its twin: with the initialization before the read, the same read is derived without obligation, from
the fact of the same state. -/
theorem init_derivable : Judge (wD []) wExt m 0 G₀
    (.seq (.op (.write (.var 1) (.lit (.data [4]))) none .skip .skip) readFirst.entry) (only G₁) [] := by
  refine op_then (B := G₁) (single_stable (by intro st h; cases List.mem_singleton.1 h; rfl))
    (single_stable (by intro st h; cases List.mem_singleton.1 h; rfl))
    (core_one (d := .write 3 1 [4]) rfl (fun env h => by
      simp [Head.request, Opd.eval, h (1, .desig 3 1) (by decide), LVal.desig?, LVal.data?])
      rfl (by decide) fun env pay o h _ => ⟨rfl, holds_det none h (.head _) (by decide) (by decide) rfl⟩) ?_
  have hs : Stable (wD []) 0 G₁ :=
    single_stable (by intro st h; cases List.mem_singleton.1 h; rfl)
  refine .core (O := []) (O' := []) hs trivial (fun _ => core_one (B := G₁) (d := .readV 3 1) rfl (fun env h => by
      simp [Head.request, Opd.eval, h (1, .desig 3 1) (by decide), LVal.desig?])
      rfl (by decide) fun env pay o h ho => ?_) ?_ ?_
  · cases o with
    | content vs => exact ⟨rfl, holds_bind h (.head _) (fun p hp => .inl ⟨hp, by simp⟩)
        (fun _ h => by cases h) rfl⟩
    | _ => exact ho.1.elim
  · rintro _ ⟨⟩; exact ⟨hs, rfl⟩
  · rintro _ ⟨⟩

/-! ## Inside a divergent loop -/

/-- Row Repetition (B1.7): the loop of `spin` is derived with no exit at all, its execution
diverges (`spin_diverges`), and the conclusion holds at each of its configurations. -/
theorem spin_secured : Judge (wD []) wExt .typed 0 { sts := [g₀] } spin.entry (fun _ => none) [] ∧
    ∃ σ a, (sem spin wExt .typed).Diverges σ a ∧ ∀ n q, (σ n).Q 0 = some q → q.phase.User →
      Secured (wD []) wExt spin 0 (fun _ => none) (σ n) q := by
  have hs : Stable (wD []) 0 { sts := [g₀] } :=
    single_stable (by intro st h; cases List.mem_singleton.1 h; rfl)
  have hj : Judge (wD []) wExt .typed 0 { sts := [g₀] } spin.entry (fun _ => none) [] :=
    .loop (O₁ := only { sts := [g₀] }) hs (.skip hs rfl) (by rintro _ ⟨⟩; exact .refl _) (by rintro _ _ ⟨⟩)
  obtain ⟨σ, a, hd, h0, -, -⟩ := spin_diverges
  have hkids : ∀ n, Kids (σ n) := by
    intro n
    induction n with
    | zero =>
      rw [h0]; intro d hd q hq
      match d, hd with
      | n + 1, _ => cases hq
    | succ n ih => exact (step_kids rfl (hd n) ih).1
  have he : Entry (wD []) wExt .typed 0 { sts := [g₀] } spin.entry (fun _ => none) (σ 0) := by
    rw [h0]
    refine ⟨⟨[], hj, fun _ h => by cases h⟩, fun c => ?_, _, rfl, trivial, rfl, rfl, .head _,
      (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
    match c with
    | 0 => exact ⟨fun _ => (by decide : g₀.S.Live 0), fun _ h => by cases h⟩
    | n + 1 => exact ⟨fun h => absurd rfl h, fun h => absurd h (not_live_of_ge (by
        show 1 ≤ n + 1; omega))⟩
  exact ⟨hj, σ, a, hd, fun n q hq hu => judge_diverges (wExt_lawful _) hd he
    (fun n => (step_kids rfl (hd n) (hkids n)).2) n hq hu⟩

/-! ## The second judgment and the third one -/

/-- An obligation left outstanding is a claim, not a proof (B1.7): the illegal read has a derivation whose
obligation is false, and none whose obligations are discharged. -/
theorem claimed_derivation : ∃ O, Judge (wD []) wExt m 0 G₀ readFirst.entry (only G₀) O ∧
    ¬ Discharged (wD []) O := by
  have hs : Stable (wD []) 0 G₀ :=
    single_stable (by intro st h; cases List.mem_singleton.1 h; rfl)
  refine ⟨[False], .core (O := [False]) (O' := []) (post := fun e => match e with
    | .normal => some G₀ | .casFailure => none) hs trivial (fun h => (h False (.head _)).elim) ?_ ?_,
    fun h => h False (.head _)⟩
  · rintro _ ⟨⟩; exact ⟨hs, rfl⟩
  · rintro _ ⟨⟩

/-- The premises of `SafeAccepted` on the formation of `full` (B1.6). -/
theorem full_init : InitContract full where
  disjoint := wΘ_dd _
  statics := by show StaticsOK [((none, none, 0), true), ((none, none, 0), true)]; decide
  sources l := by
    match l with
    | 0 => exact ⟨fun _ => (by decide : ContentLeaf Θ₃ (SC.ofS3 (S3.init
        [((none, none, 0), true), ((none, none, 0), true)])) 0), fun _ => by simp [full]⟩
    | 1 => exact ⟨fun h => absurd rfl h, fun h => absurd h (by
        show ¬ ContentLeaf Θ₃ (SC.ofS3 (S3.init
          [((none, none, 0), true), ((none, none, 0), true)])) 1; decide)⟩
    | n + 2 => exact ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (by
        show 2 ≤ n + 2; omega))⟩
  valid l v h := by
    simp only [full] at h
    split at h
    · cases h; show 5 < 100; decide
    · cases h
  observed l := by
    show (if l = 1 then some 0 else none) ≠ none ↔ _
    constructor
    · intro h
      have hl : l = 1 := Decidable.byContradiction fun hn => h (ite_eq_right hn)
      subst hl; exact (by decide : ObservedLeaf Θ₃ (SC.ofS3 (S3.init [((none, none, 0), true), ((none, none, 0), true)])) 1)
    · intro h
      have hl : l < 2 := h.2.1.lt
      by_cases e : l = 1
      · rw [ite_eq_left e]; nofun
      · exfalso
        have key : ∀ l < 2, l ≠ 1 → ¬ ObservedLeaf Θ₃ (SC.ofS3 (S3.init [((none, none, 0), true), ((none, none, 0), true)])) l := by decide
        exact key l hl e h
  typed l v h := by
    have h : (if l = 1 then some 0 else none) = some v := h
    split at h <;> cases h
    exact (by decide : (0 : Nat) < 100)
  holders a q h := absurd h (init_no_holder _ a q)

/-- The third judgment is satisfiable (B1.7): `full` is accepted relative to the instance `wD` and the
adapter. Nothing is concluded from it here. -/
theorem full_accepted : SafeAccepted (wD [1]).lift wExt m full := by
  let i₀ : Shared := full.initShared
  let i₁ : Shared := effect 0 (.bootDerive 0 [0] .modify : Demand Θ₃) .none i₀
  let i₂ : Shared := effect 0 (.bootDerive 1 [1] .modify : Demand Θ₃) .none i₁
  let B : Nat → WFact := fun n => match n with
    | 0 => { sts := [i₀] } | 1 => { sts := [i₁] } | _ => { sts := [i₂] }
  refine .of_judge rfl full_init (Program.sited_alone rfl (by decide)) ⟨B, A₀, A₁₆, only A₁₆, [], ⟨?_, fun n => ?_, ?_, ?_, ?_⟩, full_derived, ?_,
    fun _ => rfl, fun _ h => by cases h⟩
  · exact ⟨.head _, (fun _ h => by cases h), (fun _ h => by cases h), rfl⟩
  · match n with
    | 0 => exact one rfl rfl
    | 1 => exact one rfl rfl
    | n + 2 => exact one rfl rfl
  · intro n src rg md hn pt hp
    obtain ⟨env, pay, st⟩ := pt
    match n with
    | 0 =>
      cases hn
      obtain rfl : st = i₀ := List.mem_singleton.1 hp.1
      refine ⟨legal_of_check rfl (by decide : Check 0 (.bootDerive 0 [0] .modify) i₀.S i₀.V),
        fun o w st' hs => ?_⟩
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      exact ⟨.head _, hp.2⟩
    | 1 =>
      cases hn
      obtain rfl : st = i₁ := List.mem_singleton.1 hp.1
      refine ⟨legal_of_check rfl (by decide : Check 0 (.bootDerive 1 [1] .modify) i₁.S i₁.V),
        fun o w st' hs => ?_⟩
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      exact ⟨.head _, hp.2⟩
    | n + 2 => cases hn
  · intro pt hp
    obtain ⟨env, pay, st⟩ := pt
    obtain rfl : st = i₂ := List.mem_singleton.1 hp.1
    refine ⟨legal_of_check rfl (by decide : Check 0 (.bootEnter [2, 3] [(none, 0)]) i₂.S i₂.V),
      fun o w st' hs => ?_⟩
    obtain ⟨-, -, -, rfl⟩ := succ_effect hs
    exact ⟨.head _, (by decide : ∀ p ∈ env₃, full.entryEnv p.1 = some p.2),
      (fun _ h => by cases h), rfl⟩
  · intro pt hp
    obtain ⟨env, pay, st⟩ := pt
    have hs : st = f₆ ∨ st = f₇ := by simpa [A₁₆] using hp.1
    rcases hs with rfl | rfl
    · exact legal_of_check rfl (by decide : Check 0 .bootExit f₆.S f₆.V)
    · exact legal_of_check rfl (by decide : Check 0 .bootExit f₇.S f₇.V)
  · rintro _ ⟨⟩; rfl

/-- `full` with an initial content that its type contract refuses. -/
def malformed : Program Θ₃ WX := { full with initV := fun l => if l = 0 then some 200 else none }

/-- The second judgment is not the third one (B1.7): the entry of `malformed` has the same derivation,
without outstanding obligation, and the program is accepted for no fact domain. -/
theorem derived_not_accepted : Judge (wD [1]) wExt m 0 A₀ malformed.entry (only A₁₆) [] ∧
    ∀ (D : Dom Θ₃ WX) (E : Ext Θ₃ WX), ¬ SafeAccepted D E m malformed :=
  ⟨full_derived, fun _ _ h => absurd (h.formed.valid 0 200 rfl) (by decide : ¬ 200 < 100)⟩

end Ern.Corpus.ControlFlow
