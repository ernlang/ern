import Ern.ControlFlow.Content
import Ern.ControlFlow.Order
import Ern.Corpus.ControlFlowBase

/-!
# Control flow corpus: the represented operations (test module)

Witnesses of B1.1.5–7, B1.4 and B1.5 (`specs/ERN_Control_Flow_Specification_v0.1.md`) on a state reached
from the initial state of Spec 1 §47 by inherited `ok` steps (`setup_steps`): determination with the
two branches of a CAS, the interface laws on an enabled request, the order of two operands under
positional and named association, a skipped alternative, the frames of a local and of an operation
step with two contexts, and the content component through O10, O9 and O12, with a place that holds
a stored authority and a place that owns dynamic storage.

The setup uses O8 and O14, which are no represented forms: the content invariant is checked on the state
that they reach, not preserved through them. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Setup -/

/-- The base frame derives the authority 1 on the static place 0 (O1). -/
def s1 : SC := (SC.ofS3 (S3.init [((none, none, 0), true)])).set
  (deriveEff ((SC.ofS3 (S3.init [((none, none, 0), true)])).view 0) 0 [0] .modify)
/-- Context 0 enters frame 1 with the parameter 1 and the locals `x`, `h`, `y`, `t` (places 1–4, root
authorities 2–5) (O6). -/
def s2 : SC := enterEffC s1 0 [1] [(none, 0), (none, 0), (none, 0), (none, 0)]
/-- `x` is written (O10). -/
def s3 : SC := s2.set (write3Eff (s2.view 0) [1])
/-- `h` is written (O10). -/
def s4 : SC := s3.set (write3Eff (s3.view 0) [2])
/-- `y` is written (O10). -/
def s5 : SC := s4.set (write3Eff (s4.view 0) [3])
/-- `alloc(provider y, owner x, one leaf)` (O14): the place 5, whose root authority 6 is held by `x`. -/
def s6 : SC := s5.set (allocEff (s5.view 0) 1 [(none, 0)])
/-- The place 5 is written through its root (O10). -/
def s7 : SC := s6.set (write3Eff (s6.view 0) [5])
/-- The authority 1 is stored in `h` (O8). -/
def s8 : SC := storeEffC s7 0 1 2

/-- The kernel contract of this module: `t` (place 4) is Atomic. -/
abbrev kW : KShared := wK [4]

/-- The setup is a run of inherited `ok` steps from the initial state of Spec 1 §47. -/
theorem setup_steps : LRun kW mutexLayout (SC.ofS3 (S3.init [((none, none, 0), true)]), [], [])
    [.kernel 0 (.derive 0 [0] .modify), .kernel 0 (.enter [1] [(none, 0), (none, 0), (none, 0), (none, 0)]),
      .kernel 0 (.write 2 [1]), .kernel 0 (.write 3 [2]), .kernel 0 (.write 4 [3]),
      .kernel 0 (.alloc 3 1 [(none, 0)]), .kernel 0 (.write 6 [5]), .kernel 0 (.store 1 2)]
    (s8, [], []) :=
  .cons (st₁ := (s1, [], [])) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (st₁ := (s2, [], [])) (.kernel (.ok (by decide))) <|
  .cons (st₁ := (s3, [], [])) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (st₁ := (s4, [], [])) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (st₁ := (s5, [], [])) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (st₁ := (s6, [], [])) (.kernel ⟨_, .ok (by decide) trivial, rfl⟩) <|
  .cons (st₁ := (s7, [], [])) (.kernel ⟨_, .ok (by decide), rfl⟩) <|
  .cons (st₁ := (s8, [], [])) (.kernel (.ok (by decide))) .nil

theorem setup_kInv : KInvCA s8 :=
  lrun_kInvCA (Θ := wΘ [4]) (wΘ_dd _) setup_steps
    (init_inv (k := kW.toK) (wΘ_dd [4]) (by decide) mutexLayout).1

/-- The contents of the setup state (B1.1.5): the static place, `x`, the passive representation of the
authority 1 stored in `h`, `y`, and the owned place 5. The Atomic leaf `t` has none. -/
def v8 : Content := fun l => match l with
  | 0 => some 5 | 1 => some 56 | 2 => some 51 | 3 => some 3 | 5 => some 9 | _ => none

/-- The shared components of the setup state. -/
def st8 : Shared := ⟨s8, v8, ⟨[], []⟩⟩

/-- No place of index 7 or more has a content in the setup state. -/
theorem v8_none {l : Nat} (hl : 6 ≤ l) : v8 l = none := by
  match l with
  | 0 | 1 | 2 | 3 | 4 | 5 => omega
  | n + 6 => rfl

/-- Premises: the setup state satisfies the content invariant (B1.1.5). It is not empty: the authority 1
is stored in `h`. The root 6, which `x` holds, is not a stored authority (S1 §65.1). -/
theorem setup_content : ContentInv (wΘ [4]) st8 ∧ HeldBy s8 1 2 ∧
    ¬ HeldBy s8 6 1 :=
  ⟨contentInv_of_check setup_kInv (fun _ hl => v8_none hl) (by decide) (by decide), by decide,
    by decide⟩

/-! ## Stored authorities and owned roots (B1.1.5, B3.9.1; S1 §65, §71) -/

/-- A second O14 for the owner `x`, which already owns the place 5. -/
def twoRoots : SC := s8.set (allocEff (s8.view 0) 1 [(none, 0)])
/-- An O14 for the owner `t`, which is `Uninit`. -/
def uninitOwner : SC := s8.set (allocEff (s8.view 0) 4 [(none, 0)])

theorem twoRoots_step :
    LStep kW mutexLayout (.kernel 0 (.alloc 3 1 [(none, 0)])) (s8, [], []) (twoRoots, [], []) :=
  .kernel ⟨_, .ok (by decide) trivial, rfl⟩

theorem uninitOwner_step :
    LStep kW mutexLayout (.kernel 0 (.alloc 3 4 [(none, 0)])) (s8, [], []) (uninitOwner, [], []) :=
  .kernel ⟨_, .ok (by decide) trivial, rfl⟩

/-- B1.1.5, B3.9.1: the content invariant holds before and after each of two legal O14. In the first
state one leaf owns two active roots; in the second an `Uninit` leaf owns one (S1 §71). Neither is a
stored authority, so uniqueness and initialization are asked of the authority of `h` only. -/
theorem owned_roots_not_stored :
    ContentInv (wΘ [4]) ⟨s8, v8, ⟨[], []⟩⟩ ∧ ContentInv (wΘ [4]) ⟨twoRoots, v8, ⟨[], []⟩⟩ ∧
      ContentInv (wΘ [4]) ⟨uninitOwner, v8, ⟨[], []⟩⟩ ∧
    (∀ a ∈ [6, 7], OptP (twoRoots.A[a]?) (fun y => y.active = true ∧ y.origin = none ∧
      y.holder = .place 1) False) ∧
    OptP (uninitOwner.A[7]?) (fun y => y.active = true ∧ y.origin = none ∧ y.holder = .place 4)
      False ∧ uninitOwner.I 4 = .uninit := by
  have hV : ∀ l, 7 ≤ l → v8 l = none := fun l hl => v8_none (by omega)
  exact ⟨setup_content.1,
    contentInv_of_check (lstep_kInvCA (wΘ_dd [4]) twoRoots_step setup_kInv) hV (by decide) (by decide),
    contentInv_of_check (lstep_kInvCA (wΘ_dd [4]) uninitOwner_step setup_kInv) hV (by decide)
      (by decide), by decide, by decide, by decide⟩

/-! ## The machine of the witnesses -/

/-- The contracts of this module. -/
abbrev Θ₁ : Contracts := wΘ [4]

/-- The bindings: the designations of `x`, `y` and `t` through their roots (names 0, 1 and 2), and a scalar
(name 3). -/
def env8 (k : Nat) : Env := fun n => match n with
  | 0 => some (.desig 2 1) | 2 => some (.desig 4 3) | 4 => some (.desig 5 4) | 6 => some (.data [k])
  | _ => none

/-- A program of this module: only the plan of its user code matters here. -/
def prog (p : Plan Θ₁ Empty) : Program Θ₁ Empty where
  statics := [((none, none, 0), true)]
  initV := fun _ => none
  entry := p

/-- Context 0 runs the plan `p` in frame 1 of the setup state. -/
def cfg (k : Nat) (p : Plan Θ₁ Empty) : Config (Ctl Θ₁ Empty) :=
  ⟨fun c => if c = 0 then some { phase := .entry, env := env8 k, cur := .run p } else none, st8⟩

theorem cfg_live (k : Nat) (p : Plan Θ₁ Empty) : ControlLive (cfg k p) := by
  intro c
  match c with
  | 0 => exact ⟨fun _ => (by decide : s8.Live 0), fun _ => by simp [cfg]⟩
  | n + 1 => exact ⟨fun h => absurd rfl h, fun h => absurd h (not_live_of_ge (by
      show 1 ≤ n + 1; omega))⟩

/-- The requests performed by context `c` along a history. -/
def requests (c : Nat) (h : List (Config (Ctl Θ₁ Empty) × Act Θ₁ Empty)) : List (Req Θ₁ Empty) :=
  h.flatMap fun p => match p.2 with
    | .op d r _ _ _ => if d = c then [r] else []
    | _ => []

/-- The observations of a sequential schedule of context 0. -/
def alone (os : List Obs) : List (Nat × Obs) := os.map fun o => (0, o)

/-! ## A CAS with its two branches (B1.1.7, B1.4.6–8) -/

/-- `t := 3; cas(t, 3, 9)`, weak or strong; the observed value is bound to 8, and the failure branch
evaluates the literal 0 into 10. -/
def casPlan (strong : Bool) : Plan Θ₁ Empty :=
  .seq (.op (.write (.var 4) (.lit (.data [3]))) none .skip .skip)
    (.op (.cas (.var 4) .acqRel .acquire strong (.lit (.data [3])) (.lit (.data [9]))) (some 8)
      (.op (.value (some 1) (.data [0])) (some 10) .skip .skip) .skip)

/-- The configuration that issues the CAS. -/
def casCfg (strong : Bool) : Config (Ctl Θ₁ Empty) :=
  after (prog (casPlan strong)) (cfg 0 (casPlan strong)) (alone [.none, .none, .none])

/-- With the strong comparison, two structurally admissible observations of one legal, enabled
request lead to different results and continuations: the value 3 with success binds 3 and follows the
normal edge; the value 4 with failure binds 4 and follows the failure branch. The configuration, its
request and the observation determine the transition: no second result is drawn. -/
theorem cas_both_branches :
    Run (Step (prog (casPlan true)) (Ext.empty Θ₁) .typed) (.running (cfg 0 (casPlan true)))
      (trace (prog (casPlan true)) (cfg 0 (casPlan true)) (alone [.none, .none, .none]))
      (.running (casCfg true)) ∧
    ((casCfg true).Q 0).bind (request (prog (casPlan true))) =
      some (.core (.cas 5 4 .acqRel .acquire true 3 9)) ∧
    Ready (prog (casPlan true)) .typed 0 (.cas 3 true) (casCfg true) ∧
    Ready (prog (casPlan true)) .typed 0 (.cas 4 false) (casCfg true) ∧
    (((advance (prog (casPlan true)) 0 (.cas 3 true) (casCfg true)).2.Q 0).map fun q =>
      (q.env 8, request (prog (casPlan true)) q)) = some (some (.data [3]), some (.core .bootExit)) ∧
    (((advance (prog (casPlan true)) 0 (.cas 4 false) (casCfg true)).2.Q 0).map fun q =>
      (q.env 8, (request (prog (casPlan true)) q))) =
        some (some (.data [4]), some (.core (.value (some 1) (.data [0])))) ∧
    ∀ o s s' a, Step (prog (casPlan true)) (Ext.empty Θ₁) .typed (casCfg true) (.op 0 a o [] none) s →
      Step (prog (casPlan true)) (Ext.empty Θ₁) .typed (casCfg true) (.op 0 a o [] none) s' → s = s' :=
  ⟨runs_run (by decide), rfl, by decide, by decide, rfl, rfl, fun _ _ _ _ h h' =>
    step_determined ⟨fun _ x => x.elim, fun _ x => x.elim⟩ h h'⟩

/-- B1.4.6–8: the failure of a comparison that matches is admissible under the weak contract only.
The strong contract excludes it from the domain of the same request. -/
theorem weak_cas_spurious :
    Ready (prog (casPlan false)) .typed 0 (.cas 3 false) (casCfg false) ∧
    ¬ Adm .typed (.cas 5 4 .acqRel .acquire true 3 9 : Demand Θ₁) (casCfg true).st (.cas 3 false) :=
  ⟨by decide, fun h => absurd (h.2.2.2 rfl rfl) (by decide)⟩

/-! ## The interface laws on enabled requests (B1.1.6) -/

/-- `IF-02` and `IF-05`: `readV y` is legal and enabled in the setup state; its observation domain is
the singleton of the contents of `y`; the success exists for it, by the law and not by its
definition. -/
theorem read_laws :
    Legal 0 (.readV 4 3 : Demand Θ₁) st8 ∧ Enabled (.readV 4 3 : Demand Θ₁) st8 ∧
    (∀ o, Adm .typed (.readV 4 3 : Demand Θ₁) st8 o ↔ o = .content [3]) ∧
    ∃ w st', (coreIface Θ₁).Succ 0 (.readV 4 3) st8 (.content [3]) w st' := by
  have hl : Legal 0 (.readV 4 3 : Demand Θ₁) st8 := legal_of_check rfl (by decide)
  have ha : Adm .typed (.readV 4 3 : Demand Θ₁) st8 (.content [3]) := adm_of_check (by decide)
  refine ⟨hl, trivial, fun o => ⟨fun h => ?_, fun h => h ▸ ha⟩,
    (coreIface_laws .typed).2.2.1 0 _ st8 _ hl trivial id ha⟩
  cases o with
  | content vs =>
    obtain ⟨h1, h2⟩ := h
    have hr : region st8.S 3 = [3] := by decide
    simp only [Shape, hr, List.length_singleton] at h1
    match vs, h1 with
    | [v], _ =>
      have := (h2 3 (by decide)).1 (by decide)
      rw [hr] at this
      have hv : some v = some 3 := this
      cases hv; rfl
  | _ => exact h.1.elim

/-- On an Atomic unit: the CAS of `casCfg` is legal and enabled, and its domain contains both a
success and a failure, each with a successor. -/
theorem cas_laws : Legal 0 (.cas 5 4 .acqRel .acquire true 3 9 : Demand Θ₁) (casCfg true).st ∧
    ∀ o ∈ [Obs.cas 3 true, Obs.cas 4 false], Adm .typed (.cas 5 4 .acqRel .acquire true 3 9 : Demand Θ₁)
      (casCfg true).st o ∧ ∃ w st', (coreIface Θ₁).Succ 0 (.cas 5 4 .acqRel .acquire true 3 9)
        (casCfg true).st o w st' := by
  have hl : Legal 0 (.cas 5 4 .acqRel .acquire true 3 9 : Demand Θ₁) (casCfg true).st :=
    legal_of_check rfl (by decide)
  refine ⟨hl, fun o ho => ?_⟩
  have ha : Adm .typed (.cas 5 4 .acqRel .acquire true 3 9 : Demand Θ₁) (casCfg true).st o := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    rcases ho with rfl | rfl <;> exact adm_of_check (by decide)
  exact ⟨ha, (coreIface_laws .typed).2.2.1 0 _ _ _ hl trivial id ha⟩

/-! ## Two operands, two associations (B1.5) -/

/-- The operand A: a read of `x`, of request `readV 2 1`. -/
def srcA : Src Θ₁ := .op .readV (.cons 0 (.name 0) .nil)
/-- The operand B: a read of `y`, of request `readV 4 3`. -/
def srcB : Src Θ₁ := .op .readV (.cons 0 (.name 1) .nil)

/-- `pair(A, B)` by position. -/
def positional : Src Θ₁ := .pure .pair [0, 1] (.cons 0 srcA (.cons 1 srcB .nil))
/-- `pair(first: A, second: B)`: the names 10 and 11, presented in the order of the layout. -/
def namedAB : Src Θ₁ := .pure .pair [10, 11] (.cons 10 srcA (.cons 11 srcB .nil))
/-- `pair(second: B, first: A)`: the same associations, presented in the other order. -/
def namedBA : Src Θ₁ := .pure .pair [10, 11] (.cons 11 srcB (.cons 10 srcA .nil))

/-- The plan that elaboration gives to a source construction. -/
def planOf (s : Src Θ₁) : Plan Θ₁ Empty := ((s.elab 5).map (·.1)).getD .trap

/-- The schedule of context 0 that evaluates `s` with the observations `os`. -/
def schedule (k : Nat) (s : Src Θ₁) (os : List Obs) : List (Nat × Obs) :=
  solo (prog (planOf s)) 0 40 (cfg k (planOf s)) os

/-- The requests of this schedule. -/
def issues (k : Nat) (s : Src Θ₁) (os : List Obs) : List (Req Θ₁ Empty) :=
  requests 0 (trace (prog (planOf s)) (cfg k (planOf s)) (schedule k s os))

/-- B1.5: both operands are reached on real prefixes. Presented A then B, the positional and the
named association issue `readV x` then `readV y`; presented B then A with the same names, they are
issued in the other order. The value built is the same in the three cases: the association fixes the
slots, not the evaluation. -/
theorem operand_order :
    (∀ s ∈ [positional, namedAB],
      Runs (prog (planOf s)) .typed (cfg 0 (planOf s))
        (schedule 0 s [.content [56], .content [3], .none]) ∧
      issues 0 s [.content [56], .content [3], .none] =
        [.core (.readV 2 1), .core (.readV 4 3), .core (.pure .pair [.data [56], .data [3]])]) ∧
    Runs (prog (planOf namedBA)) .typed (cfg 0 (planOf namedBA))
      (schedule 0 namedBA [.content [3], .content [56], .none]) ∧
    issues 0 namedBA [.content [3], .content [56], .none] =
      [.core (.readV 4 3), .core (.readV 2 1), .core (.pure .pair [.data [56], .data [3]])] := by
  refine ⟨fun s hs => ?_, by decide, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl <;> exact ⟨by decide, rfl⟩

/-- `if n then A else B`, where `n` is the scalar bound to the name 3. -/
def branching : Src Θ₁ := .select (.name 3) srcA srcB

/-- B1.4.6–8, B1.5: the alternative that the test does not select issues no request; with the other
test value the roles are exchanged. Both alternatives would be legal in this state. -/
theorem skipped_alternative :
    Runs (prog (planOf branching)) .typed (cfg 1 (planOf branching))
      (schedule 1 branching [.content [56]]) ∧
    issues 1 branching [.content [56]] = [.core (.readV 2 1)] ∧
    Runs (prog (planOf branching)) .typed (cfg 0 (planOf branching))
      (schedule 0 branching [.content [3]]) ∧
    issues 0 branching [.content [3]] = [.core (.readV 4 3)] ∧
    Legal 0 (.readV 2 1 : Demand Θ₁) st8 ∧ Legal 0 (.readV 4 3 : Demand Θ₁) st8 :=
  ⟨by decide, rfl, by decide, rfl, legal_of_check rfl (by decide), legal_of_check rfl (by decide)⟩

/-- An assignment whose content reads the destination place itself (B1.5: the designation of the
destination first, then the content, then the write, which revalidates the destination). -/
def assignment : Src Θ₁ := .op .write (.cons 0 (.name 1) (.cons 1 srcB .nil))

theorem assignment_order :
    Runs (prog (planOf assignment)) .typed (cfg 0 (planOf assignment))
      (schedule 0 assignment [.content [3], .none]) ∧
    issues 0 assignment [.content [3], .none] = [.core (.readV 4 3), .core (.write 4 3 [3])] :=
  ⟨by decide, rfl⟩

/-- `{ read x; y } := read y`: the designation of the destination issues `readV x`. -/
def destFirst : Src Θ₁ := .op .write (.cons 0 (.bind none srcA (.name 1)) (.cons 1 srcB .nil))

/-- B1.4.2–5, B1.5: the designation of the destination is evaluated before the content. The two reads
have different places, so their order is visible in the requests. -/
theorem designation_before_content :
    Runs (prog (planOf destFirst)) .typed (cfg 0 (planOf destFirst))
      (schedule 0 destFirst [.content [56], .content [3], .none]) ∧
    issues 0 destFirst [.content [56], .content [3], .none] =
      [.core (.readV 2 1), .core (.readV 4 3), .core (.write 4 3 [3])] := ⟨by decide, rfl⟩

/-- The designation of the dynamic place 5, which `x` owns. -/
def dest5 : Src Θ₁ := .value none (.desig 6 5)
/-- A content whose evaluation ends `x` first: the place 5 dies with this end (S1 §69). -/
def endingContent : Src Θ₁ :=
  .bind none (.op .endV (.cons 0 (.name 0) .nil)) (.value (some 1) (.data [3]))
/-- `*5 := { end x; 3 }`. -/
def staleWrite : Src Θ₁ := .op .write (.cons 0 dest5 (.cons 1 endingContent .nil))
/-- `*5 := 3`. -/
def freshWrite : Src Θ₁ :=
  .op .write (.cons 0 dest5 (.cons 1 (.value (some 1) (.data [3])) .nil))

/-- The configuration in which `staleWrite` requests its write. -/
def staleCfg : Config (Ctl Θ₁ Empty) := after (prog (planOf staleWrite)) (cfg 0 (planOf staleWrite))
  (schedule 0 staleWrite [.none, .none, .none])
/-- The configuration in which `freshWrite` requests its write. -/
def freshCfg : Config (Ctl Θ₁ Empty) := after (prog (planOf freshWrite)) (cfg 0 (planOf freshWrite))
  (schedule 0 freshWrite [.none, .none])

/-- B1.4.2–5, B1.5: the destination is revalidated after the effects of the content. The write was legal
when its destination was designated; the end that the content performs is legal and kills the place 5.
The request of the write is formed on the same designation and is illegal. The defect is the first
precondition of O10, the usability of the written leaf (S1 §67.1, `Write3Pre.usable`). -/
theorem destination_revalidated :
    Runs (prog (planOf staleWrite)) .typed (cfg 0 (planOf staleWrite))
      (schedule 0 staleWrite [.none, .none, .none]) ∧
    Legal 0 (.write 6 5 [3] : Demand Θ₁) st8 ∧ Legal 0 (.endV 1 : Demand Θ₁) st8 ∧
    (staleCfg.Q 0).bind (request (prog (planOf staleWrite))) = some (.core (.write 6 5 [3])) ∧
    region staleCfg.st.S 5 = [5] ∧ ¬ LeafOfUsable (staleCfg.st.S.view 0) 5 ∧
    Pending (prog (planOf staleWrite)) (Ext.empty Θ₁) staleCfg 0 .reject :=
  ⟨by decide, legal_of_check rfl (by decide), legal_of_check rfl (by decide), rfl, by decide,
    by decide, _, _, rfl, rfl, fun h => absurd (h.1.usable 5 (by decide)) (by decide)⟩

/-- Twin of `destination_revalidated`: without the end of `x`, the same request is formed on the same
designation, every precondition holds, and the write is performed. -/
theorem destination_kept :
    Runs (prog (planOf freshWrite)) .typed (cfg 0 (planOf freshWrite))
      (schedule 0 freshWrite [.none, .none, .none]) ∧
    (freshCfg.Q 0).bind (request (prog (planOf freshWrite))) = some (.core (.write 6 5 [3])) ∧
    LeafOfUsable (freshCfg.st.S.view 0) 5 ∧ Legal 0 (.write 6 5 [3] : Demand Θ₁) freshCfg.st ∧
    issues 0 freshWrite [.none, .none, .none] = [.core (.value none (.desig 6 5)),
      .core (.value (some 1) (.data [3])), .core (.write 6 5 [3])] :=
  ⟨by decide, rfl, by decide, legal_of_check rfl (by decide), rfl⟩

/-! ## Two contexts (B1.1.3, B1.4.1) -/

/-- Context 0 creates context 1 with one local, the place 6 of root authority 7 (C4). -/
def s9 : SC := spawnEff s8 0 [] [(none, 0)]

/-- Context 0 is about to write `y`, context 1 to take a local step. -/
def two : Config (Ctl Θ₁ Empty) :=
  ⟨fun c => match c with
    | 0 => some { phase := .entry, env := env8 0,
                  cur := .run (.op (.write (.var 2) (.lit (.data [4]))) none .skip .skip) }
    | 1 => some { phase := .body, env := env8 0, cur := .run (.seq .skip .skip) }
    | _ => none, ⟨s9, v8, ⟨[], []⟩⟩⟩

theorem two_live : ControlLive two := by
  intro c
  match c with
  | 0 => exact ⟨fun _ => (by decide : s9.Live 0), fun _ => by simp [two]⟩
  | 1 => exact ⟨fun _ => (by decide : s9.Live 1), fun _ => by simp [two]⟩
  | n + 2 => exact ⟨fun h => absurd rfl h, fun h => absurd h (not_live_of_ge (by
      show 2 ≤ n + 2; omega))⟩

/-- The local step of context 1 changes its control only; the operation of context 0 changes
`S_C` and `V` and keeps the control of context 1. The state is reached by the inherited creation C4
from the setup state. -/
theorem two_contexts :
    LStep kW mutexLayout (.spawn 0 [] [(none, 0)]) (s8, [], []) (s9, [], []) ∧
    (∃ σ', Step (prog .skip) (Ext.empty Θ₁) .typed two (.tau 1) (.running σ') ∧
      LocalFrame 1 two σ' ∧ (σ'.Q 1).map (·.kont.length) = some 1) ∧
    ∃ o lbls σ', Step (prog .skip) (Ext.empty Θ₁) .typed two
        (.op 0 (.core (.write 4 3 [4])) o lbls none) (.running σ') ∧
      OpFrame 0 two σ' ∧ σ'.st.V 3 = some 4 ∧ two.st.V 3 = some 3 ∧ (σ'.Q 1).isSome = true := by
  have h1 : Step (prog .skip) (Ext.empty Θ₁) .typed two (advance (prog .skip) 1 .none two).1
      (.running (advance (prog .skip) 1 .none two).2) := advance_step (by decide)
  have h0 : Step (prog .skip) (Ext.empty Θ₁) .typed two (advance (prog .skip) 0 .none two).1
      (.running (advance (prog .skip) 0 .none two).2) := advance_step (by decide)
  exact ⟨.spawn (.ok (by decide)), ⟨_, h1, local_step_frame h1 (.inl rfl), rfl⟩, _, _, _, h0,
    op_step_frame (Ext.empty_lawful _) two_live (.inl ⟨_, _, _, rfl⟩) h0, by decide, rfl, rfl⟩

/-! ## Contents through O10, O9 and O12 (B1.1.5, B1.4.2–5) -/

/-- `y := 7; r8 := read y; end y; r10 := read y`. -/
def endedRead : Plan Θ₁ Empty :=
  .seq (.op (.write (.var 2) (.lit (.data [7]))) none .skip .skip)
    (.seq (.op (.readV (.var 2)) (some 8) .skip .skip)
      (.seq (.op (.endV (.var 2)) none .skip .skip) (.op (.readV (.var 2)) (some 10) .skip .skip)))

/-- The same with `y := 8` between the end and the second read. -/
def renewedRead : Plan Θ₁ Empty :=
  .seq (.op (.write (.var 2) (.lit (.data [7]))) none .skip .skip)
    (.seq (.op (.readV (.var 2)) (some 8) .skip .skip)
      (.seq (.op (.endV (.var 2)) none .skip .skip)
        (.seq (.op (.write (.var 2) (.lit (.data [8]))) none .skip .skip)
          (.op (.readV (.var 2)) (some 10) .skip .skip))))

/-- The configuration after the schedule of the plan `p` with the observations `os`. -/
def reach (p : Plan Θ₁ Empty) (os : List Obs) : Config (Ctl Θ₁ Empty) :=
  after (prog p) (cfg 0 p) (solo (prog p) 0 40 (cfg 0 p) os)

/-- O10 then O9 with no modifying transition in between binds the content written; O12 then removes
it, and the next O9 is an illegal request. Every other condition of O9 still holds there: the
discriminator is the initialization (S1 §66.1). The contents of the other places,
the representation of the authority stored in `h` included, are kept, and context 0 has no
transition from there. -/
theorem read_after_end :
    Runs (prog endedRead) .typed (cfg 0 endedRead)
      (solo (prog endedRead) 0 40 (cfg 0 endedRead) [.none, .content [7], .none]) ∧
    (((reach endedRead [.none, .content [7], .none]).Q 0).map fun q => (q.env 8, q.env 10)) =
      some (some (.data [7]), none) ∧
    (reach endedRead [.none, .content [7], .none]).st.V 3 = none ∧
    OnlyInitFails (Θ := Θ₁) 0 4 3 (reach endedRead [.none, .content [7], .none]).st ∧
    Pending (prog endedRead) (Ext.empty Θ₁) (reach endedRead [.none, .content [7], .none]) 0 .reject ∧
    HeldBy (reach endedRead [.none, .content [7], .none]).st.S 1 2 ∧
    (reach endedRead [.none, .content [7], .none]).st.V 2 = some 51 := by
  have hu : OnlyInitFails (Θ := Θ₁) 0 4 3 (reach endedRead [.none, .content [7], .none]).st :=
    onlyInit_of_check rfl (by decide)
  exact ⟨by decide, rfl, by decide, hu, ⟨_, .core (.readV 4 3), rfl, rfl, hu.illegal⟩, by decide,
    by decide⟩

/-- Twin of `read_after_end`: a legal new initialization of the same place makes the second read
legal, and it binds the new content. -/
theorem read_after_renewal :
    Runs (prog renewedRead) .typed (cfg 0 renewedRead)
      (solo (prog renewedRead) 0 60 (cfg 0 renewedRead) [.none, .content [7], .none, .none, .content [8]]) ∧
    (((after (prog renewedRead) (cfg 0 renewedRead) (solo (prog renewedRead) 0 60 (cfg 0 renewedRead)
      [.none, .content [7], .none, .none, .content [8]])).Q 0).map fun q => (q.env 8, q.env 10)) =
      some (some (.data [7]), some (.data [8])) :=
  ⟨by decide, rfl⟩

/-- `end x`, where `x` owns the dynamic storage of place 5. -/
def endOwner : Plan Θ₁ Empty := .op (.endV (.var 0)) none .skip .skip

/-- B1.4.5: the end of `x` removes the content of `x` and that of the storage it owns, which dies
with it; the contents of `h` and `y` are kept. The place `x` stays usable, the place 5 does not: loss
of content and end of an identity are distinct. -/
theorem end_owner :
    Runs (prog endOwner) .typed (cfg 0 endOwner) [(0, .none)] ∧
    [1, 5, 2, 3].map (after (prog endOwner) (cfg 0 endOwner) [(0, .none)]).st.V =
      [none, none, some 51, some 3] ∧
    [1, 5, 2, 3].map st8.V = [some 56, some 9, some 51, some 3] ∧
    (after (prog endOwner) (cfg 0 endOwner) [(0, .none)]).st.S.flat.Usable 1 ∧
    st8.S.flat.Usable 5 ∧ ¬ (after (prog endOwner) (cfg 0 endOwner) [(0, .none)]).st.S.flat.Usable 5 :=
  ⟨by decide, by decide, rfl, by decide, by decide, by decide⟩

/-- The content invariant holds in every configuration of the preceding runs, by its preservation
and not by inspection. -/
theorem runs_keep_content {p : Plan Θ₁ Empty} {ts : List (Nat × Obs)}
    (h : Runs (prog p) .typed (cfg 0 p) ts) :
    (∀ x ∈ trace (prog p) (cfg 0 p) ts, ContentInv Θ₁ x.1.st) ∧
      ContentInv Θ₁ (after (prog p) (cfg 0 p) ts).st :=
  let ⟨h₁, h₂⟩ := contentInv_run (wΘ_dd _) Ext.empty_keepsContent (runs_run h)
    setup_content.1
  ⟨h₁, h₂ _ (.inl rfl)⟩

/-- B1.4.2–5 (row ordinary or shared write): a write on `h`, which keeps the authority 1, is legal
only with the passive representation of this authority. The kernel preconditions of O10 hold in both
cases: the discriminator is the compatibility of the content with the kept authority. -/
theorem write_on_holder :
    KPre 0 (.write 3 2 [8] : Demand Θ₁) st8 ∧ ¬ Legal 0 (.write 3 2 [8] : Demand Θ₁) st8 ∧
    Legal 0 (.write 3 2 [51] : Demand Θ₁) st8 := by
  have hk : Write3Pre (s8.view 0) 3 (region s8 2) := by decide
  refine ⟨hk, fun h => ?_, legal_of_check rfl (by decide)⟩
  have := h.2.2.2.2.2.2 2 (by decide) (by decide) 1 (by decide) (by decide)
  exact absurd this (by decide)

end Ern.Corpus.ControlFlow
