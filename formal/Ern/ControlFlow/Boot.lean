import Ern.ControlFlow.Content
import Ern.ControlFlow.Outcome

/-!
# Boot and program completion (B1.6), global stop (B1-D01)

`specs/ERN_Control_Flow_Specification_v0.md`, B1.6 and B1.2:

* the initial configuration of a program (`Program.init`) under the contracts that B1.6 requires
  (`InitContract`), with the inherited invariants and the content invariant (`init_contentInv`);
* the invariant of the boot control on every reachable prefix (`BootInv`, `run_bootInv`): the initial
  context alone has boot control, its base frame is live and is the bottom of its stack, user code
  runs in a child frame entered by O6, and the base resumes after the epilogue O7;
* `BootCompleted` and `NormalTerminal`, with their relation to the recorded transitions
  (`bootCompleted_iff`, `normalTerminal_iff`);
* the semantics on which the ends of B1.2 are read (`sem`) and the global stops (`trap_ends`; see `Stops`).

Not represented here: the closed-fragment conclusion `EndedCoherent` (B1.6), which is neither assumed nor
concluded, and the drain obligations of a host contract (`Obligations`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The initial configuration -/

/-- The control of the initial context at the start (B1.6): the boot control before its first
preparation. No user code is active. -/
def bootCtl : Ctl Θ X := { phase := .prep 0, env := fun _ => none, cur := .run .skip }

/-- The shared components at the start (B1.6; S1 §47; S2 C1–C3): the inherited initial state for the
declared statics, their declared contents, and no library entry. -/
def Program.initShared (P : Program Θ X) : Shared :=
  ⟨SC.ofS3 (S3.init P.statics), P.initV, ⟨[], []⟩⟩

/-- The initial configuration (B1.6): one live context, with the boot control. -/
def Program.init (P : Program Θ X) : Config (Ctl Θ X) :=
  ⟨fun c => if c = 0 then some bootCtl else none, P.initShared⟩

/-- A static leaf that is initialized at the start and whose content `V` does not follow (B1.1.5; B1.6): one of the class `Atomic` or `Synchronized`. -/
def ObservedLeaf (Θ : Contracts) (S : SC) (l : Nat) : Prop := isLeaf S.P l ∧ S.flat.Usable l ∧ S.I l = .init ∧ ¬ Ordinary Θ l

instance (S : SC) (l : Nat) : Decidable (ObservedLeaf Θ S l) := by unfold ObservedLeaf; infer_instance

/-- The declared initial content of a leaf (B1.6), whatever its class. -/
def Program.declared (P : Program Θ X) (l : Nat) : Option Nat := (P.initV l).or (P.initObs l)

/-- The static, library and host contracts of the start (B1.6). They are premises on the declarations,
each checked on the program alone and none on an execution. -/
structure InitContract (P : Program Θ X) : Prop where
  /-- The external contract of the inherited invariants (S1 §80; S2 C23). -/
  disjoint : DDSound Θ.ks.toK
  /-- The declared statics are well formed and acyclic (S1 §47). -/
  statics : StaticsOK P.statics
  /-- The declared initial contents are those of the initialized ordinary leaves: each has its source in
  the declaration, and no other leaf has one (B1.6; B1.1.5, `VInvO`). -/
  sources : ∀ l, P.initV l ≠ none ↔ ContentLeaf Θ P.initShared.S l
  /-- The declared contents satisfy their type contract (B1.6). -/
  valid : ∀ l v, P.initV l = some v → Θ.Valid l v
  /-- Each initialized static leaf of the class `Atomic` or `Synchronized` has its declared content too, and no other leaf has one here (B1.6). `V` receives none of them: the producing history has their sources (`Program.opening`). -/
  observed : ∀ l, P.initObs l ≠ none ↔ ObservedLeaf Θ P.initShared.S l
  /-- These contents satisfy their type contract (B1.6). -/
  typed : ∀ l v, P.initObs l = some v → Θ.Valid l v
  /-- The static that holds a stored authority is a leaf with its passive representation, initialized,
  and holds no other one (B1.1.5). The clause holds for every program (`init_no_holder`). -/
  holders : ∀ a q, HeldBy P.initShared.S a q → isLeaf P.initShared.S.P q ∧
    (ContentLeaf Θ P.initShared.S q → P.initV q = some (Θ.repr a)) ∧
    (∀ l ∈ footprint P.initShared.S.P q, P.initShared.S.I l = .init) ∧
    ∀ b, HeldBy P.initShared.S b q → a = b

/-- The initial configuration satisfies the inherited invariants (S2 C23), the correspondence of
controls and contexts (B1.1.3) and the content invariant (B1.1.5). -/
theorem init_contentInv {P : Program Θ X} (hP : InitContract P) :
    ContentInv Θ P.init.st ∧ ControlLive P.init := by
  refine ⟨⟨(init_inv hP.disjoint hP.statics Θ.L).1, fun a q h => (hP.holders a q h).1, hP.sources,
    fun a l h => (hP.holders a l h).2.1, fun a b q h h' => (hP.holders a q h).2.2.2 b h',
    fun a q h => (hP.holders a q h).2.2.1⟩, fun c => ?_⟩
  by_cases hc : c = 0
  · subst hc
    exact ⟨fun _ => by simp [Program.init, Program.initShared, SC.Live, SC.ofS3, OptP],
      fun _ => by simp [Program.init]⟩
  · refine ⟨fun h => absurd (by simp [Program.init, hc]) h, fun h => absurd h (not_live_of_ge ?_)⟩
    show 1 ≤ c; omega

/-- A static leaf that is initialized at the start is usable there (S1 §40, §47). -/
theorem static_usable {P : Program Θ X} (hP : InitContract P) {l : Nat} (hl : isLeaf P.initShared.S.P l) (hlt : l < P.initShared.S.P.length) : P.initShared.S.flat.Usable l := by
  obtain ⟨q, hq, hm⟩ := reachable_i5 (k := { Θ.ks.toK with Pinned := fun _ => True }) hP.disjoint hP.statics .init l hlt hl (.inl trivial)
  exact usable_of_partOf (init_contentInv hP).1.kernel.1.1.2 _ _ _ (Nat.lt_succ_self _) (mem_footprint.1 hm).2.2 hq

/-- **Each static leaf that is initialized at the start has exactly one declared content, and it is valid for its type** (B1.6), whatever the class of the leaf; no other leaf has one. `V` receives those of the ordinary leaves, and no other one. -/
theorem InitContract.contents {P : Program Θ X} (hP : InitContract P) : (∀ l, P.declared l ≠ none ↔ isLeaf P.initShared.S.P l ∧ P.initShared.S.flat.Usable l ∧ P.initShared.S.I l = .init) ∧
    (∀ l v, P.declared l = some v → Θ.Valid l v) ∧ (∀ l, P.initV l = none ∨ P.initObs l = none) ∧ ∀ l, P.initShared.V l = if Ordinary Θ l then P.declared l else none := by
  have one : ∀ l, P.initV l = none ∨ P.initObs l = none := fun l => by
    by_cases h : Ordinary Θ l
    · exact .inr (Classical.byContradiction fun hn => ((hP.observed l).1 hn).2.2.2 h)
    · exact .inl (Classical.byContradiction fun hn => h ((hP.sources l).1 hn).2.2.2)
  refine ⟨fun l => ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩, fun l v h => ?_, one, fun l => ?_⟩
  · unfold Program.declared at h
    cases hv : P.initV l with
    | some v => have := (hP.sources l).1 (by rw [hv]; nofun); exact ⟨this.1, this.2.1, this.2.2.1⟩
    | none => rw [hv] at h; have := (hP.observed l).1 h; exact ⟨this.1, this.2.1, this.2.2.1⟩
  · unfold Program.declared
    by_cases ho : Ordinary Θ l
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((hP.sources l).2 ⟨h₁, h₂, h₃, ho⟩); rw [hv]; nofun
    · rw [(one l).resolve_right ((hP.observed l).2 ⟨h₁, h₂, h₃, ho⟩)]; exact (hP.observed l).2 ⟨h₁, h₂, h₃, ho⟩
  · unfold Program.declared at h
    cases hv : P.initV l with
    | some u => rw [hv] at h; cases h; exact hP.valid l _ hv
    | none => rw [hv] at h; exact hP.typed l v h
  · show P.initV l = _
    unfold Program.declared
    split
    · rename_i ho
      rw [Classical.byContradiction fun hn => ((hP.observed l).1 hn).2.2.2 ho]; cases P.initV l <;> rfl
    · rename_i ho
      exact Classical.byContradiction fun hn => ho ((hP.sources l).1 hn).2.2.2

/-- A program whose initialized statics are ordinary leaves has no other content to declare (B1.6). -/
theorem plain_start {P : Program Θ X} (h₀ : ∀ l, P.initObs l = none) (h : ∀ l < P.statics.length, P.initShared.S.I l = .init → Ordinary Θ l) : (∀ l, P.initObs l ≠ none ↔ ObservedLeaf Θ P.initShared.S l) ∧ ∀ l v, P.initObs l = some v → Θ.Valid l v := by
  refine ⟨fun l => ⟨fun hn => absurd (h₀ l) hn, fun ⟨_, hu, hi, hn⟩ => absurd (h l ?_ hi) hn⟩, fun l v hv => by rw [h₀] at hv; cases hv⟩
  have := hu.lt; simpa [Program.initShared, SC.ofS3, SC.flat, S3.init, shapeP] using this

/-- The clause `holders` holds for every program: no derived authority exists at the start (S1 §47). -/
theorem init_no_holder (P : Program Θ X) (a q : Nat) :
    ¬ HeldBy P.initShared.S a q := by
  rintro ⟨y, hy, -, h, -⟩
  have : (S3.init P.statics).A[a]? = some y := hy
  simp only [S3.init, List.getElem?_map, Option.map_eq_some_iff] at this
  obtain ⟨i, -, rfl⟩ := this
  exact h rfl

/-! ## Requests of the boot control -/

/-- The requests that only the boot control issues (B1.6). -/
def Req.IsBoot : Req Θ X → Prop
  | .core (.bootDerive _ _ _) | .core (.bootEnter _ _) | .core .bootExit => True
  | _ => False

theorem head_not_boot {env : Env} {h : Head Θ X} {r : Req Θ X} (hr : h.request env = some r) :
    ¬ r.IsBoot := by
  cases h with
  | fin e =>
    obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hr
    cases e <;> obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hd <;> exact id
  | _ => ?_
  all_goals simp only [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff,
    Option.some.injEq] at hr
  case value => subst hr; exact id
  case pure => obtain ⟨_, -, rfl⟩ := hr; exact id
  case readV | follow => obtain ⟨_, -, rfl⟩ := hr; exact id
  case write => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case endV => obtain ⟨_, -, rfl⟩ := hr; exact id
  case observe => obtain ⟨_, -, rfl⟩ := hr; exact id
  case store => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case rmw => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case cas => obtain ⟨_, -, _, -, _, -, rfl⟩ := hr; exact id
  case join => obtain ⟨_, -, rfl⟩ := hr; exact id
  case derive => obtain ⟨_, -, rfl⟩ := hr; exact id
  case release => obtain ⟨_, -, rfl⟩ := hr; exact id
  case split => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case transfer => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case depend => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case install => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case mutex => obtain ⟨_, -, rfl⟩ := hr; exact id
  case pin => obtain ⟨_, -, rfl⟩ := hr; exact id
  case unpin => obtain ⟨_, -, _, -, rfl⟩ := hr; exact id
  case ext => obtain ⟨_, -, rfl⟩ := hr; exact id

/-- The position at which each request is issued (B1.6): a preparation, the entry, the epilogue of the
entry once its code has completed, its O7 after the delivery of its status (B5.9.1), or user code: an operation head, an automatic request of a scope
(B2.1.4, B2.8.1), the O6 of a call or a request of the end of its invocation (B4.4.2, B4.6.1). Only the last ones are issued
by a completed evaluation. -/
theorem request_position {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (h : request P q = some r) :
    (∃ n, q.phase = .prep n ∧ (n < P.prep.length ∧ (∃ s g m, r = .core (.bootDerive s g m)) ∨
      P.prep.length ≤ n ∧ r = .core (.bootEnter P.params P.locals))) ∨
    (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core P.epilogue) ∨
    (q.phase = .delivered ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
    (q.phase.User ∧ (q.cur = .run .skip → q.Ending) ∧ ¬ r.IsBoot) := by
  by_cases hu : q.phase.User
  · rcases request_user hu h with ⟨hd, x, a, f, hc, hr⟩ | ⟨h₁, h₂, h₃, h₄⟩ | ⟨A, p, u, d, hc, hau, hr, rfl⟩ |
      ⟨w, A, e, t, d, hc, hr, rfl⟩ | ⟨w, A, u, hc, -, rfl⟩ | ⟨c, t, hc, -, rfl⟩ | ⟨I, k, hc, hk, rfl⟩ | ⟨c, x, t, hc, -, rfl⟩ | ⟨hp, hc, hk, rfl⟩
    · exact .inr (.inr (.inr ⟨hu, by rw [hc]; simp, head_not_boot hr⟩))
    · exact .inr (.inl ⟨h₁, h₂, h₃, h₄⟩)
    · obtain ⟨pr, ow, rfl, -⟩ := Activation.created_eq (A := A) (S := P.initShared.S) (o := .none)
        hau hr
      exact .inr (.inr (.inr ⟨hu, by rw [hc]; simp, id⟩))
    · refine .inr (.inr (.inr ⟨hu, by rw [hc]; simp, ?_⟩))
      cases e <;> obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hr <;> exact id
    · exact .inr (.inr (.inr ⟨hu, by rw [hc]; simp, id⟩))
    · exact .inr (.inr (.inr ⟨hu, by rw [hc]; simp, id⟩))
    · refine .inr (.inr (.inr ⟨hu, fun _ => .inl ⟨I, k, hk⟩, ?_⟩))
      rcases back_cases q I k with ⟨t, -, -, h, -⟩ | ⟨-, h, -⟩ <;> rw [h] <;> exact id
    · exact .inr (.inr (.inr ⟨hu, by rw [hc]; simp, id⟩))
    · exact .inr (.inr (.inr ⟨hu, fun _ => .inr ⟨hp, hk⟩, id⟩))
  obtain ⟨ph, env, pay, cur, k⟩ := q
  cases ph with
  | prep n =>
    refine .inl ⟨n, rfl, ?_⟩
    simp only [request] at h
    split at h
    · rename_i s g m hn
      cases h
      exact .inl ⟨(List.getElem?_eq_some_iff.1 hn).1, _, _, _, rfl⟩
    · rename_i hn
      cases h
      exact .inr ⟨List.getElem?_eq_none_iff.1 hn, rfl⟩
  | returned => cases h
  | completed => cases h
  | delivered =>
    cases cur with
    | run p =>
      cases p <;> cases k <;> cases h
      exact .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))
    | _ => cases h
  | entry | body => exact absurd trivial hu

/-- A user control that issues a request outside the epilogue of the entry is at the end of its evaluation only where its invocation ends
(B1.6; B4.6.1). -/
theorem user_ending {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User) (h : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) : q.cur = .run .skip → q.Ending := by
  rcases request_position h with ⟨n, h, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
  · rw [h] at hu; exact hu.elim
  · exact absurd ⟨h₁, h₂, h₃⟩ hx
  · rw [h] at hu; exact hu.elim
  · exact h

/-- A request of user code outside the epilogue of the entry is not one of the boot control (B1.6). -/
theorem user_not_boot {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hu : q.phase.User) (h : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) : ¬ r.IsBoot := by
  rcases request_position h with ⟨n, h, -⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨h, -⟩ | ⟨-, -, h⟩
  · rw [h] at hu; exact hu.elim
  · exact absurd ⟨h₁, h₂, h₃⟩ hx
  · rw [h] at hu; exact hu.elim
  · exact h

/-- The O6 of a call is requested by user code at this call only (B4.4.2, phase 6): it is not that of the boot control. -/
theorem enter_call {P : Program Θ X} {q : Ctl Θ X} {ps : List Nat} {s : UnitShape} (h : request P q = some (.core (.enter ps s))) :
    q.phase.User ∧ ∃ cl F t, q.cur = .run (.call cl) ∧ P.entering q.env cl = some (F, t) ∧ ps = t.ceded F.sig ∧ s = F.frame := by
  have hu : q.phase.User := by
    rcases request_position h with ⟨n, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨h, -⟩ | ⟨-, -, -, h⟩ | ⟨h, -⟩
    · cases h
    · cases h
    · rw [h]; trivial
    · cases h
    · exact h
  refine ⟨hu, ?_⟩
  rcases request_user hu h with ⟨hd, _, _, _, _, h⟩ | ⟨-, -, -, h⟩ | ⟨A, _, _, _, _, hau, h, h'⟩ | ⟨_, _, e, _, _, _, h, h'⟩ | ⟨_, _, _, _, _, h⟩ |
    ⟨cl, ⟨F, t⟩, hc, he, hd⟩ | ⟨I, k, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, h⟩
  · exact absurd rfl ((head_not_call h).1 ps s)
  · exact absurd (Req.core.inj h).symm ((epilogue_not_call P).1 _ _)
  · cases h'
    obtain ⟨_, _, h, -⟩ := Activation.created_eq (S := P.initShared.S) (o := .none) hau h
    cases h
  · cases h'; cases e <;> obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h <;> cases h
  · cases h
  · cases hd; exact ⟨cl, F, t, hc, he, rfl, rfl⟩
  · rcases back_cases (Θ := Θ) q I k with ⟨t, -, -, h', -⟩ | ⟨-, h', -⟩ <;> rw [h'] at h <;> cases h
  · cases h
  · cases h

/-- After the request of its epilogue the user code of the entry is over (B1.6; B5.9.1). -/
theorem resume_epilogue {P : Program Θ X} {q : Ctl Θ X} (hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) (e : Edge)
    (res : Option LVal) : resumeDone P q e res = { q with phase := if P.status.isSome then .delivered else .returned } := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  obtain ⟨h₁, h₂, h₃⟩ := hx
  simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
  rfl

/-- Once the status of the entry is delivered, its O7 is the only request (B4.6.1, step 4; B5.9.1), and the base resumes after it. -/
theorem delivered_ask {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hp : q.phase = .delivered) (h : request P q = some r) :
    q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit := by
  rcases request_position h with ⟨n, h, -⟩ | ⟨h, -⟩ | ⟨-, h₁, h₂, h₃⟩ | ⟨h, -⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; cases h
  · exact ⟨h₁, h₂, h₃⟩
  · rw [hp] at h; exact h.elim

theorem resume_delivered {P : Program Θ X} {q : Ctl Θ X} (hp : q.phase = .delivered) (e : Edge) (res : Option LVal) :
    resumeDone P q e res = { q with phase := .returned } := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hp; subst hp; rfl

/-- The epilogue of the entry creates and ends no context (B1.6; S2 C7). -/
theorem epilogue_stays (P : Program Θ X) : P.epilogue.Stays := by
  rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, -, h⟩ <;> rw [h] <;> trivial

theorem epilogue_not_fails (P : Program Θ X) (c : Nat) (st : Shared) : ¬ Fails c P.epilogue st := by
  rcases epilogue_cases P with ⟨-, h⟩ | ⟨t, -, h⟩ <;> rw [h] <;> exact id

theorem epilogue_not_user (P : Program Θ X) : ¬ (if P.status.isSome then Phase.delivered else .returned).User := by
  cases P.status <;> exact id

/-- `request_position` for a control that neither enters nor closes a scope: the requests of user code are
operation heads (B1.2, B1.6), those of the calls (B4.4.2, B4.6.1), those of the launches (B7.3), and the end of a created context (B7.11). -/
theorem request_position_plain {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X}
    (ho : ∀ A p, q.cur ≠ .opening A p) (hc : ∀ w A t, q.cur ≠ .close w A t) (h : request P q = some r) :
    (∃ n, q.phase = .prep n ∧ (n < P.prep.length ∧ (∃ s g m, r = .core (.bootDerive s g m)) ∨
      P.prep.length ≤ n ∧ r = .core (.bootEnter P.params P.locals))) ∨
    (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core P.epilogue) ∨
    (q.phase = .delivered ∧ q.cur = .run .skip ∧ q.kont = [] ∧ r = .core .bootExit) ∨
    (q.phase.User ∧ ((∃ hd x a f, q.cur = .run (.op hd x a f)) ∨ (∃ c, q.cur = .run (.call c)) ∨
      q.cur = .run .skip ∧ q.Ending ∨ ∃ c x, q.cur = .run (.launch c x)) ∧ ¬ r.IsBoot) := by
  rcases request_position h with h' | h' | h' | ⟨hu, hn, hb⟩
  · exact .inl h'
  · exact .inr (.inl h')
  · exact .inr (.inr (.inl h'))
  · rcases request_plain hu ho hc h with ⟨hd, x, a, f, h', -⟩ | ⟨hp, h', hk, -⟩ | ⟨c, t, h', -⟩ | ⟨I, k, h', hk, -⟩ | ⟨c, x, t, h', -⟩ | ⟨-, h', -⟩
    · exact .inr (.inr (.inr ⟨hu, .inl ⟨hd, x, a, f, h'⟩, hb⟩))
    · rcases hn h' with ⟨I, k, h⟩ | ⟨h, -⟩
      · rw [hk] at h; cases h
      · rw [hp] at h; cases h
    · exact .inr (.inr (.inr ⟨hu, .inr (.inl ⟨c, h'⟩), hb⟩))
    · exact .inr (.inr (.inr ⟨hu, .inr (.inr (.inl ⟨h', .inl ⟨I, k, hk⟩⟩)), hb⟩))
    · exact .inr (.inr (.inr ⟨hu, .inr (.inr (.inr ⟨c, x, h'⟩)), hb⟩))
    · exact .inr (.inr (.inr ⟨hu, .inr (.inr (.inl ⟨h', hn h'⟩)), hb⟩))

/-! ## Stacks -/

/-- The local stacks after a represented operation (S2 C2, C6; S1 §72): O6 and O7, of the boot control or of a call, change
that of the acting context; the C4 or C5 of a launch gives one to the new context, and the C7 empties that of the context that ends (S2 C4, C5, C7); the others none. -/
theorem succ_stk {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (hk : KInvCA st.S) (h : Succ c r st o w st') : match r with
    | .bootEnter _ _ | .enter _ _ => st.S.stk c ≠ [] ∧
        ∀ d, st'.S.stk d = if d = c then st.S.nF :: st.S.stk c else st.S.stk d
    | .bootExit | .exit => (st.S.stk c).tail ≠ [] ∧
        ∀ d, st'.S.stk d = if d = c then (st.S.stk c).tail else st.S.stk d
    | .launch _ _ _ => ∀ d, d ≠ st.S.C.length → st'.S.stk d = st.S.stk d
    | .finish => ∀ d, d ≠ c → st'.S.stk d = st.S.stk d
    | _ => ∀ d, st'.S.stk d = st.S.stk d := by
  obtain ⟨hsh, -, hko, -⟩ := h
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hko
  have same : st'.S.C = st.S.C → ∀ d, st'.S.stk d = st.S.stk d := fun e d => by
    unfold SC.stk; rw [e]
  cases r with
  | bootEnter ps ls | enter ps s =>
    exact ⟨hpre.callerLive, fun d => by rw [hS]; exact PreservationAux.enter_stk hpre.callerLive d⟩
  | bootExit | exit =>
    exact ⟨hpre.hasCaller, fun d => by
      rw [hS]; exact (exitEffC_pop hk.1.1.1.nodup hpre.hasCaller).stk d⟩
  | cas a p sc fl q e n =>
    cases o with
    | cas v b => cases b <;> exact same (by rw [hS]; rfl)
    | _ => exact hsh.elim
  | release a =>
    exact same (by rw [hS]; simp only [effS, releaseEff]; split <;> rfl)
  | launch ps s vs =>
    intro d hd
    have hC : st'.S.C = st.S.C ++ [⟨[st.S.nF], .live, (st.S.stk c).head?⟩] := by rw [hS]; exact launchEff_C _ _ _ _ _
    unfold SC.stk; rw [hC]
    rcases Nat.lt_or_ge d st.S.C.length with h | h
    · rw [List.getElem?_append_left h]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none h]
  | finish =>
    intro d hd
    have hpar : st.S.ctxParent c ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
    rw [hS]; exact ((termEffC_pop hk.1.1.1.nodup hpre.initialOnly hpar).stk d).trans (ite_eq_right hd)
  | mutex op =>
    cases op with
    | acquire m sh => exact same (by rw [hS]; simp only [effS]; split <;> rfl)
    | unlock m g => exact same (by rw [hS]; simp only [effS, prospectiveUnlock, releaseEff]; split <;> rfl)
    | _ => exact same (by rw [hS]; rfl)
  | _ => exact same (by rw [hS]; rfl)

/-! ## Obligation of the extension -/

/-- The obligation of the provider of an extension towards the boot control (B1.6; B1.1.3), for the
common fragment: it installs the control of a body, and it leaves the activation stack of the
initial context as it is. A creation, an observation and the end of another context can satisfy it;
an ordinary call of the initial context does not, and is outside that fragment. B4 owes the
correspondence between control and activation stacks that replaces it (`Obligations`). -/
structure Ext.KeepsBoot (E : Ext Θ X) : Prop where
  body : ∀ c x args st o out d q, E.Succ c x args st o out → out.fresh = some (d, q) →
    q.phase = .body
  stack : ∀ c x args st o out, E.Succ c x args st o out → out.st.S.stk 0 = st.S.stk 0
  failStack : ∀ c x args st lbls st', E.FailTo c x args st lbls st' → st'.S.stk 0 = st.S.stk 0

/-- The extension without any form satisfies it (B1.7). -/
theorem Ext.empty_keepsBoot : (Ext.empty Θ).KeepsBoot :=
  ⟨fun _ x => x.elim, fun _ x => x.elim, fun _ x => x.elim⟩

/-! ## The invariant of the boot control -/

/-- The entry O6 of the declared user code by the initial context (B1.6). -/
def Act.IsEntry : Act Θ X → Prop
  | .op c (.core (.bootEnter _ _)) _ _ _ => c = 0
  | _ => False

/-- The epilogue O7 of the entry by the initial context (B1.6). -/
def Act.IsEpilogue : Act Θ X → Prop
  | .op c (.core .bootExit) _ _ _ => c = 0
  | _ => False

/-- The record of completion (B1.6). -/
def Act.IsComplete : Act Θ X → Prop
  | .complete => True
  | _ => False

/-- A history contains an element of a given kind. -/
def Has {κ α : Type} (f : α → Prop) (h : List (Config κ × α)) : Prop := ∃ p ∈ h, f p.2

theorem has_snoc {κ α : Type} {f : α → Prop} {h : List (Config κ × α)} {σ : Config κ} {a : α} :
    Has f (h ++ [(σ, a)]) ↔ Has f h ∨ f a := by
  simp [Has, or_and_right, exists_or]

/-- The state of the boot control in each phase (B1.6; B2.8.2, B2.9.1): the frames `calls` of its open invocations, the
stack of the initial context, whose bottom is the base frame 0, and the boot transitions already recorded. During the
entry the stack is made of the frames of the open calls, the most recent first, then of the frame of the entry and the
base. After the delivery of a status the frame of the entry is still there, without open call (B5.9.1). Without open call it is that of the entry alone (`PhaseInv.plain`). -/
def PhaseInv (h : List (Config (Ctl Θ X) × Act Θ X)) (calls stk : List Nat) : Phase → Prop
  | .prep _ => calls = [] ∧ stk = [0] ∧ ¬ Has Act.IsEntry h ∧ ¬ Has Act.IsEpilogue h ∧ ¬ Has Act.IsComplete h
  | .entry => (∃ e, stk = calls ++ [e, 0]) ∧ Has Act.IsEntry h ∧ ¬ Has Act.IsEpilogue h ∧
      ¬ Has Act.IsComplete h
  | .delivered => calls = [] ∧ (∃ e, stk = [e, 0]) ∧ Has Act.IsEntry h ∧ ¬ Has Act.IsEpilogue h ∧ ¬ Has Act.IsComplete h
  | .returned => calls = [] ∧ stk = [0] ∧ Has Act.IsEntry h ∧ Has Act.IsEpilogue h ∧ ¬ Has Act.IsComplete h
  | .completed => calls = [] ∧ stk = [0] ∧ Has Act.IsEntry h ∧ Has Act.IsEpilogue h ∧ Has Act.IsComplete h
  | .body => False

/-- Without an open call, the state of the boot control in each phase (B1.6). -/
theorem PhaseInv.plain {h : List (Config (Ctl Θ X) × Act Θ X)} {stk : List Nat} {ph : Phase} :
    PhaseInv h [] stk ph ↔ match ph with
      | .prep _ => stk = [0] ∧ ¬ Has Act.IsEntry h ∧ ¬ Has Act.IsEpilogue h ∧ ¬ Has Act.IsComplete h
      | .entry | .delivered => (∃ e, stk = [e, 0]) ∧ Has Act.IsEntry h ∧ ¬ Has Act.IsEpilogue h ∧ ¬ Has Act.IsComplete h
      | .returned => stk = [0] ∧ Has Act.IsEntry h ∧ Has Act.IsEpilogue h ∧ ¬ Has Act.IsComplete h
      | .completed => stk = [0] ∧ Has Act.IsEntry h ∧ Has Act.IsEpilogue h ∧ Has Act.IsComplete h
      | .body => False := by
  cases ph <;> simp [PhaseInv]

/-- The invariant of the boot control after a history (B1.6). -/
structure BootInv (σ : Config (Ctl Θ X)) (h : List (Config (Ctl Θ X) × Act Θ X)) : Prop where
  kernel : KInvCA σ.st.S
  live : ControlLive σ
  boot : ∃ q, σ.Q 0 = some q ∧ PhaseInv h q.calls (σ.st.S.stk 0) q.phase
  others : ∀ c q, c ≠ 0 → σ.Q c = some q → q.phase = .body

theorem PhaseInv.snoc {h : List (Config (Ctl Θ X) × Act Θ X)} {calls stk : List Nat} {ph : Phase}
    {σ : Config (Ctl Θ X)} {a : Act Θ X} (hp : PhaseInv h calls stk ph) (h₁ : ¬ a.IsEntry)
    (h₂ : ¬ a.IsEpilogue) (h₃ : ¬ a.IsComplete) : PhaseInv (h ++ [(σ, a)]) calls stk ph := by
  cases ph with
  | body => exact hp
  | _ => simpa only [PhaseInv, has_snoc, h₁, h₂, h₃, or_false] using hp

theorem tauStep_phase {q q' : Ctl Θ X} (h : tauStep q = some q') : q'.phase = q.phase := by
  obtain ⟨-, ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, rfl⟩⟩ := tauStep_iff.1 h <;> rfl

/-- No resumption puts a control in the body of a created context (B1.6; B7.5): its creation does. -/
theorem resume_body {P : Program Θ X} {q : Ctl Θ X} (w : Yield (Req Θ X)) (h : (resume P q w).phase = .body) : q.phase = .body := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  cases ph with
  | body => rfl
  | entry | prep | returned | completed | delivered =>
    exfalso
    cases w with
    | more r => simp only [resume, resumeMore] at h; split at h <;> cases h
    | done e res =>
      have back : ∀ (q : Ctl Θ X) I k, (q.back I k).phase = q.phase := fun q I k => by unfold Ctl.back; split <;> rfl
      simp only [resume, resumeDone] at h
      repeat' split at h
      all_goals first | (cases h; done) | (rw [back] at h; cases h)

theorem resumeFail_body {q : Ctl Θ X} (h : (resumeFail q).phase = .body) : q.phase = .body := by
  unfold resumeFail at h; split at h <;> exact h

/-- The phase after the resumption of an operation of user code is unchanged (B1.6), the requests of a call and of the end of
its invocation included (B4.6.1). -/
theorem resume_phase {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (hc : q.cur = .run .skip → q.Ending)
    (w : Yield (Req Θ X)) : (resume P q w).phase = q.phase ∧ (resumeFail q).phase = q.phase := by
  obtain ⟨ph, env, pay, cur, k⟩ := q
  constructor
  · cases w with
    | more r => simp only [resume, resumeMore]; split <;> rfl
    | done e res =>
      have back : ∀ (q : Ctl Θ X) I k, (q.back I k).phase = q.phase := fun q I k => by unfold Ctl.back; split <;> rfl
      simp only [resume, resumeDone]
      split <;> first
        | rfl
        | exact hu.elim
        | (rcases hc rfl with ⟨I, k, rfl⟩ | ⟨h, rfl⟩ <;> first | rfl | exact back _ _ _ | cases h)
        | (split <;> first | rfl | exact back _ _ _)
  · simp only [resumeFail]; split <;> rfl

/-- The initial configuration satisfies the invariant with the empty history (B1.6). -/
theorem init_bootInv {P : Program Θ X} (hP : InitContract P) : BootInv P.init [] := by
  obtain ⟨hc, hl⟩ := init_contentInv hP
  refine ⟨hc.kernel, hl, ⟨bootCtl, rfl, rfl, rfl, ?_, ?_, ?_⟩, fun c q hc hq => ?_⟩
  · rintro ⟨_, h, -⟩; cases h
  · rintro ⟨_, h, -⟩; cases h
  · rintro ⟨_, h, -⟩; cases h
  · simp [Program.init, hc] at hq

theorem live_zero {S : SC} (hk : KInvCA S) : S.Live 0 := by
  have h := hk.1.1.1.initial
  unfold SC.Live
  cases hx : S.C[0]? with
  | none => rw [hx] at h; exact h.elim
  | some x => rw [hx] at h; exact h.1

/-- Every transition preserves the invariant of the boot control (B1.6), with its element added to
the history; a stop keeps the configuration (B1-D01). -/
theorem bootInv_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hdd : DDSound Θ.ks.toK)
    (hE : E.Lawful m) (hB : E.KeepsBoot) {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {s : RunState (Ctl Θ X)} (h : Step P E m σ a s) {hist : List (Config (Ctl Θ X) × Act Θ X)}
    (hi : BootInv σ hist) : ∀ σ', s = .running σ' ∨ s = .stopped σ' →
      BootInv σ' (hist ++ [(σ, a)]) := by
  intro σ' hs
  obtain ⟨q₀, hq₀, hph⟩ := hi.boot
  have hnot : (q₀.cur = .run .skip → q₀.Ending) → ¬ (q₀.phase = .entry ∧ q₀.cur = .run .skip ∧ q₀.kont = []) := by
    rintro hc ⟨hp, h₁, h₂⟩
    rcases hc h₁ with ⟨I, k, h⟩ | ⟨h, -⟩
    · rw [h₂] at h; cases h
    · rw [hp] at h; cases h
  rcases hs with rfl | rfl
  · have hk' : KInvCA σ'.st.S := lrun_kInvCA hdd (step_trace hE h).restricted.run hi.kernel
    have hl' : ControlLive σ' := controlLive_step hE hi.live h
    refine ⟨hk', hl', ?_, ?_⟩
    · -- the control of the initial context
      cases h with
      | @tau c q q' hq ht =>
        by_cases hc : c = 0
        · subst hc; rw [hq₀] at hq; cases hq
          exact ⟨q', by simp [Config.next, CtlChange.apply, setAt],
            by rw [tauStep_phase ht, Ctl.calls, (tauStep_frames ht).1]; exact hph.snoc id id id⟩
        · exact ⟨q₀, by simp [Config.next, CtlChange.apply, setAt, Ne.symm hc, hq₀],
            hph.snoc id id id⟩
      | @complete q hq hret =>
        rw [hq₀] at hq; cases hq
        rw [hret] at hph
        obtain ⟨h₀, h₁, h₂, h₃, -⟩ := hph
        exact ⟨{ q₀ with phase := .completed }, by simp [Config.next, CtlChange.apply, setAt], h₀, h₁,
          has_snoc.2 (.inl h₂), has_snoc.2 (.inl h₃), has_snoc.2 (.inr trivial)⟩
      | @failed c q x args lbls st' hq hr hf =>
        have hst : st'.S.stk 0 = σ.st.S.stk 0 := hB.failStack _ _ _ _ _ _ hf
        by_cases hc : c = 0
        · subst hc; rw [hq₀] at hq; cases hq
          rcases request_position hr with ⟨n, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ |
            ⟨hu, hcur, -⟩
          · cases h
          · cases h
          · cases h
          · cases h
          · refine ⟨resumeFail q₀, by simp [Config.next, CtlChange.apply, setAt], ?_⟩
            rw [(resume_phase (P := P) hu hcur (.more (.ext x args))).2,
              ((resume_frames hu hr (hnot hcur)).2 x args rfl).2]
            show PhaseInv _ _ (st'.S.stk 0) _
            rw [hst]; exact hph.snoc id id id
        · refine ⟨q₀, by simp [Config.next, CtlChange.apply, setAt, Ne.symm hc, hq₀], ?_⟩
          show PhaseInv _ _ (st'.S.stk 0) _
          rw [hst]; exact hph.snoc id id id
      | @op c q r o out hq hr _ hout =>
        have hzero : 0 ≠ σ.st.S.C.length := Nat.ne_of_lt (Nat.lt_of_not_le fun hge => not_live_of_ge hge (live_zero hi.kernel))
        have hfr : ∀ d q', P.brings q σ.st.S out = some (d, q') → d ≠ 0 := by
          rintro d q' hf rfl
          exact lifeOf_ne_none.2 (Nat.lt_of_not_le fun hge => not_live_of_ge hge (live_zero hi.kernel)) (brings_fresh hE hr hout hf)
        have hQ : (σ.next c ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q 0 =
            setAt σ.Q c (if out.retire then none else some (resume P q out.w)) 0 := by
          unfold Config.next CtlChange.apply
          cases hf : P.brings q σ.st.S out with
          | none => rfl
          | some eq => exact setAt_ne _ _ (Ne.symm (hfr eq.1 eq.2 hf))
        cases r with
        | ext x args =>
          have hst : out.st.S.stk 0 = σ.st.S.stk 0 := hB.stack _ _ _ _ _ _ hout
          by_cases hc : c = 0
          · subst hc; rw [hq₀] at hq; cases hq
            have hnr : out.retire = false := by
              have := (hl' 0).2 (live_zero hk')
              rw [hQ] at this
              cases hrt : out.retire with
              | false => rfl
              | true => rw [hrt] at this; simp [setAt] at this
            rcases request_position hr with ⟨n, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ |
              ⟨hu, hcur, -⟩
            · cases h
            · cases h
            · cases h
            · cases h
            · refine ⟨resume P q₀ out.w, by rw [hQ, hnr]; simp [setAt], ?_⟩
              rw [(resume_phase hu hcur out.w).1, ((resume_frames hu hr (hnot hcur)).2 x args rfl).1]
              show PhaseInv _ _ (out.st.S.stk 0) _
              rw [hst]; exact hph.snoc id id id
          · refine ⟨q₀, by rw [hQ]; simp [setAt, Ne.symm hc, hq₀], ?_⟩
            show PhaseInv _ _ (out.st.S.stk 0) _
            rw [hst]; exact hph.snoc id id id
        | core d =>
          obtain ⟨res, hsucc, hw, -, hf, hrt⟩ := hout
          have hstk := succ_stk hi.kernel hsucc
          by_cases hc : c = 0
          · subst hc; rw [hq₀] at hq; cases hq
            have hnr : out.retire = false := by
              have := (hl' 0).2 (live_zero hk')
              rw [hQ] at this
              cases hrt : out.retire with
              | false => rfl
              | true => rw [hrt] at this; simp [setAt] at this
            refine ⟨resume P q₀ out.w, by rw [hQ, hnr]; simp [setAt], ?_⟩
            show PhaseInv _ _ (out.st.S.stk 0) _
            rw [hw]
            rcases request_position hr with ⟨n, hpn, ⟨hn, s', g, m', h⟩ | ⟨hn, h⟩⟩ |
              ⟨hpe, hcur, hkt, h⟩ | ⟨hpe, hcur, -, h⟩ | ⟨hu, hcur, hnb⟩
            · cases h
              have hp' : (resume P q₀ (.done res.1 res.2)).phase = .prep (n + 1) := by
                simp [resume, resumeDone, hpn, hn]
              have hc' : (resume P q₀ (.done res.1 res.2)).calls = q₀.calls := by
                simp [resume, resumeDone, hpn, hn, Ctl.calls]
              rw [hp', hc', hstk 0]; rw [hpn] at hph
              exact PhaseInv.snoc (ph := .prep (n + 1)) hph id id id
            · cases h
              have hp' : (resume P q₀ (.done res.1 res.2)).phase = .entry := by
                simp [resume, resumeDone, hpn, Nat.not_lt.2 hn]
              have hc' : (resume P q₀ (.done res.1 res.2)).calls = [] := by
                simp [resume, resumeDone, hpn, Nat.not_lt.2 hn, Ctl.calls, framesOf]
              rw [hp', hc', hstk.2 0]; rw [hpn] at hph
              obtain ⟨-, h₁, h₂, h₃, h₄⟩ := hph
              refine ⟨⟨σ.st.S.nF, by simp [h₁]⟩, has_snoc.2 (.inr rfl), ?_, ?_⟩
              · exact fun h => (has_snoc.1 h).elim h₃ id
              · exact fun h => (has_snoc.1 h).elim h₄ id
            · have hc₀ : q₀.calls = [] := by simp [Ctl.calls, hkt, framesOf]
              have hc' : (resume P q₀ (.done res.1 res.2)).calls = [] := by
                simp [resume, resumeDone, hpe, hcur, hkt, Ctl.calls, framesOf]
              rw [hpe, hc₀] at hph
              cases hst : P.status with
              | none =>
                rw [epilogue_none hst] at h; cases h
                have hp' : (resume P q₀ (.done res.1 res.2)).phase = .returned := by
                  simp [resume, resumeDone, hpe, hcur, hkt, hst]
                rw [hp', hc', hstk.2 0]
                obtain ⟨⟨e, h₁⟩, h₂, h₃, h₄⟩ := hph
                refine ⟨rfl, by simp [h₁], has_snoc.2 (.inl h₂), has_snoc.2 (.inr rfl), ?_⟩
                exact fun h => (has_snoc.1 h).elim h₄ id
              | some t =>
                unfold Program.epilogue at h; rw [hst] at h; cases h
                have hp' : (resume P q₀ (.done res.1 res.2)).phase = .delivered := by
                  simp [resume, resumeDone, hpe, hcur, hkt, hst]
                rw [hp', hc', hstk 0]
                exact PhaseInv.snoc (ph := .delivered) ⟨rfl, by simpa using hph.1, hph.2⟩ id id id
            · cases h
              have hp' : (resume P q₀ (.done res.1 res.2)).phase = .returned := by
                simp [resume, resumeDone, hpe, hcur]
              have hc' : (resume P q₀ (.done res.1 res.2)).calls = q₀.calls := by
                simp [resume, resumeDone, hpe, hcur, Ctl.calls]
              rw [hp', hc', hstk.2 0]; rw [hpe] at hph
              obtain ⟨h₀, ⟨e, h₁⟩, h₂, h₃, h₄⟩ := hph
              refine ⟨h₀, by simp [h₁], has_snoc.2 (.inl h₂), has_snoc.2 (.inr rfl), ?_⟩
              exact fun h => (has_snoc.1 h).elim h₄ id
            · rw [(resume_phase hu hcur _).1]
              have hfr := (resume_frames hu hr (hnot hcur)).1 d rfl σ.st.S o
              have hw' : res = result σ.st.S d o := hsucc.2.2.2.2.2
              subst hw'
              have huser : ∀ {calls' stk'}, (∀ e, σ.st.S.stk 0 = q₀.calls ++ [e, 0] → stk' = calls' ++ [e, 0]) →
                  ∀ {a : Act Θ X}, ¬ a.IsEntry → ¬ a.IsEpilogue → ¬ a.IsComplete →
                  PhaseInv (hist ++ [(σ, a)]) calls' stk' q₀.phase := by
                intro calls' stk' hs a h₁ h₂ h₃
                cases hpq : q₀.phase with
                | entry =>
                  rw [hpq] at hph
                  obtain ⟨⟨e, he⟩, h⟩ := hph
                  exact PhaseInv.snoc (ph := .entry) ⟨⟨e, hs _ he⟩, h⟩ h₁ h₂ h₃
                | body => rw [hpq] at hph; exact hph.elim
                | _ => rw [hpq] at hu; exact hu.elim
              cases d with
              | bootDerive | bootEnter | bootExit => exact absurd trivial hnb
              | enter ps s =>
                obtain ⟨c, t, -, -, -, hres⟩ := hfr
                show PhaseInv _ (resumeDone P q₀ _ _).calls _ _
                rw [hres, hstk.2 0]
                exact huser (fun e he => by
                  show (if 0 = 0 then _ else _) = σ.st.S.nF :: q₀.calls ++ [e, 0]
                  rw [ite_eq_left rfl, he]; rfl) id id id
              | exit =>
                obtain ⟨I, k, -, hk, -, hres⟩ := hfr
                show PhaseInv _ (resumeDone P q₀ _ _).calls _ _
                rw [hres, hstk.2 0]
                exact huser (fun e he => by
                  rw [ite_eq_left rfl, he, Ctl.calls, hk]; rfl) id id id
              | finish => rw [hnr] at hrt; cases hrt
              | launch =>
                show PhaseInv _ (resumeDone P q₀ _ _).calls _ _
                rw [hfr, hstk 0 hzero]; exact hph.snoc id id id
              | _ =>
                show PhaseInv _ (resumeDone P q₀ _ _).calls _ _
                rw [hfr, hstk 0]; exact hph.snoc id id id
          · have hbody := hi.others c q hc hq
            refine ⟨q₀, by rw [hQ]; simp [setAt, Ne.symm hc, hq₀], ?_⟩
            show PhaseInv _ _ (out.st.S.stk 0) _
            rcases request_position hr with ⟨n, hpn, -⟩ | ⟨hpe, -⟩ | ⟨hpe, -⟩ | ⟨-, -, hnb⟩
            · rw [hbody] at hpn; cases hpn
            · rw [hbody] at hpe; cases hpe
            · rw [hbody] at hpe; cases hpe
            · cases d with
              | bootDerive | bootEnter | bootExit => exact absurd trivial hnb
              | enter ps s | exit => rw [hstk.2 0, ite_eq_right (Ne.symm hc)]; exact hph.snoc id id id
              | finish => rw [hstk 0 (Ne.symm hc)]; exact hph.snoc id id id
              | launch => rw [hstk 0 hzero]; exact hph.snoc id id id
              | _ => rw [hstk 0]; exact hph.snoc id id id
    · -- the other controls
      intro d q' hd hq'
      have keep : ∀ {c : Nat} {q q₁ : Ctl Θ X} {fr : Option (Nat × Ctl Θ X)} {b : Bool} {st' : Shared},
          σ.Q c = some q → (c ≠ 0 → q₁.phase = q.phase) →
          (∀ e q₂, fr = some (e, q₂) → q₂.phase = .body) →
          (σ.next c ⟨if b then none else some q₁, fr⟩ st').Q d = some q' → q'.phase = .body := by
        intro c q q₁ fr b st' hq hp hfr h
        have own : setAt σ.Q c (if b then none else some q₁) d = some q' → q'.phase = .body := by
          intro h
          by_cases hdc : d = c
          · subst hdc
            cases b with
            | true => simp [setAt] at h
            | false =>
              simp only [setAt, ↓reduceIte, Bool.false_eq_true, Option.some.injEq] at h
              rw [← h, hp hd]; exact hi.others d q hd hq
          · rw [setAt_ne _ _ hdc] at h; exact hi.others d q' hd h
        cases fr with
        | none => exact own h
        | some eq =>
          obtain ⟨e, q₂⟩ := eq
          change setAt (setAt σ.Q c (if b then none else some q₁)) e (some q₂) d = some q' at h
          by_cases hde : d = e
          · subst hde
            simp only [setAt, ↓reduceIte, Option.some.injEq] at h
            rw [← h]; exact hfr d q₂ rfl
          · rw [setAt_ne _ _ hde] at h; exact own h
      cases h with
      | tau hq ht => exact keep (b := false) hq (fun _ => tauStep_phase ht) (by simp) hq'
      | complete hq _ => exact keep (b := false) hq (fun h => absurd rfl h) (by simp) hq'
      | @failed c q x args _ _ hq hr hf =>
        refine keep (b := false) hq (fun hc => ?_) (by simp) hq'
        have hbody := hi.others c q hc hq
        rcases request_position hr with ⟨n, hpn, -⟩ | ⟨hpe, -⟩ | ⟨hpe, -⟩ | ⟨hu, hcur, -⟩
        · rw [hbody] at hpn; cases hpn
        · rw [hbody] at hpe; cases hpe
        · rw [hbody] at hpe; cases hpe
        · exact (resume_phase (P := P) hu hcur (.more (.ext x args))).2
      | @op c q r o out hq hr _ hout =>
        refine keep hq (fun hc => ?_) (fun e q₂ hf => ?_) hq'
        · have hbody := hi.others c q hc hq
          rcases request_position hr with ⟨n, hpn, -⟩ | ⟨hpe, -⟩ | ⟨hpe, -⟩ | ⟨hu, hcur, -⟩
          · rw [hbody] at hpn; cases hpn
          · rw [hbody] at hpe; cases hpe
          · rw [hbody] at hpe; cases hpe
          · exact (resume_phase hu hcur _).1
        · cases r with
          | core d =>
            obtain ⟨_, -, -, -, hn, -⟩ := hout
            unfold Program.brings at hf
            rw [hn] at hf
            rcases born_cases hr σ.st.S with ⟨h, -⟩ | ⟨_, _, _, -, -, -, -, h⟩ <;> rw [h] at hf <;> cases hf
            rfl
          | ext x args => rw [brings_ext hr] at hf; exact hB.body _ _ _ _ _ _ _ _ hout hf
  · cases h with
    | trap | exhausted => exact ⟨hi.kernel, hi.live, ⟨q₀, hq₀, hph.snoc id id id⟩, hi.others⟩

/-- The runs of inherited transitions of the safe abstraction compose (S2 C51). -/
theorem encapTrace_append {pm : ProviderMeta} {ks : KShared} {L : MutexLayout}
    {st₁ st₂ st₃ : SC × SyncReg × ArenaReg} {l l' : List Label}
    (h : EncapsulatedTrace pm ks L st₁ l st₂) (h' : EncapsulatedTrace pm ks L st₂ l' st₃) :
    EncapsulatedTrace pm ks L st₁ (l ++ l') st₃ := by
  induction h with
  | nil => exact h'
  | cons he hs _ ih => exact .cons he hs (ih h')

/-- Every prefix projects to a run of inherited transitions whose labels are its public history
(B1.1.8–9). -/
theorem run_public {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {s s' : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (hr : Run (Step P E m) s h s') {σ : Config (Ctl Θ X)}
    (hs : s = .running σ) : ∀ σ', s' = .running σ' ∨ s' = .stopped σ' →
    EncapsulatedTrace Θ.pm Θ.ks Θ.L σ.st.kern (publicHistory (h.map Prod.snd)) σ'.st.kern := by
  induction hr generalizing σ with
  | nil =>
    intro σ' h'; subst hs; rcases h' with h' | h' <;> cases h'
    exact .nil
  | @cons σ₀ a s₁ s₂ h hst hr' ih =>
    cases hs
    intro σ' h'
    rw [List.map_cons, show publicHistory (a :: h.map Prod.snd) =
      a.labels ++ publicHistory (h.map Prod.snd) from rfl]
    cases s₁ with
    | running σ₁ => exact encapTrace_append (step_trace hE hst) (ih rfl σ' h')
    | stopped σ₁ =>
      obtain ⟨rfl, rfl⟩ := hr'.stopped
      cases hst with
      | trap | exhausted => rcases h' with h' | h' <;> cases h'; exact .nil

/-- The invariant of the boot control holds on every prefix from the initial configuration, a stop
included. -/
theorem run_bootInv {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hP : InitContract P)
    (hE : E.Lawful m) (hB : E.KeepsBoot) {h : List (Config (Ctl Θ X) × Act Θ X)}
    {s : RunState (Ctl Θ X)} (hr : Run (Step P E m) (.running P.init) h s) :
    ∀ σ', s = .running σ' ∨ s = .stopped σ' → BootInv σ' h := by
  have key : ∀ {s₁ s₂ : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)},
      Run (Step P E m) s₁ h s₂ → ∀ h₀, (∀ σ, s₁ = .running σ ∨ s₁ = .stopped σ → BootInv σ h₀) →
      ∀ σ', s₂ = .running σ' ∨ s₂ = .stopped σ' → BootInv σ' (h₀ ++ h) := by
    intro s₁ s₂ h hr
    induction hr with
    | nil => intro h₀ hi σ' hs; simpa using hi σ' hs
    | @cons σ a _ _ h hst _ ih =>
      intro h₀ hi σ' hs
      have := ih (h₀ ++ [(σ, a)]) (bootInv_step hP.disjoint hE hB hst (hi σ (.inl rfl))) σ' hs
      simpa using this
  intro σ' hs
  have := key hr [] (fun σ hσ => by
    rcases hσ with h | h <;> cases h
    exact init_bootInv hP) σ' hs
  simpa using this

/-- B1.6: no user code runs in the base. In a context that runs user code, the current frame is
not the base frame 0; it is a frame that O6 entered in the initial context, or a frame of another
context. -/
theorem user_not_in_base {σ : Config (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (hi : BootInv σ h) {c : Nat} {q : Ctl Θ X} (hq : σ.Q c = some q) (hu : q.phase.User) :
    (σ.st.S.view c).top ≠ 0 ∧ 0 ∈ σ.st.S.stk 0 := by
  obtain ⟨q₀, hq₀, hph⟩ := hi.boot
  have hnd : ∀ d, (σ.st.S.stk d).Nodup := fun d => SC.stk_nodup hi.kernel.1.1.1.nodup d
  have hbase : 0 ∈ σ.st.S.stk 0 := by
    cases hp : q₀.phase with
    | body => rw [hp] at hph; exact hph.elim
    | entry => rw [hp] at hph; obtain ⟨⟨e, h⟩, -⟩ := hph; simp [h]
    | delivered => rw [hp] at hph; obtain ⟨-, ⟨e, h⟩, -⟩ := hph; simp [h]
    | _ => rw [hp] at hph; simp [hph.2.1]
  refine ⟨?_, hbase⟩
  have hlive : σ.st.S.Live c := (hi.live c).1 (by simp [hq])
  by_cases hc : c = 0
  · subst hc; rw [hq₀] at hq; cases hq
    cases hp : q.phase with
    | entry =>
      rw [hp] at hph; obtain ⟨⟨e, h⟩, -⟩ := hph
      have hn := hnd 0
      cases hcs : q.calls with
      | nil =>
        rw [hcs] at h
        rw [SC.view_top h]
        rw [h] at hn
        simp at hn; exact hn
      | cons f fs =>
        rw [hcs] at h
        rw [SC.view_top h]
        rw [h] at hn
        rintro rfl
        simp at hn
    | body => rw [hp] at hph; exact hph.elim
    | _ => rw [hp] at hu; exact hu.elim
  · intro htop
    have hne := hi.kernel.1.1.1.nonempty c hlive
    have hmem := view_top_mem hne
    rw [htop] at hmem
    have lt : ∀ {d : Nat}, σ.st.S.Live d → d ∈ List.range σ.st.S.C.length := fun hl =>
      List.mem_range.2 (Nat.lt_of_not_le fun h => not_live_of_ge h hl)
    exact hc (disjoint_of_flatMap hi.kernel.1.1.1.nodup List.nodup_range (lt hlive)
      (lt (live_zero hi.kernel)) hmem hbase)

/-- B1.6; S2 C3: on every prefix, whatever a lawful extension does, the initial context is live and
the base frame 0 is the bottom of its stack: the base never exits. -/
theorem base_never_exits {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hP : InitContract P)
    (hE : E.Lawful m) {h : List (Config (Ctl Θ X) × Act Θ X)} {σ' : Config (Ctl Θ X)}
    (hr : Run (Step P E m) (.running P.init) h (.running σ')) :
    σ'.st.S.Live 0 ∧ (σ'.st.S.stk 0).getLast? = some 0 := by
  have ht := run_public hE hr rfl _ (.inl rfl)
  exact ⟨live_zero (lrun_kInvCA hP.disjoint ht.restricted.run (init_contentInv hP).1.kernel),
    base_frame_run hP.disjoint hP.statics ht.restricted.run⟩

/-! ## Completion -/

/-- `BootCompleted` (B1.6): the boot control has recorded completion. It is a component of the control,
not a fact of `S_C`. -/
def BootCompleted (σ : Config (Ctl Θ X)) : Prop := ∃ q, σ.Q 0 = some q ∧ q.phase = .completed

/-- `NormalTerminal` (B1.6): completion is recorded and no other context is live. -/
def NormalTerminal (σ : Config (Ctl Θ X)) : Prop :=
  BootCompleted σ ∧ ∀ c, c ≠ 0 → ¬ σ.st.S.Live c

/-- B1.6: `BootCompleted` holds exactly when the history contains the record of completion; the
entry O6 and its epilogue O7 then precede. -/
theorem bootCompleted_iff {σ : Config (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)}
    (hi : BootInv σ h) : (BootCompleted σ ↔ Has Act.IsComplete h) ∧
      (Has Act.IsComplete h → Has Act.IsEntry h ∧ Has Act.IsEpilogue h ∧ σ.st.S.stk 0 = [0]) := by
  obtain ⟨q, hq, hph⟩ := hi.boot
  have key : q.phase = .completed ↔ Has Act.IsComplete h := by
    cases hp : q.phase <;> rw [hp] at hph
    case body => exact hph.elim
    case completed => exact ⟨fun _ => hph.2.2.2.2, fun _ => rfl⟩
    case entry => exact ⟨(fun h => by cases h), fun h => absurd h hph.2.2.2⟩
    all_goals exact ⟨(fun h => by cases h), fun h => absurd h hph.2.2.2.2⟩
  refine ⟨⟨fun ⟨q', hq', hp⟩ => ?_, fun h => ⟨q, hq, key.2 h⟩⟩, fun hc => ?_⟩
  · rw [hq] at hq'; cases hq'; exact key.1 hp
  · rw [key.2 hc] at hph; exact ⟨hph.2.2.1, hph.2.2.2.1, hph.2.1⟩

/-- The end of a context is that of its transition `terminate` (S2 C7). -/
theorem lrun_done {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg}
    {lbls : List Label} (h : LRun ks L st lbls st') (d : Nat) :
    lifeOf st'.1 d = some .done ↔ lifeOf st.1 d = some .done ∨ .terminate d ∈ lbls := by
  induction h with
  | nil => simp
  | @cons st st₁ st₂ lbl lbls hs _ ih =>
    rw [ih, List.mem_cons, ← or_assoc]
    refine or_congr ?_ Iff.rfl
    obtain ⟨-, hlt, hge⟩ := lstep_life hs d
    constructor
    · intro h
      by_cases hd : d < st.1.C.length
      · rcases hlt hd with h' | ⟨h', -⟩
        · exact .inl (h' ▸ h)
        · exact .inr h'.symm
      · rcases hge (Nat.le_of_not_lt hd) with h' | h' <;> rw [h'] at h <;> cases h
    · rintro (h | rfl)
      · rcases hlt (lifeOf_ne_none.1 (by rw [h]; simp)) with h' | ⟨-, h'⟩
        · rw [h']; exact h
        · exact h'
      · cases hs with
        | @terminate s₀ _ _ _ _ ht =>
          obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 ht
          obtain ⟨x, hx, -⟩ := PreservationAux.stk_ctx (s := s₀) (c := d) (fun e => by
            have := hpre.initialOnly; rw [e] at this; cases this)
          unfold lifeOf
          rw [termEffC_C_get, hx]
          simp only [Option.map_some, ↓reduceIte]
          split <;> rfl

/-- B1.6: along an execution, `NormalTerminal` holds exactly when the record of completion is in
the history and every other registered context has its transition `terminate` in the public
history. -/
theorem normalTerminal_iff {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hP : InitContract P)
    (hE : E.Lawful m) (hB : E.KeepsBoot) {h : List (Config (Ctl Θ X) × Act Θ X)}
    {σ' : Config (Ctl Θ X)} (hr : Run (Step P E m) (.running P.init) h (.running σ')) :
    NormalTerminal σ' ↔ Has Act.IsComplete h ∧
      ∀ c, c ≠ 0 → lifeOf σ'.st.S c ≠ none → .terminate c ∈ publicHistory (h.map Prod.snd) := by
  have hi := run_bootInv hP hE hB hr σ' (.inl rfl)
  have ht := (run_public hE hr rfl _ (.inl rfl)).restricted.run
  refine and_congr (bootCompleted_iff hi).1 (forall_congr' fun c => imp_congr_right fun hc => ?_)
  have hd := lrun_done ht c
  have h0 : lifeOf P.init.st.S c ≠ some .done := lifeOf_init _ c
  rw [live_iff_life]
  constructor
  · intro hnl hreg
    have : lifeOf σ'.st.S c = some .done := by
      cases hl : lifeOf σ'.st.S c with
      | none => exact absurd hl hreg
      | some x => cases x with
        | live => exact absurd hl hnl
        | done => rfl
    exact (hd.1 this).resolve_left h0
  · intro h hl
    have := hd.2 (.inr (h (by rw [hl]; simp)))
    rw [show σ'.st.kern.1 = σ'.st.S from rfl, hl] at this; cases this

/-- No transition follows a normal terminal configuration (B1.2, B1.6): the initial control is completed
and no other context has a control. -/
theorem normalTerminal_no_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)}
    (hl : ControlLive σ) (hn : NormalTerminal σ) (a : Act Θ X) (s : RunState (Ctl Θ X)) :
    ¬ Step P E m σ a s := by
  obtain ⟨⟨q₀, hq₀, hp⟩, hno⟩ := hn
  have hc : ∀ {c : Nat} {q : Ctl Θ X}, σ.Q c = some q → q.phase = .completed := by
    intro c q hq
    by_cases hc : c = 0
    · subst hc; rw [hq₀] at hq; cases hq; exact hp
    · exact absurd ((hl c).1 (by simp [hq])) (hno c hc)
  intro h
  cases h with
  | tau hq ht => simp [tauStep, hc hq, Phase.User] at ht
  | op hq hr => simp [request, hc hq] at hr
  | failed hq hr => simp [request, hc hq] at hr
  | complete hq hret => rw [hc hq] at hret; cases hret
  | trap hq hu => rw [hc hq] at hu; exact hu.elim
  | exhausted hq hr => simp [request, hc hq] at hr

/-! ## The ends of an execution and the global stop (B1.2, B1-D01) -/

/-- The semantics of a program on which the ends of B1.2 are read: its transitions, the classes of its
pending requests, and `NormalTerminal` for the normal end. -/
def sem (P : Program Θ X) (E : Ext Θ X) (m : Mach) : Sem (Ctl Θ X) (Act Θ X) :=
  ⟨Step P E m, Pending P E, NormalTerminal⟩

/-- B1-D01: a stop comes from a defined `trap` only: one that the plan executes, or the exhaustion of the stack before the O6 of a
call (B5.7.1). It keeps the shared components and every
control, projects to no inherited transition, and no transition of any kind follows it: no public
step, implicit action, return, completion, cleanup or restoration. -/
theorem trap_ends {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ σ' : Config (Ctl Θ X)} {a : Act Θ X}
    (h : Step P E m σ a (.stopped σ')) : (∃ c, a = .trap c ∨ a = .exhausted c) ∧ σ' = σ ∧ a.labels = [] ∧
      ∀ hist s, Run (Step P E m) (.stopped σ') hist s → hist = [] ∧ s = .stopped σ' := by
  cases h with
  | trap => exact ⟨⟨_, .inl rfl⟩, rfl, rfl, fun _ _ hr => hr.stopped⟩
  | exhausted => exact ⟨⟨_, .inr rfl⟩, rfl, rfl, fun _ _ hr => hr.stopped⟩

/-- B1-D01, last sentence: an illegal request exposed before a stop stays a defect of the stopped
prefix; the context that exposed it has no transition from that configuration, the stop
included. -/
theorem trap_licenses_nothing {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {h h' : List (Config (Ctl Θ X) × Act Θ X)} {σ σ' : Config (Ctl Θ X)}
    {c : Nat} (hrej : Pending P E σ c .reject) (hr : Run (Step P E m) (.running σ) h' (.stopped σ')) :
    (sem P E m).Exposes (h ++ h') (.stopped σ') ∧
      ∀ a s', Step P E m σ a s' → a.ctx ≠ c := by
  have hx : (sem P E m).Exposes h (.running σ) := .inr ⟨σ, .inl rfl, c, hrej⟩
  exact ⟨hx.extend hr, fun a s' hs => pending_no_step hE (.inl hrej) hs⟩

end Ern.ControlFlow
