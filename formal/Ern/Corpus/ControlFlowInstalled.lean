import Ern.ControlFlow.Sequential
import Ern.Corpus.ControlFlowClauses
import Ern.ControlFlow.Supply

/-!
# Control flow corpus: installation, provider and capacity (test module)

The witnesses of B4.5.2 and B4.5.3 on the machine. Each refusal names the first clause that fails (`refusal`), so all the previous ones hold:

* `partial_refused`, `field_moves` (B4-T07): a pair with one `Init` leaf is refused at its installation, and its `Init` field moves;
* `double_refused`, `disjoint_moves` (B4-T06): the second exclusive acquisition of one source is refused, and two sources are moved;
* `pinned_refused`, `pinned_storage` (CF-T14, CF-T13): a leaf pinned where it is does not move, and an owner whose storage is pinned does;
* `bare_refused` (B4-T09), `host_supplies` (B4-T19): an O14 without `Init` provider is refused; the provider of an activation serves before and after a
  nested call;
* `two_frames` (B4-O03): one operand, installed by two functions of one signature and different frames;
* `joint_refused`, `single_moves` (B4.5.2): at the kernel, a `Modify` yielded with an `Observe` derived from it enters and does not install;
* `siteCall_installs`: the premises of the installation theorem hold together at a reached O6, for the site with the four modes, so each request of its
  prologue is legal on every execution that goes on from there.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The shape of a root with two leaves. -/
abbrev pair1 : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]

/-- The program whose entry `p` runs in a frame with the places `ls`, the names being bound by `e`, with the functions `fs`. -/
def callingIn (ls : LocalShape) (e : List (Nat × Nat)) (fs : List FuncC) (p : PlanC) : Program Θc Empty where
  statics := []
  initV := fun _ => none
  locals := ls
  entryEnv := fun n => (e[n]?).map fun t => .desig t.1 t.2
  entry := p
  funs := fs

/-- Consumes a leaf. -/
def eat1 : FuncC where
  name := 20
  sig := { params := [⟨.move, leaf1⟩] }
  schema := { params := [10] }
  body := op1 (.readV (.var 10)) (some 20)

/-- Consumes a pair. -/
def eat2 : FuncC where
  name := 21
  sig := { params := [⟨.move, pair1⟩] }
  schema := { params := [10] }
  body := .skip

/-- Consumes two leaves. -/
def eatBoth : FuncC where
  name := 22
  sig := { params := [⟨.move, leaf1⟩, ⟨.move, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.readV (.var 11)) (some 20)

/-- `f(move x)`. -/
def eats (f : Nat) (x : Opd) : SiteC := { fn := f, args := [{ param := 0, opd := x, held := 50, taken := 51 }] }
/-- `f(move x, move y)`. -/
def eats2 (x y : Opd) : SiteC := { fn := 22, args := [{ param := 0, opd := x, held := 50, taken := 51 }, { param := 1, opd := y, held := 52, taken := 53 }] }

/-- A pair, whose first field is `Init`, and its fields by name. -/
def partial_ (p : PlanC) : Program Θc Empty :=
  callingIn [(none, 0), (some 0, 0), (some 0, 0)] [(0, 0), (0, 1), (0, 2)] [eat1, eat2] (.seq (op1 (.write (.var 1) (num 3))) p)

def twice_ (p : PlanC) : Program Θc Empty := calling 2 [eatBoth] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.write (.var 1) (num 4)), p]

/-- The leaf 0 is pinned where it is. -/
def pinnedLeaf : Program Θc Empty := calling 1 [eat1] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.pin (.var 0)) (some 30), (eats 20 (.var 0)).plan eat1.sig]

/-- The leaf 1 owns a unit whose leaf is pinned. -/
def pinnedStorage : Program Θc Empty := calling 2 [eat1] <| seqs [op1 (.write (.var 0) (num 0)), op1 (.write (.var 1) (num 3)),
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := leaf1, parts := [(30, 0)] } } <| seqs
    [op1 (.pin (.var 30)) (some 31), (eats 20 (.var 1)).plan eat1.sig]]

/-- The provider 0 has no content. -/
def bareProvider : Program Θc Empty := calling 2 [] <|
  .scope { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := leaf1, parts := [(30, 0)] } } .skip

/-- One parameter to move and one to observe. -/
def eatSeen : FuncC where
  name := 23
  sig := { params := [⟨.move, leaf1⟩, ⟨.observe, leaf1⟩] }
  schema := { params := [10, 11] }
  body := .skip

/-- The two derivatives, the second one derived from the first one, on the leaf 0. -/
def jointly (c : Call) : Program Θc Empty := calling 1 [eatSeen, eat1] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20),
  op1 (.derive (.var 20) .observe) (some 21), .call c]
def alone_ : Program Θc Empty := calling 1 [eatSeen, eat1] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), .call { fn := 20, args := [(0, .var 20)] }]

/-! ## The conditions of an installation (B4.5.2) -/

/-- B4-T07: the O6 is legal, since the kernel does not read the content of a yielded source; the installation is refused at S1 §63.3, on the leaf that
is not `Init`. -/
theorem partial_refused (m : Mach) : Stuck (partial_ ((eats 21 (.var 0)).plan eat2.sig)) m 23
    [.enter [] 3, .write 0 1 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 4, .write 3 3 [0]] (.move 2 0 4 4) (63, 3, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- The twin of B4-T07: the `Init` field moves alone, and the callee reads it. -/
theorem field_moves (m : Mach) : Shown (partial_ ((eats 20 (.var 1)).plan eat1.sig)) m 32
    [.enter [] 3, .write 0 1 [3], .derive 0 1 .observe, .release 1, .derive 0 1 .modify, .enter [2] 2, .write 3 3 [0], .move 2 1 4 4, .read 4 4, .exit, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-- B4-T06: for `f(move x, move x)`, the two reservations are legal, and so are their ends; the first fresh `Modify` takes the effective right of the
source, and the second one is refused at S1 §60.2 on its mode. -/
theorem double_refused (m : Mach) : Stuck (twice_ ((eats2 (.var 0) (.var 0)).plan eatBoth.sig)) m 29
    [.enter [] 2, .write 0 0 [3], .write 1 1 [4], .derive 0 0 .observe, .derive 0 0 .observe, .release 2, .release 3, .derive 0 0 .modify]
    (.derive 0 0 .modify) (60, 2, 3) := by
  cases m <;> exact shown (by decide +kernel)

/-- The twin of B4-T06: two disjoint sources are installed in the textual order. -/
theorem disjoint_moves (m : Mach) : Shown (twice_ ((eats2 (.var 0) (.var 1)).plan eatBoth.sig)) m 49
    [.enter [] 2, .write 0 0 [3], .write 1 1 [4], .derive 0 0 .observe, .derive 1 1 .observe, .release 2, .release 3, .derive 0 0 .modify,
      .derive 1 1 .modify, .enter [4, 5] 3, .write 6 2 [0], .move 4 0 7 3, .move 5 1 8 4, .read 8 4, .exit, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T14: a leaf that is pinned in place is refused at S1 §63.5, after its right, its shape, its content and the exclusion of the other
derivatives. -/
theorem pinned_refused (m : Mach) : Stuck pinnedLeaf m 26
    [.enter [] 1, .write 0 0 [3], .other, .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 2, .write 3 1 [0]]
    (.move 2 0 4 2) (63, 5, 1) := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T13: the owner moves while the leaf 2 of its storage stays pinned at its address; this storage is then owned by the local 4 of the callee. It dies with
this frame, so the O7 is refused at S1 §73.3: the move is legal, and the exit has its own condition. -/
theorem pinned_storage (m : Mach) :
    Shown pinnedStorage m 34 [.enter [] 2, .write 0 0 [0], .write 1 1 [3], .other, .other, .derive 1 1 .observe, .release 3, .derive 1 1 .modify,
        .enter [4] 2, .write 5 3 [0], .move 4 1 6 4]
      (fun σ => σ.st.S.flat.pin 2 = true ∧ (σ.st.S.P[2]?).map (·.owner) = some (.place 4) ∧ σ.st.S.flat.Usable 2 ∧ σ.st.S.I 4 = .init) ∧
    Stuck pinnedStorage m 37 [.enter [] 2, .write 0 0 [0], .write 1 1 [3], .other, .other, .derive 1 1 .observe, .release 3, .derive 1 1 .modify,
        .enter [4] 2, .write 5 3 [0], .move 4 1 6 4, .read 6 4]
      .exit (73, 3, 1) := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- B4.5.2 and B4-T01, at the kernel: the two authorities are active derivatives of the caller, so the O6 of the couple is legal. The `Observe` derived from the
`Modify` leaves to the latter the effective mode `Observe` only, and the installation is refused at S1 §63.1, on the right over the source. No elaborated
site yields such a couple (`site_given`). -/
theorem joint_refused (m : Mach) : Shown (jointly { fn := 23, args := [(0, .var 20), (1, .var 21)] }) m 16
    [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .derive 1 0 .observe, .enter [1, 2] 2, .write 3 1 [0]]
    fun σ => effective σ.st.S.flat 1 0 = some .observe ∧ Refuses (jointly { fn := 23, args := [(0, .var 20), (1, .var 21)] }) (.move 1 0 4 2) (63, 1, 3) σ := by
  cases m <;> exact shown (by decide +kernel)

/-- The twin: the `Modify` yielded alone installs its operand. -/
theorem single_moves (m : Mach) : Shown alone_ m 15
    [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 2, .write 2 1 [0], .move 1 0 3 2]
    fun σ => σ.st.S.I 2 = .init ∧ σ.st.V 2 = some 3 ∧ σ.st.S.I 0 = .moved := by
  cases m <;> exact shown (by decide +kernel)

/-- `eat1` with another private frame: two owner slots and one more local. -/
def eatWide : FuncC := { eat1 with schema := { slots := 2, params := [10], locals := [(40, leaf1)] } }
def aloneWith (F : FuncC) : Program Θc Empty := calling 1 [F] <| seqs [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), .call { fn := 20, args := [(0, .var 20)] }]

/-- B4-O03 (B4.3): one signature, one yielded set, and two private frames. Both entries are legal; after each prologue the operand is in the local of the function, the place 2 for the one and 4 for the other,
with the same content (`enters_alike`, `installs_alike`). -/
theorem two_frames (m : Mach) : (eat1.sig = eatWide.sig ∧ eat1.frame ≠ eatWide.frame) ∧
    Shown (aloneWith eat1) m 15 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 2, .write 2 1 [0], .move 1 0 3 2]
      (fun σ => σ.st.S.I 2 = .init ∧ σ.st.V 2 = some 3 ∧ seen σ 10 = some (.desig 3 2)) ∧
    Shown (aloneWith eatWide) m 15 [.enter [] 1, .write 0 0 [3], .derive 0 0 .modify, .enter [1] 5, .write 2 1 [0], .move 1 0 5 4]
      fun σ => σ.st.S.I 4 = .init ∧ σ.st.V 4 = some 3 ∧ seen σ 10 = some (.desig 5 4) := by
  refine ⟨by decide, ?_, ?_⟩ <;> cases m <;> exact shown (by decide +kernel)

/-! ## The provider (B4.5.3) -/

/-- B4-T09: an O14 whose provider has no content is refused at S1 §71.2; it is not a failure of capacity. -/
theorem bare_refused (m : Mach) : Shown bareProvider m 2 [.enter [] 2]
    (Refuses bareProvider .other (71, 2, 2)) := by
  cases m <;> exact shown (by decide +kernel)

/-- Opens a scope with a unit from its own provider, calls `eat1` inside, then opens another one. -/
def host : FuncC where
  name := 24
  sig := { params := [⟨.move, leaf1⟩] }
  schema := { slots := 1, params := [10] }
  body := .seq (.scope { id := 1, unit := some { prov := .lit (.desig 0 0), owner := .lit (.desig 1 1), shape := leaf1, parts := [(30, 0)] }, names := [30] }
      ((eats 20 (.var 10)).plan eat1.sig))
    (.scope { id := 2, unit := some { prov := .lit (.desig 0 0), owner := .lit (.desig 1 1), shape := leaf1, parts := [(31, 0)] }, names := [31] }
      (op1 (.write (.var 31) (num 5))))

theorem host_tidy : host.Tidy ∧ host.body.peak = 1 := by decide

def hosting : Program Θc Empty := calling 1 [eat1, host] <| seqs [op1 (.write (.var 0) (num 3)), (eats 24 (.var 0)).plan host.sig]

/-- B4-T09, B4-T19: the prologue writes the provider, the place 1, before anything else of the callee. Its first unit, the place 4, is open while `eat1` runs with
its own provider, the place 5: the provider of the caller stays in place, `Init`, and the callee does not exercise its root authority 3. After the return the
frame 2 exercises it again: the second O14 is legal, with the same provider. -/
theorem host_supplies (m : Mach) :
    Shown hosting m 47 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 3, .write 3 1 [0], .move 2 0 5 3, .other,
        .derive 5 3 .observe, .release 7, .derive 5 3 .modify, .enter [8] 2, .write 9 5 [0]]
      (fun σ => place0 σ = some (.entry, [3, 2, 1, 0], 2) ∧ σ.st.S.flat.Usable 1 ∧ σ.st.S.I 1 = .init ∧ ¬ (σ.st.S.view 0).ExercisableAt 3 .observe ∧
        (σ.st.S.P[4]?).map (·.owner) = some (.place 2)) ∧
    Shown hosting m 70 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 3, .write 3 1 [0], .move 2 0 5 3, .other,
        .derive 5 3 .observe, .release 7, .derive 5 3 .modify, .enter [8] 2, .write 9 5 [0], .move 8 3 10 6, .read 10 6, .exit, .other, .other,
        .write 11 7 [5], .other, .exit, .exit]
      fun σ => place0 σ = some (.completed, [0], 0) := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-! ## The premises of the installation, together (B4.5.2) -/

/-- The value of `x` is plain (`Plain`), in decidable form. -/
def PlainCheck (S : SC) (x : Nat) : Prop :=
  (∀ j ∈ List.range S.A.length, OptP (S.A[j]?) (fun y => y.active = true → ¬ heldIn S.P x y.holder) True) ∧
    (∀ q ∈ List.range S.P.length, S.flat.Usable q → OptP (S.P[q]?) (fun pl => ¬ heldIn S.P x pl.owner) True) ∧ ∀ r ∈ List.range S.P.length, partOf S.P r x → S.D r = []

instance (S : SC) (x : Nat) : Decidable (PlainCheck S x) := by unfold PlainCheck; infer_instance

theorem plain_of_check {S : SC} {x : Nat} (h : PlainCheck S x) : Plain S x := by
  refine ⟨fun j y hy ya q hh hp => ?_, fun q hu pl r hq ho hp => ?_, fun r hr => h.2.2 r (List.mem_range.2 hr.1) hr⟩
  · have := h.1 j (List.mem_range.2 (lt_of_getElem? hy))
    rw [hy] at this
    exact this ya (by rw [hh]; exact hp)
  · have := h.2.1 q (List.mem_range.2 (lt_of_getElem? hq)) hu
    rw [hq] at this
    exact this (by rw [ho]; exact hp)

/-- The conditions of `OperandsReady` for the signatures that move leaves only, in decidable form. -/
def SourceCheck (S : SC) (x : Nat) : Prop := S.flat.Usable x ∧ (∀ l ∈ region S x, S.I l = .init) ∧ (∀ l ∈ region S x, ¬ Θc.ks.toK.Pinned l ∧ S.flat.pin l = false) ∧
  PlainCheck S x ∧ isLeaf S.P x

instance (S : SC) (x : Nat) : Decidable (SourceCheck S x) := by unfold SourceCheck; infer_instance

def OperandsCheck (S : SC) (g : Sig) (t : Entering) : Prop := ∀ v ∈ t.args, OptP (g.params[v.1]?) (fun q => q.mode = .move →
  q.shape = [(none, 0)] ∧ OptP v.2.desig? (fun u => SourceCheck S u.2) True) True

instance (S : SC) (g : Sig) (t : Entering) : Decidable (OperandsCheck S g t) := by unfold OperandsCheck; infer_instance

theorem operands_of_check {S : SC} {g : Sig} {t : Entering} (h : OperandsCheck S g t) : OperandsReady Θc S g t := by
  intro v hv q hq hm b src hd
  have := h v hv
  rw [hq] at this
  obtain ⟨h₆, this⟩ := this hm
  rw [hd] at this
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := this
  exact ⟨h₁, h₂, h₃, plain_of_check h₄, h₆ ▸ shaped_leaf h₅ h₁.lt⟩

/-- The representation contract of an installation, in decidable form: the leaves of these contracts have one type, their valid values are below 100, and
none is `Synchronized`. -/
def RepresentedCheck (S : SC) (l : List Inst) : Prop := ∀ i ∈ l, match i with
  | .fill _ q vs => vs.length = (region S q).length ∧ ∀ v ∈ vs, v < 100
  | .move _ src _ q => HXfer Θc S.P src q
  | .pass => True

instance (S : SC) (l : List Inst) : Decidable (RepresentedCheck S l) := by
  unfold RepresentedCheck
  haveI : ∀ i : Inst, Decidable (match i with | .fill _ q vs => vs.length = (region S q).length ∧ ∀ v ∈ vs, v < 100 | .move _ src _ q => HXfer Θc S.P src q | .pass => True) :=
    fun i => by cases i <;> infer_instance
  infer_instance

theorem represented_of_check {st : Shared} {a p : Nat} {F : FuncC} {t : Entering} (h : RepresentedCheck st.S (F.steps a p t)) : Represented st a p F t := by
  have hu : ∀ x, Unsynced Θc st.S x := fun x l _ h => (nomatch h)
  intro i hi
  have := h i hi
  cases i with
  | fill _ q vs => exact ⟨this.1, fun l _ v hv => this.2 v (assoc_mem hv), hu _⟩
  | move _ src _ q => exact ⟨this, hu _, hu _⟩
  | pass => trivial

theorem after_alone (P : Program Θc Empty) (b : Nat) : ∀ (a : Nat) (σ : Config (Ctl Θc Empty)),
    after P σ (alone P (a + b) σ) = after P (after P σ (alone P a σ)) (alone P b (after P σ (alone P a σ)))
  | 0, σ => by rw [Nat.zero_add]; rfl
  | a + 1, σ => by rw [Nat.add_right_comm]; exact after_alone P b a _

theorem reach_succ (P : Program Θc Empty) (n : Nat) : reach P (n + 1) = (advance P 0 (seeing P (reach P n)) (reach P n)).2 := after_alone P 1 n P.init

/-- The control of context 0 is at the call of the site 2, or in a transfer. -/
def atCall (σ : Config (Ctl Θc Empty)) : Bool := match σ.Q 0 with
  | some q => match q.cur with
    | .run (.call c) => c.site = 2
    | .leave _ => true
    | _ => false
  | none => false

/-- One pass gives the readiness of each transition. -/
theorem runs_play {P : Program Θc Empty} {m : Mach} {n : Nat} {σ : Config (Ctl Θc Empty)} (h : (play P m n σ []).isSome = true) : Runs P m σ (alone P n σ) := by
  obtain ⟨⟨l, σ'⟩, h⟩ := Option.isSome_iff_exists.1 h
  exact (play_spec h).1

/-- A decidable fact on the configuration after `n` transitions, in one pass. -/
theorem fact {P : Program Θc Empty} {n : Nat} {φ : Config (Ctl Θc Empty) → Prop} [DecidablePred φ]
    (h : (play P .raw n P.init []).map (fun t => decide (φ t.2)) = some true) : φ (reach P n) := by
  obtain ⟨⟨l', σ'⟩, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨-, -, h₅⟩ := play_spec h₁
  rw [reach, h₅]; exact of_decide_eq_true h₂

theorem advance_ctx (P : Program Θc Empty) (o : Obs) (σ : Config (Ctl Θc Empty)) : (advance P 0 o σ).1.ctx = 0 := by
  unfold advance
  split
  · rfl
  · split
    · rfl
    · split <;> first | rfl | (split <;> rfl)

/-- No one of the `n` next configurations is at the call, nor in a transfer. -/
def quiet (P : Program Θc Empty) : Nat → Config (Ctl Θc Empty) → Bool
  | 0, _ => true
  | n + 1, σ => !atCall σ && force (advance P 0 (seeing P σ) σ).2.st fun st => quiet P n ⟨(advance P 0 (seeing P σ) σ).2.Q, st⟩

theorem quiet_spec {P : Program Θc Empty} : ∀ {n : Nat} {σ : Config (Ctl Θc Empty)}, quiet P n σ = true → ∀ x ∈ trace P σ (alone P n σ), atCall x.1 = false
  | 0, _, _ => nofun
  | n + 1, σ, h => by
    unfold quiet at h
    rw [Force.eq, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact List.forall_mem_cons.2 ⟨h.1, quiet_spec h.2⟩

/-- The prepared call of context 0, with the number of its continuations. -/
def called (σ : Config (Ctl Θc Empty)) : Option (Call × Nat) := (σ.Q 0).bind fun q => match q.cur with
  | .run (.call c) => some (c, q.kont.length)
  | _ => none

theorem called_iff {σ : Config (Ctl Θc Empty)} {c : Call} {n : Nat} (h : called σ = some (c, n)) : ∃ q, σ.Q 0 = some q ∧ q.cur = .run (.call c) ∧ q.kont.length = n := by
  obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
  split at h
  · rename_i c' hc; cases h; exact ⟨q, hq, hc, rfl⟩
  · cases h

/-- After 74 transitions, the site of `blend` has done all its stages, and its O6 is the next request (B4.4.2): the inventory is that of `site_run`. -/
theorem siteCall_called (m : Mach) : ∃ q K au v, (reach siteCall 74).Q 0 = some q ∧ q.cur = .run (.call (outer.call blend.sig)) ∧
    SiteInv blend.sig outer 0 K 1 [1, 0] (reach siteCall 11).st.S.A.length (reach siteCall 11).st.S.P.length (outer.stages blend.sig) [] au v (reach siteCall 74) := by
  obtain ⟨q₀, hq₀, hcur₀, hnames, hi⟩ := siteCall_starts m
  obtain ⟨q, hq, hcur, hlen⟩ := called_iff (σ := reach siteCall 74) (c := outer.call blend.sig) (n := 1) (by decide +kernel)
  have hlen₀ : q₀.kont.length = 1 := by
    have : ((reach siteCall 11).Q 0).map (·.kont.length) = some 1 := by decide +kernel
    rw [hq₀] at this; exact Option.some.inj this
  have hr : Run (Step siteCall (Ext.empty Θc) m) (.running (reach siteCall 11)) (trace siteCall (reach siteCall 11) (alone siteCall 63 (reach siteCall 11)))
      (.running (reach siteCall 74)) := by
    rw [show reach siteCall 74 = _ from after_alone siteCall 63 11 siteCall.init]
    exact runs_run (runs_play (by cases m <;> decide +kernel))
  have hcalm : ∀ x ∈ trace siteCall (reach siteCall 11) (alone siteCall 63 (reach siteCall 11)), atCall x.1 = false := quiet_spec (by decide +kernel)
  obtain ⟨au, v, h⟩ := site_called siteCall_grounded.funs (wΘ_dd _) outer_formed hnames hi hr (fun x hx q hq => by
    have := hcalm x hx
    unfold atCall at this
    rw [hq] at this
    refine ⟨fun hc => ?_, fun w hc => ?_⟩ <;> · simp only [hc] at this; cases this) hq hcur (hlen.trans hlen₀.symm)
  exact ⟨q, _, au, v, hq, hcur, h⟩

/-- The operands of the call at this point. -/
def operands : Entering := ⟨[(2, .desig 12 2), (0, .desig 6 0), (3, .data [3]), (1, .desig 13 1)], [], some (14, 4)⟩

/-- The facts of this entry that the installation asks for (B4.5.2), on the state before the O6 and on the state after it. -/
def EntryFacts (σ : Config (Ctl Θc Empty)) : Prop :=
  (((σ.Q 0).bind fun q => (outer.call blend.sig).bound q.env) = some operands ∧ Ready siteCall .typed 0 (seeing siteCall σ) σ ∧ Ready siteCall .raw 0 (seeing siteCall σ) σ) ∧
    σ.st.L.reg.isEmpty = true ∧ σ.st.L.ar.isEmpty = true ∧ (σ.st.S.A.length = 15 ∧ σ.st.S.P.length = 7) ∧ OperandsCheck σ.st.S blend.sig operands ∧
    RepresentedCheck (advance siteCall 0 (seeing siteCall σ) σ).2.st.S (blend.steps 15 7 operands) ∧
    (advance siteCall 0 (seeing siteCall σ) σ).2.st.V 2 = some 5 ∧
    2 ∈ region (advance siteCall 0 (seeing siteCall σ) σ).2.st.S 2 ∧ 8 ∈ region (advance siteCall 0 (seeing siteCall σ) σ).2.st.S 8

instance (σ : Config (Ctl Θc Empty)) : Decidable (EntryFacts σ) := by unfold EntryFacts; infer_instance

theorem siteCall_facts : EntryFacts (reach siteCall 74) := fact (by decide +kernel)

theorem blend_resolved : siteCall.resolve 5 = some blend := by
  have h₁ : (siteCall.resolve 5).isSome = true := by decide
  obtain ⟨g, hg⟩ := Option.isSome_iff_exists.1 h₁
  obtain ⟨hm, hn, -⟩ := resolve_some hg
  simp only [siteCall, calling, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · cases hn
  · exact hg

/-- The state after the O6 of a configuration with these facts opens a ready prologue. -/
theorem facts_open {m : Mach} {σ : Config (Ctl Θc Empty)} (hf : EntryFacts σ) {q : Ctl Θc Empty} {K : List (Kont Θc Empty)} {f : Nat} {B : List Nat} {N M : Nat}
    {au : List (Nat × Nat)} {v : Env} (hq : σ.Q 0 = some q) (hcur : q.cur = .run (.call (outer.call blend.sig)))
    (hi : SiteInv blend.sig outer 0 K f B N M (outer.stages blend.sig) [] au v σ) :
    ∃ g C k e R, PrologueInv 0 g (.seq C :: k) (advance siteCall 0 (seeing siteCall σ) σ).2.st e R [] (blend.steps 15 7 operands) (advance siteCall 0 (seeing siteCall σ) σ).2 := by
  obtain ⟨⟨hb, h₁, h₂⟩, hreg, har, ⟨hA, hP⟩, hsrc, hrep, -, -, -⟩ := hf
  rw [hq] at hb
  have hL : σ.st.L = ⟨[], []⟩ := by
    cases h : σ.st.L with
    | mk r a => rw [h] at hreg har; obtain rfl := List.isEmpty_iff.1 hreg; obtain rfl := List.isEmpty_iff.1 har; rfl
  have hent : siteCall.entering q.env (outer.call blend.sig) = some (blend, operands) := entering_some.2 ⟨select_code.trans blend_resolved, hb, by decide⟩
  obtain ⟨I, -, h⟩ := site_installs (m := m) (wΘ_dd _) outer_formed hi hq hcur hent rfl (advance_step (by cases m; exact h₂; exact h₁)) (advance_ctx ..)
    (operands_of_check hsrc) (by rw [hA, hP]; exact represented_of_check hrep)
  rw [hA, hP] at h
  exact ⟨_, _, _, _, _, h⟩

/-- What `prologue_requests` gives after an O6 with these facts. -/
theorem facts_install {m : Mach} {σ : Config (Ctl Θc Empty)} (hf : EntryFacts σ) {q : Ctl Θc Empty} {K : List (Kont Θc Empty)} {f : Nat} {B : List Nat} {N M : Nat}
    {au : List (Nat × Nat)} {v : Env} (hq : σ.Q 0 = some q) (hcur : q.cur = .run (.call (outer.call blend.sig)))
    (hi : SiteInv blend.sig outer 0 K f B N M (outer.stages blend.sig) [] au v σ) {s : RunState (Ctl Θc Empty)} {h : List (Config (Ctl Θc Empty) × Act Θc Empty)}
    (hr : Run (Step siteCall (Ext.empty Θc) m) (.running (advance siteCall 0 (seeing siteCall σ) σ).2) h s) (hlk : ∀ x ∈ h, ¬ x.2.Locks) : ∃ h₁ h₂, h = h₁ ++ h₂ ∧
      (∀ x ∈ h₁, ∀ q r, x.1.Q 0 = some q → request siteCall q = some r → ∃ d, r = .core d ∧ Legal 0 d x.1.st ∧ ¬ Fails 0 d x.1.st) ∧
      (h₂ ≠ [] → ∃ σ₁, Run (Step siteCall (Ext.empty Θc) m) (.running (advance siteCall 0 (seeing siteCall σ) σ).2) h₁ (.running σ₁) ∧
        Run (Step siteCall (Ext.empty Θc) m) (.running σ₁) h₂ s ∧ σ₁.st.S.I 8 = .init ∧ σ₁.st.V 8 = some 5) := by
  have hL : (advance siteCall 0 (seeing siteCall σ) σ).2.st.L = ⟨[], []⟩ := by
    obtain ⟨⟨-, h₁, h₂⟩, hreg, har, -⟩ := id hf
    have hst := advance_step (m := m) (by cases m; exact h₂; exact h₁)
    refine (admin_step hst fun hl => ?_).trans ?_
    · obtain ⟨_, _, _, _, e⟩ := locks_at hst hl ((congrArg σ.Q (advance_ctx ..)).trans hq)
      rw [hcur] at e; cases e
    · cases h : σ.st.L with
      | mk r a => rw [h] at hreg har; obtain rfl := List.isEmpty_iff.1 hreg; obtain rfl := List.isEmpty_iff.1 har; rfl
  obtain ⟨g, C, k, e, R, hi⟩ := facts_open (m := m) hf hq hcur hi
  obtain ⟨h₁, h₂, he, hleg, hend⟩ := prologue_requests siteCall_grounded.funs (wΘ_dd _) hi hr
  refine ⟨h₁, h₂, he, fun x hx => hleg x hx (((admin_run hr hlk).1 x (he ▸ List.mem_append_left _ hx)).trans hL), fun hne => ?_⟩
  obtain ⟨σ₁, hr₁, hr₂, hi'⟩ := hend hne
  obtain ⟨⟨hlt, -⟩, hloc, -, hin, hv⟩ := hi'.done (.move 12 2 16 8) (by decide)
  obtain ⟨-, -, -, -, -, -, hV, hreg, hreg'⟩ := hf
  have keep : ∀ {x}, x ∈ region (advance siteCall 0 (seeing siteCall σ) σ).2.st.S x → x ∈ region σ₁.st.S x := fun {x} hx => by
    show x ∈ footprint σ₁.st.S.P x
    rw [hi'.grown.region_eq (mem_footprint.1 hx).1]; exact hx
  exact ⟨σ₁, hr₁, hr₂, hin 8 (keep hreg'), (hv 2 (keep hreg) 8 (corr_src ..) (by decide)).trans hV⟩

/-- **The installation theorem, on a real entry** (B4.5.1–3; B4-O04): at the O6 of the site with the four modes, the premises of `site_installs` hold together, and on every
execution that goes on from it, whatever the choices, each request of the prologue is legal, up to the configuration where the operands
are installed; the local 8 then has the content of the source 2. -/
theorem siteCall_installs (m : Mach) {s : RunState (Ctl Θc Empty)} {h : List (Config (Ctl Θc Empty) × Act Θc Empty)}
    (hr : Run (Step siteCall (Ext.empty Θc) m) (.running (reach siteCall 75)) h s) : ∃ h₁ h₂, h = h₁ ++ h₂ ∧
      (∀ x ∈ h₁, ∀ q r, x.1.Q 0 = some q → request siteCall q = some r → ∃ d, r = .core d ∧ Legal 0 d x.1.st ∧ ¬ Fails 0 d x.1.st) ∧
      (h₂ ≠ [] → ∃ σ₁, Run (Step siteCall (Ext.empty Θc) m) (.running (reach siteCall 75)) h₁ (.running σ₁) ∧ Run (Step siteCall (Ext.empty Θc) m) (.running σ₁) h₂ s ∧
        σ₁.st.S.I 8 = .init ∧ σ₁.st.V 8 = some 5) := by
  obtain ⟨q, K, au, v, hq, hcur, hi⟩ := siteCall_called m
  rw [reach_succ siteCall 74] at hr ⊢
  refine facts_install siteCall_facts hq hcur hi hr fun x hx => ?_
  have hp : siteCall.Bars true true := by decide +kernel
  have h₀ : Run (Step siteCall (Ext.empty Θc) m) (.running siteCall.init) (trace siteCall siteCall.init (alone siteCall 75 siteCall.init)) (.running (reach siteCall (74 + 1))) :=
    runs_run (runs_play (by cases m <;> decide +kernel))
  rw [reach_succ siteCall 74] at h₀
  exact hp.unlocked (h₀.append hr) x (List.mem_append_right _ hx)

end Ern.Corpus.ControlFlow.Calls
