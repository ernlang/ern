import Ern.ControlFlow.Scope
import Ern.Corpus.ControlFlowBoot
import Ern.Corpus.ControlFlowForms

/-!
# Control flow corpus: activations and automatic units (test module)

Witnesses of B1.1.5 and B2.1–B2.3 (`specs/ERN_Control_Flow_Specification_v0.1.md`), and the shared setup of
the witnesses of scopes:

* `frame k p`: a program whose entry frame has `k` one-leaf places, the first one initialized before `p`;
  the control and the state at the start of `p` are reached by the machine from the initial configuration
  of the program (`frame_start`);
* a decidable reading of a history: its requests (`tags`) and the events of its activations (`events`);
* O3 keeps the passive content of a leaf and removes the authority; O13 removes the contents of the unit and
  of the storage that it owns, and no other (`release_keeps_content`, `free_drops_unit`);
* two turns of a loop whose body declares a unit (`two_turns`), and a designation of the unit of the first
  turn used in the second one, with its positive twin (`stale_designation`, `current_designation`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The programs of the scope witnesses -/

/-- An operation with neither failure nor alternative. -/
abbrev act (h : Head Θ₂ WX) (x : Option Nat := none) : Plan Θ₂ WX := .op h x .skip .skip

/-- The write of a scalar through a name. -/
abbrev put (d v : Nat) : Plan Θ₂ WX := act (.write (.var d) (.lit (.data [v])))

/-- The scalar `v` bound to `x`. -/
abbrev val (v x : Nat) : Plan Θ₂ WX := act (.value (some 1) (.data [v])) (some x)

/-- A program whose entry frame has the places 0 to `k - 1`, of one leaf each, designated by the names 0 to
`k - 1` through their root authorities. The place 0 is initialized before `p`: it is the local provider
of the automatic units (B2.1.4). -/
def frame (k : Nat) (p : Plan Θ₂ WX) : Program Θ₂ WX where
  statics := []
  initV := fun _ => none
  locals := List.replicate k (none, 0)
  entryEnv := fun n => if n < k then some (.desig n n) else none
  entry := .seq (put 0 1) p

/-- The prefix up to the start of `p`: O6, and the initialization of the provider. -/
def opening : List (Nat × Obs) := silent [0, 0, 0, 0]

/-- The configuration at the start of `p`. -/
def start (k : Nat) (p : Plan Θ₂ WX) : Config (Ctl Θ₂ WX) := from₀ (frame k p) opening

/-- Premises: the contracts of B1.6 hold for `frame`. -/
theorem frame_init (k : Nat) (p : Plan Θ₂ WX) : InitContract (frame k p) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt_zero _)⟩
  valid l v h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-- The start of `p` is reached by the machine from the initial configuration of the program, for the
numbers of places used below: the control runs `p` with no live activation, and the next identity is 0. -/
theorem frame_start (p : Plan Θ₂ WX) (m : Mach) : ∀ k ∈ [2, 3, 4, 5, 6],
    Runs (frame k p) m (frame k p).init opening ∧
      (start k p).Q 0 = some ⟨.entry, (frame k p).entryEnv, none, .run p, [], 0⟩ := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  have h : ∀ j ∈ [2, 3, 4, 5, 6], ∀ m, Runs (frame j .skip) m (frame j .skip).init opening := by
    intro j hj m; revert j; cases m <;> decide
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> cases m <;> exact ⟨h _ (by decide) _, rfl⟩

/-! ## The readings of a history -/

/-- A request, with its result for a read. -/
inductive Tag where
  | value | pure
  | read (p : Nat) (vs : List Nat)
  | write (p : Nat) (vs : List Nat)
  | endV (p : Nat)
  | derive (p : Nat)
  | release (a : Nat)
  | alloc (root : Nat)
  | free (root : Nat)
  | join (d : Nat)
  | split (a : Nat) (rs : List (List Nat))
  | transfer (src dst : Nat)
  | depend (q x : Nat)
  | install (x p : Nat)
  | pin (p : Nat)
  | unpin (o : Nat)
  | exit
  | other
deriving DecidableEq, Repr

/-- The reading of one element of a history. -/
def tagOf (p : Config (Ctl Θ₂ WX) × Act Θ₂ WX) : List Tag := match p.2 with
  | .op _ (.core d) o _ _ => match d, o with
    | .value _ _, _ => [.value]
    | .pure _ _, _ => [.pure]
    | .readV _ q, .content vs => [.read q vs]
    | .write _ q vs, _ => [.write q vs]
    | .endV q, _ => [.endV q]
    | .derive _ q _, _ => [.derive q]
    | .release a, _ => [.release a]
    | .alloc _ _ _, _ => [.alloc p.1.st.S.P.length]
    | .free q _, _ => [.free q]
    | .join d, _ => [.join d]
    | .split a _ rs, _ => [.split a rs]
    | .transfer _ src _ dst, _ => [.transfer src dst]
    | .depend _ q x, _ => [.depend q x]
    | .install x _ p, _ => [.install x p]
    | .pin _ p, _ => [.pin p]
    | .unpin _ _ o, _ => [.unpin o]
    | .bootExit, _ => [.exit]
    | _, _ => [.other]
  | .op _ _ _ _ _ => [.other]
  | _ => []

/-- The requests performed along a history, in order. The scalar computations are left out. -/
def tags (h : List (Config (Ctl Θ₂ WX) × Act Θ₂ WX)) : List Tag :=
  (h.flatMap tagOf).filter fun t => t ≠ .value ∧ t ≠ .pure

/-- An event of an activation, with the static identities and the root of the unit. -/
inductive EvTag where
  | enter (i d : Nat)
  | create (i root : Nat)
  | enroll (i site : Nat)
  | close (i : Nat)
  | start (i site : Nat)
  | finish (i site : Nat)
  | free (i root : Nat)
  | retire (i : Nat)
deriving DecidableEq, Repr

/-- The reading of an event. -/
def evTag : Ev Θ₂ WX → EvTag
  | .enter i d => .enter i d.id
  | .create i u => .create i u.root
  | .enroll i a => .enroll i a.decl.site
  | .close i _ => .close i
  | .start i a => .start i a.decl.site
  | .finish i a => .finish i a.decl.site
  | .free i u => .free i u.root
  | .retire i => .retire i

/-- The events of context 0 along a history, in order. -/
def events (h : List (Config (Ctl Θ₂ WX) × Act Θ₂ WX)) : List EvTag := (trail 0 h).map evTag

/-- The schedule of context 0 alone from the start of `p`, with at most `n` transitions. -/
def path (k : Nat) (p : Plan Θ₂ WX) (n : Nat) (os : List Obs) : List (Nat × Obs) :=
  solo (frame k p) 0 n (start k p) os

/-- The history of a schedule from the start of `p`. -/
abbrev hist (k : Nat) (p : Plan Θ₂ WX) (ts : List (Nat × Obs)) :
    List (Config (Ctl Θ₂ WX) × Act Θ₂ WX) := trace (frame k p) (start k p) ts

/-- The configuration after a schedule from the start of `p`. -/
abbrev reached (k : Nat) (p : Plan Θ₂ WX) (ts : List (Nat × Obs)) : Config (Ctl Θ₂ WX) :=
  after (frame k p) (start k p) ts

/-- The pending request of context 0 is `d`. -/
def Heads (P : Program Θ₂ WX) (σ : Config (Ctl Θ₂ WX)) (d : Demand Θ₂) : Prop :=
  (σ.Q 0).bind (request P) = some (.core d)

/-- A pending request without its kernel precondition is rejected (B1.2). -/
theorem reject_of {P : Program Θ₂ WX} {σ : Config (Ctl Θ₂ WX)} {d : Demand Θ₂} (h : Heads P σ d)
    (hn : ¬ KPre 0 d σ.st) : Pending P wExt σ 0 .reject := by
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 h
  exact ⟨q, _, hq, hr, fun hl => hn hl.1⟩

/-- Premises of the theorems on every prefix: the start of `p` satisfies the invariants of the boot (B1.6),
so its controls are those of the live contexts and its state satisfies `KInvCA`. -/
theorem start_inv (k : Nat) (hk : k ∈ [2, 3, 4, 5, 6]) (p : Plan Θ₂ WX) (m : Mach) :
    ControlLive (start k p) ∧ KInvCA (start k p).st.S := by
  have h := run_bootInv (frame_init k p) (wExt_lawful m) wExt_keepsBoot
    (runs_run (frame_start p m k hk).1) _ (.inl rfl)
  exact ⟨h.live, h.kernel⟩

/-! ## Ends and contents (B1.1.5, B2.1.5) -/

/-- O3 on the authority 1, which the leaf `h` (place 2) stores: the authority ends, and the passive content
of the leaf is kept with every other content; the content invariant holds before and after (B1.1.5). -/
theorem release_keeps_content :
    Succ 0 (.release 1 : Demand Θ₁) st8 .none (.normal, none) (effect 0 (.release 1 : Demand Θ₁) .none st8) ∧
    HeldBy s8 1 2 ∧ ¬ HeldBy (effect 0 (.release 1 : Demand Θ₁) .none st8).S 1 2 ∧
    ¬ (effect 0 (.release 1 : Demand Θ₁) .none st8).S.flat.Active 1 ∧
    (effect 0 (.release 1 : Demand Θ₁) .none st8).V = v8 ∧ v8 2 = some 51 ∧
    ContentInv Θ₁ st8 ∧ ContentInv Θ₁ (effect 0 (.release 1 : Demand Θ₁) .none st8) := by
  have hl : Legal 0 (.release 1 : Demand Θ₁) st8 := legal_of_check rfl (by decide)
  have hs : Succ 0 (.release 1 : Demand Θ₁) st8 .none (.normal, none)
      (effect 0 (.release 1 : Demand Θ₁) .none st8) :=
    ⟨rfl, hl.2, ((kout_agrees (r := (.release 1 : Demand Θ₁)) (o := .none) rfl trivial).1 hl.1 id _).2 rfl,
      rfl, rfl, rfl⟩
  have hk : KInvCA (effect 0 (.release 1 : Demand Θ₁) .none st8).S :=
    lrun_kInvCA (Θ := Θ₁) (wΘ_dd _) (succ_trace hs).restricted.run setup_kInv
  exact ⟨hs, by decide, by decide, by decide, rfl, rfl, setup_content.1,
    contentInv_of_check hk (fun _ hl => v8_none (Nat.le_trans (by decide) hl)) (by decide) (by decide)⟩

/-- The place 6, of one leaf, owned by the place 5 (O14), then written (O10): the unit of root 5 owns
storage. -/
def nested : SC := (s8.set (allocEff (s8.view 0) 5 [(none, 0)])).set
  (write3Eff ((s8.set (allocEff (s8.view 0) 5 [(none, 0)])).view 0) [6])

/-- The shared components with this storage and its content. -/
def stNested : Shared := ⟨nested, fun l => if l = 6 then some 4 else v8 l, ⟨[], []⟩⟩

/-- O13 on the unit of root 5: its content and the one of the storage that it owns are removed with their
places; every other content is kept, that of the owner `x` included (B2.1.5, B1.1.5). -/
theorem free_drops_unit :
    Succ 0 (.free 5 6 : Demand Θ₁) stNested .none (.normal, none)
      (effect 0 (.free 5 6 : Demand Θ₁) .none stNested) ∧
    (stNested.V 5 = some 9 ∧ stNested.V 6 = some 4) ∧
    (∀ l ∈ [5, 6], (effect 0 (.free 5 6 : Demand Θ₁) .none stNested).V l = none ∧
      (effect 0 (.free 5 6 : Demand Θ₁) .none stNested).S.dead l = true) ∧
    (∀ l ∈ [0, 1, 2, 3, 4], (effect 0 (.free 5 6 : Demand Θ₁) .none stNested).V l = stNested.V l ∧
      (effect 0 (.free 5 6 : Demand Θ₁) .none stNested).S.dead l = false) := by
  have hl : Legal 0 (.free 5 6 : Demand Θ₁) stNested := legal_of_check rfl (by decide)
  exact ⟨⟨rfl, hl.2, ((kout_agrees (r := (.free 5 6 : Demand Θ₁)) (o := .none) rfl trivial).1 hl.1 id _).2
      rfl, rfl, rfl, rfl⟩,
    by decide, by decide, by decide⟩

/-! ## The declared failure of an automatic O14 (B2.1.4; `IF-02`) -/

/-- The contracts of `st8` whose providers satisfy no shape. -/
abbrev noRoom : Contracts := capΘ [4] fun _ _ _ => False

/-- An O14 on `st8`, for the provider `y` and the owner `x`, with one leaf (B2.1.4). -/
abbrev allocLeaf (Θ : Contracts) : Demand Θ := .alloc 3 1 [(none, 0)]

/-- With an exhausted provider, the O14 is legal and enabled and admits its observation, and it has the class
`fail` and no success: the premise `¬ Fails` of `Iface.IF02` cannot be dropped on this domain, and a
variant of `IF-02` (B1.1.6) without this premise would not hold here. The state is unchanged (S1 §71). With an
available provider the same O14 has the class `ok` and succeeds. -/
theorem failed_alloc (m : Mach) :
    ((coreIface noRoom).HasClass 0 (allocLeaf _) st8 .fail ∧ Adm m (allocLeaf noRoom) st8 .none ∧
      (∀ o w st', ¬ (coreIface noRoom).Succ 0 (allocLeaf _) st8 o w st') ∧
      ∀ st', (coreIface noRoom).FailTo 0 (allocLeaf _) st8 st' → st' = st8) ∧
    ((coreIface Θ₁).HasClass 0 (allocLeaf _) st8 .ok ∧ Adm m (allocLeaf Θ₁) st8 .none ∧
      Succ 0 (allocLeaf Θ₁) st8 .none (.normal, some (.desig 7 6)) (effect 0 (allocLeaf Θ₁) .none st8)) := by
  have hl : Legal 0 (allocLeaf noRoom) st8 := legal_of_check rfl (by decide)
  have hl' : Legal 0 (allocLeaf Θ₁) st8 := legal_of_check rfl (by decide)
  have hf : Fails 0 (allocLeaf noRoom) st8 := id
  exact ⟨⟨⟨hl, trivial, hf⟩, ⟨rfl, trivial⟩, fun o w st' ⟨_, h, _⟩ => (kout_ok h.1 h.2.2.1).2.2.1 hf,
    fun st' h => h.2.2⟩, ⟨hl', trivial, fun h => h trivial⟩, ⟨rfl, trivial⟩, rfl, hl'.2,
    ((kout_agrees (r := allocLeaf Θ₁) (o := .none) rfl trivial).1 hl'.1 (fun h => h trivial) _).2 rfl,
    rfl, rfl, rfl⟩

/-! ## Two turns of a loop (B2.1.3–4, B2.2.2) -/

/-- The declaration of a scope with one unit of one leaf, owned by the place 1 and named `x`. -/
def oneLeaf (id : Nat) (x : Nat) (ends : List ((Option Way × Pos) × EndOp) := []) : ScopeDecl :=
  { id := id, unit := some ⟨.var 0, .var 1, [(none, 0)], [(x, 0)]⟩, names := [x], ends := ends }

/-- Two turns of a loop: the body declares a unit under the name 5 and returns its designation under the
name 30. In the second turn the body reads through the name `x`. -/
def turns (x : Nat) : Plan Θ₂ WX :=
  .seq (val 0 20) <| .block 9 none <| .loop <|
    .seq (.block 3 (some 30) <| .scope (oneLeaf 0 5) <|
      .seq (put 5 7) <| .seq (.cond (.var 20) (act (.readV (.var x))) .skip) (.exit 3 (some (.var 5)))) <|
    .seq (.cond (.var 20) (.exit 9 none) .skip) (val 1 20)

/-- The schedule of the two turns, when the second one reads its own unit. -/
def twoTurns : List (Nat × Obs) := path 2 (turns 5) 60 [.none, .none, .none, .none, .none, .none,
  .none, .content [7], .none, .none]

/-- Two turns, one declaration: two activations 0 and 1, two units of roots 2 and 3, each created and freed
in its own turn; the unit of the first turn is dead when the second one is created, with its designation
still bound to the name 30 (B2.2.2). Both machines. -/
theorem two_turns :
    (∀ m, Runs (frame 2 (turns 5)) m (start 2 (turns 5)) twoTurns) ∧
    events (hist 2 (turns 5) twoTurns) = [.enter 0 0, .create 0 2, .close 0, .free 0 2, .retire 0,
      .enter 1 0, .create 1 3, .close 1, .free 1 3, .retire 1] ∧
    tags (hist 2 (turns 5) twoTurns) = [.alloc 2, .write 2 [7], .free 2,
      .alloc 3, .write 3 [7], .read 3 [7], .free 3, .exit] := by
  refine ⟨fun m => ?_, by decide, by decide⟩
  cases m <;> decide

/-- The schedule up to the read of the second turn. -/
def toRead (x : Nat) : List (Nat × Obs) :=
  path 2 (turns x) 60 [.none, .none, .none, .none, .none, .none, .none]

/-- The body of the second turn reads through the designation kept from the first one: the request
designates the dead unit 2 and not the current unit 3, and it is rejected and pending. The first
condition of O9 fails, the use of a usable place; nothing revives the former unit (B2.2.2; S1 §66.1).
The path up to the request is that of the twin. -/
theorem stale_designation :
    (∀ m, Runs (frame 2 (turns 30)) m (start 2 (turns 30)) (toRead 30)) ∧
    events (hist 2 (turns 30) (toRead 30)) = [.enter 0 0, .create 0 2, .close 0, .free 0 2, .retire 0,
      .enter 1 0, .create 1 3] ∧
    Heads (frame 2 (turns 30)) (reached 2 (turns 30) (toRead 30)) (.readV 2 2) ∧
    (reached 2 (turns 30) (toRead 30)).st.S.dead 2 = true ∧
    ¬ LeafOfUsable ((reached 2 (turns 30) (toRead 30)).st.S.view 0) 2 ∧
    ¬ partOf (reached 2 (turns 30) (toRead 30)).st.S.P 2 3 ∧
    Pending (frame 2 (turns 30)) wExt (reached 2 (turns 30) (toRead 30)) 0 .reject := by
  have hu : ¬ LeafOfUsable ((reached 2 (turns 30) (toRead 30)).st.S.view 0) 2 := by decide
  have hh : Heads (frame 2 (turns 30)) (reached 2 (turns 30) (toRead 30)) (.readV 2 2) := by
    unfold Heads; rfl
  exact ⟨fun m => by cases m <;> decide, by decide, hh, by decide, hu, by decide,
    reject_of hh fun h => hu (h.usable 2 (by decide))⟩

/-- The twin reads through the designation of its own turn: the request designates the unit 3, it is legal,
and its value is the one written in this turn. `two_turns` completes this path. -/
theorem current_designation :
    (∀ m, Runs (frame 2 (turns 5)) m (start 2 (turns 5)) (toRead 5 ++ [(0, .content [7])])) ∧
    events (hist 2 (turns 5) (toRead 5)) = events (hist 2 (turns 30) (toRead 30)) ∧
    Heads (frame 2 (turns 5)) (reached 2 (turns 5) (toRead 5)) (.readV 3 3) ∧
    Legal 0 (.readV 3 3 : Demand Θ₂) (reached 2 (turns 5) (toRead 5)).st := by
  refine ⟨fun m => ?_, by decide, by unfold Heads; rfl, legal_of_check rfl (by decide)⟩
  cases m <;> decide

/-- The general theorems apply to this path, with their premises proved: the identities 0 and 1 are
consecutive, and the removed one has no later event. -/
theorem two_turns_fresh : ((trail 0 (hist 2 (turns 5) twoTurns)).filterMap Ev.entered?).Nodup := by
  obtain ⟨hl, -⟩ := start_inv 2 (by decide) (turns 5) .typed
  exact (activations_fresh (h₁ := []) (wExt_lawful .typed) (runs_run (two_turns.1 .typed)) hl
    (frame_start (turns 5) .typed 2 (by decide)).2 (Phase.User.begun trivial) rfl).2.1

end Ern.Corpus.ControlFlow
