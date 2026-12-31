import Ern.Corpus.ControlFlowBarred
import Ern.Corpus.ControlFlowSequenced

/-!
# Control flow corpus: a launch that is interrupted, a construction that is cut, and a stop by another task (test module)

* `spreading`: an argument of a launch leaves the site after earlier effects (CF-T15; CF-T31; B7.7–8; B8.2.1);
* `private_states`: what the phases of a C5 make, which no other context sees (CF-T32, CF-T60; B7.5; B7.7–8);
* `cut_construction`: a global stop after a construction write and before the publication (B7.7–8, last row; B8.3);
* `tripping`: a `trap` of a task (B5-T14; B1-D01), and the terms that do not declare it (`trap_declared`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Severed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events

/-! ## An argument that leaves the site (CF-T15, CF-T31; B8.2.1) -/

/-- `take(x, t, e)`: three values. -/
def take : Func Θf Empty where
  name := 23
  sig := { params := [⟨.move, leaf⟩, ⟨.move, leaf⟩, ⟨.move, leaf⟩] }
  schema := { params := [10, 11, 12] }
  body := once (.write (.var 10) (datum 0))

/-- `x`, `y`, a temporary, the third value and the result. -/
def names : Names := [(1, .desig 0 0), (2, .desig 1 1), (3, .desig 2 2), (4, .desig 3 3)]

/-- The launch of `take(move x, ·, try g())`: the second argument is `made`, whose value is in the place that `o` designates; the third one leaves the site for the block 9. -/
def spreading (made : Plan Θf Empty) (o : Opd) : Launch Θf Empty where
  site := { fn := .code 23, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }, { param := 1, eval := made, opd := o, held := 23, taken := 24 }, { param := 2, eval := .exit { reason := .error, target := 9 } none, opd := .var 4, held := 26, taken := 27 }] }
  task := 22

/-- The launch, in a block that receives the error; then `x` and `y` are read. -/
def spread (made : Plan Θf Empty) (o : Opd) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (none, 0), (none, 0)]
  entryEnv := Roles.look names
  entry := series [once (.write (.var 1) (datum 5)), once (.write (.var 2) (datum 6)), .block 9 none ((spreading made o).sealed take.sig), once (.readV (.var 1)) (some 40), once (.readV (.var 2)) (some 41)]
  funs := [take]

/-- The second argument is a closure that takes `y`: its production moves `y` in the temporary. -/
def nested : Program Θf Empty := spread (once (.transfer (.var 2) (.var 3))) (.var 3)
/-- The second argument is `move y`, a direct value. -/
def direct : Program Θf Empty := spread .skip (.var 2)

theorem spread_sited : nested.Sited ∧ direct.Sited := by
  have ops : ∀ {S : Nat → Option Sig} {h : Head Θf Empty} {x : Option Nat}, Sited S (once h x) := .op .skip .skip
  have key : ∀ {made : Plan Θf Empty} {o : Opd}, (∀ S, Sited S made) → (spreading made o).Formed take.sig → Separate ((spreading made o).site.early take.sig) → (spread made o).Sited := fun {made o} h₁ h₂ h₃ => by
    refine ⟨series_sited fun p hp => ?_, fun g hg => by cases List.mem_singleton.1 hg; exact ops⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact ops | skip
    refine .block (.launched (congrArg (Option.map Func.sig) (resolves (P := spread made o) (F := take) rfl (by decide +kernel))) h₂ h₃ fun w hw => ?_)
    have hw : w ∈ (spreading made o).site.args := (List.mem_append.1 hw).resolve_right (by intro h; cases h)
    simp only [spreading, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact .skip
    · exact h₁ _
    · exact .exit
  exact ⟨key (fun _ => ops) (by decide) (by decide), key (fun _ => .skip) (by decide) (by decide)⟩

/-- **CF-T15, CF-T31** (B7.7–8; B8.2.1): `y` has been consumed by the production of the second argument before the third one leaves the site. The two reservations that are due are ended, the last one first, no context is created, and `x` still has its value; but the effect of the production stays: the read of `y` is refused, and so is the program. -/
theorem nested_refused (m : Mach) (N : Concert Θf Empty) (D : Roster → Dom Θf Empty) : ¬ SafeConcurrent N D (Ext.empty Θf) m nested :=
  refused (c := 0) (l := [(0, .did (.enter [] 4)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [6])), (0, .did (.derive 0 0 .observe)), (0, .did (.move 1 1 2 2)), (0, .did (.derive 2 2 .observe)), (0, .did (.release 5)), (0, .did (.release 4)), (0, .did (.read 0 0))]) (roamed [(0, 34, 0)] (by decide +kernel)) N D

/-- With a direct value the site has reserved `y` only: after the same withdrawals, the last one first, `x` and `y` have their values, and no context has been created. -/
theorem direct_runs (m : Mach) : Realized (reference _) direct m [(0, .did (.enter [] 4)), (0, .did (.write 0 0 [5])), (0, .did (.write 1 1 [6])), (0, .did (.derive 0 0 .observe)), (0, .did (.derive 1 1 .observe)), (0, .did (.release 5)), (0, .did (.release 4)), (0, .did (.read 0 0)), (0, .did (.read 1 1)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ (seenAt σ 40 = some (.data [5]) ∧ seenAt σ 41 = some (.data [6])) ∧ σ.st.S.C.length = 1 := by
  refine charted (init_of rfl fun _ => rfl) [(0, 36, 0)] ?_ ?_ <;> decide +kernel

/-- **A reservation that nothing ends** (CF-T31; B7.7): the script of an abandonment without its O3. The creator cannot write its own place again; with the O3, it can. A site makes no such script: its region ends what is due. -/
theorem forgotten_reservation : Scripts.Played [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .observe, .none)] (fun st => ¬ HasRight (st.S.view 0) .modify 0) ∧
    Scripts.Played [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .observe, .none), (0, .release 1, .none), (0, .write 0 0 [6], .none)] (fun st => st.V 0 = some 6) :=
  ⟨Scripts.played (by decide +kernel), Scripts.played (by decide +kernel)⟩

/-! ## Formation (CF-T38; B7.3–4) -/

theorem operands_seq {g : Sig} {C : Plan Θf Empty} (hC : ∃ p q, C = .seq p q) : ∀ l : List (Written Θf Empty), ∃ p q, Site.operands g l C = .seq p q
  | [] => hC
  | _ :: _ => ⟨_, _, rfl⟩

theorem admitting_seq {s : Site Θf Empty} {C : Plan Θf Empty} (hC : ∃ p q, C = .seq p q) : ∃ p q, s.admitting C = .seq p q := by
  unfold Site.admitting
  split
  · exact hC
  · exact ⟨_, _, rfl⟩

/-- **CF-T38, on the formation** (B7.3–4): the request that creates a context is formed in the plan of a launch only, where the preparation of the entry, with its declared shortage, comes before the boundary, and nothing but the protocol comes after it. The bare request of a hand-made plan, after which or before which a failure could be put, is not formed. The shortage in its place, with
the withdrawals and the effects that stay, is `batch_short`, beside the three successes of `batch_reduces`. -/
theorem launch_alone {S : Nat → Option Sig} {cl : Call} {x : Option Nat} : ¬ Sited S (.launch cl x : Plan Θf Empty) := fun h => by
  generalize e : (.launch cl x : Plan Θf Empty) = p at h
  cases h with
  | @site s g => obtain ⟨_, _, h⟩ := operands_seq (g := g) (admitting_seq (s := s) (C := s.beyond g) ⟨_, _, rfl⟩) s.args; exact nomatch e.trans h
  | @launch L g => obtain ⟨_, _, h⟩ := operands_seq (g := g) (admitting_seq (s := L.site) (C := L.beyond g) ⟨_, _, rfl⟩) L.site.args; exact nomatch e.trans h
  | _ => cases e

/-- **An operand that is missing** (B7.3; B4.4.1): the launch without its third operand is not formed; it is no request that the kernel could refuse. -/
theorem missing_operand : ¬ ({ site := { fn := .code 23, site := 1, args := [{ param := 0, opd := .var 1, held := 20, taken := 21 }, { param := 1, opd := .var 2, held := 23, taken := 24 }] }, task := 22 } : Launch Θf Empty).Formed take.sig ∧ (spreading .skip (.var 2)).Formed take.sig := by decide

/-! ## A creation, phase by phase (CF-T32, CF-T60; B7.5; B7.7–8) -/

/-- The initialization of the two sources, H and X, the places 1 and 0, and of their destinations, the places 2 and 3, at the start of the phase `i` of the creation that moves H then X. -/
def phaseOf (st : Shared) (i : Nat) : List InitSt := [1, 0, 2, 3].map (phaseState st.S 0 (UnitShape.at [Scripts.cell, Scripts.cell] st.S.P.length) (boards st.S [(1, 1, 0), (2, 0, 1)]) i).I

/-- **CF-T32, CF-T60** (B7.5; B7.7–8): before the first transfer the destinations exist and are empty; between the two transfers H is consumed and X is not; before the publication both are. These states are those of one operation: the history has the state before it, where both sources have their values and no context but the creator exists, and the state after it, where the created one lives and has both. A
signal is seen before this operation or after it (`cancelled_forwards`, `cancelled_late`), and a failure of it changes nothing: C5 has no recoverable outcome. -/
theorem private_states : Scripts.Played (Scripts.owning ++ [(0, .derive 0 0 .modify, .none)]) (fun st => (phaseOf st 0 = [.init, .init, .uninit, .uninit] ∧ phaseOf st 1 = [.moved, .init, .init, .uninit] ∧ phaseOf st 2 = [.moved, .moved, .init, .init]) ∧
      ([1, 0].map st.S.I = [.init, .init] ∧ st.S.P.length = 2 ∧ st.S.C.length = 1) ∧ Scripts.Sends 0 [] [Scripts.cell, Scripts.cell] [(1, 1, 0), (2, 0, 1)] st) ∧
    Scripts.Played (Scripts.owning ++ [(0, .derive 0 0 .modify, .none), (0, .launch [] [Scripts.cell, Scripts.cell] [(1, 1, 0), (2, 0, 1)], .none)]) (fun st => [1, 0, 2, 3].map st.S.I = [.moved, .moved, .init, .init] ∧ st.S.Live 1) :=
  ⟨Scripts.played (by decide +kernel), Scripts.played (by decide +kernel)⟩

section
open Ern.Corpus.ControlFlow.Scripted

/-- The history of a script whose last operation, `x`, is cut after `n` of its accesses. -/
def cutAt (l : List Act₁) (x : Act₁) (n : Nat) (i : Nat) : Option (Happening Θf) :=
  if i = l.length then some (.begun x.1 x.2.1 x.2.2 (stateAt l (origin [] blank) l.length) (effect x.1 x.2.1 x.2.2 (stateAt l (origin [] blank) l.length)) n) else historyAt l (origin [] blank) i

theorem cut_unfolding {l : List Act₁} {x : Act₁} {n : Nat} (h : Did l (Doable x)) : Unfolding (cutAt l x n) (stateAt l (origin [] blank)) := by
  have hU := went_unfolding (Θ := Θf) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h.1
  have hx : Doable x (stateAt l (origin [] blank) l.length) := h.2
  have late : ∀ {i}, l.length ≤ i → historyAt l (origin [] blank) i = none := fun hi => by unfold historyAt; rw [List.getElem?_eq_none hi]; rfl
  refine ⟨hU.kernel, hU.disjoint, fun i c d o st st' hi => ?_, fun i c d v st hi => ?_, fun i c d o st st' k hi => ?_, fun i hi => ?_, fun i ws st hi => ?_⟩
  all_goals unfold cutAt at hi; split at hi
  · cases hi
  · exact hU.done i c d o st st' hi
  · cases hi
  · exact hU.tried i c d v st hi
  · rename_i e
    subst e; cases hi
    refine ⟨rfl, stateAt_late (Nat.le_succ _), hx.2.1, ⟨_, hx.succ⟩, fun j hj => ?_⟩
    unfold cutAt; rw [ite_eq_right (Nat.ne_of_gt hj)]; exact late (Nat.le_of_lt hj)
  · obtain ⟨y, -, e⟩ := Option.map_eq_some_iff.1 hi
    unfold happening at e
    split at e <;> cases e
  · cases hi
  · exact hU.idle i hi
  · cases hi
  · exact hU.initial i ws st hi

/-- A value 5 to move, and its launch. -/
def moving₅ : List Act₁ := [(0, .bootEnter [] [Scripts.cell], .none), (0, .write 0 0 [5], .none)]
abbrev launched₅ : Act₁ := (0, .launch [] [Scripts.cell] [(0, 0, 0)], .none)

/-- **A stop after a construction write** (B7.7–8, last row; B8.3): the history ends in the middle of the C5. The birth of the destination, the read of the source and the write of 5 in the destination are events of the creator, and stay; there is neither `spawn` nor `start`, the public state is that before the operation, and no context but the creator exists. When the operation succeeds, the same
accesses come before its publication. -/
theorem cut_construction : Did moving₅ (Doable launched₅) ∧ Unfolding (cutAt moving₅ launched₅ 3) (stateAt moving₅ (origin [] blank)) ∧
    ((cutAt moving₅ launched₅ 3 2).map (reference Θf).events = some [(0, .begins 1), (0, .read 0 5), (0, .write 1 5)] ∧ (stateAt moving₅ (origin [] blank) 3).S.C.length = 1) ∧
    (historyAt (moving₅ ++ [launched₅]) (origin [] blank) 2).map (reference Θf).events = some [(0, .begins 1), (0, .read 0 5), (0, .write 1 5), (0, .loss), (0, .role (.spawn 1)), (1, .role (.start 1))] := by
  have h : Did moving₅ (Doable launched₅) := did (by decide +kernel)
  exact ⟨h, cut_unfolding h, by decide +kernel, by decide +kernel⟩

end

/-! ## A task that stops the program (B5-T14; B1-D01) -/

/-- `trip()`: a `trap`. -/
def trip : Func Θf Empty where
  name := 24
  sig := {}
  schema := {}
  body := .trap

/-- `rest()`: nothing. -/
def rest : Func Θf Empty := { trip with body := .skip }

/-- The entry launches `F` in a scope whose deferred action writes 1 in `out`; it awaits the task in this scope. -/
def tripping (F : Func Θf Empty) : Program Θf Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0)]
  entryEnv := Roles.look [(1, .desig 0 0)]
  entry := series [once (.write (.var 1) (datum 0)), .scope { id := 1, names := [22] } (series [.register { site := 1, region := { id := 2, region := true } } (once (.write (.var 1) (datum 1))), ({ site := { fn := .code 24, site := 2 }, task := 22 } : Launch Θf Empty).plan F.sig, once (.join (.var 22))]), once (.readV (.var 1)) (some 41)]
  funs := [F]

/-- The deferred actions that are still to do in the control of the entry. -/
def stillDue (σ : Config (Ctl Θf Empty)) : Nat := ((σ.Q 0).map fun q => (q.kont.map fun | .scope A => A.acts.length | _ => 0).sum).getD 0

/-- **B5-T14** (B1-D01; B5.9.3; B7.16–18, last row): the task stops the program while the entry awaits it, in a scope with a deferred action. The configuration is kept: the action is not done, the content of `out` is the first one, the entry is still in its scope, the task has not completed, and nothing happens any more. Which invocations and tasks have to permit such a stop is given by
`concurrent_stop`. -/
theorem task_trap (m : Mach) : ∃ h σ, Run (Step (tripping trip) (Ext.empty Θf) m) (.running (tripping trip).init) h (.running σ) ∧ stridesOf h = [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [0])), (0, .launch 1 [] []), (1, .did (.write 1 1 [0]))] ∧
    Step (tripping trip) (Ext.empty Θf) m σ (.trap 1) (.stopped σ) ∧ (stillDue σ = 1 ∧ σ.st.V 0 = some 0 ∧ standing σ = some (.entry, [1, 0], 0)) ∧ lifeOf σ.st.S 1 = some .live := by
  have H : Strolled (tripping trip) m [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [0])), (0, .launch 1 [] []), (1, .did (.write 1 1 [0]))] fun σ => OptP (σ.Q 1) (fun q => q.phase = .body ∧ (match q.cur with | .run .trap => true | _ => false) = true) False ∧ (stillDue σ = 1 ∧ σ.st.V 0 = some 0 ∧ standing σ = some (.entry, [1, 0], 0)) ∧ lifeOf σ.st.S 1 = some .live :=
    roamed [(0, 17, 0), (1, 6, 0)] (by decide +kernel)
  obtain ⟨h, σ, hr, hl, hq, h₁, h₂⟩ := H
  refine ⟨h, σ, hr, hl, ?_, h₁, h₂⟩
  cases e : σ.Q 1 with
  | none => rw [e] at hq; exact hq.elim
  | some q =>
    rw [e] at hq
    refine .trap e (by rw [hq.1]; trivial) ?_
    have := hq.2
    split at this
    · assumption
    · cases this

/-- A creation of a schedule, in its history. -/
theorem launched_in {h : List (Config (Ctl Θf Empty) × Act Θf Empty)} {c n : Nat} {ps : List Nat} {vs : List (Nat × Nat)} (hm : (c, .launch n ps vs) ∈ stridesOf h) : ∃ x ∈ h, x.2.ctx = c ∧ x.2.Launches ∧ x.1.st.S.C.length = n := by
  obtain ⟨⟨σ, a⟩, hx, e⟩ := List.mem_filterMap.1 hm
  refine ⟨_, hx, ?_⟩
  cases a with
  | op c' r o ls k =>
    cases r with
    | ext x => cases x
    | core d =>
      cases d with
      | launch => simp only [Option.some.injEq, Prod.mk.injEq, strideOf, Stride.launch.injEq] at e; exact ⟨e.1, trivial, e.2.1⟩
      | mutex op => cases op <;> cases e
      | _ => cases e
  | _ => cases e

/-- **A `trap` that a launcher does not declare** (B1-D01; B4.3; B5.9.3; B7.1): terms accept this program only if the contract of the task permits a `trap`, and if the entry, whose code is open and which has launched it, permits it too. So terms where one of the two is silent are refused, with any derivations. -/
theorem trap_declared {m : Mach} {N : Concert Θf Empty} {D : Roster → Dom Θf Empty} (hS : SafeConcurrent N D (Ext.empty Θf) m (tripping trip)) : ∃ ρ, Halting N ρ 1 ∧ ∃ L, (D ρ).stops L .trap := by
  obtain ⟨h, σ, hr, hl, hs, ⟨-, -, hst⟩, -⟩ := task_trap m
  obtain ⟨-, ρ, -, -, -, -, hρ, -, -, -, -, h₁, -, h₂⟩ := concurrent_stop hS hr hs
  refine ⟨ρ, h₁ (by decide), ?_⟩
  -- the creator of the context 1 is the entry
  obtain ⟨⟨σ₁, a⟩, hx, hc, hla, hn⟩ := launched_in (h := h) (c := 0) (n := 1) (ps := []) (vs := []) (by rw [hl]; decide)
  have hu : ∃ u, ρ 1 = some u ∧ u.creator = 0 := by
    obtain ⟨l₁, l₂, e⟩ := List.append_of_mem hx
    subst e
    obtain ⟨s₂, -, hr₂⟩ := hr.split
    cases hr₂ with
    | cons hst _ =>
      dsimp only at hc hla hn hst
      obtain ⟨q, hq⟩ : ∃ q, σ₁.Q a.ctx = some q := by
        cases hst with
        | tau h | op h | failed h | complete h | trap h | exhausted h => exact ⟨_, h⟩
      obtain ⟨hu, cl, x, hcur⟩ := launches_at hst hla hq
      cases hst with
      | @op d q₀ r o out hq₀ hreq _ _ =>
        cases hq.symm.trans hq₀
        cases r with
        | ext x => cases x
        | core r =>
          obtain ⟨t, ht, -⟩ := launch_request hu hcur hreq
          exact ⟨_, hn ▸ hρ 0 _ hx hc hla _ _ _ t.1 t.2 (hc ▸ hq) hcur ht, rfl⟩
      | _ => exact hla.elim
  obtain ⟨u, hu, h₀⟩ := hu
  have hp := (h₂ _ _ (.direct hu) (by decide)).entry h₀
  cases hq : σ.Q 0 with
  | none => rw [standing, hq] at hst; cases hst
  | some q =>
    obtain ⟨L, -, -, hL⟩ := hp q hq (by rw [standing, hq] at hst; have := congrArg (fun z => z.map (·.1)) hst; have : q.phase = .entry := Option.some.inj this; rw [this]; trivial)
    exact ⟨L, hL⟩

/-- The same entry with a task that ends: the action is done once, and the program is over after the last C7. -/
theorem task_rest (m : Mach) : Realized (reference _) (tripping rest) m [(0, .did (.enter [] 1)), (0, .did (.write 0 0 [0])), (0, .launch 1 [] []), (1, .did (.write 1 1 [0])), (1, .finish), (0, .join 1), (0, .did (.write 0 0 [1])), (0, .did (.read 0 0)), (0, .did .exit)] fun σ => standing σ = some (.completed, [0], 0) ∧ stillDue σ = 0 ∧ seenAt σ 41 = some (.data [1]) := by
  refine charted (init_of rfl fun _ => rfl) [(0, 17, 0), (1, 8, 0), (0, 14, 0)] ?_ ?_ <;> decide +kernel

end Ern.Corpus.ControlFlow.Severed
