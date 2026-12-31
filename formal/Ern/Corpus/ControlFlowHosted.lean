import Ern.Corpus.ControlFlowEnded

/-!
# Control flow corpus: an accepted entry with a status (test module)

`hosted trying`: the entry of a program delivers a status with a channel, and propagates to it the error of a call by `try` (B1.6; B5.3.1; B5.9.1; B5-T16):

* `hosted_accepted`: the program is accepted, on both machines: the delivery and the O7 of the entry are legal, and the status that remains in the base is autonomous and carries an alternative;
* `hosted_terminal`: its execution with an error ends by the record of the completion, and its last configuration is a normal terminal one, with the error in the base.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-- The conditions on a status in the place 3 of the base, evaluated (`Autonomous`), with the alternative that it carries. -/
def restful (st : Shared) : Bool := decide (st.S.flat.Usable 3) && (region st.S 3).all (fun l => decide (st.S.I l = .init)) &&
  (List.range st.S.P.length).all (fun r => !decide (partOf st.S.P r 3 ∨ OwnedIn st.S.P 3 r) || !decide (st.S.flat.Usable r) || decide (owed ⟨0, st⟩ (partAt st r) .exit ∧ st.S.D r = [] ∧ ∀ y ∈ st.S.A, y.active = true → y.holder ≠ .place r)) &&
  (List.range st.S.P.length).all (fun r => !decide (OwnedIn st.S.P 3 r) || !decide (st.S.flat.Usable r)) && decide (pair.locate st.S.P 3 1 = some 4 ∧ (st.V 4 = some 7 ∨ st.V 4 = some 2))

theorem restful_autonomous {st : Shared} (h : restful st = true) : Autonomous (Θ := Θk) st 3 ∧ ∃ x, status.Carries st x := by
  simp only [restful, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅, h₆⟩ := h
  refine ⟨⟨h₁, h₂, fun r hr hu => ?_, fun r hr hu => ?_⟩, ?_⟩
  · have := h₃ r (List.mem_range.2 (hr.elim (·.1) (·.lt)))
    rw [decide_eq_true hr, decide_eq_true hu, Bool.not_true, Bool.false_or, Bool.false_or, decide_eq_true_eq] at this
    refine ⟨fun c k => ?_, this.2.1, fun a y hy => this.2.2 y (List.mem_of_getElem? hy)⟩
    cases k <;> first | exact this.1 | exact trivial
  · have := h₄ r (List.mem_range.2 hr.lt)
    rw [decide_eq_true hr, decide_eq_true hu] at this; cases this
  · rcases h₆ with h₆ | h₆
    · exact ⟨.success, fun h hh => by cases hh; exact ⟨4, h₅, _, h₆, rfl⟩⟩
    · exact ⟨.failure, fun h hh => by cases hh; exact ⟨4, h₅, _, h₆, rfl⟩⟩

/-! ## The formation -/

/-- The call of the entry, in the storage that its own slot owns. -/
abbrev entryCall : Scrutinee Θk Empty := { asking 70 with storage := ⟨.lit (.desig 6 6), .lit (.desig 7 7), pair, [(70, 0), (71, 1), (72, 2)]⟩ }

/-- `try` in the entry returns by the edge of its propagation, to the place of the status. -/
theorem entry_try : tries TS entryCall [] 1 = entryCall.plan ((moves TS .failure 72 1).plan TS twoWay) .skip := rfl

theorem hosted_channeled : (hosted trying [ask]).Channeled := by
  intro t ht h hh
  cases ht; cases hh
  refine ⟨twoWay_formed, TS, _, rfl, rfl, rfl, .scope (.seq (aside_rends (by decide) trivial) (.seq ?_ (builds_rends _ _ _)))⟩
  rw [entry_try]
  exact scrutinee_rends (aside_rends (by decide) trivial) (.ret (moves_formed TS .failure 72 1) fun _ h => (nomatch h)) (.skip trivial)

theorem hosted_resolves : ∀ F ∈ (hosted trying [ask]).funs, (hosted trying [ask]).resolve F.name = some F := fun F hF => by
  have hf : ask.Formed := by decide +kernel
  rw [List.mem_singleton.1 hF]; exact resolves rfl hf

theorem hosted_sited : (hosted trying [ask]).Sited := by
  have h₁ : (hosted trying [ask]).sigs 41 = some ask.sig := congrArg (Option.map Func.sig) (hosted_resolves ask (.head _))
  refine ⟨.block (.scope (.seq (.op .skip .skip) (.seq ?_ builds_sited))), fun g hg => by rw [List.mem_singleton.1 hg]; exact .seq (.op builds_sited .skip) builds_sited⟩
  rw [entry_try]
  exact .scope (.seq (.site h₁ (by decide) (by decide) (silent_sited rfl)) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond moves_sited .skip))))

theorem hosted_init : InitContract (hosted trying [ask]) where
  disjoint := wΘ_dd _
  statics := by decide
  sources l := by
    refine ⟨fun h => absurd rfl h, fun h => absurd h ?_⟩
    rintro ⟨-, hl, hi, ho⟩
    have hlt : l < 6 := hl.lt
    match l, hlt with
    | 0, _ | 1, _ | 3, _ | 4, _ | 5, _ => exact absurd hi (by decide)
    | 2, _ => exact absurd ho (by decide)
  valid _ _ h := by cases h
  observed l := by
    show (if l = 2 then some 0 else none) ≠ none ↔ _
    constructor
    · intro h
      have hl : l = 2 := Decidable.byContradiction fun hn => h (ite_eq_right hn)
      subst hl; exact (by decide : ObservedLeaf Θk (SC.ofS3 (S3.init [((none, none, 0), false), ((none, none, 0), false), ((none, none, 0), true), ((none, none, 0), false), ((some 3, none, 0), false), ((some 3, none, 0), false)])) 2)
    · intro h
      have hl : l < 6 := h.2.1.lt
      by_cases e : l = 2
      · rw [ite_eq_left e]; nofun
      · exfalso
        have key : ∀ l < 6, l ≠ 2 → ¬ ObservedLeaf Θk (SC.ofS3 (S3.init [((none, none, 0), false), ((none, none, 0), false), ((none, none, 0), true), ((none, none, 0), false), ((some 3, none, 0), false), ((some 3, none, 0), false)])) l := by decide
        exact key l hl e h
  typed l v h := by
    have h : (if l = 2 then some 0 else none) = some v := h
    split at h <;> cases h
    exact (by decide : (0 : Nat) < 100)
  holders a q h := absurd h (init_no_holder _ a q)

theorem hosted_grounded : (hosted trying [ask]).Grounded := by
  have hle : (upTo 9 11).Le (hosted trying [ask]).scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨fun g hg => by rw [List.mem_singleton.1 hg]; decide, Plan.Inside.mono hle (show (hosted trying [ask]).entry.Inside (upTo 9 11) .none by decide), fun y v hv => LVal.Inside.mono hle ?_⟩
  have hv : (if y = 10 then some (LVal.desig 5 2) else if y = 7 then some (.desig 7 7) else none) = some v := hv
  split at hv
  · cases hv; exact ⟨by decide, by decide⟩
  · split at hv
    · cases hv; exact ⟨by decide, by decide⟩
    · cases hv

/-! ## The acceptance -/

/-- No outcome leaves a dependence to the caller (B4.7.2). -/
def hostedStated : Stated := { due := dueAt }

def hostedDeclared : Declared Θk where
  routes _ a p := routed (through [] a p)
  frees _ _ _ _ := [[]]
  entry := (routed fun o => if o ∈ [.var 70, .var 71, .var 72] then [.lit (.desig 7 7)] else [], fun _ => [[.lit (.desig 7 7)]])

def hostedTrial : Verdicts := trial (hosted trying [ask]) hostedDeclared (hosted trying [ask]).funs 40 hostedStated.more restful 3

theorem hosted_failed : hostedTrial.along [false] = true := by decide +kernel
theorem hosted_passed : hostedTrial.along [true] = true := by decide +kernel

/-- **An entry that propagates an error to its status is accepted** (B1.6; B1.7; B5.9.1), on both machines, whatever the device answers. -/
theorem hosted_accepted (m : Mach) : SafeAccepted (dom (pactsOf (hosted trying [ask]) m hostedDeclared) (watchEntry (hosted trying [ask]) hostedDeclared)) (Ext.empty Θk) m (hosted trying [ask]) :=
  accepted_of_trial (Verdicts.all_of (Verdicts.along_both (t := hostedTrial) [] hosted_passed hosted_failed)) hosted_init hosted_sited hosted_resolves (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by rw [List.mem_singleton.1 hF]; exact fun h hh => by cases hh; exact ⟨_, rfl, rfl, twoWay_formed, by decide, .seq (exchange_rends data_out (builds_rends _ _ _) trivial) (builds_rends _ _ _)⟩, hosted_channeled⟩
    ⟨fun _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩ (Stated.extra_of (fun _ _ _ _ _ _ _ _ h => nomatch h) dueAt_iff) (fun t ht st h => by cases ht; exact restful_autonomous h)

/-- **An error status is a normal end** (B5.9.1): the execution where the device fails returns to the base, records the completion, and ends in a normal terminal configuration, with an autonomous status that carries the error. -/
theorem hosted_terminal (m : Mach) : ∃ h σ, Run (Step (hosted trying [ask]) (Ext.empty Θk) m) (.running (hosted trying [ask]).init) h (.running σ) ∧ NormalTerminal σ ∧ Autonomous (Θ := Θk) σ.st 3 ∧ status.Carries σ.st .failure := by
  obtain ⟨h, σ, hr, -, hst, h₅, h₄, -⟩ := status_error m
  obtain ⟨q, hq, hq'⟩ := Option.map_eq_some_iff.1 hst
  have hp : q.phase = .completed := congrArg Prod.fst hq'
  obtain ⟨h₁, -, -, h₃⟩ := accepted_status (hosted_accepted m) rfl hr (accepted_unlaunched (hosted_accepted m) (fun _ => rfl) hr) hq (.inr hp)
  refine ⟨h, σ, hr, h₃ hp, h₁, fun c hc => ?_⟩
  cases hc
  exact ⟨4, h₅, 2, h₄, rfl⟩

end Ern.Corpus.ControlFlow.Scenes
