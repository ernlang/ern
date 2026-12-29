import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: the receiver of a terminator (test module)

The contrasts on T1 (B5.6.4; B6.8.3), for a value whose duty is due while it contains 99, and whose protocol declares the O10 of 0 as its discharge:

* `returned_accepted`: `shut` discharges the duty, or gives the value back in the charge of its error, with its duty; the program is accepted, against a contract whose bound declares this duty for the error only, and the client discharges it;
* `forget_abandons`: a terminator that overwrites the value by another O10. The kernel accepts the whole execution (`forget_passes`), and no bound makes it relinquish its receiver: a mutation is no discharge;
* `spill_misplaces`: a terminator that leaves the value of a failure in a place that it is given to modify: refused, even declared (`spill_passes`);
* `handed_accepted`: an ordinary `move` that does the same transmission, against a contract whose bound declares it: accepted.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## Discharge, or restitution in the charge -/

/-- `shut(end self, io)`: discharges the duty, or gives the value back with the error. -/
def shut : FuncK where
  name := 52
  sig := { params := [⟨.move, leaf⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay, endSelf := true }
  schema := { params := [10, 12], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 12 (datum 0) ((moves (slotAt 2 2) .failure 10 1).plan (slotAt 2 2) twoWay)) (.seq (once (.write (.var 10) (datum 0))) ((builds (slotAt 2 2) .success 1 0).plan (slotAt 2 2) twoWay))

def shutting (d : Option Taken) : SiteK := { fn := 52, site := 4, args := [{ param := 0, opd := .var 3, held := 58, taken := 59 }, { param := 1, opd := .var 2, held := 60, taken := 61 }], dest := d }

/-- The place 3 has a duty; the error of `shut` brings the value back, and the client puts it in the place 4 and drops it. -/
def returning : Program Θk Empty := scene [leaf, leaf] [shut, drop] (.seq (once (.write (.var 3) (datum 99)))
  (matching T (fallibleCall 70 70 shutting shut.sig) (.seq (once (.transfer (.var 72) (.var 4))) (dropping 4 64)) .skip))

/-- The execution with an error: the value goes back to the caller in the charge, then to the place 4, and `drop` discharges its duty. -/
theorem returned_error (m : Mach) : Walked (returning) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .open 3, .derive 3 3 .observe, .derive 2 2 .observe, .release 6, .derive 3 3 .modify, .derive 5 5 .modify,
      .enter [8, 7, 9] 5, .write 10 8 [0], .move 8 3 11 9, .swap 2 false, .move 11 9 12 12, .write 12 11 [2], .move 12 10 9 5, .exit, .read 5 6, .move 5 7 4 4, .derive 4 4 .observe, .release 13, .derive 4 4 .modify, .enter [14] 2,
      .write 15 13 [0], .move 14 4 16 14, .write 16 14 [0], .exit, .free 5, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 107 [false] ?_
  decide +kernel

/-- The execution with a success: the duty is discharged by the callee. -/
theorem returned_success (m : Mach) : Walked (returning) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .open 3, .derive 3 3 .observe, .derive 2 2 .observe, .release 6, .derive 3 3 .modify, .derive 5 5 .modify,
      .enter [8, 7, 9] 5, .write 10 8 [0], .move 8 3 11 9, .swap 2 true, .write 11 9 [0], .write 12 12 [1], .write 12 11 [7], .move 12 10 9 5, .exit, .read 5 6, .free 5, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 81 [true] ?_
  decide +kernel

/-- The bound of the error: the destination, whose payload is its third element, can have the duty. -/
def restores (i : Reply) (t : Entering) : Limit := fun s x => decide (i = .failure) && match s, x, t.dest with
  | .place D, .duty q, some d => decide (D = d.2 ∧ (q = D ∨ q = D + 2))
  | _, _, _ => false

def returningStated : Stated Θk where
  due := dueAt
  endings f := if f = 52 then some ⟨emptied, fun i _ t _ => restores i t⟩ else if f = 45 then some ⟨emptied, fun _ _ _ _ _ _ => false⟩ else none

theorem returningStated_ends (f : Nat) : ∀ e ∈ returningStated.endings f, ∀ (x : Rec Θk Empty) q q', e.dis x.bare q = true → ¬ Owing Θk x.post q → ¬ x.Bears q q' := by
  intro e he
  have he : (if f = 52 then some (⟨emptied, fun i _ t _ => restores i t⟩ : Closing Θk) else if f = 45 then some ⟨emptied, fun _ _ _ _ _ _ => false⟩ else none) = some e := he
  split at he
  · cases he; exact emptied_ends
  · split at he
    · cases he; exact emptied_ends
    · cases he

theorem shut_channeled : shut.Channeled twoWay pair := ⟨rfl, rfl, twoWay_formed, by decide, .seq (exchange_rends data_out (moves_rends _ _ _) trivial) (.seq (aside_rends (by decide) trivial) (builds_rends _ _ _))⟩

theorem returning_formed : ∀ F ∈ returning.funs, F.Formed := by decide +kernel

theorem returning_resolves : ∀ F ∈ returning.funs, returning.resolve F.name = some F := fun F hF => by
  have hf := returning_formed F hF
  simp only [returning, scene, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> exact resolves rfl hf

theorem returning_sited : returning.Sited := by
  have hs : ∀ F ∈ returning.funs, returning.sigs F.name = some F.sig := fun F hF => congrArg (Option.map Func.sig) (returning_resolves F hF)
  have h₁ := hs shut (.head _)
  have h₂ := hs drop (.tail _ (.head _))
  refine ⟨.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (matches_sited (.site h₁ (by decide) (by decide) (silent_sited rfl)) (.seq (.op .skip .skip) (.site h₂ (by decide) (by decide) (silent_sited rfl))) .skip))), fun g hg => ?_⟩
  simp only [returning, scene, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl
  · exact .seq (.op moves_sited .skip) (.seq (.op .skip .skip) builds_sited)
  · exact .op .skip .skip

def returningDeclared : Declared Θk := (slotted (fun _ => []) (partsAt 70)).with returningStated

def returningTrial : Verdicts := trial returning returningDeclared returning.funs 40 returningStated.more (fun _ => false) 3

theorem returning_failed : returningTrial.along [false] = true := by decide +kernel
theorem returning_passed : returningTrial.along [true] = true := by decide +kernel

/-- **A terminator that can give its receiver back is accepted** (B5.6.4: "A terminator need not be infallible"), on both machines: on the success the duty is discharged by the protocol; on the error the value is in the charge, with its duty, and the client disposes of it. -/
theorem returned_accepted (m : Mach) : SafeAccepted (dom (pactsOf returning m returningDeclared) (watchEntry returning returningDeclared)) (Ext.empty Θk) m returning :=
  accepted_of_trial (Verdicts.all_of (Verdicts.along_both (t := returningTrial) [] returning_passed returning_failed)) (init_of rfl fun _ => rfl) returning_sited returning_resolves (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by
      simp only [returning, scene, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl
      · exact fun h hh => by cases hh; exact ⟨_, shut_channeled⟩
      · exact fun h hh => (nomatch hh), nofun⟩
    (Declared.with_uniform slotted_uniform) (fun F t st i h st' hm => Stated.extra dueAt_iff returningStated_ends F t st i h st' hm) nofun

/-! ## A mutation is no discharge -/

/-- `forget(end self)`: writes 5 over the value. -/
def forget : FuncK where
  name := 53
  sig := { params := [⟨.move, leaf⟩], endSelf := true }
  schema := { params := [10] }
  body := once (.write (.var 10) (datum 5))

def forgetting : Program Θk Empty := scene [leaf] [forget] (.seq (once (.write (.var 3) (datum 99))) (({ fn := 53, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }] } : SiteK).plan forget.sig))

/-- The kernel accepts the whole execution of a caller of `forget`: after the O10 of 5 no end is refused. -/
theorem forget_passes (m : Mach) : Walked (forgetting) m [.enter [] 4, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .release 4, .derive 3 3 .modify, .enter [5] 2, .write 6 4 [0], .move 5 3 7 5, .write 7 5 [5], .exit,
      .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 38 [] ?_
  decide +kernel

/-! ## A residue elsewhere than in the charge -/

/-- `spill(end self, mut y, io)`: on a failure, the value goes to `y`. -/
def spill : FuncK where
  name := 54
  sig := { params := [⟨.move, leaf⟩, ⟨.modify, leaf⟩, ⟨.observe, leaf⟩], result := some pair, channel := some twoWay, endSelf := true }
  schema := { params := [10, 12, 13], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 13 (datum 0) (.seq (once (.transfer (.var 10) (.var 12))) ((builds (slotAt 2 2) .failure 5 1).plan (slotAt 2 2) twoWay))) (.seq (once (.write (.var 10) (datum 0))) ((builds (slotAt 2 2) .success 1 0).plan (slotAt 2 2) twoWay))

def spilling : Program Θk Empty := scene [leaf, leaf, pair] [spill, drop] (steps [once (.write (.var 3) (datum 99)),
  ({ fn := 54, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }, { param := 1, opd := .var 4, held := 52, taken := 53 }, { param := 2, opd := .var 2, held := 54, taken := 55 }], dest := some ⟨.var 5, 56⟩ } : SiteK).plan spill.sig, dropping 4 64])

/-- The kernel accepts the whole execution of a caller of `spill`: after the failure the value is in the place 4, and the caller discharges it. -/
theorem spill_passes (m : Mach) : Walked (spilling) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .derive 4 4 .observe, .derive 2 2 .observe, .release 6, .release 7, .derive 3 3 .modify,
      .derive 4 4 .modify, .derive 5 5 .modify, .enter [9, 10, 8, 11] 5, .write 12 8 [0], .move 9 3 13 9, .swap 2 false, .move 13 9 10 4, .write 14 12 [5], .write 14 11 [2], .move 14 10 11 5, .exit, .derive 4 4 .observe, .release 15,
      .derive 4 4 .modify, .enter [16] 2, .write 17 13 [0], .move 16 4 18 14, .write 18 14 [0], .exit, .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 108 [false] ?_
  decide +kernel

/-! ## The refusals, on every return -/

/-- The state of the entry before the call, after `n` transitions. -/
def beforeCall (P : Program Θk Empty) (n : Nat) : Shared := (after P P.init (Paths.schedule P n [] P.init)).st

/-- **Each return of `F` from the state `st` violates T1**, for the duties of these contracts, on the actual operations of the activation, whatever the bound of the outcome is, if the outcome is among `is` (B5.6.4). -/
theorem never_relinquishes {P : Program Θk Empty} {Δ : Declared Θk} {tbl : List FuncK} {N k : Nat} {more : More [2] (fun _ _ _ => True) owed} {F : FuncK} {t : Entering} {p : Nat} {st : Shared} {is : List Reply} {m : Mach} (htbl : ∀ F ∈ tbl, P.resolve F.name = some F) (hr : Δ.Uniform)
    (hm : ∀ F t st i h st', more F t st i (h.map .bare) st' = true → Extra Δ F t st i h st')
    (h : (force st fun st => acting Δ tbl N (call Δ tbl N more k) F t st fun i h st' => .leaf (!decide (i ∈ is) || violating dueAt emptied F.sig t p st i h st')).all = true) :
    Act P m Δ (inl P m Δ k) F t st fun i h st' => i ∈ is → ∀ A : Allowance, ¬ Relinquished (fun x q => emptied x.bare q = true) A F.sig t p st i h st' := by
  rw [Force.eq] at h
  refine acting_act (known_resolved htbl) (call_sound htbl hr.1 hm k _ (hr.1 _ _ _)) (fun i h st' hh hi A => ?_) h
  rw [Verdicts.all_leaf, decide_eq_true hi, Bool.not_true, Bool.false_or] at hh
  exact violating_refutes dueAt emptied dueAt_iff (fun _ _ => Iff.rfl) emptied_ends hh A

def plainDeclared : Declared Θk := slotted fun _ => []

theorem forget_resolves : ∀ F ∈ forgetting.funs, forgetting.resolve F.name = some F := fun F hF => by
  have hf : forget.Formed := by decide +kernel
  rw [List.mem_singleton.1 hF]; exact resolves rfl hf

theorem spill_resolves : ∀ F ∈ spilling.funs, spilling.resolve F.name = some F := fun F hF => by
  have hf : ∀ F ∈ spilling.funs, F.Formed := by decide +kernel
  have hf := hf F hF
  simp only [spilling, scene, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> exact resolves rfl hf

/-- T1, B5.6.4, "Mutation is not proof of discharge": for `forget`, no return relinquishes the receiver: its duty has no course after the O10 of 5. -/
theorem forget_abandons (m : Mach) : Act forgetting m plainDeclared (inl forgetting m plainDeclared 1) forget ⟨[(0, .desig 5 3)], [], none⟩ (beforeCall forgetting 23) fun i h st' =>
    i ∈ [Reply.returned] → ∀ A : Allowance, ¬ Relinquished (fun x q => emptied x.bare q = true) A forget.sig ⟨[(0, .desig 5 3)], [], none⟩ 3 (beforeCall forgetting 23) i h st' :=
  never_relinquishes (tbl := forgetting.funs) (N := 40) (more := fun F _ _ _ _ _ => !F.sig.endSelf) forget_resolves slotted_uniform (fun F t st i h st' hm => ⟨nofun, fun hs => by rw [hs] at hm; cases hm⟩) (by decide +kernel)

/-- The operands of the call of `spill`. -/
abbrev spilled : Entering := ⟨[(0, .desig 9 3), (1, .desig 10 4), (2, .desig 8 2)], [], some (11, 5)⟩

/-- T1, B5.6.4, "A residual resource returned on failure travels in the error charge": for `spill`, no return with the error relinquishes the receiver: the value is in the place 4 of the caller, and no bound makes this place a part of the charge. -/
theorem spill_misplaces (m : Mach) : Act spilling m plainDeclared (inl spilling m plainDeclared 1) spill spilled (beforeCall spilling 43) fun i h st' =>
    i ∈ [Reply.failure] → ∀ A : Allowance, ¬ Relinquished (fun x q => emptied x.bare q = true) A spill.sig spilled 3 (beforeCall spilling 43) i h st' :=
  never_relinquishes (tbl := spilling.funs) (N := 40) (more := fun F _ _ _ _ _ => !F.sig.endSelf) spill_resolves slotted_uniform (fun F t st i h st' hm => ⟨nofun, fun hs => by rw [hs] at hm; cases hm⟩) (by decide +kernel)

/-! ## An ordinary move -/

/-- `hand(move a, mut y)`: gives `a` to `y`. -/
def hand : FuncK where
  name := 55
  sig := { params := [⟨.move, leaf⟩, ⟨.modify, leaf⟩] }
  schema := { params := [10, 12] }
  body := once (.transfer (.var 10) (.var 12))

/-- The place 3 has a duty; `hand` gives its value to the place 4, and the client drops it. -/
def handing : Program Θk Empty := scene [leaf, leaf] [hand, drop] (steps [once (.write (.var 3) (datum 99)),
  ({ fn := 55, args := [{ param := 0, opd := .var 3, held := 50, taken := 51 }, { param := 1, opd := .var 4, held := 52, taken := 53 }] } : SiteK).plan hand.sig, dropping 4 64])

/-- The execution of the ordinary move (B4.7.2). -/
theorem hand_passes (m : Mach) : Walked (handing) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [99], .derive 3 3 .observe, .derive 4 4 .observe, .release 5, .release 6, .derive 3 3 .modify, .derive 4 4 .modify, .enter [7, 8] 2,
      .write 9 5 [0], .move 7 3 10 6, .move 10 6 8 4, .exit, .derive 4 4 .observe, .release 11, .derive 4 4 .modify, .enter [12] 2, .write 13 7 [0], .move 12 4 14 8, .write 14 8 [0], .exit,
      .exit] (fun σ => standing σ = some (.completed, [0], 0)) := by
  refine walked 79 [] ?_
  decide +kernel

/-- The bound of `hand`: the place that it modifies can have the duty. -/
def receives (t : Entering) : Limit := fun s x => match s, x, t.args with
  | .place D, .duty q, [_, (_, .desig _ y)] => decide (D = y ∧ q = y)
  | _, _, _ => false

/-- What the contracts declare: the bound of `hand`, and the discharge of `drop`. -/
def handingStated : Stated Θk where
  due := dueAt
  bounds f := if f = 55 then some fun _ _ t _ => receives t else none
  endings f := if f = 45 then some ⟨emptied, fun _ _ _ _ _ _ => false⟩ else none

/-- The table resolves both functions. -/
theorem handing_resolves : ∀ F ∈ handing.funs, handing.resolve F.name = some F := fun F hF => by
  have hf : ∀ F ∈ handing.funs, F.Formed := by decide +kernel
  have hf := hf F hF
  simp only [handing, scene, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl <;> exact resolves rfl hf

/-- Every call of the program comes from a formed site (B4.4.1). -/
theorem handing_sited : handing.Sited := by
  have hs : ∀ F ∈ handing.funs, handing.sigs F.name = some F.sig := fun F hF => congrArg (Option.map Func.sig) (handing_resolves F hF)
  have h₁ := hs hand (.head _)
  have h₂ := hs drop (.tail _ (.head _))
  refine ⟨.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.site h₁ (by decide) (by decide) (silent_sited rfl)) (.site h₂ (by decide) (by decide) (silent_sited rfl))))), fun g hg => ?_⟩
  simp only [handing, scene, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> exact .op .skip .skip

/-- With the routes of the scenes. -/
def handingDeclared : Declared Θk := plainDeclared.with handingStated

/-- **An ordinary `move` transmits the same duty to a place of the caller, under a bound that declares it** (B4.7.2; B5.6.4): the program is accepted, on both machines. The contract owes nothing of T1, and the client discharges the duty. -/
theorem handed_accepted (m : Mach) : SafeAccepted (dom (pactsOf handing m handingDeclared) (watchEntry handing handingDeclared)) (Ext.empty Θk) m handing :=
  accepted_of_trial (tbl := handing.funs) (N := 40) (more := handingStated.more) (rest := fun _ => false) (k := 2) (by decide +kernel) (init_of rfl fun _ => rfl) handing_sited handing_resolves (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by
      simp only [handing, scene, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl <;> exact fun h hh => (nomatch hh), nofun⟩
    (Declared.with_uniform slotted_uniform) (fun F t st i h st' hm => Stated.extra dueAt_iff (fun f e he => by
      have he : (if f = 45 then some (⟨emptied, fun _ _ _ _ _ _ => false⟩ : Closing Θk) else none) = some e := he
      split at he
      · cases he; exact emptied_ends
      · cases he) F t st i h st' hm) nofun

end Ern.Corpus.ControlFlow.Scenes
