import Ern.Corpus.ControlFlowTries

/-!
# Control flow corpus: a reserved source used again (test module)

`errdefer x.reset(); let y = take(move x, try ask(io)); …` (B4.4.3; B5.5.3): the direct move of `x` has only reserved it when the second operand fails. The transfer of the propagation withdraws the reservation, and the `errdefer` writes `x`, which was not
moved (S1 §62, §67.2).

* `reserved_accepted`: the program is accepted, on both machines, against its contracts;
* `reserved_grounded`: the literals of its functions are those of their frames.

Its executions are in `Ern/Corpus/ControlFlowReservedPaths.lean`. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Reserved

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The leaf 3 is the shared cell of the device; no value has a duty. -/
abbrev Θr : Contracts := wΘ [3]

/-- `ask(io)`: the value 1, or the error 5. -/
def ask : Func Θr Empty where
  name := 41
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { params := [10], result := 11, ret := 90 }
  decode := some decoding
  body := .seq (exchange 10 (datum 0) ((builds (slotAt 1 1) .failure 5 1).plan (slotAt 1 1) twoWay)) ((builds (slotAt 1 1) .success 1 0).plan (slotAt 1 1) twoWay)

/-- `take(move a, b)`: reads both. -/
def take : Func Θr Empty where
  name := 42
  sig := { params := [⟨.move, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12] }
  body := .seq (once (.readV (.var 10)) (some 30)) (once (.readV (.var 12)) (some 31))

def asking (d : Option Taken) : Site Θr Empty := { fn := 41, site := 2, args := [{ param := 0, opd := .var 10, held := 50, taken := 51 }], dest := d }

/-- `take(move x, try ask(io))`: the propagation of the second operand abandons the reservation 52 of the first one. -/
def taking : Site Θr Empty := { fn := 42, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 },
  { param := 1, eval := tries (slotAt 2 2) (fallibleCall 4 70 asking ask.sig) [(.readV (.var 72), some 60)] 1, opd := .var 60, held := 54, taken := 55 }] }

def uses : Func Θr Empty where
  name := 40
  sig := { params := [⟨.observe, leaf⟩], result := some pair, channel := some twoWay }
  schema := { slots := 1, params := [10], result := 11, locals := [(40, leaf)], ret := 90 }
  decode := some decoding
  body := .scope { id := 1 } (.seq (once (.write (.var 40) (datum 4))) (.seq (.register { site := 1, errOnly := true, region := { id := 11 } } (once (.write (.var 40) (datum 6))))
    (.seq (taking.sealed take.sig) ((builds (slotAt 2 2) .success 1 0).plan (slotAt 2 2) twoWay))))

def entering : Site Θr Empty := { fn := 40, args := [{ param := 0, opd := .var 3, held := 22, taken := 23 }], dest := some ⟨.var 0, 20⟩ }

/-- The entry owns the device, calls `uses`, and reads the discriminant that it receives. -/
def program : Program Θr Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (some 0, 0), (some 0, 0), (none, 0)]
  entryEnv := fun n => ([(0, 0), (0, 1), (0, 2), (1, 3)][n]?).map fun t => .desig t.1 t.2
  entry := .seq (once (.write (.var 3) (datum 0))) (.seq (entering.plan uses.sig) (once (.readV (.var 1)) (some 21)))
  funs := [ask, take, uses]

/-! ## The formation -/

theorem ask_channeled : ask.Channeled twoWay pair := ⟨rfl, rfl, twoWay_formed, by decide, .seq (exchange_rends data_out (builds_rends _ _ _) trivial) (builds_rends _ _ _)⟩

theorem uses_channeled : uses.Channeled twoWay pair := by
  have ht : Rends (slotAt 2 2) twoWay pair (outcome True (outcome True (outcome True fun _ => False))) (taking.sealed take.sig) := .scope (site_rends (by decide) (fun w hw => by
    replace hw : w ∈ taking.args := hw
    simp only [taking, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .skip trivial
    · exact tries_rends (aside_rends (by decide) trivial) (by decide) trivial) trivial)
  have hb : Rends (slotAt 2 2) twoWay pair (fun _ => False) uses.body := .scope (.seq (aside_rends (by decide) trivial) (.seq (.register trivial) (.seq (ht.mono fun | none, _ => trivial | some _, h => h) (builds_rends _ _ _))))
  exact ⟨rfl, rfl, twoWay_formed, by decide, hb⟩

theorem program_formed : ∀ F ∈ program.funs, F.Formed := by decide +kernel

theorem program_resolves : ∀ F ∈ program.funs, program.resolve F.name = some F := fun F hF => by
  have hf := program_formed F hF
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl <;> exact resolves rfl hf

/-- **Every call comes from a formed site, with the withdrawals of the reservations that a transfer can abandon** (B4.4.1–3; B5.5.3). -/
theorem program_sited : program.Sited := by
  have hs : ∀ F ∈ program.funs, program.sigs F.name = some F.sig := fun F hF => congrArg (Option.map Func.sig) (program_resolves F hF)
  have h₁ := hs ask (.head _)
  have h₂ := hs take (.tail _ (.head _))
  have h₃ := hs uses (.tail _ (.tail _ (.head _)))
  refine ⟨.seq (.op .skip .skip) (.seq (.site h₃ (by decide) (by decide) (silent_sited rfl)) (.op .skip .skip)), fun g hg => ?_⟩
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl
  · exact .seq (.op builds_sited .skip) builds_sited
  · exact .seq (.op .skip .skip) (.op .skip .skip)
  · refine .scope (.seq (.op .skip .skip) (.seq (.register (.op .skip .skip)) (.seq (.sealed h₂ (by decide) (by decide) fun w hw => ?_) builds_sited)))
    replace hw : w ∈ taking.args := hw
    simp only [taking, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .skip
    · exact tries_sited (.site h₁ (by decide) (by decide) (silent_sited rfl))

/-- The site without its withdrawals has no rule (B4.4.3): a transfer would leave the reservation of `x` active. -/
theorem taking_broken : ¬ taking.Unbroken take.sig := by decide

theorem reserved_grounded : program.Grounded := by
  have hle : (upTo 2 4).Le program.scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨?_, Plan.Inside.mono hle (show program.entry.Inside (upTo 2 4) .none by decide), fun y v hv => ?_⟩
  · intro g hg
    simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> decide
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (show (([(0, 0), (0, 1), (0, 2), (1, 3)] : List (Nat × Nat))[y]?).map (fun t => LVal.desig t.1 t.2) = some v from hv)
    have hm := List.mem_of_getElem? ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine LVal.Inside.mono hle ?_
    rcases hm with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-! ## The acceptance -/

/-- No outcome leaves a dependence to the caller (B4.7.2). -/
def stated : Stated := { due := fun _ _ => false }

def declared : Declared Θr := slotted fun _ => partsAt 70

def evaluated : Verdicts := trial program declared program.funs 40 stated.more (fun _ => false) 3

theorem trial_failed : evaluated.along [false] = true := by decide +kernel
theorem trial_passed : evaluated.along [true] = true := by decide +kernel

/-- **The program is accepted** (B1.7; B4.3; B4.4.3; B5.5.3), on both machines: on the error, the reservation ends before the `errdefer`, whose O10 of `x` is legal; on the success, `x` is moved. -/
theorem reserved_accepted (m : Mach) : SafeAccepted (dom (pactsOf program m declared) (watchEntry program declared)) (Ext.empty Θr) m program :=
  accepted_of_trial (Verdicts.all_of (Verdicts.along_both (t := evaluated) [] trial_passed trial_failed)) (init_of rfl fun _ => rfl) program_sited program_resolves (fun _ h => h) ⟨by decide +kernel, by decide +kernel⟩
    ⟨fun F hF => by
      simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl
      · exact fun h hh => by cases hh; exact ⟨_, ask_channeled⟩
      · exact fun h hh => (nomatch hh)
      · exact fun h hh => by cases hh; exact ⟨_, uses_channeled⟩, nofun⟩
    slotted_uniform (Stated.extra_of (fun _ _ _ _ _ _ _ _ h => nomatch h) undue_iff) nofun

end Ern.Corpus.ControlFlow.Reserved
