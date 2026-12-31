import Ern.Corpus.ControlFlowInstalled
import Ern.ControlFlow.Handling
import Ern.ControlFlow.Departure

/-!
# Control flow corpus: the propagation of an error (test module)

A function with a channel whose body has two nested sites, an automatic unit, a `defer` and an `errdefer`, and propagates the error of a call by `try` from the innermost operand (B5.3.1–3, B5.5.3, B5.6.1–2), on both machines:

* `recovers_failure`: the three reservations are due when the error is received; the result is prepared in `P` first; then the unit ends, the inner protocol ends its two reservations, the outer one its own, the last acquired first; then the two
  actions run, the last registered first, and the result is delivered whole by one O4;
* `recovers_success`: the same program on a success: no withdrawal, and the `errdefer` does not run;
* the formation of these functions and of their sites (`recovery_sited`, `recovers_channeled`), and the premises of the results on every execution (`recovery_grounded`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The functions -/

/-- The channel of the witnesses, on a pair: the discriminant is its first element, with the codes 7 and 2, and the two payloads are its second one. -/
abbrev chan : Channel := { disc := 1, success := 7, failure := 2, successParts := [2], failureParts := [2] }
abbrev fallible : Sig := { result := some pair1, channel := some chan }

/-- The decoding of its two codes: 0 for 7, and 1 for 2. -/
abbrev decoder : Θc.PureOp := .below 5

/-- The return of a constructor of the alternative `x` with the payload `v`, by the edge `e`. -/
def returnsBuilt (T : ResultSlot Θc) (x : Alternative) (v : Nat) (e : Nat) : Returning Θc Empty :=
  { payload := [(.write (T.out 2) (num v), none), (.write (T.out 1) (num (chan.code x)), none)], select := .known x e }

/-- Gives an error, or a success, with the payload 5. -/
def gives (x : Alternative) : FuncC where
  name := 31
  sig := fallible
  schema := { result := 11, ret := 90 }
  decode := some decoder
  body := (returnsBuilt ⟨90, 11, some decoder, 1, 1⟩ x 5 0).plan ⟨90, 11, some decoder, 1, 1⟩ chan

/-- Writes in the place that it modifies. -/
def takes : FuncC where
  name := 32
  sig := { params := [⟨.modify, leaf1⟩, ⟨.copy, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.write (.var 10) (num 9))
/-- The same, with an observed place besides. -/
def takesThree : FuncC where
  name := 33
  sig := { params := [⟨.modify, leaf1⟩, ⟨.observe, leaf1⟩, ⟨.copy, leaf1⟩] }
  schema := { params := [10, 11, 12] }
  body := op1 (.write (.var 10) (num 8))

/-- The value of the call of `gives`, in its own storage. -/
def tried : Scrutinee Θc Empty where
  id := 4
  storage := ⟨.lit (.desig 0 0), .lit (.desig 1 1), pair1, [(70, 0), (71, 1), (72, 2)]⟩
  eval := ({ fn := 31, dest := some ⟨.var 70, 73⟩ } : SiteC).plan fallible
  shape := pair1
  channel := chan
  domain := ⟨1, 0⟩
  decode := decoder
  disc := 71
  tag := 74
  test := 75

/-- The place of the result of `recovers`, and what it gives to a propagation. -/
def mainSlot : ResultSlot Θc := ⟨90, 11, some decoder, 2, 2⟩
def enclosing : Enclosing Θc where
  result := mainSlot
  shape := pair1
  channel := some chan
  domain := ⟨1, 0⟩

/-- `try gives()`, whose value is read. -/
def tryGives : PlanC := ((⟨tried, [(.readV (.var 72), some 76)], 1⟩ : Trying Θc Empty).elaborate enclosing).getD .trap

/-- `takesThree(mut 41, 42, try gives())`, inside `takes(mut 40, …)`. -/
def innerSite : SiteC := { site := 3, fn := 33, args := [{ param := 0, opd := .var 41, held := 54, taken := 55 }, { param := 1, opd := .var 42, held := 56, taken := 57 },
  { param := 2, eval := tryGives, opd := .var 76, held := 58, taken := 59 }] }
def outerSite : SiteC := { site := 2, fn := 32, args := [{ param := 0, opd := .var 40, held := 50, taken := 51 },
  { param := 1, eval := .seq (innerSite.sealed takesThree.sig) (op1 (.readV (.var 42)) (some 60)), opd := .var 60, held := 52, taken := 53 }] }

/-- Writes three places, registers a `defer` and an `errdefer`, evaluates `takes(mut 40, { takesThree(mut 41, 42, try gives()); 42 })`, and returns a success. -/
def recovers : FuncC where
  name := 30
  sig := fallible
  schema := { slots := 1, result := 11, locals := [(40, leaf1), (41, leaf1), (42, leaf1), (43, leaf1)], ret := 90 }
  decode := some decoder
  body := .scope { id := 1 } <| seqs [op1 (.write (.var 40) (num 3)), op1 (.write (.var 41) (num 4)), op1 (.write (.var 42) (num 6)),
    .register { site := 1, region := { id := 11 } } (op1 (.write (.var 43) (num 1))),
    .register { site := 2, errOnly := true, region := { id := 12 } } (op1 (.write (.var 40) (num 2))),
    outerSite.sealed takes.sig, (returnsBuilt mainSlot .success 1 0).plan mainSlot chan]

/-- The entry calls `recovers`, and reads the discriminant that it receives. -/
def recovery (x : Alternative) : Program Θc Empty := callingIn [(none,0),(some 0,0),(some 0,0)] [(0,0),(0,1),(0,2)] [gives x, takes, takesThree, recovers]
  (.seq (({ fn := 30, dest := some ⟨.var 0, 20⟩ } : SiteC).plan recovers.sig) (op1 (.readV (.var 1)) (some 21)))

/-! ## The executions -/

/-- B5.3.1–3, B5.5.3, B5.6.1–2, on both machines. The error is received in the storage of `try`: its discriminant is read once, and its payload goes to `P` with the code of the error, while the reservations 9, 10 and 11 are still due. Then the unit
ends; the reservations of the inner protocol, 11 and 10, then that of the outer one, 9, are withdrawn; the `errdefer` runs before the `defer`; one O4 delivers the whole result, and the O7 follows. -/
theorem recovers_failure (m : Mach) : Shown (recovery .failure) m 143 [.enter [] 3, .derive 0 0 .modify, .enter [1] 9, .write 2 3 [0], .write 5 8 [3], .write 6 9 [4], .write 7 10 [6], .derive 5 8 .observe,
      .derive 6 9 .observe, .derive 7 10 .observe, .other, .derive 12 12 .modify, .enter [13] 4, .write 14 15 [0], .write 15 18 [5], .write 15 17 [2], .move 15 16 13 12, .exit, .read 12 13, .other, .move 12 14 4 7,
      .write 4 6 [2], .other, .release 11, .release 10, .release 9, .write 5 8 [2], .write 8 11 [1], .move 4 5 1 0, .exit, .read 0 1, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) ∧ seen σ 21 = some (.data [2]) ∧ σ.st.S.I 2 = .init := by
  cases m <;> exact shown (by decide +kernel)

/-- The same program on a success (B4.4.2; B5.5.3; B5.6.1): the value of `try` is an operand, both calls are entered after their own replacement ends, no reservation is withdrawn, and the `errdefer` does not run. -/
theorem recovers_success (m : Mach) : Shown (recovery .success) m 185 [.enter [] 3, .derive 0 0 .modify, .enter [1] 9, .write 2 3 [0], .write 5 8 [3], .write 6 9 [4], .write 7 10 [6], .derive 5 8 .observe,
      .derive 6 9 .observe, .derive 7 10 .observe, .other, .derive 12 12 .modify, .enter [13] 4, .write 14 15 [0], .write 15 18 [5], .write 15 17 [7], .move 15 16 13 12, .exit, .read 12 13, .other, .read 12 14, .other,
      .release 10, .derive 6 9 .modify, .enter [16, 11] 2, .write 17 19 [0], .write 18 20 [5], .write 16 9 [8], .exit, .read 7 10, .release 9, .derive 5 8 .modify, .enter [19] 2, .write 20 21 [0], .write 21 22 [6],
      .write 19 8 [9], .exit, .write 4 7 [1], .write 4 6 [7], .write 8 11 [1], .move 4 5 1 0, .exit, .read 0 1, .exit]
    fun σ => place0 σ = some (.completed, [0], 0) ∧ seen σ 21 = some (.data [7]) ∧ σ.st.S.I 2 = .init := by
  cases m <;> exact shown (by decide +kernel)

/-! ## The formation -/

theorem chan_formed : chan.Formed pair1 := by decide
theorem chan_decodes : chan.Decodes (Θ := Θc) decoder := by decide

private theorem data_out {T : ResultSlot Θc} {vs : List Nat} : ∀ k < pair1.length, (Opd.lit (.data vs)) ≠ T.out k := fun _ _ => nofun
private theorem var_out {T : ResultSlot Θc} {x : Nat} : ∀ k < pair1.length, (Opd.var x) ≠ T.out k := fun _ _ => nofun

/-- A constructor of the channel, in any slot, is a formed return (B5.2.2): it establishes both leaves of the pair, once each. -/
theorem built_formed (T : ResultSlot Θc) (x : Alternative) (v e : Nat) : (returnsBuilt T x v e).Formed T chan pair1 := by
  have hcov : ((returnsBuilt T x v e).asks T).flatMap (fun a => Returning.covers T pair1 a.1) = [2, 1] := by
    show Returning.covers T pair1 (.write (T.out 2) _) ++ (Returning.covers T pair1 (.write (T.out 1) _) ++ []) = _
    rw [Returning.covers_write (by decide), Returning.covers_write (by decide)]; decide
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) (fun _ h => (nomatch h)) (by rw [hcov]; decide) (by rw [hcov]; decide) ?_
  · simp only [returnsBuilt, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact ⟨data_out, nofun, nofun⟩
  · refine ⟨.tail _ (.head _), fun k hk l hl => ?_⟩
    have hk : k = 2 := by cases x <;> simpa [Channel.parts] using hk
    subst hk
    refine List.mem_flatMap.2 ⟨_, .head _, ?_⟩
    rw [Returning.covers_write (by decide)]; exact hl

/-- The return of the propagation: the O4 of the payload, then the code of the error. -/
def propagated : Returning Θc Empty := { payload := [(.transfer (.var 72) (mainSlot.out 2), none), (.write (mainSlot.out 1) (num 2), none)], select := .known .failure 1 }

/-- It is the one that the translation of `try` gives (B5.2.1–2; B5.3.1): the domains are the same, so the injection is the identity. -/
theorem tryGives_eq : tried.propagation enclosing ⟨[2], []⟩ 1 = some propagated ∧ tryGives = tried.plan (propagated.plan mainSlot chan) (Site.line [(.readV (.var 72), some 76)] .skip) := ⟨rfl, rfl⟩

theorem propagated_formed : propagated.Formed mainSlot chan pair1 := by
  have hcov : (propagated.asks mainSlot).flatMap (fun a => Returning.covers mainSlot pair1 a.1) = [2, 1] := by
    show Returning.covers mainSlot pair1 (.transfer _ (mainSlot.out 2)) ++ (Returning.covers mainSlot pair1 (.write (mainSlot.out 1) _) ++ []) = _
    rw [Returning.covers_transfer (by decide), Returning.covers_write (by decide)]; decide
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) (fun _ h => (nomatch h)) (by rw [hcov]; decide) (by rw [hcov]; decide) ?_
  · simp only [propagated, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨var_out, nofun, nofun⟩
    · exact ⟨data_out, nofun, nofun⟩
  · refine ⟨.tail _ (.head _), fun k hk l hl => ?_⟩
    have hk : k = 2 := by simpa [Channel.parts] using hk
    subst hk
    refine List.mem_flatMap.2 ⟨_, .head _, ?_⟩
    rw [Returning.covers_transfer (by decide)]; exact hl

/-- `gives` is formed (B5.1.1–3): it returns by one constructor. -/
theorem gives_channeled (x : Alternative) : (gives x).Channeled chan pair1 where
  channel := rfl
  result := rfl
  formed := chan_formed
  isolated := by cases x <;> decide
  rends := .ret (built_formed _ x 5 0) fun _ h => (nomatch h)

/-- **`recovers` is formed** (B4.6.1; B5.1.1–3): neither its actions, nor its sites, nor its operands designate the place of its result, and it has no completion but its two returns, that of the propagation and that of the success. -/
theorem recovers_channeled : recovers.Channeled chan pair1 where
  channel := rfl
  result := rfl
  formed := chan_formed
  isolated := by decide
  rends := by
    have skips : ∀ {A : Option Way → Prop} {hd : Head Θc Empty} {x : Option Nat}, (∀ o ∈ hd.opds, ∀ k < pair1.length, o ≠ mainSlot.out k) → A none → Rends mainSlot chan pair1 A (op1 hd x) := fun h hA =>
      .op h (fun y _ _ => y.elim) hA (.skip hA) (.skip hA)
    have none' : ∀ {A : Option Way → Prop} {w : Written Θc Empty}, w ∈ ([] : List (Written Θc Empty)) → Rends mainSlot chan pair1 A w.eval := fun h => (nomatch h)
    have read : ∀ {x : Nat}, ∀ o ∈ (Head.readV (.var x) : Head Θc Empty).opds, ∀ k < pair1.length, o ≠ mainSlot.out k := fun o ho => by rw [List.mem_singleton.1 ho]; exact var_out
    have write : ∀ {x n : Nat}, ∀ o ∈ (Head.write (.var x) (num n) : Head Θc Empty).opds, ∀ k < pair1.length, o ≠ mainSlot.out k := fun o ho => by
      rcases List.mem_cons.1 ho with rfl | ho
      · exact var_out
      · rw [List.mem_singleton.1 ho]; exact data_out
    have htried : ∀ {A : Option Way → Prop}, A none → Rends mainSlot chan pair1 A tryGives := fun hA => by
      rw [tryGives_eq.2]
      refine scrutinee_rends (site_rends (by decide) (fun w hw => none' hw) trivial) (.ret propagated_formed fun _ h => (nomatch h)) (line_rends (.skip hA) fun e he => ?_)
      rw [List.mem_singleton.1 he]; exact ⟨read, nofun⟩
    have hinner : ∀ {A : Option Way → Prop}, A none → Rends mainSlot chan pair1 A (innerSite.sealed takesThree.sig) := fun hA => by
      refine .scope (site_rends (by decide) (fun w hw => ?_) hA)
      replace hw : w ∈ innerSite.args := hw
      simp only [innerSite, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl
      · exact .skip trivial
      · exact .skip trivial
      · exact htried trivial
    have houter : ∀ {A : Option Way → Prop}, A none → Rends mainSlot chan pair1 A (outerSite.sealed takes.sig) := fun hA => by
      refine .scope (site_rends (by decide) (fun w hw => ?_) hA)
      replace hw : w ∈ outerSite.args := hw
      simp only [outerSite, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact .skip trivial
      · exact .seq (hinner trivial) (skips read trivial)
    exact .scope (.seq (skips write trivial) (.seq (skips write trivial) (.seq (skips write trivial) (.seq (.register trivial) (.seq (.register trivial) (.seq (houter trivial)
      (.ret (built_formed mainSlot .success 1 0) fun _ h => (nomatch h))))))))

/-! ## The premises of the results on every execution -/

theorem recovery_sigs (x : Alternative) : (recovery x).sigs 30 = some recovers.sig ∧ (recovery x).sigs 31 = some fallible ∧ (recovery x).sigs 32 = some takes.sig ∧ (recovery x).sigs 33 = some takesThree.sig := by
  cases x <;> decide

/-- **Every call comes from a formed site, with its withdrawals if a transfer can abandon it** (B4.4.1–3; B5.5.3): the transfer of the propagation leaves the innermost operand with three reservations due, in two protocols. -/
theorem recovery_sited (x : Alternative) : (recovery x).Sited := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := recovery_sigs x
  have none' : ∀ {S : Nat → Option Sig} {w : Written Θc Empty}, w ∈ ([] : List (Written Θc Empty)) → Sited S w.eval := fun h => (nomatch h)
  have htried : Sited (recovery x).sigs tryGives := by
    rw [tryGives_eq.2]
    exact .scope (.seq (.site h₂ (by decide) (by decide) fun w hw => none' hw) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond (Plan.CallFree.sited (by decide)) (.seq (.op .skip .skip) .skip)))))
  have hinner : Sited (recovery x).sigs (innerSite.sealed takesThree.sig) := by
    refine .sealed h₄ (by decide) (by decide) fun w hw => ?_
    replace hw : w ∈ innerSite.args := hw
    simp only [innerSite, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact .skip
    · exact .skip
    · exact htried
  have houter : Sited (recovery x).sigs (outerSite.sealed takes.sig) := by
    refine .sealed h₃ (by decide) (by decide) fun w hw => ?_
    replace hw : w ∈ outerSite.args := hw
    simp only [outerSite, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact .skip
    · exact .seq hinner (.op .skip .skip)
  refine ⟨.seq (.site h₁ (by decide) (by decide) fun w hw => none' hw) (.op .skip .skip), fun g hg => ?_⟩
  simp only [recovery, callingIn, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Plan.CallFree.sited (by cases x <;> decide)
  · exact Plan.CallFree.sited (by decide)
  · exact Plan.CallFree.sited (by decide)
  · exact .scope (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.seq (.register (.op .skip .skip)) (.seq (.register (.op .skip .skip)) (.seq houter (Plan.CallFree.sited (by decide))))))))

/-- The site whose transfers abandon a reservation is not a site without its withdrawals (B4.4.3): the same elaboration, not sealed, has no rule. -/
theorem outer_broken : ¬ outerSite.Unbroken takes.sig ∧ ¬ innerSite.Unbroken takesThree.sig := by decide

theorem recovery_init (x : Alternative) : InitContract (recovery x) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (Nat.zero_le l))⟩
  valid _ _ h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-- The premises on the declarations (B4.5.1): each literal designates an identity that exists. -/
theorem recovery_grounded (x : Alternative) : (recovery x).Grounded := by
  have hle : (upTo 1 3).Le (recovery x).scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨?_, ?_, fun y v hv => ?_⟩
  · intro g hg
    simp only [recovery, callingIn, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl
    · cases x <;> decide
    all_goals decide
  · exact Plan.Inside.mono hle (show (recovery .success).entry.Inside (upTo 1 3) .none by decide)
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (show (([(0, 0), (0, 1), (0, 2)] : List (Nat × Nat))[y]?).map (fun t => LVal.desig t.1 t.2) = some v from hv)
    have hm := List.mem_of_getElem? ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    refine LVal.Inside.mono hle ?_
    rcases hm with rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

/-- The contracts of the witnesses let a reservation end (S1 §62.5). -/
theorem reservations_end : ReservationsEnd Θc := fun _ _ => trivial

/-- The premises of `call_closed` and of `call_renders` hold for both programs: the results on a selected return, on its closing and on its delivery apply to the call of `recovers`, and to that of `gives` that it makes. -/
theorem recovery_premises (x : Alternative) : InitContract (recovery x) ∧ (recovery x).Grounded ∧ (recovery x).StatusIn ∧ (recovery x).entry.Formed [] false ∧ recovers.Channeled chan pair1 ∧ (gives x).Channeled chan pair1 :=
  ⟨recovery_init x, recovery_grounded x, nofun, by cases x <;> decide, recovers_channeled, gives_channeled x⟩

end Ern.Corpus.ControlFlow.Calls
