import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: several ways out of one protocol, and separate payloads (test module)

On both machines:

* `first_way`, `second_way`: two ways out of one site, with one target and one reason, whose inventories are different (B4.4.3; B5.5.3);
* `taken_up`: a `continue` from an operand withdraws the reservation, and the next turn takes an exclusive right on the same place (B4.4.3; B5.5.1);
* `stopped_inside`: a `trap` in an inner action comes before the withdrawal of the outer protocol, which never runs (B1-D01; B5.5.3);
* `sites_formed`: the formation of these sites;
* `parted_formed`, `parted_prepared`, `parted_returned`: a result whose two payloads have separate leaves, moved from a value whose inactive leaf stays `Uninit` (B5.1.1; B5.2.2).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## Two inventories for one target -/

/-- `both(move a, move b, c)`: reads the three. -/
def both : FuncK where
  name := 58
  sig := { params := [⟨.move, leaf⟩, ⟨.move, leaf⟩, ⟨.copy, leaf⟩] }
  schema := { params := [10, 12, 13] }
  body := steps [once (.readV (.var 10)) (some 30), once (.readV (.var 12)) (some 31), once (.readV (.var 13)) (some 32)]

/-- `both(move x, { try ask(io); move y }, try ask(io))`: the error of the second operand leaves by the edge 1, and that of the third one by the edge 2, to the same target with the same reason. -/
def twoWaysSite : SiteK := { fn := 58, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := tryAsk 100 110 1, opd := .var 41, held := 54, taken := 55 },
    { param := 2, eval := tryAsk 70 80 2, opd := .var 80, held := 56, taken := 57 }] }

def twoWays : Program Θk Empty := calls [(40, leaf), (41, leaf)] (steps [once (.write (.var 40) (datum 4)), once (.write (.var 41) (datum 6)), twoWaysSite.sealed both.sig, ok 1 0]) [ask, both]

/-- B4.4.3, B5.5.3: by the edge 1, one reservation is due, and one O3 withdraws it. -/
theorem first_way (m : Mach) : Walked (twoWays) m (opening 7 ++ [.write 9 11 [4], .write 10 12 [6], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 12 13 .modify, .enter [13, 14] 4, .write 15 16 [0], .swap 2 false,
      .write 16 19 [5], .write 16 18 [2], .move 16 17 14 13, .exit, .read 12 14, .move 12 15 8 10, .write 8 9 [2], .free 13, .release 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 123 [false] ?_
  decide +kernel

/-- B4.4.3, B5.5.3: by the edge 2, with the same target, two reservations are due, and two O3 withdraw them, the last one first. -/
theorem second_way (m : Mach) : Walked (twoWays) m (opening 7 ++ [.write 9 11 [4], .write 10 12 [6], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 12 13 .modify, .enter [13, 14] 4, .write 15 16 [0], .swap 2 true,
      .write 16 19 [1], .write 16 18 [7], .move 16 17 14 13, .exit, .read 12 14, .read 12 15, .free 13, .derive 10 12 .observe, .open 3, .derive 4 2 .observe, .derive 18 20 .modify, .enter [19, 20] 4, .write 21 23 [0], .swap 2 false,
      .write 22 26 [5], .write 22 25 [2], .move 22 24 20 20, .exit, .read 18 21, .move 18 22 8 10, .write 8 9 [2], .free 20, .release 17, .release 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 184 [true, false] ?_
  decide +kernel

/-! ## `continue` from an operand -/

/-- `for { x = 6 through an exclusive right; take(move x, match ask(io) { Err => continue, Ok => 1 }); return ::Ok(1) }`. -/
def turnedSite : SiteK := { fn := 42, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := matching T (asking 70) (.exit 9 none) .skip, opd := datum 1, held := 54, taken := 55 }] }

def turned : Program Θk Empty := calls [(40, leaf)] (.loop (.block 9 none (steps [once (.derive (.var 40) .modify) (some 61), once (.write (.var 61) (datum 6)), once (.release (.var 61)), turnedSite.sealed take.sig, ok 1 0]))) [ask, take]

/-- B4.4.3, B5.5.1: two turns are left by `continue`: each one withdraws its own reservation of `x`, 11 then 18, and the next one takes an exclusive right on `x`: that of the third turn, 24, is there. -/
theorem taken_up (m : Mach) : Walked (turned) m (opening 6 ++ [.derive 9 11 .modify, .write 10 11 [6], .release 10, .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 12 12 .modify, .enter [13, 14] 4, .write 15 15 [0], .swap 2 false,
      .write 16 18 [5], .write 16 17 [2], .move 16 16 14 12, .exit, .read 12 13, .free 12, .release 11, .derive 9 11 .modify, .write 17 11 [6], .release 17, .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 19 19 .modify,
      .enter [20, 21] 4, .write 22 22 [0], .swap 2 false, .write 23 25 [5], .write 23 24 [2], .move 23 23 21 19, .exit, .read 19 20, .free 19, .release 18, .derive 9 11 .modify]) (fun σ => [11, 18, 24].map (fun a => (σ.st.S.A[a]?).map (·.active)) = [some false, some false, some true]) := by
  refine walked 193 [false, false] ?_
  decide +kernel

/-! ## A stop before the withdrawal -/

/-- `take(move x, { defer trap; try ask(io) })`. -/
def stoppingSite : SiteK := { fn := 42, site := 3, args := [{ param := 0, opd := .var 40, held := 52, taken := 53 }, { param := 1, eval := .scope { id := 8 } (.seq (always 2 .trap) (tryAsk 70 80 1)), opd := .var 80, held := 54, taken := 55 }] }

def stopping : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 4)), stoppingSite.sealed take.sig, ok 1 0]) [ask, take]

/-- B4.4.1, B4.4.3, B5.5.2: the three sites of this module are formed. None is a site without its withdrawals: a transfer leaves each one with a reservation still due. -/
theorem sites_formed : (twoWaysSite.Formed both.sig ∧ turnedSite.Formed take.sig ∧ stoppingSite.Formed take.sig) ∧ ¬ twoWaysSite.Unbroken both.sig ∧ ¬ turnedSite.Unbroken take.sig ∧ ¬ stoppingSite.Unbroken take.sig := by decide +kernel

/-- The control is at a `trap`. -/
def atTrap (σ : Config (Ctl Θk Empty)) : Bool := match σ.Q 0 with
  | some q => match q.cur with
    | .run .trap => true
    | _ => false
  | none => false

/-- B1-D01, B5.5.3, B5.9.3: the error is prepared, and the closing of the inner scope runs its `defer`, which stops the program: the reservation 10 of `x` is still active, and no O3 of it is in the history nor comes after (`stop_adds_nothing`). -/
theorem stopped_inside (m : Mach) : Walked (stopping) m (opening 6 ++ [.write 9 11 [4], .derive 9 11 .observe, .open 3, .derive 4 2 .observe, .derive 11 12 .modify, .enter [12, 13] 4, .write 14 15 [0], .swap 2 false, .write 15 18 [5],
      .write 15 17 [2], .move 15 16 13 12, .exit, .read 11 13, .move 11 14 8 10, .write 8 9 [2], .free 12]) (fun σ => atTrap σ = true ∧ (σ.st.S.A[10]?).map (·.active) = some true) := by
  refine walked 115 [false] ?_
  decide +kernel

/-! ## Separate payloads -/

/-- A discriminant and two leaves, one for each payload. -/
abbrev wide : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]
abbrev apart : Channel := { disc := 1, success := 7, failure := 2, successParts := [2], failureParts := [3] }

/-- `return ::Err(move w.error)`: the active payload by an O4, the discriminant, then the leaf of the other payload, which no request has established. -/
def parting : Returning Θk Empty := { payload := [(.transfer (.lit (.desig 3 9)) (T.out 3), none), (.write (T.out 1) (datum 2), none)], fill := [(2, [0])], select := .known .failure 1 }

/-- B5.1.1, B5.2.2: the channel and this return are formed: each leaf of the result is established once. -/
theorem parted_formed : apart.Formed wide ∧ parting.Formed T apart wide := by
  have hcov : (parting.asks T).flatMap (fun a => Returning.covers T wide a.1) = [3, 1, 2] := by
    show Returning.covers T wide (.transfer _ (T.out 3)) ++ (Returning.covers T wide (.write (T.out 1) _) ++ (Returning.covers T wide (.write (T.out 2) _) ++ [])) = _
    rw [Returning.covers_transfer (by decide), Returning.covers_write (by decide), Returning.covers_write (by decide)]; decide
  refine ⟨by decide, Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) (by decide) (by rw [hcov]; decide) (by rw [hcov]; decide) ?_⟩
  · simp only [parting, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact ⟨by decide, nofun, nofun⟩
    · exact ⟨fun _ _ => nofun, nofun, nofun⟩
  · refine ⟨.tail _ (.head _), fun k hk l hl => ?_⟩
    cases List.mem_singleton.1 hk
    refine List.mem_flatMap.2 ⟨_, .head _, ?_⟩
    rw [Returning.covers_transfer (by decide)]; exact hl

/-- Its local 40, of the shape `wide`, has the content of its error only. -/
def parts : FuncK where
  name := 59
  sig := { params := [⟨.observe, leaf⟩], result := some wide, channel := some apart }
  schema := { slots := 1, params := [10], result := 11, locals := [(40, wide)], ret := 90 }
  decode := some decoding
  body := .scope { id := 1 } (.seq (once (.write (.lit (.desig 3 9)) (datum 5))) (parting.plan T apart))

/-- The entry calls it, and reads the discriminant of the result. -/
def parted : Program Θk Empty := scene [wide] [parts]
  (.seq (({ fn := 59, args := [{ param := 0, opd := .var 2, held := 22, taken := 23 }], dest := some ⟨.var 3, 20⟩ } : SiteK).plan parts.sig) (once (.readV (.var 4)) (some 21)))

/-- B5.2.2: the place of the result is prepared, all its leaves are `Init`, and the inactive leaf 15 of the source is still `Uninit`: the O4 has moved the active payload only. -/
theorem parted_prepared (m : Mach) : Walked (parted) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .derive 3 3 .modify, .enter [4, 5] 10, .write 6 7 [0], .write 9 16 [5], .move 9 16 8 12, .write 8 10 [2],
      .write 8 11 [0]] (fun σ => (∀ l ∈ [10, 11, 12], σ.st.S.I l = .init) ∧ σ.st.S.I 15 = .uninit) := by
  refine walked 51 [] ?_
  decide +kernel

/-- B5.3.3: the error is delivered, and the caller reads its discriminant. -/
theorem parted_returned (m : Mach) : Walked (parted) m [.enter [] 7, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .derive 3 3 .modify, .enter [4, 5] 10, .write 6 7 [0], .write 9 16 [5], .move 9 16 8 12, .write 8 10 [2],
      .write 8 11 [0], .move 8 9 5 3, .exit, .read 3 4, .exit] (Over 2) := by
  refine walked 57 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
