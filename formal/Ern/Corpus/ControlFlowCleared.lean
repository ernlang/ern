import Ern.Corpus.ControlFlowScenes

/-!
# Control flow corpus: closings that an obstacle stops (test module)

The regions, the units and the frames that an error leaves (B4.6.1; B5.3.3; B5.6.1–2), on both machines, with the first condition of Spec 1 that refuses an end, and the twin where the obstacle is lifted first:

* the O13 of a unit whose leaf is pinned, or on which a surviving place depends, on one of two error edges (B4-T23; B5-T06, T19); several units, and a partial creation;
* the O7 of a frame with a pinned place (CF-T39);
* the cuts before and after the final O4 (B4-T26; B5-T07);
* a contact after an end (B5-T20);
* the absence of an observation point between the boundary of a site and its O6 (B5-T18), and the isolation of the destination during an action, under two numberings (B5-T08).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scenes

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths

/-! ## A unit that an error crosses (B4-T23; B5-T06, T19) -/

/-- A region with a unit of one leaf, named `x`. -/
def withUnit (n x : Nat) (p : PlanK) : PlanK := .scope { id := n, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), leaf, [(x, 0)]⟩ } p

/-- An obstacle to the end of the unit 60: a pin of its leaf, or a dependence of the place 40 on its root authority; and what lifts it. -/
inductive Obstacle where
  | pinned
  | anchored
deriving DecidableEq

def Obstacle.set : Obstacle → PlanK
  | .pinned => once (.pin (.var 60)) (some 61)
  | .anchored => .seq (once (.write (.var 40) (datum 6))) (once (.depend (.var 40) (.var 60)))
def Obstacle.lift : Obstacle → PlanK
  | .pinned => once (.unpin (.var 60) (.var 61))
  | .anchored => once (.endV (.var 40))

/-- In the region of the unit: a first `try`, the obstacle, a second `try`, and the end of the obstacle; if `safe`, an `errdefer` ends it on the second edge. -/
def crossing (o : Obstacle) (safe : Bool) : Program Θk Empty := calls [(40, leaf)] (steps [withUnit 5 60 (steps [once (.write (.var 60) (datum 3)), tryAsk 70 80 1, o.set, if safe then onError 1 o.lift else .skip, tryAsk 90 81 2, o.lift]), ok 1 0]) [ask]

/-- B4-T23, B5-T06, the first edge: the error leaves the region before the pin is taken. The storage 13 of the `try`, then the unit 12 end, and the error is delivered. -/
theorem first_edge (m : Mach) : Walked (crossing .pinned false) m (opening 6 ++ [.open 1, .write 10 12 [3], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 false, .write 15 19 [5],
      .write 15 18 [2], .move 15 17 13 13, .exit, .read 11 14, .move 11 15 8 10, .write 8 9 [2], .free 13, .free 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 115 [false] ?_
  decide +kernel

/-- B4-T23, B5-T06, B5-T19, the second edge: the leaf of the unit is pinned. The O13 of the unit is refused at S1 §70.4, all the conditions of §70.1–3 hold, and there is neither delivery nor O7. -/
theorem pinned_edge (m : Mach) : Walked (crossing .pinned false) m (opening 6 ++ [.open 1, .write 10 12 [3], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1],
      .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .pin 12, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 false, .write 20 26 [5], .write 20 25 [2],
      .move 20 24 18 20, .exit, .read 16 21, .move 16 22 8 10, .write 8 9 [2], .free 20]) (Refuses (crossing .pinned false) (.free 12) (70, 4, 1)) := by
  refine walked 165 [true, false] ?_
  decide +kernel

/-- The twin: the `errdefer` lifts the pin by an O16, whose attestation holds under these contracts, then the unit ends; the whole error is delivered, and the O7 follows. -/
theorem unpinned_edge (m : Mach) : Walked (crossing .pinned true) m (opening 6 ++ [.open 1, .write 10 12 [3], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1],
      .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .pin 12, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 false, .write 20 26 [5], .write 20 25 [2],
      .move 20 24 18 20, .exit, .read 16 21, .move 16 22 8 10, .write 8 9 [2], .free 20, .unpin 12, .free 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 185 [true, false] ?_
  decide +kernel

/-- B5-T06, B5-T19: a place that survives the unit depends on its root authority (O5). The O13 is refused at S1 §70.3, for this anchor alone. -/
theorem anchored_edge (m : Mach) : Walked (crossing .anchored false) m (opening 6 ++ [.open 1, .write 10 12 [3], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1],
      .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .write 9 11 [6], .depend 11 10, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 false, .write 20 26 [5],
      .write 20 25 [2], .move 20 24 18 20, .exit, .read 16 21, .move 16 22 8 10, .write 8 9 [2], .free 20]) (Refuses (crossing .anchored false) (.free 12) (70, 3, 4)) := by
  refine walked 168 [true, false] ?_
  decide +kernel

/-- The twin: the `errdefer` ends the dependent value first. -/
theorem released_edge (m : Mach) : Walked (crossing .anchored true) m (opening 6 ++ [.open 1, .write 10 12 [3], .open 3, .derive 4 2 .observe, .derive 11 13 .modify, .enter [12, 13] 4, .write 14 16 [0], .swap 2 true, .write 15 19 [1],
      .write 15 18 [7], .move 15 17 13 13, .exit, .read 11 14, .read 11 15, .free 13, .write 9 11 [6], .depend 11 10, .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 false, .write 20 26 [5],
      .write 20 25 [2], .move 20 24 18 20, .exit, .read 16 21, .move 16 22 8 10, .write 8 9 [2], .free 20, .endV 11, .free 12, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 188 [true, false] ?_
  decide +kernel

/-- Two nested units, with a `try` before the second one and another one inside. -/
def nested : Program Θk Empty := calls [] (steps [withUnit 5 60 (steps [tryAsk 70 80 1, withUnit 6 62 (.seq (once (.write (.var 62) (datum 3))) (tryAsk 90 81 2))]), ok 1 0]) [ask]

/-- B5-T19, partial: the error leaves before the second unit exists: one O13 for the unit 11, none for the other one. -/
theorem outer_unit (m : Mach) : Walked (nested) m (opening 5 ++ [.open 1, .open 3, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12] 4, .write 13 15 [0], .swap 2 false, .write 14 18 [5], .write 14 17 [2], .move 14 16 12 12, .exit,
      .read 10 13, .move 10 14 8 10, .write 8 9 [2], .free 12, .free 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 112 [false] ?_
  decide +kernel

/-- B5-T19: both units are live: the inner one, 19, ends first. -/
theorem both_units (m : Mach) : Walked (nested) m (opening 5 ++ [.open 1, .open 3, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12] 4, .write 13 15 [0], .swap 2 true, .write 14 18 [1], .write 14 17 [7], .move 14 16 12 12, .exit,
      .read 10 13, .read 10 14, .free 12, .open 1, .write 15 19 [3], .open 3, .derive 4 2 .observe, .derive 16 20 .modify, .enter [17, 18] 4, .write 19 23 [0], .swap 2 false, .write 20 26 [5], .write 20 25 [2], .move 20 24 18 20, .exit,
      .read 16 21, .move 16 22 8 10, .write 8 9 [2], .free 20, .free 19, .free 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 175 [true, false] ?_
  decide +kernel

/-! ## A dying place of the frame (CF-T39) -/

/-- The place 40 of the frame is pinned when the error leaves; if `safe`, an `errdefer` lifts the pin. -/
def dying (safe : Bool) : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 3)), once (.pin (.var 40)) (some 61), if safe then onError 1 (once (.unpin (.var 40) (.var 61))) else .skip, tryAsk 70 80 1, once (.unpin (.var 40) (.var 61)), ok 1 0]) [ask]

/-- CF-T39: a place of the frame is pinned when the error leaves. The result is delivered, and the O7 is refused at S1 §73.3. The attestation `ExternalDone` holds for every leaf of these contracts, and removes no pin by itself. -/
theorem dying_pinned (m : Mach) : Walked (dying false) m (opening 6 ++ [.write 9 11 [3], .pin 11, .open 3, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12] 4, .write 13 15 [0], .swap 2 false, .write 14 18 [5], .write 14 17 [2],
      .move 14 16 12 12, .exit, .read 10 13, .move 10 14 8 10, .write 8 9 [2], .free 12, .move 8 8 5 3]) (Refuses (dying false) (.exit) (73, 3, 1)) := by
  refine walked 108 [false] ?_
  decide +kernel

/-- CF-T39, the twin: the `errdefer` lifts the pin before the delivery, and the O7 is legal. An O16 without its attestation is refused at S1 §75: `unpin_not_done`. -/
theorem dying_unpinned (m : Mach) : Walked (dying true) m (opening 6 ++ [.write 9 11 [3], .pin 11, .open 3, .derive 4 2 .observe, .derive 10 12 .modify, .enter [11, 12] 4, .write 13 15 [0], .swap 2 false, .write 14 18 [5], .write 14 17 [2],
      .move 14 16 12 12, .exit, .read 10 13, .move 10 14 8 10, .write 8 9 [2], .free 12, .unpin 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 121 [false] ?_
  decide +kernel

/-! ## Cuts around the final O4 (B4-T26, B5-T07) -/

def plainly : Program Θk Empty := calls [] (steps [tryAsk 70 80 1, ok 1 0]) [ask]

/-- B4-T26, B5-T07: a cut before the final O4. The result is in the place 9 of the frame, the destination 4 has no value, and the call is open. -/
theorem cut_before (m : Mach) : Walked (plainly) m (opening 5 ++ [.open 3, .derive 4 2 .observe, .derive 9 11 .modify, .enter [10, 11] 4, .write 12 14 [0], .swap 2 false, .write 13 17 [5], .write 13 16 [2], .move 13 15 11 11, .exit, .read 9 12,
      .move 9 13 8 10, .write 8 9 [2], .free 11]) (fun σ => standing σ = some (.entry, [2, 1, 0], 1) ∧ σ.st.S.I 9 = .init ∧ σ.st.S.I 4 = .uninit) := by
  refine walked 99 [false] ?_
  decide +kernel

/-- B4-T26, B5-T07: a cut after it. The destination has its value, the result authority 5 is still active, and the call is still open: neither the O7 nor the resumption is there. -/
theorem cut_after (m : Mach) : Walked (plainly) m (opening 5 ++ [.open 3, .derive 4 2 .observe, .derive 9 11 .modify, .enter [10, 11] 4, .write 12 14 [0], .swap 2 false, .write 13 17 [5], .write 13 16 [2], .move 13 15 11 11, .exit, .read 9 12,
      .move 9 13 8 10, .write 8 9 [2], .free 11, .move 8 8 5 3]) (fun σ => standing σ = some (.entry, [2, 1, 0], 1) ∧ σ.st.S.I 9 = .moved ∧ σ.st.S.I 4 = .init ∧ (σ.st.S.A[5]?).map (·.active) = some true) := by
  refine walked 100 [false] ?_
  decide +kernel

/-- The complete execution, whose prefixes these cuts are. -/
theorem cut_never (m : Mach) : Walked (plainly) m (opening 5 ++ [.open 3, .derive 4 2 .observe, .derive 9 11 .modify, .enter [10, 11] 4, .write 12 14 [0], .swap 2 false, .write 13 17 [5], .write 13 16 [2], .move 13 15 11 11, .exit, .read 9 12,
      .move 9 13 8 10, .write 8 9 [2], .free 11, .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 105 [false] ?_
  decide +kernel

/-! ## A contact after an end (B5-T20) -/

/-- The unit 60 contains 3 and ends; then the place `x` is read. -/
def late (x : Nat) : Program Θk Empty := calls [(40, leaf)] (steps [once (.write (.var 40) (datum 6)), withUnit 5 60 (once (.write (.var 60) (datum 3))), once (.readV (.var x)) (some 62), ok 1 0]) []

/-- B5-T20: before the O13, the leaf 12 of the unit has a content in `V`, and it is one of the leaves that this O13 ends: the premises of `freed_untouched`. -/
theorem ending (m : Mach) : Walked (late 60) m (opening 6 ++ [.write 9 11 [6], .open 1,
      .write 10 12 [3]]) (fun σ => σ.st.V 12 = some 3 ∧ ContentLeaf Θk σ.st.S 12 ∧ FreedPlace σ.st.S.P 12 12 ∧ (Paths.pending (late 60) σ).map (eventOf · .none) = some (.free 12)) := by
  refine walked 37 [] ?_
  decide +kernel

/-- **The O13 of a unit ends the validity of each content that it had, and no later step touches this identity** (B5.6.2; B3.9.2; S1 §70), on every execution of a program: no write, no transfer, no read and no invalidation. -/
theorem freed_untouched {Θ : Contracts} {P : Program Θ Empty} {m : Mach} (hP : InitContract P) {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ₁ : Config (Ctl Θ Empty)} {st : RunState (Ctl Θ Empty)}
    {c p t : Nat} {o : Obs} {ls : List Label} {n : Option Nat} (hr₁ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₁ (.running σ)) (hs : Step P (Ext.empty Θ) m σ (.op c (.core (.free p t)) o ls n) (.running σ₁))
    (hr₂ : Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st) {l : Nat} (hc : ContentLeaf Θ σ.st.S l) (hl : FreedPlace σ.st.S.P p l) :
    EndsValidityV Θ (⟨.op c (.core (.free p t)) o ls n, σ.st, σ₁.st⟩ : Rec Θ Empty) l ∧ ∀ r ∈ records h₂ (sharedAt st), ¬ Touches Θ r l := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have hk : KInvCA σ.st.S := run_kInvCA hE hP.disjoint hr₁ (init_contentInv hP).1.kernel
  have hk₁ : KInvCA σ₁.st.S := run_kInvCA hE hP.disjoint (.cons hs (.nil _)) hk
  have hlt := hc.2.1.lt
  have hd : ¬ σ₁.st.S.flat.Usable l := by
    cases hs with
    | op _ _ _ hout => obtain ⟨res, hsucc, -⟩ := hout; exact fun hu => ((succ_usable hk hsucc hlt).1 hu).2 hl
  have hle := (run_counted hE (.cons hs (.nil _))).1.places
  exact ⟨⟨hc, hd⟩, fun r hr => ((dead_stays hP.disjoint hE Ext.empty_keepsIds hr₂ hk₁ (Nat.lt_of_lt_of_le hlt hle) hd).1 r hr).2.2.2⟩

/-- B5-T20: after the O13, a read of this leaf is refused at S1 §66.1: it is a refused request, and no step touches the leaf. On the steps, `freed_untouched` says it for every execution. -/
theorem late_contact (m : Mach) : Walked (late 60) m (opening 6 ++ [.write 9 11 [6], .open 1, .write 10 12 [3], .free 12]) (Refuses (late 60) (.read 10 12) (66, 1, 1)) := by
  refine walked 41 [] ?_
  decide +kernel

/-- The twin: an independent place is read. -/
theorem late_apart (m : Mach) : Walked (late 40) m (opening 6 ++ [.write 9 11 [6], .open 1, .write 10 12 [3], .free 12, .read 9 11, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 7) := by
  refine walked 65 [] ?_
  decide +kernel

/-! ## No observation after the boundary (B5-T18; B4.4.2) -/

/-- **From the boundary of a site to its O6 there are only ends of reservations and O1** (B4.4.2, phases 2 to 5; B5.5.3): no request of the elaboration observes a shared cell, a content or a cancellation there, and no transfer can leave it. The observations of a preparation are in the
evaluations before the boundary: `settled_locally` handles the error of one, and `looked_abandoned` propagates it. -/
theorem boundary_silent {Θ : Contracts} (g : Sig) (s : Site Θ Empty) : (∀ a ∈ s.protocol g, (∃ o, a.1 = .release o) ∨ ∃ o m, a.1 = .derive o m) ∧ s.beyond g = .seq .skip (Site.line (s.protocol g) (.call (s.call g))) := by
  refine ⟨fun a ha => ?_, rfl⟩
  unfold Site.protocol at ha
  simp only [List.mem_append, List.mem_map] at ha
  rcases ha with ⟨w, -, rfl⟩ | ⟨w, -, rfl⟩ | ⟨t, -, rfl⟩ | ⟨t, -, rfl⟩
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩
  · exact .inr ⟨_, _, rfl⟩

/-! ## The identities that a request cites (B5-T08; B5.11.4) -/

/-- The entry takes and ends `k` observations of the device before its call: the result authority is then `5 + k`, and the places are the same. The function returns an error, and its `defer` writes a place of its own. -/
def renumbered (k : Nat) : Program Θk Empty := scene [pair] [body [(41, leaf)] (steps [always 1 (once (.write (.var 41) (datum 1))), err 9 1])]
  (.seq (steps (List.replicate k (.seq (once (.derive (.var 2) .observe) (some 70)) (once (.release (.var 70))))))
    (.seq (({ fn := 40, args := [{ param := 0, opd := .var 2, held := 22, taken := 23 }], dest := some ⟨.var 3, 20⟩ } : SiteK).plan (body [(41, leaf)] .skip).sig) (once (.readV (.var 4)) (some 21))))

/-- What an action could ask, for the result authority `r`: an O5 on the place `x`, designated by the authority `a`, with the anchor `y`, a right over the place `z`. The kernel accepts it, and `ok` is the answer of the discipline. -/
def AsksAnchor (r a x y z : Nat) (ok : Bool) (σ : Config (Ctl Θk Empty)) : Prop :=
  Check 0 (.depend a x y : Demand Θk) σ.st.S σ.st.V ∧ OptP (σ.Q 0) (fun q => decide (Disciplined r (σ.st.S.view 0) q.env (.head (.depend (.lit (.desig a x)) (.lit (.desig y z))) : Ask Θk Empty) [[]]) = ok) False

instance (r a x y z : Nat) (ok : Bool) (σ : Config (Ctl Θk Empty)) : Decidable (AsksAnchor r a x y z ok σ) := by unfold AsksAnchor; infer_instance

/-- B5-T08, B5.3.3, B4.6.2, at the first request of the `defer`, with the error prepared: an O5 on the leaf 5 of the destination, with the root authority 2 of a place of the entry as anchor, exercises the result authority 5; an O5 on the place 11 of the frame that cites this authority as its
anchor does not exercise it and is refused too. The kernel accepts both. The same O5 with the anchor 2 is disciplined. The authority 5 and the place 5 have one number. -/
theorem action_anchors (m : Mach) : Walked (renumbered 0) m (opening 6 ++ [.write 8 10 [9], .write 8 9 [2]]) (fun σ => AsksAnchor 5 5 5 2 2 false σ ∧ AsksAnchor 5 9 11 5 3 false σ ∧ AsksAnchor 5 9 11 2 2 true σ) := by
  refine walked 51 [] ?_
  decide +kernel

/-- The same places with other authorities: the result authority is 7, which is the number of no place of the destination. The three answers are the same (B5.11.4). -/
theorem action_renumbered (m : Mach) : Walked (renumbered 2) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .release 4, .derive 2 2 .observe, .release 5, .derive 2 2 .observe, .derive 3 3 .modify, .enter [6, 7] 6,
      .write 8 6 [0], .write 10 10 [9], .write 10 9 [2]] (fun σ => AsksAnchor 7 7 5 2 2 false σ ∧ AsksAnchor 7 11 11 7 3 false σ ∧ AsksAnchor 7 11 11 2 2 true σ) := by
  refine walked 61 [] ?_
  decide +kernel

/-- B5-T08, B5.3.3: the action writes its own place only, and the whole error is delivered. -/
theorem delivered_after (m : Mach) : Walked (renumbered 0) m (opening 6 ++ [.write 8 10 [9], .write 8 9 [2], .write 9 11 [1], .move 8 8 5 3, .exit, .read 3 4, .exit]) (Over 2) := by
  refine walked 63 [] ?_
  decide +kernel

/-- The same with the other authorities. -/
theorem delivered_renumbered (m : Mach) : Walked (renumbered 2) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .release 4, .derive 2 2 .observe, .release 5, .derive 2 2 .observe, .derive 3 3 .modify, .enter [6, 7] 6,
      .write 8 6 [0], .write 10 10 [9], .write 10 9 [2], .write 11 11 [1], .move 10 8 7 3, .exit, .read 3 4, .exit] (Over 2) := by
  refine walked 73 [] ?_
  decide +kernel

/-- An O5 whose anchor is the result authority 7 cites it; with another anchor it does not, even on the place 7, and neither does an O13 whose opaque token is 7, on the place 7: a number of a place, or a token, is no use of the authority of this number. -/
theorem cites_authorities : (.depend 3 7 7 : Demand Θk).Cites 7 ∧ ¬ (.depend 3 7 4 : Demand Θk).Cites 7 ∧ ¬ (.free 7 7 : Demand Θk).Cites 7 ∧ ¬ (.write 3 7 [1] : Demand Θk).Cites 7 := by decide

/-- In the configuration `σ`, an O6 that yields the authority 5 is legal, then the O7 of the new frame without a transfer is, and the authority, active in between, is not after it. -/
abbrev ExtinguishedAt (σ : Config (Ctl Θk Empty)) : Prop :=
  let st₁ := effect 0 (.enter [5] leaf : Demand Θk) .none σ.st
  Check 0 (.enter [5] leaf : Demand Θk) σ.st.S σ.st.V ∧ Check 0 (.exit : Demand Θk) st₁.S st₁.V ∧ (st₁.S.A[5]?).map (·.active) = some true ∧ ((effect 0 (.exit : Demand Θk) .none st₁).S.A[5]?).map (·.active) = some false

/-- At the kernel, an O6 that yields a result authority, followed by an O7 without a transfer, extinguishes it (S1 §73; B4.6.1): the state before the call of `plainly`, a frame of one leaf, then its exit. An ordinary invocation that owes a result does not do so: after its body, its next request is the
final O4 (`cut_before`, `cut_never`). -/
theorem undelivered_exit (m : Mach) : Walked (plainly) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .derive 3 3 .modify] ExtinguishedAt := by
  refine walked 18 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Scenes
