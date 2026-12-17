import Ern.ControlFlow.B6.WBase

/-!
# B6 — witnesses of the common construction (B6.2, B6.3, B6.4; B5.4, B5.5)

Verdicts of the kernel on plans produced by the elaborator of B6.3.2, with the correspondence
checks of block B6, and the restated hand-written verdicts of the joined witness files
`b6-temoins-etape2.lean` (B6.18) and `b6-temoins-etape4.lean`. A verdict on a hand-written
sequence is named as such.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6.W

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2.Lot14
open Ern.ControlFlow.B6
open Ern.ControlFlow.B4 (Obs obs observe KOp KMode)

/-! ## The five initializers, named and anonymous (B6.2.1–B6.2.3, B6.3.1, B6.3.2) -/

/-- Sources `0`–`3` written, an aggregate `4` of leaves `5`–`9`. -/
def pre5 : List Op :=
  [.enter [] [lf, lf, lf, lf, lf, pt 4, pt 4, pt 4, pt 4, pt 4], .write 0 [0], .write 1 [1],
   .write 2 [2], .write 3 [3]]

/-- A nested production that creates an authority, reads through it, ends it and writes the
field leaf `9`. -/
def nestP : List SStep :=
  [⟨.derive (.abs 0) [.abs 0] .observe, .other, [⟨.abs 0, [], .observe, [.abs 0]⟩]⟩,
   ⟨.read (.auth 0 0) [.abs 0], .other, [⟨.auth 0 0, [], .observe, [.abs 0]⟩]⟩,
   ⟨.release (.auth 0 0), .other, [⟨.auth 0 0, [], .observe, [.abs 0]⟩]⟩,
   ⟨.write (.abs 4) [.abs 9], .other, [⟨.abs 4, [], .modify, [.abs 9]⟩]⟩]

/-- The instance of the binding `n` in activation `0`. -/
def bi (n : Nat) : BInst := ⟨n, 0⟩

/-- The bindings `0`–`3` of activation `0` designate the sources `0`–`3` through their roots. -/
def be5 : BEnv := fun x =>
  if x.act = 0 ∧ x.decl < 4 then some (.abs x.decl, [], [.abs x.decl], .abs x.decl) else none

/-- The leaf `n` of the aggregate `4`. -/
def dl (n : Nat) : Dest := ⟨.abs n, [.abs n], .abs 4⟩

/-- A named aggregate with the five initializers, the nested production between two pointer
fields. -/
def named5 : List Init := [.copy (bi 0), .move (bi 1), .nested 0, .mut (bi 3), .obs (bi 2)]

/-- Its destinations. -/
def ds5 : List Dest := [dl 5, dl 6, dl 9, dl 8, dl 7]

/-- The same construction as an anonymous environment: four written initializers, the binding `2`
referenced by the body only. -/
def site5 : Site := ⟨[.copy (bi 0), .move (bi 1), .nested 0, .mut (bi 3)], [bi 0, bi 1, bi 2, bi 3]⟩

/-- A body reading the bindings `2` and `0`, the binding `2` twice. -/
def body5 : Body := ⟨[⟨bi 2, false⟩, ⟨bi 0, false⟩, ⟨bi 2, false⟩], [7]⟩

/-- The same references permuted, without duplicate, and another expression list. -/
def body5' : Body := ⟨[⟨bi 0, false⟩, ⟨bi 2, false⟩], [1, 2, 3]⟩

/-- The plan of the named aggregate. -/
def plan5 : Option (List SStep) := namedPlan 0 0 0 be5 (fun _ => nestP) named5 ds5

/-- **One elaborator for the named aggregate and the anonymous environment** (B6.3.1, B6.3.2;
B6.2.2, B6.2.3). The environment of `site5` resolves to the schema of `named5` (the implicit
observation of the binding `2` after the written initializers); its plan is the plan of the named
aggregate, for both bodies; the plan has sixteen steps and the kernel accepts it after `pre5`;
both traces pass the witness correspondence, the discipline with own storage and the own storage
correspondence. -/
theorem named_and_anonymous_literals_share_one_plan :
    resolve site5 body5.occs = named5 ∧ resolve site5 body5'.occs = named5 ∧
    envPlan 0 0 0 be5 (fun _ => nestP) site5 body5 ds5 = plan5 ∧
    envPlan 0 0 0 be5 (fun _ => nestP) site5 body5' ds5 = plan5 ∧
    plan5.map List.length = some 16 ∧
    plan5.bind (fun p => ck pre5 p [⟨⟨0, 0, 4⟩, 7⟩]) = some (16, .done, true, true, true) ∧
    (envPlan 0 0 0 be5 (fun _ => nestP) site5 body5 ds5).bind
      (fun p => ck pre5 p [⟨⟨0, 0, 4⟩, 7⟩]) = some (16, .done, true, true, true) := by
  and_intros <;> decide +kernel

/-- The rendered plan of the named aggregate: positions in field order (the copy, the reservation
of the move, the nested production, the reservations of `&mut` and `&x`), then the `O3` of the
reservations to replace, the `O1 Modify` in the same order, the `O4` and the `O8` in field order.
The reservations released are the identities the kernel created (`5` and `7`), not counted from
the fields. -/
theorem plan_of_the_five_initializers :
    plan5.bind (fun p => (stB pre5 p).map kopsOf) = some
      [.read 0 [0], .write 4 [5], .derive 1 [1] .observe, .derive 0 [0] .observe, .read 6 [0],
       .release 6, .write 4 [9], .derive 3 [3] .observe, .derive 2 [2] .observe, .release 5,
       .release 7, .derive 1 [1] .modify, .derive 3 [3] .modify, .transfer 1 6, .store 10 8,
       .store 8 7] := by
  and_intros <;> decide +kernel

/-- **Formation** (B6.2.2): a body that writes the binding `2`, captured by implicit observation,
is refused before any kernel step; with `&mut` written at the site and a `Modify` receiver it is
admitted; under an `Observe` receiver it is refused. -/
def site5m : Site := ⟨[.copy (bi 0), .move (bi 1), .nested 0, .mut (bi 3), .mut (bi 2)],
  [bi 0, bi 1, bi 2, bi 3]⟩

/-- A body writing the binding `2`. -/
def bodyW : Body := ⟨[⟨bi 2, true⟩], []⟩

theorem writing_through_an_observation_capture_is_refused_at_formation :
    formOK site5 bodyW .modify = false ∧ writeOK (resolve site5 bodyW.occs) bodyW.occs = false ∧
    formOK site5m bodyW .modify = true ∧ formOK site5m bodyW .observe = false ∧
    formOK site5 body5 .observe = true := by
  and_intros <;> decide +kernel

/-! ## Two activations of one construction site (B6.2.1) -/

/-- Sources `0` and `1`, two environments `2` (leaf `3`) and `4` (leaf `5`). -/
def preAct : List Op := [.enter [] [lf, lf, lf, pt 2, lf, pt 4], .write 0 [0], .write 1 [1]]

/-- In activation `a`, the binding `0` designates the source `a`. -/
def beAct (a : Nat) : BEnv := fun x =>
  if x = ⟨0, a⟩ then some (.abs a, [], [.abs a], .abs a) else none

/-- The construction site in activation `a`: no written initializer, the binding `0` of that
activation in scope. -/
def siteAct (a : Nat) : Site := ⟨[], [⟨0, a⟩]⟩

/-- Its body reads the binding. -/
def bodyAct (a : Nat) : Body := ⟨[⟨⟨0, a⟩, false⟩], []⟩

/-- The two activations, each with its own environment. -/
def pAct : List SStep :=
  ((envPlan 0 0 0 (beAct 0) (fun _ => []) (siteAct 0) (bodyAct 0) [⟨.abs 3, [.abs 3], .abs 2⟩]).getD []) ++
  ((envPlan 0 1 2 (beAct 1) (fun _ => []) (siteAct 1) (bodyAct 1) [⟨.abs 5, [.abs 5], .abs 3⟩]).getD [])

/-- **Two activations give two environments of distinct identities** (B6.2.1): the two captures
are the fresh identities `4` and `5`, stored in their own environments; the plan is accepted with
its checks. On independent supports, the end of the first environment ends its capture (a read
through it is then rejected) and leaves the other one usable, and the first source writable. -/
theorem two_activations_give_two_environments :
    ck preAct pAct [⟨⟨0, 0, 0⟩, 3⟩, ⟨⟨0, 1, 0⟩, 5⟩] = some (4, .done, true, true, true) ∧
    (stB preAct pAct).map (fun t => (t.madeA 0, t.madeA 2)) = some ([4], [5]) ∧
    (stB preAct pAct).map kopsOf =
      some [.derive 0 [0] .observe, .store 4 3, .derive 1 [1] .observe, .store 5 5] ∧
    obs (preAct ++ [.derive 0 [0] .observe, .store 4 3, .derive 1 [1] .observe, .store 5 5,
      .endUse 2, .read 5 [1]]) = .accepted 9 ∧
    obs (preAct ++ [.derive 0 [0] .observe, .store 4 3, .derive 1 [1] .observe, .store 5 5,
      .endUse 2, .read 4 [0]]) = .stopped 8 .reject ∧
    obs (preAct ++ [.derive 0 [0] .observe, .store 4 3, .derive 1 [1] .observe, .store 5 5,
      .endUse 2, .write 0 [0]]) = .accepted 9 := by
  and_intros <;> decide +kernel

/-! ## Two observation fields in both orders (B6.2.2 [P]) -/

/-- Two sources `0` and `1`, and an environment `2` of parts `3` and `4` (hand-written prefix of
the design document). -/
def twoSources : List Op := [.enter [] [lf, lf, lf, pt 2, pt 2], .write 0 [0], .write 1 [1]]

/-- Two observation fields in field order (hand-written). -/
def fieldOrder : List Op :=
  twoSources ++ [.derive 0 [0] .observe, .derive 1 [1] .observe, .store 3 3, .store 4 4]

/-- The same two fields with the acquisitions exchanged (hand-written). -/
def exchanged : List Op :=
  twoSources ++ [.derive 1 [1] .observe, .derive 0 [0] .observe, .store 4 3, .store 3 4]

/-- Each reservation stored in the leaf prescribed for the other (hand-written). -/
def wrongLeaf : List Op :=
  twoSources ++ [.derive 0 [0] .observe, .derive 1 [1] .observe, .store 3 4, .store 4 3]

/-- Restated from `B6W2.observation_fields_in_both_orders_and_in_the_wrong_leaf` of `b6-temoins-etape4.lean` (hand-written sequences): the two orders are
accepted and give the same verdicts once both fields are stored; after a single acquisition a
write to the second source tells them apart; the kernel accepts the storage of each reservation
in the leaf prescribed for the other. -/
theorem observation_fields_in_both_orders_and_in_the_wrong_leaf :
    obs fieldOrder = .accepted 7 ∧ obs exchanged = .accepted 7 ∧ obs wrongLeaf = .accepted 7 ∧
    obs (twoSources ++ [.derive 0 [0] .observe, .write 1 [1]]) = .accepted 5 ∧
    obs (twoSources ++ [.derive 1 [1] .observe, .write 1 [1]]) = .stopped 4 .reject ∧
    obs (fieldOrder ++ [.write 0 [0]]) = .stopped 7 .reject ∧
    obs (exchanged ++ [.write 0 [0]]) = .stopped 7 .reject ∧
    obs (fieldOrder ++ [.read 3 [0], .read 4 [1], .release 3, .write 0 [0], .write 1 [1]]) =
      .stopped 11 .reject ∧
    obs (exchanged ++ [.read 4 [0], .read 3 [1], .release 4, .write 0 [0], .write 1 [1]]) =
      .stopped 11 .reject := by
  and_intros <;> decide +kernel

/-- The two orders, elaborated: the schema `[&x₀ → 3, &x₁ → 4]` and its permutation. -/
def ordA : List LField := [obsF 0 3 2, obsF 1 4 2]

/-- The permuted schema. -/
def ordB : List LField := [obsF 1 4 2, obsF 0 3 2]

/-- **Commutation of two adjacent observation fields, on this instance** (B6.2.2 [P]). The
elaborator gives the operations of `fieldOrder`, and for the permuted schema the acquisitions of
`exchanged` with its two `O8` in the field order of that schema; both are accepted with their checks; the final
views (frames, every authority with its activity, holder, own mode, origin and footprint, every
place with its initialization, anchors and leaves) are equal once the two fresh identities `3`
and `4` are exchanged, in both directions, with the same number of authorities. This is a
computed instance, not a freedom of reordering: after one acquisition the two orders are told
apart (`observation_fields_in_both_orders_and_in_the_wrong_leaf`). -/
theorem two_observation_fields_commute_up_to_renaming :
    (stB twoSources (elabLit6 0 0 0 ordA)).map kopsOf =
      some [.derive 0 [0] .observe, .derive 1 [1] .observe, .store 3 3, .store 4 4] ∧
    (stB twoSources (elabLit6 0 0 0 ordB)).map kopsOf =
      some [.derive 1 [1] .observe, .derive 0 [0] .observe, .store 3 4, .store 4 3] ∧
    ck twoSources (elabLit6 0 0 0 ordA) [⟨⟨0, 0, 0⟩, 3⟩, ⟨⟨0, 0, 1⟩, 4⟩] =
      some (4, .done, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 ordB) [⟨⟨0, 0, 1⟩, 3⟩, ⟨⟨0, 0, 0⟩, 4⟩] =
      some (4, .done, true, true, true) ∧
    (do
      let a ← stB twoSources (elabLit6 0 0 0 ordA)
      let b ← stB twoSources (elabLit6 0 0 0 ordB)
      return (swapV 3 4 (lastV a) == lastV b, swapV 3 4 (lastV b) == lastV a,
        (lastV a).auths.length == (lastV b).auths.length, lastV a == lastV b)) =
      some (true, true, true, false) := by
  and_intros <;> decide +kernel

/-! ## Own storage (B6.3.3, B6.3.4) -/

/-- The reservation itself is stored (hand-written). -/
def ownStore : List Op :=
  [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 2 1]

/-- The reservation is released and a second observation is derived and stored (hand-written). -/
def rederived : List Op :=
  [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .release 2, .derive 0 [0] .observe,
   .store 3 1]

/-- Restated from B6.18, witness 3; `B6W1.storing_the_reservation_or_deriving_again_give_the_same_verdicts` of `b6-temoins-etape2.lean` (hand-written sequences): both sequences are
accepted and give the same verdicts afterwards; the second has two more operations. -/
theorem storing_the_reservation_or_deriving_again_give_the_same_verdicts :
    obs ownStore = .accepted 4 ∧ obs rederived = .accepted 6 ∧
    obs (ownStore ++ [.write 0 [0]]) = .stopped 4 .reject ∧
    obs (rederived ++ [.write 0 [0]]) = .stopped 6 .reject ∧
    obs (ownStore ++ [.read 2 [0], .release 2, .write 0 [0]]) = .accepted 7 ∧
    obs (rederived ++ [.read 3 [0], .release 3, .write 0 [0]]) = .accepted 9 := by
  and_intros <;> decide +kernel

/-- The elaborated `&x` field of `ownStore`: one `O1 Observe` and the `O8` of that authority, no
`O3` and no second `O1`. -/
theorem own_storage_is_one_derivation_and_its_store :
    (elabLit6 0 0 0 [.obs (.abs 0) [] [.abs 0] (.abs 1) (.abs 1)]).map (·.op) =
      [.derive (.abs 0) [.abs 0] .observe, .store (.auth 0 0) (.abs 1)] ∧
    (elabLit6 0 0 0 [.obs (.abs 0) [] [.abs 0] (.abs 1) (.abs 1)]).map (·.role) =
      [.acquire ⟨0, 0, 0⟩, .ownEnd ⟨0, 0, 0⟩ .store] ∧
    ck [.enter [] [lf, lf], .write 0 [0]] (elabLit6 0 0 0 [.obs (.abs 0) [] [.abs 0] (.abs 1) (.abs 1)])
      [⟨⟨0, 0, 0⟩, 1⟩] = some (2, .done, true, true, true) := by
  and_intros <;> decide +kernel

/-- A plan of the schema `ordA` that stores each reservation in the other field's leaf, with
witnesses that match its operations. -/
def crossed : List SStep := elabLit6 0 0 0 [obsF 0 4 2, obsF 1 3 2]

/-- A second field whose `O1` uses the reservation of the first one as its source. -/
def provider : List SStep :=
  [⟨.derive (.abs 0) [.abs 0] .observe, .acquire ⟨0, 0, 0⟩, [⟨.abs 0, [], .observe, [.abs 0]⟩]⟩,
   ⟨.derive (.auth 0 0) [.abs 0] .observe, .acquire ⟨0, 0, 1⟩,
     [⟨.auth 0 0, [], .observe, [.abs 0]⟩]⟩,
   ⟨.store (.auth 0 0) (.abs 3), .ownEnd ⟨0, 0, 0⟩ .store,
     [⟨.auth 0 0, [], .observe, [.abs 0]⟩, ⟨.abs 2, [], .modify, [.abs 3]⟩]⟩,
   ⟨.store (.auth 1 0) (.abs 4), .ownEnd ⟨0, 0, 1⟩ .store,
     [⟨.auth 1 0, [], .observe, [.abs 0]⟩, ⟨.abs 2, [], .modify, [.abs 4]⟩]⟩]

/-- An independent provider created by a nested production, then observed by a field. -/
def indep : List LField :=
  [.nested [⟨.derive (.abs 0) [.abs 0] .observe, .other, [⟨.abs 0, [], .observe, [.abs 0]⟩]⟩],
   .obs (.auth 0 0) [] [.abs 0] (.abs 3) (.abs 2)]

/-- **The four rows of B6.3.4** (B6.3.4). Prescribed leaf: accepted with every check.
Another leaf valid for `O8`: accepted by the kernel, witnesses and discipline pass, the own
storage correspondence refuses it. A reservation used as the provider of another field: accepted
by the kernel, refused by the discipline (designation of a due reservation). An independent
provider created during the preparation: admitted. -/
theorem own_storage_four_rows :
    ck twoSources (elabLit6 0 0 0 ordA) [⟨⟨0, 0, 0⟩, 3⟩, ⟨⟨0, 0, 1⟩, 4⟩] =
      some (4, .done, true, true, true) ∧
    ck twoSources crossed [⟨⟨0, 0, 0⟩, 3⟩, ⟨⟨0, 0, 1⟩, 4⟩] = some (4, .done, true, true, false) ∧
    (stB twoSources crossed).map kopsOf =
      some [.derive 0 [0] .observe, .derive 1 [1] .observe, .store 3 4, .store 4 3] ∧
    ck twoSources provider [⟨⟨0, 0, 0⟩, 3⟩, ⟨⟨0, 0, 1⟩, 4⟩] = some (4, .done, true, false, true) ∧
    ck twoSources (elabLit6 0 0 0 indep) [⟨⟨0, 0, 1⟩, 3⟩] = some (3, .done, true, true, true) := by
  and_intros <;> decide +kernel

/-- An environment observing its whole place `2` (leaves `3` and `4`), stored in its leaf `3`. -/
def selfF : LField := .obs (.abs 2) [] [.abs 3, .abs 4] (.abs 3) (.abs 2)

/-- **A refused `O8` request still corresponds** (B6.3.4 (i)): the kernel rejects the own storage
of a reservation that covers its target; the request has the prescribed occurrence, identity,
leaf and frame, and passes the checks on its operands. An environment that observes another of
its parts is built. -/
theorem refused_own_storage_request_corresponds :
    ck twoSources (elabLit6 0 0 0 [selfF]) [⟨⟨0, 0, 0⟩, 3⟩] =
      some (1, .refused (.store 3 3) .reject, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 [.obs (.abs 2) [] [.abs 4] (.abs 3) (.abs 2)]) [⟨⟨0, 0, 0⟩, 3⟩] =
      some (2, .done, true, true, true) := by
  and_intros <;> decide +kernel

/-- **An interruption before the `O8` makes no storage due** (B6.3.4, B6.4.1): the literal
interrupted after its first field withdraws the reservation by its own `O3`; no `O8` happens; the
checks pass. -/
theorem interrupted_literal_owes_no_storage :
    ck twoSources (elabLitInt 0 0 0 [obsF 0 3 2,
      .nested [⟨.write (.abs 1) [.abs 1], .other, [⟨.abs 1, [], .modify, [.abs 1]⟩]⟩],
      obsF 1 4 2] 1 1) [⟨⟨0, 0, 0⟩, 3⟩] = some (3, .done, true, true, true) ∧
    (stB twoSources (elabLitInt 0 0 0 [obsF 0 3 2,
      .nested [⟨.write (.abs 1) [.abs 1], .other, [⟨.abs 1, [], .modify, [.abs 1]⟩]⟩],
      obsF 1 4 2] 1 1)).map kopsOf = some [.derive 0 [0] .observe, .write 1 [1], .release 3] := by
  and_intros <;> decide +kernel

/-! ## Replacements (B6.3.2, B6.3.5; B5.4.1) -/

/-- A source `0` and an environment `1` of parts `2` and `3` (hand-written prefix). -/
def oneSource : List Op := [.enter [] [lf, lf, pt 1, pt 1], .write 0 [0]]

/-- Restated from `B6W2.modify_pointer_field_replaces_its_reservation` of `b6-temoins-etape4.lean` (hand-written sequences). -/
theorem modify_pointer_field_replaces_its_reservation :
    obs (oneSource ++ [.derive 0 [0] .observe, .release 2, .derive 0 [0] .modify, .store 3 2,
      .write 3 [0]]) = .accepted 7 ∧
    obs (oneSource ++ [.derive 0 [0] .observe, .derive 0 [0] .modify]) = .stopped 3 .reject ∧
    obs (oneSource ++ [.derive 0 [0] .observe, .derive 0 [0] .observe, .release 2, .release 3,
      .derive 0 [0] .modify, .derive 0 [0] .modify]) = .stopped 7 .reject ∧
    obs (oneSource ++ [.derive 0 [0] .observe, .derive 0 [0] .observe, .release 3,
      .derive 0 [0] .modify]) = .stopped 5 .reject ∧
    obs (oneSource ++ [.derive 0 [0] .observe, .derive 0 [0] .observe, .release 3, .release 2,
      .write 0 [0]]) = .accepted 7 := by
  and_intros <;> decide +kernel

/-- **First refusals of the elaborated replacements** (B6.3.2, B6.3.5; B5.4.1), on the states
the plan reaches. `&mut x`: accepted. Two `&mut` fields of one source: the second `O1 Modify`.
`&x` and `&mut x` of one source, in both orders: the `O1 Modify`, under the reservation the
observation field keeps. `move x` and `&x` of one source: the `O1 Modify`. Distinct sources:
accepted. -/
theorem elaborated_replacements_first_refusals :
    ck twoSources (elabLit6 0 0 0 [mutF 0 3 2]) [] = some (4, .done, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 [mutF 0 3 2, mutF 0 4 2]) [] =
      some (5, .refused (.derive 0 [0] .modify) .reject, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 [obsF 0 3 2, mutF 0 4 2]) [] =
      some (3, .refused (.derive 0 [0] .modify) .reject, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 [mutF 0 3 2, obsF 0 4 2]) [] =
      some (3, .refused (.derive 0 [0] .modify) .reject, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 [moveF 0 3 2, obsF 0 4 2]) [] =
      some (3, .refused (.derive 0 [0] .modify) .reject, true, true, true) ∧
    ck twoSources (elabLit6 0 0 0 [mutF 0 3 2, mutF 1 4 2]) [] =
      some (8, .done, true, true, true) := by
  and_intros <;> decide +kernel

/-- A source `0` of parts `1` and `2`, split into two `Modify` authorities `2` and `3`, and an
environment `3` of parts `4` and `5`. -/
def preParts : List Op := [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1, 2],
  .split 0 [[1], [2]]]

/-- **Disjoint parts of one place** (B6.3.2; S1 §61): two `&mut` fields over the two parts that
`O2` distributed are accepted; over one part, the second `O1 Modify` is refused. A whole transfer
of a partially initialized aggregate is refused; the transfer of its initialized field is accepted
(S1 §63.3, hand-written). -/
theorem disjoint_parts_and_partial_transfers :
    obs preParts = .accepted 3 ∧
    ck preParts (elabLit6 0 0 0 [.mut (.abs 2) [] [.abs 1] (.abs 4) (.abs 1),
      .mut (.abs 3) [] [.abs 2] (.abs 5) (.abs 1)]) [] = some (8, .done, true, true, true) ∧
    ck preParts (elabLit6 0 0 0 [.mut (.abs 2) [] [.abs 1] (.abs 4) (.abs 1),
      .mut (.abs 2) [] [.abs 1] (.abs 5) (.abs 1)]) [] =
      some (5, .refused (.derive 2 [1] .modify) .reject, true, true, true) ∧
    obs [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1], .transfer 0 3] =
      .stopped 2 .reject ∧
    obs [.enter [] [lf, pt 0, pt 0, lf, pt 3, pt 3], .write 0 [1], .transfer 1 4] =
      .accepted 3 := by
  and_intros <;> decide +kernel

/-! ## Fresh identities after a nested production (B6.3.4; B5.11.4) -/

/-- A direct move of the place `s` into the root place `d`. -/
def mvF (s d : Nat) : LField := .move (.abs s) [] [.abs s] (.abs s) (.abs d) (.abs d) [.abs d]

/-- A nested production that creates an authority and ends it. -/
def bal : List SStep :=
  [⟨.derive (.abs 1) [.abs 1] .observe, .other, [⟨.abs 1, [], .observe, [.abs 1]⟩]⟩,
   ⟨.release (.auth 0 0), .other, [⟨.auth 0 0, [], .observe, [.abs 1]⟩]⟩]

/-- The nested production of B5.11.4: an observation of
the leaf `1`, of identity `k` in the plan of block B5, released at once. -/
def balanced5 (k : Nat) : List (Ern.ControlFlow.B4.PStep Nat) :=
  [⟨.derive 1 [1] .observe, .body, []⟩, ⟨.release k, .body, []⟩]

/-- **The literal that `elabLit` misnumbers** (B5.11.4): two direct moves around a nested
production that creates an authority. The plan of block B5 releases `4` and `5` and its run is
rejected at step `8` (`elabLit`, unchanged); the plan of the elaborator of B6, instantiated by the
identities the kernel creates, releases `4` and `6` and is accepted with its checks. -/
theorem nested_production_does_not_shift_the_identities :
    obs (Ern.ControlFlow.B5.W.litOps
      [.move 0 [0] 0 2, .nested (balanced5 5), .move 1 [1] 1 3]) =
      .stopped 8 .reject ∧
    ck Ern.ControlFlow.B5.W.pre (elabLit6 0 0 0 [mvF 0 2, .nested bal, mvF 1 3]) [] =
      some (10, .done, true, true, true) ∧
    (stB Ern.ControlFlow.B5.W.pre (elabLit6 0 0 0 [mvF 0 2, .nested bal, mvF 1 3])).map kopsOf =
      some [.derive 0 [0] .observe, .derive 1 [1] .observe, .release 5, .derive 1 [1] .observe,
        .release 4, .release 6, .derive 0 [0] .modify, .derive 1 [1] .modify, .transfer 0 2,
        .transfer 1 3] := by
  and_intros <;> decide +kernel

end Ern.ControlFlow.B6.W
