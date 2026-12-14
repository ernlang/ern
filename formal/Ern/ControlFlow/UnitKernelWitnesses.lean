import Ern.ControlFlow.UnitQuiescent
import Ern.Corpus.Runner

/-!
# Scopes with automatic storage: witnesses on the kernel

Concrete executions of the frozen kernel of `specs/ERN_Memory_Model_Specification_v0.1.md`
(§62–§75) for the units of block B2 of the control flow design text (B2.1.4, B2.1.5, B2.3.2,
B2.8.1, B2.8.3). Each run starts from `S3.init []` (§47) and is executed by the corpus executor;
`Runs` states that every step is `ok`, `OpRel … .reject` that the last step is rejected. A
witness establishes a verdict on one state and replaces no general statement; where a general
theorem applies, it is applied to the concrete step.

The test contract `kB` (§48): the places 2 to 7 are deallocable, through the deallocator 7; the
pinning obligations 0 and 1 are externally done. Places are numbered from 0 after the first
`enterFrame`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B2.Lot14

open Ern.MemoryModel.Access Ern.MemoryModel.Arena Ern.Corpus Ern.ControlFlow.B2

/-- A root leaf of a local shape (§72, §71.1). -/
abbrev lf : Option Nat × Nat := (none, 0)

/-- A leaf part of the shape element `p` (§72, §71.1). -/
abbrev pt (p : Nat) : Option Nat × Nat := (some p, 0)

/-- The test contract of the witnesses (§48): places 2 to 7 deallocable through 7, pinning
obligations 0 and 1 externally done. -/
def KB : KD :=
  { dealloc := [2, 3, 4, 5, 6, 7], compat := [(2, 7), (3, 7), (4, 7), (5, 7), (6, 7), (7, 7)],
    done := [0, 1] }

/-- The kernel contract of the witnesses (§48). -/
abbrev kB : K := KB.toK

/-- The kernel state after the run `os` from `S3.init []` (§47). -/
abbrev st (os : List Op) : S3 := (final kB [] os).kern

/-- The kernel state after the operation `o` from the state after the run `os`. -/
abbrev nx (os : List Op) (o : Op) : S3 := (next kB (final kB [] os) o).kern

/-- `WF3` and the invariants of §57 hold after every run (§57, §80). -/
theorem kinv {os : List Op} (h : Runs kB [] os) : KInv (st os) :=
  reachable_kinv (KD.ddSound KB) (by decide) h.reach

/-- A step of the executor rejected from the state after `os` (§58). -/
theorem rej {os : List Op} {o : Op} (h : verdictOf (lstep kB (final kB [] os) o) = .reject) :
    OpRel kB (final kB [] os) o .reject :=
  rejects (k := kB) h

/-! ## Runs of the annex -/

/-- Provider 0, slot 1 and a unit with the root 2 and the parts 3, 4, 5 (§71). -/
def c0 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf, pt 2, pt 2, pt 2]]

/-- `c0`, then a derived authority 3 over the leaf 4 stored in the part 3 (§61, §65). -/
def ptr : List Op := c0 ++ [.derive 2 [4] .observe, .store 3 3]

/-- The provider 0 written, before an allocation (§67). -/
def pre1 : List Op := [.enter [] [lf, lf], .write 0 [0]]

/-- Provider 0, slot 1 and a unit with the single leaf 2 (§71). -/
def u1 : List Op := pre1 ++ [.alloc 0 1 [lf]]

/-! ## Units (E38) and their provider -/

/-- **Witness: a unit and its provider** (B2.1.4, B2.1.5; §71). Before the allocation of `c0`,
the provider 0 and the slot 1 meet `ProviderOK`; after it, the place 2 is a unit of the slot 1,
with the places 2 to 5, the leaves 3 to 5, the size 4 and the load 4. -/
theorem witness_unit_c0 :
    Runs kB [] c0 ∧ ProviderOK (st pre1) 0 [1] ∧ IsUnit (st c0) [1] 2 ∧
      unitPlaces (st c0) 2 = [2, 3, 4, 5] ∧ unitLeaves (st c0) 2 = [3, 4, 5] ∧
      size (st c0) 2 = 4 ∧ load (st c0) [1] = 4 :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, by decide, by decide⟩

/-! ## Allocation (§71) -/

/-- **Witness: allocation for an `Uninit` owner** (§71, `ok` outcome; B2.1.5). The slot 1 is
`Uninit`; `alloc 0 1 [lf]` is `ok` and the facts of `alloc_ok_facts` hold on the step. -/
theorem witness_alloc_uninit_owner :
    Runs kB [] u1 ∧ (st pre1).I 1 = .uninit ∧
    AllocStep kB 0 1 [lf] (st pre1) (.ok (nx pre1 (.alloc 0 1 [lf]))) ∧
    (∀ l, l < (st pre1).P.length → (nx pre1 (.alloc 0 1 [lf])).I l = (st pre1).I l) ∧
    OwnedRoot (nx pre1 (.alloc 0 1 [lf])) (st pre1).P.length := by
  have h : AllocStep kB 0 1 [lf] (st pre1) (.ok (nx pre1 (.alloc 0 1 [lf]))) :=
    (oks (k := kB) (o := .alloc 0 1 [lf]) (by decide)).1
  have hf := alloc_ok_facts h
  exact ⟨runsTo (by decide), by decide, h, hf.1, hf.2.2.2.1⟩

/-! ## End of use (§69) -/

/-- **Witness: end of use of a never-written place** (§69, `ok` effect). `endUse 1` is `ok` on
the `Uninit` local 1; the facts of `endUse_ok_effects` hold on the step. -/
theorem witness_endUse_uninit :
    (st [.enter [] [lf, lf]]).I 1 = .uninit ∧
    EndUseStep kB 1 (st [.enter [] [lf, lf]]) (.ok (nx [.enter [] [lf, lf]] (.endUse 1))) ∧
    (nx [.enter [] [lf, lf]] (.endUse 1)).Usable 1 := by
  have hr : Runs kB [] [.enter [] [lf, lf]] := runsTo (by decide)
  have h : EndUseStep kB 1 (st [.enter [] [lf, lf]])
      (.ok (nx [.enter [] [lf, lf]] (.endUse 1))) :=
    (oks (k := kB) (o := .endUse 1) (by decide)).1
  exact ⟨by decide, h, (endUse_ok_effects (kinv hr).1 h).1⟩

/-- The local 0 moved into the local 1 (§63). -/
def mv : List Op := [.enter [] [lf, lf], .write 0 [0], .transfer 0 1]

/-- **Witness: end of use of a `Moved` place** (§69, `ok` effect; §63). After `transfer 0 1` the
leaf 0 is `Moved`; `endUse 0` is `ok`, and its leaf is `Uninit` afterwards. -/
theorem witness_endUse_moved :
    Runs kB [] mv ∧ (st mv).I 0 = .moved ∧
    EndUseStep kB 0 (st mv) (.ok (nx mv (.endUse 0))) ∧
    ∀ l ∈ footprint (st mv).P 0, (nx mv (.endUse 0)).I l = .uninit := by
  have hr : Runs kB [] mv := runsTo (by decide)
  have h : EndUseStep kB 0 (st mv) (.ok (nx mv (.endUse 0))) :=
    (oks (k := kB) (o := .endUse 0) (by decide)).1
  exact ⟨hr, by decide, h, (endUse_ok_effects (kinv hr).1 h).2.1⟩

/-- **Witness: end of use of an `Uninit` owner of live storage** (§69, `ok` effect; B2.1.5). The
slot 1 of `u1` is `Uninit` and owns the unit 2; `endUse 1` is `ok`, the unit 2 dies and is no
longer a unit, and the load of the slot falls from 1 to 0. -/
theorem witness_endUse_owner :
    EndUseStep kB 1 (st u1) (.ok (nx u1 (.endUse 1))) ∧
    (∀ q, OwnedIn (st u1).P 1 q → (nx u1 (.endUse 1)).dead q = true ∧
      ¬ (nx u1 (.endUse 1)).Usable q) ∧
    IsUnit (st u1) [1] 2 ∧ ¬ IsUnit (nx u1 (.endUse 1)) [1] 2 ∧
    load (st u1) [1] = 1 ∧ load (nx u1 (.endUse 1)) [1] = 0 := by
  have hr : Runs kB [] u1 := runsTo (by decide)
  have h : EndUseStep kB 1 (st u1) (.ok (nx u1 (.endUse 1))) :=
    (oks (k := kB) (o := .endUse 1) (by decide)).1
  exact ⟨h, (endUse_ok_effects (kinv hr).1 h).2.2.1, by decide, by decide, by decide, by decide⟩

/-! ## Repeating an end of use (§69) -/

/-- A repeated end of use from the result of an `ok` end of use: the effect is the identity by
`endUseEff_idem`; the preconditions are decided on the state (§69). -/
theorem endUse_again {s s' : S3} {p : Nat} (h : EndUseStep kB p s (.ok s'))
    (hpre : EndUsePre kB s' p) : EndUseStep kB p s' (.ok s') := by
  obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
  exact Guarded.ok_iff.2 ⟨hpre, (endUseEff_idem s p).symm⟩

/-- **Witness: repeating an end of use on three states** (§69; B2.8.1, step 4). After an `ok`
`endUse p`, a second `endUse p` is `ok` and leaves the state unchanged: for the never-written
local 1, for the slot 1 of `u1` with its unit, and for the part 5 of the unit of `ptr`. -/
theorem witness_endUse_repeat :
    EndUseStep kB 1 (nx [.enter [] [lf, lf]] (.endUse 1))
      (.ok (nx [.enter [] [lf, lf]] (.endUse 1))) ∧
    EndUseStep kB 1 (nx u1 (.endUse 1)) (.ok (nx u1 (.endUse 1))) ∧
    EndUseStep kB 5 (nx ptr (.endUse 5)) (.ok (nx ptr (.endUse 5))) :=
  ⟨endUse_again (oks (k := kB) (o := .endUse 1) (by decide)).1 (by decide),
   endUse_again (oks (k := kB) (o := .endUse 1) (by decide)).1 (by decide),
   endUse_again (oks (k := kB) (o := .endUse 5) (by decide)).1 (by decide)⟩

/-! ## The right of `free` (§70.3) -/

/-- **Witness: a stored derived authority over a unit blocks its `free`** (§70.3; B2.8.1,
steps 4–5). In `ptr`, the authority 3 over the leaf 4 is stored in the part 3 of the unit 2:
`free 2 7` is rejected; after `endUse 3` or `release 3`, it is `ok`. -/
theorem witness_free_stored :
    Runs kB [] ptr ∧ FreeStep kB 2 7 (st ptr) .reject ∧
    Runs kB [] (ptr ++ [.endUse 3, .free 2 7]) ∧ Runs kB [] (ptr ++ [.release 3, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- `c0`, then a derived authority 3 over the leaf 4 held by the frame (§61). -/
def fr : List Op := c0 ++ [.derive 2 [4] .observe]

/-- **Witness: a derived authority held by the frame blocks `free`** (§70.3). `free 2 7` is
rejected; `release 3` is `ok`, then `free 2 7` is `ok`. -/
theorem witness_free_frame :
    Runs kB [] fr ∧ FreeStep kB 2 7 (st fr) .reject ∧ Runs kB [] (fr ++ [.release 3, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide)⟩

/-- `ptr`, then the end of use of the part 3 that holds the authority 3 (§69). -/
def ptrE : List Op := ptr ++ [.endUse 3]

/-- **Witness: the right of `free` on a reachable state** (§70.3, §57). After `ptrE` the
preconditions of `free 2 7` hold; `freePre_right` and `free_covering_in_chain_reachable` apply. -/
theorem witness_free_right :
    Runs kB [] ptrE ∧ FreePre kB (st ptrE) 2 7 ∧ HasRight (st ptrE) .modify 2 ∧
    ∃ g, Grounds (st ptrE) .modify 2 g ∧ ∀ (j : Nat) (y : Authority), (st ptrE).A[j]? = some y →
      y.active = true → y.origin ≠ none → (∃ l ∈ footprint (st ptrE).P 2, l ∈ y.footprint) →
      RightChain (st ptrE) g j := by
  have hr : Runs kB [] ptrE := runsTo (by decide)
  have hp : FreePre kB (st ptrE) 2 7 := by decide
  exact ⟨hr, hp, freePre_right hp,
    free_covering_in_chain_reachable (KD.ddSound KB) (by decide) hr.reach hp⟩

/-! ## Anchors and roots (§64, §65, §69.3) -/

/-- **Witness: a dependency on the root of a unit blocks the end of use of a part** (§69.3,
§64). After `depend 4 2`, `endUse 3` is rejected; without it, `endUse 3` is `ok`; `free 2 7` stays
`ok` with it. -/
theorem witness_depend_root :
    Runs kB [] (c0 ++ [.depend 4 2]) ∧ EndUseStep kB 3 (st (c0 ++ [.depend 4 2])) .reject ∧
    Runs kB [] (c0 ++ [.endUse 3]) ∧ Runs kB [] (c0 ++ [.depend 4 2, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .endUse 3) (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- **Witness: the anchor a store creates is not a root** (§65 `ok` effect, §69.3). In `ptr` the
store of the authority 3 in the place 3 anchors 3 on the place 3 (`store_anchor`); `endUse 5` is
`ok` and `endUse 4` is rejected. -/
theorem witness_store_anchor :
    StoreStep 3 3 (st (c0 ++ [.derive 2 [4] .observe]))
      (.ok (nx (c0 ++ [.derive 2 [4] .observe]) (.store 3 3))) ∧
    (nx (c0 ++ [.derive 2 [4] .observe]) (.store 3 3)).D 3 =
      (st (c0 ++ [.derive 2 [4] .observe])).D 3 ++ [3] ∧
    Runs kB [] (ptr ++ [.endUse 5]) ∧ EndUseStep kB 4 (st ptr) .reject := by
  have h : StoreStep 3 3 (st (c0 ++ [.derive 2 [4] .observe]))
      (.ok (nx (c0 ++ [.derive 2 [4] .observe]) (.store 3 3))) :=
    (oks (k := kB) (o := .store 3 3) (by decide)).1
  exact ⟨h, (store_anchor h).1, runsTo (by decide), rej (o := .endUse 4) (by decide)⟩

/-! ## Empty derived authorities (§61, §69.2, §70.3) -/

/-- `c0`, then a derived authority 3 with an empty footprint (§61). -/
def em : List Op := c0 ++ [.derive 2 [] .observe]

/-- A local, then a derived authority 1 with an empty footprint, then the end of use of the
local (§61, §69). -/
def em1 : List Op := [.enter [] [lf], .derive 0 [] .observe, .endUse 0]

/-- **Witness: an empty derived authority** (§61, §69.2, §70.3). In `em`, `free 2 7` is rejected
and `endUse 3` is `ok`. In `em1`, `endUse 0` is `ok` and the derived authority 1 stays active. -/
theorem witness_empty_derived :
    Runs kB [] em ∧ FreeStep kB 2 7 (st em) .reject ∧ Runs kB [] (em ++ [.endUse 3]) ∧
    Runs kB [] em1 ∧ (st em1).Active 1 :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide), runsTo (by decide),
    by decide⟩

/-- A written local, a derived `Modify` authority 1 over it, then the end of use of the local
(§61, §69). -/
def md : List Op := [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify, .endUse 0]

/-- `md` with the release of the authority 1 before the end of use (§62, §69). -/
def mdR : List Op := [.enter [] [lf], .write 0 [0], .derive 0 [0] .modify, .release 1, .endUse 0]

/-- **Witness: end of use through a derived authority** (§69.2). In `md`, `endUse 0` is `ok`
through the authority 1, which stays active. In `mdR`, the authority 1 is released first; the end
of use is `ok` through the root and no derived authority is active. -/
theorem witness_endUse_derived :
    Runs kB [] md ∧ (st md).Active 1 ∧ Runs kB [] mdR ∧ ¬ (st mdR).Active 1 :=
  ⟨runsTo (by decide), by decide, runsTo (by decide), by decide⟩

/-! ## Stored authorities over the places of a frame (§65, §69.2, §70.3) -/

/-- A derived authority 2 over the local 0 stored in the local 1 (§65). -/
def a0 : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .observe, .store 2 1]

/-- **Witness: a stored authority over a local** (§65, §66, §67, §69.2, §73). After `a0`,
`read 2 [0]` is `ok`, `endUse 0` and `write 0 [0]` are rejected, and `exitFrame` is `ok`. -/
theorem witness_stored_local :
    Runs kB [] (a0 ++ [.read 2 [0]]) ∧ EndUseStep kB 0 (st a0) .reject ∧
    Write3Step 0 [0] (st a0) .reject ∧ Runs kB [] (a0 ++ [.exit]) :=
  ⟨runsTo (by decide), rej (o := .endUse 0) (by decide), rej (o := .write 0 [0]) (by decide),
    runsTo (by decide)⟩

/-- A unit 3 of the slot 1, written, with a derived authority 4 over it stored in the local 2
(§65, §71). -/
def e0 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf], .write 3 [3],
  .derive 3 [3] .observe, .store 4 2]

/-- A unit 3 of the slot 1 and a derived authority 4 over the local 2 stored in the local 0
(§65, §71). -/
def c155 : List Op := [.enter [] [lf, lf, lf], .write 0 [0], .alloc 0 1 [lf],
  .derive 2 [2] .observe, .store 4 0]

/-- **Witness: a unit's authority stored outside the unit** (§70.3, §69). In `e0`, `free 3 7` is
rejected; after `endUse 2`, it is `ok`. In `c155`, the stored authority covers no leaf of the unit
and `free 3 7` is `ok`. -/
theorem witness_stored_outside :
    Runs kB [] e0 ∧ FreeStep kB 3 7 (st e0) .reject ∧ Runs kB [] (e0 ++ [.endUse 2, .free 3 7]) ∧
    Runs kB [] (c155 ++ [.free 3 7]) :=
  ⟨runsTo (by decide), rej (o := .free 3 7) (by decide), runsTo (by decide), runsTo (by decide)⟩

/-- A derived `Modify` authority 5 over the local 2 stored in the unit 4, and its derived
authority 6 stored in the local 3 (§61, §65, §71). -/
def f156 : List Op := [.enter [] [lf, lf, lf, lf], .write 0 [0], .write 2 [2], .alloc 0 1 [lf],
  .derive 2 [2] .modify, .store 5 4, .derive 5 [2] .observe, .store 6 3]

/-- Two derived `Modify` authorities passed to an inner frame, the first stored in its local,
an authority derived from it stored in the outer local 1, then the inner frame left (§61, §65,
§72, §73). -/
def g156 : List Op := [.enter [] [lf, lf], .write 0 [0], .derive 0 [0] .modify,
  .derive 1 [1] .modify, .enter [2, 3] [lf], .store 2 2, .derive 2 [0] .observe, .store 5 1, .exit]

/-- **Witness: chains of stored authorities** (§70.3, §69.2, §73). In `f156`, `free 4 7` is
rejected; after `endUse 3`, it is `ok`. `g156` runs to the end; its authority 5, derived from
the authority 2 in the inner frame, is active after `exitFrame`, has the origin 0 and is held by a
place. -/
theorem witness_stored_chain :
    Runs kB [] f156 ∧ FreeStep kB 4 7 (st f156) .reject ∧
    Runs kB [] (f156 ++ [.endUse 3, .free 4 7]) ∧
    Runs kB [] g156 ∧ (st g156).Active 5 ∧
    OptP ((st g156).A[5]?) (fun y => y.origin = some 0 ∧ y.holder.isPlace = true) False :=
  ⟨runsTo (by decide), rej (o := .free 4 7) (by decide), runsTo (by decide), runsTo (by decide),
    by decide, by decide⟩

/-! ## Frames (§43, §72) -/

/-- **Witness: a local of an outer frame** (§43, §67, §72). After entering an inner frame,
`write 0 [0]` on the local of the outer frame is rejected; without the inner frame it is `ok`. -/
theorem witness_outer_frame :
    Write3Step 0 [0] (st [.enter [] [lf], .write 0 [0], .enter [] []]) .reject ∧
    Runs kB [] [.enter [] [lf], .write 0 [0], .write 0 [0]] :=
  ⟨rej (o := .write 0 [0]) (by decide), runsTo (by decide)⟩

/-! ## Identities (§38, §71) -/

/-- An allocation, its `free`, and a second allocation (§70, §71). -/
def h158 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .free 2 7,
  .alloc 0 1 [lf]]

/-- **Witness: identities are not reused** (§38, §70, §71). After `h158` the state has four
places; the freed unit 2 is dead, the new unit 3 is usable; a read through the authority 2 of the
freed unit is rejected. -/
theorem witness_fresh_ids :
    Runs kB [] h158 ∧ (st h158).P.length = 4 ∧ (st h158).dead 2 = true ∧
    ¬ (st h158).Usable 2 ∧ (st h158).Usable 3 ∧ Read3Step 2 [2] (st h158) .reject :=
  ⟨runsTo (by decide), by decide, by decide, by decide, by decide, rej (o := .read 2 [2]) (by decide)⟩

/-! ## Pinning (§70.4, §74, §75) -/

/-- A written unit 2, pinned (§74). -/
def p159 : List Op := [.enter [] [lf, lf], .write 0 [0], .alloc 0 1 [lf], .write 2 [2], .pin 2]

/-- **Witness: a pinned unit** (§70.4, §75). `free 2 7` is rejected; after `unpin 0`, it is
`ok`. -/
theorem witness_pinned :
    Runs kB [] p159 ∧ FreeStep kB 2 7 (st p159) .reject ∧
    Runs kB [] (p159 ++ [.unpin 0, .free 2 7]) :=
  ⟨runsTo (by decide), rej (o := .free 2 7) (by decide), runsTo (by decide)⟩

/-! ## Quiescence (B2.8.3) -/

/-- **Witness: fresh storage is quiescent** (§71; B2.8.3). `alloc_new_quiescentStrong` applies
to the allocation of `u1`, with its premises established on the reachable state; the unit 2 is
`QuiescentStrong`. -/
theorem witness_alloc_quiescent :
    QuiescentStrong kB (nx pre1 (.alloc 0 1 [lf])) 2 := by
  have hr : Runs kB [] pre1 := runsTo (by decide)
  have hk := kinv hr
  have h : AllocStep kB 0 1 [lf] (st pre1) (.ok (nx pre1 (.alloc 0 1 [lf]))) :=
    (oks (k := kB) (o := .alloc 0 1 [lf]) (by decide)).1
  exact alloc_new_quiescentStrong hk.1 hk.2.1.1.2.2.1 (reachable_pinsExisting hr.reach)
    (fun _ _ _ hp => List.not_mem_nil hp) h 2 (by decide) (by decide)

/-- **Witness: end of use through a root is quiescent** (§69; B2.8.3). `endUse 2` on the unit of
`u1` is `ok`, its right is grounded by the root authority 2, and `endUse_quiescent` gives
`Quiescent` for the unit. -/
theorem witness_endUse_quiescent :
    EndUseStep kB 2 (st u1) (.ok (nx u1 (.endUse 2))) ∧ Quiescent kB (nx u1 (.endUse 2)) 2 := by
  have hr : Runs kB [] u1 := runsTo (by decide)
  have hk := kinv hr
  have h : EndUseStep kB 2 (st u1) (.ok (nx u1 (.endUse 2))) :=
    (oks (k := kB) (o := .endUse 2) (by decide)).1
  exact ⟨h, endUse_quiescent hk.1 hk.2.1.1.1 ⟨2, by decide, by decide⟩ h⟩

/-- **Counterexample: an end of use does not restore `QuiescentStrong`** (§69; B2.8.3). After
`em1`, the local 0 is `Quiescent` but not `QuiescentStrong`: the derived authority 1, whose origin
0 is the root of the local, stays active. -/
theorem counterexample_quiescentStrong :
    Runs kB [] em1 ∧ Quiescent kB (st em1) 0 ∧ ¬ QuiescentStrong kB (st em1) 0 :=
  ⟨runsTo (by decide), by decide, by decide⟩

/-- **Necessity of the root grounding** (§69; B2.8.3). After `md`, the end of use of the local 0
was `ok` through the derived `Modify` authority 1, which grounds the right and has an origin; the
local 0 is not `Quiescent`: the authority 1 stays active over its leaf. -/
theorem necessity_root_grounding :
    Runs kB [] md ∧ ¬ Quiescent kB (st md) 0 :=
  ⟨runsTo (by decide), by decide⟩

/-- A test contract where the leaf 2 is statically pinned (§48). -/
abbrev kP : K := KD.toK { KB with pinned := [2] }

/-- **Necessity of the absence of static pinning on the new leaves** (§71, §75; B2.8.3). Under
`kP`, the allocation of `u1` is `ok` and its new leaf 2 is statically pinned: the unit 2 is not
`QuiescentStrong`. -/
theorem necessity_static_pin :
    Runs kP [] u1 ∧ ¬ QuiescentStrong kP (final kP [] u1).kern 2 :=
  ⟨runsTo (by decide), by decide⟩

/-- **Inhabitation of `PinsExisting` with an obligation** (§74). After `p159`, the state has a
pinning obligation and `PinsExisting` holds (`reachable_pinsExisting`). -/
theorem witness_pinsExisting :
    (st p159).pins ≠ [] ∧ PinsExisting (st p159) :=
  ⟨by decide, reachable_pinsExisting (runsTo (k := kB) (statics := []) (os := p159)
    (by decide)).reach⟩

end Ern.ControlFlow.B2.Lot14
