import Ern.Corpus.ControlFlowScripts
import Ern.ControlFlow.Positions
import Ern.ControlFlow.Provenance

/-!
# Control flow corpus: what a creation transmits, and what an anchor needs (test module)

Pairs of scripts at the level of the kernel and of the discipline, with separate verdicts (B7.2, B7.3–6, B7.33, B8.2.3): `Creates` is the condition of the kernel on a creation, `failing` the first of its conditions that does not hold, with all those before it established (`firstFailure_spec`), `Unkept` the condition of R1-M, `granted` what R1-A.1 reads, and `Available` the condition of P4 on the
actual history. A script says nothing of the formation of a program nor of its acceptance.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripts

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow
open Ern.Corpus.ControlFlow.Roles

/-- The first condition of the creation that does not hold (B7.5). -/
def failing (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Option Demanded := firstFailure Θf.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs)

/-- The creation passes the two verdicts, that of the kernel and that of R1-M. -/
def Sends (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Prop := Creates c ps s vs st ∧ Unkept c ps s vs st

instance (c : Nat) (ps : List Nat) (s : UnitShape) (vs : List (Nat × Nat × Nat)) (st : Shared) : Decidable (Sends c ps s vs st) := by unfold Sends; infer_instance

/-! ## The past of a script -/

/-- The represented operations of a script, with their states. -/
def recs : List Move → Shared → Past Θf Empty
  | [], _ => []
  | x :: l, st => Rec.of x.1 x.2.1 x.2.2 st (effect x.1 x.2.1 x.2.2 st) :: recs l (effect x.1 x.2.1 x.2.2 st)

/-- **An execution from the initialization**, whose operations are those of the script; `φ` is about these operations, each with its states, and the last state. -/
def Told (l : List Move) (φ : Past Θf Empty → Shared → Prop) : Prop := ∃ h st, Steps start l st ∧ Paced (fun s s' => s' = s) start h st ∧ h.length = l.length ∧ φ h st

theorem recs_paced : ∀ {l : List Move} {st st' : Shared}, play l st = some st' → Paced (fun s s' => s' = s) st (recs l st) st' ∧ (recs l st).length = l.length
  | [], _, _, h => by cases h; exact ⟨.start, rfl⟩
  | x :: l, st, st', h => by
    unfold play at h
    split at h
    · rename_i hx
      rw [Force.eq] at h
      obtain ⟨h₁, h₂⟩ := recs_paced h
      exact ⟨(Paced.done (h := []) (r := Rec.of x.1 x.2.1 x.2.2 st (effect x.1 x.2.1 x.2.2 st)) ⟨x.1, x.2.1, x.2.2, _, rfl, hx.succ⟩ .start).append h₁, congrArg Nat.succ h₂⟩
    · cases h

theorem told {l : List Move} {φ : Past Θf Empty → Shared → Prop} [∀ h st, Decidable (φ h st)] (h : (play l start).map (fun st => decide (φ (recs l start) st)) = some true) : Told l φ := by
  obtain ⟨st, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨_, st, play_steps h₁, (recs_paced h₁).1, (recs_paced h₁).2, of_decide_eq_true h₂⟩

/-! ## A source and a yielded access (B7.5, phases 2 and 3) -/

/-- X and Y are the places 0 and 1. -/
def apartXY : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none)]

/-- **CF-T21**: the yielded access covers the source that the same creation consumes; it is refused before the first transfer. On another place, the creation passes, and the access is checked again when it is yielded. -/
theorem covering_yield : Played (apartXY ++ [(0, .derive 0 0 .modify, .none)]) (fun st => failing 0 [2] [cell] [(0, 0, 0)] st = some .clear) ∧
    Played (apartXY ++ [(0, .derive 1 1 .modify, .none)]) (fun st => Sends 0 [2] [cell] [(0, 0, 0)] st ∧ Demanded.still.Holds Θf.ks.toK st.S 0 [2] (UnitShape.at [cell] st.S.P.length) (boards st.S [(0, 0, 0)])) ∧
    Played (apartXY ++ [(0, .derive 1 1 .modify, .none), (0, .launch [2] [cell] [(0, 0, 0)], .none), (1, .write 2 1 [7], .none), (1, .readV 3 2, .content [5])]) (fun st => st.V 1 = some 7) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- X owns H: the places 0 and 1. -/
def owning : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .alloc 0 0 [cell], .none), (0, .write 1 1 [6], .none)]

/-- **CF-T22** (B7.6): the creator has a witness for X only. X then H fails at the second source, whose root has gone with X. H then X passes both verdicts, and the created context writes H again at once, by the root that X has brought: the old place of H is `Moved` before this write, and the content is in the other one. -/
theorem owner_first : Played (owning ++ [(0, .derive 0 0 .modify, .none)]) (fun st => failing 0 [] [cell, cell] [(2, 0, 0), (1, 1, 1)] st = some (.right 1) ∧ Sends 0 [] [cell, cell] [(1, 1, 0), (2, 0, 1)] st) ∧
    Played (owning ++ [(0, .derive 0 0 .modify, .none), (0, .launch [] [cell, cell] [(1, 1, 0), (2, 0, 1)], .none), (1, .write 1 1 [7], .none)]) (fun st => st.V 1 = some 7 ∧ st.V 2 = some 6 ∧ st.V 3 = some 5) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- **With a witness for each source** (B7.6): the kernel accepts the two orders, but R1-M accepts none, and the created context has no right on H as long as the creator keeps its witness of H; it has one after the end of this witness. -/
theorem witness_blocks : Played (owning ++ [(0, .derive 1 1 .modify, .none), (0, .derive 0 0 .modify, .none)]) (fun st => (Creates 0 [] [cell, cell] [(3, 0, 0), (2, 1, 1)] st ∧ ¬ Unkept 0 [] [cell, cell] [(3, 0, 0), (2, 1, 1)] st) ∧ Creates 0 [] [cell, cell] [(2, 1, 0), (3, 0, 1)] st ∧ ¬ Unkept 0 [] [cell, cell] [(2, 1, 0), (3, 0, 1)] st) ∧
    Played (owning ++ [(0, .derive 1 1 .modify, .none), (0, .derive 0 0 .modify, .none), (0, .launch [] [cell, cell] [(2, 1, 0), (3, 0, 1)], .none)]) (fun st => ¬ HasRight (st.S.view 1) .modify 1) ∧
    Played (owning ++ [(0, .derive 1 1 .modify, .none), (0, .derive 0 0 .modify, .none), (0, .launch [] [cell, cell] [(2, 1, 0), (3, 0, 1)], .none), (0, .release 2, .none)]) (fun st => HasRight (st.S.view 1) .modify 1) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-! ## A derivative without any leaf, and the owner that stays (B7.33; D.8.4) -/

/-- The creator keeps a derivative of the root of H whose footprint is empty: the authority 3. -/
def emptied : List Move := owning ++ [(0, .split 1 1 [[1], []], .none), (0, .release 2, .none)]

/-- **A-3, held by the creator** (B7.33): no leaf of H is covered, the kernel admits the move of X, and R1-M refuses it on the current chain of origins. In the extension of the kernel alone, the created context cannot end before the end of this derivative, and it can after. The creation passes if the derivative has ended before its preparation. -/
theorem empty_kept : Played emptied (fun st => (st.S.flat.afp 3 = [] ∧ st.S.flat.org 3 = some 1) ∧ Creates 0 [] [cell] [(0, 0, 0)] st ∧ ¬ Unkept 0 [] [cell] [(0, 0, 0)] st) ∧
    Played (emptied ++ [(0, .launch [] [cell] [(0, 0, 0)], .none), (1, .write 1 1 [7], .none)]) (fun st => ¬ TermPre Θf.ks.toK st.S 1) ∧
    Played (emptied ++ [(0, .launch [] [cell] [(0, 0, 0)], .none), (1, .write 1 1 [7], .none), (0, .release 3, .none), (1, .finish, .none)]) (fun st => st.S.stk 1 = []) ∧
    Played (emptied ++ [(0, .release 3, .none)]) (Sends 0 [] [cell] [(0, 0, 0)]) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- The context 1 holds a derivative without any leaf, whose chain goes to the root of H through another one that the creator keeps. -/
def farther : List Move := owning ++ [(0, .split 1 1 [[1], []], .none), (0, .release 2, .none), (0, .split 3 1 [[]], .none), (0, .launch [4] [] [], .none)]

/-- **A-3, held by another context, by an indirect chain** (B7.33): it is found at the start of the transfer. Once both derivatives have ended, the creation passes; the end of the first one alone does not suffice, since the creator keeps the other. -/
theorem empty_lent : Played farther (fun st => (st.S.flat.afp 4 = [] ∧ st.S.flat.ancs 4 = [3, 1]) ∧ Creates 0 [] [cell] [(0, 0, 0)] st ∧ ¬ Unlent st.S 0 0) ∧
    Played (farther ++ [(1, .finish, .none), (0, .join 1, .none)]) (fun st => Unlent st.S 0 0 ∧ ¬ Unkept 0 [] [cell] [(0, 0, 0)] st) ∧
    Played (farther ++ [(1, .finish, .none), (0, .join 1, .none), (0, .release 3, .none)]) (Sends 0 [] [cell] [(0, 0, 0)]) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- A container, the place 0, has two parts; the storage H, the place 3, is owned by the place `o`. The creator has a right on H, the authority 2. -/
def container (o : Nat) : List Move := [(0, .bootEnter [] [cell, (some 0, 0), (some 0, 0)], .none), (0, .write 0 0 [5, 6], .none), (0, .alloc 0 o [cell], .none), (0, .write 1 3 [8], .none), (0, .derive 1 3 .modify, .none)]

/-- **B-05**: a covering derivative of H is no obstacle to the move of one part, if the container owns H, since H stays with it; nor to the move of the other part, if a part owns it. It is one to the move of the part that owns H, until its end. The footprint of the source contains no leaf of H in any of the cases. -/
theorem owner_stays : Played (container 0) (Sends 0 [] [cell] [(0, 1, 0)]) ∧ Played (container 1) (Sends 0 [] [cell] [(0, 2, 0)]) ∧
    Played (container 1) (fun st => 3 ∉ region st.S 1 ∧ Creates 0 [] [cell] [(0, 1, 0)] st ∧ ¬ Unkept 0 [] [cell] [(0, 1, 0)] st) ∧ Played (container 1 ++ [(0, .release 2, .none)]) (Sends 0 [] [cell] [(0, 1, 0)]) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-! ## A promised end (B7.2.3) -/

/-- The access 2, on X, is yielded; the place Y depends on it if `d` says so. -/
def promising (d : Bool) : List Move := apartXY ++ [(0, .derive 0 0 .modify, .none)] ++ (if d then [(0, .depend 1 1 2, .none)] else []) ++ [(0, .launch [2] [] [], .none), (1, .write 2 0 [7], .none)]

/-- **An end that a parameter promises is blocked by a dependence that is older than the yield** (B7.2.3, R1-A.2): the creation passes the two verdicts, the created context has no other obstacle, its O3 is refused by the anchors only (S1 §62.3), and its C7 is legal: the anchor becomes the owner. Without the dependence, or without the promise, there is no refusal. -/
theorem promise_blocked : Played (apartXY ++ [(0, .derive 0 0 .modify, .none), (0, .depend 1 1 2, .none)]) (Sends 0 [2] [] []) ∧
    Played (promising true) (fun st => ((st.S.view 1).Active 2 ∧ ∀ j ∈ List.range st.S.A.length, 2 ∈ st.S.flat.ancs j → ¬ st.S.flat.Active j) ∧ ¬ ReleasePre (st.S.view 1) 2 ∧ TermPre Θf.ks.toK st.S 1) ∧
    Played (promising true ++ [(1, .finish, .none), (0, .join 1, .none), (0, .readV 0 0, .content [7])]) (fun st => st.S.D 1 = [0]) ∧
    Played (promising false) (fun st => ReleasePre (st.S.view 1) 2 ∧ TermPre Θf.ks.toK st.S 1) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-! ## The frame of an anchor (B2-R07; B8.2.4, « Remote dependency ») -/

/-- The called frame has `Modify` on Z, the place 0 of its caller, as the authority 1; its local is the place 1. -/
def beneath : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .enter [1] [cell], .none), (0, .write 2 1 [9], .none)]

/-- **The frame test of an anchor** (B2.8.4): an O5 on Z, of an older frame, with an anchor of the called frame is refused by its height, although the dependence would be real and Z can be exercised; on a local of the called frame, with the access that the caller has transmitted, whose frame is an ancestor, it is legal; and it survives neither the frame nor its local. -/
theorem anchor_height : Told (beneath ++ [(0, .derive 2 1 .observe, .none)]) (fun h st => (HasRight (st.S.view 0) .modify 0 ∧ Available 0 h st 3) ∧ ¬ EffAnchorOKC st.S 3 (st.S.flat.pframe 0) ∧ ¬ DependPreC st.S 0 0 3) ∧
    Told beneath (fun h st => Available 0 h st 1 ∧ EffAnchorOKC st.S 1 (st.S.flat.pframe 1) ∧ DependPreC st.S 0 1 1) ∧
    Played (beneath ++ [(0, .depend 2 1 1, .none), (0, .exit, .none), (0, .readV 0 0, .content [5])]) (fun st => ¬ st.S.flat.Usable 1) :=
  ⟨told (by decide +kernel), told (by decide +kernel), played (by decide +kernel)⟩

/-! ## The provenance of an anchor (B7.2.1; B8.2.3) -/

/-- The context 1 has its own local only, the place 1. The creator derives 2 from the owner of X, then 3 from 2. -/
def guessed : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .launch [] [cell] [], .none), (0, .derive 0 0 .modify, .none), (0, .derive 2 0 .modify, .none)]

/-- **An anchor by its identity alone** (B7.2.1, P4; B8.2.3): the kernel admits that the context 1 attaches its local to 3 or to 2, which it cannot reach by any route, and P4 refuses both. In the kernel, the attachment to 3 blocks the first end; that to 2 allows the end of 3 and blocks that of 2; without them, both ends are legal. -/
theorem guessed_anchor : Told guessed (fun h st => (DependPreC st.S 1 1 3 ∧ ¬ Available 1 h st 3) ∧ (DependPreC st.S 1 1 2 ∧ ¬ Available 1 h st 2) ∧ Available 1 h st 1) ∧ Played (guessed ++ [(1, .depend 1 1 3, .none)]) (fun st => ¬ ReleasePre (st.S.view 0) 3) ∧
    Played (guessed ++ [(1, .depend 1 1 2, .none), (0, .release 3, .none)]) (fun st => ¬ ReleasePre (st.S.view 0) 2) ∧ Played (guessed ++ [(0, .release 3, .none), (0, .release 2, .none)]) (fun st => HasRight (st.S.view 0) .modify 0) :=
  ⟨told (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- P, the place 1, stores the right 2 on X; the context 1 has received `Modify` on P, the authority 3, and has a local, the place 2. -/
def routed : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .install 2 1 1, .none), (0, .derive 1 1 .modify, .none), (0, .launch [3] [cell] [], .none)]

/-- **A route that has been given up** (B7.2.1, B7.2.5): the context 1 reaches 2 through P. Once it has ended its access to P, the kernel still admits the O5, and P4 refuses it: the last route is lost. An O5 that is made before keeps the dependence. -/
theorem former_route : Told routed (fun h st => Available 1 h st 2 ∧ DependPreC st.S 1 2 2) ∧ Told (routed ++ [(1, .release 3, .none)]) (fun h st => DependPreC st.S 1 2 2 ∧ ¬ Available 1 h st 2) ∧
    Played (routed ++ [(1, .depend 4 2 2, .none), (1, .release 3, .none)]) (fun st => st.S.D 2 = [2]) :=
  ⟨told (by decide +kernel), told (by decide +kernel), played (by decide +kernel)⟩

/-- **Case E** (B8.2.3): the route goes through a whole holder that a descendant suspends. The context 1 can exercise nothing on P nor on X; the anchor is available all the same, and the O5 is legal. -/
theorem suspended_holder : Told (routed ++ [(1, .derive 3 1 .modify, .none), (1, .launch [5] [] [], .none)]) (fun h st => (¬ HasRight (st.S.view 1) .observe 1 ∧ cap st.S st.L.reg 1 0 = none) ∧ Available 1 h st 2 ∧ DependPreC st.S 1 2 2) :=
  told (by decide +kernel)

/-- X, P and Z are the places 0, 1 and 2; X owns H, the place 3, whose root is the authority 3. P stores the right 4 on X, from which the creator has derived 5. The context 1 has received an observation of P, the authority 6, and `Modify` on Z, the authority 7. -/
def noting : List Move := [(0, .bootEnter [] [cell, cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 2 2 [6], .none), (0, .alloc 0 0 [cell], .none), (0, .write 3 3 [8], .none), (0, .derive 0 0 .modify, .none), (0, .install 4 1 1, .none), (0, .derive 4 0 .modify, .none), (0, .derive 1 1 .observe, .none), (0, .derive 2 2 .modify, .none),
  (0, .launch [6, 7] [] [], .none)]

/-- The context 1 gives up what it has received, and ends. -/
def parting : List Move := [(1, .release 7, .none), (1, .release 6, .none), (1, .finish, .none), (0, .join 1, .none)]

/-- **Case F** (B8.2.3): the third party has attached Z to the root of H before it gave up its access. The move of X fails at the final order of the anchors, whereas R1-M admits it. If Z has got an independent content instead, or if the creator has ended the use of Z, there is no conflict. -/
theorem recorded_early : Played (noting ++ [(1, .depend 7 2 3, .none)] ++ parting) (fun st => failing 0 [] [cell] [(5, 0, 0)] st = some .order ∧ Unkept 0 [] [cell] [(5, 0, 0)] st) ∧ Played (noting ++ [(1, .write 7 2 [7], .none)] ++ parting) (Sends 0 [] [cell] [(5, 0, 0)]) ∧
    Played (noting ++ [(1, .depend 7 2 3, .none)] ++ parting ++ [(0, .endV 2, .none)]) (Sends 0 [] [cell] [(5, 0, 0)]) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-- **Case G** (B8.2.3): when the creator checks its creation, everything passes; the third party has no effective capability on H, but a route to its root through two whole holders, and the kernel admits its O5. If it makes it after the check, the same creation is refused: the check of one state does not last, and only a guarantee of the third party can. -/
theorem attached_late : Told noting (fun h st => Sends 0 [] [cell] [(5, 0, 0)] st ∧ cap st.S st.L.reg 1 3 = none ∧ Available 1 h st 3 ∧ DependPreC st.S 1 2 3) ∧ Played (noting ++ [(1, .depend 7 2 3, .none)]) (fun st => failing 0 [] [cell] [(5, 0, 0)] st = some .order) :=
  ⟨told (by decide +kernel), played (by decide +kernel)⟩

/-- The called frame has an observation of X, the authority 4, which comes from 2, and `Modify` on Z, the authority 3. -/
def passing₂ : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 1 .modify, .none), (0, .derive 2 0 .observe, .none), (0, .enter [3, 4] [], .none), (0, .derive 4 0 .observe, .none)]

/-- **Case H** (B8.2.3): an O5 to an anchor of the called frame, which its O7 replaces, and an O5 to the anchor of the caller give the same final anchor, by two provenances: the O7 substitutes 2 for 5 in the first case, and nothing in the second one. -/
theorem same_anchor : Told (passing₂ ++ [(0, .depend 3 1 5, .none), (0, .exit, .none)]) (fun h st => st.S.D 1 = [2] ∧ OptP h.getLast? (fun y => y.Substitutes 0 5 2) False) ∧ Told (passing₂ ++ [(0, .depend 3 1 2, .none), (0, .exit, .none)]) (fun h st => st.S.D 1 = [2] ∧ OptP h.getLast? (fun y => y.pre.S.D 1 = [2]) False) :=
  ⟨told (by decide +kernel), told (by decide +kernel)⟩

/-! ## A pinned source, a stale number, and the two ways to yield a part (B7.3–5; B7.35, steps 2 and 3) -/

/-- **A pinned source** (B7.5, phase 2; S1 §63.5): the transfer is refused as long as the pin is there. The same source without it moves. -/
theorem pinned_source : Played [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .pin 0 0, .none)] (fun st => failing 0 [] [cell] [(0, 0, 0)] st = some (.pins 0)) ∧ Played [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none)] (Sends 0 [] [cell] [(0, 0, 0)]) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- The context 1 lives beside the creator. -/
def beside : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .launch [] [] [], .none)]

/-- **A fresh number that is no longer fresh** (B7.3): the place 1 is that of the destination in this state. Once another context has created one with a local, 1 is the number of this local, and a creation that would still transfer to 1 is refused; the position in the frame designates the new destination. -/
theorem stale_number : Played beside (fun st => LaunchPre Θf.ks.toK st.S 0 [] (UnitShape.at [cell] st.S.P.length) [(0, 1)]) ∧
    Played (beside ++ [(1, .launch [] [cell] [], .none)]) (fun st => firstFailure Θf.ks.toK st.S 0 [] (UnitShape.at [cell] st.S.P.length) [(0, 1)] = some .destinations ∧ Sends 0 [] [cell] [(0, 0, 0)] st) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- A buffer of two parts, with `d₁` and `d₂`, the authorities 1 and 2, from an O2. -/
def buffer : List Move := [(0, .bootEnter [] [cell, (some 0, 0), (some 0, 0)], .none), (0, .write 0 0 [5, 6], .none), (0, .split 0 0 [[1], [2]], .none)]

/-- **`d₁` and its reborrow** (B7.35, step 3). If the scope keeps `d₁` and yields a reborrow, it can end neither of them while the task lives, it has lost the use of this part only, and it ends `d₁` itself after the restitution. If it yields `d₁`, only the task can end it, and the scope has nothing more to end. -/
theorem kept_or_yielded : Played (buffer ++ [(0, .derive 1 1 .modify, .none), (0, .launch [3] [] [], .none)]) (fun st => (¬ HasRight (st.S.view 0) .modify 1 ∧ HasRight (st.S.view 0) .modify 2) ∧ ¬ ReleasePre (st.S.view 0) 1 ∧ ¬ ReleasePre (st.S.view 0) 3) ∧
    Played (buffer ++ [(0, .derive 1 1 .modify, .none), (0, .launch [3] [] [], .none), (1, .write 3 1 [7], .none), (1, .finish, .none), (0, .join 1, .none)]) (fun st => HasRight (st.S.view 0) .modify 1 ∧ ReleasePre (st.S.view 0) 1) ∧
    Played (buffer ++ [(0, .launch [1] [] [], .none)]) (fun st => ¬ HasRight (st.S.view 0) .modify 1 ∧ ¬ ReleasePre (st.S.view 0) 1 ∧ ReleasePre (st.S.view 1) 1) ∧
    Played (buffer ++ [(0, .launch [1] [] [], .none), (1, .write 1 1 [7], .none), (1, .finish, .none), (0, .join 1, .none)]) (fun st => ¬ st.S.flat.Active 1) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

/-! ## Rights that a delegate still has, and an environment that two tasks want (B7.10; B6.15.1; B7.18) -/

/-- The context 1 has lent again to the context 2 what it had received on X, and has ended; the creator has observed it. -/
def delegated : List Move := [(0, .bootEnter [] [cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .launch [1] [] [], .none), (1, .derive 1 0 .modify, .none), (1, .launch [2] [] [], .none), (1, .finish, .none), (0, .join 1, .none)]

/-- **CF-T34**: the end of the parent, even observed, gives nothing back: its descendant still writes X, and the creator has neither `Modify` nor `Observe` on it. Once the descendant has ended and has been observed too, the right is back. -/
theorem parent_ended : Played delegated (fun st => (st.S.stk 1 = [] ∧ HasRight (st.S.view 2) .modify 0) ∧ ¬ HasRight (st.S.view 0) .modify 0 ∧ ¬ HasRight (st.S.view 0) .observe 0) ∧
    Played (delegated ++ [(2, .write 2 0 [7], .none), (2, .finish, .none), (0, .join 2, .none), (0, .readV 0 0, .content [7])]) (fun st => HasRight (st.S.view 0) .modify 0) :=
  ⟨played (by decide +kernel), played (by decide +kernel)⟩

/-- E, the place 1, is the environment of a closure that has captured `&mut Y`: it stores the right 2 on Y, the place 0. -/
def captured : List Move := [(0, .bootEnter [] [cell, cell], .none), (0, .write 0 0 [5], .none), (0, .derive 0 0 .modify, .none), (0, .install 2 1 1, .none)]

/-- Two environments, the places 2 and 3, with rights on two places. -/
def captured₂ : List Move := [(0, .bootEnter [] [cell, cell, cell, cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .derive 0 0 .modify, .none), (0, .derive 1 1 .modify, .none), (0, .install 4 2 2, .none), (0, .install 5 3 3, .none)]

/-- **B6.15.1**: two tasks that share the environment get no `Modify` on Y, which the entry needs of the closure ask for (R1-A.1); and one of them cannot have `Modify` on the environment while the other has any access to it. Moved whole by a C5, it gives `Modify` to the only task that has it; and two closures on separate places are moved to two tasks, invoked, and closed. -/
theorem shared_environment : Played (captured ++ [(0, .derive 1 1 .observe, .none), (0, .derive 1 1 .observe, .none), (0, .launch [3] [] [], .none)]) (fun st => (Sends 0 [4] [] [] st ∧ granted 0 [4] [] [] st 0 = some .observe) ∧ ¬ HasRight (st.S.view 1) .modify 0 ∧ ¬ DerivePre (st.S.view 0) 1 [1] .modify) ∧
    Played captured (fun st => Sends 0 [] [cell] [(1, 1, 0)] st ∧ granted 0 [] [cell] [(1, 1, 0)] st 0 = some .modify) ∧
    Played (captured₂ ++ [(0, .launch [] [cell] [(2, 2, 0)], .none)]) (fun st => Sends 0 [] [cell] [(3, 3, 0)] st ∧ granted 0 [] [cell] [(3, 3, 0)] st 1 = some .modify) ∧
    Played (captured₂ ++ [(0, .launch [] [cell] [(2, 2, 0)], .none), (0, .launch [] [cell] [(3, 3, 0)], .none), (2, .write 5 1 [8], .none), (1, .write 4 0 [7], .none), (1, .finish, .none), (2, .finish, .none), (0, .join 1, .none), (0, .join 2, .none), (0, .readV 0 0, .content [7]), (0, .readV 1 1, .content [8])]) (fun _ => True) :=
  ⟨played (by decide +kernel), played (by decide +kernel), played (by decide +kernel), played (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Scripts
