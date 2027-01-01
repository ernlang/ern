import Ern.ControlFlow.Casting
import Ern.ControlFlow.Prologue

/-!
# The destinations of a launch, and the phases of its creation (B7.3; B7.5; S2 C5)

* `launch_positions`: each destination is a root local of the new frame, at the position that the signature declares, and no two parameters have the same one; an absent reference is an error of formation;
* `Phase`, `PhaseHolds`: the conditions of a creation, in the order where they are read; `phases_pre`: together they are the inherited preconditions, in both directions; `first_failure`: a creation that is refused fails at one phase, the first one whose condition is not satisfied, and those before it hold.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- Two ranks of the frame start at distinct elements, in the same order (B4.5.1). -/
theorem place_lt {F : Func Θ Empty} (hF : F.Formed) {i j : Nat} (hij : i < j) (hj : j ≤ F.parts.length) : F.place i < F.place j := by
  unfold Func.place
  have hi : i < F.parts.length := Nat.lt_of_lt_of_le hij hj
  have hne : F.parts[i] ≠ [] := (hF.2.2.2.1 _ (List.getElem_mem hi)).1
  have : F.parts.take j = F.parts.take i ++ F.parts[i] :: (F.parts.take j).drop (i + 1) := by
    have h₁ : i < (F.parts.take j).length := by rw [List.length_take]; omega
    have h₂ : (F.parts.take j)[i] = F.parts[i] := List.getElem_take
    rw [← h₂, ← List.drop_eq_getElem_cons h₁]
    have h₃ : F.parts.take i = (F.parts.take j).take i := by rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hij)]
    rw [h₃, List.take_append_drop]
  rw [this, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
  have := List.length_pos_iff.2 hne
  omega

/-- **The destinations of a launch** (B7.3; B7.5, phase 1; S2 C5, item 2): if the launch of the function `F` with the operands `t` is formed, each operand by value has exactly one transfer, whose destination starts at the element of the frame that the rank of its parameter declares; each destination is a root element of the frame, so a fresh root local; and the destinations of two
operands are distinct, whatever the numbers of the places at the creation. -/
theorem launch_positions {F : Func Θ Empty} (hF : F.Formed) {t : Entering} (hb : t.Boards F.sig) :
    (∀ v ∈ F.moves t, ∃ x ∈ t.args, ∃ q a, F.sig.params[x.1]? = some q ∧ q.mode.byValue = true ∧ x.2.desig? = some (a, v.2.1) ∧ v.1 = a ∧ v.2.2 = F.place (F.home x.1)) ∧
      (∀ x ∈ t.args, ∀ q, F.sig.params[x.1]? = some q → q.mode.byValue = true → ∃ d, x.2.desig? = some d ∧ (d.1, d.2, F.place (F.home x.1)) ∈ F.moves t) ∧
      (∀ (n : Nat), ∀ v ∈ F.moves t, v.2.2 ∈ rootIdx (F.frame.at n).toShape) ∧ ((F.moves t).map (·.2.2)).Nodup := by
  have hsome := hb.2.1
  have hperm := hb.1
  have hid : (t.args.map (·.1)).Nodup := hperm.nodup_iff.2 List.nodup_range
  have hmem : ∀ v ∈ F.moves t, ∃ x ∈ t.args, ∃ q a, F.sig.params[x.1]? = some q ∧ q.mode.byValue = true ∧ x.2.desig? = some (a, v.2.1) ∧ v.1 = a ∧ v.2.2 = F.place (F.home x.1) := fun v hv => by
    obtain ⟨x, hx, h⟩ := List.mem_filterMap.1 hv
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hm
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      exact ⟨x, hx, q, d.1, hq, hm, hd, rfl, rfl⟩
    · cases h
  have hin : ∀ {i : Nat} {q : Param}, F.sig.params[i]? = some q → q.mode.byValue = true → F.home i < F.parts.length := fun hi hq => by
    have := parts_home hi hq; exact lt_of_getElem? this
  refine ⟨hmem, fun x hx q hq hm => ?_, fun n v hv => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.1 (hsome x hx)
    refine ⟨d, hd, List.mem_filterMap.2 ⟨x, hx, ?_⟩⟩
    rw [hq, Option.bind_some, ite_eq_left hm, hd]; rfl
  · obtain ⟨x, hx, q, a, hq, hm, -, -, e⟩ := hmem v hv
    rw [e]; exact List.mem_of_getElem? (Func.frame_roots hF n (hin hq hm))
  · unfold Func.moves
    refine List.pairwise_map.2 (List.pairwise_filterMap.2 ((List.pairwise_map.1 hid).imp fun {x y} hne v hv w hw e => ?_))
    have val : ∀ {x : Nat × LVal} {v : Nat × Nat × Nat}, ((F.sig.params[x.1]?).bind fun q => if q.mode.byValue then x.2.desig?.map fun d => (d.1, d.2, F.place (F.home x.1)) else none) = some v → ∃ q, F.sig.params[x.1]? = some q ∧ q.mode.byValue = true ∧ v.2.2 = F.place (F.home x.1) := fun {x v} h => by
      obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.1 h
      split at h
      · rename_i hm; obtain ⟨d, -, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨q, hq, hm, rfl⟩
      · cases h
    obtain ⟨q, hq, hm, h₁⟩ := val hv
    obtain ⟨q', hq', hm', h₂⟩ := val hw
    rw [h₁, h₂] at e
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact Nat.ne_of_lt (place_lt hF (home_lt_home hq hm hlt) (Nat.le_of_lt (hin hq' hm'))) e
    · exact Nat.ne_of_gt (place_lt hF (home_lt_home hq' hm' hlt) (Nat.le_of_lt (hin hq hm))) e

/-! ## The phases (B7.5; S2 C5) -/

/-- The phases of a creation (B7.5): the conditions before the composite and the creation of the frame; the transfer of the `i`-th value; the yield; the checks of the final state. -/
inductive CreationPhase where
  | create
  | transfer (i : Nat)
  | yield
  | final
deriving DecidableEq, Repr

/-- **The conditions that a creation checks, one by one, in the order of the diagnosis** (B7.5; S2 C4, C5): those of a phase come after those of the phases before it, and, in one phase, this list fixes which one is reported when several fail. -/
inductive Demanded where
  | creator
  | yielded
  | locals
  | destinations
  | clear
  | places (i : Nat)
  | right (i : Nat)
  | shape (i : Nat)
  | contents (i : Nat)
  | outside (i : Nat)
  | pins (i : Nat)
  | anchors (i : Nat)
  | still
  | order
  | usable
  | blocking
  | hidden
  | held
deriving DecidableEq, Repr

def Demanded.phase : Demanded → CreationPhase
  | .creator | .yielded | .locals | .destinations | .clear => .create
  | .places i | .right i | .shape i | .contents i | .outside i | .pins i | .anchors i => .transfer i
  | .still => .yield
  | .order | .usable | .blocking | .hidden | .held => .final

section
variable (k : K) (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat))

/-- The state at the start of the transfer of the `i`-th value: the earlier ones are transferred (B7.5, phase 2). -/
def phaseState (i : Nat) : SC := transfersEff c (spawnCreate S c ls) (vs.take i)

/-- What each condition says (S2 C4.1–C4.5, C5.1–C5.4, C5 items 1 to 5; S1 §62.1, §63.1–§63.9, §72). -/
def Demanded.Holds : Demanded → Prop
  | .creator => S.stk c ≠ []
  | .yielded => ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False
  | .locals => ShapeOK S.P.length ls.toShape
  | .destinations => ∀ v ∈ vs, FreshRootLocal S ls v.2
  | .clear => ∀ a ∈ ps, ∀ v ∈ vs, ∀ l ∈ (S.view c).afp a, l ∉ footprint S.P v.1
  | .places i => OptP (vs[i]?) (fun v => ((phaseState S c ls vs i).view c).Usable v.1 ∧ ((phaseState S c ls vs i).view c).Usable v.2) True
  | .right i => OptP (vs[i]?) (fun v => HasRight ((phaseState S c ls vs i).view c) .modify v.1) True
  | .shape i => OptP (vs[i]?) (fun v => SameShape ((phaseState S c ls vs i).view c).P v.1 v.2 ∧ ¬ overlap ((phaseState S c ls vs i).view c).P v.1 v.2) True
  | .contents i => OptP (vs[i]?) (fun v => (∀ l ∈ footprint ((phaseState S c ls vs i).view c).P v.1, ((phaseState S c ls vs i).view c).I l = .init) ∧ ∀ l ∈ footprint ((phaseState S c ls vs i).view c).P v.2, ((phaseState S c ls vs i).view c).I l = .uninit) True
  | .outside i => OptP (vs[i]?) (fun v => ∃ g ∈ List.range ((phaseState S c ls vs i).view c).A.length, Grounds ((phaseState S c ls vs i).view c) .modify v.1 g ∧
      ∀ j ∈ List.range ((phaseState S c ls vs i).view c).A.length, ActiveDerivedOutside ((phaseState S c ls vs i).view c) v.1 j → RightChain ((phaseState S c ls vs i).view c) g j) True
  | .pins i => OptP (vs[i]?) (fun v => ∀ l ∈ footprint ((phaseState S c ls vs i).view c).P v.1, ¬ k.Pinned l ∧ ((phaseState S c ls vs i).view c).pin l = false) True
  | .anchors i => OptP (vs[i]?) (fun v => ∀ x ∈ movedDeps ((phaseState S c ls vs i).view c) v.1, ((phaseState S c ls vs i).view c).Active x) True
  | .still => ∀ a ∈ ps, OptP (((transfersEff c (spawnCreate S c ls) vs).view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame ((transfersEff c (spawnCreate S c ls) vs).view c).top ∧ y.origin ≠ none) False
  | .order => AnchorOrderC (spawnValEff S c ps ls vs)
  | .usable => ∀ v ∈ vs, (spawnValEff S c ps ls vs).flat.Usable v.2
  | .blocking => ∀ i ∈ List.range vs.length, OptP (vs[i]?) (fun v => ∀ j ∈ List.range ((phaseState S c ls vs i).view c).A.length,
      OptP (((phaseState S c ls vs i).view c).A[j]?) (fun y => heldIn ((phaseState S c ls vs i).view c).P v.1 y.holder) False → ¬ SelfLock (spawnValEff S c ps ls vs).flat j) True
  | .hidden => ∀ p ∈ ps, ParamOriginHidden ((spawnValEff S c ps ls vs).view S.C.length) p
  | .held => AnchorOrderHeldC (spawnValEff S c ps ls vs)

instance [DecidablePred k.Pinned] (d : Demanded) : Decidable (d.Holds k S c ps ls vs) := by cases d <;> unfold Demanded.Holds <;> infer_instance

/-- The conditions of one transfer, in their order. -/
def phaseChecks (i : Nat) : List Demanded := [.places i, .right i, .shape i, .contents i, .outside i, .pins i, .anchors i]

/-- All the conditions, in the order of the phases (B7.5). -/
def checksOf : List Demanded := [.creator, .yielded, .locals, .destinations, .clear] ++ ((List.range vs.length).flatMap phaseChecks ++ [.still, .order, .usable, .blocking, .hidden, .held])

end

section
variable {k : K} {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)}

/-- The transfer phases of the inherited rule are those of the values, each one on the state that the earlier ones have left. -/
theorem valTransfersPre_iff {fin : S3} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin c T vs ↔ ∀ i v, vs[i]? = some v → ValTransferPre k fin (transfersEff c T (vs.take i)) c v.1 v.2
  | [], _ => ⟨fun _ i v h => by simp at h, fun _ => trivial⟩
  | w :: vs, T => by
    constructor
    · rintro ⟨h₁, h₂⟩ i v hv
      cases i with
      | zero => cases hv; exact h₁
      | succ i => exact valTransfersPre_iff.1 h₂ i v hv
    · exact fun h => ⟨h 0 w rfl, valTransfersPre_iff.2 fun i v hv => h (i + 1) v hv⟩

/-- **The phases are the inherited preconditions** (B7.5; S2 C4, C5), in both directions, at the exact signature of C5. The conditions of formation and of admission, C22 and those of the realization are not among them. -/
theorem phases_pre : SpawnValPre k S c ps ls vs ↔ ∀ d ∈ checksOf vs, d.Holds k S c ps ls vs := by
  have mem : ∀ {i : Nat} {v : Nat × Nat} {d : Demanded}, vs[i]? = some v → d ∈ phaseChecks i → d ∈ checksOf vs := fun hv hd =>
    List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_range.2 (lt_of_getElem? hv), hd⟩))
  constructor
  · intro h d hd
    have ht := valTransfersPre_iff.1 h.transfers
    have at_ : ∀ {i : Nat} {Q : Nat × Nat → Prop}, (∀ v, vs[i]? = some v → Q v) → OptP (vs[i]?) Q True := fun {i Q} hq => by
      cases hv : vs[i]? with
      | none => trivial
      | some v => exact hq v hv
    simp only [checksOf, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hd
    rcases hd with (rfl | rfl | rfl | rfl | rfl) | ⟨i, -, hd⟩ | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.creatorLive
    · exact h.params
    · exact h.localsOK
    · exact h.freshDst
    · exact h.paramsApart
    · simp only [phaseChecks, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine at_ fun v hv => ?_ <;> have ht := ht i v hv
      · exact ⟨ht.srcUsable, ht.dstUsable⟩
      · exact ht.srcRight
      · exact ⟨ht.sameShape, ht.disjoint⟩
      · exact ⟨ht.srcInit, ht.dstUninit⟩
      · exact ht.noOutsideDerived
      · exact ht.notPinned
      · exact ht.depsValid
    · exact h.paramsAtYield
    · exact h.anchorOrder
    · exact h.dstUsableAfter
    · exact fun i _ => at_ fun v hv => (ht i v hv).noSelfLock
    · exact h.originHidden
    · exact h.anchorOrderHeld
  · intro h
    have last : ∀ {d : Demanded}, d ∈ [Demanded.still, .order, .usable, .blocking, .hidden, .held] → d.Holds k S c ps ls vs := fun hd => h _ (List.mem_append_right _ (List.mem_append_right _ hd))
    have first : ∀ {d : Demanded}, d ∈ [Demanded.creator, .yielded, .locals, .destinations, .clear] → d.Holds k S c ps ls vs := fun hd => h _ (List.mem_append_left _ hd)
    have get : ∀ {i : Nat} {v : Nat × Nat} {Q : Nat × Nat → Prop}, vs[i]? = some v → OptP (vs[i]?) Q True → Q v := fun {i v Q} hv hq => by rw [hv] at hq; exact hq
    refine ⟨first (d := .creator) (by simp), first (d := .yielded) (by simp), first (d := .locals) (by simp), first (d := .destinations) (by simp), valTransfersPre_iff.2 fun i v hv => ?_, first (d := .clear) (by simp), last (d := .still) (by simp),
      last (d := .order) (by simp), last (d := .usable) (by simp), last (d := .hidden) (by simp), last (d := .held) (by simp)⟩
    have g₁ := get hv (h (.places i) (mem hv (by simp [phaseChecks])))
    have g₂ := get hv (h (.right i) (mem hv (by simp [phaseChecks])))
    have g₃ := get hv (h (.shape i) (mem hv (by simp [phaseChecks])))
    have g₄ := get hv (h (.contents i) (mem hv (by simp [phaseChecks])))
    have g₅ := get hv (h (.outside i) (mem hv (by simp [phaseChecks])))
    have g₆ := get hv (h (.pins i) (mem hv (by simp [phaseChecks])))
    have g₇ := get hv (h (.anchors i) (mem hv (by simp [phaseChecks])))
    exact ⟨g₁.1, g₁.2, g₂, g₃.1, g₄.1, g₄.2, g₃.2, g₅, g₆, g₇, get hv ((last (d := .blocking) (by simp)) i (List.mem_range.2 (lt_of_getElem? hv)))⟩

/-- **The first failure of a creation** (B7.5): the first condition of the list that does not hold. -/
def firstFailure (k : K) [DecidablePred k.Pinned] (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) : Option Demanded := (checksOf vs).find? fun d => decide ¬ d.Holds k S c ps ls vs

/-- **A creation is refused exactly if one condition fails, and the report is the first one** (B7.5), with all the conditions of the phases before it, and those of its phase that are read before it, established. -/
theorem firstFailure_spec [DecidablePred k.Pinned] : (firstFailure k S c ps ls vs = none ↔ SpawnValPre k S c ps ls vs) ∧
    ∀ d, firstFailure k S c ps ls vs = some d → ¬ d.Holds k S c ps ls vs ∧ ∃ l l', checksOf vs = l ++ d :: l' ∧ ∀ e ∈ l, e.Holds k S c ps ls vs := by
  constructor
  · rw [phases_pre]
    unfold firstFailure
    rw [List.find?_eq_none]
    exact forall_congr' fun d => forall_congr' fun _ => by simp
  · intro d h
    obtain ⟨h₁, l, l', h₂, h₃⟩ := List.find?_eq_some_iff_append.1 h
    exact ⟨by simpa using h₁, l, l', h₂, fun e he => by simpa using h₃ e he⟩

end

end Ern.ControlFlow
