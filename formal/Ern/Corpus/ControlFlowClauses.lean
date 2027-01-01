import Ern.Corpus.ControlFlowProtected

/-!
# Control flow corpus: the first clause that refuses a request (test module)

`conditions` lists the conditions of the kernel on a request, in the order of Spec 1, each with its place `(section, item, rank)`: the rank tells apart the
conditions of one item. `conditions_iff`: together they are the precondition of the request, so a witness that names the first one that fails
(`refusal`) states that all the previous ones hold, and that the request is refused.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The place of a condition in Spec 1: its section, its item, and its rank in this item. -/
abbrev At := Nat × Nat × Nat

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- The conditions of S1 §60 on an O1. -/
def ofDerive (s : S3) (a : Nat) (ls : List Nat) (m : Mode) : List (At × Bool) :=
  [((60, 1, 1), s.Active a), ((60, 1, 2), s.ExercisableAt a m), ((60, 1, 3), ∀ x ∈ s.ancs a, s.Active x),
   ((60, 2, 1), ∀ l ∈ ls, l < s.P.length ∧ isLeaf s.P l), ((60, 2, 2), ∀ l ∈ ls, l ∈ s.afp a), ((60, 2, 3), ∀ l ∈ ls, Access.Allows (effective s a l) m),
   ((60, 3, 1), ∀ b ∈ List.range s.A.length, OptP (s.A[b]?) (fun y => y.active = true → b ∉ a :: s.ancs a → (∃ l ∈ ls, l ∈ y.footprint) → y.mode = .observe ∧ m = .observe) True),
   ((60, 4, 1), s.top ∈ s.F)]

/-- The conditions of S1 §72 on an O6. -/
def ofEnter (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) : List (At × Bool) :=
  [((72, 1, 1), S.stk c ≠ []), ((72, 1, 2), ∀ a ∈ ps, OptP ((S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view c).top ∧ y.origin ≠ none) False),
   ((72, 2, 1), ShapeOK S.P.length ls.toShape), ((72, 3, 1), ∀ p ∈ ps, ParamOriginHidden ((enterEffC S c ps ls).view c) p),
   ((72, 4, 1), AnchorOrderHeldC (enterEffC S c ps ls))]

variable (at4 sat) in
/-- The conditions of S1 §73 on an O7. -/
def ofExit (S : SC) (c : Nat) : List (At × Bool) :=
  [((73, 1, 1), (S.stk c).tail ≠ []),
   ((73, 2, 1), ∀ q ∈ List.range S.P.length, ({ S.view c with F := (S.view c).F.tail } : S3).Usable q →
      ∀ x ∈ S.D q, firstSurv (S.view c) (S.view c).F.tail (x :: (S.view c).ancs x) ≠ none),
   ((73, 3, 1), ∀ q ∈ List.range S.P.length, (S.view c).Usable q → ¬ ({ S.view c with F := (S.view c).F.tail } : S3).Usable q →
      ∀ l ∈ footprint S.P q, (S.view c).pin l = false ∧ ¬ (capK at4 sat).toK.Pinned l),
   ((73, 4, 1), ∀ a ∈ List.range S.A.length, Survives (S.view c) (S.view c).F.tail a → (S.view c).org a ≠ none →
      firstSurv (S.view c) (S.view c).F.tail ((S.view c).ancs a) ≠ none),
   ((73, 5, 1), AnchorOrderHeldC (exitEffC S c))]

/-- The conditions of the kernel on a request of context `c`, in the order of Spec 1. A form that is not listed has none here. -/
def conditions (S : SC) (c : Nat) : Demand (capΘ at4 sat ends) → List (At × Bool)
  | .derive a p m => ofDerive (S.view c) a (region S p) m
  | .bootDerive a rg m => ofDerive (S.view c) a rg m
  | .release a => let s := S.view c
    [((62, 1, 1), s.Active a), ((62, 1, 2), OptP (s.A[a]?) (fun y => y.origin ≠ none) False), ((62, 2, 1), OptP (s.A[a]?) (fun y => HolderRight s y.holder) False),
     ((62, 3, 1), ∀ j ∈ List.range s.A.length, a ∈ s.ancs j → ¬ s.Active j),
     ((62, 4, 1), ∀ q ∈ List.range s.P.length, s.Usable q → a ∈ s.D q → (s.A[a]?).map (·.holder) = some (.place q))]
  | .transfer _ src _ dst => let s := S.view c
    [((63, 1, 1), s.Usable src), ((63, 1, 2), s.Usable dst), ((63, 1, 3), HasRight s .modify src), ((63, 1, 4), HasRight s .modify dst),
     ((63, 2, 1), SameShape s.P src dst), ((63, 3, 1), ∀ l ∈ footprint s.P src, s.I l = .init), ((63, 3, 2), ∀ l ∈ footprint s.P dst, s.I l ≠ .init),
     ((63, 3, 3), ¬ overlap s.P src dst),
     ((63, 4, 1), ∃ g ∈ List.range s.A.length, Grounds s .modify src g ∧ ∀ j ∈ List.range s.A.length, ActiveDerivedOutside s src j → RightChain s g j),
     ((63, 5, 1), ∀ l ∈ footprint s.P src, ¬ (capK at4 sat).toK.Pinned l ∧ s.pin l = false), ((63, 6, 1), ∀ x ∈ movedDeps s src, s.Active x),
     ((63, 6, 2), AnchorOrderC (transferEffC S c src dst)),
     ((63, 7, 1), ∀ x ∈ List.range s.A.length, AnchorMoves s src x → ∀ q ∈ List.range s.P.length, (transferEff s src dst).Usable q →
        OptP ((transferEff s src dst).A[x]?) (fun y => y.active = true → y.holder = .place q →
          EffAnchorOKC (transferEffC S c src dst) x ((transferEff s src dst).pframe q)) True),
     ((63, 8, 1), NoLocalSelfLock s src dst), ((63, 9, 1), (transferEff s src dst).Usable dst)]
  | .depend _ q x => let s := S.view c
    [((64, 1, 1), s.Usable q), ((64, 1, 2), HasRight s .modify q), ((64, 2, 1), s.Active x), ((64, 3, 1), EffAnchorOKC S x (s.pframe q))]
  | .install x _ p => let s := S.view c
    [((65, 1, 1), OptP (s.A[x]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame s.top) False), ((65, 2, 1), s.Usable p), ((65, 2, 2), isLeaf s.P p),
     ((65, 2, 3), HasRight s .modify p), ((65, 2, 4), ∀ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun z => z.active = true → z.holder ≠ .place p) True),
     ((65, 3, 1), ∀ l ∈ s.afp x, l ∉ footprint s.P p ∧ ∀ q ∈ List.range s.P.length, OwnedIn s.P p q → l ∉ footprint s.P q),
     ((65, 4, 1), EffAnchorOKC S x (s.pframe p)), ((65, 5, 1), HasRight (storeEff s x p) .modify p), ((65, 5, 2), AnchorOrderHeldC (storeEffC S c x p))]
  | .readV a p | .follow a p _ => let s := S.view c
    [((66, 1, 1), ∀ l ∈ region S p, LeafOfUsable s l), ((66, 1, 2), ∀ l ∈ region S p, s.I l = .init), ((66, 2, 1), s.ExercisableAt a .observe),
     ((66, 2, 2), ∀ l ∈ region S p, effective s a l ≠ none), ((66, 3, 1), ∀ l ∈ region S p, DepsValid s l)]
  | .write a p _ => let s := S.view c
    [((67, 1, 1), ∀ l ∈ region S p, LeafOfUsable s l), ((67, 1, 2), s.ExercisableAt a .modify), ((67, 1, 3), ∀ l ∈ region S p, effective s a l = some .modify),
     ((67, 2, 1), ∀ l ∈ region S p, ∀ b ∈ List.range s.A.length, b ≠ a → effective s b l = none), ((67, 3, 1), ∀ l ∈ region S p, DepsValid s l)]
  | .endV p => let s := S.view c
    [((69, 1, 1), s.Usable p), ((69, 1, 2), HasRight s .modify p),
     ((69, 2, 1), ∃ g ∈ List.range s.A.length, Grounds s .modify p g ∧ ∀ j ∈ List.range s.A.length, RightChain s g j ∨ EndUseAccessOK s p j),
     ((69, 2, 2), ∀ a ∈ List.range s.A.length, ∀ j ∈ List.range s.A.length, s.Active a → ¬ (endUseEff s p).Active a → a ∈ s.ancs j → ¬ (endUseEff s p).Active j),
     ((69, 3, 1), ∀ q ∈ List.range s.P.length, (endUseS s p).Usable q → ∀ x ∈ (endUseS s p).D q, EndUseAnchorOK s p x),
     ((69, 4, 1), ∀ l ∈ List.range s.P.length, EndingLeaf s p l → s.pin l = false ∧ ¬ (capK at4 sat).toK.Pinned l)]
  | .free p a => let s := S.view c
    [((70, 1, 1), OwnedRoot s p), ((70, 2, 1), (capK at4 sat).toK.Deallocable p), ((70, 2, 2), (capK at4 sat).toK.FreeCompat p a), ((70, 3, 1), HasRight s .modify p),
     ((70, 3, 2), ∃ g ∈ List.range s.A.length, Grounds s .modify p g ∧ ∀ j ∈ List.range s.A.length, RightChain s g j ∨ FreeAccessOK s p j),
     ((70, 3, 3), ∀ a ∈ List.range s.A.length, ∀ j ∈ List.range s.A.length, s.Active a → ¬ (freeEff s p).Active a → a ∈ s.ancs j → ¬ (freeEff s p).Active j),
     ((70, 3, 4), ∀ q ∈ List.range s.P.length, (freeS s p).Usable q → ∀ x ∈ s.D q, FreeAnchorOK s p x),
     ((70, 4, 1), ∀ l ∈ List.range s.P.length, FreedLeaf s p l → s.pin l = false ∧ ¬ (capK at4 sat).toK.Pinned l)]
  | .alloc pr ow sh => let s := S.view c; let ls := sh.at S.P.length
    [((71, 1, 1), ls ≠ []), ((71, 1, 2), ShapeOK s.P.length ls.toShape), ((71, 1, 3), (rootIdx ls.toShape).length = 1), ((71, 2, 1), s.Usable pr),
     ((71, 2, 2), ∀ l ∈ footprint s.P pr, s.I l = .init),
     ((71, 2, 3), HasRight s .modify pr ∨ ∃ via ∈ List.range s.A.length, WriteSharedPre (capK at4 sat).toK s via (footprint s.P pr)), ((71, 3, 1), HasRight s .modify ow),
     ((71, 3, 2), s.Usable ow)]
  | .enter ps s => ofEnter S c ps (s.at S.P.length)
  | .bootEnter ps ls => ofEnter S c ps ls
  | .exit | .bootExit => ofExit at4 sat S c
  | _ => []

/-- The forms that `conditions` lists. -/
def Listed : Demand (capΘ at4 sat ends) → Prop
  | .derive _ _ _ | .bootDerive _ _ _ | .release _ | .transfer _ _ _ _ | .depend _ _ _ | .install _ _ _ | .readV _ _ | .follow _ _ _ | .write _ _ _ | .endV _ | .free _ _
  | .alloc _ _ _ | .enter _ _ | .bootEnter _ _ | .exit | .bootExit => True
  | _ => False

/-- **The conditions of the list are those of the kernel** (S1 §60–§73), for each listed form: neither more nor less. -/
theorem conditions_iff {st : Shared} {c : Nat} {d : Demand (capΘ at4 sat ends)} (hd : Listed d) : (∀ x ∈ conditions st.S c d, x.2 = true) ↔ KPre c d st := by
  cases d <;> first
    | exact hd.elim
    | (simp only [conditions, ofDerive, ofEnter, ofExit, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, decide_eq_true_eq]
       constructor
       · intro h
         first
           | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
               h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
           | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩
           | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩
           | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
           | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
           | exact ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.1, h.2.2.2.2⟩
           | exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩
       · intro h; cases h; repeat' (first | assumption | apply And.intro))

/-- The place of the first condition that a request fails, if any. -/
def firstOf (l : List (At × Bool)) : Option At := (l.find? fun x => !x.2).map (·.1)

end

/-- These conditions under the contracts `Θc`. -/
abbrev clauses (S : SC) (c : Nat) (d : Demand Θc) : List (At × Bool) := conditions S c d

/-- **The conditions of the list are those of the kernel** (S1 §60–§73), for each listed form: neither more nor less. -/
theorem clauses_iff {st : Shared} {c : Nat} {d : Demand Θc} (hd : Listed d) : (∀ x ∈ clauses st.S c d, x.2 = true) ↔ KPre c d st := conditions_iff hd

/-- The first condition that refuses the pending request of context 0. -/
def refusal (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Option At := (asked P σ).bind fun d => firstOf (clauses σ.st.S 0 d)

/-- A named refusal is a refusal (B1.3): the request is formed, and its precondition does not hold. -/
theorem refused {P : Program Θc Empty} {σ : Config (Ctl Θc Empty)} {x : At} (h : refusal P σ = some x) (hl : ∀ d, asked P σ = some d → Listed d) :
    Pending P (Ext.empty Θc) σ 0 .reject := by
  obtain ⟨d, hd, hf⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨y, hy, -⟩ := Option.map_eq_some_iff.1 hf
  have hy' := List.find?_some hy
  unfold asked at hd
  split at hd
  · rename_i d' hr
    cases hd
    obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
    refine ⟨q, _, hq, hr, fun hleg => ?_⟩
    have := (clauses_iff (hl d (by unfold asked; rw [hq]; simp [hr]))).2 hleg.1 y (List.mem_of_find?_eq_some hy)
    rw [this] at hy'; cases hy'
  · cases hd

/-- The pending request of context 0 is `k`, and the first of its conditions that fails is `x`. -/
abbrev Refuses (P : Program Θc Empty) (k : Mark) (x : At) (σ : Config (Ctl Θc Empty)) : Prop := (asked P σ).map markOf = some k ∧ refusal P σ = some x

/-- After `n` transitions, whose operations are `l`, the request `k` is refused at the clause `x`. -/
abbrev Stuck (P : Program Θc Empty) (m : Mach) (n : Nat) (l : List Mark) (k : Mark) (x : At) : Prop := Shown P m n l (Refuses P k x)

end Ern.Corpus.ControlFlow.Calls
