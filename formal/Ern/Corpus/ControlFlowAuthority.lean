import Ern.Corpus.ControlFlowDefer

/-!
# Control flow corpus: operations on authorities, storage and pins (test module)

Witnesses of the forms of O2, O4, O5, O8, O15 and O16 in user code
(`specs/ERN_Memory_Model_Specification_v0.1.md`, §61, §63–§65, §74, §75; B3.3, B3.4 of
`specs/ERN_Control_Flow_Specification_v0.1.md`): for each operation, a run up to the end of the program, on both
machines, and a rejection with its first failing clause and its positive twin. A rejected request is reached by
the machine from the initial configuration, and it stays pending.

The names 0 to `k - 1` designate the places 0 to `k - 1` through their root authorities, which have the same
numbers; the first authority that a program creates is `k`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- A sequence of plans. -/
abbrev line : List (Plan Θ₂ WX) → Plan Θ₂ WX
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (line ps)

/-- The plan runs from its start to the end of the program on both machines, with the observations `os`, and
its requests are `ts`. -/
def Ends (k : Nat) (p : Plan Θ₂ WX) (os : List Obs) (ts : List Tag) : Prop :=
  p.Formed [] false ∧ (∀ m ∈ [Mach.typed, .raw], Runs (frame k p) m (start k p) (path k p 200 os)) ∧
    tags (hist k p (path k p 200 os)) = ts ++ [.exit]

instance (k : Nat) (p : Plan Θ₂ WX) (os : List Obs) (ts : List Tag) : Decidable (Ends k p os ts) := by
  unfold Ends; infer_instance

/-- The configuration at the first request that is not performed with the observations `os`. -/
abbrev halt (k : Nat) (p : Plan Θ₂ WX) (os : List Obs) : Config (Ctl Θ₂ WX) := reached k p (path k p 200 os)

/-- The plan runs on both machines with the observations `os` up to the request `d`. -/
def Meets (k : Nat) (p : Plan Θ₂ WX) (os : List Obs) (d : Demand Θ₂) : Prop :=
  p.Formed [] false ∧ (∀ m, Runs (frame k p) m (start k p) (path k p 200 os)) ∧
    Heads (frame k p) (halt k p os) d

/-! ## O2 (S1 §61) -/

/-- O2 of the right on the place 1 on the regions `rs`, whose result is bound to 20. -/
abbrev cut (rs : List (List Nat)) : Plan Θ₂ WX :=
  act (.split (.var 1) (rs.map (·.map Opd.var))) (some 20)

/-- The right on the leaf 1 is split into one region with this leaf and one without any: two authorities, one
for each region and in their order, the second one without storage. The leaf is written through the first one;
both end, and the source right is exercisable again. -/
theorem split_ends :
    Ends 3 (line [cut [[1], []], act (.write (.nth 20 0) (.lit (.data [5]))), act (.release (.nth 20 1)),
      act (.release (.nth 20 0)), put 1 6]) (quiet 6)
      [.split 1 [[1], []], .write 1 [5], .release 4, .release 3, .write 1 [6]] ∧
    ((halt 3 (cut [[1], []]) (quiet 1)).st.S.A[3]?.map (·.footprint) = some [1] ∧
      (halt 3 (cut [[1], []]) (quiet 1)).st.S.A[4]?.map (·.footprint) = some []) := by
  decide

/-- Two regions with the same leaf: every clause of O2 before their disjointness holds, and this one fails
(S1 §61.3). -/
theorem split_overlap :
    Meets 3 (cut [[1], [1]]) [] (.split 1 1 [[1], [1]]) ∧
    (let s := (halt 3 (cut [[1], [1]]) []).st.S.view 0
     s.Active 1 ∧ s.ExercisableAt 1 .modify ∧
      (∀ r ∈ [[1], [1]], ∀ p ∈ r, effective s 1 p = some .modify) ∧
      (∀ r ∈ [[1], [1]], ∀ p ∈ r, p ∈ s.afp 1 ∧ effective s 1 p ≠ none) ∧
      ¬ ([[1], [1]] : List (List Nat)).Pairwise
        fun r r' => (∀ l ∈ r, l ∉ r') ∨ (wK []).toK.DeclaredDisjoint r r') ∧
    Pending (frame 3 (cut [[1], [1]])) wExt (halt 3 (cut [[1], [1]]) []) 0 .reject := by
  have hh : Meets 3 (cut [[1], [1]]) [] (.split 1 1 [[1], [1]]) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ ([[1], [1]] : List (List Nat)).Pairwise
      fun r r' => (∀ l ∈ r, l ∉ r') ∨ (wK []).toK.DeclaredDisjoint r r' := by decide
  exact ⟨hh, ⟨by decide, by decide, by decide, by decide, hn⟩, reject_of hh.2.2 fun h => hn h.disjoint⟩

/-! ## O4 (S1 §63) -/

abbrev mv (s d : Nat) : Plan Θ₂ WX := act (.transfer (.var s) (.var d))
abbrev endAt (d : Nat) : Plan Θ₂ WX := act (.endV (.var d))
abbrev pinAt (d x : Nat) : Plan Θ₂ WX := act (.pin (.var d)) (some x)
abbrev unpinAt (d x : Nat) : Plan Θ₂ WX := act (.unpin (.var d) (.var x))

/-- The value moves with its content: the read at the destination gives the value written in the source, which
is `Moved` and can be written again. -/
theorem transfer_ends :
    Ends 4 (line [put 1 7, mv 1 2, look 2, put 1 8, look 1])
      [.none, .none, .content [7], .none, .content [8], .none]
      [.write 1 [7], .transfer 1 2, .read 2 [7], .write 1 [8], .read 1 [8]] ∧
    (halt 4 (line [put 1 7, mv 1 2]) (quiet 2)).st.S.I 1 = .moved ∧
    (halt 4 (line [put 1 7, mv 1 2]) (quiet 2)).st.V 1 = none ∧
    (halt 4 (line [put 1 7, mv 1 2]) (quiet 2)).st.V 2 = some 7 := by
  decide

/-- An O4 to a destination that is `Init`: the clauses on usability, rights, shape and source hold, and the
destination fails (S1 §63.3). The end of the former value makes the same O4 legal. -/
theorem transfer_onto_init :
    Meets 4 (line [put 1 7, put 2 8, mv 1 2]) (quiet 2) (.transfer 1 1 2 2) ∧
    (let s := (halt 4 (line [put 1 7, put 2 8, mv 1 2]) (quiet 2)).st.S.view 0
     s.Usable 1 ∧ s.Usable 2 ∧ HasRight s .modify 1 ∧ HasRight s .modify 2 ∧ SameShape s.P 1 2 ∧
      (∀ l ∈ footprint s.P 1, s.I l = .init) ∧ ¬ ∀ l ∈ footprint s.P 2, s.I l ≠ .init) ∧
    Pending (frame 4 (line [put 1 7, put 2 8, mv 1 2])) wExt
      (halt 4 (line [put 1 7, put 2 8, mv 1 2]) (quiet 2)) 0 .reject ∧
    Ends 4 (line [put 1 7, put 2 8, endAt 2, mv 1 2, look 2]) [.none, .none, .none, .none, .content [7], .none]
      [.write 1 [7], .write 2 [8], .endV 2, .transfer 1 2, .read 2 [7]] := by
  have hh : Meets 4 (line [put 1 7, put 2 8, mv 1 2]) (quiet 2) (.transfer 1 1 2 2) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ ∀ l ∈ footprint ((halt 4 (line [put 1 7, put 2 8, mv 1 2]) (quiet 2)).st.S.view 0).P 2,
      ((halt 4 (line [put 1 7, put 2 8, mv 1 2]) (quiet 2)).st.S.view 0).I l ≠ .init := by decide
  exact ⟨hh, ⟨by decide, by decide, by decide, by decide, by decide, by decide, hn⟩,
    reject_of hh.2.2 fun h => hn h.dstNotInit, by decide⟩

/-- An O4 of a pinned value: every clause before the pins holds, and the pin fails (S1 §63.5). Once the only
obligation has ended, the same O4 is legal. -/
theorem transfer_pinned :
    Meets 4 (line [put 1 7, pinAt 1 30, mv 1 2]) (quiet 2) (.transfer 1 1 2 2) ∧
    (let s := (halt 4 (line [put 1 7, pinAt 1 30, mv 1 2]) (quiet 2)).st.S.view 0
     s.Usable 1 ∧ s.Usable 2 ∧ HasRight s .modify 1 ∧ HasRight s .modify 2 ∧ SameShape s.P 1 2 ∧
      (∀ l ∈ footprint s.P 1, s.I l = .init) ∧ (∀ l ∈ footprint s.P 2, s.I l ≠ .init) ∧
      ¬ overlap s.P 1 2 ∧
      (∃ g ∈ List.range s.A.length, Grounds s .modify 1 g ∧
        ∀ j ∈ List.range s.A.length, ActiveDerivedOutside s 1 j → RightChain s g j) ∧
      s.pin 1 = true) ∧
    Pending (frame 4 (line [put 1 7, pinAt 1 30, mv 1 2])) wExt
      (halt 4 (line [put 1 7, pinAt 1 30, mv 1 2]) (quiet 2)) 0 .reject ∧
    Ends 4 (line [put 1 7, pinAt 1 30, unpinAt 1 30, mv 1 2]) (quiet 5)
      [.write 1 [7], .pin 1, .unpin 0, .transfer 1 2] := by
  have hh : Meets 4 (line [put 1 7, pinAt 1 30, mv 1 2]) (quiet 2) (.transfer 1 1 2 2) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ((halt 4 (line [put 1 7, pinAt 1 30, mv 1 2]) (quiet 2)).st.S.view 0).pin 1 = true := by decide
  refine ⟨hh, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, hn⟩, reject_of hh.2.2 fun h => ?_, by decide⟩
  have := (h.notPinned 1 (by decide)).2
  rw [hn] at this; cases this

/-! ## O5 (S1 §64) -/

abbrev obs (d x : Nat) (m : Mode := .observe) : Plan Θ₂ WX := act (.derive (.var d) m) (some x)
abbrev rel (x : Nat) : Plan Θ₂ WX := act (.release (.var x))
abbrev dep (d x : Nat) : Plan Θ₂ WX := act (.depend (.var d) (.var x))
abbrev keep (x d : Nat) : Plan Θ₂ WX := act (.install (.var x) (.var d))

/-- The place 2 depends on an observation of the leaf 1: its anchor is held until the end of the dependent
value, which releases it. -/
theorem depend_ends :
    Ends 4 (line [put 1 7, obs 1 20, put 2 8, dep 2 20, endAt 2, rel 20]) (quiet 7)
      [.write 1 [7], .derive 1, .write 2 [8], .depend 2 4, .endV 2, .release 4] ∧
    (halt 4 (line [put 1 7, obs 1 20, put 2 8, dep 2 20]) (quiet 4)).st.S.D 2 = [4] := by
  decide

/-- A program whose entry receives a derived `Modify` right on a static leaf (place 0) under the name 0 and has
two locals, the places 1 and 2, under the names 1 and 2. -/
def given (p : Plan Θ₂ WX) : Program Θ₂ WX where
  statics := [((none, none, 0), true)]
  initV := fun l => if l = 0 then some 3 else none
  prep := [(0, [0], .modify)]
  params := [1]
  locals := [(none, 0), (none, 0)]
  entryEnv := fun n => if n < 3 then some (.desig (n + 1) n) else none
  entry := p

/-- The configuration at the first request that is not performed with the observations `os`. -/
abbrev haltIn (p : Plan Θ₂ WX) (os : List Obs) : Config (Ctl Θ₂ WX) :=
  after (given p) (given p).init (solo (given p) 0 100 (given p).init os)

/-- An O5 that attaches to a place of the calling frame an anchor whose root is a local of the current frame: the
result is usable and modifiable, the anchor is active, and the order of the frames on the result fails
(S1 §64.3). The same anchor on a local is legal, and so is the parameter on this local. -/
theorem depend_frame_order :
    let p := line [put 1 7, obs 1 20, dep 0 20]
    let s := (haltIn p (quiet 4)).st.S
    (∀ m, Runs (given p) m (given p).init (solo (given p) 0 100 (given p).init (quiet 4))) ∧
    Heads (given p) (haltIn p (quiet 4)) (.depend 1 0 4) ∧
    ((s.view 0).Usable 0 ∧ HasRight (s.view 0) .modify 0 ∧ (s.view 0).Active 4 ∧
      ¬ EffAnchorOKC s 4 ((s.view 0).pframe 0)) ∧
    Pending (given p) wExt (haltIn p (quiet 4)) 0 .reject ∧
    ∀ x ∈ [20, 0], ∀ m,
      Runs (given (line [put 1 7, obs 1 20, dep 2 x])) m (given (line [put 1 7, obs 1 20, dep 2 x])).init
        (solo (given (line [put 1 7, obs 1 20, dep 2 x])) 0 100
          (given (line [put 1 7, obs 1 20, dep 2 x])).init (quiet 5)) := by
  intro p s
  have hh : Heads (given p) (haltIn p (quiet 4)) (.depend 1 0 4) := rfl
  have hn : ¬ EffAnchorOKC s 4 ((s.view 0).pframe 0) := by decide
  exact ⟨fun m => by cases m <;> decide, hh, ⟨by decide, by decide, by decide, hn⟩,
    reject_of hh fun h => hn h.anchorOrder, fun x hx m => by revert x; cases m <;> decide⟩

/-! ## O8 (S1 §65) -/

/-- An observation of the leaf 1 is stored in the leaf 2, which holds its passive representation; it is
exercised through its holder, released through it, and the content stays. -/
theorem install_ends :
    Ends 4 (line [put 1 7, obs 1 20, keep 20 2, look 2, look 20, rel 20, look 2, endAt 2])
      [.none, .none, .none, .content [54], .content [7], .none, .content [54], .none, .none]
      [.write 1 [7], .derive 1, .install 4 2, .read 2 [54], .read 1 [7], .release 4, .read 2 [54],
        .endV 2] := by
  decide

/-- The right on the leaf 2 is stored in the leaf 1, and `x` is the exclusive right on the leaf 1. Storing `x` in
the leaf `d`, designated through `y`. -/
def circle (y d : Nat) : Plan Θ₂ WX :=
  line [obs 2 20 .modify, keep 20 1, obs 1 21 .modify, act (.install (.var 21) (.var y)), look d]

/-- Storing `x` in the leaf 2 takes away the access to this leaf: its only right is held by the leaf 1, whose only
right would be held by the leaf 2. Every clause of O8 before this one holds (S1 §65.5). Storing the same
right in the leaf 3 is legal. -/
theorem install_loses_access :
    Meets 5 (circle 20 2) (quiet 3) (.install 6 5 2) ∧
    (let S := (halt 5 (circle 20 2) (quiet 3)).st.S
     OptP ((S.view 0).A[6]?) (fun y => y.active = true ∧ y.origin ≠ none ∧
        y.holder = .frame (S.view 0).top) False ∧ (S.view 0).Usable 2 ∧ isLeaf (S.view 0).P 2 ∧
      HasRight (S.view 0) .modify 2 ∧
      (∀ j ∈ List.range (S.view 0).A.length,
        OptP ((S.view 0).A[j]?) (fun z => z.active = true → z.holder ≠ .place 2) True) ∧
      (∀ l ∈ (S.view 0).afp 6, l ∉ footprint (S.view 0).P 2 ∧
        ∀ q ∈ List.range (S.view 0).P.length, OwnedIn (S.view 0).P 2 q → l ∉ footprint (S.view 0).P q) ∧
      EffAnchorOKC S 6 ((S.view 0).pframe 2) ∧ ¬ HasRight (storeEff (S.view 0) 6 2) .modify 2) ∧
    Pending (frame 5 (circle 20 2)) wExt (halt 5 (circle 20 2) (quiet 3)) 0 .reject ∧
    ∀ m, Runs (frame 5 (circle 3 3)) m (start 5 (circle 3 3))
      (path 5 (circle 3 3) 100 [.none, .none, .none, .none, .content [56]]) := by
  have hh : Meets 5 (circle 20 2) (quiet 3) (.install 6 5 2) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ HasRight (storeEff ((halt 5 (circle 20 2) (quiet 3)).st.S.view 0) 6 2) .modify 2 := by decide
  exact ⟨hh, ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, hn⟩,
    reject_of hh.2.2 fun h => hn h.keepsTarget, fun m => by cases m <;> decide⟩

/-! ## O15 and O16 (S1 §74, §75) -/

/-- Two obligations on one place: O16 ends the one that it designates, and the place stays pinned by the other
one, so that an O4 is rejected until the second O16. -/
theorem pins_apart :
    Ends 4 (line [put 1 7, pinAt 1 30, pinAt 1 31, unpinAt 1 30, unpinAt 1 31, mv 1 2]) (quiet 7)
      [.write 1 [7], .pin 1, .pin 1, .unpin 0, .unpin 1, .transfer 1 2] ∧
    (let p := line [put 1 7, pinAt 1 30, pinAt 1 31, unpinAt 1 30, mv 1 2]
     Heads (frame 4 p) (halt 4 p (quiet 4)) (.transfer 1 1 2 2) ∧
      (halt 4 p (quiet 4)).st.S.pins.map (·.active) = [false, true] ∧
      Pending (frame 4 p) wExt (halt 4 p (quiet 4)) 0 .reject) := by
  refine ⟨by decide, rfl, by decide, reject_of (d := .transfer 1 1 2 2) rfl fun h => ?_⟩
  have := (h.notPinned 1 (by decide)).2
  rw [show ((halt 4 (line [put 1 7, pinAt 1 30, pinAt 1 31, unpinAt 1 30, mv 1 2]) (quiet 4)).st.S.view 0).pin 1
    = true by decide] at this
  cases this

/-- An O15 on a usable place whose `Modify` right is not exercisable, an observation of it being alive (S1 §74).
Once the observation has ended, the same O15 is legal. -/
theorem pin_without_right :
    Meets 3 (line [obs 1 20, pinAt 1 30]) (quiet 1) (.pin 1 1) ∧
    (let s := (halt 3 (line [obs 1 20, pinAt 1 30]) (quiet 1)).st.S.view 0
     s.Usable 1 ∧ ¬ HasRight s .modify 1) ∧
    Pending (frame 3 (line [obs 1 20, pinAt 1 30])) wExt (halt 3 (line [obs 1 20, pinAt 1 30]) (quiet 1)) 0
      .reject ∧
    Ends 3 (line [obs 1 20, rel 20, pinAt 1 30, unpinAt 1 30]) (quiet 5)
      [.derive 1, .release 3, .pin 1, .unpin 0] := by
  have hh : Meets 3 (line [obs 1 20, pinAt 1 30]) (quiet 1) (.pin 1 1) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ HasRight ((halt 3 (line [obs 1 20, pinAt 1 30]) (quiet 1)).st.S.view 0) .modify 1 := by decide
  exact ⟨hh, ⟨by decide, hn⟩, reject_of hh.2.2 fun h => hn h.right, by decide⟩

/-- The contracts of the witnesses, where the external obligation 0 is not done. -/
abbrev busy : Contracts := { Θ₂ with ks := { Θ₂.ks with ExternalDone := fun o => o ≠ 0 } }

/-- An O16 of an active obligation on a usable place under an exercisable `Modify`, without `ExternalDone`
(S1 §75): it is rejected. Another obligation of the same place, whose external use is done, ends in the same
state. The state is reached by the machine. -/
theorem unpin_not_done :
    let S := (halt 4 (line [put 1 7, pinAt 1 30, pinAt 1 31]) (quiet 3)).st.S
    let st := (halt 4 (line [put 1 7, pinAt 1 30, pinAt 1 31]) (quiet 3)).st
    (OptP ((S.view 0).pins[0]?) (fun ob => ob.active = true) False ∧
      OptP ((S.view 0).pins[0]?) (fun ob => (S.view 0).Usable ob.place) False ∧
      OptP ((S.view 0).pins[0]?) (fun ob => HasRight (S.view 0) .modify ob.place) False ∧
      ¬ busy.ks.toK.ExternalDone 0) ∧
    (coreIface busy).HasClass 0 (.unpin 1 1 0) st .reject ∧
    opStepC busy.ks.toK (.unpin 0) 0 S .reject ∧ KPre 0 (.unpin 1 1 1 : Demand busy) st := by
  intro S st
  have hn : ¬ busy.ks.toK.ExternalDone 0 := fun h => h rfl
  have h1 : OptP ((S.view 0).pins[1]?) (fun ob => ob.active = true) False := by decide
  have h2 : OptP ((S.view 0).pins[1]?) (fun ob => (S.view 0).Usable ob.place) False := by decide
  have h3 : OptP ((S.view 0).pins[1]?) (fun ob => HasRight (S.view 0) .modify ob.place) False := by decide
  exact ⟨⟨by decide, by decide, by decide, hn⟩, fun h => hn h.1.externalDone,
    ⟨_, .reject fun h => hn h.externalDone, rfl⟩, ⟨h1, h2, h3, by show (1 : Nat) ≠ 0; decide⟩⟩

/-! ## The ends of rights inside a deferred body, by closing edge (B2.8.1, B3.5.5, B5.6.1–2) -/

/-- An inserted end of the right named `x`. -/
abbrev finR (x : Nat) : Plan Θ₂ WX := act (.fin (.release (.var x)))

/-- `x = 1`, `e` an observation of `x`, `errdefer { read e }`, `defer { read e; x = 2 }`, in this order or in the
other one, in a scope left by the reason `r`. The body of the `defer` ends `e` between its two operations on
the edge where nothing after them needs `e`: the ordinary one in the first order, both in the other one. -/
def watched (errFirst : Bool) (r : Reason) : Plan Θ₂ WX :=
  let e := later 0 (look 40) true
  let d := later 1 (line [look 40,
    if errFirst then .edge (some 9) (finR 40) .skip else .edge (some 9) (finR 40) (finR 40), put 1 2])
  .block 9 none <| .scope { id := 0 } <| line <| [put 1 1, obs 1 40] ++ (if errFirst then [e, d] else [d, e]) ++
    [.exit ⟨9, r, 0⟩ none]

/-- The two orders of the two registrations. With the `errdefer` first, the ordinary edge ends `e` between the read
and the write of the `defer`; on the error edge the `errdefer`, which runs last, still needs `e`, so no end is
placed before the write, which is rejected at the effective `Modify` right with the earlier clauses of O10
met. With the `errdefer` last, both edges end `e` before the write, and both run. In every case each action is
registered once (B5.6.1). -/
theorem watched_edges :
    Ends 2 (watched true .ordinary) [.none, .none, .content [1], .none, .none, .none]
      [.write 1 [1], .derive 1, .read 1 [1], .release 2, .write 1 [2]] ∧
    Meets 2 (watched true .error) [.none, .none, .content [1]] (.write 1 1 [2]) ∧
    (let S := (halt 2 (watched true .error) [.none, .none, .content [1]]).st.S
     (∀ l ∈ region S 1, LeafOfUsable (S.view 0) l) ∧ (S.view 0).ExercisableAt 1 .modify ∧
      ¬ ∀ l ∈ region S 1, effective (S.view 0) 1 l = some .modify) ∧
    Pending (frame 2 (watched true .error)) wExt (halt 2 (watched true .error) [.none, .none, .content [1]]) 0
      .reject ∧
    Ends 2 (watched false .ordinary) [.none, .none, .content [1], .none, .none, .none]
      [.write 1 [1], .derive 1, .read 1 [1], .release 2, .write 1 [2]] ∧
    Ends 2 (watched false .error) [.none, .none, .content [1], .content [1], .none, .none, .none]
      [.write 1 [1], .derive 1, .read 1 [1], .read 1 [1], .release 2, .write 1 [2]] ∧
    ∀ b ∈ [true, false], (events (hist 2 (watched b .ordinary) (path 2 (watched b .ordinary) 200
      [.none, .none, .content [1], .none, .none, .none]))).filter (fun e => e matches .enroll _ _) =
        if b then [.enroll 0 0, .enroll 0 1] else [.enroll 0 1, .enroll 0 0] := by
  have hh : Meets 2 (watched true .error) [.none, .none, .content [1]] (.write 1 1 [2]) :=
    ⟨by decide, fun m => by cases m <;> decide, rfl⟩
  have hn : ¬ ∀ l ∈ region (halt 2 (watched true .error) [.none, .none, .content [1]]).st.S 1,
      effective ((halt 2 (watched true .error) [.none, .none, .content [1]]).st.S.view 0) 1 l = some .modify := by
    decide
  exact ⟨by decide, hh, ⟨by decide, by decide, hn⟩, reject_of hh.2.2 fun h => hn h.effectiveModify, by decide,
    by decide, by decide⟩

/-- A scope left by one of two edges of the same reason, whose deferred action reads the observation 40. The
first edge continues with another read of it, the second one does not: the body ends the observation on
the second edge only. The number `n` distinguishes the edges either by their targets or by their sites. -/
def continued (site : Bool) (b : Nat) : Plan Θ₂ WX :=
  let away : Way := if site then ⟨8, .ordinary, 1⟩ else 9
  let body := .scope { id := 0 } <| line [put 1 1, obs 1 40,
    later 0 (line [look 40, .edge (some away) (finR 40) .skip]), val b 20,
    .cond (.var 20) (.exit ⟨8, .ordinary, 0⟩ (some (.lit (.data [1])))) (.exit away (some (.lit (.data [0]))))]
  line [.block 9 none <| line [.block 8 (some 21) body,
    .cond (.var 21) (line [look 40, finR 40]) .skip], put 1 2]

/-- Two edges with one reason and different continuations need different ends in the same body (B3.5.5). Here the
targets differ, or the sites of the two transfers to one target. Each run ends the observation once, after
its last use, before the write; exchanging the two placements makes the read of the first continuation use
an authority that has ended. -/
theorem continued_edges :
    ∀ site ∈ [true, false],
      Ends 2 (continued site 1) [.none, .none, .none, .content [1], .content [1], .none, .none, .none]
        [.write 1 [1], .derive 1, .read 1 [1], .read 1 [1], .release 2, .write 1 [2]] ∧
      Ends 2 (continued site 0) [.none, .none, .none, .content [1], .none, .none, .none]
        [.write 1 [1], .derive 1, .read 1 [1], .release 2, .write 1 [2]] := by
  decide

end Ern.Corpus.ControlFlow
