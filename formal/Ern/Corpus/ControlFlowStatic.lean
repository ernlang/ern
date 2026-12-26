import Ern.ControlFlow.Accept
import Ern.Corpus.ControlFlowTurns

/-!
# Verdicts of the static judgment: paths and loops (B3.6, Appendix C)

Each statement evaluates `judge` on a source: the designation, then the judgment of the designated plan. A refusal gives the
points and the clauses that the computation leaves without a guarantee. The verdict of a case and that of its variation are in
one theorem. No statement here bears on an execution.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The entry and its contracts -/

/-- The index of the root authority that covers the place `x` of an entry. -/
def rootAt (places : UnitShape) (x : Nat) : Nat :=
  (Decls.rootsOf places).idxOf ((List.range places.length).foldl (fun y _ => ((places[y]?).bind (·.1)).getD y) x)

/-- The declarations of an entry whose name `x` designates the place `x` through the root authority of its value. -/
def entryDecl (places : UnitShape) (valued residual : List Nat := []) (route : List (Nat × List Nat) := [])
    (common : List (Nat × List Nat) := []) : Decls :=
  { decl places valued residual route common with
    entry :=
      { names := (List.range places.length).map fun x => (nVar x, .desig (root (rootAt places x)) (root x))
        rights := (Decls.rootsOf places).zipIdx.map fun x => (root x.2, { foot := [root x.1] }) } }

/-- The contracts of `Θ₂` read by the judgment, with the facts of this entry: the root authorities are held by the frame, the
leaves of `init` are initialized, and the frame has a caller. -/
def entryRules (places : UnitShape) (init : List Nat := [0]) : Rules where
  atomic _ := false
  fixed _ := false
  valid _ v := decide (v < 100)
  owes _ _ := false
  mayOwe _ := false
  stores _ := true
  outer _ := false
  freeable := true
  domain _ := true
  real _ := true
  rights := (Decls.rootsOf places).length
  entry := .caller ::
    ((List.range places.length).flatMap fun x =>
      [.bound (nVar x), .right (nVar x) 0 (root (rootAt places x)), .place (nVar x) 0 (root x), .live (root x)] ++
      if places.any (fun s => s.1 = some x) then [] else
        [.foot (root (rootAt places x)) (root x), .ini (root x) (if x ∈ init then .init else .uninit)]) ++
    (List.range (Decls.rootsOf places).length).flatMap fun a => [.act (root a), .excl (root a), .framed (root a)]
  cap := 10

/-- `k` places of one leaf. -/
abbrev leaves' (k : Nat) : UnitShape := List.replicate k (none, 0)

/-- The names of an operation. -/
def namesOf (h : SHead) : List Nat :=
  let f : Opd → List Nat := fun | .var x | .nth x _ => [x] | .lit _ => []
  match h with
  | .read d | .write d | .cas d | .endV d | .derive d | .split d _ | .release d | .fin (.release d) | .fin (.endV d) | .pin d
  | .unpin d => f d
  | .transfer o d | .depend o d | .install o d => f o ++ f d
  | .pass | .other => []

/-- Declared routes: each operation on a name of `m` has the designated providers that `m` gives (B3.2.2). -/
def routes (m : List (Nat × List Nat)) (b : Plan Θ₂ WX) : List (Nat × List Nat) :=
  b.heads.zipIdx.filterMap fun h => match h.1.map fun h => (namesOf h.skel).flatMap fun x => (pick m x).getD [] with
    | some (x :: l) => some (h.2, x :: l)
    | _ => none

/-- The unmet obligations of a verdict, by point of the plan. -/
def verdict (Γ : Decls) (G : Rules) (b : Plan Θ₂ WX) : Option (Except Cause (List (SCur × Clause))) :=
  (judge Γ G 3000 b).map fun r => r.map fun l => l.map fun x => (x.1.cur, x.2)

/-- The source `b` is accepted, or refused with the unmet obligations `l`. -/
abbrev Admits (Γ : Decls) (G : Rules) (b : Plan Θ₂ WX) : Prop := verdict Γ G b = some (.ok [])
abbrev Rejects (Γ : Decls) (G : Rules) (b : Plan Θ₂ WX) (l : List (SCur × Clause)) : Prop :=
  verdict Γ G b = some (.ok l) ∧ l ≠ []

/-- The verdicts are those of the judgment, on the only designated plan. -/
theorem admits_judged {Γ : Decls} {G : Rules} {b : Plan Θ₂ WX} (h : Admits Γ G b) : Judged Γ G b := by
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h
  refine (judge_iff hr).1 ?_
  rcases r with c | l
  · cases e
  · cases l with
    | nil => rfl
    | cons => cases e

theorem rejects_judged {Γ : Decls} {G : Rules} {b : Plan Θ₂ WX} {l : List (SCur × Clause)} (h : Rejects Γ G b l) :
    ¬ Judged Γ G b := fun hj => by
  obtain ⟨r, hr, e⟩ := Option.map_eq_some_iff.1 h.1
  cases (judge_iff hr).2 hj
  exact h.2 (Except.ok.inj e : [] = l).symm

/-- A formation error is a refusal, whatever the contracts are. -/
theorem misformed_judged {Γ : Decls} {G : Rules} {b : Plan Θ₂ WX} {c : Cause} (h : Misformed Γ b c) : ¬ Judged Γ G b :=
  fun ⟨d, hd, _⟩ => (no_plan h).2 d hd

abbrev four : Decls := entryDecl (leaves' 4)
abbrev plain : Rules := entryRules (leaves' 4)

/-- `ask x` gives to `x` a scalar read at the provider: its value is not known. -/
abbrev ask (x : Nat) : Plan Θ₂ WX := look 0 (some x)
abbrev on (x : Nat) (p : Plan Θ₂ WX) (q : Plan Θ₂ WX := .skip) : Plan Θ₂ WX := .cond (.var x) p q

/-- `while c { p }`: `next` goes to the condition, `leave` leaves the loop, and `q` is done when the condition is false. -/
abbrev while' (p : Plan Θ₂ WX) (q : Plan Θ₂ WX := .skip) : Plan Θ₂ WX :=
  .block 9 none (.loop (.block 8 none (.seq (ask 30) (.cond (.var 30) p (.seq q (.exit ⟨9, .ordinary, 0⟩ none))))))
abbrev next : Plan Θ₂ WX := .exit ⟨8, .ordinary, 1⟩ none
abbrev leave : Plan Θ₂ WX := .exit ⟨9, .ordinary, 2⟩ none

/-! ## Joins -/

/-- **CF-T01**. One path reaches the common read without an initialized leaf (S1 §66); each path writes it. -/
theorem init_on_each_path :
    Rejects four plain (line [ask 30, on 30 (put 1 1), look 1]) [(.run 10, .content)] ∧
    Admits four plain (line [ask 30, on 30 (put 1 1) (put 1 2), look 1]) := by decide +kernel

/-- Two values of two parts each: 1 with 2 and 3, 5 with 6 and 7. -/
abbrev pairs' : UnitShape :=
  [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (none, 0), (none, 0), (some 5, 0), (some 5, 0)]

/-- **CF-T02**. A read and an O4 of a whole with an uninitialized part (S1 §63, §66); the established part can be read and
moved, and so can the whole when both parts are. -/
theorem established_part :
    Rejects (entryDecl pairs') (entryRules pairs') (line [put 2 1, look 1]) [(.run 4, .content)] ∧
    Rejects (entryDecl pairs') (entryRules pairs') (line [put 2 1, mv 1 5]) [(.run 4, .content)] ∧
    Admits (entryDecl pairs') (entryRules pairs') (line [put 2 1, look 2, mv 2 6, look 6]) ∧
    Admits (entryDecl pairs') (entryRules pairs') (line [put 2 1, put 3 1, mv 1 5, look 5]) := by decide +kernel

/-- **CF-T03**. One branch consumes the value before the common read (S1 §63); it writes it again. -/
theorem consumed_on_a_branch :
    Rejects four plain (line [put 1 1, ask 30, on 30 (mv 1 2), look 1]) [(.run 14, .content)] ∧
    Admits four plain (line [put 1 1, ask 30, on 30 (line [mv 1 2, put 1 3]), look 1]) := by decide +kernel

/-- **CF-T54**. After a join of two rights, none is chosen: the common name designates no role (B3.2.1). Each edge ends its own
right, and the common write is permitted. -/
theorem no_choice_after_join :
    Misformed four (.scope { id := 7, names := [20] } (line [put 1 1, put 2 1, ask 30,
      on 30 (line [obs 1 21, .intro 20 (.var 21)]) (line [obs 2 22, .intro 20 (.var 22)]), look 20])) (.ambiguous 25) ∧
    Admits four plain (line [put 1 1, put 2 1, ask 30, on 30 (line [obs 1 21, look 21]) (line [obs 2 22, look 22]),
      put 1 2]) := by decide +kernel

/-- Two tests of one value are not correlated (B3.6.2): the read is safe in every execution and it is refused. Both branches
of the first test write in the variation. -/
theorem no_correlation :
    Rejects four plain (line [ask 30, on 30 (put 1 1), on 30 (look 1)]) [(.run 11, .content)] ∧
    Admits four plain (line [ask 30, on 30 (put 1 1) (put 1 2), on 30 (look 1)]) := by decide +kernel

end Ern.Corpus.ControlFlow
