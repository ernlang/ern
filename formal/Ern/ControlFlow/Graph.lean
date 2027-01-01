import Ern.ControlFlow.Machine

/-!
# The finite control graph of a plan (B3.2.1, B3.5.2)

* `Skel`: what the designation of the ends reads of a plan. It carries no contract: no type, no operation of `Θ`, no
  legality datum (B3.1.1);
* `Skel.sub`: the sub-plan at a position, the positions being the preorder indices of the elaborated plan;
* `Node`: a static control, the active evaluation and its continuations given by positions. An activation has no
  identity here, only its position, its registered sites and whether its unit is due;
* `Skel.succ`: the edges out of a node, with all the declared outcomes of its action.

A registration that would put twice one site in one activation has no static control: the number of the
instances would not be bounded by the structural names (B3.2.1). It has no edge and `Skel.repeats` tells it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Skeletons -/

/-- What the designation reads of an operation: its operands and the kind of its announced effect (B3.5.2). -/
inductive SHead where
  | pass
  | read (d : Opd)
  | write (d : Opd)
  | cas (d : Opd)
  | endV (d : Opd)
  | derive (d : Opd)
  | release (d : Opd)
  | split (d : Opd) (rs : List (List Opd))
  | transfer (s d : Opd)
  | depend (d x : Opd)
  | install (x d : Opd)
  | pin (d : Opd)
  | unpin (d : Opd)
  | fin (e : EndOp)
  | other
deriving DecidableEq, Repr

/-- The skeleton of a plan (B3.1.1): its control, its scopes and actions, and the skeletons of its operations. -/
inductive Skel where
  | skip
  | op (h : SHead) (x : Option Nat) (alt fail : Skel)
  | seq (p q : Skel)
  | cond (p q : Skel)
  | loop (p : Skel)
  | block (ℓ : Nat) (x : Option Nat) (p : Skel)
  | exit (w : Way) (o : Option Opd)
  | trap
  | scope (d : ScopeDecl) (p : Skel)
  | intro (x : Nat) (o : Opd)
  | register (a : ActDecl) (p : Skel)
  | edge (w : Option Way) (p q : Skel)
  /-- A call (B4.4.1), or a launch (B7.3). The graph does not go through it: the computed verdict refuses it, and says so (`Skel.called`). -/
  | call

section
variable {Θ : Contracts} {X : Type}

/-- The skeleton of an operation. -/
def Head.skel : Head Θ X → SHead
  | .value _ _ | .pure _ _ | .join _ => .pass
  | .readV d | .observe d _ => .read d
  | .write d _ | .store d _ _ | .rmw d _ _ _ => .write d
  | .cas d _ _ _ _ _ => .cas d
  | .endV d => .endV d
  | .derive d _ => .derive d
  | .release d => .release d
  | .split d rs => .split d rs
  | .transfer s d => .transfer s d
  | .depend d x => .depend d x
  | .install x d => .install x d
  | .pin d => .pin d
  | .unpin d _ => .unpin d
  | .fin e => .fin e
  | .follow _ _ | .mutex _ | .ext _ _ => .other

/-- The skeleton of a plan. -/
def Plan.skel : Plan Θ X → Skel
  | .skip => .skip
  | .op h x p q => .op h.skel x p.skel q.skel
  | .seq p q => .seq p.skel q.skel
  | .cond _ p q => .cond p.skel q.skel
  | .loop p => .loop p.skel
  | .block ℓ x p => .block ℓ x p.skel
  | .exit w o => .exit w o
  | .trap => .trap
  | .scope d p => .scope d p.skel
  | .intro x o => .intro x o
  | .register a p => .register a p.skel
  | .edge w p q => .edge w p.skel q.skel
  | .call _ | .launch _ _ => .call

end

/-! ## Positions -/

/-- The number of positions of a plan. -/
def Skel.size : Skel → Nat
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => 1 + (p.size + q.size)
  | .loop p | .block _ _ p | .scope _ p | .register _ p => 1 + p.size
  | .skip | .exit _ _ | .trap | .intro _ _ | .call => 1

/-- The sub-plan at a position (B3.2.1). The position of an operation is the ordinal of its site in the elaboration
(B3.5.6). -/
def Skel.sub : Skel → Nat → Option Skel
  | p, 0 => some p
  | .op _ _ p q, i + 1 | .seq p q, i + 1 | .cond p q, i + 1 | .edge _ p q, i + 1 =>
      if i < p.size then p.sub i else q.sub (i - p.size)
  | .loop p, i + 1 | .block _ _ p, i + 1 | .scope _ p, i + 1 | .register _ p, i + 1 => p.sub i
  | .skip, _ + 1 | .exit _ _, _ + 1 | .trap, _ + 1 | .intro _ _, _ + 1 | .call, _ + 1 => none

/-- The position of the first call of a plan, if any, wherever it is: in an alternative that the graph does not reach or in the
body of an action too (B3.6.3). -/
def Skel.called : Skel → Option Nat
  | .call => some 0
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q =>
      (p.called.map (· + 1)).or (q.called.map (· + p.size + 1))
  | .loop p | .block _ _ p | .scope _ p | .register _ p => p.called.map (· + 1)
  | .skip | .exit _ _ | .trap | .intro _ _ => none

/-- The position given by `Skel.called` is that of a call, and none is given exactly when no position is that of a call. -/
theorem Skel.called_spec : ∀ P : Skel, (∀ i, P.called = some i → i < P.size ∧ P.sub i = some .call) ∧
    (P.called = none → ∀ i, P.sub i ≠ some .call)
  | .call => ⟨fun i h => by cases h; exact ⟨Nat.one_pos, rfl⟩, fun h => by cases h⟩
  | .op _ _ p q | .seq p q | .cond p q | .edge _ p q => by
    obtain ⟨p₁, p₂⟩ := called_spec p
    obtain ⟨q₁, q₂⟩ := called_spec q
    constructor
    · intro i h
      simp only [called] at h
      cases hp : p.called with
      | some j =>
        rw [hp] at h; cases h
        obtain ⟨hj, hs⟩ := p₁ j hp
        refine ⟨by simp only [size]; omega, ?_⟩
        simp only [Skel.sub, hj, ite_true]; exact hs
      | none =>
        rw [hp] at h
        obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨hj, hs⟩ := q₁ j hj
        have : ¬ j + p.size < p.size := by omega
        refine ⟨by simp only [size]; omega, ?_⟩
        simp only [Skel.sub, this, ite_false, Nat.add_sub_cancel]; exact hs
    · intro h i
      simp only [called, Option.or_eq_none_iff, Option.map_eq_none_iff] at h
      cases i with
      | zero => simp [Skel.sub]
      | succ i =>
        simp only [Skel.sub]
        split
        · exact p₂ h.1 i
        · exact q₂ h.2 _
  | .loop p | .block _ _ p | .scope _ p | .register _ p => by
    obtain ⟨p₁, p₂⟩ := called_spec p
    constructor
    · intro i h
      obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨hj, hs⟩ := p₁ j hj
      exact ⟨by simp only [size]; omega, hs⟩
    · intro h i
      cases i with
      | zero => simp [Skel.sub]
      | succ i => exact p₂ (Option.map_eq_none_iff.1 h) i
  | .skip | .exit _ _ | .trap | .intro _ _ => ⟨fun i h => (by cases h), fun _ i => by cases i <;> simp [Skel.sub]⟩

theorem Plan.callFree_iff {Θ : Contracts} {X : Type} : ∀ {p : Plan Θ X}, p.CallFree ↔ p.skel.called = none
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => by
    simp only [Plan.CallFree, Plan.skel, Skel.called, Option.or_eq_none_iff, Option.map_eq_none_iff, callFree_iff (p := p),
      callFree_iff (p := q)]
  | .loop p | .block _ _ p | .scope _ p | .register _ p => by
    simp only [Plan.CallFree, Plan.skel, Skel.called, Option.map_eq_none_iff, callFree_iff (p := p)]
  | .call _ | .launch _ _ => ⟨fun h => h.elim, fun h => by cases h⟩
  | .skip | .exit _ _ | .trap | .intro _ _ => ⟨fun _ => rfl, fun _ => trivial⟩

/-- The position of the second part of a plan with two parts, from that of the plan. -/
def Skel.next (i : Nat) : Option Skel → Nat
  | some (.op _ _ p _) | some (.seq p _) | some (.cond p _) | some (.edge _ p _) => i + 1 + p.size
  | _ => i + 1

/-- The distance from a plan to its alternative on the closing edge `v` (B3.5.5): none outside the body of an action
(`Plan.atEdge`). -/
def Skel.hop (v : Option (Option Way)) : Skel → Nat
  | .edge w p q => match v with
    | none => 0
    | some v' => if v' = w then 1 + p.hop v else 1 + (p.size + q.hop v)
  | _ => 0

/-! ## Static controls -/

/-- What remains to do in a closing (B2.8.1): an end of rights, or the action registered at a position. -/
inductive STodo where
  | fin (e : EndOp)
  | act (r : Nat)
deriving DecidableEq, Repr

/-- An activation in a static control (B3.2.1): the position of its scope, or of the registration whose action runs in
it; its registered sites, the last one first; its introduced names; and whether its unit is due. -/
structure Frm where
  pos : Nat
  acts : List Nat := []
  binds : List Nat := []
  made : Bool := false
deriving DecidableEq, Repr

/-- A static active evaluation: that of `Cur`, a completed plan apart, and the start of an action. -/
inductive SCur where
  | done
  | run (i : Nat)
  | leave (w : Way)
  | launch (r : Nat)
  | opening (i : Nat)
  | close (w : Option Way) (A : Frm) (t : List STodo)
deriving DecidableEq, Repr

/-- A static continuation: that of `Kont`. -/
inductive SKont where
  | seq (i : Nat)
  | loop (i : Nat)
  | block (i : Nat)
  | scope (A : Frm)
  | closing (w : Option Way) (A : Frm) (r : Nat) (t : List STodo)
deriving DecidableEq, Repr

/-- A node of the control graph (B3.5.2). -/
structure Node where
  cur : SCur
  kont : List SKont
deriving DecidableEq, Repr

/-- The issue followed by an edge (B1.2, table; B3.5.4): a local step, one alternative of a test, the completion of an
operation, or the failure branch of a CAS. -/
inductive Issue where
  | tau
  | branch (b : Bool)
  | ok
  | alt
deriving DecidableEq, Repr

/-- The edge of the innermost closing that runs an action, if any (B5.6.2). -/
def wayOf : List SKont → Option (Option Way)
  | .closing w _ _ _ :: _ => some w
  | _ :: k => wayOf k
  | [] => none

namespace Skel

variable (P : Skel)

/-- The declaration of the activation at a position: that of the scope, or of the region of the action. -/
def declAt (i : Nat) : Option ScopeDecl := match P.sub i with
  | some (.scope d _) => some d
  | some (.register a _) => some a.region
  | _ => none

/-- The static control at the position `i` under the continuations `k`. -/
def goto (k : List SKont) (i : Nat) : SCur :=
  let j := i + ((P.sub i).map (Skel.hop (wayOf k))).getD 0
  match P.sub j with
  | some .skip => .done
  | _ => .run j

/-- What a closing by `w` has to do (`ScopeDecl.toClose`; B2.8.1), from the registered positions. -/
def agenda (A : Frm) (w : Option Way) : List STodo :=
  match P.declAt A.pos with
  | none => []
  | some d => (d.endsAt w .start).map .fin ++
      A.acts.flatMap (fun r => match P.sub r with
        | some (.register a _) => (if a.selected (reasonOf w) then [.act r] else []) ++
            (d.endsAt w (.after a.site)).map .fin
        | _ => []) ++
      (d.endsAt w .last).map .fin ++ if A.made then (d.endsAt w .free).map .fin else []

/-- The update of the enclosing lexical activation (`onLexical`; B2.2.2). -/
def onLex (f : Frm → Option Frm) : List SKont → Option (List SKont)
  | .scope A :: k => match P.declAt A.pos with
    | some d => if d.region then (onLex f k).map (.scope A :: ·) else (f A).map (.scope · :: k)
    | none => none
  | .seq i :: k => (onLex f k).map (.seq i :: ·)
  | .loop i :: k => (onLex f k).map (.loop i :: ·)
  | .block i :: k => (onLex f k).map (.block i :: ·)
  | _ => none

/-- The registration of the site `r`, once in an activation (B2.7.1, B3.2.1). -/
def enlist (r : Nat) (A : Frm) : Option Frm := if r ∈ A.acts then none else some { A with acts := r :: A.acts }

/-- The insertion of a name in a sorted list without repetition. -/
def insName (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: l => if x = y then y :: l else if x < y then x :: y :: l else y :: insName x l

/-- The static control at the end of a closing (`afterClose`). -/
def closed : Option Way → SCur
  | none => .done
  | some w => .leave w

/-- The edges out of a node, one for each declared issue of its action (B3.5.2, B3.5.4): no edge is dropped because
an operation could be illegal, and none leads to a default node. A call has none: the computation reports it
(`Skel.called`). -/
def succ (n : Node) : List (Issue × Node) :=
  match n.cur, n.kont with
  | .done, .seq i :: k => [(.tau, ⟨P.goto k (next i (P.sub i)), k⟩)]
  | .done, .loop i :: k => [(.tau, ⟨P.goto k (i + 1), .loop i :: k⟩)]
  | .done, .block _ :: k => [(.tau, ⟨.done, k⟩)]
  | .done, .scope A :: k => [(.tau, ⟨.close none A (P.agenda A none), k⟩)]
  | .done, .closing w A _ t :: k => [(.tau, ⟨.close w A t, k⟩)]
  | .done, [] => []
  | .run i, k => match P.sub i with
    | some (.op h _ _ _) => (.ok, ⟨.done, k⟩) :: match h with
      | .cas _ => [(.alt, ⟨P.goto k (i + 1), k⟩)]
      | _ => []
    | some (.seq _ _) => [(.tau, ⟨P.goto (.seq i :: k) (i + 1), .seq i :: k⟩)]
    | some (.cond p q) =>
        [(.branch true, ⟨P.goto k (i + 1), k⟩), (.branch false, ⟨P.goto k (next i (some (.cond p q))), k⟩)]
    | some (.edge w p q) => [(.tau, ⟨P.goto k (next i (some (.edge w p q))), k⟩)]
    | some (.loop _) => [(.tau, ⟨P.goto (.loop i :: k) (i + 1), .loop i :: k⟩)]
    | some (.block _ _ _) => [(.tau, ⟨P.goto (.block i :: k) (i + 1), .block i :: k⟩)]
    | some (.exit w _) => [(.tau, ⟨.leave w, k⟩)]
    | some (.scope _ _) => [(.tau, ⟨.opening i, k⟩)]
    | some (.intro x _) => match P.onLex (fun A => some { A with binds := insName x A.binds }) k with
      | some k' => [(.tau, ⟨.done, k'⟩)]
      | none => []
    | some (.register _ _) => match P.onLex (enlist i) k with
      | some k' => [(.tau, ⟨.done, k'⟩)]
      | none => []
    | some .trap | some .skip | some .call | none => []
  | .leave w, .seq _ :: k | .leave w, .loop _ :: k => [(.tau, ⟨.leave w, k⟩)]
  | .leave w, .block i :: k => match P.sub i with
    | some (.block ℓ _ _) => [(.tau, ⟨if w.target = ℓ then .done else .leave w, k⟩)]
    | _ => []
  | .leave w, .scope A :: k => [(.tau, ⟨.close (some w) A (P.agenda A (some w)), k⟩)]
  | .leave _, _ => []
  | .launch r, k => [(.tau, ⟨.opening r, k⟩)]
  | .opening i, k => match P.declAt i with
    | some d => [(if d.unit.isNone then .tau else .ok, ⟨P.goto (.scope ⟨i, [], [], d.unit.isSome⟩ :: k) (i + 1),
        .scope ⟨i, [], [], d.unit.isSome⟩ :: k⟩)]
    | none => []
  | .close w A (.act r :: t), k => [(.tau, ⟨.launch r, .closing w A r t :: k⟩)]
  | .close w A (.fin _ :: t), k => [(.ok, ⟨.close w A t, k⟩)]
  | .close w A [], k => if A.made then [(.ok, ⟨.close w { A with made := false } [], k⟩)]
      else [(.tau, ⟨closed w, k⟩)]

/-- The node of the start of a plan. -/
def first : Node := ⟨P.goto [] 0, []⟩

/-- The registration at the node `n` repeats a site of its activation (B3.2.1). -/
def Repeats (n : Node) : Prop := ∃ i a p, n.cur = .run i ∧ P.sub i = some (.register a p) ∧
  P.onLex (enlist i) n.kont = none

end Skel

end Ern.ControlFlow
