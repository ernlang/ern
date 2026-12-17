import Ern.ControlFlow.B5.Withdrawal

/-!
# B5 — the interrupted edge selected by a delivered error alternative (B5.3.1–B5.3.3, B5.5.3)

* `IEdge`, `elabEdge`: an annotated elaboration of the edge. The propagating activation acquires
  the reservations of its open operand protocols, outermost first and in textual order; the
  sub-call delivers its result (result derivative, `O6`, installations, body, final `O4` of the
  whole container, `O7`); the activation reads the discriminant once, extracts the payload,
  prepares its own error result in `P`, withdraws the reservations of the abandoned protocols
  (innermost protocol first, reverse acquisition order within each), runs its closing steps, then
  the final `O4` from `P` into `D` and its `O7`. The roles are produced by the elaboration.
* `edgeOrder`: a Boolean check of the order of an annotated plan, written separately from the
  elaborator. It reads only the plan and its annotations.
* `edge_withdrawals_run`: on a plan satisfying `desigDisc` and `edgeOrder`, from a state
  satisfying the inherited invariants, a run of the plan up to its first withdrawal at the depth
  of its start makes its own withdrawal sequence a run of accepted releases.

Not represented by `edgeOrder`: the nesting of the protocols (reverse acquisition order coincides
with innermost-first only when the open protocols are nested, which holds for the operand
protocols of one activation); that the discriminant read, the extraction and the preparation act
on the delivered container and on `P` (B5.3.1, B5.2.2); the closing actions of B5.6; the
interference and the isolation of `D` (B5.3.3 [O]); S1 §62.5; whether a source program reaches the
plan.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.MemoryModel.Access
open Ern.ControlFlow.B4 (KOp PStep AWit Phase)

/-- A reserved operand of an abandoned protocol: the authority designating its source and the
footprint of its reservation (B4.4, B5.5.1). -/
structure ROp where
  src : Nat
  fp : List Nat
deriving DecidableEq, Repr

/-- An operand protocol open at the edge: its instance and its reserved operands in textual order
(B5.5.1). -/
structure AProto where
  id : Nat
  ops : List ROp
deriving DecidableEq, Repr

/-- An interrupted edge selected by a delivered error alternative (B5.3.1–B5.3.3, B5.5.3): the
propagating activation, its open protocols outermost first, the first fresh authority identity,
the delivering sub-call, the read of the discriminant, the extraction, the preparation of the
error result in `P`, the closing steps, and the final `O4` from `P` into `D`. -/
structure IEdge where
  act : Nat
  protos : List AProto
  next : Nat
  sub : List (PStep Nat)
  discr : KOp Nat
  extract : List (KOp Nat)
  prepare : List (KOp Nat)
  close : List (KOp Nat)
  deliver : KOp Nat

/-- The keys of the reserved operands of one protocol from the identity `n` (B5.5.1). -/
def keysOps (pid act : Nat) : Nat → Nat → List ROp → List RKey
  | _, _, [] => []
  | i, n, _ :: l => ⟨pid, act, i, n⟩ :: keysOps pid act (i + 1) (n + 1) l

/-- The keys of all the protocols, outermost first (B5.5.1). -/
def keysAll (act : Nat) : Nat → List AProto → List (List RKey)
  | _, [] => []
  | n, p :: ps => keysOps p.id act 0 n p.ops :: keysAll act (n + p.ops.length) ps

/-- The acquisitions of one protocol (B4.4 phase 1, B5.5.1): an `O1 Observe` of each reserved
operand in textual order. -/
def acqOps (pid act : Nat) : Nat → Nat → List ROp → List AStep
  | _, _, [] => []
  | i, n, o :: l =>
    ⟨⟨.derive o.src o.fp .observe, .operand i, [⟨o.src, [o.src], .observe, o.fp⟩]⟩,
      .acquire ⟨pid, act, i, n⟩, .plain⟩ :: acqOps pid act (i + 1) (n + 1) l

/-- The acquisitions of all the protocols, outermost first (B5.4.1, B4.4). -/
def acqAll (act : Nat) : Nat → List AProto → List AStep
  | _, [] => []
  | n, p :: ps => acqOps p.id act 0 n p.ops ++ acqAll act (n + p.ops.length) ps

/-- The withdrawal of a reservation (B5.5.3). -/
def wdStep (r : RKey) : AStep := ⟨⟨.release r.ident, .recover, []⟩, .ownEnd r .withdraw, .plain⟩

/-- The withdrawals (B5.5.3): the innermost protocol first, reverse acquisition order within each
protocol. -/
def withdrawals (ks : List (List RKey)) : List AStep :=
  (ks.reverse.map List.reverse).flatten.map wdStep

/-- A step of the activation after the return of the sub-call. -/
def tagged (ph : Phase) (t : Tag) (o : KOp Nat) : AStep := ⟨⟨o, ph, []⟩, .other, t⟩

/-- **The annotated elaboration of the edge** (B5.3.1–B5.3.3, B5.5.3). -/
def elabEdge (e : IEdge) : List AStep :=
  acqAll e.act e.next e.protos ++ e.sub.map (fun s => ⟨s, .other, .plain⟩) ++
    [tagged .recover .discr e.discr] ++ e.extract.map (tagged .recover .extract) ++
    e.prepare.map (tagged .recover .prepare) ++ withdrawals (keysAll e.act e.next e.protos) ++
    e.close.map (tagged .close .close) ++ [tagged .deliver .deliver e.deliver, tagged .exit .plain .exit]

/-! ## The order check -/

/-- The key of a withdrawal. -/
def wKey (x : AStep) : Option RKey :=
  match x.role with
  | .ownEnd r .withdraw => some r
  | _ => none

/-- A withdrawal. -/
def isWithdraw (x : AStep) : Bool := (wKey x).isSome

/-- A step of the end of the edge: a withdrawal, a closing step, the final `O4`. -/
def isTail (x : AStep) : Bool := isWithdraw x || x.tag == .close || x.tag == .deliver

/-- The steps before the end of the edge. -/
def edgePre (p : List AStep) : List AStep := p.takeWhile fun x => !isTail x

/-- The withdrawals at the start of the end of the edge. -/
def edgeWs (p : List AStep) : List AStep := (p.dropWhile fun x => !isTail x).takeWhile isWithdraw

/-- The closing steps, then exactly the final `O4` and the `O7` (B5.3.3): no withdrawal and no
other step after the final `O4`. -/
def tailOK : List AStep → Bool
  | [d, e] => d.tag == .deliver && !isWithdraw d &&
      (match e.st.op with | .exit => true | _ => false) && e.role == .other
  | x :: l => x.tag == .close && !isWithdraw x && tailOK l
  | [] => false

/-- **The order of an interrupted edge** (B5.3.1–B5.3.3, B5.5.3), on an annotated plan: before the
end of the edge, exactly one read of the discriminant and at least one step preparing the error
result; then the withdrawals of all and only the reservations still due, in reverse order of
acquisition; then the closing steps, the final `O4` and the `O7`. A withdrawal moved ahead of the
preparation ends the part before the end of the edge without any preparation and is refused.
Clauses not represented: those listed in the module documentation. -/
def edgeOrder (p : List AStep) : Bool :=
  let pre := edgePre p
  let rest := (p.dropWhile fun x => !isTail x).dropWhile isWithdraw
  (pre.filter (·.tag == .discr)).length == 1 && pre.any (·.tag == .prepare) &&
    (edgeWs p).filterMap wKey == (dueKeys pre).reverse && tailOK rest

/-! ## The withdrawals of a disciplined edge are a run of accepted releases -/

theorem edgePre_append (p : List AStep) :
    edgePre p ++ p.dropWhile (fun x => !isTail x) = p := List.takeWhile_append_dropWhile

/-- **The withdrawals of a plan satisfying both checks** (B5.3.2, B5.5.3, B5.5.4): from a state
satisfying the inherited invariants and `AnchorsExist`, on a run of the plan up to its end of edge
that returns to the frame of its start, the plan's own withdrawal sequence is a run of accepted
releases, and every withdrawn reservation is `Due` for that frame. Premises: `DDSound k`,
`desigDisc p`, `edgeOrder p`, the run. -/
theorem edge_withdrawals_run {k : K} (hdd : DDSound k) {s t : S3} (hinv : KInv s)
    (hh : HeldAnchored s) (he : AnchorsExist s) {p : List AStep} (hd : desigDisc p = true)
    (ho : edgeOrder p = true) (hrun : ARun k s (edgePre p) t)
    (hD : Depth 0 (kops (edgePre p)) = some 0) :
    let ws := ((edgeWs p).filterMap wKey).map (·.ident)
    (∀ a ∈ ws, Due t a s.top) ∧ t.top = s.top ∧ ReleaseRun t ws (releaseAll t ws) := by
  intro ws
  have hp : desigDisc (edgePre p ++ p.dropWhile (fun x => !isTail x)) = true := by
    rw [edgePre_append]; exact hd
  obtain ⟨hall, ht, hrel⟩ := disciplined_due_release hdd hinv hh he hp hrun hD
  unfold edgeOrder at ho
  simp only [Bool.and_eq_true, beq_iff_eq] at ho
  have hws : ws = ((dueKeys (edgePre p)).map (·.ident)).reverse := by
    show ((edgeWs p).filterMap wKey).map (·.ident) = _
    rw [ho.1.2, List.map_reverse]
  rw [hws]
  refine ⟨fun a ha => ?_, ht, hrel⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 ha)
  exact hall r hr

end Ern.ControlFlow.B5
