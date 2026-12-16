import Ern.ControlFlow.B4.Plan

/-!
# B4 — general facts on the elaboration, and the discipline of the result authority

Levels 1 and 2 of block B4 (control flow design text, B4.4, B4.6). This module imports only the
elaboration (`Ern.ControlFlow.B4.Plan`): no kernel step, no precondition and no judgment of B3 is
in its dependency closure.

* `prePlan_reparam` (B4.4, B4-O01): the association of the operands to parameter names does not
  change the steps of the caller side up to the result authority, nor its counters; only the
  entry and the installations can depend on it.
* `calleePlan_deliver`, `calleePlan_no_deliver`, `elabCall_ends` (B4.6): on a delivering edge the
  final `O4` of `P` to `D` is immediately followed by `O7`, which ends the plan; on an edge without
  delivery the elaboration adds no `O4`.
* `ResultDisc` (B4.6): the discipline of the result authority `r` on the steps of the activation
  between its initial `O6` and its `O7`, read on the plan and its declared witnesses.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

/-! ## Determinism and independence from parameter names (B4.4, B4-O01) -/

/-- The same operand associated with the parameter `σ p` instead of `p`. -/
def Operand.reparam (σ : Nat → Nat) : Operand → Operand
  | .mk p m a => .mk (σ p) m a

/-- An evaluated operand with its parameter name forgotten. -/
def OInfo.anon (o : OInfo) : OInfo := { o with param := 0 }

/-- Phase 1 does not read the parameter names (B4.4). -/
theorem phase1_reparam (items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx))
    (e : Env) (σ : Nat → Nat) : ∀ (ops : List Operand) (c : Ctx) (i : Nat),
    (phase1 items e c i (ops.map (Operand.reparam σ))).map
        (fun r => (r.1, r.2.1, r.2.2.map OInfo.anon)) =
      (phase1 items e c i ops).map (fun r => (r.1, r.2.1, r.2.2.map OInfo.anon))
  | [], _, _ => rfl
  | .mk p m a :: l, c, i => by
    have ih := phase1_reparam items e σ l
    simp only [List.map_cons, Operand.reparam, phase1]
    cases items (a.env e c) c a.parts.1 with
    | none => rfl
    | some x =>
      obtain ⟨pre, c1⟩ := x
      cases a.parts.2.res (a.env e c) with
      | none => rfl
      | some y =>
        obtain ⟨pl, fp, src, rt⟩ := y
        simp only [Option.bind_eq_bind, Option.bind_some]
        have h := ih (c1.next (operandStep i m src fp rt).op) (i + 1)
        revert h
        cases phase1 items e (c1.next (operandStep i m src fp rt).op) (i + 1)
            (l.map (Operand.reparam σ)) <;>
          cases phase1 items e (c1.next (operandStep i m src fp rt).op) (i + 1) l <;>
          simp_all [OInfo.anon]

/-- Phase 2 does not read the parameter names (B4.4). -/
theorem releases_anon : ∀ infos : List OInfo, releases (infos.map OInfo.anon) = releases infos
  | [] => rfl
  | o :: l => by
    simp only [List.map_cons, releases, OInfo.anon]
    rw [releases_anon l]

/-- Phase 3 does not read the parameter names (B4.4). -/
theorem modifies_anon : ∀ (infos : List OInfo) (c : Ctx),
    modifies c (infos.map OInfo.anon) = modifies c infos
  | [], _ => rfl
  | o :: l, c => by
    simp only [List.map_cons, modifies, OInfo.anon]
    rw [modifies_anon l, modifies_anon l]

/-- **Independence of the order of sub-evaluations from parameter names** (B4.4, B4-O01): for
any reassociation `σ` of the operands to parameter names, the steps of the caller side up to the
result authority, sub-plans included, and the counters after them are the same; the fresh
identities are therefore the same, with no renaming. Only the entry and the installations read
the association. -/
theorem prePlan_reparam (items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx))
    (e : Env) (c : Ctx) (σ : Nat → Nat) (ops : List Operand) (impl : List Impl)
    (dest : Option Desig) :
    (prePlan items e c (ops.map (Operand.reparam σ)) impl dest).map (fun r => (r.1, r.2.1)) =
      (prePlan items e c ops impl dest).map (fun r => (r.1, r.2.1)) := by
  have h := phase1_reparam items e σ ops c 0
  simp only [prePlan, Option.bind_eq_bind]
  revert h
  cases phase1 items e c 0 (ops.map (Operand.reparam σ)) <;>
    cases phase1 items e c 0 ops <;> simp only [Option.map_none, Option.map_some,
      Option.bind_none, Option.bind_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq,
      imp_self, false_imp_iff]
  rename_i x y
  obtain ⟨p1, c1, i1⟩ := x
  obtain ⟨p1', c1', i1'⟩ := y
  rintro ⟨rfl, rfl, hi⟩
  have hr : releases i1 = releases i1' := by rw [← releases_anon i1, hi, releases_anon]
  have hm : modifies c1 i1 = modifies c1 i1' := by rw [← modifies_anon i1, hi, modifies_anon]
  simp only [hr, hm]
  cases implicits e (modifies c1 i1').2.1 0 impl with
  | none => rfl
  | some y =>
    simp only [Option.bind_some]
    cases resultStep e y.2.1 dest <;> rfl

/-! ## The callee side ends with the final `O4` then `O7` (B4.6) -/

/-- **On a delivering edge, the final `O4` is immediately followed by `O7`, which ends the
plan** (B4.6, steps 3 and 4): the callee plan is a prefix, the transfer of the prepared place to
the destination `D` of the activation, then the exit; no operation of this context lies between
them. -/
theorem calleePlan_deliver {items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)}
    {e : Env} {c c' : Ctx} {body : List Item} {cl : List (PStep Ref)} {pR aR : Ref}
    {p : List (PStep Nat)} (h : calleePlan items e c body cl (some (pR, aR)) true = some (p, c')) :
    ∃ pre x D w, e.dest = some D ∧
      p = pre ++ [⟨.transfer x D, .deliver, w⟩, ⟨.exit, .exit, []⟩] := by
  simp only [calleePlan, Option.bind_eq_bind] at h
  cases hb : items e c body with
  | none => simp [hb] at h
  | some b =>
    obtain ⟨b, c1⟩ := b
    rw [hb] at h
    cases hk : items { e with base := c1.nA } c1 (cl.map Item.step) with
    | none => simp [hk] at h
    | some k =>
      obtain ⟨k, c2⟩ := k
      simp only [hk, Option.bind_some] at h
      cases hd : e.dest with
      | none => cases e.res <;> simp_all
      | some D =>
        cases hr : e.res with
        | none => simp_all
        | some r =>
          cases hp : e.ref pR with
          | none => simp_all
          | some x =>
            cases ha : e.ref aR with
            | none => simp_all
            | some a =>
              simp only [hd, hr, hp, ha, Option.bind_some, Option.pure_def, Option.some.injEq,
                Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨b ++ k, x, D, [⟨a, [], .modify, []⟩, ⟨r, [], .modify, e.dfp⟩], rfl, by simp⟩

/-- **On an edge without delivery, the elaboration adds no `O4`** (B4.6): the callee plan is the
body, the closings, then `O7`, with no step of phase `deliver`. -/
theorem calleePlan_no_deliver {items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)}
    {e : Env} {c c' : Ctx} {body : List Item} {cl : List (PStep Ref)}
    {result : Option (Ref × Ref)} {p : List (PStep Nat)}
    (h : calleePlan items e c body cl result false = some (p, c')) :
    ∃ b k c1, items e c body = some (b, c1) ∧
      p = b ++ k ++ [⟨.exit, .exit, []⟩] ∧
      (items { e with base := c1.nA } c1 (cl.map Item.step)).map (·.1) = some k := by
  simp only [calleePlan, Option.bind_eq_bind] at h
  cases hb : items e c body with
  | none => simp [hb] at h
  | some b =>
    obtain ⟨b, c1⟩ := b
    rw [hb] at h
    cases hk : items { e with base := c1.nA } c1 (cl.map Item.step) with
    | none => simp [hk] at h
    | some k =>
      obtain ⟨k, c2⟩ := k
      simp only [hk, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq,
        List.append_nil] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨b, k, c1, rfl, by simp, by simp [hk]⟩

/-- The plan of a call is the caller side, the entry, the installations and the callee plan. -/
theorem callStep_eq {items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)} {e : Env}
    {c c' : Ctx} {ops : List Operand} {impl : List Impl} {dest : Option Desig}
    {sig : List (PMode × List (Option Nat × Nat))} {locs : List (Option Nat × Nat)}
    {body : List Item} {cl : List (PStep Ref)} {result : Option (Ref × Ref)}
    {p : List (PStep Nat)}
    (h : callStep items e c (.mk ops impl dest) (.mk sig locs body cl result) = some (p, c')) :
    ∃ pre eC c6 cp, p = pre ++ cp ∧ calleePlan items eC c6 body cl result true = some (cp, c') := by
  simp only [callStep, Option.bind_eq_bind] at h
  revert h
  cases prePlan items e c ops impl dest with
  | none => simp
  | some x =>
    obtain ⟨pre, c5, infos, mods, imp, r⟩ := x
    simp only [Option.bind_some]
    cases paramTable sig infos mods with
    | none => simp
    | some pv =>
      simp only [Option.bind_some]
      generalize installs _ _ _ _ _ _ = ins
      cases ins with
      | none => simp
      | some ins =>
        simp only [Option.bind_some]
        generalize hcp : calleePlan items _ _ body cl result true = cp
        cases cp with
        | none => simp
        | some cp =>
          obtain ⟨cp, c7⟩ := cp
          simp only [Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq]
          rintro ⟨rfl, rfl⟩
          exact ⟨pre ++ ⟨.enter (List.filterMap id pv ++ imp ++ (r.map (·.1)).toList)
            ((layout c5.nP 0 sig).1 ++ shiftShape (c5.nP + (layout c5.nP 0 sig).1.length) locs),
            .entry, []⟩ :: ins, _, _, cp, by simp, hcp⟩

/-- **Every elaborated call whose callee prepares a result ends with the final `O4` to its
destination, immediately followed by `O7`** (B4.6, steps 3 and 4). -/
theorem elabCall_ends {n : Nat} {e : Env} {c c' : Ctx} {ops : List Operand} {impl : List Impl}
    {dest : Option Desig} {sig : List (PMode × List (Option Nat × Nat))}
    {locs : List (Option Nat × Nat)} {body : List Item} {cl : List (PStep Ref)} {pR aR : Ref}
    {p : List (PStep Nat)}
    (h : elabCall n e c (.mk ops impl dest) (.mk sig locs body cl (some (pR, aR))) = some (p, c')) :
    ∃ pre x D w, p = pre ++ [⟨.transfer x D, .deliver, w⟩, ⟨.exit, .exit, []⟩] := by
  cases n with
  | zero => simp [elabCall] at h
  | succ n =>
    obtain ⟨pre, eC, c6, cp, rfl, hcp⟩ := callStep_eq h
    obtain ⟨pre', x, D, w, -, rfl⟩ := calleePlan_deliver hcp
    exact ⟨pre ++ pre', x, D, w, by simp⟩

/-! ## Discipline of the result authority (B4.6) -/

/-- The authority identities an operation names (S1 §60–§75), as plan data. -/
def KOp.auths : KOp Nat → List Nat
  | .derive s _ _ => [s]
  | .split s _ => [s]
  | .release a => [a]
  | .depend _ x => [x]
  | .enter ps _ => ps
  | .read a _ => [a]
  | .write a _ => [a]
  | .writeShared a _ => [a]
  | .free _ a => [a]
  | .store a _ => [a]
  | _ => []

/-- The place and leaf identities an operation names (S1 §60–§75), as plan data. -/
def KOp.places : KOp Nat → List Nat
  | .derive _ r _ => r
  | .split _ rs => rs.flatten
  | .transfer s d => [s, d]
  | .depend q _ => [q]
  | .read _ ls => ls
  | .write _ ls => ls
  | .writeShared _ ls => ls
  | .pin p => [p]
  | .endUse p => [p]
  | .free p _ => [p]
  | .alloc pr ow _ => [pr, ow]
  | .store _ p => [p]
  | _ => []

/-- A step uses the result authority `r` of destination `D` with leaves `dfp` (B4.6): it names
the authority `r`, or the place `D` or one of the leaves of `D`, or one of its declared witnesses
is `r`, has `r` on its route, or requests a right over a leaf of `D`. Authority identities and
place identities are compared separately (S1 §42, §39: distinct identity spaces).

Not represented: footprints of places other than `D` and the leaves of `dfp` are known only
through declared witnesses (a request over a container owning the unit of `D` is caught only if
its witness declares those leaves); dependencies `O5` naming another anchor are not uses; pins
are not uses. -/
def PStep.usesR (r D : Nat) (dfp : List Nat) (s : PStep Nat) : Bool :=
  s.op.auths.contains r || s.op.places.any (fun x => x == D || dfp.contains x) ||
    s.wit.any fun w => w.auth == r || w.route.contains r || w.fp.any dfp.contains

/-- **Discipline of the result authority** (B4.6), on the steps `seg` of the activation
strictly between its initial `O6` (the yield of `r`) and its own `O7` (the structural end of
`r`), neither of which is a user use. On a delivering edge exactly one step uses `r`: the last
one, a transfer to `D` whose witnesses name `r`. On an edge without delivery no step uses it.
Uses include the declared witnesses of nested callees and abstractions, routes through `r`,
transfers of its holder, derivations from it, stores, yields to a sub-call, anchoring and
release. `r` is thus of class `StructuralOrExplicit` (B3.5.1): it ends only by the `O7` of its
activation.

It reads the plan and its declared witnesses only, not a kernel verdict, and does not contain the
conclusion of isolation (`NoUseRun.preserve`). Not represented: the effects of remote contexts
(B7), and the correspondence between declared and real witnesses (a premise of the kernel
statements). -/
def ResultDisc (r D : Nat) (dfp : List Nat) (deliver : Bool) (seg : List (PStep Nat)) : Prop :=
  if deliver then
    ∃ pre x w, seg = pre ++ [⟨.transfer x D, .deliver, w⟩] ∧ (∀ s ∈ pre, s.usesR r D dfp = false) ∧
      w.any (fun a => a.auth == r) = true
  else ∀ s ∈ seg, s.usesR r D dfp = false

/-- A Boolean decision of `ResultDisc` (B4.6). -/
def resultDiscB (r D : Nat) (dfp : List Nat) (deliver : Bool) (seg : List (PStep Nat)) : Bool :=
  if deliver then
    match seg.getLast? with
    | some ⟨.transfer _ d, .deliver, w⟩ =>
      d == D && (seg.dropLast.all fun s => !s.usesR r D dfp) && w.any (fun a => a.auth == r)
    | _ => false
  else seg.all fun s => !s.usesR r D dfp

end Ern.ControlFlow.B4
