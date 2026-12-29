import Ern.ControlFlow.Defer

/-!
# Structured constructions (B2.2.1, B2.4, B2.5, B2.6)

* the source constructions: evaluations in a region, sequences, declarations, blocks, conditions, `&&`,
  `||`, binding conditions, `match`, loops, transfers and deferred actions (`Stmt`, `Test`, `Arms`),
  with the static schema of their places (`Layout`; B2.2.1);
* their elaboration, a function (`Stmt.elab`), which refuses what B2.4–B2.6 do not form;
* the order of B1.5 extended to the creations, actions and closings, stated on the constructions
  independently of elaboration (`Does`), and the theorem that relates it to every prefix of every
  execution (`structured_order`).

The formation, the exhaustiveness and the decomposition of patterns belong to Spec 4, the resolution of names to
Spec 12: a name is here the resolved identity of a declaration.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Targets, exits and layouts -/

/-- A transfer of the source (B2.6.1, table): `break` or `continue`, its resolved loop, and the reason and the
edge that its site supplies (B2.7.2; B5.6.1). -/
structure Jump where
  brk : Bool
  loop : Nat
  reason : Reason := .ordinary
  edge : Nat := 0
deriving DecidableEq, Repr

/-- The targets of the plan: the successor of a loop, its next cycle, the end of a construction with several
alternatives, and the end of a disjunction whose two operands are false. -/
def breakAt (ℓ : Nat) : Nat := 4 * ℓ
def continueAt (ℓ : Nat) : Nat := 4 * ℓ + 1
def joinAt (j : Nat) : Nat := 4 * j + 2
def elseAt (j : Nat) : Nat := 4 * j + 3

/-- The way of a source transfer (B2.6.1). -/
def Jump.way (t : Jump) : Way := ⟨if t.brk then breakAt t.loop else continueAt t.loop, t.reason, t.edge + 1⟩

/-- The way of a normal completion that resumes at `J` (B2.6.1, last row of the table). -/
def fallTo (J : Nat) : Way := ⟨J, .ordinary, 0⟩

/-- How the source leaves a scope or region: by the normal completion of what it contains, by a test that does
not select what depends on it (B2.4.3), or by a transfer. -/
inductive Departure where
  | fall
  | miss
  | go (t : Jump)
deriving DecidableEq, Repr

/-- The reason of an exit (B2.7.2). -/
def Departure.reason : Departure → Reason
  | .go t => t.reason
  | _ => .ordinary

/-- The edge of the plan that an exit follows, when the normal completion resumes at `J`. -/
def Departure.way (J : Nat) : Departure → Option Way
  | .fall => some (fallTo J)
  | .miss => none
  | .go t => some t.way

/-- The static schema of a scope or region (B2.2.1: `LocalPlaceSchema`): its identity, the automatic unit it
requires, with the names of its parts, and the ends of rights designated on each of its exits. -/
structure Layout where
  id : Nat
  unit : Option UnitDecl := none
  ends : List ((Departure × Pos) × EndOp) := []

/-- The internal names of the parts of the unit (B2.2.1). -/
def Layout.slots (L : Layout) : List Nat := (L.unit.map fun u => u.parts.map (·.1)).getD []

/-- The ends designated at a position of an exit (B2.8.1, step 3). -/
def Layout.endsAt (L : Layout) (x : Departure) (p : Pos) : List EndOp :=
  (L.ends.filter fun e => decide (e.1 = (x, p))).map (·.2)

/-- The declaration of the plan for a scope (`region := false`) or a region whose normal completion resumes
at `J`, with the names that it withdraws. -/
def Layout.decl (L : Layout) (J : Nat) (region : Bool) (xs : List Nat) : ScopeDecl where
  id := L.id
  region := region
  unit := L.unit.map fun u => { u with parts := u.parts.map fun p => (nameVar p.1, p.2) }
  names := (L.slots ++ xs).map nameVar
  ends := L.ends.map fun e => ((e.1.1.way J, e.1.2), e.2)

/-! ## The source constructions -/

mutual

/-- The represented constructions (B2.2.1, B2.4, B2.5, B2.6, B2.7). A name is the resolved identity of a
declaration:

* `nop`, `trap`: no evaluation, and a defined global stop (B1-D01);
* `leaf L s`: the evaluation `s` in the region `L` (B2.3.1);
* `seq a b`: B2.4.1; a result of `a` is discarded;
* `decl x c`: a declaration of the value `x` with its initializer (B2.2.1);
* `place x p`: a declaration of the place `x`, which designates the part `p` of the unit of the enclosing
  scope, without an initializer; `placeInit x p L s` evaluates its initializer into it first;
* `block L c`: a lexical scope, with the result of `c` (B2.6.1, last row);
* `ite j c a b`: a conditional (B2.4.2–3); an absent alternative is `nop`;
* `sel j L s as`: a `match` whose discriminant `s` is evaluated once in the region `L`, which spans
  the selection and the selected body (B2.4.3);
* `loop ℓ v L I c els prog body`: a loop with its loop scope `L`, its iteration scope `I`, its condition, the
  evaluation of its result on a false test, and its progression (B2.5.1); `v` if it has a result;
* `jump t`, `jumpWith t c`: a transfer, without or with a result (B2.6.1–2);
* `defer k err caps c`: the registration at the site `k` of the action `c`, an `errdefer` if `err`; each
  `(y, x)` of `caps` prepares the value of `x` as `y` (B2.7.1). -/
inductive Stmt (Θ : Contracts) where
  | nop
  | trap
  | leaf (L : Layout) (s : Src Θ)
  | seq (a b : Stmt Θ)
  | decl (x : Nat) (c : Stmt Θ)
  | place (x p : Nat)
  | placeInit (x p : Nat) (L : Layout) (s : Src Θ)
  | block (L : Layout) (c : Stmt Θ)
  | ite (j : Nat) (c : Test Θ) (a b : Stmt Θ)
  | sel (j : Nat) (L : Layout) (s : Src Θ) (as : Arms Θ)
  | loop (ℓ : Nat) (v : Bool) (L I : Layout) (c : Test Θ) (els prog body : Stmt Θ)
  | jump (t : Jump)
  | jumpWith (t : Jump) (c : Stmt Θ)
  | defer (k : Nat) (err : Bool) (caps : List (Nat × Nat)) (c : Stmt Θ)

/-- The conditions (B2.4.2–3):

* `always`: no condition;
* `test c`: a decision only; its regions are closed before what it selects;
* `held L s`: a decision on a tested value whose region `L` spans all that depends on it;
* `bind L x c`: the binding `x` of a selected path, in its own scope `L`;
* `and a b`; `or j a b`, which exposes no binding; `orBind j L y x₁ x₂ a b`, which exposes `y`, established by
  `x₁` on the path of `a` and by `x₂` on that of `b`. -/
inductive Test (Θ : Contracts) where
  | always
  | test (c : Stmt Θ)
  | held (L : Layout) (s : Src Θ)
  | bind (L : Layout) (x : Nat) (c : Stmt Θ)
  | and (a b : Test Θ)
  | or (j : Nat) (a b : Test Θ)
  | orBind (j : Nat) (L : Layout) (y x₁ x₂ : Nat) (a b : Test Θ)

/-- The alternatives of a selection plan (B2.4.3): tests and guards in order, each with its body; the last one
needs no test. -/
inductive Arms (Θ : Contracts) where
  | last (c : Stmt Θ)
  | cons (t : Test Θ) (c : Stmt Θ) (rest : Arms Θ)

end

/-! ## Names -/

mutual

/-- Every name of an evaluation is available among `Γ` or bound before its use inside it (B2.2.1). -/
def Src.scoped : Src Θ → List Nat → Bool
  | .value _ _, _ => true
  | .name x, Γ | .part x _, Γ => decide (x ∈ Γ)
  | .pure _ _ args, Γ | .op _ args, Γ => args.scoped Γ
  | .cas x _ _ _ args a b, Γ => args.scoped Γ && a.scoped (x :: Γ) && b.scoped (x :: Γ)
  | .select t a b, Γ => t.scoped Γ && a.scoped Γ && b.scoped Γ
  | .bind x a b, Γ => a.scoped Γ && b.scoped (x.toList ++ Γ)

def Args.scoped : Args Θ → List Nat → Bool
  | .nil, _ => true
  | .cons _ s rest, Γ => s.scoped Γ && rest.scoped Γ

end

/-- The names that an evaluation has bound on each of its normal completions. -/
def Src.bound : Src Θ → List Nat
  | .bind x _ b => b.bound ++ x.toList
  | _ => []

/-- The bindings that a condition establishes on its selected path (B2.4.2–3): those of both operands of a
conjunction, and for a disjunction the common one only. -/
def Test.binds : Test Θ → List Nat
  | .always | .test _ | .or _ _ _ => []
  | .held L s => s.bound ++ L.slots
  | .bind L x _ => x :: L.slots
  | .and a b => b.binds ++ a.binds
  | .orBind _ L y _ _ _ _ => y :: L.slots

/-- The write that initializes a declared place (B2.2.1, step 2). -/
def writeTo (p : Nat) (s : Src Θ) : Src Θ := .op .write (.cons 0 (.name p) (.cons 1 s .nil))

/-! ## Elaboration -/

/-- What a normal completion of a construction supplies (B2.4.2, B2.6.2): nothing, a result, or no normal
completion at all. -/
inductive Fate where
  | unit
  | value
  | never
deriving DecidableEq, Repr

/-- The common contract of two alternatives (B2.4.2, B2.6.2): the same, an alternative that always leaves
elsewhere owing nothing. -/
def Fate.both : Fate → Fate → Option Fate
  | .never, f | f, .never => some f
  | .unit, .unit => some .unit
  | .value, .value => some .value
  | _, _ => none

/-- Whether a normal completion meets the result contract of its continuation (B2.6.2). -/
def Fate.fits (v : Bool) : Fate → Bool
  | .never => true
  | .unit => !v
  | .value => v

/-- The binding of the result of a construction, used by the next step only. -/
def res : Nat := tempVar 0

/-- The operand delivered by a normal completion; that of a completion that cannot occur is arbitrary. -/
def Fate.opd : Fate → Option Opd
  | .unit => none
  | _ => some (.var res)

def Fate.dest : Fate → Option Nat
  | .value => some res
  | _ => none

/-- The fate of a construction followed by another one. -/
def Fate.andThen : Fate → Fate → Fate
  | .never, _ => .never
  | _, f => f

/-- A scope or region around `p`, left by its normal completion with the result `o`, prepared before the
closing (B2.6.2; B2.8.1, step 1). -/
def inside (J : Nat) (x : Option Nat) (d : ScopeDecl) (p : Plan Θ X) (o : Option Opd) : Plan Θ X :=
  .block J x (.scope d (.seq p (.exit (fallTo J) o)))

/-- An evaluation in its region (B2.3.1). -/
def evalIn (L : Layout) (s : Src Θ) : Option (Plan Θ X × Fate) :=
  (s.elab 1).map fun t => (inside (joinAt L.id) (t.2.1.map fun _ => res)
    (L.decl (joinAt L.id) true s.bound) t.1 t.2.1, if t.2.1.isSome then .value else .unit)

mutual

/-- Elaboration (B1.7, first judgment; B2.2.1, B2.4–B2.7), under the loops `T` whose body encloses the
construction, each with the result it requires (B2.6.1), in the lexical scope whose unit has the parts `κ`, if
the construction belongs to one directly, and with the available names `Γ`: the plan, what its normal
completion supplies, and the names it introduces in the enclosing scope. It is absent for a construction that
is not formed. -/
def Stmt.elab : Stmt Θ → List (Nat × Bool) → Option (List Nat) → List Nat →
    Option (Plan Θ X × Fate × List Nat)
  | .nop, _, _, _ => some (.skip, .unit, [])
  | .trap, _, _, _ => some (.trap, .never, [])
  | .leaf L s, _, _, Γ => if s.scoped (L.slots ++ Γ) then (evalIn L s).map fun t => (t.1, t.2, []) else none
  | .seq a b, T, κ, Γ => (a.elab T κ Γ).bind fun pa => (b.elab T κ (pa.2.2 ++ Γ)).map fun pb =>
      (.seq pa.1 pb.1, pa.2.1.andThen pb.2.1, pb.2.2 ++ pa.2.2)
  | .decl x c, T, κ, Γ => (c.elab T none Γ).bind fun pc =>
      if κ.isSome ∧ x ∉ Γ ∧ pc.2.1.fits true then
        some (.seq pc.1 (.intro (nameVar x) (.var res)), pc.2.1.andThen .unit, [x])
      else none
  | .place x p, _, κ, Γ => if p ∈ κ.getD [] ∧ x ∉ Γ then
      some (.intro (nameVar x) (.var (nameVar p)), .unit, [x]) else none
  | .placeInit x p L s, _, κ, Γ => if p ∈ κ.getD [] ∧ x ∉ Γ ∧ s.scoped (L.slots ++ Γ) then
      (evalIn L (writeTo p s)).map fun t =>
        (.seq t.1 (.intro (nameVar x) (.var (nameVar p))), .unit, [x]) else none
  | .block L c, T, _, Γ => (c.elab T (some L.slots) Γ).bind fun pc => if pc.1.sites.Nodup then
      some (inside (joinAt L.id) pc.2.1.dest (L.decl (joinAt L.id) false pc.2.2) pc.1 pc.2.1.opd,
        pc.2.1, []) else none
  | .ite j c a b, T, _, Γ => (a.elab T none (c.binds ++ Γ)).bind fun pa => (b.elab T none Γ).bind fun pb =>
      (pa.2.1.both pb.2.1).bind fun f =>
        (c.plan T Γ (joinAt j) (.seq pa.1 (.exit (fallTo (joinAt j)) pa.2.1.opd))).map fun pc =>
          (.block (joinAt j) f.dest (.seq pc (.seq pb.1 (.exit (fallTo (joinAt j)) pb.2.1.opd))), f, [])
  | .sel j L s as, T, _, Γ => if s.scoped (L.slots ++ Γ) then (s.elab 1).bind fun t =>
      (as.elab T (s.bound ++ L.slots ++ Γ) (joinAt j)).map fun pa =>
        (.block (joinAt j) pa.2.dest (.scope (L.decl (joinAt j) true s.bound) (.seq t.1 pa.1)), pa.2, [])
      else none
  | .loop ℓ v L I c els prog body, T, _, Γ => if ℓ ∈ T.map (·.1) then none else
      (body.elab ((ℓ, v) :: T) (some I.slots) (c.binds ++ (L.slots ++ Γ))).bind fun pb =>
      (els.elab T none (L.slots ++ Γ)).bind fun pe => (prog.elab T none (L.slots ++ Γ)).bind fun pp =>
      if pb.1.sites.Nodup ∧ pe.2.1.fits v then
        (c.plan T (L.slots ++ Γ) (continueAt ℓ) (.scope (I.decl (continueAt ℓ) false pb.2.2)
          (.seq pb.1 (.exit (fallTo (continueAt ℓ)) none)))).map fun pc =>
        (.block (breakAt ℓ) (if v then some res else none) (.scope (L.decl (breakAt ℓ) false [])
          (.loop (.seq (.block (continueAt ℓ) none
            (.seq pc (.seq pe.1 (.exit (fallTo (breakAt ℓ)) pe.2.1.opd)))) pp.1))),
          if v then .value else .unit, [])
      else none
  | .jump t, T, _, _ => if (if t.brk then (t.loop, false) ∈ T else t.loop ∈ T.map (·.1)) then
      some (.exit t.way none, .never, []) else none
  | .jumpWith t c, T, _, Γ => if t.brk ∧ (t.loop, true) ∈ T then (c.elab T none Γ).bind fun pc =>
      if pc.2.1.fits true then some (.seq pc.1 (.exit t.way (some (.var res))), .never, []) else none
      else none
  | .defer k err caps c, _, κ, Γ => if κ.isSome ∧ ∀ z ∈ caps, z.2 ∈ Γ then
      (c.elab [] none (caps.map (·.1) ++ Γ)).map fun pc =>
        (.register ⟨k, err, caps.map fun z => (nameVar z.1, .var (nameVar z.2)),
          (⟨k, none, []⟩ : Layout).decl 0 false (caps.map (·.1))⟩ pc.1, .unit, [])
      else none

/-- The elaboration of a condition before `k`, which runs on the selected path, inside the regions that the
condition retains; the plan completes normally when the condition does not select `k`. A completion of `k`
resumes at `J` (B2.4.2–3). -/
def Test.plan : Test Θ → List (Nat × Bool) → List Nat → Nat → Plan Θ X → Option (Plan Θ X)
  | .always, _, _, _, k => some k
  | .test c, T, Γ, _, k => (c.elab T none Γ).bind fun pc =>
      if pc.2.1.fits true then some (.seq pc.1 (.cond (.var res) k .skip)) else none
  | .held L s, _, Γ, J, k => if s.scoped (L.slots ++ Γ) then (s.elab 1).bind fun t => t.2.1.map fun o =>
      .scope (L.decl J true s.bound) (.seq t.1 (.cond o k .skip)) else none
  | .bind L x c, T, Γ, J, k => (c.elab T none (L.slots ++ Γ)).bind fun pc =>
      if x ∉ Γ ∧ pc.2.1.fits true then some (.scope (L.decl J false [x])
        (.seq pc.1 (.seq (.intro (nameVar x) (.var res)) k))) else none
  | .and a b, T, Γ, J, k => (b.plan T (a.binds ++ Γ) J k).bind fun pb => a.plan T Γ J pb
  | .or j a b, T, Γ, _, k =>
      (a.plan T Γ (joinAt j) (.exit (fallTo (joinAt j)) none)).bind fun pa =>
      (b.plan T Γ (joinAt j) (.exit (fallTo (joinAt j)) none)).map fun pb =>
        .block (elseAt j) none (.seq (.block (joinAt j) none
          (.seq pa (.seq pb (.exit (fallTo (elseAt j)) none)))) k)
  | .orBind j L y x₁ x₂ a b, T, Γ, J, k => if x₁ ∈ a.binds ∧ x₂ ∈ b.binds ∧ y ∉ Γ then
      (a.plan T Γ (joinAt j) (.exit (fallTo (joinAt j)) (some (.var (nameVar x₁))))).bind fun pa =>
      (b.plan T Γ (joinAt j) (.exit (fallTo (joinAt j)) (some (.var (nameVar x₂))))).map fun pb =>
        .block (elseAt j) none (.seq (.block (joinAt j) (some res)
          (.seq pa (.seq pb (.exit (fallTo (elseAt j)) none))))
          (.scope (L.decl J false [y]) (.seq (.intro (nameVar y) (.var res)) k)))
      else none

/-- The elaboration of a selection plan (B2.4.3): the tests and guards in order, each selected body being left
towards the end `J` of the `match`. -/
def Arms.elab : Arms Θ → List (Nat × Bool) → List Nat → Nat → Option (Plan Θ X × Fate)
  | .last c, T, Γ, J => (c.elab T none Γ).map fun pc => (.seq pc.1 (.exit (fallTo J) pc.2.1.opd), pc.2.1)
  | .cons t c rest, T, Γ, J => (c.elab T none (t.binds ++ Γ)).bind fun pc =>
      (rest.elab T Γ J).bind fun pr => (pc.2.1.both pr.2).bind fun f =>
        (t.plan T Γ J (.seq pc.1 (.exit (fallTo J) pc.2.1.opd))).map fun pt => (.seq pt pr.1, f)

end

/-! ## The order of the constructions (B1.5; B2.4–B2.8) -/

variable (Θ) in
/-- A request as an occurrence of the source (B1.5): the operation of an evaluation, by its path in it, with
the region of the evaluation; the creation of a unit, an end of rights or the O13 of a closing, with the
scope or region. -/
inductive Deed where
  | op (i : Nat) (s : Src Θ) (π : List Nat) (κ : Kind Θ)
  | create (i : Nat)
  | fin (i : Nat) (e : EndOp)
  | free (i : Nat)

variable (Θ) in
/-- A registered action (B2.7.1): its site, its kind, the names available to its body, and its body. -/
structure Later where
  site : Nat
  err : Bool
  scope : List Nat
  body : Stmt Θ

/-- The selection of an action by the reason of the exit (B2.7.2, table). -/
def Later.runs (a : Later Θ) : Reason → Bool
  | .error => true
  | .ordinary => !a.err

variable (Θ) in
/-- What a closing still has to do: an end of rights, or an action. -/
inductive Due where
  | fin (e : EndOp)
  | act (a : Later Θ)

/-- What the closing of `L` by `x` does before its O13 (B2.8.1, steps 2–3; B5.6.1–2): the registered actions,
the last one first, those that the reason does not select left out, and the ends designated before,
between and after them, then before the O13 of a unit. -/
def Layout.due (L : Layout) (x : Departure) (A : List (Later Θ)) : List (Due Θ) :=
  (L.endsAt x .start).map .fin ++
    A.flatMap (fun a => (if a.runs x.reason then [.act a] else []) ++
      (L.endsAt x (.after a.site)).map .fin) ++
    (L.endsAt x .last).map .fin ++ if L.unit.isSome then (L.endsAt x .free).map .fin else []

/-- The creation at the entry of `L` (B2.1.4, B2.2.1). -/
def Layout.creates (L : Layout) : List (Deed Θ) := if L.unit.isSome then [.create L.id] else []

/-- How the evaluation of a construction stands: cut at some point, by a wait, a stop, a rejection or the end of
the prefix; completed normally, with the bindings introduced in the enclosing scope; or left by a
transfer. -/
inductive Outcome where
  | cut
  | fall (xs : List Nat)
  | go (t : Jump)

/-- The exit that an outcome is for the scope around it. -/
def Outcome.exit : Outcome → Option Departure
  | .cut => none
  | .fall _ => some .fall
  | .go t => some (.go t)

/-- The outcome of a scope, once its closing is complete or not (B2.8.1, step 5). -/
def Outcome.after (o : Outcome) (b : Bool) : Outcome :=
  match b, o with
  | true, .fall _ => .fall []
  | true, o => o
  | false, _ => .cut

/-- The bindings `xs`, introduced before those of a normal completion. -/
def Outcome.add (xs : List Nat) : Outcome → Outcome
  | .fall ys => .fall (ys ++ xs)
  | o => o

/-- The outcome of a condition (B2.4.2–3): the path that it selects, with the established bindings and the
regions that stay open, the innermost first; no selection; or an interruption. -/
inductive Choice where
  | yes (xs : List Nat) (H : List Layout)
  | no
  | stop (o : Outcome)

/-- The outcome of a cycle (B2.5.1): the next one, or the exit of the loop scope, `none` when it is cut. -/
inductive Cycle where
  | next
  | over (x : Option Departure)

/-- Where the loop `ℓ` is left by the exit `x` of its scope (B2.5.1): at its successor after a false test or a
`break` to it, elsewhere after another transfer. -/
def landed (ℓ : Nat) : Option Departure → Outcome
  | none => .cut
  | some (.go t) => if t.brk ∧ t.loop = ℓ then .fall [] else .go t
  | some _ => .fall []

mutual

/-- `Does B c ds A o`: with the bindings `B` established, the evaluation of `c` can have issued exactly the
requests `ds`, in this order, registered the actions `A` in the enclosing scope, the last one first,
and have the outcome `o`. Each rule states an order of B2.4–B2.8 on the source, without its
elaboration. An evaluation reads established bindings only. -/
inductive Does : List Nat → Stmt Θ → List (Deed Θ) → List (Later Θ) → Outcome → Prop where
  | cut {B : List Nat} {c : Stmt Θ} : Does B c [] [] .cut
  | before {B : List Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)} {xs : List Nat} :
      Does B c ds A (.fall xs) → Does B c ds A .cut
  | nop {B : List Nat} : Does B .nop [] [] (.fall [])
  /-- An evaluation in its region (B2.3.1). -/
  | leaf {B : List Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Leaf B L s ds o → Does B (.leaf L s) ds [] o
  /-- B2.4.1: the second construction only after the normal completion of the first. -/
  | seqStop {B : List Nat} {a b : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome} :
      Does B a ds A o → (∀ xs, o ≠ .fall xs) → Does B (.seq a b) ds A o
  | seq {B : List Nat} {a b : Stmt Θ} {ds ds' : List (Deed Θ)} {A A' : List (Later Θ)}
      {xs : List Nat} {o : Outcome} : Does B a ds A (.fall xs) → Does (xs ++ B) b ds' A' o →
      Does B (.seq a b) (ds ++ ds') (A' ++ A) (o.add xs)
  /-- B2.2.1, steps 2–4: the binding is introduced by the normal completion of the initializer only. -/
  | declStop {B : List Nat} {x : Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)}
      {o : Outcome} : Does B c ds A o → (∀ xs, o ≠ .fall xs) → Does B (.decl x c) ds A o
  | decl {B : List Nat} {x : Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)}
      {xs : List Nat} : Does B c ds A (.fall xs) → Does B (.decl x c) ds A (.fall (x :: xs))
  | place {B : List Nat} {x p : Nat} : Does B (.place x p) [] [] (.fall [x])
  | placeStop {B : List Nat} {x p : Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Leaf (p :: B) L (writeTo p s) ds o → (∀ xs, o ≠ .fall xs) → Does B (.placeInit x p L s) ds [] o
  | placeInit {B : List Nat} {x p : Nat} {L : Layout} {s : Src Θ} {ds : List (Deed Θ)}
      {xs : List Nat} : Leaf (p :: B) L (writeTo p s) ds (.fall xs) →
      Does B (.placeInit x p L s) ds [] (.fall [x])
  /-- B2.2.1, B2.8.1: the unit, the content, then the closing with the actions registered in it. -/
  | block {B : List Nat} {L : Layout} {c : Stmt Θ} {ds ds' : List (Deed Θ)} {A : List (Later Θ)}
      {o : Outcome} {b : Bool} : Does B c ds A o → Wraps L ds A o.exit ds' b →
      Does B (.block L c) ds' [] (o.after b)
  /-- B2.4.2: the condition, then the selected alternative only, inside the regions that the condition
  retains, which are closed after it. -/
  | iteStop {B : List Nat} {j : Nat} {c : Test Θ} {a b : Stmt Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Tests B c ds (.stop o) → Does B (.ite j c a b) ds [] o
  | iteYes {B : List Nat} {j : Nat} {c : Test Θ} {a b : Stmt Θ} {ds ds' ds'' : List (Deed Θ)}
      {xs : List Nat} {H : List Layout} {o : Outcome} {d : Bool} : Tests B c ds (.yes xs H) →
      Does (xs ++ B) a ds' [] o → Unwinds H o.exit ds'' d →
      Does B (.ite j c a b) (ds ++ ds' ++ ds'') [] (o.after d)
  | iteNo {B : List Nat} {j : Nat} {c : Test Θ} {a b : Stmt Θ} {ds ds' : List (Deed Θ)}
      {o : Outcome} : Tests B c ds .no → Does B b ds' [] o →
      Does B (.ite j c a b) (ds ++ ds') [] (o.after true)
  /-- B2.4.3: the discriminant once, then the selection, in the region of the discriminant. -/
  | selStop {B : List Nat} {j : Nat} {L : Layout} {s : Src Θ} {as : Arms Θ}
      {os : List (List Nat × Kind Θ)} {ds : List (Deed Θ)} {d : Bool} : s.scoped (L.slots ++ B) →
      Evals s os false → Wraps L (os.map fun o => .op L.id s o.1 o.2) [] none ds d →
      Does B (.sel j L s as) ds [] .cut
  | sel {B : List Nat} {j : Nat} {L : Layout} {s : Src Θ} {as : Arms Θ}
      {os : List (List Nat × Kind Θ)} {ds ds' : List (Deed Θ)} {o : Outcome} {d : Bool} :
      s.scoped (L.slots ++ B) → Evals s os true → Selects (s.bound ++ L.slots ++ B) as ds o →
      Wraps L ((os.map fun o => .op L.id s o.1 o.2) ++ ds) [] o.exit ds' d →
      Does B (.sel j L s as) ds' [] (o.after d)
  /-- B2.5.1: cycles in the loop scope, which is closed by the exit of the last one; a false test and a
  `break` to this loop resume at its successor. -/
  | loop {B : List Nat} {ℓ : Nat} {v : Bool} {L I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds ds' : List (Deed Θ)} {x : Option Departure} {d : Bool} :
      Cycles (L.slots ++ B) ℓ I c els prog body ds x → Wraps L ds [] x ds' d →
      Does B (.loop ℓ v L I c els prog body) ds' [] (landed ℓ (if d then x else none))
  /-- B2.6.1–2: a transfer, once its result is prepared. -/
  | jump {B : List Nat} {t : Jump} : Does B (.jump t) [] [] (.go t)
  | jumpStop {B : List Nat} {t : Jump} {c : Stmt Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Does B c ds [] o → (∀ xs, o ≠ .fall xs) → Does B (.jumpWith t c) ds [] o
  | jumpWith {B : List Nat} {t : Jump} {c : Stmt Θ} {ds : List (Deed Θ)} {xs : List Nat} :
      Does B c ds [] (.fall xs) → Does B (.jumpWith t c) ds [] (.go t)
  /-- B2.7.1: a registration issues no request. -/
  | defer {B : List Nat} {k : Nat} {err : Bool} {caps : List (Nat × Nat)} {c : Stmt Θ} :
      (∀ z ∈ caps, z.2 ∈ B) →
      Does B (.defer k err caps c) [] [⟨k, err, caps.map (·.1) ++ B, c⟩] (.fall [])

/-- The evaluation `s` in its region `L` (B2.3.1): the unit, the operations, the closing. -/
inductive Leaf : List Nat → Layout → Src Θ → List (Deed Θ) → Outcome → Prop where
  | cut {B : List Nat} {L : Layout} {s : Src Θ} : Leaf B L s [] .cut
  | mk {B : List Nat} {L : Layout} {s : Src Θ} {os : List (List Nat × Kind Θ)} {d : Bool}
      {ds : List (Deed Θ)} {b : Bool} : s.scoped (L.slots ++ B) → Evals s os d →
      Wraps L (os.map fun o => .op L.id s o.1 o.2) [] (if d then some .fall else none) ds b →
      Leaf B L s ds (if b then .fall [] else .cut)

/-- `Wraps L ds A x ds' b`: the scope or region `L`, whose content issues `ds`, registers `A` and is left by `x`,
or is cut, issues `ds'`: the creation, the content, then the closing, complete if `b`. -/
inductive Wraps : Layout → List (Deed Θ) → List (Later Θ) → Option Departure → List (Deed Θ) → Bool → Prop where
  | cut {L : Layout} {ds : List (Deed Θ)} {A : List (Later Θ)} : Wraps L ds A none (L.creates ++ ds) false
  | close {L : Layout} {ds ds' : List (Deed Θ)} {A : List (Later Θ)} {x : Departure} {b : Bool} :
      Shuts L.id (L.due x A) L.unit.isSome ds' b → Wraps L ds A (some x) (L.creates ++ ds ++ ds') b

/-- `Shuts i t u ds b`: the closing of `i`, which still has to do `t`, then the O13 of its unit if `u`, issues
`ds`, and is complete if `b` (B2.8.1; B5.6.2): the next element only after the normal completion of an
action. -/
inductive Shuts : Nat → List (Due Θ) → Bool → List (Deed Θ) → Bool → Prop where
  | cut {i : Nat} {t : List (Due Θ)} {u : Bool} : Shuts i t u [] false
  | done {i : Nat} : Shuts i [] false [] true
  | free {i : Nat} : Shuts i [] true [.free i] true
  | fin {i : Nat} {e : EndOp} {t : List (Due Θ)} {u b : Bool} {ds : List (Deed Θ)} :
      Shuts i t u ds b → Shuts i (.fin e :: t) u (.fin i e :: ds) b
  | act {i : Nat} {a : Later Θ} {t : List (Due Θ)} {u b : Bool} {ds ds' : List (Deed Θ)}
      {xs : List Nat} : Does a.scope a.body ds [] (.fall xs) → Shuts i t u ds' b →
      Shuts i (.act a :: t) u (ds ++ ds') b
  | actCut {i : Nat} {a : Later Θ} {t : List (Due Θ)} {u : Bool} {ds : List (Deed Θ)} :
      Does a.scope a.body ds [] .cut → Shuts i (.act a :: t) u ds false

/-- `Unwinds H x ds b`: the closings by `x` of the regions `H` that a condition has retained, the innermost first
(B2.4.3; B2.8.1), all complete if `b`. -/
inductive Unwinds : List Layout → Option Departure → List (Deed Θ) → Bool → Prop where
  | cut {H : List Layout} : Unwinds H none [] false
  | nil {x : Departure} : Unwinds [] (some x) [] true
  | cons {L : Layout} {H : List Layout} {x : Departure} {ds ds' : List (Deed Θ)} {b : Bool} :
      Shuts L.id (L.due x []) L.unit.isSome ds true → Unwinds H (some x) ds' b →
      Unwinds (L :: H) (some x) (ds ++ ds') b
  | stop {L : Layout} {H : List Layout} {x : Departure} {ds : List (Deed Θ)} :
      Shuts L.id (L.due x []) L.unit.isSome ds false → Unwinds (L :: H) (some x) ds false

/-- `Tests B c ds r`: the evaluation of the condition `c` issues `ds` and has the outcome `r` (B2.4.2–3). -/
inductive Tests : List Nat → Test Θ → List (Deed Θ) → Choice → Prop where
  | cut {B : List Nat} {c : Test Θ} : Tests B c [] (.stop .cut)
  | before {B : List Nat} {c : Test Θ} {ds : List (Deed Θ)} {r : Choice} :
      Tests B c ds r → Tests B c ds (.stop .cut)
  | always {B : List Nat} : Tests B .always [] (.yes [] [])
  /-- A decision only: the evaluation, closings included, then the choice. -/
  | testStop {B : List Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {o : Outcome} : Does B c ds [] o →
      (∀ xs, o ≠ .fall xs) → Tests B (.test c) ds (.stop o)
  | testYes {B : List Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {xs : List Nat} :
      Does B c ds [] (.fall xs) → Tests B (.test c) ds (.yes [] [])
  | testNo {B : List Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {xs : List Nat} :
      Does B c ds [] (.fall xs) → Tests B (.test c) ds .no
  /-- A tested value: its region stays open on the selected path, and is closed on the other one. -/
  | heldStop {B : List Nat} {L : Layout} {s : Src Θ} {os : List (List Nat × Kind Θ)} :
      s.scoped (L.slots ++ B) → Evals s os false →
      Tests B (.held L s) (L.creates ++ os.map fun o => .op L.id s o.1 o.2) (.stop .cut)
  | heldYes {B : List Nat} {L : Layout} {s : Src Θ} {os : List (List Nat × Kind Θ)} :
      s.scoped (L.slots ++ B) → Evals s os true →
      Tests B (.held L s) (L.creates ++ os.map fun o => .op L.id s o.1 o.2) (.yes (s.bound ++ L.slots) [L])
  | heldNo {B : List Nat} {L : Layout} {s : Src Θ} {os : List (List Nat × Kind Θ)}
      {ds : List (Deed Θ)} {b : Bool} : s.scoped (L.slots ++ B) → Evals s os true →
      Wraps L (os.map fun o => .op L.id s o.1 o.2) [] (some .miss) ds b →
      Tests B (.held L s) ds (if b then .no else .stop .cut)
  /-- A binding of the selected path, introduced once its value is established. -/
  | bindStop {B : List Nat} {L : Layout} {x : Nat} {c : Stmt Θ} {ds ds' : List (Deed Θ)} {o : Outcome}
      {b : Bool} : Does (L.slots ++ B) c ds [] o → (∀ xs, o ≠ .fall xs) → Wraps L ds [] o.exit ds' b →
      Tests B (.bind L x c) ds' (.stop (o.after b))
  | bind {B : List Nat} {L : Layout} {x : Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {xs : List Nat} :
      Does (L.slots ++ B) c ds [] (.fall xs) →
      Tests B (.bind L x c) (L.creates ++ ds) (.yes (x :: L.slots) [L])
  /-- `&&`: the second operand only after a true first one, inside the regions that this one retains. -/
  | andStop {B : List Nat} {a b : Test Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Tests B a ds (.stop o) → Tests B (.and a b) ds (.stop o)
  | andNo {B : List Nat} {a b : Test Θ} {ds : List (Deed Θ)} :
      Tests B a ds .no → Tests B (.and a b) ds .no
  | and {B : List Nat} {a b : Test Θ} {ds ds' : List (Deed Θ)} {xs ys : List Nat}
      {H K : List Layout} : Tests B a ds (.yes xs H) → Tests (xs ++ B) b ds' (.yes ys K) →
      Tests B (.and a b) (ds ++ ds') (.yes (ys ++ xs) (K ++ H))
  | andMiss {B : List Nat} {a b : Test Θ} {ds ds' ds'' : List (Deed Θ)} {xs : List Nat}
      {H : List Layout} {d : Bool} : Tests B a ds (.yes xs H) → Tests (xs ++ B) b ds' .no →
      Unwinds H (some .miss) ds'' d →
      Tests B (.and a b) (ds ++ ds' ++ ds'') (if d then .no else .stop .cut)
  | andOut {B : List Nat} {a b : Test Θ} {ds ds' ds'' : List (Deed Θ)} {xs : List Nat}
      {H : List Layout} {o : Outcome} {d : Bool} : Tests B a ds (.yes xs H) →
      Tests (xs ++ B) b ds' (.stop o) → Unwinds H o.exit ds'' d →
      Tests B (.and a b) (ds ++ ds' ++ ds'') (.stop (o.after d))
  /-- `||`: the second operand only after a false first one; the regions of a true operand are closed. -/
  | or {B : List Nat} {j : Nat} {a b : Test Θ} {ds : List (Deed Θ)} {r : Choice} :
      Either B none a b ds r → Tests B (.or j a b) ds r
  /-- A binding common to both operands: its value leaves the regions of the true one. -/
  | orStop {B : List Nat} {j : Nat} {L : Layout} {y x₁ x₂ : Nat} {a b : Test Θ} {ds : List (Deed Θ)}
      {o : Outcome} : Either B (some (x₁, x₂)) a b ds (.stop o) → Tests B (.orBind j L y x₁ x₂ a b) ds (.stop o)
  | orNo {B : List Nat} {j : Nat} {L : Layout} {y x₁ x₂ : Nat} {a b : Test Θ} {ds : List (Deed Θ)} :
      Either B (some (x₁, x₂)) a b ds .no → Tests B (.orBind j L y x₁ x₂ a b) ds .no
  | orYes {B : List Nat} {j : Nat} {L : Layout} {y x₁ x₂ : Nat} {a b : Test Θ} {ds : List (Deed Θ)} :
      Either B (some (x₁, x₂)) a b ds (.yes [] []) →
      Tests B (.orBind j L y x₁ x₂ a b) (ds ++ L.creates) (.yes (y :: L.slots) [L])

/-- A disjunction (B2.4.2), whose operands establish the bindings `z` if they are required: the first one, and the
second only after a false first one. -/
inductive Either : List Nat → Option (Nat × Nat) → Test Θ → Test Θ → List (Deed Θ) → Choice → Prop where
  | before {B : List Nat} {z : Option (Nat × Nat)} {a b : Test Θ} {ds : List (Deed Θ)} {r : Choice} :
      Either B z a b ds r → Either B z a b ds (.stop .cut)
  | stop {B : List Nat} {z : Option (Nat × Nat)} {a b : Test Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Tests B a ds (.stop o) → Either B z a b ds (.stop o)
  | left {B : List Nat} {z : Option (Nat × Nat)} {a b : Test Θ} {ds ds' : List (Deed Θ)}
      {xs : List Nat} {H : List Layout} {d : Bool} : Tests B a ds (.yes xs H) → (∀ y ∈ z, y.1 ∈ xs) →
      Unwinds H (some .fall) ds' d → Either B z a b (ds ++ ds') (if d then .yes [] [] else .stop .cut)
  | rightStop {B : List Nat} {z : Option (Nat × Nat)} {a b : Test Θ} {ds ds' : List (Deed Θ)}
      {o : Outcome} : Tests B a ds .no → Tests B b ds' (.stop o) → Either B z a b (ds ++ ds') (.stop o)
  | right {B : List Nat} {z : Option (Nat × Nat)} {a b : Test Θ} {ds ds' ds'' : List (Deed Θ)}
      {xs : List Nat} {H : List Layout} {d : Bool} : Tests B a ds .no → Tests B b ds' (.yes xs H) →
      (∀ y ∈ z, y.2 ∈ xs) → Unwinds H (some .fall) ds'' d →
      Either B z a b (ds ++ ds' ++ ds'') (if d then .yes [] [] else .stop .cut)
  | neither {B : List Nat} {z : Option (Nat × Nat)} {a b : Test Θ} {ds ds' : List (Deed Θ)} :
      Tests B a ds .no → Tests B b ds' .no → Either B z a b (ds ++ ds') .no

/-- `Selects B as ds o`: the selection plan of a `match` (B2.4.3): the tests and guards in order, without going
back on their effects, and at most one body. -/
inductive Selects : List Nat → Arms Θ → List (Deed Θ) → Outcome → Prop where
  | last {B : List Nat} {c : Stmt Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Does B c ds [] o → Selects B (.last c) ds (o.after true)
  | stop {B : List Nat} {t : Test Θ} {c : Stmt Θ} {rest : Arms Θ} {ds : List (Deed Θ)} {o : Outcome} :
      Tests B t ds (.stop o) → Selects B (.cons t c rest) ds o
  | yes {B : List Nat} {t : Test Θ} {c : Stmt Θ} {rest : Arms Θ} {ds ds' ds'' : List (Deed Θ)}
      {xs : List Nat} {H : List Layout} {o : Outcome} {d : Bool} : Tests B t ds (.yes xs H) →
      Does (xs ++ B) c ds' [] o → Unwinds H o.exit ds'' d →
      Selects B (.cons t c rest) (ds ++ ds' ++ ds'') (o.after d)
  | no {B : List Nat} {t : Test Θ} {c : Stmt Θ} {rest : Arms Θ} {ds ds' : List (Deed Θ)}
      {o : Outcome} : Tests B t ds .no → Selects B rest ds' o → Selects B (.cons t c rest) (ds ++ ds') o

/-- One cycle of the loop `ℓ` (B2.5.1). -/
inductive Turn : List Nat → Nat → Layout → Test Θ → Stmt Θ → Stmt Θ → Stmt Θ → List (Deed Θ) → Cycle →
    Prop where
  /-- The condition is interrupted; a transfer from it targets another loop (B2.6.1). -/
  | testStop {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds : List (Deed Θ)} {o : Outcome} : Tests B c ds (.stop o) → (∀ t, o = .go t → t.loop ≠ ℓ) →
      Turn B ℓ I c els prog body ds (.over o.exit)
  /-- A false test: its regions are closed, no body is activated, and the loop is left with its result. -/
  | testNo {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds ds' : List (Deed Θ)} {o : Outcome} : Tests B c ds .no → Does B els ds' [] o →
      (∀ t, o = .go t → t.loop ≠ ℓ) → Turn B ℓ I c els prog body (ds ++ ds') (.over o.exit)
  /-- The body is cut, or it or its closings are; no progression. -/
  | bodyCut {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds ds₁ ds₂ ds₃ : List (Deed Θ)} {A : List (Later Θ)} {xs : List Nat} {H : List Layout}
      {o : Outcome} {d : Bool} : Tests B c ds (.yes xs H) → Does (xs ++ B) body ds₁ A o →
      Wraps I ds₁ A o.exit ds₂ d → Unwinds H (o.after d).exit ds₃ false →
      Turn B ℓ I c els prog body (ds ++ ds₂ ++ ds₃) (.over none)
  /-- `break`, or a transfer to another loop: the iteration and the retained regions are closed, without
  progression. -/
  | bodyOut {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds ds₁ ds₂ ds₃ : List (Deed Θ)} {A : List (Later Θ)} {xs : List Nat} {H : List Layout}
      {t : Jump} : Tests B c ds (.yes xs H) → Does (xs ++ B) body ds₁ A (.go t) →
      Wraps I ds₁ A (some (.go t)) ds₂ true → Unwinds H (some (.go t)) ds₃ true →
      (t.brk = false → t.loop ≠ ℓ) → Turn B ℓ I c els prog body (ds ++ ds₂ ++ ds₃) (.over (some (.go t)))
  /-- The end of the body or `continue`: the iteration, then the retained regions are closed, then the
  progression runs; only its normal completion leads to the next cycle. -/
  | step {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds ds₁ ds₂ ds₃ ds₄ : List (Deed Θ)} {A : List (Later Θ)} {xs : List Nat} {H : List Layout}
      {x : Departure} {o o' : Outcome} : Tests B c ds (.yes xs H) → Does (xs ++ B) body ds₁ A o →
      o.exit = some x → (x = .fall ∨ ∃ t, x = .go t ∧ t.brk = false ∧ t.loop = ℓ) →
      Wraps I ds₁ A (some x) ds₂ true → Unwinds H (some x) ds₃ true → Does B prog ds₄ [] o' →
      (∀ t, o' = .go t → t.loop ≠ ℓ) →
      Turn B ℓ I c els prog body (ds ++ ds₂ ++ ds₃ ++ ds₄)
        (match o' with | .fall _ => .next | o' => .over o'.exit)

/-- The cycles of a loop, up to the exit of its scope (B2.5.1). -/
inductive Cycles : List Nat → Nat → Layout → Test Θ → Stmt Θ → Stmt Θ → Stmt Θ → List (Deed Θ) →
    Option Departure → Prop where
  | cut {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ} :
      Cycles B ℓ I c els prog body [] none
  | last {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds : List (Deed Θ)} {x : Option Departure} : Turn B ℓ I c els prog body ds (.over x) →
      Cycles B ℓ I c els prog body ds x
  | next {B : List Nat} {ℓ : Nat} {I : Layout} {c : Test Θ} {els prog body : Stmt Θ}
      {ds ds' : List (Deed Θ)} {x : Option Departure} : Turn B ℓ I c els prog body ds .next →
      Cycles B ℓ I c els prog body ds' x → Cycles B ℓ I c els prog body (ds ++ ds') x

end

/-! ## The requests of a plan as occurrences of its source -/

/-- The request that an occurrence issues: for an operation, the head that its evaluation gives to it, on the
operands that carry the results of its own arguments, in its region (B1.4.2–5, B1.5). -/
def Deed.item? : Deed Θ → Option (Item Θ X)
  | .op i s π _ => (s.occ 1 π).map (.head (some i))
  | .create i => some (.create i)
  | .fin i e => some (.fin i e)
  | .free i => some (.free i)

/-- The kind of the operation of an occurrence, if it is one. -/
def Deed.kind? : Deed Θ → Option (Kind Θ)
  | .op _ _ _ κ => some κ
  | _ => none

/-- The requests `is` are those of the occurrences `ds`, one for one and in the same order. -/
def Reads (is : List (Item Θ X)) (ds : List (Deed Θ)) : Prop :=
  is.map (fun it => (some it, it.head?.map Head.kind)) = ds.map fun d => (d.item?, d.kind?)

theorem Reads.nil : Reads ([] : List (Item Θ X)) ([] : List (Deed Θ)) := rfl

theorem Reads.append {is is' : List (Item Θ X)} {ds ds' : List (Deed Θ)} (h : Reads is ds)
    (h' : Reads is' ds') : Reads (is ++ is') (ds ++ ds') := by
  unfold Reads at *; rw [List.map_append, List.map_append, h, h']

theorem Reads.cons {it : Item Θ X} {d : Deed Θ} {is : List (Item Θ X)} {ds : List (Deed Θ)}
    (h₁ : d.item? = some it) (h₂ : d.kind? = it.head?.map Head.kind) (h : Reads is ds) :
    Reads (it :: is) (d :: ds) := by
  unfold Reads at *; rw [List.map_cons, List.map_cons, h, h₁, h₂]

theorem Emits.reads {i : Nat} {s : Src Θ} {is : List (Item Θ X)} {os : List (List Nat × Kind Θ)}
    (h : Emits (some i) (s.occ 1) is os) : Reads is (os.map fun o => .op i s o.1 o.2) := by
  unfold Emits at h; unfold Reads; rw [h, List.map_map]; rfl

theorem creates_reads (L : Layout) (J : Nat) (r : Bool) (xs : List Nat) :
    Reads ((L.decl J r xs).creates : List (Item Θ X)) (L.creates : List (Deed Θ)) := by
  unfold ScopeDecl.creates Layout.creates Layout.decl
  cases L.unit with
  | none => exact .nil
  | some u => exact .cons rfl rfl .nil

/-! ## The edges of the exits -/

theorem Jump.way_inj {t t' : Jump} (h : t.way = t'.way) : t = t' := by
  obtain ⟨b, ℓ, r, e⟩ := t
  obtain ⟨b', ℓ', r', e'⟩ := t'
  simp only [Jump.way, breakAt, continueAt, Way.mk.injEq] at h
  obtain ⟨h₁, rfl, h₃⟩ := h
  cases b <;> cases b' <;> simp at h₁ h₃ ⊢ <;> omega

theorem Jump.way_ne_fall {t : Jump} {J : Nat} : t.way ≠ fallTo J := by
  simp [Jump.way, fallTo]

theorem Departure.way_inj {J : Nat} {x y : Departure} (h : x.way J = y.way J) : x = y := by
  cases x <;> cases y <;> simp only [Departure.way, Option.some.injEq, reduceCtorEq] at h <;> try rfl
  · exact absurd h.symm Jump.way_ne_fall
  · exact absurd h Jump.way_ne_fall
  · rw [Jump.way_inj h]

theorem Departure.reasonOf (J : Nat) (x : Departure) : reasonOf (x.way J) = x.reason := by cases x <;> rfl

/-- How the content of a scope is left in the plan, for the exit `x`, or cut. -/
def leaveBy (J : Nat) : Option Departure → Leave
  | none => .cut
  | some x => leaveOf (x.way J)

theorem leaveBy_inj {J : Nat} {x y : Option Departure} (h : leaveBy J x = leaveBy J y) : x = y := by
  have key : ∀ {w w' : Option Way}, leaveOf w = leaveOf w' → w = w' := by
    intro w w'; cases w <;> cases w' <;> simp [leaveOf]
  cases x with
  | none => cases y with
    | none => rfl
    | some y => cases y <;> simp [leaveBy, leaveOf, Departure.way] at h
  | some x => cases y with
    | none => cases x <;> simp [leaveBy, leaveOf, Departure.way] at h
    | some y => rw [Departure.way_inj (key h)]

theorem Layout.decl_endsAt (L : Layout) (J : Nat) (r : Bool) (xs : List Nat) (x : Departure) (p : Pos) :
    (L.decl J r xs).endsAt (x.way J) p = L.endsAt x p := by
  unfold ScopeDecl.endsAt Layout.endsAt Layout.decl
  simp only [List.filter_map, List.map_map]
  have : ((fun e : (Option Way × Pos) × EndOp => decide (e.1 = (x.way J, p))) ∘
      fun e : (Departure × Pos) × EndOp => ((e.1.1.way J, e.1.2), e.2)) = fun e => decide (e.1 = (x, p)) := by
    funext e
    obtain ⟨⟨y, q⟩, e⟩ := e
    simp only [Function.comp_apply, Prod.mk.injEq, decide_eq_decide]
    exact ⟨fun h => ⟨Departure.way_inj h.1, h.2⟩, fun h => ⟨by rw [h.1], h.2⟩⟩
  rw [this]; rfl

/-! ## The elaborated plans have no placement by edge (B3.5.5) -/

theorem Plan.Uniform.seq {p q : Plan Θ X} (hp : p.Uniform) (hq : q.Uniform) : (Plan.seq p q).Uniform := ⟨hp, hq⟩

theorem Plan.Uniform.exit {w : Way} {o : Option Opd} : (Plan.exit w o : Plan Θ X).Uniform := trivial

theorem present_uniform {p : Plan Θ X} : ∀ {ops : List (Operand Θ X)}, (∀ o ∈ ops, o.plan.Uniform) →
    p.Uniform → (present ops p).Uniform
  | [], _, h => h
  | o :: _, h, hp => ⟨h o List.mem_cons_self,
      present_uniform (fun o' h' => h o' (List.mem_cons_of_mem _ h')) hp⟩

mutual

theorem Src.elab_uniform : ∀ (s : Src Θ) (n : Nat) {t : Plan Θ X × Option Opd × Nat}, s.elab n = some t →
    t.1.Uniform
  | .value _ _, n, t, h => by cases h; exact ⟨trivial, trivial⟩
  | .name _, n, t, h => by cases h; exact trivial
  | .part _ _, n, t, h => by cases h; exact trivial
  | .pure f sl args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, ha, os, -, rfl⟩ := h
    exact present_uniform (args.elab_uniform n ha) ⟨trivial, trivial⟩
  | .op f args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, ha, os, -, rfl⟩ := h
    exact present_uniform (args.elab_uniform n ha) ⟨trivial, trivial⟩
  | .cas x sc fl q args a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨pa, hpa, pb, hpb, h⟩ := h
      split at h
      · cases h
        exact present_uniform (args.elab_uniform n ha)
          ⟨⟨⟨b.elab_uniform _ hpb, trivial⟩, trivial⟩, a.elab_uniform _ hpa, trivial⟩
      · cases h
    · cases h
  | .select c a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pt, hpt, ot, -, pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
      exact ⟨c.elab_uniform _ hpt, ⟨a.elab_uniform _ hpa, trivial⟩, b.elab_uniform _ hpb, trivial⟩
    · cases h
  | .bind x a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
    · cases h
      exact ⟨⟨a.elab_uniform _ hpa, trivial⟩, b.elab_uniform _ hpb⟩

theorem Args.elab_uniform : ∀ (args : Args Θ) (n : Nat) {t : List (Operand Θ X) × Nat},
    args.elab n = some t → ∀ o ∈ t.1, o.plan.Uniform
  | .nil, n, t, h => by cases h; simp
  | .cons slot s rest, n, t, h => by
    simp only [Args.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ps, hps, o, -, r, hr, rfl⟩ := h
    intro o' ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact s.elab_uniform _ hps
    · exact rest.elab_uniform _ hr o' ho

end

theorem evalIn_uniform {L : Layout} {s : Src Θ} {t : Plan Θ X × Fate} (h : evalIn L s = some t) :
    t.1.Uniform := by
  simp only [evalIn, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨s.elab_uniform _ hu, trivial⟩

mutual

/-- The plan of a structured construction has no placement by edge: each action has one body for every edge
(B1.7, first judgment). -/
theorem Stmt.elab_uniform : ∀ (c : Stmt Θ) {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat}
    {t : Plan Θ X × Fate × List Nat}, c.elab T κ Γ = some t → t.1.Uniform
  | .nop, T, κ, Γ, t, h => by cases h; exact trivial
  | .trap, T, κ, Γ, t, h => by cases h; exact trivial
  | .leaf L s, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, rfl⟩ := h
    exact evalIn_uniform hu
  | .seq a b, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    exact ⟨a.elab_uniform ha, b.elab_uniform hb⟩
  | .decl x c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨pc, hc, -, h⟩ := h
    cases h
    exact ⟨c.elab_uniform hc, trivial⟩
  | .place x p, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact trivial
  | .placeInit x p L s, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, rfl⟩ := h
    exact ⟨evalIn_uniform hu, trivial⟩
  | .block L c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_uniform hc, trivial⟩
  | .ite j c a b, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, f, hf, pc, hc, rfl⟩ := h
    exact ⟨c.plan_uniform (.seq (a.elab_uniform ha) .exit) hc, b.elab_uniform hb, trivial⟩
  | .sel j L s as, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, pa, ha, rfl⟩ := h
    exact ⟨s.elab_uniform _ hu, as.elab_uniform ha⟩
  | .loop ℓ v L I c els prog body, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hℓ, pb, hb, pe, he, pp, hp, -, pc, hc, rfl⟩ := h
    exact ⟨⟨c.plan_uniform (k := .scope _ (.seq _ (.exit _ _))) ⟨body.elab_uniform hb, trivial⟩ hc, els.elab_uniform he, trivial⟩,
      prog.elab_uniform hp⟩
  | .jump t', T, κ, Γ, t, h => by
    obtain ⟨ht, h⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = _ from h)
    cases h
    exact trivial
  | .jumpWith t' c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨-, pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_uniform hc, trivial⟩
  | .defer k err caps c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, pc, hc, rfl⟩ := h
    exact (c.elab_uniform hc : pc.1.Uniform)

theorem Test.plan_uniform : ∀ (c : Test Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {k p : Plan Θ X},
    k.Uniform → c.plan T Γ J k = some p → p.Uniform
  | .always, T, Γ, J, k, p, hk, h => by cases h; exact hk
  | .test c, T, Γ, J, k, p, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_uniform hc, hk, trivial⟩
  | .held L s, T, Γ, J, k, p, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, t, ht, o, -, rfl⟩ := h
    exact ⟨s.elab_uniform _ ht, hk, trivial⟩
  | .bind L x c, T, Γ, J, k, p, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_uniform hc, trivial, hk⟩
  | .and a b, T, Γ, J, k, p, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff] at h
    obtain ⟨pb, hb, ha⟩ := h
    exact a.plan_uniform (b.plan_uniform hk hb) ha
  | .or j a b, T, Γ, J, k, p, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    exact ⟨⟨a.plan_uniform (k := .exit _ _) trivial ha, b.plan_uniform (k := .exit _ _) trivial hb, trivial⟩, hk⟩
  | .orBind j L y x₁ x₂ a b, T, Γ, J, k, p, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, pa, ha, pb, hb, rfl⟩ := h
    exact ⟨⟨a.plan_uniform (k := .exit _ _) trivial ha, b.plan_uniform (k := .exit _ _) trivial hb, trivial⟩, trivial, hk⟩

theorem Arms.elab_uniform : ∀ (as : Arms Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat}
    {t : Plan Θ X × Fate}, as.elab T Γ J = some t → t.1.Uniform
  | .last c, T, Γ, J, t, h => by
    simp only [Arms.elab, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, rfl⟩ := h
    exact ⟨c.elab_uniform hc, trivial⟩
  | .cons a c rest, T, Γ, J, t, h => by
    simp only [Arms.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, pr, hr, g, hg, pt, ht, rfl⟩ := h
    exact ⟨a.plan_uniform (.seq (c.elab_uniform hc) .exit) ht, rest.elab_uniform hr⟩

end

/-! ## Closings -/

/-- The registered occurrence `a` of the plan runs the action `b` of the source, on every edge (B2.7.1–3). -/
def Same (b : Later Θ) (a : Action Θ X) : Prop :=
  a.decl.site = b.site ∧ a.decl.errOnly = b.err ∧ a.body.Uniform ∧
    ∀ {s is R e}, Path s (.scope a.decl.region a.body) is R e → ∃ ds, Reads is ds ∧
      ((e = .normal ∧ ∃ xs, Does b.scope b.body ds [] (.fall xs)) ∨
        (e ≠ .normal ∧ Does b.scope b.body ds [] .cut))

/-- Two lists of registered actions, one for one (B2.7.1). -/
def SameAll : List (Later Θ) → List (Action Θ X) → Prop
  | [], [] => True
  | b :: A, a :: R => Same b a ∧ SameAll A R
  | _, _ => False

theorem SameAll.append : ∀ {A A' : List (Later Θ)} {R R' : List (Action Θ X)}, SameAll A R →
    SameAll A' R' → SameAll (A ++ A') (R ++ R')
  | [], _, [], _, _, h' => h'
  | _ :: _, _, _ :: _, _, h, h' => ⟨h.1, SameAll.append h.2 h'⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | _ :: _, _, [], _, h, _ => h.elim

theorem SameAll.nil_left {R : List (Action Θ X)} (h : SameAll [] R) : R = [] := by
  cases R with
  | nil => rfl
  | cons => exact h.elim

/-- What remains to do in a closing, in the source and in the plan. -/
def SameDue : List (Due Θ) → List (Todo Θ X) → Prop
  | [], [] => True
  | .fin e :: t, .fin e' :: t' => e = e' ∧ SameDue t t'
  | .act b :: t, .act a :: t' => Same b a ∧ SameDue t t'
  | _, _ => False

theorem SameDue.append : ∀ {t u : List (Due Θ)} {t' u' : List (Todo Θ X)}, SameDue t t' → SameDue u u' →
    SameDue (t ++ u) (t' ++ u')
  | [], _, [], _, _, h' => h'
  | .fin _ :: _, _, .fin _ :: _, _, h, h' => ⟨h.1, SameDue.append h.2 h'⟩
  | .act _ :: _, _, .act _ :: _, _, h, h' => ⟨h.1, SameDue.append h.2 h'⟩
  | [], _, _ :: _, _, h, _ => h.elim
  | .fin _ :: _, _, [], _, h, _ | .act _ :: _, _, [], _, h, _ => h.elim
  | .fin _ :: _, _, .act _ :: _, _, h, _ | .act _ :: _, _, .fin _ :: _, _, h, _ => h.elim

theorem SameDue.fins : ∀ es : List EndOp, SameDue (es.map .fin : List (Due Θ)) (es.map .fin : List (Todo Θ X))
  | [] => trivial
  | _ :: es => ⟨rfl, SameDue.fins es⟩

/-- The closing that the plan designates is that of the source (B2.8.1, steps 2–3; B5.6.1). -/
theorem due_same (L : Layout) (J : Nat) (r : Bool) (xs : List Nat) (x : Departure) {A : List (Later Θ)}
    {R : List (Action Θ X)} (h : SameAll A R) :
    SameDue (L.due x A) ((L.decl J r xs).toClose L.unit.isSome R (x.way J)) := by
  unfold Layout.due ScopeDecl.toClose
  simp only [Layout.decl_endsAt, Departure.reasonOf]
  refine .append (.append (.append (.fins _) ?_) (.fins _)) ?_
  · induction A generalizing R with
    | nil => cases h.nil_left; exact trivial
    | cons b A ih => cases R with
      | nil => exact h.elim
      | cons a R =>
        simp only [List.flatMap_cons]
        refine .append ?_ (ih h.2)
        obtain ⟨h₁, h₂, -⟩ := h.1
        have : a.decl.selected x.reason = b.runs x.reason := by
          unfold ActDecl.selected Later.runs; rw [h₂]; cases x.reason <;> simp
        rw [this, h₁]
        cases b.runs x.reason with
        | true => exact .append (t := [.act b]) (t' := [.act a]) ⟨h.1, trivial⟩ (.fins _)
        | false => exact .append (t := []) (t' := []) trivial (.fins _)
  · split
    · exact .fins _
    · exact trivial

/-- The requests of a closing (B2.8.1; B5.6.2). -/
theorem closes_reads {i : Nat} {v : Option Way} {u b : Bool} : ∀ {t : List (Due Θ)} {t' : List (Todo Θ X)}
    {is : List (Item Θ X)}, SameDue t t' → Closes i v t' u is b → ∃ ds, Shuts i t u ds b ∧ Reads is ds
  | _, _, _, _, .cut _ _ _ _ => ⟨[], .cut, .nil⟩
  | [], [], _, _, .done => ⟨[], .done, .nil⟩
  | [], [], _, _, .free => ⟨[.free i], .free, .cons rfl rfl .nil⟩
  | .fin _ :: _, .fin _ :: _, _, h, .fin hc => by
    obtain ⟨rfl, h⟩ := h
    obtain ⟨ds, h₁, h₂⟩ := closes_reads h hc
    exact ⟨_, .fin h₁, .cons rfl rfl h₂⟩
  | .act b :: _, .act a :: _, _, h, .act hp hc => by
    rw [Plan.atEdge_uniform v h.1.2.2.1] at hp
    obtain ⟨ds, h₁, ⟨-, xs, h₂⟩ | ⟨h, -⟩⟩ := h.1.2.2.2 hp
    · obtain ⟨ds', h₃, h₄⟩ := closes_reads h.2 hc
      exact ⟨_, .act h₂ h₃, h₁.append h₄⟩
    · exact absurd rfl h
  | .act b :: _, .act a :: _, _, h, .actCut hp => by
    rw [Plan.atEdge_uniform v h.1.2.2.1] at hp
    obtain ⟨ds, h₁, ⟨-, xs, h₂⟩ | ⟨-, h₂⟩⟩ := h.1.2.2.2 hp
    · exact ⟨ds, .actCut h₂.before, h₁⟩
    · exact ⟨ds, .actCut h₂, h₁⟩
  | [], _ :: _, _, h, _ => h.elim
  | .fin _ :: _, [], _, h, _ | .act _ :: _, [], _, h, _ => h.elim
  | .fin _ :: _, .act _ :: _, _, h, _ | .act _ :: _, .fin _ :: _, _, h, _ => h.elim

/-- What a closing by `x`, or none if the content is cut, can issue (B2.8.1). -/
def Closing (L : Layout) (A : List (Later Θ)) : Option Departure → List (Deed Θ) → Bool → Prop
  | none, ds, b => ds = [] ∧ b = false
  | some x, ds, b => Shuts L.id (L.due x A) L.unit.isSome ds b

theorem Closing.wraps {L : Layout} {A : List (Later Θ)} {x : Option Departure} {ds₁ ds₂ : List (Deed Θ)}
    {b : Bool} (h : Closing L A x ds₂ b) : Wraps L ds₁ A x (L.creates ++ ds₁ ++ ds₂) b := by
  cases x with
  | none => obtain ⟨rfl, rfl⟩ := h; rw [List.append_nil]; exact .cut
  | some x => exact .close h

theorem Closing.unwinds {L : Layout} {x : Option Departure} {ds : List (Deed Θ)} {b : Bool}
    (h : Closing L [] x ds b) : Unwinds [L] x ds b := by
  cases x with
  | none => obtain ⟨rfl, rfl⟩ := h; exact .cut
  | some x => cases b with
    | false => exact .stop h
    | true => rw [← List.append_nil ds]; exact .cons h .nil

/-- The requests of a scope or region (B2.2.1, B2.8.1): its unit, its content, then the closing of the exit. A
region registers nothing itself, so that its content is assumed to register nothing. -/
theorem scope_reads {L : Layout} {J : Nat} {r : Bool} {xs : List Nat} {p : Plan Θ X} {s : Option Nat}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hr : r = true → ∀ {s is R e}, Path s p is R e → R = [])
    (h : Path s (.scope (L.decl J r xs) p) is R e) :
    R = [] ∧ ((is = [] ∧ e = .cut) ∨ ∃ is₀ is₁ is₂ R₁ e₁, is = is₀ ++ is₁ ++ is₂ ∧
      Reads is₀ (L.creates : List (Deed Θ)) ∧ Path (some L.id) p is₁ R₁ e₁ ∧
      ∀ {A x}, SameAll A R₁ → e₁ = leaveBy J x →
        ∃ ds b, Closing L A x ds b ∧ Reads is₂ ds ∧ e = if b then leaveBy J x else .cut) := by
  have hpass : ∀ {s is R₁ e}, Path s p is R₁ e → (L.decl J r xs).passed R₁ = [] := by
    intro s is R₁ e hp
    unfold ScopeDecl.passed Layout.decl
    cases r with
    | true => rw [hr rfl hp]; rfl
    | false => rfl
  have hown : ∀ {s is R₁ e}, Path s p is R₁ e → (L.decl J r xs).owned R₁ = R₁ := by
    intro s is R₁ e hp
    unfold ScopeDecl.owned Layout.decl
    cases r with
    | true => rw [hr rfl hp]; rfl
    | false => rfl
  have hunit : (L.decl J r xs).unit.isSome = L.unit.isSome := by simp [Layout.decl]
  cases h with
  | cut => exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | @scopeCut _ _ _ is₁ R₁ hp =>
    refine ⟨hpass hp, .inr ⟨_, is₁, [], R₁, .cut, by simp, creates_reads L J r xs, hp,
      fun {A x} _ h₃ => ?_⟩⟩
    have : x = none := (leaveBy_inj (J := J) (x := none) h₃).symm
    subst this
    exact ⟨[], false, ⟨rfl, rfl⟩, .nil, rfl⟩
  | @scope _ _ _ is₁ is₂ R₁ w b hp hc =>
    refine ⟨hpass hp, .inr ⟨_, is₁, is₂, R₁, _, rfl, creates_reads L J r xs, hp, fun {A x} h₁ h₃ => ?_⟩⟩
    cases x with
    | none => cases w <;> cases h₃
    | some x =>
      have : w = x.way J := by
        have h₃ : leaveOf w = leaveOf (x.way J) := h₃
        revert h₃; cases w <;> cases x.way J <;> simp [leaveOf]
      subst this
      rw [hown hp, hunit] at hc
      obtain ⟨ds₂, h₄, h₅⟩ := closes_reads (due_same L J r xs x h₁) hc
      exact ⟨_, b, h₄, h₅, rfl⟩

/-- A construction that receives the completions at `J` (B2.6.1). -/
theorem block_reads {s : Option Nat} {J : Nat} {x : Option Nat} {p : Plan Θ X} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave} (h : Path s (.block J x p) is R e) :
    ∃ e', Path s p is R e' ∧ ((∃ w, e' = .transfer w ∧ w.target = J ∧ e = .normal) ∨
      (e = e' ∧ ∀ w, e' = .transfer w → w.target ≠ J)) := by
  cases h with
  | cut => exact ⟨.cut, .cut _ _, .inr ⟨rfl, by simp⟩⟩
  | block hp hn => exact ⟨e, hp, .inr ⟨rfl, hn⟩⟩
  | blockTarget hp ht => exact ⟨_, hp, .inl ⟨_, rfl, ht, rfl⟩⟩

/-- How the plan is left agrees with the outcome of the source (B1.2). -/
def Meets : Leave → Outcome → Prop
  | .cut, .cut => True
  | .normal, .fall _ => True
  | .transfer w, .go t => w = t.way
  | _, _ => False

theorem Meets.leave {e : Leave} {o : Outcome} (h : Meets e o) (hn : ∀ xs, o ≠ .fall xs) (J : Nat) :
    e = leaveBy J o.exit := by
  cases o with
  | cut => cases e <;> first | rfl | exact h.elim
  | fall xs => exact absurd rfl (hn xs)
  | go t => cases e with
    | transfer w => rw [show w = t.way from h]; rfl
    | _ => exact h.elim

theorem Outcome.after_exit (o : Outcome) (b : Bool) : (o.after b).exit = if b then o.exit else none := by
  cases b <;> cases o <;> rfl

theorem Outcome.after_leave (o : Outcome) (b : Bool) (J : Nat) :
    (if b then leaveBy J o.exit else .cut) = leaveBy J (o.after b).exit := by
  rw [Outcome.after_exit]; cases b <;> rfl

theorem Outcome.after_go {o : Outcome} {b : Bool} {t : Jump} (h : o.after b = .go t) : o = .go t := by
  cases b <;> cases o <;> simp [Outcome.after] at h ⊢; exact h

theorem Outcome.after_ne {o : Outcome} (hn : ∀ ys, o ≠ .fall ys) (b : Bool) : ∀ ys, o.after b ≠ .fall ys := by
  intro ys h
  cases b <;> cases o <;> simp [Outcome.after] at h
  exact hn _ rfl

theorem Jump.target_ne (t : Jump) (j : Nat) : t.way.target ≠ joinAt j ∧ t.way.target ≠ elseAt j := by
  unfold Jump.way breakAt continueAt joinAt elseAt; dsimp only; split <;> omega

/-- The normal completion of a construction with the target `J`, which no source transfer has. -/
theorem land_meets {J : Nat} {e e' : Leave} {o : Outcome} (hJ : ∀ t : Jump, t.way.target ≠ J)
    (he : e' = leaveBy J o.exit)
    (h : (∃ w, e' = .transfer w ∧ w.target = J ∧ e = .normal) ∨
      (e = e' ∧ ∀ w, e' = .transfer w → w.target ≠ J)) : Meets e o := by
  subst he
  cases o with
  | cut => rcases h with ⟨w, h, -⟩ | ⟨rfl, -⟩
           · cases h
           · trivial
  | fall xs => rcases h with ⟨w, -, -, rfl⟩ | ⟨-, h⟩
               · trivial
               · exact absurd rfl (h _ rfl)
  | go t => rcases h with ⟨w, h, h', -⟩ | ⟨rfl, -⟩
            · cases h; exact absurd h' (hJ t)
            · exact rfl

/-- What the elaboration of a construction gives (B1.5; B2.4–B2.8): each sequence of requests allowed by the plan is
that of an evaluation of the source, with the same registrations and the same outcome. -/
def Agrees (T : List (Nat × Bool)) (κ : Option (List Nat)) (Γ : List Nat) (c : Stmt Θ) (p : Plan Θ X)
    (xs : List Nat) : Prop :=
  (κ = none → xs = []) ∧ ∀ {s is R e}, Path s p is R e → ∃ ds A o, Does Γ c ds A o ∧ Reads is ds ∧
    SameAll A R ∧ (κ = none → A = []) ∧ Meets e o ∧ (∀ ys, o = .fall ys → ys = xs) ∧
    ∀ t, o = .go t → t.loop ∈ T.map (·.1)

theorem seq_exit {s : Option Nat} {p : Plan Θ X} {w : Way} {o : Option Opd} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave} (h : Path s (.seq p (.exit w o)) is R e) :
    (e ≠ .normal ∧ Path s p is R e) ∨ (Path s p is R .normal ∧ (e = .transfer w ∨ e = .cut)) := by
  cases h with
  | cut => exact .inl ⟨by simp, .cut _ _⟩
  | seqLeft he hp => exact .inl ⟨he, hp⟩
  | seqRight hp hq =>
    cases hq with
    | cut => exact .inr ⟨by simpa using hp, .inr rfl⟩
    | exit => exact .inr ⟨by simpa using hp, .inl rfl⟩

/-- A construction followed by its delivery to `J` (B2.6.1, last row; B2.6.2). -/
theorem Agrees.deliver {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ xs : List Nat} {c : Stmt Θ}
    {p : Plan Θ X} (h : Agrees T κ Γ c p xs) {J : Nat} {s : Option Nat} {o : Option Opd}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hp : Path s (.seq p (.exit (fallTo J) o)) is R e) : ∃ ds A o, Does Γ c ds A o ∧ Reads is ds ∧
      SameAll A R ∧ (κ = none → A = []) ∧ e = leaveBy J o.exit ∧ ∀ t, o = .go t → t.loop ∈ T.map (·.1) := by
  rcases seq_exit hp with ⟨he, hp⟩ | ⟨hp, he⟩
  · obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := h.2 hp
    refine ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅.leave (fun xs hx => ?_) J, h₆⟩
    subst hx; cases e <;> first | exact he rfl | exact h₅.elim
  · obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := h.2 hp
    cases o with
    | cut => exact h₅.elim
    | go t => exact h₅.elim
    | fall ys =>
      rcases he with rfl | rfl
      · exact ⟨ds, A, _, h₁, h₂, h₃, h₄, rfl, by simp⟩
      · exact ⟨ds, A, .cut, h₁.before, h₂, h₃, h₄, rfl, by simp⟩

theorem Agrees.quiet {T : List (Nat × Bool)} {Γ xs : List Nat} {c : Stmt Θ} {p : Plan Θ X}
    (h : Agrees T none Γ c p xs) {s : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)}
    {e : Leave} (hp : Path s p is R e) : R = [] := by
  obtain ⟨ds, A, o, -, -, h₃, h₄, -⟩ := h.2 hp
  exact (h₄ rfl ▸ h₃ : SameAll [] R).nil_left

/-- The operations of an evaluation in the region `i` (B1.5). -/
theorem evals_reads {s : Src Θ} {t : Plan Θ X × Option Opd × Nat} (ht : s.elab 1 = some t) {i : Nat}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (hp : Path (some i) t.1 is R e) :
    R = [] ∧ (∀ w, e ≠ .transfer w) ∧ ∃ os, Evals s os e.done ∧
      Reads is (os.map fun o => (.op i s o.1 o.2 : Deed Θ)) := by
  obtain ⟨os, h₁, h₂, h₃, h₄⟩ := s.elab_order 1 ht _ _ _ _ hp
  exact ⟨h₃, h₄, os, h₁, h₂.reads⟩

theorem evals_quiet {s : Src Θ} {t : Plan Θ X × Option Opd × Nat} (ht : s.elab 1 = some t)
    {i : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hp : Path i t.1 is R e) : R = [] := by
  obtain ⟨_, _, _, h, _⟩ := s.elab_order 1 ht _ _ _ _ hp; exact h

/-- An evaluation in its region (B2.3.1). -/
theorem evalIn_reads {L : Layout} {s : Src Θ} {Γ : List Nat} {t : Plan Θ X × Fate}
    (hs : s.scoped (L.slots ++ Γ)) (ht : evalIn L s = some t) {i : Option Nat} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave} (hp : Path i t.1 is R e) : R = [] ∧ ∃ ds o, Leaf Γ L s ds o ∧
      Reads is ds ∧ Meets e o ∧ (∀ ys, o = .fall ys → ys = []) ∧ ∀ t, o ≠ .go t := by
  simp only [evalIn, Option.map_eq_some_iff] at ht
  obtain ⟨u, hu, rfl⟩ := ht
  obtain ⟨e', hp', hl⟩ := block_reads hp
  have quiet : ∀ {i is R e}, Path i (.seq u.1 (.exit (fallTo (joinAt L.id)) u.2.1)) is R e → R = [] := by
    intro i is R e h
    rcases seq_exit h with ⟨-, h⟩ | ⟨h, -⟩ <;> exact evals_quiet hu h
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ := scope_reads (fun _ => quiet) hp'
  · refine ⟨rfl, [], .cut, ?_⟩
    rcases hl with ⟨w, h, -⟩ | ⟨rfl, -⟩
    · cases h
    · exact ⟨.cut, .nil, trivial, by simp, by simp⟩
  · refine ⟨rfl, ?_⟩
    have hR := quiet h₁; subst hR
    obtain ⟨d, os, h₃, h₄, h₅⟩ : ∃ d os, Evals s os d ∧
        Reads is₁ (os.map fun o => (.op L.id s o.1 o.2 : Deed Θ)) ∧
        e₁ = leaveBy (joinAt L.id) (if d then some .fall else none) := by
      rcases seq_exit h₁ with ⟨he, h⟩ | ⟨h, he⟩
      · obtain ⟨-, ht, os, h₃, h₄⟩ := evals_reads hu h
        cases e₁ with
        | cut => exact ⟨false, os, h₃, h₄, rfl⟩
        | normal => exact absurd rfl he
        | transfer w => exact absurd rfl (ht w)
      · obtain ⟨-, -, os, h₃, h₄⟩ := evals_reads hu h
        rcases he with rfl | rfl
        · exact ⟨true, os, h₃, h₄, rfl⟩
        · exact ⟨false, os, .before h₃, h₄, rfl⟩
    obtain ⟨ds, b, h₆, h₇, rfl⟩ := h₂ (A := []) trivial h₅
    refine ⟨_, _, .mk hs h₃ h₆.wraps, (h₀.append h₄).append h₇, ?_, by cases b <;> simp, by cases b <;> simp⟩
    refine land_meets (J := joinAt L.id) (e' := _) (fun t => (t.target_ne _).1) ?_ hl
    cases b <;> cases d <;> first | rfl | (cases h₆; contradiction)

/-- What follows the selection of a condition elaborated before `k` (B2.4.2–3): on the selected path `k` runs
inside the retained regions, which are closed after it by its exit; otherwise the plan completes normally, or
is left by the transfer that interrupts the condition. -/
def Goes (T : List (Nat × Bool)) (J : Nat) (xs₀ : List Nat) (k : Plan Θ X) (is : List (Item Θ X)) (e : Leave)
    (ds : List (Deed Θ)) : Choice → Prop
  | .no => Reads is ds ∧ e = .normal
  | .stop o => Reads is ds ∧ Meets e o ∧ (∀ ys, o ≠ .fall ys) ∧ ∀ t, o = .go t → t.loop ∈ T.map (·.1)
  | .yes xs H => xs = xs₀ ∧ ∃ is₁ s is₂ x is₃ ds₃ b, is = is₁ ++ is₂ ++ is₃ ∧ Reads is₁ ds ∧
      Path s k is₂ [] (leaveBy J x) ∧ Unwinds H x ds₃ b ∧ Reads is₃ ds₃ ∧ e = if b then leaveBy J x else .cut

/-- The continuations of a condition: they register nothing and are left by an exit of the source. -/
def Ends (J : Nat) (k : Plan Θ X) : Prop :=
  ∀ {s is R e}, Path s k is R e → R = [] ∧ ∃ x, e = leaveBy J x

def Follows (T : List (Nat × Bool)) (Γ : List Nat) (J : Nat) (c : Test Θ) (k p : Plan Θ X) : Prop :=
  ∀ {s is R e}, Path s p is R e → R = [] ∧ ∃ ds r, Tests Γ c ds r ∧ Goes T J c.binds k is e ds r

theorem Follows.ends {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {c : Test Θ} {k p : Plan Θ X}
    (h : Follows T Γ J c k p) : Ends J p := by
  intro s is R e hp
  obtain ⟨hR, ds, r, -, hg⟩ := h hp
  refine ⟨hR, ?_⟩
  cases r with
  | no => exact ⟨some .miss, hg.2⟩
  | stop o => exact ⟨_, hg.2.1.leave hg.2.2.1 J⟩
  | yes xs H =>
    obtain ⟨-, _, _, _, x, _, _, b, -, -, -, -, -, he⟩ := hg
    cases b with
    | true => exact ⟨x, he⟩
    | false => exact ⟨none, he⟩

theorem unwinds_nil (x : Option Departure) (J : Nat) :
    ∃ b, Unwinds ([] : List Layout) x ([] : List (Deed Θ)) b ∧
      leaveBy J x = if b then leaveBy J x else .cut := by
  cases x with
  | none => exact ⟨false, .cut, rfl⟩
  | some x => exact ⟨true, .nil, rfl⟩

theorem Unwinds.append {H : List Layout} {x : Option Departure} {ds' : List (Deed Θ)} {b : Bool} :
    ∀ {K : List Layout} {ds : List (Deed Θ)}, Unwinds K x ds true → Unwinds H x ds' b →
      Unwinds (K ++ H) x (ds ++ ds') b
  | _, _, .nil, h' => h'
  | _, _, .cons h₁ h₂, h' => by
    rw [List.append_assoc]; exact .cons h₁ (Unwinds.append h₂ h')

theorem Unwinds.short {H : List Layout} {x : Option Departure} : ∀ {K : List Layout} {ds : List (Deed Θ)},
    Unwinds K x ds false → Unwinds (K ++ H) x ds false
  | _, _, .cut => .cut
  | _, _, .cons h₁ h₂ => .cons h₁ (Unwinds.short h₂)
  | _, _, .stop h => .stop h

theorem unwinds_cut {H : List Layout} {ds : List (Deed Θ)} {b : Bool} (h : Unwinds H none ds b) :
    ds = [] ∧ b = false := by cases h; exact ⟨rfl, rfl⟩

/-- The selected path when nothing is retained. -/
theorem Goes.yes_nil {T : List (Nat × Bool)} {J : Nat} {k : Plan Θ X} {is₁ is₂ : List (Item Θ X)}
    {e : Leave} {ds : List (Deed Θ)} {s : Option Nat} (h : Reads is₁ ds) {R : List (Action Θ X)}
    (hk : Ends J k) (hp : Path s k is₂ R e) : R = [] ∧ Goes T J [] k (is₁ ++ is₂) e ds (.yes [] []) := by
  obtain ⟨rfl, x, rfl⟩ := hk hp
  obtain ⟨b, h₁, h₂⟩ := unwinds_nil (Θ := Θ) x J
  exact ⟨rfl, rfl, is₁, s, is₂, x, [], [], b, by simp, h, hp, h₁, .nil, h₂⟩

theorem Src.scoped_mono : (s : Src Θ) → {Γ Γ' : List Nat} → (∀ x ∈ Γ, x ∈ Γ') → s.scoped Γ → s.scoped Γ' := by
  intro s
  refine Src.rec (motive_1 := fun s => ∀ {Γ Γ' : List Nat}, (∀ x ∈ Γ, x ∈ Γ') → s.scoped Γ → s.scoped Γ')
    (motive_2 := fun a => ∀ {Γ Γ' : List Nat}, (∀ x ∈ Γ, x ∈ Γ') → a.scoped Γ → a.scoped Γ')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ s
  · intros; rfl
  · intro x Γ Γ' h hs; simp only [Src.scoped, decide_eq_true_eq] at hs ⊢; exact h _ hs
  · intro x _ Γ Γ' h hs; simp only [Src.scoped, decide_eq_true_eq] at hs ⊢; exact h _ hs
  · intro f sl a ih Γ Γ' h hs; exact ih h hs
  · intro f a ih Γ Γ' h hs; exact ih h hs
  · intro x _ _ _ a b c iha ihb ihc Γ Γ' h hs
    simp only [Src.scoped, Bool.and_eq_true] at hs ⊢
    have h' : ∀ y ∈ x :: Γ, y ∈ x :: Γ' := fun y hy => by
      rcases List.mem_cons.1 hy with rfl | hy
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (h _ hy)
    exact ⟨⟨iha h hs.1.1, ihb h' hs.1.2⟩, ihc h' hs.2⟩
  · intro a b c iha ihb ihc Γ Γ' h hs
    simp only [Src.scoped, Bool.and_eq_true] at hs ⊢
    exact ⟨⟨iha h hs.1.1, ihb h hs.1.2⟩, ihc h hs.2⟩
  · intro x a b iha ihb Γ Γ' h hs
    simp only [Src.scoped, Bool.and_eq_true] at hs ⊢
    refine ⟨iha h hs.1, ihb (fun y hy => ?_) hs.2⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (h _ hy)
  · intros; rfl
  · intro n s r ihs ihr Γ Γ' h hs
    simp only [Args.scoped, Bool.and_eq_true] at hs ⊢
    exact ⟨ihs h hs.1, ihr h hs.2⟩

/-! ## The conditions, from the constructions they contain -/

/-- A decision only (B2.4.2). -/
theorem test_follows {T : List (Nat × Bool)} {Γ xs : List Nat} {J : Nat} {c : Stmt Θ} {pc k : Plan Θ X}
    (hc : Agrees T none Γ c pc xs) (hk : Ends J k) :
    Follows T Γ J (.test c) k (.seq pc (.cond (.var res) k .skip)) := by
  intro s is R e hp
  cases hp with
  | cut => exact ⟨rfl, [], _, .cut, .nil, trivial, by simp, by simp⟩
  | seqLeft he hp =>
    obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := hc.2 hp
    cases h₄ rfl
    have hn : ∀ ys, o ≠ .fall ys := fun ys h => by
      subst h; cases e <;> first | exact he rfl | exact h₅.elim
    exact ⟨h₃.nil_left, ds, _, .testStop h₁ hn, h₂, h₅, hn, h₆⟩
  | seqRight hp hq =>
    obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := hc.2 hp
    cases h₄ rfl; cases h₃.nil_left
    cases o with
    | cut => exact h₅.elim
    | go t => exact h₅.elim
    | fall ys =>
      cases hq with
      | cut => exact ⟨rfl, ds, _, .testStop h₁.before (by simp), by simpa using h₂, trivial, by simp, by simp⟩
      | condTrue hq =>
        obtain ⟨rfl, hg⟩ := Goes.yes_nil (T := T) h₂ hk hq
        exact ⟨rfl, ds, _, .testYes h₁, hg⟩
      | condFalse hq => cases hq with
        | cut => exact ⟨rfl, ds, _, .testStop h₁.before (by simp), by simpa using h₂, trivial, by simp, by simp⟩
        | skip => exact ⟨rfl, ds, _, .testNo h₁, by simpa using h₂, rfl⟩

/-- A tested value in a retained region (B2.4.3). -/
theorem held_follows {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {L : Layout} {s : Src Θ}
    {t : Plan Θ X × Option Opd × Nat} {o : Opd} {k : Plan Θ X} (hs : s.scoped (L.slots ++ Γ))
    (ht : s.elab 1 = some t) (hk : Ends J k) :
    Follows T Γ J (.held L s) k (.scope (L.decl J true s.bound) (.seq t.1 (.cond o k .skip))) := by
  have quiet : ∀ {i is R e}, Path i (.seq t.1 (.cond o k .skip)) is R e → R = [] := by
    intro i is R e h
    cases h with
    | cut => rfl
    | seqLeft _ h => exact evals_quiet ht h
    | seqRight h h' =>
      cases evals_quiet ht h
      cases h' with
      | cut => rfl
      | condTrue h => rw [(hk h).1]; rfl
      | condFalse h => cases h <;> rfl
  intro i is R e hp
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ := scope_reads (fun _ => quiet) hp
  · exact ⟨rfl, [], _, .cut, .nil, trivial, by simp, by simp⟩
  refine ⟨rfl, ?_⟩
  have hA : SameAll ([] : List (Later Θ)) R₁ := by rw [quiet h₁]; trivial
  have stop : ∀ {os}, Evals s os false → Reads is₁ (os.map fun o => (.op L.id s o.1 o.2 : Deed Θ)) →
      e₁ = .cut → ∃ ds r, Tests Γ (.held L s) ds r ∧
        Goes T J (Test.held L s).binds k (is₀ ++ is₁ ++ is₂) e ds r := by
    rintro os h₃ h₄ rfl
    obtain ⟨ds, b, h₅, h₆, rfl⟩ := h₂ (x := none) hA rfl
    obtain ⟨rfl, rfl⟩ := h₅
    exact ⟨_, _, .heldStop hs h₃, by simpa using (h₀.append h₄).append h₆, trivial, by simp, by simp⟩
  cases h₁ with
  | cut => exact stop (.cut _) .nil rfl
  | seqLeft he h =>
    obtain ⟨-, hw, os, h₃, h₄⟩ := evals_reads ht h
    cases e₁ with
    | cut => exact stop h₃ h₄ rfl
    | normal => exact absurd rfl he
    | transfer w => exact absurd rfl (hw w)
  | @seqRight _ _ _ i₁ i₂ _ _ _ h h' =>
    obtain ⟨-, -, os, h₃, h₄⟩ := evals_reads ht h
    cases h' with
    | cut => exact stop h₃.weaken (by simpa using h₄) rfl
    | condTrue h' =>
      obtain ⟨rfl, x, rfl⟩ := hk h'
      obtain ⟨ds, b, h₅, h₆, rfl⟩ := h₂ (x := x) hA rfl
      exact ⟨_, _, .heldYes hs h₃, rfl, is₀ ++ i₁, _, i₂, x, is₂, ds, b, by simp, h₀.append h₄, h',
        h₅.unwinds, h₆, rfl⟩
    | condFalse h' => cases h' with
      | cut => exact stop h₃.weaken (by simpa using h₄) rfl
      | skip =>
        obtain ⟨ds, b, h₅, h₆, rfl⟩ := h₂ (x := some .miss) hA rfl
        refine ⟨_, _, .heldNo hs h₃ h₅.wraps, ?_⟩
        have hr := (h₀.append h₄).append h₆
        cases b with
        | true => exact ⟨by simpa using hr, rfl⟩
        | false => exact ⟨by simpa using hr, trivial, by simp, by simp⟩

/-- The scope of an established binding, before `k` (B2.4.3). -/
theorem intro_follows {T : List (Nat × Bool)} {J y : Nat} {L : Layout} {pc k : Plan Θ X} {o : Opd}
    {i : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (hk : Ends J k)
    (hq : ∀ {s is R e}, Path s pc is R e → R = [])
    (hp : Path i (.scope (L.decl J false [y]) (.seq pc (.seq (.intro (nameVar y) o) k))) is R e) :
    R = [] ∧ ((is = [] ∧ e = .cut) ∨ ∃ is₀ i₁ i₂, is = is₀ ++ i₁ ++ i₂ ∧ Reads is₀ (L.creates : List (Deed Θ)) ∧
      ((∃ e₁, Path (some L.id) pc i₁ [] e₁ ∧ e₁ ≠ .normal ∧ ∀ {x}, e₁ = leaveBy J x →
          ∃ ds b, Closing L [] x ds b ∧ Reads i₂ ds ∧ e = if b then leaveBy J x else .cut) ∨
        (Path (some L.id) pc i₁ [] .normal ∧ ((i₂ = [] ∧ e = .cut) ∨
          ∀ {ds₀}, Reads (is₀ ++ i₁) ds₀ →
            Goes T J (y :: L.slots) k is e ds₀ (.yes (y :: L.slots) [L]))))) := by
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ :=
    scope_reads (r := false) (by simp) hp
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  refine ⟨rfl, .inr ?_⟩
  have tail : ∀ {s is R e}, Path s (.seq (.intro (nameVar y) o) k) is R e →
      (is = [] ∧ R = [] ∧ e = .cut) ∨ Path s k is R e := by
    intro s is R e h
    cases h with
    | cut => exact .inl ⟨rfl, rfl, rfl⟩
    | seqLeft he h => cases h with
      | cut => exact .inl ⟨rfl, rfl, rfl⟩
      | intro => exact absurd rfl he
    | seqRight h h' => cases h; exact .inr (by simpa using h')
  cases h₁ with
  | cut => exact ⟨is₀, [], is₂, by simp, h₀, .inl ⟨.cut, .cut _ _, by simp, fun hx => h₂ trivial hx⟩⟩
  | seqLeft he h =>
    cases hq h
    exact ⟨is₀, is₁, is₂, rfl, h₀, .inl ⟨_, h, he, fun hx => h₂ trivial hx⟩⟩
  | @seqRight _ _ _ i₁ i₂ _ _ _ h h' =>
    cases hq h
    rcases tail h' with ⟨rfl, rfl, rfl⟩ | h'
    · obtain ⟨ds, b, ⟨rfl, rfl⟩, h₄, rfl⟩ := h₂ (A := []) (x := none) trivial rfl
      have : is₂ = [] := by simpa [Reads] using h₄
      subst this
      exact ⟨is₀, i₁, [], by simp, h₀, .inr ⟨h, .inl ⟨rfl, rfl⟩⟩⟩
    · obtain ⟨rfl, x, rfl⟩ := hk h'
      obtain ⟨ds, b, h₅, h₆, rfl⟩ := h₂ (A := []) (x := x) trivial rfl
      exact ⟨is₀, i₁, i₂ ++ is₂, by simp, h₀, .inr ⟨h, .inr fun hr => ⟨rfl, is₀ ++ i₁, _, i₂, x, is₂, ds, b,
        by simp, hr, h', h₅.unwinds, h₆, rfl⟩⟩⟩

/-- A binding of the selected path (B2.4.3). -/
theorem bind_follows {T : List (Nat × Bool)} {Γ xs : List Nat} {J y : Nat} {L : Layout} {c : Stmt Θ}
    {pc k : Plan Θ X} (hc : Agrees T none (L.slots ++ Γ) c pc xs) (hk : Ends J k) :
    Follows T Γ J (.bind L y c) k
      (.scope (L.decl J false [y]) (.seq pc (.seq (.intro (nameVar y) (.var res)) k))) := by
  intro i is R e hp
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, i₁, i₂, rfl, h₀, h⟩⟩ := intro_follows (T := T) hk hc.quiet hp
  · exact ⟨rfl, [], _, .cut, .nil, trivial, by simp, by simp⟩
  refine ⟨rfl, ?_⟩
  rcases h with ⟨e₁, h, he, h₂⟩ | ⟨h, h₂⟩
  · obtain ⟨ds, A, o, h₁, h₃, -, h₄, h₅, -, h₆⟩ := hc.2 h
    cases h₄ rfl
    have hn : ∀ ys, o ≠ .fall ys := fun ys h => by
      subst h; cases e₁ <;> first | exact he rfl | exact h₅.elim
    obtain ⟨ds', b, h₇, h₈, rfl⟩ := h₂ (h₅.leave hn J)
    refine ⟨_, _, .bindStop h₁ hn h₇.wraps, (h₀.append h₃).append h₈, ?_, Outcome.after_ne hn _, fun t ht => h₆ t (Outcome.after_go ht)⟩
    cases b <;> cases o <;> first | trivial | exact rfl | exact absurd rfl (hn _)
  · obtain ⟨ds, A, o, h₁, h₃, -, h₄, h₅, -, -⟩ := hc.2 h
    cases h₄ rfl
    cases o with
    | cut => exact h₅.elim
    | go t => exact h₅.elim
    | fall ys =>
      rcases h₂ with ⟨rfl, rfl⟩ | h₂
      · exact ⟨_, _, .before (.bind h₁), by simpa using h₀.append h₃, trivial, by simp, by simp⟩
      · exact ⟨_, _, .bind h₁, h₂ (h₀.append h₃)⟩

/-- `&&` (B2.4.2). -/
theorem and_follows {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {a b : Test Θ} {k pa pb : Plan Θ X}
    (hb : Follows T (a.binds ++ Γ) J b k pb) (ha : Follows T Γ J a pb pa) :
    Follows T Γ J (.and a b) k pa := by
  intro s is R e hp
  obtain ⟨rfl, ds, r, h₁, hg⟩ := ha hp
  refine ⟨rfl, ?_⟩
  cases r with
  | no => exact ⟨ds, _, .andNo h₁, hg⟩
  | stop o => exact ⟨ds, _, .andStop h₁, hg⟩
  | yes xs H =>
    obtain ⟨rfl, i₁, s', i₂, x, i₃, d₃, d, rfl, h₂, h₃, h₄, h₅, rfl⟩ := hg
    obtain ⟨-, ds', r', h₆, hg⟩ := hb h₃
    cases r' with
    | no =>
      obtain ⟨h₇, h₈⟩ := hg
      have : x = some .miss := leaveBy_inj (J := J) (y := some .miss) h₈
      subst this
      refine ⟨_, _, .andMiss h₁ h₆ h₄, ?_⟩
      cases d with
      | true => exact ⟨(h₂.append h₇).append h₅, rfl⟩
      | false => exact ⟨(h₂.append h₇).append h₅, trivial, by simp, by simp⟩
    | stop o =>
      obtain ⟨h₇, h₈, hn, h₉⟩ := hg
      have : x = o.exit := leaveBy_inj (h₈.leave hn J)
      subst this
      refine ⟨_, _, .andOut h₁ h₆ h₄, (h₂.append h₇).append h₅, ?_, Outcome.after_ne hn _, fun t ht => h₉ t (Outcome.after_go ht)⟩
      cases d <;> cases o <;> first | trivial | exact rfl | exact absurd rfl (hn _)
    | yes ys K =>
      obtain ⟨rfl, j₁, s'', j₂, y, j₃, d₄, d', rfl, h₇, h₈, h₉, h₁₀, he⟩ := hg
      refine ⟨_, _, .and h₁ h₆, rfl, i₁ ++ j₁, s'', j₂, y, j₃ ++ i₃, d₄ ++ d₃, d, by simp, h₂.append h₇, h₈,
        ?_, h₁₀.append h₅, ?_⟩
      · cases d' with
        | true => have : x = y := leaveBy_inj he
                  subst this; exact h₉.append h₄
        | false =>
          have : x = none := leaveBy_inj (J := J) (y := none) he
          subst this
          obtain ⟨rfl, rfl⟩ := unwinds_cut h₄
          rw [List.append_nil]; exact h₉.short
      · cases d with
        | false => rfl
        | true => cases d' with
          | true => exact he
          | false =>
            have : x = none := leaveBy_inj (J := J) (y := none) he
            subst this; exact absurd (unwinds_cut h₄).2 (by simp)

theorem exit_ends (J : Nat) (o : Option Opd) : Ends J (.exit (fallTo J) o : Plan Θ X) := by
  intro s is R e h
  cases h with
  | cut => exact ⟨rfl, none, rfl⟩
  | exit => exact ⟨rfl, some .fall, rfl⟩

/-- An operand of a disjunction, elaborated before the transfer to its end (B2.4.2). -/
theorem side_reads {T : List (Nat × Bool)} {Γ : List Nat} {j : Nat} {a : Test Θ} {o : Option Opd}
    {pa : Plan Θ X} (ha : Follows T Γ (joinAt j) a (.exit (fallTo (joinAt j)) o) pa) {s : Option Nat}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (hp : Path s pa is R e) :
    R = [] ∧ ∃ ds, Reads is ds ∧ ((e = .normal ∧ Tests Γ a ds .no) ∨
      (∃ o, Meets e o ∧ (∀ ys, o ≠ .fall ys) ∧ (∀ t, o = .go t → t.loop ∈ T.map (·.1)) ∧ Tests Γ a ds (.stop o)) ∨
      ∃ ds₁ H ds₂ d, ds = ds₁ ++ ds₂ ∧ Tests Γ a ds₁ (.yes a.binds H) ∧ Unwinds H (some .fall) ds₂ d ∧
        e = if d then .transfer (fallTo (joinAt j)) else .cut) := by
  obtain ⟨rfl, ds, r, h₁, hg⟩ := ha hp
  refine ⟨rfl, ?_⟩
  cases r with
  | no => exact ⟨ds, hg.1, .inl ⟨hg.2, h₁⟩⟩
  | stop o => exact ⟨ds, hg.1, .inr (.inl ⟨o, hg.2.1, hg.2.2.1, hg.2.2.2, h₁⟩)⟩
  | yes xs H =>
    obtain ⟨rfl, i₁, s', i₂, x, i₃, d₃, d, rfl, h₂, h₃, h₄, h₅, rfl⟩ := hg
    have hx : i₂ = [] ∧ (x = none ∨ x = some .fall) := by
      generalize he : leaveBy (joinAt j) x = e at h₃
      cases h₃ with
      | cut => exact ⟨rfl, .inl (leaveBy_inj (J := joinAt j) (y := none) he)⟩
      | exit => exact ⟨rfl, .inr (leaveBy_inj (J := joinAt j) (y := some .fall) he)⟩
    obtain ⟨rfl, rfl | rfl⟩ := hx
    · obtain ⟨rfl, rfl⟩ := unwinds_cut h₄
      exact ⟨_, by simpa using h₂.append h₅, .inr (.inl ⟨.cut, trivial, by simp, by simp, .before (by simpa using h₁)⟩)⟩
    · exact ⟨_, by simpa using h₂.append h₅, .inr (.inr ⟨ds, H, d₃, d, rfl, h₁, h₄, rfl⟩)⟩

/-- A disjunction (B2.4.2): it completes normally when one operand is true, and is left towards its other end when
both are false. -/
theorem either_reads {T : List (Nat × Bool)} {Γ : List Nat} {j : Nat} {a b : Test Θ} {o₁ o₂ : Option Opd}
    {pa pb : Plan Θ X} {x : Option Nat} {z : Option (Nat × Nat)}
    (hz : ∀ y ∈ z, y.1 ∈ a.binds ∧ y.2 ∈ b.binds)
    (ha : Follows T Γ (joinAt j) a (.exit (fallTo (joinAt j)) o₁) pa)
    (hb : Follows T Γ (joinAt j) b (.exit (fallTo (joinAt j)) o₂) pb) {s : Option Nat}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hp : Path s (.block (joinAt j) x (.seq pa (.seq pb (.exit (fallTo (elseAt j)) none)))) is R e) :
    R = [] ∧ ∃ ds, Reads is ds ∧ ((e = .normal ∧ Either Γ z a b ds (.yes [] [])) ∨
      (e = .transfer (fallTo (elseAt j)) ∧ Either Γ z a b ds .no) ∨
      ∃ o, Meets e o ∧ (∀ ys, o ≠ .fall ys) ∧ (∀ t, o = .go t → t.loop ∈ T.map (·.1)) ∧
        Either Γ z a b ds (.stop o)) := by
  obtain ⟨e', hp', hl⟩ := block_reads hp
  clear hp
  -- an interruption is not captured
  have stop : ∀ {o e'}, Meets e' o → (∀ ys, o ≠ .fall ys) →
      ((∃ w, e' = .transfer w ∧ w.target = joinAt j ∧ e = .normal) ∨
        (e = e' ∧ ∀ w, e' = .transfer w → w.target ≠ joinAt j)) → Meets e o := by
    intro o e' h hn hl
    exact land_meets (fun t => (t.target_ne j).1) (h.leave hn (joinAt j)) hl
  have yes : ∀ {d : Bool}, e' = (if d then .transfer (fallTo (joinAt j)) else .cut) →
      if d = true then e = .normal else e = .cut := by
    rintro d rfl
    cases d with
    | true => rcases hl with ⟨_, _, _, h⟩ | ⟨-, h⟩
              · exact h
              · exact absurd rfl (h _ rfl)
    | false => rcases hl with ⟨_, h, _⟩ | ⟨h, -⟩
               · cases h
               · exact h
  have cut : e' = .cut → e = .cut := fun h => by
    rcases hl with ⟨_, h', _⟩ | ⟨h', -⟩
    · rw [h] at h'; cases h'
    · rw [h', h]
  cases hp' with
  | cut => exact ⟨rfl, [], .nil, .inr (.inr ⟨.cut, by rw [cut rfl]; trivial, by simp, by simp, .stop .cut⟩)⟩
  | seqLeft he hp =>
    obtain ⟨hR, ds, h₁, ⟨h, -⟩ | ⟨o, h₂, hn, ht, h₃⟩ | ⟨ds₁, H, ds₂, d, rfl, h₂, h₃, h₄⟩⟩ := side_reads ha hp
    · exact absurd h he
    · exact ⟨hR, ds, h₁, .inr (.inr ⟨o, stop h₂ hn hl, hn, ht, .stop h₃⟩)⟩
    · have hy := yes h₄
      have := Either.left (z := z) (b := b) h₂ (fun y hy => (hz y hy).1) h₃
      cases d with
      | true => exact ⟨hR, _, h₁, .inl ⟨hy, this⟩⟩
      | false => exact ⟨hR, _, h₁, .inr (.inr ⟨.cut, by rw [show e = .cut from hy]; trivial, by simp, by simp, this⟩)⟩
  | seqRight hp hq =>
    obtain ⟨rfl, ds, h₁, ⟨-, h₂⟩ | ⟨o, h₂, hn, -, -⟩ | ⟨_, _, _, d, -, -, -, h₄⟩⟩ := side_reads ha hp
    · rcases seq_exit hq with ⟨he, hq⟩ | ⟨hq, he⟩
      · obtain ⟨rfl, ds', h₃, ⟨h, -⟩ | ⟨o, h₄, hn, ht, h₅⟩ | ⟨ds₁, H, ds₂, d, rfl, h₄, h₅, h₆⟩⟩ := side_reads hb hq
        · exact absurd h he
        · exact ⟨rfl, _, h₁.append h₃, .inr (.inr ⟨o, stop h₄ hn hl, hn, ht, .rightStop h₂ h₅⟩)⟩
        · have hy := yes h₆
          have := Either.right (z := z) h₂ h₄ (fun y hy => (hz y hy).2) h₅
          rw [List.append_assoc] at this
          cases d with
          | true => exact ⟨rfl, _, h₁.append h₃, .inl ⟨hy, this⟩⟩
          | false => exact ⟨rfl, _, h₁.append h₃,
              .inr (.inr ⟨.cut, by rw [show e = .cut from hy]; trivial, by simp, by simp, this⟩)⟩
      · obtain ⟨rfl, ds', h₃, ⟨-, h₄⟩ | ⟨o, h₄, hn, -, -⟩ | ⟨_, _, _, d, -, -, -, h₄⟩⟩ := side_reads hb hq
        · rcases he with rfl | rfl
          · refine ⟨rfl, _, h₁.append h₃, .inr (.inl ⟨?_, .neither h₂ h₄⟩)⟩
            rcases hl with ⟨w, h, h', -⟩ | ⟨h, -⟩
            · cases h; simp [fallTo, joinAt, elseAt] at h'
            · exact h
          · exact ⟨rfl, _, h₁.append h₃, .inr (.inr ⟨.cut, by rw [cut rfl]; trivial, by simp, by simp,
              .before (.neither h₂ h₄)⟩)⟩
        · cases o <;> first | exact h₄.elim | exact absurd rfl (hn _)
        · cases d <;> cases h₄
    · cases o <;> first | exact h₂.elim | exact absurd rfl (hn _)
    · cases d <;> cases h₄

/-- What is around the end of a disjunction whose operands are both false (B2.4.2). -/
theorem else_lands {j : Nat} {J : Nat} (hJ : J ≠ elseAt j) {e e' : Leave}
    (hl : (∃ w, e' = .transfer w ∧ w.target = elseAt j ∧ e = .normal) ∨
      (e = e' ∧ ∀ w, e' = .transfer w → w.target ≠ elseAt j)) :
    (∀ o, Meets e' o → (∀ ys, o ≠ .fall ys) → Meets e o) ∧ (∀ x, e' = leaveBy J x → e = leaveBy J x) ∧
      (e' = .transfer (fallTo (elseAt j)) → e = .normal) := by
  refine ⟨fun o h hn => ?_, fun x h => ?_, fun h => ?_⟩
  · cases o with
    | fall ys => exact absurd rfl (hn _)
    | cut => cases e' <;> first | exact h.elim | skip
             rcases hl with ⟨w, h, -⟩ | ⟨rfl, -⟩
             · cases h
             · trivial
    | go t =>
      cases e' <;> first | exact h.elim | skip
      cases (h : _ = t.way)
      rcases hl with ⟨w, h, h', -⟩ | ⟨rfl, -⟩
      · cases h; exact absurd h' (t.target_ne j).2
      · exact rfl
  · subst h
    rcases hl with ⟨w, h, h', -⟩ | ⟨h, -⟩
    · cases x with
      | none => cases h
      | some x => cases x <;> cases h
                  · exact absurd h' hJ
                  · exact absurd h' (Jump.target_ne _ j).2
    · exact h
  · subst h
    rcases hl with ⟨w, h, h', h⟩ | ⟨-, h⟩
    · exact h
    · exact absurd rfl (h _ rfl)

/-- `||` without a common binding (B2.4.2). -/
theorem or_follows {T : List (Nat × Bool)} {Γ : List Nat} {j J : Nat} {a b : Test Θ} {o₁ o₂ : Option Opd}
    {k pa pb : Plan Θ X} (hJ : ∀ j, J ≠ elseAt j)
    (ha : Follows T Γ (joinAt j) a (.exit (fallTo (joinAt j)) o₁) pa)
    (hb : Follows T Γ (joinAt j) b (.exit (fallTo (joinAt j)) o₂) pb) (hk : Ends J k) :
    Follows T Γ J (.or j a b) k (.block (elseAt j) none (.seq (.block (joinAt j) none
      (.seq pa (.seq pb (.exit (fallTo (elseAt j)) none)))) k)) := by
  intro s is R e hp
  obtain ⟨e', hp', hl⟩ := block_reads hp
  clear hp
  obtain ⟨l₁, l₂, l₃⟩ := else_lands (hJ j) hl
  cases hp' with
  | cut => exact ⟨rfl, [], _, .cut, .nil, l₁ .cut trivial (by simp), by simp, by simp⟩
  | seqLeft he hp =>
    obtain ⟨rfl, ds, h₁, ⟨h, -⟩ | ⟨h, h₂⟩ | ⟨o, h₂, hn, ht, h₃⟩⟩ := either_reads (z := none) (by simp) ha hb hp
    · exact absurd h he
    · exact ⟨rfl, ds, _, .or h₂, h₁, l₃ h⟩
    · exact ⟨rfl, ds, _, .or h₃, h₁, l₁ o h₂ hn, hn, ht⟩
  | seqRight hp hq =>
    obtain ⟨rfl, ds, h₁, ⟨-, h₂⟩ | ⟨h, -⟩ | ⟨o, h₂, hn, -, -⟩⟩ := either_reads (z := none) (by simp) ha hb hp
    · obtain ⟨rfl, x, rfl⟩ := hk hq
      rw [l₂ x rfl]
      exact ⟨rfl, ds, _, .or h₂, (Goes.yes_nil h₁ hk hq).2⟩
    · cases h
    · cases o <;> first | exact h₂.elim | exact absurd rfl (hn _)

/-- `||` with a common binding (B2.4.2). -/
theorem orBind_follows {T : List (Nat × Bool)} {Γ : List Nat} {j J y x₁ x₂ : Nat} {L : Layout} {a b : Test Θ}
    {o₁ o₂ : Option Opd} {k pa pb : Plan Θ X} (hJ : ∀ j, J ≠ elseAt j) (hz : x₁ ∈ a.binds ∧ x₂ ∈ b.binds)
    (ha : Follows T Γ (joinAt j) a (.exit (fallTo (joinAt j)) o₁) pa)
    (hb : Follows T Γ (joinAt j) b (.exit (fallTo (joinAt j)) o₂) pb) (hk : Ends J k) :
    Follows T Γ J (.orBind j L y x₁ x₂ a b) k (.block (elseAt j) none (.seq (.block (joinAt j) (some res)
      (.seq pa (.seq pb (.exit (fallTo (elseAt j)) none))))
      (.scope (L.decl J false [y]) (.seq (.intro (nameVar y) (.var res)) k)))) := by
  have hz : ∀ y ∈ some (x₁, x₂), y.1 ∈ a.binds ∧ y.2 ∈ b.binds := by simpa using hz
  intro s is R e hp
  obtain ⟨e', hp', hl⟩ := block_reads hp
  clear hp
  obtain ⟨l₁, l₂, l₃⟩ := else_lands (hJ j) hl
  cases hp' with
  | cut => exact ⟨rfl, [], _, .cut, .nil, l₁ .cut trivial (by simp), by simp, by simp⟩
  | seqLeft he hp =>
    obtain ⟨rfl, ds, h₁, ⟨h, -⟩ | ⟨h, h₂⟩ | ⟨o, h₂, hn, ht, h₃⟩⟩ := either_reads hz ha hb hp
    · exact absurd h he
    · exact ⟨rfl, ds, _, .orNo h₂, h₁, l₃ h⟩
    · exact ⟨rfl, ds, _, .orStop h₃, h₁, l₁ o h₂ hn, hn, ht⟩
  | seqRight hp hq =>
    obtain ⟨rfl, ds, h₁, ⟨-, h₂⟩ | ⟨h, -⟩ | ⟨o, h₂, hn, -, -⟩⟩ := either_reads hz ha hb hp
    · have tail : ∀ {s is R e}, Path s (.seq (.intro (nameVar y) (.var res)) k) is R e →
          (is = [] ∧ R = [] ∧ e = .cut) ∨ Path s k is R e := by
        intro s is R e h
        cases h with
        | cut => exact .inl ⟨rfl, rfl, rfl⟩
        | seqLeft he h => cases h with
          | cut => exact .inl ⟨rfl, rfl, rfl⟩
          | intro => exact absurd rfl he
        | seqRight h h' => cases h; exact .inr (by simpa using h')
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, i₁, i₂, R₁, e₁, rfl, h₀, h₃, h₄⟩⟩ :=
        scope_reads (r := false) (by simp) hq
      · exact ⟨rfl, ds, _, .orStop (.before h₂), by simpa using h₁, l₁ .cut trivial (by simp), by simp, by simp⟩
      · rcases tail h₃ with ⟨rfl, rfl, rfl⟩ | h₃
        · obtain ⟨ds', b, ⟨rfl, rfl⟩, h₅, rfl⟩ := h₄ (A := []) (x := none) trivial rfl
          exact ⟨rfl, _, _, .before (.orYes h₂), by simpa using h₁.append (h₀.append h₅),
            l₁ .cut trivial (by simp), by simp, by simp⟩
        · obtain ⟨rfl, x, rfl⟩ := hk h₃
          obtain ⟨ds', b, h₅, h₆, rfl⟩ := h₄ (A := []) (x := x) trivial rfl
          refine ⟨rfl, _, _, .orYes h₂, rfl, _ ++ is₀, _, i₁, x, i₂, ds', b, by simp, h₁.append h₀, h₃,
            h₅.unwinds, h₆, ?_⟩
          cases b with
          | true => exact l₂ x rfl
          | false => exact l₂ none rfl
    · cases h
    · cases o <;> first | exact h₂.elim | exact absurd rfl (hn _)

/-! ## The constructions that contain a condition -/

theorem deliver_ends {T : List (Nat × Bool)} {Γ xs : List Nat} {c : Stmt Θ} {p : Plan Θ X}
    (h : Agrees T none Γ c p xs) (J : Nat) (o : Option Opd) : Ends J (.seq p (.exit (fallTo J) o)) := by
  intro s is R e hp
  obtain ⟨ds, A, o, -, -, h₃, h₄, h₅, -⟩ := h.deliver hp
  cases h₄ rfl
  exact ⟨h₃.nil_left, _, h₅⟩

/-- A selected body, inside the regions that its condition retains, before what the other path runs (B2.4.2–3). -/
theorem select_reads {T : List (Nat × Bool)} {Γ xs : List Nat} {J : Nat} {c : Test Θ} {a : Stmt Θ}
    {pc pa : Plan Θ X} {oa : Option Opd} (ha : Agrees T none (c.binds ++ Γ) a pa xs)
    (hc : Follows T Γ J c (.seq pa (.exit (fallTo J) oa)) pc) {s : Option Nat} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave} (hp : Path s pc is R e) : R = [] ∧ ∃ ds, Reads is ds ∧
      ((e = .normal ∧ Tests Γ c ds .no) ∨
        (∃ o, e = leaveBy J o.exit ∧ (∀ ys, o ≠ .fall ys) ∧ (∀ t, o = .go t → t.loop ∈ T.map (·.1)) ∧
          Tests Γ c ds (.stop o)) ∨
        ∃ ds₁ H ds₂ ds₃ o d, ds = ds₁ ++ ds₂ ++ ds₃ ∧ Tests Γ c ds₁ (.yes c.binds H) ∧
          Does (c.binds ++ Γ) a ds₂ [] o ∧ Unwinds H o.exit ds₃ d ∧ e = leaveBy J (o.after d).exit ∧
          ∀ t, o = .go t → t.loop ∈ T.map (·.1)) := by
  obtain ⟨rfl, ds, r, h₁, hg⟩ := hc hp
  refine ⟨rfl, ?_⟩
  cases r with
  | no => exact ⟨ds, hg.1, .inl ⟨hg.2, h₁⟩⟩
  | stop o => exact ⟨ds, hg.1, .inr (.inl ⟨o, hg.2.1.leave hg.2.2.1 J, hg.2.2.1, hg.2.2.2, h₁⟩)⟩
  | yes xs H =>
    obtain ⟨rfl, i₁, s', i₂, x, i₃, d₃, d, rfl, h₂, h₃, h₄, h₅, rfl⟩ := hg
    obtain ⟨ds', A, o, h₆, h₇, -, h₈, h₉, ht⟩ := ha.deliver h₃
    cases h₈ rfl
    cases leaveBy_inj h₉
    exact ⟨_, (h₂.append h₇).append h₅, .inr (.inr ⟨ds, H, ds', d₃, o, d, rfl, h₁, h₆, h₄,
      Outcome.after_leave o d J, ht⟩)⟩

theorem leaveBy_normal {J : Nat} {o : Outcome} : leaveBy J o.exit ≠ .normal := by
  cases o <;> simp [leaveBy, leaveOf, Outcome.exit, Departure.way]

/-- `if` (B2.4.2–3). -/
theorem ite_agrees {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ xs ys : List Nat} {j : Nat}
    {c : Test Θ} {a b : Stmt Θ} {pc pa pb : Plan Θ X} {oa ob : Option Opd} {x : Option Nat}
    (ha : Agrees T none (c.binds ++ Γ) a pa xs) (hb : Agrees T none Γ b pb ys)
    (hc : Follows T Γ (joinAt j) c (.seq pa (.exit (fallTo (joinAt j)) oa)) pc) :
    Agrees T κ Γ (.ite j c a b)
      (.block (joinAt j) x (.seq pc (.seq pb (.exit (fallTo (joinAt j)) ob)))) [] := by
  refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
  obtain ⟨e', hp', hl⟩ := block_reads hp
  clear hp
  have land : ∀ {o : Outcome}, e' = leaveBy (joinAt j) o.exit → Meets e o :=
    fun h => land_meets (fun t => (t.target_ne j).1) h hl
  cases hp' with
  | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, land rfl, by simp, by simp⟩
  | seqLeft he hp =>
    obtain ⟨rfl, ds, h₁, ⟨h, -⟩ | ⟨o, h₂, hn, ht, h₃⟩ | ⟨ds₁, H, ds₂, ds₃, o, d, rfl, h₂, h₃, h₄, h₅, ht⟩⟩ :=
      select_reads ha hc hp
    · exact absurd h he
    · exact ⟨ds, [], o, .iteStop h₃, h₁, trivial, by simp, land h₂, fun _ h => absurd h (hn _), ht⟩
    · refine ⟨_, [], _, .iteYes h₂ h₃ h₄, h₁, trivial, by simp, land h₅, ?_, fun t h => ht t (Outcome.after_go h)⟩
      intro ys h; cases d <;> cases o <;> simp [Outcome.after] at h; exact h
  | seqRight hp hq =>
    obtain ⟨rfl, ds, h₁, ⟨-, h₂⟩ | ⟨o, h₂, -⟩ | ⟨_, _, _, _, o, d, -, -, -, -, h₂, -⟩⟩ :=
      select_reads ha hc hp
    · obtain ⟨ds', A, o, h₃, h₄, h₅, h₆, h₇, ht⟩ := hb.deliver hq
      cases h₆ rfl; cases h₅.nil_left
      refine ⟨_, [], _, .iteNo h₂ h₃, h₁.append h₄, trivial, by simp, land ?_, ?_,
        fun t h => ht t (Outcome.after_go h)⟩
      · rw [Outcome.after_exit]; exact h₇
      · intro ys h; cases o <;> simp [Outcome.after] at h; exact h
    · exact absurd h₂.symm leaveBy_normal
    · exact absurd h₂.symm leaveBy_normal

/-- What a selection plan gives (B2.4.3): it registers nothing, and is left towards the end of the `match` or by
a transfer. -/
def Picks (T : List (Nat × Bool)) (Γ : List Nat) (J : Nat) (as : Arms Θ) (p : Plan Θ X) : Prop :=
  ∀ {s is R e}, Path s p is R e → R = [] ∧ ∃ ds o, Selects Γ as ds o ∧ Reads is ds ∧
    e = leaveBy J o.exit ∧ (∀ ys, o = .fall ys → ys = []) ∧ ∀ t, o = .go t → t.loop ∈ T.map (·.1)

theorem last_picks {T : List (Nat × Bool)} {Γ xs : List Nat} {J : Nat} {c : Stmt Θ} {p : Plan Θ X}
    {o : Option Opd} (h : Agrees T none Γ c p xs) :
    Picks T Γ J (.last c) (.seq p (.exit (fallTo J) o)) := by
  intro s is R e hp
  obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, ht⟩ := h.deliver hp
  cases h₄ rfl
  refine ⟨h₃.nil_left, ds, _, .last h₁, h₂, by rw [Outcome.after_exit]; exact h₅, ?_,
    fun t h => ht t (Outcome.after_go h)⟩
  intro ys h; cases o <;> simp [Outcome.after] at h; exact h

theorem cons_picks {T : List (Nat × Bool)} {Γ xs : List Nat} {J : Nat} {t : Test Θ} {c : Stmt Θ}
    {rest : Arms Θ} {pt pc pr : Plan Θ X} {o : Option Opd} (hc : Agrees T none (t.binds ++ Γ) c pc xs)
    (ht : Follows T Γ J t (.seq pc (.exit (fallTo J) o)) pt) (hr : Picks T Γ J rest pr) :
    Picks T Γ J (.cons t c rest) (.seq pt pr) := by
  intro s is R e hp
  cases hp with
  | cut => exact ⟨rfl, [], .cut, .stop .cut, .nil, rfl, by simp, by simp⟩
  | seqLeft he hp =>
    obtain ⟨rfl, ds, h₁, ⟨h, -⟩ | ⟨o, h₂, hn, ht, h₃⟩ | ⟨ds₁, H, ds₂, ds₃, o, d, rfl, h₂, h₃, h₄, h₅, ht⟩⟩ :=
      select_reads hc ht hp
    · exact absurd h he
    · exact ⟨rfl, ds, o, .stop h₃, h₁, h₂, fun _ h => absurd h (hn _), ht⟩
    · refine ⟨rfl, _, _, .yes h₂ h₃ h₄, h₁, h₅, ?_, fun t h => ht t (Outcome.after_go h)⟩
      intro ys h; cases d <;> cases o <;> simp [Outcome.after] at h; exact h
  | seqRight hp hq =>
    obtain ⟨rfl, ds, h₁, ⟨-, h₂⟩ | ⟨o, h₂, -⟩ | ⟨_, _, _, _, o, d, -, -, -, -, h₂, -⟩⟩ :=
      select_reads hc ht hp
    · obtain ⟨rfl, ds', o, h₃, h₄, h₅, h₆, h₇⟩ := hr hq
      exact ⟨rfl, _, o, .no h₂ h₃, h₁.append h₄, h₅, h₆, h₇⟩
    · exact absurd h₂.symm leaveBy_normal
    · exact absurd h₂.symm leaveBy_normal

/-- `match` (B2.4.3). -/
theorem sel_agrees {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat} {j : Nat} {L : Layout}
    {s : Src Θ} {as : Arms Θ} {t : Plan Θ X × Option Opd × Nat} {pa : Plan Θ X} {x : Option Nat}
    (hs : s.scoped (L.slots ++ Γ)) (ht : s.elab 1 = some t)
    (ha : Picks T (s.bound ++ L.slots ++ Γ) (joinAt j) as pa) : Agrees T κ Γ (.sel j L s as)
      (.block (joinAt j) x (.scope (L.decl (joinAt j) true s.bound) (.seq t.1 pa))) [] := by
  refine ⟨fun _ => rfl, fun {i is R e} hp => ?_⟩
  obtain ⟨e', hp', hl⟩ := block_reads hp
  clear hp
  have land : ∀ {o : Outcome}, e' = leaveBy (joinAt j) o.exit → Meets e o :=
    fun h => land_meets (fun t => (t.target_ne j).1) h hl
  have quiet : ∀ {i is R e}, Path i (.seq t.1 pa) is R e → R = [] := by
    intro i is R e h
    cases h with
    | cut => rfl
    | seqLeft _ h => exact evals_quiet ht h
    | seqRight h h' => rw [evals_quiet ht h, (ha h').1]; rfl
  obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ := scope_reads (fun _ => quiet) hp'
  · exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, land rfl, by simp, by simp⟩
  have hA : SameAll ([] : List (Later Θ)) R₁ := by rw [quiet h₁]; trivial
  have stop : ∀ {os}, Evals s os false → Reads is₁ (os.map fun o => (.op L.id s o.1 o.2 : Deed Θ)) →
      e₁ = .cut → ∃ ds A o, Does Γ (.sel j L s as) ds A o ∧ Reads (is₀ ++ is₁ ++ is₂) ds ∧ SameAll A ([] : List (Action Θ X)) ∧
        (κ = none → A = []) ∧ Meets e o ∧ (∀ ys, o = .fall ys → ys = []) ∧
        ∀ t, o = .go t → t.loop ∈ T.map (·.1) := by
    rintro os h₃ h₄ rfl
    obtain ⟨ds, b, h₅, h₆, rfl⟩ := h₂ (x := none) hA rfl
    exact ⟨_, [], .cut, .selStop hs h₃ h₅.wraps, (h₀.append h₄).append h₆, trivial, by simp,
      land (by obtain ⟨-, rfl⟩ := h₅; rfl), by simp, by simp⟩
  cases h₁ with
  | cut => exact stop (.cut _) .nil rfl
  | seqLeft he h =>
    obtain ⟨-, hw, os, h₃, h₄⟩ := evals_reads ht h
    cases e₁ with
    | cut => exact stop h₃ h₄ rfl
    | normal => exact absurd rfl he
    | transfer w => exact absurd rfl (hw w)
  | seqRight h h' =>
    obtain ⟨-, -, os, h₃, h₄⟩ := evals_reads ht h
    obtain ⟨-, ds, o, h₅, h₆, rfl, h₇, h₈⟩ := ha h'
    obtain ⟨ds', b, h₉, h₁₀, rfl⟩ := h₂ (x := o.exit) hA rfl
    refine ⟨_, [], _, .sel hs h₃ h₅ h₉.wraps, (h₀.append (h₄.append h₆)).append h₁₀, trivial, by simp,
      land (Outcome.after_leave o b _), ?_, fun t h => h₈ t (Outcome.after_go h)⟩
    intro ys h; cases b <;> cases o <;> simp [Outcome.after] at h; exact h

/-! ## The loops -/

/-- An iteration (B2.5.1): its scope, left towards the next cycle by its normal completion. -/
theorem iteration_reads {T : List (Nat × Bool)} {κ : Option (List Nat)} {B xs : List Nat} {C : Nat}
    {I : Layout} {body : Stmt Θ} {pb : Plan Θ X} (hb : Agrees T κ B body pb xs) {s : Option Nat}
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hp : Path s (.scope (I.decl C false xs) (.seq pb (.exit (fallTo C) none))) is R e) :
    R = [] ∧ ((is = [] ∧ e = .cut) ∨ ∃ ds₁ A o ds b, Does B body ds₁ A o ∧ Wraps I ds₁ A o.exit ds b ∧
      Reads is ds ∧ e = leaveBy C (o.after b).exit ∧ ∀ t, o = .go t → t.loop ∈ T.map (·.1)) := by
  obtain ⟨rfl, h | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ := scope_reads (r := false) (by simp) hp
  · exact ⟨rfl, .inl h⟩
  · obtain ⟨ds, A, o, h₃, h₄, h₅, -, rfl, ht⟩ := hb.deliver h₁
    obtain ⟨ds', b, h₆, h₇, rfl⟩ := h₂ h₅ rfl
    exact ⟨rfl, .inr ⟨ds, A, o, _, b, h₃, h₆.wraps, (h₀.append h₄).append h₇, Outcome.after_leave o b C, ht⟩⟩

theorem iteration_ends {T : List (Nat × Bool)} {κ : Option (List Nat)} {B xs : List Nat} {C : Nat}
    {I : Layout} {body : Stmt Θ} {pb : Plan Θ X} (hb : Agrees T κ B body pb xs) :
    Ends C (.scope (I.decl C false xs) (.seq pb (.exit (fallTo C) none))) := by
  intro s is R e hp
  obtain ⟨hR, ⟨-, he⟩ | ⟨_, _, o, _, b, -, -, -, he, -⟩⟩ := iteration_reads hb hp
  · exact ⟨hR, none, he⟩
  · exact ⟨hR, _, he⟩

/-- How a cycle leaves the scope of its loop: after a false test, by a `break` to it, or by a transfer to an
enclosing one. -/
def LoopExit (T : List (Nat × Bool)) (ℓ : Nat) (x : Option Departure) : Prop :=
  x ≠ some .miss ∧ ∀ t, x = some (.go t) → t.loop ∈ T.map (·.1) ∨ (t.brk = true ∧ t.loop = ℓ)

theorem out_of_outcome {T : List (Nat × Bool)} {ℓ : Nat} {o : Outcome}
    (h : ∀ t, o = .go t → t.loop ∈ T.map (·.1)) : LoopExit T ℓ o.exit := by
  cases o with
  | cut => exact ⟨by simp [Outcome.exit], by simp [Outcome.exit]⟩
  | fall => exact ⟨by simp [Outcome.exit], by simp [Outcome.exit]⟩
  | go t =>
    refine ⟨by simp [Outcome.exit], fun t' ht => .inl ?_⟩
    simp only [Outcome.exit, Option.some.injEq, Departure.go.injEq] at ht
    subst ht; exact h _ rfl

/-- The part of a cycle before its progression (B2.5.1). -/
theorem cycle_head {T : List (Nat × Bool)} {ℓ : Nat} {v : Bool} {κ : Option (List Nat)} {B xs ys : List Nat}
    {I : Layout} {c : Test Θ} {els prog body : Stmt Θ} {pc pe pb : Plan Θ X} {oe : Option Opd}
    (hℓ : ℓ ∉ T.map (·.1)) (hb : Agrees ((ℓ, v) :: T) κ (c.binds ++ B) body pb xs)
    (he : Agrees T none B els pe ys) (hc : Follows T B (continueAt ℓ) c
      (.scope (I.decl (continueAt ℓ) false xs) (.seq pb (.exit (fallTo (continueAt ℓ)) none))) pc)
    {s : Option Nat} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}
    (hp : Path s (.block (continueAt ℓ) none (.seq pc (.seq pe (.exit (fallTo (breakAt ℓ)) oe)))) is R e) :
    R = [] ∧ ∃ ds, Reads is ds ∧
      ((∃ x, Turn B ℓ I c els prog body ds (.over x) ∧ e = leaveBy (breakAt ℓ) x ∧ LoopExit T ℓ x) ∨
        (e = .normal ∧ ∀ {ds' o}, Does B prog ds' [] o → (∀ t, o = .go t → t.loop ≠ ℓ) →
          Turn B ℓ I c els prog body (ds ++ ds') (match o with | .fall _ => .next | o => .over o.exit))) := by
  have hne : ∀ {t : Jump}, t.loop ∈ T.map (·.1) → t.loop ≠ ℓ := fun h h' => hℓ (h' ▸ h)
  obtain ⟨e', hp', hl⟩ := block_reads hp
  clear hp
  -- a transfer from the condition or the evaluation of the result is not captured
  have pass : ∀ {o : Outcome} {J : Nat}, J ≠ continueAt ℓ → e' = leaveBy J o.exit →
      (∀ t, o = .go t → t.loop ≠ ℓ) → e = leaveBy J o.exit := by
    intro o J hJ h ht
    rcases hl with ⟨w, h', h'', -⟩ | ⟨h', -⟩
    · rw [h] at h'
      cases o with
      | cut => cases h'
      | fall => cases h'; exact absurd h'' hJ
      | go t =>
        cases h'; refine absurd ?_ (ht t rfl)
        simp only [Jump.way, breakAt, continueAt] at h''; split at h'' <;> omega
    · rw [h', h]
  have over : ∀ {ds : List (Deed Θ)} {o : Outcome}, Reads is ds → Tests B c ds (.stop o) → Meets e' o →
      (∀ ys, o ≠ .fall ys) → (∀ t, o = .go t → t.loop ∈ T.map (·.1)) →
      ∃ ds, Reads is ds ∧ ((∃ x, Turn B ℓ I c els prog body ds (.over x) ∧ e = leaveBy (breakAt ℓ) x ∧
        LoopExit T ℓ x) ∨ (e = .normal ∧ ∀ {ds' o}, Does B prog ds' [] o → (∀ t, o = .go t → t.loop ≠ ℓ) →
          Turn B ℓ I c els prog body (ds ++ ds') (match o with | .fall _ => .next | o => .over o.exit))) :=
    fun h₁ h₂ h₃ hn ht => ⟨_, h₁, .inl ⟨_, .testStop h₂ fun t h => hne (ht t h),
      pass (by unfold breakAt continueAt; omega) (h₃.leave hn _) fun t h => hne (ht t h), out_of_outcome ht⟩⟩
  cases hp' with
  | cut => exact ⟨rfl, over .nil .cut trivial (by simp) (by simp)⟩
  | seqLeft hn hp =>
    obtain ⟨rfl, ds, r, h₁, hg⟩ := hc hp
    refine ⟨rfl, ?_⟩
    cases r with
    | no => exact absurd hg.2 hn
    | stop o => exact over hg.1 h₁ hg.2.1 hg.2.2.1 hg.2.2.2
    | yes zs H =>
      obtain ⟨rfl, i₁, s', i₂, x, i₃, d₃, d, rfl, h₂, h₃, h₄, h₅, rfl⟩ := hg
      obtain ⟨-, ⟨rfl, hx⟩ | ⟨ds₁, A, o, ds₂, b, h₆, h₇, h₈, hx, ht⟩⟩ := iteration_reads hb h₃
      · cases leaveBy_inj (y := none) hx
        obtain ⟨rfl, rfl⟩ := unwinds_cut h₄
        exact over (o := .cut) (by simpa using h₂.append h₅) (.before (by simpa using h₁)) trivial (by simp) (by simp)
      cases leaveBy_inj hx
      have hr := (h₂.append h₈).append h₅
      cases d with
      | false =>
        exact ⟨_, hr, .inl ⟨none, .bodyCut h₁ h₆ h₇ h₄, pass (o := .cut) (J := breakAt ℓ)
          (by unfold breakAt continueAt; omega) rfl (by simp), by simp [LoopExit]⟩⟩
      | true =>
        cases b with
        | false => rw [Outcome.after_exit] at h₄; exact absurd (unwinds_cut h₄).2 (by simp)
        | true =>
          rw [Outcome.after_exit] at h₄ hl hn
          simp only [ite_true] at h₄ hl hn
          cases o with
          | cut => exact absurd (unwinds_cut h₄).2 (by simp)
          | fall zs =>
            refine ⟨_, hr, .inr ⟨?_, fun h₉ h₁₀ => .step h₁ h₆ rfl (.inl rfl) h₇ h₄ h₉ h₁₀⟩⟩
            rcases hl with ⟨_, _, _, h⟩ | ⟨-, h⟩
            · exact h
            · exact absurd rfl (h _ rfl)
          | go t =>
            by_cases hc' : t.brk = false ∧ t.loop = ℓ
            · refine ⟨_, hr, .inr ⟨?_, fun h₉ h₁₀ => .step h₁ h₆ rfl (.inr ⟨t, rfl, hc'⟩) h₇ h₄ h₉ h₁₀⟩⟩
              rcases hl with ⟨_, _, _, h⟩ | ⟨-, h⟩
              · exact h
              · exact absurd (by simp [Jump.way, hc']) (h _ rfl)
            · refine ⟨_, hr, .inl ⟨some (.go t), .bodyOut h₁ h₆ h₇ h₄ (fun h h' => hc' ⟨h, h'⟩), ?_, by simp, ?_⟩⟩
              · rcases hl with ⟨w, h, h', -⟩ | ⟨h, -⟩
                · cases h
                  refine absurd ?_ hc'
                  simp only [Jump.way, breakAt, continueAt] at h'
                  split at h'
                  · omega
                  · rename_i hb; exact ⟨by simpa using hb, by omega⟩
                · exact h
              · intro t' h; cases h
                rcases List.mem_cons.1 (ht t rfl) with h | h
                · refine .inr ⟨?_, h⟩
                  cases hb : t.brk with
                  | true => rfl
                  | false => exact absurd ⟨hb, h⟩ hc'
                · exact .inl h
  | seqRight hp hq =>
    obtain ⟨rfl, ds, r, h₁, hg⟩ := hc hp
    cases r with
    | stop o => exact absurd (hg.2.1.leave hg.2.2.1 0).symm leaveBy_normal
    | yes zs H =>
      obtain ⟨rfl, i₁, s', i₂, x, i₃, d₃, d, rfl, h₂, h₃, h₄, h₅, hd⟩ := hg
      obtain ⟨-, ⟨-, hx⟩ | ⟨_, _, o, _, b, -, -, -, hx, -⟩⟩ := iteration_reads hb h₃
      · rw [hx] at hd; cases d <;> cases hd
      · rw [hx] at hd; cases d
        · cases hd
        · exact absurd hd.symm leaveBy_normal
    | no =>
      obtain ⟨ds', A, o, h₂, h₃, h₄, h₅, h₆, ht⟩ := he.deliver hq
      cases h₅ rfl; cases h₄.nil_left
      exact ⟨rfl, _, hg.1.append h₃, .inl ⟨_, .testNo h₁ h₂ fun t h => hne (ht t h),
        pass (by unfold breakAt continueAt; omega) h₆ fun t h => hne (ht t h), out_of_outcome ht⟩⟩

/-- The sequences allowed by a repetition, from those of its body (B2.5.1). -/
theorem loop_path {s : Option Nat} {p : Plan Θ X}
    {M : List (Item Θ X) → List (Action Θ X) → Leave → Prop} (cut : M [] [] .cut)
    (leave : ∀ {is R e}, e ≠ .normal → Path s p is R e → M is R e)
    (next : ∀ {is R is' R' e}, Path s p is R .normal → M is' R' e → M (is ++ is') (R' ++ R) e)
    {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path s (.loop p) is R e) : M is R e := by
  refine Path.rec (motive_1 := fun s' q is R e _ => s' = s → q = .loop p → M is R e)
    (motive_2 := fun _ _ _ _ _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    h rfl rfl
  case refine_1 => intros; exact cut
  all_goals intros
  all_goals first
    | trivial
    | (rename_i h; cases h; done)
    | skip
  · rename_i he hp _ hs h; cases h; subst hs; exact leave he hp
  · rename_i hp hq _ ih hs h; cases h; subst hs; exact next hp (ih rfl rfl)

/-- A loop (B2.5.1). -/
theorem loop_agrees {T : List (Nat × Bool)} {ℓ : Nat} {v : Bool} {κ κ' : Option (List Nat)}
    {Γ xs ys zs : List Nat} {L I : Layout} {c : Test Θ} {els prog body : Stmt Θ} {pc pe pb pp : Plan Θ X}
    {oe : Option Opd} {x : Option Nat} (hℓ : ℓ ∉ T.map (·.1))
    (hb : Agrees ((ℓ, v) :: T) κ (c.binds ++ (L.slots ++ Γ)) body pb xs)
    (he : Agrees T none (L.slots ++ Γ) els pe ys) (hp : Agrees T none (L.slots ++ Γ) prog pp zs)
    (hc : Follows T (L.slots ++ Γ) (continueAt ℓ) c
      (.scope (I.decl (continueAt ℓ) false xs) (.seq pb (.exit (fallTo (continueAt ℓ)) none))) pc) :
    Agrees T κ' Γ (.loop ℓ v L I c els prog body) (.block (breakAt ℓ) x (.scope (L.decl (breakAt ℓ) false [])
      (.loop (.seq (.block (continueAt ℓ) none (.seq pc (.seq pe (.exit (fallTo (breakAt ℓ)) oe)))) pp)))) [] := by
  have hne : ∀ {t : Jump}, t.loop ∈ T.map (·.1) → t.loop ≠ ℓ := fun h h' => hℓ (h' ▸ h)
  have cycles : ∀ {s is R e}, Path s (.loop (.seq (.block (continueAt ℓ) none
      (.seq pc (.seq pe (.exit (fallTo (breakAt ℓ)) oe)))) pp)) is R e → R = [] ∧ ∃ ds x,
      Cycles (L.slots ++ Γ) ℓ I c els prog body ds x ∧ Reads is ds ∧ e = leaveBy (breakAt ℓ) x ∧
        LoopExit T ℓ x := by
    intro s is R e h
    -- one cycle
    have turn : ∀ {is R e}, Path s (.seq (.block (continueAt ℓ) none
        (.seq pc (.seq pe (.exit (fallTo (breakAt ℓ)) oe)))) pp) is R e → R = [] ∧ ∃ ds, Reads is ds ∧
        ((∃ x, Turn (L.slots ++ Γ) ℓ I c els prog body ds (.over x) ∧ e = leaveBy (breakAt ℓ) x ∧
          LoopExit T ℓ x) ∨ (e = .normal ∧ Turn (L.slots ++ Γ) ℓ I c els prog body ds .next)) := by
      intro is R e h
      cases h with
      | cut => exact ⟨rfl, [], .nil, .inl ⟨none, .testStop .cut (by simp), rfl, by simp [LoopExit]⟩⟩
      | seqLeft hn h =>
        obtain ⟨rfl, ds, h₁, h₂ | ⟨h₂, -⟩⟩ := cycle_head hℓ hb he hc h
        · exact ⟨rfl, ds, h₁, .inl h₂⟩
        · exact absurd h₂ hn
      | seqRight h h' =>
        obtain ⟨rfl, ds, h₁, ⟨x, -, h₂, h₃⟩ | ⟨-, h₂⟩⟩ := cycle_head hℓ hb he hc h
        · refine absurd h₂.symm ?_
          cases x with
          | none => simp [leaveBy]
          | some x => cases x with
            | miss => exact absurd rfl h₃.1
            | _ => simp [leaveBy, leaveOf, Departure.way]
        · obtain ⟨ds', A, o, h₃, h₄, h₅, h₆, h₇, -, ht⟩ := hp.2 h'
          cases h₆ rfl; cases h₅.nil_left
          have := h₂ h₃ fun t h => hne (ht t h)
          cases o with
          | fall ys => cases e <;> first | exact h₇.elim | exact ⟨rfl, _, h₁.append h₄, .inr ⟨rfl, this⟩⟩
          | cut => exact ⟨rfl, _, h₁.append h₄, .inl ⟨_, this, h₇.leave (by simp) _, out_of_outcome ht⟩⟩
          | go t => exact ⟨rfl, _, h₁.append h₄, .inl ⟨_, this, h₇.leave (by simp) _, out_of_outcome ht⟩⟩
    refine loop_path (M := fun is R e => R = [] ∧ ∃ ds x, Cycles (L.slots ++ Γ) ℓ I c els prog body ds x ∧
      Reads is ds ∧ e = leaveBy (breakAt ℓ) x ∧ LoopExit T ℓ x) ?_ ?_ ?_ h
    · exact ⟨rfl, [], none, .cut, .nil, rfl, by simp [LoopExit]⟩
    · intro is R e hn h
      obtain ⟨rfl, ds, h₁, ⟨x, h₂, h₃, h₄⟩ | ⟨h₂, -⟩⟩ := turn h
      · exact ⟨rfl, ds, x, .last h₂, h₁, h₃, h₄⟩
      · exact absurd h₂ hn
    · rintro is R is' R' e h ⟨rfl, ds', x, h₁, h₂, h₃, h₄⟩
      obtain ⟨rfl, ds, h₅, ⟨x, -, h₆, h₇⟩ | ⟨-, h₆⟩⟩ := turn h
      · refine absurd h₆.symm ?_
        cases x with
        | none => simp [leaveBy]
        | some x => cases x with
          | miss => exact absurd rfl h₇.1
          | _ => simp [leaveBy, leaveOf, Departure.way]
      · exact ⟨rfl, _, x, .next h₆ h₁, h₅.append h₂, h₃, h₄⟩
  refine ⟨fun _ => rfl, fun {s is R e} h => ?_⟩
  obtain ⟨e', h', hl⟩ := block_reads h
  clear h
  have cut : e' = .cut → e = .cut := fun h => by
    rcases hl with ⟨_, h', _⟩ | ⟨h', -⟩
    · rw [h] at h'; cases h'
    · rw [h', h]
  obtain ⟨rfl, ⟨rfl, h⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ := scope_reads (r := false) (by simp) h'
  · exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, by rw [cut h]; trivial, by simp, by simp⟩
  obtain ⟨rfl, ds, x, h₃, h₄, h₅, h₆⟩ := cycles h₁
  obtain ⟨ds', b, h₇, h₈, he'⟩ := h₂ (A := []) (x := x) trivial h₅
  refine ⟨_, [], _, .loop h₃ h₇.wraps, (h₀.append h₄).append h₈, trivial, by simp, ?_⟩
  cases b with
  | false => rw [cut he']; exact ⟨trivial, by simp [landed], by simp [landed]⟩
  | true =>
    simp only [ite_true] at he' ⊢
    cases x with
    | none => rw [cut he']; exact ⟨trivial, by simp [landed], by simp [landed]⟩
    | some x => cases x with
      | miss => exact absurd rfl h₆.1
      | fall =>
        have : e = .normal := by
          rcases hl with ⟨_, _, _, h⟩ | ⟨-, h⟩
          · exact h
          · exact absurd rfl (h _ he')
        subst this; exact ⟨trivial, by simp [landed], by simp [landed]⟩
      | go t =>
        by_cases ht : t.brk = true ∧ t.loop = ℓ
        · have : e = .normal := by
            rcases hl with ⟨_, _, _, h⟩ | ⟨-, h⟩
            · exact h
            · exact absurd (by simp [Jump.way, ht]) (h _ he')
          subst this; simp only [landed, ht]; exact ⟨trivial, by simp, by simp⟩
        · have hm : t.loop ∈ T.map (·.1) := (h₆.2 t rfl).resolve_right ht
          have : e = .transfer t.way := by
            rcases hl with ⟨w, h, h', -⟩ | ⟨h, -⟩
            · rw [he'] at h; cases h
              refine absurd ?_ (hne hm)
              simp only [Jump.way, breakAt, continueAt] at h'; split at h' <;> omega
            · rw [h, he']; rfl
          subst this
          simp only [landed, ht, ite_false]
          exact ⟨rfl, by simp, fun t' h => by cases h; exact hm⟩

/-! ## The order of an elaborated construction -/

theorem evalIn_agrees {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat} {L : Layout} {s : Src Θ}
    {t : Plan Θ X × Fate} (hs : s.scoped (L.slots ++ Γ)) (ht : evalIn L s = some t) :
    Agrees T κ Γ (.leaf L s) t.1 [] := by
  refine ⟨fun _ => rfl, fun {i is R e} hp => ?_⟩
  obtain ⟨rfl, ds, o, h₁, h₂, h₃, h₄, h₅⟩ := evalIn_reads hs ht hp
  exact ⟨ds, [], o, .leaf h₁, h₂, trivial, by simp, h₃, h₄, fun t h => absurd h (h₅ t)⟩

theorem jump_ne {ℓ : Nat} {J : Nat} (h : J = continueAt ℓ ∨ ∃ j, J = joinAt j) (j : Nat) : J ≠ elseAt j := by
  rcases h with rfl | ⟨i, rfl⟩ <;> simp only [continueAt, joinAt, elseAt] <;> omega

mutual

/-- B1.5; B2.4–B2.8: every sequence of requests that the elaborated plan allows is that of an evaluation of the
construction, occurrence by occurrence, with the same outcome. -/
theorem Stmt.elab_agrees : ∀ (c : Stmt Θ) {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat}
    {t : Plan Θ X × Fate × List Nat}, c.elab T κ Γ = some t → Agrees T κ Γ c t.1 t.2.2
  | .nop, T, κ, Γ, t, h => by
    cases h
    refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | skip => exact ⟨[], [], _, .nop, .nil, trivial, by simp, trivial, by simp, by simp⟩
  | .trap, T, κ, Γ, t, h => by
    cases h
    refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
  | .leaf L s, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨hs, u, hu, rfl⟩ := h
    exact evalIn_agrees hs hu
  | .seq a b, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    have ha := a.elab_agrees ha
    have hb := b.elab_agrees hb
    refine ⟨fun hκ => by rw [ha.1 hκ, hb.1 hκ]; rfl, fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | seqLeft he hp =>
      obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := ha.2 hp
      have hn : ∀ ys, o ≠ .fall ys := fun ys h => by
        subst h; cases e <;> first | exact he rfl | exact h₅.elim
      exact ⟨ds, A, o, .seqStop h₁ hn, h₂, h₃, h₄, h₅, fun _ h => absurd h (hn _), h₆⟩
    | seqRight hp hq =>
      obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, h₇, -⟩ := ha.2 hp
      obtain ⟨ds', A', o', h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄⟩ := hb.2 hq
      cases o with
      | cut => exact h₅.elim
      | go t => exact h₅.elim
      | fall ys =>
        cases h₇ ys rfl
        refine ⟨_, _, _, .seq h₁ h₈, h₂.append h₉, h₁₀.append h₃, fun hκ => by rw [h₄ hκ, h₁₁ hκ]; rfl,
          ?_, ?_, ?_⟩
        · cases o' <;> cases e <;> exact h₁₂
        · cases o' <;> simp only [Outcome.add, reduceCtorEq, Outcome.fall.injEq, false_implies, implies_true]
          rintro _ rfl; rw [h₁₃ _ rfl]
        · cases o' <;> simp only [Outcome.add, reduceCtorEq, false_implies, implies_true]
          exact h₁₄
  | .decl x c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨pc, hc, ⟨hκ, -, -⟩, h⟩ := h
    cases h
    have hc := c.elab_agrees hc
    refine ⟨fun h => (by simp [h] at hκ), fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | seqLeft he hp =>
      obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := hc.2 hp
      have hn : ∀ ys, o ≠ .fall ys := fun ys h => by
        subst h; cases e <;> first | exact he rfl | exact h₅.elim
      exact ⟨ds, A, o, .declStop h₁ hn, h₂, h₃, fun _ => h₄ rfl, h₅, fun _ h => absurd h (hn _), h₆⟩
    | seqRight hp hq =>
      obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, h₇, -⟩ := hc.2 hp
      cases o with
      | cut => exact h₅.elim
      | go t => exact h₅.elim
      | fall ys =>
        cases h₇ ys rfl
        rw [hc.1 rfl] at h₁
        cases hq with
        | cut => exact ⟨ds, A, .cut, .declStop h₁.before (by simp), by simpa using h₂, h₃, fun _ => h₄ rfl,
            trivial, by simp, by simp⟩
        | intro => exact ⟨ds, A, _, .decl h₁, by simpa using h₂, h₃, fun _ => h₄ rfl, trivial, by simp, by simp⟩
  | .place x p, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hp, -⟩, rfl⟩ := h
    refine ⟨fun h => (by simp [h] at hp), fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | intro => exact ⟨[], [], _, .place, .nil, trivial, by simp, trivial, by simp, by simp⟩
  | .placeInit x p L s, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨hp, -, hs⟩, u, hu, rfl⟩ := h
    have hs' : (writeTo p s).scoped (L.slots ++ (p :: Γ)) := by
      have : s.scoped (L.slots ++ (p :: Γ)) := s.scoped_mono (fun y hy => by
        rcases List.mem_append.1 hy with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)) hs
      simp [writeTo, Src.scoped, Args.scoped, this]
    refine ⟨fun h => (by simp [h] at hp), fun {i is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | seqLeft he hp =>
      obtain ⟨rfl, ds, o, h₁, h₂, h₃, -, h₅⟩ := evalIn_reads hs' hu hp
      have hn : ∀ ys, o ≠ .fall ys := fun ys h => by
        subst h; cases e <;> first | exact he rfl | exact h₃.elim
      exact ⟨ds, [], o, .placeStop h₁ hn, h₂, trivial, by simp, h₃, fun _ h => absurd h (hn _),
        fun t h => absurd h (h₅ t)⟩
    | seqRight hp hq =>
      obtain ⟨rfl, ds, o, h₁, h₂, h₃, -, h₅⟩ := evalIn_reads hs' hu hp
      cases o with
      | cut => exact h₃.elim
      | go t => exact h₃.elim
      | fall ys => cases hq with
        | cut => exact ⟨ds, [], .cut, .before (.placeInit h₁), by simpa using h₂, trivial, by simp, trivial,
            by simp, by simp⟩
        | intro => exact ⟨ds, [], _, .placeInit h₁, by simpa using h₂, trivial, by simp, trivial, by simp,
            by simp⟩
  | .block L c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    have hc := c.elab_agrees hc
    refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
    obtain ⟨e', hp', hl⟩ := block_reads hp
    have land : ∀ {o : Outcome}, e' = leaveBy (joinAt L.id) o.exit → Meets e o :=
      fun h => land_meets (fun t => (t.target_ne _).1) h hl
    obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ :=
      scope_reads (r := false) (by simp) hp'
    · exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, land rfl, by simp, by simp⟩
    · obtain ⟨ds, A, o, h₃, h₄, h₅, -, rfl, ht⟩ := hc.deliver h₁
      obtain ⟨ds', b, h₆, h₇, rfl⟩ := h₂ h₅ rfl
      refine ⟨_, [], _, .block h₃ h₆.wraps, (h₀.append h₄).append h₇, trivial, by simp,
        land (Outcome.after_leave o b _), ?_, fun t h => ht t (Outcome.after_go h)⟩
      intro ys h; cases b <;> cases o <;> simp [Outcome.after] at h; exact h
  | .ite j c a b, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, f, -, pc, hc, rfl⟩ := h
    have ha := a.elab_agrees ha
    exact ite_agrees ha (b.elab_agrees hb)
      (c.plan_follows (jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)) (deliver_ends ha _ _) hc)
  | .sel j L s as, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hs, u, hu, pa, ha, rfl⟩ := h
    exact sel_agrees hs hu (as.elab_picks (jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)) ha)
  | .loop ℓ v L I c els prog body, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hℓ, pb, hb, pe, he, pp, hp, -, pc, hc, rfl⟩ := h
    have hb := body.elab_agrees hb
    exact loop_agrees hℓ hb (els.elab_agrees he) (prog.elab_agrees hp)
      (c.plan_follows (jump_ne (ℓ := ℓ) (.inl rfl)) (iteration_ends hb) hc)
  | .jump t', T, κ, Γ, t, h => by
    obtain ⟨ht, h⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = _ from h)
    cases h
    have hm : t'.loop ∈ T.map (·.1) := by
      revert ht; split
      · exact fun h => List.mem_map.2 ⟨_, h, rfl⟩
      · exact id
    refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | exit => exact ⟨[], [], _, .jump, .nil, trivial, by simp, rfl, by simp, fun t h => by cases h; exact hm⟩
  | .jumpWith t' c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨-, ht⟩, pc, hc, -, rfl⟩ := h
    have hm : t'.loop ∈ T.map (·.1) := List.mem_map.2 ⟨_, ht, rfl⟩
    have hc := c.elab_agrees hc
    refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
    rcases seq_exit hp with ⟨he, hp⟩ | ⟨hp, he⟩
    · obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, h₆⟩ := hc.2 hp
      cases h₄ rfl
      have hn : ∀ ys, o ≠ .fall ys := fun ys h => by
        subst h; cases e <;> first | exact he rfl | exact h₅.elim
      exact ⟨ds, [], o, .jumpStop h₁ hn, h₂, h₃, by simp, h₅, fun _ h => absurd h (hn _), h₆⟩
    · obtain ⟨ds, A, o, h₁, h₂, h₃, h₄, h₅, -, -⟩ := hc.2 hp
      cases h₄ rfl
      cases o with
      | cut => exact h₅.elim
      | go t => exact h₅.elim
      | fall ys =>
        rcases he with rfl | rfl
        · exact ⟨ds, [], _, .jumpWith h₁, h₂, h₃, by simp, rfl, by simp, fun t h => by cases h; exact hm⟩
        · exact ⟨ds, [], .cut, .jumpStop h₁.before (by simp), h₂, h₃, by simp, trivial, by simp, by simp⟩
  | .defer k err caps c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨hκ, hz⟩, pc, hc, rfl⟩ := h
    have hu : pc.1.Uniform := c.elab_uniform hc
    have hc := c.elab_agrees hc
    refine ⟨fun _ => rfl, fun {s is R e} hp => ?_⟩
    cases hp with
    | cut => exact ⟨[], [], .cut, .cut, .nil, trivial, by simp, trivial, by simp, by simp⟩
    | @register _ _ _ vs =>
      refine ⟨[], [⟨k, err, caps.map (·.1) ++ Γ, c⟩], _, .defer hz, .nil, ⟨⟨rfl, rfl, hu, ?_⟩, trivial⟩,
        fun h => (by simp [h] at hκ), trivial, by simp, by simp⟩
      intro s is R e hp
      obtain ⟨rfl, ⟨rfl, rfl⟩ | ⟨is₀, is₁, is₂, R₁, e₁, rfl, h₀, h₁, h₂⟩⟩ :=
        scope_reads (r := false) (by simp) hp
      · exact ⟨[], .nil, .inr ⟨by simp, .cut⟩⟩
      · have h₀ : is₀ = [] := by simpa [Reads, Layout.creates] using h₀
        subst h₀
        obtain ⟨ds, A, o, h₃, h₄, h₅, h₆, h₇, h₈, ht⟩ := hc.2 h₁
        cases h₆ rfl
        have fin : ∀ {x ds' b}, Closing (⟨k, none, []⟩ : Layout) ([] : List (Later Θ)) x ds' b → ds' = [] := by
          intro x ds' b h
          cases x with
          | none => exact h.1
          | some x => cases h <;> rfl
        cases o with
        | go t => exact absurd (ht t rfl) (by simp)
        | cut =>
          cases e₁ <;> first | exact h₇.elim | skip
          obtain ⟨ds', b, h₉, h₁₀, rfl⟩ := h₂ (x := none) h₅ rfl
          cases fin h₉
          exact ⟨ds, by simpa using h₄.append h₁₀, .inr ⟨by cases b <;> simp [leaveBy], h₃⟩⟩
        | fall ys =>
          cases e₁ <;> first | exact h₇.elim | skip
          obtain ⟨ds', b, h₉, h₁₀, rfl⟩ := h₂ (x := some .miss) h₅ rfl
          cases fin h₉
          cases b with
          | true => exact ⟨ds, by simpa using h₄.append h₁₀, .inl ⟨rfl, ys, h₃⟩⟩
          | false => exact ⟨ds, by simpa using h₄.append h₁₀, .inr ⟨by simp, h₃.before⟩⟩

theorem Test.plan_follows : ∀ (c : Test Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {k p : Plan Θ X},
    (∀ j, J ≠ elseAt j) → Ends J k → c.plan T Γ J k = some p → Follows T Γ J c k p
  | .always, T, Γ, J, k, p, _, hk, h => by
    cases h
    intro hp
    obtain ⟨rfl, hg⟩ := Goes.yes_nil (T := T) (ds := []) .nil hk hp
    exact ⟨rfl, [], _, .always, hg⟩
  | .test c, T, Γ, J, k, p, _, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact test_follows (c.elab_agrees hc) hk
  | .held L s, T, Γ, J, k, p, _, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hs, t, ht, o, -, rfl⟩ := h
    exact held_follows hs ht hk
  | .bind L x c, T, Γ, J, k, p, _, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact bind_follows (c.elab_agrees hc) hk
  | .and a b, T, Γ, J, k, p, hJ, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff] at h
    obtain ⟨pb, hb, ha⟩ := h
    have hb : Follows T (a.binds ++ Γ) J b k pb := b.plan_follows hJ hk hb
    exact and_follows hb (a.plan_follows hJ hb.ends ha)
  | .or j a b, T, Γ, J, k, p, hJ, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    have hj := jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)
    exact or_follows hJ (a.plan_follows hj (exit_ends _ _) ha) (b.plan_follows hj (exit_ends _ _) hb) hk
  | .orBind j L y x₁ x₂ a b, T, Γ, J, k, p, hJ, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨⟨h₁, h₂, -⟩, pa, ha, pb, hb, rfl⟩ := h
    have hj := jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)
    exact orBind_follows hJ ⟨h₁, h₂⟩ (a.plan_follows hj (exit_ends _ _) ha)
      (b.plan_follows hj (exit_ends _ _) hb) hk

theorem Arms.elab_picks : ∀ (as : Arms Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat}
    {t : Plan Θ X × Fate}, (∀ j, J ≠ elseAt j) → as.elab T Γ J = some t → Picks T Γ J as t.1
  | .last c, T, Γ, J, t, _, h => by
    simp only [Arms.elab, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, rfl⟩ := h
    exact last_picks (c.elab_agrees hc)
  | .cons a c rest, T, Γ, J, t, hJ, h => by
    simp only [Arms.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, pr, hr, f, -, pt, ht, rfl⟩ := h
    have hc := c.elab_agrees hc
    exact cons_picks hc (a.plan_follows hJ (deliver_ends hc _ _) ht) (rest.elab_picks hJ hr)

end

/-- B1.5; P23; B2.4–B2.8: along every execution that starts with the plan of a construction, with nothing after it,
the requests that the context performs are, on every prefix, those of an evaluation of the construction, in this
order; and so are these requests followed by the one at its head, whatever its class. -/
theorem structured_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat} {src : Stmt Θ}
    {t : Plan Θ X × Fate × List Nat} (ht : src.elab T κ Γ = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    (∃ ds A o, Does Γ src ds A o ∧ Reads (emitted c h) ds) ∧
      ∃ ds A o, Does Γ src ds A o ∧ Reads (emitted c h ++ pendingItem c s) ds := by
  have key : ∀ {is : List (Item Θ X)}, CtlPath P q is → ∃ ds A o, Does Γ src ds A o ∧ Reads is ds := by
    intro is hp
    have hp := (CtlPath.user hu (by rw [hk]; rfl)).1 hp
    rw [hcur, hk] at hp
    obtain ⟨R, e, hp⟩ := curPath_nil_kont hp
    obtain ⟨ds, A, o, h₁, h₂, -⟩ := (src.elab_agrees ht).2 hp
    exact ⟨ds, A, o, h₁, h₂⟩
  exact ⟨key (run_order hE hr hσ hq).1, key (run_order hE hr hσ hq).2⟩

/-- B2.5.1: the requests of a loop are those of its cycles, inside those of its loop scope. -/
theorem Does.loop_cycles {B : List Nat} {ℓ : Nat} {v : Bool} {L I : Layout} {c : Test Θ}
    {els prog body : Stmt Θ} {ds : List (Deed Θ)} {A : List (Later Θ)} {o : Outcome}
    (h : Does B (.loop ℓ v L I c els prog body) ds A o) : ds = [] ∨ ∃ ds' x d,
      Cycles (L.slots ++ B) ℓ I c els prog body ds' x ∧ Wraps L ds' [] x ds d := by
  cases h with
  | cut => exact .inl rfl
  | loop h h' => exact .inr ⟨_, _, _, h, h'⟩
  | @before _ _ _ _ xs h =>
    generalize hs : Stmt.loop ℓ v L I c els prog body = src at h
    generalize ho : Outcome.fall xs = o at h
    cases h with
    | loop h h' => cases hs; exact .inr ⟨_, _, _, h, h'⟩
    | cut => cases ho
    | before => cases ho
    | _ => cases hs

/-- B2.5.1: on every prefix, whatever the interleaving, the requests of a context that runs a loop, with the one at
its head, are those of successive cycles: the end of the body and `continue` close the iteration, then the
regions that the condition has retained, before the progression, which precedes the next test; `break` and
an outer target close them without progression; a false test closes its regions and activates no body
(`Turn`). -/
theorem loop_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat} {ℓ : Nat} {v : Bool} {L I : Layout}
    {b : Test Θ} {els prog body : Stmt Θ} {t : Plan Θ X × Fate × List Nat}
    (ht : (Stmt.loop ℓ v L I b els prog body).elab T κ Γ = some t)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run t.1) (hk : q.kont = []) :
    ∃ ds, Reads (emitted c h ++ pendingItem c s) ds ∧ (ds = [] ∨ ∃ ds' x d,
      Cycles (L.slots ++ Γ) ℓ I b els prog body ds' x ∧ Wraps L ds' [] x ds d) := by
  obtain ⟨ds, A, o, h₁, h₂⟩ := (structured_order hE ht hr hσ hq hu hcur hk).2
  exact ⟨ds, h₂, h₁.loop_cycles⟩

/-! ## The formation of the elaborated plans (B2.6.1, B2.7.1–3) -/

theorem Plan.Formed.mono : ∀ {p : Plan Θ X} {T T' : List Nat} {l l' : Bool}, p.Formed T l →
    (∀ t ∈ T, t ∈ T') → (l = true → l' = true) → p.Formed T' l'
  | .op _ _ _ _, _, _, _, _, h, hT, hl | .seq _ _, _, _, _, _, h, hT, hl | .cond _ _ _, _, _, _, _, h, hT, hl =>
    ⟨Plan.Formed.mono h.1 hT hl, Plan.Formed.mono h.2 hT hl⟩
  | .edge _ _ _, _, _, _, _, h, hT, hl => ⟨Plan.Formed.mono h.1 hT hl, Plan.Formed.mono h.2.1 hT hl, h.2.2⟩
  | .loop p, _, _, _, _, h, hT, _ => Plan.Formed.mono (p := p) h hT id
  | .block ℓ x p, T, T', _, _, h, hT, hl => Plan.Formed.mono (p := p) h (fun t ht => by
      rcases List.mem_cons.1 ht with rfl | ht
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hT t ht)) hl
  | .exit _ _, _, _, _, _, h, hT, _ => hT _ h
  | .scope d _, _, _, l, l', h, hT, hl => ⟨Plan.Formed.mono h.1 hT (by cases l <;> cases l' <;> simp_all), h.2⟩
  | .intro _ _, _, _, _, _, h, _, hl => hl h
  | .register _ _, _, _, _, _, h, _, hl => ⟨hl h.1, h.2⟩
  | .skip, _, _, _, _, _, _, _ | .trap, _, _, _, _, _, _, _ | .call _, _, _, _, _, _, _, _ | .launch _ _, _, _, _, _, _, _, _ => trivial

/-- A plan that registers nothing and is formed wherever the targets `T` are active. -/
def Plan.Plain (T : List Nat) (p : Plan Θ X) : Prop := p.Formed T false ∧ p.sites = []

theorem Plan.Plain.mono {p : Plan Θ X} {T T' : List Nat} (h : p.Plain T) (hT : ∀ t ∈ T, t ∈ T') :
    p.Plain T' := ⟨h.1.mono hT id, h.2⟩

theorem plain_seq {p q : Plan Θ X} {T : List Nat} : (Plan.seq p q).Plain T ↔ p.Plain T ∧ q.Plain T := by
  simp only [Plan.Plain, Plan.Formed, Plan.sites, List.append_eq_nil_iff]
  exact ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩

theorem present_plain {T : List Nat} {p : Plan Θ X} : ∀ {ops : List (Operand Θ X)},
    (∀ o ∈ ops, o.plan.Plain T) → p.Plain T → (present ops p).Plain T
  | [], _, h => h
  | o :: _, h, hp => plain_seq.2 ⟨h o List.mem_cons_self,
      present_plain (fun o' h' => h o' (List.mem_cons_of_mem _ h')) hp⟩

theorem delivered_plain {p : Plan Θ X} {n : Nat} {o : Option Opd} {T : List Nat} (h : p.Plain T) :
    (deliver n p o).Plain (n :: T) :=
  plain_seq.2 ⟨h.mono fun _ ht => List.mem_cons_of_mem _ ht, List.mem_cons_self, rfl⟩

mutual

/-- The plan of an evaluation has no transfer out of itself and registers nothing (B1.7, first judgment). -/
theorem Src.elab_plain : ∀ (s : Src Θ) (n : Nat) {t : Plan Θ X × Option Opd × Nat}, s.elab n = some t →
    t.1.Plain []
  | .value _ _, n, t, h => by cases h; exact ⟨⟨trivial, trivial⟩, rfl⟩
  | .name _, n, t, h | .part _ _, n, t, h => by cases h; exact ⟨trivial, rfl⟩
  | .pure f sl args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, ha, os, -, rfl⟩ := h
    exact present_plain (args.elab_plain n ha) ⟨⟨trivial, trivial⟩, rfl⟩
  | .op f args, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, ha, os, -, rfl⟩ := h
    exact present_plain (args.elab_plain n ha) ⟨⟨trivial, trivial⟩, rfl⟩
  | .cas x sc fl q args a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨pa, hpa, pb, hpb, h⟩ := h
      split at h
      · cases h
        have h₁ := delivered_plain (n := u.2) (o := pa.2.1) (a.elab_plain _ hpa)
        have h₂ := delivered_plain (n := u.2) (o := pb.2.1) (b.elab_plain _ hpb)
        exact present_plain (args.elab_plain n ha)
          ⟨⟨⟨h₂.1, trivial⟩, h₁.1⟩, by simp [Plan.sites, h₁.2, h₂.2]⟩
      · cases h
    · cases h
  | .select c a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pt, hpt, ot, -, pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
      have h₁ := delivered_plain (n := pt.2.2) (o := pa.2.1) (a.elab_plain _ hpa)
      have h₂ := delivered_plain (n := pt.2.2) (o := pb.2.1) (b.elab_plain _ hpb)
      exact plain_seq.2 ⟨c.elab_plain _ hpt, ⟨h₁.1, h₂.1⟩, by simp [Plan.sites, h₁.2, h₂.2]⟩
    · cases h
  | .bind x a b, n, t, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
    · cases h
      have h₁ := delivered_plain (n := n) (o := pa.2.1) (a.elab_plain _ hpa)
      exact plain_seq.2 ⟨⟨h₁.1, h₁.2⟩, b.elab_plain _ hpb⟩

theorem Args.elab_plain : ∀ (args : Args Θ) (n : Nat) {t : List (Operand Θ X) × Nat}, args.elab n = some t →
    ∀ o ∈ t.1, o.plan.Plain []
  | .nil, n, t, h => by cases h; simp
  | .cons slot s rest, n, t, h => by
    simp only [Args.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ps, hps, o, -, r, hr, rfl⟩ := h
    intro o' ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact s.elab_plain _ hps
    · exact rest.elab_plain _ hr o' ho

end

/-- The targets of the plan for the loops `T` (B2.6.1). -/
def loopTargets (T : List (Nat × Bool)) : List Nat := T.flatMap fun x => [breakAt x.1, continueAt x.1]

theorem jump_target {T : List (Nat × Bool)} {t : Jump} (h : t.loop ∈ T.map (·.1)) :
    t.way.target ∈ loopTargets T := by
  obtain ⟨x, hx, hl⟩ := List.mem_map.1 h
  refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
  unfold Jump.way; dsimp only; split <;> simp [hl]

/-- What the elaboration forms: a plan formed under the targets `U`, which registers nothing outside a lexical
scope. -/
def FormedIn (T : List (Nat × Bool)) (κ : Option (List Nat)) (p : Plan Θ X) : Prop :=
  p.Formed (loopTargets T) κ.isSome ∧ (κ = none → p.sites = [])

theorem FormedIn.plain {T : List (Nat × Bool)} {p : Plan Θ X} (h : FormedIn T none p) :
    p.Plain (loopTargets T) := ⟨h.1, h.2 rfl⟩

theorem Plan.Plain.formedIn {T : List (Nat × Bool)} {p : Plan Θ X} (h : p.Plain (loopTargets T))
    (κ : Option (List Nat)) : FormedIn T κ p := ⟨h.1.mono (fun _ h => h) (by simp), fun _ => h.2⟩

theorem exit_plain {T : List Nat} {w : Way} {o : Option Opd} (h : w.target ∈ T) :
    (Plan.exit w o : Plan Θ X).Plain T := ⟨h, rfl⟩

/-- A scope or region that registers nothing in the enclosing one. -/
theorem scope_plain {T : List Nat} {L : Layout} {J : Nat} {r : Bool} {xs : List Nat} {p : Plan Θ X}
    (h : p.Formed T (!r)) (hs : p.sites.Nodup) (hr : r = true → p.sites = []) :
    (Plan.scope (L.decl J r xs) p).Plain T := by
  refine ⟨⟨by simpa [Layout.decl] using h, fun _ => hs⟩, ?_⟩
  cases r with
  | false => rfl
  | true => simp [Plan.sites, Layout.decl, hr rfl]

theorem block_plain {T : List Nat} {J : Nat} {x : Option Nat} {p : Plan Θ X} (h : p.Plain (J :: T)) :
    (Plan.block J x p).Plain T := h

theorem region_plain {T : List Nat} {L : Layout} {J : Nat} {r : Bool} {xs : List Nat} {p : Plan Θ X}
    (h : p.Plain T) : (Plan.scope (L.decl J r xs) p).Plain T :=
  scope_plain (h.1.mono (fun _ h => h) (by simp)) (by rw [h.2]; exact List.nodup_nil) fun _ => h.2

theorem loop_plain {T : List Nat} {p : Plan Θ X} (h : p.Plain T) : (Plan.loop p).Plain T := h

theorem cond_plain {T : List Nat} {t : Opd} {p : Plan Θ X} (h : p.Plain T) :
    (Plan.cond t p .skip).Plain T := ⟨⟨h.1, trivial⟩, by simp [Plan.sites, h.2]⟩

theorem evalIn_plain {L : Layout} {s : Src Θ} {t : Plan Θ X × Fate} (h : evalIn L s = some t) :
    t.1.Plain [] := by
  simp only [evalIn, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact block_plain (region_plain (plain_seq.2 ⟨(s.elab_plain _ hu).mono (by simp),
    exit_plain List.mem_cons_self⟩))

mutual

/-- B2.6.1, B2.7.1–3: an elaborated plan is formed. Its transfers have an active target of the same invocation,
which is a loop whose body encloses the site; its introductions and registrations have an enclosing
scope; its registration sites are distinct; its deferred bodies have no target outside themselves. -/
theorem Stmt.elab_formed : ∀ (c : Stmt Θ) {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat}
    {t : Plan Θ X × Fate × List Nat}, c.elab T κ Γ = some t → FormedIn T κ t.1
  | .nop, T, κ, Γ, t, h => by cases h; exact ⟨trivial, fun _ => rfl⟩
  | .trap, T, κ, Γ, t, h => by cases h; exact ⟨trivial, fun _ => rfl⟩
  | .leaf L s, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, rfl⟩ := h
    exact ((evalIn_plain hu).mono (by simp)).formedIn κ
  | .seq a b, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    have ha := a.elab_formed ha
    have hb := b.elab_formed hb
    exact ⟨⟨ha.1, hb.1⟩, fun h => by simp [Plan.sites, ha.2 h, hb.2 h]⟩
  | .decl x c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨pc, hc, ⟨hκ, -, -⟩, h⟩ := h
    cases h
    have hc := (c.elab_formed hc).plain.formedIn κ
    exact ⟨⟨hc.1, hκ⟩, fun h => by simp [Plan.sites, hc.2 h]⟩
  | .place x p, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨hp, -⟩, rfl⟩ := h
    exact ⟨by cases κ <;> simp_all [Plan.Formed], fun _ => rfl⟩
  | .placeInit x p L s, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨hp, -, -⟩, u, hu, rfl⟩ := h
    have hu := ((evalIn_plain hu).mono (T' := loopTargets T) (by simp)).formedIn κ
    exact ⟨⟨hu.1, by cases κ <;> simp_all [Plan.Formed]⟩, fun h => by simp [Plan.sites, hu.2 h]⟩
  | .block L c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, hs, rfl⟩ := h
    have hc := c.elab_formed hc
    have hp : (Plan.seq pc.1 (.exit (fallTo (joinAt L.id)) pc.2.1.opd)).Formed
        (joinAt L.id :: loopTargets T) true :=
      ⟨hc.1.mono (fun _ h => List.mem_cons_of_mem _ h) (by simp), List.mem_cons_self⟩
    exact Plan.Plain.formedIn (block_plain (scope_plain (r := false) hp
      (by simpa [Plan.sites] using hs) (by simp))) κ
  | .ite j c a b, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, f, -, pc, hc, rfl⟩ := h
    have deliver : ∀ {p : Plan Θ X} {o}, p.Plain (loopTargets T) →
        (Plan.seq p (.exit (fallTo (joinAt j)) o)).Plain (joinAt j :: loopTargets T) := fun h =>
      plain_seq.2 ⟨h.mono fun _ h => List.mem_cons_of_mem _ h, exit_plain List.mem_cons_self⟩
    exact Plan.Plain.formedIn (block_plain (plain_seq.2
      ⟨c.plan_plain (fun _ h => List.mem_cons_of_mem _ h) (deliver (a.elab_formed ha).plain) hc,
        deliver (b.elab_formed hb).plain⟩)) κ
  | .sel j L s as, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, pa, ha, rfl⟩ := h
    exact Plan.Plain.formedIn (block_plain (region_plain (plain_seq.2
      ⟨(s.elab_plain _ hu).mono (by simp), as.elab_plain ha⟩))) κ
  | .loop ℓ v L I c els prog body, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, pb, hb, pe, he, pp, hp, ⟨hs, -⟩, pc, hc, rfl⟩ := h
    have hb := body.elab_formed hb
    have up : ∀ t ∈ loopTargets T, t ∈ breakAt ℓ :: loopTargets T := fun _ h => List.mem_cons_of_mem _ h
    have up' : ∀ t ∈ loopTargets T, t ∈ continueAt ℓ :: breakAt ℓ :: loopTargets T := fun _ h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    have hbody : (Plan.scope (I.decl (continueAt ℓ) false pb.2.2)
        (.seq pb.1 (.exit (fallTo (continueAt ℓ)) none))).Plain (continueAt ℓ :: breakAt ℓ :: loopTargets T) :=
      scope_plain (r := false) ⟨hb.1.mono (fun t h => by
        simp only [loopTargets, List.flatMap_cons, List.cons_append, List.nil_append, List.mem_cons] at h ⊢
        rcases h with h | h | h
        · exact .inr (.inl h)
        · exact .inl h
        · exact .inr (.inr h)) (by simp), List.mem_cons_self⟩ (by simpa [Plan.sites] using hs) (by simp)
    have hcycle : (Plan.seq (.block (continueAt ℓ) none (.seq pc
        (.seq pe.1 (.exit (fallTo (breakAt ℓ)) pe.2.1.opd)))) pp.1).Plain (breakAt ℓ :: loopTargets T) :=
      plain_seq.2 ⟨block_plain (plain_seq.2 ⟨c.plan_plain up' hbody hc, plain_seq.2
        ⟨(els.elab_formed he).plain.mono up', exit_plain (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩),
        (prog.elab_formed hp).plain.mono up⟩
    exact Plan.Plain.formedIn (block_plain (region_plain (loop_plain hcycle))) κ
  | .jump t', T, κ, Γ, t, h => by
    obtain ⟨ht, h⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = _ from h)
    cases h
    refine (exit_plain (jump_target ?_)).formedIn κ
    revert ht; split
    · exact fun h => List.mem_map.2 ⟨_, h, rfl⟩
    · exact id
  | .jumpWith t' c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨⟨-, ht⟩, pc, hc, -, rfl⟩ := h
    exact Plan.Plain.formedIn (plain_seq.2 ⟨(c.elab_formed hc).plain,
      exit_plain (jump_target (List.mem_map.2 ⟨_, ht, rfl⟩))⟩) κ
  | .defer k err caps c, T, κ, Γ, t, h => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨⟨hκ, -⟩, pc, hc, rfl⟩ := h
    have hc := (c.elab_formed hc).plain
    exact ⟨⟨hκ, hc.1.mono (by simp [loopTargets]) (by simp), fun _ => by simp [hc.2]⟩,
      fun h => (by simp [h] at hκ)⟩

theorem Test.plan_plain : ∀ (c : Test Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {k p : Plan Θ X}
    {U : List Nat}, (∀ t ∈ loopTargets T, t ∈ U) → k.Plain U → c.plan T Γ J k = some p → p.Plain U
  | .always, T, Γ, J, k, p, U, _, hk, h => by cases h; exact hk
  | .test c, T, Γ, J, k, p, U, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact plain_seq.2 ⟨(c.elab_formed hc).plain.mono hU, cond_plain hk⟩
  | .held L s, T, Γ, J, k, p, U, hU, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, t, ht, o, -, rfl⟩ := h
    exact region_plain (plain_seq.2 ⟨(s.elab_plain _ ht).mono (by simp), cond_plain hk⟩)
  | .bind L x c, T, Γ, J, k, p, U, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    have hc := (c.elab_formed hc).plain.mono hU
    exact scope_plain (r := false) ⟨hc.1.mono (fun _ h => h) (by simp), rfl, hk.1.mono (fun _ h => h) (by simp)⟩
      (by simp [Plan.sites, hc.2, hk.2]) (by simp)
  | .and a b, T, Γ, J, k, p, U, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff] at h
    obtain ⟨pb, hb, ha⟩ := h
    exact a.plan_plain hU (b.plan_plain hU hk hb) ha
  | .or j a b, T, Γ, J, k, p, U, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    have hU' : ∀ t ∈ loopTargets T, t ∈ joinAt j :: elseAt j :: U := fun t h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hU t h))
    exact block_plain (plain_seq.2 ⟨block_plain (plain_seq.2 ⟨a.plan_plain hU' (exit_plain List.mem_cons_self) ha,
      plain_seq.2 ⟨b.plan_plain hU' (exit_plain List.mem_cons_self) hb,
        exit_plain (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩), hk.mono fun _ h => List.mem_cons_of_mem _ h⟩)
  | .orBind j L y x₁ x₂ a b, T, Γ, J, k, p, U, hU, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, pa, ha, pb, hb, rfl⟩ := h
    have hU' : ∀ t ∈ loopTargets T, t ∈ joinAt j :: elseAt j :: U := fun t h =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hU t h))
    exact block_plain (plain_seq.2 ⟨block_plain (plain_seq.2 ⟨a.plan_plain hU' (exit_plain List.mem_cons_self) ha,
      plain_seq.2 ⟨b.plan_plain hU' (exit_plain List.mem_cons_self) hb,
        exit_plain (List.mem_cons_of_mem _ List.mem_cons_self)⟩⟩),
      scope_plain (r := false) ⟨rfl, hk.1.mono (fun _ h => List.mem_cons_of_mem _ h) (by simp)⟩
        (by simp [Plan.sites, hk.2]) (by simp)⟩)

theorem Arms.elab_plain : ∀ (as : Arms Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat}
    {t : Plan Θ X × Fate}, as.elab T Γ J = some t → t.1.Plain (J :: loopTargets T)
  | .last c, T, Γ, J, t, h => by
    simp only [Arms.elab, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, rfl⟩ := h
    exact plain_seq.2 ⟨(c.elab_formed hc).plain.mono fun _ h => List.mem_cons_of_mem _ h,
      exit_plain List.mem_cons_self⟩
  | .cons a c rest, T, Γ, J, t, h => by
    simp only [Arms.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, pr, hr, f, -, pt, ht, rfl⟩ := h
    exact plain_seq.2 ⟨a.plan_plain (fun _ h => List.mem_cons_of_mem _ h) (plain_seq.2
      ⟨(c.elab_formed hc).plain.mono fun _ h => List.mem_cons_of_mem _ h, exit_plain List.mem_cons_self⟩) ht,
      rest.elab_plain hr⟩

end

/-! ## The result contracts of the elaborated plans (B2.4.2, B2.6.2) -/

/-- The plan has no normal completion by its form: it ends by a transfer, a stop or a repetition. -/
def Plan.leaves : Plan Θ X → Bool
  | .exit _ _ | .trap | .loop _ => true
  | .seq p q => p.leaves || q.leaves
  | .cond _ p q => p.leaves && q.leaves
  | .scope _ p => p.leaves
  | _ => false

theorem leaves_sound {p : Plan Θ X} (hl : p.leaves = true) {s : Option Nat} {is : List (Item Θ X)}
    {R : List (Action Θ X)} {e : Leave} (h : Path s p is R e) : e ≠ .normal := by
  induction p generalizing s is R e with
  | exit => cases h <;> simp
  | trap => cases h; simp
  | loop p => exact loop_path (M := fun _ _ e => e ≠ .normal) (by simp) (fun h _ => h) (fun _ h => h) h
  | seq p q ihp ihq =>
    cases h with
    | cut => simp
    | seqLeft he _ => exact he
    | seqRight h h' =>
      simp only [Plan.leaves, Bool.or_eq_true] at hl
      rcases hl with hl | hl
      · exact absurd rfl (ihp hl h)
      · exact ihq hl h'
  | cond t p q ihp ihq =>
    simp only [Plan.leaves, Bool.and_eq_true] at hl
    cases h with
    | cut => simp
    | condTrue h => exact ihp hl.1 h
    | condFalse h => exact ihq hl.2 h
  | scope d p ih =>
    cases h with
    | cut => simp
    | scopeCut => simp
    | @scope _ _ _ _ _ _ w b hp _ =>
      have := ih hl hp
      cases b with
      | true => exact this
      | false => simp
  | _ => cases hl

/-- Each transfer to a target that binds a result carries one, and what such a target encloses has no normal
completion, which would supply none (B2.6.2): `T` gives the enclosing targets, with whether they bind a
result. -/
def Plan.Supplies : List (Nat × Bool) → Plan Θ X → Prop
  | T, .op _ _ p q | T, .seq p q | T, .cond _ p q | T, .edge _ p q => p.Supplies T ∧ q.Supplies T
  | T, .loop p | T, .scope _ p => p.Supplies T
  | T, .block ℓ x p => p.Supplies ((ℓ, x.isSome) :: T) ∧ (x.isSome = true → p.leaves = true)
  | T, .exit w o => T.lookup w.target = some true → o.isSome = true
  | _, .register _ p => p.Supplies []
  | _, _ => True

/-- The two environments of targets ask for the same results of the source transfers and of the completions at
`J`. -/
def Keeps (J : Nat) (U U' : List (Nat × Bool)) : Prop :=
  (∀ ℓ, U'.lookup (breakAt ℓ) = U.lookup (breakAt ℓ) ∧ U'.lookup (continueAt ℓ) = U.lookup (continueAt ℓ)) ∧
    U'.lookup J = U.lookup J

/-- The environment `U` of the plan asks the transfers to the loops `T` for their results. -/
def Asks (T U : List (Nat × Bool)) : Prop := ∀ x ∈ T, U.lookup (breakAt x.1) = some x.2 ∧
  U.lookup (continueAt x.1) = some false

theorem Asks.keeps {T U U' : List (Nat × Bool)} {J : Nat} (h : Asks T U) (hk : Keeps J U U') : Asks T U' :=
  fun x hx => by rw [(hk.1 x.1).1, (hk.1 x.1).2]; exact h x hx

theorem lookup_ne {n m : Nat} {b : Bool} {U : List (Nat × Bool)} (h : n ≠ m) :
    ((m, b) :: U).lookup n = U.lookup n := by
  rw [List.lookup_cons, show (n == m) = false from beq_false_of_ne h]

theorem lookup_eq {n : Nat} {b : Bool} {U : List (Nat × Bool)} : ((n, b) :: U).lookup n = some b := by
  rw [List.lookup_cons, beq_self_eq_true]

theorem Asks.inner {T U : List (Nat × Bool)} (h : Asks T U) {n : Nat} {b : Bool}
    (hn : ∀ ℓ, breakAt ℓ ≠ n ∧ continueAt ℓ ≠ n) : Asks T ((n, b) :: U) := fun x hx => by
  rw [lookup_ne (hn _).1, lookup_ne (hn _).2]; exact h x hx

theorem join_ne (j : Nat) : ∀ ℓ, breakAt ℓ ≠ joinAt j ∧ continueAt ℓ ≠ joinAt j := by
  intro ℓ; unfold breakAt continueAt joinAt; omega

theorem else_ne (j : Nat) : ∀ ℓ, breakAt ℓ ≠ elseAt j ∧ continueAt ℓ ≠ elseAt j := by
  intro ℓ; unfold breakAt continueAt elseAt; omega

theorem Keeps.refl (J : Nat) (U : List (Nat × Bool)) : Keeps J U U := ⟨fun _ => ⟨rfl, rfl⟩, rfl⟩

theorem Keeps.trans {J : Nat} {U U' U'' : List (Nat × Bool)} (h : Keeps J U U') (h' : Keeps J U' U'') :
    Keeps J U U'' :=
  ⟨fun ℓ => ⟨(h'.1 ℓ).1.trans (h.1 ℓ).1, (h'.1 ℓ).2.trans (h.1 ℓ).2⟩, h'.2.trans h.2⟩

theorem Keeps.inner {J j : Nat} {b : Bool} (hJ : J ≠ elseAt j) (U : List (Nat × Bool)) :
    Keeps J U ((elseAt j, b) :: U) :=
  ⟨fun ℓ => ⟨lookup_ne (else_ne j ℓ).1, lookup_ne (else_ne j ℓ).2⟩, lookup_ne hJ⟩

theorem present_supplies {U : List (Nat × Bool)} {p : Plan Θ X} : ∀ {ops : List (Operand Θ X)},
    (∀ o ∈ ops, o.plan.Supplies U) → p.Supplies U → (present ops p).Supplies U
  | [], _, h => h
  | o :: _, h, hp => ⟨h o List.mem_cons_self,
      present_supplies (fun o' h' => h o' (List.mem_cons_of_mem _ h')) hp⟩

theorem delivered_supplies {p : Plan Θ X} {n : Nat} {b : Bool} {o : Option Opd} {U : List (Nat × Bool)}
    (h : p.Supplies ((n, b) :: U)) (ho : b = true → o.isSome = true) :
    (deliver n p o).Supplies ((n, b) :: U) := by
  refine ⟨h, fun hl => ho ?_⟩
  rw [show ((n : Way).target) = n from rfl, lookup_eq] at hl
  exact Option.some.inj hl

mutual

theorem Src.elab_supplies : ∀ (s : Src Θ) (n : Nat) {t : Plan Θ X × Option Opd × Nat} (U : List (Nat × Bool)),
    s.elab n = some t → t.1.Supplies U
  | .value _ _, n, t, U, h => by cases h; exact ⟨trivial, trivial⟩
  | .name _, n, t, U, h | .part _ _, n, t, U, h => by cases h; exact trivial
  | .pure f sl args, n, t, U, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, ha, os, -, rfl⟩ := h
    exact present_supplies (args.elab_supplies n U ha) ⟨trivial, trivial⟩
  | .op f args, n, t, U, h => by
    simp only [Src.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨u, ha, os, -, rfl⟩ := h
    exact present_supplies (args.elab_supplies n U ha) ⟨trivial, trivial⟩
  | .cas x sc fl q args a b, n, t, U, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨u, ha, h⟩ := h
    split at h
    · simp only [Option.bind_eq_some_iff] at h
      obtain ⟨pa, hpa, pb, hpb, h⟩ := h
      split at h
      · rename_i hv
        cases h
        exact present_supplies (args.elab_supplies n U ha)
          ⟨⟨⟨delivered_supplies (b.elab_supplies _ _ hpb) (by simp [← hv]), trivial⟩,
            delivered_supplies (a.elab_supplies _ _ hpa) (by simp)⟩, fun _ => by simp [Plan.leaves, deliver]⟩
      · cases h
    · cases h
  | .select c a b, n, t, U, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pt, hpt, ot, -, pa, hpa, pb, hpb, h⟩ := h
    split at h
    · rename_i hv
      cases h
      exact ⟨c.elab_supplies _ U hpt, ⟨delivered_supplies (a.elab_supplies _ _ hpa) (by simp),
        delivered_supplies (b.elab_supplies _ _ hpb) (by simp [← hv])⟩, fun _ => by simp [Plan.leaves, deliver]⟩
    · cases h
  | .bind x a b, n, t, U, h => by
    simp only [Src.elab, Option.bind_eq_some_iff] at h
    obtain ⟨pa, hpa, pb, hpb, h⟩ := h
    split at h
    · cases h
    · rename_i hv
      cases h
      refine ⟨⟨delivered_supplies (a.elab_supplies _ _ hpa) fun hx => ?_, fun _ => by simp [Plan.leaves, deliver]⟩,
        b.elab_supplies _ U hpb⟩
      cases ho : pa.2.1 with
      | none => exact absurd ⟨by simpa using hx, ho⟩ hv
      | some o => rfl

theorem Args.elab_supplies : ∀ (args : Args Θ) (n : Nat) {t : List (Operand Θ X) × Nat} (U : List (Nat × Bool)),
    args.elab n = some t → ∀ o ∈ t.1, o.plan.Supplies U
  | .nil, n, t, U, h => by cases h; simp
  | .cons slot s rest, n, t, U, h => by
    simp only [Args.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨ps, hps, o, -, r, hr, rfl⟩ := h
    intro o' ho
    rcases List.mem_cons.1 ho with rfl | ho
    · exact s.elab_supplies _ U hps
    · exact rest.elab_supplies _ U hr o' ho

end

theorem evalIn_supplies {L : Layout} {s : Src Θ} {t : Plan Θ X × Fate} (h : evalIn L s = some t)
    (U : List (Nat × Bool)) : t.1.Supplies U := by
  simp only [evalIn, Option.map_eq_some_iff] at h
  obtain ⟨u, hu, rfl⟩ := h
  exact ⟨⟨s.elab_supplies _ _ hu, fun hl => by
    rw [show (fallTo (joinAt L.id)).target = joinAt L.id from rfl, lookup_eq] at hl
    simpa using hl⟩, fun _ => by simp [Plan.leaves]⟩

/-- The delivery of a construction to an end that asks for the result of `f` (B2.4.2, B2.6.2). -/
theorem exit_supplies {f g : Fate} {J : Nat} {U : List (Nat × Bool)} (h : U.lookup J = some f.dest.isSome)
    (hf : g = f ∨ g = .never) : (Plan.exit (fallTo J) g.opd : Plan Θ X).Supplies U := by
  intro hl
  rw [show (fallTo J).target = J from rfl, h] at hl
  cases f <;> rcases hf with rfl | rfl <;> simp_all [Fate.dest, Fate.opd]

theorem Fate.both_left {f g r : Fate} (h : f.both g = some r) : f = r ∨ f = .never := by
  cases f <;> cases g <;> simp_all [Fate.both]

theorem Fate.both_right {f g r : Fate} (h : f.both g = some r) : g = r ∨ g = .never := by
  cases f <;> cases g <;> simp_all [Fate.both]

theorem arms_leave : ∀ (as : Arms Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {t : Plan Θ X × Fate},
    as.elab T Γ J = some t → t.1.leaves = true
  | .last c, T, Γ, J, t, h => by
    simp only [Arms.elab, Option.map_eq_some_iff] at h
    obtain ⟨pc, -, rfl⟩ := h
    simp [Plan.leaves]
  | .cons a c rest, T, Γ, J, t, h => by
    simp only [Arms.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pc, -, pr, hr, f, -, pt, -, rfl⟩ := h
    simp [Plan.leaves, arms_leave rest hr]

mutual

/-- B2.4.2, B2.6.2: in an elaborated plan, each path that reaches a continuation which requires a result supplies
one; an alternative that leaves elsewhere owes none. -/
theorem Stmt.elab_supplies : ∀ (c : Stmt Θ) {T : List (Nat × Bool)} {κ : Option (List Nat)} {Γ : List Nat}
    {t : Plan Θ X × Fate × List Nat} {U : List (Nat × Bool)}, c.elab T κ Γ = some t → Asks T U → t.1.Supplies U
  | .nop, T, κ, Γ, t, U, h, _ => by cases h; exact trivial
  | .trap, T, κ, Γ, t, U, h, _ => by cases h; exact trivial
  | .leaf L s, T, κ, Γ, t, U, h, _ => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, rfl⟩ := h
    exact evalIn_supplies hu U
  | .seq a b, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    exact ⟨a.elab_supplies ha hU, b.elab_supplies hb hU⟩
  | .decl x c, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some] at h
    obtain ⟨pc, hc, -, h⟩ := h
    cases h
    exact ⟨c.elab_supplies hc hU, trivial⟩
  | .place x p, T, κ, Γ, t, U, h, _ => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact trivial
  | .placeInit x p L s, T, κ, Γ, t, U, h, _ => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, rfl⟩ := h
    exact ⟨evalIn_supplies hu U, trivial⟩
  | .block L c, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact ⟨⟨c.elab_supplies hc (hU.inner (join_ne _)), exit_supplies lookup_eq (.inl rfl)⟩,
      fun _ => by simp [Plan.leaves]⟩
  | .ite j c a b, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, f, hf, pc, hc, rfl⟩ := h
    have hU₁ : Asks T ((joinAt j, f.dest.isSome) :: U) := hU.inner (join_ne _)
    refine ⟨⟨c.plan_supplies (jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)) hU₁ ?_ hc,
      b.elab_supplies hb hU₁, exit_supplies lookup_eq (Fate.both_right hf)⟩, fun _ => by simp [Plan.leaves]⟩
    exact fun U' hk => ⟨a.elab_supplies ha (hU₁.keeps hk),
      exit_supplies (hk.2.trans lookup_eq) (Fate.both_left hf)⟩
  | .sel j L s as, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, u, hu, pa, ha, rfl⟩ := h
    exact ⟨⟨s.elab_supplies _ _ hu, as.elab_supplies (jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)) (.inl rfl) ha
      (hU.inner (join_ne _)) lookup_eq⟩, fun _ => by simp [Plan.leaves, arms_leave as ha]⟩
  | .loop ℓ v L I c els prog body, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.ite_none_left_eq_some, Option.ite_none_right_eq_some,
      Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨hℓ, pb, hb, pe, he, pp, hp, ⟨-, hv⟩, pc, hc, rfl⟩ := h
    have hd : ((if v then some res else none : Option Nat)).isSome = v := by cases v <;> rfl
    have hbc : breakAt ℓ ≠ continueAt ℓ := by unfold breakAt continueAt; omega
    have hne : ∀ x ∈ T, x.1 ≠ ℓ := fun x hx h => hℓ (List.mem_map.2 ⟨x, hx, h⟩)
    have far : ∀ {m}, m ≠ ℓ → (breakAt m ≠ breakAt ℓ ∧ continueAt m ≠ breakAt ℓ) ∧
        breakAt m ≠ continueAt ℓ ∧ continueAt m ≠ continueAt ℓ := by
      intro m h; unfold breakAt continueAt; omega
    have hU₁ : Asks T ((breakAt ℓ, v) :: U) := fun x hx => by
      rw [lookup_ne (far (hne x hx)).1.1, lookup_ne (far (hne x hx)).1.2]; exact hU x hx
    have hU₂ : Asks T ((continueAt ℓ, false) :: (breakAt ℓ, v) :: U) := fun x hx => by
      rw [lookup_ne (far (hne x hx)).2.1, lookup_ne (far (hne x hx)).2.2]; exact hU₁ x hx
    have hU₃ : Asks ((ℓ, v) :: T) ((continueAt ℓ, false) :: (breakAt ℓ, v) :: U) := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨by rw [lookup_ne hbc, lookup_eq], lookup_eq⟩
      · exact hU₂ x hx
    refine ⟨?_, fun _ => rfl⟩
    rw [hd]
    refine ⟨⟨⟨c.plan_supplies (jump_ne (ℓ := ℓ) (.inl rfl)) hU₂ ?_ hc, els.elab_supplies he hU₂,
      fun hl => ?_⟩, by simp⟩, prog.elab_supplies hp hU₁⟩
    · refine fun U' hk => ⟨body.elab_supplies hb (hU₃.keeps hk), fun hl => ?_⟩
      rw [show (fallTo (continueAt ℓ)).target = continueAt ℓ from rfl, hk.2, lookup_eq] at hl
      cases hl
    · rw [show (fallTo (breakAt ℓ)).target = breakAt ℓ from rfl, lookup_ne hbc, lookup_eq] at hl
      cases hl
      cases hf : pe.2.1 <;> simp_all [Fate.fits, Fate.opd]
  | .jump t', T, κ, Γ, t, U, h, hU => by
    obtain ⟨ht, h⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = _ from h)
    cases h
    intro hl
    exfalso
    revert ht
    split
    · rename_i hb
      intro ht
      rw [show t'.way.target = breakAt t'.loop from by simp [Jump.way, hb], (hU _ ht).1] at hl
      cases hl
    · rename_i hb
      intro ht
      obtain ⟨x, hx, hl'⟩ := List.mem_map.1 ht
      rw [show t'.way.target = continueAt t'.loop from by simp [Jump.way, hb], ← hl', (hU x hx).2] at hl
      cases hl
  | .jumpWith t' c, T, κ, Γ, t, U, h, hU => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨-, pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_supplies hc hU, fun _ => rfl⟩
  | .defer k err caps c, T, κ, Γ, t, U, h, _ => by
    simp only [Stmt.elab, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at h
    obtain ⟨-, pc, hc, rfl⟩ := h
    exact c.elab_supplies (U := []) hc (by simp [Asks])

theorem Test.plan_supplies : ∀ (c : Test Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat} {k p : Plan Θ X}
    {U : List (Nat × Bool)}, (∀ j, J ≠ elseAt j) → Asks T U → (∀ U', Keeps J U U' → k.Supplies U') →
    c.plan T Γ J k = some p → p.Supplies U
  | .always, T, Γ, J, k, p, U, _, _, hk, h => by cases h; exact hk U (.refl J U)
  | .test c, T, Γ, J, k, p, U, _, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_supplies hc hU, hk U (.refl J U), trivial⟩
  | .held L s, T, Γ, J, k, p, U, _, _, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, t, ht, o, -, rfl⟩ := h
    exact ⟨s.elab_supplies _ U ht, hk U (.refl J U), trivial⟩
  | .bind L x c, T, Γ, J, k, p, U, _, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨pc, hc, -, rfl⟩ := h
    exact ⟨c.elab_supplies hc hU, trivial, hk U (.refl J U)⟩
  | .and a b, T, Γ, J, k, p, U, hJ, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff] at h
    obtain ⟨pb, hb, ha⟩ := h
    exact a.plan_supplies hJ hU (fun U' h' => b.plan_supplies hJ (hU.keeps h')
      (fun U'' h'' => hk U'' (h'.trans h'')) hb) ha
  | .or j a b, T, Γ, J, k, p, U, hJ, hU, hk, h => by
    simp only [Test.plan, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pa, ha, pb, hb, rfl⟩ := h
    have hj := jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)
    have hU₁ : Asks T ((joinAt j, false) :: (elseAt j, false) :: U) := (hU.inner (else_ne j)).inner (join_ne j)
    have ends : ∀ U', Keeps (joinAt j) ((joinAt j, false) :: (elseAt j, false) :: U) U' →
        (Plan.exit (fallTo (joinAt j)) none : Plan Θ X).Supplies U' := fun U' hk hl => by
      rw [show (fallTo (joinAt j)).target = joinAt j from rfl, hk.2, lookup_eq] at hl; cases hl
    refine ⟨⟨⟨⟨a.plan_supplies hj hU₁ ends ha, b.plan_supplies hj hU₁ ends hb, fun hl => ?_⟩, by simp⟩,
      hk _ (.inner (hJ j) U)⟩, by simp⟩
    rw [show (fallTo (elseAt j)).target = elseAt j from rfl,
      lookup_ne (by unfold elseAt joinAt; omega), lookup_eq] at hl
    cases hl
  | .orBind j L y x₁ x₂ a b, T, Γ, J, k, p, U, hJ, hU, hk, h => by
    simp only [Test.plan, Option.ite_none_right_eq_some, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨-, pa, ha, pb, hb, rfl⟩ := h
    have hj := jump_ne (ℓ := 0) (.inr ⟨j, rfl⟩)
    have hU₁ : Asks T ((joinAt j, true) :: (elseAt j, false) :: U) := (hU.inner (else_ne j)).inner (join_ne j)
    have ends : ∀ x U', Keeps (joinAt j) ((joinAt j, true) :: (elseAt j, false) :: U) U' →
        (Plan.exit (fallTo (joinAt j)) (some (.var x)) : Plan Θ X).Supplies U' := fun _ _ _ _ => rfl
    refine ⟨⟨⟨⟨a.plan_supplies hj hU₁ (ends _) ha, b.plan_supplies hj hU₁ (ends _) hb,
      fun hl => ?_⟩, fun _ => by simp [Plan.leaves]⟩, trivial, hk _ (.inner (hJ j) U)⟩, by simp⟩
    rw [show (fallTo (elseAt j)).target = elseAt j from rfl,
      lookup_ne (by unfold elseAt joinAt; omega), lookup_eq] at hl
    cases hl

theorem Arms.elab_supplies : ∀ (as : Arms Θ) {T : List (Nat × Bool)} {Γ : List Nat} {J : Nat}
    {t : Plan Θ X × Fate} {f : Fate} {U : List (Nat × Bool)}, (∀ j, J ≠ elseAt j) → (t.2 = f ∨ t.2 = .never) →
    as.elab T Γ J = some t → Asks T U → U.lookup J = some f.dest.isSome → t.1.Supplies U
  | .last c, T, Γ, J, t, f, U, _, hf, h, hU, hl => by
    simp only [Arms.elab, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, rfl⟩ := h
    exact ⟨c.elab_supplies hc hU, exit_supplies hl hf⟩
  | .cons a c rest, T, Γ, J, t, f, U, hJ, hf, h, hU, hl => by
    simp only [Arms.elab, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
    obtain ⟨pc, hc, pr, hr, g, hg, pt, ht, rfl⟩ := h
    have up : ∀ {g'}, (g' = g ∨ g' = .never) → g' = f ∨ g' = .never := by
      rintro g' (rfl | rfl)
      · exact hf
      · exact .inr rfl
    refine ⟨a.plan_supplies hJ hU ?_ ht, rest.elab_supplies hJ (up (Fate.both_right hg)) hr hU hl⟩
    exact fun U' hk => ⟨c.elab_supplies hc (hU.keeps hk),
      exit_supplies (hk.2.trans hl) (up (Fate.both_left hg))⟩

end

end Ern.ControlFlow
