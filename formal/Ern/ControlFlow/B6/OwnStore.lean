import Ern.ControlFlow.B6.Literal
import Ern.ControlFlow.B5.Discipline

/-!
# B6 — correspondence checks on projected traces, and the discipline with own storage (B6.3.3, B6.3.4; B5.5.1, B5.5.2, B5.11.4)

Pure checks of block B6 on a plan and on the projected facts of its execution (`STrace`). They
read operations, operands and projected states; no kernel step, precondition or verdict of the
kernel, and no judgment of block B3, is in their dependency closure. A role is never taken as a
proof of the operation it names: every clause reads the operation.

* `witValid`, `needs`, `witOK`, `witTrace`: the witness correspondence of each exercised right
  (B4.4 `AuthorityWitness`; B5.11.4): for every right the operation exercises, a witness of the
  same authority (when the operation names it), the same mode and the same footprint, valid in the
  state before the step (active, own mode permitting the mode, footprint within the authority's);
  both sides of an `O4`; the stored authority and the `Modify` right on the target of an `O8`.
* `OwnSpec`, `ownCheck`: the correspondence of the own storage of an observation field (B6.3.4),
  its nine elements: protocol instance, activation and occurrence of the initializer (the key of
  both roles), the identity created by the acquisition of that occurrence, its owner frame equal
  to the current frame, its observation role destined to storage, the destination leaf the schema
  designates, the operands of the `O8`, and the resulting state (active, held by the leaf, anchored
  there, the leaf initialized). A refused `O8` request is checked on its operands and the state
  before it; an interruption before the `O8` makes no storage due.
* `Role6`, `AStep6`, `dueOK6`, `desigDisc6`: the designation discipline of block B5 with the own
  storage as a fourth end: the reservation of `&x` ends by its own `O8`, at its step, and by no
  other step. `desigDisc6_lift`: on plans of block B5 (which have no store end), it is `desigDisc`.
* `annot6`, `discipline6`: the annotation of a projected trace by the keys of its roles and the
  identities its acquisitions created.

Not represented by these checks: the exercisability of a witness through its chain of holders
(S1 §43, checked by the kernel at each step), the rights of `O5`, `O6`, `O7`, `O12`–`O16` and of
`writeShared` (no witness is required of them), the token of `O13` (S1 §70.2: not an authority
designation, so no witness and no designation is read on it), the representation of values.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (KOp KMode PStep AWit)
open Ern.ControlFlow.B5 (RKey Role EndKind AStep stepDesig depthStep desigDisc dueOK desigFrom
  acquisitions)

/-! ## Witness correspondence -/

/-- **A witness is valid in a state** (B4.4; S1 §42): its authority exists and is active, its own
mode permits the witnessed mode, and the witnessed footprint lies within its footprint. -/
def witValid (v : View) (w : AWit Nat) : Bool :=
  match v.auths[w.auth]? with
  | some y => y.active && (w.mode == .observe || y.mode == .modify) && w.fp.all (y.fp.contains ·)
  | none => false

/-- **The rights an operation exercises** (S1 §60, §61, §62, §63, §65, §66, §67), read on the
operation and on the state before it: the authority when the operation names it, the mode, the
footprint. `none` when the state lacks a fact the operation needs. -/
def needs (v : View) : KOp Nat → Option (List (Option Nat × KMode × List Nat))
  | .derive s r m => some [(some s, m, r)]
  | .split s rs => some [(some s, .modify, rs.flatten)]
  | .release a => (v.auths[a]?).map fun y => [(some a, y.mode, y.fp)]
  | .transfer s d => do return [(none, .modify, ← v.fps[s]?), (none, .modify, ← v.fps[d]?)]
  | .read a ls => some [(some a, .observe, ls)]
  | .write a ls => some [(some a, .modify, ls)]
  | .store a p => do
    let y ← v.auths[a]?
    return [(some a, y.mode, y.fp), (none, .modify, ← v.fps[p]?)]
  | _ => some []

/-- **The witnesses of a step correspond to its operation** (B4.4; B5.11.4): every exercised right
has a witness of the same authority (when named), mode and footprint, and every witness is valid
in the state before the step. -/
def witOK (v : View) (x : PStep Nat) : Bool :=
  match needs v x.op with
  | none => false
  | some ns =>
    ns.all (fun n => x.wit.any fun w =>
      (match n.1 with | some a => w.auth == a | none => true) && w.mode == n.2.1 && w.fp == n.2.2) &&
    x.wit.all (witValid v)

/-- **Witness correspondence on a trace** (B5.11.4): every accepted step, and the refused request
if any, passes `witOK` in the state before it. -/
def witTrace (t : STrace) : Bool :=
  ((List.range t.steps.length).all fun i =>
    match t.steps[i]? with
    | some (st, _, _) => witOK (t.before i) st
    | none => false) &&
  match t.stop with
  | .refused st _ _ => witOK (t.before t.steps.length) st
  | _ => true

/-! ## Own storage (B6.3.4) -/

/-- The own storage a schema prescribes for an observation field: the key of its reservation and
the leaf the schema designates for the field. -/
structure OwnSpec where
  key : RK
  leaf : Nat
deriving DecidableEq, Repr

/-- The index of the first accepted step with a role. -/
def STrace.find (t : STrace) (r : SRole) : Option Nat :=
  (List.range t.steps.length).find? fun i => (t.steps[i]?.map (·.2.1)) == some r

/-- The view after the accepted step `i`. -/
def STrace.after (t : STrace) (i : Nat) : View := t.before (i + 1)

/-- The acquisition of the spec at step `i` created `a`, an observation held by the current
frame `f` (elements 4–6 of B6.3.4). -/
def acqOK (t : STrace) (i a f : Nat) : Bool :=
  (match t.steps[i]? with
   | some (st, _, _) => match st.op with
     | .derive _ _ .observe => true
     | _ => false
   | none => false) &&
  f == (t.before i).top &&
  match (t.after i).auths[a]? with
  | some y => y.active && y.mode == .observe && y.holder == .frame f
  | none => false

/-- The `O8` request of the spec has the prescribed operands and is made by the owner frame, the
current one, while the reservation is still active and held by it (elements 5, 7, 8). -/
def reqOK (sp : OwnSpec) (v : View) (st : PStep Nat) (a f : Nat) : Bool :=
  st.op == .store a sp.leaf && v.top == f &&
  match v.auths[a]? with
  | some y => y.active && y.holder == .frame f
  | none => false

/-- The state after an accepted own `O8` (element 9): the authority is active and held by the
leaf, anchored there, and the leaf is initialized. -/
def effOK (sp : OwnSpec) (v : View) (a : Nat) : Bool :=
  (match v.auths[a]? with
   | some y => y.active && y.holder == .place sp.leaf
   | none => false) &&
  (match v.anchors[sp.leaf]? with
   | some l => l.contains a
   | none => false) &&
  v.inits[sp.leaf]? == some .init

/-- No accepted step other than `j` stores the authority `a` (the own storage happens at its
prescribed step only). -/
def storedOnlyAt (t : STrace) (a : Nat) (j : Option Nat) : Bool :=
  (List.range t.steps.length).all fun i =>
    some i == j || match t.steps[i]? with
      | some (st, _, _) => match st.op with
        | .store b _ => b != a
        | _ => true
      | none => true

/-- **The own storage correspondence of one field** (B6.3.4, nine elements). If the trace stops
before the acquisition, or between the acquisition and the `O8` on another request, or if the
reservation is withdrawn by its own `O3` (B6.4.1, B5.5.3), no storage is due, and none happens. A
complete trace that never acquires the reservation fails. -/
def ownOne (t : STrace) (sp : OwnSpec) : Bool :=
  match t.find (.acquire sp.key) with
  | none => match t.stop with
    | .done => false
    | _ => true
  | some i =>
    match (t.madeA i).head? with
    | none => false
    | some a =>
      let f := (t.before i).top
      acqOK t i a f &&
      match t.find (.ownEnd sp.key .store) with
      | some j => decide (i < j) &&
        (match t.steps[j]? with
         | some (st, _, _) => reqOK sp (t.before j) st a f
         | none => false) &&
        effOK sp (t.after j) a && storedOnlyAt t a (some j)
      | none => storedOnlyAt t a none &&
        match t.find (.ownEnd sp.key .withdraw) with
        | some w => decide (i < w) && (t.steps[w]?.map (·.1.op)) == some (.release a)
        | none => match t.stop with
          | .done => false
          | .refused st (.ownEnd k .store) _ =>
            if k == sp.key then reqOK sp (t.before t.steps.length) st a f else true
          | _ => true

/-- **The own storage correspondence of a trace** (B6.3.4): every prescribed own storage. -/
def ownCheck (specs : List OwnSpec) (t : STrace) : Bool := specs.all (ownOne t)

/-- The own storages a literal prescribes (B6.3.2, B6.3.4): for each `&x` field, the key of its
reservation and its leaf, resolved in the context of the literal (`none` if a leaf is not a
context place). -/
def ownSpecs (pi act : Nat) (fs : List LField) : Option (List OwnSpec) :=
  omapL ((List.range fs.length).filterMap fun j => match fs[j]? with
    | some (LField.obs _ _ _ (SRef.abs n) _) => some (some ⟨⟨pi, act, j⟩, n⟩)
    | some (LField.obs ..) => some none
    | _ => none)
where
  omapL : List (Option OwnSpec) → Option (List OwnSpec)
    | [] => some []
    | o :: l => do return (← o) :: (← omapL l)

/-! ## The discipline with the fourth end -/

/-- A role with the own storage as a fourth end (B5.5.1, B6.3.3), keyed with the fresh identity. -/
inductive Role6 where
  | acquire (r : RKey)
  | ownEnd (r : RKey) (e : EndKind6)
  | other
deriving DecidableEq, Repr

/-- An annotated instantiated step. -/
structure AStep6 where
  st : PStep Nat
  role : Role6
deriving DecidableEq, Repr

/-- The step is the own end of `r`. -/
def AStep6.endsR (r : RKey) (x : AStep6) : Bool :=
  match x.role with
  | .ownEnd r' _ => r' == r
  | _ => false

/-- **The own end of `r` has its shape** (B5.5.1, B6.3.3): an `O3` of `r` for a replacement or a
withdrawal, an `O6` yielding `r` for an own yield, an `O8` storing `r` for an own storage. -/
def AStep6.endShape (r : RKey) (x : AStep6) : Bool :=
  match x.role, x.st.op with
  | .ownEnd _ .replace, .release b => b == r.ident
  | .ownEnd _ .withdraw, .release b => b == r.ident
  | .ownEnd _ .yield, .enter ps _ => ps.contains r.ident
  | .ownEnd _ .store, .store b _ => b == r.ident
  | _, _ => false

/-- The interval of a due reservation (B5.5.2), with the fourth end. -/
def dueOK6 (r : RKey) : Nat → List AStep6 → Bool
  | _, [] => true
  | d, x :: l =>
    if x.endsR r then d == 0 && x.endShape r
    else !stepDesig r.ident x.st && match depthStep x.st.op d with
      | some d' => dueOK6 r d' l
      | none => false

/-- The acquisition steps of a plan with their keys. -/
def acquisitions6 : List AStep6 → List RKey
  | [] => []
  | x :: l => match x.role with
    | .acquire r => r :: acquisitions6 l
    | _ => acquisitions6 l

/-- The check at each acquisition, with the fourth end. -/
def desigFrom6 : List AStep6 → Bool
  | [] => true
  | x :: l => (match x.role, x.st.op with
      | .acquire r, .derive src _ .observe => src != r.ident && dueOK6 r 0 l
      | .acquire _, _ => false
      | _, _ => true) && desigFrom6 l

/-- **The designation discipline with own storage** (B5.5.2, B6.3.3, B6.3.4): the discipline of
block B5 where the reservation of an observation field ends by its own `O8` in the owner frame;
no other step designates it while it is due. Not represented: the leaf of the `O8` (read by
`ownCheck`), the clauses of B5.5.2 on enclosing protocols beyond the plan. -/
def desigDisc6 (p : List AStep6) : Bool :=
  decide ((acquisitions6 p).map (·.ident)).Nodup && desigFrom6 p

/-- The end kinds of block B5 among those of B6. -/
def liftEnd : EndKind → EndKind6
  | .replace => .replace
  | .yield => .yield
  | .withdraw => .withdraw

/-- A step of block B5 as a step with the fourth end. -/
def liftStep (x : AStep) : AStep6 :=
  ⟨x.st, match x.role with
    | .acquire r => .acquire r
    | .ownEnd r e => .ownEnd r (liftEnd e)
    | .other => .other⟩

theorem endsR_lift (r : RKey) (x : AStep) : (liftStep x).endsR r = x.endsR r := by
  obtain ⟨st, role, tag⟩ := x
  cases role <;> rfl

theorem endShape_lift (r : RKey) (x : AStep) : (liftStep x).endShape r = x.endShape r := by
  obtain ⟨⟨op, ph, w⟩, role, tag⟩ := x
  cases role with
  | acquire => rfl
  | other => rfl
  | ownEnd r' e => cases e <;> cases op <;> rfl

/-- The unfolding of `dueOK` on a cons, by definition. -/
private theorem dueOK_cons (r : RKey) (d : Nat) (x : AStep) (l : List AStep) :
    dueOK r d (x :: l) = (if x.endsR r then d == 0 && x.endShape r
      else !stepDesig r.ident x.st && match depthStep x.st.op d with
        | some d' => dueOK r d' l
        | none => false) := rfl

/-- The unfolding of `acquisitions` on a cons, by definition. -/
private theorem acquisitions_cons (x : AStep) (l : List AStep) :
    acquisitions (x :: l) = (match x.role with
      | .acquire r => r :: acquisitions l
      | _ => acquisitions l) := rfl

/-- The unfolding of `desigFrom` on a cons, by definition. -/
private theorem desigFrom_cons (x : AStep) (l : List AStep) :
    desigFrom (x :: l) = ((match x.role, x.st.op with
      | .acquire r, .derive src _ .observe => src != r.ident && dueOK r 0 l
      | .acquire _, _ => false
      | _, _ => true) && desigFrom l) := rfl

theorem dueOK6_lift (r : RKey) : ∀ (d : Nat) (p : List AStep),
    dueOK6 r d (p.map liftStep) = dueOK r d p
  | _, [] => rfl
  | d, x :: l => by
    have ih := fun d' => dueOK6_lift r d' l
    have hst : (liftStep x).st = x.st := rfl
    simp only [List.map_cons, dueOK6, dueOK_cons, endsR_lift, endShape_lift, hst]
    cases depthStep x.st.op d <;> simp [ih]

theorem acquisitions6_lift : ∀ p : List AStep, acquisitions6 (p.map liftStep) = acquisitions p
  | [] => rfl
  | ⟨st, role, tag⟩ :: l => by
    cases role <;> simp [acquisitions6, acquisitions_cons, liftStep, acquisitions6_lift l]

theorem desigFrom6_lift : ∀ p : List AStep, desigFrom6 (p.map liftStep) = desigFrom p
  | [] => rfl
  | ⟨⟨op, ph, w⟩, role, tag⟩ :: l => by
    cases role with
    | acquire r =>
      cases op <;> simp only [List.map_cons, desigFrom6, desigFrom_cons, liftStep,
        dueOK6_lift, desigFrom6_lift l]
      rename_i m; cases m <;> rfl
    | ownEnd r e => simp only [List.map_cons, desigFrom6, desigFrom_cons, liftStep, desigFrom6_lift l]
    | other => simp only [List.map_cons, desigFrom6, desigFrom_cons, liftStep, desigFrom6_lift l]

/-- **On the plans of block B5, the discipline with own storage is the designation discipline**
(B5.5.2, B6.3.3): a plan with no own storage end (no pointer field of observation) is admitted by
`desigDisc6` exactly when `desigDisc` admits it. -/
theorem desigDisc6_lift (p : List AStep) : desigDisc6 (p.map liftStep) = desigDisc p := by
  simp only [desigDisc6, desigDisc, acquisitions6_lift, desigFrom6_lift]

/-! ## Annotation of a trace by its creations -/

/-- The role with the identity its acquisition created; `none` for an end whose acquisition is
absent, or an acquisition that created nothing. No default identity. -/
def role6 (acq : List (RK × Nat)) (made : List Nat) : SRole → Option (Role6 × List (RK × Nat))
  | .acquire k => made.head?.map fun a => (.acquire ⟨k.proto, k.act, k.occ, a⟩, acq ++ [(k, a)])
  | .ownEnd k e => (acq.find? (·.1 == k)).map fun p =>
      (.ownEnd ⟨k.proto, k.act, k.occ, p.2⟩ e, acq)
  | _ => some (.other, acq)

/-- The annotated instantiated plan of a trace: its accepted steps, then its refused request. -/
def annot6 (t : STrace) : Option (List AStep6) :=
  go 0 [] (t.steps.map fun x => (x.1, x.2.1)) |>.bind fun (p, acq) =>
    match t.stop with
    | .refused st r _ => (role6 acq [] r).map fun (r6, _) => p ++ [⟨st, r6⟩]
    | _ => some p
where
  go (i : Nat) (acq : List (RK × Nat)) :
      List (PStep Nat × SRole) → Option (List AStep6 × List (RK × Nat))
    | [] => some ([], acq)
    | (st, r) :: l => do
      let (r6, acq') ← role6 acq (t.madeA i) r
      let (p, acq'') ← go (i + 1) acq' l
      return (⟨st, r6⟩ :: p, acq'')

/-- **The discipline with own storage on a trace** (B5.5.2, B6.3.3): its annotation exists and is
disciplined. -/
def discipline6 (t : STrace) : Bool :=
  match annot6 t with
  | some p => desigDisc6 p
  | none => false

end Ern.ControlFlow.B6
