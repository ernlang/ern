import Ern.ControlFlow.Nameable

/-!
# The action of a renaming of the fresh identities on a control (B1.5; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5: the identities that an operation creates are the next ones, so a step of another context shifts them. A control carries passive designations only; a renaming acts on them, wherever they are: in its bindings, its payload, its code, its captured values, its units, its registered actions, its suspended closings and its suspended callers.

* `Relabel`: a renaming of the authorities, of the places and of the frames; `Relabel.val`, `Plan.over`, `Ctl.over`, `Demand.over`: its action. The data, the contexts and the identities of the obligations of O15 are not renamed.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- **A renaming of the fresh identities** (B1.5; S1 §49), by sort. -/
structure Relabel where
  auth : Nat → Nat
  place : Nat → Nat
  frame : Nat → Nat

namespace Relabel

/-- Nothing is renamed. -/
def same : Relabel := ⟨id, id, id⟩

/-- The action on a passive designation, and on a value: the data are not renamed (B1.5). -/
def desig (φ : Relabel) (t : Nat × Nat) : Nat × Nat := (φ.auth t.1, φ.place t.2)

def val (φ : Relabel) : LVal → LVal
  | .data vs => .data vs
  | .desig a p => .desig (φ.auth a) (φ.place p)
  | .desigs l => .desigs (l.map φ.desig)

/-- The two renamings agree on the identities of the set. -/
structure Agrees (R : IdSet) (φ ψ : Relabel) : Prop where
  auth : ∀ a, R.auth a → φ.auth a = ψ.auth a
  place : ∀ p, R.place p → φ.place p = ψ.place p

theorem Agrees.val {R : IdSet} {φ ψ : Relabel} (h : Agrees R φ ψ) : ∀ {v : LVal}, v.Inside R → φ.val v = ψ.val v
  | .data _, _ => rfl
  | .desig a p, hv => by show LVal.desig (φ.auth a) (φ.place p) = LVal.desig (ψ.auth a) (ψ.place p); rw [h.auth _ hv.1, h.place _ hv.2]
  | .desigs l, hv => by
    unfold Relabel.val
    refine congrArg LVal.desigs (List.map_congr_left fun t ht => ?_)
    unfold Relabel.desig; rw [h.auth _ (hv t ht).1, h.place _ (hv t ht).2]

end Relabel

section
variable {Θ : Contracts} {X : Type}

/-! ## The action on the text (B1.1.7) -/

def Opd.over (φ : Relabel) : Opd → Opd
  | .lit v => .lit (φ.val v)
  | o => o

def EndOp.over (φ : Relabel) : EndOp → EndOp
  | .release d => .release (d.over φ)
  | .endV d => .endV (d.over φ)

def UnitDecl.over (φ : Relabel) (u : UnitDecl) : UnitDecl := { u with prov := u.prov.over φ, owner := u.owner.over φ }

def ScopeDecl.over (φ : Relabel) (d : ScopeDecl) : ScopeDecl := { d with unit := d.unit.map (·.over φ), ends := d.ends.map fun e => (e.1, e.2.over φ) }

def ActDecl.over (φ : Relabel) (d : ActDecl) : ActDecl := { d with prep := d.prep.map fun e => (e.1, e.2.over φ), region := d.region.over φ }

def Callee.over (φ : Relabel) : Callee → Callee
  | .code f => .code f
  | .held d s => .held (d.over φ) s

def Call.over (φ : Relabel) (c : Call) : Call := { c with fn := c.fn.over φ, args := c.args.map fun e => (e.1, e.2.over φ), implicit := c.implicit.map (·.over φ), dest := c.dest.map (·.over φ) }

def Head.over (φ : Relabel) : Head Θ X → Head Θ X
  | .value τ v => .value τ (φ.val v)
  | .pure f args => .pure f (args.map (·.over φ))
  | .readV d => .readV (d.over φ)
  | .follow d s => .follow (d.over φ) s
  | .write d e => .write (d.over φ) (e.over φ)
  | .endV d => .endV (d.over φ)
  | .observe d o => .observe (d.over φ) o
  | .store d o e => .store (d.over φ) o (e.over φ)
  | .rmw d o f args => .rmw (d.over φ) o f (args.map (·.over φ))
  | .cas d s f q e n => .cas (d.over φ) s f q (e.over φ) (n.over φ)
  | .join t => .join (t.over φ)
  | .derive d m => .derive (d.over φ) m
  | .release d => .release (d.over φ)
  | .split d rs => .split (d.over φ) (rs.map fun r => r.map (·.over φ))
  | .transfer s d => .transfer (s.over φ) (d.over φ)
  | .depend d x => .depend (d.over φ) (x.over φ)
  | .install x d => .install (x.over φ) (d.over φ)
  | .pin d => .pin (d.over φ)
  | .unpin d t => .unpin (d.over φ) (t.over φ)
  | .fin e => .fin (e.over φ)
  | .mutex o => .mutex (o.map (·.over φ))
  | .ext x args => .ext x (args.map (·.over φ))

def Plan.over (φ : Relabel) : Plan Θ X → Plan Θ X
  | .skip => .skip
  | .op h x q r => .op (h.over φ) x (q.over φ) (r.over φ)
  | .seq q r => .seq (q.over φ) (r.over φ)
  | .cond t q r => .cond (t.over φ) (q.over φ) (r.over φ)
  | .loop q => .loop (q.over φ)
  | .block ℓ x q => .block ℓ x (q.over φ)
  | .exit w o => .exit w (o.map (·.over φ))
  | .trap => .trap
  | .scope d q => .scope (d.over φ) (q.over φ)
  | .intro x o => .intro x (o.over φ)
  | .register d q => .register (d.over φ) (q.over φ)
  | .edge w q r => .edge w (q.over φ) (r.over φ)
  | .call c => .call (c.over φ)
  | .launch c x => .launch (c.over φ) x

/-! ## The action on a control (B1.1.1–3) -/

def Relabel.env (φ : Relabel) (env : Env) : Env := fun n => (env n).map φ.val

def Relabel.vals (φ : Relabel) (vs : List (Nat × LVal)) : List (Nat × LVal) := vs.map fun v => (v.1, φ.val v.2)

def Action.over (φ : Relabel) (a : Action Θ X) : Action Θ X := ⟨a.decl.over φ, φ.vals a.vals, a.body.over φ⟩

def UnitRef.over (φ : Relabel) (u : UnitRef) : UnitRef := ⟨φ.place u.root, φ.auth u.auth, φ.place u.owner⟩

def Activation.over (φ : Relabel) (A : Activation Θ X) : Activation Θ X := { A with decl := A.decl.over φ, unit := A.unit.map (·.over φ), acts := A.acts.map (·.over φ) }

def Todo.over (φ : Relabel) : Todo Θ X → Todo Θ X
  | .fin e => .fin (e.over φ)
  | .act a => .act (a.over φ)

def Delivery.over (φ : Relabel) (t : Delivery) : Delivery := ⟨φ.auth t.a, φ.place t.p, φ.auth t.r, φ.place t.d⟩

def Invocation.over (φ : Relabel) (I : Invocation) : Invocation := { I with frame := φ.frame I.frame, ceded := I.ceded.map φ.auth, env := φ.env I.env, pay := I.pay.map φ.val, due := I.due.map (·.over φ) }

def Kont.over (φ : Relabel) : Kont Θ X → Kont Θ X
  | .seq q => .seq (q.over φ)
  | .loop p => .loop (p.over φ)
  | .block ℓ x => .block ℓ x
  | .scope A => .scope (A.over φ)
  | .closing w v A a t => .closing w (v.map φ.val) (A.over φ) (a.over φ) (t.map (·.over φ))
  | .frame I => .frame (I.over φ)

def Cur.over (φ : Relabel) : Cur Θ X → Cur Θ X
  | .run p => .run (p.over φ)
  | .leave w => .leave w
  | .opening A p => .opening (A.over φ) (p.over φ)
  | .close w A t => .close w (A.over φ) (t.map (·.over φ))

/-- **The control with its identities renamed** (B1.5). -/
def Ctl.over (φ : Relabel) (q : Ctl Θ X) : Ctl Θ X := { q with env := φ.env q.env, pay := q.pay.map φ.val, cur := q.cur.over φ, kont := q.kont.map (·.over φ) }

/-- The operands of a call, renamed. -/
def Entering.over (φ : Relabel) (t : Entering) : Entering := ⟨φ.vals t.args, t.implicit.map φ.desig, t.dest.map φ.desig⟩

/-- **The request with its identities renamed** (B1.5; S1 §49): the contexts and the obligations of O15 are data. -/
def Demand.over (φ : Relabel) : Demand Θ → Demand Θ
  | .value τ v => .value τ (φ.val v)
  | .pure f args => .pure f (args.map φ.val)
  | .readV a p => .readV (φ.auth a) (φ.place p)
  | .follow a p s => .follow (φ.auth a) (φ.place p) s
  | .write a p vs => .write (φ.auth a) (φ.place p) vs
  | .endV p => .endV (φ.place p)
  | .observe a p ord => .observe (φ.auth a) (φ.place p) ord
  | .store a p ord vs => .store (φ.auth a) (φ.place p) ord vs
  | .rmw a p ord f args => .rmw (φ.auth a) (φ.place p) ord f (args.map φ.val)
  | .cas a p sc fl q e n => .cas (φ.auth a) (φ.place p) sc fl q e n
  | .join d => .join d
  | .derive a p m => .derive (φ.auth a) (φ.place p) m
  | .release a => .release (φ.auth a)
  | .split a p rs => .split (φ.auth a) (φ.place p) (rs.map fun r => r.map φ.place)
  | .transfer a src a' dst => .transfer (φ.auth a) (φ.place src) (φ.auth a') (φ.place dst)
  | .depend a q x => .depend (φ.auth a) (φ.place q) (φ.auth x)
  | .install x a p => .install (φ.auth x) (φ.auth a) (φ.place p)
  | .pin a p => .pin (φ.auth a) (φ.place p)
  | .unpin a p o => .unpin (φ.auth a) (φ.place p) o
  | .alloc pr ow s => .alloc (φ.place pr) (φ.place ow) s
  | .free p a => .free (φ.place p) (φ.auth a)
  | .bootDerive src rg m => .bootDerive src rg m
  | .bootEnter ps ls => .bootEnter ps ls
  | .bootExit => .bootExit
  | .enter ps s => .enter (ps.map φ.auth) s
  | .exit => .exit
  | .launch ps s vs => .launch (ps.map φ.auth) s (vs.map fun v => (φ.auth v.1, φ.place v.2.1, v.2.2))
  | .finish => .finish
  | .mutex o => .mutex (o.map φ.desig)

end

end Ern.ControlFlow
