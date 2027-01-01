import Ern.Corpus.ControlFlowRetained
import Ern.Corpus.ControlFlowStraight

/-!
# Control flow corpus: a plan on roles, and the plan that is executed (test module)

The code of a function is written in its frame: its literals are taken in the state of the O6 (B4.5.1). The same code is taken in a pattern, where they are roles.

* `LVal.on`, `Plan.onLits`: the images of the values and of the literals of a plan;
* `code_on`: the code of a function in the frame of its activation is the image of its code in the pattern;
* `eval_on`, `request`: an operand of the image has the image of its value;
* `Fit.disciplined`: a request that respects the result authority on the pattern respects it in the state (B4.6.2).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The interpretation of the roles: of the authorities, of the places and of the codes of the contents. -/
structure Sense where
  a : Nat → Nat
  q : Nat → Nat
  v : Nat → Nat

/-- The image of a local value. -/
def _root_.Ern.ControlFlow.LVal.on (r : Sense) : LVal → LVal
  | .data vs => .data (vs.map r.v)
  | .desig a q => .desig (r.a a) (r.q q)
  | .desigs l => .desigs (l.map fun t => (r.a t.1, r.q t.2))

section
variable {X : Type} {Θ : Contracts}

/-! ## The literals of a plan -/

/-- The operand with its literal changed by `φ`. -/
def onOpd (φ : LVal → LVal) : Opd → Opd
  | .lit v => .lit (φ v)
  | o => o

def onEnd (φ : LVal → LVal) : EndOp → EndOp
  | .release d => .release (onOpd φ d)
  | .endV d => .endV (onOpd φ d)

def onScope (φ : LVal → LVal) (d : ScopeDecl) : ScopeDecl :=
  { d with unit := d.unit.map fun u => { u with prov := onOpd φ u.prov, owner := onOpd φ u.owner }, ends := d.ends.map fun e => (e.1, onEnd φ e.2) }

def onAct (φ : LVal → LVal) (d : ActDecl) : ActDecl := { d with prep := d.prep.map fun e => (e.1, onOpd φ e.2), region := onScope φ d.region }

def onCallee (φ : LVal → LVal) : Callee → Callee
  | .code f => .code f
  | .held d s => .held (onOpd φ d) s

def onCall (φ : LVal → LVal) (c : Call) : Call :=
  { c with fn := onCallee φ c.fn, args := c.args.map fun e => (e.1, onOpd φ e.2), implicit := c.implicit.map (onOpd φ), dest := c.dest.map (onOpd φ) }

def onHead (φ : LVal → LVal) : Head Θ X → Head Θ X
  | .value τ v => .value τ (φ v)
  | .pure f args => .pure f (args.map (onOpd φ))
  | .readV d => .readV (onOpd φ d)
  | .follow d s => .follow (onOpd φ d) s
  | .write d e => .write (onOpd φ d) (onOpd φ e)
  | .endV d => .endV (onOpd φ d)
  | .observe d o => .observe (onOpd φ d) o
  | .store d o e => .store (onOpd φ d) o (onOpd φ e)
  | .rmw d o f args => .rmw (onOpd φ d) o f (args.map (onOpd φ))
  | .cas d s f q e n => .cas (onOpd φ d) s f q (onOpd φ e) (onOpd φ n)
  | .join t => .join (onOpd φ t)
  | .derive d m => .derive (onOpd φ d) m
  | .release d => .release (onOpd φ d)
  | .split d rs => .split (onOpd φ d) (rs.map fun r => r.map (onOpd φ))
  | .transfer s d => .transfer (onOpd φ s) (onOpd φ d)
  | .depend d x => .depend (onOpd φ d) (onOpd φ x)
  | .install x d => .install (onOpd φ x) (onOpd φ d)
  | .pin d => .pin (onOpd φ d)
  | .unpin d t => .unpin (onOpd φ d) (onOpd φ t)
  | .fin e => .fin (onEnd φ e)
  | .mutex o => .mutex (o.map (onOpd φ))
  | .ext x args => .ext x (args.map (onOpd φ))

/-- The plan with its literals changed by `φ`. -/
def onPlan (φ : LVal → LVal) : Plan Θ X → Plan Θ X
  | .skip => .skip
  | .op h x q r => .op (onHead φ h) x (onPlan φ q) (onPlan φ r)
  | .seq q r => .seq (onPlan φ q) (onPlan φ r)
  | .cond t q r => .cond (onOpd φ t) (onPlan φ q) (onPlan φ r)
  | .loop q => .loop (onPlan φ q)
  | .block ℓ x q => .block ℓ x (onPlan φ q)
  | .exit w o => .exit w (o.map (onOpd φ))
  | .trap => .trap
  | .scope d q => .scope (onScope φ d) (onPlan φ q)
  | .intro x o => .intro x (onOpd φ o)
  | .register d q => .register (onAct φ d) (onPlan φ q)
  | .edge w q r => .edge w (onPlan φ q) (onPlan φ r)
  | .call c => .call (onCall φ c)
  | .launch c x => .launch (onCall φ c) x

theorem rebase_opd {a p : Nat} (o : Opd) : o.rebase a p = onOpd (LVal.rebase a p) o := by cases o <;> rfl
theorem rebase_end {a p : Nat} (e : EndOp) : e.rebase a p = onEnd (LVal.rebase a p) e := by cases e <;> simp [EndOp.rebase, onEnd, rebase_opd]
theorem rebase_scope {a p : Nat} (d : ScopeDecl) : d.rebase a p = onScope (LVal.rebase a p) d := by simp [ScopeDecl.rebase, onScope, rebase_opd, rebase_end]
theorem rebase_act {a p : Nat} (d : ActDecl) : d.rebase a p = onAct (LVal.rebase a p) d := by simp [ActDecl.rebase, onAct, rebase_opd, rebase_scope]
theorem rebase_callee {a p : Nat} (f : Callee) : f.rebase a p = onCallee (LVal.rebase a p) f := by cases f <;> simp [Callee.rebase, onCallee, rebase_opd]
theorem rebase_call {a p : Nat} (c : Call) : c.rebase a p = onCall (LVal.rebase a p) c := by simp [Call.rebase, onCall, rebase_opd, rebase_callee]
theorem rebase_head {a p : Nat} (h : Head Θ X) : h.rebase a p = onHead (LVal.rebase a p) h := by
  cases h with
  | mutex o => cases o <;> simp [Head.rebase, onHead, MutexOp.map, rebase_opd]
  | _ => simp [Head.rebase, onHead, rebase_opd, rebase_end]
theorem rebase_plan {a p : Nat} : ∀ q : Plan Θ X, q.rebase a p = onPlan (LVal.rebase a p) q
  | .skip | .trap => rfl
  | .op _ _ q r | .seq q r | .cond _ q r | .edge _ q r => by simp [Plan.rebase, onPlan, rebase_plan q, rebase_plan r, rebase_head, rebase_opd]
  | .loop q | .block _ _ q | .scope _ q | .register _ q => by simp [Plan.rebase, onPlan, rebase_plan q, rebase_scope, rebase_act]
  | .exit _ _ | .intro _ _ | .call _ | .launch _ _ => by simp [Plan.rebase, onPlan, rebase_opd, rebase_call]

/-! ## Two changes of the literals that agree -/

/-- The literals of an operand satisfy `P`. -/
def Opd.All (P : LVal → Bool) : Opd → Bool
  | .lit v => P v
  | _ => true

def endAll (P : LVal → Bool) : EndOp → Bool
  | .release d | .endV d => Opd.All P d

def scopeAll (P : LVal → Bool) (d : ScopeDecl) : Bool := (match d.unit with | none => true | some u => Opd.All P u.prov && Opd.All P u.owner) && d.ends.all fun e => endAll P e.2

def callAll (P : LVal → Bool) (c : Call) : Bool := (match c.fn with | .code _ => true | .held d _ => Opd.All P d) && c.args.all (fun e => Opd.All P e.2) && c.implicit.all (Opd.All P) && c.dest.all (Opd.All P)

def headAll (P : LVal → Bool) (h : Head Θ X) : Bool := (match h with | .value _ v => P v | _ => true) && h.opds.all (Opd.All P)

/-- The literals of the plan satisfy `P`; it has no deferred action. -/
def planAll (P : LVal → Bool) : Plan Θ X → Bool
  | .skip | .trap => true
  | .op h _ q r => headAll P h && planAll P q && planAll P r
  | .seq q r | .edge _ q r => planAll P q && planAll P r
  | .cond t q r => Opd.All P t && planAll P q && planAll P r
  | .loop q | .block _ _ q => planAll P q
  | .exit _ o => o.all (Opd.All P)
  | .scope d q => scopeAll P d && planAll P q
  | .intro _ o => Opd.All P o
  | .register _ _ => false
  | .call c | .launch c _ => callAll P c

section
variable {φ ψ : LVal → LVal} {P : LVal → Bool} (h : ∀ v, P v = true → φ v = ψ v)
include h

theorem opd_agree {o : Opd} (ho : Opd.All P o = true) : onOpd φ o = onOpd ψ o := by cases o <;> first | rfl | exact congrArg Opd.lit (h _ ho)
theorem opds_agree {l : List Opd} (hl : l.all (Opd.All P) = true) : l.map (onOpd φ) = l.map (onOpd ψ) := List.map_congr_left fun o ho => opd_agree h (List.all_eq_true.1 hl o ho)
theorem opt_agree {o : Option Opd} (hl : o.all (Opd.All P) = true) : o.map (onOpd φ) = o.map (onOpd ψ) := by cases o <;> first | rfl | exact congrArg some (opd_agree h (by simpa using hl))

theorem head_agree {hd : Head Θ X} (hh : headAll P hd = true) : onHead φ hd = onHead ψ hd := by
  unfold headAll at hh
  rw [Bool.and_eq_true] at hh
  obtain ⟨h₁, h₂⟩ := hh
  have one : ∀ {o}, o ∈ hd.opds → onOpd φ o = onOpd ψ o := fun ho => opd_agree h (List.all_eq_true.1 h₂ _ ho)
  cases hd with
  | value τ v => exact congrArg _ (h v h₁)
  | pure f os | ext f os => exact congrArg _ (List.map_congr_left fun o ho => one ho)
  | readV d | endV d | join d | pin d | release d => exact congrArg _ (one (.head _))
  | follow d s | observe d s | derive d s => simp only [onHead]; rw [one (.head _)]
  | write d e | transfer d e | depend d e | install d e | unpin d e => simp only [onHead]; rw [one (.head _), one (.tail _ (.head _))]
  | store d s e => simp only [onHead]; rw [one (.head _), one (.tail _ (.head _))]
  | rmw d s f os => simp only [onHead]; rw [one (.head _), List.map_congr_left fun o ho => one (.tail _ ho)]
  | cas d s f q e n => simp only [onHead]; rw [one (.head _), one (.tail _ (.head _)), one (.tail _ (.tail _ (.head _)))]
  | split d rs =>
    simp only [onHead]; rw [one (.head _)]
    exact congrArg _ (List.map_congr_left fun r hr => List.map_congr_left fun o ho => one (.tail _ (List.mem_flatten.2 ⟨r, hr, ho⟩)))
  | fin e => cases e <;> (simp only [onHead, onEnd]; rw [one (.head _)])
  | mutex o =>
    cases o with
    | unlock m g => simp only [onHead, MutexOp.map]; rw [one (.head _), one (.tail _ (.head _))]
    | _ => simp only [onHead, MutexOp.map]; rw [one (.head _)]

theorem scope_agree {d : ScopeDecl} (hd : scopeAll P d = true) : onScope φ d = onScope ψ d := by
  unfold scopeAll at hd
  rw [Bool.and_eq_true] at hd
  have hu : (d.unit.map fun u => { u with prov := onOpd φ u.prov, owner := onOpd φ u.owner }) = d.unit.map fun u => { u with prov := onOpd ψ u.prov, owner := onOpd ψ u.owner } := by
    cases e : d.unit with
    | none => rfl
    | some u =>
      rw [e] at hd
      obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.1 hd.1
      simp only [Option.map_some]
      rw [opd_agree h h₁, opd_agree h h₂]
  unfold onScope
  rw [hu]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have := List.all_eq_true.1 hd.2 e he
  obtain ⟨k, e⟩ := e
  cases e <;> (simp only [onEnd]; rw [opd_agree h this])

theorem call_agree {c : Call} (hc : callAll P c = true) : onCall φ c = onCall ψ c := by
  unfold callAll at hc
  simp only [Bool.and_eq_true] at hc
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := hc
  unfold onCall
  rw [opds_agree h h₃, opt_agree h h₄, List.map_congr_left (g := fun e => (e.1, onOpd ψ e.2)) fun e he => by rw [opd_agree h (List.all_eq_true.1 h₂ e he)]]
  congr 1
  cases hf : c.fn with
  | code => rfl
  | held d s => rw [hf] at h₁; exact congrArg (fun o => Callee.held o s) (opd_agree h h₁)

theorem plan_agree : ∀ q : Plan Θ X, planAll P q = true → onPlan φ q = onPlan ψ q
  | .skip, _ | .trap, _ => rfl
  | .op hd _ q r, hq => by simp only [planAll, Bool.and_eq_true] at hq; simp only [onPlan]; rw [head_agree h hq.1.1, plan_agree q hq.1.2, plan_agree r hq.2]
  | .seq q r, hq | .edge _ q r, hq => by simp only [planAll, Bool.and_eq_true] at hq; simp only [onPlan]; rw [plan_agree q hq.1, plan_agree r hq.2]
  | .cond t q r, hq => by simp only [planAll, Bool.and_eq_true] at hq; simp only [onPlan]; rw [opd_agree h hq.1.1, plan_agree q hq.1.2, plan_agree r hq.2]
  | .loop q, hq | .block _ _ q, hq => by simp only [onPlan]; rw [plan_agree q hq]
  | .exit _ o, hq => by simp only [onPlan]; rw [opt_agree h hq]
  | .scope d q, hq => by simp only [planAll, Bool.and_eq_true] at hq; simp only [onPlan]; rw [scope_agree h hq.1, plan_agree q hq.2]
  | .intro _ o, hq => by simp only [onPlan]; rw [opd_agree h hq]
  | .call c, hq | .launch c _, hq => by simp only [onPlan]; rw [call_agree h hq]
end

/-! ## Two changes, one after the other -/

theorem opd_twice {φ ψ : LVal → LVal} (o : Opd) : onOpd φ (onOpd ψ o) = onOpd (φ ∘ ψ) o := by cases o <;> rfl
theorem opds_twice {φ ψ : LVal → LVal} (l : List Opd) : (l.map (onOpd ψ)).map (onOpd φ) = l.map (onOpd (φ ∘ ψ)) := by rw [List.map_map]; exact List.map_congr_left fun o _ => opd_twice o
theorem opt_twice {φ ψ : LVal → LVal} (o : Option Opd) : (o.map (onOpd ψ)).map (onOpd φ) = o.map (onOpd (φ ∘ ψ)) := by cases o <;> simp [opd_twice]
theorem end_twice {φ ψ : LVal → LVal} (e : EndOp) : onEnd φ (onEnd ψ e) = onEnd (φ ∘ ψ) e := by cases e <;> simp [onEnd, opd_twice]
theorem scope_twice {φ ψ : LVal → LVal} (d : ScopeDecl) : onScope φ (onScope ψ d) = onScope (φ ∘ ψ) d := by simp [onScope, opd_twice, end_twice, Function.comp_def]
theorem act_twice {φ ψ : LVal → LVal} (d : ActDecl) : onAct φ (onAct ψ d) = onAct (φ ∘ ψ) d := by simp [onAct, opd_twice, scope_twice]
theorem call_twice {φ ψ : LVal → LVal} (c : Call) : onCall φ (onCall ψ c) = onCall (φ ∘ ψ) c := by
  have : onCallee φ (onCallee ψ c.fn) = onCallee (φ ∘ ψ) c.fn := by cases c.fn <;> simp [onCallee, opd_twice]
  have : c.args.map (fun e => (e.1, onOpd φ (onOpd ψ e.2))) = c.args.map fun e => (e.1, onOpd (φ ∘ ψ) e.2) := List.map_congr_left fun e _ => by rw [opd_twice]
  simp_all [onCall, Function.comp_def, opd_twice]
theorem head_twice {φ ψ : LVal → LVal} (h : Head Θ X) : onHead φ (onHead ψ h) = onHead (φ ∘ ψ) h := by
  cases h with
  | mutex o => cases o <;> simp [onHead, MutexOp.map, opd_twice]
  | _ => simp [onHead, opd_twice, end_twice]
theorem plan_twice {φ ψ : LVal → LVal} : ∀ q : Plan Θ X, onPlan φ (onPlan ψ q) = onPlan (φ ∘ ψ) q
  | .skip | .trap => rfl
  | .op _ _ q r | .seq q r | .cond _ q r | .edge _ q r => by simp [onPlan, plan_twice q, plan_twice r, head_twice, opd_twice]
  | .loop q | .block _ _ q | .scope _ q | .register _ q => by simp [onPlan, plan_twice q, scope_twice, act_twice]
  | .exit _ _ | .intro _ _ | .call _ | .launch _ _ => by simp only [onPlan, opt_twice, opd_twice, call_twice]

/-! ## The code of a function in its frame (B4.5.1) -/

/-- The content of a literal of a body is a scalar below 50, and a designation is written nowhere in a type of value. -/
def plainLit : LVal → Bool
  | .data vs => vs.all fun v => decide (v < 50)
  | _ => true

/-- The operands of a call, on the state. -/
def _root_.Ern.ControlFlow.Entering.on (r : Sense) (t : Entering) : Entering := ⟨t.args.map fun v => (v.1, v.2.on r), t.implicit.map fun d => (r.a d.1, r.q d.2), t.dest.map fun d => (r.a d.1, r.q d.2)⟩

section
variable {r : Sense} {n m N M : Nat}

theorem lit_on (hv : Reads r.v) (ha : ∀ b, r.a (n + b) = N + b) (hq : ∀ b, r.q (m + b) = M + b) {v : LVal} (h : plainLit v = true) : (LVal.on r ∘ LVal.rebase n m) v = LVal.rebase N M v := by
  cases v with
  | data vs =>
    show LVal.data _ = .data vs
    congr 1
    exact (List.map_congr_left fun v hm => hv.lit (of_decide_eq_true (List.all_eq_true.1 h v hm))).trans (List.map_id' _)
  | desig a q => show LVal.desig _ _ = .desig _ _; rw [ha, hq]
  | desigs l =>
    show LVal.desigs _ = .desigs _
    rw [List.map_map]
    exact congrArg _ (List.map_congr_left fun t _ => Prod.ext (ha t.1) (hq t.2))

/-- **The code of a function in the frame of its activation is the image of its code on the roles.** -/
theorem code_on {F : Func Θ X} (hv : Reads r.v) (ha : ∀ b, r.a (n + b) = N + b) (hq : ∀ b, r.q (m + b) = M + b) (hb : planAll plainLit F.body = true) (hc : F.schema.cell < 50) (t : Entering) :
    onPlan (LVal.on r) (F.code n m t) = F.code N M (t.on r) := by
  have hz : r.a n = N ∧ r.q m = M := ⟨ha 0, hq 0⟩
  have hbody : onPlan (LVal.on r) (F.body.rebase n m) = F.body.rebase N M := by
    rw [rebase_plan, rebase_plan, plan_twice]
    exact plan_agree (fun v h => lit_on hv ha hq h) _ hb
  have hd : ∀ k, (F.designate n m k).on r = F.designate N M k := fun k => by show LVal.desig _ _ = .desig _ _; rw [ha, hq]
  have hi : ∀ v : Nat × LVal, onPlan (LVal.on r) (F.installs n m v) = F.installs N M (v.1, v.2.on r) := fun v => by
    unfold Func.installs
    cases (F.sig.params[v.1]?).map Param.mode with
    | none => rfl
    | some mo => cases mo <;> simp [onPlan, onHead, onOpd, hd]
  have hp : ∀ l : List (Nat × LVal), onPlan (LVal.on r) (l.foldr (fun v q => .seq (F.installs n m v) q) .skip) = (l.map fun v => (v.1, v.2.on r)).foldr (fun v q => .seq (F.installs N M v) q) .skip := fun l => by
    induction l with
    | nil => rfl
    | cons v l ih => simp only [List.foldr_cons, List.map_cons, onPlan, ih, hi]
  unfold Func.code Func.prologue
  simp only [onPlan, onHead, onOpd, hbody, hp, LVal.on, hz.1, hz.2, List.map_cons, List.map_nil, hv.lit hc]
  rfl

/-! ## The evaluation of the operands -/

/-- The bindings of the roles. -/
abbrev Names := List (Nat × LVal)

def look (e : Names) : Env := fun x => (e.find? fun t => decide (t.1 = x)).map (·.2)

variable {e : Names} {env : Env} (he : ∀ x, env x = (look e x).map (LVal.on r))
include he

theorem eval_on (o : Opd) : (onOpd (LVal.on r) o).eval env = (o.eval (look e)).map (LVal.on r) := by
  cases o with
  | lit v => rfl
  | var x => exact he x
  | nth x i =>
    simp only [onOpd, Opd.eval]
    rw [he]
    cases look e x with
    | none => rfl
    | some v =>
      cases v with
      | desigs l => simp only [Option.map_some, LVal.on, List.getElem?_map, Option.map_map]; rfl
      | _ => rfl

theorem desig_on (o : Opd) : ((onOpd (LVal.on r) o).eval env).bind LVal.desig? = ((o.eval (look e)).bind LVal.desig?).map fun t => (r.a t.1, r.q t.2) := by
  rw [eval_on he]
  cases o.eval (look e) with
  | none => rfl
  | some v => cases v <;> rfl

theorem data_on (o : Opd) : ((onOpd (LVal.on r) o).eval env).bind LVal.data? = ((o.eval (look e)).bind LVal.data?).map (·.map r.v) := by
  rw [eval_on he]
  cases o.eval (look e) with
  | none => rfl
  | some v => cases v <;> rfl

theorem evalAll_on (l : List Opd) : evalAll env (l.map (onOpd (LVal.on r))) = (evalAll (look e) l).map (·.map (LVal.on r)) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    show ((onOpd _ o).eval env).bind _ = ((o.eval (look e)).bind _).map _
    rw [eval_on he, ih]
    cases o.eval (look e) with
    | none => rfl
    | some v => cases evalAll (look e) l <;> rfl

theorem desigsOf_on (l : List Opd) : desigsOf env (l.map (onOpd (LVal.on r))) = (desigsOf (look e) l).map (·.map fun t => (r.a t.1, r.q t.2)) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    show (((onOpd _ o).eval env).bind LVal.desig?).bind _ = (((o.eval (look e)).bind LVal.desig?).bind _).map _
    rw [desig_on he, ih]
    cases (o.eval (look e)).bind LVal.desig? with
    | none => rfl
    | some v => cases desigsOf (look e) l <;> rfl

theorem capture_on (l : List (Nat × Opd)) : capture env (l.map fun t => (t.1, onOpd (LVal.on r) t.2)) = (capture (look e) l).map (·.map fun v => (v.1, v.2.on r)) := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    show ((onOpd _ o.2).eval env).bind _ = ((o.2.eval (look e)).bind _).map _
    rw [eval_on he, ih]
    cases o.2.eval (look e) with
    | none => rfl
    | some v => cases capture (look e) l <;> rfl

theorem bound_on (c : Call) : (onCall (LVal.on r) c).bound env = (c.bound (look e)).map (·.on r) := by
  show (capture env (c.args.map _)).bind _ = ((capture (look e) c.args).bind _).map _
  rw [capture_on he]
  cases capture (look e) c.args with
  | none => rfl
  | some vs =>
    show (desigsOf env (c.implicit.map _)).bind _ = ((desigsOf (look e) c.implicit).bind _).map _
    rw [desigsOf_on he]
    cases desigsOf (look e) c.implicit with
    | none => rfl
    | some is =>
      cases hd : c.dest with
      | none => simp [onCall, hd, Entering.on]
      | some d =>
        simp only [Option.map_some, Option.bind_some, onCall, hd]
        rw [desig_on he]
        cases (d.eval (look e)).bind LVal.desig? <;> simp [Entering.on]

end

/-! ## The discipline of the result authority (B4.6.2) -/

def _root_.Ern.ControlFlow.Need.on (r : Sense) : Need → Need
  | .access a ps m => .access (r.a a) (ps.map r.q) m
  | .holder a => .holder (r.a a)

def _root_.Ern.ControlFlow.Use.on (r : Sense) (u : Use) : Use := ⟨u.need.on r, u.route.map r.a⟩

/-- The heads of these bodies. -/
def plainHead : Head Θ X → Bool
  | .value _ _ | .pure _ _ | .readV _ | .follow _ _ | .write _ _ | .derive _ _ | .release _ | .transfer _ _ | .install _ _ | .fin (.release _) => true
  | _ => false

section
variable {r : Sense} {e : Names} {env : Env} (he : ∀ x, env x = (look e x).map (LVal.on r))
include he

theorem needs_on {h : Head Θ X} (hh : plainHead h = true) : (onHead (LVal.on r) h).needs env = (h.needs (look e)).map (·.map (Need.on r)) := by
  have one : ∀ (o : Opd) (m : Mode), (((onOpd (LVal.on r) o).eval env).bind LVal.desig?).map (fun t => [Need.access t.1 [t.2] m]) = ((((o.eval (look e)).bind LVal.desig?).map fun t => [Need.access t.1 [t.2] m])).map (·.map (Need.on r)) := fun o m => by
    rw [desig_on he]; cases (o.eval (look e)).bind LVal.desig? <;> rfl
  have two : ∀ o : Opd, (((onOpd (LVal.on r) o).eval env).bind LVal.desig?).map (fun t => [Need.holder t.1]) = ((((o.eval (look e)).bind LVal.desig?).map fun t => [Need.holder t.1])).map (·.map (Need.on r)) := fun o => by
    rw [desig_on he]; cases (o.eval (look e)).bind LVal.desig? <;> rfl
  cases h with
  | value | pure => rfl
  | readV d | follow d | write d | derive d => exact one d _
  | install x d => exact one d _
  | release d => exact two d
  | transfer a b =>
    show (((onOpd _ a).eval env).bind LVal.desig?).bind _ = (((a.eval (look e)).bind LVal.desig?).bind _).map _
    rw [desig_on he]
    cases (a.eval (look e)).bind LVal.desig? with
    | none => rfl
    | some t =>
      show (((onOpd _ b).eval env).bind LVal.desig?).map _ = (((b.eval (look e)).bind LVal.desig?).map _).map _
      rw [desig_on he]; cases (b.eval (look e)).bind LVal.desig? <;> rfl
  | fin x => cases x with
    | release d => exact two d
    | endV => cases hh
  | _ => cases hh

theorem declared_on : ∀ (ns : List Need) (Rs : Routes), declared env (ns.map (Need.on r)) (Rs.map (·.map (onOpd (LVal.on r)))) = (declared (look e) ns Rs).map (·.map (Use.on r))
  | [], [] => rfl
  | [], _ :: _ | _ :: _, [] => rfl
  | n :: ns, R :: Rs => by
    show (routeOf env (R.map _)).bind _ = ((routeOf (look e) R).bind _).map _
    have : routeOf env (R.map (onOpd (LVal.on r))) = (routeOf (look e) R).map (·.map r.a) := by
      unfold routeOf; rw [desigsOf_on he]
      cases desigsOf (look e) R <;> simp
    rw [this]
    cases routeOf (look e) R with
    | none => rfl
    | some l =>
      show (declared env (ns.map _) (Rs.map _)).map _ = ((declared (look e) ns Rs).map _).map _
      rw [declared_on ns Rs]
      cases declared (look e) ns Rs <;> simp [Use.on]

end

section
variable {p : Pat} {α π : Nat → Nat} {S : SC} {c : Nat}

/-- A route on the roles is a route in the state (B3.2.2). -/
theorem Fit.via (h : Fit p α π S c) (hk : KInvCA S) {m : Mode} : ∀ {R : List Nat} {i : Nat}, ExercisedVia p.s m i R → (∀ x ∈ i :: R, p.Inner x) → ExercisedVia (S.view c) m (α i) (R.map α)
  | [], i, .base hy ya hm hh, hin => by
    obtain ⟨z, h₁, h₂, h₃⟩ := h.row i _ (hin i (.head _)).1 hy
    obtain ⟨k₁, -, -, k₄, -⟩ := h₃ ya
    rw [hh] at k₄
    exact .base h₁ (h₂.trans ya) (by rw [k₁]; exact hm) k₄
  | b :: R, i, .held (p := q) hy ya hm hh hv hl, hin => by
    obtain ⟨z, h₁, h₂, h₃⟩ := h.row i _ (hin i (.head _)).1 hy
    obtain ⟨k₁, -, -, k₄, -⟩ := h₃ ya
    rw [hh] at k₄
    have hq := h.holders i q _ (hin i (.head _)).1 hy hh
    refine .held h₁ (h₂.trans ya) (by rw [k₁]; exact hm) k₄ (h.via hk hv fun x hx => hin x (.tail _ hx)) fun l hl' => ?_
    obtain ⟨k, hk', rfl⟩ := (h.region hk hq).1 hl'
    show Access.Allows (effective S.flat (α b) (π k)) m
    rw [h.eff_own hk hv.exercisable (hin b (.tail _ (.head _))) (region_lt hk')]; exact hl k hk'

/-- The witness reads roles of the pattern. -/
def _root_.Ern.ControlFlow.Use.inside (p : Pat) (u : Use) : Prop := (∀ x ∈ u.need.auth :: u.route, p.Inner x) ∧ match u.need with
  | .access _ ps _ => ∀ q ∈ ps, q < p.P.length
  | .holder a => p.s.Active a

instance (p : Pat) (u : Use) : Decidable (u.inside p) := by unfold Use.inside; split <;> infer_instance

theorem Fit.agrees (h : Fit p α π S c) (hk : KInvCA S) {ν : Nat → Nat} {u : Use} (hu : u.Agrees p.s) (hin : u.inside p) : (u.on ⟨α, π, ν⟩).Agrees (S.view c) := by
  obtain ⟨n, R⟩ := u
  obtain ⟨hin, hx⟩ := hin
  cases n with
  | access a ps m =>
    obtain ⟨h₁, h₂⟩ := hu
    refine ⟨h.via hk h₁ hin, fun q hq l hl => ?_⟩
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hq
    obtain ⟨k, hk', rfl⟩ := (h.region hk (hx q hq')).1 hl
    show Access.Allows (effective S.flat (α a) (π k)) m
    rw [h.eff_own hk h₁.exercisable (hin a (.head _)) (region_lt hk')]; exact h₂ q hq' k hk'
  | holder a =>
    obtain ⟨y, hy, ya⟩ := hx
    have hu : OptP (p.s.A[a]?) (fun y => HeldVia p.s y.holder R) False := hu
    rw [hy] at hu
    obtain ⟨z, h₁, h₂, h₃⟩ := h.row a y (hin a (.head _)).1 hy
    obtain ⟨-, -, k₃, k₄, -⟩ := h₃ ya
    show OptP ((S.view c).A[α a]?) (fun y => HeldVia (S.view c) y.holder (R.map α)) False
    rw [show (S.view c).A[α a]? = some z from h₁]
    show HeldVia (S.view c) z.holder (R.map α)
    have hu : HeldVia p.s y.holder R := hu
    cases hh : y.holder with
    | frame n =>
      rw [hh] at k₄ hu
      obtain ⟨rfl, rfl⟩ := hu
      rw [show z.holder = .frame (S.view c).top from k₄]; exact ⟨rfl, rfl⟩
    | place q =>
      rw [hh] at k₄ hu
      rw [show z.holder = .place (π q) from k₄]
      have hq := h.holders a q y (hin a (.head _)).1 hy hh
      cases R with
      | nil => exact hu.elim
      | cons b R =>
        obtain ⟨g₁, g₂⟩ := hu
        refine ⟨h.via hk g₁ fun x hx => hin x (.tail _ hx), fun l hl => ?_⟩
        obtain ⟨k, hk', rfl⟩ := (h.region hk hq).1 hl
        show Access.Allows (effective S.flat (α b) (π k)) .modify
        rw [h.eff_own hk g₁.exercisable (hin b (.tail _ (.head _))) (region_lt hk')]; exact g₂ k hk'

/-- The request of the head respects the role `r`, on the pattern, by the routes `Rs`. -/
def Pat.spares (p : Pat) (e : Names) (h : Head Θ X) (Rs : Routes) (r : Nat) : Prop := Disciplined r p.s (look e) (.head h) Rs ∧ r < p.A.length ∧ plainHead h = true ∧ OptP ((Ask.head h).uses (look e) Rs) (fun us => ∀ u ∈ us, u.inside p) False ∧
  match h.request (look e) with
  | some (.core (.derive a _ _)) | some (.core (.release a)) | some (.core (.install a _ _)) => a < p.A.length
  | some (.core (.readV _ _)) | some (.core (.follow _ _ _)) | some (.core (.write _ _ _)) | some (.core (.transfer _ _ _ _)) | some (.core (.value _ _)) | some (.core (.pure _ _)) => True
  | _ => False

instance (p : Pat) (e : Names) (h : Head Θ X) (Rs : Routes) (r : Nat) : Decidable (p.spares e h Rs r) := by
  unfold Pat.spares
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_)))
  split <;> infer_instance

/-- The image of a request. -/
def _root_.Ern.ControlFlow.Demand.on (r : Sense) : Demand Θ → Demand Θ
  | .value τ v => .value τ (v.on r)
  | .pure f vs => .pure f (vs.map (LVal.on r))
  | .readV a q => .readV (r.a a) (r.q q)
  | .follow a q s => .follow (r.a a) (r.q q) s
  | .write a q vs => .write (r.a a) (r.q q) (vs.map r.v)
  | .derive a q m => .derive (r.a a) (r.q q) m
  | .release a => .release (r.a a)
  | .transfer a q b t => .transfer (r.a a) (r.q q) (r.a b) (r.q t)
  | .install x a q => .install (r.a x) (r.a a) (r.q q)
  | d => d

/-- The request of a head on the image of its operands. -/
theorem request_on {r : Sense} {e : Names} {env : Env} (he : ∀ x, env x = (look e x).map (LVal.on r)) {h : Head Θ X} (hh : plainHead h = true) {d : Demand Θ} (hd : h.request (look e) = some (.core d)) : (onHead (LVal.on r) h).request env = some (.core (d.on r)) := by
  have one : ∀ {o : Opd} {f : Nat × Nat → Demand Θ} {g : Nat × Nat → Demand Θ}, ((o.eval (look e)).bind LVal.desig?).map (fun t => (Req.core (f t) : Req Θ X)) = some (.core d) → (∀ t, g (r.a t.1, r.q t.2) = (f t).on r) →
      (((onOpd (LVal.on r) o).eval env).bind LVal.desig?).map (fun t => (Req.core (g t) : Req Θ X)) = some (.core (d.on r)) := fun {o f g} h₁ h₂ => by
    rw [desig_on he]
    obtain ⟨t, ht, e'⟩ := Option.map_eq_some_iff.1 h₁
    cases e'
    rw [ht]; exact congrArg (fun x => some (Req.core x)) (h₂ t)
  cases h with
  | value τ v => cases hd; rfl
  | pure f os =>
    obtain ⟨vs, hv, e'⟩ := Option.map_eq_some_iff.1 (show (evalAll (look e) os).map (fun vs => (Req.core (.pure f vs) : Req Θ X)) = some (.core d) from hd)
    cases e'
    show (evalAll env (os.map _)).map _ = _
    rw [evalAll_on he, hv]; rfl
  | readV o => exact one (g := fun t => .readV t.1 t.2) hd fun _ => rfl
  | follow o s => exact one (g := fun t => .follow t.1 t.2 s) hd fun _ => rfl
  | derive o m => exact one (g := fun t => .derive t.1 t.2 m) hd fun _ => rfl
  | release o => exact one (g := fun t => .release t.1) hd fun _ => rfl
  | write o o' =>
    obtain ⟨t, ht, h₁⟩ := Option.bind_eq_some_iff.1 (show ((o.eval (look e)).bind LVal.desig?).bind _ = _ from hd)
    obtain ⟨vs, hv, e'⟩ := Option.map_eq_some_iff.1 h₁
    cases e'
    show (((onOpd _ o).eval env).bind LVal.desig?).bind (fun t => (((onOpd _ o').eval env).bind LVal.data?).map _) = _
    rw [desig_on he, ht, data_on he, hv]; rfl
  | transfer o o' | install o o' =>
    obtain ⟨t, ht, h₁⟩ := Option.bind_eq_some_iff.1 (show ((o.eval (look e)).bind LVal.desig?).bind _ = _ from hd)
    obtain ⟨u, hu, e'⟩ := Option.map_eq_some_iff.1 h₁
    cases e'
    show (((onOpd _ o).eval env).bind LVal.desig?).bind (fun t => (((onOpd _ o').eval env).bind LVal.desig?).map _) = _
    rw [desig_on he, ht, desig_on he, hu]; rfl
  | fin x => cases x with
    | release o =>
      have hd : (((o.eval (look e)).bind LVal.desig?).map fun t => (Demand.release t.1 : Demand Θ)).map (Req.core (X := X)) = some (.core d) := hd
      show (((((onOpd _ o).eval env).bind LVal.desig?).map fun t => (Demand.release t.1 : Demand Θ)).map (Req.core (X := X))) = _
      rw [desig_on he]
      cases ht : (o.eval (look e)).bind LVal.desig? with
      | none => rw [ht] at hd; cases hd
      | some t => rw [ht] at hd; cases hd; rfl
    | endV => cases hh
  | _ => cases hh

/-- The routes on the state. -/
def routesOn (r : Sense) (Rs : Routes) : Routes := Rs.map (·.map (onOpd (LVal.on r)))

/-- **A request that respects the result authority on the pattern respects it in the state** (B4.6.2). -/
theorem Fit.disciplined (hf : Fit p α π S c) (hk : KInvCA S) {ν : Nat → Nat} {e : Names} {env : Env} (he : ∀ x, env x = (look e x).map (LVal.on ⟨α, π, ν⟩)) {h : Head Θ X} {Rs : Routes} {r : Nat} (hp : p.spares e h Rs r) :
    Disciplined (α r) (S.view c) env (.head (onHead (LVal.on ⟨α, π, ν⟩) h)) (routesOn ⟨α, π, ν⟩ Rs) := by
  obtain ⟨⟨us, hu, ho⟩, hr, hh, hin, hc⟩ := hp
  rw [hu] at hin
  have hin : ∀ u ∈ us, u.inside p := hin
  refine ⟨us.map (Use.on ⟨α, π, ν⟩), ?_, fun d hd => ?_⟩
  · obtain ⟨ns, hn, hd⟩ := Option.bind_eq_some_iff.1 hu
    show ((onHead _ h).needs env).bind _ = _
    rw [needs_on he hh, show h.needs (look e) = some ns from hn]
    show declared env (ns.map _) (Rs.map _) = _
    rw [declared_on he, hd]; rfl
  · have hd : (onHead (LVal.on ⟨α, π, ν⟩) h).request env = some (.core d) := hd
    -- the request on the pattern
    have hex : ∃ d₀, h.request (look e) = some (.core d₀) := by
      split at hc <;> first | exact ⟨_, by assumption⟩ | exact hc.elim
    obtain ⟨d₀, hd₀⟩ := hex
    cases (request_on he hh hd₀).symm.trans hd
    have ho := ho d₀ hd₀
    rw [hd₀] at hc
    refine ⟨fun u hu => ?_, fun u hu => ?_, ?_⟩
    · obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
      exact hf.agrees hk (ho.agrees u hu') (hin u hu')
    · obtain ⟨u, hu', rfl⟩ := List.mem_map.1 hu
      intro hm
      have : (Use.on ⟨α, π, ν⟩ u).need.auth :: (Use.on ⟨α, π, ν⟩ u).route = (u.need.auth :: u.route).map α := by
        obtain ⟨n, R⟩ := u; cases n <;> rfl
      rw [this] at hm
      obtain ⟨x, hx, e'⟩ := List.mem_map.1 hm
      exact ho.spares u hu' (hf.injA x ((hin u hu').1 x hx).2 r hr e' ▸ hx)
    · have hn := ho.effects
      cases d₀ with
      | derive a | release a | install a => exact fun h => hn (h.imp (fun e' => hf.injA _ hc r hr e') id)
      | readV | follow | write | transfer | value | pure => exact hn
      | _ => exact hc.elim

end

end

end Ern.Corpus.ControlFlow.Roles
