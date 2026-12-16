/-!
# B4 — elaboration of a call site and of a callee into a plan of kernel operations

Level 1 of block B4 of the control flow design text (invocations and interface contracts):
which plan the protocol designates for a call site (B4.4, B4.5) and for the return branch of the
callee (B4.6). The plan is data: a list of kernel operations over concrete identities (the
operations O1–O16 of S1 §60–§75, mirrored, not executed), each with its phase and the
`AuthorityWitness` of every right it requests.

This module imports nothing: no kernel step, no precondition and no judgment of B3 is in the
dependency closure of the elaboration.

* `Ref`, `KOp`, `PStep`, `Item`, `Arg`, `Operand`, `Site`, `Callee`: abstract syntax. Fresh
  identities are computed from a counter state `Ctx` (authorities, places, frames), never given.
* `phase1` … `installs`, `callStep`, `elabCall`: the caller side in the order of B4.4 (operand
  effects and `Observe` reservations at their positions; `O3` of the reservations to replace in
  textual order; `O1 Modify` in the same order; implicit requirements; result authority; `O6`;
  installations in textual order), then the callee plan (B4.6: body, closings, final `O4`, `O7`).
* `elabFail`: the plan of an edge interrupted by a recoverable issue of a sub-plan (B4.4, `Flow0`).

Not represented: the type model of Spec 4 (admissible copy, representation, `EndAdmissible`),
evaluation of the callee designation, receivers that are not ordinary operands, issues inside
the callee body, and the structured scope machine of B2 (the closings are given as the operations
it produces).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

/-- Mode of a requested kernel authority (S1 §42). -/
inductive KMode where
  | observe
  | modify
deriving DecidableEq, Repr

/-- The four operand modes of B4.4. -/
inductive PMode where
  | observeAccess
  | modifyAccess
  | moveValue
  | copyValue
deriving DecidableEq, Repr

/-- The mode takes an `Observe` reservation at the position of the operand (B4.4, table). -/
def PMode.reserves : PMode → Bool
  | .copyValue => false
  | _ => true

/-- The reservation is replaced after the last argument by `O3` then a new `O1 Modify` (B4.4). -/
def PMode.replaces : PMode → Bool
  | .modifyAccess => true
  | .moveValue => true
  | _ => false

/-- The parameter is installed by value in a fresh local (B4.4, B4.5). -/
def PMode.byValue : PMode → Bool
  | .moveValue => true
  | .copyValue => true
  | _ => false

/-- An identity named by a plan fragment written once for all its activations (B4.5, B4.8): an
identity of the enclosing context, the `k`-th authority created by the fragment, a parameter of
the activation, a local of the activation or its root authority, the result authority or the
result destination of the activation. -/
inductive Ref where
  | abs (n : Nat)
  | fresh (k : Nat)
  | param (i : Nat)
  | loc (j : Nat)
  | root (j : Nat)
  | res
  | dest
deriving DecidableEq, Repr

/-- A kernel operation O1–O16 over identities of type `α` (S1 §60–§75), as plan data. -/
inductive KOp (α : Type) where
  | derive (src : α) (region : List α) (m : KMode)
  | split (src : α) (rs : List (List α))
  | release (a : α)
  | transfer (src dst : α)
  | depend (q x : α)
  | enter (ps : List α) (ls : List (Option Nat × Nat))
  | exit
  | read (a : α) (ls : List α)
  | write (a : α) (ls : List α)
  | writeShared (a : α) (ls : List α)
  | pin (p : α)
  | unpin (o : Nat)
  | endUse (p : α)
  | free (p a : α)
  | alloc (pr ow : α) (ls : List (Option Nat × Nat))
  | store (a p : α)
deriving DecidableEq, Repr

/-- Phase of a plan step (B4.4, B4.5, B4.6). -/
inductive Phase where
  | operand (i : Nat)
  | release (i : Nat)
  | modify (i : Nat)
  | implicit (j : Nat)
  | result
  | entry
  | install (i : Nat)
  | body
  | close
  | deliver
  | exit
  | recover
deriving DecidableEq, Repr

/-- `AuthorityWitness` (B4.4, B3.2.3): the authority providing a requested right, its designated
route, the requested mode and the footprint of the request. -/
structure AWit (α : Type) where
  auth : α
  route : List α
  mode : KMode
  fp : List α
deriving DecidableEq, Repr

/-- A plan step: the operation, its phase and one witness per requested right (B4.4). -/
structure PStep (α : Type) where
  op : KOp α
  phase : Phase
  wit : List (AWit α)
deriving DecidableEq, Repr

/-- A designated place: its identity, its footprint, the source authority of its role and the
designated route of that source (B4.4, B4.7). -/
structure Desig where
  place : Ref
  fp : List Ref
  src : Ref
  route : List Ref
deriving DecidableEq, Repr

/-- An implicit access requirement already resolved (B4.4, [P]): its provider, footprint, mode
and route. -/
structure Impl where
  src : Ref
  fp : List Ref
  mode : KMode
  route : List Ref
deriving DecidableEq, Repr

mutual
/-- An item of a sub-plan or of a callee body: a step, or a nested call. -/
inductive Item where
  | step (s : PStep Ref)
  | call (site : Site) (callee : Callee)

/-- An argument (B4.4): a designated place, or a sub-plan followed by the designation of its
result. -/
inductive Arg where
  | desig (d : Desig)
  | sub (items : List Item) (d : Desig)

/-- An operand (B4.4): the parameter it is associated with, its mode and its argument. -/
inductive Operand where
  | mk (param : Nat) (mode : PMode) (arg : Arg)

/-- A call site (B4.4): its operands in textual order (the receiver, if any, first), its implicit
requirements in declared order, and its result destination. -/
inductive Site where
  | mk (ops : List Operand) (impl : List Impl) (dest : Option Desig)

/-- A callee (B4.3, B4.5, B4.6): the mode and by-value shape of each parameter (signature
order), its private local schema, its body, the closings of its scopes, and the place preparing
its result with the authority providing it. -/
inductive Callee where
  | mk (sig : List (PMode × List (Option Nat × Nat))) (locals : List (Option Nat × Nat))
      (body : List Item) (closings : List (PStep Ref)) (result : Option (Ref × Ref))
end

/-! ## Instantiation of a fragment -/

/-- The activation environment of a fragment: base of its fresh authorities, parameters by
signature position, first local place and number of locals, root authority of each local, result
authority, result destination and its footprint. -/
structure Env where
  base : Nat
  params : List (Option Nat)
  loc0 : Nat
  nloc : Nat
  roots : List (Option Nat)
  res : Option Nat
  dest : Option Nat
  dfp : List Nat
deriving DecidableEq, Repr

/-- The environment of a call site at top level, with no activation. -/
def Env.top (base : Nat) : Env := ⟨base, [], 0, 0, [], none, none, []⟩

/-- Resolution of a reference; `none` outside the domain (B4.5). -/
def Env.ref (e : Env) : Ref → Option Nat
  | .abs n => some n
  | .fresh k => some (e.base + k)
  | .param i => match e.params[i]? with
    | some (some a) => some a
    | _ => none
  | .loc j => if j < e.nloc then some (e.loc0 + j) else none
  | .root j => match e.roots[j]? with
    | some (some a) => some a
    | _ => none
  | .res => e.res
  | .dest => e.dest

/-- Map with failure. -/
def omap {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: l => match f a, omap f l with
    | some b, some bs => some (b :: bs)
    | _, _ => none

/-- Instantiation of an operation. -/
def KOp.inst (f : Ref → Option Nat) : KOp Ref → Option (KOp Nat)
  | .derive s r m => do return .derive (← f s) (← omap f r) m
  | .split s rs => do return .split (← f s) (← omap (omap f) rs)
  | .release a => do return .release (← f a)
  | .transfer s d => do return .transfer (← f s) (← f d)
  | .depend q x => do return .depend (← f q) (← f x)
  | .enter ps ls => do return .enter (← omap f ps) ls
  | .exit => some .exit
  | .read a ls => do return .read (← f a) (← omap f ls)
  | .write a ls => do return .write (← f a) (← omap f ls)
  | .writeShared a ls => do return .writeShared (← f a) (← omap f ls)
  | .pin p => do return .pin (← f p)
  | .unpin o => some (.unpin o)
  | .endUse p => do return .endUse (← f p)
  | .free p a => do return .free (← f p) (← f a)
  | .alloc pr ow ls => do return .alloc (← f pr) (← f ow) ls
  | .store a p => do return .store (← f a) (← f p)

/-- Instantiation of a witness. -/
def AWit.inst (f : Ref → Option Nat) (w : AWit Ref) : Option (AWit Nat) := do
  return ⟨← f w.auth, ← omap f w.route, w.mode, ← omap f w.fp⟩

/-- Instantiation of a step. -/
def PStep.inst (f : Ref → Option Nat) (s : PStep Ref) : Option (PStep Nat) := do
  return ⟨← s.op.inst f, s.phase, ← omap (AWit.inst f) s.wit⟩

/-! ## Fresh identities -/

/-- Counters of fresh identities: authorities, places, frames (S1 §42, §47, §72). -/
structure Ctx where
  nA : Nat
  nP : Nat
  nF : Nat
deriving DecidableEq, Repr

/-- Number of root elements of a shape (S1 §72, §71: one root authority each). -/
def rootCount (ls : List (Option Nat × Nat)) : Nat := (ls.filter fun e => e.1.isNone).length

/-- The counters after an operation (S1 §60, §61, §71, §72): fresh authorities, places and
frames created by the operation. -/
def Ctx.next (c : Ctx) : KOp Nat → Ctx
  | .derive .. => { c with nA := c.nA + 1 }
  | .split _ rs => { c with nA := c.nA + rs.length }
  | .enter _ ls => ⟨c.nA + rootCount ls, c.nP + ls.length, c.nF + 1⟩
  | .alloc _ _ ls => { c with nA := c.nA + rootCount ls, nP := c.nP + ls.length }
  | _ => c

/-- The counters after a list of steps. -/
def Ctx.run (c : Ctx) : List (PStep Nat) → Ctx
  | [] => c
  | s :: l => (c.next s.op).run l

/-- The root authority of each element of a shape appended at counter `nA` (S1 §72). -/
def rootTable (nA : Nat) : List (Option Nat × Nat) → Nat → List (Option Nat)
  | [], _ => []
  | e :: l, k => if e.1.isNone then some (nA + k) :: rootTable nA l (k + 1)
    else none :: rootTable nA l k

/-- A shape whose parents index its own elements, placed at absolute place `n` (S1 §72.2). -/
def shiftShape (n : Nat) (ls : List (Option Nat × Nat)) : List (Option Nat × Nat) :=
  ls.map fun e => (e.1.map (· + n), e.2)

/-- `i` is `j` or below `j` in an absolute shape starting at place `p0`, within `f` parent
steps. -/
def under (ls : List (Option Nat × Nat)) (p0 : Nat) : Nat → Nat → Nat → Bool
  | 0, i, j => i == j
  | f + 1, i, j => i == j || match ls[i]? with
    | some (some q, _) => under ls p0 f (q - p0) j
    | _ => false

/-- The leaves of the local `j` of an absolute shape starting at place `p0`, as places. -/
def leavesOf (ls : List (Option Nat × Nat)) (p0 j : Nat) : List Nat :=
  ((List.range ls.length).filter fun i => under ls p0 ls.length i j &&
    (List.range ls.length).all fun i' => (ls[i']?).map (·.1) != some (some (p0 + i))).map (p0 + ·)

/-! ## Caller side (B4.4, B4.5) -/

/-- An operand after its evaluation: textual position, parameter, mode, designated place,
footprint, source, route, and its `Observe` reservation. -/
structure OInfo where
  idx : Nat
  param : Nat
  mode : PMode
  place : Nat
  fp : List Nat
  src : Nat
  route : List Nat
  resv : Option Nat
deriving DecidableEq, Repr

/-- Resolution of a designation. -/
def Desig.res (e : Env) (d : Desig) : Option (Nat × List Nat × Nat × List Nat) := do
  return (← e.ref d.place, ← omap e.ref d.fp, ← e.ref d.src, ← omap e.ref d.route)

/-- The items and the designation of an argument. -/
def Arg.parts : Arg → List Item × Desig
  | .desig d => ([], d)
  | .sub its d => (its, d)

/-- The environment of an argument: a sub-plan numbers its fresh authorities from its start. -/
def Arg.env (e : Env) (c : Ctx) : Arg → Env
  | .desig _ => e
  | .sub _ _ => { e with base := c.nA }

/-- The operation of an operand at its position (B4.4, table, first column): a fresh `Observe`
derivation of the source on the footprint, or for `CopyValue` the read preparing the copy. -/
def operandStep (i : Nat) (md : PMode) (src : Nat) (fp rt : List Nat) : PStep Nat :=
  if md.reserves then ⟨.derive src fp .observe, .operand i, [⟨src, rt, .observe, fp⟩]⟩
  else ⟨.read src fp, .operand i, [⟨src, rt, .observe, fp⟩]⟩

/-- Phase 1 (B4.4): each operand in textual order, its sub-plan then its operation. -/
def phase1 (items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)) (e : Env) :
    Ctx → Nat → List Operand → Option (List (PStep Nat) × Ctx × List OInfo)
  | c, _, [] => some ([], c, [])
  | c, i, .mk prm md arg :: l => do
    let e1 := arg.env e c
    let (pre, c1) ← items e1 c arg.parts.1
    let (pl, fp, src, rt) ← arg.parts.2.res e1
    let st := operandStep i md src fp rt
    let (rest, c3, infos) ← phase1 items e (c1.next st.op) (i + 1) l
    return (pre ++ st :: rest, c3,
      ⟨i, prm, md, pl, fp, src, rt, if md.reserves then some c1.nA else none⟩ :: infos)

/-- Phase 2 (B4.4): `O3` of every reservation to replace, in textual order. -/
def releases : List OInfo → List (PStep Nat)
  | [] => []
  | o :: l => match o.mode.replaces, o.resv with
    | true, some a => ⟨.release a, .release o.idx, [⟨a, [], .observe, o.fp⟩]⟩ :: releases l
    | _, _ => releases l

/-- Phase 3 (B4.4): a new `O1 Modify` at the same positions, in the same order; the created
identity of each replaced operand. -/
def modifies : Ctx → List OInfo → List (PStep Nat) × Ctx × List (Nat × Nat)
  | c, [] => ([], c, [])
  | c, o :: l => if o.mode.replaces then
      let r := modifies { c with nA := c.nA + 1 } l
      (⟨.derive o.src o.fp .modify, .modify o.idx, [⟨o.src, o.route, .modify, o.fp⟩]⟩ :: r.1, r.2.1,
        (o.idx, c.nA) :: r.2.2)
    else modifies c l

/-- Phase 4 (B4.4, [P]): implicit requirements in declared order. -/
def implicits (e : Env) : Ctx → Nat → List Impl → Option (List (PStep Nat) × Ctx × List Nat)
  | c, _, [] => some ([], c, [])
  | c, j, q :: l => do
    let src ← e.ref q.src
    let fp ← omap e.ref q.fp
    let rt ← omap e.ref q.route
    let (rest, c', ids) ← implicits e { c with nA := c.nA + 1 } (j + 1) l
    return (⟨.derive src fp q.mode, .implicit j, [⟨src, rt, q.mode, fp⟩]⟩ :: rest, c', c.nA :: ids)

/-- Phase 5 (B4.6): the result authority `r`, a fresh `Modify` derivation on the destination. -/
def resultStep (e : Env) (c : Ctx) : Option Desig →
    Option (List (PStep Nat) × Ctx × Option (Nat × Nat × List Nat))
  | none => some ([], c, none)
  | some d => do
    let (pl, fp, src, rt) ← d.res e
    return ([⟨.derive src fp .modify, .result, [⟨src, rt, .modify, fp⟩]⟩],
      { c with nA := c.nA + 1 }, some (c.nA, pl, fp))

/-- Lookup in an association list. -/
def alook (k : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: l => if a = k then some b else alook k l

/-- The operand associated with parameter `i`. -/
def byParam (i : Nat) : List OInfo → Option OInfo
  | [] => none
  | o :: l => if o.param = i then some o else byParam i l

/-- The authority yielded for an operand (B4.4, table, second column): the kept `Observe`
derivation, the new `Modify` derivation, or none for `CopyValue`. -/
def yielded (mods : List (Nat × Nat)) (o : OInfo) : Option (Option Nat) :=
  match o.mode with
  | .observeAccess => o.resv.map some
  | .copyValue => some none
  | _ => (alook o.idx mods).map some

/-- Parameters in signature order (B4.5): each parameter has exactly one operand of its mode. -/
def paramTable (sig : List (PMode × List (Option Nat × Nat))) (infos : List OInfo)
    (mods : List (Nat × Nat)) : Option (List (Option Nat)) :=
  if infos.length = sig.length then
    omap (fun (i : Nat) => do
      let o ← byParam i infos
      let sm ← (sig[i]?).map (·.1)
      if o.mode = sm then yielded mods o else none) (List.range sig.length)
  else none

/-- Local layout (B4.5): the by-value parameter locals in signature order, then the private
locals; each parameter's relative offset; the absolute shape at place `n`. -/
def layout (n : Nat) : Nat → List (PMode × List (Option Nat × Nat)) →
    List (Option Nat × Nat) × List (Option Nat)
  | _, [] => ([], [])
  | off, (m, sh) :: l => if m.byValue then
      let r := layout n (off + sh.length) l
      (shiftShape (n + off) sh ++ r.1, some off :: r.2)
    else let r := layout n off l
      (r.1, none :: r.2)

/-- Phase 7 (B4.5): installations in textual order; move by `O4` from the source to the fresh
local, copy by a write of the fresh local through its root authority. -/
def installs (ls : List (Option Nat × Nat)) (p0 : Nat) (roots : List (Option Nat))
    (offs : List (Option Nat)) (mods : List (Nat × Nat)) : List OInfo → Option (List (PStep Nat))
  | [] => some []
  | o :: l => do
    let rest ← installs ls p0 roots offs mods l
    if o.mode.byValue then
      let off ← match offs[o.param]? with
        | some (some j) => some j
        | _ => none
      let rt ← match roots[off]? with
        | some (some a) => some a
        | _ => none
      let lv := leavesOf ls p0 off
      if o.mode = .moveValue then
        let m ← alook o.idx mods
        return ⟨.transfer o.place (p0 + off), .install o.idx,
          [⟨m, o.route, .modify, o.fp⟩, ⟨rt, [], .modify, lv⟩]⟩ :: rest
      else return ⟨.write rt lv, .install o.idx, [⟨rt, [], .modify, lv⟩]⟩ :: rest
    else return rest

/-- The callee side (B4.6): body, closings of the scopes left, then on a delivering edge the
final `O4` of `P` to `D`, then `O7`. -/
def calleePlan (items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)) (e : Env)
    (c : Ctx) (body : List Item) (cl : List (PStep Ref)) (result : Option (Ref × Ref))
    (deliver : Bool) : Option (List (PStep Nat) × Ctx) := do
  let (b, c1) ← items e c body
  let (k, c2) ← items { e with base := c1.nA } c1 (cl.map Item.step)
  let dl : List (PStep Nat) ← match deliver, result, e.dest, e.res with
    | true, some (pR, aR), some D, some r => do
      let p ← e.ref pR
      let a ← e.ref aR
      let st : PStep Nat := ⟨.transfer p D, .deliver, [⟨a, [], .modify, []⟩, ⟨r, [], .modify, e.dfp⟩]⟩
      pure [st]
    | false, _, _, _ => some []
    | true, none, none, none => some []
    | _, _, _, _ => none
  return (b ++ k ++ dl ++ [⟨.exit, .exit, []⟩], c2)

/-- The caller side of a site up to the result authority (phases 1 to 5 of B4.4), with the
evaluated operands, the replaced ones and the implicit and result authorities. -/
def prePlan (items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)) (e : Env)
    (c : Ctx) (ops : List Operand) (impl : List Impl) (dest : Option Desig) :
    Option (List (PStep Nat) × Ctx × List OInfo × List (Nat × Nat) × List Nat ×
      Option (Nat × Nat × List Nat)) := do
  let (p1, c1, infos) ← phase1 items e c 0 ops
  let p2 := releases infos
  let (p3, c3, mods) := modifies c1 infos
  let (p4, c4, imp) ← implicits e c3 0 impl
  let (p5, c5, r) ← resultStep e c4 dest
  return (p1 ++ p2 ++ p3 ++ p4 ++ p5, c5, infos, mods, imp, r)

/-- One call (B4.4, B4.5, B4.6), with the elaboration of nested items given: the caller side up
to `O6` and the installations, then the callee plan on a delivering edge. -/
def callStep (items : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx)) (e : Env)
    (c : Ctx) : Site → Callee → Option (List (PStep Nat) × Ctx)
  | .mk ops impl dest, .mk sig locs body cl result => do
    let (pre, c5, infos, mods, imp, r) ← prePlan items e c ops impl dest
    let pv ← paramTable sig infos mods
    let (lsv, offs) := layout c5.nP 0 sig
    let ls := lsv ++ shiftShape (c5.nP + lsv.length) locs
    let ps := pv.filterMap id ++ imp ++ (r.map (·.1)).toList
    let en : PStep Nat := ⟨.enter ps ls, .entry, []⟩
    let c6 := c5.next en.op
    let roots := rootTable c5.nA ls 0
    let ins ← installs ls c5.nP roots offs mods infos
    let eC : Env := ⟨c6.nA, pv, c5.nP, ls.length, roots, r.map (·.1), r.map (·.2.1),
      (r.map (·.2.2)).getD []⟩
    let (cp, c7) ← calleePlan items eC c6 body cl result true
    return (pre ++ en :: ins ++ cp, c7)

/-- The elaboration of nested items with the elaboration of calls given. -/
def itemsWith (call : Env → Ctx → Site → Callee → Option (List (PStep Nat) × Ctx)) (e : Env) :
    Ctx → List Item → Option (List (PStep Nat) × Ctx)
  | c, [] => some ([], c)
  | c, .step s :: l => do
    let s' ← s.inst e.ref
    let (r, c') ← itemsWith call e (c.next s'.op) l
    return (s' :: r, c')
  | c, .call site callee :: l => do
    let (p, c1) ← call e c site callee
    let (r, c2) ← itemsWith call e c1 l
    return (p ++ r, c2)

/-- The elaboration of a call with nesting depth at most `n` (B4.4–B4.6). -/
def elabCall : Nat → Env → Ctx → Site → Callee → Option (List (PStep Nat) × Ctx)
  | 0, _, _, _, _ => none
  | n + 1, e, c, site, callee => callStep (itemsWith (elabCall n)) e c site callee

/-- The elaboration of items with nesting depth at most `n`. -/
def elabItems (n : Nat) : Env → Ctx → List Item → Option (List (PStep Nat) × Ctx) :=
  itemsWith (elabCall n)

/-- The plan of a site whose operand `i` has a sub-plan interrupted by a recoverable issue after
its `k` first elaborated steps (B4.4, `Flow0`; B4.6): the operands before `i`, the executed prefix
of the sub-plan, then `O3` of the live reservations in textual order. No `O6` and no
installation. -/
def elabFail (n : Nat) (e : Env) (c : Ctx) (ops : List Operand) (i k : Nat) :
    Option (List (PStep Nat)) := do
  let (p1, c1, infos) ← phase1 (elabItems n) e c 0 (ops.take i)
  let arg ← (ops[i]?).map fun | .mk _ _ a => a
  let (sp, _) ← elabItems n (arg.env e c1) c1 arg.parts.1
  return p1 ++ sp.take k ++ infos.filterMap fun o =>
    o.resv.map fun a => ⟨.release a, .recover, [⟨a, [], .observe, o.fp⟩]⟩

end Ern.ControlFlow.B4
