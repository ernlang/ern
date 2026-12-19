import Ern.ControlFlow.B4.Plan

/-!
# B7 — launch sites, symbolic plans and the structural projection R2 (B7.3, B7.4, B7.5)

Level 1 of block B7 of the control flow design text (concurrent control flow): the plan that the
reference interface designates for a resolved launch site, as data. The module imports only the
elaboration of block B4 (`Ern.ControlFlow.B4.Plan`), for `KOp` and `KMode`: no kernel step, no
precondition, no executor and no judgment of block B3 is in its dependency closure.

* `NS`, `Ref`, `Made`, `Tbl`, `Ref.res`: symbolic identities in four disjoint spaces (contexts,
  frames, authorities, places), each designating the creation that binds it (B6.3.4), and their
  resolution by the table of the creations of an executed prefix; no default value.
* `Req`: a request of the plan (an operation of S1 §60–§75, C4, C5, C7, C8).
* `Pos`, `Operand`, `Env`, `Site`: a resolved launch site (B7.3 table, B7.2.2 entry summary, the
  static structure that R2 reads, the explicit order of the by-value transfers).
* `r2`: the structural projection of B7.3 « R2 », a closure computed on the plan.
* `elab`, `abortPlan`: the plan of the site (B7.3, B7.4) and the plan of an interruption before
  `CommitBegin` (B7.7–8, first row).

Not represented: syntax (none is fixed), types and the type model of Spec 4 (a copy is admissible
by contract, `CopyValue` stages per its contract), the evaluation of the callee designation, and the
own protocols of a nested production (given as its emitted requests).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.ControlFlow.B4 (KOp KMode omap)

/-! ## Symbolic identities -/

/-- The identity spaces of a plan (B7.3; S1 §39, §42; C2): contexts, frames, authorities and
places are disjoint spaces. -/
inductive NS where
  | ctx
  | frame
  | auth
  | place
deriving DecidableEq, Repr

/-- A symbolic identity (B6.3.4, B7.3): an identity of space `ns` that exists before the site, or
the `i`-th identity of space `ns` created by the plan item `k`. -/
inductive Ref where
  | pre (ns : NS) (n : Nat)
  | made (ns : NS) (k i : Nat)
deriving DecidableEq, Repr

/-- The space of a reference. -/
def Ref.ns : Ref → NS
  | .pre ns _ => ns
  | .made ns _ _ => ns

/-- The same reference in a plan spliced at item offset `o` (a nested production keeps its own
references). -/
def Ref.shift (o : Nat) : Ref → Ref
  | .pre ns n => .pre ns n
  | .made ns k i => .made ns (k + o) i

/-- The identities created by one executed item, per space, read on the reached state (B6.3.4). -/
structure Made where
  ctxs : List Nat
  frames : List Nat
  auths : List Nat
  places : List Nat
deriving DecidableEq, Repr

/-- The creations of one space. -/
def Made.get (m : Made) : NS → List Nat
  | .ctx => m.ctxs
  | .frame => m.frames
  | .auth => m.auths
  | .place => m.places

/-- The table of the creations of an executed prefix, one entry per executed item (B6.3.4). -/
abbrev Tbl := List Made

/-- **Resolution of a symbolic identity** (B6.3.4, B7.3): an identity that exists before the
site is itself; the `i`-th identity of space `ns` created by item `k` is read in the entry `k` of
the table, in that space only; an item not yet executed, or a creation it did not make, resolves
to nothing. No default value. -/
def Ref.res (t : Tbl) : Ref → Option Nat
  | .pre _ n => some n
  | .made ns k i => (t[k]?).bind fun m => (m.get ns)[i]?

/-- A resolved reference of a created identity is read in its own space of the table. -/
theorem Ref.res_made {t : Tbl} {ns : NS} {k i n : Nat} (h : (Ref.made ns k i).res t = some n) :
    ∃ m, t[k]? = some m ∧ (m.get ns)[i]? = some n := by
  simp only [Ref.res, Option.bind_eq_some_iff] at h
  exact h

/-- A reference to an item beyond the table resolves to nothing (no default value). -/
theorem Ref.res_beyond {t : Tbl} {ns : NS} {k i : Nat} (hk : t.length ≤ k) :
    (Ref.made ns k i).res t = none := by
  simp [Ref.res, List.getElem?_eq_none hk]

/-! ## Requests -/

/-- A request of a plan (S1 §60–§75; C4, C5, C7, C8). For C5 each by-value pair names its source
and the index of its destination among the root locals of the new frame: the destination is the
fresh local that the step itself creates (C5 item 2). -/
inductive Req (α : Type) where
  | k (op : KOp α)
  | spawn (ps : List α) (ls : List (Option Nat × Nat))
  | spawnVal (ps : List α) (ls : List (Option Nat × Nat)) (vs : List (α × Nat))
  | term
  | join (d : α)
deriving DecidableEq, Repr

/-- Instantiation of an operation by a resolution function. -/
def kinst {α : Type} (f : α → Option Nat) : KOp α → Option (KOp Nat)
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

/-- Instantiation of a request; `none` when a reference does not resolve. -/
def Req.inst {α : Type} (f : α → Option Nat) : Req α → Option (Req Nat)
  | .k op => do return .k (← kinst f op)
  | .spawn ps ls => do return .spawn (← omap f ps) ls
  | .spawnVal ps ls vs => do
    return .spawnVal (← omap f ps) ls (← omap (fun v => (f v.1).map fun x => (x, v.2)) vs)
  | .term => some .term
  | .join d => do return .join (← f d)

/-- The same request with its references shifted by `o`. -/
def Req.shift (o : Nat) : Req Ref → Req Ref
  | .k op => .k (match op with
    | .derive s r m => .derive (s.shift o) (r.map (Ref.shift o)) m
    | .split s rs => .split (s.shift o) (rs.map (·.map (Ref.shift o)))
    | .release a => .release (a.shift o)
    | .transfer s d => .transfer (s.shift o) (d.shift o)
    | .depend q a => .depend (q.shift o) (a.shift o)
    | .enter ps ls => .enter (ps.map (Ref.shift o)) ls
    | .exit => .exit
    | .read a ls => .read (a.shift o) (ls.map (Ref.shift o))
    | .write a ls => .write (a.shift o) (ls.map (Ref.shift o))
    | .writeShared a ls => .writeShared (a.shift o) (ls.map (Ref.shift o))
    | .pin p => .pin (p.shift o)
    | .unpin n => .unpin n
    | .endUse p => .endUse (p.shift o)
    | .free p a => .free (p.shift o) (a.shift o)
    | .alloc pr ow ls => .alloc (pr.shift o) (ow.shift o) ls
    | .store a p => .store (a.shift o) (p.shift o))
  | .spawn ps ls => .spawn (ps.map (Ref.shift o)) ls
  | .spawnVal ps ls vs => .spawnVal (ps.map (Ref.shift o)) ls (vs.map fun v => (v.1.shift o, v.2))
  | .term => .term
  | .join d => .join (d.shift o)

/-! ## Resolved launch sites -/

/-- The positions of an operand at a launch site (B7.3 table). -/
inductive Pos where
  | observeAccess
  | modifyAccess
  | moveValue
  | copyValue
  | nested
deriving DecidableEq, Repr

/-- The position takes a fresh `O1 Observe` reservation at evaluation (B7.3 table). -/
def Pos.reserves : Pos → Bool
  | .observeAccess => true
  | .modifyAccess => true
  | .moveValue => true
  | _ => false

/-- The reservation is withdrawn by `O3` after admission (B7.3 table, B7.4). -/
def Pos.withdraws : Pos → Bool
  | .modifyAccess => true
  | .moveValue => true
  | _ => false

/-- The operand is transmitted by value, by a transfer of C5 (B7.3 table, B7.5). -/
def Pos.byValue : Pos → Bool
  | .moveValue => true
  | .copyValue => true
  | _ => false

/-- An operand of a resolved site (B7.3): its position, its designated place and that place's
leaves, its designated provider (an authority), the index of its destination among the root locals
of the new frame when it is transmitted by value, and for a nested production the requests of its
complete protocol, whose created references are relative to the production. -/
structure Operand where
  pos : Pos
  place : Ref
  fp : List Ref
  prov : Ref
  dst : Nat
  prod : List (Req Ref)
deriving DecidableEq, Repr

/-- A place of the static structure read by R2 (B7.3 « R2 »; S1 §40): its leaves and the places
inside its footprint, itself included. -/
structure SPlace where
  id : Ref
  leaves : List Ref
  sub : List Ref
deriving DecidableEq, Repr

/-- An authority of the static structure read by R2 (B7.3 « R2 »; S1 §42): its footprint and its
holder, a place (`some p`) or a frame (`none`). A root owned through `RootHeld` is held by its
owner place. -/
structure SAuth where
  id : Ref
  fp : List Ref
  holder : Option Ref
deriving DecidableEq, Repr

/-- The static structure of the site that R2 reads (B7.3 « R2 »): places and authorities. It is a
declared datum of the site, not a reading of a state. -/
structure Env where
  places : List SPlace
  auths : List SAuth
deriving DecidableEq, Repr

/-- A resolved launch site (B7.1, B7.2.2, B7.3): the protocol and activation of the launch; the
receiver, the arguments and the resolved implicit accesses in their order of presentation; the
local shape of the new frame; the explicit order of the by-value transfers, as occurrence indices;
the entry summary of the child (pairs of a leaf and a mode required before its first relevant
synchronization) and its promised ends (occurrence indices of parameters to be ended by `O3`
before C7); the static structure read by R2. -/
structure Site where
  proto : Nat
  act : Nat
  recv : Option Operand
  args : List Operand
  impl : List Operand
  locals : List (Option Nat × Nat)
  xorder : List Nat
  needs : List (Ref × KMode)
  ends : List Nat
  env : Env
deriving DecidableEq, Repr

/-- The operands in order of presentation: receiver, arguments, implicit accesses (B7.3, B7.4). -/
def Site.ops (s : Site) : List Operand := s.recv.toList ++ s.args ++ s.impl

/-! ## The structural projection R2 (B7.3 « R2 ») -/

/-- The leaves of a place of the structure; none for an unknown place. -/
def Env.leavesOf (e : Env) (p : Ref) : List Ref :=
  match e.places.find? (·.id == p) with
  | some x => x.leaves
  | none => []

/-- The places inside the footprint of a place, itself included. -/
def Env.subOf (e : Env) (p : Ref) : List Ref :=
  match e.places.find? (·.id == p) with
  | some x => x.sub
  | none => [p]

/-- An authority of the structure follows the plan into the new context, on the reached leaves
`L` and the moved places `mv` (B7.3 « R2 »): it is held by a place that moves with a transferred
part, or whose footprint is empty, or that has at least one reached leaf (the conservative
approximation of B7.3). Modes and suspensions are ignored. -/
def fires (e : Env) (mv L : List Ref) (a : SAuth) : Bool :=
  match a.holder with
  | some p => decide (p ∈ mv) || (e.leavesOf p).isEmpty || (e.leavesOf p).any (· ∈ L)
  | none => false

/-- The closure of R2 with fuel: the authorities still pending that fire add their footprints;
the iteration stops when none fires (B7.3 « R2 », point fixe). -/
def close (e : Env) (mv : List Ref) : Nat → List Ref → List SAuth → List Ref
  | 0, L, _ => L
  | n + 1, L, pend =>
    if pend.any (fires e mv L) then
      close e mv n (L ++ (pend.filter (fires e mv L)).flatMap (·.fp))
        (pend.filter fun a => !fires e mv L a)
    else L

/-- The moved places: the places inside each by-value source. -/
def moved (e : Env) (srcs : List Ref) : List Ref := srcs.flatMap e.subOf

/-- **R2** (B7.3 « R2 »): the reached leaves of the final structural projection, from the leaves
`L0` of the yielded parameters and the by-value sources `srcs` of the plan, closed under the
holders. It reads neither modes nor suspensions nor the success of a check; its fuel is the number
of authorities of the structure plus one. -/
def r2 (e : Env) (L0 srcs : List Ref) : List Ref :=
  close e (moved e srcs) (e.auths.length + 1) L0 e.auths

/-- A by-value source is reached by the new context (B7.3 « R2 »): one of its leaves is in R2. -/
def reached (e : Env) (L0 srcs : List Ref) (x : Ref) : Bool :=
  (e.leavesOf x).any (· ∈ r2 e L0 srcs)

/-! ## The elaborator (B7.3, B7.4, B7.5) -/

/-- The ends of a reservation (B7.3): its withdrawal by `O3` (replacement or preparation), its own
yield, its withdrawal on an interrupted edge, its own storage by `O8`. -/
inductive End7 where
  | replace
  | yield
  | withdraw
  | store
deriving DecidableEq, Repr

/-- The key of a reservation (B7.3): protocol, activation, occurrence. Its fresh authority is the
creation of its acquisition item, resolved by the table. -/
structure RKey where
  proto : Nat
  act : Nat
  occ : Nat
deriving DecidableEq, Repr

/-- The role of a plan item, produced by the elaborator from the operation and the occurrence
(B7.3): acquisition of a reservation, one of its ends, a replacement `O1 Modify`, a separate source
witness kept by the creator, the end of that witness, the launch request, a step of a nested
production. -/
inductive Role where
  | reserve (k : RKey)
  | finish (k : RKey) (e : End7)
  | replacement (k : RKey)
  | witness (k : RKey)
  | witnessEnd (k : RKey)
  | launch
  | produce (occ : Nat)
deriving DecidableEq, Repr

/-- A marker of the plan that is no kernel step (B7.4): admission, `CommitBegin`, the R2 decision
of a by-value source, the staging of a copy by its contract. -/
inductive Mark where
  | admission
  | commitBegin
  | r2 (occ : Nat) (reached : Bool)
  | copy (occ : Nat)
deriving DecidableEq, Repr

/-- A plan item: a request with its roles, or a marker. -/
inductive Item where
  | step (r : Req Ref) (roles : List Role)
  | mark (m : Mark)
deriving DecidableEq, Repr

/-- A symbolic plan. -/
abbrev Plan := List Item

/-- The number of evaluation items of an operand (B7.3 table, column « À l'évaluation »): one
reservation, one staging marker, or the requests of a nested production. -/
def Operand.blen (o : Operand) : Nat :=
  match o.pos with
  | .nested => o.prod.length
  | _ => 1

/-- The evaluation items of the operand `o` at occurrence `i`, starting at item `n` (B7.3 table):
a fresh `O1 Observe` on the designated provider and the designated leaves, keyed by protocol,
activation and occurrence; a staging marker for a copy; the complete protocol of a nested
production at its position. -/
def evalItems (s : Site) (n i : Nat) (o : Operand) : List Item :=
  match o.pos with
  | .nested => o.prod.map fun r => .step (r.shift n) [.produce i]
  | .copyValue => [.mark (.copy i)]
  | _ => [.step (.k (.derive o.prov o.fp .observe)) [.reserve ⟨s.proto, s.act, i⟩]]

/-- The item index of the first evaluation item of occurrence `i`. -/
def Site.start (s : Site) (i : Nat) : Nat := ((s.ops.take i).map Operand.blen).sum

/-- The fresh authority of the reservation of occurrence `i`: the creation of its acquisition. -/
def Site.resRef (s : Site) (i : Nat) : Ref := .made .auth (s.start i) 0

/-- The evaluation phase: the operands in order of presentation. -/
def evalAll (s : Site) : Nat → Nat → List Operand → List Item
  | _, _, [] => []
  | n, i, o :: os => evalItems s n i o ++ evalAll s (n + o.blen) (i + 1) os

/-- The occurrences with their operands. -/
def Site.occs (s : Site) : List (Nat × Operand) := (List.range s.ops.length).zip s.ops

/-- The withdrawals by `O3` after `CommitBegin`, in order receiver then arguments (B7.4). -/
def withdrawals (s : Site) : List Item :=
  s.occs.filterMap fun (i, o) =>
    if o.pos.withdraws then some (.step (.k (.release (s.resRef i))) [.finish ⟨s.proto, s.act, i⟩ .replace])
    else none

/-- The by-value pairs in the explicit order (B7.5 Transfer: « pour chaque paire dans l'ordre
explicite »): no topological sort. -/
def Site.pairs (s : Site) : List (Ref × Nat) :=
  s.xorder.filterMap fun j => (s.ops[j]?).bind fun o => if o.pos.byValue then some (o.place, o.dst)
    else none

/-- The by-value sources of the plan, in the explicit order. -/
def Site.vsrcs (s : Site) : List Ref := s.pairs.map (·.1)

/-- The leaves designated by the yielded accesses: the seeds of R2 (B7.3 « R2 »). -/
def Site.seedLeaves (s : Site) : List Ref :=
  s.ops.flatMap fun o => if o.pos == .observeAccess || o.pos == .modifyAccess then o.fp else []

/-- The R2 decision of a by-value source of the site (B7.3 « R2 »). -/
def Site.reaches (s : Site) (x : Ref) : Bool := reached s.env s.seedLeaves s.vsrcs x

/-- The acquisition of occurrence `i` after the withdrawals (B7.3 table, B7.4, B7.3 « R2 »): a
fresh `O1 Modify` replacement for `ModifyAccess`; for `MoveValue`, the R2 decision, then a
separate witness only for a source out of reach. -/
def acqItems (s : Site) (i : Nat) (o : Operand) : List Item :=
  match o.pos with
  | .modifyAccess => [.step (.k (.derive o.prov o.fp .modify)) [.replacement ⟨s.proto, s.act, i⟩]]
  | .moveValue =>
    if s.reaches o.place then [.mark (.r2 i true)]
    else [.mark (.r2 i false), .step (.k (.derive o.prov o.fp .modify)) [.witness ⟨s.proto, s.act, i⟩]]
  | _ => []

/-- The acquisitions, in order receiver then arguments, on successive states (B7.4). -/
def acquisitions (s : Site) : List Item := s.occs.flatMap fun (i, o) => acqItems s i o

/-- The prefix of the plan up to the launch request: evaluation, admission, `CommitBegin`,
withdrawals, acquisitions (B7.3, B7.4). -/
def prelude (s : Site) : List Item :=
  evalAll s 0 0 s.ops ++ [.mark .admission, .mark .commitBegin] ++ withdrawals s ++ acquisitions s

/-- The item index of the acquisition of occurrence `i` in the prelude, if it has one. -/
def Site.acqIndex (s : Site) (i : Nat) : Option Nat :=
  let base := (evalAll s 0 0 s.ops).length + 2 + (withdrawals s).length
  let before := ((s.occs.take i).flatMap fun (j, o) => acqItems s j o).length
  match s.ops[i]? with
  | some o => match o.pos with
    | .modifyAccess => some (base + before)
    | .moveValue => if s.reaches o.place then none else some (base + before + 1)
    | _ => none
  | none => none

/-- The yielded parameter of occurrence `i` (B7.3 table): the reservation itself for
`ObserveAccess`, the replacement for `ModifyAccess`. -/
def Site.param (s : Site) (i : Nat) (o : Operand) : Option Ref :=
  match o.pos with
  | .observeAccess => some (s.resRef i)
  | .modifyAccess => (s.acqIndex i).map fun k => .made .auth k 0
  | _ => none

/-- The launch request (C4 or C5, B7.5) with its roles: the launch, and the own yield of every
`ObserveAccess` reservation. -/
def launchItem (s : Site) : Item :=
  let ps := s.occs.filterMap fun (i, o) => s.param i o
  let r : Req Ref := if s.pairs.isEmpty then .spawn ps s.locals else .spawnVal ps s.locals s.pairs
  .step r (.launch :: s.occs.filterMap fun (i, o) =>
    if o.pos == .observeAccess then some (.finish ⟨s.proto, s.act, i⟩ .yield) else none)

/-- The ends of the separate witnesses after the composite (B7.3 « R2 »: a source out of reach
keeps its witness, released after the composite at its designated end). -/
def witnessEnds (s : Site) : List Item :=
  s.occs.filterMap fun (i, _) => (s.acqIndex i).bind fun k =>
    match s.ops[i]? with
    | some o => if o.pos == .moveValue then
        some (.step (.k (.release (.made .auth k 0))) [.witnessEnd ⟨s.proto, s.act, i⟩]) else none
    | none => none

/-- **The elaborator of a launch site** (B7.3, B7.4, B7.5): evaluation in order of presentation
(reservations, staging, nested productions), admission, `CommitBegin` (always, even with nothing to
replace), withdrawals then acquisitions in order receiver then arguments, the R2 decision of each
by-value source, the launch request C4 or C5 with its parameters and its pairs in the explicit
order, the ends of the kept witnesses. -/
def elabSite (s : Site) : Plan := prelude s ++ [launchItem s] ++ witnessEnds s

/-- **The plan of an interruption before `CommitBegin`** at evaluation item `j` (B7.7–8, first
row): `O3` of all and only the reservations acquired before `j`, in reverse order of acquisition,
`Observe` reservations included. The own protocols of nested productions are theirs. -/
def abortPlan (s : Site) (j : Nat) : Plan :=
  ((s.occs.filter fun (i, o) => o.pos.reserves && decide (s.start i < j)).map fun (i, _) =>
    Item.step (.k (.release (s.resRef i))) [.finish ⟨s.proto, s.act, i⟩ .withdraw]).reverse

end Ern.ControlFlow.B7
