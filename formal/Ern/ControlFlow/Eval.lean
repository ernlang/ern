import Ern.ControlFlow.Waiting

/-!
# The represented operations and their interface (B1.4)

For each request of `Request.Demand` (B1.4.2–8, B1.3, B1.6; B2.1.4–5 for O14 and O13):

* the resolution of its region against the current state (`region`; B1.1.7);
* its legality (`Legal`), the conjunction of the inherited kernel preconditions (`KPre`) and of the
  requirements of the safe interface (`Contract`): use of the designation, type, content,
  classification, representation, and the encapsulation of S2 C22 (B1.1.6). Both read the acting
  context, the request and the state before the transition;
* its admissible observations for the two machines of B1.8 (`Adm`);
* the inherited step relation it projects to (`KOut`), its public labels, its effects on the
  authority state and on the contents, and its exact result;
* the agreement of the classes with the inherited outcomes (`kout_agrees`, `class_outcomes`) and the
  laws `IF-01`, `IF-02`, `IF-05` (`coreIface_laws`; B1.1.6).

`KOut` is used by the success relation and never by `Legal`, `Enabled` or `Adm`.

An ordinary access to a leaf of the Atomic class follows S2 C36 and C42. An access to a Synchronized
leaf relies on the named protocol `Contracts.Protocol`. In both cases the content is not in `V`
(B1.1.5) and the observation is constrained only by the domain of the machine: its source belongs to
the correspondence with event graphs (B1.4.6–8).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## Resolution and contents -/

/-- The region of the place `p`, resolved against the current state (B1.1.7): its leaves. -/
def region (S : SC) (p : Nat) : List Nat := footprint S.P p

/-- The regions of an O2 (S1 §61; B1.1.7), each the union of the leaves of its places. -/
def splitRegions (S : SC) (rs : List (List Nat)) : List (List Nat) := rs.map fun r => r.flatMap (region S)

/-- The designations that an O2 of the authority designated on `p` returns (S1 §61): the authorities of the
regions in their order, each on its place when the region is one place, on `p` otherwise. -/
def splitDesigs (n p : Nat) (rs : List (List Nat)) : List (Nat × Nat) :=
  rs.zipIdx.map fun r => (n + r.2, match r.1 with
    | [q] => q
    | _ => p)

/-- The single unit of a region (S2 C37, C38), absent when the region is not one leaf. -/
def unitOf : List Nat → Option Nat
  | [l] => some l
  | _ => none

/-! ### The place that a stored authority designates (B6.3.5) -/

/-- The places `P`, without their owners, followed by the shape `s` at a new base (S1 §63.2, §71). -/
def UnitShape.laid (s : UnitShape) (P : List Place) : List Place :=
  (P.map fun x => { x with owner := .frame 0 }) ++ (s.at P.length).map fun e => ⟨e.1, .frame 0, e.2⟩

/-- The place `q` has the ordered shape `s` (S1 §63.2; B4.5.2): it corresponds to this shape placed after all the places (`hasShape_iff`). -/
def HasShape (P : List Place) (q : Nat) (s : UnitShape) : Prop := s.OneRoot ∧ SameShape (s.laid P) q P.length

instance (P : List Place) (q : Nat) (s : UnitShape) : Decidable (HasShape P q s) := by unfold HasShape; infer_instance

/-- The place that the authority `x` designates at the declared shape `s` (B6.3.4–5; S1 §40, §60): its leaves are those of the footprint of `x`, and its ordered shape is `s`. There is one at most (`HasShape.unique`), and it is
the place designated at the O1 (`pointee_derived`). An authority of an O2 on several places can have none (S1 §61). -/
def pointee (S : SC) (s : UnitShape) (x : Nat) : Option Nat := (S.A[x]?).bind fun y =>
  (List.range S.P.length).find? fun q => decide ((∀ l ∈ y.footprint, l ∈ region S q) ∧ (∀ l ∈ region S q, l ∈ y.footprint) ∧ HasShape S.P q s)

theorem pointee_spec {S : SC} {s : UnitShape} {x q : Nat} {y : Authority} (hy : S.A[x]? = some y) (h : pointee S s x = some q) :
    q < S.P.length ∧ (∀ l ∈ y.footprint, l ∈ region S q) ∧ (∀ l ∈ region S q, l ∈ y.footprint) ∧ HasShape S.P q s := by
  unfold pointee at h
  rw [hy, Option.bind_some] at h
  have hc := List.find?_some h
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h), of_decide_eq_true hc⟩

/-- The authority stored in the place `l`, if there is one (B1.1.5; B3.9.1, `StoredUnique`). -/
def stored (S : SC) (l : Nat) : Option Nat := (List.range S.A.length).find? fun x => decide (HeldBy S x l)

/-- What the read of the pointer field `p` of the declared shape `s` gives (B1.1.4–6; B6.3.5): the designation through the authority stored in its leaf, or the contents alone, as for any ordinary read. A designation is never deduced from the contents. -/
def followed (S : SC) (p : Nat) (s : UnitShape) (vs : List Nat) : LVal :=
  (((unitOf (region S p)).bind (stored S)).bind fun x => (pointee S s x).map fun q => LVal.desig x q).getD (.data vs)

/-- The value that the contents `vs` assign to the leaf `l` of the region `ls`. -/
def assoc : List Nat → List Nat → Nat → Option Nat
  | l' :: ls, v :: vs, l => if l = l' then some v else assoc ls vs l
  | _, _, _ => none

/-! ### The reference mutex on the value that a request designates (B7.19–21; S2 C12) -/

/-- The slot of `guarded` in the mutex value `m`, at its declared position (S2 C12). -/
def slotAt (L : MutexLayout) (S : SC) (m : Nat) : Option Nat := (kids S.P m)[L.guardedField]?

/-- The controller of the mutex value `m`, at its declared position (S2 C12). -/
def controllerAt (L : MutexLayout) (S : SC) (m : Nat) : Option Nat := (kids S.P m)[L.controlField]?

/-- The authority that the slot of the mutex value `m` stores (S2 C12, C13.1), if there is one. -/
def guardOf (L : MutexLayout) (S : SC) (m : Nat) : Option Nat := (slotAt L S m).bind (stored S)

/-- The entry of the mutex value `m` (S2 C12): the first one whose `guarded` is the authority that the slot of `m` stores. This authority is active, so the entry is live. The
association is positional: it follows `m` through a transfer of the whole value. -/
def lockAt (L : MutexLayout) (S : SC) (reg : SyncReg) (m : Nat) : Option Nat := (guardOf L S m).bind fun g =>
  (List.range reg.length).find? fun i => decide (OptP (reg[i]?) (fun e => e.guarded = g) False)

theorem lockAt_some {L : MutexLayout} {S : SC} {reg : SyncReg} {m i : Nat} (h : lockAt L S reg m = some i) :
    ∃ e, reg[i]? = some e ∧ guardOf L S m = some e.guarded := by
  obtain ⟨g, hg, h⟩ := Option.bind_eq_some_iff.1 h
  have hc : OptP (reg[i]?) (fun e => e.guarded = g) False := by simpa using List.find?_some h
  cases he : reg[i]? with
  | none => rw [he] at hc; exact hc.elim
  | some e => rw [he] at hc; exact ⟨e, rfl, by rw [hg, show e.guarded = g from hc]⟩

/-- The registry where the entry `i` records the grant `g` (S2 C16–C18, effects). -/
def SyncReg.grants (reg : SyncReg) (i : Option Nat) (g : Option Nat) : SyncReg :=
  match i.bind fun i => (reg[i]?).map fun e => (i, e) with
  | some (i, e) => reg.set i { e with grant := g }
  | none => reg

theorem SyncReg.grants_eq {reg : SyncReg} {i : Nat} {e : SyncEntry} (h : reg[i]? = some e) (g : Option Nat) :
    SyncReg.grants reg (some i) g = reg.set i { e with grant := g } := by
  unfold SyncReg.grants; simp [h]

/-! ### The creation of a context (B7.5; S2 C4, C5) -/

/-- The transfers of a creation, each destination being placed in the locals of the new frame (S2 C5, item 2). -/
def boards (S : SC) (vs : List (Nat × Nat × Nat)) : List (Nat × Nat) := vs.map fun v => (v.2.1, S.P.length + v.2.2)

/-- The preconditions of C4 without transfer, and those of C5 otherwise (S2 C4, C5). -/
def LaunchPre (k : K) (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) : List (Nat × Nat) → Prop
  | [] => SpawnPre S c ps ls
  | v :: vs => SpawnValPre k S c ps ls (v :: vs)

instance (k : K) [DecidablePred k.Pinned] (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) (vs : List (Nat × Nat)) :
    Decidable (LaunchPre k S c ps ls vs) := by cases vs <;> unfold LaunchPre <;> infer_instance

/-- The effect of C4 or of C5 (S2 C4, C5). -/
def launchEff (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) : List (Nat × Nat) → SC
  | [] => spawnEff S c ps ls
  | v :: vs => spawnValEff S c ps ls (v :: vs)

/-- The inherited step of a creation (S2 C4, C5). -/
def LaunchStep (k : K) (S : SC) (c : Nat) (ps : List Nat) (ls : LocalShape) : List (Nat × Nat) → Outcome3 SC → Prop
  | [] => SpawnStep S c ps ls
  | v :: vs => SpawnValStep k S c ps ls (v :: vs)

theorem launchStep_guarded {k : K} {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} (vs : List (Nat × Nat)) (out : Outcome3 SC) :
    LaunchStep k S c ps ls vs out ↔ Guarded (LaunchPre k S c ps ls vs) (launchEff S c ps ls vs) out := by
  cases vs <;> exact Iff.rfl

/-- The label of a creation: that of C4 without transfer, that of C5 otherwise (B7.5). -/
def launchLabel (c : Nat) (ps : List Nat) (ls : LocalShape) : List (Nat × Nat) → Label
  | [] => .spawn c ps ls
  | v :: vs => .spawnVal c ps ls (v :: vs)

variable (Θ : Contracts)

/-- The contents after the establishment of `vs` on the leaves `ls` (B1.4.2–5, B1.4.5): only the
ordinary leaves written have an entry in `V` (B1.1.5). -/
def setContents (V : Content) (ls vs : List Nat) : Content := fun l =>
  if Ordinary Θ l then (assoc ls vs l).or (V l) else V l

/-- The leaf of `src` whose content an O4 to `dst` puts on the leaf `l` (S1 §63.2), if any. -/
def sourceOf (S : SC) (src dst l : Nat) : Option Nat :=
  (region S src).find? fun l₀ => decide (corr S.P src dst l₀ = some l)

/-- The contents after an O4 (B1.4.5; B3.9.1; S1 §63): each corresponding leaf of the destination receives the
entry of its source leaf, the source leaves lose theirs, and the others keep it. -/
def moveContents (S : SC) (src dst : Nat) (V : Content) : Content := fun l =>
  match sourceOf S src dst l with
  | some l₀ => V l₀
  | none => if l ∈ region S src then none else V l

/-- The contents after a step from `S` to `S'` that ends the leaves `ended` (B1.4.5): the entries of
these leaves and of the leaves whose storage dies with the step (S2 C22.4, `Dying`) are removed. -/
def dropContents (S S' : SC) (ended : List Nat) (V : Content) : Content := fun l =>
  if l ∈ ended ∨ Dying S S' l then none else V l

/-- The contents after the transfers `vs` of a C5, in their order (B7.5, phase 2; B1.4.5): each one moves its entries as an O4, in the state that the earlier ones have left. -/
def carryContents (c : Nat) : SC → List (Nat × Nat) → Content → Content
  | _, [], V => V
  | S, v :: vs, V => carryContents c (transferEffC S c v.1 v.2) vs (moveContents S v.1 v.2 V)

/-- Coherence of written contents with the authorities that the written leaves keep (B1.4.2–5, row
ordinary or shared write; B1.1.5): on an ordinary leaf that holds a stored authority, the
value written is its passive representation. -/
def HeldCompat (S : SC) (ls vs : List Nat) : Prop :=
  ∀ l ∈ ls, Ordinary Θ l → ∀ a ∈ List.range S.A.length, HeldBy S a l →
    assoc ls vs l = some (Θ.repr a)

/-! ## Labels and effects -/

variable {Θ}

/-- The public labels of a successful request (B1.1.8–9): the inherited transition it projects to; none
for the forms `value` and `local`. -/
def labels (st : Shared) (c : Nat) : Demand Θ → Obs → List Label
  | .value _ _, _ | .pure _ _, _ => []
  | .readV a p, _ | .follow a p _, _ => [.kernel c (.read a (region st.S p))]
  | .write a p _, _ => [.kernel c (.write a (region st.S p))]
  | .endV p, _ => [.kernel c (.endUse p)]
  | .observe a p ord, .val v =>
      (unitOf (region st.S p)).toList.map fun l => .readShared c a l ord v
  | .store a p ord _, _ => [.writeShared c a (region st.S p) ord .store]
  | .rmw a p ord _ _, .val v => [.writeShared c a (region st.S p) (some ord) (.rmw v)]
  | .cas a p sc fl _ _ _, .cas v b => (unitOf (region st.S p)).toList.map fun l =>
      .cas c a l sc fl (if b then .success v else .failure v)
  | .join d, _ => [.join c d]
  | .derive a p m, _ => [.kernel c (.derive a (region st.S p) m)]
  | .release a, _ => [.kernel c (.release a)]
  | .split a _ rs, _ => [.kernel c (.split a (splitRegions st.S rs))]
  | .transfer _ src _ dst, _ => [.kernel c (.transfer src dst)]
  | .depend _ q x, _ => [.kernel c (.depend q x)]
  | .install x _ p, _ => [.kernel c (.store x p)]
  | .pin _ p, _ => [.kernel c (.pin p)]
  | .unpin _ _ o, _ => [.kernel c (.unpin o)]
  | .alloc pr ow s, _ => [.kernel c (.alloc pr ow (s.at st.S.P.length))]
  | .free p a, _ => [.kernel c (.free p a)]
  | .bootDerive src rg m, _ => [.kernel c (.derive src rg m)]
  | .bootEnter ps ls, _ => [.kernel c (.enter ps ls)]
  | .bootExit, _ => [.kernel c .exit]
  | .enter ps s, _ => [.kernel c (.enter ps (s.at st.S.P.length))]
  | .exit, _ => [.kernel c .exit]
  | .launch ps s vs, _ => [launchLabel c ps (s.at st.S.P.length) (boards st.S vs)]
  | .finish, _ => [.terminate c]
  | .mutex (.create m), _ => (guardOf Θ.L st.S m.2).toList.map (.newMutex c ·)
  | .mutex (.acquire m _), _ => (lockAt Θ.L st.S st.L.reg m.2).toList.map (.acquire c ·)
  | .mutex (.unlock m _), _ => (lockAt Θ.L st.S st.L.reg m.2).toList.map (.unlock c ·)
  | .mutex (.recover m), _ => (lockAt Θ.L st.S st.L.reg m.2).toList.map (.resetLock c ·)
  | _, _ => []

/-- The effect of a successful request on the authority state (B1.4.2–8, B2.1.4–5; the effects of S1 §60–§65,
§67–§75 and S2 C4–C7, C16, C17, C39). -/
def effS (S : SC) (c : Nat) : Demand Θ → Obs → SC
  | .write _ p _, _ => S.set (write3Eff (S.view c) (region S p))
  | .endV p, _ => S.set (endUseEff (S.view c) p)
  | .store _ p _ _, _ | .rmw _ p _ _ _, _ | .cas _ p _ _ _ _ _, .cas _ true =>
      writeSharedCEff S c (region S p)
  | .derive a p m, _ => S.set (deriveEff (S.view c) a (region S p) m)
  | .release a, _ => S.set (releaseEff (S.view c) a)
  | .split a _ rs, _ => S.set (splitEff (S.view c) a (splitRegions S rs))
  | .transfer _ src _ dst, _ => transferEffC S c src dst
  | .depend _ q x, _ => dependEffC S c q x
  | .install x _ p, _ => storeEffC S c x p
  | .pin _ p, _ => S.set (pinEff (S.view c) p)
  | .unpin _ _ o, _ => S.set (unpinEff (S.view c) o)
  | .alloc _ ow s, _ => S.set (allocEff (S.view c) ow (s.at S.P.length))
  | .free p _, _ => S.set (freeEff (S.view c) p)
  | .bootDerive src rg m, _ => S.set (deriveEff (S.view c) src rg m)
  | .bootEnter ps ls, _ => enterEffC S c ps ls
  | .bootExit, _ => exitEffC S c
  | .enter ps s, _ => enterEffC S c ps (s.at S.P.length)
  | .exit, _ => exitEffC S c
  | .launch ps s vs, _ => launchEff S c ps (s.at S.P.length) (boards S vs)
  | .finish, _ => termEffC S c
  | .mutex (.acquire m _), _ => match guardOf Θ.L S m.2 with
    | some g => deriveSyncEff S c g
    | none => S
  | .mutex (.unlock _ g), _ => prospectiveUnlock S c g.1
  | _, _ => S

/-- The effect of a successful request on the administration (B1.1.1–3; B7.19–21; S2 C13, C16–C18): only the operations of a mutex change it. -/
def effL (st : Shared) : Demand Θ → Admin
  | .mutex (.create m) => match guardOf Θ.L st.S m.2 with
    | some g => ⟨st.L.reg ++ [⟨g, none⟩], st.L.ar⟩
    | none => st.L
  | .mutex (.acquire m _) => ⟨SyncReg.grants st.L.reg (lockAt Θ.L st.S st.L.reg m.2) (some st.S.A.length), st.L.ar⟩
  | .mutex (.unlock m _) | .mutex (.recover m) => ⟨SyncReg.grants st.L.reg (lockAt Θ.L st.S st.L.reg m.2) none, st.L.ar⟩
  | _ => st.L

/-- The effect of a successful request on the contents (B1.4.2–5, B1.4.5): the written leaves receive
the established contents; `endV` removes the leaves it ends and those that die with it; O13 and the frame
exit, of the entry or of a call, remove the leaves that die. O4 moves the entries with the value, and O8 establishes the passive
representation of the authority on its target, if that is an ordinary leaf (B3.9.1). O3 keeps the passive
content (B1.1.5), and the leaves of a new unit or of a new frame have none (S1 §71, §72); O2, O5, O15 and O16 change no content.
A single RMW or CAS writes one Atomic unit, outside `V`, and so does each operation of a mutex on its controller. A C5 moves the entries of each of its
sources to their positions in the new frame, and a C7 removes those of the leaves that die, as an O7. -/
def effV (S : SC) (c : Nat) (V : Content) : Demand Θ → Obs → Content
  | .write _ p vs, _ | .store _ p _ vs, _ => setContents Θ V (region S p) vs
  | .endV p, o => dropContents S (effS S c (.endV p : Demand Θ) o) (region S p) V
  | .transfer _ src _ dst, _ => moveContents S src dst V
  | .install x _ p, _ => setContents Θ V [p] [Θ.repr x]
  | .free p a, o => dropContents S (effS S c (.free p a : Demand Θ) o) [] V
  | .bootExit, o => dropContents S (effS S c (.bootExit : Demand Θ) o) [] V
  | .exit, o => dropContents S (effS S c (.exit : Demand Θ) o) [] V
  | .launch _ s vs, _ => carryContents c (spawnCreate S c (s.at S.P.length)) (boards S vs) V
  | .finish, o => dropContents S (effS S c (.finish : Demand Θ) o) [] V
  | _, _ => V

/-- The result edge and the result of a successful request in the state `S`, from the actual observation of
the transition (B1.2, B1.4.1, B1.4.6–8). O1 returns the designation of its region through the new
authority, O2 one for each region, and O14 that of the new root through its root authority (S1 §60, §61, §71;
B2.1.4). O15 returns the identity of its obligation (S1 §74). The O6 of a call returns the identities of the new frame,
of its first root authority and of its first place (S1 §72): the control installs them in the callee, and no name of
the source receives them. A creation returns the identity of the new context, as data (B7.1), and the acquisition of a mutex the designation of the protected storage
through the fresh grant (S2 C16). The operations without a value complete without a result. -/
def result (S : SC) : Demand Θ → Obs → Edge × Option LVal
  | .value _ v, _ => (.normal, some v)
  | .pure f args, _ => (.normal, some (Θ.pureFn f args))
  | .readV _ _, .content vs => (.normal, some (.data vs))
  | .follow _ p s, .content vs => (.normal, some (followed S p s vs))
  | .observe _ _ _, .val v => (.normal, some (.data [v]))
  | .rmw _ _ _ f args, .val v => (.normal, some (Θ.modRes f args v (Θ.modFn f args v)))
  | .cas _ _ _ _ _ _ _, .cas v b => (if b then .normal else .casFailure, some (.data [v]))
  | .derive _ p _, _ => (.normal, some (.desig S.A.length p))
  | .split _ p rs, _ => (.normal, some (.desigs (splitDesigs S.A.length p rs)))
  | .pin _ _, _ => (.normal, some (.data [S.pins.length]))
  | .alloc _ _ _, _ => (.normal, some (.desig S.A.length S.P.length))
  | .enter _ _, _ => (.normal, some (.data [S.nF, S.A.length, S.P.length]))
  | .launch _ _ _, _ => (.normal, some (.data [S.C.length]))
  | .mutex (.acquire m s), _ => (.normal, ((guardOf Θ.L S m.2).bind (pointee S s)).map (.desig S.A.length ·))
  | _, _ => (.normal, none)

/-! ## Observations (B1.4.6–8, B1.8) -/

/-- **The leaves that an O4 or a C5 moves and whose content `V` does not follow** (B1.1.5; B8.3): those of the classes `Atomic` and `Synchronized` among the leaves of the sources, in the order of the values. -/
def Demand.relayed (S : SC) : Demand Θ → List Nat
  | .transfer _ src _ _ => (region S src).filter fun l => decide (¬ Ordinary Θ l)
  | .launch _ _ vs => vs.flatMap fun v => (region S v.2.1).filter fun l => decide (¬ Ordinary Θ l)
  | _ => []

/-- What a transfer observes for these leaves: one value for each, or nothing if there is none. -/
def Relays (ls : List Nat) : Obs → Prop
  | .none => ls = []
  | .content vs => ls ≠ [] ∧ vs.length = ls.length
  | _ => False

/-- The shape of the observation of a request (B1.1.6, B1.1.7), indexed by the resolved region. A transfer observes the values that it reads on the leaves that `V` does not follow (B8.3); the contents of the ordinary ones are those of `V`. Its control receives none of them. -/
def Shape (S : SC) : Demand Θ → Obs → Prop
  | .transfer a src a' dst, o => Relays (Demand.relayed S (.transfer a src a' dst : Demand Θ)) o
  | .launch ps s vs, o => Relays (Demand.relayed S (.launch ps s vs : Demand Θ)) o
  | .readV _ p, .content vs | .follow _ p _, .content vs => vs.length = (region S p).length
  | .observe _ _ _, .val _ => True
  | .rmw _ _ _ _ _, .val _ => True
  | .cas _ _ _ _ _ _ _, .cas _ _ => True
  | .readV _ _, _ | .follow _ _ _, _ | .observe _ _ _, _ | .rmw _ _ _ _ _, _ | .cas _ _ _ _ _ _ _, _ => False
  | _, o => o = .none

variable (Θ) in
/-- The values that a machine admits for the read component of leaf `l` (B1.4.6–8, B1.8): the raw
decoding relation, or the valid values of its type. -/
def LeafDom : Mach → Nat → Nat → Prop
  | .raw => Θ.RawOK
  | .typed => Θ.Valid

variable (Θ) in
/-- The branch relation of a comparison (B1.4.6–8): success implies a match, and a match under the
strong contract implies success. -/
def BranchOK (m : Mach) (q : Θ.CmpOp) (e v : Nat) (b : Bool) : Prop :=
  (b = true → Θ.Match m q e v) ∧ (Θ.Strong q → Θ.Match m q e v → b = true)

/-- The structurally admissible observations (B1.4.6–8, B1.8). An ordinary read observes the entry of
`V` on each ordinary leaf; the value of another leaf is constrained by the domain of the machine
only. The values that a transfer conveys from the leaves that `V` does not follow are no observation of the
private control (B8.3): no domain constrains them here, and their sources justify them, by `rf` on an atomic unit and by an
eligible source on a `Synchronized` leaf. -/
def Adm (m : Mach) (r : Demand Θ) (st : Shared) (o : Obs) : Prop :=
  Shape st.S r o ∧ match r, o with
  | .readV _ p, .content vs | .follow _ p _, .content vs => ∀ l ∈ region st.S p,
      (Ordinary Θ l → assoc (region st.S p) vs l = st.V l) ∧
      (¬ Ordinary Θ l → ∀ v, assoc (region st.S p) vs l = some v → LeafDom Θ m l v)
  | .observe _ p _, .val v | .rmw _ p _ _ _, .val v => ∀ l ∈ region st.S p, LeafDom Θ m l v
  | .cas _ p _ _ q e _, .cas v b => (∀ l ∈ region st.S p, LeafDom Θ m l v) ∧ BranchOK Θ m q e v b
  | _, _ => True

/-- The contents that the reads of a transfer give (B8.3): those of `V`, and the observed ones where `V` has none. -/
def Demand.conveyed (st : Shared) (d : Demand Θ) (o : Obs) : Content := match o with
  | .content vs => fun l => (st.V l).or (assoc (d.relayed st.S) vs l)
  | _ => st.V

/-! ## Legality (B1.1.6, B1.2) -/

/-- The inherited kernel preconditions of a request (B1.1.6). For an RMW the condition is required
whatever the observed value; for a CAS it is that of the C37 observation of the failure branch,
which `cas_branches` shows equal to that of the success branch. The enablement of `join` and of an acquisition and the
availability of the provider of O14 are not part of it (B1.3; S2 C16): an illegal acquisition is one whatever the grant. -/
def KPre (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  match r with
  | .value _ _ | .pure _ _ => True
  | .readV a p | .follow a p _ => Read3Pre (st.S.view c) a (region st.S p)
  | .write a p _ => Write3Pre (st.S.view c) a (region st.S p)
  | .endV p => EndUsePre Θ.ks.toK (st.S.view c) p
  | .observe a p ord => OptP (unitOf (region st.S p))
      (fun l => ReadSharedPre Θ.ks st.S c a l ord) False
  | .store a p ord _ => WriteSharedCPre Θ.ks st.S c a (region st.S p) ord .store
  | .rmw a p ord _ _ => ∀ v, WriteSharedCPre Θ.ks st.S c a (region st.S p) (some ord) (.rmw v)
  | .cas a p sc fl _ _ _ => CasOrdersOK sc fl ∧ OptP (unitOf (region st.S p))
      (fun l => ReadSharedPre Θ.ks st.S c a l fl) False
  | .join d => JoinLegal st.S c d
  | .derive a p m => DerivePre (st.S.view c) a (region st.S p) m
  | .release a => ReleasePre (st.S.view c) a
  | .split a _ rs => SplitPre Θ.ks.toK (st.S.view c) a (splitRegions st.S rs)
  | .transfer _ src _ dst => TransferPreC Θ.ks.toK st.S c src dst
  | .depend _ q x => DependPreC st.S c q x
  | .install x _ p => StorePreC st.S c x p
  | .pin _ p => PinPre (st.S.view c) p
  | .unpin _ _ o => UnpinPre Θ.ks.toK (st.S.view c) o
  | .alloc pr ow s => AllocStatic Θ.ks.toK (st.S.view c) pr ow (s.at st.S.P.length)
  | .free p a => FreePre Θ.ks.toK (st.S.view c) p a
  | .bootDerive src rg m => DerivePre (st.S.view c) src rg m
  | .bootEnter ps ls => EnterPreC st.S c ps ls
  | .bootExit | .exit => ExitPreC Θ.ks.toK st.S c
  | .enter ps s => EnterPreC st.S c ps (s.at st.S.P.length)
  | .launch ps s vs => LaunchPre Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs)
  | .finish => TermPre Θ.ks.toK st.S c
  | .mutex (.create m) => OptP (guardOf Θ.L st.S m.2) (fun g => NewMutexPre Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g) False
  | .mutex (.acquire m _) => OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => AcquireLegal Θ.L st.S st.L.reg c i) False
  | .mutex (.unlock m g) => OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => UnlockPre Θ.L st.S st.L.reg c i ∧
      (st.L.reg[i]?).bind (·.grant) = some g.1) False
  | .mutex (.recover m) => OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => ResetLockPre Θ.L st.S st.L.reg c i) False

/-- The enablement of a request (B1.2, B1.3; B7.14; S2 C8, C16): `join` waits for the completion of its target, and an acquisition for an entry without recorded grant, active or
not. -/
def Enabled (r : Demand Θ) (st : Shared) : Prop :=
  match r with
  | .join d => JoinEnabled st.S d
  | .mutex (.acquire m _) => OptP ((lockAt Θ.L st.S st.L.reg m.2).bind (st.L.reg[·]?)) (fun e => e.grant = none) False
  | _ => True

/-- S2 C22 for a request (B1.1.6): every inherited transition it may project to, whatever its
observation, is a step of the safe abstraction. A request that waits projects to none, and what its access needs of S2 C22.6 is asked apart (`Contract`). -/
def Encap (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  Enabled r st → ∀ o, Shape st.S r o → ∀ lbl ∈ labels st c r o,
    EncapStep Θ.pm Θ.ks Θ.L st.kern lbl (effS st.S c r o, (effL st r).reg, (effL st r).ar)

/-- The accesses to the Synchronized leaves of a region rely on an established named protocol
(B1.4.6–8). -/
def ProtocolOK (st : Shared) (c a : Nat) (ls : List Nat) : Prop :=
  ∀ l ∈ ls, Θ.ks.SharedDiscipline l = some .synchronized → Θ.Protocol st.kern c a l

/-- S2 C42 for an ordinary access through `a` (B1.4.6–8, S2 C36): on an Atomic leaf, `a` is exercisable
in `Modify` and has the effective mode `Modify`. -/
def ExclusiveOK (S : SC) (c a : Nat) (ls : List Nat) : Prop :=
  ∀ l ∈ ls, AtomicLeaf Θ.ks l →
    (S.view c).ExercisableAt a .modify ∧ effective (S.view c) a l = some .modify

/-- The contents `vs` written on the leaves `ls` (B1.4.2–5, row ordinary or shared write): one for each
leaf, valid for its type, and coherent with the authorities that the leaves keep. -/
def WriteOK (S : SC) (ls vs : List Nat) : Prop :=
  vs.length = ls.length ∧ (∀ l ∈ ls, ∀ v, assoc ls vs l = some v → Θ.Valid l v) ∧ HeldCompat Θ S ls vs

/-- The places that the step `r` ends (B2.3.2): the designated place of O12 or O13 with its parts, and every
place that stops being usable with the step, storage owned transitively included (S1 §69, §70, §73). -/
def Ended (S : SC) (c : Nat) (r : Demand Θ) (q : Nat) : Prop :=
  (match r with
    | .endV p | .free p _ => partOf S.P q p
    | _ => False) ∨ (S.flat.Usable q ∧ ¬ (effS S c r .none).flat.Usable q)

/-- The value or typed part held by the place `q` (B2.3.2), with the contents of its leaves. -/
def partAt (st : Shared) (q : Nat) : EndPart := .place q ((region st.S q).map fun l => (l, st.V l))

/-- The carrier of the authority `a` (B3.7.3): the value of the place that holds it, or the authority itself
when a frame holds it. -/
def carrier (st : Shared) (a : Nat) : EndPart := match st.S.A[a]? with
  | some ⟨_, _, _, .place q, _⟩ => partAt st q
  | _ => .authority a

/-- The check of `EndAdmissible` (B2.3.2) on every value that the step `r` ends at the boundary `k`: the
designated place, its parts, and the places and contents that end transitively. It is a requirement of the
interface: when it fails, the request is illegal and nothing is discharged. -/
def EndsOK (c : Nat) (r : Demand Θ) (st : Shared) (k : Boundary) : Prop :=
  ∀ q ∈ List.range st.S.P.length, Ended st.S c r q → Θ.EndAdmissible ⟨c, st⟩ (partAt st q) k

variable (Θ) in
/-- `HXfer` (B3.9.1): two corresponding leaves of the source and of the destination of an O4 are both observed
or both ordinary, and have the same declared type. It says nothing of a leaf without correspondent. -/
def HXfer (P : List Place) (src dst : Nat) : Prop :=
  ∀ l ∈ footprint P src, OptP (corr P src dst l)
    (fun l' => (¬ Ordinary Θ l ↔ ¬ Ordinary Θ l') ∧ Θ.ty l = Θ.ty l') True

instance (P : List Place) (src dst : Nat) : Decidable (HXfer Θ P src dst) := by
  unfold HXfer; infer_instance

/-- What a pure operation designates is lawful (B1.4.2–5, rows Designate and `EvalLocal`): the place that one of its operands designates, or a structural part of it by an index or a projection, through the same authority. It forges no other
designation, and gives neither a permission nor a lifetime: each use revalidates it. -/
def Projects (P : List Place) (vs : List LVal) (v : LVal) : Prop := ∀ t ∈ v.designs, ∃ u ∈ vs.flatMap LVal.designs, t.1 = u.1 ∧ partOf P t.2 u.2

instance (P : List Place) (vs : List LVal) (v : LVal) : Decidable (Projects P vs v) := by unfold Projects; infer_instance

/-- Contents designate nothing. -/
theorem projects_data {P : List Place} {vs : List LVal} {ns : List Nat} : Projects P vs (.data ns) := nofun

/-- The requirements of the safe interface on a request (B1.1.6; B1.4.2–8; B2.3.2): the encapsulation, and,
for each form, the revalidation of the designated place at its use, and the type, content,
classification, representation, comparison and termination contracts. The release of an authority
is an end for the responsibility of its carrier (B3.7.3). An O4 requires `HXfer`, and an O8 on an ordinary
leaf a representation that its type admits (B3.9.1); an O5 requires the real dependency (S1 §64.2); an O16
designates the place of its obligation (S1 §75). A creation requires `HXfer` for each of its transfers (B7.5; B3.9.1); a mutex has an Atomic controller of nonzero size
(S2 C48), and an acquisition, even one that waits, reaches it without a live `guarded` (S2 C22.6) and designates a place of the declared shape. -/
def Contract (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  Encap c r st ∧ match r with
  | .value τ v => Θ.LocalOK τ v
  | .pure f args => Θ.pureDom f args ∧ Θ.LocalOK (Θ.pureTy f) (Θ.pureFn f args) ∧ Projects st.S.P args (Θ.pureFn f args)
  | .readV a p | .follow a p _ => st.S.flat.Usable p ∧ ProtocolOK (Θ := Θ) st c a (region st.S p) ∧
      ExclusiveOK (Θ := Θ) st.S c a (region st.S p) ∧
      ∀ l ∈ region st.S p, Ordinary Θ l → OptP (st.V l) (fun v => Θ.Valid l v) False
  | .write a p vs => st.S.flat.Usable p ∧ ProtocolOK (Θ := Θ) st c a (region st.S p) ∧
      WriteOK (Θ := Θ) st.S (region st.S p) vs
  | .endV p => EndsOK c r st (.endV p)
  | .free p _ => EndsOK c r st (.free p)
  | .bootExit | .exit | .finish => EndsOK c r st .exit
  | .derive _ p _ => st.S.flat.Usable p
  | .observe _ p _ => st.S.flat.Usable p
  | .store a p _ vs => st.S.flat.Usable p ∧ ProtocolOK (Θ := Θ) st c a (region st.S p) ∧
      WriteOK (Θ := Θ) st.S (region st.S p) vs
  | .rmw _ p _ f args => st.S.flat.Usable p ∧ Θ.modDom f args ∧
      ∀ l ∈ region st.S p, ∀ v, Θ.Valid l v → Θ.Valid l (Θ.modFn f args v)
  | .cas _ p _ _ q e n => st.S.flat.Usable p ∧ Θ.cmpDom q e ∧ ∀ l ∈ region st.S p, Θ.Valid l n
  | .release a => Θ.EndAdmissible ⟨c, st⟩ (carrier st a) (.release a)
  | .split _ p rs => st.S.flat.Usable p ∧ ∀ r ∈ rs, ∀ q ∈ r, st.S.flat.Usable q
  | .transfer a src a' dst => HXfer Θ st.S.P src dst ∧
      ProtocolOK (Θ := Θ) st c a (region st.S src) ∧ ProtocolOK (Θ := Θ) st c a' (region st.S dst)
  | .depend _ q x => Θ.Depends c st q x
  | .install x a p => ProtocolOK (Θ := Θ) st c a (region st.S p) ∧ (Ordinary Θ p → Θ.Valid p (Θ.repr x))
  | .unpin _ p o => OptP (st.S.pins[o]?) (fun ob => ob.place = p) False
  | .launch _ s vs => (∀ v ∈ boards st.S vs, HXfer Θ (spawnCreate st.S c (s.at st.S.P.length)).P v.1 v.2) ∧
      ∀ v ∈ vs, ProtocolOK (Θ := Θ) st c v.1 (region st.S v.2.1)
  | .mutex (.create m) => OptP (controllerAt Θ.L st.S m.2) (fun l => AtomicLeaf Θ.ks l ∧ ¬ ZeroAtomic Θ.ks l) False
  | .mutex (.acquire m s) => OptP ((lockAt Θ.L st.S st.L.reg m.2).bind (st.L.reg[·]?)) (fun e => CtrlRightFree Θ.L (st.S, st.L.reg) e c) False ∧
      ((guardOf Θ.L st.S m.2).bind (pointee st.S s)).isSome
  | .pin _ _ | .join _ | .alloc _ _ _ | .bootDerive _ _ _ | .bootEnter _ _ | .enter _ _ | .mutex (.unlock _ _) | .mutex (.recover _) => True

/-- The independent legality of a request (B1.1.6, B1.2). -/
def Legal (c : Nat) (r : Demand Θ) (st : Shared) : Prop := KPre c r st ∧ Contract c r st

/-- The declared failure of a request at the current availability (B1.2, row `fail`; B1.3): only the O14 of an
automatic unit has one, when its provider cannot satisfy the shape (B2.1.4; S1 §71). -/
def Fails (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  match r with
  | .alloc pr _ s => ¬ Θ.ks.toK.Satisfiable pr (s.at st.S.P.length) (st.S.view c)
  | _ => False

/-- The demands of the forms of B1.4 and of the boot control (B1.6): all but the authority operations O1–O5, O8,
O15 and O16 in user code, the read of a pointer field, whose result depends on the stored authority, the O14 and O13 of the automatic units, the O6 and O7 of the calls, the creation and the end
of a context, and the operations of a mutex. -/
def Demand.Basic : Demand Θ → Prop
  | .follow _ _ _ | .derive _ _ _ | .release _ | .alloc _ _ _ | .free _ _ | .split _ _ _ | .transfer _ _ _ _
  | .depend _ _ _ | .install _ _ _ | .pin _ _ | .unpin _ _ _ | .enter _ _ | .exit | .launch _ _ _ | .finish | .mutex _ => False
  | _ => True

/-- No demand but O14 has a declared failure (B1.3). -/
theorem Demand.Basic.not_fails {c : Nat} {r : Demand Θ} {st : Shared} (h : r.Basic) : ¬ Fails c r st := by
  cases r <;> first | exact h.elim | exact id

/-- The result of a demand of B1.4 or of the boot control does not depend on the state (B1.4.1). -/
theorem Demand.Basic.result_eq {r : Demand Θ} (h : r.Basic) (S S' : SC) (o : Obs) :
    result S r o = result S' r o := by
  cases r <;> first | exact h.elim | rfl | (cases o <;> rfl)

/-! ## The inherited relations -/

/-- The inherited step relation to which a request projects, for an actual observation (B1.1.6). The
forms `value` and `local` have no kernel request. A region that is not one unit is rejected for the
C37 observation and the CAS (S2 C37, C38). An operation of a mutex on a value without entry, or with a designation that is not its recorded grant, is rejected (S2 C16.1, C17). -/
def KOut (c : Nat) (r : Demand Θ) (st : Shared) (o : Obs) : Outcome3 SC → Prop :=
  match r, o with
  | .value _ _, _ | .pure _ _, _ => fun out => out = .ok st.S
  | .readV a p, _ | .follow a p _, _ => opStepC Θ.ks.toK (.read a (region st.S p)) c st.S
  | .write a p _, _ => opStepC Θ.ks.toK (.write a (region st.S p)) c st.S
  | .endV p, _ => opStepC Θ.ks.toK (.endUse p) c st.S
  | .observe a p ord, _ => match unitOf (region st.S p) with
    | some l => ReadSharedStep Θ.ks st.S c a l ord
    | none => fun out => out = .reject
  | .store a p ord _, _ => WriteSharedCStep Θ.ks st.S c a (region st.S p) ord .store
  | .rmw a p ord _ _, .val v => WriteSharedCStep Θ.ks st.S c a (region st.S p) (some ord) (.rmw v)
  | .cas a p sc fl _ _ _, .cas v b => match unitOf (region st.S p) with
    | some l => CasStep Θ.ks st.S c a l sc fl (if b then .success v else .failure v)
    | none => fun out => out = .reject
  | .join d, _ => JoinStep st.S c d
  | .derive a p m, _ => opStepC Θ.ks.toK (.derive a (region st.S p) m) c st.S
  | .release a, _ => opStepC Θ.ks.toK (.release a) c st.S
  | .split a _ rs, _ => opStepC Θ.ks.toK (.split a (splitRegions st.S rs)) c st.S
  | .transfer _ src _ dst, _ => opStepC Θ.ks.toK (.transfer src dst) c st.S
  | .depend _ q x, _ => opStepC Θ.ks.toK (.depend q x) c st.S
  | .install x _ p, _ => opStepC Θ.ks.toK (.store x p) c st.S
  | .pin _ p, _ => opStepC Θ.ks.toK (.pin p) c st.S
  | .unpin _ _ o, _ => opStepC Θ.ks.toK (.unpin o) c st.S
  | .alloc pr ow s, _ => opStepC Θ.ks.toK (.alloc pr ow (s.at st.S.P.length)) c st.S
  | .free p a, _ => opStepC Θ.ks.toK (.free p a) c st.S
  | .bootDerive src rg m, _ => opStepC Θ.ks.toK (.derive src rg m) c st.S
  | .bootEnter ps ls, _ => opStepC Θ.ks.toK (.enter ps ls) c st.S
  | .bootExit, _ | .exit, _ => opStepC Θ.ks.toK .exit c st.S
  | .enter ps s, _ => opStepC Θ.ks.toK (.enter ps (s.at st.S.P.length)) c st.S
  | .launch ps s vs, _ => LaunchStep Θ.ks.toK st.S c ps (s.at st.S.P.length) (boards st.S vs)
  | .finish, _ => TermStep Θ.ks.toK st.S c
  | .mutex (.create m), _ => match guardOf Θ.L st.S m.2 with
    | some g => fun out => ∃ o, NewMutexOutcome Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g o ∧ out = omap Prod.fst o
    | none => fun out => out = .reject
  | .mutex (.acquire m _), _ => match lockAt Θ.L st.S st.L.reg m.2 with
    | some i => fun out => ∃ o, AcquireOutcome Θ.ks Θ.L st.S st.L.reg c i o ∧ out = omap Prod.fst o
    | none => fun out => out = .reject
  | .mutex (.unlock m g), _ => match lockAt Θ.L st.S st.L.reg m.2 with
    | some i => fun out => if (st.L.reg[i]?).bind (·.grant) = some g.1 then ∃ o, UnlockOutcome Θ.L st.S st.L.reg c i o ∧ out = omap Prod.fst o else out = .reject
    | none => fun out => out = .reject
  | .mutex (.recover m), _ => match lockAt Θ.L st.S st.L.reg m.2 with
    | some i => fun out => ∃ o, ResetLockOutcome Θ.L st.S st.L.reg c i o ∧ out = omap Prod.fst o
    | none => fun out => out = .reject
  | _, _ => fun _ => False

/-- The declared success relation of the represented operations (B1.1.6, B1.4): the requirements of the
interface hold, the inherited relation succeeds, the contents and the administration change by the actual effect, and the result is that of the observation of this transition. -/
def Succ (c : Nat) (r : Demand Θ) (st : Shared) (o : Obs) (w : Edge × Option LVal) (st' : Shared) :
    Prop :=
  Shape st.S r o ∧ Contract c r st ∧ KOut c r st o (.ok st'.S) ∧
    st'.V = effV st.S c st.V r o ∧ st'.L = effL st r ∧ w = result st.S r o

/-! ## Agreement with the inherited outcomes (B1.2) -/

/-- S2 C39, C40 (B1.4.6–8, last paragraph on CAS): with both orders in their rows, the preconditions of
the two branches are the same, so the legality of a CAS does not depend on its branch. -/
theorem cas_branches {ks : KShared} {S : SC} {c a l : Nat} {sc fl : MemOrder}
    (h : CasOrdersOK sc fl) (v : Nat) :
    WriteSharedCPre ks S c a [l] (some sc) (.rmw v) ↔ ReadSharedPre ks S c a l fl := by
  constructor
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, ⟨l', sz, al, hl, hd, hz, -⟩, hi⟩
    cases hl
    refine ⟨⟨h1, hi (by simp), h3, h4, h5⟩, h2 _ (by simp), ⟨sz, al, hd⟩, ?_, ?_⟩
    · rintro ⟨al', h'⟩
      rw [hd] at h'; cases h'; exact hz rfl
    · have := h.2; cases fl <;> simp_all [CasFailureOrderOK, LoadOrderOK]
  · rintro ⟨⟨h1, h2, h3, h4, h5⟩, hs, ⟨sz, al, hd⟩, hz, -⟩
    refine ⟨⟨h1, by simpa using hs, h3, h4, h5⟩, ⟨l, sz, al, rfl, hd, ?_, h.1⟩, fun _ => h2⟩
    rintro rfl; exact hz ⟨al, hd⟩

theorem unitOf_eq {ls : List Nat} {l : Nat} (h : unitOf ls = some l) : ls = [l] := by
  match ls, h with
  | [x], h => simp only [unitOf, Option.some.injEq] at h; rw [h]

/-- A `Guarded` relation (S1 §58) in terms of its two outcomes. -/
theorem guarded_agrees {P : Prop} {S' : SC} {R : Outcome3 SC → Prop}
    (hR : ∀ out, R out ↔ Guarded P S' out) :
    (P → ∀ out, R out ↔ out = .ok S') ∧ (¬ P → ∀ out, R out ↔ out = .reject) := by
  refine ⟨fun h out => (hR out).trans ⟨fun hg => ?_, fun he => he ▸ .ok h⟩,
    fun h out => (hR out).trans ⟨fun hg => ?_, fun he => he ▸ .reject h⟩⟩
  · cases hg with
    | ok => rfl
    | reject hn => exact absurd h hn
  · cases hg with
    | ok hp => exact absurd hp h
    | reject => rfl

/-- An operation run on the view of its context, in terms of `Guarded` (S2 C2). -/
theorem viewStep_guarded {P : Prop} {S : SC} {c : Nat} {t : S3} {R : S3 → Outcome3 S3 → Prop}
    (hR : ∀ out, R (S.view c) out ↔ Guarded P t out) (out : Outcome3 SC) :
    ViewStep R c S out ↔ Guarded P (S.set t) out := by
  constructor
  · rintro ⟨o, h, rfl⟩
    cases (hR o).1 h with
    | ok hp => exact .ok hp
    | reject hn => exact .reject hn
  · intro h
    cases h with
    | ok hp => exact ⟨.ok t, (hR _).2 (.ok hp), rfl⟩
    | reject hn => exact ⟨.reject, (hR _).2 (.reject hn), rfl⟩

/-- The three outcomes of the inherited O14 (S1 §71), run on the view of its context (S2 C2). -/
theorem alloc_agrees {k : K} {pr ow c : Nat} {ls : LocalShape} {S : SC} :
    (AllocStatic k (S.view c) pr ow ls → k.Satisfiable pr ls (S.view c) →
      ∀ out, opStepC k (.alloc pr ow ls) c S out ↔ out = .ok (S.set (allocEff (S.view c) ow ls))) ∧
    (AllocStatic k (S.view c) pr ow ls → ¬ k.Satisfiable pr ls (S.view c) →
      ∀ out, opStepC k (.alloc pr ow ls) c S out ↔ out = .fail) ∧
    (¬ AllocStatic k (S.view c) pr ow ls → ∀ out, opStepC k (.alloc pr ow ls) c S out ↔ out = .reject) := by
  refine ⟨fun hs hk out => ⟨?_, fun h => h ▸ ⟨_, .ok hs hk, rfl⟩⟩,
    fun hs hk out => ⟨?_, fun h => h ▸ ⟨_, .fail hs hk, rfl⟩⟩,
    fun hs out => ⟨?_, fun h => h ▸ ⟨_, .reject hs, rfl⟩⟩⟩
  all_goals
    rintro ⟨o, h, rfl⟩
    cases h with
    | ok h₁ h₂ => first | rfl | exact absurd h₂ hk | exact absurd h₁ hs
    | fail h₁ h₂ => first | rfl | exact absurd hk h₂ | exact absurd h₁ hs
    | reject h₁ => first | rfl | exact absurd hs h₁

theorem omap_fst_ok {T : SC} {o : Outcome3 (SC × SyncReg)} : Outcome3.ok T = omap Prod.fst o ↔ ∃ r, o = .ok (T, r) := by
  cases o with
  | ok st => exact ⟨fun h => by cases h; exact ⟨st.2, rfl⟩, fun ⟨r, h⟩ => by cases h; rfl⟩
  | _ => exact ⟨nofun, nofun⟩

/-- A relation with a legal outcome that is unique, seen on the authority state alone. -/
theorem lib_agrees {P : Prop} {T : SC × SyncReg} {R : Outcome3 (SC × SyncReg) → Prop} (h₁ : P → ∀ o, R o ↔ o = .ok T) (h₂ : ¬ P → ∀ o, R o ↔ o = .reject) :
    (P → ∀ out, (∃ o, R o ∧ out = omap Prod.fst o) ↔ out = .ok T.1) ∧ (¬ P → ∀ out, (∃ o, R o ∧ out = omap Prod.fst o) ↔ out = .reject) :=
  ⟨fun hp out => ⟨fun ⟨o, h, e⟩ => by rw [e, (h₁ hp o).1 h]; rfl, fun e => ⟨_, (h₁ hp _).2 rfl, e⟩⟩, fun hp out => ⟨fun ⟨o, h, e⟩ => by rw [e, (h₂ hp o).1 h]; rfl, fun e => ⟨_, (h₂ hp _).2 rfl, e⟩⟩⟩

/-- **The operations of a mutex** (B7.19–21; S2 C13, C16–C18): legal and enabled, the only outcome is the success with the declared effect; legal and not enabled, there is none; illegal, the only
outcome is `reject`, whatever the grant (S2 C16, precedence of the illegality). -/
theorem mutex_agrees {c : Nat} {o : MutexOp (Nat × Nat)} {st : Shared} {ob : Obs} :
    (KPre c (.mutex o : Demand Θ) st → Enabled (.mutex o : Demand Θ) st → ∀ out, KOut c (.mutex o : Demand Θ) st ob out ↔ out = .ok (effS st.S c (.mutex o : Demand Θ) ob)) ∧
    (KPre c (.mutex o : Demand Θ) st → ¬ Enabled (.mutex o : Demand Θ) st → ∀ out, ¬ KOut c (.mutex o : Demand Θ) st ob out) ∧
    (¬ KPre c (.mutex o : Demand Θ) st → ∀ out, KOut c (.mutex o : Demand Θ) st ob out ↔ out = .reject) := by
  cases o with
  | create m =>
    simp only [KPre, KOut, effS]
    cases hg : guardOf Θ.L st.S m.2 with
    | none => exact ⟨nofun, nofun, fun _ _ => Iff.rfl⟩
    | some g =>
      obtain ⟨h₁, h₂⟩ := lib_agrees (P := NewMutexPre Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g) (T := (st.S, st.L.reg ++ [⟨g, none⟩])) (R := NewMutexOutcome Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g)
        (fun hp o => ⟨fun h => by cases h with | ok h => rw [h.2] | reject h => exact absurd hp h, fun h => h ▸ .ok ⟨hp, rfl⟩⟩)
        (fun hp o => ⟨fun h => by cases h with | ok h => exact absurd h.1 hp | reject => rfl, fun h => h ▸ .reject hp⟩)
      exact ⟨fun hp _ => h₁ hp, fun _ he => absurd trivial he, h₂⟩
  | acquire m s =>
    simp only [KPre, KOut, Enabled]
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => exact ⟨nofun, nofun, fun _ _ => Iff.rfl⟩
    | some i =>
      obtain ⟨e, he, hg⟩ := lockAt_some hi
      have hE : effS st.S c (.mutex (.acquire m s) : Demand Θ) ob = deriveSyncEff st.S c e.guarded := by simp only [effS, hg]
      simp only [Option.bind_some, he, OptP]
      have hcl := acquire_classes (ks := Θ.ks) (L := Θ.L) (s := st.S) (reg := st.L.reg) (ar := st.L.ar) (c := c) (i := i)
      have hrej : ¬ AcquireLegal Θ.L st.S st.L.reg c i → AcquireReject Θ.L st.S st.L.reg c i := fun hn => by
        rcases hcl.1 with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h⟩
        · exact h
        · exact absurd h.1 hn
        · exact absurd h.1 hn
      have hnr : AcquireLegal Θ.L st.S st.L.reg c i → ¬ AcquireReject Θ.L st.S st.L.reg c i := fun hl hr => by
        rcases hcl.1 with ⟨-, h₁, h₂⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · by_cases h : e.grant = none
          · exact h₂ ⟨hl, e, he, h⟩
          · exact h₁ ⟨hl, e, he, h⟩
        · exact h hr
        · exact h hr
      refine ⟨fun hl hn out => ⟨?_, fun h => ?_⟩, fun hl hn out => ?_, fun hl out => ⟨?_, fun h => ⟨_, .reject (hrej hl), h⟩⟩⟩
      · rintro ⟨o, h, rfl⟩
        cases h with
        | ok h =>
          obtain ⟨-, e', he', rfl⟩ := acquireOk_iff.1 h
          rw [he] at he'; cases he'; rw [hE]; rfl
        | reject h => exact absurd h (hnr hl)
      · exact ⟨_, .ok (acquireOk_iff.2 ⟨⟨hl, e, he, hn⟩, e, he, rfl⟩), by rw [h, hE]; rfl⟩
      · rintro ⟨o, h, -⟩; exact (hcl.2.2.1 ⟨hl, e, he, hn⟩).1 o h
      · rintro ⟨o, h, rfl⟩
        cases h with
        | ok h => exact absurd (acquireOk_iff.1 h).1.1 hl
        | reject => rfl
  | unlock m g =>
    simp only [KPre, KOut, effS]
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => exact ⟨nofun, nofun, fun _ _ => Iff.rfl⟩
    | some i =>
      obtain ⟨e, he, -⟩ := lockAt_some hi
      simp only [OptP]
      by_cases hgr : (st.L.reg[i]?).bind (·.grant) = some g.1
      · simp only [hgr, and_true, ite_true]
        have hge : e.grant = some g.1 := by rw [he] at hgr; exact hgr
        have uniq : ∀ {st'}, UnlockOk Θ.L st.S st.L.reg c i st' → st' = (prospectiveUnlock st.S c g.1, st.L.reg.set i { e with grant := none }) := by
          rintro st' ⟨e', g', h₁, -, h₂, -, -, -, rfl⟩
          rw [he] at h₁; cases h₁; rw [hge] at h₂; cases h₂; rfl
        obtain ⟨h₁, h₂⟩ := lib_agrees (P := UnlockPre Θ.L st.S st.L.reg c i) (T := (prospectiveUnlock st.S c g.1, st.L.reg.set i { e with grant := none })) (R := UnlockOutcome Θ.L st.S st.L.reg c i)
          (fun hp o => ⟨fun h => by cases h with | ok h => rw [uniq h] | reject h => exact absurd hp h, fun h => by
            obtain ⟨st', h'⟩ := unlock_outcomes.1.1 hp
            rw [h, ← uniq h']; exact .ok h'⟩)
          (fun hp o => ⟨fun h => by cases h with | ok h => exact absurd (unlock_outcomes.1.2 ⟨_, h⟩) hp | reject => rfl, fun h => h ▸ .reject hp⟩)
        exact ⟨fun hp _ => h₁ hp, fun _ he => absurd trivial he, h₂⟩
      · simp only [hgr, and_false, ite_false]
        exact ⟨nofun, nofun, fun _ _ => by simp⟩
  | recover m =>
    simp only [KPre, KOut, effS]
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => exact ⟨nofun, nofun, fun _ _ => Iff.rfl⟩
    | some i =>
      obtain ⟨e, he, -⟩ := lockAt_some hi
      have uniq : ∀ {st'}, ResetLockOk Θ.L st.S st.L.reg c i st' → st' = (st.S, st.L.reg.set i { e with grant := none }) := by
        rintro st' ⟨e', h₁, -, -, -, -, rfl⟩
        rw [he] at h₁; cases h₁; rfl
      obtain ⟨h₁, h₂⟩ := lib_agrees (P := ResetLockPre Θ.L st.S st.L.reg c i) (T := (st.S, st.L.reg.set i { e with grant := none })) (R := ResetLockOutcome Θ.L st.S st.L.reg c i)
        (fun hp o => ⟨fun h => by cases h with | ok h => rw [uniq h] | reject h => exact absurd hp h, fun h => by
          obtain ⟨st', h'⟩ := resetLock_outcomes.1.1 hp
          rw [h, ← uniq h']; exact .ok h'⟩)
        (fun hp o => ⟨fun h => by cases h with | ok h => exact absurd (resetLock_outcomes.1.2 ⟨_, h⟩) hp | reject => rfl, fun h => h ▸ .reject hp⟩)
      exact ⟨fun hp _ => h₁ hp, fun _ he => absurd trivial he, h₂⟩

/-- A legal and enabled operation of a mutex is one step of the library, with its label and the declared effects on both components (S2 C13, C16–C18). -/
theorem mutex_step {c : Nat} {o : MutexOp (Nat × Nat)} {st : Shared} {ob : Obs} (hk : KPre c (.mutex o : Demand Θ) st) (he : Enabled (.mutex o : Demand Θ) st) :
    ∃ lbl, labels st c (.mutex o : Demand Θ) ob = [lbl] ∧ LStep Θ.ks Θ.L lbl st.kern (effS st.S c (.mutex o : Demand Θ) ob, (effL st (.mutex o : Demand Θ)).reg, (effL st (.mutex o : Demand Θ)).ar) := by
  cases o with
  | create m =>
    simp only [KPre] at hk
    cases hg : guardOf Θ.L st.S m.2 with
    | none => rw [hg] at hk; exact hk.elim
    | some g =>
      rw [hg] at hk
      refine ⟨.newMutex c g, by simp [labels, hg], ?_⟩
      simp only [effS, effL, hg]
      exact .newMutex (st' := (st.S, st.L.reg ++ [⟨g, none⟩])) ⟨hk, rfl⟩
  | acquire m s =>
    simp only [KPre] at hk
    simp only [Enabled] at he
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => rw [hi] at hk; exact hk.elim
    | some i =>
      obtain ⟨e, hei, hg⟩ := lockAt_some hi
      rw [hi] at hk he
      simp only [Option.bind_some, hei, OptP] at he
      refine ⟨.acquire c i, by simp [labels, hi], ?_⟩
      simp only [effS, effL, hg, hi, SyncReg.grants_eq hei]
      exact .acquire (st' := (deriveSyncEff st.S c e.guarded, st.L.reg.set i { e with grant := some st.S.A.length })) (acquireOk_iff.2 ⟨⟨hk, e, hei, he⟩, e, hei, rfl⟩)
  | unlock m g =>
    simp only [KPre] at hk
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => rw [hi] at hk; exact hk.elim
    | some i =>
      obtain ⟨e, hei, -⟩ := lockAt_some hi
      rw [hi] at hk
      obtain ⟨⟨e', g', h₁, h₂, h₃, h₄, h₅, h₆⟩, h₇⟩ := hk
      rw [h₁] at hei; cases hei
      have : g' = g.1 := by rw [h₁] at h₇; exact Option.some.inj (h₃.symm.trans h₇)
      subst this
      refine ⟨.unlock c i, by simp [labels, hi], ?_⟩
      simp only [effS, effL, hi, SyncReg.grants_eq h₁]
      exact .unlock (st' := (prospectiveUnlock st.S c g.1, st.L.reg.set i { e with grant := none })) ⟨e, g.1, h₁, h₂, h₃, h₄, h₅, h₆, rfl⟩
  | recover m =>
    simp only [KPre] at hk
    cases hi : lockAt Θ.L st.S st.L.reg m.2 with
    | none => rw [hi] at hk; exact hk.elim
    | some i =>
      obtain ⟨e, hei, -⟩ := lockAt_some hi
      rw [hi] at hk
      obtain ⟨e', h₁, h₂, h₃, h₄, h₅⟩ := hk
      rw [h₁] at hei; cases hei
      refine ⟨.resetLock c i, by simp [labels, hi], ?_⟩
      simp only [effS, effL, hi, SyncReg.grants_eq h₁]
      exact .resetLock (st' := (st.S, st.L.reg.set i { e with grant := none })) ⟨e, h₁, h₂, h₃, h₄, h₅, rfl⟩

/-- B1.2: the inherited relation of an enabled request with an observation of its shape. When the
kernel preconditions hold its only outcome is success, with the effect `effS`, or `fail` when the
request is in its declared failure; otherwise its only outcome is `reject`. -/
theorem kout_agrees {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} (ho : Shape st.S r o)
    (he : Enabled r st) :
    (KPre c r st → ¬ Fails c r st → ∀ out, KOut c r st o out ↔ out = .ok (effS st.S c r o)) ∧
    (KPre c r st → Fails c r st → ∀ out, KOut c r st o out ↔ out = .fail) ∧
    (¬ KPre c r st → ∀ out, KOut c r st o out ↔ out = .reject) := by
  by_cases hal : ∃ pr ow s, r = .alloc pr ow s
  · obtain ⟨pr, ow, s, rfl⟩ := hal
    obtain ⟨h₁, h₂, h₃⟩ := alloc_agrees (k := Θ.ks.toK) (pr := pr) (ow := ow) (c := c)
      (ls := s.at st.S.P.length) (S := st.S)
    exact ⟨fun hk hf => h₁ hk (Classical.not_not.1 hf), h₂, h₃⟩
  have hnf : ¬ Fails c r st := by
    cases r with
    | alloc pr ow s => exact absurd ⟨pr, ow, s, rfl⟩ hal
    | _ => exact id
  suffices h : (KPre c r st → ∀ out, KOut c r st o out ↔ out = .ok (effS st.S c r o)) ∧
      (¬ KPre c r st → ∀ out, KOut c r st o out ↔ out = .reject) from
    ⟨fun hk _ => h.1 hk, fun _ hf => absurd hf hnf, h.2⟩
  clear hnf
  cases r with
  | alloc pr ow s => exact absurd ⟨pr, ow, s, rfl⟩ hal
  | derive a p md => exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | release a | split a p rs | pin a p | unpin a p t =>
    exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | transfer a s a' d | depend a q x | install x a p => exact guarded_agrees fun _ => Iff.rfl
  | free p a => exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | value τ v => exact ⟨fun _ _ => Iff.rfl, fun h => (h trivial).elim⟩
  | pure f args => exact ⟨fun _ _ => Iff.rfl, fun h => (h trivial).elim⟩
  | readV a p | follow a p s =>
    exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | write a p vs => exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | endV p => exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | observe a p ord =>
    simp only [KPre, KOut]
    cases hu : unitOf (region st.S p) with
    | none => exact ⟨fun h => h.elim, fun _ _ => Iff.rfl⟩
    | some l => exact guarded_agrees fun _ => Iff.rfl
  | store a p ord vs => exact guarded_agrees fun _ => Iff.rfl
  | rmw a p ord f args =>
    cases o with
    | val v =>
      have hv : KPre c (.rmw a p ord f args : Demand Θ) st ↔
          WriteSharedCPre Θ.ks st.S c a (region st.S p) (some ord) (.rmw v) :=
        ⟨fun h => h v, fun h v' => ⟨h.o11, h.discipline, fun _ => h.rmwInit (by simp)⟩⟩
      rw [hv]
      exact guarded_agrees fun _ => Iff.rfl
    | _ => exact ho.elim
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      simp only [KPre, KOut]
      by_cases hord : CasOrdersOK sc fl
      · cases hu : unitOf (region st.S p) with
        | none => exact ⟨fun h => h.2.elim, fun _ _ => Iff.rfl⟩
        | some l =>
          have hreg := unitOf_eq hu
          have hcas : ∀ out, CasStep Θ.ks st.S c a l sc fl (if b then .success v else .failure v) out ↔
              Guarded (CasOrdersOK sc fl ∧ ReadSharedPre Θ.ks st.S c a l fl)
                (effS st.S c (.cas a p sc fl q e n : Demand Θ) (.cas v b)) out := by
            intro out
            cases b with
            | true =>
              have hb := cas_branches (ks := Θ.ks) (S := st.S) (c := c) (a := a) (l := l) hord v
              simp only [CasStep, hord, not_true_eq_false, false_and, true_and, false_or, ite_true,
                WriteSharedCRel, effS, hreg, hb]
            | false =>
              simp only [CasStep, hord, not_true_eq_false, false_and, true_and, false_or,
                ReadSharedRel, effS, Bool.false_eq_true, ite_false]
          exact guarded_agrees hcas
      · refine ⟨fun h => absurd h.1 hord, fun _ out => ?_⟩
        cases hu : unitOf (region st.S p) with
        | none => exact Iff.rfl
        | some l => simp [CasStep, hord]
    | _ => exact ho.elim
  | join d =>
    simp only [KPre, KOut]
    refine ⟨fun h out => ⟨fun hj => ?_, fun hj => hj ▸ .ok h.1 he⟩,
      fun h out => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · cases hj with
      | ok => rfl
      | deadRequester hd => exact absurd h.1 hd
      | unknown hn => exact absurd hn h.2
    · cases hj with
      | ok hl hd => exact absurd ⟨hl, fun hn => by simp [hn, OptP] at hd⟩ h
      | deadRequester => rfl
      | unknown => rfl
    · subst hj
      rcases Classical.not_not.1 (fun hn => h (joinLegal_iff.2 hn)) with hd | hd
      · exact .deadRequester hd
      · exact .unknown hd
  | bootDerive src rg m => exact guarded_agrees (viewStep_guarded fun _ => Iff.rfl)
  | bootEnter ps ls | enter ps s => exact guarded_agrees fun _ => Iff.rfl
  | bootExit | exit | finish => exact guarded_agrees fun _ => Iff.rfl
  | launch ps s vs => exact guarded_agrees fun _ => launchStep_guarded _ _
  | mutex op => exact ⟨fun h => mutex_agrees.1 h he, mutex_agrees.2.2⟩

/-- `kout_agrees` for the demands of B1.4 and of the boot control: `ok` or `reject` (B1.2, B1.3). -/
theorem kout_agrees_basic {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} (hb : r.Basic)
    (ho : Shape st.S r o) (he : Enabled r st) :
    (KPre c r st → ∀ out, KOut c r st o out ↔ out = .ok (effS st.S c r o)) ∧
    (¬ KPre c r st → ∀ out, KOut c r st o out ↔ out = .reject) :=
  ⟨fun hk => (kout_agrees ho he).1 hk hb.not_fails, (kout_agrees ho he).2.2⟩

/-- A waiting request has no inherited outcome (B1.2, last row; B1.3). -/
theorem kout_waiting {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} (hl : KPre c r st)
    (he : ¬ Enabled r st) (out : Outcome3 SC) : ¬ KOut c r st o out := by
  cases r with
  | join d =>
    intro h
    cases h with
    | ok _ hd => exact he hd
    | deadRequester hd => exact hd hl.1
    | unknown hn => exact hl.2 hn
  | mutex op => exact mutex_agrees.2.1 hl he out
  | _ => exact (he trivial).elim

/-- An inherited success requires the kernel preconditions, the enablement and the availability (B1.2). -/
theorem kout_ok {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} {S' : SC} (ho : Shape st.S r o)
    (h : KOut c r st o (.ok S')) :
    KPre c r st ∧ Enabled r st ∧ ¬ Fails c r st ∧ S' = effS st.S c r o := by
  have he : Enabled r st := by
    cases r with
    | join d => cases h with
      | ok _ hd => exact hd
    | mutex op =>
      refine Classical.byContradiction fun hn => ?_
      by_cases hk : KPre c (.mutex op : Demand Θ) st
      · exact mutex_agrees.2.1 hk hn _ h
      · cases (mutex_agrees.2.2 hk _).1 h
    | _ => trivial
  have hk : KPre c r st := Classical.byContradiction fun hn => by
    have := ((kout_agrees ho he).2.2 hn _).1 h
    cases this
  have hf : ¬ Fails c r st := fun hf => by
    have := ((kout_agrees ho he).2.1 hk hf _).1 h
    cases this
  exact ⟨hk, he, hf, by simpa using ((kout_agrees ho he).1 hk hf _).1 h⟩

/-! ## The interface of the represented operations (B1.1.6) -/

variable (Θ) in
/-- The interface of the represented operations (B1.1.6). Only O14 declares a failure (B1.3; S1 §71): its
contract is the inherited one, with the state unchanged, as for `allocIface`. It has no
continuation in the plan (B2.1.4). -/
def coreIface : Iface (Demand Θ) where
  Legal := Legal
  Enabled _ := Enabled
  Fails := Fails
  Adm m _ := Adm m
  Succ c r st o w st' := ∃ res, Succ c r st o res st' ∧ w = .done res.1 res.2
  FailTo c r st st' := Contract c r st ∧ KOut c r st .none .fail ∧ st' = st

/-- B1.2: the class of a request, read on the conditions of the interface, agrees with the
inherited outcomes, for every observation of its shape: an `ok` request has only the success with
the declared effect; a waiting one has no outcome; a rejected one violates a kernel precondition
and has the only outcome `reject`, or violates a requirement of the safe interface; a request of
the class `fail` has the only outcome `fail`, no success, and is an O14; a demand of B1.4 or of the boot
control has neither this class nor this outcome. The illegality is read first: it depends neither
on the enablement nor on the availability. -/
theorem class_outcomes (c : Nat) (r : Demand Θ) (st : Shared) :
    ((coreIface Θ).HasClass c r st .ok → ∀ o, Shape st.S r o →
      ∀ out, KOut c r st o out ↔ out = .ok (effS st.S c r o)) ∧
    ((coreIface Θ).HasClass c r st .waiting → ∀ o out, ¬ KOut c r st o out) ∧
    ((coreIface Θ).HasClass c r st .reject ↔ ¬ KPre c r st ∨ ¬ Contract c r st) ∧
    (¬ KPre c r st → ∀ o, Shape st.S r o → KOut c r st o .reject) ∧
    ((coreIface Θ).HasClass c r st .reject → ∀ o w st', ¬ Succ c r st o w st') ∧
    ((coreIface Θ).HasClass c r st .fail → (∃ pr ow s, r = .alloc pr ow s) ∧
      (∀ o, Shape st.S r o → ∀ out, KOut c r st o out ↔ out = .fail) ∧
      ∀ o w st', ¬ Succ c r st o w st') ∧
    (r.Basic → ¬ (coreIface Θ).HasClass c r st .fail ∧
      ∀ o, Shape st.S r o → ¬ KOut c r st o .fail) := by
  have hrej : ¬ KPre c r st → ∀ o, Shape st.S r o → KOut c r st o .reject := by
    intro hn o ho
    by_cases he : Enabled r st
    · exact ((kout_agrees ho he).2.2 hn _).2 rfl
    · cases r with
      | join d =>
        rcases Classical.not_not.1 (fun h' => hn (joinLegal_iff.2 h')) with hd | hd
        · exact .deadRequester hd
        · exact .unknown hd
      | mutex op => exact (mutex_agrees.2.2 hn _).2 rfl
      | _ => exact (he trivial).elim
  refine ⟨fun h o ho => (kout_agrees ho h.2.1).1 h.1.1 h.2.2, fun h o out => kout_waiting h.1.1 h.2 out,
    Classical.not_and_iff_not_or_not, hrej, fun h o w st' hs => h ⟨(kout_ok hs.1 hs.2.2.1).1, hs.2.1⟩,
    fun h => ⟨?_, fun o ho => (kout_agrees ho h.2.1).2.1 h.1.1 h.2.2,
      fun o w st' hs => (kout_ok hs.1 hs.2.2.1).2.2.1 h.2.2⟩,
    fun hb => ⟨fun h => hb.not_fails h.2.2, fun o ho hf => ?_⟩⟩
  · cases r with
    | alloc pr ow s => exact ⟨pr, ow, s, rfl⟩
    | _ => exact h.2.2.elim
  · by_cases he : Enabled r st
    · by_cases hk : KPre c r st
      · cases ((kout_agrees ho he).1 hk hb.not_fails _).1 hf
      · cases ((kout_agrees ho he).2.2 hk _).1 hf
    · by_cases hk : KPre c r st
      · exact kout_waiting hk he _ hf
      · cases r with
        | join d => cases hf
        | mutex op => exact hb.elim
        | _ => exact (he trivial).elim

/-- The leaves outside the ordinary class have an admissible value for the machine `m` (B1.1.6,
`IF-05`; B1.4.6–8): a premise on the type and representation contracts, stated for each machine.
Nothing is assumed on the ordinary leaves, whose content is in the state. -/
def ObsInhabited (Θ : Contracts) (m : Mach) : Prop := ∀ l, ¬ Ordinary Θ l → ∃ v, LeafDom Θ m l v

theorem assoc_map {ls : List Nat} {f : Nat → Nat} {l : Nat} (h : l ∈ ls) :
    assoc ls (ls.map f) l = some (f l) := by
  induction ls with
  | nil => cases h
  | cons x ls ih =>
    by_cases hx : l = x
    · simp [assoc, hx]
    · simp only [List.map_cons, assoc, hx, ite_false]
      exact ih ((List.mem_cons.1 h).resolve_left hx)

theorem readShared_not_ordinary {S : SC} {c a l : Nat} {ord : MemOrder}
    (h : ReadSharedPre Θ.ks S c a l ord) : ¬ Ordinary Θ l := by
  obtain ⟨sz, al, hd⟩ := h.atomic
  exact fun ho => ho.1 (by simp [AtomicLeaf, hd, Discipline.cls])

/-- The leaves that a transfer relays are none of the ordinary ones (B8.3). -/
theorem relayed_unfollowed {S : SC} {d : Demand Θ} {l : Nat} (h : l ∈ d.relayed S) : ¬ Ordinary Θ l := by
  cases d with
  | transfer => exact of_decide_eq_true (List.mem_filter.1 h).2
  | launch => obtain ⟨v, -, h⟩ := List.mem_flatMap.1 h; exact of_decide_eq_true (List.mem_filter.1 h).2
  | _ => cases h

/-- A transfer has an admissible observation in each state (B8.3). -/
theorem relays_inhabited (ls : List Nat) : ∃ o, Relays ls o := by
  by_cases hn : ls = []
  · exact ⟨.none, hn⟩
  · exact ⟨.content ls, hn, rfl⟩

/-- B1.1.6 for the represented operations: `IF-01` and `IF-02` on every request and state, and
`IF-05` under the inhabitation of the observed types (`ObsInhabited`). The domain of a nonobserving
operation is a singleton. No law is a premise. `IF-02` keeps the premise on the declared failure
(`Iface.IF02`), effective for O14; the failure contract is that of the inherited relation. -/
theorem coreIface_laws (m : Mach) :
    (coreIface Θ).Sound ∧ (coreIface Θ).IF01 m ∧ (coreIface Θ).IF02 m ∧
      (ObsInhabited Θ m → (coreIface Θ).IF05 m) ∧ (coreIface Θ).FailContract ∧
      (coreIface Θ).Functional := by
  have hs : (coreIface Θ).Sound := fun c r st o w st' ⟨res, h, _⟩ =>
    let ⟨hk, he, hf, _⟩ := kout_ok h.1 h.2.2.1
    ⟨⟨hk, h.2.1⟩, he, hf⟩
  have h2 : (coreIface Θ).IF02 m := fun c r st o hl he hf ho =>
    ⟨_, ⟨effS st.S c r o, effV st.S c st.V r o, effL st r⟩, _,
      ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩, rfl⟩
  have hfail : (coreIface Θ).FailContract := by
    refine ⟨fun c r st st' ⟨hc, hk, _⟩ => ?_, fun c r st h => ⟨st, h.1.2, ?_, rfl⟩⟩
    · have hal : ∃ pr ow s, r = .alloc pr ow s := by
        cases r with
        | alloc pr ow s => exact ⟨pr, ow, s, rfl⟩
        | value | pure => cases hk
        | readV | follow | write | endV | derive | release | free | bootDerive | split | pin | unpin =>
          obtain ⟨o, hg, ho⟩ := hk; cases hg <;> cases ho
        | store | transfer | depend | install | bootEnter | bootExit | enter | exit | finish => cases hk
        | launch ps s vs => cases (launchStep_guarded _ _).1 hk
        | mutex op =>
          by_cases hp : KPre c (.mutex op : Demand Θ) st
          · by_cases he : Enabled (.mutex op : Demand Θ) st
            · cases (mutex_agrees.1 hp he _).1 hk
            · exact (mutex_agrees.2.1 hp he _ hk).elim
          · cases (mutex_agrees.2.2 hp _).1 hk
        | observe a p ord =>
          simp only [KOut] at hk
          cases hu : unitOf (region st.S p) with
          | none => rw [hu] at hk; cases hk
          | some l => rw [hu] at hk; cases hk
        | rmw | cas => exact hk.elim
        | join => cases hk
      obtain ⟨pr, ow, s, rfl⟩ := hal
      have ha := alloc_agrees (k := Θ.ks.toK) (pr := pr) (ow := ow) (c := c)
        (ls := s.at st.S.P.length) (S := st.S)
      have hst : AllocStatic Θ.ks.toK (st.S.view c) pr ow (s.at st.S.P.length) :=
        Classical.byContradiction fun hn => by cases (ha.2.2 hn _).1 hk
      exact ⟨⟨hst, hc⟩, trivial, fun hsat => by cases (ha.1 hst hsat _).1 hk⟩
    · obtain ⟨⟨pr, ow, s, rfl⟩, h', -⟩ := (class_outcomes c r st).2.2.2.2.2.1 h
      exact (h' .none rfl _).2 rfl
  refine ⟨hs, (coreIface Θ).if01_of hs h2, h2, fun hinh c r st hl => ?_, hfail, ?_⟩
  · have hatom : ∀ {l : Nat} {a : Nat} {ord : MemOrder}, ReadSharedPre Θ.ks st.S c a l ord →
        ∃ v, LeafDom Θ m l v := fun h => hinh _ (readShared_not_ordinary h)
    cases r with
    | readV a p | follow a p s =>
      have hex : ∀ l, ∃ v, (Ordinary Θ l → l ∈ region st.S p → st.V l = some v) ∧
          (¬ Ordinary Θ l → LeafDom Θ m l v) := by
        intro l
        by_cases ho : Ordinary Θ l
        · by_cases hm : l ∈ region st.S p
          · have := hl.2.2.2.2.2 l hm ho
            cases hv : st.V l with
            | none => simp [hv, OptP] at this
            | some v => exact ⟨v, fun _ _ => rfl, fun h => absurd ho h⟩
          · exact ⟨0, fun _ h => absurd h hm, fun h => absurd ho h⟩
        · obtain ⟨v, hv⟩ := hinh l ho
          exact ⟨v, fun h => absurd h ho, fun _ => hv⟩
      obtain ⟨f, hf⟩ := Classical.axiomOfChoice hex
      refine ⟨.content ((region st.S p).map f), by simp [Shape], fun l hm => ⟨fun ho => ?_, ?_⟩⟩
      · rw [assoc_map hm, (hf l).1 ho hm]
      · intro ho v hv
        rw [assoc_map hm] at hv; cases hv; exact (hf l).2 ho
    | observe a p ord =>
      have hk := hl.1
      simp only [KPre] at hk
      cases hu : unitOf (region st.S p) with
      | none => simp [hu, OptP] at hk
      | some l =>
        simp only [hu, OptP] at hk
        obtain ⟨v, hv⟩ := hatom hk
        exact ⟨.val v, trivial, by simpa [unitOf_eq hu] using hv⟩
    | rmw a p ord f args =>
      obtain ⟨l, sz, al, hreg, hd, -, -⟩ := (hl.1 0).discipline
      obtain ⟨v, hv⟩ := hinh l fun ho => ho.1 (by simp [AtomicLeaf, hd, Discipline.cls])
      exact ⟨.val v, trivial, by simpa [hreg] using hv⟩
    | cas a p sc fl q e n =>
      have hk := hl.1.2
      cases hu : unitOf (region st.S p) with
      | none => simp [hu, OptP] at hk
      | some l =>
        simp only [hu, OptP] at hk
        obtain ⟨v, hv⟩ := hatom hk
        by_cases hm : Θ.Match m q e v
        · exact ⟨.cas v true, trivial, by simpa [unitOf_eq hu] using hv, fun _ => hm, fun _ _ => rfl⟩
        · exact ⟨.cas v false, trivial, by simpa [unitOf_eq hu] using hv, by simp,
            fun _ h => absurd h hm⟩
    | transfer | launch => obtain ⟨o, ho⟩ := relays_inhabited _; exact ⟨o, ho, trivial⟩
    | _ => exact ⟨.none, rfl, trivial⟩
  · rintro c r st o w w' ⟨S₁, V₁, L₁⟩ ⟨S₂, V₂, L₂⟩ ⟨res, h, rfl⟩ ⟨res', h', rfl⟩
    obtain ⟨-, -, -, e₁⟩ := kout_ok h.1 h.2.2.1
    obtain ⟨-, -, -, e₂⟩ := kout_ok h'.1 h'.2.2.1
    obtain ⟨-, -, -, v₁, l₁, w₁⟩ := h
    obtain ⟨-, -, -, v₂, l₂, w₂⟩ := h'
    simp only at e₁ e₂ v₁ v₂ l₁ l₂
    rw [e₁, e₂, v₁, v₂, l₁, l₂, w₁, w₂]
    exact ⟨rfl, rfl⟩

/-! ## Public projection (B1.1.8–9) -/

theorem mem_toList {o : Option Nat} {l : Nat} : l ∈ o.toList ↔ o = some l := by
  cases o <;> simp [eq_comm]

/-- B1.1.8–9: a successful request projects to a run of inherited transitions, each of which is a step
of the safe abstraction (S2 C22), with the labels it exposes; a form without a kernel request
projects to none. -/
theorem succ_trace {c : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}
    (h : Succ c r st o w st') :
    EncapsulatedTrace Θ.pm Θ.ks Θ.L st.kern (labels st c r o) st'.kern := by
  obtain ⟨S', V', L'⟩ := st'
  obtain ⟨S, V, reg, ar⟩ := st
  obtain ⟨hsh, hc, hk, -, rfl, -⟩ := h
  obtain ⟨hpre, hen, -, he⟩ := kout_ok (st := ⟨S, V, reg, ar⟩) hsh hk
  simp only at he hk
  have henc := hc.1 hen o hsh
  have one' : ∀ lbl, labels ⟨S, V, reg, ar⟩ c r o = [lbl] → LStep Θ.ks Θ.L lbl (S, reg, ar) (S', (effL ⟨S, V, reg, ar⟩ r).reg, (effL ⟨S, V, reg, ar⟩ r).ar) →
      EncapsulatedTrace Θ.pm Θ.ks Θ.L (S, reg, ar) (labels ⟨S, V, reg, ar⟩ c r o) (S', (effL ⟨S, V, reg, ar⟩ r).reg, (effL ⟨S, V, reg, ar⟩ r).ar) := by
    intro lbl hl hst
    have := henc lbl (by simp [hl])
    rw [hl]
    simp only [Shared.kern, ← he] at this
    exact .cons this hst .nil
  show EncapsulatedTrace Θ.pm Θ.ks Θ.L (S, reg, ar) (labels ⟨S, V, reg, ar⟩ c r o) (S', (effL ⟨S, V, reg, ar⟩ r).reg, (effL ⟨S, V, reg, ar⟩ r).ar)
  by_cases hm : ∃ op, r = .mutex op
  · obtain ⟨op, rfl⟩ := hm
    obtain ⟨lbl, hl, hst⟩ := mutex_step (ob := o) hpre hen
    exact one' lbl hl (he ▸ hst)
  have hL : effL ⟨S, V, reg, ar⟩ r = ⟨reg, ar⟩ := by cases r <;> first | rfl | exact absurd ⟨_, rfl⟩ hm
  have one := one'
  rw [hL] at one ⊢
  cases r with
  | value τ v => cases hk; exact .nil
  | pure f args => cases hk; exact .nil
  | readV a p | follow a p s => exact one _ rfl (.kernel hk)
  | write a p vs => exact one _ rfl (.kernel hk)
  | endV p => exact one _ rfl (.kernel hk)
  | observe a p ord =>
    cases o with
    | val v =>
      simp only [KOut] at hk
      cases hu : unitOf (region S p) with
      | none => simp [hu] at hk
      | some l =>
        simp only [hu] at hk
        have := readShared_ok_eq hk
        subst this
        exact one (.readShared c a l ord v) (by simp [labels, hu]) (.readShared hk)
    | _ => exact hsh.elim
  | store a p ord vs => exact one _ rfl (.writeShared hk)
  | rmw a p ord f args =>
    cases o with
    | val v => exact one _ rfl (.writeShared hk)
    | _ => exact hsh.elim
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      simp only [KOut] at hk
      cases hu : unitOf (region S p) with
      | none => simp [hu] at hk
      | some l =>
        simp only [hu] at hk
        exact one _ (by simp [labels, hu]) (.cas hk)
    | _ => exact hsh.elim
  | join d => exact one _ rfl (.join hk)
  | derive a p md => exact one _ rfl (.kernel hk)
  | release a => exact one _ rfl (.kernel hk)
  | split a p rs => exact one _ rfl (.kernel hk)
  | transfer a s a' d => exact one _ rfl (.kernel hk)
  | depend a q x => exact one _ rfl (.kernel hk)
  | install x a p => exact one _ rfl (.kernel hk)
  | pin a p => exact one _ rfl (.kernel hk)
  | unpin a p t => exact one _ rfl (.kernel hk)
  | alloc pr ow s => exact one _ rfl (.kernel hk)
  | free p a => exact one _ rfl (.kernel hk)
  | bootDerive src rg m => exact one _ rfl (.kernel hk)
  | bootEnter ps ls | enter ps s => exact one _ rfl (.kernel hk)
  | bootExit | exit => exact one _ rfl (.kernel hk)
  | finish => exact one _ rfl (.terminate hk)
  | launch ps s vs =>
    refine one _ rfl ?_
    have hk : LaunchStep Θ.ks.toK S c ps (s.at S.P.length) (boards S vs) (.ok S') := hk
    show LStep _ _ (launchLabel c ps (s.at S.P.length) (boards S vs)) _ _
    cases hb : boards S vs with
    | nil => rw [hb] at hk; exact .spawn hk
    | cons v l => rw [hb] at hk; exact .spawnVal hk
  | mutex op => exact absurd ⟨_, rfl⟩ hm

/-! ## Encapsulation without library entries (B1.1.6; S2 C22) -/

/-- With an empty registry, the transfers of a C5 read no right through a `guarded` (S2 C5.2, C22.6). -/
theorem valRights_of_no_entry {k : K} {fin : S3} {c : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, ValTransfersPre k fin c S vs → ValRightsFree [] c S vs
  | [], _, _ => trivial
  | _ :: _, S, ⟨h, h'⟩ => by
    have free : ∀ {a : Nat} {m : Mode}, (S.view c).ExercisableAt a m → ExerFree S [] c a m := exerFree_of_exercisable (fun _ he => by cases he)
    obtain ⟨a, ha, hx, hall⟩ := h.srcRight
    obtain ⟨g, hg, ⟨h₁, h₂, h₃⟩, hout⟩ := h.noOutsideDerived
    exact ⟨⟨⟨a, ha, free hx, hall⟩, g, hg, ⟨h₁, free h₂, h₃⟩, hout⟩, valRights_of_no_entry h'⟩

theorem encapVals_nil {L : MutexLayout} {c : Nat} : ∀ {vs : List (Nat × Nat)} {S : SC}, EncapVals L [] c S vs
  | [], _ => trivial
  | _ :: _, _ => ⟨nofun, encapVals_nil⟩

/-- With empty registries, the requirements of S2 C22 on the represented operations follow from their kernel preconditions: no
`guarded` authority nor controller exists. -/
theorem encap_of_no_entry {Θ : Contracts} {c : Nat} {r : Demand Θ} {st : Shared} (hL : st.L = ⟨[], []⟩)
    (hk : KPre c r st) : Encap c r st := by
  obtain ⟨S, V, L⟩ := st
  simp only at hL; subst hL
  have hng : ∀ e ∈ ([] : SyncReg), ¬ e.Live S := by simp
  have free : ∀ {a : Nat} {m : Mode}, (S.view c).ExercisableAt a m → ExerFree S [] c a m :=
    fun h => exerFree_of_exercisable hng h
  have right : ∀ {m : Mode} {q : Nat}, HasRight (S.view c) m q → HasRightFree (S, []) c m q :=
    fun ⟨a, ha, hx, hall⟩ => ⟨a, ha, free hx, hall⟩
  have ctl : ∀ lbl st', ControllerRestriction Θ.pm Θ.L (S, [], []) lbl st' :=
    fun _ _ _ hi => by simp at hi
  intro _ o _ lbl hl
  by_cases hm : ∃ op, r = .mutex op
  · obtain ⟨op, rfl⟩ := hm
    have none : ∀ m, lockAt Θ.L S [] m = none := fun m => by unfold lockAt; cases guardOf Θ.L S m <;> rfl
    cases op with
    | create m =>
      simp only [KPre] at hk
      cases hg : guardOf Θ.L S m.2 with
      | none => simp [labels, hg] at hl
      | some g =>
        rw [hg] at hk
        have hk : NewMutexPre Θ.ks.toK Θ.L [] S [] c g := hk
        obtain rfl : lbl = .newMutex c g := by simpa [labels, hg] using hl
        refine ⟨trivial, ctl _ _, free hk.exercisable, ?_⟩
        have := hk.ctlRight
        show OptP (ControlOf Θ.L S ⟨g, .none⟩) _ False
        cases hc : ControlOf Θ.L S ⟨g, .none⟩ with
        | none => rw [hc] at this; exact this
        | some l => rw [hc] at this; obtain ⟨a, h₁, h₂, h₃⟩ := this; exact ⟨a, h₁, free h₂, h₃⟩
    | acquire m s | unlock m g | recover m => simp [labels, none] at hl
  by_cases hla : ∃ ps s vs, r = .launch ps s vs
  · obtain ⟨ps, s, vs, rfl⟩ := hla
    obtain rfl : lbl = launchLabel c ps (s.at S.P.length) (boards S vs) := by simpa [labels] using hl
    have hk : LaunchPre Θ.ks.toK S c ps (s.at S.P.length) (boards S vs) := hk
    refine ⟨?_, ctl _ _, ?_⟩
    · cases hb : boards S vs with
      | nil => trivial
      | cons v l => exact encapVals_nil
    · cases hb : boards S vs with
      | nil => trivial
      | cons v l => rw [hb] at hk; exact valRights_of_no_entry hk.transfers
  refine ⟨?_, ctl _ _, ?_⟩
  · cases r <;> first | exact absurd ⟨_, rfl⟩ hm | exact absurd ⟨_, _, _, rfl⟩ hla | skip
    all_goals cases o <;> simp only [labels, List.mem_singleton, List.not_mem_nil, List.mem_map] at hl
    all_goals first
      | exact hl.elim
      | (subst hl; first | trivial | (intro e he; cases he))
      | (obtain ⟨_, -, rfl⟩ := hl; trivial)
  · cases r with
    | value | pure => simp [labels] at hl
    | readV a p | follow a p s => simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.exercisable
    | write a p vs => simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.exercisable
    | endV p =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      obtain ⟨a, ha, hx, hall⟩ := hk.right
      obtain ⟨g, hg, ⟨hg₁, hg₂, hg₃⟩, hall'⟩ := hk.access
      exact ⟨⟨a, ha, free hx, hall⟩, g, hg, ⟨hg₁, free hg₂, hg₃⟩, hall'⟩
    | observe a p ord =>
      cases o with
      | val v =>
        simp only [labels, List.mem_map, mem_toList] at hl
        obtain ⟨l, hu, rfl⟩ := hl
        simp only [KPre, hu, OptP] at hk
        exact free hk.read.exercisable
      | _ => simp [labels] at hl
    | store a p ord vs =>
      simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.o11.exercisable
    | rmw a p ord f args =>
      cases o with
      | val v =>
        simp only [labels, List.mem_singleton] at hl; subst hl; exact free (hk v).o11.exercisable
      | _ => simp [labels] at hl
    | cas a p sc fl q e n =>
      cases o with
      | cas v b =>
        simp only [labels, List.mem_map, mem_toList] at hl
        obtain ⟨l, hu, rfl⟩ := hl
        simp only [KPre, hu, OptP] at hk
        exact free hk.2.read.exercisable
      | _ => simp [labels] at hl
    | join d => simp only [labels, List.mem_singleton] at hl; subst hl; trivial
    | derive a p m => simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.exercisable
    | release a =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      have h : OptP (S.A[a]?) (fun y => HolderRight (S.view c) y.holder) False := hk.holderRight
      show OptP (S.A[a]?) (fun y => HolderRightFree (S, []) c y.holder) False
      cases hy : S.A[a]? with
      | none => rw [hy] at h; exact h
      | some y =>
        rw [hy] at h
        simp only [OptP] at h ⊢
        cases hh : y.holder with
        | frame f => rw [hh] at h; exact h
        | place p => rw [hh] at h; exact right h
    | alloc pr ow s =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      exact ⟨hk.providerRight.imp right fun ⟨v, hv, hw⟩ => ⟨v, hv, hw, free hw.exercisable⟩,
        right hk.ownerRight⟩
    | free p a =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      obtain ⟨g, hg, ⟨hg₁, hg₂, hg₃⟩, hall'⟩ := hk.access
      exact ⟨right hk.right, g, hg, ⟨hg₁, free hg₂, hg₃⟩, hall'⟩
    | split a p rs => simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.exercisable
    | transfer a src a' dst =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      obtain ⟨g, hg, ⟨hg₁, hg₂, hg₃⟩, hall⟩ := hk.noOutsideDerived
      exact ⟨right hk.srcRight, right hk.dstRight, g, hg, ⟨hg₁, free hg₂, hg₃⟩, hall⟩
    | depend a q x => simp only [labels, List.mem_singleton] at hl; subst hl; exact right hk.right
    | install x a p =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      have hk' := hk.keepsTarget
      rw [← view_storeEffC x p (SC.live_of_hasRight hk.right)] at hk'
      obtain ⟨b, hb, hx, hall⟩ := hk'
      exact ⟨right hk.right, b, hb, exerFree_of_exercisable (fun _ he => by cases he) hx, hall⟩
    | pin a p => simp only [labels, List.mem_singleton] at hl; subst hl; exact right hk.right
    | unpin a p t =>
      simp only [labels, List.mem_singleton] at hl; subst hl
      have h : OptP (S.pins[t]?) (fun ob => HasRight (S.view c) .modify ob.place) False := hk.right
      show OptP (S.pins[t]?) (fun ob => HasRightFree (S, []) c .modify ob.place) False
      cases hy : S.pins[t]? with
      | none => rw [hy] at h; exact h
      | some ob => rw [hy] at h; exact right h
    | bootDerive src rg m =>
      simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.exercisable
    | bootEnter ps ls | enter ps s => simp only [labels, List.mem_singleton] at hl; subst hl; trivial
    | bootExit | exit | finish => simp only [labels, List.mem_singleton] at hl; subst hl; trivial
    | launch ps s vs => exact absurd ⟨_, _, _, rfl⟩ hla
    | mutex op => exact absurd ⟨_, rfl⟩ hm

end Ern.ControlFlow
