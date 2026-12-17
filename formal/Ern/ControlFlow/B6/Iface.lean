import Ern.ControlFlow.B6.Resolve
import Ern.ControlFlow.B6.Escape

/-!
# B6 — separately declared interfaces of callables (B6.12, B6.13)

Pure checks of the contract level; none reads a kernel verdict.

* `Iface`: a finite resolved description of the public interface of a callable, with the ten
  informations of B6.12.1, over formal roles named by numbers.
* `Iface.map`, `canon`, `ifaceEq`: the first discipline of substitution (B6.13.1), equality of the
  resolved public interfaces up to a coherent renaming of the formal roles; `ifaceEq_iff`: the test
  holds exactly when one bijection of the roles maps every public component of the one interface
  onto the other, in order.
* `Callable`, `compat`, `joinOK`: compatibility reads the interfaces only, not the code nor the
  private schema of the environment (B6.13.1); branches joining before a common call.
* `Elig`, `eligAt`, `eligDeclOK`: eligibility at a separately declared boundary, read from the
  interface at the call site, checked against the closure at its definition (B6.12.2).
* `prefixEffects`, `allowed`, `prefixOK`, `retOnlyOK`: the satisfaction at the definition site of
  the declared prefix effects and requirements by the effects of an elaborated plan of the body,
  on every covered prefix (B6.12.1, B6.12.3, B6.13.3).

Not represented: the types and ordered shapes of the parameters other than as opaque codes
(Spec 4), the composition of eligibility from the captures (given as data), semantic inclusion of
interfaces and every variance (B6.13.2), explicit adaptations other than as callables of their own,
the meaning of the codes of relations, duties and waiting, effects through authorities reached
by more than one untracked derivation (as in `retained`), and consumptions of places reached through
an outer authority, whose region the plan does not record. The components `rels`, `deps`, `pre`,
`alts` and `duties` are compared as ordered lists.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.ControlFlow.B4 (KOp KMode PMode PStep Ctx)

/-- A prefix effect (B6.12.1): a read, a write or a consumption. -/
inductive Eff where
  | read
  | write
  | consume
deriving DecidableEq, Repr

/-- **A resolved public interface** (B6.12.1), over formal roles named by numbers: the parameters
in significant order with their role, type code and mode; the receiver mode (none without
environment); `parameterResourceRelations`; global and administrative requirements; dependencies
and anchors between roles; prefix effects on roles and on the receiver; return alternatives with
their payload type and the roles their result keeps; duties on roles and on the receiver;
transferability and shareability; the waiting and completion contract. -/
structure Iface where
  params : List (Nat × Nat × PMode)
  recv : Option RecvMode
  rels : List (Nat × Nat × Nat)
  reqs : List (Nat × KMode)
  deps : List (Nat × Nat)
  pre : List (Nat × Eff)
  recvPre : List Eff
  alts : List (Nat × List Nat)
  duties : List (Nat × Nat)
  recvDuties : List Nat
  transf : Bool
  share : Bool
  wait : Option Nat
deriving DecidableEq, Repr

/-- The formal roles, in significant order. -/
def Iface.roles (I : Iface) : List Nat := I.params.map (·.1)

/-- Every occurrence of a role in a public component. -/
def Iface.occ (I : Iface) : List Nat :=
  I.roles ++ I.rels.flatMap (fun e => [e.1, e.2.1]) ++ I.deps.flatMap (fun e => [e.1, e.2]) ++
    I.pre.map (·.1) ++ I.alts.flatMap (·.2) ++ I.duties.map (·.1)

/-- A resolved interface (B6.12.1): its roles are distinct and every role it mentions is a formal
role. -/
def Iface.wf (I : Iface) : Bool := I.roles.Nodup && I.occ.all I.roles.contains

/-- The renaming of the roles by `f`, in place: every component keeps its order. -/
def Iface.map (f : Nat → Nat) (I : Iface) : Iface :=
  ⟨I.params.map (fun e => (f e.1, e.2)), I.recv, I.rels.map (fun e => (f e.1, f e.2.1, e.2.2)),
   I.reqs, I.deps.map (fun e => (f e.1, f e.2)), I.pre.map (fun e => (f e.1, e.2)), I.recvPre,
   I.alts.map (fun e => (e.1, e.2.map f)), I.duties.map (fun e => (f e.1, e.2)), I.recvDuties,
   I.transf, I.share, I.wait⟩

/-- Each role replaced by its position among the formal roles. -/
def canon (I : Iface) : Iface := I.map fun r => I.roles.idxOf r

/-- **Equality of resolved interfaces** (B6.13.1): equal up to a coherent renaming of the formal
roles. It reads no code and no private schema. -/
def ifaceEq (I J : Iface) : Bool := decide (canon I = canon J)

theorem Iface.map_map (f g : Nat → Nat) (I : Iface) : (I.map f).map g = I.map (g ∘ f) := by
  cases I; simp [Iface.map, Function.comp_def]

theorem Iface.roles_map (f : Nat → Nat) (I : Iface) : (I.map f).roles = I.roles.map f := by
  cases I; simp [Iface.map, Iface.roles, Function.comp_def]

theorem Iface.map_congr {f g : Nat → Nat} {I : Iface} (h : ∀ r ∈ I.occ, f r = g r) :
    I.map f = I.map g := by
  cases I
  simp only [Iface.occ, Iface.roles, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_cons, List.not_mem_nil, or_false] at h
  simp only [Iface.map, Iface.mk.injEq, List.map_inj_left, Prod.mk.injEq, and_true, true_and]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun a ha => h _ (.inl (.inl (.inl (.inl (.inl ⟨a, ha, rfl⟩)))))
  · exact fun a ha => ⟨h _ (.inl (.inl (.inl (.inl (.inr ⟨a, ha, .inl rfl⟩))))),
      h _ (.inl (.inl (.inl (.inl (.inr ⟨a, ha, .inr rfl⟩)))))⟩
  · exact fun a ha => ⟨h _ (.inl (.inl (.inl (.inr ⟨a, ha, .inl rfl⟩)))),
      h _ (.inl (.inl (.inl (.inr ⟨a, ha, .inr rfl⟩))))⟩
  · exact fun a ha => h _ (.inl (.inl (.inr ⟨a, ha, rfl⟩)))
  · exact fun a ha x hx => h _ (.inl (.inr ⟨a, ha, hx⟩))
  · exact fun a ha => h _ (.inr ⟨a, ha, rfl⟩)

theorem Iface.map_id (I : Iface) : I.map id = I := by
  cases I; simp [Iface.map]

/-- Reflexivity. -/
theorem ifaceEq_refl (I : Iface) : ifaceEq I I = true := by simp [ifaceEq]

/-- Symmetry. -/
theorem ifaceEq_symm {I J : Iface} (h : ifaceEq I J = true) : ifaceEq J I = true := by
  simp only [ifaceEq, decide_eq_true_eq] at h ⊢; exact h.symm

/-- Transitivity. -/
theorem ifaceEq_trans {I J K : Iface} (h1 : ifaceEq I J = true) (h2 : ifaceEq J K = true) :
    ifaceEq I K = true := by
  simp only [ifaceEq, decide_eq_true_eq] at h1 h2 ⊢; exact h1.trans h2

/-- The position of a renamed role, under a renaming injective on the roles. -/
theorem idxOf_map_of_injOn {f : Nat → Nat} :
    ∀ {l : List Nat} {r : Nat}, (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → r ∈ l →
      (l.map f).idxOf (f r) = l.idxOf r
  | [], _, _, hr => by simp at hr
  | x :: xs, r, hf, hr => by
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq]
    by_cases hx : x = r
    · subst hx; simp
    · have hfx : f x ≠ f r := fun e => hx (hf x (by simp) r hr e)
      have hr' : r ∈ xs := by simpa [Ne.symm hx] using hr
      simp only [hfx, hx, ite_false]
      rw [idxOf_map_of_injOn (fun a ha b hb => hf a (by simp [ha]) b (by simp [hb])) hr']

/-- The position of a renamed role, under an injective renaming. -/
theorem idxOf_map_of_injective {f : Nat → Nat} (hf : Function.Injective f) :
    ∀ (l : List Nat) (r : Nat), (l.map f).idxOf (f r) = l.idxOf r
  | [], _ => by simp
  | x :: xs, r => by
    simp only [List.map_cons, List.idxOf_cons, beq_iff_eq, hf.eq_iff]
    split <;> simp [idxOf_map_of_injective hf xs r]

/-- **Stability under a coherent renaming** (B6.13.1). -/
theorem ifaceEq_map {σ : Nat → Nat} (hσ : Function.Injective σ) (I J : Iface) :
    ifaceEq (I.map σ) J = ifaceEq I J := by
  have : canon (I.map σ) = canon I := by
    simp only [canon, Iface.roles_map, Iface.map_map]
    congr 1; funext r; exact idxOf_map_of_injective hσ _ r
  simp [ifaceEq, this]

/-- The position of a formal role lies among the roles. -/
theorem idxOf_lt : ∀ {l : List Nat} {r : Nat}, r ∈ l → l.idxOf r < l.length
  | [], _, h => nomatch h
  | x :: xs, r, h => by
    rw [List.idxOf_cons]
    by_cases hx : x = r
    · subst hx; rw [ite_eq_left (show (x == x) = true from Nat.beq_refl x)]; simp
    · rw [ite_eq_right (show ¬ (x == r) = true from fun e => hx (Nat.eq_of_beq_eq_true e))]
      have hr : r ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      exact Nat.succ_lt_succ (idxOf_lt hr)

/-- A role is recovered from its position. -/
theorem getD_idxOf : ∀ {l : List Nat} {r : Nat}, r ∈ l → l.getD (l.idxOf r) 0 = r
  | [], _, h => nomatch h
  | x :: xs, r, h => by
    rw [List.idxOf_cons]
    by_cases hx : x = r
    · subst hx; rw [ite_eq_left (show (x == x) = true from Nat.beq_refl x)]; rfl
    · rw [ite_eq_right (show ¬ (x == r) = true from fun e => hx (Nat.eq_of_beq_eq_true e)),
        List.getD_cons_succ]
      have hr : r ∈ xs := by
        cases h with
        | head => exact absurd rfl hx
        | tail _ h => exact h
      exact getD_idxOf hr

/-- **The test and the correspondence of all public components** (B6.13.1): on resolved
interfaces, `ifaceEq` holds exactly when one renaming, injective on the formal roles (sharing of a
role is kept and no two roles are fused), maps the interface onto the other component by
component and in order. -/
theorem ifaceEq_iff {I J : Iface} (hI : I.wf = true) (hJ : J.wf = true) :
    ifaceEq I J = true ↔
      ∃ σ : Nat → Nat, (∀ a ∈ I.roles, ∀ b ∈ I.roles, σ a = σ b → a = b) ∧ I.map σ = J := by
  simp only [Iface.wf, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    decide_eq_true_eq] at hI hJ
  constructor
  · intro h
    simp only [ifaceEq, decide_eq_true_eq] at h
    have hlen : I.roles.length = J.roles.length := by
      have := congrArg (fun K => K.roles.length) h
      simpa [canon, Iface.roles_map] using this
    refine ⟨fun r => J.roles.getD (I.roles.idxOf r) 0, ?_, ?_⟩
    · intro a ha b hb e
      have ia := idxOf_lt ha
      have ib := idxOf_lt hb
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ ia),
        List.getElem?_eq_getElem (hlen ▸ ib), Option.getD_some] at e
      have := (List.Nodup.getElem_inj hJ.1).mp e
      rw [← List.getElem_idxOf ia, ← List.getElem_idxOf ib]
      simp only [this]
    · calc I.map (fun r => J.roles.getD (I.roles.idxOf r) 0)
          = (canon I).map (fun i => J.roles.getD i 0) := by
            simp only [canon, Iface.map_map]; rfl
        _ = (canon J).map (fun i => J.roles.getD i 0) := by rw [h]
        _ = J.map id := by
            simp only [canon, Iface.map_map]
            exact Iface.map_congr fun r hr => getD_idxOf (hJ.2 r hr)
        _ = J := Iface.map_id J
  · rintro ⟨σ, hσ, rfl⟩
    simp only [ifaceEq, decide_eq_true_eq, canon, Iface.roles_map, Iface.map_map]
    exact (Iface.map_congr fun r hr => idxOf_map_of_injOn hσ (hI.2 r hr)).symm

/-- A callable value: its code, the private schema of its environment and its public interface
(B6.1, B6.12). -/
structure Callable where
  code : Nat
  env : List Nat
  iface : Iface

/-- **Compatibility of callables** (B6.13.1): their interfaces only. -/
def compat (f g : Callable) : Bool := ifaceEq f.iface g.iface

/-- **Branches before a common call** (B6.13.1): every branch establishes an interface equal to that
of the first. -/
def joinOK : List Iface → Bool
  | [] => true
  | I :: l => l.all (ifaceEq I)

/-- Eligibility to transfer and to share, two distinct data (B6.12.2; C9). -/
structure Elig where
  transf : Bool
  share : Bool
deriving DecidableEq, Repr

/-- **Eligibility at a separately declared boundary** (B6.12.2; OB-C07): read from the interface
only. -/
def eligAt (I : Iface) (need : Elig) : Bool :=
  (!need.transf || I.transf) && (!need.share || I.share)

/-- **The declared eligibility is satisfied** (B6.12.2), at the definition site, by the eligibility
of the closure from its actual captures (given as data). -/
def eligDeclOK (I : Iface) (actual : Elig) : Bool :=
  (!I.transf || actual.transf) && (!I.share || actual.share)

/-- **A local closure** is controlled on its actual captures (B6.12.2). -/
def eligLocal (actual need : Elig) : Bool :=
  (!need.transf || actual.transf) && (!need.share || actual.share)

/-- The effects of one step of a plan, read on the walk before it: reads and writes of the callee
through an authority of known provenance, and the consumption of a place by a transfer out of the
region of an authority of known provenance whose region the plan records. -/
def effOf (c0 : Ctx) (w : Walk) (op : KOp Nat) : List (Prov × Eff) :=
  match w.p0 with
  | none => []
  | some _ =>
    match op with
    | .read a _ => (w.provOf c0 a).toList.map (·, Eff.read)
    | .write a _ | .writeShared a _ => (w.provOf c0 a).toList.map (·, Eff.write)
    | .transfer p _ => w.prov.filterMap fun e =>
        if ((look e.1 w.region).getD []).contains p then some (e.2, Eff.consume) else none
    | _ => []

/-- **The effects of a plan of the body** (B6.12.1, B6.13.3): every effect of every step, prefixes
without return included. -/
def prefixEffects (inv : Bool) (c0 : Ctx) (plan : List (PStep Nat)) : List (Prov × Eff) :=
  (plan.foldl (fun (acc : Walk × List (Prov × Eff)) s =>
    (Walk.step c0 acc.1 s, acc.2 ++ effOf c0 acc.1 s.op)) (⟨c0, [], [], [], [], none, [], [], inv⟩, [])).2

/-- The effects a mode allows. -/
def effsOf : KMode → List Eff
  | .observe => [.read]
  | .modify => [.read, .write]

/-- **The effects an interface allows** (B6.12.1, B6.12.3): on the parameters of its roles, by
their positions after the receiver; on the receiver and through the captures `caps` it holds (an
invocation; the identities of the captures are data of the construction of the closure); on the
providers of its requirements, passed after the parameters (block B4 implicit accesses). An outer
authority that is no capture of the receiver is allowed nothing. -/
def allowed (inv : Bool) (I : Iface) (caps : List Nat) : List (Prov × Eff) :=
  let off := if inv then 1 else 0
  I.pre.map (fun e => (.param (off + I.roles.idxOf e.1), e.2)) ++
  (if inv then I.recvPre.flatMap fun e => (.param 0, e) :: caps.map fun a => (.capture a, e)
   else []) ++
  (List.range I.reqs.length).flatMap fun j =>
    match I.reqs[j]? with
    | some (_, m) => (effsOf m).map (.param (off + I.roles.length + j), ·)
    | none => []

/-- **Definition-site check of the prefix effects** (B6.12.1, B6.12.3, B6.13.3): every effect of
every prefix of the plan is allowed. -/
def prefixOK (inv : Bool) (I : Iface) (caps : List Nat) (c0 : Ctx) (plan : List (PStep Nat)) :
    Bool :=
  (prefixEffects inv c0 plan).all (allowed inv I caps).contains

/-- The plan returns: it contains an `O7`. -/
def returns (plan : List (PStep Nat)) : Bool :=
  plan.any fun s => match s.op with
    | .exit => true
    | _ => false

/-- A check limited to the returning alternatives, the contrast of B6.13.3: the effects are
checked on returning plans only. -/
def retOnlyOK (inv : Bool) (I : Iface) (caps : List Nat) (c0 : Ctx) (plan : List (PStep Nat)) :
    Bool :=
  !returns plan || prefixOK inv I caps c0 plan

end Ern.ControlFlow.B6
