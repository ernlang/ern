import Ern.ControlFlow.B5.Persist
import Ern.MemoryModel.Access.Preserve.EndFree

/-!
# B6 — conditional composition on the raw prefixes of an executed plan (B6.17.5; DS-B6-10)

* `Ev`, `Raw`: the domain, defined before any verdict: the raw prefixes of a run where the requests
  of a plan of kernel operations interleave with operations of an independent class (B1 P35
  `D(P)`); every executed step is an `ok` step, and no execution is selected by its closure.
* `F1Prem`: the named premises, each local to one step: coverage at the entry, adequacy of the
  witness of each request (its invariant excludes `reject`), transport of the invariant by the
  `ok` step of the request, stability under an `ok` step of the independent class.
* `raw_inv`, `f1_no_reject`: on every raw prefix, the next request is not rejected.
* `step_det`, `orun_det`, `orun_split`, `orun_snoc`, `isRead`, `run_prem`: every accepted run
  satisfies the premises with the invariant "reached by the first `i` requests" and the
  independent class of reads.
* `StorageEnded`, `storage_ended`: at a landing after the `free` of a unit, the unit is dead,
  derived from the plan, from the kernel effect of `free` (S1 §70) and from a named per-operation
  persistence of death for the later requests and the independent class.

Not represented: `PendingReject` of a configuration of block B1 (the conclusion reads the kernel
relation of the request, not the class `reject` of the front request of a context; the link is an
external premise), the other five components of the closure of B6.17.5 (`NoInvalidSurvivor`,
`TerminationObligationsSatisfied`, `DeferredActionsResolved`, `BindingsClosed`,
`ContinuationReady`), `O7` and the order of events, the effects of the plan on outcomes other than
its own run, and every liveness property.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B6

open Ern.MemoryModel.Access
open Ern.ControlFlow.B5 (ORun)

/-- An event of a raw execution (B6.17.5; B1 P35): the next request of the plan, or an operation of
the independent class. -/
inductive Ev where
  | req
  | intf (op : KernelOp)

/-- **Raw prefixes** (B6.17.5; B1 P35 `D(P)`): from the position `i` of the plan and the state `s`,
the events lead through `ok` kernel steps to the position `j` and the state `t`. -/
inductive Raw (k : K) (plan : List KernelOp) (Indep : KernelOp → Prop) :
    Nat → S3 → List Ev → Nat → S3 → Prop where
  | nil (i : Nat) (s : S3) : Raw k plan Indep i s [] i s
  | req {i j : Nat} {s s' t : S3} {o : KernelOp} {evs : List Ev} :
      plan[i]? = some o → o.Step k s (.ok s') → Raw k plan Indep (i + 1) s' evs j t →
      Raw k plan Indep i s (.req :: evs) j t
  | intf {i j : Nat} {s s' t : S3} {op : KernelOp} {evs : List Ev} :
      Indep op → op.Step k s (.ok s') → Raw k plan Indep i s' evs j t →
      Raw k plan Indep i s (.intf op :: evs) j t

/-- **The premises of the composition** (B6.17.5; DS-B6-10), each local to one step: coverage of
the entry, adequacy of the witness of each request, transport by the request, stability under the
independent class. -/
structure F1Prem (k : K) (plan : List KernelOp) (Indep : KernelOp → Prop)
    (Inv : Nat → S3 → Prop) (s0 : S3) : Prop where
  entry : Inv 0 s0
  adequate : ∀ i s o, plan[i]? = some o → Inv i s → ¬ o.Step k s .reject
  transport : ∀ i s s' o, plan[i]? = some o → Inv i s → o.Step k s (.ok s') → Inv (i + 1) s'
  stable : ∀ i s s' op, Indep op → Inv i s → op.Step k s (.ok s') → Inv i s'

/-- An invariant transported by the requests and stable under the independent class holds at the
end of every raw prefix. -/
theorem raw_inv {k : K} {plan : List KernelOp} {Indep : KernelOp → Prop} {Inv : Nat → S3 → Prop}
    (htr : ∀ i s s' o, plan[i]? = some o → Inv i s → o.Step k s (.ok s') → Inv (i + 1) s')
    (hst : ∀ i s s' op, Indep op → Inv i s → op.Step k s (.ok s') → Inv i s') :
    ∀ {i j : Nat} {s t : S3} {evs : List Ev}, Raw k plan Indep i s evs j t → Inv i s → Inv j t := by
  intro i j s t evs h
  induction h with
  | nil => exact id
  | req ho hs _ ih => exact fun hi => ih (htr _ _ _ _ ho hi hs)
  | intf hI hs _ ih => exact fun hi => ih (hst _ _ _ _ hI hi hs)

/-- **No rejected request on a raw prefix** (B6.17.5; DS-B6-10): under the premises, on every raw
prefix from the entry, the next request of the plan is not rejected by the kernel. -/
theorem f1_no_reject {k : K} {plan : List KernelOp} {Indep : KernelOp → Prop}
    {Inv : Nat → S3 → Prop} {s0 : S3} (h : F1Prem k plan Indep Inv s0) {evs : List Ev} {i : Nat}
    {s : S3} (hr : Raw k plan Indep 0 s0 evs i s) {o : KernelOp} (ho : plan[i]? = some o) :
    ¬ o.Step k s .reject :=
  h.adequate i s o ho (raw_inv h.transport h.stable hr h.entry)

/-- A kernel operation has one outcome (S1 §58). -/
theorem step_det {k : K} {op : KernelOp} {s : S3} {o₁ o₂ : Outcome3 S3} (h₁ : op.Step k s o₁)
    (h₂ : op.Step k s o₂) : o₁ = o₂ := by
  cases op with
  | alloc =>
    cases h₁ <;> cases h₂ <;> first | rfl | contradiction
  | _ => exact Guarded.det h₁ h₂

/-- A run of block B5 has one final state. -/
theorem orun_det {k : K} : ∀ {s t₁ t₂ : S3} {ops : List KernelOp}, ORun k s ops t₁ →
    ORun k s ops t₂ → t₁ = t₂
  | _, _, _, [], .nil _, .nil _ => rfl
  | _, _, _, _ :: _, .cons h₁ r₁, .cons h₂ r₂ => by
    cases step_det h₁ h₂
    exact orun_det r₁ r₂

/-- A run splits at every position. -/
theorem orun_split {k : K} : ∀ {s t : S3} {ops : List KernelOp} (i : Nat), ORun k s ops t →
    ∃ m, ORun k s (ops.take i) m ∧ ORun k m (ops.drop i) t
  | s, _, _, 0, h => ⟨s, by simpa using ORun.nil s, by simpa using h⟩
  | s, _, [], _ + 1, .nil _ => ⟨s, .nil s, .nil s⟩
  | _, _, _ :: _, i + 1, .cons h r => by
    obtain ⟨m, h1, h2⟩ := orun_split i r
    exact ⟨m, .cons h h1, h2⟩

/-- A run extends by one accepted step. -/
theorem orun_snoc {k : K} : ∀ {s m t : S3} {ops : List KernelOp} {op : KernelOp}, ORun k s ops m →
    op.Step k m (.ok t) → ORun k s (ops ++ [op]) t
  | _, _, _, [], _, .nil _, h => .cons h (.nil _)
  | _, _, _, _ :: _, _, .cons h₀ r, h => .cons h₀ (orun_snoc r h)

/-- The independent class of reads (S1 §66): an accepted read changes no state. -/
def isRead : KernelOp → Prop
  | .read .. => True
  | _ => False

/-- **An accepted run satisfies the premises under reads of another context** (B6.17.5): the
invariant at position `i` is being reached by the first `i` requests. -/
theorem run_prem {k : K} {s0 t : S3} {plan : List KernelOp} (h : ORun k s0 plan t) :
    F1Prem k plan isRead (fun i s => ORun k s0 (plan.take i) s) s0 where
  entry := by simpa using ORun.nil s0
  adequate i s o ho hi hrej := by
    obtain ⟨m, h1, h2⟩ := orun_split i h
    cases orun_det hi h1
    rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 ho).1] at h2
    have e := (List.getElem?_eq_some_iff.1 ho).2
    rw [e] at h2
    cases h2 with
    | cons hs _ => cases step_det hs hrej
  transport i s s' o ho hi hs := by
    have hl := (List.getElem?_eq_some_iff.1 ho).1
    rw [List.take_add_one, ho]
    exact orun_snoc hi hs
  stable i s s' op hI hi hs := by
    cases op with
    | read a ls => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs; exact hi
    | _ => exact hI.elim

/-- `StorageEnded` for the units `us` (B2.4 v1.1; B6.17.5): they are dead. -/
def StorageEnded (us : List Nat) (s : S3) : Prop := ∀ u ∈ us, s.dead u = true

/-- An operation keeps every dead place dead. -/
def DeadPres (k : K) (op : KernelOp) : Prop :=
  ∀ s s' q, op.Step k s (.ok s') → s.dead q = true → s'.dead q = true

/-- The place freed by an accepted `free` is dead (S1 §70). -/
theorem free_dead {k : K} {s s' : S3} {u a : Nat} (h : (KernelOp.free u a).Step k s (.ok s')) :
    s'.dead u = true := by
  have hp := (Guarded.ok_iff.1 h).1
  have hlt : u < s.P.length := by
    have hr := hp.ownedRoot
    unfold OwnedRoot at hr
    cases e : s.P[u]? with
    | none => rw [e] at hr; exact hr.elim
    | some _ => exact (List.getElem?_eq_some_iff.1 e).1
  exact (free_unit_dead h (Or.inl ⟨hlt, Or.inl rfl⟩)).1

/-- **`StorageEnded` at a landing** (B6.17.5; S1 §70): when the request `j` of the plan is
`free u a`, every later request and every operation of the independent class keeps death, then
on every raw prefix that has passed `j` the unit `u` is dead. -/
theorem storage_ended {k : K} {plan : List KernelOp} {Indep : KernelOp → Prop} {j u a : Nat}
    (hj : plan[j]? = some (.free u a))
    (hlater : ∀ i o, j < i → plan[i]? = some o → DeadPres k o)
    (hind : ∀ op, Indep op → DeadPres k op) {i n : Nat} {s t : S3} {evs : List Ev}
    (hr : Raw k plan Indep i s evs n t) (hi : i ≤ j ∨ s.dead u = true) (hn : j < n) :
    StorageEnded [u] t := by
  have key := raw_inv (Inv := fun i s => i ≤ j ∨ s.dead u = true)
    (fun i s s' o ho h hs => by
      rcases Nat.lt_or_ge i j with hl | hl
      · exact .inl hl
      · rcases Nat.eq_or_lt_of_le hl with e | e
        · subst e; rw [hj] at ho; cases ho; exact .inr (free_dead hs)
        · rcases h with h | h
          · omega
          · exact .inr (hlater i o e ho s s' u hs h))
    (fun _ s s' op hI h hs => by
      rcases h with h | h
      · exact .inl h
      · exact .inr (hind op hI s s' u hs h)) hr hi
  intro x hx
  simp only [List.mem_singleton] at hx
  subst hx
  rcases key with h | h
  · omega
  · exact h

end Ern.ControlFlow.B6
