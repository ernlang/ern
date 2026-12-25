import Ern.ControlFlow.Waiting

/-!
# The represented operations and their interface (B1.4)

For each request of `Request.Demand` (B1.4.2–8, B1.3, B1.6):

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

/-- The single unit of a region (S2 C37, C38), absent when the region is not one leaf. -/
def unitOf : List Nat → Option Nat
  | [l] => some l
  | _ => none

/-- The value that the contents `vs` assign to the leaf `l` of the region `ls`. -/
def assoc : List Nat → List Nat → Nat → Option Nat
  | l' :: ls, v :: vs, l => if l = l' then some v else assoc ls vs l
  | _, _, _ => none

variable (Θ : Contracts)

/-- The contents after the establishment of `vs` on the leaves `ls` (B1.4.2–5, B1.4.5): only the
ordinary leaves written have an entry in `V` (B1.1.5). -/
def setContents (V : Content) (ls vs : List Nat) : Content := fun l =>
  if Ordinary Θ l then (assoc ls vs l).or (V l) else V l

/-- The contents after a step from `S` to `S'` that ends the leaves `ended` (B1.4.5): the entries of
these leaves and of the leaves whose storage dies with the step (S2 C22.4, `Dying`) are removed. -/
def dropContents (S S' : SC) (ended : List Nat) (V : Content) : Content := fun l =>
  if l ∈ ended ∨ Dying S S' l then none else V l

/-- Coherence of written contents with the authorities that the written leaves keep (B1.4.2–5, row
ordinary or shared write; B1.1.5): on an ordinary leaf that holds an active counted authority, the
value written is its passive representation. -/
def HeldCompat (S : SC) (ls vs : List Nat) : Prop :=
  ∀ l ∈ ls, Ordinary Θ l → ∀ a ∈ List.range S.A.length, HeldBy Θ S a l →
    assoc ls vs l = some (Θ.repr a)

/-! ## Labels and effects -/

variable {Θ}

/-- The public labels of a successful request (B1.1.8–9): the inherited transition it projects to; none
for the forms `value` and `local`. -/
def labels (S : SC) (c : Nat) : Demand Θ → Obs → List Label
  | .value _ _, _ | .pure _ _, _ => []
  | .readV a p, _ => [.kernel c (.read a (region S p))]
  | .write a p _, _ => [.kernel c (.write a (region S p))]
  | .endV p, _ => [.kernel c (.endUse p)]
  | .observe a p ord, .val v =>
      (unitOf (region S p)).toList.map fun l => .readShared c a l ord v
  | .store a p ord _, _ => [.writeShared c a (region S p) ord .store]
  | .rmw a p ord _ _, .val v => [.writeShared c a (region S p) (some ord) (.rmw v)]
  | .cas a p sc fl _ _ _, .cas v b => (unitOf (region S p)).toList.map fun l =>
      .cas c a l sc fl (if b then .success v else .failure v)
  | .join d, _ => [.join c d]
  | .bootDerive src rg m, _ => [.kernel c (.derive src rg m)]
  | .bootEnter ps ls, _ => [.kernel c (.enter ps ls)]
  | .bootExit, _ => [.kernel c .exit]
  | _, _ => []

/-- The effect of a successful request on the authority state (B1.4.2–8; the effects of S1 §60, §67–§69,
§72, §73 and S2 C6, C39). -/
def effS (S : SC) (c : Nat) : Demand Θ → Obs → SC
  | .write _ p _, _ => S.set (write3Eff (S.view c) (region S p))
  | .endV p, _ => S.set (endUseEff (S.view c) p)
  | .store _ p _ _, _ | .rmw _ p _ _ _, _ | .cas _ p _ _ _ _ _, .cas _ true =>
      writeSharedCEff S c (region S p)
  | .bootDerive src rg m, _ => S.set (deriveEff (S.view c) src rg m)
  | .bootEnter ps ls, _ => enterEffC S c ps ls
  | .bootExit, _ => exitEffC S c
  | _, _ => S

/-- The effect of a successful request on the contents (B1.4.2–5, B1.4.5): the written leaves receive
the established contents; `endV` removes the leaves it ends and those that die with it; the frame
exit removes the leaves that die. A single RMW or CAS writes one Atomic unit, outside `V`. -/
def effV (S : SC) (c : Nat) (V : Content) : Demand Θ → Obs → Content
  | .write _ p vs, _ | .store _ p _ vs, _ => setContents Θ V (region S p) vs
  | .endV p, o => dropContents S (effS S c (.endV p : Demand Θ) o) (region S p) V
  | .bootExit, o => dropContents S (effS S c (.bootExit : Demand Θ) o) [] V
  | _, _ => V

/-- The result edge and the result of a successful request, from the actual observation of the
transition (B1.2, B1.4.1, B1.4.6–8). The operations without a value complete without a result. -/
def result : Demand Θ → Obs → Edge × Option LVal
  | .value _ v, _ => (.normal, some v)
  | .pure f args, _ => (.normal, some (Θ.pureFn f args))
  | .readV _ _, .content vs => (.normal, some (.data vs))
  | .observe _ _ _, .val v => (.normal, some (.data [v]))
  | .rmw _ _ _ f args, .val v => (.normal, some (Θ.modRes f args v (Θ.modFn f args v)))
  | .cas _ _ _ _ _ _ _, .cas v b => (if b then .normal else .casFailure, some (.data [v]))
  | _, _ => (.normal, none)

/-! ## Observations (B1.4.6–8, B1.8) -/

/-- The shape of the observation of a request (B1.1.6, B1.1.7), indexed by the resolved region. -/
def Shape (S : SC) : Demand Θ → Obs → Prop
  | .readV _ p, .content vs => vs.length = (region S p).length
  | .observe _ _ _, .val _ => True
  | .rmw _ _ _ _ _, .val _ => True
  | .cas _ _ _ _ _ _ _, .cas _ _ => True
  | .readV _ _, _ | .observe _ _ _, _ | .rmw _ _ _ _ _, _ | .cas _ _ _ _ _ _ _, _ => False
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
only. -/
def Adm (m : Mach) (r : Demand Θ) (st : Shared) (o : Obs) : Prop :=
  Shape st.S r o ∧ match r, o with
  | .readV _ p, .content vs => ∀ l ∈ region st.S p,
      (Ordinary Θ l → assoc (region st.S p) vs l = st.V l) ∧
      (¬ Ordinary Θ l → ∀ v, assoc (region st.S p) vs l = some v → LeafDom Θ m l v)
  | .observe _ p _, .val v | .rmw _ p _ _ _, .val v => ∀ l ∈ region st.S p, LeafDom Θ m l v
  | .cas _ p _ _ q e _, .cas v b => (∀ l ∈ region st.S p, LeafDom Θ m l v) ∧ BranchOK Θ m q e v b
  | _, _ => True

/-! ## Legality (B1.1.6, B1.2) -/

/-- The inherited kernel preconditions of a request (B1.1.6). For an RMW the condition is required
whatever the observed value; for a CAS it is that of the C37 observation of the failure branch,
which `cas_branches` shows equal to that of the success branch. The enablement of `join` is not part
of it (B1.3). -/
def KPre (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  match r with
  | .value _ _ | .pure _ _ => True
  | .readV a p => Read3Pre (st.S.view c) a (region st.S p)
  | .write a p _ => Write3Pre (st.S.view c) a (region st.S p)
  | .endV p => EndUsePre Θ.ks.toK (st.S.view c) p
  | .observe a p ord => OptP (unitOf (region st.S p))
      (fun l => ReadSharedPre Θ.ks st.S c a l ord) False
  | .store a p ord _ => WriteSharedCPre Θ.ks st.S c a (region st.S p) ord .store
  | .rmw a p ord _ _ => ∀ v, WriteSharedCPre Θ.ks st.S c a (region st.S p) (some ord) (.rmw v)
  | .cas a p sc fl _ _ _ => CasOrdersOK sc fl ∧ OptP (unitOf (region st.S p))
      (fun l => ReadSharedPre Θ.ks st.S c a l fl) False
  | .join d => JoinLegal st.S c d
  | .bootDerive src rg m => DerivePre (st.S.view c) src rg m
  | .bootEnter ps ls => EnterPreC st.S c ps ls
  | .bootExit => ExitPreC Θ.ks.toK st.S c

/-- S2 C22 for a request (B1.1.6): every inherited transition it may project to, whatever its
observation, is a step of the safe abstraction. -/
def Encap (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  ∀ o, Shape st.S r o → ∀ lbl ∈ labels st.S c r o,
    EncapStep Θ.pm Θ.ks Θ.L st.kern lbl (effS st.S c r o, st.L.reg, st.L.ar)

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

/-- The requirements of the safe interface on a request (B1.1.6; B1.4.2–8): the encapsulation, and, for
each form, the revalidation of the designated place at its use, and the type, content,
classification, representation and comparison contracts. -/
def Contract (c : Nat) (r : Demand Θ) (st : Shared) : Prop :=
  Encap c r st ∧ match r with
  | .value τ v => Θ.LocalOK τ v
  | .pure f args => Θ.pureDom f args ∧ Θ.LocalOK (Θ.pureTy f) (Θ.pureFn f args)
  | .readV a p => st.S.flat.Usable p ∧ ProtocolOK (Θ := Θ) st c a (region st.S p) ∧
      ExclusiveOK (Θ := Θ) st.S c a (region st.S p) ∧
      ∀ l ∈ region st.S p, Ordinary Θ l → OptP (st.V l) (fun v => Θ.Valid l v) False
  | .write a p vs => st.S.flat.Usable p ∧ ProtocolOK (Θ := Θ) st c a (region st.S p) ∧
      WriteOK (Θ := Θ) st.S (region st.S p) vs
  | .endV p => Θ.EndOK p
  | .observe _ p _ => st.S.flat.Usable p
  | .store a p _ vs => st.S.flat.Usable p ∧ ProtocolOK (Θ := Θ) st c a (region st.S p) ∧
      WriteOK (Θ := Θ) st.S (region st.S p) vs
  | .rmw _ p _ f args => st.S.flat.Usable p ∧ Θ.modDom f args ∧
      ∀ l ∈ region st.S p, ∀ v, Θ.Valid l v → Θ.Valid l (Θ.modFn f args v)
  | .cas _ p _ _ q e n => st.S.flat.Usable p ∧ Θ.cmpDom q e ∧ ∀ l ∈ region st.S p, Θ.Valid l n
  | .join _ | .bootDerive _ _ _ | .bootEnter _ _ | .bootExit => True

/-- The independent legality of a request (B1.1.6, B1.2). -/
def Legal (c : Nat) (r : Demand Θ) (st : Shared) : Prop := KPre c r st ∧ Contract c r st

/-- The enablement of a request (B1.2, B1.3): only `join` waits. -/
def Enabled (r : Demand Θ) (st : Shared) : Prop :=
  match r with
  | .join d => JoinEnabled st.S d
  | _ => True

/-! ## The inherited relations -/

/-- The inherited step relation to which a request projects, for an actual observation (B1.1.6). The
forms `value` and `local` have no kernel request. A region that is not one unit is rejected for the
C37 observation and the CAS (S2 C37, C38). -/
def KOut (c : Nat) (r : Demand Θ) (S : SC) (o : Obs) : Outcome3 SC → Prop :=
  match r, o with
  | .value _ _, _ | .pure _ _, _ => fun out => out = .ok S
  | .readV a p, _ => opStepC Θ.ks.toK (.read a (region S p)) c S
  | .write a p _, _ => opStepC Θ.ks.toK (.write a (region S p)) c S
  | .endV p, _ => opStepC Θ.ks.toK (.endUse p) c S
  | .observe a p ord, _ => match unitOf (region S p) with
    | some l => ReadSharedStep Θ.ks S c a l ord
    | none => fun out => out = .reject
  | .store a p ord _, _ => WriteSharedCStep Θ.ks S c a (region S p) ord .store
  | .rmw a p ord _ _, .val v => WriteSharedCStep Θ.ks S c a (region S p) (some ord) (.rmw v)
  | .cas a p sc fl _ _ _, .cas v b => match unitOf (region S p) with
    | some l => CasStep Θ.ks S c a l sc fl (if b then .success v else .failure v)
    | none => fun out => out = .reject
  | .join d, _ => JoinStep S c d
  | .bootDerive src rg m, _ => opStepC Θ.ks.toK (.derive src rg m) c S
  | .bootEnter ps ls, _ => opStepC Θ.ks.toK (.enter ps ls) c S
  | .bootExit, _ => opStepC Θ.ks.toK .exit c S
  | _, _ => fun _ => False

/-- The declared success relation of the represented operations (B1.1.6, B1.4): the requirements of the
interface hold, the inherited relation succeeds, the contents change by the actual effect, the
administration is unchanged, and the result is that of the observation of this transition. -/
def Succ (c : Nat) (r : Demand Θ) (st : Shared) (o : Obs) (w : Edge × Option LVal) (st' : Shared) :
    Prop :=
  Shape st.S r o ∧ Contract c r st ∧ KOut c r st.S o (.ok st'.S) ∧
    st'.V = effV st.S c st.V r o ∧ st'.L = st.L ∧ w = result r o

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

/-- B1.2, E2: the inherited relation of an enabled request with an observation of its shape. When the
kernel preconditions hold its only outcome is success, with the effect `effS`; otherwise its only
outcome is `reject`. -/
theorem kout_agrees {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} (ho : Shape st.S r o)
    (he : Enabled r st) :
    (KPre c r st → ∀ out, KOut c r st.S o out ↔ out = .ok (effS st.S c r o)) ∧
    (¬ KPre c r st → ∀ out, KOut c r st.S o out ↔ out = .reject) := by
  cases r with
  | value τ v => exact ⟨fun _ _ => Iff.rfl, fun h => (h trivial).elim⟩
  | pure f args => exact ⟨fun _ _ => Iff.rfl, fun h => (h trivial).elim⟩
  | readV a p =>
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
  | bootEnter ps ls => exact guarded_agrees fun _ => Iff.rfl
  | bootExit => exact guarded_agrees fun _ => Iff.rfl

/-- A waiting request has no inherited outcome (B1.2, last row; B1.3). -/
theorem kout_waiting {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} (hl : KPre c r st)
    (he : ¬ Enabled r st) (out : Outcome3 SC) : ¬ KOut c r st.S o out := by
  cases r with
  | join d =>
    intro h
    cases h with
    | ok _ hd => exact he hd
    | deadRequester hd => exact hd hl.1
    | unknown hn => exact hl.2 hn
  | _ => exact (he trivial).elim

/-- An inherited success requires the kernel preconditions and the enablement (B1.2). -/
theorem kout_ok {c : Nat} {r : Demand Θ} {st : Shared} {o : Obs} {S' : SC} (ho : Shape st.S r o)
    (h : KOut c r st.S o (.ok S')) : KPre c r st ∧ Enabled r st ∧ S' = effS st.S c r o := by
  have he : Enabled r st := by
    cases r with
    | join d => cases h with
      | ok _ hd => exact hd
    | _ => trivial
  have hk : KPre c r st := Classical.byContradiction fun hn => by
    have := ((kout_agrees ho he).2 hn _).1 h
    cases this
  exact ⟨hk, he, by simpa using ((kout_agrees ho he).1 hk _).1 h⟩

/-! ## The interface of the represented operations (B1.1.6) -/

variable (Θ) in
/-- The interface of the represented operations (B1.1.6). None declares a recoverable failure: the
inherited failure of O14 belongs to no represented form (B1.3). -/
def coreIface : Iface (Demand Θ) where
  Legal := Legal
  Enabled _ := Enabled
  Fails _ _ _ := False
  Adm m _ := Adm m
  Succ c r st o w st' := ∃ res, Succ c r st o res st' ∧ w = .done res.1 res.2
  FailTo _ _ _ _ := False

/-- **E2** (B1.2): the class of a request, read on the conditions of the interface, agrees with the
inherited outcomes, for every observation of its shape: an `ok` request has only the success with
the declared effect; a waiting one has no outcome; a rejected one violates a kernel precondition
and has the only outcome `reject`, or violates a requirement of the safe interface; no request
has the class or the outcome `fail`. The illegality is read first: it does not depend on the
enablement. -/
theorem class_outcomes (c : Nat) (r : Demand Θ) (st : Shared) :
    ((coreIface Θ).HasClass c r st .ok → ∀ o, Shape st.S r o →
      ∀ out, KOut c r st.S o out ↔ out = .ok (effS st.S c r o)) ∧
    ((coreIface Θ).HasClass c r st .waiting → ∀ o out, ¬ KOut c r st.S o out) ∧
    ((coreIface Θ).HasClass c r st .reject ↔ ¬ KPre c r st ∨ ¬ Contract c r st) ∧
    (¬ KPre c r st → ∀ o, Shape st.S r o → KOut c r st.S o .reject) ∧
    ((coreIface Θ).HasClass c r st .reject → ∀ o w st', ¬ Succ c r st o w st') ∧
    ¬ (coreIface Θ).HasClass c r st .fail ∧
    ∀ o, Shape st.S r o → ¬ KOut c r st.S o .fail := by
  have hrej : ¬ KPre c r st → ∀ o, Shape st.S r o → KOut c r st.S o .reject := by
    intro hn o ho
    by_cases he : Enabled r st
    · exact ((kout_agrees ho he).2 hn _).2 rfl
    · cases r with
      | join d =>
        rcases Classical.not_not.1 (fun h' => hn (joinLegal_iff.2 h')) with hd | hd
        · exact .deadRequester hd
        · exact .unknown hd
      | _ => exact (he trivial).elim
  refine ⟨fun h o ho => (kout_agrees ho h.2.1).1 h.1.1, fun h o out => kout_waiting h.1.1 h.2 out,
    Classical.not_and_iff_not_or_not, hrej, fun h o w st' hs => h ⟨(kout_ok hs.1 hs.2.2.1).1, hs.2.1⟩,
    fun h => h.2.2, fun o ho hf => ?_⟩
  by_cases he : Enabled r st
  · by_cases hk : KPre c r st
    · cases ((kout_agrees ho he).1 hk _).1 hf
    · cases ((kout_agrees ho he).2 hk _).1 hf
  · by_cases hk : KPre c r st
    · exact kout_waiting hk he _ hf
    · cases r with
      | join d => cases hf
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

/-- **E3** (B1.1.6) for the represented operations: `IF-01` and `IF-02` on every request and state, and
`IF-05` under the inhabitation of the observed types (`ObsInhabited`). The domain of a nonobserving
operation is a singleton. No law is a premise. -/
theorem coreIface_laws (m : Mach) :
    (coreIface Θ).Sound ∧ (coreIface Θ).IF01 m ∧ (coreIface Θ).IF02 m ∧
      (ObsInhabited Θ m → (coreIface Θ).IF05 m) ∧ (coreIface Θ).FailContract ∧
      (coreIface Θ).Functional := by
  have hs : (coreIface Θ).Sound := fun c r st o w st' ⟨res, h, _⟩ =>
    let ⟨hk, he, _⟩ := kout_ok h.1 h.2.2.1
    ⟨⟨hk, h.2.1⟩, he, id⟩
  have h2 : (coreIface Θ).IF02 m := fun c r st o hl he _ ho =>
    ⟨_, ⟨effS st.S c r o, effV st.S c st.V r o, st.L⟩, _,
      ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 _).2 rfl, rfl, rfl, rfl⟩, rfl⟩
  refine ⟨hs, (coreIface Θ).if01_of hs h2, h2, fun hinh c r st hl => ?_,
    ⟨fun _ _ _ _ h => h.elim, fun _ _ _ h => h.2.2.elim⟩, ?_⟩
  · have hatom : ∀ {l : Nat} {a : Nat} {ord : MemOrder}, ReadSharedPre Θ.ks st.S c a l ord →
        ∃ v, LeafDom Θ m l v := fun h => hinh _ (readShared_not_ordinary h)
    cases r with
    | readV a p =>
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
    | _ => exact ⟨.none, rfl, trivial⟩
  · rintro c r st o w w' ⟨S₁, V₁, L₁⟩ ⟨S₂, V₂, L₂⟩ ⟨res, h, rfl⟩ ⟨res', h', rfl⟩
    obtain ⟨-, -, e₁⟩ := kout_ok h.1 h.2.2.1
    obtain ⟨-, -, e₂⟩ := kout_ok h'.1 h'.2.2.1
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
    EncapsulatedTrace Θ.pm Θ.ks Θ.L st.kern (labels st.S c r o) st'.kern := by
  obtain ⟨S', V', L'⟩ := st'
  obtain ⟨S, V, reg, ar⟩ := st
  obtain ⟨hsh, hc, hk, -, rfl, -⟩ := h
  obtain ⟨-, -, he⟩ := kout_ok (st := ⟨S, V, reg, ar⟩) hsh hk
  simp only at he hk
  have henc := hc.1 o hsh
  have one : ∀ lbl, labels S c r o = [lbl] → LStep Θ.ks Θ.L lbl (S, reg, ar) (S', reg, ar) →
      EncapsulatedTrace Θ.pm Θ.ks Θ.L (S, reg, ar) (labels S c r o) (S', reg, ar) := by
    intro lbl hl hst
    have := henc lbl (by simp [hl])
    rw [hl]
    simp only [Shared.kern, ← he] at this
    exact .cons this hst .nil
  show EncapsulatedTrace Θ.pm Θ.ks Θ.L (S, reg, ar) (labels S c r o) (S', reg, ar)
  cases r with
  | value τ v => cases hk; exact .nil
  | pure f args => cases hk; exact .nil
  | readV a p => exact one _ rfl (.kernel hk)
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
  | bootDerive src rg m => exact one _ rfl (.kernel hk)
  | bootEnter ps ls => exact one _ rfl (.kernel hk)
  | bootExit => exact one _ rfl (.kernel hk)

end Ern.ControlFlow
