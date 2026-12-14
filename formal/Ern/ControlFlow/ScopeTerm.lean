import Ern.ControlFlow.ScopeExec

/-!
# Mandatory termination at value-ending boundaries

The abstract termination contract of B2.3.2 of the control flow design text (Design Note 001
§2.3): an interface whose successful step also requires that the request end no value that still
carries an undischarged obligation, and whose class `reject` receives the requests the underlying
interface accepts but that would end such a value. The contract defines no type property; it only
says at which boundaries the check applies.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {I : OpInterface}

/-- A termination contract on an interface (B2.3.2, `EndAdmissible_T`; Design Note 001 §2.3):
`obl st p`, the place `p` carries an undischarged obligation in `st`; `ends r c st p`, the request
`r` of the context `c`, from `st`, ends the value of the place `p`. -/
structure TermContract (I : OpInterface) where
  obl : I.State → Nat → Prop
  ends : I.Req → Nat → I.State → Nat → Prop

/-- The request `r` of `c` from `st` ends no value that carries an undischarged obligation
(B2.3.2: a live mandatory-termination obligation does not disappear by an implicit end). -/
def EndOK (T : TermContract I) (r : I.Req) (c : Nat) (st : I.State) : Prop :=
  ∀ p, T.ends r c st p → ¬ T.obl st p

/-- **The partition of the classes under the contract** (B2.3.2; B1.2.4). The successful step
requires `EndOK` in addition; the requests with a successful step in `I` and without `EndOK` are
of class `reject`; `fail` and "not enabled" are those of `I`. Under a decidable `EndOK`, the four
classes form a partition. -/
theorem termClasses (I : OpInterface) (T : TermContract I)
    [∀ r c st, Decidable (EndOK T r c st)] (r : I.Req) (c : Nat) (o : I.Obs r) (st : I.State) :
    ExactlyOne4 (∃ st', I.step r c o st st' ∧ EndOK T r c st) (I.fail r c o st)
      (I.reject r c o st ∨ ((∃ st', I.step r c o st st') ∧ ¬ EndOK T r c st))
      (I.notEnabled r c o st) := by
  rcases I.classes r c o st with ⟨hs, hf, hr, hn⟩ | ⟨hs, hf, hr, hn⟩ | ⟨hs, hf, hr, hn⟩ |
    ⟨hs, hf, hr, hn⟩
  · obtain ⟨st', hst⟩ := hs
    by_cases hE : EndOK T r c st
    · exact .inl ⟨⟨st', hst, hE⟩, hf, fun h => h.elim hr fun h => h.2 hE, hn⟩
    · exact .inr (.inr (.inl ⟨fun ⟨_, _, h⟩ => hE h, hf, .inr ⟨⟨st', hst⟩, hE⟩, hn⟩))
  · exact .inr (.inl ⟨fun ⟨st', h, _⟩ => hs ⟨st', h⟩, hf, fun h => h.elim hr fun h => hs h.1, hn⟩)
  · exact .inr (.inr (.inl ⟨fun ⟨st', h, _⟩ => hs ⟨st', h⟩, hf, .inl hr, hn⟩))
  · exact .inr (.inr (.inr ⟨fun ⟨st', h, _⟩ => hs ⟨st', h⟩, hf, fun h => h.elim hr fun h => hs h.1,
      hn⟩))

/-- **The interface under a termination contract** (B2.3.2; Design Note 001 §2.3): the interface
`I` whose successful step also requires `EndOK`, and whose class `reject` also contains the
requests that have a successful step in `I` without `EndOK`. The classes `fail` and "not enabled"
are those of `I`. -/
abbrev termInterface (I : OpInterface) (T : TermContract I)
    [∀ r c st, Decidable (EndOK T r c st)] : OpInterface where
  State := I.State
  Req := I.Req
  Obs := I.Obs
  step r c o st st' := I.step r c o st st' ∧ EndOK T r c st
  fail := I.fail
  reject r c o st := I.reject r c o st ∨ ((∃ st', I.step r c o st st') ∧ ¬ EndOK T r c st)
  notEnabled := I.notEnabled
  kind := I.kind
  exitReq := I.exitReq
  finishReq := I.finishReq
  newCtx := I.newCtx
  obsVal := I.obsVal
  classes := termClasses I T
  exit_kind := I.exit_kind
  finish_kind := I.finish_kind

section Term

variable (T : TermContract I) [∀ r c st, Decidable (EndOK T r c st)]

/-- **The contract keeps the further conditions** (B2.3.2; B1.1.5, B1.2.5): if `I` is `Regular`,
so is `termInterface I T`. -/
theorem termInterface_regular (h : I.Regular) : (termInterface I T).Regular where
  obsInhabited := h.obsInhabited
  notEnabled_obs := h.notEnabled_obs
  exit_noFail := h.exit_noFail
  finish_noFail := h.finish_noFail

/-- The scope operations of `I` on `termInterface I T` (B2.8.1): the same terminal requests and
the same roots. -/
abbrev termOps (S : ScopeOps I) : ScopeOps (termInterface I T) where
  freeReq := S.freeReq
  newRoot := S.newRoot

/-- **No end of an obligated value, one step** (B2.3.2; Design Note 001 §2.3): an operation step
of the structured machine on `termInterface I T`, of the request `r` by `c` from `cfg`, satisfies
`EndOK T r c cfg.st`. -/
theorem sstep_endOK {S : ScopeOps (termInterface I T)} {cfg cfg' : SConfig (termInterface I T)}
    {c : Nat} {r : I.Req} {o : I.Obs r} {w : Nat} (h : SStep S cfg (.op c r o w) cfg') :
    EndOK T r c cfg.st := by
  cases h with
  | op _ _ _ hstep _ hcfg => exact hstep.2

/-- Every operation step of a trace satisfies `EndOK` in the state it is taken from (B2.3.2): the
trace stores the configuration after each step, the state before it is the previous one. -/
def OpsEndOK : SConfig (termInterface I T) → List (StepLabel (termInterface I T) ×
    SConfig (termInterface I T)) → Prop
  | _, [] => True
  | cfg, (l, cfg₁) :: tr =>
    (∀ c r o w, l = .op c r o w → EndOK T r c cfg.st) ∧ OpsEndOK cfg₁ tr

/-- **No end of an obligated value** (B2.3.2; Design Note 001 §2.3). In every execution of the
structured machine on `termInterface I T`, every operation step of a request `r` by a context `c`
from a state `st` satisfies `EndOK T r c st`. The statement validates the representation of the
contract; it neither proves its instantiation by a type system nor the soundness of an analysis. -/
theorem srun_endOK {S : ScopeOps (termInterface I T)} :
    ∀ {cfg cfg' : SConfig (termInterface I T)}
      {tr : List (StepLabel (termInterface I T) × SConfig (termInterface I T))},
      SRun S cfg tr cfg' → OpsEndOK T cfg tr
  | _, _, _, .nil => trivial
  | _, _, _, .cons hs hr => ⟨fun _ _ _ _ hl => by subst hl; exact sstep_endOK T hs, srun_endOK hr⟩

/-- An executor of `I`, guarded by `EndOK`, is an executor of `termInterface I T`. -/
def termIExec (X : IExec I) : IExec (termInterface I T) where
  step? r c o st := if EndOK T r c st then X.step? r c o st else none
  fail? := X.fail?
  step?_sound {r c o st st'} h := by
    simp only at h
    split at h
    · exact ⟨X.step?_sound h, ‹_›⟩
    · cases h
  fail?_sound := X.fail?_sound

/-- A request that has a successful step in `I` and no `EndOK` is of class `reject` in
`termInterface I T` (B2.3.2). -/
theorem term_reject {X : IExec I} {r : I.Req} {c : Nat} {o : I.Obs r} {st st' : I.State}
    (h : X.step? r c o st = some st') (hE : ¬ EndOK T r c st) :
    (termInterface I T).reject r c o st :=
  .inr ⟨⟨st', X.step?_sound h⟩, hE⟩

end Term

/-! ## The contract on the reference instance -/

section Ref

variable {ks : KShared} {L : MutexLayout}

/-- The places whose value a request of the context `c` ends from `st`, on the reference instance
(B2.3.2; Spec 1 §69, §70, §73): for `endUse q`, the places `p` with `partOf` of `p` in `q` or
`OwnedIn` of `q` to `p`; for `free u`, the places of `FreedPlace`; for `exit`, the places that die
with the exiting frame (§73.3, the places usable before the exit and not after it, owned storage
included); none for the other requests. -/
def carrierEnds : RefReq → Nat → RefState → Nat → Prop
  | .kernel (.endUse q), c, st, p => partOf (st.1.view c).P p q ∨ OwnedIn (st.1.view c).P q p
  | .kernel (.free u _), c, st, p => FreedPlace (st.1.view c).P u p
  | .kernel .exit, c, st, p =>
    (st.1.view c).Usable p ∧ ¬ ({ st.1.view c with F := (st.1.view c).F.tail } : S3).Usable p
  | _, _, _, _ => False

/-- Decidability of `carrierEnds`. -/
instance (r : RefReq) (c : Nat) (st : RefState) (p : Nat) : Decidable (carrierEnds r c st p) := by
  unfold carrierEnds; split <;> infer_instance

/-- **The witness contract on the reference instance** (B2.3.2; Design Note 001 §2.3): a place
carries an obligation when it holds an active authority of `carriers`; the ended places are those
of `carrierEnds`. -/
def carrierT (carriers : List Nat) : TermContract (refInterface ks L) where
  obl st p := ∃ x ∈ carriers, OptP (st.1.A[x]?) (fun y => y.active = true ∧ y.holder = .place p)
    False
  ends := carrierEnds

/-- Decidability of the obligation of the witness contract (B2.3.2). -/
instance (carriers : List Nat) (st : RefState) (p : Nat) :
    Decidable ((carrierT (ks := ks) (L := L) carriers).obl st p) :=
  inferInstanceAs (Decidable (∃ x ∈ carriers,
    OptP (st.1.A[x]?) (fun y => y.active = true ∧ y.holder = .place p) False))

/-- An authority held by a place whose value the request ends is inactive (B2.3.2). -/
def CarrierHeldOK (r : RefReq) (c : Nat) (st : RefState) (y : Authority) : Prop :=
  match y.holder with
  | .place p => carrierEnds r c st p → y.active = false
  | .frame _ => True

/-- Decidability of `CarrierHeldOK`. -/
instance (r : RefReq) (c : Nat) (st : RefState) (y : Authority) :
    Decidable (CarrierHeldOK r c st y) := by
  unfold CarrierHeldOK; split <;> infer_instance

/-- `EndOK` of the witness contract, read over the carriers (B2.3.2): no active carrier is held
by a place whose value the request ends. -/
def CarrierOK (carriers : List Nat) (r : RefReq) (c : Nat) (st : RefState) : Prop :=
  ∀ x ∈ carriers, OptP (st.1.A[x]?) (CarrierHeldOK r c st) True

/-- Decidability of `CarrierOK`. -/
instance (carriers : List Nat) (r : RefReq) (c : Nat) (st : RefState) :
    Decidable (CarrierOK carriers r c st) := by
  unfold CarrierOK; infer_instance

/-- `EndOK` of the witness contract is `CarrierOK` (B2.3.2). -/
theorem endOK_carrier_iff {carriers : List Nat} {r : RefReq} {c : Nat} {st : RefState} :
    EndOK (carrierT (ks := ks) (L := L) carriers) r c st ↔ CarrierOK carriers r c st := by
  constructor
  · intro h x hx
    unfold OptP
    split
    · rename_i y hy
      unfold CarrierHeldOK
      split
      · rename_i p hp
        intro he
        cases ha : y.active with
        | false => rfl
        | true => exact (h p he ⟨x, hx, by rw [hy]; exact ⟨ha, hp⟩⟩).elim
      · trivial
    · trivial
  · intro h p he ⟨x, hx, ho⟩
    have hc := h x hx
    unfold OptP at ho hc
    split at ho
    · rename_i y hy
      rw [hy] at hc
      have hc' : CarrierHeldOK r c st y := hc
      unfold CarrierHeldOK at hc'
      rw [ho.2] at hc'
      rw [hc' he] at ho
      cases ho.1
    · exact ho

/-- Decidability of `EndOK` of the witness contract (B2.3.2). -/
instance (carriers : List Nat) (r : RefReq) (c : Nat) (st : RefState) :
    Decidable (EndOK (carrierT (ks := ks) (L := L) carriers) r c st) :=
  decidable_of_iff _ endOK_carrier_iff.symm

end Ref

end Ern.ControlFlow
