import Ern.ControlFlow.Content
import Ern.ConcurrencyModel.WitnessBase

/-!
# Control flow corpus: shared contracts and step function (test module)

* concrete external contracts `wΘ` for the witnesses of the control flow modules (B1.1.6, B8.7): each
  parameter of `Contracts` receives an instance, so the premises of the witnesses are realizable. They
  are test contracts, not the contracts of the language;
* a decidable form of the legality of a request for these contracts and empty registries (`Check`);
* a decidable form of the content invariant (`contentInv_of_check`);
* the step function `advance`, on the observation given by the witness, which is proved to be a
  transition of the machine whenever its request is ready (`advance_step`). It draws no result and
  no bound limits it: a witness applies it a fixed number of times.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## Contracts -/

/-- An availability predicate of the providers (S1 §48, `K.Satisfiable`). -/
abbrev Sat := Nat → LocalShape → S3 → Prop

/-- The kernel contract with the availability `sat`: the leaves `at4` are `SharedMutable` and
`Atomic(4, 4)`, the others are ordinary (S1 §48; S2 C35). -/
abbrev capK (at4 : List Nat) (sat : Sat) : KShared :=
  { testKS at4 (fun l => if l ∈ at4 then some (.atomic 4 4) else none) (fun _ => none) with
    Satisfiable := sat }

/-- The kernel contract that satisfies every O14. -/
abbrev wK (at4 : List Nat) : KShared := capK at4 fun _ _ _ => True

section
variable (at4 : List Nat) (sat : Sat)

instance : DecidablePred (capK at4 sat).toK.SharedMutable := fun l => inferInstanceAs (Decidable (l ∈ at4))
instance : DecidablePred (capK at4 sat).toK.Pinned := fun _ => inferInstanceAs (Decidable False)
instance : DecidablePred (capK at4 sat).toK.ExternalDone := fun _ => inferInstanceAs (Decidable True)
instance : DecidablePred (capK at4 sat).toK.Deallocable := fun _ => inferInstanceAs (Decidable True)
instance : ∀ p a, Decidable ((capK at4 sat).toK.FreeCompat p a) :=
  fun _ _ => inferInstanceAs (Decidable True)

end

/-- The pure operations of the witnesses (B1.4.6): the pair of two scalars, the test of a scalar for zero, the
projection of a designation on the part at the distance `i`, the projection on the element of an index
in a sequence of `n` elements placed after their root, and the test that an index is below `n`. -/
inductive WOp where
  | pair
  | isZero
  | field (i : Nat)
  | at (n : Nat)
  | below (n : Nat)
deriving DecidableEq, Repr

/-- The local types of the witnesses (B1.1.4): a scalar tuple of a given length, or a designation. -/
abbrev WTy := Option Nat

/-- The admissibility of a local value (B1.1.4). -/
def wLocalOK : WTy → LVal → Prop
  | some n, .data vs => vs.length = n
  | none, .desig _ _ => True
  | _, _ => False

instance (τ : WTy) (v : LVal) : Decidable (wLocalOK τ v) := by
  unfold wLocalOK; split <;> infer_instance

/-- The domain of the pure operations (B1.4.6). -/
def wPureDom : WOp → List LVal → Prop
  | .pair, [.data [_], .data [_]] => True
  | .isZero, [.data [_]] | .below _, [.data [_]] | .field _, [.desig _ _] => True
  | .at n, [.desig _ _, .data [i]] => i < n
  | _, _ => False

instance (f : WOp) (vs : List LVal) : Decidable (wPureDom f vs) := by
  unfold wPureDom; split <;> infer_instance

/-- The result of the pure operations on their domain. -/
def wPureFn : WOp → List LVal → LVal
  | .pair, [.data [a], .data [b]] => .data [a, b]
  | .isZero, [.data [a]] => .data [if a = 0 then 1 else 0]
  | .below n, [.data [a]] => .data [if a < n then 1 else 0]
  | .field i, [.desig a p] => .desig a (p + i)
  | .at _, [.desig a p, .data [i]] => .desig a (p + 1 + i)
  | _, _ => .data []

/-- The contracts of the witnesses, with the availability `sat` of the providers and the termination contract
`ends`, which admits every end unless a witness declares one (B2.3.2). The valid values of a leaf are the numbers below 100, its raw
decoding admits every number (B1.4.6–8: the two are kept apart); a modification adds its operand
modulo 100; the comparison is equality, strong or weak; no protocol of a Synchronized leaf is
named; the passive representation of the authority `a` is `50 + a % 50`, a valid value for every `a`; the leaves
have one type (B3.9.1); a declared dependency is taken as real (S1 §64.2). -/
abbrev capΘ (at4 : List Nat) (sat : Sat)
    (ends : EndPoint → EndPart → Boundary → Prop := endByPlace fun _ => True) : Contracts where
  ks := capK at4 sat
  L := mutexLayout
  pm := fun _ _ _ _ _ _ => false
  LTy := WTy
  LocalOK := wLocalOK
  PureOp := WOp
  pureDom := wPureDom
  pureFn := wPureFn
  pureTy f := match f with
    | .pair => some 2
    | .isZero | .below _ => some 1
    | .field _ | .at _ => none
  Valid _ v := v < 100
  RawOK _ _ := True
  ModOp := Unit
  modDom _ vs := ∃ n, vs = [.data [n]]
  modFn _ vs v := match vs with
    | [.data [n]] => (v + n) % 100
    | _ => v
  modRes _ _ v _ := .data [v]
  CmpOp := Bool
  cmpDom _ _ := True
  Match _ _ e v := e = v
  Strong q := q = true
  Protocol _ _ _ _ := False
  EndAdmissible := ends
  repr a := 50 + a % 50
  ty _ := 0
  ty_law _ _ _ _ := ⟨Iff.rfl, Iff.rfl⟩
  Depends _ _ _ _ := True

instance (ok : Nat → Prop) [DecidablePred ok] (e : EndPoint) (p : EndPart) (k : Boundary) :
    Decidable (endByPlace ok e p k) := by unfold endByPlace; split <;> infer_instance

/-- The contracts of the witnesses without a limit of capacity: every O14 is satisfied, so no request has a
declared failure (B1.2; B2.1.4). -/
abbrev wΘ (at4 : List Nat) : Contracts := capΘ at4 fun _ _ _ => True

theorem wΘ_dd (at4 : List Nat) {sat : Sat} : DDSound (capΘ at4 sat).ks.toK := fun _ _ h => h.elim

/-- Every leaf of these contracts has an admissible value (`IF-05`). -/
theorem wΘ_inhabited (at4 : List Nat) {sat : Sat} (m : Mach) : ObsInhabited (capΘ at4 sat) m :=
  fun _ _ => ⟨0, by cases m <;> simp [LeafDom]⟩

/-- The availability of the provider of an O14 under `sat` (S1 §71), the only declared failure of a represented
request (B1.3). -/
def Provided {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} (c : Nat) (d : Demand (capΘ at4 sat ends)) (S : SC) : Prop :=
  match d with
  | .alloc pr _ s => sat pr (s.at S.P.length) (S.view c)
  | _ => True

instance {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}
    [∀ p ls s, Decidable (sat p ls s)] (c : Nat)
    (d : Demand (capΘ at4 sat ends)) (S : SC) : Decidable (Provided c d S) := by
  unfold Provided; split <;> infer_instance

theorem Provided.not_fails {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {c : Nat} {d : Demand (capΘ at4 sat ends)}
    {st : Shared} (h : Provided c d st.S) : ¬ Fails c d st := by
  cases d with
  | alloc => exact fun hn => hn h
  | _ => exact id

/-! ## Encapsulation without library entries (B1.1.6; S2 C22) -/

/-- With empty registries, the requirements of S2 C22 on the represented operations follow from their
kernel preconditions: no `guarded` authority nor controller exists. -/
theorem encap_empty {Θ : Contracts} {c : Nat} {r : Demand Θ} {st : Shared} (hL : st.L = ⟨[], []⟩)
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
  intro o _ lbl hl
  refine ⟨?_, ctl _ _, ?_⟩
  · cases r <;> cases o <;> simp only [labels, List.mem_singleton, List.not_mem_nil, List.mem_map] at hl
    all_goals first
      | exact hl.elim
      | (subst hl; first | trivial | (intro e he; cases he))
      | (obtain ⟨_, -, rfl⟩ := hl; trivial)
  · cases r with
    | value | pure => simp [labels] at hl
    | readV a p => simp only [labels, List.mem_singleton] at hl; subst hl; exact free hk.exercisable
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
    | bootEnter ps ls => simp only [labels, List.mem_singleton] at hl; subst hl; trivial
    | bootExit => simp only [labels, List.mem_singleton] at hl; subst hl; trivial

/-! ## The rejection of O9 on an `Uninit` leaf -/

/-- Every condition of the legality of `readV a p` holds but the initialization of its leaves (S1 §66.1),
on which the presence of a content depends (B1.1.5): the first discriminator of the rejection is
`Init`. -/
structure OnlyInitFails {Θ : Contracts} (c a p : Nat) (st : Shared) : Prop where
  usable : ∀ l ∈ region st.S p, LeafOfUsable (st.S.view c) l
  exercisable : (st.S.view c).ExercisableAt a .observe
  effectivePresent : ∀ l ∈ region st.S p, effective (st.S.view c) a l ≠ none
  anchorsValid : ∀ l ∈ region st.S p, DepsValid (st.S.view c) l
  encap : Encap c (.readV a p : Demand Θ) st
  place : st.S.flat.Usable p
  protocol : ProtocolOK (Θ := Θ) st c a (region st.S p)
  exclusive : ExclusiveOK (Θ := Θ) st.S c a (region st.S p)
  uninit : ∃ l ∈ region st.S p, st.S.I l = .uninit

theorem OnlyInitFails.illegal {Θ : Contracts} {c a p : Nat} {st : Shared}
    (h : OnlyInitFails (Θ := Θ) c a p st) : ¬ Legal c (.readV a p : Demand Θ) st := by
  intro hl
  obtain ⟨l, hm, hu⟩ := h.uninit
  have hi : st.S.I l = .init := hl.1.init l hm
  rw [hu] at hi; cases hi

/-! ## A decidable legality check -/

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- A decidable condition for the legality of a request under `capΘ` (B1.1.6), for the forms used by the
witnesses. The C37 and C39 forms are checked in the terms of S2 C37 and C39. -/
def Check (c : Nat) (r : Demand (capΘ at4 sat ends)) (S : SC) (V : Content) : Prop :=
  match r with
  | .value τ v => wLocalOK τ v
  | .pure f args => wPureDom f args ∧ wLocalOK ((capΘ at4 sat ends).pureTy f) (wPureFn f args)
  | .readV a p => Read3Pre (S.view c) a (region S p) ∧ S.flat.Usable p ∧
      ExclusiveOK (Θ := capΘ at4 sat ends) S c a (region S p) ∧
      ∀ l ∈ region S p, Ordinary (capΘ at4 sat ends) l → OptP (V l) (fun v => v < 100) False
  | .write a p vs => Write3Pre (S.view c) a (region S p) ∧ S.flat.Usable p ∧
      vs.length = (region S p).length ∧ (∀ v ∈ vs, v < 100) ∧
      HeldCompat (capΘ at4 sat ends) S (region S p) vs
  | .endV p => EndUsePre (capΘ at4 sat ends).ks.toK (S.view c) p
  | .observe a p ord => S.flat.Usable p ∧
      OptP (unitOf (region S p)) (fun l => Read3Pre (S.view c) a [l] ∧ l ∈ at4 ∧ LoadOrderOK ord) False
  | .store a p ord vs => WriteSharedPre (capΘ at4 sat ends).ks.toK (S.view c) a (region S p) ∧
      WriteDisciplineOK (capΘ at4 sat ends).ks (region S p) ord .store ∧ S.flat.Usable p ∧
      vs.length = (region S p).length ∧ (∀ v ∈ vs, v < 100) ∧
      HeldCompat (capΘ at4 sat ends) S (region S p) vs
  | .rmw a p ord _ args => WriteSharedPre (capΘ at4 sat ends).ks.toK (S.view c) a (region S p) ∧
      S.flat.Usable p ∧ RMWOrderOK ord ∧ (match args with | [.data [_]] => True | _ => False) ∧
      OptP (unitOf (region S p)) (fun l => region S p = [l] ∧ l ∈ at4 ∧ (S.view c).I l = .init) False
  | .cas a p sc fl _ _ n => CasOrdersOK sc fl ∧ S.flat.Usable p ∧ n < 100 ∧
      OptP (unitOf (region S p)) (fun l => Read3Pre (S.view c) a [l] ∧ l ∈ at4 ∧ LoadOrderOK fl) False
  | .join d => JoinLegal S c d
  | .derive a p m => DerivePre (S.view c) a (region S p) m ∧ S.flat.Usable p
  | .release a => ReleasePre (S.view c) a
  | .split a p rs => SplitPre (capΘ at4 sat ends).ks.toK (S.view c) a (splitRegions S rs) ∧ S.flat.Usable p ∧
      ∀ r ∈ rs, ∀ q ∈ r, S.flat.Usable q
  | .transfer _ src _ dst => TransferPreC (capΘ at4 sat ends).ks.toK S c src dst ∧
      HXfer (capΘ at4 sat ends) S.P src dst
  | .depend _ q x => DependPreC S c q x
  | .install x _ p => StorePreC S c x p ∧ (Ordinary (capΘ at4 sat ends) p → 50 + x % 50 < 100)
  | .pin _ p => PinPre (S.view c) p
  | .unpin _ p o => UnpinPre (capΘ at4 sat ends).ks.toK (S.view c) o ∧
      OptP (S.pins[o]?) (fun ob => ob.place = p) False
  | .alloc pr ow s => AllocStatic (capΘ at4 sat ends).ks.toK (S.view c) pr ow (s.at S.P.length)
  | .free p a => FreePre (capΘ at4 sat ends).ks.toK (S.view c) p a
  | .bootDerive src rg m => DerivePre (S.view c) src rg m
  | .bootEnter ps ls => EnterPreC S c ps ls
  | .bootExit => ExitPreC (capΘ at4 sat ends).ks.toK S c

instance (args : List LVal) :
    Decidable (match args with | [.data [_]] => True | _ => False) := by split <;> infer_instance

instance (S : SC) (c a : Nat) (ls : List Nat) : Decidable (ExclusiveOK (Θ := capΘ at4 sat ends) S c a ls) := by
  unfold ExclusiveOK; infer_instance

instance (c : Nat) (r : Demand (capΘ at4 sat ends)) (S : SC) (V : Content) : Decidable (Check c r S V) := by
  unfold Check ExclusiveOK HeldCompat; split <;> infer_instance

/-- A decidable condition for the admissibility of an observation under `capΘ` (B1.4.6–8), for the same
forms; an ordinary read is checked on regions of ordinary leaves. -/
def AdmCheck (m : Mach) (r : Demand (capΘ at4 sat ends)) (S : SC) (V : Content) (o : Obs) : Prop :=
  match r, o with
  | .readV _ p, .content vs => vs.length = (region S p).length ∧
      ∀ l ∈ region S p, Ordinary (capΘ at4 sat ends) l ∧ assoc (region S p) vs l = V l
  | .cas _ _ _ _ q e _, .cas v b => (m = .typed → v < 100) ∧ (b = true → e = v) ∧
      (q = true → e = v → b = true)
  | .observe _ _ _, .val v | .rmw _ _ _ _ _, .val v => m = .typed → v < 100
  | .readV _ _, _ | .cas _ _ _ _ _ _ _, _ | .observe _ _ _, _ | .rmw _ _ _ _ _, _ => False
  | _, o => o = .none

instance (m : Mach) (r : Demand (capΘ at4 sat ends)) (S : SC) (V : Content) (o : Obs) :
    Decidable (AdmCheck m r S V o) := by
  unfold AdmCheck; split <;> infer_instance

theorem adm_of_check {m : Mach} {r : Demand (capΘ at4 sat ends)} {st : Shared} {o : Obs}
    (h : AdmCheck m r st.S st.V o) : Adm m r st o := by
  cases r with
  | readV a p =>
    cases o with
    | content vs => exact ⟨h.1, fun l hl => ⟨fun _ => (h.2 l hl).2, fun hn => absurd (h.2 l hl).1 hn⟩⟩
    | _ => exact h.elim
  | cas a p sc fl q e n =>
    cases o with
    | cas v b =>
      refine ⟨trivial, fun l _ => ?_, h.2⟩
      cases m with
      | raw => trivial
      | typed => exact h.1 rfl
    | _ => exact h.elim
  | observe | rmw =>
    cases o with
    | val v =>
      refine ⟨trivial, fun l _ => ?_⟩
      cases m with
      | raw => trivial
      | typed => exact h rfl
    | _ => exact h.elim
  | _ => cases h; exact ⟨rfl, trivial⟩

instance {Θ : Contracts} (d : Demand Θ) (st : Shared) : Decidable (Enabled d st) := by
  unfold Enabled; split <;> infer_instance

theorem assoc_mem {ls vs : List Nat} {l v : Nat} (h : assoc ls vs l = some v) : v ∈ vs := by
  induction ls generalizing vs with
  | nil => cases vs <;> cases h
  | cons x ls ih =>
    cases vs with
    | nil => cases h
    | cons w vs =>
      simp only [assoc] at h
      split at h
      · cases h; exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih h)

/-- No leaf of these contracts is Synchronized. -/
theorem no_protocol {st : Shared} {c a : Nat} {ls : List Nat} :
    ProtocolOK (Θ := capΘ at4 sat ends) st c a ls := by
  intro l _ h
  exfalso
  have : (if l ∈ at4 then some (Discipline.atomic 4 4) else none) = some .synchronized := h
  split at this <;> cases this

/-- The same conditions under `capΘ`, with empty registries, in decidable form. -/
theorem onlyInit_of_check {c a p : Nat} {st : Shared} (hL : st.L = ⟨[], []⟩)
    (h : (∀ l ∈ region st.S p, LeafOfUsable (st.S.view c) l ∧ effective (st.S.view c) a l ≠ none ∧
      DepsValid (st.S.view c) l) ∧ (st.S.view c).ExercisableAt a .observe ∧ st.S.flat.Usable p ∧
      ExclusiveOK (Θ := capΘ at4 sat ends) st.S c a (region st.S p) ∧ ∃ l ∈ region st.S p, st.S.I l = .uninit) :
    OnlyInitFails (Θ := capΘ at4 sat ends) c a p st := by
  obtain ⟨hl, hx, hp, ha, hu⟩ := h
  refine ⟨fun l h => (hl l h).1, hx, fun l h => (hl l h).2.1, fun l h => (hl l h).2.2, ?_, hp,
    no_protocol, ha, hu⟩
  obtain ⟨S, V, L⟩ := st
  simp only at hL; subst hL
  intro o _ lbl hm
  simp only [labels, List.mem_singleton] at hm; subst hm
  have hng : ∀ e ∈ ([] : SyncReg), ¬ e.Live S := by simp
  have ctl : ControllerRestriction (capΘ at4 sat ends).pm (capΘ at4 sat ends).L (S, [], [])
      (.kernel c (.read a (region S p))) (S, [], []) := fun _ hi => by simp at hi
  exact ⟨trivial, ctl, exerFree_of_exercisable hng hx⟩

/-- The discipline of the leaves `at4` (S2 C35). -/
theorem disc4 {l : Nat} (h : l ∈ at4) :
    (capΘ at4 sat ends).ks.SharedDiscipline l = some (.atomic 4 4) := by
  show (if l ∈ at4 then _ else _) = _
  simp [h]

/-- The termination contract at the ends of a request (B2.3.2, B3.7.3), the only condition that `Check` leaves
out. -/
def EndsMet (c : Nat) (r : Demand (capΘ at4 sat ends)) (st : Shared) : Prop :=
  match r with
  | .endV p => ∀ q ∈ List.range st.S.P.length, ends ⟨c, st⟩ (partAt st q) (.endV p) ∨ ¬ Ended st.S c r q
  | .free p _ => ∀ q ∈ List.range st.S.P.length, ends ⟨c, st⟩ (partAt st q) (.free p) ∨ ¬ Ended st.S c r q
  | .bootExit => ∀ q ∈ List.range st.S.P.length, ends ⟨c, st⟩ (partAt st q) .exit ∨ ¬ Ended st.S c r q
  | .release a => ends ⟨c, st⟩ (carrier st a) (.release a)
  | _ => True

instance [∀ e p k, Decidable (ends e p k)] (c : Nat) (r : Demand (capΘ at4 sat ends)) (st : Shared) :
    Decidable (EndsMet c r st) := by
  unfold EndsMet Ended; split <;> infer_instance

/-- `Check` and `EndsMet` imply legality when the registries are empty. -/
theorem legal_of_checks {c : Nat} {r : Demand (capΘ at4 sat ends)} {st : Shared} (hL : st.L = ⟨[], []⟩)
    (h : Check c r st.S st.V) (hd : EndsMet c r st) : Legal c r st := by
  have mk : KPre c r st → (KPre c r st → Contract c r st) → Legal c r st := fun a b => ⟨a, b a⟩
  cases r with
  | value τ v => exact mk trivial fun hk => ⟨encap_empty hL hk, h⟩
  | pure f args => exact mk trivial fun hk => ⟨encap_empty hL hk, h⟩
  | readV a p => exact mk h.1 fun hk => ⟨encap_empty hL hk, h.2.1, no_protocol, h.2.2.1, h.2.2.2⟩
  | write a p vs =>
    exact mk h.1 fun hk => ⟨encap_empty hL hk, h.2.1, no_protocol, h.2.2.1,
      fun l _ v hv => h.2.2.2.1 v (assoc_mem hv), h.2.2.2.2⟩
  | endV p => exact mk h fun hk => ⟨encap_empty hL hk, fun q hq he => (hd q hq).resolve_right (· he)⟩
  | cas a p sc fl q e n =>
    obtain ⟨ho, hu, hn, hr⟩ := h
    refine mk ⟨ho, ?_⟩ fun hk => ⟨encap_empty hL hk, hu, trivial, fun _ _ => hn⟩
    cases he : unitOf (region st.S p) with
    | none => simp [he, OptP] at hr
    | some l =>
      simp only [he, OptP] at hr ⊢
      have hd := disc4 (sat := sat) (ends := ends) hr.2.1
      refine ⟨hr.1, hr.2.1, ⟨4, 4, hd⟩, ?_, hr.2.2⟩
      rintro ⟨al, h'⟩; rw [hd] at h'; cases h'
  | observe a p ord =>
    obtain ⟨hu, hr⟩ := h
    refine mk ?_ fun hk => ⟨encap_empty hL hk, hu⟩
    simp only [KPre]
    cases he : unitOf (region st.S p) with
    | none => simp [he, OptP] at hr
    | some l =>
      simp only [he, OptP] at hr ⊢
      have hd := disc4 (sat := sat) (ends := ends) hr.2.1
      refine ⟨hr.1, hr.2.1, ⟨4, 4, hd⟩, ?_, hr.2.2⟩
      rintro ⟨al, h'⟩; rw [hd] at h'; cases h'
  | store a p ord vs =>
    exact mk ⟨h.1, h.2.1, fun hn => absurd rfl hn⟩ fun hk => ⟨encap_empty hL hk, h.2.2.1, no_protocol,
      h.2.2.2.1, fun l _ v hv => h.2.2.2.2.1 v (assoc_mem hv), h.2.2.2.2.2⟩
  | rmw a p ord f args =>
    obtain ⟨hw, hu, ho, ha, hr⟩ := h
    cases he : unitOf (region st.S p) with
    | none => simp [he, OptP] at hr
    | some l =>
      simp only [he, OptP] at hr
      obtain ⟨hreg, hl, hi⟩ := hr
      refine mk (fun v => ⟨hw, ⟨l, 4, 4, hreg, disc4 (ends := ends) hl, by decide, ho⟩,
        fun _ l' hl' => ?_⟩) fun hk => ⟨encap_empty hL hk, hu, ?_⟩
      · rw [hreg, List.mem_singleton] at hl'; subst hl'; exact hi
      · split at ha
        · exact ⟨⟨_, rfl⟩, fun _ _ v _ => Nat.mod_lt _ (by decide)⟩
        · exact ha.elim
  | join d => exact mk h fun hk => ⟨encap_empty hL hk, trivial⟩
  | derive a p m => exact mk h.1 fun hk => ⟨encap_empty hL hk, h.2⟩
  | release a => exact mk h fun hk => ⟨encap_empty hL hk, hd⟩
  | split a p rs => exact mk h.1 fun hk => ⟨encap_empty hL hk, h.2⟩
  | transfer a src a' dst =>
    exact mk h.1 fun hk => ⟨encap_empty hL hk, h.2, no_protocol, no_protocol⟩
  | depend a q x => exact mk h fun hk => ⟨encap_empty hL hk, trivial⟩
  | install x a p => exact mk h.1 fun hk => ⟨encap_empty hL hk, no_protocol, h.2⟩
  | pin a p => exact mk h fun hk => ⟨encap_empty hL hk, trivial⟩
  | unpin a p t => exact mk h.1 fun hk => ⟨encap_empty hL hk, h.2⟩
  | alloc pr ow s => exact mk h fun hk => ⟨encap_empty hL hk, trivial⟩
  | free p a => exact mk h fun hk => ⟨encap_empty hL hk, fun q hq he => (hd q hq).resolve_right (· he)⟩
  | bootDerive src rg m => exact mk h fun hk => ⟨encap_empty hL hk, trivial⟩
  | bootEnter ps ls => exact mk h fun hk => ⟨encap_empty hL hk, trivial⟩
  | bootExit => exact mk h fun hk => ⟨encap_empty hL hk, fun q hq he => (hd q hq).resolve_right (· he)⟩

/-- `Check` alone, under the contract that admits every end. -/
theorem legal_of_check {c : Nat} {r : Demand (capΘ at4 sat)} {st : Shared} (hL : st.L = ⟨[], []⟩)
    (h : Check c r st.S st.V) : Legal c r st := by
  refine legal_of_checks hL h ?_
  cases r with
  | endV | free | bootExit => exact fun _ _ => .inl trivial
  | release a => simp only [EndsMet, endByPlace]
  | _ => trivial

/-! ## The content invariant -/

/-- The content invariant (B1.1.5) from checks on the existing places and authorities. -/
theorem contentInv_of_check {Θ : Contracts} {st : Shared} (hk : KInvCA st.S)
    (hV : ∀ l, st.S.P.length ≤ l → st.V l = none)
    (h1 : ∀ l ∈ List.range st.S.P.length, st.V l ≠ none ↔ ContentLeaf Θ st.S l)
    (h2 : ∀ a ∈ List.range st.S.A.length, ∀ q ∈ List.range st.S.P.length, HeldBy st.S a q →
      isLeaf st.S.P q ∧ (ContentLeaf Θ st.S q → st.V q = some (Θ.repr a)) ∧
        (∀ l ∈ footprint st.S.P q, st.S.I l = .init) ∧
        ∀ b ∈ List.range st.S.A.length, HeldBy st.S b q → a = b) : ContentInv Θ st := by
  have hw : WF3 st.S.flat := hk.1.1.2
  have hb : ∀ {a q}, HeldBy st.S a q → a ∈ List.range st.S.A.length ∧ q ∈ List.range st.S.P.length := by
    rintro a q ⟨y, hy, ya, -, hh⟩
    have := hw.holders a y hy ya
    rw [hh] at this
    exact ⟨List.mem_range.2 (lt_of_getElem? hy), List.mem_range.2 this.lt⟩
  refine ⟨hk, fun a q h => (h2 a (hb h).1 q (hb h).2 h).1, fun l => ?_, fun a l h hl => ?_,
    fun a b q h h' => ?_, fun a q h => ?_⟩
  · by_cases hl : st.S.P.length ≤ l
    · rw [hV l hl]
      exact ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 hl)⟩
    · exact h1 l (List.mem_range.2 (Nat.lt_of_not_le hl))
  · exact (h2 a (hb h).1 l (hb h).2 h).2.1 hl
  · exact (h2 a (hb h).1 q (hb h).2 h).2.2.2 b (hb h').1 h'
  · exact (h2 a (hb h).1 q (hb h).2 h).2.2.1

/-! ## The step function of the witnesses -/

/-- An extension of the witnesses with a decidable sufficient condition for its transitions without
observation and the function that gives their result (B1.7, last row). -/
class Adapter (at4 : List Nat) (X : Type) (sat : Sat := fun _ _ _ => True)
    (ends : EndPoint → EndPart → Boundary → Prop := endByPlace fun _ => True) where
  ext : Ext (capΘ at4 sat ends) X
  chk : Nat → X → List LVal → Shared → Prop
  dec : ∀ c x args st, Decidable (chk c x args st)
  out : Nat → X → List LVal → Shared → Out (capΘ at4 sat ends) X
  sound : ∀ {m c x args st}, chk c x args st → ext.Adm m c x args st .none ∧
    ext.Succ c x args st .none (out c x args st)

instance {X : Type} [A : Adapter at4 X sat ends] (c : Nat) (x : X) (args : List LVal) (st : Shared) :
    Decidable (A.chk c x args st) := A.dec c x args st

/-- The plans of the represented forms alone need no extension (B1.7). -/
instance : Adapter at4 Empty sat ends where
  ext := Ext.empty _
  chk _ x := x.elim
  dec _ x := x.elim
  out _ x := x.elim
  sound {_ _ x} := x.elim

variable {X : Type} [A : Adapter at4 X sat ends]

/-- One transition of context `c` for the observation `o` (B1.1.7–9). -/
def advance (P : Program (capΘ at4 sat ends) X) (c : Nat) (o : Obs) (σ : Config (Ctl (capΘ at4 sat ends) X)) :
    Act (capΘ at4 sat ends) X × Config (Ctl (capΘ at4 sat ends) X) :=
  match σ.Q c with
  | none => (.tau c, σ)
  | some q => match tauStep q with
    | some q' => (.tau c, σ.next c ⟨some q', none⟩ σ.st)
    | none => match request P q with
      | some (.core d) => (.op c (.core d) o (labels σ.st.S c d o) none, σ.next c
          ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect c d o σ.st))
      | some (.ext x args) =>
        let out := A.out c x args σ.st
        (.op c (.ext x args) .none out.lbls (out.fresh.map Prod.fst), σ.next c
          ⟨if out.retire then none else some (resume P q out.w), out.fresh⟩ out.st)
      | none => if c = 0 ∧ q.phase = .returned then
            (.complete, σ.next 0 ⟨some { q with phase := .completed }, none⟩ σ.st)
          else (.tau c, σ)

/-- The next transition of `c` is a local one, the record of completion, or a request that is legal,
enabled and has the admissible observation `o`. -/
def Ready (P : Program (capΘ at4 sat ends) X) (m : Mach) (c : Nat) (o : Obs)
    (σ : Config (Ctl (capΘ at4 sat ends) X)) : Prop :=
  match σ.Q c with
  | none => False
  | some q => match tauStep q with
    | some _ => True
    | none => match request P q with
      | some (.core d) => σ.st.L.reg.isEmpty = true ∧ σ.st.L.ar.isEmpty = true ∧
          (Check c d σ.st.S σ.st.V ∧ EndsMet c d σ.st) ∧ Enabled d σ.st ∧ AdmCheck m d σ.st.S σ.st.V o ∧
            Provided c d σ.st.S
      | some (.ext x args) => o = .none ∧ A.chk c x args σ.st
      | none => c = 0 ∧ q.phase = .returned

instance [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] (P : Program (capΘ at4 sat ends) X) (m : Mach) (c : Nat) (o : Obs)
    (σ : Config (Ctl (capΘ at4 sat ends) X)) : Decidable (Ready P m c o σ) := by
  unfold Ready; split
  · infer_instance
  · split
    · infer_instance
    · split <;> infer_instance

/-- `advance` is a transition of the machine. -/
theorem advance_step {P : Program (capΘ at4 sat ends) X} {m : Mach} {c : Nat}
    {o : Obs} {σ : Config (Ctl (capΘ at4 sat ends) X)} (h : Ready P m c o σ) :
    Step P A.ext m σ (advance P c o σ).1 (.running (advance P c o σ).2) := by
  unfold Ready at h
  cases hq : σ.Q c with
  | none => simp [hq] at h
  | some q =>
    simp only [hq] at h
    cases ht : tauStep q with
    | some q' =>
      have : advance P c o σ = (.tau c, σ.next c ⟨some q', none⟩ σ.st) := by
        simp [advance, hq, ht]
      rw [this]; exact .tau hq ht
    | none =>
      simp only [ht] at h
      split at h
      · rename_i d hr
        obtain ⟨h1, h2, hc, he, ho, hp⟩ := h
        have hL : σ.st.L = ⟨[], []⟩ := by
          rw [show σ.st.L = ⟨σ.st.L.reg, σ.st.L.ar⟩ from rfl, List.isEmpty_iff.1 h1,
            List.isEmpty_iff.1 h2]
        have : advance P c o σ = (.op c (.core d) o (labels σ.st.S c d o) none, σ.next c
            ⟨some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2), none⟩ (effect c d o σ.st)) := by
          simp [advance, hq, ht, hr]
        rw [this]; exact step_core hq hr (legal_of_checks hL hc.1 hc.2) he hp.not_fails (adm_of_check ho)
      · rename_i x args hr
        obtain ⟨rfl, hc⟩ := h
        obtain ⟨ha, hs⟩ := A.sound (m := m) hc
        have : advance P c .none σ = (.op c (.ext x args) .none (A.out c x args σ.st).lbls
            ((A.out c x args σ.st).fresh.map Prod.fst), σ.next c
              ⟨if (A.out c x args σ.st).retire then none else some (resume P q (A.out c x args σ.st).w),
                (A.out c x args σ.st).fresh⟩ (A.out c x args σ.st).st) := by
          simp [advance, hq, ht, hr]
        rw [this]; exact .op (out := A.out c x args σ.st) hq hr ha hs
      · rename_i hr
        obtain ⟨rfl, hp⟩ := h
        have : advance P 0 o σ = (.complete, σ.next 0 ⟨some { q with phase := .completed }, none⟩
            σ.st) := by simp [advance, hq, ht, hr, hp]
        rw [this]; exact .complete hq hp

/-- The configurations of a schedule: each entry gives the acting context and its observation. -/
def after (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) :
    List (Nat × Obs) → Config (Ctl (capΘ at4 sat ends) X)
  | [] => σ
  | t :: ts => after P (advance P t.1 t.2 σ).2 ts

/-- The history of a schedule. -/
def trace (P : Program (capΘ at4 sat ends) X) (σ : Config (Ctl (capΘ at4 sat ends) X)) :
    List (Nat × Obs) → List (Config (Ctl (capΘ at4 sat ends) X) × Act (capΘ at4 sat ends) X)
  | [] => []
  | t :: ts => (σ, (advance P t.1 t.2 σ).1) :: trace P (advance P t.1 t.2 σ).2 ts

/-- Every transition of a schedule is ready when it is taken. -/
def Runs (P : Program (capΘ at4 sat ends) X) (m : Mach) (σ : Config (Ctl (capΘ at4 sat ends) X)) :
    List (Nat × Obs) → Prop
  | [] => True
  | t :: ts => Ready P m t.1 t.2 σ ∧ Runs P m (advance P t.1 t.2 σ).2 ts

instance instDecidableRuns [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]
    (P : Program (capΘ at4 sat ends) X) (m : Mach) :
    (σ : Config (Ctl (capΘ at4 sat ends) X)) → (ts : List (Nat × Obs)) → Decidable (Runs P m σ ts)
  | _, [] => isTrue trivial
  | σ, t :: ts =>
    haveI := instDecidableRuns P m (advance P t.1 t.2 σ).2 ts
    inferInstanceAs (Decidable (Ready P m t.1 t.2 σ ∧ _))

/-- A schedule whose transitions are ready is a finite prefix of an execution. -/
theorem runs_run {P : Program (capΘ at4 sat ends) X} {m : Mach} :
    ∀ {ts : List (Nat × Obs)} {σ : Config (Ctl (capΘ at4 sat ends) X)}, Runs P m σ ts →
      Run (Step P A.ext m) (.running σ) (trace P σ ts) (.running (after P σ ts))
  | [], _, _ => .nil _
  | _ :: _, _, h => .cons (advance_step h.1) (runs_run h.2)

/-- A schedule of context `c` alone, of at most `n` transitions: its local steps, with the observations `os`
given in turn to its operations. It only proposes a schedule, which `Runs` checks: reaching the bound
`n` ends the proposal and claims nothing (DESIGN, "Representation"). -/
def solo (P : Program (capΘ at4 sat ends) X) (c : Nat) :
    Nat → Config (Ctl (capΘ at4 sat ends) X) → List Obs → List (Nat × Obs)
  | 0, _, _ => []
  | n + 1, σ, os => match (σ.Q c).bind tauStep, os with
    | some _, _ => (c, .none) :: solo P c n (advance P c .none σ).2 os
    | none, o :: os => (c, o) :: solo P c n (advance P c o σ).2 os
    | none, [] => []

end

end Ern.Corpus.ControlFlow
