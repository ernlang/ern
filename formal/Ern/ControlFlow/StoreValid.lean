import Ern.ControlFlow.StoreRead

/-!
# Evaluation model: validity of the contents of the logical store, abstract decoding

Exploratory formalization of the design text of the evaluation model, sections B1.4.1.4, B1.4.3
and B1.4.5. The design text is not normative; the frozen specifications prevail.

* `EReq.ValidWrites`, `XferTyped` (Spec 1 §16.4, §63; B1.4.3, B1.4.5): two named premises, the
  formation of the contents a request writes outside an ordinary write, and the typing of the
  leaves that a transfer puts in correspondence.
* `step_vvalid` (Spec 1 §16.4; B1.4.3, B1.4.5): a step keeps the validity of the contents, except
  through a residual content.
* `read_ok_of_valid` (Spec 1 §66.3): under the domain invariant and the validity of the contents,
  the read contract of the fragment rejects no read that the reference machine accepts.
* `read_step_same`, `write_step_store`, `transfer_source_moved` (Spec 1 §63, §66, §67; B1.4.5):
  copy and transfer on the logical store.
* `decContracts` (Spec 1 §15.4, §84, §86; B1.4.1.4, B1.4.5): the read contracts with an abstract
  decoding relation; `domContracts` is one of them.

No module present before this one is changed.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## Two named premises (Spec 1 §16.4, §63) -/

/-- Named premise of formation (Spec 1 §16.4; B1.4.3): the contents that a request writes outside
an ordinary write are valid values of the declared type of their leaf, `Atomic` or not: the
operands of a `writeShared`, inherited or of kind `store`; the image of a valid value by the
function of an RMW; the replacement of a compare-and-exchange. It is a function of the request and
of the contract of values alone. An ordinary write is not listed: its contents are constrained by
its type contract (Spec 1 §67.3). -/
def EReq.ValidWrites (K : TyContract) : EReq → Prop
  | .kernel (.writeShared _ ls) w => ∀ l ∈ ls, K.Valid (K.tyOf l) (w l)
  | .store _ region _ w => ∀ l ∈ region, K.Valid (K.tyOf l) (w l)
  | .rmw _ l _ f => ∀ v, K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v)
  | .cas _ l _ _ _ rep => K.Valid (K.tyOf l) rep
  | _ => True

/-- Under the write contract of the fragment and the premise `EReq.ValidWrites`, every content
that a successful step writes is a valid value of the declared type of its leaf (Spec 1 §16.4,
§67.3; B1.4.3). -/
theorem written_valid_all {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K) D r c o st st') (hv : r.ValidWrites K)
    (l w : Nat) (hw : r.written o l = some w) : K.Valid (K.tyOf l) w := by
  cases r with
  | kernel op wv =>
    cases op with
    | write a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
        exact hw ▸ h.1.1 l hl
      · simp [EReq.written, hl] at hw
    | writeShared a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
        exact hw ▸ hv l hl
      · simp [EReq.written, hl] at hw
    | _ => simp [EReq.written] at hw
  | store a region ord wv =>
    by_cases hl : l ∈ region
    · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
      exact hw ▸ hv l hl
    · simp [EReq.written, hl] at hw
  | rmw a l' ord f =>
    by_cases hl : l = l'
    · subst hl
      simp only [EReq.written, ↓reduceIte, Option.some.injEq] at hw
      exact hw ▸ hv o.1 o.2
    · simp [EReq.written, hl] at hw
  | cas a l' su fa e rep =>
    by_cases hl : l = l' ∧ o.1.2 = true
    · simp only [EReq.written, hl, and_self, ↓reduceIte, Option.some.injEq] at hw
      exact hw ▸ hl.1 ▸ hv
    · simp [EReq.written, hl] at hw
  | _ => simp [EReq.written] at hw

/-- Named premise of the transfers (Spec 1 §63; C5; B1.4.5): the leaves that a `transfer` or a
`spawn` by value puts in correspondence have the same class, `Atomic` or not, and the same
declared type. The request `transfer` has no observation and the reference machine does not
require it (`witness_atomic_transfer`). -/
def XferTyped (ks : KShared) (K : TyContract) : EReq → RefState → RefState → Prop
  | .kernel (.transfer src dst) _, s, _ =>
    ∀ l' ∈ footprint s.1.P src, ∀ l, corr s.1.P src dst l' = some l →
      (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l
  | .spawnVal _ _ vs, _, s' =>
    ∀ v ∈ vs, ∀ l' ∈ footprint s'.1.P v.1, ∀ l, corr s'.1.P v.1 v.2 l' = some l →
      (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l
  | _, _, _ => True

/-- The source leaf that the deferred effect gives to a destination leaf is in correspondence
with it (Spec 1 §63; C5). -/
theorem xferSource_typed {r : EReq} {s s' : RefState} {l l' : Nat} (hx : XferTyped ks K r s s')
    (h : xferSource r s s' l = some l') :
    (AtomicLeaf ks l' ↔ AtomicLeaf ks l) ∧ K.tyOf l' = K.tyOf l := by
  cases r with
  | kernel op w =>
    cases op with
    | transfer src dst =>
      have h' : (footprint s.1.P src).find?
          (fun l' => decide (corr s.1.P src dst l' = some l)) = some l' := h
      have hc := List.find?_some h'
      exact hx l' (List.mem_of_find?_eq_some h') l (of_decide_eq_true hc)
    | _ => cases h
  | spawnVal ps ls vs =>
    obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some h
    have hc := List.find?_some hf
    exact hx v hv l' (List.mem_of_find?_eq_some hf) l (of_decide_eq_true hc)
  | _ => cases h

/-! ## Validity of the contents (Spec 1 §16.4; B1.4.3, B1.4.5) -/

/-- **Spec 1 §16.4; B1.4.3, B1.4.5**: a successful step of the enriched instance, with the
deferred effect and the type contracts of the fragment, keeps the validity of the contents of the
logical store, under the premises `EReq.ValidWrites` and `XferTyped`, when every residual content
that the step makes enter is valid. The last hypothesis holds in particular for a step after
which no leaf that held a stored authority is in the domain; it fails for the `release` of
`witness_residual_read`. Fragment: every request. -/
theorem step_vvalid {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K) (storeD ks resid) r c o st st')
    (hw : r.ValidWrites K) (hx : XferTyped ks K r st.1 st'.1)
    (hres : ∀ l a, StoredAccess st.1.1 l → VDom ks st'.1.1 l → storedName st.1.1 l = some a →
      K.Valid (K.tyOf l) (resid a l))
    (hv : VValid K st.2) : VValid K st'.2 := by
  intro l v hl
  rw [h.2.2] at hl
  unfold updateV at hl
  cases hr : r.Deferred with
  | true =>
    simp only [hr, ↓reduceIte] at hl
    unfold storeD at hl
    split at hl
    · rename_i hd'
      split at hl
      · exact hv l v hl
      · split at hl
        · rename_i hs
          cases hn : storedName st.1.1 l with
          | none => rw [hn] at hl; cases hl
          | some a =>
            rw [hn] at hl
            cases hl
            exact hres l a hs.1 hd' hn
        · cases hxs : xferSource r st.1 st'.1 l with
          | none => rw [hxs] at hl; cases hl
          | some l' =>
            rw [hxs] at hl
            rw [← (xferSource_typed hx hxs).2]
            exact hv l' v hl
    · cases hl
  | false =>
    simp only [hr, Bool.false_eq_true, ↓reduceIte] at hl
    cases hwr : r.written o l with
    | none => rw [hwr] at hl; exact hv l v hl
    | some w' =>
      rw [hwr] at hl
      simp only at hl
      split at hl
      · exact hv l v hl
      · cases hl
        exact written_valid_all h hw l _ hwr

/-! ## The read contract under the invariants (Spec 1 §66.3; B1.4.3) -/

/-- Under the domain invariant and the validity of the contents, the read contract of the
fragment holds for every region (Spec 1 §15.4, §66.3). -/
theorem domContracts_read_of_valid {s : RefState} {V : VStore} (hv : VInv ks s.1 V)
    (hval : VValid K V) (c a : Nat) (ls : List Nat) : (domContracts ks K).readOK s V c a ls :=
  domContracts_read_iff.2 fun l _ hd => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((hv l).2 hd)
    exact ⟨x, hx, hval l x hx⟩

/-- **Spec 1 §66.3; B1.4.3**: under the domain invariant and the validity of the contents, the
read contract of the fragment rejects no read that the reference machine accepts: a read whose
preconditions `Read3Pre` hold on the view of its context has a successful step, for every
observation. Outside the validity of the contents the contract is an effective guard
(`witness_residual_read`). Fragment: every deferred effect. -/
theorem read_ok_of_valid {st : EState} {c a : Nat} {ls : List Nat} (w : KWritten (.read a ls))
    (o : EObs ks K (.kernel (.read a ls) w)) (hv : VInv ks st.1.1 st.2) (hval : VValid K st.2)
    (hp : Read3Pre (st.1.1.view c) a ls) :
    ∃ st', EvalStep ks L K (domContracts ks K) D (.kernel (.read a ls) w) c o st st' := by
  obtain ⟨⟨s, reg, ar⟩, V⟩ := st
  exact evalStep_exists_iff.2
    ⟨domContracts_read_of_valid hv hval c a ls, _, .kernel ⟨_, .ok hp, rfl⟩⟩

/-! ## Copy and transfer (Spec 1 §63, §66, §67; B1.4.5) -/

/-- **Spec 1 §66; B1.4.5**: a successful ordinary read changes neither the logical store, nor the
authorities and their holders, nor the initialization states, nor the domain. Fragment: every
type contracts, every deferred effect. -/
theorem read_step_same {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : EObs ks K (.kernel (.read a ls) w)} {st st' : EState}
    (h : EvalStep ks L K T D (.kernel (.read a ls) w) c o st st') :
    st'.2 = st.2 ∧ st'.1.1.A = st.1.1.A ∧ st'.1.1.I = st.1.1.I ∧
    ∀ l, VDom ks st'.1.1 l ↔ VDom ks st.1.1 l := by
  have hk : opStepC ks.toK (.read a ls) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
  have hkeep := read_keeps hk
  refine ⟨h.2.2.trans (updateV_of_not_written rfl fun _ => rfl), ?_, hkeep.init, hkeep.vdom⟩
  obtain ⟨t, hR, e⟩ := viewStep_ok hk
  have hR' : Guarded (Read3Pre (st.1.1.view c) a ls) (st.1.1.view c) (.ok t) := hR
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 hR'
  rw [e]
  rfl

/-- **Spec 1 §67; B1.4.5**: a successful ordinary write, under the type contracts of the
fragment, changes no authority and no holder; every leaf of its region is `Init` and holds no
stored authority after it, and has the content written when it is not `Atomic`; the store is
unchanged outside the region. Writing a content read elsewhere, in particular the name of a
stored authority, duplicates no right. Fragment: every deferred effect. -/
theorem write_step_store {a c : Nat} {ls : List Nat} {w : Nat → Nat} {st st' : EState}
    (h : EvalStep ks L K (domContracts ks K) D (.kernel (.write a ls) w) c () st st') :
    st'.1.1.A = st.1.1.A ∧
    (∀ l ∈ ls, st'.1.1.I l = .init ∧ ¬ StoredAccess st'.1.1 l ∧
      (¬ AtomicLeaf ks l → st'.2 l = some (w l))) ∧
    ∀ l, l ∉ ls → st'.2 l = st.2 l := by
  have hk : opStepC ks.toK (.write a ls) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
  have e := (write_set hk).1
  have hA : st'.1.1.A = st.1.1.A := by rw [e]; rfl
  have hV : ∀ l, st'.2 l = match (if l ∈ ls then some (w l) else none : Option Nat) with
      | some x => if AtomicLeaf ks l then st.2 l else some x
      | none => st.2 l := fun l => congrFun h.2.2 l
  refine ⟨hA, fun l hm => ⟨?_, fun hs => h.1.2 l hm ((storedAccess_of_A hA l).1 hs),
    fun ha => ?_⟩, fun l hm => ?_⟩
  · rw [e]
    exact ite_eq_left hm
  · rw [hV l]
    simp only [hm, ↓reduceIte, ha]
  · rw [hV l]
    simp only [hm, ↓reduceIte]

/-- **Spec 1 §63**: after a successful `transfer`, a leaf of the source that is not a leaf of the
destination is `Moved`. -/
theorem transfer_source_moved {c src dst : Nat} {s s' : SC}
    (h : opStepC ks.toK (.transfer src dst) c s (.ok s')) {l : Nat}
    (hl : l ∈ footprint s.P src) (hd : l ∉ footprint s.P dst) : s'.I l = .moved := by
  have h' : Guarded (TransferPreC ks.toK s c src dst) (transferEffC s c src dst) (.ok s') := h
  obtain ⟨_, rfl⟩ := Guarded.ok_iff.1 h'
  show (if l ∈ footprint s.P dst then InitSt.init
    else if l ∈ footprint s.P src then InitSt.moved else s.I l) = InitSt.moved
  rw [ite_eq_right hd, ite_eq_left hl]

/-- B1.4.5: after a deferred step, a leaf outside the domain has no content. -/
theorem deferred_outside {resid : Nat → Nat → Nat} {r : EReq} {c : Nat} {o : EObs ks K r}
    {st st' : EState} (h : EvalStep ks L K T (storeD ks resid) r c o st st')
    (hr : r.Deferred = true) {l : Nat} (hl : ¬ VDom ks st'.1.1 l) : st'.2 l = none := by
  rw [h.2.2]
  unfold updateV
  simp only [hr, ↓reduceIte, storeD, hl]

/-- **Spec 1 §63; B1.4.5**: a successful `transfer` removes from the logical store every leaf of
its source that is not a leaf of its destination, and gives to a leaf that enters the domain
without having held a stored authority the content of its source leaf. Fragment: every type
contracts, every residual content. -/
theorem transfer_step_store {resid : Nat → Nat → Nat} {c src dst : Nat} {st st' : EState}
    (h : EvalStep ks L K T (storeD ks resid) (.kernel (.transfer src dst) ()) c () st st') :
    (∀ l ∈ footprint st.1.1.P src, l ∉ footprint st.1.1.P dst →
      st'.1.1.I l = .moved ∧ st'.2 l = none) ∧
    ∀ l, VDom ks st'.1.1 l → ¬ VDom ks st.1.1 l → ¬ StoredAccess st.1.1 l →
      st'.2 l = (xferSource (.kernel (.transfer src dst) ()) st.1 st'.1 l).bind st.2 := by
  have hk : opStepC ks.toK (.transfer src dst) c st.1.1 (.ok st'.1.1) := lstep_kernel h.2.1
  refine ⟨fun l hl hd => ?_, fun l hd' hd hs => ?_⟩
  · have hm := transfer_source_moved hk hl hd
    exact ⟨hm, deferred_outside h rfl fun hv => by rw [hv.2.2.1] at hm; cases hm⟩
  · rw [h.2.2]
    show storeD ks resid _ c st.1 st'.1 st.2 l = _
    simp only [storeD, hd', hd, hs, false_and, ↓reduceIte]

/-! ## Abstract decoding (Spec 1 §15.4, §84, §86; B1.4.1.4, B1.4.5) -/

/-- **The read contracts with an abstract decoding** (Spec 1 §15.4, §84, §86; B1.4.1.4, B1.4.5), a
family of `TypeContracts`. Parameters: `rty a l`, the type at which the access `a` reads the leaf
`l`; `Decode l τ x v`, a relation between a content `x` of the leaf `l` and a value `v` at the
type `τ`, of which no uniqueness is assumed; the decidability of the existence of a valid decoded
value. The read is permitted when every content of the domain it reads decodes, at the type
requested, into a valid value of that type. The write contract is that of `domContracts`. -/
def decContracts (ks : KShared) (K : TyContract) (rty : Nat → Nat → K.Ty)
    (Decode : Nat → K.Ty → Nat → Nat → Prop)
    (dec : ∀ l τ x, Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)) : TypeContracts where
  readOK st V _ a ls := ∀ l ∈ ls, VDom ks st.1 l →
    OptP (V l) (fun x => ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) False
  writeOK := (domContracts ks K).writeOK
  readDec _ _ _ _ _ := haveI := dec; inferInstance
  writeDec := (domContracts ks K).writeDec

variable {rty : Nat → Nat → K.Ty} {Decode : Nat → K.Ty → Nat → Nat → Prop}
  {dec : ∀ l τ x, Decidable (∃ v, Decode l τ x v ∧ K.Valid τ v)}

/-- The read contract of `decContracts`, as the existence of a content that decodes. -/
theorem decContracts_read_iff {st : RefState} {V : VStore} {c a : Nat} {ls : List Nat} :
    (decContracts ks K rty Decode dec).readOK st V c a ls ↔
      ∀ l ∈ ls, VDom ks st.1 l →
        ∃ x, V l = some x ∧ ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v := by
  refine forall_congr' fun l => forall_congr' fun _ => forall_congr' fun _ => ?_
  cases h : V l with
  | none => exact ⟨fun h' => False.elim h', fun ⟨_, e, _⟩ => by cases e⟩
  | some x => exact ⟨fun h' => ⟨x, rfl, h'⟩, fun ⟨_, e, h'⟩ => Option.some.inj e ▸ h'⟩

/-- The decidability of the decoding by equality. -/
def declDec (K : TyContract) (l : Nat) (τ : K.Ty) (x : Nat) :
    Decidable (∃ v, (fun (_ : Nat) (_ : K.Ty) (x v : Nat) => x = v) l τ x v ∧ K.Valid τ v) :=
  decidable_of_iff (K.Valid τ x) ⟨fun h => ⟨x, rfl, h⟩, fun ⟨_, e, h⟩ => e ▸ h⟩

/-- **Spec 1 §15.4; B1.4.5**: the type contracts of the fragment are the contracts with decoding
in which the type requested is the declared type of the leaf and the decoding is the equality:
the two permit the same requests. -/
theorem decContracts_declared (r : EReq) (c : Nat) (st : RefState) (V : VStore) :
    (decContracts ks K (fun _ l => K.tyOf l) (fun _ _ x v => x = v) (declDec K)).Permits r c st V ↔
      (domContracts ks K).Permits r c st V := by
  cases r with
  | kernel op w =>
    cases op with
    | read a ls =>
      show (decContracts ks K _ _ _).readOK st V c a ls ↔ (domContracts ks K).readOK st V c a ls
      rw [decContracts_read_iff, domContracts_read_iff]
      refine forall_congr' fun l => forall_congr' fun _ => forall_congr' fun _ => ?_
      exact ⟨fun ⟨x, hx, _, e, hv⟩ => ⟨x, hx, e ▸ hv⟩, fun ⟨x, hx, hv⟩ => ⟨x, hx, x, rfl, hv⟩⟩
    | _ => exact Iff.rfl
  | _ => exact Iff.rfl

/-- **Spec 1 §15.4, §84; B1.4.5**: for every contract with decoding, the component that a
successful ordinary read returns for a leaf of the domain is a content of the logical store that
decodes, at the type the access requests, into a valid value of that type. The contract says
nothing of the component of a leaf that holds a stored authority, which is a name. Fragment:
every deferred effect. -/
theorem decoded_components {a c : Nat} {ls : List Nat} {w : KWritten (.read a ls)}
    {o : (l : Nat) → l ∈ ls → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }}
    {st st' : EState}
    (h : EvalStep ks L K (decContracts ks K rty Decode dec) D (.kernel (.read a ls) w) c o st st')
    (i : Nat) (hi : i < ls.length) (hd : VDom ks st.1.1 ls[i]) :
    ∃ x v, (readValsB ks K st.1.1 st.2 ls o)[i]? = some (some x) ∧ st.2 ls[i] = some x ∧
      Decode ls[i] (rty a ls[i]) x v ∧ K.Valid (rty a ls[i]) v := by
  obtain ⟨x, hx, v, hdv, hvv⟩ := decContracts_read_iff.1 h.1 _ (List.getElem_mem hi) hd
  refine ⟨x, v, ?_, hx, hdv, hvv⟩
  rw [readValsB_get _ _ _ _ _ hi, dite_eq_right hd.2.2.2.1, ite_eq_right hd.2.2.2.2, hx]

/-- **Spec 1 §15.4, §84, §86; B1.4.5**: the class of the read of one leaf of the domain under a
contract with decoding. If the content of the leaf decodes, at the type the access requests, into
a valid value, the read has a successful step whenever the preconditions `Read3Pre` hold;
otherwise it is of class `reject` and has no successful step. Fragment: every deferred effect,
every observation. -/
theorem dec_read_class {st : EState} {c a l x : Nat} (hd : VDom ks st.1.1 l)
    (hx : st.2 l = some x) (o : EObs ks K (.kernel (.read a [l]) ())) :
    ((∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) → Read3Pre (st.1.1.view c) a [l] →
      ∃ st', EvalStep ks L K (decContracts ks K rty Decode dec) D (.kernel (.read a [l]) ()) c o
        st st') ∧
    ((¬ ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) →
      (evalInterface ks L K (decContracts ks K rty Decode dec) D).reject
        (.kernel (.read a [l]) ()) c o st ∧
      ¬ ∃ st', EvalStep ks L K (decContracts ks K rty Decode dec) D (.kernel (.read a [l]) ()) c o
        st st') := by
  have key : (decContracts ks K rty Decode dec).readOK st.1 st.2 c a [l] ↔
      ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v := by
    rw [decContracts_read_iff]
    constructor
    · intro h
      obtain ⟨y, hy, hv⟩ := h l (List.mem_singleton_self l) hd
      rw [hx] at hy
      cases hy
      exact hv
    · intro hv l' hl' _
      cases List.mem_singleton.1 hl'
      exact ⟨x, hx, hv⟩
  refine ⟨fun hv hp => ?_, fun hno => ?_⟩
  · obtain ⟨⟨s, reg, ar⟩, V⟩ := st
    exact evalStep_exists_iff.2 ⟨key.2 hv, _, .kernel ⟨_, .ok hp, rfl⟩⟩
  · have hnp : ¬ (decContracts ks K rty Decode dec).Permits (.kernel (.read a [l]) ()) c st.1
        st.2 := fun hp => hno (key.1 hp)
    exact ⟨(contract_reject hnp).1, (contract_reject hnp).2.1⟩

/-- **Spec 1 §78, §86; B1.4.5**: along a run at every configuration of which leaf `l` is in the
domain and no step of which writes `l`, the content of `l` is the one it had; a read of `l`
after the run, through any access, is permitted by a contract with decoding exactly when that
content decodes, at the type the access requests, into a valid value. The steps of the run are
arbitrary otherwise: in particular the release of a view, a `reset` and an issue. Fragment: every
type contracts of the run, every residual content. -/
theorem reissued_read {resid : Nat → Nat → Nat}
    {P : RealParams (evalInterface ks L K T (storeD ks resid))}
    {R : ResultFn (evalInterface ks L K T (storeD ks resid))} {pol : TrapPolicy}
    {cfg cfg' : Config (evalInterface ks L K T (storeD ks resid))}
    {tr : List (StepLabel (evalInterface ks L K T (storeD ks resid)) ×
      Config (evalInterface ks L K T (storeD ks resid)))}
    (h : ERun P R pol cfg tr cfg') {l x : Nat} (hd : VDom ks cfg.st.1.1 l)
    (hds : ∀ y ∈ tr, VDom ks y.2.st.1.1 l)
    (hw : ∀ y ∈ tr, NotWritten (storeD ks resid) l y.1) (hd' : VDom ks cfg'.st.1.1 l)
    (hx : cfg.st.2 l = some x) (c a : Nat) :
    cfg'.st.2 l = some x ∧
    ((decContracts ks K rty Decode dec).readOK cfg'.st.1 cfg'.st.2 c a [l] ↔
      ∃ v, Decode l (rty a l) x v ∧ K.Valid (rty a l) v) := by
  have hx' : cfg'.st.2 l = some x := (erun_store_kept h hd hds hw).trans hx
  refine ⟨hx', ?_⟩
  rw [decContracts_read_iff]
  constructor
  · intro h
    obtain ⟨y, hy, hv⟩ := h l (List.mem_singleton_self l) hd'
    rw [hx'] at hy
    cases hy
    exact hv
  · intro hv l' hl' _
    cases List.mem_singleton.1 hl'
    exact ⟨x, hx', hv⟩

end Ern.ControlFlow
