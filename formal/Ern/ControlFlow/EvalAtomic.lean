import Ern.ControlFlow.EvalClasses

/-!
# Evaluation model: written values, RMW and compare-and-exchange

Exploratory formalization of the design text of the evaluation model, section B1.4.7, and of
B1.4.1.5 for the atomic modifications. The design text is not normative; the frozen
specifications prevail.

* `rmw_written`, `rmw_written_valid` (C39): the value an RMW writes is the image of the observation
  of the same step by its modification function.
* `cas_success`, `cas_success_step`, `cas_failure`, `cas_failure_step` (C39): the two branches of
  a compare-and-exchange and their projections.
* `step_not_fail` (C39): a successful step, in particular the failure branch of a
  compare-and-exchange, is of no other class.
* `shared_orders` (C40): the orders of a successful shared atomic step are in their rows.
* `regionObs_product` (B1.4.7): the observation domain of an ordinary region read is a product.
* `EReq.ValidOperands`, `written_valid` (B1.4.7): the values written in `Atomic` units are valid.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {ks : KShared} {L : MutexLayout} {K : TyContract} {T : TypeContracts} {D : DeferredV}

/-! ## RMW (C39; B1.4.7, B1.4.1.5) -/

/-- **C39; B1.4.7**: the value an RMW writes is the image, by the modification function of the
request, of the value its step observes: it writes its leaf, and no other. The function is total,
and the written value is not obtained from another read. Fragment: every RMW request, every
observation. -/
theorem rmw_written (a l : Nat) (ord : MemOrder) (f : Nat → Nat)
    (v : EObs ks K (.rmw a l ord f)) :
    (EReq.rmw a l ord f).written v l = some (f v.1) ∧
      ∀ l', l' ≠ l → (EReq.rmw a l ord f).written v l' = none :=
  ⟨by simp [EReq.written], fun l' hl => by simp [EReq.written, hl]⟩

/-- **C39; B1.4.7**: when the modification function of an RMW keeps the valid values of the type of
its leaf, the value the RMW writes is valid for that type: the observed value is valid by its
domain. The hypothesis on the function is explicit. -/
theorem rmw_written_valid (a l : Nat) (ord : MemOrder) (f : Nat → Nat)
    (hf : ∀ v, K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v))
    (v : EObs ks K (.rmw a l ord f)) :
    ∃ w, (EReq.rmw a l ord f).written v l = some w ∧ K.Valid (K.tyOf l) w :=
  ⟨f v.1, (rmw_written a l ord f v).1, hf v.1 v.2⟩

/-! ## Compare-and-exchange (C39; B1.4.7) -/

/-- **C39; B1.4.7**: on the success branch of a compare-and-exchange, the observed value matches
the expected one, the label of the step is the success branch with the observed value, and the
step writes the replacement in the leaf. Fragment: every compare-and-exchange request. -/
theorem cas_success (c a l : Nat) (su fa : MemOrder) (e rep : Nat)
    (o : EObs ks K (.cas a l su fa e rep)) (hb : o.1.2 = true) :
    K.Match (K.tyOf l) o.1.1 e ∧
    eLabel (.cas a l su fa e rep) c o = .cas c a l su fa (.success o.1.1) ∧
    (EReq.cas a l su fa e rep).written o l = some rep :=
  ⟨o.2.2.1 hb, by simp [eLabel, EReq.toRef, EReq.toRefObs, refLabel, hb],
    by simp [EReq.written, hb]⟩

/-- **C39**: the success branch of a compare-and-exchange projects onto a modification: the
transition of the reference machine for the RMW of the leaf with the success order, which is a
successful step of Spec 1 §68 (`writeSharedC_ok_kernel`). -/
theorem cas_success_step {c a l v : Nat} {su fa : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l su fa (.success v)) st st') :
    LStep ks L (.writeShared c a [l] (some su) (.rmw v)) st st' := by
  cases h with
  | cas h =>
    rcases h with ⟨-, e⟩ | ⟨-, h⟩
    · cases e
    · exact .writeShared h

/-- **C39; B1.4.7**: on the failure branch of a compare-and-exchange, the label of the step is the
failure branch with the observed value, and the step writes no leaf. Fragment: every
compare-and-exchange request. -/
theorem cas_failure (c a l : Nat) (su fa : MemOrder) (e rep : Nat)
    (o : EObs ks K (.cas a l su fa e rep)) (hb : o.1.2 = false) :
    eLabel (.cas a l su fa e rep) c o = .cas c a l su fa (.failure o.1.1) ∧
    ∀ l', (EReq.cas a l su fa e rep).written o l' = none :=
  ⟨by simp [eLabel, EReq.toRef, EReq.toRefObs, refLabel, hb],
    fun l' => by simp [EReq.written, hb]⟩

/-- **C39**: the failure branch of a compare-and-exchange projects onto the `readShared`
observation of the leaf with the failure order (C37), without a modification. -/
theorem cas_failure_step {c a l v : Nat} {su fa : MemOrder} {st st' : RefState}
    (h : LStep ks L (.cas c a l su fa (.failure v)) st st') :
    LStep ks L (.readShared c a l fa v) st st' := by
  cases h with
  | cas h =>
    rcases h with ⟨-, e⟩ | ⟨-, h⟩
    · cases e
    · have e := readShared_ok_eq h
      subst e
      exact .readShared h

/-- **C39; B1.4.1.5**: a request that has a successful step is of no other class: in particular a
compare-and-exchange whose comparison fails is a successful step of the evaluation, neither a
`fail`, nor a `reject`, nor a wait. Fragment: the enriched instance, every request. -/
theorem step_not_fail {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K T D r c o st st') :
    ¬ (evalInterface ks L K T D).fail r c o st ∧ ¬ (evalInterface ks L K T D).reject r c o st ∧
      ¬ (evalInterface ks L K T D).notEnabled r c o st :=
  exactlyOne_first (evalClasses ks L K T D r c o st) ⟨st', h⟩

/-! ## Orders (C40) -/

/-- **C40**: the orders of a successful shared atomic step are in their rows: a `readShared` has
a load order; a concurrent `writeShared` of kind `store` satisfies the table of C35–C40 for its
region and its annotation; an RMW has an RMW order; a compare-and-exchange has a success order in
the RMW row and a failure order in its row. These conditions read the request only, not the
observation. Fragment: the four requests with an annotation. -/
theorem shared_orders {c : Nat} {st st' : RefState} :
    (∀ a l ord (o : EObs ks K (.readShared a l ord)),
      LStep ks L (eLabel (.readShared a l ord) c o) st st' → LoadOrderOK ord) ∧
    (∀ a region ord w (o : EObs ks K (.store a region ord w)),
      LStep ks L (eLabel (.store a region ord w) c o) st st' →
        WriteDisciplineOK ks region ord .store) ∧
    (∀ a l ord f (o : EObs ks K (.rmw a l ord f)),
      LStep ks L (eLabel (.rmw a l ord f) c o) st st' → RMWOrderOK ord) ∧
    (∀ a l su fa e rep (o : EObs ks K (.cas a l su fa e rep)),
      LStep ks L (eLabel (.cas a l su fa e rep) c o) st st' → CasOrdersOK su fa) := by
  refine ⟨fun a l ord o h => ?_, fun a region ord w o h => ?_, fun a l ord f o h => ?_,
    fun a l su fa e rep o h => ?_⟩
  · have h' : LStep ks L (.readShared c a l ord o.1) st st' := h
    cases h' with
    | readShared h' => exact (Guarded.ok_iff.1 h').1.order
  · have h' : LStep ks L (.writeShared c a region ord .store) st st' := h
    cases h' with
    | writeShared h' => exact (Guarded.ok_iff.1 h').1.discipline
  · have h' : LStep ks L (.writeShared c a [l] (some ord) (.rmw o.1)) st st' := h
    cases h' with
    | writeShared h' =>
      obtain ⟨_, _, _, _, _, _, ho⟩ := (Guarded.ok_iff.1 h').1.discipline
      exact ho
  · have h' : LStep ks L (.cas c a l su fa ((EReq.cas a l su fa e rep).toRefObs o)) st st' := h
    cases h' with
    | cas h' =>
      rcases h' with ⟨-, e⟩ | ⟨ho, -⟩
      · cases e
      · exact ho

/-! ## The observation of an ordinary region read (B1.4.7) -/

/-- **B1.4.7**: the observation domain of an ordinary read of a region is a product: every family
of valid values, one for each `Atomic` unit, is the family of components of an observation. The
components are independent: there is no global snapshot. Fragment: every ordinary read. -/
theorem regionObs_product (a : Nat) (ls : List Nat) (w : KWritten (.read a ls))
    (g : (l : Nat) → AtomicLeaf ks l → { v : Nat // K.Valid (K.tyOf l) v }) :
    ∃ o : EObs ks K (.kernel (.read a ls) w), ∀ l hl ha, o l hl ha = g l ha :=
  ⟨fun l _ ha => g l ha, fun _ _ _ => rfl⟩

/-! ## Valid written values (B1.4.7) -/

/-- The operands of a request are valid for the `Atomic` units it writes (B1.4.7): the values of a
`writeShared`, inherited or of kind `store`; the replacement of a compare-and-exchange; and the
modification function of an RMW keeps the valid values. An ordinary write is not listed: its
written values are constrained by its type contract (Spec 1 §67.3). -/
def EReq.ValidOperands (ks : KShared) (K : TyContract) : EReq → Prop
  | .kernel (.writeShared _ ls) w => ∀ l ∈ ls, AtomicLeaf ks l → K.Valid (K.tyOf l) (w l)
  | .store _ region _ w => ∀ l ∈ region, AtomicLeaf ks l → K.Valid (K.tyOf l) (w l)
  | .rmw _ l _ f => ∀ v, K.Valid (K.tyOf l) v → K.Valid (K.tyOf l) (f v)
  | .cas _ l _ _ _ rep => K.Valid (K.tyOf l) rep
  | _ => True

/-- **B1.4.7**: every value that a successful step of the enriched instance writes in an `Atomic`
unit is a valid value of the type of the unit, under the type contracts of the fragment and the
validity of the operands of the request. For an ordinary write the validity comes from the type
contract (Spec 1 §67.3); for an RMW, from the observed value, valid by its domain. Fragment: the
contracts `fragContracts`, every request. -/
theorem written_valid {r : EReq} {c : Nat} {o : EObs ks K r} {st st' : EState}
    (h : EvalStep ks L K (fragContracts ks K) D r c o st st') (hv : r.ValidOperands ks K)
    (l w : Nat) (hw : r.written o l = some w) (ha : AtomicLeaf ks l) : K.Valid (K.tyOf l) w := by
  cases r with
  | kernel op wv =>
    cases op with
    | write a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
        exact hw ▸ h.1 l hl ha
      · simp [EReq.written, hl] at hw
    | writeShared a ls =>
      by_cases hl : l ∈ ls
      · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
        exact hw ▸ hv l hl ha
      · simp [EReq.written, hl] at hw
    | _ => simp [EReq.written] at hw
  | store a region ord wv =>
    by_cases hl : l ∈ region
    · simp only [EReq.written, hl, ↓reduceIte, Option.some.injEq] at hw
      exact hw ▸ hv l hl ha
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

end Ern.ControlFlow
