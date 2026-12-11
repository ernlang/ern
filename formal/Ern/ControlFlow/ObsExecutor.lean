import Ern.ControlFlow.ObsExec

/-!
# Evaluation model with two content regimes: executable check and observations for witnesses

Support for the witnesses of the instance `obsInterface` (B1.4.1.2, B1.4.7). Nothing here states a
rule of the design text.

* `obsStep?`, `obsFail?`, `obsIExec`: the executable check of the instance, typed or raw, from the
  check of the reference instance. It is sound and not complete: `refStep?` finds no step for the
  requests it does not cover.
* `natPickS`, `natPickO`: observations of the typed instance on a contract `natContract`.
* `rawPick`, `rawPickS`, `rawPickO`: observations of the raw instance, where every value is
  observable.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section Check

variable (ks : KShared) (L : MutexLayout) [DecidablePred ks.toK.Pinned]
  [DecidablePred ks.toK.SharedMutable] [∀ p ls s, Decidable (ks.toK.Satisfiable p ls s)]
  (K : TyContract) (T : TypeContracts) (D : DeferredV)

/-- The resulting state of a request of context `c` with its observation, when its type contract
holds (Spec 1 §66.3, §67.3) and the check of the reference instance finds the preconditions of
the projected request. -/
def obsStep? (r : EReq) (c : Nat) (o : OObs ks K r) (st : EState) : Option EState :=
  if T.Permits r c st.1 st.2 then
    (refStep? ks L (r.toRef o.1) c (r.toRefObs o.1) st.1).map fun s' =>
      (s', updateVO ks D r c o st.1 s' st.2)
  else none

/-- Every result of `obsStep?` is a successful step of the instance. -/
theorem obsStep?_sound {r : EReq} {c : Nat} {o : OObs ks K r} {st st' : EState}
    (h : obsStep? ks L K T D r c o st = some st') : ObsStep ks L K T D r c o st st' := by
  unfold obsStep? at h
  split at h
  · rename_i hp
    simp only [Option.map_eq_some_iff] at h
    obtain ⟨s', hs, rfl⟩ := h
    exact ⟨hp, refStep?_sound ks L hs, rfl⟩
  · cases h

/-- A request for which `obsStep?` finds a state has a successful step. -/
theorem step_of_obsStep? {r : EReq} {c : Nat} {o : OObs ks K r} {st : EState}
    (h : (obsStep? ks L K T D r c o st).isSome = true) :
    ∃ st', ObsStep ks L K T D r c o st st' := by
  cases hs : obsStep? ks L K T D r c o st with
  | none => rw [hs] at h; cases h
  | some st' => exact ⟨st', obsStep?_sound ks L K T D hs⟩

/-- The `fail` of the instance, as a Boolean: the type contract holds and the check of the
reference instance finds the `fail` (Spec 1 §71). -/
def obsFail? (r : EReq) (c : Nat) (o : OObs ks K r) (st : EState) : Bool :=
  decide (T.Permits r c st.1 st.2) && refFail? ks (r.toRef o.1) c (r.toRefObs o.1) st.1

/-- The executable check of the instance. -/
def obsIExec : IExec (obsInterface ks L K T D) where
  step? := obsStep? ks L K T D
  fail? := obsFail? ks K T
  step?_sound := obsStep?_sound ks L K T D
  fail?_sound h := by
    simp only [obsFail?, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1, refFail?_sound ks h.2⟩

end Check

/-! ## Observations for witnesses (B1.4.7) -/

/-- The `Synchronized` components of the observation that a function `g` on leaves induces on the
contract `natContract ty strong`: the value of `g`, replaced by 0 when it is not valid. -/
def natPickS (ks : KShared) (ty : Nat → Nat) (strong : Bool) (g : Nat → Nat) :
    (r : EReq) → SyncObs ks (natContract ty strong) r
  | .kernel (.read _ _) _ => fun l _ _ => natVal (ty l) (g l)
  | .kernel (.derive ..) _ => ()
  | .kernel (.split ..) _ => ()
  | .kernel (.release _) _ => ()
  | .kernel (.transfer ..) _ => ()
  | .kernel (.depend ..) _ => ()
  | .kernel (.enter ..) _ => ()
  | .kernel .exit _ => ()
  | .kernel (.write ..) _ => ()
  | .kernel (.writeShared ..) _ => ()
  | .kernel (.pin _) _ => ()
  | .kernel (.unpin _) _ => ()
  | .kernel (.endUse _) _ => ()
  | .kernel (.free ..) _ => ()
  | .kernel (.alloc ..) _ => ()
  | .kernel (.store ..) _ => ()
  | .spawn .. => ()
  | .terminate => ()
  | .join _ => ()
  | .deriveSync _ => ()
  | .newMutex _ => ()
  | .acquire _ => ()
  | .unlock _ => ()
  | .resetLock _ => ()
  | .spawnVal .. => ()
  | .newArena .. => ()
  | .issue .. => ()
  | .reset _ => ()
  | .readShared .. => ()
  | .store .. => ()
  | .rmw .. => ()
  | .cas .. => ()

/-- The observation that a function `g` on leaves induces on the contract
`natContract ty strong`: the same function for the `Atomic` components, `ga`, and for the
`Synchronized` components, `gs`. -/
def natPickO (ks : KShared) (ty : Nat → Nat) (strong : Bool) (ga gs : Nat → Nat) (succ : Bool)
    (r : EReq) : OObs ks (natContract ty strong) r :=
  (natPick ks ty strong ga succ r, natPickS ks ty strong gs r)

/-- The `Atomic` components of the observation that a function `g` on leaves induces on a raw
contract, where every value is observable. A compare-and-exchange takes the success branch when
the comparison holds and `succ` or the strength of the contract asks for it. -/
def rawPick (ks : KShared) (K : TyContract) (g : Nat → Nat) (succ : Bool) :
    (r : EReq) → EObs ks (rawK K) r
  | .kernel (.read _ _) _ => fun l _ _ => ⟨g l, trivial⟩
  | .readShared _ l _ => ⟨g l, trivial⟩
  | .rmw _ l _ _ => ⟨g l, trivial⟩
  | .cas _ l _ _ e _ =>
    if hm : K.Match (K.tyOf l) (g l) e then
      if hs : succ = true ∨ K.Strong = true then
        ⟨(g l, true), trivial, fun _ => hm, fun _ _ => rfl⟩
      else
        ⟨(g l, false), trivial, fun h => Bool.noConfusion h, fun h _ => absurd (Or.inr h) hs⟩
    else
      ⟨(g l, false), trivial, fun h => Bool.noConfusion h, fun _ h => absurd h hm⟩
  | .kernel (.derive ..) _ => ()
  | .kernel (.split ..) _ => ()
  | .kernel (.release _) _ => ()
  | .kernel (.transfer ..) _ => ()
  | .kernel (.depend ..) _ => ()
  | .kernel (.enter ..) _ => ()
  | .kernel .exit _ => ()
  | .kernel (.write ..) _ => ()
  | .kernel (.writeShared ..) _ => ()
  | .kernel (.pin _) _ => ()
  | .kernel (.unpin _) _ => ()
  | .kernel (.endUse _) _ => ()
  | .kernel (.free ..) _ => ()
  | .kernel (.alloc ..) _ => ()
  | .kernel (.store ..) _ => ()
  | .spawn .. => ()
  | .terminate => ()
  | .join _ => ()
  | .deriveSync _ => ()
  | .newMutex _ => ()
  | .acquire _ => ()
  | .unlock _ => ()
  | .resetLock _ => ()
  | .spawnVal .. => ()
  | .newArena .. => ()
  | .issue .. => ()
  | .reset _ => ()
  | .store .. => ()

/-- The `Synchronized` components of the observation that a function `g` on leaves induces on a
raw contract. -/
def rawPickS (ks : KShared) (K : TyContract) (g : Nat → Nat) :
    (r : EReq) → SyncObs ks (rawK K) r
  | .kernel (.read _ _) _ => fun l _ _ => ⟨g l, trivial⟩
  | .kernel (.derive ..) _ => ()
  | .kernel (.split ..) _ => ()
  | .kernel (.release _) _ => ()
  | .kernel (.transfer ..) _ => ()
  | .kernel (.depend ..) _ => ()
  | .kernel (.enter ..) _ => ()
  | .kernel .exit _ => ()
  | .kernel (.write ..) _ => ()
  | .kernel (.writeShared ..) _ => ()
  | .kernel (.pin _) _ => ()
  | .kernel (.unpin _) _ => ()
  | .kernel (.endUse _) _ => ()
  | .kernel (.free ..) _ => ()
  | .kernel (.alloc ..) _ => ()
  | .kernel (.store ..) _ => ()
  | .spawn .. => ()
  | .terminate => ()
  | .join _ => ()
  | .deriveSync _ => ()
  | .newMutex _ => ()
  | .acquire _ => ()
  | .unlock _ => ()
  | .resetLock _ => ()
  | .spawnVal .. => ()
  | .newArena .. => ()
  | .issue .. => ()
  | .reset _ => ()
  | .readShared .. => ()
  | .store .. => ()
  | .rmw .. => ()
  | .cas .. => ()

/-- The observation that two functions on leaves induce on a raw contract: `ga` for the `Atomic`
components, `gs` for the `Synchronized` components. -/
def rawPickO (ks : KShared) (K : TyContract) (ga gs : Nat → Nat) (succ : Bool) (r : EReq) :
    OObs ks (rawK K) r :=
  (rawPick ks K ga succ r, rawPickS ks K gs r)

end Ern.ControlFlow
