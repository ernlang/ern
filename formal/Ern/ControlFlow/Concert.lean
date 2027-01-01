import Ern.ControlFlow.Safe

/-!
# Composition of the contexts under interference (B7.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.1, B4.3 and B6.15.2. The judgment verifies each context alone, against public terms only; this module states these terms and the third judgment for a program with several contexts.

* `Roster`: the created contexts, each with the use of its contract. It is a logical parameter: every judgment is asked for each value of it, and an execution gives its own (`Enrolled`);
* `Concert`: the public terms: the contracts of the functions that a launch starts, the common invariant, and what each step of the entry guarantees and tolerates;
* `Concert.Operates`: one operation of a context, in a state of the machine;
* `Concert.rely`: what a context can expect of the others: the steps that it tolerates, each one an operation of another context, between two states of the common invariant;
* `SafeConcurrent`: the acceptance: that of each context against these terms, the common invariant at the start, its conservation by each guaranteed step, and the inclusion of each guarantee in the tolerance of every other context. No premise is on an execution, an interleaving or a success, and none names the body of
  another function.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The created contexts, each with the use of its contract (B7.1). -/
abbrev Roster := Nat → Option TaskUse

variable (Θ X) in
/-- **The public terms of a program with several contexts** (B7.1): the contracts of the functions that a launch starts; the common invariant `J`, on the uses of the created contexts and the shared state; the guarantee of each step of the entry and the interference that it tolerates. Those of a created context are in its contract. -/
structure Concert where
  tasks : Nat → Option (Task Θ X) := fun _ => none
  inv : Roster → Shared → Prop := fun _ _ => True
  gives : Roster → Shared → Shared → Prop := fun _ _ _ => True
  takes : Roster → Shared → Shared → Prop := fun _ _ _ => True

namespace Concert
variable (N : Concert Θ X)

/-- The tasks of the program, for the created contexts `ρ`. -/
def crew (ρ : Roster) : Crew Θ X := ⟨N.tasks, ρ⟩

/-- What the context `c` guarantees of each of its steps (B7.1): the entry by the terms, a created context by its contract. -/
def Gives (ρ : Roster) (c : Nat) (s s' : Shared) : Prop := if c = 0 then N.gives ρ s s' else ∀ u K, ρ c = some u → N.tasks u.fn = some K → K.gives (K.Lam u) u.creator u.args u.before s s'

/-- What the context `c` tolerates of the others (B7.1). -/
def Takes (ρ : Roster) (c : Nat) (s s' : Shared) : Prop := if c = 0 then N.takes ρ s s' else ∀ u K, ρ c = some u → N.tasks u.fn = some K → K.takes (K.Lam u) u.creator u.args u.before s s'

/-- The use `u` is one of a contract of the program (B7.1; B7.3): its operands agree with the signature, and its precondition holds before its creation. -/
structure Hires (u : TaskUse) (K : Task Θ X) : Prop where
  task : N.tasks u.fn = some K
  boards : u.args.Boards K.pact.sig
  pre : K.pact.pre (K.Lam u) u.creator u.args u.before
  kernel : KInvCA u.before.S

/-- Each created context of the state has its use, created by a context of the state (B7.1). This is the register of the creations, and says nothing of what they have done since. -/
def Staffed (ρ : Roster) (s : Shared) : Prop := ∀ d, d ≠ 0 → lifeOf s.S d ≠ none → ∃ u K, ρ d = some u ∧ u.ctx = d ∧ N.Hires u K ∧ u.creator < d

/-- **One operation of the context `c`** between the states `s` and `s'` (B1.2; B7.1): a legal and disciplined request that succeeds, for an observation of the machine `m`, in a state that satisfies the inherited invariants; a creation gives the context that `ρ` says. -/
structure Operates (m : Mach) (ρ : Roster) (c : Nat) (s s' : Shared) : Prop where
  kernel : KInvCA s.S
  ids : IdsBound s.S
  library : LibInv Θ.L s.kern
  live : s.S.Live c
  staffed : N.Staffed ρ s
  op : ∃ (d : Demand Θ) (o : Obs) (w : Edge × Option LVal), Adm m d s o ∧ Legal c d s ∧ Succ c d s o w s' ∧ (∃ h, (N.crew ρ).Orderly c h d s) ∧
    ∀ n, d.fresh s.S = some n → ∃ u K, ρ n = some u ∧ u.before = s ∧ u.creator = c ∧ N.Hires u K ∧ ∃ f vs, d = .launch (u.args.lent K.pact.sig) f vs

/-- **What the context `c` can expect between two of its steps** (B7.1): nothing changes; or another context has done one operation that `c` tolerates, between two states of the common invariant. -/
def rely (m : Mach) (ρ : Roster) (c : Nat) (s s' : Shared) : Prop := s' = s ∨
  (s.S.Live c ∧ N.inv ρ s ∧ N.inv ρ s' ∧ N.Staffed ρ s' ∧ N.Takes ρ c s s' ∧ ∃ a, a ≠ c ∧ N.Operates m ρ a s s')

/-- The end of the entry (B4.6.1, steps 3 to 5; B5.9.1; B7.13), from each point where its code is complete, after the operations `h`: as `BootOK.exit`, on facts that speak of these operations. The delivery of the status leads to a stable fact, since the other contexts can act before the O7; and the O7, which is the last step of
the entry, satisfies its guarantee and the discipline. The O7 of the entry removes no right of a created context by itself: the conditions of S1 §73 are those of its legality. -/
def Closes (D : Dom Θ X) (ρ : Roster) (P : Program Θ X) (C : D.Fact) : Prop := match P.status with
  | none => ∀ h pt, D.γ C 0 [.entered h] pt → Legal 0 (.bootExit : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θ) pt.st o w st' → N.gives ρ pt.st st' ∧ ConfinedOnce Θ.ks st'
  | some t => ∃ M : D.Fact, Kept D 0 M ∧
      (∀ h pt, D.γ C 0 [.entered h] pt → Legal 0 (t.demand : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (t.demand : Demand Θ) pt.st o w st' → D.γ M 0 [.entered (h ++ [Rec.of 0 t.demand o pt.st st'])] { pt with st := st' }) ∧
      ∀ h pt, D.γ M 0 [.entered h] pt → Legal 0 (.bootExit : Demand Θ) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θ) pt.st o w st' →
        (N.gives ρ pt.st st' ∧ ConfinedOnce Θ.ks st') ∧ Autonomous (Θ := Θ) st' t.d ∧ ∃ x, t.Carries st' x

/-- **The entry of the program in the composition** (B1.6; B7.1): the obligations of `SafeAccepted.checked` on facts that speak of the operations of the entry (`Layer.entered`), from the start of its code.

* `starts`: the preparations and the O6 lead to the start; the common invariant holds there, and at most one context has a capability on each `Confined` leaf;
* `derived`, `leaves`, `closed`, `settled`: the derivation of its code, its normal end, no transfer without a target, no obligation left;
* `closes`: the end of the entry;
* `owes`, `gives`, `governs`: at each point, each operation of the entry has satisfied its guarantee and the discipline (B7.2, B7.33);
* `answers`: if a task that the entry has launched, directly or by the tasks that it launches, may stop the program, the entry permits it (B1-D01; B5.9.3). -/
structure Enters (D : Dom Θ X) (ρ : Roster) (E : Ext Θ X) (m : Mach) (P : Program Θ X) (B : Nat → D.Fact) (A C : D.Fact) (Out : Outs D) (O : List D.Ob) : Prop where
  boot : D.γ (B 0) 0 [.entered []] ⟨fun _ => none, none, P.initShared⟩
  prep : ∀ n src rg md, P.prep[n]? = some (src, rg, md) → ∀ pt, D.γ (B n) 0 [.entered []] pt → Legal 0 (.bootDerive src rg md : Demand Θ) pt.st ∧ ∀ o w st',
      Succ 0 (.bootDerive src rg md : Demand Θ) pt.st o w st' → D.γ (B (n + 1)) 0 [.entered []] { pt with st := st' }
  starts : ∀ pt, D.γ (B P.prep.length) 0 [.entered []] pt → Legal 0 (.bootEnter P.params P.locals : Demand Θ) pt.st ∧ ∀ o w st',
      Succ 0 (.bootEnter P.params P.locals : Demand Θ) pt.st o w st' → D.γ A 0 [.entered []] ⟨P.entryEnv, none, st'⟩ ∧ N.inv ρ st' ∧ ConfinedOnce Θ.ks st'
  derived : Derives D E m 0 A (.run P.entry) Out O
  leaves : ∀ C', Out none = some C' → C' = C
  closed : ∀ w, Out (some w) = none
  settled : Settled D O
  closes : N.Closes D ρ P C
  owes : ∀ F L pt, D.γ F 0 L pt → D.due L
  gives : ∀ L h, .entered h ∈ L → D.due L → ∀ r ∈ h, N.gives ρ r.pre r.post
  governs : ∀ L h, .entered h ∈ L → D.due L → (N.crew ρ).Governed 0 h
  answers : ∀ L h, .entered h ∈ L → D.due L → (N.crew ρ).MayTrap h → D.stops L .trap

end Concert

/-- **`Γ ⊢ program : SafeConcurrent`** (B1.7; B7.1): the third judgment for a program with several contexts, on the public terms `N`. For each family `ρ` of created contexts:

* `judged`: the domain has the contracts of the tasks, these contexts, and for interference that which the terms allow around each context;
* `accepted`: the program is accepted (`SafeAccepted`): its formation, its sites, the verification of each function against its public contract, those that a launch starts included (`Undertaken`), and the derivation of the entry;
* `entered`: the entry satisfies its own terms;
* `keeps`: each operation that its context guarantees keeps the common invariant; the end of a created context gives also the relation of the end of its contract;
* `accords`: each operation that its context guarantees is tolerated by every other context that lives then.

Each of these conditions is on the public terms, the contracts and the text of one function at a time. -/
structure SafeConcurrent (N : Concert Θ X) (D : Roster → Dom Θ X) (E : Ext Θ X) (m : Mach) (P : Program Θ X) : Prop where
  judged : ∀ ρ, (D ρ).tasks = N.tasks ∧ (D ρ).cast = ρ ∧ (D ρ).rely = N.rely m ρ
  accepted : ∀ ρ, SafeAccepted (D ρ) E m P
  entered : ∀ ρ, ∃ B A C Out O, N.Enters (D ρ) ρ E m P B A C Out O
  keeps : ∀ ρ c s s', N.inv ρ s → N.Operates m ρ c s s' → N.Gives ρ c s s' → (∀ u K, c ≠ 0 → ρ c = some u → N.tasks u.fn = some K → lifeOf s'.S c = some .done → ∃ h, K.Post u (N.crew ρ) h s') → N.inv ρ s'
  accords : ∀ ρ a c s s', a ≠ c → s.S.Live c → N.inv ρ s → N.inv ρ s' → N.Operates m ρ a s s' → N.Gives ρ a s s' → N.Takes ρ c s s'

end Ern.ControlFlow
