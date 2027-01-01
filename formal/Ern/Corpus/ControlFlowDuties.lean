import Ern.Corpus.ControlFlowDestined
import Ern.Corpus.ControlFlowAssign
import Ern.ControlFlow.Bounds

/-!
# Control flow corpus: the duties and the types of a result (test module)

* `duty_abandoned`, `duty_delivered`, `duty_remains` (B4-T11, B4-T21): a value whose duty is due, in a local of a callee and in its result, for a leaf with bytes and for one of a type without bytes;
* `duty_transferred` (B4.7.2): the duty that a result carries is a dependence of its destination;
* `types_differ` (B4-T18): the delivery of a pair to a pair whose second leaf has another declared type. The positive side is `delivered_pair`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Due

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## A duty at the O7 (B4-T11, B4-T21) -/

abbrev act1 (h : Head dueΘ Empty) : Plan dueΘ Empty := .op h none .skip .skip

/-- It creates the value 99, whose duty is due (`owed`), in its result if `gives`, and in a local otherwise. The leaf has the kind `k`; 1 is a type without bytes. -/
def makes (k : Nat) (gives : Bool) : Func dueΘ Empty where
  name := 1
  sig := { result := if gives then some [(none, k)] else none }
  schema := { result := 11, locals := [(12, [(none, k)])] }
  body := act1 (.write (.var (if gives then 11 else 12)) (.lit (.data [99])))

/-- The caller receives the value, if any, in the place 0, and discharges its duty by the write of 0 if `pays`. -/
def takes (k : Nat) (gives pays : Bool) : Program dueΘ Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, k)]
  entryEnv := fun n => if n = 0 then some (.desig 0 0) else none
  funs := [makes k gives]
  entry := .seq (({ fn := 1, dest := if gives then some ⟨.var 0, 52⟩ else none } : Site dueΘ Empty).plan (makes k gives).sig) (if pays then act1 (.write (.var 0) (.lit (.data [0]))) else .skip)

/-- The configuration after `n` transitions of context 0 alone. -/
abbrev taken (k : Nat) (gives pays : Bool) (n : Nat) : Config (Ctl dueΘ Empty) := after (takes k gives pays) (takes k gives pays).init (List.replicate n (0, .none))

/-- The execution of `n` transitions exists on both machines, and the pending request is the O7 of the phase `e`, whose kernel conditions hold; the termination contract refuses it for the place `p`. -/
def ExitRefused (k : Nat) (gives pays : Bool) (n p : Nat) (d : Demand dueΘ) : Prop :=
  (∀ m ∈ [Mach.typed, .raw], Runs (takes k gives pays) m (takes k gives pays).init (List.replicate n (0, .none))) ∧ KPre 0 d (taken k gives pays n).st ∧
    (partAt (taken k gives pays n).st p = .place p [(p, some 99)]) ∧ Pending (takes k gives pays) (Ext.empty _) (taken k gives pays n) 0 .reject

theorem refused_of {k n p : Nat} {gives pays : Bool} {d : Demand dueΘ} (hd : d = .exit ∨ d = .bootExit)
    (h : (∀ m ∈ [Mach.typed, .raw], Runs (takes k gives pays) m (takes k gives pays).init (List.replicate n (0, .none))))
    (hr : ((taken k gives pays n).Q 0).bind (request (takes k gives pays)) = some (.core d)) (hk : ExitPreC dueΘ.ks.toK (taken k gives pays n).st.S 0)
    (hv : partAt (taken k gives pays n).st p = .place p [(p, some 99)]) (hp : p ∈ List.range (taken k gives pays n).st.S.P.length)
    (he : (taken k gives pays n).st.S.flat.Usable p ∧ ¬ (exitEffC (taken k gives pays n).st.S 0).flat.Usable p) : ExitRefused k gives pays n p d := by
  have hk' : KPre 0 d (taken k gives pays n).st := by rcases hd with rfl | rfl <;> exact hk
  refine ⟨h, hk', hv, ?_⟩
  obtain ⟨q, hq, hr⟩ := Option.bind_eq_some_iff.1 hr
  refine ⟨q, _, hq, hr, fun hl => ?_⟩
  have he' : owed ⟨0, (taken k gives pays n).st⟩ (partAt (taken k gives pays n).st p) .exit := by rcases hd with rfl | rfl <;> exact hl.2.2 p hp (.inr he)
  rw [hv] at he'
  exact he'.1 _ (.head _) rfl

/-- B4-T11, B4-T21: the local 2 of the callee holds the value when its body ends. The O7 satisfies the conditions of S1 §73, and is refused by the termination contract (B2.3.2): the exit abandons the duty.
It is the same without bytes. -/
theorem duty_abandoned : ∀ k ∈ [0, 1], ExitRefused k false false 13 2 .exit := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact refused_of (.inl rfl) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- B4-T11, B4-T21, the twin: the value is the result. The final O4 moves it with its duty to the place 0 of the caller, the O7 is legal, the caller discharges the duty and the program completes. -/
theorem duty_delivered : ∀ k ∈ [0, 1], (∀ m ∈ [Mach.typed, .raw], Runs (takes k true true) m (takes k true true).init (List.replicate 22 (0, .none))) ∧
    ((taken k true true 18).Q 0).map (·.depth) = some 0 ∧ (taken k true true 18).st.V 0 = some 99 ∧ ((taken k true true 22).Q 0).map (·.phase) = some .completed := by
  decide +kernel

theorem duty_of {st : Shared} (h₁ : 0 < st.S.P.length) (h₂ : st.S.flat.Usable 0) (h₀ : ∀ q ∈ List.range st.S.P.length, partOf st.S.P q 0 → q = 0) (h : partAt st 0 = .place 0 [(0, some 99)]) : Actual dueΘ st (.place 0) (.duty 0) :=
  ⟨.inl ⟨h₁, .inl rfl⟩, ⟨h₂, 0, .exit, fun ho => by
    replace ho : owed ⟨0, st⟩ (partAt st 0) .exit := ho
    rw [h] at ho; exact ho.1 _ (.head _) rfl⟩, fun q hq hne => absurd (h₀ q (List.mem_range.2 hq.1) hq) hne⟩

theorem no_duty {st : Shared} (h : partAt st 0 = .place 0 [(0, none)])
    (h' : ∀ r ∈ List.range st.S.P.length, OptP (st.S.P[r]?) (fun p => p.owner = .place 0) False → ¬ st.S.flat.Usable r) : ¬ Actual dueΘ st (.place 0) (.duty 0) := by
  rintro ⟨-, ⟨-, c, b, hn⟩, -⟩
  refine hn ?_
  show owed ⟨c, st⟩ (partAt st 0) b
  rw [h]
  cases b with
  | release a => trivial
  | _ => exact ⟨fun l hl => by rw [List.mem_singleton.1 hl]; nofun, h'⟩

/-- B4.7.2, "duties": the due value is a dependence that the destination has after the call, and had not before (`Actual`, `.duty`): a bound that omits it does not cover this outcome. -/
theorem duty_transferred : ∀ k ∈ [0, 1], Actual dueΘ (taken k true true 18).st (.place 0) (.duty 0) ∧ ¬ Actual dueΘ (taken k true true 1).st (.place 0) (.duty 0) ∧
    ¬ Covers dueΘ (fun _ _ => False) (taken k true true 1).st (taken k true true 18).st := by
  have h : ∀ k ∈ [0, 1], (0 < (taken k true true 18).st.S.P.length ∧ (taken k true true 18).st.S.flat.Usable 0 ∧ (∀ q ∈ List.range (taken k true true 18).st.S.P.length, partOf (taken k true true 18).st.S.P q 0 → q = 0) ∧ 0 < (taken k true true 1).st.S.P.length ∧ partAt (taken k true true 18).st 0 = .place 0 [(0, some 99)]) ∧
      partAt (taken k true true 1).st 0 = .place 0 [(0, none)] ∧ ∀ r ∈ List.range (taken k true true 1).st.S.P.length, OptP ((taken k true true 1).st.S.P[r]?) (fun p => p.owner = .place 0) False →
        ¬ (taken k true true 1).st.S.flat.Usable r := by decide +kernel
  intro k hk
  obtain ⟨⟨h₁, h₂, h₀, h₆, h₃⟩, h₄, h₅⟩ := h k hk
  generalize (taken k true true 18).st = st' at *
  generalize (taken k true true 1).st = st at *
  have hd := duty_of h₁ h₂ h₀ h₃
  refine ⟨hd, no_duty h₄ h₅, fun hc => ?_⟩
  rcases hc.place 0 0 (.duty 0) ⟨h₆, h₂⟩ hd.1 ⟨rfl, hd.2⟩ with ⟨hb, -, hb'⟩ | ⟨_, -, -, _, -, h⟩
  · exact no_duty h₄ h₅ ⟨hb, hb'⟩
  · exact h

/-- The duty has not disappeared with the delivery: if the caller does not discharge it, its own exit is refused in the same way. -/
theorem duty_remains : ∀ k ∈ [0, 1], ExitRefused k true false 19 0 .bootExit := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl <;> exact refused_of (.inr rfl) (by decide +kernel) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

end Ern.Corpus.ControlFlow.Due

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The types of the leaves (B4-T18, B3.9.1) -/

/-- The contracts of the witnesses, with another declared type for the leaf 2, the second one of the destination. -/
abbrev Θt : Contracts := { Θc with ty := fun l => if l = 2 then 1 else 0, ty_law := fun _ _ _ _ => ⟨Iff.rfl, Iff.rfl⟩ }

/-- B4-T18: before the delivery of the pair 4 to the pair 0, the O4 satisfies every condition of S1 §63, shapes included. With one declared type it is legal. If the second leaves have different
types, `HXfer` does not hold, and the same O4 is illegal: the refusal is in the contract of the transfer, and not in the kernel. -/
theorem types_differ (m : Mach) : Shown twoFrom m 16 [.enter [] 3, .derive 0 0 .modify, .enter [1] 4, .write 2 3 [0], .write 3 4 [8, 9]]
      (fun σ => (asked twoFrom σ).map markOf = some (.move 3 4 1 0) ∧ firstOf (clauses σ.st.S 0 (.transfer 3 4 1 0)) = none ∧ HXfer Θc σ.st.S.P 4 0 ∧ ¬ HXfer Θt σ.st.S.P 4 0) ∧
    ¬ Legal 0 (.transfer 3 4 1 0 : Demand Θt) (reach twoFrom 16).st := by
  have h : Shown twoFrom m 16 [.enter [] 3, .derive 0 0 .modify, .enter [1] 4, .write 2 3 [0], .write 3 4 [8, 9]]
      (fun σ => (asked twoFrom σ).map markOf = some (.move 3 4 1 0) ∧ firstOf (clauses σ.st.S 0 (.transfer 3 4 1 0)) = none ∧ HXfer Θc σ.st.S.P 4 0 ∧ ¬ HXfer Θt σ.st.S.P 4 0) := by
    cases m <;> exact shown (by decide +kernel)
  exact ⟨h, fun hl => h.2.2.2.2.2 hl.2.2.1⟩

end Ern.Corpus.ControlFlow.Calls
