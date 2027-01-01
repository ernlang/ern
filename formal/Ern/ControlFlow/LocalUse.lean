import Ern.ControlFlow.Request

/-!
# The local use of a recoverable expression (B5.1.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.1.4 and B5.6.3. The test is made when the use of an expression is formed, on its resolved outer type and on its actual context, before any plan. The types and the syntax belong to Specification 4: `Expression` keeps only what the
test reads.

* `Expression`, `Statement`: an expression of a resolved outer type, alone or as the value of a block, and the contexts in which it stands;
* `Expression.uses`: each expression that has an outer type, with the fact that its context receives its value. The value of a block is used as the block is;
* `LocallyUsed`: the requirement T2, decidable; it says nothing of a later inspection, nor of the duties of an alternative.
-/

namespace Ern.ControlFlow

mutual

/-- An expression, for this test: a value of the outer type of `sig`, whose operands are apart; or a block, with its statements and its value. -/
inductive Expression where
  | value (sig : Sig)
  | block (body : List Statement) (value : Expression)

/-- A statement (B5.1.4): an expression alone; the direct action of a `defer` or of an `errdefer`; statements in a block, or in the block of an action; or an expression in a context that consumes or receives its value: `try`, `match`, `is`, a compatible argument, the
operand of a return, a binding or the initializer of a field. -/
inductive Statement where
  | alone (e : Expression)
  | action (e : Expression)
  | within (body : List Statement)
  | received (e : Expression)

end

/-- An expression with an outer type, and the fact that its context receives its value. -/
structure Occurring where
  sig : Sig
  received : Bool

mutual

/-- The uses of an expression in a context that receives its value, or not (B5.1.4). -/
def Expression.uses : Bool → Expression → List Occurring
  | r, .value g => [⟨g, r⟩]
  | r, .block body e => Statement.usesAll body ++ e.uses r

def Statement.uses : Statement → List Occurring
  | .alone e | .action e => e.uses false
  | .within body => Statement.usesAll body
  | .received e => e.uses true

def Statement.usesAll : List Statement → List Occurring
  | [] => []
  | s :: l => s.uses ++ Statement.usesAll l

end

/-- **T2** (B5.1.4): every expression whose resolved outer type is a recoverable result stands in a context that receives its value. -/
def LocallyUsed (body : List Statement) : Prop := ∀ u ∈ Statement.usesAll body, u.sig.channel.isSome = true → u.received = true

instance (body : List Statement) : Decidable (LocallyUsed body) := by unfold LocallyUsed; infer_instance

theorem LocallyUsed.cons {s : Statement} {l : List Statement} : LocallyUsed (s :: l) ↔ LocallyUsed [s] ∧ LocallyUsed l := by
  unfold LocallyUsed
  simp only [Statement.usesAll, List.append_nil, List.forall_mem_append]

/-- **The refused contexts** (B5.1.4): alone, as the direct action of a registration, or as the value of a block that is itself alone. -/
theorem alone_refused {g : Sig} (hg : g.channel.isSome = true) (body : List Statement) :
    ¬ LocallyUsed [.alone (.value g)] ∧ ¬ LocallyUsed [.action (.value g)] ∧ ¬ LocallyUsed [.alone (.block body (.value g))] ∧ ¬ LocallyUsed [.within [.alone (.value g)]] := by
  have key : ∀ {l : List Statement}, (⟨g, false⟩ : Occurring) ∈ Statement.usesAll l → ¬ LocallyUsed l := fun h h' => nomatch h' _ h hg
  refine ⟨key ?_, key ?_, key ?_, key ?_⟩ <;> simp [Statement.usesAll, Statement.uses, Expression.uses]

/-- **A receiving context satisfies the test**, whatever is done of the value afterwards (B5.1.4), for the value itself and for that of a block whose statements satisfy it. -/
theorem received_used (g : Sig) (body : List Statement) (hb : LocallyUsed body) : LocallyUsed [.received (.value g)] ∧ LocallyUsed [.received (.block body (.value g))] := by
  refine ⟨fun u hu _ => ?_, fun u hu hc => ?_⟩
  · simp [Statement.usesAll, Statement.uses, Expression.uses] at hu; rw [hu]
  · simp only [Statement.usesAll, Statement.uses, Expression.uses, List.append_nil, List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact hb u hu hc
    · rfl

/-- The test is the same inside the block of an action (B5.1.4; B5.6.3), and an expression without channel satisfies it anywhere. -/
theorem within_used {body : List Statement} : LocallyUsed [.within body] ↔ LocallyUsed body := by unfold LocallyUsed; simp [Statement.usesAll, Statement.uses]

theorem plain_used {g : Sig} (hg : g.channel = none) : LocallyUsed [.alone (.value g)] := fun u hu hc => by
  simp [Statement.usesAll, Statement.uses, Expression.uses] at hu; rw [hu, hg] at hc; cases hc

end Ern.ControlFlow
