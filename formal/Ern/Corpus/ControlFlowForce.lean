import Ern.ControlFlow.Machine

/-!
# Control flow corpus: a state in normal form (test module)

The state of an execution is a function of the states before it, and the kernel evaluates such a term again at each use.
`Force` gives a value to a continuation in evaluated form: each constructor is reached before the continuation goes on, and a
function on the identities is read once for each of them and kept as a list. `Force.eq` says that it is the same value, so a
computation that uses it proves the same facts. It decides nothing and has no bound of its own.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The value `x` given to the continuation `k` once evaluated. -/
class Force (α : Type) where
  force : {β : Type} → α → (α → β) → β
  eq : ∀ {β : Type} (x : α) (k : α → β), force x k = k x

export Force (force)

instance : Force Nat where
  force n k := match n with
    | 0 => k 0
    | n + 1 => k (Nat.succ n)
  eq n _ := by cases n <;> rfl

instance : Force Bool where
  force b k := match b with
    | true => k true
    | false => k false
  eq b _ := by cases b <;> rfl

instance : Force Mode where
  force b k := match b with
    | .observe => k .observe
    | .modify => k .modify
  eq b _ := by cases b <;> rfl

instance : Force InitSt where
  force b k := match b with
    | .uninit => k .uninit
    | .init => k .init
    | .moved => k .moved
  eq b _ := by cases b <;> rfl

instance {α : Type} [Force α] : Force (Option α) where
  force o k := match o with
    | none => k none
    | some x => force x fun x => k (some x)
  eq o _ := by cases o <;> simp [Force.eq]

/-- A list, element by element. -/
def forceList {α β : Type} [Force α] : List α → (List α → β) → β
  | [], k => k []
  | x :: l, k => force x fun x => forceList l fun l => k (x :: l)

theorem forceList_eq {α β : Type} [Force α] : ∀ (l : List α) (k : List α → β), forceList l k = k l
  | [], _ => rfl
  | x :: l, k => by simp only [forceList, Force.eq, forceList_eq l]

instance {α : Type} [Force α] : Force (List α) := ⟨forceList, forceList_eq⟩

/-- The function `f`, read once for each argument below `n`. -/
def forceFun {α β : Type} [Force α] (n : Nat) (f : Nat → α) (k : (Nat → α) → β) : β :=
  force ((List.range n).map f) fun l => k fun i => (l[i]?).getD (f i)

theorem forceFun_eq {α β : Type} [Force α] (n : Nat) (f : Nat → α) (k : (Nat → α) → β) : forceFun n f k = k f := by
  unfold forceFun
  rw [Force.eq]
  congr 1
  funext i
  rw [List.getElem?_map]
  cases h : (List.range n)[i]? with
  | none => rfl
  | some j =>
    obtain ⟨_, hj⟩ := List.getElem?_eq_some_iff.1 h
    rw [List.getElem_range] at hj; subst hj; rfl

instance : Force Holder where
  force h k := match h with
    | .frame f => force f fun f => k (.frame f)
    | .place p => force p fun p => k (.place p)
  eq h _ := by cases h <;> simp [Force.eq]

instance : Force Place where
  force p k := match p with
    | ⟨a, b, c⟩ => force a fun a => force b fun b => force c fun c => k ⟨a, b, c⟩
  eq p _ := by cases p; simp [Force.eq]

instance : Force Authority where
  force y k := match y with
    | ⟨a, b, c, d, e⟩ => force a fun a => force b fun b => force c fun c => force d fun d => force e fun e => k ⟨a, b, c, d, e⟩
  eq p _ := by cases p; simp [Force.eq]

instance : Force PinOb where
  force y k := match y with
    | ⟨a, b, c⟩ => force a fun a => force b fun b => force c fun c => k ⟨a, b, c⟩
  eq p _ := by cases p; simp [Force.eq]

instance : Force Life where
  force b k := match b with
    | .live => k .live
    | .done => k .done
  eq b _ := by cases b <;> rfl

instance : Force Ctx where
  force y k := match y with
    | ⟨a, b, c⟩ => force a fun a => force b fun b => force c fun c => k ⟨a, b, c⟩
  eq p _ := by cases p; simp [Force.eq]

/-- The shared components in evaluated form, on the identities that exist. -/
instance : Force Shared where
  force st k := match st with
    | ⟨⟨C, nF, P, I, A, D, dead, pins⟩, V, L⟩ =>
      force P fun P => force A fun A => force C fun C => force nF fun nF => force pins fun pins =>
        force P.length fun n => forceFun n I fun I => forceFun n D fun D => forceFun n dead fun dead => forceFun n V fun V =>
          k ⟨⟨C, nF, P, I, A, D, dead, pins⟩, V, L⟩
  eq st _ := by
    obtain ⟨⟨C, nF, P, I, A, D, dead, pins⟩, V, L⟩ := st
    simp only [Force.eq, forceFun_eq]

end Ern.Corpus.ControlFlow
