import Ern.ControlFlow.Textual
import Ern.ControlFlow.Lifetime

/-!
# The texts whose numbers tell nothing of the others (B1.5; B7.3; B8.4; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5 and B8.4: a transition of another context can shift the numbers of the fresh identities, but what a context does must not depend on it. This module gives a sufficient condition of formation on the text of a program. It is a choice of this reconstruction, not a rule of the language: a program outside it is not refused.

* Only the initial context creates contexts and pins storage: the numbers that C4 and O15 return, which are data, are then determined by its own operations.
* The passive representation of an authority is put in storage (O8), and a lock is registered, before the first creation only: each content of this kind has then an authority that existed at that time.
* A pointer field is read by the initial context only, in a program without automatic unit.

* `Bounds`: the functions, by the part of the program that can call them; `Program.Discreet`: the condition, decided on the text;
* `Late`, `Dawn`: the text that remains in the initial context, before and after its first creation;
* `discreet_run`: each control of each execution keeps what the condition says of its text.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {X : Type}

/-! ## The heads and the calls -/

/-- The head puts an authority in storage, or registers a lock (O8; S2 C13). -/
def Head.Builds : Head Θ X → Prop
  | .install _ _ | .mutex (.create _) => True
  | _ => False

/-- The head pins storage (O15). -/
def Head.Pins : Head Θ X → Prop
  | .pin _ => True
  | _ => False

/-- The head reads a pointer field (B6.3.5). -/
def Head.Follows : Head Θ X → Prop
  | .follow _ _ => True
  | _ => False

/-- The head moves a value (O4). -/
def Head.Transfers : Head Θ X → Prop
  | .transfer _ _ => True
  | _ => False

instance : DecidablePred (Head.Builds (Θ := Θ) (X := X)) := fun h => by unfold Head.Builds; split <;> infer_instance
instance : DecidablePred (Head.Pins (Θ := Θ) (X := X)) := fun h => by unfold Head.Pins; split <;> infer_instance
instance : DecidablePred (Head.Follows (Θ := Θ) (X := X)) := fun h => by unfold Head.Follows; split <;> infer_instance
instance : DecidablePred (Head.Transfers (Θ := Θ) (X := X)) := fun h => by unfold Head.Transfers; split <;> infer_instance

/-- The call can enter the function (B4.4.1; B6.6.2): the one that it names, or any function of the signature that it presents. -/
def Callee.May (g : Func Θ X) : Callee → Prop
  | .code f => g.name = f
  | .held _ s => g.sig = s

instance (g : Func Θ X) (c : Callee) : Decidable (c.May g) := by unfold Callee.May; split <;> infer_instance

/-- A call of the function moves nothing (B4.4.1; B4.6.1): it has neither an operand that is moved, nor a result. -/
def Func.Still (g : Func Θ X) : Prop := g.sig.result = none ∧ ∀ q ∈ g.sig.params, q.mode ≠ .move

instance (g : Func Θ X) : Decidable g.Still := by unfold Func.Still; infer_instance

/-- **The parts of a program** (B7.3; B7.10), by the names of its functions: those that a created context can enter, those that the initial context can enter before its first creation, those that it can enter after it, and those in which it makes this creation. `moves` and `reads` say whether the text has an O4, and whether it reads a pointer field. -/
structure Bounds where
  tasks : List Nat
  early : List Nat := []
  late : List Nat := []
  first : List Nat := []
  moves : Bool := false
  reads : Bool := false

section
variable (B : Bounds) (P : Program Θ X)

/-- The calls of functions of the list, which move nothing if the text has no O4. -/
def Bounds.enters (l : List Nat) (c : Call) : Prop := ∀ g ∈ P.funs, c.fn.May g → g.name ∈ l ∧ (B.moves = true ∨ g.Still)

instance (l : List Nat) : DecidablePred (B.enters P l) := fun c => by unfold Bounds.enters; infer_instance

/-- What every part respects: no O4, and no read of a pointer field, but where the text has some. -/
def Bounds.plain (h : Head Θ X) : Prop := (B.moves = true ∨ ¬ h.Transfers) ∧ (B.reads = true ∨ ¬ h.Follows)

instance : DecidablePred (B.plain (Θ := Θ) (X := X)) := fun h => by unfold Bounds.plain; infer_instance

/-- **The text of a created context**: it creates none, pins nothing, puts no authority in storage, registers no lock and reads no pointer field, in the functions that it calls too. -/
def Bounds.task : Rule Θ X where
  head h := B.plain h ∧ ¬ h.Pins ∧ ¬ h.Builds ∧ ¬ h.Follows
  call := B.enters P B.tasks
  launch _ := False
  unit := B.reads = false
  result := B.moves = true

/-- **The text of the initial context before its first creation**: it creates no context. -/
def Bounds.dawn : Rule Θ X where
  head := B.plain
  call := B.enters P B.early
  launch _ := False
  unit := B.reads = false
  result := B.moves = true

/-- **The text of the initial context after its first creation**: it puts no authority in storage and registers no lock; the functions that it launches are those of the created contexts. -/
def Bounds.day : Rule Θ X where
  head h := B.plain h ∧ ¬ h.Builds
  call := B.enters P B.late
  launch c := ∀ g ∈ P.funs, c.fn.May g → g.name ∈ B.tasks
  unit := B.reads = false
  result := B.moves = true

/-- The bodies of its deferred actions, which can run before this creation as after it. -/
def Bounds.deferred : Rule Θ X where
  head h := B.plain h ∧ ¬ h.Builds
  call c := B.enters P B.early c ∧ B.enters P B.late c
  launch _ := False
  unit := B.reads = false
  result := B.moves = true

instance : DecidablePred (B.task P).head := fun h => by unfold Bounds.task; infer_instance
instance : DecidablePred (B.task P).call := fun h => by unfold Bounds.task; infer_instance
instance : DecidablePred (B.task P).launch := fun h => by unfold Bounds.task; infer_instance
instance : Decidable (B.task P).unit := by unfold Bounds.task; infer_instance
instance : DecidablePred (B.dawn P).head := fun h => by unfold Bounds.dawn; infer_instance
instance : DecidablePred (B.dawn P).call := fun h => by unfold Bounds.dawn; infer_instance
instance : DecidablePred (B.dawn P).launch := fun h => by unfold Bounds.dawn; infer_instance
instance : Decidable (B.dawn P).unit := by unfold Bounds.dawn; infer_instance
instance : DecidablePred (B.day P).head := fun h => by unfold Bounds.day; infer_instance
instance : DecidablePred (B.day P).call := fun h => by unfold Bounds.day; infer_instance
instance : DecidablePred (B.day P).launch := fun h => by unfold Bounds.day; infer_instance
instance : Decidable (B.day P).unit := by unfold Bounds.day; infer_instance
instance : DecidablePred (B.deferred P).head := fun h => by unfold Bounds.deferred; infer_instance
instance : DecidablePred (B.deferred P).call := fun h => by unfold Bounds.deferred; infer_instance
instance : DecidablePred (B.deferred P).launch := fun h => by unfold Bounds.deferred; infer_instance
instance : Decidable (B.deferred P).unit := by unfold Bounds.deferred; infer_instance

/-- **The plan passes from the text before the first creation to the text after it** (B1.2; B7.3): it is wholly of the second kind; or its first part is of the first kind, and what follows passes; or its first part passes, by a call too, and what follows is of the second kind. -/
def Plan.Settles : Plan Θ X → Prop
  | .seq p q => (Plan.seq p q).Within (B.day P) (B.deferred P) ∨ (p.Within (B.dawn P) (B.deferred P) ∧ q.Settles) ∨ (p.Settles ∧ q.Within (B.day P) (B.deferred P))
  | .cond t p q => (Plan.cond t p q).Within (B.day P) (B.deferred P) ∨ (p.Settles ∧ q.Settles)
  | .block ℓ x p => (Plan.block ℓ x p).Within (B.day P) (B.deferred P) ∨ p.Settles
  | .scope d p => (Plan.scope d p).Within (B.day P) (B.deferred P) ∨ ((d.unit ≠ none → B.reads = false) ∧ p.Settles)
  | .call c => (B.day P).call c ∨ B.enters P B.first c
  | p => p.Within (B.day P) (B.deferred P)

instance Plan.decSettles : (p : Plan Θ X) → Decidable (p.Settles B P)
  | .seq p q => haveI := Plan.decSettles p; haveI := Plan.decSettles q; by unfold Plan.Settles; infer_instance
  | .cond _ p q => haveI := Plan.decSettles p; haveI := Plan.decSettles q; by unfold Plan.Settles; infer_instance
  | .block _ _ p | .scope _ p => haveI := Plan.decSettles p; by unfold Plan.Settles; infer_instance
  | .call _ => by unfold Plan.Settles; infer_instance
  | .skip | .op _ _ _ _ | .loop _ | .exit _ _ | .trap | .intro _ _ | .register _ _ | .edge _ _ _ | .launch _ _ => by unfold Plan.Settles; infer_instance

/-- **The numbers of a program of this text tell nothing of the others** (B1.5; B8.4): the condition of formation, on the declarations alone. -/
structure Program.Discreet : Prop where
  entry : P.entry.Settles B P
  tasks : ∀ g ∈ P.funs, g.name ∈ B.tasks → g.body.Within (B.task P) (B.task P)
  early : ∀ g ∈ P.funs, g.name ∈ B.early → g.body.Within (B.dawn P) (B.deferred P)
  late : ∀ g ∈ P.funs, g.name ∈ B.late → g.body.Within (B.day P) (B.deferred P)
  first : ∀ g ∈ P.funs, g.name ∈ B.first → g.body.Settles B P
  status : B.moves = true ∨ P.status = none

instance : Decidable (P.Discreet B) := decidable_of_iff (P.entry.Settles B P ∧ (∀ g ∈ P.funs, g.name ∈ B.tasks → g.body.Within (B.task P) (B.task P)) ∧ (∀ g ∈ P.funs, g.name ∈ B.early → g.body.Within (B.dawn P) (B.deferred P)) ∧
    (∀ g ∈ P.funs, g.name ∈ B.late → g.body.Within (B.day P) (B.deferred P)) ∧ (∀ g ∈ P.funs, g.name ∈ B.first → g.body.Settles B P) ∧ (B.moves = true ∨ P.status = none))
  ⟨fun ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ => ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, fun h => ⟨h.entry, h.tasks, h.early, h.late, h.first, h.status⟩⟩

/-! ## What the rules give (B4.5.1) -/

variable {B : Bounds} {P : Program Θ X}

theorem Head.builds_rebase {h : Head Θ X} {a p : Nat} : (h.rebase a p).Builds ↔ h.Builds := by
  cases h with
  | mutex o => cases o <;> exact Iff.rfl
  | _ => exact Iff.rfl

theorem Bounds.plain_rebase {h : Head Θ X} {a p : Nat} : B.plain (h.rebase a p) ↔ B.plain h := by cases h <;> exact Iff.rfl

theorem Callee.may_rebase {g : Func Θ X} {c : Callee} {a p : Nat} : (c.rebase a p).May g ↔ c.May g := by cases c <;> exact Iff.rfl

theorem Bounds.enters_rebase {l : List Nat} {c : Call} {a p : Nat} : B.enters P l (c.rebase a p) ↔ B.enters P l c :=
  ⟨fun h g hg hm => h g hg (Callee.may_rebase.2 hm), fun h g hg hm => h g hg (Callee.may_rebase.1 hm)⟩

theorem Bounds.task_placed : (B.task P).Placed :=
  ⟨fun h a p hh => ⟨B.plain_rebase.2 hh.1, fun e => hh.2.1 (by cases h <;> exact e), fun e => hh.2.2.1 (Head.builds_rebase.1 e), fun e => hh.2.2.2 (by cases h <;> exact e)⟩, fun _ _ _ hc => B.enters_rebase.2 hc, fun _ _ _ h => h⟩

theorem Bounds.dawn_placed : (B.dawn P).Placed := ⟨fun _ _ _ h => B.plain_rebase.2 h, fun _ _ _ hc => B.enters_rebase.2 hc, fun _ _ _ h => h⟩

theorem Bounds.day_placed : (B.day P).Placed :=
  ⟨fun _ _ _ h => ⟨B.plain_rebase.2 h.1, fun e => h.2 (Head.builds_rebase.1 e)⟩, fun _ _ _ hc => B.enters_rebase.2 hc, fun _ _ _ h g hg hm => h g hg (Callee.may_rebase.1 hm)⟩

theorem Bounds.deferred_placed : (B.deferred P).Placed :=
  ⟨fun _ _ _ h => ⟨B.plain_rebase.2 h.1, fun e => h.2 (Head.builds_rebase.1 e)⟩, fun _ _ _ hc => ⟨B.enters_rebase.2 hc.1, B.enters_rebase.2 hc.2⟩, fun _ _ _ h => h⟩

theorem Bounds.deferred_dawn : (B.deferred P).Le (B.dawn P) := ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h, id, id⟩

theorem Bounds.deferred_day : (B.deferred P).Le (B.day P) := ⟨fun _ h => h, fun _ h => h.2, fun _ h => h.elim, id, id⟩

theorem Plan.settles_of_day : ∀ {p : Plan Θ X}, p.Within (B.day P) (B.deferred P) → p.Settles B P
  | .seq _ _, h | .cond _ _ _, h | .block _ _ _, h | .scope _ _, h | .call _, h => .inl h
  | .skip, h | .op _ _ _ _, h | .loop _, h | .exit _ _, h | .trap, h | .intro _ _, h | .register _ _, h | .edge _ _ _, h | .launch _ _, h => h

theorem Plan.Settles.rebase {a b : Nat} : ∀ {p : Plan Θ X}, p.Settles B P → (p.rebase a b).Settles B P
  | .seq _ _, h => h.imp (fun h => h.rebase (q := .seq _ _) B.deferred_placed B.day_placed) (Or.imp (fun h => ⟨h.1.rebase B.deferred_placed B.dawn_placed, h.2.rebase⟩) fun h => ⟨h.1.rebase, h.2.rebase B.deferred_placed B.day_placed⟩)
  | .cond _ _ _, h => h.imp (fun h => h.rebase (q := .cond _ _ _) B.deferred_placed B.day_placed) fun h => ⟨h.1.rebase, h.2.rebase⟩
  | .block _ _ _, h => h.imp (fun h => h.rebase (q := .block _ _ _) B.deferred_placed B.day_placed) fun h => Plan.Settles.rebase h
  | .scope d _, h => h.imp (fun h => h.rebase (q := .scope _ _) B.deferred_placed B.day_placed) fun h => ⟨fun hu => h.1 fun e => hu (by unfold ScopeDecl.rebase; rw [e]; rfl), h.2.rebase⟩
  | .call _, h => h.imp (B.enters_rebase.2 ·) (B.enters_rebase.2 ·)
  | .skip, h | .op _ _ _ _, h | .loop _, h | .exit _ _, h | .trap, h | .intro _ _, h | .register _ _, h | .edge _ _ _, h | .launch _ _, h => Plan.Within.rebase (R := B.day P) B.deferred_placed B.day_placed h

/-- The writes and the moves of a prologue are those of each part (B4.5.1–3). -/
theorem Func.prologue_within {R S : Rule Θ X} {g : Func Θ X} {a p : Nat} {t : Entering} (hw : ∀ d e, R.head (.write d e)) (hm : (∀ s d, R.head (.transfer s d)) ∨ g.Still ∨ t.args = []) : (g.prologue a p t).Within R S := by
  refine ⟨⟨hw _ _, trivial, trivial⟩, ?_⟩
  have key : ∀ l : List (Nat × LVal), ((∀ s d, R.head (.transfer s d)) ∨ g.Still ∨ l = []) → (l.foldr (fun v q => .seq (g.installs a p v) q) .skip : Plan Θ X).Within R S := by
    intro l hl
    induction l with
    | nil => exact trivial
    | cons v l ih =>
      have hl := hl.imp_right fun h => h.resolve_right nofun
      refine ⟨?_, ih (hl.imp_right .inl)⟩
      unfold Func.installs
      split
      · rename_i hv
        refine ⟨?_, trivial, trivial⟩
        rcases hl with h | h
        · exact h _ _
        · obtain ⟨q, hq, e⟩ := Option.map_eq_some_iff.1 hv
          exact absurd e (h.2 q (List.mem_of_getElem? hq))
      · exact ⟨hw _ _, trivial, trivial⟩
      · exact trivial
  exact key _ hm

theorem Callee.may_of {env : Env} {f : Callee} {g : Func Θ X} (h : P.select env f = some g) : g ∈ P.funs ∧ f.May g := by
  obtain ⟨h₁, h₂, h₃⟩ := select_some.1 h
  refine ⟨(resolve_some h₂).1, ?_⟩
  cases f with
  | code n => exact (Option.some.inj h₁).symm
  | held d s => exact h₃

/-- The function that a call of the list enters, with its code. -/
theorem Bounds.code_within {R S : Rule Θ X} {l : List Nat} {c : Call} {env : Env} {t : Func Θ X × Entering} (hc : B.enters P l c) (ht : P.entering env c = some t) (hw : ∀ d e, R.head (.write d e)) (hm : B.moves = true → ∀ s d, R.head (.transfer s d)) (hR : R.Placed) (hS : S.Placed)
    (hl : ∀ g ∈ P.funs, g.name ∈ l → g.body.Within R S) (a p : Nat) : (t.1.code a p t.2).Within R S := by
  obtain ⟨hg, hm'⟩ := Callee.may_of (entering_some.1 ht).1
  obtain ⟨h₁, h₂⟩ := hc _ hg hm'
  exact ⟨Func.prologue_within hw (h₂.imp hm .inl), (hl _ hg h₁).rebase hS hR⟩

theorem Bounds.delivers {l : List Nat} {c : Call} {env : Env} {t : Func Θ X × Entering} (hc : B.enters P l c) (ht : P.entering env c = some t) (a p : Nat) : t.1.delivery a p t.2 ≠ none → B.moves = true := by
  obtain ⟨hg, hm⟩ := Callee.may_of (entering_some.1 ht).1
  exact fun hd => (hc _ hg hm).2.resolve_right fun h => hd (by unfold Func.delivery; rw [h.1]; rfl)

theorem Bounds.plain_write {d e : Opd} : B.plain (.write d e : Head Θ X) := ⟨.inr id, .inr id⟩
theorem Bounds.plain_transfer (h : B.moves = true) {s d : Opd} : B.plain (.transfer s d : Head Θ X) := ⟨.inl h, .inr id⟩

section
variable (hP : P.Discreet B)
include hP

theorem Program.Discreet.code_dawn {c : Call} {env : Env} {t : Func Θ X × Entering} (hc : (B.dawn P).call c) (ht : P.entering env c = some t) (a p : Nat) : (t.1.code a p t.2).Within (B.dawn P) (B.deferred P) ∧ (t.1.delivery a p t.2 ≠ none → (B.dawn P).result) :=
  .intro (Bounds.code_within (R := B.dawn P) hc ht (fun _ _ => B.plain_write) (fun h _ _ => B.plain_transfer h) B.dawn_placed B.deferred_placed hP.early a p) (B.delivers hc ht a p)

theorem Program.Discreet.code_day {c : Call} {env : Env} {t : Func Θ X × Entering} (hc : (B.day P).call c) (ht : P.entering env c = some t) (a p : Nat) : (t.1.code a p t.2).Within (B.day P) (B.deferred P) ∧ (t.1.delivery a p t.2 ≠ none → (B.day P).result) :=
  .intro (Bounds.code_within (R := B.day P) hc ht (fun _ _ => ⟨B.plain_write, id⟩) (fun h _ _ => ⟨B.plain_transfer h, id⟩) B.day_placed B.deferred_placed hP.late a p) (B.delivers hc ht a p)

theorem Program.Discreet.code_task {c : Call} {env : Env} {t : Func Θ X × Entering} (hc : (B.task P).call c) (ht : P.entering env c = some t) (a p : Nat) : (t.1.code a p t.2).Within (B.task P) (B.task P) ∧ (t.1.delivery a p t.2 ≠ none → (B.task P).result) :=
  .intro (Bounds.code_within (R := B.task P) hc ht (fun _ _ => ⟨B.plain_write, id, id, id⟩) (fun h _ _ => ⟨B.plain_transfer h, id, id, id⟩) B.task_placed B.task_placed hP.tasks a p) (B.delivers hc ht a p)

theorem Program.Discreet.code_first {c : Call} {env : Env} {t : Func Θ X × Entering} (hc : B.enters P B.first c) (ht : P.entering env c = some t) (a p : Nat) : (t.1.code a p t.2).Settles B P := by
  obtain ⟨hg, hm⟩ := Callee.may_of (entering_some.1 ht).1
  obtain ⟨h₁, h₂⟩ := hc _ hg hm
  exact .inr (.inl ⟨Func.prologue_within (fun _ _ => B.plain_write) (h₂.imp (fun h _ _ => B.plain_transfer h) .inl), .inr (hP.first _ hg h₁).rebase⟩)

/-- What a created context evaluates (B7.5). -/
theorem Program.Discreet.served {g : Func Θ X} (hg : g ∈ P.funs) (h : g.name ∈ B.tasks) (a p : Nat) (t : Entering) : (g.launched a p t).Within (B.task P) (B.task P) :=
  ⟨⟨Func.prologue_within (fun _ _ => ⟨B.plain_write, id, id, id⟩) (.inr (.inr rfl)), (hP.tasks g hg h).rebase B.task_placed B.task_placed⟩, fun _ h => absurd h List.not_mem_nil⟩

end

/-! ## The text that remains in the initial context (B7.3) -/

variable (B P) in
/-- After its first creation, all that remains is of the second kind. -/
abbrev Late (cur : Cur Θ X) (k : List (Kont Θ X)) : Prop := cur.Within (B.day P) (B.deferred P) ∧ ∀ κ ∈ k, κ.Within (B.day P) (B.deferred P)

variable (B P) in
/-- The active evaluation passes from the first kind to the second one. -/
def Cur.Settles : Cur Θ X → Prop
  | .run p => p.Settles B P
  | .opening A p => A.Within (B.day P) (B.deferred P) ∧ p.Settles B P
  | _ => False

variable (B P) in
/-- What is suspended before the first creation: continuations of the first kind, then one that passes, then only the second kind. -/
def Rest : List (Kont Θ X) → Prop
  | [] => True
  | κ :: k => (κ.Within (B.dawn P) (B.deferred P) ∧ Rest k) ∨ ((∃ q, κ = .seq q ∧ q.Settles B P) ∧ ∀ κ ∈ k, κ.Within (B.day P) (B.deferred P)) ∨ ∀ κ' ∈ κ :: k, κ'.Within (B.day P) (B.deferred P)

variable (B P) in
/-- **Before the first creation** (B7.3): the active evaluation is of the first kind, or it passes and what is suspended is of the second kind. -/
abbrev Dawn (cur : Cur Θ X) (k : List (Kont Θ X)) : Prop := (cur.Within (B.dawn P) (B.deferred P) ∧ Rest B P k) ∨ (cur.Settles B P ∧ ∀ κ ∈ k, κ.Within (B.day P) (B.deferred P))

theorem Rest.alikes {k k' : List (Kont Θ X)} (h : Alikes (B.deferred P) k k') : Rest B P k → Rest B P k' := by
  induction h with
  | nil => exact id
  | @cons κ κ' k k' h hs ih =>
    rintro (⟨h₁, h₂⟩ | ⟨⟨q, rfl, hq⟩, h₂⟩ | h₂)
    · exact .inl ⟨h.within h₁, ih h₂⟩
    · cases h; exact .inr (.inl ⟨⟨q, rfl, hq⟩, hs.within h₂⟩)
    · exact .inr (.inr ((Alikes.cons h hs).within h₂))

theorem Rest.on {k : List (Kont Θ X)} (h : Rest B P k) : ∀ {new : List (Kont Θ X)}, (∀ κ ∈ new, κ.Within (B.dawn P) (B.deferred P)) → Rest B P (new ++ k)
  | [], _ => h
  | _ :: _, hn => .inl ⟨hn _ (.head _), Rest.on h fun κ hκ => hn κ (.tail _ hκ)⟩

variable (B P) in
/-- The rules of the initial context. -/
def Entire (R : Rule Θ X) : Prop := R = B.dawn P ∨ R = B.day P

theorem entire_le : ∀ R, Entire B P R → (B.deferred P).Le R := by
  rintro R (rfl | rfl)
  · exact B.deferred_dawn
  · exact B.deferred_day

/-- A step of the kind of `Advance` from the text of the first kind. -/
theorem Advance.dawns {cur cur' : Cur Θ X} {k k' : List (Kont Θ X)} (h : Advance (Entire B P) (B.deferred P) cur k cur' k') (hc : cur.Within (B.dawn P) (B.deferred P)) (hk : Rest B P k) : Dawn B P cur' k' ∨ Late B P cur' k' := by
  cases h with
  | on new e h =>
    obtain ⟨h₁, h₂⟩ := h _ (.inl rfl) hc
    subst e; exact .inl (.inl ⟨h₁, hk.on h₂⟩)
  | off κ rest e h hs =>
    subst e
    rcases hk with ⟨h₁, h₂⟩ | ⟨⟨q, rfl, hq⟩, h₂⟩ | h₂
    · obtain ⟨h₃, h₄⟩ := h _ (.inl rfl) h₁
      refine .inl (.inl ⟨h₃, ?_⟩)
      rcases h₄ with rfl | rfl
      · exact h₂
      · exact .inl ⟨h₁, h₂⟩
    · obtain ⟨rfl, rfl | ⟨w, rfl⟩⟩ := hs q rfl
      · exact .inl (.inr ⟨hq, h₂⟩)
      · exact .inr ⟨trivial, h₂⟩
    · obtain ⟨h₃, h₄⟩ := h _ (.inr rfl) (h₂ _ (.head _))
      refine .inr ⟨h₃, ?_⟩
      rcases h₄ with rfl | rfl
      · exact fun κ h => h₂ κ (.tail _ h)
      · exact h₂
  | lexical e h => subst e; exact .inl (.inl ⟨trivial, hk.alikes h⟩)

/-- **A local step of the initial context** (B1.1.3): it stays before its first creation, or passes. -/
theorem dawn_tau {q q' : Ctl Θ X} (h : tauStep q = some q') : Dawn B P q.cur q.kont ∨ Late B P q.cur q.kont → Dawn B P q'.cur q'.kont ∨ Late B P q'.cur q'.kont := by
  have late : Late B P q.cur q.kont → Late B P q'.cur q'.kont := fun hl => Ctl.Within.tau (R := B.day P) B.deferred_day (q := q) hl h
  rintro ((⟨hc, hk⟩ | ⟨hc, hk⟩) | hl)
  · exact (tau_advance entire_le h fun a p e => by rw [e] at hc; exact ⟨hc.1, hc.2⟩).dawns hc hk
  · -- the evaluation that passes
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    dsimp only at hc hk
    cases cur with
    | leave | close => exact hc.elim
    | opening A p =>
      obtain ⟨-, ⟨_, _, e, -⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
      · cases e
      · unfold tauCur at h'
        dsimp only at h'
        split at h' <;> cases h'
        exact .inl (.inr ⟨hc.2, List.forall_mem_cons.2 ⟨hc.1, hk⟩⟩)
    | run p =>
      have day : p.Within (B.day P) (B.deferred P) → Dawn B P q'.cur q'.kont ∨ Late B P q'.cur q'.kont := fun hd => .inr (late ⟨hd, hk⟩)
      cases p with
      | skip | op | loop | exit | trap | intro | register | edge | launch => exact day hc
      | call c =>
        obtain ⟨-, ⟨_, _, e, -⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
        · cases e
        · cases h'
      | seq p₁ p₂ =>
        rcases hc with hd | hc
        · exact day hd
        obtain ⟨-, ⟨_, _, e, -⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
        · cases e
        · cases h'
          rcases hc with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
          · exact .inl (.inl ⟨h₁, .inr (.inl ⟨⟨_, rfl, h₂⟩, hk⟩)⟩)
          · exact .inl (.inr ⟨h₁, List.forall_mem_cons.2 ⟨h₂, hk⟩⟩)
      | cond t p₁ p₂ =>
        rcases hc with hd | hc
        · exact day hd
        obtain ⟨-, ⟨_, _, e, -⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
        · cases e
        · obtain ⟨b, -, h'⟩ := Option.map_eq_some_iff.1 h'
          cases h'
          refine .inl (.inr ⟨?_, hk⟩)
          cases b
          · exact hc.2
          · exact hc.1
      | block ℓ x p =>
        rcases hc with hd | hc
        · exact day hd
        obtain ⟨-, ⟨_, _, e, -⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
        · cases e
        · cases h'
          exact .inl (.inr ⟨hc, List.forall_mem_cons.2 ⟨trivial, hk⟩⟩)
      | scope d p =>
        rcases hc with hd | hc
        · exact day hd
        obtain ⟨-, ⟨d', p', e, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
        · cases e
          exact .inl (.inr ⟨⟨⟨fun hu => hc.1 (hu.resolve_right fun h => h rfl), fun _ h => absurd h List.not_mem_nil⟩, hc.2⟩, hk⟩)
        · cases h'
  · exact .inr (late hl)

/-- **An operation of the initial context** (B1.2; B4.4.2; B7.3): it stays before its first creation, or passes. -/
theorem dawn_resumed (hP : P.Discreet B) {q : Ctl Θ X} (hu : q.phase.User) (e : Edge) (res : Option LVal) : Dawn B P q.cur q.kont ∨ Late B P q.cur q.kont → Dawn B P (resumeDone P q e res).cur (resumeDone P q e res).kont ∨ Late B P (resumeDone P q e res).cur (resumeDone P q e res).kont := by
  have late : Late B P q.cur q.kont → Late B P (resumeDone P q e res).cur (resumeDone P q e res).kont := fun hl =>
    Ctl.Within.resumed (R := B.day P) hu hl e res fun c t _ ht a p hc => hP.code_day hc ht a p
  rintro ((⟨hc, hk⟩ | ⟨hc, hk⟩) | hl)
  · refine (resumed_advance (F := Entire B P) hu e res fun c t _ ht a p R hR hc => ?_).dawns hc hk
    rcases hR with rfl | rfl
    · exact hP.code_dawn hc ht a p
    · exact hP.code_day hc ht a p
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    dsimp only at hc hk hu
    cases cur with
    | leave | close => exact hc.elim
    | opening A p =>
      have : (∃ t : Env × UnitRef, resumeDone P ⟨ph, env, pay, .opening A p, k, n⟩ e res = ⟨ph, t.1, pay, .run p, .scope { A with unit := some t.2 } :: k, n⟩ ∧ A.decl.unit ≠ none) ∨ resumeDone P ⟨ph, env, pay, .opening A p, k, n⟩ e res = ⟨ph, env, pay, .opening A p, k, n⟩ := by
        have hne : ∀ t, A.created env res = some t → A.decl.unit ≠ none := fun t ht h => by unfold Activation.created at ht; rw [h] at ht; cases ht
        cases ph <;> first | exact hu.elim | skip
        all_goals
          cases ha : A.created env res with
          | none => exact .inr (by simp [resumeDone, ha])
          | some t => exact .inl ⟨t, by simp [resumeDone, ha], hne t ha⟩
      rcases this with ⟨t, h, hne⟩ | h <;> rw [h]
      · exact .inl (.inr ⟨hc.2, List.forall_mem_cons.2 ⟨⟨fun _ => hc.1.unit (.inl hne), hc.1.acts⟩, hk⟩⟩)
      · exact .inl (.inr ⟨hc, hk⟩)
    | run p =>
      have day : p.Within (B.day P) (B.deferred P) → Dawn B P (resumeDone P ⟨ph, env, pay, .run p, k, n⟩ e res).cur (resumeDone P ⟨ph, env, pay, .run p, k, n⟩ e res).kont ∨ Late B P (resumeDone P ⟨ph, env, pay, .run p, k, n⟩ e res).cur (resumeDone P ⟨ph, env, pay, .run p, k, n⟩ e res).kont := fun hd => .inr (late ⟨hd, hk⟩)
      cases p with
      | skip | op | loop | exit | trap | intro | register | edge | launch => exact day hc
      | seq | cond | block | scope =>
        cases ph <;> first | exact hu.elim | exact .inl (.inr ⟨hc, hk⟩)
      | call c =>
        rcases hc with hd | hc
        · exact day hd
        have : (∃ t f a p, P.entering env c = some t ∧ resumeDone P ⟨ph, env, pay, .run (.call c), k, n⟩ e res = (⟨ph, env, pay, .run (.call c), k, n⟩ : Ctl Θ X).call c t f a p) ∨ resumeDone P ⟨ph, env, pay, .run (.call c), k, n⟩ e res = ⟨ph, env, pay, .run (.call c), k, n⟩ := by
          cases ph <;> first | exact hu.elim | skip
          all_goals
            unfold resumeDone; dsimp only
            split
            · exact .inl ⟨_, _, _, _, by assumption, rfl⟩
            · exact .inr rfl
        rcases this with ⟨t, f, a, p, ht, h⟩ | h <;> rw [h]
        · exact .inl (.inr ⟨hP.code_first hc ht a p, List.forall_mem_cons.2 ⟨B.delivers hc ht a p, hk⟩⟩)
        · exact .inl (.inr ⟨.inr hc, hk⟩)
  · exact .inr (late hl)

end

end

/-! ## On the executions (B1.6; B1.8; B7.3) -/

section
variable {Θ : Contracts} {B : Bounds} {P : Program Θ Empty} {m : Mach}

/-- **What the condition says of the controls of a configuration** (B1.5; B7.3): each created context has the text of its kind; and the initial one is still alone as long as it has not made its first creation. -/
structure Worded (B : Bounds) (P : Program Θ Empty) (σ : Config (Ctl Θ Empty)) : Prop where
  tasks : ∀ c q, c ≠ 0 → σ.Q c = some q → q.phase = .body ∧ q.Within (B.task P) (B.task P)
  entry : ∀ q, σ.Q 0 = some q → q.phase ≠ .body ∧ ((∃ n, q.phase = .prep n) → σ.st.S.C.length = 1) ∧ (q.phase.User → σ.st.S.C.length = 1 ∧ Dawn B P q.cur q.kont ∨ Late B P q.cur q.kont)

theorem worded_init : Worded B P P.init := by
  refine ⟨fun c q hc hq => ?_, fun q hq => ?_⟩
  · simp only [Program.init, hc, ite_false] at hq; cases hq
  · simp only [Program.init, ite_true] at hq; cases hq
    exact ⟨fun h => (by cases h), fun _ => rfl, fun h => h.elim⟩

theorem resumed_phase {q : Ctl Θ Empty} (hu : q.phase.User) (e : Edge) (res : Option LVal) : (q.phase = .body → (resumeDone P q e res).phase = .body) ∧ (q.phase = .entry → (resumeDone P q e res).phase ≠ .body ∧ ∀ n, (resumeDone P q e res).phase ≠ .prep n) := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  have back : ∀ (q : Ctl Θ Empty) I k, (q.back I k).phase = q.phase := fun q I k => by unfold Ctl.back; split <;> rfl
  have ne : ∀ {ph : Phase}, ph = .entry → ph ≠ .body ∧ ∀ n, ph ≠ .prep n := fun h => by subst h; exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩
  cases ph with
  | prep | delivered | returned | completed => exact hu.elim
  | entry =>
    refine ⟨fun h => (by cases h), fun _ => ?_⟩
    unfold resumeDone; dsimp only
    split
    all_goals (try split)
    all_goals first
      | contradiction
      | exact ne rfl
      | exact ne (back _ _ _)
      | (split <;> exact ⟨fun h => (by cases h), fun _ h => (by cases h)⟩)
  | body =>
    refine ⟨fun _ => ?_, fun h => (by cases h)⟩
    unfold resumeDone; dsimp only
    split
    all_goals (try split)
    all_goals first
      | contradiction
      | rfl
      | exact back _ _ _

/-- Only the initial context launches, once what remains is of the second kind, and what it launches is of its kind (B7.3). -/
theorem Worded.launch {σ : Config (Ctl Θ Empty)} (hw : Worded B P σ) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) {cl : Call} {x : Option Nat} (hc : q.cur = .run (.launch cl x)) : c = 0 ∧ Late B P q.cur q.kont ∧ (B.day P).launch cl := by
  by_cases h0 : c = 0
  · subst h0
    have key : Late B P q.cur q.kont := by
      rcases (hw.entry q hq).2.2 hu with ⟨-, ⟨h, -⟩ | ⟨h, h'⟩⟩ | h
      · rw [hc] at h; exact h.elim
      · rw [hc] at h ⊢; exact ⟨h, h'⟩
      · exact h
    refine ⟨rfl, key, ?_⟩
    have := key.1; rw [hc] at this; exact this
  · have := (hw.tasks c q h0 hq).2.1; rw [hc] at this; exact this.elim

theorem creates_launch {q : Ctl Θ Empty} {d : Demand Θ} (hr : request P q = some (.core d)) (hc : d.Creates = true) : q.phase.User ∧ ∃ cl x, q.cur = .run (.launch cl x) := by
  cases d with
  | launch ps s vs =>
    by_cases hu : q.phase.User
    · refine ⟨hu, ?_⟩
      rcases request_user hu hr with ⟨hd, x, p, r, -, h⟩ | ⟨-, -, -, h⟩ | ⟨_, _, u, d, -, -, h', h⟩ | ⟨_, _, e, _, _, -, h', h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨I, _, -, -, h⟩ | ⟨cl, x, _, h', -, -⟩ | ⟨-, -, -, h⟩
      · exact absurd h head_not_launch
      · unfold Program.epilogue at h; split at h <;> cases h
      · cases h
        simp only [UnitDecl.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
        obtain ⟨_, -, _, -, h⟩ := h'; cases h
      · cases h; exact absurd h' end_not_launch
      · cases h
      · cases h
      · unfold Invocation.request at h; split at h <;> cases h
      · exact ⟨cl, x, h'⟩
      · cases h
    · obtain ⟨ph, env, pay, cur, k, n⟩ := q
      cases ph with
      | entry | body => exact absurd trivial hu
      | prep i => unfold request at hr; dsimp only at hr; split at hr <;> cases hr
      | returned | completed => cases (hr : none = some _)
      | delivered => unfold request at hr; dsimp only at hr; split at hr <;> simp_all
  | _ => cases hc

/-- **Each transition keeps it** (B1.1.3; B7.3). -/
theorem Worded.step (hP : P.Discreet B) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hw : Worded B P σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) : Worded B P σ' := by
  cases h with
  | @tau d q₀ q₁ hq₀ ht =>
    have hd : ∀ {c}, c ≠ d → (σ.next d ⟨some q₁, none⟩ σ.st).Q c = σ.Q c := fun hc => next_other hc fun _ _ h => by cases h
    have he : (σ.next d ⟨some q₁, none⟩ σ.st).Q d = some q₁ := setAt_same _ _ _
    have hph : q₁.phase = q₀.phase := by obtain ⟨-, ⟨_, _, -, rfl⟩ | ⟨_, _, _, _, -, rfl⟩⟩ := tauStep_iff.1 ht <;> rfl
    have hu := (tauStep_iff.1 ht).1
    refine ⟨fun c q hc hq => ?_, fun q hq => ?_⟩
    · by_cases hcd : c = d
      · subst hcd; cases he.symm.trans hq
        obtain ⟨h₁, h₂⟩ := hw.tasks c q₀ hc hq₀
        exact ⟨hph.trans h₁, h₂.tau (.refl _) ht⟩
      · exact hw.tasks c q hc ((hd hcd).symm.trans hq)
    · by_cases hcd : 0 = d
      · subst hcd; cases he.symm.trans hq
        obtain ⟨h₁, h₂, h₃⟩ := hw.entry q₀ hq₀
        refine ⟨hph ▸ h₁, hph ▸ h₂, fun _ => ?_⟩
        rcases h₃ hu with ⟨h₃, h₄⟩ | h₃
        · exact (dawn_tau ht (.inl h₄)).imp (fun h => ⟨h₃, h⟩) id
        · exact .inr (Ctl.Within.tau (R := B.day P) B.deferred_day h₃ ht)
      · exact hw.entry q ((hd hcd).symm.trans hq)
  | @complete q₀ hq₀ hp =>
    have hd : ∀ {c}, c ≠ 0 → (σ.next 0 ⟨some { q₀ with phase := .completed }, none⟩ σ.st).Q c = σ.Q c := fun hc => next_other hc fun _ _ h => by cases h
    refine ⟨fun c q hc hq => hw.tasks c q hc ((hd hc).symm.trans hq), fun q hq => ?_⟩
    have he : (σ.next 0 ⟨some { q₀ with phase := .completed }, none⟩ σ.st).Q 0 = some { q₀ with phase := .completed } := setAt_same σ.Q 0 _
    cases he.symm.trans hq
    exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h), fun h => h.elim⟩
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases r with
    | ext x => exact x.elim
    | core dm =>
      have hlen : out.st.S.C.length = σ.st.S.C.length + if dm.Creates then 1 else 0 := by obtain ⟨res, hsu, -⟩ := hout; exact succ_created hsu
      have hself := next_core hr hout (st := out.st)
      -- the contexts are the same, but at a launch of the initial one
      have hC : d = 0 ∧ Late B P q₀.cur q₀.kont ∧ q₀.phase.User ∨ out.st.S.C.length = σ.st.S.C.length := by
        by_cases hc : dm.Creates = true
        · obtain ⟨hu, cl, x, h⟩ := creates_launch hr hc
          obtain ⟨h₁, h₂, -⟩ := hw.launch hq₀ hu h
          exact .inl ⟨h₁, h₂, hu⟩
        · rw [ite_eq_right hc] at hlen; exact .inr hlen
      refine ⟨fun c q hc hq => ?_, fun q hq => ?_⟩
      · by_cases hcd : c = d
        · subst hcd
          have hq := hself.symm.trans hq
          split at hq <;> cases hq
          obtain ⟨h₁, h₂⟩ := hw.tasks c q₀ hc hq₀
          have hu : q₀.phase.User := by rw [h₁]; trivial
          exact ⟨(resumed_phase hu _ _).1 h₁, h₂.resumed hu _ _ fun c t _ ht a p hc => hP.code_task hc ht a p⟩
        · rcases next_others hr hout (st := out.st) (self := if out.retire then none else some (resume P q₀ out.w)) hcd with e | ⟨cl, x, t, hu, hcur, ht, -, -, e⟩
          · exact hw.tasks c q hc (e.symm.trans hq)
          · cases e.symm.trans hq
            obtain ⟨hg, hm⟩ := Callee.may_of (launching_some.1 ht).1
            exact ⟨rfl, hP.served hg ((hw.launch hq₀ hu hcur).2.2 _ hg hm) _ _ _⟩
      · by_cases hcd : 0 = d
        · subst hcd
          have hq := hself.symm.trans hq
          split at hq <;> cases hq
          obtain ⟨h₁, h₂, h₃⟩ := hw.entry q₀ hq₀
          by_cases hu : q₀.phase.User
          · have hen : q₀.phase = .entry := by
              revert h₁ hu
              cases q₀.phase <;> first | exact fun _ _ => rfl | exact fun h _ => absurd rfl h | exact fun _ h => h.elim
            obtain ⟨g₁, g₂⟩ := (resumed_phase (P := P) hu (result σ.st.S dm o).1 (result σ.st.S dm o).2).2 hen
            refine ⟨g₁, fun ⟨n, h⟩ => absurd h (g₂ n), fun _ => ?_⟩
            have late : Late B P q₀.cur q₀.kont → Late B P (resumeDone P q₀ (result σ.st.S dm o).1 (result σ.st.S dm o).2).cur (resumeDone P q₀ (result σ.st.S dm o).1 (result σ.st.S dm o).2).kont := fun hl =>
              Ctl.Within.resumed (R := B.day P) hu hl _ _ fun c t _ ht a p hc => hP.code_day hc ht a p
            rcases hC with ⟨-, hl, -⟩ | hC
            · exact .inr (late hl)
            · rcases h₃ hu with ⟨h₃, h₄⟩ | h₃
              · exact (dawn_resumed hP hu _ _ (.inl h₄)).imp (fun h => ⟨hC.trans h₃, h⟩) id
              · exact .inr (late h₃)
          · replace hC := hC.resolve_left fun h => hu h.2.2
            obtain ⟨ph, env, pay, cur, k, n⟩ := q₀
            cases ph with
            | entry | body => exact absurd trivial hu
            | returned | completed => cases (hr : none = some _)
            | prep i =>
              have h₂ := hC.trans (h₂ ⟨i, rfl⟩)
              unfold resumeDone; dsimp only
              split
              · exact ⟨fun h => (by cases h), fun _ => h₂, fun h => h.elim⟩
              · exact ⟨fun h => (by cases h), fun _ => h₂, fun _ => .inl ⟨h₂, .inr ⟨hP.entry, fun _ h => absurd h List.not_mem_nil⟩⟩⟩
            | delivered => exact ⟨fun h => (by cases h), fun ⟨_, h⟩ => (by cases h), fun h => h.elim⟩
        · rcases next_others hr hout (st := out.st) (self := if out.retire then none else some (resume P q₀ out.w)) hcd with e | ⟨cl, x, t, hu, hcur, ht, -, -, e⟩
          · obtain ⟨h₁, h₂, h₃⟩ := hw.entry q (e.symm.trans hq)
            replace hC := hC.resolve_left fun h => hcd h.1.symm
            exact ⟨h₁, fun h => hC.trans (h₂ h), fun h => (h₃ h).imp (fun h => ⟨hC.trans h.1, h.2⟩) id⟩
          · exact absurd (hw.launch hq₀ hu hcur).1.symm hcd

/-- **On each prefix of each execution, the controls have the text that the condition gives them** (B1.5; B7.3). -/
theorem discreet_run (hP : P.Discreet B) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : Worded B P σ := by
  have key := hr.invariant (Inv := fun σ => Worded B P σ) (fun σ a σ' hσ h => ?_) fun σ₁ h => ?_
  · exact key.2 σ (.inl rfl)
  · rcases h with h | h
    · exact hσ.step hP h
    · cases h <;> exact hσ
  · rcases h with h | h <;> cases h
    exact worded_init

/-- What the text of a control in the user code says of its next request (B1.1.7): the head, the unit of the activation, the result that an invocation owes. -/
structure Ctl.Says (B : Bounds) (c : Nat) (st : Shared) (q : Ctl Θ Empty) : Prop where
  head : ∀ h x p r, q.cur = .run (.op h x p r) → B.plain h ∧ (c ≠ 0 → ¬ h.Pins ∧ ¬ h.Follows) ∧ (h.Builds → c = 0 ∧ st.S.C.length = 1)
  opening : ∀ A p, q.cur = .opening A p → A.decl.unit ≠ none → B.reads = false
  closing : ∀ w A t, q.cur = .close w A t → A.unit ≠ none → B.reads = false
  owes : ∀ I k, q.cur = .run .skip → q.kont = .frame I :: k → I.due ≠ none → B.moves = true

theorem Worded.says {σ : Config (Ctl Θ Empty)} (hw : Worded B P σ) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) : q.Says B c σ.st := by
  -- the active evaluation follows a rule
  have of : ∀ {R S : Rule Θ Empty}, q.cur.Within R S → (∀ h, R.head h → B.plain h ∧ (c ≠ 0 → ¬ h.Pins ∧ ¬ h.Follows) ∧ (h.Builds → c = 0 ∧ σ.st.S.C.length = 1)) → (R.unit → B.reads = false) → (∀ I k, q.cur = .run .skip → q.kont = .frame I :: k → I.due ≠ none → B.moves = true) → q.Says B c σ.st := fun {R S} hc h₁ h₂ h₃ =>
    ⟨fun h x p r e => h₁ h (by rw [e] at hc; exact hc.1), fun A p e hn => h₂ (by rw [e] at hc; exact hc.1.unit (.inl hn)), fun w A t e hn => h₂ (by rw [e] at hc; exact hc.1.unit (.inr hn)), h₃⟩
  have late : c = 0 → Late B P q.cur q.kont → q.Says B c σ.st := fun h0 ⟨h₁, h₂⟩ => of h₁ (fun h hh => ⟨hh.1, fun h => absurd h0 h, fun h => absurd h hh.2⟩) id fun I k _ e hd => by rw [e] at h₂; exact h₂ _ (.head _) hd
  by_cases h0 : c = 0
  · subst h0
    rcases (hw.entry q hq).2.2 hu with ⟨h1, ⟨hc, hk⟩ | ⟨hc, hk⟩⟩ | hl
    · refine of hc (fun h hh => ⟨hh, fun h => absurd rfl h, fun _ => ⟨rfl, h1⟩⟩) id fun I k _ e hd => ?_
      rw [e] at hk
      rcases hk with ⟨h, -⟩ | ⟨⟨_, h, -⟩, -⟩ | h
      · exact h hd
      · cases h
      · exact h _ (.head _) hd
    · refine ⟨fun h x p r e => ?_, fun A p e hn => ?_, fun w A t e => ?_, fun I k _ e hd => ?_⟩
      · rw [e] at hc; exact (late rfl ⟨by rw [e]; exact hc, hk⟩).1 h x p r e
      · rw [e] at hc; exact hc.1.unit (.inl hn)
      · rw [e] at hc; exact hc.elim
      · rw [e] at hk; exact hk _ (.head _) hd
    · exact late rfl hl
  · obtain ⟨-, hc, hk⟩ := hw.tasks c q h0 hq
    exact of hc (fun h hh => ⟨hh.1, fun _ => ⟨hh.2.1, hh.2.2.2⟩, fun h => absurd h hh.2.2.1⟩) id fun I k _ e hd => by rw [e] at hk; exact hk _ (.head _) hd

/-- **What the condition says of the requests** (B1.1.7; B1.5; B7.3): the creations and the O15 are those of the initial context; the O8 and the registrations are its own too, before its first creation; the reads of a pointer field are its own; and the text says whether there are automatic units and O4. -/
def Program.Asks (B : Bounds) (c : Nat) (st : Shared) : Demand Θ → Prop
  | .pin _ _ | .launch _ _ _ => c = 0
  | .install _ _ _ | .mutex (.create _) | .bootDerive _ _ _ | .bootEnter _ _ => c = 0 ∧ st.S.C.length = 1
  | .follow _ _ _ => c = 0 ∧ B.reads = true
  | .alloc _ _ _ | .free _ _ => B.reads = false
  | .transfer _ _ _ _ => B.moves = true
  | _ => True

theorem Worded.asks (hP : P.Discreet B) {σ : Config (Ctl Θ Empty)} (hw : Worded B P σ) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) {r : Demand Θ} (hr : request P q = some (.core r)) : Program.Asks B c σ.st r := by
  by_cases hu : q.phase.User
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hw.says hq hu
    rcases request_user hu hr with ⟨hd, x, p, r', hc, h⟩ | ⟨-, -, -, h⟩ | ⟨A, p, u, d, hc, hA, h', h⟩ | ⟨_, _, e, _, _, -, h', h⟩ | ⟨w, A, u, hc, hA, h⟩ | ⟨_, _, -, -, h⟩ | ⟨I, k, hc, hk, h⟩ | ⟨cl, x, _, hc, -, h⟩ | ⟨-, -, -, h⟩
    · obtain ⟨⟨g₁, g₂⟩, g₃, g₄⟩ := h₁ _ _ _ _ hc
      cases hd with
      | ext x => exact x.elim
      | value => cases h; trivial
      | fin e =>
        obtain ⟨_, he, h⟩ := Option.map_eq_some_iff.1 h; cases h
        cases e <;> (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 he; cases h; trivial)
      | mutex o =>
        obtain ⟨o', ho, h⟩ := Option.map_eq_some_iff.1 h; cases h
        cases o with
        | create m => obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 ho; cases e; exact g₄ trivial
        | acquire m s => obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 ho; cases e; trivial
        | recover m => obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 ho; cases e; trivial
        | unlock m g => obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 ho; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 e; cases e; trivial
      | pin d =>
        obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
        exact (show c = 0 from Decidable.byContradiction fun h0 => (g₃ h0).1 trivial)
      | follow d s =>
        obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
        exact ⟨Decidable.byContradiction fun h0 => (g₃ h0).2 trivial, g₂.resolve_right fun h => h trivial⟩
      | install x d =>
        obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
        exact g₄ trivial
      | transfer s d =>
        obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h; obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
        exact g₁.resolve_right fun h => h trivial
      | _ =>
        simp only [Head.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        grind [Program.Asks]
    · unfold Program.epilogue at h
      split at h
      · rename_i t ht
        cases h; exact hP.status.resolve_right fun h => by rw [h] at ht; cases ht
      · cases h; trivial
    · cases h
      simp only [UnitDecl.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h'
      obtain ⟨_, -, _, -, h⟩ := h'; cases h
      exact h₂ _ _ hc (by rw [hA]; exact fun h => by cases h)
    · cases h
      cases e <;> (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h'; cases h; trivial)
    · cases h; exact h₃ _ _ _ hc (by rw [hA]; exact fun h => by cases h)
    · cases h; trivial
    · cases h
      unfold Invocation.request
      split
      · rename_i t ht _; exact h₄ _ _ hc hk (by rw [ht]; exact fun h => by cases h)
      · trivial
    · cases h; exact (hw.launch hq hu hc).1
    · cases h; trivial
  · have hc : c = 0 := Decidable.byContradiction fun h0 => hu (by rw [(hw.tasks c q h0 hq).1]; trivial)
    subst hc
    have hp := (hw.entry q hq).2.1
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases ph with
    | entry | body => exact absurd trivial hu
    | returned | completed => cases (hr : none = some _)
    | prep i =>
      have hp := hp ⟨i, rfl⟩
      unfold request at hr; dsimp only at hr
      split at hr <;> cases hr <;> exact ⟨rfl, hp⟩
    | delivered =>
      unfold request at hr; dsimp only at hr
      split at hr
      all_goals first | (cases hr; trivial) | simp_all

end

end Ern.ControlFlow
