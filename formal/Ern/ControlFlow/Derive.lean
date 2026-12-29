import Ern.ControlFlow.Residue
import Ern.ControlFlow.Contract
import Ern.ControlFlow.Judgment

/-!
# The second judgment on scopes, actions and ends of rights (B1.7, B2.2–B2.8, B3.6, B5.6)

The rules of the local judgment for all the forms of a plan. It judges a plan that is given, with its ends of
rights: it establishes the legality and the obligations of this plan, and says nothing of the one that the source
designates (B3.5).

* the layers of a control: the activations that are open and the closings that an action suspends, with what
  remains to do (`Layer`); a fact of this judgment speaks of them as well (`Dom`);
* the judgment (`Derives`), on a plan or on the rest of a closing (`Code`). Its exits are indexed by the way
  taken: a target, a reason and an edge (`Outs`). The rest of a closing is that of the actions that the
  represented activations have registered;
* its correctness on every prefix of the context (`derive_sound`, `derive_run`, `derive_diverges`), from the
  premises of `judge_sound`;
* the judgment of the plans without these forms is included in it (`JudgeFor.derives`). The third judgment is `SafeAccepted`, in `Ern.ControlFlow.Verify`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The layers of a control -/

/-- An activation that a control has not left (B2.2.2): open, or in a closing with the rest to do. While an action
runs, the closing it suspends sets the payload `v` of the exit aside (B2.7.3; B5.6.2). Below the activations of a function is the history `h` of its
invocation (B4.3): the operations that it has done since its O6, those of its nested calls included. -/
inductive Layer (Θ : Contracts) (X : Type) where
  | opened (A : Activation Θ X)
  | shut (v : Option LVal) (A : Activation Θ X) (t : List (Todo Θ X))
  | entered (h : Past Θ X)

/-- The layers of the continuations of a control, the innermost first (B2.2.2), above the layers `b`, in its current invocation: those of a caller
are set aside with it (B4.6.1). -/
def layersAt (b : List (Layer Θ X)) : List (Kont Θ X) → List (Layer Θ X)
  | [] => b
  | .scope A :: k => .opened A :: layersAt b k
  | .closing _ v A _ t :: k => .shut v A t :: layersAt b k
  | .seq _ :: k | .loop _ :: k | .block _ _ :: k => layersAt b k
  | .frame _ :: _ => b

/-- The layers of a control that serves no invocation. -/
abbrev layersOf : List (Kont Θ X) → List (Layer Θ X) := layersAt []

/-- The operations `h` are done (B4.3): they go to the history of the invocation, if there is one. -/
def extend (h : Past Θ X) : List (Layer Θ X) → List (Layer Θ X)
  | [] => []
  | .entered h₀ :: L => .entered (h₀ ++ h) :: L
  | l :: L => l :: extend h L

theorem extend_layersAt (h : Past Θ X) (b : List (Layer Θ X)) : ∀ k : List (Kont Θ X), extend h (layersAt b k) = layersAt (extend h b) k
  | [] => rfl
  | .scope _ :: k | .closing _ _ _ _ _ :: k => congrArg _ (extend_layersAt h b k)
  | .seq _ :: k | .loop _ :: k | .block _ _ :: k => extend_layersAt h b k
  | .frame _ :: _ => rfl

/-- Without an invocation there is no history. -/
theorem extend_layersOf (h : Past Θ X) (k : List (Kont Θ X)) : extend h (layersOf k) = layersOf k := extend_layersAt h [] k

/-- The update of the enclosing lexical activation (B2.2.2, B2.7.1), read on the layers. -/
def onLayers (f : Activation Θ X → Activation Θ X) : List (Layer Θ X) → Option (List (Layer Θ X))
  | .opened A :: L => if A.decl.region then (onLayers f L).map (.opened A :: ·) else some (.opened (f A) :: L)
  | _ => none

/-- The layers that an invocation starts from hold no activation: nothing is introduced below. -/
def Grounded (b : List (Layer Θ X)) : Prop := b = [] ∨ ∃ h, b = [.entered h]

theorem Grounded.extend {b : List (Layer Θ X)} (h : Grounded b) (hs : Past Θ X) : Grounded (extend hs b) := by
  rcases h with rfl | ⟨h, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

theorem layersAt_onLexical {b : List (Layer Θ X)} (hb : Grounded b) (f : Activation Θ X → Activation Θ X) (k : List (Kont Θ X)) :
    (onLexical f k).map (layersAt b) = onLayers f (layersAt b k) := by
  have hn : onLayers f b = none := by rcases hb with rfl | ⟨h, rfl⟩ <;> rfl
  induction k with
  | nil => exact hn.symm
  | cons a k ih =>
    cases a with
    | scope A =>
      by_cases h : A.decl.region
      · simp only [onLexical, layersAt, onLayers, h, ite_true, ← ih, Option.map_map]; rfl
      · simp [onLexical, layersAt, onLayers, h]
    | closing => rfl
    | frame => exact hn.symm
    | seq | loop | block =>
      simp only [onLexical, layersAt, ← ih, Option.map_map]; rfl

theorem layersOf_onLexical (f : Activation Θ X → Activation Θ X) (k : List (Kont Θ X)) :
    (onLexical f k).map layersOf = onLayers f (layersOf k) := layersAt_onLexical (.inl rfl) f k

/-- A registered action without the values that its preparation captured: the part that the plan gives. -/
def Action.static (a : Action Θ X) : Action Θ X := { a with vals := [] }

/-- The rest of a closing without the captured values. -/
def Todo.static : Todo Θ X → Todo Θ X
  | .fin e => .fin e
  | .act a => .act a.static

/-- What a closing has to do depends on the registered occurrences only through their sites and bodies (B2.8.1). -/
theorem toClose_static (d : ScopeDecl) (b : Bool) (acts : List (Action Θ X)) (w : Option Way) :
    (d.toClose b acts w).map .static = d.toClose b (acts.map .static) w := by
  have fins : ∀ l : List EndOp, (l.map (Todo.fin (Θ := Θ) (X := X))).map Todo.static = l.map Todo.fin := fun l => by
    rw [List.map_map]; rfl
  have hb : (acts.flatMap fun a => (if a.decl.selected (reasonOf w) then [Todo.act a] else []) ++
      (d.endsAt w (.after a.decl.site)).map .fin).map .static =
      (acts.map Action.static).flatMap fun a => (if a.decl.selected (reasonOf w) then [Todo.act a] else []) ++
        (d.endsAt w (.after a.decl.site)).map .fin := by
    induction acts with
    | nil => rfl
    | cons a acts ih =>
      simp only [List.flatMap_cons, List.map_cons, List.map_append, ih, fins]
      congr 2
      show List.map Todo.static (if a.decl.selected (reasonOf w) then [Todo.act a] else []) =
        if a.decl.selected (reasonOf w) then [Todo.act a.static] else []
      split <;> rfl
  unfold ScopeDecl.toClose
  rw [List.map_append, List.map_append, List.map_append, hb, fins, fins]
  cases b
  · rfl
  · simp only [ite_true, fins]

/-! ## Facts -/

/-- A fact domain whose facts also describe the layers of the acting control (B1.7, B2.2.2): the units that are due
and the actions that are registered (B3.6.1). The first fields are those of `FactDom`. The other ones are neutral by default; they are for the calls and for the
body of a function (B4.3, B4.6.2):

* `pacts`: the table of the resolved contracts. A call of a function without contract has no rule;
* `tasks`, `cast`: the table of the contracts of the functions that a launch can start, and the uses of these contracts by the created contexts (B7.1; B6.15.2). A launch of a function without such a contract has no rule;
* `assoc`: the private association of each function with the state that it receives (B6.1.1; B6.12.4), which the site of an indirect call checks for the function that it selects;
* `due`: what the prefix of the operations of the activation owes, on its layers;
* `stops`: the stops that are permitted at a point, apart from the exhaustion of the stack, which is always permitted (B5.7.1);
* `guard`: the condition on what the plan asks, with its declared routes, before each request. -/
structure Dom (Θ : Contracts) (X : Type) where
  Fact : Type
  γ : Fact → Nat → List (Layer Θ X) → Point → Prop
  rely : Nat → Shared → Shared → Prop
  Ob : Type
  Holds : Ob → Prop
  Duty : Nat → X → List LVal → Shared → Out Θ X → Prop
  pacts : Nat → Option (Pact Θ X) := fun _ => none
  assoc : Nat → Nat → Entering → Shared → Prop := fun _ _ _ _ => True
  tasks : Nat → Option (Task Θ X) := fun _ => none
  cast : Nat → Option TaskUse := fun _ => none
  due : List (Layer Θ X) → Prop := fun _ => True
  stops : List (Layer Θ X) → Halt → Prop := fun _ _ => True
  guard : Ask Θ X → Routes → Nat → Point → Prop := fun _ _ _ _ => True

/-- The domain gives no contract to a function: neither to call it nor to launch it. -/
def Dom.Bare (D : Dom Θ X) : Prop := ∀ f, D.pacts f = none ∧ D.tasks f = none

/-- The domain without calls nor launches, and without what a function body owes: the one of the judgment of B1.7. -/
def Dom.Plain (D : Dom Θ X) : Prop := D.Bare ∧ (∀ L h, D.stops L h) ∧ ∀ k R c pt, D.guard k R c pt

/-- The domain has the resolved contracts and the created contexts of the table (B4.3, B7.1). -/
def Dom.Follows (D : Dom Θ X) (T : Table Θ X) : Prop := D.pacts = T.pacts ∧ D.assoc = T.assoc ∧ D.tasks = T.tasks ∧ D.cast = T.cast

/-- The tasks that the domain knows (B7.1). -/
def Dom.crew (D : Dom Θ X) : Crew Θ X := ⟨D.tasks, D.cast⟩

/-- The facts at the layers `L`. The premises of the operations are those of B1.7 at each of them. -/
abbrev Dom.at (D : Dom Θ X) (L : List (Layer Θ X)) : FactDom Θ X :=
  ⟨D.Fact, fun A c pt => D.γ A c L pt, D.rely, D.Ob, D.Holds, D.Duty⟩

/-- A domain that says nothing of the layers. -/
abbrev FactDom.lift (D : FactDom Θ X) : Dom Θ X :=
  { Fact := D.Fact, γ := fun A c _ pt => D.γ A c pt, rely := D.rely, Ob := D.Ob, Holds := D.Holds, Duty := D.Duty }

theorem FactDom.lift_plain (D : FactDom Θ X) : D.lift.Plain := ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => trivial, fun _ _ _ _ => trivial⟩

/-- What the judgment is about: a plan, or the rest `T` of the closing of a scope or region `d` by `w` (B2.8.1). -/
inductive Code (Θ : Contracts) (X : Type) where
  | run (p : Plan Θ X)
  | close (w : Option Way) (d : ScopeDecl) (T : List (Todo Θ X))

section
variable (D : Dom Θ X) (E : Ext Θ X) (m : Mach) (c : Nat)

/-- The facts of the represented exits (B1.7, `Out`): the normal continuation, or the way of a transfer with its
target, its reason and its edge (B2.6, B2.7.2). The way is fixed at the transfer, and every closing that it
crosses keeps it. -/
abbrev Outs := Option Way → Option D.Fact

/-- `A` implies `B` on their interpretations (B1.7: weaken facts). -/
def Implies (A B : D.Fact) : Prop := ∀ L, Entails (D.at L) c A B

/-- A fact kept by the permitted interference (B1.7). -/
def Kept (A : D.Fact) : Prop := ∀ L, Stable (D.at L) c A

/-- Each exit of `O₁` is an exit of `O₂` with a weaker fact. -/
def OutsLe (O₁ O₂ : Outs D) : Prop := ∀ w B, O₁ w = some B → ∃ B', O₂ w = some B' ∧ Implies D c B B'

/-- The same for the transfers only (B1.7, rows Sequence and Repetition). -/
def Passes (O₁ O₂ : Outs D) : Prop :=
  ∀ w B, O₁ (some w) = some B → ∃ B', O₂ (some w) = some B' ∧ Implies D c B B'

/-- All the obligations of a list are discharged. -/
abbrev Settled (O : List D.Ob) : Prop := Discharged (D.at []) O

/-! ## The premises of the rules -/

/-- What the plan asks from the fact `A` satisfies the condition of the activation (B4.6.2), with routes that are fixed for the whole interpretation of `A`: they are designated before
any state is considered, and no provider is chosen afterwards. -/
def Watched (A : D.Fact) (k : Ask Θ X) : Prop := ∃ Rs : Routes, ∀ L pt, D.γ A c L pt → D.guard k Rs c pt

/-- The premise `CoreOK` of B1.7 on facts that describe the layers: the request is formed and legal, and each success has an edge with a fact that holds after it, once this
operation is in the history of the invocation (B4.3). -/
def HeadOK (A : D.Fact) (h : Head Θ X) (x : Option Nat) (post : Edge → Option D.Fact) : Prop :=
  ∀ L pt, D.γ A c L pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal c d pt.st ∧
    ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' →
      ∃ B, post w.1 = some B ∧ D.γ B c (extend [Rec.of c d o pt.st st'] L) ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- The contract that a site relies on (B4.3; B6.12.4): that of the function that it names; or the one that it presents, whose signature is the presented one, for the function that it selects. -/
def Presented : Callee → Pact Θ X → Prop
  | .code f, K => D.pacts f = some K
  | .held _ s, K => K.sig = s

/-- **The premise of a call** (B4.3, DS-B4-1; B4.4.2, phase 6; B4.6.1, step 5), against the contract `K` of its function only. On each represented point, that whose O6 would be refused
included:

* the operands are bound: anything else is a formation error; the function that is named or selected has the contract `K`, and its private association holds in this state (B6.12.4; B6.14.1); they agree with the public signature, each binding holds, and the O6 is legal by its public check
  (`Admits`);
* for some logical parameters, fixed for the invocation, the precondition holds;
* each prefix of the callee, between its actual states, gives a prefix that the caller owes, its operations being appended to the history; and each `trap` of the callee is permitted here. The exhaustion of the
  stack is permitted everywhere (B5.7.1), so it has no premise;
* for each outcome, each state that the contract admits after the O7, with its bound (`Pact.Settles`; B4.7.2), and whose destination gives this outcome (`Sig.Gives`) gives the fact of the continuation, once the operations of the callee are separated by steps of the permitted interference only (`Paced`; B7.1), under the suspended
  bindings and payload and in the suspended layers: the alternatives are all judged, and the caller learns the actual one from its own read. Nothing is
  assumed of the facts that the callee has invalidated. -/
def CallOK (A : D.Fact) (cl : Call) (K : Pact Θ X) (B : D.Fact) : Prop := ∀ L pt, D.γ A c L pt →
  ∃ t, cl.bound pt.env = some t ∧ (∃ f, cl.fn.target pt.env = some f ∧ D.pacts f = some K ∧ D.assoc f c t pt.st) ∧ Admits (Θ := Θ) K.sig c t pt.st ∧ ∃ lam, K.pre lam c t pt.st ∧
    (∀ h s, Paced (D.rely c) pt.st h s → K.during lam c t pt.st h → D.due (extend h L)) ∧ (∀ h, K.halts lam c t pt.st h .trap → D.stops (extend h L) .trap) ∧
    ∀ i h st', K.sig.Gives t st' i → K.post lam c t pt.st i h st' → K.Settles D.crew lam c t pt.st i h st' → Paced (D.rely c) pt.st h st' → D.γ B c (extend h L) ⟨pt.env, pt.pay, st'⟩

/-- The contract of the function that a launch starts (B7.1; B6.12.4), as for a call: that of the function that it names; or the one that it presents, whose signature is the presented one. -/
def Tasked : Callee → Task Θ X → Prop
  | .code f, K => D.tasks f = some K
  | .held _ s, K => K.pact.sig = s

/-- **The premise of a launch** (B7.3, step 4; B7.5; B7.8), against the contract `K` of its function only. On each represented point the operands are bound; the function that is named or selected has the contract `K`, and
its private association holds; the operands agree with the signature, and the precondition of the task holds, for the logical parameters that the creation fixes. For every function with this signature, whatever its frame and its body, the single
request C4 or C5 is legal, and each success gives the fact of the continuation: the identity of the created context is bound, and it is this use of the contract. Nothing else is known of the created context: what
it does is in the interference. -/
def LaunchOK (A : D.Fact) (cl : Call) (x : Option Nat) (K : Task Θ X) (B : D.Fact) : Prop := ∀ L pt, D.γ A c L pt →
  ∃ t f, cl.bound pt.env = some t ∧ cl.fn.target pt.env = some f ∧ D.tasks f = some K ∧ D.assoc f c t pt.st ∧ t.Boards K.pact.sig ∧ K.pact.pre (K.param c t pt.st) c t pt.st ∧
    ∀ F : Func Θ X, F.sig = K.pact.sig → F.Formed → Legal c (F.departs t) pt.st ∧ ∀ o w st', Adm m (F.departs t) pt.st o → Succ c (F.departs t) pt.st o w st' →
      D.cast pt.st.S.C.length = some ⟨f, c, t, pt.st⟩ → D.γ B c (extend [Rec.of c (F.departs t) o pt.st st'] L) ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- The entry of a scope or region `d` (B2.2.1–2, B2.1.4). Without a unit the body starts at once. Otherwise, on the
whole interpretation of `A`, the O14 is formed and legal, and its provider satisfies it: its failure is excluded,
since it has no continuation (B2.1.4). Its result gives the unit and the bindings of its parts. No
condition bears on the identity of the activation. -/
def Enters (d : ScopeDecl) (A B : D.Fact) : Prop := (∀ u, d.unit = some u → Watched D c A (.unit u)) ∧ ∀ L pt, D.γ A c L pt →
  match d.unit with
  | none => ∀ i, D.γ B c (.opened ⟨i, d, none, [], []⟩ :: L) pt
  | some u => ∃ r : Demand Θ, u.request pt.env = some r ∧ Legal c r pt.st ∧ ¬ Fails c r pt.st ∧
      ∀ o w st', Adm m r pt.st o → Succ c r pt.st o w st' → ∀ i env a,
        (⟨i, d, none, [], []⟩ : Activation Θ X).created pt.env w.2 = some (env, a) →
          D.γ B c (.opened ⟨i, d, some a, [], []⟩ :: extend [Rec.of c r o pt.st st'] L) ⟨env, pt.pay, st'⟩

/-- The start of the closing of `d` by `w` (B2.8.1, steps 1 and 2): `G T` is the fact at the start of the rest `T`,
for each rest that a represented activation has. -/
def Shutting (d : ScopeDecl) (w : Option Way) (B : D.Fact) (G : List (Todo Θ X) → D.Fact) : Prop :=
  ∀ L A pt, A.decl = d → D.γ B c (.opened A :: L) pt →
    D.γ (G ((A.agenda w).map .static)) c (.shut none A (A.agenda w) :: L) pt

/-- `T` is the rest, at the start of the closing of `d` by `w`, for an activation that `B` represents: the actions
that it has registered and that the reason selects, and the ends designated on this edge (B2.7.2, B2.8.1). -/
def Remains (d : ScopeDecl) (w : Option Way) (B : D.Fact) (T : List (Todo Θ X)) : Prop :=
  ∃ L A pt, A.decl = d ∧ D.γ B c (.opened A :: L) pt ∧ T = (A.agenda w).map .static

/-- An end of rights of a closing (B2.8.1, step 3; B5.6.2): it is formed and legal, and the rest follows. -/
def EndsWith (d : ScopeDecl) (e : EndOp) (T : List (Todo Θ X)) (A B : D.Fact) : Prop := Watched D c A (.head (.fin e)) ∧
  ∀ L A' t pt, A'.decl = d → t.map .static = T → D.γ A c (.shut none A' (.fin e :: t) :: L) pt →
    ∃ r : Demand Θ, e.request pt.env = some r ∧ Legal c r pt.st ∧ ∀ o w st', Adm m r pt.st o → Succ c r pt.st o w st' →
      D.γ B c (.shut none A' t :: extend [Rec.of c r o pt.st st'] L) ⟨pt.env, pt.pay, st'⟩

/-- The start of a selected action (B2.7.1, B2.7.3): the captured values are bound, and the payload of the exit is
set aside. -/
def Launches (d : ScopeDecl) (a : Action Θ X) (T : List (Todo Θ X)) (A B : D.Fact) : Prop :=
  ∀ L A' a' t pt, A'.decl = d → a'.static = a → t.map .static = T →
    D.γ A c (.shut none A' (.act a' :: t) :: L) pt →
    D.γ B c (.shut pt.pay A' t :: L) ⟨install pt.env a'.vals, none, pt.st⟩

/-- The normal end of an action resumes the closing with its payload (B2.7.3, B5.6.2). -/
def Resumes (d : ScopeDecl) (T : List (Todo Θ X)) (A B : D.Fact) : Prop :=
  ∀ L A' v t pt, A'.decl = d → t.map .static = T → D.γ A c (.shut v A' t :: L) pt →
    D.γ B c (.shut none A' t :: L) ⟨pt.env, v, pt.st⟩

/-- The O13 of the unit once the rest is done (B2.1.5; B2.8.1, step 4): it is legal, and `M` holds after it. -/
def Frees (d : ScopeDecl) (A M : D.Fact) : Prop :=
  (∃ Rs : Routes, ∀ L A' pt u, A'.decl = d → A'.unit = some u → D.γ A c (.shut none A' [] :: L) pt → D.guard (.free u) Rs c pt) ∧
  ∀ L A' pt u, A'.decl = d → A'.unit = some u → D.γ A c (.shut none A' [] :: L) pt →
    Legal c (.free u.root u.auth : Demand Θ) pt.st ∧ ∀ o w st', Succ c (.free u.root u.auth : Demand Θ) pt.st o w st' →
      D.γ M c (.shut none { A' with unit := none } [] :: extend [Rec.of c (.free u.root u.auth) o pt.st st'] L) ⟨pt.env, pt.pay, st'⟩

/-- The removal of an activation without a unit, with its names (B2.8.1, step 5). -/
def Pops (d : ScopeDecl) (M B : D.Fact) : Prop :=
  ∀ L A' pt, A'.decl = d → A'.unit = none → D.γ M c (.shut none A' [] :: L) pt →
    D.γ B c L ⟨unbind pt.env (A'.binds ++ d.names), pt.pay, pt.st⟩

/-- The states and bindings that a fact represents, for the coverage of the observed contents (B3.9.1). -/
def Seen (A : D.Fact) (env : Env) (st : Shared) : Prop := ∃ L pay, D.γ A c L ⟨env, pay, st⟩

/-! ## The judgment -/

/-- `Γ; A ⊢ code ⇒ exits, obligations` (B1.7), for all the forms of a plan. The rules of `JudgeFor` are kept, on facts
that also describe the layers and on exits with their reason and edge; `core` has the coverage obligation of
B3.9.1. The others are:

* `edge`: outside a deferred body, a placement by edge has its second alternative (B3.5.5);
* `intro`, `register`: B2.2.1, step 4; B2.7.1–2;
* `scope`: B2.2.1–2, and the closing of B2.8.1 at each exit of the body, for each rest that the fact of this exit
  represents;
* `call`: a call of a function that has a contract, against this contract only (B4.3). The O6 has no other rule: a call is not an operation head;
* `launch`: a launch of a function that has a contract of task, against this contract only (B7.1, B7.3). The C4 and the C5 have no other rule;
* `fin`, `act`, `done`: the rest of a closing (B2.8.1, steps 3 to 5; B2.7.3; B5.6.2). The body of an action is judged
  with the placement of the edge that closes (B3.5.5), and no transfer leaves it (B2.7.3). -/
inductive Derives : D.Fact → Code Θ X → Outs D → List D.Ob → Prop where
  | skip {A : D.Fact} {Out : Outs D} : Kept D c A → Out none = some A → Derives A (.run .skip) Out []
  | core {A : D.Fact} {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X} {Out : Outs D}
      {post : Edge → Option D.Fact} {O O' : List D.Ob} : Kept D c A →
      (Settled D O → HeadOK D m c A h x post ∧ NoUncoveredAt m c (Seen D c A) h ∧ Watched D c A (.head h)) →
      (∀ B, post .normal = some B → Kept D c B ∧ Out none = some B) →
      (∀ B, post .casFailure = some B → Derives B (.run alt) Out O') →
      Derives A (.run (.op h x alt fail)) Out (O ++ O')
  | ext {A : D.Fact} {z : X} {args : List Opd} {x : Option Nat} {alt fail : Plan Θ X}
      {Out : Outs D} {J : X → List LVal → Option D.Fact} {post : Edge → Option D.Fact}
      {G : Option D.Fact} {O O₁ O₂ : List D.Ob} : Kept D c A →
      (∀ y vs B, J y vs = some B → Kept D c B) →
      (Settled D O → ∀ L, ExtOK (D.at L) E m c A z args x J post G) →
      (∀ B, post .normal = some B → Kept D c B ∧ Out none = some B) →
      (∀ B, post .casFailure = some B → Derives B (.run alt) Out O₁) →
      (∀ B, G = some B → Derives B (.run fail) Out O₂) →
      Derives A (.run (.op (.ext z args) x alt fail)) Out (O ++ (O₁ ++ O₂))
  | seq {A : D.Fact} {p q : Plan Θ X} {O₁ Out : Outs D} {o₁ o₂ : List D.Ob} : Kept D c A →
      Derives A (.run p) O₁ o₁ → (∀ B, O₁ none = some B → Derives B (.run q) Out o₂) → Passes D c O₁ Out →
      Derives A (.run (.seq p q)) Out (o₁ ++ o₂)
  | cond {A : D.Fact} {t : Opd} {p q : Plan Θ X} {Out : Outs D} {side : Bool → Option D.Fact}
      {O o₁ o₂ : List D.Ob} : Kept D c A →
      (Settled D O → ∀ L pt, D.γ A c L pt → ∃ b B, testOf pt.env t = some b ∧ side b = some B ∧
        D.γ B c L pt) →
      (∀ B, side true = some B → Derives B (.run p) Out o₁) →
      (∀ B, side false = some B → Derives B (.run q) Out o₂) →
      Derives A (.run (.cond t p q)) Out (O ++ (o₁ ++ o₂))
  | loop {A : D.Fact} {p : Plan Θ X} {O₁ Out : Outs D} {o : List D.Ob} : Kept D c A →
      Derives A (.run p) O₁ o → (∀ B, O₁ none = some B → Implies D c B A) → Passes D c O₁ Out →
      Derives A (.run (.loop p)) Out o
  | block {A : D.Fact} {ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {O₁ Out : Outs D}
      {o : List D.Ob} : Kept D c A → Derives A (.run p) O₁ o →
      (∀ B, O₁ none = some B → ∃ B', Out none = some B' ∧ Kept D c B' ∧ Implies D c B B') →
      (∀ w B, w.target = ℓ → O₁ (some w) = some B → ∃ B', Out none = some B' ∧ Kept D c B' ∧
        ∀ L pt, D.γ B c L pt → D.γ B' c L ⟨bind pt.env x pt.pay, none, pt.st⟩) →
      (∀ w B, w.target ≠ ℓ → O₁ (some w) = some B → ∃ B', Out (some w) = some B' ∧ Implies D c B B') →
      Derives A (.run (.block ℓ x p)) Out o
  | exit {A B : D.Fact} {w : Way} {e : Option Opd} {Out : Outs D} : Kept D c A → Kept D c B →
      Out (some w) = some B →
      (∀ L pt, D.γ A c L pt → ∃ v, (∀ o, e = some o → o.eval pt.env = v ∧ v ≠ none) ∧
        (e = none → v = none) ∧ D.γ B c L ⟨pt.env, v, pt.st⟩) →
      Derives A (.run (.exit w e)) Out []
  | trap {A : D.Fact} {Out : Outs D} : Kept D c A → (∀ L pt, D.γ A c L pt → D.stops L .trap) → Derives A (.run .trap) Out []
  | call {A B : D.Fact} {cl : Call} {K : Pact Θ X} {Out : Outs D} {O : List D.Ob} : Kept D c A → Kept D c B → Presented D cl.fn K → Out none = some B →
      (Settled D O → CallOK D c A cl K B ∧ ∀ s, Watched D c A (.call cl K.sig s)) → Derives A (.run (.call cl)) Out O
  | launch {A B : D.Fact} {cl : Call} {x : Option Nat} {K : Task Θ X} {Out : Outs D} {O : List D.Ob} : Kept D c A → Kept D c B → Tasked D cl.fn K → Out none = some B →
      (Settled D O → LaunchOK D m c A cl x K B ∧ ∀ F : Func Θ X, F.sig = K.pact.sig → Watched D c A (.launch cl F)) → Derives A (.run (.launch cl x)) Out O
  | edge {A : D.Fact} {w : Option Way} {p q : Plan Θ X} {Out : Outs D} {o : List D.Ob} : Kept D c A →
      Derives A (.run q) Out o → Derives A (.run (.edge w p q)) Out o
  | intro {A B : D.Fact} {x : Nat} {e : Opd} {Out : Outs D} {O : List D.Ob} : Kept D c A → Kept D c B →
      Out none = some B →
      (Settled D O → ∀ L pt, D.γ A c L pt → ∃ v L', e.eval pt.env = some v ∧
        onLayers (·.introduce x) L = some L' ∧ D.γ B c L' ⟨bind pt.env (some x) (some v), pt.pay, pt.st⟩) →
      Derives A (.run (.intro x e)) Out O
  | register {A B : D.Fact} {a : ActDecl} {p : Plan Θ X} {Out : Outs D} {O : List D.Ob} : Kept D c A →
      Kept D c B → Out none = some B →
      (Settled D O → ∀ L pt, D.γ A c L pt → ∃ vs L', capture pt.env a.prep = some vs ∧
        onLayers (·.enroll ⟨a, vs, p⟩) L = some L' ∧ D.γ B c L' pt) →
      Derives A (.run (.register a p)) Out O
  | scope {A B : D.Fact} {d : ScopeDecl} {p : Plan Θ X} {O₁ Out : Outs D}
      {G : Option Way → List (Todo Θ X) → D.Fact} {O o₁ o₂ : List D.Ob} : Kept D c A →
      (Settled D O → Enters D m c d A B) → Derives B (.run p) O₁ o₁ →
      (∀ w F, O₁ w = some F → Shutting D c d w F (G w)) →
      (∀ w F T, O₁ w = some F → Remains D c d w F T → Derives (G w T) (.close w d T) Out o₂) →
      Derives A (.run (.scope d p)) Out (O ++ (o₁ ++ o₂))
  | fin {A B : D.Fact} {w : Option Way} {d : ScopeDecl} {e : EndOp} {T : List (Todo Θ X)} {Out : Outs D}
      {O o : List D.Ob} : Kept D c A → (Settled D O → EndsWith D m c d e T A B) →
      Derives B (.close w d T) Out o → Derives A (.close w d (.fin e :: T)) Out (O ++ o)
  | act {A B : D.Fact} {w : Option Way} {d : ScopeDecl} {a : Action Θ X} {T : List (Todo Θ X)}
      {O₁ Out : Outs D} {G : D.Fact} {o₁ o₂ : List D.Ob} : Kept D c A → Launches D c d a T A B →
      Derives B (.run (.scope a.decl.region (a.body.atEdge w))) O₁ o₁ → (∀ w', O₁ (some w') = none) →
      (∀ F, O₁ none = some F → Resumes D c d T F G) →
      (∀ F, O₁ none = some F → Derives G (.close w d T) Out o₂) →
      Derives A (.close w d (.act a :: T)) Out (o₁ ++ o₂)
  | done {A M B : D.Fact} {w : Option Way} {d : ScopeDecl} {Out : Outs D} {O : List D.Ob} : Kept D c A →
      Kept D c M → Kept D c B → Out w = some B → (Settled D O → Frees D c d A M) → Pops D c d A B →
      Pops D c d M B → Derives A (.close w d []) Out O
  | conseq {A A' : D.Fact} {code : Code Θ X} {O₁ Out : Outs D} {o o' : List D.Ob} : Implies D c A A' →
      Derives A' code O₁ o → OutsLe D c O₁ Out → (∀ x ∈ o, x ∈ o') → Derives A code Out o'

end

section
variable {D : Dom Θ X} {E : Ext Θ X} {m : Mach} {c : Nat}

theorem Implies.refl (A : D.Fact) : Implies D c A A := fun _ _ h => h

theorem Implies.trans {A B C : D.Fact} (h : Implies D c A B) (h' : Implies D c B C) : Implies D c A C :=
  fun L pt hp => h' L pt (h L pt hp)

theorem OutsLe.refl (O : Outs D) : OutsLe D c O O := fun _ B h => ⟨B, h, .refl B⟩

theorem OutsLe.trans {O₁ O₂ O₃ : Outs D} (h : OutsLe D c O₁ O₂) (h' : OutsLe D c O₂ O₃) :
    OutsLe D c O₁ O₃ := fun w B hB =>
  let ⟨B', hB', e⟩ := h w B hB
  let ⟨B'', hB'', e'⟩ := h' w B' hB'
  ⟨B'', hB'', e.trans e'⟩

theorem OutsLe.passes {O₁ O₂ : Outs D} (h : OutsLe D c O₁ O₂) : Passes D c O₁ O₂ :=
  fun w B hB => h (some w) B hB

theorem Passes.trans {O₁ O₂ O₃ : Outs D} (h : Passes D c O₁ O₂) (h' : Passes D c O₂ O₃) :
    Passes D c O₁ O₃ := fun w B hB =>
  let ⟨B', hB', e⟩ := h w B hB
  let ⟨B'', hB'', e'⟩ := h' w B' hB'
  ⟨B'', hB'', e.trans e'⟩

theorem settled_append {O O' : List D.Ob} : Settled D (O ++ O') ↔ Settled D O ∧ Settled D O' :=
  discharged_append

theorem Remains.mono {d : ScopeDecl} {w : Option Way} {B B' : D.Fact} {T : List (Todo Θ X)}
    (e : Implies D c B B') (h : Remains D c d w B T) : Remains D c d w B' T :=
  let ⟨L, A, pt, hA, hp, hT⟩ := h
  ⟨L, A, pt, hA, e _ _ hp, hT⟩

variable (D E m c) in
/-- The premises of a derivation at its last rule other than `conseq`, for each code. -/
def Last (A : D.Fact) (Out : Outs D) (O : List D.Ob) : Code Θ X → Prop
  | .run .skip => Out none = some A
  | .run (.op h x alt fail) =>
      (∃ (post : Edge → Option D.Fact) (O₁ O₂ : List D.Ob), (Settled D O₁ → HeadOK D m c A h x post ∧ NoUncoveredAt m c (Seen D c A) h ∧ Watched D c A (.head h)) ∧
        (∀ B, post .normal = some B → Kept D c B ∧ Out none = some B) ∧
        (∀ B, post .casFailure = some B → Derives D E m c B (.run alt) Out O₂) ∧
        (Settled D O → Settled D O₁ ∧ Settled D O₂)) ∨
      ∃ (z : X) (args : List Opd) (J : X → List LVal → Option D.Fact) (post : Edge → Option D.Fact)
        (G : Option D.Fact) (O₁ O₂ O₃ : List D.Ob), h = .ext z args ∧ (∀ y vs B, J y vs = some B → Kept D c B) ∧
        (Settled D O₁ → ∀ L, ExtOK (D.at L) E m c A z args x J post G) ∧
        (∀ B, post .normal = some B → Kept D c B ∧ Out none = some B) ∧
        (∀ B, post .casFailure = some B → Derives D E m c B (.run alt) Out O₂) ∧
        (∀ B, G = some B → Derives D E m c B (.run fail) Out O₃) ∧
        (Settled D O → Settled D O₁ ∧ Settled D O₂ ∧ Settled D O₃)
  | .run (.seq p q) => ∃ O₁ o₁ o₂, Derives D E m c A (.run p) O₁ o₁ ∧
      (∀ B, O₁ none = some B → Derives D E m c B (.run q) Out o₂) ∧ Passes D c O₁ Out ∧
      (Settled D O → Settled D o₁ ∧ Settled D o₂)
  | .run (.cond t p q) => ∃ (side : Bool → Option D.Fact) (O₁ o₁ o₂ : List D.Ob),
      (Settled D O₁ → ∀ L pt, D.γ A c L pt → ∃ b B, testOf pt.env t = some b ∧ side b = some B ∧
        D.γ B c L pt) ∧
      (∀ B, side true = some B → Derives D E m c B (.run p) Out o₁) ∧
      (∀ B, side false = some B → Derives D E m c B (.run q) Out o₂) ∧
      (Settled D O → Settled D O₁ ∧ Settled D o₁ ∧ Settled D o₂)
  | .run (.loop p) => ∃ O₁, Derives D E m c A (.run p) O₁ O ∧ (∀ B, O₁ none = some B → Implies D c B A) ∧
      Passes D c O₁ Out
  | .run (.block ℓ x p) => ∃ O₁, Derives D E m c A (.run p) O₁ O ∧
      (∀ B, O₁ none = some B → ∃ B', Out none = some B' ∧ Kept D c B' ∧ Implies D c B B') ∧
      (∀ w B, w.target = ℓ → O₁ (some w) = some B → ∃ B', Out none = some B' ∧ Kept D c B' ∧
        ∀ L pt, D.γ B c L pt → D.γ B' c L ⟨bind pt.env x pt.pay, none, pt.st⟩) ∧
      ∀ w B, w.target ≠ ℓ → O₁ (some w) = some B → ∃ B', Out (some w) = some B' ∧ Implies D c B B'
  | .run (.exit w e) => ∃ B, Kept D c B ∧ Out (some w) = some B ∧
      ∀ L pt, D.γ A c L pt → ∃ v, (∀ o, e = some o → o.eval pt.env = v ∧ v ≠ none) ∧
        (e = none → v = none) ∧ D.γ B c L ⟨pt.env, v, pt.st⟩
  | .run .trap => ∀ L pt, D.γ A c L pt → D.stops L .trap
  | .run (.call cl) => ∃ K B, Presented D cl.fn K ∧ Kept D c B ∧ Out none = some B ∧ (Settled D O → CallOK D c A cl K B ∧ ∀ s, Watched D c A (.call cl K.sig s))
  | .run (.launch cl x) => ∃ K B, Tasked D cl.fn K ∧ Kept D c B ∧ Out none = some B ∧ (Settled D O → LaunchOK D m c A cl x K B ∧ ∀ F : Func Θ X, F.sig = K.pact.sig → Watched D c A (.launch cl F))
  | .run (.edge _ _ q) => Derives D E m c A (.run q) Out O
  | .run (.intro x e) => ∃ B, Kept D c B ∧ Out none = some B ∧
      (Settled D O → ∀ L pt, D.γ A c L pt → ∃ v L', e.eval pt.env = some v ∧
        onLayers (·.introduce x) L = some L' ∧ D.γ B c L' ⟨bind pt.env (some x) (some v), pt.pay, pt.st⟩)
  | .run (.register a p) => ∃ B, Kept D c B ∧ Out none = some B ∧
      (Settled D O → ∀ L pt, D.γ A c L pt → ∃ vs L', capture pt.env a.prep = some vs ∧
        onLayers (·.enroll ⟨a, vs, p⟩) L = some L' ∧ D.γ B c L' pt)
  | .run (.scope d p) => ∃ (B : D.Fact) (O₁ : Outs D) (G : Option Way → List (Todo Θ X) → D.Fact)
      (O₀ o₁ o₂ : List D.Ob), (Settled D O₀ → Enters D m c d A B) ∧ Derives D E m c B (.run p) O₁ o₁ ∧
      (∀ w F, O₁ w = some F → Shutting D c d w F (G w)) ∧
      (∀ w F T, O₁ w = some F → Remains D c d w F T → Derives D E m c (G w T) (.close w d T) Out o₂) ∧
      (Settled D O → Settled D O₀ ∧ Settled D o₁ ∧ Settled D o₂)
  | .close w d (.fin e :: T) => ∃ B O₁ o, (Settled D O₁ → EndsWith D m c d e T A B) ∧
      Derives D E m c B (.close w d T) Out o ∧ (Settled D O → Settled D O₁ ∧ Settled D o)
  | .close w d (.act a :: T) => ∃ (B : D.Fact) (O₁ : Outs D) (G : D.Fact) (o₁ o₂ : List D.Ob),
      Launches D c d a T A B ∧ Derives D E m c B (.run (.scope a.decl.region (a.body.atEdge w))) O₁ o₁ ∧
      (∀ w', O₁ (some w') = none) ∧ (∀ F, O₁ none = some F → Resumes D c d T F G) ∧
      (∀ F, O₁ none = some F → Derives D E m c G (.close w d T) Out o₂) ∧
      (Settled D O → Settled D o₁ ∧ Settled D o₂)
  | .close w d [] => ∃ M B, Kept D c M ∧ Kept D c B ∧ Out w = some B ∧ (Settled D O → Frees D c d A M) ∧
      Pops D c d A B ∧ Pops D c d M B

/-- Inversion of the judgment: up to `conseq`, a derivation ends with the rule of its code, at a stable fact. -/
theorem Derives.inv {A : D.Fact} {code : Code Θ X} {Out : Outs D} {O : List D.Ob}
    (h : Derives D E m c A code Out O) : ∃ A' Out' O', Implies D c A A' ∧ Kept D c A' ∧
      OutsLe D c Out' Out ∧ (Settled D O → Settled D O') ∧ Derives D E m c A' code Out' O' ∧
      Last D E m c A' Out' O' code := by
  have base : ∀ {A : D.Fact} {code : Code Θ X} {Out : Outs D} {O : List D.Ob}, Kept D c A →
      Derives D E m c A code Out O → Last D E m c A Out O code → ∃ A' Out' O', Implies D c A A' ∧
        Kept D c A' ∧ OutsLe D c Out' Out ∧ (Settled D O → Settled D O') ∧
        Derives D E m c A' code Out' O' ∧ Last D E m c A' Out' O' code :=
    fun hs hj hl => ⟨_, _, _, .refl _, hs, .refl _, id, hj, hl⟩
  have three : ∀ {O₁ O₂ O₃ : List D.Ob}, Settled D (O₁ ++ (O₂ ++ O₃)) →
      Settled D O₁ ∧ Settled D O₂ ∧ Settled D O₃ := fun h =>
    let ⟨h₁, h₂⟩ := settled_append.1 h
    ⟨h₁, settled_append.1 h₂⟩
  induction h with
  | skip hA hO => exact base hA (.skip hA hO) hO
  | core hA h₁ h₂ h₃ => exact base hA (.core hA h₁ h₂ h₃) (.inl ⟨_, _, _, h₁, h₂, h₃, settled_append.1⟩)
  | ext hA hJ h₁ h₂ h₃ h₄ =>
    exact base hA (.ext hA hJ h₁ h₂ h₃ h₄) (.inr ⟨_, _, _, _, _, _, _, _, rfl, hJ, h₁, h₂, h₃, h₄, three⟩)
  | seq hA h₁ h₂ h₃ => exact base hA (.seq hA h₁ h₂ h₃) ⟨_, _, _, h₁, h₂, h₃, settled_append.1⟩
  | cond hA h₁ h₂ h₃ => exact base hA (.cond hA h₁ h₂ h₃) ⟨_, _, _, _, h₁, h₂, h₃, three⟩
  | loop hA h₁ h₂ h₃ => exact base hA (.loop hA h₁ h₂ h₃) ⟨_, h₁, h₂, h₃⟩
  | block hA h₁ h₂ h₃ h₄ => exact base hA (.block hA h₁ h₂ h₃ h₄) ⟨_, h₁, h₂, h₃, h₄⟩
  | exit hA hB hO h => exact base hA (.exit hA hB hO h) ⟨_, hB, hO, h⟩
  | trap hA h => exact base hA (.trap hA h) h
  | call hA hB hK hO h => exact base hA (.call hA hB hK hO h) ⟨_, _, hK, hB, hO, h⟩
  | launch hA hB hK hO h => exact base hA (.launch hA hB hK hO h) ⟨_, _, hK, hB, hO, h⟩
  | edge hA h => exact base hA (.edge hA h) h
  | intro hA hB hO h => exact base hA (.intro hA hB hO h) ⟨_, hB, hO, h⟩
  | register hA hB hO h => exact base hA (.register hA hB hO h) ⟨_, hB, hO, h⟩
  | scope hA h₁ h₂ h₃ h₄ => exact base hA (.scope hA h₁ h₂ h₃ h₄) ⟨_, _, _, _, _, _, h₁, h₂, h₃, h₄, three⟩
  | fin hA h₁ h₂ => exact base hA (.fin hA h₁ h₂) ⟨_, _, _, h₁, h₂, settled_append.1⟩
  | act hA h₁ h₂ h₃ h₄ h₅ =>
    exact base hA (.act hA h₁ h₂ h₃ h₄ h₅) ⟨_, _, _, _, _, h₁, h₂, h₃, h₄, h₅, settled_append.1⟩
  | done hA hM hB hO h₁ h₂ h₃ => exact base hA (.done hA hM hB hO h₁ h₂ h₃) ⟨_, _, hM, hB, hO, h₁, h₂, h₃⟩
  | conseq he _ hle hsub ih =>
    obtain ⟨A', Out', O', h₁, h₂, h₃, h₄, h₅, h₆⟩ := ih
    exact ⟨A', Out', O', he.trans h₁, h₂, h₃.trans hle, fun hd => h₄ fun x hx => hd x (hsub x hx), h₅, h₆⟩

/-! ## The facts along the control -/

variable (D E m c) in
/-- The continuations `k` accept the exits `O₁` of the active code and lead to the exits `Out` of the whole plan
(B1.2, B1.7; B2.8.1 for an open activation; B2.7.3 for the closing that an action suspends). The plan of an invocation ends at its delimiter (B4.6.1), if the plan is that of
one (`fr`). -/
def AcceptsAt (fr : Prop) (Out : Outs D) : Outs D → List (Kont Θ X) → Prop
  | O₁, [] => OutsLe D c O₁ Out
  | O₁, .seq q :: k => ∃ O₂ o, Settled D o ∧ (∀ B, O₁ none = some B → Derives D E m c B (.run q) O₂ o) ∧
      Passes D c O₁ O₂ ∧ AcceptsAt fr Out O₂ k
  | O₁, .loop p :: k => ∃ O₂ o, Settled D o ∧ (∀ B, O₁ none = some B → Derives D E m c B (.run (.loop p)) O₂ o) ∧
      Passes D c O₁ O₂ ∧ AcceptsAt fr Out O₂ k
  | O₁, .block ℓ x :: k => ∃ O₂,
      (∀ B, O₁ none = some B → ∃ B', O₂ none = some B' ∧ Kept D c B' ∧ Implies D c B B') ∧
      (∀ w B, w.target = ℓ → O₁ (some w) = some B → ∃ B', O₂ none = some B' ∧ Kept D c B' ∧
        ∀ L pt, D.γ B c L pt → D.γ B' c L ⟨bind pt.env x pt.pay, none, pt.st⟩) ∧
      (∀ w B, w.target ≠ ℓ → O₁ (some w) = some B → ∃ B', O₂ (some w) = some B' ∧ Implies D c B B') ∧
      AcceptsAt fr Out O₂ k
  | O₁, .scope A :: k => ∃ (O₂ : Outs D) (G : Option Way → List (Todo Θ X) → D.Fact) (o : List D.Ob),
      Settled D o ∧ (∀ w F, O₁ w = some F → Shutting D c A.decl w F (G w)) ∧
      (∀ w F T, O₁ w = some F → Remains D c A.decl w F T → Derives D E m c (G w T) (.close w A.decl T) O₂ o) ∧
      AcceptsAt fr Out O₂ k
  | O₁, .frame _ :: _ => fr ∧ OutsLe D c O₁ Out
  | O₁, .closing w _ A _ t :: k => ∃ (O₂ : Outs D) (G : D.Fact) (o : List D.Ob), Settled D o ∧
      (∀ w', O₁ (some w') = none) ∧ (∀ F, O₁ none = some F → Resumes D c A.decl (t.map .static) F G) ∧
      (∀ F, O₁ none = some F → Derives D E m c G (.close w A.decl (t.map .static)) O₂ o) ∧ AcceptsAt fr Out O₂ k

theorem AcceptsAt.mono {fr : Prop} {Out O₁ O₂ : Outs D} {k : List (Kont Θ X)} (hle : OutsLe D c O₁ O₂)
    (h : AcceptsAt D E m c fr Out O₂ k) : AcceptsAt D E m c fr Out O₁ k := by
  cases k with
  | nil => exact hle.trans h
  | cons f k =>
    cases f with
    | seq q | loop q =>
      obtain ⟨O₃, o, hd, hn, hc, hk⟩ := h
      refine ⟨O₃, o, hd, fun B hB => ?_, hle.passes.trans hc, hk⟩
      obtain ⟨B', hB', e⟩ := hle _ B hB
      exact .conseq e (hn B' hB') (.refl _) fun _ h => h
    | block ℓ x =>
      obtain ⟨O₃, hn, ht, ho, hk⟩ := h
      refine ⟨O₃, fun B hB => ?_, fun w B hw hB => ?_, fun w B hw hB => ?_, hk⟩
      · obtain ⟨B', hB', e⟩ := hle _ B hB
        obtain ⟨B'', h₁, h₂, h₃⟩ := hn B' hB'
        exact ⟨B'', h₁, h₂, e.trans h₃⟩
      · obtain ⟨B', hB', e⟩ := hle _ B hB
        obtain ⟨B'', h₁, h₂, h₃⟩ := ht w B' hw hB'
        exact ⟨B'', h₁, h₂, fun L pt hp => h₃ L pt (e L pt hp)⟩
      · obtain ⟨B', hB', e⟩ := hle _ B hB
        obtain ⟨B'', h₁, h₂⟩ := ho w B' hw hB'
        exact ⟨B'', h₁, e.trans h₂⟩
    | scope A =>
      obtain ⟨O₃, G, o, hd, hc, hn, hk⟩ := h
      refine ⟨O₃, G, o, hd, fun w F hF L A' pt hA hp => ?_, fun w F T hF hT => ?_, hk⟩
      · obtain ⟨F', hF', e⟩ := hle _ F hF
        exact hc w F' hF' L A' pt hA (e _ _ hp)
      · obtain ⟨F', hF', e⟩ := hle _ F hF
        exact hn w F' T hF' (hT.mono e)
    | closing w v A a t =>
      obtain ⟨O₃, G, o, hd, hx, hr, hn, hk⟩ := h
      refine ⟨O₃, G, o, hd, fun w' => ?_, fun F hF L A' v t pt hA ht hp => ?_, fun F hF => ?_, hk⟩
      · cases hw : O₁ (some w') with
        | none => rfl
        | some B => obtain ⟨B', hB', -⟩ := hle _ B hw; rw [hx w'] at hB'; cases hB'
      · obtain ⟨F', hF', e⟩ := hle _ F hF
        exact hr F' hF' L A' v t pt hA ht (e _ _ hp)
      · obtain ⟨F', hF', -⟩ := hle _ F hF
        exact hn F' hF'
    | frame => exact ⟨h.1, hle.trans h.2⟩

variable (D E m c) in
/-- The continuations of a control that serves no invocation. -/
abbrev Accepts (Out : Outs D) : Outs D → List (Kont Θ X) → Prop := AcceptsAt D E m c False Out

theorem Accepts.mono {Out O₁ O₂ : Outs D} {k : List (Kont Θ X)} (hle : OutsLe D c O₁ O₂)
    (h : Accepts D E m c Out O₂ k) : Accepts D E m c Out O₁ k := AcceptsAt.mono hle h

variable (D E m c) in
/-- A fact of the current code holds for the control `q` in the shared state `st`, and the rest of its evaluation is
derived (B1.7), above the layers `b` of the invocation: the invariant of `derive_sound`. After the O13 of its unit, a closing has only its removal
left (B2.8.1, step 5). -/
def HoldsAt (fr : Prop) (Out : Outs D) (b : List (Layer Θ X)) (q : Ctl Θ X) (st : Shared) : Prop :=
  match q.cur with
  | .run p => ∃ A O₁ o, Derives D E m c A (.run p) O₁ o ∧ Settled D o ∧
      D.γ A c (layersAt b q.kont) ⟨q.env, q.pay, st⟩ ∧ AcceptsAt D E m c fr Out O₁ q.kont
  | .leave w => ∃ O₁ A B, Kept D c A ∧ D.γ A c (layersAt b q.kont) ⟨q.env, q.pay, st⟩ ∧ Implies D c A B ∧
      O₁ (some w) = some B ∧ AcceptsAt D E m c fr Out O₁ q.kont
  | .opening A p => A = ⟨A.id, A.decl, none, [], []⟩ ∧ ∃ F O₁ o, Derives D E m c F (.run (.scope A.decl p)) O₁ o ∧
      Settled D o ∧ D.γ F c (layersAt b q.kont) ⟨q.env, q.pay, st⟩ ∧ AcceptsAt D E m c fr Out O₁ q.kont
  | .close w A t => ∃ O₁, AcceptsAt D E m c fr Out O₁ q.kont ∧ ((∃ F o,
      Derives D E m c F (.close w A.decl (t.map .static)) O₁ o ∧ Settled D o ∧
        D.γ F c (.shut none A t :: layersAt b q.kont) ⟨q.env, q.pay, st⟩) ∨
      t = [] ∧ A.unit = none ∧ ∃ M B, Kept D c M ∧ Kept D c B ∧ O₁ w = some B ∧ Pops D c A.decl M B ∧
        D.γ M c (.shut none A t :: layersAt b q.kont) ⟨q.env, q.pay, st⟩)

/-- The permitted interference keeps the invariant (B1.7: stability after every permitted interference). -/
theorem holdsAt_rely {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st st' : Shared} (h : HoldsAt D E m c fr Out b q st)
    (hr : D.rely c st st') : HoldsAt D E m c fr Out b q st' := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  cases cur with
  | run p =>
    obtain ⟨A, O₁, o, hj, hd, hp, hk⟩ := h
    obtain ⟨A', O₂, o', e, hs, hle, hd', hj', -⟩ := hj.inv
    exact ⟨A', O₂, o', hj', hd' hd, hs _ _ st' (e _ _ hp) hr, hk.mono hle⟩
  | leave w =>
    obtain ⟨O₁, A, B, hs, hp, e, hB, hk⟩ := h
    exact ⟨O₁, A, B, hs, hs _ _ st' hp hr, e, hB, hk⟩
  | opening A p =>
    obtain ⟨hA, F, O₁, o, hj, hd, hp, hk⟩ := h
    obtain ⟨A', O₂, o', e, hs, hle, hd', hj', -⟩ := hj.inv
    exact ⟨hA, A', O₂, o', hj', hd' hd, hs _ _ st' (e _ _ hp) hr, hk.mono hle⟩
  | close w A t =>
    obtain ⟨O₁, hk, ⟨F, o, hj, hd, hp⟩ | ⟨ht, hu, M, B, hM, hB, hO, hpop, hp⟩⟩ := h
    · obtain ⟨A', O₂, o', e, hs, hle, hd', hj', -⟩ := hj.inv
      exact ⟨O₂, hk.mono hle, .inl ⟨A', o', hj', hd' hd, hs _ _ st' (e _ _ hp) hr⟩⟩
    · exact ⟨O₁, hk, .inr ⟨ht, hu, M, B, hM, hB, hO, hpop, hM _ _ st' hp hr⟩⟩

/-- The update of an activation by its body does not change what its closing is judged on: its declaration. The rest
of its closing is read on the point, not on the continuation (B2.2.2). -/
theorem onLexical_acceptsAt {fr : Prop} {Out : Outs D} {f : Activation Θ X → Activation Θ X} (hf : ∀ A, (f A).decl = A.decl)
    {k : List (Kont Θ X)} : ∀ {k' : List (Kont Θ X)} {O₁ : Outs D}, onLexical f k = some k' →
      AcceptsAt D E m c fr Out O₁ k → AcceptsAt D E m c fr Out O₁ k' := by
  induction k with
  | nil => intro _ _ h; cases h
  | cons a k ih =>
    intro k' O₁ h hk
    cases a with
    | closing | frame => cases h
    | scope A =>
      by_cases hr : A.decl.region
      · simp only [onLexical, hr, ite_true] at h
        obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
        obtain ⟨O₂, G, o, hd, hc, hn, hk⟩ := hk
        exact ⟨O₂, G, o, hd, hc, hn, ih h₁ hk⟩
      · simp only [onLexical, hr, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        unfold AcceptsAt at hk ⊢
        rw [hf]; exact hk
    | seq q | loop q =>
      obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨O₂, o, hd, hn, hc, hk⟩ := hk
      exact ⟨O₂, o, hd, hn, hc, ih h₁ hk⟩
    | block ℓ x =>
      obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨O₂, hn, ht, ho, hk⟩ := hk
      exact ⟨O₂, hn, ht, ho, ih h₁ hk⟩

/-- A transfer that reaches its target takes the fact of the target, on the state and with the payload that it
brings (B1.2, B1.7). -/
theorem holdsAt_landing {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st : Shared} (h : HoldsAt D E m c fr Out b q st) {w : Way} {ℓ : Nat}
    {x : Option Nat} {k : List (Kont Θ X)} (hc : q.cur = .leave w) (hk : q.kont = .block ℓ x :: k)
    (hw : w.target = ℓ) : ∃ (O₂ : Outs D) (B : D.Fact), O₂ none = some B ∧ Kept D c B ∧
      D.γ B c (layersAt b k) ⟨bind q.env x q.pay, none, st⟩ ∧ AcceptsAt D E m c fr Out O₂ k := by
  obtain ⟨ph, env, pay, cur, k', nx⟩ := q
  simp only at hc hk; subst hc; subst hk
  obtain ⟨O₁, A, B, hs, hp, e, hB, O₂, hn, hm, ho, hk⟩ := h
  obtain ⟨B', hB', hs', e'⟩ := hm w B hw hB
  exact ⟨O₂, B', hB', hs', e' _ _ (e _ _ hp), hk⟩

/-- A local step keeps the invariant (B1.2, B1.7; B2.2.1–2, B2.7.1–3, B2.8.1). -/
theorem holdsAt_tau {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} (hb : Grounded b) {q q' : Ctl Θ X} {st : Shared} (h : HoldsAt D E m c fr Out b q st)
    (ht : tauStep q = some q') : HoldsAt D E m c fr Out b q' st := by
  obtain ⟨-, ⟨d, p, hc, rfl⟩ | ⟨env', pay', cur', k', ht', rfl⟩⟩ := tauStep_iff.1 ht
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc; subst hc
    obtain ⟨A, O₁, o, hj, hd, hp, hk⟩ := h
    exact ⟨rfl, A, O₁, o, hj, hd, hp, hk⟩
  have done : ∀ {ph env pay k nx} {O₂ : Outs D} {B : D.Fact}, O₂ none = some B → Kept D c B →
      D.γ B c (layersAt b k) ⟨env, pay, st⟩ → AcceptsAt D E m c fr Out O₂ k →
      HoldsAt D E m c fr Out b ⟨ph, env, pay, .run .skip, k, nx⟩ st :=
    fun hO hs hp hk => ⟨_, _, [], .skip hs hO, (fun _ h => by cases h), hp, hk⟩
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  have ht : tauCur env pay cur k = some (env', pay', cur', k') := ht'
  show HoldsAt D E m c fr Out b { phase := ph, env := env', pay := pay', cur := cur', kont := k', next := nx } st
  cases cur with
  | opening A p =>
    obtain ⟨hA, F, O₁, o, hj, hd, hp, hk⟩ := h
    obtain ⟨F', O₂, o', e, -, hle, hd', -, B, O₃, G, o₀, o₁, o₂, h₁, h₂, h₃, h₄, hdd⟩ := hj.inv
    obtain ⟨hd₀, hd₁, hd₂⟩ := hdd (hd' hd)
    cases hu : A.decl.unit with
    | some u => simp [tauCur, hu] at ht
    | none =>
      simp only [tauCur, hu, Option.isNone_none, ite_true, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
      have hp' := (h₁ hd₀).2 _ _ (e _ _ hp)
      rw [hu] at hp'
      have hp' := hp' A.id
      refine ⟨B, O₃, o₁, h₂, hd₁, ?_, O₂, G, o₂, hd₂, h₃, h₄, hk.mono hle⟩
      show D.γ B c (.opened A :: layersAt b k) _
      rw [hA]; exact hp'
  | close w A t =>
    obtain ⟨O₁, hk, ⟨F, o, hj, hd, hp⟩ | ⟨rfl, hu, M, B, hM, hB, hO, hpop, hp⟩⟩ := h
    · obtain ⟨F', O₂, o', e, -, hle, hd', -, hl⟩ := hj.inv
      have hp := e _ _ hp
      have hk := hk.mono hle
      cases t with
      | nil =>
        obtain ⟨M, B, -, hB, hO, -, hpop, -⟩ := hl
        cases hu : A.unit with
        | some u => simp [tauCur, hu] at ht
        | none =>
          simp only [tauCur, hu, Option.isNone_none, ite_true, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
          have hp := hpop _ _ _ rfl hu hp
          cases w with
          | none => exact done hO hB hp hk
          | some w => exact ⟨O₂, B, B, hB, hp, .refl _, hO, hk⟩
      | cons a t =>
        cases a with
        | fin e => cases ht
        | act a =>
          simp only [tauCur, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
          obtain ⟨B, O₃, G, o₁, o₂, h₁, h₂, h₃, h₄, h₅, hdd⟩ := hl
          obtain ⟨hd₁, hd₂⟩ := hdd (hd' hd)
          exact ⟨B, O₃, o₁, h₂, hd₁, h₁ _ _ a t _ rfl rfl rfl hp, O₂, G, o₂, hd₂, h₃, h₄, h₅, hk⟩
    · simp only [tauCur, hu, Option.isNone_none, ite_true, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
      have hp := hpop _ _ _ rfl hu hp
      cases w with
      | none => exact done hO hB hp hk
      | some w => exact ⟨O₁, B, B, hB, hp, .refl _, hO, hk⟩
  | leave w =>
    have h₀ := h
    obtain ⟨O₁, A, B, hs, hp, e, hB, hk⟩ := h
    cases k with
    | nil => cases ht
    | cons f k =>
      cases f with
      | seq q | loop q =>
        cases ht
        obtain ⟨O₂, o, hd, hn, hc, hk⟩ := hk
        obtain ⟨B', hB', e'⟩ := hc w B hB
        exact ⟨O₂, A, B', hs, hp, e.trans e', hB', hk⟩
      | block ℓ x =>
        by_cases hℓ : w.target = ℓ
        · simp only [tauCur, hℓ, ite_true, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
          obtain ⟨O₂, B', h₁, h₂, h₃, h₄⟩ := holdsAt_landing h₀ rfl rfl hℓ
          exact done h₁ h₂ h₃ h₄
        · obtain ⟨O₂, -, -, ho, hk⟩ := hk
          simp only [tauCur, hℓ, ite_false, Option.some.injEq, Prod.mk.injEq] at ht
          obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
          obtain ⟨B', hB', e'⟩ := ho w B hℓ hB
          exact ⟨O₂, A, B', hs, hp, e.trans e', hB', hk⟩
      | scope A' =>
        cases ht
        obtain ⟨O₂, G, o, hd, hc, hn, hk⟩ := hk
        exact ⟨O₂, hk, .inl ⟨_, o, hn _ B _ hB ⟨_, A', _, rfl, e _ _ hp, rfl⟩, hd, hc _ B hB _ _ _ rfl (e _ _ hp)⟩⟩
      | closing | frame => cases ht
  | run p =>
    obtain ⟨A₀, O₀, o₀, hj, hd, hp, hk⟩ := h
    obtain ⟨A, O₁, o, e, hs, hle, hd', hj', hl⟩ := hj.inv
    have hp := e _ _ hp
    have hk := hk.mono hle
    have hd := hd' hd
    cases p with
    | op | trap | scope | call | launch => cases ht
    | skip =>
      cases k with
      | nil => cases ht
      | cons f k =>
        cases f with
        | seq q =>
          cases ht
          obtain ⟨O₂, o₂, hd₂, hn, hc, hk⟩ := hk
          exact ⟨A, O₂, o₂, hn A hl, hd₂, hp, hk⟩
        | loop p =>
          cases ht
          obtain ⟨O₂, o₂, hd₂, hn, hc, hk⟩ := hk
          obtain ⟨A', O₃, o₃, e', hs', hle', hd₃, hj₃, O₄, hj₄, hb, hc₄⟩ := (hn A hl).inv
          exact ⟨A', O₄, o₃, hj₄, hd₃ hd₂, e' _ _ hp, O₃, o₃, hd₃ hd₂,
            fun B hB => .conseq (hb B hB) hj₃ (.refl _) fun _ h => h, hc₄, hk.mono hle'⟩
        | block ℓ x =>
          cases ht
          obtain ⟨O₂, hn, -, -, hk⟩ := hk
          obtain ⟨B', hB', hs', e'⟩ := hn A hl
          exact done hB' hs' (e' _ _ hp) hk
        | scope A' =>
          cases ht
          obtain ⟨O₂, G, o, hd, hc, hn, hk⟩ := hk
          exact ⟨O₂, hk, .inl ⟨_, o, hn _ A _ hl ⟨_, A', _, rfl, hp, rfl⟩, hd, hc _ A hl _ _ _ rfl hp⟩⟩
        | closing w v A' a t =>
          cases ht
          obtain ⟨O₂, G, o, hd, -, hr, hn, hk⟩ := hk
          exact ⟨O₂, hk, .inl ⟨G, o, hn A hl, hd, hr A hl _ _ _ _ _ rfl rfl hp⟩⟩
        | frame => cases ht
    | seq p q =>
      cases ht
      obtain ⟨O₂, o₁, o₂, h₁, h₂, h₃, hdd⟩ := hl
      exact ⟨A, O₂, o₁, h₁, (hdd hd).1, hp, O₁, o₂, (hdd hd).2, h₂, h₃, hk⟩
    | cond t p q =>
      obtain ⟨side, o₁, o₂, o₃, h₁, h₂, h₃, hdd⟩ := hl
      obtain ⟨hd₁, hd₂, hd₃⟩ := hdd hd
      obtain ⟨b, B, hb, hB, hpB⟩ := h₁ hd₁ _ _ hp
      simp only at hb
      simp only [tauCur, hb, Option.map_some] at ht
      cases ht
      cases b with
      | true => exact ⟨B, O₁, o₂, h₂ B hB, hd₂, hpB, hk⟩
      | false => exact ⟨B, O₁, o₃, h₃ B hB, hd₃, hpB, hk⟩
    | loop p =>
      cases ht
      obtain ⟨O₂, h₁, h₂, h₃⟩ := hl
      exact ⟨A, O₂, o, h₁, hd, hp, O₁, o, hd,
        fun B hB => .conseq (h₂ B hB) hj' (.refl _) fun _ h => h, h₃, hk⟩
    | block ℓ x p =>
      cases ht
      obtain ⟨O₂, h₁, h₂, h₃, h₄⟩ := hl
      exact ⟨A, O₂, o, h₁, hd, hp, O₁, h₂, h₃, h₄, hk⟩
    | edge w p q => cases ht; exact ⟨A, O₁, o, hl, hd, hp, hk⟩
    | exit w eo =>
      obtain ⟨B, hsB, hB, h₁⟩ := hl
      obtain ⟨v, hv, hn, hpB⟩ := h₁ _ _ hp
      cases eo with
      | none =>
        cases ht
        rw [hn rfl] at hpB
        exact ⟨O₁, B, B, hsB, hpB, .refl _, hB, hk⟩
      | some oo =>
        obtain ⟨v', hw, ht⟩ := Option.map_eq_some_iff.1 (show (oo.eval env).map
          (fun v => (env, some v, Cur.leave w, k)) = some (env', pay', cur', k') from ht)
        cases ht
        have := (hv oo rfl).1
        simp only at this
        rw [hw] at this; subst this
        exact ⟨O₁, B, B, hsB, hpB, .refl _, hB, hk⟩
    | intro x oo =>
      obtain ⟨B, hsB, hB, h₁⟩ := hl
      obtain ⟨v, L', hv, hL, hpB⟩ := h₁ hd _ _ hp
      obtain ⟨v', hv', ht⟩ := Option.bind_eq_some_iff.1 (show (oo.eval env).bind _ = _ from ht)
      obtain ⟨k₁, hk₁, ht⟩ := Option.map_eq_some_iff.1 ht
      cases ht
      simp only at hv
      rw [hv] at hv'; cases hv'
      rw [← layersAt_onLexical hb, hk₁] at hL
      cases hL
      exact done hB hsB hpB (onLexical_acceptsAt (f := (·.introduce x)) (fun _ => rfl) hk₁ hk)
    | register a p =>
      obtain ⟨B, hsB, hB, h₁⟩ := hl
      obtain ⟨vs, L', hv, hL, hpB⟩ := h₁ hd _ _ hp
      obtain ⟨v', hv', ht⟩ := Option.bind_eq_some_iff.1 (show (capture env a.prep).bind _ = _ from ht)
      obtain ⟨k₁, hk₁, ht⟩ := Option.map_eq_some_iff.1 ht
      cases ht
      simp only at hv
      rw [hv] at hv'; cases hv'
      rw [← layersAt_onLexical hb, hk₁] at hL
      cases hL
      exact done hB hsB hpB (onLexical_acceptsAt (f := (·.enroll ⟨a, vs, p⟩)) (fun _ => rfl) hk₁ hk)

/-- What the invariant gives at a prepared call (B4.3): the contract of the function, the premise of its rule at this point, and the rest of the evaluation from the fact of the
continuation. -/
theorem holdsAt_call {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st : Shared} {cl : Call} (h : HoldsAt D E m c fr Out b q st)
    (hc : q.cur = .run (.call cl)) : ∃ (K : Pact Θ X) (A B : D.Fact) (O₁ : Outs D), Presented D cl.fn K ∧ D.γ A c (layersAt b q.kont) ⟨q.env, q.pay, st⟩ ∧
      CallOK D c A cl K B ∧ (∀ s, Watched D c A (.call cl K.sig s)) ∧ Kept D c B ∧ O₁ none = some B ∧ AcceptsAt D E m c fr Out O₁ q.kont := by
  unfold HoldsAt at h; rw [hc] at h
  obtain ⟨_, _, _, hj, hd, hp, hk⟩ := h
  obtain ⟨A, O₁, _, e, -, hle, hd', -, K, B, hK, hB, hO, h₁⟩ := hj.inv
  exact ⟨K, A, B, O₁, hK, e _ _ hp, (h₁ (hd' hd)).1, (h₁ (hd' hd)).2, hB, hO, hk.mono hle⟩

/-- What the invariant gives at a prepared launch (B7.3): the contract of the function, the premise of its rule at this point, and the rest of the evaluation from the fact of the continuation. -/
theorem holdsAt_launch {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st : Shared} {cl : Call} {x : Option Nat} (h : HoldsAt D E m c fr Out b q st)
    (hc : q.cur = .run (.launch cl x)) : ∃ (K : Task Θ X) (A B : D.Fact) (O₁ : Outs D), Tasked D cl.fn K ∧ D.γ A c (layersAt b q.kont) ⟨q.env, q.pay, st⟩ ∧
      LaunchOK D m c A cl x K B ∧ (∀ F : Func Θ X, F.sig = K.pact.sig → Watched D c A (.launch cl F)) ∧ Kept D c B ∧ O₁ none = some B ∧ AcceptsAt D E m c fr Out O₁ q.kont := by
  unfold HoldsAt at h; rw [hc] at h
  obtain ⟨_, _, _, hj, hd, hp, hk⟩ := h
  obtain ⟨A, O₁, _, e, -, hle, hd', -, K, B, hK, hB, hO, h₁⟩ := hj.inv
  exact ⟨K, A, B, O₁, hK, e _ _ hp, (h₁ (hd' hd)).1, (h₁ (hd' hd)).2, hB, hO, hk.mono hle⟩

/-- What the invariant gives where the plan of an invocation is complete (B4.6.1): the fact of its normal exit, on the history of the invocation. -/
theorem holdsAt_ending {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st : Shared} (h : HoldsAt D E m c fr Out b q st)
    (hc : q.cur = .run .skip) {I : Invocation} {k : List (Kont Θ X)} (hk : q.kont = .frame I :: k) :
    fr ∧ ∃ B, Out none = some B ∧ D.γ B c b ⟨q.env, q.pay, st⟩ := by
  unfold HoldsAt at h; rw [hc, hk] at h
  obtain ⟨A₀, O₀, o₀, hj, -, hp, hfr, hle₀⟩ := h
  obtain ⟨A, O₁, o, e, -, hle, -, -, hl⟩ := hj.inv
  obtain ⟨B, hB, e'⟩ := (hle.trans hle₀) none A hl
  exact ⟨hfr, B, hB, e' _ _ (e _ _ hp)⟩

/-- What the invariant gives where a control issues a request (B1.7): the request is formed and legal in the current
state, before any observation. That of an O14 does not fail (B2.1.4). The O7 of the epilogue is the boot
control's: the plan says nothing of it. -/
theorem holdsAt_request {P : Program Θ X} {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st : Shared}
    (h : HoldsAt D E m c fr Out b q st) (hnc : ∀ cl, q.cur ≠ .run (.call cl)) (hnl : ∀ cl x, q.cur ≠ .run (.launch cl x)) (hne : q.cur = .run .skip → ¬ q.Ending) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) :
    (reqIface E).Legal c r st ∧ ∀ d, r = .core d → ¬ Fails c d st := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  rcases request_user hu hr with ⟨hd, x, a, f, h', hreq⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨A, p, u, dm, h', hun, hreq, rfl⟩ |
    ⟨w, A, e, t, dm, h', hreq, rfl⟩ | ⟨w, A, u, h', hun, rfl⟩ | ⟨cl, t, h', -, rfl⟩ | ⟨I, k', h', hk', rfl⟩ | ⟨cl, x, t, h', -⟩ | ⟨h₁, h₂, h₃, rfl⟩
  · simp only at h' hreq; subst h'
    obtain ⟨A₀, O₀, o₀, hj, hdis, hp, -⟩ := h
    obtain ⟨A, O₁, o, e, -, -, hd', -, hl⟩ := hj.inv
    have hp := e _ _ hp
    refine ⟨?_, fun d hd₁ => by subst hd₁; exact head_not_fails hreq c st⟩
    rcases hl with ⟨post, o₁, o₂, h₁, -, -, hdd⟩ | ⟨z, args, J, post, G, o₁, o₂, o₃, rfl, -, h₁, -, -, -, hdd⟩
    · obtain ⟨d, hr', hl, -⟩ := (h₁ (hdd (hd' hdis)).1).1 _ _ hp
      simp only at hr'
      rw [hreq] at hr'; cases hr'; exact hl
    · have hx := h₁ (hdd (hd' hdis)).1 (layersAt b k)
      obtain ⟨vs, B, hv, hB, hpB⟩ := hx.entry _ hp
      simp only at hv
      simp only [Head.request, hv, Option.map_some, Option.some.injEq] at hreq
      subst hreq
      exact hx.legal _ _ _ _ hB hpB
  · exact absurd ⟨h₁, h₂, h₃⟩ hx
  · simp only at h' hreq; subst h'
    obtain ⟨hA, F, O₁, o, hj, hdis, hp, -⟩ := h
    obtain ⟨F', O₂, o', e, -, -, hd', -, B, O₃, G, o₀, o₁, o₂, h₁, -, -, -, hdd⟩ := hj.inv
    have he := (h₁ (hdd (hd' hdis)).1).2 _ _ (e _ _ hp)
    rw [hun] at he
    obtain ⟨r', hr', hl, hf, -⟩ := he
    simp only at hr'
    rw [hreq] at hr'; cases hr'
    exact ⟨hl, fun d hd => by cases hd; exact hf⟩
  · simp only at h' hreq; subst h'
    obtain ⟨O₁, hk, ⟨F, o, hj, hdis, hp⟩ | ⟨ht, -⟩⟩ := h
    · obtain ⟨F', O₂, o', e', -, -, hd', -, B, o₁, o₂, h₁, -, hdd⟩ := hj.inv
      obtain ⟨r', hr', hl, -⟩ := (h₁ (hdd (hd' hdis)).1).2 _ _ _ _ rfl rfl (e' _ _ hp)
      simp only at hr'
      rw [hreq] at hr'; cases hr'
      refine ⟨hl, fun d hd => ?_⟩
      cases hd
      cases e <;> obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hreq <;> cases h <;> exact id
    · cases ht
  · simp only at h'; subst h'
    refine ⟨?_, fun d hd => by cases hd; exact id⟩
    obtain ⟨O₁, hk, ⟨F, o, hj, hdis, hp⟩ | ⟨-, hn, -⟩⟩ := h
    · obtain ⟨F', O₂, o', e', -, -, hd', -, M, B, -, -, -, h₁, -⟩ := hj.inv
      exact ((h₁ (hd' hdis)).2 _ _ _ _ rfl hun (e' _ _ hp)).1
    · rw [hun] at hn; cases hn
  · exact absurd h' (hnc _)
  · exact absurd (.inl ⟨I, k', hk'⟩) (hne h')
  · exact absurd h' (hnl _ _)
  · exact absurd (.inr ⟨h₁, h₃⟩) (hne h₂)

/-- The layers of an invocation after its operation `r` (B4.3): the operation is in the history. A form of an extension is not recorded: the represented fragment has none. -/
def noted (c : Nat) (r : Req Θ X) (o : Obs) (st st' : Shared) (b : List (Layer Θ X)) : List (Layer Θ X) := match r with
  | .core d => extend [Rec.of c d o st st'] b
  | .ext _ _ => b

/-- A successful transition of the acting context keeps the invariant and satisfies the duty of its position, for
every admissible observation, and so does a declared failure of an extension (B1.7; B2.1.4, B2.8.1). -/
theorem holdsAt_op {P : Program Θ X} {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} {q : Ctl Θ X} {st : Shared}
    (h : HoldsAt D E m c fr Out b q st) (hnc : ∀ cl, q.cur ≠ .run (.call cl)) (hnl : ∀ cl x, q.cur ≠ .run (.launch cl x)) (hne : q.cur = .run .skip → ¬ q.Ending) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) :
    (∀ o out, (reqIface E).Adm m c r st o → OutRel E c r st o out →
      (∀ y vs, r = .ext y vs → D.Duty c y vs st out) ∧
      (out.retire = false → HoldsAt D E m c fr Out (noted c r o st out.st b) (resume P q out.w) out.st)) ∧
    ∀ y vs lbls st', r = .ext y vs → E.FailTo c y vs st lbls st' →
      HoldsAt D E m c fr Out b (resumeFail q) st' := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  have core : ∀ {dm : Demand Θ}, (∀ o w st', Adm m dm st o → Succ c dm st o w st' →
      HoldsAt D E m c fr Out (noted c (.core dm : Req Θ X) o st st' b) (resume P ⟨ph, env, pay, cur, k, nx⟩ (.done w.1 w.2)) st') →
      (∀ o out, (reqIface E).Adm m c (.core dm) st o → OutRel E c (.core dm) st o out →
        (∀ y vs, (.core dm : Req Θ X) = .ext y vs → D.Duty c y vs st out) ∧
        (out.retire = false → HoldsAt D E m c fr Out (noted c (.core dm : Req Θ X) o st out.st b) (resume P ⟨ph, env, pay, cur, k, nx⟩ out.w) out.st)) ∧
      ∀ y vs lbls st', (.core dm : Req Θ X) = .ext y vs → E.FailTo c y vs st lbls st' →
        HoldsAt D E m c fr Out b (resumeFail ⟨ph, env, pay, cur, k, nx⟩) st' := by
    refine fun h => ⟨fun o out ho hout => ⟨fun _ _ h => (by cases h), fun _ => ?_⟩, fun _ _ _ _ h => by cases h⟩
    obtain ⟨res, hs, hw, -⟩ := hout
    rw [hw]; exact h o res out.st ho hs
  rcases request_user hu hr with ⟨hd, x, alt, fail, h', hreq⟩ | ⟨h₁, h₂, h₃, -⟩ | ⟨A, p, u, dm, h', hun, hreq, rfl⟩ |
    ⟨w, A, e, t, dm, h', hreq, rfl⟩ | ⟨w, A, u, h', hun, rfl⟩ | ⟨cl, t, h', -, rfl⟩ | ⟨I, k', h', hk', rfl⟩ | ⟨cl, x, t, h', -⟩ | ⟨h₁, h₂, h₃, rfl⟩
  · simp only at h' hreq; subst h'
    obtain ⟨A₀, O₀, o₀, hj, hdis, hp, hk⟩ := h
    obtain ⟨A, O₁, o, e, -, hle, hd', -, hst⟩ := hj.inv
    have hp := e _ _ hp
    have hk := hk.mono hle
    have hdis := hd' hdis
    have hres : ∀ e' res, resume P ⟨ph, env, pay, .run (.op hd x alt fail), k, nx⟩ (.done e' res) =
        ⟨ph, bind env x res, pay, .run (match e' with | .normal => .skip | .casFailure => alt), k, nx⟩ := by
      intro e' res
      cases ph <;> first | exact hu.elim | rfl
    rcases hst with ⟨post, o₁, o₂, h₁, h₂, h₃, hdd⟩ |
      ⟨z, args, J, post, G, o₁, o₂, o₃, rfl, hJ, h₁, h₂, h₃, h₄, hdd⟩
    · obtain ⟨hd₁, hd₂⟩ := hdd hdis
      obtain ⟨d, hr', hl, ht⟩ := (h₁ hd₁).1 _ _ hp
      simp only at hr'
      rw [hreq] at hr'; cases hr'
      refine core fun ob res st' ho hs => ?_
      obtain ⟨B, hB, hpB⟩ := ht ob res st' ho hs
      rw [hres]
      cases hres1 : res.1 with
      | normal =>
        rw [hres1] at hB
        obtain ⟨hsB, hO⟩ := h₂ B hB
        exact ⟨B, O₁, [], .skip hsB hO, (fun _ h => by cases h), by rw [noted, ← extend_layersAt]; exact hpB, hk⟩
      | casFailure =>
        rw [hres1] at hB
        exact ⟨B, O₁, o₂, h₃ B hB, hd₂, by rw [noted, ← extend_layersAt]; exact hpB, hk⟩
    · obtain ⟨hd₁, hd₂, hd₃⟩ := hdd hdis
      have hx := h₁ hd₁ (layersAt b k)
      obtain ⟨vs, B, hv, hB, hpB⟩ := hx.entry _ hp
      have hr' : r = .ext z vs := by
        simp only at hv; simp only [Head.request, hv, Option.map_some, Option.some.injEq] at hreq
        exact hreq.symm
      subst hr'
      refine ⟨fun ob out ho hout => ?_, fun y vs' lbls st' h hf => ?_⟩
      · obtain ⟨hduty, hph⟩ := hx.success z vs B _ ob out hB hpB ho hout
        refine ⟨fun y vs' h => by cases h; exact hduty, fun hret => ?_⟩
        have hph := hph hret
        cases hw : out.w with
        | done e' res =>
          rw [hw] at hph
          obtain ⟨B', hB', hpB'⟩ := hph
          rw [hres]
          cases e' with
          | normal =>
            obtain ⟨hsB, hO⟩ := h₂ B' hB'
            exact ⟨B', O₁, [], .skip hsB hO, (fun _ h => by cases h), hpB', hk⟩
          | casFailure => exact ⟨B', O₁, o₂, h₃ B' hB', hd₂, hpB', hk⟩
        | more r' =>
          rw [hw] at hph
          cases r' with
          | core d => exact hph.elim
          | ext y vs' =>
            obtain ⟨B', hB', hpB'⟩ := hph
            refine ⟨B', O₁, o₁ ++ (o₂ ++ o₃), .ext (hJ y vs' B' hB') hJ (fun hd L => ?_) h₂ h₃ h₄,
              by simp only [settled_append]; exact ⟨hd₁, hd₂, hd₃⟩, hpB', hk⟩
            have hx' := h₁ hd L
            exact ⟨fun pt hpt => ⟨vs', B', evalAll_lit _ _, hB', hpt⟩, hx'.legal, hx'.success, hx'.failure⟩
      · cases h
        obtain ⟨B', hB', hpB'⟩ := hx.failure z vs B _ lbls st' hB hpB hf
        exact ⟨B', O₁, o₃, h₄ B' hB', hd₃, hpB', hk⟩
  · exact absurd ⟨h₁, h₂, h₃⟩ hx
  · simp only at h' hreq; subst h'
    refine core fun ob res st' ho hs => ?_
    obtain ⟨hA, F, O₁, o, hj, hdis, hp, hk⟩ := h
    obtain ⟨F', O₂, o', e, -, hle, hd', -, B, O₃, G, o₀, o₁, o₂, h₁, h₂, h₃, h₄, hdd⟩ := hj.inv
    obtain ⟨hd₀, hd₁, hd₂⟩ := hdd (hd' hdis)
    have he := (h₁ hd₀).2 _ _ (e _ _ hp)
    rw [hun] at he
    obtain ⟨r', hr', -, -, he⟩ := he
    simp only at hr'
    rw [hreq] at hr'; cases hr'
    obtain ⟨-, -, hres, -⟩ := succ_effect hs
    obtain ⟨pr, ow, -, hcr⟩ := Activation.created_eq (S := st.S) (o := ob) hun hreq
    rw [← hres] at hcr
    have hA' : (⟨A.id, A.decl, none, [], []⟩ : Activation Θ X).created env res.2 = A.created env res.2 := rfl
    have hp' := he ob res st' ho hs A.id _ _ (hA'.trans hcr)
    have hstep : resume P ⟨ph, env, pay, .opening A p, k, nx⟩ (.done res.1 res.2) =
        ⟨ph, u.designate env st.S.A.length st.S.P.length, pay, .run p,
          .scope { A with unit := some ⟨st.S.P.length, st.S.A.length, ow⟩ } :: k, nx⟩ := by
      cases ph <;> first | exact hu.elim | simp [resume, resumeDone, hcr]
    rw [hstep]
    refine ⟨B, O₃, o₁, h₂, hd₁, ?_, O₂, G, o₂, hd₂, h₃, h₄, hk.mono hle⟩
    show D.γ B c (.opened { A with unit := some ⟨st.S.P.length, st.S.A.length, ow⟩ } :: layersAt (extend _ b) k) _
    rw [hA, ← extend_layersAt]; exact hp'
  · simp only at h' hreq; subst h'
    refine core fun ob res st' ho hs => ?_
    have hstep : resume P ⟨ph, env, pay, .close w A (.fin e :: t), k, nx⟩ (.done res.1 res.2) =
        ⟨ph, env, pay, .close w A t, k, nx⟩ := by cases ph <;> first | exact hu.elim | rfl
    rw [hstep]
    obtain ⟨O₁, hk, ⟨F, o, hj, hdis, hp⟩ | ⟨ht, -⟩⟩ := h
    · obtain ⟨F', O₂, o', e', -, hle, hd', -, B, o₁, o₂, h₁, h₂, hdd⟩ := hj.inv
      obtain ⟨hd₁, hd₂⟩ := hdd (hd' hdis)
      obtain ⟨r', hr', -, hn⟩ := (h₁ hd₁).2 _ _ _ _ rfl rfl (e' _ _ hp)
      simp only at hr'
      rw [hreq] at hr'; cases hr'
      exact ⟨O₂, hk.mono hle, .inl ⟨B, o₂, h₂, hd₂, by rw [noted, ← extend_layersAt]; exact hn ob res st' ho hs⟩⟩
    · cases ht
  · simp only at h'; subst h'
    refine core fun ob res st' ho hs => ?_
    have hstep : resume P ⟨ph, env, pay, .close w A [], k, nx⟩ (.done res.1 res.2) =
        ⟨ph, env, pay, .close w { A with unit := none } [], k, nx⟩ := by
      cases ph <;> first | exact hu.elim | rfl
    rw [hstep]
    obtain ⟨O₁, hk, ⟨F, o, hj, hdis, hp⟩ | ⟨-, hn, -⟩⟩ := h
    · obtain ⟨F', O₂, o', e', -, hle, hd', -, M, B, hM, hB, hO, h₁, -, h₂⟩ := hj.inv
      exact ⟨O₂, hk.mono hle, .inr ⟨rfl, rfl, M, B, hM, hB, hO, h₂, by
        rw [noted, ← extend_layersAt]; exact ((h₁ (hd' hdis)).2 _ _ _ _ rfl hun (e' _ _ hp)).2 ob res st' hs⟩⟩
    · rw [hun] at hn; cases hn
  · exact absurd h' (hnc _)
  · exact absurd (.inl ⟨I, k', hk'⟩) (hne h')
  · exact absurd h' (hnl _ _)
  · exact absurd (.inr ⟨h₁, h₃⟩) (hne h₂)

/-! ## The invariant without an invocation

A control that serves no invocation, when no function of the program has a contract: no call has a rule, or it has no target (B1.7, B4.3). -/

variable (D E m c) in
/-- A fact of the current code holds for the control `q` in the shared state `st`, and the rest of its evaluation is
derived (B1.7). -/
abbrev Holds (Out : Outs D) (q : Ctl Θ X) (st : Shared) : Prop := HoldsAt D E m c False Out [] q st

/-- The permitted interference keeps the invariant (B1.7: stability after every permitted interference). -/
theorem holds_rely {Out : Outs D} {q : Ctl Θ X} {st st' : Shared} (h : Holds D E m c Out q st)
    (hr : D.rely c st st') : Holds D E m c Out q st' := holdsAt_rely h hr

theorem onLexical_accepts {Out : Outs D} {f : Activation Θ X → Activation Θ X} (hf : ∀ A, (f A).decl = A.decl)
    {k k' : List (Kont Θ X)} {O₁ : Outs D} (h : onLexical f k = some k') (hk : Accepts D E m c Out O₁ k) : Accepts D E m c Out O₁ k' :=
  onLexical_acceptsAt hf h hk

/-- The fact at the landing of a transfer on its block (B1.2, B1.7): the payload is bound, and the continuation is derived. -/
theorem holds_landing {Out : Outs D} {q : Ctl Θ X} {st : Shared} (h : Holds D E m c Out q st) {w : Way} {ℓ : Nat}
    {x : Option Nat} {k : List (Kont Θ X)} (hc : q.cur = .leave w) (hk : q.kont = .block ℓ x :: k)
    (hw : w.target = ℓ) : ∃ (O₂ : Outs D) (B : D.Fact), O₂ none = some B ∧ Kept D c B ∧
      D.γ B c (layersOf k) ⟨bind q.env x q.pay, none, st⟩ ∧ Accepts D E m c Out O₂ k := holdsAt_landing h hc hk hw

theorem holds_tau {Out : Outs D} {q q' : Ctl Θ X} {st : Shared} (h : Holds D E m c Out q st)
    (ht : tauStep q = some q') : Holds D E m c Out q' st := holdsAt_tau (.inl rfl) h ht

/-- Without contract, no call is derived. -/
theorem holds_call {Out : Outs D} {q : Ctl Θ X} {st : Shared} {cl : Call} (hN : D.Bare) (h : Holds D E m c Out q st)
    (hc : q.cur = .run (.call cl)) : False := by
  obtain ⟨K, _, _, _, -, hp, hok, -⟩ := holdsAt_call h hc
  obtain ⟨_, -, ⟨f, -, hK, -⟩, -⟩ := hok _ _ hp
  rw [(hN f).1] at hK; cases hK

variable (D) in
/-- No function of the program has a contract in the domain: the case of a program without functions, whatever the domain is. -/
def Unbound (P : Program Θ X) : Prop := ∀ f, (D.pacts f = none ∧ D.tasks f = none) ∨ P.resolve f = none

/-- A derived control that issues a request is at no launch. -/
theorem holds_unlaunched {P : Program Θ X} {Out : Outs D} {q : Ctl Θ X} {st : Shared} (hN : Unbound D P) (h : Holds D E m c Out q st)
    (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r) (cl : Call) (x : Option Nat) : q.cur ≠ .run (.launch cl x) := by
  intro hc
  obtain ⟨K, _, _, _, -, hp, hok, -⟩ := holdsAt_launch h hc
  obtain ⟨_, f, -, hf, hK, -⟩ := hok _ _ hp
  rcases hN f with h' | h'
  · rw [h'.2] at hK; cases hK
  · rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
      ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨cl', x', t, h, he, -⟩ | ⟨-, h, -⟩ <;> rw [hc] at h <;> cases h
    obtain ⟨h₁, h₂, -⟩ := select_some.1 (launching_some.1 he).1
    cases h₁.symm.trans hf; rw [h'] at h₂; cases h₂

/-- A derived control that issues a request is at no call. -/
theorem holds_uncalled {P : Program Θ X} {Out : Outs D} {q : Ctl Θ X} {st : Shared} (hN : Unbound D P) (h : Holds D E m c Out q st)
    (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r) (cl : Call) : q.cur ≠ .run (.call cl) := by
  intro hc
  obtain ⟨K, _, _, _, -, hp, hok, -⟩ := holdsAt_call h hc
  obtain ⟨_, -, ⟨f, hf, hK, -⟩, -⟩ := hok _ _ hp
  rcases hN f with h' | h'
  · rw [h'.1] at hK; cases hK
  · rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ | ⟨_, _, _, h, -⟩ |
      ⟨cl', t, h, he, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩ <;> rw [hc] at h <;> cases h
    obtain ⟨h₁, h₂, -⟩ := select_some.1 (entering_some.1 he).1
    cases h₁.symm.trans hf; rw [h'] at h₂; cases h₂

/-- A control without invocation whose plan is complete is at the end of none: only the C7 of a created context remains, if there is one (B4.6.1, B7.11). -/
theorem holds_ending {P : Program Θ X} {Out : Outs D} {q : Ctl Θ X} {st : Shared} (h : Holds D E m c Out q st) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hf : r ≠ .core .finish) (hc : q.cur = .run .skip) (he : q.Ending) : False := by
  rcases he with ⟨_, _, hk⟩ | ⟨h₁, h₂⟩
  · exact (holdsAt_ending h hc hk).1
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at h₁ h₂ hc; subst h₁; subst h₂; subst hc
    cases hr; exact hf rfl

theorem holds_request {P : Program Θ X} {Out : Outs D} {q : Ctl Θ X} {st : Shared} (hN : Unbound D P)
    (h : Holds D E m c Out q st) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hf : r ≠ .core .finish) :
    (reqIface E).Legal c r st ∧ ∀ d, r = .core d → ¬ Fails c d st :=
  holdsAt_request h (holds_uncalled hN h hu hr) (holds_unlaunched hN h hu hr) (holds_ending h hu hr hf) hu hr hx

theorem holds_op {P : Program Θ X} {Out : Outs D} {q : Ctl Θ X} {st : Shared} (hN : Unbound D P)
    (h : Holds D E m c Out q st) (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hf : r ≠ .core .finish) :
    (∀ o out, (reqIface E).Adm m c r st o → OutRel E c r st o out →
      (∀ y vs, r = .ext y vs → D.Duty c y vs st out) ∧
      (out.retire = false → Holds D E m c Out (resume P q out.w) out.st)) ∧
    ∀ y vs lbls st', r = .ext y vs → E.FailTo c y vs st lbls st' →
      Holds D E m c Out (resumeFail q) st' := by
  have := holdsAt_op h (holds_uncalled hN h hu hr) (holds_unlaunched hN h hu hr) (holds_ending h hu hr hf) hu hr hx
  cases r <;> exact this

/-! ## Local correctness -/

variable (D E m c) in
/-- The premises of `derive_sound` at the start of a plan: those of `Entry`, with no layer (B1.7). -/
structure Starts (A : D.Fact) (p : Plan Θ X) (Out : Outs D) (σ₀ : Config (Ctl Θ X)) : Prop where
  derived : ∃ O, Derives D E m c A (.run p) Out O ∧ Settled D O
  live : ControlLive σ₀
  control : ∃ q₀, σ₀.Q c = some q₀ ∧ q₀.phase.User ∧ q₀.cur = .run p ∧ q₀.kont = [] ∧
    D.γ A c [] ⟨q₀.env, q₀.pay, σ₀.st⟩

/-- A completed plan issues no request but the O7 of the epilogue (B1.6), and those of the end of its invocation
(B4.6.1). -/
theorem request_skip {P : Program Θ X} {q : Ctl Θ X} {r : Req Θ X} (hr : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hu : q.phase.User := by assumption) :
    q.cur = .run .skip → q.Ending := user_ending hu hr hx

/-- The invariant of `derive_sound` along the prefixes of context `c`. After the epilogue of the entry, or the delivery of its
status (B5.9.1), the control is the boot control again, of which the plan says nothing. -/
theorem localRun_holds {P : Program Θ X} (hN : Unbound D P) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) (hr : LocalRun (D.at []) E m c P σ₀ σ) :
    ControlLive σ ∧ ∀ q, σ.Q c = some q →
      (q.phase.User ∧ Holds D E m c Out q σ.st) ∨ q.phase = .returned ∨ q.phase = .completed ∨ (q.phase = .delivered ∧ P.status ≠ none) := by
  induction hr with
  | refl =>
    obtain ⟨⟨O, hj, hd⟩, hl, q₀, hq₀, hu, hc, hk, hp⟩ := h₀
    refine ⟨hl, fun q hq => .inl ⟨?_, ?_⟩⟩ <;> rw [hq₀] at hq <;> cases hq
    · exact hu
    · unfold Holds HoldsAt; rw [hc]
      exact ⟨A, Out, O, hj, hd, by rw [hk]; exact hp, by rw [hk]; exact .refl _⟩
  | env _ hq hrel hl ih =>
    refine ⟨hl, fun q hq' => ?_⟩
    rw [hq] at hq'
    rcases ih.2 q hq' with ⟨hu, hg⟩ | h
    · exact .inl ⟨hu, holds_rely hg hrel⟩
    · exact .inr h
  | @own σ₁ σ₂ a _ hst hctx ih =>
    obtain ⟨hl, ih⟩ := ih
    refine ⟨controlLive_step hE hl hst, fun q' hq' => ?_⟩
    cases hst with
    | @tau d q q₁ hq ht =>
      cases hctx
      simp only [Act.ctx] at hq hq' ih ⊢
      have : q' = q₁ := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this
      rcases ih q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
      · exact .inl ⟨by rw [tauStep_phase ht]; exact hu, holds_tau hg ht⟩
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
      · simp [tauStep, h, Phase.User] at ht
    | @complete q hq _ =>
      cases hctx
      simp only [Act.ctx] at hq'
      have : q' = { q with phase := .completed } := by
        simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this; exact .inr (.inr (.inl rfl))
    | @failed d q x args lbls st' hq hr hf =>
      cases hctx
      simp only [Act.ctx] at hq hq' ih ⊢
      have : q' = resumeFail q := by simpa [Config.next, CtlChange.apply, setAt] using hq'.symm
      subst this
      rcases ih q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
      · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
        · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          obtain ⟨h₁, h₂, h₃⟩ := hx
          simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr
        · refine .inl ⟨?_, (holds_op hN hg hu hr hx nofun).2 _ _ _ _ rfl hf⟩
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          cases cur with
          | run p => cases p <;> exact hu
          | _ => exact hu
      · simp [request, h] at hr
      · simp [request, h] at hr
      · cases (delivered_ask h hr).2.2
    | @op d q r o out hq hr ho hout =>
      cases hctx
      have hself : out.retire = false ∧ q' = resume P q out.w := by
        have h' := (next_self hE hl hq hr hout (st := out.st)).symm.trans hq'
        cases hrt : out.retire with
        | false => rw [hrt] at h'; exact ⟨rfl, (Option.some.inj h').symm⟩
        | true => rw [hrt] at h'; cases h'
      obtain ⟨hnr, rfl⟩ := hself
      have hf : r ≠ .core .finish := by
        rintro rfl
        obtain ⟨-, -, -, -, -, hrt⟩ := hout
        rw [hrt] at hnr; cases hnr
      rcases ih q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
      · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
        · have : r = .core P.epilogue := by
            obtain ⟨h₁, h₂, h₃⟩ := hx
            obtain ⟨ph, env, pay, cur, k, nx⟩ := q
            simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr; rfl
          subst this
          obtain ⟨res, -, hw, -⟩ := hout
          rw [hw, resume, resume_epilogue hx]
          cases hs : P.status with
          | none => exact .inr (.inl (by simp))
          | some t => exact .inr (.inr (.inr ⟨by simp, nofun⟩))
        · exact .inl ⟨by rw [(resume_phase hu (request_skip hr hx) out.w).1]; exact hu,
            ((holds_op hN hg hu hr hx hf).1 o out ho hout).2 hnr⟩
      · simp [request, h] at hr
      · simp [request, h] at hr
      · obtain rfl := (delivered_ask h hr).2.2
        obtain ⟨res, -, hw, -⟩ := hout
        rw [hw, resume, resume_delivered h]
        exact .inr (.inl rfl)

/-- The request of a user control outside the end of a plan is that of its active evaluation (B1.1.7). -/
theorem request_of {P : Program Θ X} {ph : Phase} {env : Env} {pay : Option LVal} {cur : Cur Θ X}
    {k : List (Kont Θ X)} {nx : Nat} {r : Req Θ X} (hu : ph.User) (hr : (match cur with
      | .run (.op h _ _ _) => h.request env
      | .opening A _ => (A.decl.unit.bind (·.request env)).map .core
      | .close _ _ (.fin e :: _) => (e.request env).map .core
      | .close _ A [] => A.unit.map fun u => .core (.free u.root u.auth)
      | _ => none) = some r) : ∃ r, request P ⟨ph, env, pay, cur, k, nx⟩ = some r := by
  refine ⟨r, ?_⟩
  rw [← hr]
  cases ph with
  | entry | body =>
    cases cur with
    | run p => cases p <;> first | rfl | cases hr
    | leave => rfl
    | opening => rfl
    | close w A t => cases t with
      | nil => rfl
      | cons a t => cases a <;> rfl
  | _ => exact hu.elim

/-- What `derive_sound` establishes for a control `q` of context `c` that evaluates a derived plan (B1.7). -/
structure Assured (D : Dom Θ X) (E : Ext Θ X) (m : Mach) (P : Program Θ X) (c : Nat) (Out : Outs D)
    (σ : Config (Ctl Θ X)) (q : Ctl Θ X) : Prop where
  /-- A fact of the current code holds, and the rest is derived from it. -/
  holds : Holds D E m c Out q σ.st
  /-- Every request of the control is legal, but that of the epilogue of the entry and the C7 of a created context (B7.11), which come after the plan: the operations of the plan, the O14
  of a unit, the ends of rights of a closing and the O13 of a unit. -/
  legal : ∀ r, request P q = some r → ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) → r ≠ .core .finish →
    (reqIface E).Legal c r σ.st
  /-- No represented request fails: the provider of an automatic unit satisfies its O14 (B2.1.4). The declared
  failures of an extension remain. -/
  noFail : ∀ d, request P q = some (.core d) → ¬ Fails c d σ.st
  /-- No illegal request is pending, unless it is that of the epilogue of the entry, or the C7 of a created context after its plan (B7.11). -/
  noReject : Pending P E σ c .reject → (q.phase = .entry ∨ q.phase = .body) ∧ q.cur = .run .skip ∧ q.kont = []
  /-- The control is not stuck on a local head: without a local step it issues a request, is at a stop, or is at an
  exit of the whole plan. -/
  local_ : tauStep q = none → (∃ r, request P q = some r) ∨ q.cur = .run .trap ∨
    (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w))
  /-- The normal exit has a fact, which holds; every activation is closed. -/
  normal : q.cur = .run .skip → q.kont = [] → ∃ B, Out none = some B ∧ D.γ B c [] ⟨q.env, q.pay, σ.st⟩
  /-- Each transfer that leaves the plan has a fact, which holds with its payload, for its reason and its edge. -/
  transfer : ∀ w, q.cur = .leave w → q.kont = [] →
    ∃ B, Out (some w) = some B ∧ D.γ B c [] ⟨q.env, q.pay, σ.st⟩

/-- The control is not stuck on a local head (B1.7): without a local step it issues a request, is at a stop, at a call or a launch that has a contract, at an exit of the whole plan, or at a
transfer that leaves its invocation, which has then a fact. -/
theorem holdsAt_local {P : Program Θ X} {fr : Prop} {Out : Outs D} {b : List (Layer Θ X)} (hb : Grounded b) {q : Ctl Θ X} {st : Shared} (hg : HoldsAt D E m c fr Out b q st)
    (hu : q.phase.User) (ht : tauStep q = none) : (∃ r, request P q = some r) ∨ q.cur = .run .trap ∨ (∃ cl K, q.cur = .run (.call cl) ∧ ∃ f, cl.fn.target q.env = some f ∧ D.pacts f = some K) ∨
      (∃ cl x K, q.cur = .run (.launch cl x) ∧ ∃ f, cl.fn.target q.env = some f ∧ D.tasks f = some K) ∨ (q.kont = [] ∧ (q.cur = .run .skip ∨ ∃ w, q.cur = .leave w)) ∨ ∃ w I k, q.cur = .leave w ∧ q.kont = .frame I :: k ∧ fr ∧ ∃ B, Out (some w) = some B := by
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  have ht₀ := ht
  have ht : tauCur env pay cur k = none := tauCur_none hu ht
  cases cur with
  | opening A p =>
    obtain ⟨hA, F, O₁, o, hj, hdis, hp, -⟩ := hg
    obtain ⟨F', O₂, o', e, -, -, hd', -, B, O₃, G, o₀, o₁, o₂, h₁, -, -, -, hdd⟩ := hj.inv
    cases hun : A.decl.unit with
    | none => simp [tauCur, hun] at ht
    | some u =>
      have he := (h₁ (hdd (hd' hdis)).1).2 _ _ (e _ _ hp)
      rw [hun] at he
      obtain ⟨r, hr, -⟩ := he
      simp only at hr
      exact .inl (request_of (r := .core r) hu (by simp [hun, hr]))
  | close w A t =>
    obtain ⟨O₁, hk, ⟨F, o, hj, hdis, hp⟩ | ⟨rfl, hn, -⟩⟩ := hg
    · cases t with
      | nil =>
        cases hun : A.unit with
        | none => simp [tauCur, hun] at ht
        | some u => exact .inl (request_of (r := .core (.free u.root u.auth)) hu (by simp [hun]))
      | cons a t => cases a with
        | act a => cases ht
        | fin ee =>
          obtain ⟨F', O₂, o', e', -, -, hd', -, B, o₁, o₂, h₁, -, hdd⟩ := hj.inv
          obtain ⟨r', hr', -⟩ := (h₁ (hdd (hd' hdis)).1).2 _ _ _ _ rfl rfl (e' _ _ hp)
          simp only at hr'
          exact .inl (request_of (r := .core r') hu (by simp [hr']))
    · simp [tauCur, hn] at ht
  | leave w =>
    cases k with
    | nil => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inr ⟨w, rfl⟩⟩))))
    | cons f k =>
      cases f with
      | seq q | loop q | scope => cases ht
      | block ℓ x => by_cases hℓ : w.target = ℓ <;> simp [tauCur, hℓ] at ht
      | closing =>
        obtain ⟨O₁, A, B, -, -, -, hB, _, _, _, -, hx, -⟩ := hg
        rw [hx w] at hB; cases hB
      | frame I =>
        obtain ⟨O₁, A, B, -, -, -, hB, hfr, hle⟩ := hg
        obtain ⟨B', hB', -⟩ := hle _ _ hB
        exact .inr (.inr (.inr (.inr (.inr ⟨w, I, k, rfl, rfl, hfr, B', hB'⟩))))
  | run p =>
    obtain ⟨A₀, O₀, o₀, hj, hd, hp, hk⟩ := hg
    obtain ⟨A, O₁, o, e, -, -, hd', -, hl⟩ := hj.inv
    have hp := e _ _ hp
    have hd := hd' hd
    cases p with
    | op h x alt fail =>
      refine .inl ?_
      rcases hl with ⟨post, o₁, o₂, h₁, -, -, hdd⟩ | ⟨z, args, J, post, G, o₁, o₂, o₃, rfl, -, h₁, -, -, -, hdd⟩
      · obtain ⟨d, hr, -⟩ := (h₁ (hdd hd).1).1 _ _ hp
        exact request_of (r := .core d) hu hr
      · obtain ⟨vs, B, hv, -⟩ := (h₁ (hdd hd).1 _).entry _ hp
        simp only at hv
        exact request_of (r := .ext z vs) hu (by simp [Head.request, hv])
    | trap => exact .inr (.inl rfl)
    | skip =>
      cases k with
      | nil => exact .inr (.inr (.inr (.inr (.inl ⟨rfl, .inl rfl⟩))))
      | cons f k => cases f with
        | frame I => cases ph <;> first | exact hu.elim | exact .inl ⟨_, rfl⟩
        | _ => cases ht
    | seq | loop | block | edge => cases ht
    | launch cl x =>
      obtain ⟨K, _, -, -, -, hok⟩ := hl
      obtain ⟨_, f, -, hf, hK, -⟩ := (hok hd).1 _ _ hp
      exact .inr (.inr (.inr (.inl ⟨cl, x, K, rfl, f, hf, hK⟩)))
    | call cl =>
      obtain ⟨K, _, -, -, -, hok⟩ := hl
      obtain ⟨_, -, ⟨f, hf, hK, -⟩, -⟩ := (hok hd).1 _ _ hp
      exact .inr (.inr (.inl ⟨cl, K, rfl, f, hf, hK⟩))
    | scope d p =>
      have := (tauStep_iff.2 ⟨hu, .inl ⟨d, p, rfl, rfl⟩⟩).symm.trans ht₀
      cases this
    | cond t p q =>
      obtain ⟨side, o₁, o₂, o₃, h₁, -, -, hdd⟩ := hl
      obtain ⟨b, B, hb, -⟩ := h₁ (hdd hd).1 _ _ hp
      simp only at hb
      simp [tauCur, hb] at ht
    | exit w eo =>
      obtain ⟨B, -, -, h₁⟩ := hl
      obtain ⟨v, hv, -⟩ := h₁ _ _ hp
      cases eo with
      | none => cases ht
      | some oo =>
        obtain ⟨h₁, h₂⟩ := hv oo rfl
        simp only at h₁
        have ht : (oo.eval env).map (fun v => (env, some v, (Cur.leave w : Cur Θ X), k)) = none := ht
        rw [h₁] at ht
        cases v with
        | none => exact absurd rfl h₂
        | some v => cases ht
    | intro x oo =>
      obtain ⟨B, -, -, h₁⟩ := hl
      obtain ⟨v, L', hv, hL, -⟩ := h₁ hd _ _ hp
      simp only at hv
      rw [← layersAt_onLexical hb] at hL
      obtain ⟨k', hk', -⟩ := Option.map_eq_some_iff.1 hL
      simp [tauCur, hv, hk'] at ht
    | register a p =>
      obtain ⟨B, -, -, h₁⟩ := hl
      obtain ⟨v, L', hv, hL, -⟩ := h₁ hd _ _ hp
      simp only at hv
      rw [← layersAt_onLexical hb] at hL
      obtain ⟨k', hk', -⟩ := Option.map_eq_some_iff.1 hL
      simp [tauCur, hv, hk'] at ht

theorem holds_assured {P : Program Θ X} (hN : D.Bare) {Out : Outs D} {σ : Config (Ctl Θ X)} {q : Ctl Θ X}
    (hq : σ.Q c = some q) (hu : q.phase.User) (hg : Holds D E m c Out q σ.st) : Assured D E m P c Out σ q := by
  have hN' : Unbound D P := fun f => .inl (hN f)
  refine ⟨hg, fun r hr hx hf => (holds_request hN' hg hu hr hx hf).1, fun d hr => ?_, ?_, fun ht => ?_, fun hc hk => ?_,
    fun w hc hk => ?_⟩
  · by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
    · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      obtain ⟨h₁, h₂, h₃⟩ := hx
      simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr
      exact epilogue_not_fails P c σ.st
    · by_cases hf : d = .finish
      · subst hf; exact id
      · exact (holds_request hN' hg hu hr hx fun h => hf (Req.core.inj h)).2 d rfl
  · rintro ⟨q', r, hq', hr, hrej⟩
    rw [hq] at hq'; cases hq'
    by_cases hf : r = .core .finish
    · subst hf; exact ⟨.inr (finish_end hr).1, (finish_end hr).2⟩
    · have := Classical.byContradiction fun hx => hrej (holds_request hN' hg hu hr hx hf).1
      exact ⟨.inl this.1, this.2⟩
  · rcases holdsAt_local (P := P) (.inl rfl) hg hu ht with h | h | ⟨cl, K, -, h⟩ | ⟨cl, x, K, -, h⟩ | h | ⟨_, _, _, -, -, h, -⟩
    · exact .inl h
    · exact .inr (.inl h)
    · obtain ⟨_, -, h⟩ := h; rw [(hN _).1] at h; cases h
    · obtain ⟨_, -, h⟩ := h; rw [(hN _).2] at h; cases h
    · exact .inr (.inr h)
    · exact h.elim
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc hk; subst hc; subst hk
    obtain ⟨A₀, O₀, o₀, hj, -, hp, hk⟩ := hg
    obtain ⟨A, O₁, o, e, -, hle, -, -, hl⟩ := hj.inv
    obtain ⟨B, hB, e'⟩ := (hle.trans hk) none A hl
    exact ⟨B, hB, e' _ _ (e _ _ hp)⟩
  · obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    simp only at hc hk; subst hc; subst hk
    obtain ⟨O₁, A, B, -, hp, e, hB, hk⟩ := hg
    obtain ⟨B', hB', e'⟩ := hk (some w) B hB
    exact ⟨B', hB', e' _ _ (e _ _ hp)⟩

/-- B1.7: from a derivation whose obligations are discharged, on every prefix of context `c`, a fact of the current
position holds, every request of the control is formed and legal, no O14 of a unit fails, no `PendingReject` is
reached, and each exit taken has its fact. The premises are those of the rules at each point; none assumes
the legality of a reached request. -/
theorem derive_sound {P : Program Θ X} (hN : D.Bare) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) (hr : LocalRun (D.at []) E m c P σ₀ σ)
    {q : Ctl Θ X} (hq : σ.Q c = some q) (hu : q.phase.User) : Assured D E m P c Out σ q := by
  rcases (localRun_holds (fun f => .inl (hN f)) hE h₀ hr).2 q hq with ⟨-, hg⟩ | h | h | ⟨h, -⟩
  · exact holds_assured hN hq hu hg
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim

/-- With the epilogue of the entry (B1.6, B1.7): when the fact of the normal exit makes the request of the epilogue
legal, no `PendingReject` of context `c` is reached at all. For a created context, this fact makes its C7 legal (B7.11). The program declares no status: for one with a status, see `accepted_run`. -/
theorem derive_no_reject {P : Program Θ X} (hst : P.status = none) (hN : D.Bare) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀)
    (hx : ∀ B, Out none = some B → ∀ pt, D.γ B c [] pt → Legal c (.bootExit : Demand Θ) pt.st)
    (hy : ∀ q, σ.Q c = some q → q.phase = .body → ∀ B, Out none = some B → ∀ pt, D.γ B c [] pt → Legal c (.finish : Demand Θ) pt.st)
    (hr : LocalRun (D.at []) E m c P σ₀ σ) : ¬ Pending P E σ c .reject := by
  intro hp
  obtain ⟨q, r, hq, hreq, hrej⟩ := id hp
  rcases (localRun_holds (fun f => .inl (hN f)) hE h₀ hr).2 q hq with ⟨hu, hg⟩ | h | h | ⟨-, h⟩
  · have hs := holds_assured (P := P) hN hq hu hg
    obtain ⟨h₁, h₂, h₃⟩ := hs.noReject hp
    obtain ⟨B, hB, hpt⟩ := hs.normal h₂ h₃
    rcases h₁ with h₁ | h₁
    · have : r = .core .bootExit := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
        cases hreq; rw [epilogue_none hst]
      subst this
      exact hrej (hx B hB _ hpt)
    · have hy := hy q hq h₁ B hB _ hpt
      have : r = .core .finish := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
        cases hreq; rfl
      subst this
      exact hrej hy
  · simp [request, h] at hreq
  · simp [request, h] at hreq
  · exact absurd hst h

/-- On every prefix, each request of a derived control is legal and no represented one fails, in every domain that gives no contract to a function of the
program (B1.7). -/
theorem derive_requests {P : Program Θ X} (hN : Unbound D P) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) (hr : LocalRun (D.at []) E m c P σ₀ σ)
    {q : Ctl Θ X} (hq : σ.Q c = some q) (hu : q.phase.User) {r : Req Θ X} (hreq : request P q = some r)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hf : r ≠ .core .finish) :
    (reqIface E).Legal c r σ.st ∧ ∀ d, r = .core d → ¬ Fails c d σ.st := by
  rcases (localRun_holds hN hE h₀ hr).2 q hq with ⟨-, hg⟩ | h | h | ⟨h, -⟩
  · exact holds_request hN hg hu hreq hx hf
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim
  · rw [h] at hu; exact hu.elim

/-- Row "Calls, actions and creation" (B1.7): each successful phase of a compound form satisfies the obligation of
its position, on every prefix. -/
theorem derive_duty {P : Program Θ X} (hN : Unbound D P) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) (hr : LocalRun (D.at []) E m c P σ₀ σ)
    {q : Ctl Θ X} (hq : σ.Q c = some q) {y : X} {vs : List LVal} (hreq : request P q = some (.ext y vs))
    {o : Obs} {out : ControlFlow.Out Θ X} (ho : E.Adm m c y vs σ.st o) (hs : E.Succ c y vs σ.st o out) :
    D.Duty c y vs σ.st out := by
  rcases (localRun_holds hN hE h₀ hr).2 q hq with ⟨hu, hg⟩ | h | h | ⟨h, -⟩
  · refine ((holds_op (P := P) hN hg hu hreq (fun hx => ?_) nofun).1 o out ho hs).1 y vs rfl
    obtain ⟨ph, env, pay, cur, k, nx⟩ := q
    obtain ⟨h₁, h₂, h₃⟩ := hx
    simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hreq
  · simp [request, h] at hreq
  · simp [request, h] at hreq
  · cases (delivered_ask h hreq).2.2

/-- A wait (B1.3, B1.7): under permitted interference a waiting request is kept with its operands, stays legal, and
is classified again on the new state. -/
theorem derive_wait {P : Program Θ X} (hN : D.Bare) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ σ' : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) (hr : LocalRun (D.at []) E m c P σ₀ σ)
    {q : Ctl Θ X} {r : Req Θ X} (hq : σ.Q c = some q) (hreq : request P q = some r) (hu : q.phase.User)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hf : r ≠ .core .finish)
    (hq' : σ'.Q c = σ.Q c) (hrel : D.rely c σ.st σ'.st) (hl : ControlLive σ') :
    σ'.Q c = some q ∧ (reqIface E).Legal c r σ'.st ∧ ∃ k, k ≠ .reject ∧ (reqIface E).HasClass c r σ'.st k := by
  have hleg := (derive_sound hN hE h₀ (.env hr hq' hrel hl) (hq'.trans hq) hu).legal r hreq hx hf
  obtain ⟨k, hk, -⟩ := (reqIface E).class_unique c r σ'.st
  refine ⟨hq'.trans hq, hleg, k, ?_, hk⟩
  rintro rfl; exact hk hleg

/-! ## Local correctness on the executions of a program -/

theorem Starts.registered {A : D.Fact} {p : Plan Θ X} {Out : Outs D} {σ₀ : Config (Ctl Θ X)}
    (h : Starts D E m c A p Out σ₀) : lifeOf σ₀.st.S c ≠ none := by
  obtain ⟨-, hl, q₀, hq, -⟩ := h
  rw [live_iff_life.1 ((hl c).1 (by rw [hq]; simp))]; simp

/-- On every finite prefix of an execution of the program in which the other contexts respect the rely (B1.7). -/
theorem derive_run {P : Program Θ X} (hN : D.Bare) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ₀ σ : Config (Ctl Θ X)} (h₀ : Starts D E m c A p Out σ₀) {h : List (Config (Ctl Θ X) × Act Θ X)}
    (hr : Run (Step P E m) (.running σ₀) h (.running σ)) (hR : Respects (D.at []) c h (.running σ))
    {q : Ctl Θ X} (hq : σ.Q c = some q) (hu : q.phase.User) : Assured D E m P c Out σ q :=
  derive_sound hN hE h₀ (run_local hE hr rfl .refl h₀.live h₀.registered hR _ rfl) hq hu

/-- Inside a divergent execution (B1.7, row Repetition): the conclusion holds at each of its configurations, without
any termination or fairness. -/
theorem derive_diverges {P : Program Θ X} (hN : D.Bare) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D}
    {σ : Nat → Config (Ctl Θ X)} {a : Nat → Act Θ X} (hd : (sem P E m).Diverges σ a)
    (h₀ : Starts D E m c A p Out (σ 0)) (hR : ∀ n, (a n).ctx ≠ c → D.rely c (σ n).st (σ (n + 1)).st) (n : Nat)
    {q : Ctl Θ X} (hq : (σ n).Q c = some q) (hu : q.phase.User) : Assured D E m P c Out (σ n) q := by
  have key : ∀ n, LocalRun (D.at []) E m c P (σ 0) (σ n) ∧ ControlLive (σ n) ∧ lifeOf (σ n).st.S c ≠ none := by
    intro n
    induction n with
    | zero => exact ⟨.refl, h₀.live, h₀.registered⟩
    | succ n ih =>
      obtain ⟨h₁, h₂, h₃⟩ := ih
      have hl := controlLive_step hE h₂ (hd n)
      refine ⟨?_, hl, step_registered hE (hd n) h₃⟩
      by_cases hc : (a n).ctx = c
      · exact .own h₁ (hd n) hc
      · exact .env h₁ (step_keeps hE (hd n) hc h₃) (hR n hc) hl
  exact derive_sound hN hE h₀ (key n).1 hq hu

/-- Non-derivability (B1.7): a plan that reaches an illegal request, or an O14 that fails, from a concrete start has no
derivation with discharged obligations from a fact that represents this start, whatever the fact domain. The
path is that of the context alone. -/
theorem not_derives {P : Program Θ X} (hN : Unbound D P) (hE : E.Lawful m) {A : D.Fact} {p : Plan Θ X} {Out : Outs D} {O : List D.Ob}
    {σ₀ σ : Config (Ctl Θ X)} {q₀ q : Ctl Θ X} (hl : ControlLive σ₀) (h₀ : σ₀.Q c = some q₀) (hu₀ : q₀.phase.User)
    (hc : q₀.cur = .run p) (hk : q₀.kont = []) (hp : D.γ A c [] ⟨q₀.env, q₀.pay, σ₀.st⟩)
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ₀) h (.running σ))
    (hown : ∀ x ∈ h, x.2.ctx = c) (hq : σ.Q c = some q) (hu : q.phase.User)
    (hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = [])) (hf : request P q ≠ some (.core .finish))
    (hbad : Pending P E σ c .reject ∨ ∃ d, request P q = some (.core d) ∧ Fails c d σ.st) :
    ¬ (Derives D E m c A (.run p) Out O ∧ Settled D O) := by
  rintro ⟨hj, hd⟩
  have hR : ∀ {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}, (∀ x ∈ h, x.2.ctx = c) →
      Respects (D.at []) c h s := by
    intro h s hh
    induction h with
    | nil => trivial
    | cons x h ih =>
      have hx : x.2.ctx = c := hh x (.head _)
      cases h with
      | nil => exact fun hne => absurd hx hne
      | cons y h => exact ⟨fun hne => absurd hx hne, ih fun z hz => hh z (.tail _ hz)⟩
  have hs : Starts D E m c A p Out σ₀ := ⟨⟨O, hj, hd⟩, hl, q₀, h₀, hu₀, hc, hk, hp⟩
  have ha := fun {r} (hreq : request P q = some r) =>
    derive_requests hN hE hs (run_local hE hr rfl .refl hl hs.registered (hR hown) _ rfl) hq hu hreq hx fun e => hf (e ▸ hreq)
  rcases hbad with ⟨q', r, hq', hr, hrej⟩ | ⟨d, hd, hf⟩
  · rw [hq] at hq'; cases hq'
    exact hrej (ha hr).1
  · exact (ha hd).2 d rfl hf

end

/-! ## The plans without scope, action nor authority operation -/

section
variable {D : FactDom Θ X} {E : Ext Θ X} {m : Mach} {c : Nat}

/-- The exits of the judgment without reason, on the ways of the transfers: a target has the same fact for each
reason and each edge. -/
def Exits.outs (O : Exits D) : Outs D.lift
  | none => O .normal
  | some w => O (.transfer w.target)

/-- The coverage of B3.9.1 has no condition on the heads of B1.4 and B1.7. -/
theorem Head.Basic.covered {h : Head Θ X} (hb : h.Basic) (A : Env → Shared → Prop) : NoUncoveredAt m c A h := by
  intro env st _ r hr o w st' _ _
  cases h <;> first
    | exact hb.elim
    | (simp only [Head.request, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hr
       first
        | (cases hr <;> trivial)
        | (obtain ⟨_, _, hr⟩ := hr; first
            | (cases hr <;> trivial)
            | (obtain ⟨_, _, hr⟩ := hr; cases hr <;> trivial)
            | (obtain ⟨_, _, _, _, hr⟩ := hr; cases hr <;> trivial)))

/-- A derivation of `Judge` is one of `Derives` with the same obligations, on facts that say nothing of the layers
(B1.7): `judge_sound` is `derive_sound` on it. -/
theorem JudgeFor.derives {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {O : List D.Ob}
    (h : Judge D E m c A p Out O) : Derives D.lift E m c A (.run p) Out.outs O := by
  have le : ∀ {O₁ O₂ : Exits D}, Carries D c O₁ O₂ → Passes D.lift c O₁.outs O₂.outs := fun h w B hB =>
    let ⟨B', hB', e⟩ := h w.target B hB
    ⟨B', hB', fun _ => e⟩
  induction h with
  | skip hA hO => exact .skip (fun _ => hA) hO
  | core hA hb h₁ h₂ _ ih =>
    exact .core (fun _ => hA) (fun hd => ⟨fun _ => h₁ hd, hb.covered _, [], fun _ _ _ => trivial⟩)
      (fun B hB => ⟨fun _ => (h₂ B hB).1, (h₂ B hB).2⟩) ih
  | ext hA hJ h₁ h₂ _ _ ih ih' =>
    exact .ext (fun _ => hA) (fun y vs B hB _ => hJ y vs B hB) (fun hd _ => h₁ hd)
      (fun B hB => ⟨fun _ => (h₂ B hB).1, (h₂ B hB).2⟩) ih ih'
  | seq hA _ _ h₃ ih ih' => exact .seq (fun _ => hA) ih ih' (le h₃)
  | cond hA h₁ _ _ ih ih' => exact .cond (fun _ => hA) (fun hd _ => h₁ hd) ih ih'
  | loop hA _ h₂ h₃ ih => exact .loop (fun _ => hA) ih (fun B hB _ => h₂ B hB) (le h₃)
  | block hA _ h₂ h₃ h₄ ih =>
    refine .block (fun _ => hA) ih (fun B hB => ?_) (fun w B hw hB => ?_) fun w B hw hB => ?_
    · obtain ⟨B', h₁, h₂, h₃⟩ := h₂ B hB
      exact ⟨B', h₁, fun _ => h₂, fun _ => h₃⟩
    · subst hw
      obtain ⟨B', h₁, h₂, h₃⟩ := h₃ B hB
      exact ⟨B', h₁, fun _ => h₂, fun _ => h₃⟩
    · obtain ⟨B', h₁, h₂⟩ := h₄ w.target B hw hB
      exact ⟨B', h₁, fun _ => h₂⟩
  | exit hA hB hO h => exact .exit (fun _ => hA) (fun _ => hB) hO fun _ => h
  | trap hA => exact .trap (fun _ => hA) fun _ _ _ => trivial
  | conseq he _ hle hsub ih =>
    refine .conseq (fun _ => he) ih (fun w B hB => ?_) hsub
    cases w with
    | none => obtain ⟨B', h₁, h₂⟩ := hle .normal B hB; exact ⟨B', h₁, fun _ => h₂⟩
    | some w => obtain ⟨B', h₁, h₂⟩ := hle (.transfer w.target) B hB; exact ⟨B', h₁, fun _ => h₂⟩

theorem Entry.starts {A : D.Fact} {p : Plan Θ X} {Out : Exits D} {σ₀ : Config (Ctl Θ X)}
    (h : Entry D E m c A p Out σ₀) : Starts D.lift E m c A p Out.outs σ₀ :=
  ⟨let ⟨O, hj, hd⟩ := h.derived; ⟨O, hj.derives, hd⟩, h.live, h.control⟩

end

end Ern.ControlFlow
