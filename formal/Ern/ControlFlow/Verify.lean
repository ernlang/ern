import Ern.ControlFlow.Derive
import Ern.ControlFlow.Governed
import Ern.ControlFlow.Residue
import Ern.ControlFlow.Returning
import Ern.ControlFlow.Site

/-!
# The verification of a function and the acceptance of a program (B1.7, B4.3)

* `Engaged`: one use of a contract: its logical parameters, the context, the operands, and the state before the O6;
* `Implements`: the obligations of a function for one use of its contract, in a fact domain of its choice: the derivation of its prologue and of its body from each state
  that its O6 can give, the relation on every prefix, the permitted stops, the discipline of its result authority, and the legality of its delivery and of its O7 with the
  relation of the outcome;
* `Verified`: these obligations for every use that the contract admits, the calls of the body being judged against the table only;
* `SafeAccepted`: the third judgment: the formation, the sites, the verification of each function against the table on which its clients rely, and the derivation of the
  entry between the requests of the boot control.

None of them mentions an execution of the machine, and none supposes that a request succeeds, nor the safety of a nested execution.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The use of a contract -/

variable (Θ X) in
/-- One use of a contract (B4.3): the logical parameters that the site has chosen, the context, the operands and the state before the O6. They are fixed for the
invocation. -/
structure Engaged where
  pact : Pact Θ X
  lam : pact.Param
  ctx : Nat
  args : Entering
  st : Shared

namespace Engaged
variable (e : Engaged Θ X)

def During (h : Past Θ X) : Prop := e.pact.during e.lam e.ctx e.args e.st h

/-- The stop `i` is permitted after the history `h`: a `trap` if the contract permits it (B4.3), and the exhaustion of the stack in every case, without a field of the contract and
without a possible refusal (B5.7.1). -/
def Halts (h : Past Θ X) : Halt → Prop
  | .trap => e.pact.halts e.lam e.ctx e.args e.st h .trap
  | .exhausted => True
/-- The outcome that the state after the O7 gives (B5.1.1–3): the return, or the alternative that the destination carries. -/
def Gives (st' : Shared) (i : Reply) : Prop := e.pact.sig.Gives e.args st' i

/-- The relation of the outcome (B4.3), with what every contract owes at it: the coverage of what its operations leave by its bound (B4.7.2; B6.9.4), the requirements on an `end self` receiver (B5.6.4), and the effects of the tasks that it has launched (B7.1; B7.10). -/
def Post (W : Crew Θ X) (i : Reply) (h : Past Θ X) (st' : Shared) : Prop := e.pact.post e.lam e.ctx e.args e.st i h st' ∧ e.pact.Settles W e.lam e.ctx e.args e.st i h st'

/-- The O6 of the function `F` for this use (B4.4.2, phase 6). -/
def enter (F : Func Θ X) : Demand Θ := .enter (e.args.ceded F.sig) F.frame

/-- The frame, the first root authority and the first place that its O6 creates (S1 §72; B4.5.1): they are fresh in the state before it. -/
def frame : Nat := e.st.S.nF
def auth : Nat := e.st.S.A.length
def place : Nat := e.st.S.P.length

/-- The O7 after the history `h` is legal, and the state after it gives an outcome with its relation (B4.6.1, steps 4 and 5; B5.1.1). For a function with a channel, the delivered
content carries thus one of the two alternatives. -/
def Leaves (W : Crew Θ X) (h : Past Θ X) (st : Shared) : Prop := Legal e.ctx (.exit : Demand Θ) st ∧
  ∀ o w st', Succ e.ctx (.exit : Demand Θ) st o w st' → ∃ i, e.Gives st' i ∧ e.Post W i (h ++ [Rec.of e.ctx .exit o st st']) st'

end Engaged

/-- The O4 that delivers a result (B4.6.1, step 3). -/
def Delivery.demand (v : Delivery) : Demand Θ := .transfer v.a v.p v.r v.d

/-! ## The obligations of a function -/

/-- **The function `F` implements the use `e` of its contract, in the fact domain `D`** (B4.3; B4.6.1–2). The domain is private to the function: its facts can name the frame.

* `pacts`, `rely`: the nested calls and the launches are judged against the table of the program, its private associations and its created contexts included, and the facts are stable under the interference that it allows;
* `derived`, `settled`, `closed`: the prologue and the body have a derivation, all their alternatives included (B4.5.1–3); no transfer leaves the body but its returns;
* `arrives`: it starts from every state that the O6 can give, under the bindings of the callee and with a history that is this O6;
* `owes`, `during`: each represented point satisfies the relation on the prefixes, on the history of the operations, those of the nested calls included;
* `halts`: a permitted `trap` is one of the contract;
* `answers`: if a task that the invocation has launched may stop the program, directly or by the tasks that it launches, the contract permits this stop while the invocation is open (B1-D01; B5.9.3). A stop of another context is none of its own;
* `guard`: each request that the plan asks is disciplined for the result authority, with the declared routes (B4.6.2), the prologue and the deferred actions included;
* `ends`: at the normal exit, once the operations are separated by steps of the permitted interference only (`Paced`; B7.1), the delivery of the prepared result is legal, once, and gives a stable fact, from which the O7 is legal and gives the relation of the
  outcome. Without a result there is the O7 only (B4.6.1). -/
structure Implements (T : Table Θ X) (E : Ext Θ X) (m : Mach) (F : Func Θ X) (e : Engaged Θ X) (D : Dom Θ X) (A : D.Fact) (Out : Outs D) (O : List D.Ob) : Prop where
  pacts : D.Follows T
  rely : ∀ s s', T.rely e.ctx s s' → D.rely e.ctx s s'
  derived : Derives D E m e.ctx A (.run (F.code e.auth e.place e.args)) Out O
  settled : Settled D O
  closed : ∀ w, Out (some w) = none
  arrives : ∀ o w st, Adm m (e.enter F) e.st o → Succ e.ctx (e.enter F) e.st o w st →
    D.γ A e.ctx [.entered [Rec.of e.ctx (e.enter F) o e.st st]] ⟨F.env e.auth e.place e.args, none, st⟩
  owes : ∀ B L pt, D.γ B e.ctx L pt → D.due L
  during : ∀ L h, .entered h ∈ L → D.due L → e.During h
  halts : ∀ L h, .entered h ∈ L → D.stops L .trap → e.Halts h .trap
  answers : ∀ L h, .entered h ∈ L → D.due L → T.crew.MayTrap h → e.Halts h .trap
  guard : ∀ d ∈ e.args.dest, ∀ k Rs pt, D.guard k Rs e.ctx pt → Disciplined d.1 (pt.st.S.view e.ctx) pt.env k Rs
  ends : ∀ B, Out none = some B → ∀ h pt, D.γ B e.ctx [.entered h] pt → Paced (T.rely e.ctx) e.st h pt.st → match F.delivery e.auth e.place e.args with
    | none => e.Leaves T.crew h pt.st
    | some v => Legal e.ctx (v.demand : Demand Θ) pt.st ∧ ∃ M, Kept D e.ctx M ∧
        (∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ e.ctx (v.demand : Demand Θ) pt.st o w st' →
          D.γ M e.ctx [.entered (h ++ [Rec.of e.ctx v.demand o pt.st st'])] ⟨pt.env, pt.pay, st'⟩) ∧
        ∀ h' pt', D.γ M e.ctx [.entered h'] pt' → Paced (T.rely e.ctx) e.st h' pt'.st → e.Leaves T.crew h' pt'.st

/-- The public signatures of a table (B4.3): those of its contracts, and, for a function that has only a contract of task, that of this contract (B7.1). -/
def Table.sigs (T : Table Θ X) (f : Nat) : Option Sig := ((T.pacts f).map (·.sig)).or ((T.tasks f).map (·.pact.sig))

/-- For a table without contract of task, they are those of its contracts. -/
theorem Table.sigs_plain {T : Table Θ X} (hN : ∀ f, T.tasks f = none) (f : Nat) : T.sigs f = (T.pacts f).map (·.sig) := by unfold Table.sigs; rw [hN f]; exact Option.or_none

/-- **The function `F` is verified against the contract `K`** (B4.3, DS-B4-1): the public signature is that of the contract, the function is formed, the calls of its body come from
formed sites for the signatures of the table, if it has a channel it returns by the constructs of B5.1 only, and it implements each use that the public condition of the O6 and the precondition allow, in every context and state of
the machine. The kernel invariant is that of every reached state. Nothing is supposed of the requests of the function, nor of its nested calls: their contracts are read in the
table, and no safety of a nested execution is a premise. -/
structure Verified (T : Table Θ X) (E : Ext Θ X) (m : Mach) (K : Pact Θ X) (F : Func Θ X) : Prop where
  sig : F.sig = K.sig
  formed : F.Formed
  sited : Sited T.sigs F.body
  channeled : ∀ h ∈ K.sig.channel, ∃ s, F.Channeled h s
  implements : ∀ c lam t st, Admits (Θ := Θ) K.sig c t st → K.pre lam c t st → T.assoc F.name c t st → KInvCA st.S →
    ∃ D A Out O, Implements T E m F ⟨K, lam, c, t, st⟩ D A Out O

/-! ## The obligations of a function that a launch starts (B7.1, B7.11) -/

namespace TaskUse
variable (u : TaskUse)

/-- What can separate the operations of the created context (B7.1; B7.5): the interference of the table, and before the first one the creation itself, which its creator makes from the state `u.before`. -/
def Gap (T : Table Θ X) (d : Demand Θ) (s s' : Shared) : Prop := T.rely u.ctx s s' ∨ s = u.before ∧ ∃ o w, Succ u.creator d u.before o w s'

/-- The creation, for the function `F` (B7.3, step 4). -/
def depart (F : Func Θ X) : Demand Θ := F.departs u.args

end TaskUse

namespace Task
variable (K : Task Θ X) (u : TaskUse)

/-- The relations of the contract at a use (B7.1; B6.15.2). On a prefix: the relation of the contract, the guarantee of each step, and the coverage of what the operations have done so far, since a survivor can meet the task at any moment of its life (B7.9–12); the tasks that it has launched
are declared and answered for in the same way, and each request has been disciplined (`Crew.Governed`; B7.2; B7.33). At the C7: the relation of the end, with what every contract owes at an outcome. -/
structure During (W : Crew Θ X) (h : Past Θ X) : Prop where
  prefix_ : K.pact.during (K.Lam u) u.creator u.args u.before h
  gives : ∀ r ∈ h, K.gives (K.Lam u) u.creator u.args u.before r.pre r.post
  governs : W.Governed u.ctx h
  covers : CoversOwn Θ (K.Bound u) u.before h (lastOf u.before h)
  declares : W.Declares h u.before (K.Bound u)
  answers : W.MayTrap h → K.Halts u h .trap
def Post (W : Crew Θ X) (h : Past Θ X) (st' : Shared) : Prop := K.pact.post (K.Lam u) u.creator u.args u.before .returned h st' ∧ K.pact.Settles W (K.Lam u) u.creator u.args u.before .returned h st'

end Task

/-- **The function `F` implements the use `u` of its contract of task, in the fact domain `D`** (B7.1, B7.5, B7.11): the obligations of `Implements`, for the context that the creation gives. Its history starts empty: the
creation is an operation of the creator. It starts from every state that the creation can give, under the bindings of its initial frame. At the normal exit there is no delivery: the C7 is legal, and gives the relation of the
end, with the guarantee of this last step. -/
structure Undertakes (T : Table Θ X) (E : Ext Θ X) (m : Mach) (F : Func Θ X) (K : Task Θ X) (u : TaskUse) (D : Dom Θ X) (A : D.Fact) (Out : Outs D) (O : List D.Ob) : Prop where
  pacts : D.Follows T
  rely : ∀ s s', T.rely u.ctx s s' → D.rely u.ctx s s'
  derived : Derives D E m u.ctx A (.run (F.served u.auth u.place)) Out O
  settled : Settled D O
  closed : ∀ w, Out (some w) = none
  arrives : ∀ o w st, Adm m (u.depart F) u.before o → Succ u.creator (u.depart F) u.before o w st → D.γ A u.ctx [.entered []] ⟨F.env u.auth u.place u.args, none, st⟩
  owes : ∀ B L pt, D.γ B u.ctx L pt → D.due L
  during : ∀ L h, .entered h ∈ L → D.due L → K.During u T.crew h
  halts : ∀ L h, .entered h ∈ L → D.stops L .trap → K.Halts u h .trap
  ends : ∀ B, Out none = some B → ∀ h pt, D.γ B u.ctx [.entered h] pt → Paced (u.Gap T (u.depart F)) u.before h pt.st → Legal u.ctx (.finish : Demand Θ) pt.st ∧
    ∀ o w st', Succ u.ctx (.finish : Demand Θ) pt.st o w st' → K.During u T.crew (h ++ [Rec.of u.ctx .finish o pt.st st']) ∧ K.Post u T.crew (h ++ [Rec.of u.ctx .finish o pt.st st']) st'

/-- **The function `F` is verified against the contract of task `K`** (B7.1; B6.15.2): as `Verified`, for every use that the operands of a launch, the precondition and the private association allow, in every state of the machine, once the created context
is this use in the table. A function that a launch starts has neither result nor channel (B7.11). -/
structure Undertaken (T : Table Θ X) (E : Ext Θ X) (m : Mach) (K : Task Θ X) (F : Func Θ X) : Prop where
  sig : F.sig = K.pact.sig
  formed : F.Formed
  sited : Sited T.sigs F.body
  silent : K.pact.sig.result = none ∧ K.pact.sig.channel = none
  undertakes : ∀ u : TaskUse, u.fn = F.name → T.cast u.ctx = some u → u.args.Boards K.pact.sig → K.pact.pre (K.Lam u) u.creator u.args u.before → T.assoc F.name u.creator u.args u.before → KInvCA u.before.S →
    ∃ D A Out O, Undertakes T E m F K u D A Out O

/-! ## The third judgment -/

/-- The table on which the entry of a program relies: that of its domain. -/
def Dom.table (D : Dom Θ X) : Table Θ X := ⟨D.pacts, D.rely, D.assoc, D.tasks, D.cast⟩

theorem Dom.follows (D : Dom Θ X) : D.Follows D.table := ⟨rfl, rfl, rfl, rfl⟩

/-- The entry of a program whose status has a channel returns as a function with this channel does (B5.1.1–3; B5.9.1): its code is the block of its returns, whose completions are those of the constructs, for the place that the status declares. -/
def Program.Channeled (P : Program Θ X) : Prop := ∀ t ∈ P.status, ∀ h ∈ t.channel, h.Formed t.shape ∧ ∃ (T : ResultSlot Θ) (body : Plan Θ X), T.auth = t.a ∧ T.place = t.p ∧ P.entry = .block T.ret none body ∧
  Rends T h t.shape (fun _ => False) body

/-- `Γ ⊢ program : SafeAccepted` (B1.7, B4.3): the formation of the program, a derivation of its entry between the
requests of the boot control, no transfer without a target, and the discharge of every obligation
left outstanding. Every call comes from a formed site (B4.4.1–2), and each contract of the table is that of a function of the program,
verified against this same table, those of the functions that a launch starts included (B7.1): the verification of each implementation against the interface on which its clients rely.
If the entry delivers a status, each request that its plan asks is disciplined for the authority of this result (B4.6.2; B5.9.1), the boot control checks the
delivery, the O7 and the status that remains (`BootOK.exit`), and a status with a channel is prepared by the constructs of B5.1 (`Program.Channeled`).
It mentions no execution, schedule, resource supply nor event
graph. It is a definition: no theorem of this module concludes from it. -/
structure SafeAccepted (D : Dom Θ X) (E : Ext Θ X) (m : Mach) (P : Program Θ X) : Prop where
  formed : InitContract P
  sited : P.Sited
  verified : ∀ f K, D.pacts f = some K → ∃ F, P.resolve f = some F ∧ Verified D.table E m K F
  undertaken : ∀ f K, D.tasks f = some K → ∃ F, P.resolve f = some F ∧ Undertaken D.table E m K F
  checked : ∃ B A C Out O, BootOK (D.at []) P B A C ∧ Derives D E m 0 A (.run P.entry) Out O ∧
    (∀ C', Out none = some C' → C' = C) ∧ (∀ w, Out (some w) = none) ∧ Settled D O
  reports : ∀ t ∈ P.status, ∀ k Rs pt, D.guard k Rs 0 pt → Disciplined t.r (pt.st.S.view 0) pt.env k Rs
  channeled : P.Channeled

/-- Without function nor call, with an empty table and without status, the acceptance is the formation and the derivation of the entry (B1.7). -/
theorem safeAccepted_iff {D : Dom Θ X} {E : Ext Θ X} {m : Mach} {P : Program Θ X} (hst : P.status = none) (hN : D.Bare) (hf : P.funs = []) (hc : P.entry.CallFree) :
    SafeAccepted D E m P ↔ InitContract P ∧ ∃ B A C Out O, BootOK (D.at []) P B A C ∧ Derives D E m 0 A (.run P.entry) Out O ∧
      (∀ C', Out none = some C' → C' = C) ∧ (∀ w, Out (some w) = none) ∧ Settled D O :=
  ⟨fun h => ⟨h.formed, h.checked⟩, fun h => ⟨h.1, ⟨hc.sited, by rw [hf]; exact nofun⟩, fun f K h => (by rw [(hN f).1] at h; cases h), fun f K h => (by rw [(hN f).2] at h; cases h), h.2, by rw [hst]; exact nofun, by unfold Program.Channeled; rw [hst]; exact nofun⟩⟩

/-- A program without function and without call has no site to relate. -/
theorem Program.sited_alone {P : Program Θ X} (hf : P.funs = []) (hc : P.entry.CallFree) : P.Sited := ⟨hc.sited, by rw [hf]; exact nofun⟩

/-- For an entry without scope, action, authority operation nor status, `Judge` gives the same acceptance (B1.7). -/
theorem SafeAccepted.of_judge {D : FactDom Θ X} {E : Ext Θ X} {m : Mach} {P : Program Θ X} (hst : P.status = none) (hP : InitContract P) (hs : P.Sited)
    (h : ∃ B A C Out O, BootOK D P B A C ∧ Judge D E m 0 A P.entry Out O ∧
      (∀ C', Out .normal = some C' → C' = C) ∧ (∀ ℓ, Out (.transfer ℓ) = none) ∧ Discharged D O) :
    SafeAccepted D.lift E m P :=
  let ⟨B, A, C, Out, O, h₁, h₂, h₃, h₄, h₅⟩ := h
  ⟨hP, hs, nofun, nofun, ⟨B, A, C, Out.outs, O, h₁, h₂.derives, h₃, fun w => h₄ w.target, h₅⟩, by rw [hst]; exact nofun, by unfold Program.Channeled; rw [hst]; exact nofun⟩

end Ern.ControlFlow
