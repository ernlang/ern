import Ern.Corpus.ControlFlowGranted

/-!
# Control flow corpus: public contracts on roles (test module)

The public contract of a function, written before any body, by a finite list of cases (B4.3; B6.12.1). A case names the places and the authorities of the caller that the call concerns, by roles; it gives what it asks of them before the O6, what can change along the invocation, and what it leaves for each outcome. The
logical parameters of a use are the case, and the identities and contents that the roles stand for: the caller chooses them, for any state that contains the pattern.

* `Case`, `Terms`: the data; `Offered`: the precondition; `Unchanged`: the relation on the prefixes; `Returned`: the relation of the outcome;
* `Terms.pact`: the contract. Its bound is that of its retentions (`allowed`).

Nothing here names a body, a plan, a private place nor an execution. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- One case of a public contract (B4.3). -/
structure Case where
  /-- What the callee receives: the places and the authorities of the caller, as the O6 leaves them, with their contents. -/
  q : Pat
  V : List (Option Nat)
  /-- The operands. -/
  t : Entering
  /-- The sums of contents that the caller guarantees, in the domain of the scalars; and the places that follow one another. -/
  sums : List (Nat × Nat × Nat) := []
  near : List (Nat × Nat) := []
  /-- The places that are in the frame of the caller: the destination of the result, and those that the callee can fill by an O4. -/
  homes : List Nat := []
  /-- The leaves whose contents can change along the invocation, whether it returns or not. -/
  eff : List Nat := []
  /-- The outcome, and what it leaves: the same places, their authorities with the new ones, and the contents. -/
  i : Reply := .returned
  q' : Pat
  V' : List (Option Nat)
  /-- The dependences that the outcome can leave. -/
  rets : List Retention := []

/-- A public signature with the cases of its use. -/
structure Terms where
  sig : Sig
  cases : List Case

/-- **The precondition** (B4.3): the operands are those of the case, on the identities of the caller; the state that the callee sees contains the pattern, with its contents; the context is alone and nothing is locked; the frame of the caller is the current one, and holds what it yields; and the places that the callee can fill by an O4 are in the frame of the caller. -/
structure Offered (C : Case) (r : Sense) (g : Sig) (c : Nat) (t : Entering) (st : Shared) : Prop where
  args : t = C.t.on r
  seen : Fit C.q r.a r.q (entry st.S c (t.ceded g)) c
  calm : Calm c st
  live : (st.S.view c).top ∈ st.S.frames
  yielded : ∀ a ∈ t.ceded g, ∀ y, st.S.A[a]? = some y → y.holder = .frame (st.S.view c).top
  contents : Contents C.q r.q r.v C.V st
  reads : Reads r.v
  sums : ∀ x ∈ C.sums, r.v x.2.2 = r.v x.1 + r.v x.2.1 ∧ r.v x.2.2 < 49
  near : ∀ x ∈ C.near, r.q (x.1 + x.2) = r.q x.1 + x.2
  homes : ∀ k ∈ C.homes, st.S.flat.pframe (r.q k) = some (st.S.view c).top

/-- **The relation on the prefixes** (B4.3, "Prefix effects"): no operation changes the content of an existing leaf that the case does not name. -/
def Unchanged (C : Case) (r : Sense) (st : Shared) (h : Past Θf Empty) : Prop := ∀ x ∈ h, ∀ l < st.S.P.length, (∀ k ∈ C.eff, l ≠ r.q k) → x.post.V l = st.V l

/-- **The relation of the outcome** (B4.3; B4.7.2): the state after the O7 contains the pattern of the outcome, with its contents, the frame of the caller is the current one, and the rest is the same. -/
structure Returned (C : Case) (r : Sense) (c : Nat) (st : Shared) (h : Past Θf Empty) (st' : Shared) : Prop where
  left : ∃ α' : Nat → Nat, Left C.q C.q' r.a r.q α' c st st'
  live : (st'.S.view c).top ∈ st'.S.frames
  contents : Contents C.q' r.q r.v C.V' st'
  reads : Reads r.v
  kept : ∀ k < C.q.P.length, k ∉ C.eff → st'.V (r.q k) = st.V (r.q k)
  prefixes : Unchanged C r st h

/-- **The public contract** (B4.3; DS-B4-1). -/
def Terms.pact (T : Terms) : Pact Θf Empty where
  sig := T.sig
  Param := Nat × Sense
  pre lam c t st := ∃ C, T.cases[lam.1]? = some C ∧ Offered C lam.2 T.sig c t st
  during lam _ _ st h := ∀ C ∈ T.cases[lam.1]?, Unchanged C lam.2 st h
  halts _ _ _ _ _ _ := False
  post lam c t st i h st' := ∃ C, T.cases[lam.1]? = some C ∧ t = C.t.on lam.2 ∧ i = C.i ∧ Returned C lam.2 c st h st'
  bound _ lam _ _ st := fun s x => ∃ C ∈ T.cases[lam.1]?, allowed C.rets lam.2.a lam.2.q st s x

end Ern.Corpus.ControlFlow.Roles
