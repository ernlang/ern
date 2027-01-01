import Ern.ConcurrencyModel.Encapsulation

/-!
# Configurations of the control flow machine (B1.1.1–3)

The three levels of B1.1.1–3 are kept in distinct objects:

1. abstract control: the private controls `Config.Q` and their requests (`Request`, `Eval`);
2. protocol realization: the phases of a compound form, which the enriched history retains
   (`Request.Act`) and which an extension interface declares (`Machine.Ext`);
3. concrete correspondence: a parameter of the execution domains (`Domains`), never derived from
   the projection of control steps.

A configuration has the four components `(Q, S_C, V, L)` of B1.1.1–3. `S_C` is the state of the
concurrency model, unchanged; `L` is the pair of inherited registries (S2 C2, C12; S1 §46).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-- The logical content component `V` (B1.1.1–3, B1.1.5): the passive data of a leaf, if any. Values
are the opaque numbers of the inherited observations (`WriteKind.rmw`, `CasBranch`). -/
abbrev Content := Nat → Option Nat

/-- The library administration `L` (B1.1.1–3): the inherited synchronization and arena registries
(S2 C2, C12; S1 §46). -/
structure Admin where
  reg : SyncReg
  ar : ArenaReg

/-- The shared components `(S_C, V, L)` of a configuration (B1.1.1–3). -/
structure Shared where
  S : SC
  V : Content
  L : Admin

/-- The state of the inherited labelled steps (`LStep`) in the shared components (B1.1.1–3). -/
def Shared.kern (st : Shared) : SC × SyncReg × ArenaReg := (st.S, st.L.reg, st.L.ar)

/-- A running configuration `(Q, S_C, V, L)` (B1.1.1–3): `Q c` is the private control of context
`c`, absent when `c` has no live control. The type `κ` of controls is fixed by `Request`. -/
structure Config (κ : Type) where
  Q : Nat → Option κ
  st : Shared

/-- Update of a function at one index. -/
def setAt {α : Type} (f : Nat → α) (i : Nat) (x : α) : Nat → α := fun j => if j = i then x else f j

@[simp] theorem setAt_same {α : Type} (f : Nat → α) (i : Nat) (x : α) : setAt f i x i = x := by
  simp [setAt]

@[simp] theorem setAt_ne {α : Type} (f : Nat → α) {i j : Nat} (x : α) (h : j ≠ i) :
    setAt f i x j = f j := by simp [setAt, h]

/-- The effect of a transition of context `c` on the private controls (B1.1.1–3): the next control
of `c`, absent when its live control is removed, and the control installed for a new identity by a
successful creation. -/
structure CtlChange (κ : Type) where
  self : Option κ
  fresh : Option (Nat × κ) := none

/-- The private controls after a transition of `c` (B1.1.1–3). -/
def CtlChange.apply {κ : Type} (ch : CtlChange κ) (c : Nat) (Q : Nat → Option κ) :
    Nat → Option κ :=
  match ch.fresh with
  | some (d, q) => setAt (setAt Q c ch.self) d (some q)
  | none => setAt Q c ch.self

/-- The configuration after a transition of `c` (B1.1.1–3). -/
def Config.next {κ : Type} (σ : Config κ) (c : Nat) (ch : CtlChange κ) (st : Shared) : Config κ :=
  ⟨ch.apply c σ.Q, st⟩

/-- The frame of a local control step of `c` (B1.1.3, B1.4.1): the shared components and every other
control are unchanged. -/
def LocalFrame {κ : Type} (c : Nat) (σ σ' : Config κ) : Prop :=
  σ'.st = σ.st ∧ ∀ d, d ≠ c → σ'.Q d = σ.Q d

/-- The frame of an operation step of `c` (B1.1.3): every other pre-existing control is preserved;
the shared components may change. -/
def OpFrame {κ : Type} (c : Nat) (σ σ' : Config κ) : Prop :=
  ∀ d, d ≠ c → σ.Q d ≠ none → σ'.Q d = σ.Q d

/-- The live controls are those of the live contexts of `S_C` (B1.1.3: a creation installs a
control for the new identity, a completion removes the live control and `S_C` retains the
record). The correspondence with activation stacks is not represented (B4, B6). -/
def ControlLive {κ : Type} (σ : Config κ) : Prop := ∀ c, σ.Q c ≠ none ↔ σ.st.S.Live c

/-- A local control step has the frame of an operation step (B1.1.3). -/
theorem LocalFrame.opFrame {κ : Type} {c : Nat} {σ σ' : Config κ} (h : LocalFrame c σ σ') :
    OpFrame c σ σ' := fun d hd _ => h.2 d hd

end Ern.ControlFlow
