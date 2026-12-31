import Ern.ControlFlow.Verify

/-!
# The replacement of an implementation (B4.3, DS-B4-1; B4.8; OB-C07)

* `Program.implementing`: the program where the function named `f` is another one;
* `substitution`: a program stays accepted when a function is replaced by any other one that is verified against the same contract and the same table. The derivations of the
  clients are the same: they read the table only (`client_transport`). The traces, the private places and the costs can differ;
* `verified_eligible`, `eligibility_public`: the eligibility that a contract declares is apart from the verification of its body, and its check gives the same answer for every
  implementation (OB-C07).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The program `P` where the function named `f` is `F` (B4.8). The declarations and the entry are the same. -/
def Program.implementing (P : Program Θ X) (f : Nat) (F : Func Θ X) : Program Θ X := { P with funs := P.funs.map fun g => if g.name = f then F else g }

/-- The resolution after a replacement (B4.4.1): `f` gives the new function, and the other names are unchanged. -/
theorem resolve_implementing {P : Program Θ X} {f : Nat} {F F' : Func Θ X} (hr : P.resolve f = some F) (hn : F'.name = f) (hF : F'.Formed) (g : Nat) :
    (P.implementing f F').resolve g = if g = f then some F' else P.resolve g := by
  have key : ∀ l : List (Func Θ X), (l.map fun g => if g.name = f then F' else g).filter (fun h => decide (h.name = g)) =
      (l.filter fun h => decide (h.name = g)).map fun g => if g.name = f then F' else g := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      have hx : (if x.name = f then F' else x).name = x.name := by split <;> simp_all
      simp only [List.map_cons, List.filter_cons, hx, ih]
      split <;> rfl
  unfold Program.resolve at hr ⊢
  show (match (P.funs.map fun g => if g.name = f then F' else g).filter _ with | [g] => _ | _ => _) = _
  rw [key]
  by_cases hg : g = f
  · subst hg
    rw [ite_eq_left rfl]
    split at hr
    · rename_i G hG
      have hGn : G.name = g := by
        have : G ∈ P.funs.filter fun h => decide (h.name = g) := by rw [hG]; exact .head _
        simpa using (List.mem_filter.1 this).2
      rw [hG]
      simp only [List.map_cons, List.map_nil, hGn, ite_true]
      exact ite_eq_left hF
    · cases hr
  · rw [ite_eq_right hg]
    have : (P.funs.filter fun h => decide (h.name = g)).map (fun g => if g.name = f then F' else g) = P.funs.filter fun h => decide (h.name = g) := by
      conv => rhs; rw [← List.map_id (P.funs.filter fun h => decide (h.name = g))]
      refine List.map_congr_left fun x hx => ?_
      have : x.name = g := by simpa using (List.mem_filter.1 hx).2
      exact ite_eq_right fun h => hg (this.symm.trans h)
    rw [this]; rfl

theorem Callee.Signed.mono {S S' : Nat → Option Sig} (h : ∀ f g, S f = some g → S' f = some g) {f : Callee} {g : Sig} (hf : f.Signed S g) : f.Signed S' g := by
  cases f with
  | code f => exact h f g hf
  | held => exact hf

/-- A site that is formed for signatures is formed for every extension of them (B4.4.1). -/
theorem Sited.mono {S S' : Nat → Option Sig} (h : ∀ f g, S f = some g → S' f = some g) {p : Plan Θ X} (hp : Sited S p) : Sited S' p := by
  induction hp with
  | site h₁ h₂ h₃ _ ih => exact .site (h₁.mono h) h₂ h₃ ih
  | sealed h₁ h₂ h₃ _ ih => exact .sealed (h₁.mono h) h₂ h₃ ih
  | launch h₁ h₂ h₃ _ ih => exact .launch (h₁.mono h) h₂ h₃ ih
  | launched h₁ h₂ h₃ _ ih => exact .launched (h₁.mono h) h₂ h₃ ih
  | literal h₁ _ _ ih₁ ih₂ => exact .literal h₁ ih₁ ih₂
  | skip => exact .skip
  | trap => exact .trap
  | exit => exact .exit
  | intro => exact .intro
  | op _ _ i₁ i₂ => exact .op i₁ i₂
  | seq _ _ i₁ i₂ => exact .seq i₁ i₂
  | cond _ _ i₁ i₂ => exact .cond i₁ i₂
  | edge _ _ i₁ i₂ => exact .edge i₁ i₂
  | loop _ i => exact .loop i
  | block _ i => exact .block i
  | scope _ i => exact .scope i
  | register _ i => exact .register i

/-- The derivation of a client does not mention the functions of the program (B4.3): it is the same one after a replacement. -/
theorem client_transport {D : Dom Θ X} {E : Ext Θ X} {m : Mach} {c : Nat} {P : Program Θ X} {f : Nat} {F : Func Θ X} {A : D.Fact} {Out : Outs D} {O : List D.Ob} :
    Derives D E m c A (.run P.entry) Out O ↔ Derives D E m c A (.run (P.implementing f F).entry) Out O := .rfl

/-- **Substitution** (B4.3, DS-B4-1; B4.8; B4-O20): the acceptance of a program is kept when the function of a contract is replaced by any other one that is verified against the same
contract and the same table, under the same public hypotheses, and against its contract of task if a launch can start it (B7.1). The entry keeps its derivation, and each other function its verification. The obligations of the
installation in the new private frame are those of the verification of the new function, for every state that the public condition admits: nothing is asked of the private
schemas, whose identities and costs can differ, nor of the traces. -/
theorem substitution {D : Dom Θ X} {E : Ext Θ X} {m : Mach} {P : Program Θ X} (hS : SafeAccepted D E m P) {f : Nat} {K : Pact Θ X} (hK : D.pacts f = some K) {F' : Func Θ X}
    (hV : Verified D.table E m K F') (hT : ∀ K, D.tasks f = some K → Undertaken D.table E m K F') (hn : F'.name = f) : SafeAccepted D E m (P.implementing f F') := by
  obtain ⟨F, hF, hVF⟩ := hS.verified f K hK
  have hres := resolve_implementing hF hn hV.formed
  have hsigs : (P.implementing f F').sigs = P.sigs := by
    funext g
    unfold Program.sigs
    rw [hres]
    split
    · rename_i hg; subst hg; rw [hF]; exact congrArg some (hV.sig.trans hVF.sig.symm)
    · rfl
  have hver : ∀ g K, D.pacts g = some K → ∃ F, (P.implementing f F').resolve g = some F ∧ Verified D.table E m K F := by
    intro g K' hK'
    rw [hres]
    by_cases hg : g = f
    · subst hg; rw [hK] at hK'; cases hK'
      exact ⟨F', ite_eq_left rfl, hV⟩
    · rw [ite_eq_right hg]; exact hS.verified g K' hK'
  have htask : ∀ g K, D.tasks g = some K → ∃ F, (P.implementing f F').resolve g = some F ∧ Undertaken D.table E m K F := by
    intro g K' hK'
    rw [hres]
    by_cases hg : g = f
    · subst hg; exact ⟨F', ite_eq_left rfl, hT K' hK'⟩
    · rw [ite_eq_right hg]; exact hS.undertaken g K' hK'
  have hi := hS.formed
  refine ⟨⟨hi.disjoint, hi.statics, hi.sources, hi.valid, hi.observed, hi.typed, hi.holders⟩, ⟨by rw [hsigs]; exact hS.sited.1, ?_⟩, hver, htask, ?_, hS.reports, hS.channeled⟩
  · intro G hG
    rw [hsigs]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hG
    split
    · refine hV.sited.mono fun g s hs => ?_
      unfold Program.sigs
      rcases Option.or_eq_some_iff.1 hs with hs | ⟨-, hs⟩
      · obtain ⟨K', hK', rfl⟩ := Option.map_eq_some_iff.1 hs
        obtain ⟨G, hG, hVG⟩ := hS.verified g K' hK'
        rw [hG]; exact congrArg some hVG.sig
      · obtain ⟨K', hK', rfl⟩ := Option.map_eq_some_iff.1 hs
        obtain ⟨G, hG, hVG⟩ := hS.undertaken g K' hK'
        rw [hG]; exact congrArg some hVG.sig
    · exact hS.sited.2 x hx
  · obtain ⟨B, A, C, Out, O, hB, h⟩ := hS.checked
    exact ⟨B, A, C, Out, O, ⟨hB.start, hB.stable, hB.prep, hB.enter, hB.exit⟩, h⟩

/-! ## Eligibility (OB-C07) -/

/-- The verification of a function says nothing of the eligibility that its contract declares (B4.3; OB-C07): it holds for every declaration, so a declared property does not
follow from the legality of the steps of the body. -/
theorem verified_eligible {T : Table Θ X} {E : Ext Θ X} {m : Mach} {K : Pact Θ X} {F : Func Θ X} (h : Verified T E m K F) (x : Eligibility) :
    Verified T E m { K with eligible := x } F := by
  refine ⟨h.sig, h.formed, h.sited, h.channeled, fun c lam t st h₁ h₂ h₀ h₃ => ?_⟩
  obtain ⟨D, A, Out, O, hi⟩ := h.implements c lam t st h₁ h₂ h₀ h₃
  exact ⟨D, A, Out, O, hi.pacts, hi.rely, hi.derived, hi.settled, hi.closed, hi.arrives, hi.owes, hi.during, hi.halts, hi.answers, hi.guard, hi.ends⟩

/-- The decision on the eligibility of the function that the name `f` resolves to (OB-C07), for the declaration `x` and the rule `τ` of the types. -/
def Program.EligibleAt (P : Program Θ X) (τ : UnitShape → Bool × Bool) (f : Nat) (x : Eligibility) : Prop := ∀ F, P.resolve f = some F → x.Checked τ F.sig

/-- **The decisions of eligibility do not depend on the hidden bodies** (OB-C07; B4.3): two programs that are accepted with the same table give the same decision on each
function of a contract, whatever their implementations are, and it is the one that the contract alone gives. The scope is the direct call of a declared function; the rule of the types is that
of Spec 4. -/
theorem eligibility_public {D : Dom Θ X} {E : Ext Θ X} {m : Mach} {P P' : Program Θ X} (h : SafeAccepted D E m P) (h' : SafeAccepted D E m P') {f : Nat} {K : Pact Θ X}
    (hK : D.pacts f = some K) (τ : UnitShape → Bool × Bool) :
    (P.EligibleAt τ f K.eligible ↔ K.eligible.Checked τ K.sig) ∧ (P'.EligibleAt τ f K.eligible ↔ K.eligible.Checked τ K.sig) := by
  have key : ∀ {P : Program Θ X}, SafeAccepted D E m P → (P.EligibleAt τ f K.eligible ↔ K.eligible.Checked τ K.sig) := by
    intro P h
    obtain ⟨F, hF, hV⟩ := h.verified f K hK
    exact ⟨fun h => hV.sig ▸ h F hF, fun h G hG => by cases hF.symm.trans hG; rw [hV.sig]; exact h⟩
  exact ⟨key h, key h'⟩

end Ern.ControlFlow
