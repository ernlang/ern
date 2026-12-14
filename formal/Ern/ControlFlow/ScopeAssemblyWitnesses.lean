import Ern.ControlFlow.ScopeAssembly
import Ern.ControlFlow.ScopeRefWitnesses

/-!
# Assembly on the reference instance: witness

The assembly statement on the reference instance (B2.1.1, B2.1.4, B2.1.5, B2.8.1, B2.8.3), applied
to the run of context 0 alone on a program with a deferred action that registers an action holding
a scope, under the capacity contract equal to the demand (the statics and programs of
`Ern.ControlFlow.ScopeRefW`).
-/

set_option autoImplicit false

namespace Ern.ControlFlow.ScopeRefW

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.ControlFlow.B2

/-- **Assembly on a finished run** (B2.1.1, B2.1.4, B2.1.5, B2.8.1, B2.8.3). The program
`nestedDefer` under the capacity contract `KC 2`, equal to its demand, with every hypothesis of
`assembly` discharged: a sound declared disjointness, the invariants of the reference at the start,
the place of the deferred actions, hygiene, `ProviderOK` and no unit in the initial view, the
demand within the capacity. The run of context 0 alone finishes; `assembly` gives the coherence of
the control and the storage there, no unit and a zero load. -/
theorem witness_assembly :
    ∃ tr cfg, SRun (ops (KC 2)) (init (KC 2) (nestedDefer (KC 2))) tr cfg ∧
      (∀ x ∈ tr, x.1.ctx = 0) ∧ isFinished (KC 2) cfg = true ∧
      (UnitsLive [1] cfg 0 ∧ UnitsExact [1] cfg 0) ∧
      (∀ u, ¬ IsUnit (cfg.st.1.view 0) [1] u) ∧ load (cfg.st.1.view 0) [1] = 0 := by
  obtain ⟨tr, cfg, hr, hv⟩ := run_facts (ks := KC 2) (p := nestedDefer (KC 2)) (n := 14)
    (v := (true, true))
    (f := fun x => (x.1.all fun y => y.1.ctx == 0, isFinished (KC 2) x.2)) (by decide +kernel)
  simp only [Prod.mk.injEq] at hv
  have hsolo := solo_of hv.1
  have hdd : DDSound KF.toK := testKS_dd _ _ _
  obtain ⟨ha, -, -, hd, -⟩ := assembly 0 hdd (init_kInvCA _ _) rfl rfl (nestedDefer_hyg _)
    (init_providerOK _ _) (init_noUnit _ _) (Nat.le_of_eq (nestedDefer_apeak _)) hr hsolo
  have hfin := hv.2
  cases hth : cfg.thr 0 with
  | none => simp only [isFinished, hth] at hfin; cases hfin
  | some th =>
    simp only [isFinished, hth] at hfin
    cases hh : th.head (ops (KC 2)) with
    | finished => exact ⟨tr, cfg, hr, hsolo, hv.2, ha, hd th hth hh⟩
    | _ => simp only [hh] at hfin <;> cases hfin

end Ern.ControlFlow.ScopeRefW
