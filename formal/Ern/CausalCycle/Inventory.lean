import Ern.CausalCycle.Graph
import Ern.ConcurrencyModel.EventFinitePastWitnesses
import Ern.ConcurrencyModel.EventErasure
import Ern.ConcurrencyModel.Rc11Witnesses
import Ern.ConcurrencyModel.WitnessRoles
import Ern.ConcurrencyModel.WitnessHandoff
import Ern.ConcurrencyModel.WitnessLock
import Ern.ConcurrencyModel.WitnessSafe
import Ern.ConcurrencyModel.WitnessSafeShared
import Ern.Corpus.ConcurrencyExec
import Ern.Corpus.ConcurrencySafe

/-!
# Acyclicity of `po ∪ sw ∪ rf` on the closed graphs of the reference (C34)

One theorem for each closed graph that a theorem of the reference proves `EventConsistent`: it
decides `Acyclic` of `Graph.PoSwRf` on that graph. The finite graphs are decided by evaluation
(`decide +kernel`, through `EventDecide` and the instances of `Ern.CausalCycle.Graph`); the infinite
graphs by a strict order that contains the relation. Each docstring names the theorem of the
reference that proves the graph consistent. A verdict on a graph is a fact about that graph; it
replaces no general proof.
-/

namespace Ern.CausalCycle

open Relation
open Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ConcurrencyModel.Events.Witness
open Ern.Corpus.Concurrency

/-- A relation contained in an irreflexive transitive relation is acyclic (`Acyclic`, used for C34).
A proof device, not a rule. -/
theorem acyclic_of_order {E : Type} {R lt : E → E → Prop} (irr : ∀ a, ¬ lt a a)
    (tr : ∀ {a b c}, lt a b → lt b c → lt a c) (sub : ∀ {a b}, R a b → lt a b) :
    Acyclic R := by
  intro a h
  have key : ∀ {b c}, TransGen R b c → lt b c := by
    intro b c h
    induction h with
    | single h => exact sub h
    | tail _ h ih => exact tr ih (sub h)
  exact irr a (key h)

/-! ## Graphs of `EventWitnesses` -/

/-- **`T1.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t1_consistent`. -/
theorem acyclic_T1 : Acyclic T1.toGraph.PoSwRf := by decide +kernel

/-- **`T1.toGraph.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `t1_erased_consistent`. -/
theorem acyclic_T1_erased : Acyclic T1.toGraph.erasePure.PoSwRf := by decide +kernel

/-- **`T2t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t2t_consistent`. -/
theorem acyclic_T2t : Acyclic T2t.toGraph.PoSwRf := by decide +kernel

/-- **`T3t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t3t_consistent`. -/
theorem acyclic_T3t : Acyclic T3t.toGraph.PoSwRf := by decide +kernel

/-- **`T4t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t4t_consistent`. -/
theorem acyclic_T4t : Acyclic T4t.toGraph.PoSwRf := by decide +kernel

/-- **`T5t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t5t_consistent`. -/
theorem acyclic_T5t : Acyclic T5t.toGraph.PoSwRf := by decide +kernel

/-- **`T6t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t6t_consistent`. -/
theorem acyclic_T6t : Acyclic T6t.toGraph.PoSwRf := by decide +kernel

/-- **`T7t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t7t_consistent`. -/
theorem acyclic_T7t : Acyclic T7t.toGraph.PoSwRf := by decide +kernel

/-- **`T8t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t8t_consistent`. -/
theorem acyclic_T8t : Acyclic T8t.toGraph.PoSwRf := by decide +kernel

/-- **`T9.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t9_consistent`. -/
theorem acyclic_T9 : Acyclic T9.toGraph.PoSwRf := by decide +kernel

/-- **`T10t.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t10t_consistent`. -/
theorem acyclic_T10t : Acyclic T10t.toGraph.PoSwRf := by decide +kernel

/-- **`T11.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t11_consistent`. -/
theorem acyclic_T11 : Acyclic T11.toGraph.PoSwRf := by decide +kernel

/-- **`T12.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t12_consistent`. -/
theorem acyclic_T12 : Acyclic T12.toGraph.PoSwRf := by decide +kernel

/-- **`T14.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t14_consistent`. -/
theorem acyclic_T14 : Acyclic T14.toGraph.PoSwRf := by decide +kernel

/-- **`T14.toGraph.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `t14_erased_consistent`. -/
theorem acyclic_T14_erased : Acyclic T14.toGraph.erasePure.PoSwRf := by decide +kernel

/-- **`T15.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `t15_consistent`. -/
theorem acyclic_T15 : Acyclic T15.toGraph.PoSwRf := by decide +kernel

/-! ## Graphs of `EventErasure` -/

/-- **`NecessityMo.W.toGraph.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `NecessityMo.necessity_mo`. -/
theorem acyclic_NecessityMo_W_erased : Acyclic NecessityMo.W.toGraph.erasePure.PoSwRf :=
  by decide +kernel

/-! ## Graphs of `Rc11Witnesses` -/

/-- **`Rc11.Gp.proj Rc11.gp_frag`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `Rc11.gp_proj`. -/
theorem acyclic_Gp_proj : Acyclic (Rc11.Gp.proj Rc11.gp_frag).PoSwRf := by decide +kernel

/-- **`(Gc f).toGraph.proj (gc_frag f)`**, both values of `f` (C34, `Graph.PoSwRf`, `Acyclic`):
acyclic. Consistency: `Rc11.gc_proj`. -/
theorem acyclic_Gc_proj (f : Bool) :
    Acyclic ((Rc11.Gc f).toGraph.proj (Rc11.gc_frag f)).PoSwRf := by
  cases f <;> decide +kernel

/-! ## Graphs of `WitnessRoles` -/

/-- **`Gcj`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_roles`. -/
theorem acyclic_Gcj : Acyclic Gcj.PoSwRf := by decide +kernel

/-- **`Gpp`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_roles`. -/
theorem acyclic_Gpp : Acyclic Gpp.PoSwRf := by decide +kernel

/-! ## Graphs of `WitnessHandoff, WitnessLock` -/

/-- **`w1G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w1`. -/
theorem acyclic_w1G : Acyclic w1G.toGraph.PoSwRf := by decide +kernel

/-- **`w2G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w2`. -/
theorem acyclic_w2G : Acyclic w2G.toGraph.PoSwRf := by decide +kernel

/-- **`w3G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w3`. -/
theorem acyclic_w3G : Acyclic w3G.toGraph.PoSwRf := by decide +kernel

/-- **`w4G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w4`. -/
theorem acyclic_w4G : Acyclic w4G.toGraph.PoSwRf := by decide +kernel

/-- **`w5G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w5`. -/
theorem acyclic_w5G : Acyclic w5G.toGraph.PoSwRf := by decide +kernel

/-- **`w6G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w6`. -/
theorem acyclic_w6G : Acyclic w6G.toGraph.PoSwRf := by decide +kernel

/-- **`(w7G refOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w7`. -/
theorem acyclic_w7G_ref : Acyclic (w7G refOrders).toGraph.PoSwRf := by decide +kernel

/-- **`(w7G rlxOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w10`. -/
theorem acyclic_w7G_rlx : Acyclic (w7G rlxOrders).toGraph.PoSwRf := by decide +kernel

/-- **`(w8G refOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w8`. -/
theorem acyclic_w8G_ref : Acyclic (w8G refOrders).toGraph.PoSwRf := by decide +kernel

/-- **`(w8G rlxOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `witness_w10`. -/
theorem acyclic_w8G_rlx : Acyclic (w8G rlxOrders).toGraph.PoSwRf := by decide +kernel

/-- **`w9G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_w9`. -/
theorem acyclic_w9G : Acyclic w9G.toGraph.PoSwRf := by decide +kernel

/-! ## Graphs of `WitnessSafeShared` -/

/-- **`s4G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s4`. -/
theorem acyclic_s4G : Acyclic s4G.toGraph.PoSwRf := by decide +kernel

/-- **`s4tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s4_twin`. -/
theorem acyclic_s4tG : Acyclic s4tG.toGraph.PoSwRf := by decide +kernel

/-- **`s5G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s5`. -/
theorem acyclic_s5G : Acyclic s5G.toGraph.PoSwRf := by decide +kernel

/-- **`s6G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s6`. -/
theorem acyclic_s6G : Acyclic s6G.toGraph.PoSwRf := by decide +kernel

/-- **`s6tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s6_twin`. -/
theorem acyclic_s6tG : Acyclic s6tG.toGraph.PoSwRf := by decide +kernel

/-- **`s7G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s7`. -/
theorem acyclic_s7G : Acyclic s7G.toGraph.PoSwRf := by decide +kernel

/-- **`s7tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s7_twin`. -/
theorem acyclic_s7tG : Acyclic s7tG.toGraph.PoSwRf := by decide +kernel

/-- **`s8G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s8`. -/
theorem acyclic_s8G : Acyclic s8G.toGraph.PoSwRf := by decide +kernel

/-- **`s8tG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `witness_s8_twin`. -/
theorem acyclic_s8tG : Acyclic s8tG.toGraph.PoSwRf := by decide +kernel

/-! ## Graphs of `Corpus.ConcurrencyExec, Corpus.ConcurrencySafe` -/

/-- **`r46G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R46`. -/
theorem acyclic_r46G : Acyclic r46G.toGraph.PoSwRf := by decide +kernel

/-- **`r46TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R46_twin`. -/
theorem acyclic_r46TG : Acyclic r46TG.toGraph.PoSwRf := by decide +kernel

/-- **`r47G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R47`. -/
theorem acyclic_r47G : Acyclic r47G.toGraph.PoSwRf := by decide +kernel

/-- **`r47TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R47_twin`. -/
theorem acyclic_r47TG : Acyclic r47TG.toGraph.PoSwRf := by decide +kernel

/-- **`(r48G refOrders).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R48`. -/
theorem acyclic_r48G_ref : Acyclic (r48G refOrders).toGraph.PoSwRf := by decide +kernel

/-- **`r48TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `r48T_consistent`. -/
theorem acyclic_r48TG : Acyclic r48TG.toGraph.PoSwRf := by decide +kernel

/-- **`r49G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R49`. -/
theorem acyclic_r49G : Acyclic r49G.toGraph.PoSwRf := by decide +kernel

/-- **`r49TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R49_twin`. -/
theorem acyclic_r49TG : Acyclic r49TG.toGraph.PoSwRf := by decide +kernel

/-- **`(r50G .acquire).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R50`. -/
theorem acyclic_r50G_acq : Acyclic (r50G .acquire).toGraph.PoSwRf := by decide +kernel

/-- **`(r50G .relaxed).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `R50_twin`. -/
theorem acyclic_r50G_rlx : Acyclic (r50G .relaxed).toGraph.PoSwRf := by decide +kernel

/-- **`(r51G .release .acquire).toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic.
Consistency: `R51`. -/
theorem acyclic_r51G : Acyclic (r51G .release .acquire).toGraph.PoSwRf := by decide +kernel

/-- **`r52G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R52`. -/
theorem acyclic_r52G : Acyclic r52G.toGraph.PoSwRf := by decide +kernel

/-- **`r53G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R53`. -/
theorem acyclic_r53G : Acyclic r53G.toGraph.PoSwRf := by decide +kernel

/-- **`r54G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R54`. -/
theorem acyclic_r54G : Acyclic r54G.toGraph.PoSwRf := by decide +kernel

/-- **`r55G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R55`. -/
theorem acyclic_r55G : Acyclic r55G.toGraph.PoSwRf := by decide +kernel

/-- **`r55hG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R55`. -/
theorem acyclic_r55hG : Acyclic r55hG.toGraph.PoSwRf := by decide +kernel

/-- **`r55TG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R55_twin`. -/
theorem acyclic_r55TG : Acyclic r55TG.toGraph.PoSwRf := by decide +kernel

/-- **`r56G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R56`. -/
theorem acyclic_r56G : Acyclic r56G.toGraph.PoSwRf := by decide +kernel

/-- **`r56hG.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R56`. -/
theorem acyclic_r56hG : Acyclic r56hG.toGraph.PoSwRf := by decide +kernel

/-- **`r57G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R57`. -/
theorem acyclic_r57G : Acyclic r57G.toGraph.PoSwRf := by decide +kernel

/-- **`r58G.toGraph`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic. Consistency: `R58`. -/
theorem acyclic_r58G : Acyclic r58G.toGraph.PoSwRf := by decide +kernel

/-! ## Infinite graphs of `EventInfinite` and `EventFinitePastWitnesses` -/

/-- **`Infinite.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being contained in
`mo`. Consistency: `Infinite.infinite_consistent`. -/
theorem acyclic_G1 : Acyclic Infinite.G.PoSwRf :=
  acyclic_of_order (lt := Infinite.mo) Infinite.mo_irrefl Infinite.mo_trans fun h => by
    rcases h with h | h | h
    · exact h.elim
    · exact absurd h (Infinite.not_sw _ _)
    · exact Infinite.rf_mo h

/-- **`G2.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being contained in `po`.
Consistency: `witness_g2`. -/
theorem acyclic_G2 : Acyclic G2.G.PoSwRf :=
  acyclic_of_order (lt := G2.G.po) G2.G.po_irrefl G2.G.po_trans fun h => by
    rcases h with h | h | h
    · exact h
    · exact absurd h (G2.not_sw _ _)
    · exact h.elim

/-- **`G3.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, `G3.rank` decreasing along the relation.
Consistency: `witness_g3`. -/
theorem acyclic_G3 : Acyclic G3.G.PoSwRf :=
  acyclic_of_order (lt := fun a b => G3.rank b < G3.rank a) (fun _ => Nat.lt_irrefl _)
    (fun h₁ h₂ => Nat.lt_trans h₂ h₁) fun h => by
    rcases h with h | h | h
    · exact G3.rank_posw (.inl h)
    · exact G3.rank_posw (.inr h)
    · exact h.elim

/-- **`G4.G`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being contained in `po`.
Consistency: `G4.consistent`. -/
theorem acyclic_G4 : Acyclic G4.G.PoSwRf :=
  acyclic_of_order (lt := G4.G.po) G4.G.po_irrefl G4.G.po_trans fun h => by
    rcases h with h | h | h
    · exact h
    · exact absurd h (G4.not_sw _ _)
    · exact h.elim

/-- **`G4.G.erasePure`** (C34, `Graph.PoSwRf`, `Acyclic`): acyclic, the relation being empty.
Consistency: `witness_g4`. -/
theorem acyclic_G4_erased : Acyclic G4.G.erasePure.PoSwRf := by
  have hno : ∀ (x y : {e // ¬ G4.G.Pure e}), ¬ G4.G.erasePure.PoSwRf x y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ (h | h | h)
    · cases x with
      | mk n => exact hx rfl
      | w => exact h
    · exact G4.not_sw x y ((G4.G.erase_sw_iff (fun _ h => h) ⟨x, hx⟩ ⟨y, hy⟩).1 h)
    · exact h
  intro a h
  cases h with
  | single h => exact hno _ _ h
  | tail _ h => exact hno _ _ h

end Ern.CausalCycle
