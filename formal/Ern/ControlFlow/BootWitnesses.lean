import Ern.ControlFlow.Boot
import Ern.ControlFlow.EvalOrderWitnesses
import Ern.ControlFlow.GraphWitnessesPrior

/-!
# Witnesses of the initial state, the entry and the termination

Exploratory formalization of the design text of the evaluation model, section B1.6 (P27 to P30).
The design text is not normative; the frozen specifications prevail.

The runs are runs of the safe instance, from the initial state `bootState`.

* `witness_boot`: the invariants of the initial logical store; an `Uninit` static leaf has no
  content; a content that is not valid for the declared type breaks the validity.
* `witness_entry`: the entry protocol runs; after the exit the current frame is frame 0 and the
  yielded authority is not active. `witness_entry_root`, `witness_entry_no_authority`: the two
  rejected twins.
* `witness_entry_live_child`, `witness_join_deadlock`, `witness_children_end`: the three
  configurations of the termination; `witness_ended_coherent_needed`: the premise
  `EndedCoherent` is necessary.
* `witness_initFirst_fails`, `witness_initFirst`: `InitFirst` fails on a graph whose initial
  write is the event of another context, and holds on a graph on which `init_mo_first` gives the
  order of `mo`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

namespace BW

open AW (I R T D)
open EW (X opq)

/-- The initial state of the witnesses (B1.6, P27): the statics `atomicStatics`, the content 0. -/
def bS : EState := bootState kAtomic (fun _ => 0) atomicStatics

/-- The executor follows the moves of the contexts `cs` from `cfg`. -/
def okS (cfg : Config I) (cs : List Nat) : Bool :=
  X.eok (noRealFail I) R .localStop cfg (cs.map AW.mvc)

/-- The last configuration of that run. -/
def finS (cfg : Config I) (cs : List Nat) : Config I :=
  X.efinal (noRealFail I) R .localStop cfg (cs.map AW.mvc)

/-- The creation of a context without parameter that runs `body`. -/
def child (body : Prog I) (x : Option Nat := none) : Prog I :=
  .spawn (fun _ => ⟨.spawn [] [], rfl⟩) .trap body x

/-! ## The initial state (B1.6, P27) -/

/-- **Witness: the initial state** (B1.6, P27; Spec 1 §47). For the statics `atomicStatics` and
the content 0, valid for every declared type: the invariant of the domain, the validity and the
passive representation hold; the leaf 5 has the content 0. A static leaf declared `Uninit` has
no content. With the content 7 and a declared type whose valid contents are 0 and 1, the
validity fails: the premise of `boot_vvalid` is necessary. -/
theorem witness_boot :
    VInvO kAtomic (bootSC atomicStatics) bS.2 ∧ VValid (gK tyB) bS.2 ∧
    (∀ rep, StoredRepr rep kAtomic (bootSC atomicStatics) bS.2) ∧ bS.2 5 = some 0 ∧
    bootV kAtomic (fun _ => 0) [((none, none, 0), false)] 0 = none ∧
    ¬ VValid (gK fun _ => 2) (bootV kAtomic (fun _ => 7) atomicStatics) := by
  refine ⟨boot_vinvO _ _ _, boot_vvalid _ _ _ fun l _ => Nat.eq_zero_or_pos _,
    fun rep => boot_storedRepr _ _ _ rep, by decide +kernel, boot_uninit _ _ _ rfl, fun h => ?_⟩
  have h5 : (2 : Nat) = 0 ∨ 7 < 2 := h 5 7 (by decide +kernel)
  revert h5
  decide

/-! ## The entry protocol (B1.6, P28) -/

/-- The entry protocol for the leaf 5: the derivation of a `Modify` authority on it, a child
frame of one local that receives the authority, and a body that writes 4 in the leaf through
the authority. -/
def cfgEntry : Config I :=
  Config.init bS 0
    (entryProg [(0, [5], .modify)] [(none, 0)] (opq (.kernel (.write 1 [5]) fun _ => 4)))

/-- **Witness: the entry protocol** (B1.6, P28; Spec 1 §45, §72, §73). The protocol is a run of
the safe instance. After the entry the current frame is the child frame, which holds the
yielded authority. After the exit the context has finished, its current frame is frame 0, the
yielded authority is not active, and the write of the body is kept. -/
theorem witness_entry :
    okS cfgEntry (List.replicate 9 0) = true ∧
    (finS cfgEntry (List.replicate 7 0)).st.1.1.stk 0 = [1, 0] ∧
    ((finS cfgEntry (List.replicate 7 0)).st.1.1.A[1]?).map (fun y => (y.active, y.holder)) =
      some (true, .frame 1) ∧
    (finS cfgEntry (List.replicate 9 0)).Finished 0 ∧
    (finS cfgEntry (List.replicate 9 0)).st.1.1.stk 0 = [0] ∧
    ((finS cfgEntry (List.replicate 9 0)).st.1.1.A[1]?).map (fun y => y.active) = some false ∧
    (finS cfgEntry (List.replicate 9 0)).st.2 5 = some 4 :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    finished_of_status (by decide +kernel), by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- Twin: the entry receives the root authority of the static itself. -/
def cfgRoot : Config I :=
  Config.init bS 0
    (Prog.frame (fun _ => ⟨EReq.kernel (.enter [0] [(none, 0)]) (), rfl⟩) .trap .skip)

/-- **Witness: the root is not a parameter** (B1.6, P28; Spec 1 §45, §72.1). The entry of a
frame whose parameter is the root authority of the static is of class `reject`, for every
observation: a parameter is a derived authority. -/
theorem witness_entry_root : cfgRoot.PendingReject 0 := by
  have hf : cfgRoot.Fronts 0 (.kernel (.enter [0] [(none, 0)]) ()) := fronts_of_front? (by rfl)
  refine ⟨_, hf, fun _ => .inl (.inr ?_)⟩
  show opStepC kAtomic.toK (.enter [0] [(none, 0)]) 0 bS.1.1 .reject
  exact .reject (by decide +kernel)

/-- Twin: no authority is transmitted, and the body writes in the static through the root
authority, which frame 0 holds. -/
def cfgNoAuth : Config I :=
  Config.init bS 0 (entryProg [] [(none, 0)] (opq (.kernel (.write 0 [5]) fun _ => 4)))

/-- **Witness: a static used without a transmitted authority** (B1.6, P28; Spec 1 §72). The
entry succeeds; the body is then in front of a write through an authority that its frame does
not hold, of class `reject` for every observation. -/
theorem witness_entry_no_authority :
    okS cfgNoAuth (List.replicate 4 0) = true ∧
    (finS cfgNoAuth (List.replicate 4 0)).st.1.1.stk 0 = [1, 0] ∧
    (finS cfgNoAuth (List.replicate 4 0)).PendingReject 0 := by
  have hf : (finS cfgNoAuth (List.replicate 4 0)).Fronts 0 (.kernel (.write 0 [5]) fun _ => 4) :=
    fronts_of_front? (by rfl)
  refine ⟨by decide +kernel, by decide +kernel, _, hf, fun _ => .inl (.inr ?_)⟩
  show opStepC kAtomic.toK (.write 0 [5]) 0 (finS cfgNoAuth (List.replicate 4 0)).st.1.1 .reject
  exact ⟨.reject, .reject (by decide +kernel), rfl⟩

/-! ## Termination (B1.6, P30) -/

/-- No context other than the initial one is live, checked on the context list. -/
theorem others_not_live {s : SC} (h : ∀ c < s.C.length, c ≠ 0 → ¬ s.Live c) :
    ∀ c, c ≠ 0 → ¬ s.Live c :=
  fun c hc hl => h c (live_lt hl) hc hl

/-- `EndedCoherent` from a check on the listed contexts. -/
theorem endedCoherent_of_check {cfg : Config I}
    (h : ∀ c ∈ cfg.threads.map (·.1), ¬ cfg.st.1.1.Live c → cfg.status? c = some .finished) :
    EndedCoherent cfg := by
  intro c th hth hl
  have hs := h c (mem_keys_of_getT hth) hl
  unfold Config.status? at hs
  rw [hth] at hs
  have hk : th.head.kind = .finished := Option.some.inj hs
  cases hh : th.head <;> rw [hh] at hk <;> first | rfl | cases hk

/-- The entry protocol whose body creates a context that has nothing to run. -/
def cfgChild : Config I := Config.init bS 0 (entryProg [] [] (child .skip))

/-- **Witness: the entry has completed and a child is live** (B1.6, P30). The initial context
has finished, in frame 0; the created context is live and can still step: the configuration is
not `NormalTerminal`. -/
theorem witness_entry_live_child :
    okS cfgChild (List.replicate 6 0 ++ [1]) = true ∧
    (finS cfgChild (List.replicate 6 0)).Finished 0 ∧
    (finS cfgChild (List.replicate 6 0)).st.1.1.stk 0 = [0] ∧
    (finS cfgChild (List.replicate 6 0)).st.1.1.Live 1 ∧
    ¬ NormalTerminal (finS cfgChild (List.replicate 6 0)) :=
  ⟨by decide +kernel, finished_of_status (by decide +kernel), by decide +kernel,
    by decide +kernel, fun h => h.2 1 (by decide) (by decide +kernel)⟩

/-- **Witness: the children end without being joined** (B1.6, P30; C7). The created context
ends; no context joins it. The configuration is `NormalTerminal` and satisfies `EndedCoherent`,
hence it has no step and no context waits in it. -/
theorem witness_children_end :
    okS cfgChild (List.replicate 6 0 ++ [1, 1]) = true ∧
    NormalTerminal (finS cfgChild (List.replicate 6 0 ++ [1, 1])) ∧
    EndedCoherent (finS cfgChild (List.replicate 6 0 ++ [1, 1])) ∧
    (finS cfgChild (List.replicate 6 0 ++ [1, 1])).NoStep (noRealFail I) .localStop ∧
    ∀ c, ¬ (finS cfgChild (List.replicate 6 0 ++ [1, 1])).LegalWait c := by
  have hn : NormalTerminal (finS cfgChild (List.replicate 6 0 ++ [1, 1])) :=
    ⟨finished_of_status (by decide +kernel), others_not_live (by decide +kernel)⟩
  have hc : EndedCoherent (finS cfgChild (List.replicate 6 0 ++ [1, 1])) :=
    endedCoherent_of_check (by decide +kernel)
  exact ⟨by decide +kernel, hn, hc, (normalTerminal_noStep hn hc).1,
    (normalTerminal_noStep (P := noRealFail I) (pol := .localStop) hn hc).2⟩

/-- The entry protocol whose body creates a context that joins the initial context, then joins
the created context. -/
def cfgJoin : Config I :=
  Config.init bS 0 (entryProg [] []
    (seqList [child (.op (fun _ => ⟨.join 0, rfl⟩) (fun _ => 0) none .trap) (some 0),
      .op (fun e => ⟨.join (e 0), rfl⟩) (fun _ => 0) none .trap]))

/-- **Witness: two contexts wait for each other** (B1.6, P30; B1.3.9; C8). Each of the two
contexts is in front of the `join` of the other, which is live: both wait legally. The
configuration has no step; it is a `Deadlock`, and it is not `NormalTerminal`. -/
theorem witness_join_deadlock :
    okS cfgJoin (List.replicate 8 0) = true ∧
    (finS cfgJoin (List.replicate 8 0)).LegalWait 0 ∧
    (finS cfgJoin (List.replicate 8 0)).LegalWait 1 ∧
    (finS cfgJoin (List.replicate 8 0)).Deadlock (noRealFail I) .localStop ∧
    ¬ NormalTerminal (finS cfgJoin (List.replicate 8 0)) := by
  have hw0 : (finS cfgJoin (List.replicate 8 0)).LegalWait 0 :=
    ⟨.join 1, fronts_of_front? (by rfl), fun _ => ⟨trivial, by
      show JoinNotEnabled _ 0 1
      unfold JoinNotEnabled
      decide +kernel⟩⟩
  have hw1 : (finS cfgJoin (List.replicate 8 0)).LegalWait 1 :=
    ⟨.join 0, fronts_of_front? (by rfl), fun _ => ⟨trivial, by
      show JoinNotEnabled _ 1 0
      unfold JoinNotEnabled
      decide +kernel⟩⟩
  have hk : (finS cfgJoin (List.replicate 8 0)).threads.map (·.1) = [1, 0] := by
    decide +kernel
  have hreg := safeInterface_regular awPm kAtomic mutexLayout (K := gK tyB)
    (natContract_inhabited tyB true) T D
  have hall : ∀ c ∈ (finS cfgJoin (List.replicate 8 0)).threads.map (·.1),
      (finS cfgJoin (List.replicate 8 0)).LegalWait c := by
    intro c hc
    rw [hk] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact hw1
    · exact hw0
  refine ⟨by decide +kernel, hw0, hw1,
    ⟨noStep_of_all fun c hc => .inr (.inr (.inr (hall c hc))), not_halts_localStop _,
      fun c hpr => ?_, 0, hw0⟩, fun hn => (ended_not_blocked (.inl hn.1)).2 hw0⟩
  obtain ⟨r, ⟨th, hd, hth, hh⟩, -⟩ := id hpr
  exact legalWait_not_pendingReject hreg (hall c (mem_keys_of_getT hth)) hpr

/-- A configuration on the initial state where a context that is not a context of the state has
a control state with a step. -/
def cfgOrphan : Config I :=
  ⟨bS, [(1, ⟨.run .skip, [], Env.empty, false⟩), (0, ⟨.ret, [], Env.empty, false⟩)]⟩

/-- **Witness: `EndedCoherent` is necessary** (B1.6, P30). In `cfgOrphan` the initial context
has finished and no other context is live, hence the configuration is `NormalTerminal`; a
context that is not live has a control state that can step. `EndedCoherent` fails. -/
theorem witness_ended_coherent_needed :
    NormalTerminal cfgOrphan ∧ ¬ EndedCoherent cfgOrphan ∧
    ∃ cfg', Step (noRealFail I) .localStop cfgOrphan (.ctl 1) cfg' := by
  refine ⟨⟨finished_of_status (by decide +kernel), others_not_live (by decide +kernel)⟩,
    fun h => ?_, _, not_halts_localStop _, .ctl (c := 1) rfl rfl rfl⟩
  have h' : (Head.ctl : Head I) = .finished := h 1 _ rfl (by decide +kernel)
  cases h'

/-! ## Initial writes (B1.6, P29) -/

/-- **Witness: `InitFirst` fails** (B1.6, P29; C31). In the graph `GW40.GI` the initial write is
the event of a context that is not the initial context: `InitFirst` fails, whatever the labels.
That write is after a modification of its unit for `mo`
(`witness_initial_write_justifies`). -/
theorem witness_initFirst_fails (lbls : List Label) :
    ¬ InitFirst GW40.GI.toGraph lbls GW40.KI GW40.initI 0 :=
  fun h => absurd (h 0 rfl).1 (by decide)

/-- `InitFirst` on a list graph with a list correspondence, from a check: every initial write
is an event of the initial context, of index less than the index of every step event. -/
theorem initFirst_of_list {n : Nat} {U V S : Type} {W : ListGraph n Nat U V S}
    {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {evs : List (Fin n)}
    {starts completes : List (Nat × Fin n)} {init : Fin n → Bool} {c₀ : Nat}
    (hcor : Corresponds W.toGraph σ lbls (listK evs starts completes))
    (h : ∀ w : Fin n, init w = true →
      (W.ev w).ctx = c₀ ∧ evs.all (fun d => decide (w.val < d.val)) = true) :
    InitFirst W.toGraph lbls (listK evs starts completes) init c₀ := by
  intro w hw
  refine ⟨(h w hw).1, fun j hj d hreq hd => ⟨?_, ?_⟩⟩
  · exact (h w hw).1.trans (hreq.symm.trans (hcor.ctx j hj d hd).symm)
  · exact of_decide_eq_true (List.all_eq_true.1 (h w hw).2 d (List.mem_of_getElem? hd))

/-- **Witness: `InitFirst` holds, and the initial write is first for `mo`** (B1.6, P29; C31,
C34). On the graph `GW40.GC` of the execution of `witness_write_cover_needed`: the initial
write of the unit is an event of the initial context before its step events, and
`init_mo_first` gives that it is before the write of the first step for `mo`. -/
theorem witness_initFirst :
    InitFirst GW40.GC.toGraph
      (eprojLabels (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)) GW40.KC
      GW40.initC 0 ∧ GW40.GC.toGraph.mo 0 2 := by
  have hx := witness_write_cover_needed.1
  have hif := initFirst_of_list (init := GW40.initC) (c₀ := 0) hx.corresponds (by decide)
  have hj : 1 < (eprojLabels
      (gTrace ty0 GW40.T GW40.D bV0 GW40.progC GW40.schedC .localStop)).length := by
    decide +kernel
  exact ⟨hif, init_mo_first hx.consistent hx.corresponds hif (w := 0) (m := 2) (u := 1) rfl
    (by decide) .init hj ((hx.corresponds.ctx 1 hj 2 rfl).symm.trans rfl) rfl (by decide)⟩

end BW

end Ern.ControlFlow
