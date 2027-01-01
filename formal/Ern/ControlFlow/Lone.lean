import Ern.ControlFlow.Realized
import Ern.ConcurrencyModel.SequentialConservativity

/-!
# The requests of a state with one live context (B8.5; S2 C24, C35, C39, C53)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.5, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C24, C35, C39 and C53. The statements are at the level of the kernel: they ask for no acceptance, and the state can record other contexts that have ended.

* `Demand.inherited`: the operation O1 to O10, or O12 to O16, that a request is, if any; `kernel_out`, `kernel_label`: its outcomes and its label are those of this operation;
* `lone_kernel`: **both directions of C24**, for each outcome, with the preconditions; `lone_succ`: the effect of a success; `lone_state`: the exercise, the ancestry and the invariants;
* `other_requests`: a request that is none of these operations gives no label of the kernel: O11 and its forms, C5, C7, C8 and the operations of the library;
* `shared_lone`: a success of an O11 on the machine is one of S1, with the same effect; `shared_agrees`: under the discipline of S2 C35 and C38 to C40, the two agree on each outcome, and this is a condition that S1 does not ask for;
* `control_silent`: a control step makes no request, and changes no shared state.

The composed actions have their own simulations. A call: `frame_renames` and `call_exit_effect`. A creation, whose phases are those of C5: `launch_ferries`, `phases_pre` and `spawned_view`. A literal, whose fields are moved, copied and lent one after the other: `Literal.after` and `five_runs` in the corpus. The end of a scope: `closed_at_landing`, over the ends that it runs one after the other. A store or an exchange on an `Atomic` leaf: `shared_lone`. The operations O17 to O19 keep the invariants of their library: `LibInv`, along each run (`Unfolding.library`), and S1 has none of them.

The restrictions of the interface of this specification (`Contract`, `Encap`) are no part of the equivalence. `shared_lone` and `shared_agrees` take OB-C21, the directional conservativity of the shared writes, to the requests. The refinement of a step by a realization (OB-C12) is an obligation of the realization.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **The operation of S1 that a request is** (B1.1.6; B1.4.2–8; S1 §60–§67, §69–§75), but an O11. -/
def Demand.inherited (st : Shared) : Demand Θ → Option KernelOp
  | .readV a p | .follow a p _ => some (.read a (region st.S p))
  | .write a p _ => some (.write a (region st.S p))
  | .endV p => some (.endUse p)
  | .derive a p m => some (.derive a (region st.S p) m)
  | .release a => some (.release a)
  | .split a _ rs => some (.split a (splitRegions st.S rs))
  | .transfer _ src _ dst => some (.transfer src dst)
  | .depend _ q x => some (.depend q x)
  | .install x _ p => some (.store x p)
  | .pin _ p => some (.pin p)
  | .unpin _ _ o => some (.unpin o)
  | .alloc pr ow s => some (.alloc pr ow (s.at st.S.P.length))
  | .free p a => some (.free p a)
  | .bootDerive src rg m => some (.derive src rg m)
  | .bootEnter ps ls => some (.enter ps ls)
  | .bootExit | .exit => some .exit
  | .enter ps s => some (.enter ps (s.at st.S.P.length))
  | _ => none

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {op : KernelOp}

theorem kernel_out (h : d.inherited st = some op) : KOut c d st o = opStepC Θ.ks.toK op c st.S := by
  cases d <;> cases h <;> rfl

theorem kernel_label (h : d.inherited st = some op) : labels st c d o = [.kernel c op] := by
  cases d <;> cases h <;> rfl

/-- **The other requests make no operation of S1** (B8.5): their labels are those of S2. -/
theorem other_requests (h : d.inherited st = none) : ∀ lbl ∈ labels st c d o, ∀ c' op', lbl ≠ .kernel c' op' := by
  have opt : ∀ {α : Type} {x : Option α} {f : α → Label}, (∀ y c' op', f y ≠ .kernel c' op') → ∀ lbl ∈ x.toList.map f, ∀ c' op', lbl ≠ .kernel c' op' := fun hf lbl hm => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hm; exact hf y
  cases d with
  | observe | cas => cases o <;> first | exact opt nofun | exact nofun
  | store => exact fun lbl hm => by cases List.mem_singleton.1 hm; exact nofun
  | rmw => cases o <;> first | (exact fun lbl hm => by cases List.mem_singleton.1 hm; exact nofun) | exact nofun
  | join | finish => exact fun lbl hm => by cases List.mem_singleton.1 hm; exact nofun
  | launch ps s vs => exact fun lbl hm => by cases List.mem_singleton.1 hm; unfold launchLabel; split <;> exact nofun
  | mutex op => cases op <;> exact opt nofun
  | value | pure => exact nofun
  | _ => cases h

/-- **Both directions of C24 for the requests** (B8.5; S2 C24): in a state where the initial context is the only live one, whatever the contexts that have ended, each outcome of a request that is an operation of S1 is an outcome of S1 on the projection, and each outcome of S1 is one of the request. The preconditions are those of S1: the request is refused exactly where S1 refuses it. -/
theorem lone_kernel (hk : FramesC st.S) (hl : ∀ c, st.S.Live c → c = 0) (h : d.inherited st = some op) :
    (∀ out, KOut 0 d st o out → op.Step Θ.ks.toK st.S.toS3 (omap SC.toS3 out)) ∧ (∀ out₃, op.Step Θ.ks.toK st.S.toS3 out₃ → ∃ out, KOut 0 d st o out ∧ omap SC.toS3 out = out₃) ∧ (Shape st.S d o → (KPre 0 d st ↔ ¬ op.Step Θ.ks.toK st.S.toS3 .reject)) := by
  obtain ⟨h₁, h₂⟩ := (sole_conservativity (k := Θ.ks.toK) hk hl).1 op
  rw [kernel_out (o := o) h]
  refine ⟨h₁, h₂, fun ho => ?_⟩
  have he : Enabled d st := by cases d <;> first | trivial | cases h
  obtain ⟨g₁, g₂, g₃⟩ := kout_agrees (c := 0) ho he
  rw [kernel_out (o := o) h] at g₁ g₂ g₃
  constructor
  · intro hp hr
    obtain ⟨out, h', e⟩ := h₂ _ hr
    cases out <;> cases e
    by_cases hf : Fails 0 d st
    · cases (g₂ hp hf _).1 h'
    · cases (g₁ hp hf _).1 h'
  · exact fun hn => Classical.byContradiction fun hp => hn (h₁ _ ((g₃ hp _).2 rfl))

/-- **The effect of a success** (B8.5; S2 C24): it is that of S1 on the projection, and the initial context stays the only live one. -/
theorem lone_succ (hk : FramesC st.S) (hl : ∀ c, st.S.Live c → c = 0) (h : d.inherited st = some op) (hs : Succ 0 d st o w st') : op.Step Θ.ks.toK st.S.toS3 (.ok st'.S.toS3) ∧ ∀ c, st'.S.Live c → c = 0 := by
  have hs := hs.2.2.1
  rw [kernel_out h] at hs
  exact ((sole_conservativity hk hl).2.1 op _ hs).symm

/-- **The exercise of the authorities, the ancestry of the frames and the invariant are those of S1** in such a state (B8.5; S2 C24). `FramesC` comes from the invariant that each reached state has (`lrun_kInvCA`), whatever the contexts that have ended. -/
theorem lone_state (hk : KInvCA st.S) (hl : ∀ c, st.S.Live c → c = 0) : FramesC st.S ∧ st.S.view 0 = st.S.toS3 ∧ (∀ g f, st.S.ancestorC g f ↔ ancestor (st.S.stk 0) g f) ∧ KInv st.S.toS3 := by
  obtain ⟨-, -, h₃, h₄, h₅⟩ := sole_conservativity (k := ⟨fun _ _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ => False, fun _ _ => False, fun _ _ _ => False⟩) hk.1.1.1 hl
  exact ⟨hk.1.1.1, h₃, h₄, (h₅.1 hk.1).2⟩

/-! ## The shared writes (B8.5; S2 C35, C38–C40, C53) -/

/-- **A shared write that succeeds on the machine succeeds in S1, with the same effect** (B8.5, `ok_concurrent ⇒ ok_S1`; S2 C35, C39): a store, a read-modify-write, and the success of an exchange; its failure is a read, which changes nothing. -/
theorem shared_lone (hk : FramesC st.S) (hl : ∀ c, st.S.Live c → c = 0) (hs : Succ 0 d st o w st') :
    (∀ a p ord vs, d = .store a p ord vs → KernelOp.Step Θ.ks.toK (.writeShared a (region st.S p)) st.S.toS3 (.ok st'.S.toS3)) ∧ (∀ a p ord f args, d = .rmw a p ord f args → KernelOp.Step Θ.ks.toK (.writeShared a (region st.S p)) st.S.toS3 (.ok st'.S.toS3)) ∧
      (∀ a p sc fl q e n v, d = .cas a p sc fl q e n → o = .cas v true → KernelOp.Step Θ.ks.toK (.writeShared a (region st.S p)) st.S.toS3 (.ok st'.S.toS3)) ∧ ((∃ a p ord, d = .observe a p ord) ∨ (∃ a p sc fl q e n v, d = .cas a p sc fl q e n ∧ o = .cas v false) → st'.S = st.S) := by
  have up : ∀ {a ls}, opStepC Θ.ks.toK (.writeShared a ls) 0 st.S (.ok st'.S) → KernelOp.Step Θ.ks.toK (.writeShared a ls) st.S.toS3 (.ok st'.S.toS3) := fun h => ((sole_conservativity hk hl).2.1 _ _ h).2
  have hsh := hs.1
  have hs := hs.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro a p ord vs rfl; exact up (writeSharedC_ok_kernel hs)
  · rintro a p ord f args rfl
    cases o with
    | val v => exact up (writeSharedC_ok_kernel hs)
    | _ => exact hsh.elim
  · rintro a p sc fl q e n v rfl rfl
    cases hu : unitOf (region st.S p) with
    | none => simp only [KOut, hu] at hs; cases hs
    | some l =>
      simp only [KOut, hu] at hs
      rw [unitOf_eq hu]
      rcases hs with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · exact up (writeSharedC_ok_kernel h)
  · rintro (⟨a, p, ord, rfl⟩ | ⟨a, p, sc, fl, q, e, n, v, rfl, rfl⟩) <;> cases hu : unitOf (region st.S p) <;> simp only [KOut, hu] at hs
    · cases hs
    · exact readShared_ok_eq hs
    · cases hs
    · rcases hs with ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · exact readShared_ok_eq h

/-- **Where the discipline that S2 adds is met, a shared write has the outcomes of S1** (B8.5; S2 C35, C38–C40, C53): the class and the shape of the region, the order, and the initialization that a read-modify-write needs. These are hypotheses on both sides: S1 asks for none of them. -/
theorem shared_agrees {ks : KShared} {s : SC} (hk : FramesC s) (hl : ∀ c, s.Live c → c = 0) {a : Nat} {ls : List Nat} {ord : Option MemOrder} {kind : WriteKind} (hd : WriteDisciplineOK ks ls ord kind) (hi : kind ≠ .store → ∀ l ∈ ls, (s.view 0).I l = .init) :
    (∀ out, WriteSharedCStep ks s 0 a ls ord kind out → KernelOp.Step ks.toK (.writeShared a ls) s.toS3 (omap SC.toS3 out)) ∧ ∀ out₃, KernelOp.Step ks.toK (.writeShared a ls) s.toS3 out₃ → ∃ out, WriteSharedCStep ks s 0 a ls ord kind out ∧ omap SC.toS3 out = out₃ := by
  obtain ⟨h₁, h₂⟩ := (sole_conservativity (k := ks.toK) hk hl).1 (.writeShared a ls)
  have hp : WriteSharedCPre ks s 0 a ls ord kind ↔ WriteSharedPre ks.toK (s.view 0) a ls := ⟨fun h => h.o11, fun h => ⟨h, hd, hi⟩⟩
  have key : ∀ out, WriteSharedCStep ks s 0 a ls ord kind out ↔ opStepC ks.toK (.writeShared a ls) 0 s out := fun out => by
    constructor
    · rintro (⟨h⟩ | ⟨h⟩)
      · exact ⟨_, .ok (hp.1 h), rfl⟩
      · exact ⟨_, .reject fun h' => h (hp.2 h'), rfl⟩
    · rintro ⟨_, ⟨h⟩ | ⟨h⟩, rfl⟩
      · exact .ok (hp.2 h)
      · exact .reject fun h' => h (hp.1 h')
  exact ⟨fun out h => h₁ out ((key out).1 h), fun out h => let ⟨o, h, e⟩ := h₂ out h; ⟨o, (key o).2 h, e⟩⟩

end

/-- **A control step makes no request** (B1.1.4; B8.5): the shared state stays, for a move of the control, for the completion of a control, and for a global stop. -/
theorem control_silent {P : Program Θ Empty} {m : Mach} {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {s : RunState (Ctl Θ Empty)} (h : Step P (Ext.empty Θ) m σ a s) (ha : ∀ c r o lbls new, a ≠ .op c r o lbls new) : (∃ σ', s = .running σ' ∧ σ'.st = σ.st) ∨ s = .stopped σ := by
  cases h with
  | tau | complete => exact .inl ⟨_, rfl, rfl⟩
  | trap | exhausted => exact .inr rfl
  | op => exact absurd rfl (ha _ _ _ _ _)
  | failed => exact (by assumption : Empty).elim

end Ern.ControlFlow
