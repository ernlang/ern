import Ern.Corpus.TypeSystemFalse

/-!
# Type system corpus: two false declarations on the pointer of a guard (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-036, TS-037 and TS-041. `Guard { ptr }` is a producer of duty: its first leaf is the phase of its protocol, and its pointer is another leaf. The pointer is used for the last time while the phase is due.

* `guard_trusted`, `guard_early`: the declarations say that the pointer may end by a residual. The calculation accepts the plan, and its program releases the pointer before the phase is neutral;
* `guard_refused`: **the guarantee refuses this declaration**, if the protocol covers the pointer, and if the declaration does not say what its protocol covers: this is an unknown coverage, which permits nothing;
* `guard_twin`: with a protocol confined to its phase, the same plan has the guarantee;
* `neighbor_trusted`, `neighbor_refused`: the same with the entry `valued`, on a type that designates the pointer as independently endable: the end of this part would abandon the duty that the neighboring phase bears (TS-037). `engaged_above`: the end of a part that contains what a protocol covers engages it too.

Nothing here tells when the unlock has been performed: that is the history of the lock (`Ern.Corpus.TypeSystemBorrows`). This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-- `Guard { ptr: *f32 }` under four contracts: 0, its protocol covers the pointer; 1, its protocol covers no other part than its phase; 2, it does not say what its protocol covers; 3, as 0, with the pointer designated as independently endable. -/
def guards : List Decl :=
  let fields := [("ptr", Ty.ptr .observe (.prim .f32))]
  [ { body := .struct fields, duty := true, proto := some (.paths [[.part 0]]) }, { body := .struct fields, duty := true, proto := some (.paths []) }, { body := .struct fields, duty := true },
    { body := .struct fields, duty := true, proto := some (.paths [[.part 0]]), endable := [{ path := [0] }] } ]

def guardCtx : TypeCtx := { decls := guards, target := carrierCtx.target }

theorem guard_decl {k : Nat} (hk : k < 4) : ∃ D, guardCtx.decls[k]? = some D ∧ D.body = .struct [("ptr", .ptr .observe (.prim .f32))] ∧ D.duty = true ∧ D.kinds = [] ∧ D.invs = [] := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ => exact ⟨_, rfl, rfl, rfl, rfl, rfl⟩

/-- The form of a guard: the phase leaf first, then the pointer. -/
def guardForm (k : Nat) : Form := .node [.leaf (.phase k), .leaf (.ptr .observe (.prim .f32))]

theorem guard_form {k : Nat} (hk : k < 4) : FormOf guardCtx plain (.app k .nil) (guardForm k) := by
  obtain ⟨D, hD, hb, hd, hn, -⟩ := guard_decl hk
  have := FormOf.struct (Γ := guardCtx) (I := plain) (as := .nil) hD hb (by rw [hn]; trivial) (.cons (.ptr (.prim _)) .nil)
  rw [hd] at this; exact this

/-- The frame: the provider 0, the slot 1, the scalar 2, and the guard at 3, with its phase 4 and its pointer 5. The pointer is declared as a residual, or as independently endable. -/
def guarding : Stage where
  frame := [(none, 0), (none, 0), (none, 0), (none, 0), (some 3, 3), (some 3, 2)]
  residual := [5]
  via := [(20, 5)]
def neighboring : Stage := { guarding with residual := [], valued := [5] }

theorem guarding_sane : guarding.Sane ∧ neighboring.Sane := by decide +kernel

/-- The phase opens, the pointer is stored and used, the origin is written again, and the phase is closed at last. -/
def holding (E : Stage) : E.Body true := steps [put 2 5, put 4 1, one (.derive (.var 2) .observe) (some 20), one (.install (.var 20) (.var 5)), get 20, put 2 6, put 4 0]
def closing (E : Stage) : Head (E.Θ true) Empty → Bool
  | .write (.var 4) (.lit (.data [0])) => true
  | _ => false
def relinquished : guarding.Body true := (holding guarding).insert (endsIn [(.after 17 false none, [.release (.var 20)])])
def dropped : neighboring.Body true := (holding neighboring).insert (endsIn [(.after 17 false none, [.endV (.var 5)])])

set_option maxRecDepth 50000 in
theorem guarding_designated : designate (guarding.decls true (holding guarding)) 3000 (holding guarding) = some (.ok relinquished) := designate_of (t := [(.after 17 false none, [.release (.var 20)])]) (by decide +kernel) rfl
set_option maxRecDepth 50000 in
theorem neighboring_designated : designate (neighboring.decls true (holding neighboring)) 3000 (holding neighboring) = some (.ok dropped) := designate_of (t := [(.after 17 false none, [.endV (.var 5)])]) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
/-- **The calculation accepts the plan with the false residual** (TS-041: "A positive residual declaration contrary to the guard contract fails its justification, even when only another leaf carries the phase"): it reads the entry, and no type. -/
theorem guard_trusted : Verdict (holding guarding) relinquished (closing guarding) where
  designated := guarding_designated
  judged := judge_of guarding_designated (by decide +kernel)
  checked := by decide +kernel
  formed := by decide +kernel
  tidy := by decide +kernel
  peak := by decide +kernel
  values := by decide +kernel

set_option maxRecDepth 50000 in
/-- **And the plan with the false independent end.** -/
theorem neighbor_trusted : Verdict (holding neighboring) dropped (closing neighboring) where
  designated := neighboring_designated
  judged := judge_of neighboring_designated (by decide +kernel)
  checked := by decide +kernel
  formed := by decide +kernel
  tidy := by decide +kernel
  peak := by decide +kernel
  values := by decide +kernel

/-- **The program of the accepted plan releases the pointer while the phase is due**: the phase has the code 1 before the O3 and after it. -/
theorem guard_early : ∃ st st' w, Succ 0 (.release 4 : Demand (guarding.Θ true)) st .none w st' ∧ StateOf (guarding.decls true (holding guarding)) ((guarding.rules true (holding guarding) (closing guarding)).on (guarding.decls true (holding guarding)) relinquished) relinquished st ∧ (HeldBy st.S 4 5 ∧ st.V 4 = some 1) ∧ st'.V 4 = some 1 :=
  performs guarding_sane.1 guard_trusted 20 (.release 4) (.inl ⟨4, rfl⟩) (by decide +kernel)

/-- The program of the other one ends the pointer while the neighboring phase is due. -/
theorem neighbor_early : ∃ st st' w, Succ 0 (.endV 5 : Demand (neighboring.Θ true)) st .none w st' ∧ StateOf (neighboring.decls true (holding neighboring)) ((neighboring.rules true (holding neighboring) (closing neighboring)).on (neighboring.decls true (holding neighboring)) dropped) dropped st ∧
    (st.S.flat.Usable 4 ∧ region st.S 4 = [4] ∧ st.V 4 = some 1) ∧ True :=
  performs (ψ := fun _ => True) guarding_sane.2 neighbor_trusted 20 (.endV 5) (.inr ⟨5, rfl⟩) (by decide +kernel)

/-- What the contract `k` of `guards` publishes for the frame. -/
def guarded {Γ : Decls} (hΓ : Γ.places = guarding.frame) (k : Nat) (hk : k < 4) : Published Γ where
  ctx := guardCtx
  inv := plain
  carriers := [.prim .f32, .prim .f32, .prim .f32, .app k .nil]
  forms := [.leaf (.scalar .f32), .leaf (.scalar .f32), .leaf (.scalar .f32), guardForm k]
  formed := .cons (scalar_form .f32) (.cons (scalar_form .f32) (.cons (scalar_form .f32) (.cons (guard_form hk) .nil)))
  kind := kindCode
  placed := hΓ

section
variable {Γ : Decls} (hΓ : Γ.places = guarding.frame) {k : Nat} (hk : k < 4)

/-- The role of the pointer, computed after the phase leaf: the place 5, in the carrier at 3. -/
theorem guard_role : (guarded hΓ k hk).Role 3 (.app k .nil) [0] 5 := by
  obtain ⟨D, hD, hb, hd, -⟩ := guard_decl hk
  exact ⟨⟨3, rfl, rfl⟩, 2, (spot_field hD hb (i := 0) rfl (guard_form hk)).2 (by rw [show D.lead = 1 by unfold Decl.lead; rw [hd]; rfl]; rfl), rfl⟩

end

/-- The permission of the pointer is that which the coverage of the protocol leaves. -/
theorem guard_residual {k : Nat} (hk : k < 4) {D : Decl} (hD : guardCtx.decls[k]? = some D) : Residual guardCtx (.app k .nil) [0] ↔ ∀ s ∈ D.covers, ¬ s.Blocks [0] := by
  obtain ⟨D', hD', hb, -⟩ := guard_decl hk
  rw [hD] at hD'; cases hD'
  constructor
  · intro h
    cases h with
    | part hn _ _ => exact fun s hs => hn s (by simp only [coversOf]; rw [hD]; exact hs)
    | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · exact fun h => .part (by simp only [coversOf]; rw [hD]; exact h) (.field hD hb (i := 0) rfl) .here

/-- **The guarantee refuses the residual of the pointer of a guard** (TS-041), whatever plan and rules are beside: if the protocol covers the pointer, and if the coverage is not declared. The phase is another leaf in both cases. -/
theorem guard_refused (G : Rules) (d : guarding.Body true) : ¬ ResidualFaithful (guarded (Γ := guarding.decls true (holding guarding)) rfl 0 (by decide)) G d ∧ ¬ ResidualFaithful (guarded (Γ := guarding.decls true (holding guarding)) rfl 2 (by decide)) G d := by
  have no : ∀ k (hk : k < 4) (D : Decl) (s : Scope), guardCtx.decls[k]? = some D → s ∈ D.covers → s.Blocks [0] → ¬ ResidualFaithful (guarded (Γ := guarding.decls true (holding guarding)) rfl k hk) G d := fun k hk D s hD hs hb h =>
    (guard_residual hk hD).1 ((h ⟨0, 5, false⟩ (by decide)).2 _ _ _ (guard_role rfl hk)).1 s hs hb
  exact ⟨no 0 _ guards[0] (.paths [[.part 0]]) rfl (List.mem_singleton_self _) (by decide), no 2 _ guards[2] .unknown rfl (List.mem_singleton_self _) trivial⟩

/-- **The twin**: with a protocol that covers no other part than its phase, the same plan has the guarantee. -/
theorem guard_twin (G : Rules) (d : guarding.Body true) : ResidualFaithful (guarded (Γ := guarding.decls true (holding guarding)) rfl 1 (by decide)) G d :=
  residual_of (by decide) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    refine ⟨3, _, _, guard_role rfl (by decide), (guard_residual (D := guards[1]) (by decide) rfl).2 fun s hs => ?_, fun J v c n D rest hB => ?_⟩
    · obtain rfl := List.mem_singleton.1 (show s ∈ [Scope.paths []] from hs); decide
    · obtain ⟨-, -, -, hJ⟩ := Published.binds_field (B := guarded (Γ := guarding.decls true (holding guarding)) rfl 1 (by decide)) (D := guards[1]) rfl rfl (i := 0) rfl nofun hB
      cases hJ

/-- **The guarantee refuses the independent end of the pointer**, though its type designates it (TS-037: "abandon no duty, including one borne by a neighboring part"): the protocol covers this part, its phase is the neighbor 4, and the accepted program ends the pointer while this phase is due. The neighbor comes from the declaration, and cannot be left out. -/
theorem neighbor_refused : EndsAt guardCtx (.app 3 .nil) [0] ∧ ¬ ValuedFaithful (guarded (Γ := neighboring.decls true (holding neighboring)) rfl 3 (by decide)) (neighboring.rules true (holding neighboring) (closing neighboring)) dropped := by
  refine ⟨⟨[], 3, .nil, [0], guards[3], .here (D := guards[3]) rfl nofun, rfl, _, List.mem_singleton_self _, rfl⟩, fun h => ?_⟩
  obtain ⟨st, st', w, hs, hst, ⟨hu, hr, hv⟩, -⟩ := neighbor_early
  refine (((h ⟨0, 5, false⟩ (by decide)).2 _ _ _ (guard_role rfl (by decide))).2.2 0 st st' .none w hst hs).2.1 4 (.inl ?_) (owing_iff.2 ⟨hu, 4, by rw [hr]; exact List.mem_singleton_self _, 1, hv, by decide⟩)
  exact ⟨[], 3, .nil, [0], guards[3], .paths [[.part 0]], 3, .here (D := guards[3]) rfl nofun, rfl, rfl, rfl, by decide, ⟨⟨3, rfl, rfl⟩, 0, ⟨_, [], guard_form (by decide), .here, rfl⟩, rfl⟩, rfl⟩

/-- **The end of a part that contains what a protocol covers engages this protocol** (TS-037): a path of the protocol goes through the part, though it covers no pointer at the part itself. An unrelated part is not engaged. -/
theorem engaged_above : (Scope.paths [[.part 0, .part 1]]).Meets [0] ∧ ¬ (Scope.paths [[.part 0, .part 1]]).Blocks [0] ∧ ¬ (Scope.paths [[.part 0, .part 1]]).Meets [1] ∧ ¬ (Scope.paths []).Meets [0] := by decide

end Ern.Corpus.TypeSystem
