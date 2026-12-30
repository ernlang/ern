import Ern.ControlFlow.Screened
import Ern.Corpus.ControlFlowScripts

/-!
# Control flow corpus: the committed suffix of a launch, on a concrete state (test module)

The creator has three locals: `y`, which a parameter `ModifyAccess` borrows; `z`, which a parameter by value takes, with a separate witness; and `x`, which it yields in observation. Another context lives, and writes its own local between two replacements.

* `Poised`, `poised_warranted`: a computed form of the criterion of the suffix, on a state without dependence;
* `boundary_warranted`: the state at the boundary satisfies it, with what the declarations give (`Billed`) and the rule R2;
* `suffix_runs`: the whole suffix from this state, with steps of the other context between two replacements and before the creation, and of the created context before the last O3; `suffix_legal`: each request is legal where it is issued, by the general result.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Committed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Scripts

/-! ## The criterion, computed -/

/-- Each authority of the state satisfies `φ`. -/
def Each (S : SC) (φ : Nat → Authority → Prop) : Prop := ∀ j < S.A.length, OptP (S.A[j]?) (φ j) True

instance instDecidableEach {S : SC} {φ : Nat → Authority → Prop} [∀ j z, Decidable (φ j z)] : Decidable (Each S φ) := by unfold Each; infer_instance

theorem Each.at {S : SC} {φ : Nat → Authority → Prop} (h : Each S φ) {j : Nat} {z : Authority} (hz : S.A[j]? = some z) : φ j z := by
  have := h j (lt_of_getElem? hz); rw [hz] at this; exact this

/-- `Swayed`, computed for a provider that the frame `f` holds. -/
def Sways (S : SC) (f : Nat) (R : List Nat) (a p : Nat) : Prop := OptP (S.A[a]?) (fun y => y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ (∀ l ∈ region S p, l ∈ y.footprint) ∧ y.origin = none) False ∧
  Each S (fun j z => z.active = true → a ∈ S.flat.ancs j → (∃ l ∈ region S p, l ∈ z.footprint) → j ∈ R) ∧ p < S.P.length

instance (S : SC) (f : Nat) (R : List Nat) (a p : Nat) : Decidable (Sways S f R a p) := by
  unfold Sways; refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_) <;> infer_instance

theorem Sways.swayed {S : SC} {c f : Nat} {R : List Nat} {a p : Nat} (h : Sways S f R a p) : Swayed S c f R a p := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  cases hy : S.A[a]? with
  | none => rw [hy] at h₁; exact h₁.elim
  | some y =>
    rw [hy] at h₁
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h₁
    exact ⟨⟨y, hy, g₁, g₂, g₃, g₄⟩, fun l hl j z hz za hj hlz => h₂.at hz za hj ⟨l, hl, hlz⟩, .inl fun y' hy' => by cases hy.symm.trans hy'; exact g₅, h₃⟩

/-- `Outstanding`, computed on a state without dependence. -/
def Stands (S : SC) (f h p : Nat) : Prop := OptP (S.A[h]?) (fun y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame f ∧ y.mode = .observe ∧ y.footprint = region S p) False ∧ Each S (fun _ z => z.origin ≠ some h) ∧ p < S.P.length

instance (S : SC) (f h p : Nat) : Decidable (Stands S f h p) := by unfold Stands; infer_instance

theorem Stands.outstanding {S : SC} {f h p : Nat} (hD : ∀ q, S.D q = []) (hs : Stands S f h p) : Outstanding S f h p := by
  obtain ⟨h₁, h₂, h₃⟩ := hs
  cases hy : S.A[h]? with
  | none => rw [hy] at h₁; exact h₁.elim
  | some y =>
    rw [hy] at h₁
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h₁
    exact ⟨⟨y.footprint, ⟨y, hy, g₁, g₂, g₃, g₄, rfl⟩, fun l => by rw [g₅]⟩, fun j z hz => h₂.at hz, (fun q hq => by rw [hD q] at hq; cases hq), h₃⟩

/-- A value that moves alone, computed on a state without dependence. -/
def Alone (S : SC) (f p : Nat) : Prop := S.flat.Usable p ∧ Each S (fun _ y => y.active = true → match y.holder with
    | .place q => ¬ partOf S.P q p
    | .frame _ => True) ∧ (∀ q < S.P.length, S.flat.Usable q → OptP (S.P[q]?) (fun pl => match pl.owner with
    | .place r => ¬ partOf S.P r p
    | .frame _ => True) True) ∧ (∀ l ∈ region S p, S.I l = .init ∧ S.flat.pin l = false) ∧ ∃ r ∈ List.range S.P.length, partOf S.P p r ∧ OptP (S.P[r]?) (fun pl => pl.owner = .frame f) False

instance (S : SC) (f p : Nat) : Decidable (Alone S f p) := by
  unfold Alone
  refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)))
  · infer_instance
  · refine @instDecidableEach _ _ fun j y => @instDecidableForall _ _ _ ?_
    split <;> infer_instance
  · refine @Nat.decidableBallLT _ _ fun q _ => @instDecidableForall _ _ _ ?_
    unfold OptP; split
    · dsimp only; split <;> infer_instance
    · infer_instance
  · infer_instance
  · infer_instance

theorem Alone.cargo {S : SC} {f p : Nat} (hD : ∀ q, S.D q = []) (h : Alone S f p) : Cargo Θf.ks.toK S p ∧ AtHome S f p := by
  obtain ⟨h₁, h₂, h₃, h₄, r, -, h₅, h₆⟩ := h
  refine ⟨⟨h₁, ⟨fun j y hy ya q hh hq => ?_, fun q hq pl r hpl ho hr => ?_, fun r _ => hD r⟩, fun l hl => (h₄ l hl).1, fun l hl => ⟨unpinnedF l, (h₄ l hl).2⟩⟩, ?_⟩
  · have := h₂.at hy ya; rw [hh] at this; exact this hq
  · have := h₃ q (lt_of_getElem? hpl) hq; rw [hpl] at this
    have : match pl.owner with
      | .place r => ¬ partOf S.P r p
      | .frame _ => True := this
    rw [ho] at this; exact this hr
  · cases hp : S.P[r]? with
    | none => rw [hp] at h₆; exact h₆.elim
    | some pl => rw [hp] at h₆; exact ⟨r, pl, h₅, hp, h₆⟩

/-! ## The state at the boundary -/

/-- `y`, `z` and `x` are the places 0, 1 and 2, of the frame 1; the other context has the local 3. The three reservations are the authorities 4, 5 and 6 (B7.3). -/
def reserved : List Move := [(0, .bootEnter [] [Scripts.cell, Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none), (0, .write 1 1 [6], .none), (0, .write 2 2 [7], .none), (0, .launch [] [Scripts.cell] [], .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 1 .observe, .none), (0, .derive 2 2 .observe, .none)]

theorem reserved_plays : (play reserved Scripts.start).isSome = true := by decide +kernel

theorem lib_empty {st : Shared} (h₁ : st.L.reg.isEmpty = true) (h₂ : st.L.ar.isEmpty = true) : st.L = ⟨[], []⟩ := by
  obtain ⟨S, V, reg, ar⟩ := st
  rw [List.isEmpty_iff.1 (show reg.isEmpty = true from h₁), List.isEmpty_iff.1 (show ar.isEmpty = true from h₂)]

/-- The state at `CommitBegin`. -/
def boundary : Shared := (play reserved Scripts.start).get reserved_plays

theorem boundary_steps : Steps Scripts.start reserved boundary := play_steps (Option.some_get _).symm

attribute [local irreducible] boundary

theorem disjointF : DDSound Θf.ks.toK := fun _ _ h => h.elim

theorem start_kernel : KInvCA Scripts.start.S ∧ LibInv Θf.L Scripts.start.kern := init_inv (k := Θf.ks.toK) (statics := []) disjointF (by decide) Θf.L

theorem steps_kernel {st st' : Shared} {l : List Move} (h : Steps st l st') (hk : KInvCA st.S ∧ LibInv Θf.L st.kern) : KInvCA st'.S ∧ LibInv Θf.L st'.kern := by
  obtain ⟨_, h⟩ := h.trace
  exact trace_inv disjointF h.restricted hk.1 hk.2

theorem boundary_kernel : KInvCA boundary.S ∧ LibInv Θf.L boundary.kern := steps_kernel boundary_steps start_kernel

/-- A request that makes no dependence (S1 §60–§72). -/
def Quiet : Demand Θf → Bool
  | .bootEnter _ _ | .write _ _ _ | .derive _ _ _ | .release _ | .launch _ _ _ | .join _ => true
  | _ => false

theorem quiet_deps {c : Nat} {d : Demand Θf} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hq : Quiet d = true) (hs : Succ c d st o w st') (h : ∀ q, st.S.D q = []) : ∀ q, st'.S.D q = [] := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  intro q
  cases d with
  | bootEnter ps ls =>
    rw [hS]
    show (if st.S.P.length ≤ q then [] else st.S.D q) = []
    rw [h]; split <;> rfl
  | write | derive => rw [hS]; exact h q
  | release a => rw [hS]; show (releaseEff _ _).D q = []; unfold releaseEff; split <;> simp [show (st.S.view c).D q = [] from h q]
  | launch ps s vs =>
    refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
    rw [hS] at hx
    obtain ⟨q', hq'⟩ := (launch_deps _ _ _ _ _).2 q x hx
    rw [h] at hq'; cases hq'
  | join => rw [hS]; exact h q
  | _ => cases hq

theorem steps_deps {st st' : Shared} {l : List Move} (h : Steps st l st') (hq : ∀ x ∈ l, Quiet x.2.1 = true) (hd : ∀ q, st.S.D q = []) : ∀ q, st'.S.D q = [] := by
  induction h with
  | nil => exact hd
  | cons hs _ ih => exact ih (fun x hx => hq x (.tail _ hx)) (quiet_deps (hq _ (.head _)) hs hd)

theorem boundary_deps : ∀ q, boundary.S.D q = [] := steps_deps boundary_steps (by decide) fun _ => rfl

/-- The value of `z` goes to the only local of the created context; its witness will be the authority 8. -/
def moved : List (Nat × Nat × Nat) := [(8, 1, 0)]

/-- What remains to do at the boundary (B7.3): the ends of the reservations of `y` and `z`, then the access on `y` and the witness of `z`. The reservation of `x` is kept, to be yielded. -/
def position : Itinerary := .before [(4, 0), (5, 1)] [(0, 0, .modify), (1, 1, .modify)] []

theorem boundary_lib : boundary.L = ⟨[], []⟩ := by
  have h : boundary.L.reg.isEmpty = true ∧ boundary.L.ar.isEmpty = true := by decide +kernel
  exact lib_empty h.1 h.2

/-- The rule R2 for this launch (B7.3): the created context reaches no leaf of `z`, so its witness is separate. This is computed before any acquisition. -/
theorem boundary_ruled : Unreached boundary.S [1] [6] [[0]] 1 ∧ ¬ Unreached boundary.S [0] [6] [[0]] 0 := by decide +kernel

theorem boundary_billed : Billed Θf boundary.S.P 0 [Scripts.cell] moved where
  locals n := by intro i hi; simp [UnitShape.at, LocalShape.toShape, Scripts.cell] at hi ⊢; subst hi; simp [OptP]
  roots n v hv := by cases List.mem_singleton.1 hv; simp [rootIdx, UnitShape.at, LocalShape.toShape, Scripts.cell]
  distinct := by decide
  types S _ v _ := fun l _ => by
    unfold OptP; split
    · exact ⟨⟨fun h => absurd (ordinaryF _) h, fun h => absurd (ordinaryF _) h⟩, rfl⟩
    · trivial

/-- What is computed at the boundary. -/
def Poised (S : SC) : Prop := (S.view 0).top = 1 ∧ 1 ∈ S.stk 0 ∧ (Stands S 1 4 0 ∧ Stands S 1 5 1 ∧ Stands S 1 6 2) ∧ (Sways S 1 [4, 5] 0 0 ∧ Sways S 1 [4, 5] 1 1) ∧ (S.flat.Usable 0 ∧ S.flat.Usable 1) ∧ Alone S 1 1 ∧
  (region S 0 = [0] ∧ region S 1 = [1] ∧ region S 2 = [2]) ∧ SameShape (spawnCreate S 0 (UnitShape.at [Scripts.cell] S.P.length)).P 1 (S.P.length + 0)

theorem boundary_poised : Poised boundary.S := by
  unfold Poised
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ⟨?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel

/-- **The state at the boundary satisfies the criterion of the suffix** (B7.4). -/
theorem boundary_warranted : position.Holds Θf 0 1 [Scripts.cell] moved [(6, 2)] boundary := by
  obtain ⟨h₁, h₂, ⟨h₃, h₄, h₅⟩, ⟨h₆, h₇⟩, ⟨h₈, h₉⟩, h₁₀, ⟨r₀, r₁, r₂⟩, h₁₁⟩ := boundary_poised
  have hD := boundary_deps
  have o₄ := h₃.outstanding hD
  have o₅ := h₄.outstanding hD
  have o₆ := h₅.outstanding hD
  have ap : ∀ {p q}, region boundary.S p = [p] → region boundary.S q = [q] → p ≠ q → ApartFrom boundary.S p q := fun hp hq hne l h₁ h₂ => by
    rw [hq] at h₁; rw [hp] at h₂; cases List.mem_singleton.1 h₁; exact hne (List.mem_singleton.1 h₂).symm
  obtain ⟨c₁, c₂⟩ := h₁₀.cargo hD
  refine ⟨⟨boundary_kernel.2, .inl boundary_lib⟩, h₁, ⟨h₂, ?_, by decide, ?_, ?_, nofun, ?_, nofun⟩, fun _ => rfl, ?_, nofun, nofun, ?_, ?_, ?_, ?_, .cons nofun .nil⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl
    · exact h₆.swayed
    · exact h₇.swayed
  · intro x hx; cases List.mem_singleton.1 hx; exact o₆
  · refine .cons (fun y hy => ?_) (.cons nofun .nil)
    cases List.mem_singleton.1 hy
    exact ⟨ap r₁ r₀ (by decide), ap r₀ r₁ (by decide)⟩
  · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption
  · intro v hv; cases List.mem_singleton.1 hv; exact ⟨c₁, c₂, fun l _ => ⟨ordinaryF l, unsyncedF l⟩⟩
  · intro v hv; cases List.mem_singleton.1 hv; exact .inr ⟨(1, 1, .modify), by decide, rfl, rfl⟩
  · intro v hv; cases List.mem_singleton.1 hv
    refine ⟨fun x hx => by cases List.mem_singleton.1 hx; exact ap r₁ r₂ (by decide), fun x hx => ?_⟩
    simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact .inr (ap r₁ r₀ (by decide))
    · exact .inl rfl
  · intro v hv; cases List.mem_singleton.1 hv; exact h₁₁

/-! ## The suffix, with steps of the others -/

/-- The position after a request of the creator, or after one of another context. -/
def past (n : Nat) (x : Move) (i : Itinerary) : Option Itinerary := if x.1 = 0 then match x.2.1, i with
    | .release a, .before (y :: ends) takes got => if a = y.1 then some (.before ends takes got) else none
    | .derive b q m, .before [] (y :: takes) got => if (b, q, m) = y then some (.before [] takes (got ++ [(n, y.2.1, y.2.2)])) else none
    | .launch ps s vs, .before [] [] got => if s = [Scripts.cell] ∧ vs = moved ∧ (∀ p ∈ ps, p ∈ [6] ∨ ∃ x ∈ got, x.1 = p ∧ ∀ v ∈ moved, v.2.1 ≠ x.2.1) then some (.after (got.filter fun x => decide (x.1 ∉ ps))) else none
    | .release a, .after (y :: left) => if a = y.1 then some (.after left) else none
    | _, _ => none
  else match x.2.1 with
    | .depend _ _ _ => none
    | _ => some i

theorem past_pace {x : Move} {i j : Itinerary} {st st' : Shared} {w : Edge × Option LVal} (hs : Succ x.1 x.2.1 st x.2.2 w st') (hk : KInvCA st.S ∧ LibInv Θf.L st.kern) (hL : st'.L = ⟨[], []⟩) (h : past st.S.A.length x i = some j) :
    Pace (Forbears Θf moved [(6, 2)]) 0 [Scripts.cell] moved [(6, 2)] (st, i) (st', j) := by
  obtain ⟨c, d, o⟩ := x
  unfold past at h
  split at h
  · rename_i hc
    cases (show c = 0 from hc)
    dsimp only at h hs
    split at h <;> try (cases h; done)
    all_goals split at h <;> try (cases h; done)
    all_goals rename_i hx; cases h
    · cases hx; exact .release _ _ _ _ hs
    · cases hx; exact .derive _ _ _ hs
    · obtain ⟨rfl, rfl, hx⟩ := hx
      refine .launch _ _ _ ⟨hx, List.filter_sublist, fun x hx => ?_⟩ hs
      simpa using (List.mem_filter.1 hx).2
    · cases hx; exact .witness _ _ hs
  · rename_i hc
    have hd : ∀ b q x, d ≠ .depend b q x := fun b q x e => by subst e; cases h
    have : i = j := by
      dsimp only at h
      split at h
      · cases h
      · exact Option.some.inj h
    subst this
    exact .other c d i hc hs ⟨(fun _ h => nomatch h), ⟨(trace_inv disjointF (succ_trace hs).restricted hk.1 hk.2).2, .inl hL⟩, fun b q x e => absurd e (hd b q x)⟩

/-- A script from a position. -/
def follow : List Move → Shared → Itinerary → Option (Shared × Itinerary)
  | [], st, i => some (st, i)
  | x :: l, st, i => if Able x st then (past st.S.A.length x i).bind fun j => force (effect x.1 x.2.1 x.2.2 st) fun st' => if st'.L.reg.isEmpty = true ∧ st'.L.ar.isEmpty = true then follow l st' j else none else none

theorem follow_paces : ∀ {l : List Move} {st : Shared} {i : Itinerary} {σ σ₀ : Shared × Itinerary}, KInvCA st.S ∧ LibInv Θf.L st.kern → Paces (Forbears Θf moved [(6, 2)]) 0 [Scripts.cell] moved [(6, 2)] σ₀ (st, i) → follow l st i = some σ → Paces (Forbears Θf moved [(6, 2)]) 0 [Scripts.cell] moved [(6, 2)] σ₀ σ
  | [], _, _, _, _, _, h₀, h => by cases h; exact h₀
  | x :: l, st, i, σ, σ₀, hk, h₀, h => by
    unfold follow at h
    split at h
    · rename_i hx
      obtain ⟨j, hj, h⟩ := Option.bind_eq_some_iff.1 h
      rw [Force.eq] at h
      split at h
      · rename_i hL
        have hL : (effect x.1 x.2.1 x.2.2 st).L = ⟨[], []⟩ := lib_empty hL.1 hL.2
        exact follow_paces (trace_inv disjointF (succ_trace hx.succ).restricted hk.1 hk.2) (h₀.tail (past_pace hx.succ hk hL hj)) h
      · cases h
    · cases h

/-- The whole suffix (B7.3): the other context writes between the two ends, and between the two acquisitions; the created context reads the value of `z`, writes `y`, and ends, before the O3 of the witness, which does not wait for it. -/
def suffix : List Move := [(0, .release 4, .none), (1, .write 3 3 [1], .none), (0, .release 5, .none), (0, .derive 0 0 .modify, .none), (1, .write 3 3 [2], .none), (0, .derive 1 1 .modify, .none), (1, .finish, .none),
  (0, .launch [7, 6] [Scripts.cell] moved, .none), (2, .readV 9 4, .content [6]), (2, .write 7 0 [6], .none), (0, .release 8, .none), (2, .finish, .none)]

theorem suffix_follows : ((follow suffix boundary position).map fun σ => (σ.2 matches .after [], σ.1.V 0, σ.1.V 1, σ.1.S.I 1)) = some (true, some 6, none, .moved) := by decide +kernel

/-- **The hypotheses of the general result on the suffix are satisfied together**, and the suffix goes to its last request with steps of the others in between: at each position the request is legal, by `suite_legal`. -/
theorem suffix_runs : ∃ σ, Paces (Forbears Θf moved [(6, 2)]) 0 [Scripts.cell] moved [(6, 2)] (boundary, position) σ ∧ (σ.2 matches .after []) ∧ KInvCA σ.1.S ∧ σ.2.Holds Θf 0 1 [Scripts.cell] moved [(6, 2)] σ.1 := by
  obtain ⟨σ, h₁, h₂⟩ := Option.map_eq_some_iff.1 suffix_follows
  have hp := follow_paces boundary_kernel .refl h₁
  obtain ⟨g₁, g₂, -⟩ := suite_legal (σ := (boundary, position)) (σ' := σ) (fun _ _ => trivial) disjointF boundary_billed boundary_kernel.1 (idsBound_of_deps boundary_kernel.1 fun q x hx => by rw [boundary_deps] at hx; cases hx) boundary_warranted hp
  exact ⟨σ, hp, by simpa using congrArg Prod.fst h₂, g₁, g₂⟩

end Ern.Corpus.ControlFlow.Committed
