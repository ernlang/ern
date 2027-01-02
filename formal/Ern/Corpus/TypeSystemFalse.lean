import Ern.Corpus.TypeSystemFidelity

/-!
# Type system corpus: three false declarations (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-033, TS-036, TS-037 and TS-055. The computed verdict trusts the declarations of TS-055, so it accepts each plan below; the guarantee refuses the false declaration, and a twin that reaches the same check has it.

* a discharge (`sealed_trusted`, `sealed_refused`, `sealed_twin`): the same write of the neutral code in two phases. The protocol of the first one declares this operation as its discharge, and that of the second one does not;
* a residual (`probe_trusted`, `probe_refused`, `probe_twin`): `Probe { target, locked }` with the invariant `self.target.x >= 0.0`, which goes through the pointer, and the same type with an invariant confined to `locked`;
* an independent end (`forced_trusted`, `forced_refused`, `forced_twin`): the same `Probe`, with the entry `valued` alone forced to true, and a type that declares this part endable.

In the two last cases the invariant that the end breaks is exhibited on an execution of the accepted program, beside the missing permission. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-! ## A false discharge (TS-033) -/

/-- Two resources with two phases: the phase 3 has the type 3, whose protocol an O10 of 0 closes, and the phase 5 has the type 5, whose protocol no O10 closes. -/
def phases : Stage where
  frame := [(none, 0), (none, 0), (none, 0), (some 2, 3), (none, 0), (some 4, 5)]

theorem phases_sane : phases.Sane := by decide +kernel

/-- The phase `p` opens, then receives the neutral code. The second write is declared as a discharge. -/
def shutting (p : Nat) : phases.Body true := steps [put p 1, put p 0]
def shuts : Head (phases.Θ true) Empty → Bool
  | .write _ (.lit (.data [0])) => true
  | _ => false

set_option maxRecDepth 50000 in
theorem shutting_designated : ∀ p ∈ [3, 5], designate (phases.decls true (shutting p)) 3000 (shutting p) = some (.ok ((shutting p).insert (endsIn []))) := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact designate_of (t := []) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
/-- **The calculation accepts both plans** (TS-033: "even if a calculation trusting the entry accepts the write"). -/
theorem sealed_trusted : ∀ p ∈ [3, 5], Verdict (shutting p) ((shutting p).insert (endsIn [])) shuts := by
  intro p hp
  have hd := shutting_designated p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> exact
    { designated := hd, judged := judge_of hd (by decide +kernel), checked := by decide +kernel, formed := by decide +kernel, tidy := by decide +kernel, peak := by decide +kernel, values := by decide +kernel }

/-- The closing write of each plan is reached, with its success, while its phase is due. -/
theorem shutting_reached : ∀ p ∈ [3, 5], ∃ st st' w, Succ 0 (.write (phases.authOf p) p [0] : Demand (phases.Θ true)) st .none w st' ∧ ContentInv (phases.Θ true) st ∧ (region st.S p = [p] ∧ st.V p = some 1 ∧ st.S.flat.Usable p) := by
  intro p hp
  have hv := sealed_trusted p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · obtain ⟨st, st', w, h₁, h₂, h₃, -⟩ := performs (ψ := fun _ => True) phases_sane hv 7 (.write 2 3 [0]) (φ := fun st => region st.S 3 = [3] ∧ st.V 3 = some 1 ∧ st.S.flat.Usable 3) (by decide +kernel)
    exact ⟨st, st', w, h₁, h₂, h₃⟩
  · obtain ⟨st, st', w, h₁, h₂, h₃, -⟩ := performs (ψ := fun _ => True) phases_sane hv 7 (.write 3 5 [0]) (φ := fun st => region st.S 5 = [5] ∧ st.V 5 = some 1 ∧ st.S.flat.Usable 5) (by decide +kernel)
    exact ⟨st, st', w, h₁, h₂, h₃⟩

/-- **The guarantee refuses the discharge that the resource denies** (TS-033): the phase 5 is overwritten while due, by a successful write at the position 4 that the plan declares as a discharge, and the contract of this resource does not hold this operation for one. The neutral code is no evidence. -/
theorem sealed_refused : ¬ SettlesFaithful (fun _ st => ContentInv (phases.Θ true) st) (phases.decls true (shutting 5)) (phases.rules true (shutting 5) shuts) ((shutting 5).insert (endsIn [])) := fun h => by
  obtain ⟨st, st', w, hs, hi, hr, hv, hu⟩ := shutting_reached 5 (by decide)
  have hb : Bearer (phases.Θ true) st 5 := ⟨owing_iff.2 ⟨hu, 5, by rw [hr]; exact List.mem_singleton_self _, 1, hv, by decide⟩, fun q hq hne ho => by
    obtain ⟨-, l, hl, -⟩ := owing_iff.1 ho
    have hl' : l ∈ region st.S 5 := footprint_sub (s := st.S.flat) hi.kernel.1.1.2 hq hl
    rw [hr, List.mem_singleton] at hl'; subst hl'
    exact hne (Nat.le_antisymm (Frames.partOf_le hq) (Frames.partOf_le (mem_footprint.1 hl).2.2)).symm⟩
  have := h 4 (by decide +kernel) (Rec.of 0 (.write (phases.authOf 5) 5 [0]) .none st st') hi
    ⟨.write (.var 5) (.lit (.data [0])), fun n => if n = 5 then some (.desig (phases.authOf 5) 5) else none, 0, _, _, _, rfl, rfl, rfl, hs⟩ 5
    ⟨hb, 5, by show 5 ∈ region st.S 5; rw [hr]; exact List.mem_singleton_self _, by show 5 ∈ ((region st.S 5).zip [0]).map (·.1); rw [hr]; exact List.mem_singleton_self _⟩
  obtain ⟨-, ⟨l, -, hl, hn, -⟩, -⟩ := this
  have hl : region st.S 5 = [l] := hl
  rw [hr] at hl; cases hl
  exact hn rfl

/-- **The twin** (TS-033: "Contrast a permitted operation and an identical positive entry"): the same write in the phase 3, whose protocol has declared it, in every state with the content invariant where no leaf of the type 5 is the place that it reaches. -/
theorem sealed_twin : ∃ st st' w, Succ 0 (.write 2 3 [0] : Demand (phases.Θ true)) st .none w st' ∧ Owing (phases.Θ true) st 3 ∧ (Rec.of 0 (.write 2 3 [0]) .none st st' : Rec (phases.Θ true) Empty).Discharges 3 := by
  obtain ⟨st, st', w, hs, hi, hr, hv, hu⟩ := shutting_reached 3 (by decide)
  have hP : st'.S.P = st.S.P := by rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; rfl
  refine ⟨st, st', w, hs, owing_iff.2 ⟨hu, 3, by rw [hr]; exact List.mem_singleton_self _, 1, hv, by decide⟩, id, ⟨3, List.mem_range.2 hu.lt, hr, by decide, by show (3, 0) ∈ (region st.S 3).zip [0]; rw [hr]; exact List.mem_singleton_self _⟩, fun ho => ?_⟩
  obtain ⟨-, l, hl, v, hv', hd⟩ := owing_iff.1 ho
  have hl : l ∈ footprint st'.S.P 3 := hl
  rw [hP] at hl
  have hl : l ∈ region st.S 3 := hl
  rw [hr, List.mem_singleton] at hl; subst hl
  have hV : st'.V 3 = some 0 := by
    rw [hs.2.2.2.1]; show setContents _ st.V (region st.S 3) [0] 3 = _
    rw [hr]; simp [setContents, assoc, ordinary_of (E := phases) (m := true) (x := 3) (by decide)]
  have hv' : st'.V 3 = some v := hv'
  rw [hV] at hv'; cases hv'; revert hd; decide

/-! ## A false residual and a false independent end (TS-036, TS-037) -/

/-- `Probe { target, locked }` under three contracts: 0, the invariant `self.target.x >= 0.0`, which goes through the pointer; 1, an invariant confined to `locked`; 2, the first invariant, with `target` declared independently endable. -/
def probes : List Decl :=
  let fields := [("target", Ty.ptr .observe (.prim .f32)), ("locked", Ty.prim .bool)]
  [{ body := .struct fields, covers := [.paths [[.part 0, .deref, .part 0]]] }, { body := .struct fields, covers := [.paths [[.part 1]]] }, { body := .struct fields, covers := [.paths [[.part 0, .deref, .part 0]]], endable := [[0]] }]

def probeCtx : TypeCtx := { decls := probes, target := carrierCtx.target }

/-- **The permissions of the three contracts** (TS-036): the invariant that goes through the pointer precludes the residual, and the one confined to `locked` leaves it. Only the third type designates the part as endable (TS-037). -/
theorem probe_permissions : ¬ Residual probeCtx (.app 0 .nil) [0] ∧ Residual probeCtx (.app 1 .nil) [0] ∧ ¬ Residual probeCtx (.app 2 .nil) [0] ∧ ¬ Endable probeCtx (.app 0 .nil) [0] ∧ Endable probeCtx (.app 2 .nil) [0] := by
  have no : ∀ d ∈ [0, 2], ¬ Residual probeCtx (.app d .nil) [0] := by
    intro d hd h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> cases h with
    | part hn _ _ => exact hn (.paths [[.part 0, .deref, .part 0]]) (List.mem_singleton_self _) (by decide)
    | alias hD hb _ => cases hD; cases hb
  refine ⟨no 0 (by decide), .part (fun s hs => ?_) (.field (D := probes[1]) rfl rfl rfl) .here, no 2 (by decide), fun h => ?_, .here (D := probes[2]) (q := [0]) rfl (List.mem_singleton_self _) (List.prefix_refl _)⟩
  · obtain rfl := List.mem_singleton.1 hs; decide
  · cases h with
    | here hD hq _ => cases hD; cases hq
    | part hc h => cases hc with
      | field hD hb hf => cases hD; cases hb; cases hf; cases h
      | payload hD hb _ => cases hD; cases hb
    | alias hD hb _ => cases hD; cases hb

/-- The frame of a `Probe` at 3, with its pointer 4 and its boolean 5, and the declared residual of the pointer; and the same frame with the entry `valued` alone. -/
def probing : Stage where
  frame := [(none, 0), (none, 0), (none, 0), (none, 0), (some 3, 2), (some 3, 1)]
  residual := [4]
  via := [(20, 4)]
def forcing : Stage := { probing with residual := [], valued := [4] }

theorem probing_sane : probing.Sane ∧ forcing.Sane := by decide +kernel

/-- The stored derivative is used, then its origin is written, and the boolean of the same value is read. -/
def borrowing (E : Stage) : E.Body true := steps [put 2 5, put 5 0, one (.derive (.var 2) .observe) (some 20), one (.install (.var 20) (.var 4)), get 20, put 2 6, get 5]
def still (E : Stage) : Head (E.Θ true) Empty → Bool := fun _ => false
def released : probing.Body true := (borrowing probing).insert (endsIn [(.after 17 false none, [.release (.var 20)])])
def forced : forcing.Body true := (borrowing forcing).insert (endsIn [(.after 17 false none, [.endV (.var 4)])])

set_option maxRecDepth 50000 in
theorem probing_designated : designate (probing.decls true (borrowing probing)) 3000 (borrowing probing) = some (.ok released) := designate_of (t := [(.after 17 false none, [.release (.var 20)])]) (by decide +kernel) rfl
set_option maxRecDepth 50000 in
theorem forcing_designated : designate (forcing.decls true (borrowing forcing)) 3000 (borrowing forcing) = some (.ok forced) := designate_of (t := [(.after 17 false none, [.endV (.var 4)])]) (by decide +kernel) rfl

set_option maxRecDepth 50000 in
/-- **The calculation accepts the plan with the declared residual**: it reads the entry, and no type. -/
theorem probe_trusted : Verdict (borrowing probing) released (still probing) where
  designated := probing_designated
  judged := judge_of probing_designated (by decide +kernel)
  checked := by decide +kernel
  formed := by decide +kernel
  tidy := by decide +kernel
  peak := by decide +kernel
  values := by decide +kernel

set_option maxRecDepth 50000 in
/-- **The calculation accepts the plan with the forced end**, and its write through the origin (TS-037: "even if the resulting write through the origin would otherwise pass"). -/
theorem forced_trusted : Verdict (borrowing forcing) forced (still forcing) where
  designated := forcing_designated
  judged := judge_of forcing_designated (by decide +kernel)
  checked := by decide +kernel
  formed := by decide +kernel
  tidy := by decide +kernel
  peak := by decide +kernel
  values := by decide +kernel

/-- The part of the invariant `self.target.x >= 0.0` that needs the pointer: an authority is stored there. -/
def targetUsable (st : Shared) : Prop := ∃ a, HeldBy st.S a 4

/-- What the type `k` of `probes` publishes for the pointer 4, with the invariants `J` still required. -/
def probed (E : Stage) (k : Nat) (J : List (Shared → Prop)) : Published (E.Θ true) where
  ctx := probeCtx
  role h := if h.site = 0 ∧ h.ix = 4 then some (.app k .nil, [0]) else none
  place h l := h.site = 0 ∧ l = h.ix
  state st := ContentInv (E.Θ true) st ∧ ∀ q, ¬ OwnedIn st.S.P 4 q
  invs _ := J

/-- The O3 of the program of `released`, and the O12 of the program of `forced`, each one with its success in a represented state where the pointer stores the authority. -/
theorem release_breaks : ∃ st st' w, Succ 0 (.release 4 : Demand (probing.Θ true)) st .none w st' ∧ ContentInv (probing.Θ true) st ∧ (HeldBy st.S 4 4 ∧ ∀ q ∈ List.range st.S.P.length, ¬ OwnedIn st.S.P 4 q) ∧ (∀ a ∈ List.range st'.S.A.length, ¬ HeldBy st'.S a 4) :=
  performs probing_sane.1 probe_trusted 20 (.release 4) (by decide +kernel)
theorem end_breaks : ∃ st st' w, Succ 0 (.endV 4 : Demand (forcing.Θ true)) st .none w st' ∧ ContentInv (forcing.Θ true) st ∧ (HeldBy st.S 4 4 ∧ ∀ q ∈ List.range st.S.P.length, ¬ OwnedIn st.S.P 4 q) ∧ (∀ a ∈ List.range st'.S.A.length, ¬ HeldBy st'.S a 4) :=
  performs probing_sane.2 forced_trusted 20 (.endV 4) (by decide +kernel)

theorem held_lt {S : SC} {a q : Nat} (h : HeldBy S a q) : a ∈ List.range S.A.length := h.elim fun _ h => List.mem_range.2 (lt_of_getElem? h.1)

/-- **The guarantee refuses the residual of `Probe`** (TS-036, TS-038), for two independent reasons: its type publishes no permission, and the O3 that the accepted program performs breaks the invariant that is still required. -/
theorem probe_refused : (∀ J, ¬ ResidualFaithful (probed probing 0 J) (probing.decls true (borrowing probing))) ∧ ∀ k, ¬ ResidualFaithful (probed probing k [targetUsable]) (probing.decls true (borrowing probing)) := by
  refine ⟨fun J h => ?_, fun k h => ?_⟩
  · obtain ⟨⟨t, p, hr, hp⟩, -⟩ := h (root 4) (by decide)
    have hr : some ((.app 0 .nil : Ty), [0]) = some (t, p) := hr
    cases hr; exact probe_permissions.1 hp
  · obtain ⟨st, st', w, hs, hi, ⟨hh, ho⟩, hn⟩ := release_breaks
    obtain ⟨-, hj⟩ := (h (root 4) (by decide)).2 4 0 4 st st' .none w ⟨rfl, rfl⟩ ⟨hi, fun q hq => ho q (List.mem_range.2 hq.lt) hq⟩ hh hs
    obtain ⟨a, ha⟩ := hj targetUsable (List.mem_singleton_self _) ⟨4, hh⟩
    exact hn a (held_lt ha) ha

/-- **The twin**: with the invariant confined to `locked`, the permission is derived, and the same plan has the guarantee (TS-036). -/
theorem probe_twin : ResidualFaithful (probed probing 1 [fun st => ∀ v, st.V 5 = some v → v < 2]) (probing.decls true (borrowing probing)) :=
  residual_of (fun h h₀ h₄ => ⟨.app 1 .nil, [0], ite_eq_left ⟨h₀, List.mem_singleton.1 h₄⟩, probe_permissions.2.1⟩) (fun _ _ h => h.2) (fun _ h => h.1) (by decide) fun _ J hJ st st' hV hj => by
    rw [List.mem_singleton.1 hJ] at hj ⊢; intro v hv; rw [hV] at hv; exact hj v hv

/-- **The guarantee refuses the forced entry `valued`** (TS-037, TS-055), for the same two reasons: no contract designates the part as endable, and the O12 that the accepted program performs breaks the invariant that is still required for the later read of `locked`. -/
theorem forced_refused : (∀ J, ¬ ValuedFaithful (probed forcing 0 J) (forcing.decls true (borrowing forcing))) ∧ ∀ k, ¬ ValuedFaithful (probed forcing k [targetUsable]) (forcing.decls true (borrowing forcing)) := by
  refine ⟨fun J h => ?_, fun k h => ?_⟩
  · obtain ⟨⟨t, p, hr, hp⟩, -⟩ := h (root 4) (by decide)
    have hr : some ((.app 0 .nil : Ty), [0]) = some (t, p) := hr
    cases hr; exact probe_permissions.2.2.2.1 hp
  · obtain ⟨st, st', w, hs, hi, ⟨hh, ho⟩, hn⟩ := end_breaks
    obtain ⟨-, -, hj⟩ := (h (root 4) (by decide)).2 4 0 st st' .none w ⟨rfl, rfl⟩ ⟨hi, fun q hq => ho q (List.mem_range.2 hq.lt) hq⟩ hs
    obtain ⟨a, ha⟩ := hj targetUsable (List.mem_singleton_self _) ⟨4, hh⟩
    exact hn a (held_lt ha) ha

/-- **The twin**: a type that designates the part as independently endable, and whose invariant on the pointer is not required once it has ended, has the guarantee on the same plan. -/
theorem forced_twin : ValuedFaithful (probed forcing 2 [fun st => ∀ v, st.V 5 = some v → v < 2]) (forcing.decls true (borrowing forcing)) :=
  valued_of (fun h h₀ h₄ => ⟨.app 2 .nil, [0], ite_eq_left ⟨h₀, List.mem_singleton.1 h₄⟩, probe_permissions.2.2.2.2⟩) (fun _ _ h => h.2) (fun _ h x hx => by rw [List.mem_singleton.1 hx]; exact h.2) (fun _ _ => id) fun _ J hJ st st' hV hj => by
    rw [List.mem_singleton.1 hJ] at hj ⊢; intro v hv; exact hj v (hV 5 v hv)

end Ern.Corpus.TypeSystem
