import Ern.Corpus.TypeSystemFidelity

/-!
# Type system corpus: three false declarations (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-033, TS-036, TS-037 and TS-055. The computed verdict trusts the declarations of TS-055, so it accepts each plan below; the guarantee refuses the false declaration, and a twin that reaches the same check has it.

* a discharge (`sealed_trusted`, `sealed_refused`, `sealed_twin`): the same write of the neutral code in two phases. The protocol of the first one declares this operation as its discharge, and that of the second one does not. The bindings of the names belong to the represented states: the twin has the whole guarantee;
* a residual (`probe_trusted`, `probe_refused`, `probe_twin`): `Probe { target, locked }` with an invariant that goes through the pointer, and the same type with an invariant confined to `locked`. An invariant that goes through the pointer and announces the scope `locked` passes the calculation, and has no justification (`narrow_unjustified`);
* an independent end (`forced_trusted`, `forced_refused`, `forced_twin`): the same `Probe`, with the entry `valued` alone forced to true; with a type that declares this part endable and does not say that the invariant ceases; and with one that says it;
* an independent end of a part that is not designated (`part_refused`), while the whole is;
* an array without element publishes no role for a pointer (`empty_unpublished`).

`probe_breaks` and `forced_breaks` exhibit the invariant that the end breaks, on an execution of the accepted program. This is a test module: no model module imports it.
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

/-- The declarations of a plan of the two phases. -/
abbrev shutDecls (p : Nat) : Decls := phases.decls true (shutting p)
abbrev shutRules (p : Nat) : Rules := phases.rules true (shutting p) shuts
abbrev shut (p : Nat) : phases.Body true := (shutting p).insert (endsIn [])

/-- The closing write is the operation of the position 4, and no other position declares a discharge. -/
theorem shutting_heads : ∀ p ∈ [3, 5], (∀ i, ((shutRules p).on (shutDecls p) (shut p)).settles i = some true ↔ i = 4) ∧ (shut p).headAt 4 = some (.write (.var p) (.lit (.data [0]))) := by
  have key : ∀ p ∈ [3, 5], (∀ i ∈ List.range 7, ((shutRules p).on (shutDecls p) (shut p)).settles i = some true ↔ i = 4) ∧ ((shut p).trace 0).length = 7 := by decide +kernel
  intro p hp
  refine ⟨fun i => ?_, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl⟩
  by_cases hi : i < 7
  · exact (key p hp).1 i (List.mem_range.2 hi)
  · refine ⟨fun h => ?_, by omega⟩
    have : ((shut p).trace 0)[i]? = none := List.getElem?_eq_none (by rw [(key p hp).2]; omega)
    simp [Rules.on, this] at h

/-- The closing write of each plan is reached and realized at the position 4, with the bindings of its control, while its phase is due (TS-033). -/
theorem shutting_reached : ∀ p ∈ [3, 5], ∃ env st st', PointAt (shutDecls p) ((shutRules p).on (shutDecls p) (shut p)) (shut p) 4 env st ∧ Realizes (shut p) 4 env (Rec.of 0 (.write (phases.authOf p) p [0]) .none st st' : Rec (phases.Θ true) Empty) ∧ (region st.S p = [p] ∧ st.V p = some 1 ∧ st.S.flat.Usable p) := by
  have key : ∀ p ∈ [3, 5], ∃ i env st st', PointAt (shutDecls p) ((shutRules p).on (shutDecls p) (shut p)) (shut p) i env st ∧ Realizes (shut p) i env (Rec.of 0 (.write (phases.authOf p) p [0]) .none st st' : Rec (phases.Θ true) Empty) ∧
      (∃ o, (shut p).headAt i = some o ∧ o.request env = some (.core (.write (phases.authOf p) p [0]))) ∧ (region st.S p = [p] ∧ st.V p = some 1 ∧ st.S.flat.Usable p) ∧ True := by
    intro p hp
    have hv := sealed_trusted p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact performs_at (ψ := fun _ => True) phases_sane hv 7 (a := 2) (p := 3) (vs := [0]) (by decide) (φ := fun st => region st.S 3 = [3] ∧ st.V 3 = some 1 ∧ st.S.flat.Usable 3) (by decide +kernel)
    · exact performs_at (ψ := fun _ => True) phases_sane hv 7 (a := 3) (p := 5) (vs := [0]) (by decide) (φ := fun st => region st.S 5 = [5] ∧ st.V 5 = some 1 ∧ st.S.flat.Usable 5) (by decide +kernel)
  intro p hp
  obtain ⟨i, env, st, st', h₁, h₂, ⟨o, h₃, h₄⟩, h₅, -⟩ := key p hp
  -- the only operation that writes the neutral code is the last one
  have only : i = 4 := by
    have hlt : i < 7 := Nat.lt_of_lt_of_eq (headAt_lt h₃) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl)
    have none_at : ∀ p ∈ [3, 5], ∀ i ∈ [0, 2, 3, 5, 6], ((shut p).headAt i).isNone = true := by decide +kernel
    have open_at : ∀ p ∈ [3, 5], (shut p).headAt 1 = some (.write (.var p) (.lit (.data [1]))) := by
      intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl <;> rfl
    by_cases h4 : i = 4
    · exact h4
    · exfalso
      by_cases h1 : i = 1
      · subst h1
        rw [open_at p hp] at h₃; cases h₃
        obtain ⟨t, -, e⟩ := Option.bind_eq_some_iff.1 h₄
        exact absurd (Demand.write.inj (Req.core.inj (Option.some.inj e))).2.2 (by decide)
      · have := none_at p hp i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
        rw [h₃] at this; cases this
  subst only
  exact ⟨env, st, st', h₁, h₂, h₅⟩

/-- **Every configuration that the two programs reach is represented at its position, with its bindings** (TS-033): the guarantee of `sealed_twin` is about all of them. -/
theorem shutting_covered {p : Nat} (hp : p ∈ [3, 5]) {σ : Config (Ctl (phases.Θ true) Empty)} (hr : Reached (shut p) σ) {q : Ctl (phases.Θ true) Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) {n : Node} {i : Nat} (hn : At (shut p) n q) (hi : n.cur = .run i) :
    PointAt (shutDecls p) ((shutRules p).on (shutDecls p) (shut p)) (shut p) i q.env σ.st := (sealed_trusted p hp).point phases_sane hr hq hu hn hi

/-- **The guarantee refuses the discharge that the resource denies** (TS-033): on a reached realization of the position 4, the phase 5 is overwritten while due by a write that the plan declares as a discharge, and the contract of this resource does not hold this operation for one. The neutral code is no evidence. -/
theorem sealed_refused : ¬ SettlesFaithful (shutDecls 5) (shutRules 5) (shut 5) := fun h => by
  obtain ⟨env, st, st', hpt, hre, hr, hv, hu⟩ := shutting_reached 5 (by decide)
  have hb : Bearer (phases.Θ true) st 5 := ⟨owing_iff.2 ⟨hu, 5, by rw [hr]; exact List.mem_singleton_self _, 1, hv, by decide⟩, fun q hq hne ho => by
    obtain ⟨-, l, hl, -⟩ := owing_iff.1 ho
    have hl' : l ∈ region st.S 5 := footprint_sub (s := st.S.flat) (ContentInv.kernel (PointAt.state hpt).content).1.1.2 hq hl
    rw [hr, List.mem_singleton] at hl'; subst hl'
    exact hne (Nat.le_antisymm (Frames.partOf_le hq) (Frames.partOf_le (mem_footprint.1 hl).2.2)).symm⟩
  have := h 4 (((shutting_heads 5 (by decide)).1 4).2 rfl) env _ hpt hre 5
    ⟨hb, 5, by show 5 ∈ region st.S 5; rw [hr]; exact List.mem_singleton_self _, by show 5 ∈ ((region st.S 5).zip [0]).map (·.1); rw [hr]; exact List.mem_singleton_self _⟩
  obtain ⟨-, ⟨l, -, hl, hn, -⟩, -⟩ := this
  have hl : region st.S 5 = [l] := hl
  rw [hr] at hl; cases hl
  exact hn rfl

/-- **The twin has the guarantee** (TS-033: "Contrast a permitted operation and an identical positive entry"): the same plan on the phase 3, whose protocol has declared this write as its discharge. It holds at each position that declares one, for each represented state with its bindings, each successful realization and each overwritten carrier. The name 3
designates the place 3 there: with another binding the state would not be represented. `shutting_reached` shows a realization. -/
theorem sealed_twin : SettlesFaithful (shutDecls 3) (shutRules 3) (shut 3) := by
  intro i hs env x hpt ⟨h, c, r, o, w, hh, hr, he, hsucc⟩ q hq
  obtain ⟨h₁, h₂⟩ := shutting_heads 3 (by decide)
  obtain rfl := (h₁ i).1 hs
  rw [h₂] at hh; cases hh
  obtain ⟨⟨a, ha⟩, hreg⟩ := named_leaf (E := phases) (m := true) (o := .var 3) (x := 3) rfl (by decide) (by decide) (by decide +kernel)
    (fun n t hn ht => always_of (m := 3000) (φ := fun _ => onPlace (.var 3) ⟨0, 3, false⟩) (by decide +kernel) hn ht) hpt
  obtain ⟨t, ht, e⟩ := Option.bind_eq_some_iff.1 hr
  rw [ha] at ht; cases ht; cases e
  rw [he] at hq ⊢
  exact closing_discharges (by rw [hreg]; decide) hpt.state.content hsucc hq

/-! ## A false residual and a false independent end (TS-036, TS-037) -/

/-- The invariant that goes through the pointer, with a scope that says `locked` only. -/
def narrowed : Inv := { scope := .paths [[.part 1]], holds := (nonneg 0).holds }

/-- `Probe { target, locked }` under five contracts: 0, an invariant that goes through the pointer, as `self.target.x >= 0.0`; 1, an invariant confined to `locked`; 2, both, with `target` declared independently endable and the first one ceasing with this end; 3, the same without a word on what ceases; 4, the first property with the scope `locked`. -/
def probes : List Decl :=
  let fields := [("target", Ty.ptr .observe (.prim .f32)), ("locked", Ty.prim .bool)]
  [ { body := .struct fields, invs := [nonneg 0] }, { body := .struct fields, invs := [coded 1] },
    { body := .struct fields, invs := [nonneg 0, coded 1], endable := [{ path := [0], ceases := [0] }] }, { body := .struct fields, invs := [nonneg 0, coded 1], endable := [{ path := [0] }] },
    { body := .struct fields, invs := [narrowed] } ]

def probeCtx : TypeCtx := { decls := probes, target := carrierCtx.target }

/-- The declaration `k` is a structure with the two fields. -/
theorem probe_decl {k : Nat} (hk : k < 5) : ∃ D, probeCtx.decls[k]? = some D ∧ D.body = .struct [("target", .ptr .observe (.prim .f32)), ("locked", .prim .bool)] ∧ D.duty = false ∧ D.kinds = [] := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ⟨_, rfl, rfl, rfl, rfl⟩

def probeForm : Form := .node [.leaf (.ptr .observe (.prim .f32)), .leaf (.scalar .bool)]

theorem probe_form {k : Nat} (hk : k < 5) : FormOf probeCtx plain (.app k .nil) probeForm := by
  obtain ⟨D, hD, hb, hd, hn⟩ := probe_decl hk
  have := FormOf.struct (Γ := probeCtx) (I := plain) (as := .nil) hD hb (by rw [hn]; trivial) (.cons (.ptr (.prim _)) (.cons (scalar_form .bool) .nil))
  rw [hd] at this; exact this

/-- What opposes the permission of the pointer is a scope of its declaration. -/
theorem probe_residual {k : Nat} (hk : k < 5) {D : Decl} (hD : probeCtx.decls[k]? = some D) : Residual probeCtx (.app k .nil) [0] ↔ ∀ s ∈ D.covers, ¬ s.Blocks [0] := by
  obtain ⟨D', hD', hb, -, -⟩ := probe_decl hk
  rw [hD] at hD'; cases hD'
  constructor
  · intro h
    cases h with
    | part hn _ _ => exact fun s hs => hn s (by simp only [coversOf]; rw [hD]; exact hs)
    | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
  · exact fun h => .part (by simp only [coversOf]; rw [hD]; exact h) (.field hD hb (i := 0) rfl) .here

/-- **The permissions of the contracts** (TS-036, TS-037): an invariant that goes through the pointer precludes the residual, and one confined to `locked` leaves it. The calculation reads the scope only, so it leaves it for the narrowed one too. The types 2 and 3 designate the part as endable, and the type 0 does not. -/
theorem probe_permissions : ¬ Residual probeCtx (.app 0 .nil) [0] ∧ Residual probeCtx (.app 1 .nil) [0] ∧ Residual probeCtx (.app 4 .nil) [0] ∧ ¬ EndsAt probeCtx (.app 0 .nil) [0] ∧ EndsAt probeCtx (.app 2 .nil) [0] ∧ EndsAt probeCtx (.app 3 .nil) [0] := by
  refine ⟨fun h => (probe_residual (D := probes[0]) (by decide) rfl).1 h (.paths [[.part 0, .deref]]) (List.mem_singleton_self _) (by decide), (probe_residual (D := probes[1]) (by decide) rfl).2 fun s hs => ?_, (probe_residual (D := probes[4]) (by decide) rfl).2 fun s hs => ?_, ?_,
    ⟨[], 2, .nil, [0], probes[2], .here (D := probes[2]) rfl nofun, rfl, _, List.mem_singleton_self _, rfl⟩, ⟨[], 3, .nil, [0], probes[3], .here (D := probes[3]) rfl nofun, rfl, _, List.mem_singleton_self _, rfl⟩⟩
  · obtain rfl := List.mem_singleton.1 (show s ∈ [Scope.paths [[.part 1]]] from hs); decide
  · obtain rfl := List.mem_singleton.1 (show s ∈ [Scope.paths [[.part 1]]] from hs); decide
  · rintro ⟨pre, d, as, rest, D, hx, hD, e, he, rfl⟩
    obtain ⟨-, rfl, -, -⟩ := crosses_field (D := probes[0]) (i := 0) rfl rfl rfl nofun hx
    cases hD; cases he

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

/-- What the contract `k` of `probes` publishes for a frame with a `Probe` after three scalars. -/
def probed {Γ : Decls} (hΓ : Γ.places = probing.frame) (k : Nat) (hk : k < 5) : Published Γ where
  ctx := probeCtx
  inv := plain
  carriers := [.prim .f32, .prim .f32, .prim .f32, .app k .nil]
  forms := [.leaf (.scalar .f32), .leaf (.scalar .f32), .leaf (.scalar .f32), probeForm]
  formed := .cons (scalar_form .f32) (.cons (scalar_form .f32) (.cons (scalar_form .f32) (.cons (probe_form hk) .nil)))
  kind := kindCode
  placed := hΓ.trans (by decide)

section
variable {Γ : Decls} (hΓ : Γ.places = probing.frame) {k : Nat} (hk : k < 5)

/-- The role of the pointer of the `Probe`, computed: the place 4, in the carrier at 3. -/
theorem probe_role : (probed hΓ k hk).Role 3 (.app k .nil) [0] 4 := by
  obtain ⟨D, hD, hb, hd, -⟩ := probe_decl hk
  exact ⟨⟨3, rfl, rfl⟩, 1, (spot_field hD hb (i := 0) rfl (probe_form hk)).2 (by rw [show D.lead = 0 by unfold Decl.lead; rw [hd]; rfl]; rfl), rfl⟩

/-- The invariants that bind the pointer are those of its declaration. -/
theorem probe_binds {J : Inv} {v : Ty} {c n : Nat} {D D' : Decl} {rest : List Nat} (hD : probeCtx.decls[k]? = some D) (h : (probed hΓ k hk).Binds 3 (.app k .nil) [0] J v c n D' rest) : D' = D ∧ rest = [0] ∧ v = .app k .nil ∧ D.invs[n]? = some J := by
  obtain ⟨D₁, hD₁, hb, -, -⟩ := probe_decl hk
  rw [hD] at hD₁; cases hD₁
  exact Published.binds_field (B := probed hΓ k hk) hD hb (i := 0) rfl nofun h

/-- Each invariant of the declaration binds the pointer, at the place 3 of the value. -/
theorem probe_bound {J : Inv} {n : Nat} {D : Decl} (hD : probeCtx.decls[k]? = some D) (hJ : D.invs[n]? = some J) : (probed hΓ k hk).Binds 3 (.app k .nil) [0] J (.app k .nil) 3 n D [0] := by
  obtain ⟨D₁, hD₁, hb, -, -⟩ := probe_decl hk
  rw [hD] at hD₁; cases hD₁
  exact ⟨[], k, .nil, .here hD (by rw [hb]; nofun), hD, hJ, rfl, ⟨3, rfl, rfl⟩, 0, ⟨_, [], probe_form hk, .here, rfl⟩, rfl⟩

end

/-- The pointer of the value at 3 is the place 4. -/
theorem probe_spots {k : Nat} (hk : k < 5) {l : Nat} : spots probeCtx plain (.app k .nil) 3 [0] l ↔ l = 4 := by
  obtain ⟨D, hD, hb, hd, -⟩ := probe_decl hk
  have hl : D.lead = 0 := by unfold Decl.lead; rw [hd]; rfl
  constructor
  · rintro ⟨j, hj, rfl⟩
    have := (spot_field hD hb (i := 0) rfl (probe_form hk)).1 hj
    rw [hl] at this; cases this; rfl
  · rintro rfl
    exact ⟨1, (spot_field hD hb (i := 0) rfl (probe_form hk)).2 (by rw [hl]; rfl), rfl⟩

/-- The access is stored in the pointer 4, and designates the scalar 2, whose datum is one of the nonnegative codes. -/
abbrev Aimed (st : Shared) : Prop := HeldBy st.S 4 4 ∧ region st.S 2 = st.S.flat.afp 4 ∧ st.V 2 = some 5

theorem held_lt {S : SC} {a q : Nat} (h : HeldBy S a q) : a ∈ List.range S.A.length := h.elim fun _ h => List.mem_range.2 (lt_of_getElem? h.1)

/-- The invariant that goes through the pointer holds where the access is stored, and fails where none is. -/
theorem aimed_holds {k : Nat} (hk : k < 5) {st : Shared} (h : Aimed st) : (nonneg 0).holds (spots probeCtx plain (.app k .nil) 3) st := fun l hl => by
  obtain rfl := (probe_spots hk).1 hl
  exact ⟨4, 2, 5, h.1, h.2.1, h.2.2, by decide⟩
theorem emptied_fails {k : Nat} (hk : k < 5) {st : Shared} (h : ∀ a ∈ List.range st.S.A.length, ¬ HeldBy st.S a 4) : ¬ (nonneg 0).holds (spots probeCtx plain (.app k .nil) 3) st := fun hj => by
  obtain ⟨a, _, _, ha, -⟩ := hj 4 ((probe_spots hk).2 rfl)
  exact h a (held_lt ha) ha

/-- **The O3 of the accepted program breaks the invariant that goes through the pointer**, in a represented state where it holds. -/
theorem probe_breaks : ∃ st st' w, Succ 0 (.release 4 : Demand (probing.Θ true)) st .none w st' ∧ StateOf (probing.decls true (borrowing probing)) ((probing.rules true (borrowing probing) (still probing)).on (probing.decls true (borrowing probing)) released) released st ∧ Aimed st ∧
    ∀ a ∈ List.range st'.S.A.length, ¬ HeldBy st'.S a 4 :=
  performs probing_sane.1 probe_trusted 20 (.release 4) (.inl ⟨4, rfl⟩) (by decide +kernel)
/-- **And so does the O12 of the other one.** -/
theorem forced_breaks : ∃ st st' w, Succ 0 (.endV 4 : Demand (forcing.Θ true)) st .none w st' ∧ StateOf (forcing.decls true (borrowing forcing)) ((forcing.rules true (borrowing forcing) (still forcing)).on (forcing.decls true (borrowing forcing)) forced) forced st ∧ Aimed st ∧
    ∀ a ∈ List.range st'.S.A.length, ¬ HeldBy st'.S a 4 :=
  performs probing_sane.2 forced_trusted 20 (.endV 4) (.inr ⟨4, rfl⟩) (by decide +kernel)

/-- Two states that agree on `locked`, the place 2 of a `Probe` at 0, and differ on the access stored in its pointer, the place 1. -/
def twoStates (held : Bool) : Shared :=
  ⟨{ C := [⟨[0], .live, none⟩], nF := 1, P := [⟨none, .frame 0, 0⟩, ⟨some 0, .frame 0, 2⟩, ⟨some 0, .frame 0, 1⟩, ⟨none, .frame 0, 0⟩], I := fun _ => .init, A := if held then [⟨.observe, some 0, [3], .place 1, true⟩] else [], D := fun _ => [], dead := fun _ => false, pins := [] }, fun _ => some 1, ⟨[], []⟩⟩

/-- **An invariant that goes through the pointer, with a scope reduced to `locked`, has no justification** (TS-036): two states agree on `locked`, and it holds in the first one only. -/
theorem narrow_unjustified : ¬ narrowed.Justified probeCtx plain (.app 4 .nil) := fun h => by
  have hlt : 4 < 5 := by decide
  have at1 : ∀ l, spots probeCtx plain (.app 4 .nil) 0 [0] l ↔ l = 1 := fun l => by
    constructor
    · rintro ⟨j, hj, rfl⟩
      have := (spot_field (D := probes[4]) (i := 0) rfl rfl rfl (probe_form hlt)).1 hj
      cases this; rfl
    · rintro rfl; exact ⟨1, (spot_field (D := probes[4]) (i := 0) rfl rfl rfl (probe_form hlt)).2 rfl, rfl⟩
  have := h 0 (twoStates true) (twoStates false) (fun l hl => ?_) (fun l hl => by
    obtain rfl := (at1 l).1 hl
    exact ⟨0, 3, 1, by decide +kernel, by decide +kernel, rfl, by decide⟩)
  · obtain ⟨a, _, _, ha, -⟩ := this 1 ((at1 1).2 rfl)
    obtain ⟨_, ha, -⟩ := ha
    cases ha
  · -- the scope reads the place 2 only
    obtain ⟨q, hq, hr⟩ := hl
    obtain rfl := List.mem_singleton.1 hq
    have hl : l = 2 := by
      cases hr with
      | alias hD hb _ => cases hD; cases hb
      | @part _ u _ i j _ _ hc hj hr =>
        obtain rfl : u = .prim .bool := (Component.field (Γ := probeCtx) (as := .nil) (D := probes[4]) (i := 1) rfl rfl rfl).det hc ▸ rfl
        have hj := (spot_field (D := probes[4]) (i := 1) rfl rfl rfl (probe_form hlt)).1 hj
        cases hj
        cases hr with
        | @sub _ _ j' _ hf hj' =>
          cases form_det (scalar_form .bool) hf
          obtain rfl : j' = 0 := Nat.lt_one_iff.1 hj'
          rfl
    subst hl
    have none_held : ∀ a, ¬ HeldBy (twoStates true).S a 2 := fun a ⟨y, ha, _, _, hh⟩ => by
      cases a with
      | zero => cases ha; cases hh
      | succ a => cases ha
    exact ⟨rfl, rfl, rfl, fun a => ⟨fun h => (by obtain ⟨_, ha, -⟩ := h; cases ha), fun h => absurd h (none_held a)⟩, fun a ha => absurd ha (none_held a)⟩

/-- **The guarantee refuses the residual of `Probe`** (TS-036, TS-038), whatever plan and rules are beside: with the invariant that goes through the pointer, its type publishes no permission; with the scope reduced to `locked`, the calculation leaves the permission and the invariant has no justification. The list of the invariants is that of the
declaration, so none can be left out. -/
theorem probe_refused (G : Rules) (d : probing.Body true) : ¬ ResidualFaithful (probed (Γ := probing.decls true (borrowing probing)) rfl 0 (by decide)) G d ∧ ¬ ResidualFaithful (probed (Γ := probing.decls true (borrowing probing)) rfl 4 (by decide)) G d := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact probe_permissions.1 ((h ⟨0, 4, false⟩ (by decide)).2 _ _ _ (probe_role rfl (by decide))).1
  · exact narrow_unjustified (((h ⟨0, 4, false⟩ (by decide)).2 _ _ _ (probe_role rfl (by decide))).2.1 _ _ _ _ _ _ (probe_bound (D := probes[4]) (n := 0) rfl (by decide) rfl rfl))

/-- **The twin**: with the invariant confined to `locked`, the permission is derived, the invariant is justified and kept, and the same plan has the guarantee (TS-036). -/
theorem probe_twin (G : Rules) (d : probing.Body true) : ResidualFaithful (probed (Γ := probing.decls true (borrowing probing)) rfl 1 (by decide)) G d :=
  residual_of (by decide) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    refine ⟨3, _, _, probe_role rfl (by decide), probe_permissions.2.1, fun J v c n D rest hB => ?_⟩
    obtain ⟨-, -, rfl, hJ⟩ := probe_binds rfl (by decide) (D := probes[1]) rfl hB
    obtain rfl : J = coded 1 := by cases n with | zero => cases hJ; rfl | succ n => cases hJ
    exact ⟨coded_justified (.field (D := probes[1]) (i := 1) rfl rfl rfl) (scalar_form .bool), fun at_ st st' hV hj l hl v hv => hj l hl v (by rw [← hV]; exact hv)⟩

/-- **The guarantee refuses the forced entry `valued`** (TS-037, TS-055): with the type 0, no contract designates the part as endable. With the type 3, one does, and it does not say that the invariant ceases: by default none does, and the O12 that the accepted program performs breaks it while `locked` is still read. -/
theorem forced_refused : (∀ (G : Rules) (d : forcing.Body true), ¬ ValuedFaithful (probed (Γ := forcing.decls true (borrowing forcing)) rfl 0 (by decide)) G d) ∧
    ¬ ValuedFaithful (probed (Γ := forcing.decls true (borrowing forcing)) rfl 3 (by decide)) (forcing.rules true (borrowing forcing) (still forcing)) forced := by
  refine ⟨fun G d h => ?_, fun h => ?_⟩
  · exact probe_permissions.2.2.2.1 ((h ⟨0, 4, false⟩ (by decide)).2 _ _ _ (probe_role rfl (by decide))).1
  · obtain ⟨st, st', w, hs, hst, ha, hn⟩ := forced_breaks
    obtain ⟨-, -, hk⟩ := ((h ⟨0, 4, false⟩ (by decide)).2 _ _ _ (probe_role rfl (by decide))).2.2 0 st st' .none w hst hs
    refine emptied_fails (k := 3) (by decide) hn (hk _ _ 3 ⟨0, probes[3], [0], probe_bound (D := probes[3]) rfl (by decide) rfl rfl, ?_⟩ (aimed_holds (by decide) ha))
    rintro ⟨e, he, -, hc⟩
    cases List.mem_singleton.1 he; cases hc

theorem forced_slot : unitSites forced.skel = [] := by decide +kernel

/-- **The twin**: a type that designates the part as independently endable, and that names the invariant on the pointer as ceasing with this end, has the guarantee on the same plan; the invariant on `locked` is still required, and is kept (TS-037). -/
theorem forced_twin : ValuedFaithful (probed (Γ := forcing.decls true (borrowing forcing)) rfl 2 (by decide)) (forcing.rules true (borrowing forcing) (still forcing)) forced :=
  valued_of (fun st hst x hx q hq => by rw [List.mem_singleton.1 hx]; exact unowned probing_sane.2 rfl (by decide) (fun _ _ _ _ i hi => by rw [forced_slot] at hi; cases hi) hst (by decide) hq) fun x hx => by
    obtain rfl := List.mem_singleton.1 hx
    have only : ∀ {J : Inv} {n : Nat}, probes[2].invs[n]? = some J → (n = 0 ∧ J = nonneg 0) ∨ J = coded 1 := fun {J n} h => by
      match n, h with
      | 0, h => cases h; exact .inl ⟨rfl, rfl⟩
      | 1, h => cases h; exact .inr rfl
    refine ⟨3, _, _, probe_role rfl (by decide), probe_permissions.2.2.2.2.1, fun J v c n D rest hB => ?_, fun r hr => ?_, fun J v c hq => ?_⟩
    · obtain ⟨-, -, rfl, hJ⟩ := probe_binds rfl (by decide) (D := probes[2]) rfl hB
      rcases only hJ with ⟨-, rfl⟩ | rfl
      · exact nonneg_justified (.field (D := probes[2]) (i := 0) rfl rfl rfl) (scalar_form .f32)
      · exact coded_justified (.field (D := probes[2]) (i := 1) rfl rfl rfl) (scalar_form .bool)
    · exact absurd (Published.coupled_field (B := probed (Γ := forcing.decls true (borrowing forcing)) rfl 2 (by decide)) (D := probes[2]) rfl rfl (i := 0) rfl nofun hr) (by decide)
    · obtain ⟨n, D, rest, hB, hn⟩ := hq
      obtain ⟨rfl, rfl, -, hJ⟩ := probe_binds rfl (by decide) (D := probes[2]) rfl hB
      rcases only hJ with ⟨rfl, -⟩ | rfl
      · exact absurd ⟨_, List.mem_singleton_self _, rfl, List.mem_singleton_self _⟩ hn
      · exact fun at_ st st' hV hj l hl v hv => hj l hl v (hV l v hv)

/-! ## A part that is not designated (TS-037) -/

/-- The stage of the plans, with the entry `valued` on the pointer 8 of the view and no longer on the view 7. -/
def viewing : Stage := { stage with valued := [8] }

/-- **The view is designated as a whole, and its part is not** (TS-037: "designates p as independently endable"): the entry `valued` on the pointer has no guarantee, while the whole has it (`valued_faithful`). The class of the pointer is still the independent end of the value that contains it (S3 B3.5.1). -/
theorem part_refused (b : viewing.Body true) (G : Rules) (d : viewing.Body true) : (¬ EndsAt carrierCtx view [0] ∧ EndsAt carrierCtx view [] ∧ endClass carrierCtx view [0] = .independent) ∧
    ¬ ValuedFaithful ({ ctx := carrierCtx, inv := plain, carriers := carrierTypes, forms := carrierForms, formed := frame_forms.1, kind := kindCode, placed := frame_forms.2 } : Published (viewing.decls true b)) G d := by
  have hn : ¬ EndsAt carrierCtx view [0] := by
    rintro ⟨pre, d, as, rest, D, hx, hD, e, he, h⟩
    obtain ⟨-, rfl, -, rfl⟩ := crosses_field (D := carriers[1]) (i := 0) rfl rfl rfl nofun hx
    cases hD; cases List.mem_singleton.1 he; cases h
  refine ⟨⟨hn, selection_residual.2.2, endClass_independent selection_residual.2.1 (.here (D := carriers[1]) (e := { path := [], ceases := [0] }) rfl (List.mem_singleton_self _) List.nil_prefix)⟩, fun h => ?_⟩
  exact hn ((h ⟨0, 8, false⟩ (by simp [decls, viewing])).2 7 view [0] ⟨⟨5, rfl, rfl⟩, 1, (spot_field (D := carriers[1]) (i := 0) rfl rfl rfl view_form).2 rfl, rfl⟩).1

/-! ## An array without element (TS-005, TS-036) -/

/-- **An array of length zero publishes no role for an element**, on any frame: that of `probing` has no carrier of this type whose element would be its pointer. -/
theorem empty_unpublished {Γ : Decls} (B : Published Γ) {b i x : Nat} {t : Ty} {p : List Nat} : ¬ B.Role b (.array (.val .usize (.int (0 : Nat))) t) (i :: p) x := by
  rintro ⟨-, k, hk, -⟩; exact no_element (Nat.zero_le i) hk

end Ern.Corpus.TypeSystem
