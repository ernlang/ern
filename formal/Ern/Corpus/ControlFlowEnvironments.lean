import Ern.Corpus.ControlFlowRetried
import Ern.Corpus.ControlFlowLiteral
import Ern.ControlFlow.Capture

/-!
# Control flow corpus: the construction of an environment (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.3.1–4 and B6.4, on both machines, for `{ a: &mut counter, b: move file, c: try prepare() }` in a function with an error channel.

* `building_succeeds`, `building_counts`: the construction, then two calls that write the counter through the stored authority;
* `building_fails`, `building_reports`: the error of `prepare`, with the withdrawal of both reservations and nothing transferred;
* `building_prepared`: the conditions of the construction hold at the boundary of this execution;
* `misplaced_*`, `mistaken_refused`: an O8 that the kernel accepts in another element, and an acquisition on another source, are refused by the correspondence with the plan;
* `housed_built`: the same construction in a unit that a place owns;
* `supplied_*`: a provider created during the preparation serves another field, and a reservation does not;
* `stowing_*`: two `Uninit` leaves, one of which holds a root authority;
* `circular_*`: the clause on the state after the store, alone.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Environments

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-- An environment with three fields. -/
abbrev trio : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- `try prepare()`, whose value goes to the place `42`. -/
def prepares : PlanK := tries T (fallibleCall 70 70 (fun d => { fn := 41, site := 7, args := [{ param := 0, opd := .var 10, held := 76, taken := 77 }], dest := d }) ask.sig) [(.transfer (.var 72) (.var 42), none)] 1

/-- The element `k` of the environment `43`, in the frame of its function. -/
def cell (k : Nat) : Opd := .lit (.desig 6 (8 + k))

/-- `{ a: &mut counter, b: move file, c: try prepare() }`, with the places `40` and `41` of `counter` and `file`. -/
def environment : Literal Θk Empty where
  id := 3
  shape := trio
  fields := [{ takes := .lend (.var 40) 60 61, part := 1, into := cell 1 }, { takes := .move (.var 41) 62 63, part := 2, into := cell 2 }, { eval := prepares, takes := .nested (.var 42), part := 3, into := cell 3 }]

/-- `bump(mut e)`: adds 1 to the counter, through the pointer that the first field holds. -/
def bump : FuncK where
  name := 57
  sig := { params := [⟨.modify, trio⟩] }
  schema := { params := [10] }
  body := steps [Ern.Corpus.ControlFlow.Scenes.part 1 20, once (.follow (.var 20) leaf) (some 30), once (.readV (.var 30)) (some 31), once (.pure .plus [.var 31, datum 1]) (some 32), once (.write (.var 30) (.var 32))]

def bumping (n : Nat) : PlanK := ({ fn := 57, site := n, args := [{ param := 0, opd := .var 43, held := n, taken := n + 1 }] } : SiteK).plan bump.sig

/-- `counter` is 5 and `file` is 7. The environment is built, then called twice; the capture is then ended, and the counter returned. -/
def building : Program Θk Empty := calls [(40, leaf), (41, leaf), (42, leaf), (43, trio)]
  (.scope { id := 1 } (steps [once (.write (.var 40) (datum 5)), once (.write (.var 41) (datum 7)), environment.plan, bumping 80, bumping 82,
    once (.follow (cell 1) leaf) (some 45), once (.release (.var 45)), once (.readV (.var 40)) (some 46), ok 1 0])) [ask, bump]

theorem environment_formed : environment.Formed := by decide

/-- **Success** (B6.3.2): the two reservations 13 and 14, then `prepare`, then both O3, both fresh O1 `Modify`, and the establishments in the order of the fields: the O8 of the replacement 20, the O4 through 21 with its O3, and the O4 of the nested value. Both calls then write the counter through the
stored authority 20; its O3 gives back the counter. -/
theorem building_succeeds (m : Mach) : Walked building m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .derive 3 3 .modify, .enter [4, 5] 12, .write 6 6 [0], .write 9 11 [5], .write 10 12 [7], .derive 9 11 .observe, .derive 10 12 .observe,
      .open 3, .derive 4 2 .observe, .derive 15 18 .modify, .enter [16, 17] 4, .write 18 21 [0], .swap 2 true, .write 19 24 [1], .write 19 23 [7], .move 19 22 17 18, .exit, .read 15 19, .move 15 20 11 13, .free 18,
      .release 13, .release 14, .derive 9 11 .modify, .derive 10 12 .modify, .install 20 15, .move 21 12 12 16, .release 21, .move 11 13 12 17,
      .derive 12 14 .observe, .release 22, .derive 12 14 .modify, .enter [23] 1, .write 24 25 [0], .read 23 15, .read 20 11, .write 20 11 [6], .exit,
      .derive 12 14 .observe, .release 25, .derive 12 14 .modify, .enter [26] 1, .write 27 26 [0], .read 26 15, .read 20 11, .write 20 11 [7], .exit,
      .read 12 15, .release 20, .read 9 11, .write 8 10 [1], .write 8 9 [7], .move 8 8 5 3, .exit, .read 3 4, .exit]
    fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 247 [true] ?_
  decide +kernel

/-- The counter contains 7 when its owner reads it again. -/
theorem building_counts (m : Mach) : ∃ l, Walked building m l fun σ => seenAt σ 46 = some (.data [7]) := by
  have h : ((walk building .typed 222 [true] building.init []).map fun t => decide (seenAt t.2 46 = some (.data [7]))) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t.1.reverse, walked 222 [true] (by rw [h₁, Option.map_some, h₂])⟩

/-- **Error** (B6.4): `prepare` gives the error 5, whose propagation leaves the literal. Its two reservations are ended, the last one first, after the end of the storage of the call, which is inside; no `Modify` was taken, and no transfer of the literal was made. When the function delivers its error, both sources are `Init`, with their contents and their
owner; no field of the environment is `Init`, and nothing can call it. -/
theorem building_fails (m : Mach) : Walked building m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 2 2 .observe, .derive 3 3 .modify, .enter [4, 5] 12, .write 6 6 [0], .write 9 11 [5], .write 10 12 [7], .derive 9 11 .observe, .derive 10 12 .observe,
      .open 3, .derive 4 2 .observe, .derive 15 18 .modify, .enter [16, 17] 4, .write 18 21 [0], .swap 2 false, .write 19 24 [5], .write 19 23 [2], .move 19 22 17 18, .exit, .read 15 19, .move 15 20 8 10, .write 8 9 [2], .free 18,
      .release 14, .release 13]
    fun σ => (Paths.pending building σ).map (eventOf · .none) = some (.move 8 8 5 3) ∧ (σ.st.V 11, σ.st.V 12) = (some 5, some 7) ∧ (∀ p ∈ [11, 12], σ.st.S.I p = .init) ∧ (∀ p ∈ [15, 16, 17], σ.st.S.I p = .uninit) ∧
      ∀ a ∈ [13, 14], (σ.st.S.A[a]?).map (·.active) = some false := by
  refine walked 127 [false] ?_
  decide +kernel

/-- The function delivers the error to the entry, which reads its discriminant. -/
theorem building_reports (m : Mach) : ∃ l, Walked building m l fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 21 = some (.data [2]) := by
  have h : ((walk building .typed 133 [false] building.init []).map fun t => decide (standing t.2 = some (.completed, [0], 0) ∧ seenAt t.2 21 = some (.data [2]))) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t.1.reverse, walked 133 [false] (by rw [h₁, Option.map_some, h₂])⟩

/-! ## The conditions of the construction, on this execution (B5.4.1; B6.3.2) -/

/-- The environment of the function, in the frame that it has here: the authority 12 and the places from 14 on. -/
abbrev here : ResultSlot Θk := ⟨90, 43, none, 12, 14⟩
abbrev built : Literal Θk Empty := environment.rebase 6 6

/-- A decidable form of `Movable`. -/
def movesB (st : Shared) (p q : Nat) : Prop := (p < st.S.P.length ∧ q < st.S.P.length) ∧ (∀ l ∈ region st.S p, st.S.flat.Usable l ∧ st.S.I l = .init ∧ st.S.flat.pin l = false ∧ l ≠ 2) ∧ (∀ l ∈ region st.S q, l ≠ 2) ∧
  ((∀ z ∈ st.S.A, z.active = true → ∀ r ∈ (match z.holder with | .place r => some r | _ => none), ¬ partOf st.S.P r p) ∧
    (∀ u ∈ st.S.P, ∀ r ∈ (match u.owner with | .place r => some r | _ => none), ¬ partOf st.S.P r p) ∧ ∀ r < st.S.P.length, partOf st.S.P r p → st.S.D r = []) ∧ SameShape st.S.P p q ∧ HXfer Θk st.S.P p q

/-- A decidable form of `Vacant`. -/
def vacantB (S : SC) (q : Nat) : Prop := (∀ z ∈ S.A, z.active = true → z.holder ≠ .place q) ∧ ∀ u ∈ S.P, u.owner ≠ .place q

instance (S : SC) (q : Nat) : Decidable (vacantB S q) := by unfold vacantB; infer_instance
instance (st : Shared) (p q : Nat) : Decidable (movesB st p q) := by
  unfold movesB
  have : ∀ o : Holder, ∀ Q : Nat → Prop, (∀ r, Decidable (Q r)) → Decidable (∀ r ∈ (match o with | .place r => some r | _ => none), Q r) := fun o Q _ => by cases o <;> infer_instance
  infer_instance

theorem vacant_of {S : SC} {q : Nat} (h : vacantB S q) : Vacant S q := ⟨fun _ y hy ya => h.1 y (List.mem_of_getElem? hy) ya, fun _ _ pl hp => h.2 pl (List.mem_of_getElem? hp)⟩

theorem plain_leaf {l : Nat} (h : l ≠ 2) : Θk.ks.SharedDiscipline l ≠ some .synchronized := by
  show (if l ∈ [2] then _ else _) ≠ _
  rw [ite_eq_right (by simpa using h)]; nofun

theorem moves_of {st : Shared} {p q : Nat} (h : movesB st p q) : Movable Θk st st.V p q := by
  obtain ⟨h₁, h₂, h₃, ⟨h₄, h₅, h₆⟩, h₇, h₈⟩ := h
  refine ⟨h₁, fun l hl => (h₂ l hl).1, fun l hl => (h₂ l hl).2.1, fun l hl => ⟨id, (h₂ l hl).2.2.1⟩, ⟨fun j y hy ya r hr => ?_, fun u _ pl r hp ho => ?_, fun r hr => h₆ r hr.1 hr⟩, h₇, fun _ _ _ => rfl, h₈, fun l hl => plain_leaf (h₂ l hl).2.2.2, fun l hl => plain_leaf (h₃ l hl)⟩
  · exact h₄ y (List.mem_of_getElem? hy) ya r (by rw [hr]; rfl)
  · exact h₅ pl (List.mem_of_getElem? hp) r (by rw [ho]; rfl)

/-- The boundary of the literal, computed on the state. -/
def boundaryB (σ : Config (Ctl Θk Empty)) : Prop := (σ.Q 0).map (fun q => (match q.cur with | .run (.seq .skip (.seq (.op (.release (.var 60)) _ _ _) _)) => true | _ => false)) = some true ∧
  (Calls.rootB σ.st.S 2 12 14 ∧ Calls.graftB σ.st.S.P 14 trio ∧ ∀ k < 4, σ.st.S.I (14 + k) ≠ .init) ∧ (Calls.rootB σ.st.S 2 11 13 ∧ movesB σ.st 12 16 ∧ movesB σ.st 13 17 ∧ vacantB σ.st.S 15 ∧ 11 < σ.st.S.P.length) ∧
  ∀ x ∈ [(40, 9, 11), (41, 10, 12), (42, 11, 13)], seenAt σ x.1 = some (.desig x.2.1 x.2.2)

instance : DecidablePred boundaryB := fun σ => by unfold boundaryB; infer_instance

/-- **The conditions of the construction hold at the boundary** (B5.4.1; B6.3.2), on both machines: the results on the engagement apply to this mixed literal, whose fields are a `&mut`, a direct move and a nested production. -/
theorem building_prepared (m : Mach) : ∃ h σ q, Run (Step building (Ext.empty Θk) m) (.running building.init) h (.running σ) ∧ σ.Q 0 = some q ∧ built.Prepared here 2 σ.st q.env ∧ built.Room here σ.st.S := by
  have h : ((walk building .typed 107 [true] building.init []).map fun t => decide (boundaryB t.2)) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hs, σ, hr, -, hb⟩ : Walked building m t.1.reverse boundaryB := walked 107 [true] (by rw [h₁, Option.map_some, h₂])
  obtain ⟨hcur, ⟨hroot, hgraft, hblank⟩, ⟨htmp, hfile, hnested, hvac, hlt⟩, henv⟩ := hb
  obtain ⟨q, hq⟩ : ∃ q, σ.Q 0 = some q := by
    cases hq : σ.Q 0 with
    | none => rw [hq] at hcur; cases hcur
    | some q => exact ⟨q, rfl⟩
  have hl := Calls.root_local hroot
  have hat : ∀ x ∈ [(40, 9, 11), (41, 10, 12), (42, 11, 13)], q.env x.1 = some (.desig x.2.1 x.2.2) := fun x hx => by have := henv x hx; unfold seenAt at this; rw [hq] at this; exact this
  have each : ∀ {R : Field Θk Empty → Prop}, (∀ p : PlanK, R ⟨p, .lend (.var 40) 60 61, 1, .lit (.desig 12 15)⟩) → (∀ p : PlanK, R ⟨p, .move (.var 41) 62 63, 2, .lit (.desig 12 16)⟩) → (∀ p : PlanK, R ⟨p, .nested (.var 42), 3, .lit (.desig 12 17)⟩) → ∀ x ∈ built.fields, R x := fun h₁ h₂ h₃ x hx => by
    simp only [built, environment, Literal.rebase, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact h₁ _
    · exact h₂ _
    · exact h₃ _
  refine ⟨hs, σ, q, hr, hq, ⟨⟨⟨(by decide : UnitShape.OneRoot trio), hl.lodged, Calls.graft_of hgraft⟩, hl.childless⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact each (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  · exact fun x _ k hk => hblank k (UnitShape.mem_leavesOf.1 hk).1
  · exact each (fun _ _ _ _ => nofun) (fun _ o y t e => by cases e; exact ⟨10, 12, hat (41, 10, 12) (by decide), by decide, moves_of hfile⟩) fun _ _ _ _ => nofun
  · exact each (fun _ _ => nofun) (fun _ _ => nofun) fun _ o e => by cases e; exact ⟨11, 13, hat (42, 11, 13) (by decide), by decide, .inr (Calls.root_local htmp), moves_of hnested⟩
  · exact each (fun _ o y t e => by cases e; exact ⟨9, 11, hat (40, 9, 11) (by decide), by decide, hlt⟩) (fun _ _ _ _ => nofun) fun _ _ _ _ => nofun
  · show List.Pairwise _ [_, _, _]
    refine List.pairwise_cons.2 ⟨fun _ _ _ _ _ _ _ _ => nofun, List.pairwise_cons.2 ⟨fun _ _ _ _ _ _ _ _ => nofun, List.pairwise_singleton _ _⟩⟩
  · refine each (fun _ => ?_) (fun _ => ?_) fun _ _ _ v _ _ _ _ _ e => absurd e Moving.not_nested
    · refine each (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun) fun _ v o' b p a p' e e' g₁ g₂ => ?_
      cases e'
      have hv : v.src = .var 40 := by have := congrArg Feeding.source e; rw [v.source] at this; exact this.symm
      rw [hv] at g₁
      cases Option.some.inj (g₁.symm.trans (hat (40, 9, 11) (by decide)))
      cases Option.some.inj (g₂.symm.trans (hat (42, 11, 13) (by decide)))
      decide
    · refine each (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun) fun _ v o' b p a p' e e' g₁ g₂ => ?_
      cases e'
      have hv : v.src = .var 41 := by have := congrArg Feeding.source e; rw [v.source] at this; exact this.symm
      rw [hv] at g₁
      cases Option.some.inj (g₁.symm.trans (hat (41, 10, 12) (by decide)))
      cases Option.some.inj (g₂.symm.trans (hat (42, 11, 13) (by decide)))
      decide
  · exact each (fun _ _ => vacant_of hvac) (fun _ => nofun) fun _ => nofun
  · exact each (fun _ _ => plain_leaf (show 14 + 1 ≠ 2 by decide)) (fun _ => nofun) fun _ => nofun
  · intro x _ _ a _
    show 50 + a % 50 < 100
    omega

/-- The kernel accepts the O8 of the replacement in the element of `c` too, when the plan stores it in that of `a` (S1 §65): the leaf 17 is vacant as well. -/
theorem misplaced_legal (m : Mach) : ∃ l, Walked building m l fun σ => (Paths.pending building σ).map (eventOf · .none) = some (.install 20 15) ∧ StorePreC σ.st.S 0 20 17 := by
  have h : ((walk building .typed 122 [true] building.init []).map fun t => decide ((Paths.pending building t.2).map (eventOf · .none) = some (.install 20 15) ∧ StorePreC t.2.st.S 0 20 17)) = some true := by decide +kernel
  obtain ⟨t, h₁, h₂⟩ := Option.map_eq_some_iff.1 h
  exact ⟨t.1.reverse, walked 122 [true] (by rw [h₁, Option.map_some, h₂])⟩

/-- **This O8 is no request of the construction** (B6.3.4): under the designations of any boundary, no field asks for it. The correspondence of the plan refuses it, not the kernel. -/
theorem misplaced_refused {env₀ env : Env} : ¬ ∃ x ∈ built.fields, x.takes.Establishes here (here.place + x.part) env₀ env (.install 20 12 17) := by
  rintro ⟨x, hx, h⟩
  simp only [built, environment, Literal.rebase, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · obtain ⟨_, _, _, -, -, h⟩ := h; cases h
  · obtain ⟨_, _, _, -, -, h | h⟩ := h <;> cases h
  · obtain ⟨_, _, -, h⟩ := h; cases h

/-- **Nor is an acquisition on the place of another source** (B6.3.4): a reservation that is matched with the source `counter`, under names where this one designates the place 11, is on this place. -/
theorem mistaken_refused {G : Guarded Θk Empty} {c i : Nat} {K : List (Kont Θk Empty)} {h : List (Config (Ctl Θk Empty) × Act Θk Empty)} {done : List (SiteStage Θk Empty)} {v : Env} {q : Ctl Θk Empty} {y e b p : Nat}
    (hm : Matched G c i K h done v q y e (.var 40) b p) (hk : q.kont.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare) (hq : q.env 40 = some (.desig 9 11)) : p = 11 := by
  cases Option.some.inj ((hm.still.eval hk).symm.trans hq); rfl

/-! ## The providers and the destination (B6.3.4; S1 §62, §65) -/

/-- `{ a: &mut counter, b: move file }` in the entry, with the places 3 and 4, on the environment 5, whose elements are the names 6 to 8; `ev` is evaluated for `b`, whose source is `src`. -/
def supplied (ev : PlanK) (src : Opd) : Program Θk Empty := scene [leaf, leaf, trio] [] (steps [once (.write (.var 3) (datum 5)), once (.write (.var 4) (datum 7)),
  ({ id := 3, shape := trio, fields := [{ takes := .lend (.var 3) 60 61, part := 1, into := .var 6 }, { eval := ev, takes := .move src 62 63, part := 2, into := .var 7 }] } : Literal Θk Empty).plan, once (.follow (.var 6) leaf) (some 45), once (.write (.var 45) (datum 6))])

/-- The storage opened in the slot 1 is owned by this place, which stays `Uninit`: `held` stores there an authority on the place 3, or in the place 4. -/
def stowing (held : Bool) : Program Θk Empty := scene [leaf, leaf] [] (steps [once (.write (.var 3) (datum 5)), once (.derive (.var 3) .observe) (some 50),
  .scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), pair, [(70, 0)]⟩ } (once (.install (.var 50) (.var (if held then 1 else 4))))])

/-- The place 3 holds a `Modify` on the place 4, and `50` is a `Modify` on the place 3: it is the only access to the holder. It is stored in the place 4 itself, or in the place 5. -/
def circular (own : Bool) : Program Θk Empty := scene [leaf, leaf, leaf] [] (steps [once (.derive (.var 4) .modify) (some 49), once (.install (.var 49) (.var 3)), once (.derive (.var 3) .modify) (some 50),
  once (.follow (.var 50) leaf) (some 51), once (.install (.var 50) (if own then .var 51 else .var 5))])

/-- The environment `{ a: &mut counter, b: move file }` in a storage that the slot 1 owns, whose elements are the names 70 to 72; then a write through its first field, and the end of the capture. -/
def housed : Program Θk Empty := scene [leaf, leaf] [] (steps [once (.write (.var 3) (datum 5)), once (.write (.var 4) (datum 7)),
  .scope { id := 4, unit := some ⟨.lit (.desig 0 0), .lit (.desig 1 1), pair, [(70, 0), (71, 1), (72, 2)]⟩ } (steps [
    ({ id := 3, shape := pair, fields := [{ takes := .lend (.var 3) 60 61, part := 1, into := .var 71 }, { takes := .move (.var 4) 62 63, part := 2, into := .var 72 }] } : Literal Θk Empty).plan,
    once (.follow (.var 71) leaf) (some 45), once (.write (.var 45) (datum 6)), once (.release (.var 45))]), once (.readV (.var 3)) (some 46)])

/-- **An environment in an owned unit** (B6.3.1–2; B6.8.1): the O8 and the O4 go through the slot 1, which holds the root authority 5 of the storage. -/
theorem housed_built (m : Mach) : Walked housed m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .open 3, .derive 3 3 .observe, .derive 4 4 .observe, .release 6, .release 7, .derive 3 3 .modify, .derive 4 4 .modify,
    .install 8 6, .move 9 4 5 7, .release 9, .read 5 6, .write 8 3 [6], .release 8, .free 5, .read 3 3, .exit] fun σ => standing σ = some (.completed, [0], 0) ∧ seenAt σ 46 = some (.data [6]) := by
  refine walked 69 [] ?_
  decide +kernel

/-- An independent provider serves the other field (B6.3.4): the authority 7, that the expression of the field has created during the preparation. -/
theorem supplied_created (m : Mach) : Walked (supplied (once (.derive (.var 4) .modify) (some 47)) (.var 47)) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 3 3 .observe, .derive 4 4 .modify, .derive 7 4 .observe, .release 6, .release 8,
    .derive 3 3 .modify, .derive 7 4 .modify, .install 9 6, .move 10 4 5 7, .release 10, .read 5 6, .write 9 3 [6], .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 59 [] ?_
  decide +kernel

/-- The reservation of `a` is no provider for `b` (B6.3.4): the O3 that must end it is refused by S1 §62.3, because of the reservation derived from it. -/
theorem supplied_reservation (m : Mach) : Walked (supplied .skip (.var 60)) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 3 3 .observe, .derive 6 3 .observe] (Refuses (supplied .skip (.var 60)) (.release 6) (62, 3, 1)) := by
  refine walked 29 [] ?_
  decide +kernel

/-- **Two `Uninit` leaves are not the same destination** (S1 §65.2): the place 1 owns the storage opened there, whose root authority it holds, and is refused; the place 4 is vacant. -/
theorem stowing_held (m : Mach) : Walked (stowing true) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .open 3] (fun σ => Refuses (stowing true) (.install 5 1) (65, 2, 4) σ ∧ σ.st.S.I 1 = .uninit ∧ σ.st.S.I 4 = .uninit) := by
  refine walked 15 [] ?_
  decide +kernel

/-- The same store in the vacant leaf. -/
theorem stowing_vacant (m : Mach) : Walked (stowing false) m [.enter [] 5, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .derive 3 3 .observe, .open 3, .install 5 4, .free 5, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 21 [] ?_
  decide +kernel

/-- **The state after the store has a condition of its own** (S1 §65.5): each other clause holds, but the only route to the place 4 goes through the holder 3, and the authority on 3 would be stored in 4. -/
theorem circular_refused (m : Mach) : Walked (circular true) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 4 4 .modify, .install 6 3, .derive 3 3 .modify, .read 7 3] (Refuses (circular true) (.install 7 4) (65, 5, 1)) := by
  refine walked 19 [] ?_
  decide +kernel

/-- The same authority goes to an independent leaf. -/
theorem circular_apart (m : Mach) : Walked (circular false) m [.enter [] 6, .write 0 0 [0], .write 2 2 [0], .derive 4 4 .modify, .install 6 3, .derive 3 3 .modify, .read 7 3, .install 7 5, .exit] fun σ => standing σ = some (.completed, [0], 0) := by
  refine walked 22 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Environments
