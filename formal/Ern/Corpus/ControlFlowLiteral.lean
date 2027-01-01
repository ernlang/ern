import Ern.Corpus.ControlFlowRecovery
import Ern.ControlFlow.Engagement

/-!
# Control flow corpus: the literal of an aggregate (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.2.1 and B5.4.1, on both machines, for the literal `{ a: move x, b: &y, c: move z, d: t }`:

* `built_requests`: its three observations in the textual order, then the ends of those of `x` and `z`, their two replacements, the O4 of `x` and its O3, the O8 of the observation of `y`, the O4 of `z` and its O3, and the O10 of what was read of `t`;
  then `x`, which is `Moved`, can be initialized again;
* `built_state`: at the end of the literal, the contents of `x`, `z` and `t` are in their fields, the replacements are ended, and the observation of `y` is active, held by its field;
* `abandoned_requests`: a transfer from the last expression withdraws the three observations, the last one first, and nothing has been moved;
* `built_prepared`: the conditions of the preparation hold at the boundary, together with those on the program.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The literal -/

/-- The aggregate of the witnesses: a root with four leaves. -/
abbrev quad : UnitShape := [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0)]

/-- The destination of the literals of the entry: the place 0, through its root authority. -/
abbrev dest : ResultSlot Θc := ⟨90, 0, none, 0, 0⟩

/-- `{ a: move x, b: &y, c: move z, d: ev }`: the operands are the names 5, 6 and 7, the reservations 40, 41 and 42, and the replacements 50 and 52; `d` copies the place 8, read under the name 43, after the evaluation `ev`. -/
def threeFields (ev : PlanC) : Literal Θc Empty where
  id := 1
  shape := quad
  fields := [{ takes := .move (.var 5) 40 50, part := 1, into := .var 1 }, { takes := .share (.var 6) 41, part := 2, into := .var 2 }, { takes := .move (.var 7) 42 52, part := 3, into := .var 3 },
    { eval := ev, takes := .copy (.var 8) 43, part := 4, into := .var 4 }]

/-- The names 0 to 4 designate the destination and its leaves, 5 to 8 four leaves `x`, `y`, `z` and `t`, whose contents are 11, 12, 13 and 14. -/
def literally (p : PlanC) : Program Θc Empty := callingIn [(none, 0), (some 0, 0), (some 0, 0), (some 0, 0), (some 0, 0), (none, 0), (none, 0), (none, 0), (none, 0)]
  [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8)] [] <|
  seqs [op1 (.write (.var 5) (num 11)), op1 (.write (.var 6) (num 12)), op1 (.write (.var 7) (num 13)), op1 (.write (.var 8) (num 14)), p]

/-- The literal, then a new initialization of `x`. -/
def built : Program Θc Empty := literally (.seq (threeFields .skip).plan (op1 (.write (.var 5) (num 15))))
/-- The same literal, left by its last expression to the end of the block 7; then writes of `x` and `z`. -/
def abandoned : Program Θc Empty := literally (.seq (.block 7 none (threeFields (.exit ⟨7, .ordinary, 0⟩ none)).plan) (seqs [op1 (.write (.var 5) (num 15)), op1 (.write (.var 7) (num 16))]))

theorem threeFields_formed : (threeFields .skip).Formed ∧ (threeFields (.exit ⟨7, .ordinary, 0⟩ none)).Formed := by decide

/-! ## The executions -/

/-- B8.2.1, success. The `other` is the O8 of the observation 6. -/
theorem built_requests (m : Mach) : Shown built m 74 [.enter [] 9, .write 1 5 [11], .write 2 6 [12], .write 3 7 [13], .write 4 8 [14], .derive 1 5 .observe, .derive 2 6 .observe, .derive 3 7 .observe, .read 4 8, .release 5,
      .release 7, .derive 1 5 .modify, .derive 3 7 .modify, .move 8 5 0 1, .release 8, .other, .move 9 7 0 3, .release 9, .write 0 4 [14], .write 1 5 [15], .exit]
    fun σ => place0 σ = some (.completed, [0], 0) := by
  cases m <;> exact shown (by decide +kernel)

/-- B8.2.1, abandonment before the engagement: the withdrawals are those of `oz`, `oy` and `ox`, in this order, the one that was to be stored included; no `Modify` was taken, and both sources are still writable by their owner. -/
theorem abandoned_requests (m : Mach) : Shown abandoned m 48 [.enter [] 9, .write 1 5 [11], .write 2 6 [12], .write 3 7 [13], .write 4 8 [14], .derive 1 5 .observe, .derive 2 6 .observe, .derive 3 7 .observe, .release 7, .release 6,
      .release 5, .write 1 5 [15], .write 3 7 [16], .exit]
    fun σ => place0 σ = some (.completed, [0], 0) ∧ σ.st.S.I 1 = .uninit ∧ σ.st.S.I 3 = .uninit := by
  cases m <;> exact shown (by decide +kernel)

/-! ## The conditions of the preparation, on an actual boundary -/

/-- A root place of the frame `f`, alive, with its root authority `a`, the origin of no authority: a decidable form of `Local`. -/
def rootB (S : SC) (f a x : Nat) : Prop := OptP (S.P[x]?) (fun pl => pl.parent = none ∧ pl.owner = .frame f) False ∧ S.dead x = false ∧
  OptP (S.A[a]?) (fun y => y.active = true ∧ y.origin = none ∧ y.mode = .modify ∧ y.holder = .frame f ∧ y.footprint = region S x) False ∧ ∀ z ∈ S.A, z.origin ≠ some a

instance (S : SC) (f a x : Nat) : Decidable (rootB S f a x) := by unfold rootB; infer_instance

theorem root_local {S : SC} {f a x : Nat} (h : rootB S f a x) : Local S f a x := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, h₂, ?_, fun j z hz => h₄ z (List.mem_of_getElem? hz)⟩
  · cases hp : S.P[x]? with
    | none => rw [hp] at h₁; exact h₁.elim
    | some pl => rw [hp] at h₁; exact ⟨pl, rfl, h₁⟩
  · cases ha : S.A[a]? with
    | none => rw [ha] at h₃; exact h₃.elim
    | some y => rw [ha] at h₃; obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h₃; exact ⟨y, rfl, g₁, g₂, g₃, g₄, fun l => by rw [g₅]⟩

/-- A decidable form of `Grafted`. -/
def graftB (P : List Place) (b : Nat) (s : UnitShape) : Prop := b + s.length ≤ P.length ∧ (∀ i < s.length, parentOf P (b + i) = (s.up i).map (b + ·)) ∧
  ∀ q < P.length, ∀ r ∈ parentOf P q, b ≤ r → r < b + s.length → b ≤ q ∧ q < b + s.length

instance (P : List Place) (b : Nat) (s : UnitShape) : Decidable (graftB P b s) := by unfold graftB; infer_instance

theorem graft_of {P : List Place} {b : Nat} {s : UnitShape} (h : graftB P b s) : Grafted P b s :=
  ⟨h.1, h.2.1, fun q r hq => h.2.2 q (Decidable.byContradiction fun hn => by unfold parentOf at hq; rw [List.getElem?_eq_none (Nat.not_lt.1 hn)] at hq; cases hq) r hq⟩

/-- A decidable form of `Movable`, for the contents of the state itself. -/
def movableB (st : Shared) (p q : Nat) : Prop := (p < st.S.P.length ∧ q < st.S.P.length) ∧ (∀ l ∈ region st.S p, st.S.flat.Usable l ∧ st.S.I l = .init ∧ st.S.flat.pin l = false) ∧
  ((∀ z ∈ st.S.A, z.active = true → ∀ r ∈ (match z.holder with | .place r => some r | _ => none), ¬ partOf st.S.P r p) ∧
    (∀ u ∈ st.S.P, ∀ r ∈ (match u.owner with | .place r => some r | _ => none), ¬ partOf st.S.P r p) ∧ ∀ r < st.S.P.length, partOf st.S.P r p → st.S.D r = []) ∧
  SameShape st.S.P p q ∧ HXfer Θc st.S.P p q

instance (st : Shared) (p q : Nat) : Decidable (movableB st p q) := by
  unfold movableB
  have : ∀ o : Holder, ∀ Q : Nat → Prop, (∀ r, Decidable (Q r)) → Decidable (∀ r ∈ (match o with | .place r => some r | _ => none), Q r) := fun o Q _ => by cases o <;> infer_instance
  infer_instance

theorem movable_of {st : Shared} {p q : Nat} (h : movableB st p q) : Movable Θc st st.V p q := by
  obtain ⟨h₁, h₂, ⟨h₃, h₄, h₅⟩, h₆, h₇⟩ := h
  refine ⟨h₁, fun l hl => (h₂ l hl).1, fun l hl => (h₂ l hl).2.1, fun l hl => ⟨id, (h₂ l hl).2.2⟩, ⟨fun j y hy ya r hr => ?_, fun u _ pl r hp ho => ?_, fun r hr => h₅ r hr.1 hr⟩, h₆, fun _ _ _ => rfl, h₇, nofun, nofun⟩
  · exact h₃ y (List.mem_of_getElem? hy) ya r (by rw [hr]; rfl)
  · exact h₄ pl (List.mem_of_getElem? hp) r (by rw [ho]; rfl)

/-- The names of the state. -/
def envOf (σ : Config (Ctl Θc Empty)) : Env := fun x => (σ.Q 0).bind (·.env x)

/-- What the boundary of the literal has to satisfy, computed on the state. -/
def boundaryB (σ : Config (Ctl Θc Empty)) : Prop := (σ.Q 0).map (fun q => (match q.cur with | .run (.seq .skip (.seq (.op (.release (.var 40)) _ _ _) _)) => true | _ => false)) = some true ∧
  (rootB σ.st.S 1 0 0 ∧ graftB σ.st.S.P 0 quad ∧ ∀ k < 5, σ.st.S.I k ≠ .init) ∧ (movableB σ.st 5 1 ∧ movableB σ.st 7 3) ∧
  ∀ x ∈ [(1, 0, 1), (2, 0, 2), (3, 0, 3), (4, 0, 4), (5, 1, 5), (7, 3, 7)], envOf σ x.1 = some (.desig x.2.1 x.2.2)

instance : DecidablePred boundaryB := fun σ => by unfold boundaryB; infer_instance

/-- **The conditions of the preparation hold at the boundary of the literal of `built`** (B5.4.1), on both machines: the results on an engagement apply to this execution. -/
theorem built_prepared (m : Mach) : Runs built m built.init (alone built 36 built.init) ∧ (threeFields .skip).Prepared dest 1 (reach built 36).st (envOf (reach built 36)) := by
  have h : Shown built m 36 [.enter [] 9, .write 1 5 [11], .write 2 6 [12], .write 3 7 [13], .write 4 8 [14], .derive 1 5 .observe, .derive 2 6 .observe, .derive 3 7 .observe, .read 4 8] boundaryB := by
    cases m <;> exact shown (by decide +kernel)
  obtain ⟨hr, -, -, ⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := h
  have hl := root_local h₁
  have each : ∀ {Q : Field Θc Empty → Prop}, Q ⟨.skip, .move (.var 5) 40 50, 1, .var 1⟩ → Q ⟨.skip, .share (.var 6) 41, 2, .var 2⟩ → Q ⟨.skip, .move (.var 7) 42 52, 3, .var 3⟩ → Q ⟨.skip, .copy (.var 8) 43, 4, .var 4⟩ →
      ∀ x ∈ (threeFields .skip).fields, Q x := fun g₁ g₂ g₃ g₄ x hx => by
    simp only [threeFields, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have no : ∀ x ∈ (threeFields .skip).fields, ∀ o, x.takes ≠ .nested o := each nofun nofun nofun nofun
  refine ⟨hr, ⟨⟨(by decide : UnitShape.OneRoot quad), hl.lodged, graft_of h₂⟩, hl.childless⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact each (h₆ (1, 0, 1) (by decide)) (h₆ (2, 0, 2) (by decide)) (h₆ (3, 0, 3) (by decide)) (h₆ (4, 0, 4) (by decide))
  · intro x hx k hk
    show (reach built 36).st.S.I (0 + k) ≠ _
    rw [Nat.zero_add]; exact h₃ k (UnitShape.mem_leavesOf.1 hk).1
  · refine each (fun o y t e => ?_) (fun _ _ _ e => nomatch e) (fun o y t e => ?_) fun _ _ _ e => nomatch e
    · cases e; exact ⟨1, 5, h₆ (5, 1, 5) (by decide), by decide, movable_of h₄⟩
    · cases e; exact ⟨3, 7, h₆ (7, 3, 7) (by decide), by decide, movable_of h₅⟩
  · exact fun x hx o e => absurd e (no x hx o)
  · exact fun x hx o y t e => absurd e (each (Q := fun x => ∀ o y t, x.takes ≠ .lend o y t) nofun nofun nofun nofun x hx o y t)
  · exact List.pairwise_of_forall_mem_list fun x hx _ _ o _ _ _ _ _ e => absurd e (no x hx o)
  · exact fun _ _ y hy _ o _ _ _ _ _ e => absurd e (no y hy o)

/-- The conditions on the program (B1.6; B4.5.1), for both literals: the results of `Withdrawal` and of `Engagement` have their premises. -/
theorem literally_init (p : PlanC) : InitContract (literally p) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (Nat.zero_le l))⟩
  valid _ _ h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

theorem literally_grounded {p : PlanC} (h : (literally p).entry.Inside (upTo 5 9) .none) : (literally p).Grounded := by
  have hle : (upTo 5 9).Le (literally p).scope := ⟨fun a ha => ha, fun p hp => hp⟩
  refine ⟨nofun, Plan.Inside.mono hle h, fun y v hv => LVal.Inside.mono hle ?_⟩
  obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 (show (([(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 5), (2, 6), (3, 7), (4, 8)] : List (Nat × Nat))[y]?).map (fun t => LVal.desig t.1 t.2) = some v from hv)
  have hm := List.mem_of_getElem? ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide⟩

theorem literals_grounded : built.Grounded ∧ abandoned.Grounded := ⟨literally_grounded (by decide), literally_grounded (by decide)⟩

/-- At the end of the literal (B8.2.1; S1 §62, §63, §67): the fields have the contents of `x`, `z` and `t`; the first two are `Moved`; the replacements 8 and 9 and the reservations 5 and 7 are ended; the reservation 6 is active, held by the field `b`,
which is `Init` and anchored on it. -/
theorem built_state (m : Mach) : Shown built m 67 [.enter [] 9, .write 1 5 [11], .write 2 6 [12], .write 3 7 [13], .write 4 8 [14], .derive 1 5 .observe, .derive 2 6 .observe, .derive 3 7 .observe, .read 4 8, .release 5,
      .release 7, .derive 1 5 .modify, .derive 3 7 .modify, .move 8 5 0 1, .release 8, .other, .move 9 7 0 3, .release 9, .write 0 4 [14]]
    fun σ => (σ.st.V 1, σ.st.V 3, σ.st.V 4) = (some 11, some 13, some 14) ∧ (∀ k ∈ [1, 2, 3, 4, 6, 8], σ.st.S.I k = .init) ∧ (σ.st.S.I 5, σ.st.S.I 7) = (.moved, .moved) ∧
      (∀ a ∈ [5, 7, 8, 9], (σ.st.S.A[a]?).map (·.active) = some false) ∧ (σ.st.S.A[6]?).map (fun y => (y.active, y.mode, y.holder)) = some (true, .observe, .place 2) ∧ σ.st.S.D 2 = [6] := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
