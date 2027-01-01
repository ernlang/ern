import Ern.ControlFlow.Crossed
import Ern.ControlFlow.Depicted
import Ern.ControlFlow.Housing

/-!
# A window without some of its steps, one step after the other (B1.5; B7.26–29; B8.4; S1 §49; S2 C4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5, B7.26–29 and B8.4. The kept steps of a window contain what precedes each of them. Their images are done again, one by one, beside the execution.

* `Retained`: the identities that existed before the window, and those that the kept steps have created; `Numbering`: their numbers;
* `Omission`: a window with its kept steps, from its first step that is left out on;
* `Shadow`: the configuration that the images of the kept steps have reached, beside that of the execution; `Omission.start`: it is the same one at first.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds}

/-! ## The identities that remain (B1.5) -/

section
variable {f g r : Nat → Nat} {K : Nat → Prop} {i k n a : Nat}

/-- The identities of one sort that remain before the entry `k`: those that existed before the entry `i`, and those that the steps `K` have created since. -/
def Retained (f : Nat → Nat) (K : Nat → Prop) (i k a : Nat) : Prop := a < f i ∨ ∃ j, i ≤ j ∧ j < k ∧ K j ∧ f j ≤ a ∧ a < f (j + 1)

theorem retained_step : Retained f K i (k + 1) a ↔ Retained f K i k a ∨ i ≤ k ∧ K k ∧ f k ≤ a ∧ a < f (k + 1) := by
  constructor
  · rintro (h | ⟨j, h₁, h₂, h₃⟩)
    · exact .inl (.inl h)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h₂) with h | rfl
      · exact .inl (.inr ⟨j, h₁, h, h₃⟩)
      · exact .inr ⟨h₁, h₃⟩
  · rintro ((h | ⟨j, h₁, h₂, h₃⟩) | ⟨h₁, h₃⟩)
    · exact .inl h
    · exact .inr ⟨j, h₁, Nat.lt_succ_of_lt h₂, h₃⟩
    · exact .inr ⟨k, h₁, Nat.lt_succ_self k, h₃⟩

theorem Retained.lt (hf : ∀ k, f k ≤ f (k + 1)) (hik : i ≤ k) (h : Retained f K i k a) : a < f k := by
  rcases h with h | ⟨j, _, h₂, _, _, h₃⟩
  · exact Nat.lt_of_lt_of_le h (grows_le hf hik)
  · exact Nat.lt_of_lt_of_le h₃ (grows_le hf h₂)

/-- An identity is one of them, or that of a step that is left out. -/
theorem retained_or (hik : i ≤ k) (ha : a < f k) : Retained f K i k a ∨ ∃ j, i ≤ j ∧ j < k ∧ ¬ K j ∧ f j ≤ a ∧ a < f (j + 1) := by
  induction hik with
  | refl => exact .inl (.inl ha)
  | @step k hik ih =>
    by_cases h : a < f k
    · rcases ih h with h | ⟨j, h₁, h₂, h₃⟩
      · exact .inl (retained_step.2 (.inl h))
      · exact .inr ⟨j, h₁, Nat.lt_succ_of_lt h₂, h₃⟩
    · by_cases hK : K k
      · exact .inl (retained_step.2 (.inr ⟨hik, hK, Nat.le_of_not_lt h, ha⟩))
      · exact .inr ⟨k, hik, Nat.lt_succ_self k, hK, Nat.le_of_not_lt h, ha⟩

/-- **The numbers of one sort in the window** (B1.5): `g k` of the identities remain before `k`, and `r` gives their numbers. -/
structure Numbering (f g r : Nat → Nat) (K : Nat → Prop) (i n : Nat) : Prop where
  mono : ∀ k, f k ≤ f (k + 1)
  start : g i = f i
  kept : ∀ k, i ≤ k → k < n → K k → g (k + 1) = g k + (f (k + 1) - f k)
  left : ∀ k, i ≤ k → k < n → ¬ K k → g (k + 1) = g k
  fixed : ∀ a < f i, r a = a
  moved : ∀ k, i ≤ k → k < n → ∀ j, f k + j < f (k + 1) → r (f k + j) = g k + j

theorem numbering {f : Nat → Nat} (hf : ∀ k, f k ≤ f (k + 1)) (K : Nat → Prop) {i n : Nat} (hin : i ≤ n) : ∃ r g, Numbering f g r K i n := by
  obtain ⟨r, g, h₁, h₂, h₃, h₄⟩ := renumber hf K i (n - i)
  exact ⟨r, g, hf, h₁, fun k h h' => (h₂ k h (by omega)).1, fun k h h' => (h₂ k h (by omega)).2, h₃, fun k h h' => h₄ k h (by omega)⟩

/-- As long as each step that creates is kept, nothing is renumbered. -/
theorem Numbering.same (h : Numbering f g r K i n) {m : Nat} (him : i ≤ m) (hmn : m ≤ n) (hK : ∀ j, i ≤ j → j < m → K j ∨ f (j + 1) = f j) : g m = f m ∧ (∀ a < f m, r a = a) ∧ ∀ a, Retained f K i m a ↔ a < f m := by
  induction him with
  | refl => exact ⟨h.start, h.fixed, fun a => ⟨fun h' => h'.lt h.mono (Nat.le_refl _), .inl⟩⟩
  | @step m him ih =>
    replace him : i ≤ m := him
    replace hmn : m + 1 ≤ n := hmn
    replace hK : ∀ j, i ≤ j → j < m + 1 → K j ∨ f (j + 1) = f j := hK
    show g (m + 1) = f (m + 1) ∧ (∀ a < f (m + 1), r a = a) ∧ ∀ a, Retained f K i (m + 1) a ↔ a < f (m + 1)
    obtain ⟨h₁, h₂, h₃⟩ := ih (by omega) fun j hj hjm => hK j hj (by omega)
    have hmo := h.mono m
    have hg : g (m + 1) = f (m + 1) := by
      by_cases hk : K m
      · rw [h.kept m him (by omega) hk, h₁]; omega
      · rw [h.left m him (by omega) hk, h₁, (hK m him (by omega)).resolve_left hk]
    refine ⟨hg, fun a ha => ?_, fun a => ⟨fun h' => h'.lt h.mono (by omega), fun ha => ?_⟩⟩
    · by_cases hlt : a < f m
      · exact h₂ a hlt
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hlt)
        rw [h.moved m him (by omega) j ha, h₁]
    · by_cases hlt : a < f m
      · exact retained_step.2 (.inl ((h₃ a).2 hlt))
      · exact retained_step.2 (.inr ⟨him, (hK m him (by omega)).resolve_right (by omega), by omega, ha⟩)

end

/-! ## The window (B7.26–29; B8.4) -/

section
variable (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (K : Nat → Prop)

/-- No step left out between the entries `i` and `k` has done this to the leaf. -/
def Unspoiled (Q : Demand Θ → SC → Nat → Prop) (i k l : Nat) : Prop := ∀ j, i ≤ j → j < k → ¬ K j → ∀ c d o lbls new, going acts j = some (.op c (.core d) o lbls new) → ¬ Q d (cfg j).st.S l

/-- The steps of the context between the entries `i` and `k`, and its creation there, are kept. -/
def AllKept (i k c : Nat) : Prop := ∀ j, i ≤ j → j < k → doer acts more j = some c ∨ Begets (annals cfg acts more) j c → K j

/-- **A window with its kept steps** (B1.5; B7.26–29; B8.4): from `i` to `n`, each step before `x` is kept; the kept steps contain what precedes each of them; and `φ` renumbers the identities. -/
structure Omission (φ : Relabel) (gA gP gF : Nat → Nat) (i x n : Nat) : Prop where
  first : i ≤ x
  last : x ≤ n
  closed : ∀ j j', i ≤ j → j' < n → Earlier (doer acts more) (annals cfg acts more) j j' → K j' → K j
  before : ∀ j, i ≤ j → j < x → going acts j ≠ none → K j
  auths : Numbering (fun k => (cfg k).st.S.A.length) gA φ.auth K i n
  places : Numbering (fun k => (cfg k).st.S.P.length) gP φ.place K i n
  frames : Numbering (fun k => (cfg k).st.S.nF) gF φ.frame K i n

/-- The identities that remain before the entry `k`. -/
def Survivors (i k : Nat) : IdSet := ⟨Retained (fun k => (cfg k).st.S.A.length) K i k, Retained (fun k => (cfg k).st.S.P.length) K i k⟩

/-- **The configuration that the images of the kept steps have reached before the entry `k`**, beside that of the execution (B1.5; B7.26–29; B8.4).

* `like`: the relation of the two; `replay`, `arrives`: it is reached by these images, and by the machine; `auths`, `places`, `frames`: its identities are those of the kept steps;
* `inside`: the contexts whose steps are all kept name these identities only;
* `housed`: each storage has the same owner, but if a step left out has given it to another one with a value;
* `still`: the contexts with no kept step have the control that they had before the window;
* `ended`: a context that is over in the execution is over there, but if its end is left out;
* `grants`: a lock that is at disposal in the execution is at disposal there, but if the step that has put it at disposal is left out, and nothing has been done of the lock since. -/
structure Shadow (P : Program Θ Empty) (B : Bounds) (φ : Relabel) (gA gP gF : Nat → Nat) (i k : Nat) (σ : Config (Ctl Θ Empty)) : Prop where
  like : Likeness φ (Survivors cfg K i k).auth (Survivors cfg K i k).place (Unspoiled cfg acts K (fun d S l => d.Alters S l) i k) (Unspoiled cfg acts K (fun d S l => d.Fills S l) i k)
    (fun l => B.reads = true ∧ Unspoiled cfg acts K (fun d S l => d.Disturbs S l) i k l) (AllKept cfg acts more K i k) (cfg k) σ
  replay : Replay P cfg acts K φ i k σ
  arrives : Arrives P σ
  auths : σ.st.S.A.length = gA k
  places : σ.st.S.P.length = gP k
  frames : σ.st.S.nF = gF k
  inside : ∀ c, AllKept cfg acts more K i k c → ∀ q, (cfg k).Q c = some q → q.Inside (Survivors cfg K i k) .none []
  housed : Housed φ (Survivors cfg K i k).place (Unspoiled cfg acts K (fun d S p => d.Reowns S p) i k) (cfg k).st.S σ.st.S
  still : ∀ c, (∀ j, i ≤ j → j < k → K j → doer acts more j ≠ some c ∧ ¬ Begets (annals cfg acts more) j c) → σ.Q c = (cfg i).Q c
  ended : ∀ c, JoinEnabled (cfg k).st.S c → JoinEnabled σ.st.S c ∨ ∃ y, i ≤ y ∧ y < k ∧ ¬ K y ∧ ∃ o st st', annals cfg acts more y = some (.done c .finish o st st')
  grants : ∀ e v, (σ.st.L.reg[e]?).bind (·.grant) = some v → (∀ x, (cfg k).st.L.reg[e]? = some x → x.grant = none) → ∃ y u, i ≤ y ∧ y < k ∧ ¬ K y ∧ Relinquishes (annals cfg acts more) y e u ∧
    ∀ j, y < j → j < k → ∀ u', ¬ Relinquishes (annals cfg acts more) j e u' ∧ ¬ Seizes (annals cfg acts more) j e u'

end

/-- A state is beside itself under a renaming that fixes its identities (B1.5). -/
theorem Twin.itself {φ : Relabel} {C H U : Nat → Prop} {st : Shared} {n : Nat} (hk : KInvCA st.S) (hi : StoredInv Θ st) (hf : φ.Fixes (idsOf st.S) n) : Twin φ (fun p => p < st.S.P.length) C H U st st := by
  have hd := descends_of hk
  have hA : ∀ {x l}, HeldBy st.S x l → φ.auth x = x := fun ⟨_, hy, _⟩ => hf.auth _ (lt_of_getElem? hy)
  have par : ∀ {p q}, parentOf st.S.P p = some q → q < st.S.P.length := fun h => (WF3.parent_lt (s := st.S.flat) hk.1.1.2 h).2
  refine ⟨⟨fun _ h => h, fun p h => by rw [hf.place p h]; exact h, fun q h => ⟨q, h, hf.place q h⟩, fun p q hp hq e => by rwa [hf.place p hp, hf.place q hq] at e, fun p hp => ?_, fun p q _ h => par h, fun p q _ h => parentOf_lt h, fun p q hp h => ?_⟩,
    fun l hl _ v v' h h' => ?_, fun l hl _ x y hx hy => ?_, fun l hl _ _ x hx => ?_, fun l hl _ _ y hy => ?_⟩
  · rw [hf.place p hp]
    cases h : parentOf st.S.P p with
    | none => rfl
    | some q => exact congrArg some (hf.place q (par h)).symm
  · have h₁ := hd q p h
    rw [hf.place q (parentOf_lt h), hf.place p hp]; omega
  · rw [hf.place l hl, h] at h'; exact Option.some.inj h'
  · rw [hf.place l hl] at hy; rw [hA hx]; exact hi.storedUnique _ _ _ hy hx
  · rw [hA hx, hf.place l hl]; exact hx
  · rw [hf.place l hl] at hy; exact ⟨y, hy, (hA hy).symm⟩

/-- The owners of a state are those of itself, under such a renaming (S1 §49.3). -/
theorem Housed.itself {φ : Relabel} {W : Nat → Prop} {S : SC} (hk : KInvCA S) (hf : φ.Fixes (idsOf S) S.nF) : Housed φ (fun p => p < S.P.length) W S S := fun p hp _ => by
  have hpl : S.P[p]? = some S.P[p] := List.getElem?_eq_getElem hp
  have hall : ∀ o, S.P[p].owner = .place o → o < S.P.length := fun o e => hk.1.1.2.owners.2.1 p _ o hpl e
  refine ⟨S.P[p].owner, by unfold ownerOf; rw [hpl]; rfl, ?_, hall⟩
  rw [hf.place p hp]
  unfold ownerOf; rw [hpl]
  refine congrArg some (show S.P[p].owner = _ from ?_)
  cases h : S.P[p].owner with
  | frame f => exact congrArg Holder.frame (hf.frame f (hk.1.1.2.owners.1 p _ f hpl h)).symm
  | place o => exact congrArg Holder.place (hf.place o (hall o h)).symm

section
variable {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {K : Nat → Prop} {φ : Relabel} {gA gP gF : Nat → Nat} {i x n : Nat}

theorem Unrolled.counted (h : Unrolled P cfg acts more) (k : Nat) : Counted (cfg k).st.S (cfg (k + 1)).st.S := by
  cases ha : going acts k with
  | none => rw [h.rest k ha]; exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  | some a => exact (run_counted (Ext.empty_lawful .typed) (.cons (h.step k a ha) (.nil _))).1

/-- Before its first step that is left out, a window is renumbered in nothing (B1.5). -/
theorem Omission.same (ω : Omission cfg acts more K φ gA gP gF i x n) (h : Unrolled P cfg acts more) {m : Nat} (him : i ≤ m) (hmx : m ≤ x) :
    φ.Fixes (idsOf (cfg m).st.S) (cfg m).st.S.nF ∧ (gA m = (cfg m).st.S.A.length ∧ gP m = (cfg m).st.S.P.length ∧ gF m = (cfg m).st.S.nF) ∧ (∀ a, (Survivors cfg K i m).auth a ↔ a < (cfg m).st.S.A.length) ∧ ∀ p, (Survivors cfg K i m).place p ↔ p < (cfg m).st.S.P.length := by
  have hmn : m ≤ n := Nat.le_trans hmx ω.last
  have hK : ∀ {f : Config (Ctl Θ Empty) → Nat} j, i ≤ j → j < m → K j ∨ f (cfg (j + 1)) = f (cfg j) := fun {f} j hj hjm => by
    cases ha : going acts j with
    | none => exact .inr (by rw [h.rest j ha])
    | some a => exact .inl (ω.before j hj (by omega) (by rw [ha]; nofun))
  obtain ⟨a₁, a₂, a₃⟩ := ω.auths.same him hmn (hK (f := fun σ => σ.st.S.A.length))
  obtain ⟨p₁, p₂, p₃⟩ := ω.places.same him hmn (hK (f := fun σ => σ.st.S.P.length))
  obtain ⟨f₁, f₂, -⟩ := ω.frames.same him hmn (hK (f := fun σ => σ.st.S.nF))
  exact ⟨⟨a₂, p₂, f₂⟩, ⟨a₁, p₁, f₁⟩, a₃, p₃⟩

/-- The request of a step, renamed by a renaming that changes nothing yet (B1.5; B1.6). -/
theorem still_request (hA : Accepted Γ P) (hB : Fragment B P) {σ : Config (Ctl Θ Empty)} (hσ : Arrives P σ) (hf : φ.Fixes (idsOf σ.st.S) σ.st.S.nF) {c : Nat} {q : Ctl Θ Empty} {d : Demand Θ} (hq : σ.Q c = some q) (hr : request P q = some (.core d)) : d.over φ = d := by
  have hs := hσ.soundly hA hB
  by_cases hb : ∀ q, σ.Q 0 = some q → q.phase.Begun
  · exact Demand.over_fixed (epilogue_fixed hA hB (hs.scope hb) hf) hf (hs.seated c q hq) hr
  · obtain ⟨t, ht⟩ := hσ
    rcases names_boot hA.grounded ht with h | ⟨h, q₀, i, hq₀, hp⟩
    · exact absurd (fun q hq => (h 0 q hq).1) hb
    · by_cases hc : c = 0
      · subst hc; cases Option.some.inj (hq.symm.trans hq₀)
        obtain ⟨ph, env, pay, cur, k, n⟩ := q
        cases hp
        simp only [request] at hr
        split at hr <;> cases hr <;> rfl
      · rw [h c hc] at hq; cases hq

/-- **As long as each step is kept, its image is itself** (B1.5). -/
theorem Omission.replays (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) : ∀ m, i ≤ m → m ≤ x → Replay P cfg acts K φ i m (cfg m) := fun m him => by
  induction him with
  | refl => exact fun _ => .start
  | @step m him ih =>
    intro hmx
    replace him : i ≤ m := him
    replace hmx : m + 1 ≤ x := hmx
    show Replay P cfg acts K φ i (m + 1) (cfg (m + 1))
    have ih := ih (by omega)
    cases ha : going acts m with
    | none => rw [h.rest m ha]; exact .skip ih fun _ => ha
    | some a =>
      have hs := h.step m a ha
      refine .step ih (ω.before m him hmx (by rw [ha]; nofun)) ha ?_ hs
      rcases step_shapes hs with ⟨c, q, q', hq, ⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩ | ⟨c, q, d, o, w, rfl, hq, hr, -⟩
      · exact rfl
      · exact trivial
      · exact ⟨rfl, by rw [still_request hA hB (h.arrives m) (ω.same h him (by omega)).1 hq hr], rfl, rfl⟩

/-- What a transition does of the control of a context that does not act, and that it does not create (B1.1.3; B7.3). -/
theorem Unrolled.others (h : Unrolled P cfg acts more) {m c : Nat} (hc : doer acts more m ≠ some c ∧ ¬ Begets (annals cfg acts more) m c) : (cfg (m + 1)).Q c = (cfg m).Q c := by
  cases ha : going acts m with
  | none => rw [h.rest m ha]
  | some a =>
    rcases others_cases (h.step m a ha) (d := c) (fun e => hc.1 (by rw [h.who m a ha, e])) with e | ⟨hl, e, -⟩
    · exact e
    · refine absurd ?_ hc.2
      cases a with
      | op c' r o lbls new => cases r with
        | ext y => exact y.elim
        | core d => cases d <;> first | exact hl.elim | exact ⟨_, _, _, _, _, _, _, h.log m _ _ _ _ _ ha, e.symm⟩
      | _ => exact hl.elim

/-- Before the first step that is left out, the contexts with no kept step have not moved. -/
theorem Omission.unmoved (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) {c : Nat} : ∀ m, i ≤ m → m ≤ x → (∀ j, i ≤ j → j < m → K j → doer acts more j ≠ some c ∧ ¬ Begets (annals cfg acts more) j c) → (cfg m).Q c = (cfg i).Q c := fun m him => by
  induction him with
  | refl => exact fun _ _ => rfl
  | @step m him ih =>
    intro hmx hc
    replace him : i ≤ m := him
    replace hmx : m + 1 ≤ x := hmx
    show (cfg (m + 1)).Q c = _
    rw [← ih (by omega) fun j h₁ h₂ => hc j h₁ (Nat.lt_succ_of_lt h₂)]
    cases ha : going acts m with
    | none => rw [h.rest m ha]
    | some a => exact h.others (hc m him (Nat.lt_succ_self m) (ω.before m him (by omega) (by rw [ha]; nofun)))

/-- **The start** (B1.5): before the first step that is left out, the two configurations are the same one. -/
theorem Omission.start (hA : Accepted Γ P) (hB : Fragment B P) (h : Unrolled P cfg acts more) (ω : Omission cfg acts more K φ gA gP gF i x n) : Shadow cfg acts more K P B φ gA gP gF i x (cfg x) := by
  obtain ⟨hf, ⟨h₁, h₂, h₃⟩, h₄, h₅⟩ := ω.same h ω.first (Nat.le_refl _)
  have hs := (h.arrives x).soundly hA hB
  have eA : (Survivors cfg K i x).auth = fun a => a < (cfg x).st.S.A.length := funext fun a => propext (h₄ a)
  have eP : (Survivors cfg K i x).place = fun a => a < (cfg x).st.S.P.length := funext fun a => propext (h₅ a)
  refine ⟨?_, ω.replays hA hB h x ω.first (Nat.le_refl _), h.arrives x, h₁.symm, h₂.symm, h₃.symm, fun c _ q hq => ((hs.seated c q hq).inside.mono (free_ids _)).mono ⟨fun a ha => (h₄ a).2 ha, fun p hp => (h₅ p).2 hp⟩, by rw [eP]; exact Housed.itself hs.kernel hf, fun c hc => ω.unmoved h x ω.first (Nat.le_refl _) hc, fun c hc => .inl hc, fun e v he hn => ?_⟩
  · rw [eA, eP]
    refine ⟨Twin.itself hs.kernel hs.content.stored hf, fun a ha => ⟨ha, by rw [hf.auth a ha]; exact ha⟩, fun a b ha hb e => by rwa [hf.auth a ha, hf.auth b hb] at e, fun a l ⟨_, hy, _⟩ => lt_of_getElem? hy, fun a l ⟨z, hz, _⟩ y y' hy hy' => ?_, fun c _ => ?_, fun c _ => ?_, fun _ => ⟨rfl, rfl⟩, rfl⟩
    · rw [hf.auth a (lt_of_getElem? hz)] at hy'
      cases Option.some.inj (hy.symm.trans hy')
      have hlt : ∀ l ∈ y.footprint, l < (cfg x).st.S.P.length := fun l hl => (hs.kernel.1.1.2.footprints a y hy l hl).1
      exact ⟨(map_fixes fun l hl => hf.place l (hlt l hl)).symm, hlt⟩
    · cases hq : (cfg x).Q c with
      | none => rfl
      | some q => exact congrArg some (Ctl.over_fixed hf (hs.seated c q hq)).symm
    · exact (map_fixes fun f hf' => hf.frame f (hs.kernel.1.1.2.frames.2.2 f (SC.mem_frames.2 ⟨c, hf'⟩))).symm
  · cases he' : (cfg x).st.L.reg[e]? with
    | none => rw [he'] at he; cases he
    | some y => rw [he'] at he; have := hn y he'; replace he : y.grant = some v := he; rw [this] at he; cases he

end

/-! ## The locks and the ends along a step (S2 C7, C8, C16–C18) -/

section
variable {st st' : Shared} {c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- The grant that a request records for the lock that it designates, if it changes it (S2 C16–C18). -/
def Demand.Records (st : Shared) : Demand Θ → Option (Option Nat × Option Nat)
  | .mutex (.acquire m _) => some (lockAt Θ.L st.S st.L.reg m.2, some st.S.A.length)
  | .mutex (.unlock m _) | .mutex (.recover m) => some (lockAt Θ.L st.S st.L.reg m.2, none)
  | _ => none

/-- **What a request does of the grant of each entry** (S2 C16–C18): it changes that of the lock that it designates only. -/
theorem succ_grants (hs : Succ c d st o w st') (hd : ∀ m, d ≠ .mutex (.create m)) (e : Nat) : st'.L.reg[e]? = match d.Records st with
    | some (some i, g) => if e = i then (st.L.reg[e]?).map ({ · with grant := g }) else st.L.reg[e]?
    | _ => st.L.reg[e]? := by
  have hL := hs.2.2.2.2.1
  have set : ∀ (i g : Option Nat), (SyncReg.grants st.L.reg i g)[e]? = match (some (i, g) : Option (Option Nat × Option Nat)) with
      | some (some i, g) => if e = i then (st.L.reg[e]?).map ({ · with grant := g }) else st.L.reg[e]?
      | _ => st.L.reg[e]? := fun i g => by
    cases i with
    | none => rfl
    | some i =>
      dsimp only
      cases he : st.L.reg[i]? with
      | none =>
        unfold SyncReg.grants; simp only [Option.bind_some, he, Option.map_none]
        split
        · rename_i h; subst h; rw [he]; rfl
        · rfl
      | some y =>
        rw [SyncReg.grants_eq he, List.getElem?_set]
        split
        · rename_i h; subst h; rw [he, ite_eq_left rfl, ite_eq_left (lt_of_getElem? he)]; rfl
        · rename_i h; rw [ite_eq_right (Ne.symm h)]
  cases d with
  | mutex op => cases op with
    | create m => exact absurd rfl (hd m)
    | _ => rw [hL]; exact set _ _
  | _ => rw [hL]; rfl

theorem joinEnabled_iff {S : SC} {e : Nat} : JoinEnabled S e ↔ lifeOf S e = some .done := by
  unfold JoinEnabled lifeOf
  cases S.C[e]? with
  | none => exact ⟨False.elim, nofun⟩
  | some x => exact ⟨fun h => congrArg some h, fun h => Option.some.inj h⟩

/-- **A context that is over stays over, and only its own C7 ends it** (B1.6; S2 C2, C7). -/
theorem ended_step (hk : KInvCA st.S) (hs : Succ c d st o w st') (e : Nat) : (JoinEnabled st.S e → JoinEnabled st'.S e) ∧ (JoinEnabled st'.S e → JoinEnabled st.S e ∨ d = .finish ∧ e = c) := by
  simp only [joinEnabled_iff]
  have hr := (succ_trace hs).restricted.run
  have run : ∀ (l : List Label) (a b : SC × SyncReg × ArenaReg), (∀ x ∈ l, l = [x]) → LRun Θ.ks Θ.L a l b → (lifeOf a.1 e = some .done → lifeOf b.1 e = some .done) ∧ (lifeOf b.1 e = some .done → lifeOf a.1 e = some .done ∨ lifeOf a.1 e = some .live) := by
    intro l a b hl h
    cases h with
    | nil => exact ⟨id, .inl⟩
    | @cons _ _ _ x t h₁ h₂ =>
      obtain rfl : t = [] := (List.cons.inj (hl x (.head _))).2
      cases h₂
      obtain ⟨-, g₁, g₂⟩ := lstep_life h₁ e
      by_cases hlt : e < a.1.C.length
      · have hne := lifeOf_ne_none.2 hlt
        refine ⟨fun h => (g₁ hlt).elim (fun h' => h'.trans h) And.right, fun h => ?_⟩
        cases hc : lifeOf a.1 e with
        | none => exact absurd hc hne
        | some x => cases x <;> first | exact .inl rfl | exact .inr rfl
      · refine ⟨fun h => absurd (lifeOf_ne_none.1 (by rw [h]; nofun)) hlt, fun h => ?_⟩
        rcases g₂ (Nat.le_of_not_lt hlt) with h' | h' <;> rw [h'] at h <;> cases h
  have key := run _ st.kern st'.kern (fun x hx => (public_label hx).1) hr
  refine ⟨key.1, fun h => (key.2 h).imp_right fun h' => ?_⟩
  obtain ⟨rfl, h₂⟩ := life_by_finish hk hs h' h
  exact ⟨h₂, rfl⟩

end

end Ern.ControlFlow
