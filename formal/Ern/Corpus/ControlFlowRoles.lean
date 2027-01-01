import Ern.Corpus.ControlFlowPoints
import Ern.ControlFlow.Movement
import Ern.ControlFlow.Outcomes

/-!
# Control flow corpus: a finite pattern of roles in an arbitrary state (test module)

A public contract speaks of a few places and authorities of the state of its caller, and of nothing else (B4.3; B6.12.1). `Pat` is such a finite pattern: its places, its authorities and their relations, by the numbers of their roles. `Fit` says that a state contains it: the
roles are identities of the state, and what is outside does not reach them. The rest of the state is arbitrary.

* `Fit.eff`, `Fit.exercised`, `Fit.right`, `Fit.usable`, `Fit.region`, `Fit.corr`: what the kernel reads in the state for a role is what the pattern gives;
* the conditions of the operations follow on the state from finite conditions on the pattern (`ControlFlowMoves`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The patterns -/

/-- An implication whose conclusion compares two numbers is decided from its conclusion first: the hypothesis can be long to compute. -/
instance (priority := high) decConclusion {A : Prop} [Decidable A] {m n : Nat} : Decidable (A → m ≤ n) :=
  if h : m ≤ n then .isTrue fun _ => h else if hA : A then .isFalse fun f => h (f hA) else .isTrue fun h => absurd h hA

/-- The footprint of a place, where a leaf is looked for among the parts only (S1 §40). It is the same list, with fewer tests. -/
def leavesOf (P : List Place) (q : Nat) : List Nat := (List.range P.length).filter fun l => decide (partOf P l q) && decide (isLeaf P l)

theorem leavesOf_eq {P : List Place} {q : Nat} : leavesOf P q = footprint P q := List.filter_congr fun l _ => by rw [Bool.decide_and, Bool.and_comm]

instance (priority := high) decLeavesAll {P : List Place} {q : Nat} {A : Nat → Prop} [DecidablePred A] : Decidable (∀ l ∈ footprint P q, A l) := decidable_of_iff (∀ l ∈ leavesOf P q, A l) (by rw [leavesOf_eq])
instance (priority := high) decLeavesEq {P : List Place} {q : Nat} {l : List Nat} : Decidable (footprint P q = l) := decidable_of_iff (leavesOf P q = l) (by rw [leavesOf_eq])

/-- A finite pattern of roles. The first `ext` authorities are external: only their activity is known, and they are the origins of others. The frame 1 is the current one; a place that the frame 0 owns is external: a frame or a place outside the pattern owns it. If `solo` is false, other contexts can have
frames, and an active authority that a frame other than 1 holds is a yielded one (`Lent`). If `nest` is true, the external authorities and places are those of the frame that the current one suspends (B4.4.2). -/
structure Pat where
  ext : Nat
  A : List Authority
  P : List Place
  I : List InitSt
  D : List (List Nat)
  dead : List Bool
  solo : Bool := true
  nest : Bool := false
deriving DecidableEq

/-- The state that the pattern alone makes. -/
def Pat.s (p : Pat) : S3 where
  F := [1, 0]
  nF := 2
  P := p.P
  I l := p.I.getD l .uninit
  A := p.A
  D q := p.D.getD q []
  dead q := p.dead.getD q false
  pins := []

/-- The authority is one of the pattern, and is not external. -/
def Pat.Inner (p : Pat) (i : Nat) : Prop := p.ext ≤ i ∧ i < p.A.length

instance (p : Pat) (i : Nat) : Decidable (p.Inner i) := by unfold Pat.Inner; infer_instance

/-- The frame of a holder. -/
def _root_.Ern.MemoryModel.Access.Holder.frame? : Holder → Option Nat
  | .frame n => some n
  | .place _ => none

/-- The authority is active and a frame of another context holds it (B7.3): what others derive from it, or attach to it, is outside the pattern. -/
def Pat.Lent (p : Pat) (i : Nat) : Prop := p.solo = false ∧ OptP (p.A[i]?) (fun y => y.active = true ∧ ∃ n ∈ y.holder.frame?, n ≠ 1) False

instance (p : Pat) (i : Nat) : Decidable (p.Lent i) := by unfold Pat.Lent; infer_instance

/-- An authority outside the pattern can descend from the role: it is a yielded one, or an origin of a yielded one. -/
def Pat.Open (p : Pat) (i : Nat) : Prop := ∃ j < p.A.length, p.Lent j ∧ (j = i ∨ i ∈ p.s.ancs j)

instance (p : Pat) (i : Nat) : Decidable (p.Open i) := by unfold Pat.Open; infer_instance

/-- The owner or the holder `h` of a role is `h'` in the state, whose current frame is `f`. -/
def Image (π : Nat → Nat) (f : Nat) : Holder → Holder → Prop
  | .frame n, h' => if n = 1 then h' = .frame f else h' ≠ .frame f
  | .place q, h' => h' = .place (π q)

/-- The parent of the place `z` of the state is that of its role `r`. If the pattern is not that of the only context (`alone`), a role of a foreign frame that has no parent can stand for a part of a place that the pattern does not have: another context can use the other parts. -/
def Stem (alone : Bool) (P : List Place) (π : Nat → Nat) (r z : Place) : Prop := z.parent = r.parent.map π ∨ alone = false ∧ (r.parent = none ∧ ∃ n, r.owner = .frame n ∧ n ≠ 1) ∧ ∀ k < P.length, z.parent ≠ some (π k)

instance (b : Bool) (P : List Place) (π : Nat → Nat) (r z : Place) : Decidable (Stem b P π r z) :=
  have : Decidable (∃ n, r.owner = .frame n ∧ n ≠ 1) := match r.owner with
    | .frame n => decidable_of_iff (n ≠ 1) ⟨fun h => ⟨n, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩
    | .place _ => .isFalse fun ⟨_, e, _⟩ => by cases e
  inferInstanceAs (Decidable (_ ∨ _))

/-- A role that has a parent stands for a place that has it. -/
theorem Stem.parent {b : Bool} {P : List Place} {π : Nat → Nat} {r z : Place} {t : Nat} (h : Stem b P π r z) (hp : r.parent = some t) : z.parent = some (π t) := by
  rcases h with h | ⟨-, ⟨h, -⟩, -⟩
  · rw [h, hp]; rfl
  · rw [hp] at h; cases h

theorem Stem.same {b : Bool} {P P' : List Place} {π : Nat → Nat} {r r' z z' : Place} (h : Stem b P π r z) (hp : r'.parent = r.parent) (hz : z'.parent = z.parent) (ho : ∀ n, r.owner = .frame n → r'.owner = .frame n) (hl : P'.length = P.length) : Stem b P' π r' z' := by
  unfold Stem at h ⊢
  rw [hp, hz, hl]
  exact h.imp id fun ⟨h₀, ⟨h₁, n, h₂, h₃⟩, h₄⟩ => ⟨h₀, ⟨h₁, n, ho n h₂, h₃⟩, h₄⟩

/-- **The state `S` contains the pattern `p`** for the current frame of `c`: the roles are the authorities `α i` and the places `π q`. -/
structure Fit (p : Pat) (α π : Nat → Nat) (S : SC) (c : Nat) : Prop where
  /-- The origins and the parents of the pattern go down. -/
  down : (∀ i o, p.s.org i = some o → o < i) ∧ ∀ q r, parentOf p.P q = some r → r < q
  lenA : ∀ i < p.A.length, α i < S.A.length
  injA : ∀ i < p.A.length, ∀ j < p.A.length, α i = α j → i = j
  lenP : ∀ q < p.P.length, π q < S.P.length
  injP : ∀ q < p.P.length, ∀ r < p.P.length, π q = π r → q = r
  /-- The external authorities are active, whatever they are. -/
  extern : ∀ i < p.ext, i < p.A.length ∧ S.flat.Active (α i)
  /-- No external one descends from a role. -/
  base : p.solo = false → ∀ o < p.ext, ∀ i, p.Inner i → α i ∉ S.flat.ancs (α o)
  /-- The other ones have the activity of their role, and, if they are active, its mode, its origin, its holder and its leaves. -/
  row : ∀ i y, p.ext ≤ i → p.A[i]? = some y → ∃ z, S.A[α i]? = some z ∧ z.active = y.active ∧ (y.active = true → z.mode = y.mode ∧ z.origin = y.origin.map α ∧ (∀ n, y.holder = .frame n → n = 1 ∨ p.solo = false ∧ ∃ f, z.holder = .frame f) ∧ Image π (S.view c).top y.holder z.holder ∧
    (∀ o, y.origin = some o → o < p.A.length) ∧ ∀ l, l ∈ z.footprint ↔ ∃ k ∈ y.footprint, k < p.P.length ∧ π k = l)
  /-- The places have the parent and the owner of their role. -/
  spot : ∀ q r, p.P[q]? = some r → ∃ z, S.P[π q]? = some z ∧ Stem p.solo p.P π r z ∧ Image π (S.view c).top r.owner z.owner ∧ S.dead (π q) = p.s.dead q ∧
    ((∃ n, r.owner = .frame n ∧ n ≠ 1) → S.flat.Usable (π q) ∧ S.flat.pframe (π q) ≠ some (S.view c).top ∧ ∀ k < p.P.length, z.owner ≠ .place (π k))
  owners : ∀ (q o : Nat) (r : Place), p.P[q]? = some r → r.owner = .place o → o < p.P.length
  holders : ∀ (i q : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.holder = .place q → q < p.P.length
  /-- The parts of a place of the pattern are in it, and their order is kept. -/
  kids : ∀ r, ∀ q < p.P.length, parentOf S.P r = some (π q) → ∃ k < p.P.length, r = π k
  order : ∀ q r t, parentOf p.P q = some t → parentOf p.P r = some t → q < r → π q < π r
  init : ∀ q < p.P.length, isLeaf p.P q → S.I (π q) = p.s.I q
  deps : ∀ q < p.P.length, (∀ x, x ∈ S.D (π q) ↔ ∃ k ∈ p.s.D q, α k = x) ∧ ∀ k ∈ p.s.D q, k < p.A.length
  pins : ∀ q < p.P.length, S.flat.pin (π q) = false
  /-- An active authority that is no inner role derives from none, but from a yielded one, and is held neither by the current frame nor by a place of the pattern. -/
  shut : ∀ b y, S.A[b]? = some y → y.active = true → (∀ i, p.Inner i → b ≠ α i) → (∀ o, y.origin = some o → ∀ i, p.Inner i → o = α i → p.Lent i) ∧ y.holder ≠ .frame (S.view c).top ∧ ∀ q < p.P.length, y.holder ≠ .place (π q)
  /-- A place outside, usable or not, is owned neither by the current frame nor by a place of the pattern, and depends on no inner role, but on a yielded one. -/
  apart : ∀ r z, S.P[r]? = some z → (∀ q < p.P.length, r ≠ π q) → z.owner ≠ .frame (S.view c).top ∧ (∀ q < p.P.length, z.owner ≠ .place (π q)) ∧ ∀ x ∈ S.D r, ∀ i, p.Inner i → x = α i → p.Lent i

section
variable {p : Pat} {α π : Nat → Nat} {S : SC} {c : Nat}

/-! ## The places -/

theorem parent_in {P : List Place} {q r : Nat} (h : parentOf P q = some r) : q < P.length := by
  unfold parentOf at h
  obtain ⟨x, hx, -⟩ := Option.bind_eq_some_iff.1 h
  exact lt_of_getElem? hx

/-- The places `P` are, by `π`, places of `Q` with the same parts (S1 §40). -/
structure Sites (P : List Place) (π : Nat → Nat) (Q : List Place) : Prop where
  len : ∀ q < P.length, π q < Q.length
  inj : ∀ q < P.length, ∀ r < P.length, π q = π r → q = r
  down : ∀ q r, parentOf P q = some r → r < q
  parent : ∀ q < P.length, ∀ t, parentOf P q = some t → parentOf Q (π q) = some (π t)
  /-- What a root of the pattern is a part of is none of its places. -/
  roots : ∀ q < P.length, parentOf P q = none → ∀ k < P.length, parentOf Q (π q) ≠ some (π k)
  kids : ∀ r, ∀ q < P.length, parentOf Q r = some (π q) → ∃ k < P.length, r = π k

namespace Sites
variable {P Q : List Place} (h : Sites P π Q) (hb : ∀ q r, parentOf Q q = some r → r < q)
include h hb

/-- The roles in the chain of parents of a role are those of the pattern. -/
theorem parents : ∀ n q, q < n → q < P.length → ∀ k < P.length, π k ∈ chain (parentOf Q) (π q) ↔ k ∈ chain (parentOf P) q
  | 0, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, q, hn, hq, k, hk => by
    cases hp : parentOf P q with
    | none =>
      rw [chain_none hp]
      refine ⟨fun hm => ?_, nofun⟩
      -- a role above the root would have it as a part
      have key : ∀ n r, r < n → π k ∈ chain (parentOf Q) r → ∃ t < P.length, r = π t := by
        intro n
        induction n with
        | zero => exact fun r hn _ => absurd hn (Nat.not_lt_zero _)
        | succ n ih =>
          intro r hn hm
          obtain ⟨o, ho, hlt, hm⟩ := mem_chain hm
          rcases hm with e | hm
          · exact h.kids r k hk (e ▸ ho)
          · obtain ⟨t, ht, rfl⟩ := ih o (by omega) hm
            exact h.kids r t ht ho
      obtain ⟨o, ho, -, hm⟩ := mem_chain hm
      rcases hm with e | hm
      · exact absurd (e ▸ ho) (h.roots q hq hp k hk)
      · obtain ⟨t, ht, rfl⟩ := key _ o (Nat.lt_succ_self _) hm
        exact absurd ho (h.roots q hq hp t ht)
    | some t =>
      have ht := h.down q t hp
      have hs : parentOf Q (π q) = some (π t) := h.parent q hq t hp
      rw [chain_cons hs (hb _ _ hs), chain_cons hp ht, List.mem_cons, parents n t (by omega) (by omega) k hk, List.mem_cons]
      exact or_congr_left ⟨fun e => h.inj k hk t (by omega) e, congrArg π⟩

/-- If the roots of the pattern are roots of the state, all that is above a role is a role. -/
theorem above (hr : ∀ q < P.length, parentOf P q = none → parentOf Q (π q) = none) : ∀ n q, q < n → q < P.length → ∀ x, x ∈ chain (parentOf Q) (π q) ↔ ∃ k ∈ chain (parentOf P) q, π k = x
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, q, hn, hq, x => by
    cases hp : parentOf P q with
    | none => rw [chain_none (hr q hq hp), chain_none hp]; simp
    | some t =>
      have ht := h.down q t hp
      have hs : parentOf Q (π q) = some (π t) := h.parent q hq t hp
      rw [chain_cons hs (hb _ _ hs), chain_cons hp ht, List.mem_cons, above hr n t (by omega) (by omega) x]
      simp only [List.mem_cons, exists_eq_or_imp]
      exact or_congr_left eq_comm

/-- What is part of a role is a role, with the relation of the pattern (S1 §40). -/
theorem part {q : Nat} (hq : q < P.length) {r : Nat} : partOf Q r (π q) ↔ ∃ k, r = π k ∧ partOf P k q := by
  constructor
  · rintro ⟨hr, h₁⟩
    -- going down from `π q`
    have key : ∀ n r, r < n → r < Q.length → π q ∈ chain (parentOf Q) r → ∃ k < P.length, r = π k := by
      intro n
      induction n with
      | zero => exact fun r hn _ _ => absurd hn (Nat.not_lt_zero _)
      | succ n ih =>
        intro r hn hr hm
        obtain ⟨o, ho, hlt, hm⟩ := mem_chain hm
        rcases hm with e | hm
        · exact h.kids r q hq (e ▸ ho)
        · obtain ⟨k, hk', rfl⟩ := ih o (by omega) (Nat.lt_trans hlt hr) hm
          exact h.kids r k hk' ho
    rcases h₁ with rfl | h₁
    · exact ⟨q, rfl, hq, .inl rfl⟩
    · obtain ⟨k, hk', rfl⟩ := key _ r (Nat.lt_succ_self _) hr h₁
      exact ⟨k, rfl, hk', .inr ((h.parents hb _ k (Nat.lt_succ_self _) hk' q hq).1 h₁)⟩
  · rintro ⟨k, rfl, hk', h₁⟩
    refine ⟨h.len k hk', ?_⟩
    rcases h₁ with rfl | h₁
    · exact .inl rfl
    · exact .inr ((h.parents hb _ k (Nat.lt_succ_self _) hk' q hq).2 h₁)

omit hb in
theorem parent_iff {k q : Nat} (hk : k < P.length) (hq : q < P.length) : parentOf Q (π k) = some (π q) ↔ parentOf P k = some q := by
  refine ⟨fun hp => ?_, h.parent k hk q⟩
  cases ht : parentOf P k with
  | none => exact absurd hp (h.roots k hk ht q hq)
  | some t =>
    rw [h.parent k hk t ht] at hp
    exact congrArg some (h.inj t (Nat.lt_trans (h.down k t ht) hk) q hq (Option.some.inj hp))

omit hb in
theorem leaf {q : Nat} (hq : q < P.length) : isLeaf Q (π q) ↔ isLeaf P q := by
  constructor
  · intro hl r hr hp
    exact hl (π r) (h.len r hr) (h.parent r hr q hp)
  · intro hl r _ hp
    obtain ⟨k, hk, rfl⟩ := h.kids r q hq hp
    exact hl k hk (h.parent_iff hk hq |>.1 hp)

/-- The leaves of a role are the roles of its leaves. -/
theorem region {q : Nat} (hq : q < P.length) {l : Nat} : l ∈ footprint Q (π q) ↔ ∃ k ∈ footprint P q, π k = l := by
  rw [mem_footprint]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    obtain ⟨k, rfl, hp⟩ := (h.part hb hq).1 h₃
    exact ⟨k, mem_footprint.2 ⟨hp.1, (h.leaf hp.1).1 h₂, hp⟩, rfl⟩
  · rintro ⟨k, hk', rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hk'
    exact ⟨h.len k h₁, (h.leaf h₁).2 h₂, (h.part hb hq).2 ⟨k, rfl, h₃⟩⟩

end Sites

theorem Fit.stem (h : Fit p α π S c) {q : Nat} {r : Place} (hr : p.P[q]? = some r) : ∃ z, S.P[π q]? = some z ∧ Stem p.solo p.P π r z := let ⟨z, h₁, h₂, _⟩ := h.spot q r hr; ⟨z, h₁, h₂⟩

theorem Fit.parent (h : Fit p α π S c) {q t : Nat} (hp : parentOf p.P q = some t) : parentOf S.P (π q) = some (π t) := by
  obtain ⟨r, hr, hp⟩ := Option.bind_eq_some_iff.1 hp
  obtain ⟨z, hz, h₁⟩ := h.stem hr
  unfold parentOf; rw [hz]; exact h₁.parent hp

theorem Fit.sites (h : Fit p α π S c) : Sites p.P π S.P := ⟨h.lenP, h.injP, h.down.2, fun _ _ _ hp => h.parent hp, fun q hq hp k hk e => by
  obtain ⟨z, hz, h₁⟩ := h.stem (List.getElem?_eq_getElem hq)
  have hp : (p.P[q]).parent = none := by unfold parentOf at hp; rw [List.getElem?_eq_getElem hq] at hp; exact hp
  have e : z.parent = some (π k) := by unfold parentOf at e; rw [hz] at e; exact e
  rcases h₁ with h₁ | ⟨-, -, h₁⟩
  · rw [h₁, hp] at e; cases e
  · exact h₁ k hk e, h.kids⟩

/-- The roots of the pattern of the only context are roots of the state. -/
theorem Fit.roots (h : Fit p α π S c) (hs : p.solo = true) {q : Nat} (hq : q < p.P.length) (hp : parentOf p.P q = none) : parentOf S.P (π q) = none := by
  obtain ⟨z, hz, h₁⟩ := h.stem (List.getElem?_eq_getElem hq)
  have h₁ := h₁.resolve_right fun h => by rw [hs] at h; cases h.1
  unfold parentOf at hp ⊢
  rw [List.getElem?_eq_getElem hq] at hp
  rw [hz]; show z.parent = _; rw [h₁, show (p.P[q]).parent = none from hp]; rfl

/-- What is part of a role is a role, with the relation of the pattern (S1 §40). -/
theorem Fit.part (h : Fit p α π S c) (hk : KInvCA S) {q : Nat} (hq : q < p.P.length) {r : Nat} : partOf S.P r (π q) ↔ ∃ k, r = π k ∧ partOf p.P k q := h.sites.part (parents_before hk.1.1.2) hq

theorem Fit.leaf (h : Fit p α π S c) {q : Nat} (hq : q < p.P.length) : isLeaf S.P (π q) ↔ isLeaf p.P q := h.sites.leaf hq

/-- The leaves of a role are the roles of its leaves. -/
theorem Fit.region (h : Fit p α π S c) (hk : KInvCA S) {q : Nat} (hq : q < p.P.length) {l : Nat} : l ∈ footprint S.P (π q) ↔ ∃ k ∈ footprint p.P q, π k = l := h.sites.region (parents_before hk.1.1.2) hq

theorem region_lt {P : List Place} {q k : Nat} (h : k ∈ footprint P q) : k < P.length := (mem_footprint.1 h).1

/-- A role is usable in the state if it is in the pattern (S1 §40). -/
theorem Fit.usable (h : Fit p α π S c) (hf : (S.view c).top ∈ S.frames) {q : Nat} (hu : p.s.Usable q) : S.flat.Usable (π q) := by
  induction hu with
  | @frame q n pl hp hd ho hn =>
    obtain ⟨z, hz, -, hi, hdd, hx⟩ := h.spot q pl hp
    by_cases e : n = 1
    · subst e
      rw [ho] at hi
      exact .frame hz (by rw [show S.flat.dead (π q) = S.dead (π q) from rfl, hdd]; exact hd) hi hf
    · exact (hx ⟨n, ho, e⟩).1
  | @place q o pl hp hd ho _ ih =>
    obtain ⟨z, hz, -, hi, hdd, -⟩ := h.spot q pl hp
    rw [ho] at hi
    exact .place hz (by rw [show S.flat.dead (π q) = S.dead (π q) from rfl, hdd]; exact hd) hi ih

/-- The places of the current frame are those whose chain of owners ends at the frame 1. -/
theorem Fit.frame (h : Fit p α π S c) {q : Nat} (hq : FrameOf p.s q 1) : S.flat.pframe (π q) = some (S.view c).top := by
  refine pframe_iff.2 ?_
  generalize hn : (1 : Nat) = n at hq
  induction hq with
  | frame hp ho =>
    subst hn
    obtain ⟨z, hz, -, hi, -⟩ := h.spot _ _ hp
    rw [ho] at hi
    exact .frame hz hi
  | place hp ho _ ih =>
    obtain ⟨z, hz, -, hi, -⟩ := h.spot _ _ hp
    rw [ho] at hi
    exact .place hz hi (ih hn)

/-! ## The authorities -/

/-- An authority of the state that is no inner role. -/
def Outside (p : Pat) (α : Nat → Nat) (b : Nat) : Prop := ∀ i, p.Inner i → b ≠ α i

theorem inside_or (p : Pat) (α : Nat → Nat) (b : Nat) : (∃ i, p.Inner i ∧ b = α i) ∨ Outside p α b := by
  by_cases h : ∃ i, p.Inner i ∧ b = α i
  · exact .inl h
  · exact .inr fun i hi e => h ⟨i, hi, e⟩

theorem Fit.outside_ext (h : Fit p α π S c) {i : Nat} (hi : i < p.ext) : Outside p α (α i) := fun j hj e => by
  have := h.injA i (h.extern i hi).1 j hj.2 e
  have := hj.1; omega

theorem Pat.org_row {p : Pat} {i : Nat} {y : Authority} (hy : p.A[i]? = some y) : p.s.org i = y.origin := by
  unfold S3.org; rw [show p.s.A[i]? = some y from hy]; rfl

/-- An external role is active, outside, and descends from no role. -/
theorem Fit.ext_chain (h : Fit p α π S c) (hk : KInvCA S) {o : Nat} (ho : o < p.ext) {i : Nat} (hi : p.Inner i) : α i ∉ S.flat.ancs (α o) := by
  cases hs : p.solo with
  | false => exact h.base hs o ho i hi
  | true =>
    have key : ∀ n b, b < n → S.flat.Active b → Outside p α b → α i ∉ S.flat.ancs b := by
      intro n
      induction n with
      | zero => exact fun b hn => absurd hn (Nat.not_lt_zero _)
      | succ n ih =>
        intro b hn ha hout hx
        obtain ⟨x, h₁, h₂, h₃⟩ := mem_chain hx
        have hxa : S.flat.Active x := I2.ancs_active hk.1.2.1.1.2.1 ha x (by unfold S3.ancs; rw [chain_cons h₁ h₂]; exact .head _)
        obtain ⟨y, hy, ya⟩ := ha
        have hyo : y.origin = some x := by have := h₁; unfold S3.org at this; rw [hy] at this; exact this
        have hn : ∀ j, p.Inner j → x ≠ α j := fun j hj e => by have := ((h.shut b y hy ya hout).1 x hyo j hj e).1; rw [hs] at this; cases this
        rcases h₃ with e | h₃
        · exact hn i hi e.symm
        · exact ih x (by omega) hxa hn h₃
    exact key _ _ (Nat.lt_succ_self _) (h.extern o ho).2 (h.outside_ext ho)

/-- The active origins that an inner role has among the inner roles are those of the pattern. -/
theorem Fit.ancs (h : Fit p α π S c) (hk : KInvCA S) : ∀ n i, i < n → p.ext ≤ i → ∀ y, p.A[i]? = some y → y.active = true → ∀ j, p.Inner j → (α j ∈ S.flat.ancs (α i) ↔ j ∈ p.s.ancs i)
  | 0, _, hn, _, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, i, hn, hi, y, hy, ya, j, hj => by
    obtain ⟨z, hz, hza, hr⟩ := h.row i y hi hy
    obtain ⟨-, hzo, -, -, hlt, -⟩ := hr ya
    have hact : S.flat.Active (α i) := ⟨z, hz, hza.trans ya⟩
    have hso : S.flat.org (α i) = y.origin.map α := by unfold S3.org; rw [show S.flat.A[α i]? = some z from hz]; exact hzo
    cases ho : y.origin with
    | none =>
      rw [ho] at hso
      unfold S3.ancs
      rw [chain_none hso, chain_none ((Pat.org_row hy).trans ho)]
      exact ⟨nofun, nofun⟩
    | some o =>
      rw [ho] at hso
      have hop : p.s.org i = some o := (Pat.org_row hy).trans ho
      have hoi := h.down.1 i o hop
      have hol := hlt o ho
      have hso' : α o < α i := hk.1.1.2.origins _ _ _ hz (by rw [hzo, ho]; rfl)
      have hoact : S.flat.Active (α o) := I2.ancs_active hk.1.2.1.1.2.1 hact _ (by unfold S3.ancs; rw [chain_cons hso hso']; exact .head _)
      have e₁ : S.flat.ancs (α i) = α o :: S.flat.ancs (α o) := by unfold S3.ancs; exact chain_cons hso hso'
      have e₂ : p.s.ancs i = o :: p.s.ancs o := by unfold S3.ancs; exact chain_cons hop hoi
      rw [e₁, e₂, List.mem_cons, List.mem_cons]
      refine or_congr ⟨fun e => h.injA j hj.2 o hol e, fun e => e ▸ rfl⟩ ?_
      by_cases hx : p.ext ≤ o
      · obtain ⟨y', hy'⟩ : ∃ y', p.A[o]? = some y' := ⟨_, List.getElem?_eq_getElem hol⟩
        have ya' : y'.active = true := by
          obtain ⟨z', hz', hza', -⟩ := h.row o y' hx hy'
          obtain ⟨z'', hz'', ha''⟩ := hoact
          rw [show S.flat.A[α o]? = some z' from hz'] at hz''; cases hz''
          exact hza'.symm.trans ha''
        exact h.ancs hk n o (by omega) hx y' hy' ya' j hj
      · refine ⟨fun hm => absurd hm (h.ext_chain hk (Nat.lt_of_not_le hx) hj), fun hm => ?_⟩
        have := chain_lt hm; have := hj.1; omega

/-- **An active authority outside descends from a role only through a yielded one** (B4.3; B7.3), which covers its leaves with at least its mode. -/
theorem Fit.outside_lent (h : Fit p α π S c) (hk : KInvCA S) {i : Nat} (hi : p.Inner i) : ∀ n b, b < n → ∀ y, S.A[b]? = some y → y.active = true → Outside p α b → α i ∈ S.flat.ancs b →
    ∃ j, p.Inner j ∧ p.Lent j ∧ (j = i ∨ i ∈ p.s.ancs j) ∧ OptP (S.A[α j]?) (fun z => z.active = true ∧ y.mode.le z.mode ∧ ∀ l ∈ y.footprint, l ∈ z.footprint) False
  | 0, _, hn, _, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn, y, hy, ya, hout, hx => by
    obtain ⟨o, h₁, h₂, h₃⟩ := mem_chain hx
    have hyo : y.origin = some o := by have := h₁; unfold S3.org at this; rw [show S.flat.A[b]? = some y from hy] at this; exact this
    obtain ⟨z, hz, hm, hf, za⟩ := hk.1.2.1.1.2.1 b y o hy hyo
    have za := za ya
    rcases inside_or p α o with ⟨j, hj, rfl⟩ | hoo
    · refine ⟨j, hj, (h.shut b y hy ya hout).1 _ hyo j hj rfl, ?_, by rw [show S.A[α j]? = some z from hz]; exact ⟨za, hm, hf⟩⟩
      rcases h₃ with e | h₃
      · exact .inl (h.injA j hj.2 i hi.2 e.symm)
      · obtain ⟨v, hv⟩ : ∃ v, p.A[j]? = some v := ⟨_, List.getElem?_eq_getElem hj.2⟩
        obtain ⟨z', hz', hza', -⟩ := h.row j v hj.1 hv
        cases (show S.A[α j]? = some z from hz).symm.trans hz'
        exact .inr ((h.ancs hk _ j (Nat.lt_succ_self _) hj.1 v hv (hza'.symm.trans za) i hi).1 h₃)
    · obtain ⟨j, h₄, h₅, h₆, h₇⟩ := h.outside_lent hk hi n o (by omega) z hz za hoo (h₃.resolve_left fun e => hoo i hi e.symm)
      refine ⟨j, h₄, h₅, h₆, ?_⟩
      cases hv : S.A[α j]? with
      | none => rw [hv] at h₇; exact h₇
      | some v =>
        rw [hv] at h₇
        exact ⟨h₇.1, by have := h₇.2.1; revert hm this; cases y.mode <;> cases z.mode <;> cases v.mode <;> simp [Mode.le], fun l hl => h₇.2.2 l (hf l hl)⟩

theorem Fit.outside_open (h : Fit p α π S c) (hk : KInvCA S) {b : Nat} (hb : S.flat.Active b) (hout : Outside p α b) {i : Nat} (hi : p.Inner i) (hm : α i ∈ S.flat.ancs b) : p.Open i := by
  obtain ⟨y, hy, ya⟩ := hb
  obtain ⟨j, h₁, h₂, h₃, -⟩ := h.outside_lent hk hi _ b (Nat.lt_succ_self _) y hy ya hout hm
  exact ⟨j, h₁.2, h₂, h₃⟩

/-- In a pattern without other context, no role is yielded, and none is open. -/
theorem Pat.unlent {p : Pat} (hs : p.solo = true) (i : Nat) : ¬ p.Lent i := fun h => by have := h.1; rw [hs] at this; cases this


theorem Pat.closed {p : Pat} (hs : p.solo = true) (i : Nat) : ¬ p.Open i := fun ⟨_, _, h, _⟩ => by have := h.1; rw [hs] at this; cases this

/-- The origins of an active authority outside are outside (B4.3), if there is no other context: no inner role is above it. -/
theorem Fit.outside_chain (h : Fit p α π S c) (hs : p.solo = true) (hk : KInvCA S) (n b : Nat) (_ : b < n) (hb : S.flat.Active b) (hout : Outside p α b) : ∀ x ∈ S.flat.ancs b, Outside p α x :=
  fun _ hx i hi e => Pat.closed hs i (h.outside_open hk hb hout hi (e ▸ hx))

/-- **The effective mode of an inner role on a leaf of the pattern is the one of the pattern** (S1 §43), if it is not a yielded one: what derives from it outside does so through a yielded role, which is in the pattern. -/
theorem Fit.eff (h : Fit p α π S c) (hk : KInvCA S) {i k : Nat} (hi : p.Inner i) (hl : p.Lent i → OptP (p.A[i]?) (fun y => y.mode = .observe) False) (hq : k < p.P.length) : effective S.flat (α i) (π k) = effective p.s i k := by
  obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
  obtain ⟨z, hz, hza, hr⟩ := h.row i y hi.1 hy
  unfold effective
  rw [show S.flat.A[α i]? = some z from hz, show p.s.A[i]? = some y from hy]
  show (if z.active = true ∧ π k ∈ z.footprint then _ else none) = if y.active = true ∧ k ∈ y.footprint then _ else none
  by_cases ya : y.active = true
  · obtain ⟨hm, -, -, -, -, hf⟩ := hr ya
    have hmem : ∀ {j : Nat} {y' z' : Authority}, (∀ l, l ∈ z'.footprint ↔ ∃ k ∈ y'.footprint, k < p.P.length ∧ π k = l) → (π k ∈ z'.footprint ↔ k ∈ y'.footprint) := fun hf => (hf _).trans ⟨fun ⟨k', h₁, h₂, h₃⟩ => h.injP k' h₂ k hq h₃ ▸ h₁, fun h₁ => ⟨k, h₁, hq, rfl⟩⟩
    -- the descendants of the pattern are descendants
    have back : ∀ m, m ∈ descModes p.s i k → m ∈ descModes S.flat (α i) (π k) := by
      intro m hm
      rw [Access.mem_descModes] at hm ⊢
      obtain ⟨j, y', hy', ya', hk', hj, rfl⟩ := hm
      have hj' : p.Inner j := ⟨Nat.le_of_lt (Nat.lt_of_le_of_lt hi.1 (chain_lt hj)), lt_of_getElem? hy'⟩
      obtain ⟨z', hz', hza', hr'⟩ := h.row j y' hj'.1 hy'
      obtain ⟨hm', -, -, -, -, hf'⟩ := hr' ya'
      exact ⟨α j, z', hz', hza'.trans ya', (hmem (j := j) hf').2 hk', (h.ancs hk _ j (Nat.lt_succ_self _) hj'.1 y' hy' ya' i hi).2 hj, hm'⟩
    -- the others are below a yielded one, whose mode is at least theirs
    have forth : ∀ m, m ∈ descModes S.flat (α i) (π k) → m ∈ descModes p.s i k ∨ (∃ m', m.le m' ∧ m' ∈ descModes p.s i k) ∨ (y.mode = .observe ∧ m = .observe) := by
      intro m hm₀
      rw [Access.mem_descModes] at hm₀
      obtain ⟨b, w, hw, wa, wl, hb, rfl⟩ := hm₀
      rcases inside_or p α b with ⟨j, hj, rfl⟩ | hout
      · obtain ⟨y', hy'⟩ : ∃ y', p.A[j]? = some y' := ⟨_, List.getElem?_eq_getElem hj.2⟩
        obtain ⟨z', hz', hza', hr'⟩ := h.row j y' hj.1 hy'
        cases (show S.flat.A[α j]? = some z' from hz').symm.trans hw
        have ya' : y'.active = true := hza'.symm.trans wa
        obtain ⟨hm', -, -, -, -, hf'⟩ := hr' ya'
        exact .inl (Access.mem_descModes.2 ⟨j, y', hy', ya', (hmem (j := j) hf').1 wl, (h.ancs hk _ j (Nat.lt_succ_self _) hj.1 y' hy' ya' i hi).1 hb, hm'.symm⟩)
      · obtain ⟨j, hj, hjl, hji, hjr⟩ := h.outside_lent hk hi _ b (Nat.lt_succ_self _) w hw wa hout hb
        obtain ⟨y', hy'⟩ : ∃ y', p.A[j]? = some y' := ⟨_, List.getElem?_eq_getElem hj.2⟩
        obtain ⟨z', hz', hza', hr'⟩ := h.row j y' hj.1 hy'
        rw [hz'] at hjr
        obtain ⟨za', hle, hsub⟩ := hjr
        have ya' : y'.active = true := hza'.symm.trans za'
        obtain ⟨hm', -, -, -, -, hf'⟩ := hr' ya'
        rcases hji with rfl | hji
        · cases hy.symm.trans hy'
          have ho := hl hjl
          rw [hy] at ho
          have ho : y.mode = .observe := ho
          rw [hm', ho] at hle
          exact .inr (.inr ⟨ho, by revert hle; cases w.mode <;> simp [Mode.le]⟩)
        · exact .inr (.inl ⟨y'.mode, hm' ▸ hle, Access.mem_descModes.2 ⟨j, y', hy', ya', (hmem (j := j) hf').1 (hsub _ wl), hji, rfl⟩⟩)
    have he : effOf z.mode (descModes S.flat (α i) (π k)) = effOf y.mode (descModes p.s i k) := by
      have h₂ : Mode.modify ∈ descModes S.flat (α i) (π k) ↔ Mode.modify ∈ descModes p.s i k := by
        refine ⟨fun hx => ?_, fun hx => back _ hx⟩
        rcases forth _ hx with h' | ⟨m', h', h''⟩ | ⟨-, h'⟩
        · exact h'
        · cases m' with
          | modify => exact h''
          | observe => simp [Mode.le] at h'
        · cases h'
      by_cases h₀ : descModes p.s i k = []
      · by_cases h₁ : descModes S.flat (α i) (π k) = []
        · rw [h₀, h₁, hm]
        · obtain ⟨m, hm₀⟩ := List.exists_mem_of_ne_nil _ h₁
          rcases forth _ hm₀ with h' | ⟨m', -, h'⟩ | ⟨h', -⟩
          · rw [h₀] at h'; cases h'
          · rw [h₀] at h'; cases h'
          · unfold effOf
            rw [ite_eq_right h₁, ite_eq_right (fun h => by have := h₂.1 h; rw [h₀] at this; cases this), ite_eq_left h₀, h']
      · have h₁ : descModes S.flat (α i) (π k) ≠ [] := fun e => by
          obtain ⟨m, hm₀⟩ := List.exists_mem_of_ne_nil _ h₀
          have := back _ hm₀; rw [e] at this; cases this
        unfold effOf
        rw [ite_eq_right h₁, ite_eq_right h₀]
        simp only [h₂]
    simp only [hza, ya, hmem (j := i) hf, he]
  · have : z.active ≠ true := fun e => ya (hza.symm.trans e)
    simp [this, ya]

/-- What is exercised in the pattern is not a yielded role. -/
theorem Pat.exercised_own {p : Pat} {i : Nat} {m : Mode} (h : p.s.ExercisableAt i m) : ¬ p.Lent i := fun hl => by
  have hl := hl.2
  cases h with
  | base hy _ _ hh => rw [show p.A[i]? = some _ from hy] at hl; obtain ⟨-, n, hn, hne⟩ := hl; rw [hh] at hn; cases hn; exact hne rfl
  | held hy _ _ hh => rw [show p.A[i]? = some _ from hy] at hl; obtain ⟨-, n, hn, -⟩ := hl; rw [hh] at hn; cases hn

/-- The same for a role that is exercised. -/
theorem Fit.eff_own (h : Fit p α π S c) (hk : KInvCA S) {i k : Nat} {m : Mode} (hx : p.s.ExercisableAt i m) (hi : p.Inner i) (hq : k < p.P.length) : effective S.flat (α i) (π k) = effective p.s i k :=
  h.eff hk hi (fun hl => absurd hl (Pat.exercised_own hx)) hq

/-- **An inner role is exercised in the state if it is in the pattern** (S1 §43; B6.6.3), through the same holders. -/
theorem Fit.exercised (h : Fit p α π S c) (hk : KInvCA S) {i : Nat} {m : Mode} (hx : p.s.ExercisableAt i m) (hi : p.ext ≤ i) (hin : ∀ b, p.s.ExercisableAt b m → p.ext ≤ b) : (S.view c).ExercisableAt (α i) m := by
  induction hx with
  | @base a m y hy ya hm hh =>
    obtain ⟨z, hz, hza, hr⟩ := h.row a y hi hy
    obtain ⟨h₁, -, -, h₂, -⟩ := hr ya
    rw [hh] at h₂
    exact .base hz (hza.trans ya) (h₁ ▸ hm) h₂
  | @held a q b m y hy ya hm hh hb hall ih =>
    obtain ⟨z, hz, hza, hr⟩ := h.row a y hi hy
    obtain ⟨h₁, -, -, h₂, -⟩ := hr ya
    rw [hh] at h₂
    have hbi := hin b hb
    have hbl : b < p.A.length := by cases hb <;> exact lt_of_getElem? ‹_›
    refine .held hz (hza.trans ya) (h₁ ▸ hm) h₂ (ih hbi hin) fun l hl => ?_
    obtain ⟨k, hk', rfl⟩ := (h.region hk (h.holders a q y hi hy hh)).1 hl
    rw [show effective (S.view c) (α b) (π k) = _ from h.eff_own hk hb ⟨hbi, hbl⟩ (region_lt hk')]
    exact hall k hk'

/-- The right on a role (S1 §43), with the authority that gives it. -/
theorem Fit.grounds (h : Fit p α π S c) (hk : KInvCA S) {m : Mode} (hin : ∀ b, p.s.ExercisableAt b m → p.ext ≤ b) {q g : Nat} (hq : q < p.P.length) (hg : Grounds p.s m q g) : Grounds (S.view c) m (π q) (α g) := by
  obtain ⟨h₁, h₂, h₃⟩ := hg
  have hgi := hin g h₂
  have hgl : g < p.A.length := List.mem_range.1 h₁
  refine ⟨List.mem_range.2 (h.lenA g hgl), h.exercised hk h₂ hgi hin, fun l hl => ?_⟩
  obtain ⟨k, hk', rfl⟩ := (h.region hk hq).1 hl
  rw [show effective (S.view c) (α g) (π k) = _ from h.eff_own hk h₂ ⟨hgi, hgl⟩ (region_lt hk')]
  exact h₃ k hk'

theorem Fit.right (h : Fit p α π S c) (hk : KInvCA S) {m : Mode} (hin : ∀ b, p.s.ExercisableAt b m → p.ext ≤ b) {q : Nat} (hq : q < p.P.length) (hr : HasRight p.s m q) : HasRight (S.view c) m (π q) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := hr
  obtain ⟨h₁, h₂, h₃⟩ := h.grounds hk hin hq ⟨h₁, h₂, h₃⟩
  exact ⟨_, h₁, h₂, h₃⟩

/-! ## The correspondence of two roles (S1 §63.2) -/

theorem mem_kids' {P : List Place} {x r : Nat} : r ∈ Access.kids P x ↔ parentOf P r = some x := by
  unfold Access.kids
  rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨parent_in h, h⟩⟩

/-- The parts of a role are, in this order, those of the pattern. -/
theorem Sites.kids_eq {P Q : List Place} (h : Sites P π Q) (ho : ∀ q r t, parentOf P q = some t → parentOf P r = some t → q < r → π q < π r) {q : Nat} (hq : q < P.length) : Access.kids Q (π q) = (Access.kids P q).map π := by
  have sorted : ∀ (P : List Place) (x : Nat), (Access.kids P x).Pairwise (· < ·) := fun P x => List.pairwise_lt_range.sublist List.filter_sublist
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun a b _ _ h₁ h₂ => absurd h₁ (Nat.lt_asymm h₂)) (sorted _ _) ?_ ?_
  · refine List.pairwise_map.2 ((sorted P q).imp_of_mem fun ha hb hlt => ?_)
    exact ho _ _ q (mem_kids'.1 ha) (mem_kids'.1 hb) hlt
  · refine (List.perm_ext_iff_of_nodup ((sorted _ _).imp Nat.ne_of_lt) ?_).2 fun r => ?_
    · refine List.pairwise_map.2 (((sorted P q).imp Nat.ne_of_lt).imp_of_mem fun ha hb hne e => hne ?_)
      exact h.inj _ (parent_in (mem_kids'.1 ha)) _ (parent_in (mem_kids'.1 hb)) e
    · rw [mem_kids', List.mem_map]
      constructor
      · intro hp
        obtain ⟨k, hk, rfl⟩ := h.kids r q hq hp
        exact ⟨k, mem_kids'.2 ((h.parent_iff hk hq).1 hp), rfl⟩
      · rintro ⟨k, hk, rfl⟩
        have := mem_kids'.1 hk
        exact h.parent k (parent_in this) q this

theorem posIn_map {f : Nat → Nat} {r : Nat} : ∀ {l : List Nat}, (∀ x ∈ l, f x = f r → x = r) → posIn (f r) (l.map f) = posIn r l
  | [], _ => rfl
  | a :: l, h => by
    show (if f a = f r then 0 else posIn (f r) (l.map f) + 1) = if a = r then 0 else posIn r l + 1
    by_cases e : a = r
    · subst e; simp
    · have : f a ≠ f r := fun e' => e (h a (.head _) e')
      simp [e, this, posIn_map fun x hx => h x (.tail _ hx)]

theorem corrF_fuel {P : List Place} {a b : Nat} (hd : ∀ q r, parentOf P q = some r → r < q) : ∀ n m r, r ≤ n → r ≤ m → corrF P a b n r = corrF P a b m r
  | 0, m, r, h, _ => by
    obtain rfl : r = 0 := by omega
    cases m with
    | zero => rfl
    | succ m =>
      show (if 0 = a then some b else none) = if 0 = a then some b else _
      split
      · rfl
      · cases hp : parentOf P 0 with
        | none => rfl
        | some x => exact absurd (hd 0 x hp) (Nat.not_lt_zero _)
  | n + 1, 0, r, _, h => by
    obtain rfl : r = 0 := by omega
    show (if 0 = a then some b else _) = if 0 = a then some b else none
    split
    · rfl
    · cases hp : parentOf P 0 with
      | none => rfl
      | some x => exact absurd (hd 0 x hp) (Nat.not_lt_zero _)
  | n + 1, m + 1, r, h₁, h₂ => by
    show (if r = a then some b else _) = if r = a then some b else _
    split
    · rfl
    · cases hp : parentOf P r with
      | none => rfl
      | some x =>
        have := hd r x hp
        simp only [this, ite_true]
        rw [corrF_fuel hd n m x (by omega) (by omega)]

theorem corr_step {P : List Place} {a b r t : Nat} (hd : ∀ q r, parentOf P q = some r → r < q) (hr : r ≠ a) (hp : parentOf P r = some t) :
    corr P a b r = (corr P a b t).bind fun t' => (Access.kids P t')[posIn r (Access.kids P t)]? := by
  have ht := hd r t hp
  obtain ⟨n, rfl⟩ : ∃ n, r = n + 1 := ⟨r - 1, by omega⟩
  show corrF P a b (n + 1) (n + 1) = _
  show (if n + 1 = a then some b else _) = _
  rw [ite_eq_right hr, hp]
  simp only [ht, ite_true]
  rw [corrF_fuel hd n t t (by omega) (Nat.le_refl _)]; rfl

theorem corr_self' {P : List Place} {a b : Nat} : corr P a b a = some b := by
  unfold corr; cases a <;> simp [corrF]

theorem corr_none {P : List Place} {a b r : Nat} (hr : r ≠ a) (hp : parentOf P r = none) : corr P a b r = none := by
  unfold corr; cases r <;> simp [corrF, hr, hp]

/-- What is not a part of `a` has no correspondent. -/
theorem corr_apart {P : List Place} {a b : Nat} (hd : ∀ q r, parentOf P q = some r → r < q) : ∀ n r, r < n → r ≠ a → a ∉ chain (parentOf P) r → Access.corr P a b r = none
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, r, hn, hr, hm => by
    cases hp : parentOf P r with
    | none => exact corr_none hr hp
    | some t =>
      have ht := hd r t hp
      rw [chain_cons hp ht, List.mem_cons, not_or] at hm
      rw [corr_step hd hr hp, corr_apart hd n t (by omega) (Ne.symm hm.1) hm.2]; rfl

/-- The correspondent of a part is a role, when the parts have one in the pattern. -/
theorem Sites.corr {P Q : List Place} (h : Sites P π Q) (hd' : ∀ q r, parentOf Q q = some r → r < q) (ho : ∀ q r t, parentOf P q = some t → parentOf P r = some t → q < r → π q < π r) {a b : Nat} (ha : a < P.length) (hb : b < P.length) : ∀ n r, r < n → r < P.length → Access.corr Q (π a) (π b) (π r) = (Access.corr P a b r).map π ∧ ∀ x, Access.corr P a b r = some x → x < P.length
  | 0, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, r, hn, hr => by
    by_cases e : r = a
    · subst e; rw [corr_self', corr_self']; exact ⟨rfl, fun x hx => by cases hx; exact hb⟩
    · have e' : π r ≠ π a := fun h' => e (h.inj r hr a ha h')
      cases hp : parentOf P r with
      | none => rw [corr_none e hp, corr_apart hd' _ _ (Nat.lt_succ_self _) e' (fun hm => by rw [h.parents hd' _ r (Nat.lt_succ_self _) hr a ha, chain_none hp] at hm; cases hm)]; exact ⟨rfl, nofun⟩
      | some t =>
        have ht := h.down r t hp
        have htl : t < P.length := Nat.lt_trans ht hr
        rw [corr_step h.down e hp, corr_step (hd') e' (h.parent r hr t hp)]
        obtain ⟨h₁, h₂⟩ := h.corr hd' ho ha hb n t (by omega) htl
        rw [h₁]
        cases hc : Access.corr P a b t with
        | none => exact ⟨rfl, nofun⟩
        | some t' =>
          have ht' := h₂ t' hc
          simp only [Option.map_some, Option.bind_some]
          rw [h.kids_eq ho ht', h.kids_eq ho htl, posIn_map fun x hx e => h.inj x (parent_in (mem_kids'.1 hx)) r hr e, List.getElem?_map]
          exact ⟨rfl, fun x hx => parent_in (mem_kids'.1 (List.mem_of_getElem? hx))⟩

/-- Two roles have the same ordered shape in the state if they have it in the pattern (S1 §63.2). -/
theorem Sites.sameShape {P Q : List Place} (h : Sites P π Q) (hd' : ∀ q r, parentOf Q q = some r → r < q) (ho : ∀ q r t, parentOf P q = some t → parentOf P r = some t → q < r → π q < π r) {a b : Nat} (ha : a < P.length) (hb : b < P.length) (hs : SameShape P a b) : SameShape Q (π a) (π b) := by
  obtain ⟨h₁, h₂⟩ := hs
  constructor
  · intro r _ hr
    obtain ⟨k, rfl, hp⟩ := (h.part hd' ha).1 hr
    have := h₁ k (List.mem_range.2 hp.1) hp
    obtain ⟨hc, hl⟩ := h.corr hd' ho ha hb _ k (Nat.lt_succ_self _) hp.1
    rw [hc]
    cases hx : Access.corr P a b k with
    | none => rw [hx] at this; exact this.elim
    | some x =>
      rw [hx] at this
      show (Access.kids Q (π x)).length = (Access.kids Q (π k)).length
      rw [h.kids_eq ho (hl x hx), h.kids_eq ho hp.1, List.length_map, List.length_map]; exact this
  · intro z _ hz
    obtain ⟨k, rfl, hp⟩ := (h.part hd' hb).1 hz
    obtain ⟨r, hr, h₃, h₄⟩ := h₂ k (List.mem_range.2 hp.1) hp
    exact ⟨π r, List.mem_range.2 (h.len r h₃.1), (h.part hd' ha).2 ⟨r, rfl, h₃⟩, by rw [(h.corr hd' ho ha hb _ r (Nat.lt_succ_self _) h₃.1).1, h₄]; rfl⟩

/-- The parts of a role are, in this order, those of the pattern. -/
theorem Fit.kids_eq (h : Fit p α π S c) {q : Nat} (hq : q < p.P.length) : Access.kids S.P (π q) = (Access.kids p.P q).map π := h.sites.kids_eq h.order hq

/-- The correspondent of a part is a role, when the parts have one in the pattern. -/
theorem Fit.corr (h : Fit p α π S c) (hk : KInvCA S) {a b : Nat} (ha : a < p.P.length) (hb : b < p.P.length) (n r : Nat) : r < n → r < p.P.length → Access.corr S.P (π a) (π b) (π r) = (Access.corr p.P a b r).map π ∧ ∀ x, Access.corr p.P a b r = some x → x < p.P.length :=
  h.sites.corr (parents_before hk.1.1.2) h.order ha hb n r

/-- Two roles have the same ordered shape in the state if they have it in the pattern (S1 §63.2). -/
theorem Fit.sameShape (h : Fit p α π S c) (hk : KInvCA S) {a b : Nat} (ha : a < p.P.length) (hb : b < p.P.length) (hs : SameShape p.P a b) : SameShape S.P (π a) (π b) := h.sites.sameShape (parents_before hk.1.1.2) h.order ha hb hs

/-- What a role owns, transitively and usable, is a role (S1 §40). -/
theorem Fit.ownedIn (h : Fit p α π S c) (hk : KInvCA S) {a : Nat} (ha : a < p.P.length) {r : Nat} (hu : S.flat.Usable r) (ho : OwnedIn S.P (π a) r) : ∃ k, k < p.P.length ∧ r = π k ∧ OwnedIn p.P a k := by
  induction hu with
  | @frame r n z hz _ hzo _ =>
    cases ho with
    | direct h₁ h₂ | step h₁ h₂ => cases (show S.P[r]? = some z from hz).symm.trans h₁; rw [hzo] at h₂; cases h₂
  | @place r o z hz hd hzo hu' ih =>
    -- the owner is a role
    have own : ∃ k, k < p.P.length ∧ o = π k ∧ (partOf p.P k a ∨ OwnedIn p.P a k) := by
      cases ho with
      | direct h₁ h₂ h₃ =>
        cases (show S.P[r]? = some z from hz).symm.trans h₁; rw [hzo] at h₂; cases h₂
        obtain ⟨k, rfl, hp⟩ := (h.part hk ha).1 h₃
        exact ⟨k, hp.1, rfl, .inl hp⟩
      | step h₁ h₂ h₃ =>
        cases (show S.P[r]? = some z from hz).symm.trans h₁; rw [hzo] at h₂; cases h₂
        obtain ⟨k, hk', e, hp⟩ := ih h₃
        exact ⟨k, hk', e, .inr hp⟩
    obtain ⟨k, hk', rfl, hp⟩ := own
    -- and so is the owned place
    by_cases hr : ∃ q < p.P.length, r = π q
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨z', hz', -, hi, -, hx⟩ := h.spot q _ (List.getElem?_eq_getElem hq)
      cases (show S.P[π q]? = some z from hz).symm.trans hz'
      refine ⟨q, hq, rfl, ?_⟩
      cases ho' : (p.P[q]).owner with
      | frame n =>
        rw [ho', hzo] at hi
        unfold Image at hi
        by_cases hn : n = 1
        · simp [hn] at hi
        · exact absurd hzo ((hx ⟨n, ho', hn⟩).2.2 k hk')
      | place o' =>
        rw [ho', hzo] at hi
        have e : π k = π o' := by simpa [Image] using hi
        have := h.injP k hk' o' (h.owners q o' _ (List.getElem?_eq_getElem hq) ho') e
        subst this
        exact hp.elim (.direct (List.getElem?_eq_getElem hq) ho') (.step (List.getElem?_eq_getElem hq) ho')
    · exact absurd hzo ((h.apart r z hz fun q hq e => hr ⟨q, hq, e⟩).2.1 k hk')

end

end Ern.Corpus.ControlFlow.Roles
