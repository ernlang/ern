import Ern.Corpus.ControlFlowImages

/-!
# Control flow corpus: the execution of an operation on roles (test module)

`next` gives what a request on roles makes of the pattern, of the codes of the contents and of the local result, if its finite conditions hold. `next_sound`: in every state that contains the pattern, the image of the request is legal, and its success leaves a state that contains the pattern so obtained, with these contents; the rest is
the same.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- What is known of the interpretation of the roles in one case of a contract: the sums of codes, and the places that follow one another (B1.4.6, projection). -/
structure Known where
  sums : List (Nat × Nat × Nat) := []
  near : List (Nat × Nat) := []
  own : Nat := 0
  /-- The places of the frame of the caller, to which an O4 can go. -/
  out : List Nat := []
  /-- The patterns can say what the suspended frame holds and owns (`Pat.nest`). -/
  sub : Bool := false

/-- The part at the distance `i` of the role `q` is the role `q + i`. -/
def Known.next (K : Known) (q i : Nat) : Bool := decide (K.own ≤ q) || K.near.contains (q, i)

/-- The interpretation has these properties. -/
structure Knows (K : Known) (π ν : Nat → Nat) : Prop where
  reads : Reads ν
  sums : ∀ t ∈ K.sums, ν t.2.2 = ν t.1 + ν t.2.1 ∧ ν t.2.2 < 49
  near : ∀ q i, K.next q i = true → π (q + i) = π q + i

/-- What a request makes of the pattern: the pattern and the contents after it, the local result, and the leaves whose contents change. -/
structure Move where
  p : Pat
  V : List (Option Nat)
  v : Option LVal := none
  ch : List Nat := []

/-- The local operations on codes (B1.4.6). -/
def pureOn (K : Known) : WOp → List LVal → Option LVal
  | .plus, [.data [x], .data [y]] => (K.sums.find? fun t => decide (t.1 = x ∧ t.2.1 = y)).map fun t => .data [t.2.2]
  | .isZero, [.data [x]] => if x < 50 then some (.data [if x = 0 then 1 else 0]) else none
  | .below n, [.data [x]] => if x < 50 then some (.data [if x < n then 1 else 0]) else none
  | .field i, [.desig a q] => if K.next q i then some (.desig a (q + i)) else none
  | .at n, [.desig a q, .data [i]] => if i < n ∧ i < 50 ∧ K.next q (1 + i) then some (.desig a (q + 1 + i)) else none
  | .slot n k, [.desig a q, .data [i]] => if i < n ∧ i < 50 ∧ K.next q (1 + i * k) then some (.desig a (q + (1 + i * k))) else none
  | _, _ => none

/-- The contents after an O4 (S1 §63.2). -/
def shiftV (p : Pat) (V : List (Option Nat)) (a b : Nat) : List (Option Nat) := (List.range p.P.length).map fun k =>
  if k ∈ footprint p.P a then none else match (footprint p.P a).find? fun t => decide (corr p.P a b t = some k) with
    | some t => V.getD t none
    | none => V.getD k none

/-- The parts of the place `a` own no storage. -/
def Pat.bare (p : Pat) (a : Nat) : Prop := ∀ q < p.P.length, ∀ r ∈ p.P[q]?, ¬ heldIn p.P a r.owner

instance (p : Pat) (a : Nat) : Decidable (p.bare a) := by unfold Pat.bare; infer_instance

/-- The chain of the role goes through an external one: its root is not of the callee. No other context has a frame. -/
def Pat.rooted (p : Pat) (k : Nat) : Prop := p.solo = true ∧ (∀ u < p.ext, p.s.org u = none) ∧ ∃ t ∈ k :: p.s.ancs k, t < p.ext

instance (p : Pat) (k : Nat) : Decidable (p.rooted k) := by unfold Pat.rooted; infer_instance

/-- The same where the external authorities are roots that the suspended frame holds: other contexts can have frames. -/
def Pat.based (p : Pat) (k : Nat) : Prop := p.nest = true ∧ (∀ u < p.ext, p.s.org u = none) ∧ ∃ t ∈ k :: p.s.ancs k, t < p.ext

instance (p : Pat) (k : Nat) : Decidable (p.based k) := by unfold Pat.based; infer_instance

section
variable {P Q : List Place} {π : Nat → Nat} {s : UnitShape}

/-! ## The shapes -/

theorem laid_parent_old {q : Nat} (hq : q < P.length) : parentOf (s.laid P) q = parentOf P q := by
  unfold parentOf UnitShape.laid
  rw [List.getElem?_append_left (by simpa using hq), List.getElem?_map]
  cases P[q]? <;> rfl

theorem laid_parent {q : Nat} : parentOf (s.laid P) q = parentOf (grafts P (.frame 0) s) q := by
  rcases old_or_new P.length q with h | ⟨i, rfl⟩
  · rw [laid_parent_old h, grafts_parent_old h]
  · rw [grafts_parent_new]
    unfold parentOf UnitShape.laid UnitShape.at UnitShape.up
    rw [List.getElem?_append_right (by simp), List.length_map, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_map]
    cases s[i]? <;> rfl

theorem oneRoot_upward (hs : s.OneRoot) : Upward s := fun i hi j hj => by
  have := hs.2 i (List.mem_range.2 hi)
  unfold UnitShape.up at hj
  rw [Option.mem_def.1 hj] at this; exact this

theorem Sites.laid (h : Sites P π Q) (hb : ∀ q r, parentOf Q q = some r → r < q) (hs : s.OneRoot) : Sites (s.laid P) (onto π P.length Q.length) (s.laid Q) := by
  have := h.extend hb (.frame 0) (.frame 0) (oneRoot_upward hs)
  have l₁ : (s.laid P).length = (grafts P (.frame 0) s).length := by rw [laid_len, grafts_len]
  have l₂ : (s.laid Q).length = (grafts Q (.frame 0) s).length := by rw [laid_len, grafts_len]
  exact ⟨fun q hq => by rw [l₂]; exact this.len q (l₁ ▸ hq), fun q hq r hr => this.inj q (l₁ ▸ hq) r (l₁ ▸ hr), fun q r e => this.down q r (laid_parent.symm.trans e), fun q hq t hp => laid_parent.trans (this.parent q (l₁ ▸ hq) t (laid_parent.symm.trans hp)),
    fun q hq hp k hk e => this.roots q (l₁ ▸ hq) (laid_parent.symm.trans hp) k (l₁ ▸ hk) (laid_parent.symm.trans e),
    fun r q hq e => by rw [l₁] at hq ⊢; exact this.kids r q hq (laid_parent.symm.trans e)⟩

theorem laid_order (h : Sites P π Q) (ho : ∀ q r t, parentOf P q = some t → parentOf P r = some t → q < r → π q < π r) : ∀ q r t, parentOf (s.laid P) q = some t → parentOf (s.laid P) r = some t → q < r →
    onto π P.length Q.length q < onto π P.length Q.length r := fun q r t e e' hqr => by
  rcases old_or_new P.length r with hr | ⟨j, rfl⟩
  · have hq : q < P.length := Nat.lt_trans hqr hr
    rw [laid_parent_old hq] at e; rw [laid_parent_old hr] at e'
    rw [onto_old hq, onto_old hr]; exact ho q r t e e' hqr
  · rw [onto_new]
    rcases old_or_new P.length q with hq | ⟨i, rfl⟩
    · rw [onto_old hq]; have := h.len q hq; omega
    · rw [onto_new]; omega

/-- A role has the shape that its place has in the pattern. -/
theorem Sites.hasShape (h : Sites P π Q) (hb : ∀ q r, parentOf Q q = some r → r < q) (ho : ∀ q r t, parentOf P q = some t → parentOf P r = some t → q < r → π q < π r) {q : Nat} (hq : q < P.length) (hs : HasShape P q s) : HasShape Q (π q) s := by
  refine ⟨hs.1, ?_⟩
  have hpos : 0 < s.length := List.length_pos_iff.2 hs.1.1
  have := (h.laid hb hs.1).sameShape (laid_down hs.1 hb) (laid_order h ho) (a := q) (b := P.length) (by rw [laid_len]; omega) (by rw [laid_len]; omega) hs.2
  rw [onto_old hq, show onto π P.length Q.length P.length = Q.length from onto_new (i := 0)] at this
  exact this

end

/-- The role `x` is on the place `q`, which has the shape `s`: what a pointer field of this shape designates (B6.3.5). -/
def Pat.aims (p : Pat) (x q : Nat) (s : UnitShape) : Prop := p.Inner x ∧ q < p.P.length ∧ (match p.A[x]? with
  | some y => y.active = true ∧ ∀ l < p.P.length, l ∈ y.footprint ↔ l ∈ footprint p.P q
  | none => False) ∧ HasShape p.P q s

instance (p : Pat) (x q : Nat) (s : UnitShape) : Decidable (p.aims x q s) := by
  unfold Pat.aims
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ _))
  split <;> infer_instance

/-- The place that the authority of a role designates is that of the pattern (B6.3.4–5). -/
theorem Here.aimed {p : Pat} {α π : Nat → Nat} {st : Shared} {c : Nat} (h : Here p α π st c) {x q : Nat} {s : UnitShape} (hp : p.aims x q s) : ControlFlow.pointee st.S s (α x) = some (π q) := by
  obtain ⟨hx, hq, hm, hsh⟩ := hp
  have hf := h.fit
  obtain ⟨y, hy⟩ : ∃ y, p.A[x]? = some y := ⟨_, List.getElem?_eq_getElem hx.2⟩
  rw [hy] at hm
  obtain ⟨ya, hm⟩ := hm
  obtain ⟨z, hz, hza, hr⟩ := hf.row x y hx.1 hy
  obtain ⟨-, -, -, -, -, h₆⟩ := hr ya
  refine (pointee_iff h.kernel.1.1.2 hz).2 ⟨hf.lenP q hq, fun l => ?_, hf.sites.hasShape (parents_before h.kernel.1.1.2) hf.order hq hsh⟩
  refine (h₆ l).trans (Iff.trans ?_ (hf.region h.kernel hq).symm)
  constructor
  · rintro ⟨k, h₁, h₂, rfl⟩; exact ⟨k, (hm k h₂).1 h₁, rfl⟩
  · rintro ⟨k, h₁, rfl⟩; exact ⟨k, (hm k (region_lt h₁)).2 h₁, region_lt h₁, rfl⟩

/-- **A request on roles.** -/
def next (K : Known) (p : Pat) (V : List (Option Nat)) : Demand Θf → Option Move
  | .pure f vs => (pureOn K f vs).bind fun v => if Projects p.P vs v ∧ ∀ u ∈ vs.flatMap LVal.designs, u.2 < p.P.length then some ⟨p, V, some v, []⟩ else none
  | .readV i q => if p.reads i q then (V.getD q none).map fun v => ⟨p, V, some (.data [v]), []⟩ else none
  | .follow i q s => if p.reads i q then
      ((List.range p.A.length).find? fun x => decide ((p.A[x]?).map (fun y => (y.origin.isSome, y.holder)) = some (true, .place q) ∧ p.s.Active x)).bind fun x =>
        ((List.range p.P.length).find? fun t => decide (p.aims x t s)).map fun t => ⟨p, V, some (.desig x t), []⟩ else none
  | .write i q [v] => if p.writes i q ∧ V.length = p.P.length then some ⟨p.filled q, V.set q (some v), none, [q]⟩ else none
  | .derive i q m => if p.derives i q m then some ⟨p.derive i q m, V, some (.desig p.A.length q), []⟩ else none
  | .release i => if p.releases i then some ⟨p.release i, V, none, []⟩ else none
  | .install x i q => if p.stores x i q ∧ V.length = p.P.length ∧ (p.solo = true ∨ K.sub = true ∧ p.based x) then some ⟨p.stow x q, V.set q none, none, [q]⟩ else none
  | .transfer i a j b => if p.shifts i a j b ∧ ((p.s.pframe b = some 1 ∧ (p.solo = true ∨ p.s.pframe a = some 1) ∨ b ∈ K.out ∧ ∀ k < p.A.length, p.bears a k → p.rooted k) ∨ K.sub = true ∧ ∀ k < p.A.length, p.bears a k → p.based k) ∧ p.bare a ∧ ∀ k ∈ footprint p.P b, ∃ t ∈ footprint p.P a, corr p.P a b t = some k then some ⟨p.shift a b, shiftV p V a b, none, footprint p.P a ++ footprint p.P b⟩ else none
  | _ => none

section
variable {K : Known} {p : Pat} {V : List (Option Nat)} {α π ν : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-- The contents after a change of one leaf. -/
theorem Contents.set (h : Contents p π ν V st) (hf : ∀ k < p.P.length, ∀ t < p.P.length, π k = π t → k = t) {q : Nat} (hq : q < p.P.length) (hl : V.length = p.P.length) {x : Option Nat} (hx : match x with
    | some v => st'.V (π q) = some (ν v)
    | none => st'.V (π q) ≠ some 49) (hs : ∀ l, l ≠ π q → st'.V l = st.V l) {p' : Pat} (hP : p'.P = p.P) : Contents p' π ν (V.set q x) st' := fun k hk hlf => by
  rw [hP] at hk hlf
  by_cases e : k = q
  · subst e
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_self (by omega)]; exact hx
  · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e), ← List.getD_eq_getElem?_getD, hs _ fun e' => e (hf k hk q hq e')]
    exact h k hk hlf

theorem Contents.same (h : Contents p π ν V st) (hV : st'.V = st.V) {p' : Pat} (hP : p'.P = p.P) : Contents p' π ν V st' := fun k hk hlf => by
  rw [hP] at hk hlf; rw [hV]; exact h k hk hlf

theorem pureOn_sound (hK : Knows K π ν) {f : WOp} {vs : List LVal} {v : LVal} (h : pureOn K f vs = some v) : wPureDom f (vs.map (LVal.on ⟨α, π, ν⟩)) ∧ wLocalOK (Θf.pureTy f) (wPureFn f (vs.map (LVal.on ⟨α, π, ν⟩))) ∧ wPureFn f (vs.map (LVal.on ⟨α, π, ν⟩)) = v.on ⟨α, π, ν⟩ := by
  unfold pureOn at h
  split at h
  · rename_i x y
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 h
    have hm := List.mem_of_find?_eq_some ht
    have he : t.1 = x ∧ t.2.1 = y := by simpa using List.find?_some ht
    obtain ⟨h₁, h₂⟩ := hK.sums t hm
    refine ⟨trivial, rfl, ?_⟩
    show LVal.data [(ν x + ν y) % 100] = .data [ν t.2.2]
    rw [← he.1, ← he.2, ← h₁, Nat.mod_eq_of_lt (by omega)]
  · split at h
    · rename_i x hx
      cases h
      refine ⟨trivial, rfl, ?_⟩
      show LVal.data [if ν x = 0 then 1 else 0] = .data [ν (if x = 0 then 1 else 0)]
      rw [hK.reads.lit hx]; split <;> rw [hK.reads.lit (by decide)]
    · cases h
  · split at h
    · rename_i n x hx
      cases h
      refine ⟨trivial, rfl, ?_⟩
      show LVal.data [if ν x < n then 1 else 0] = .data [ν (if x < n then 1 else 0)]
      rw [hK.reads.lit hx]; split <;> rw [hK.reads.lit (by decide)]
    · cases h
  · split at h
    · rename_i i a q hq
      cases h
      exact ⟨trivial, trivial, by show LVal.desig (α a) (π q + i) = .desig (α a) (π (q + i)); rw [hK.near q i hq]⟩
    · cases h
  · split at h
    · rename_i n a q i hq
      cases h
      refine ⟨by show ν i < n; rw [hK.reads.lit hq.2.1]; exact hq.1, trivial, ?_⟩
      show LVal.desig (α a) (π q + 1 + ν i) = .desig (α a) (π (q + 1 + i))
      rw [hK.reads.lit hq.2.1, Nat.add_assoc, Nat.add_assoc q, hK.near q (1 + i) hq.2.2]
    · cases h
  · split at h
    · rename_i n k a q i hq
      cases h
      refine ⟨by show ν i < n; rw [hK.reads.lit hq.2.1]; exact hq.1, trivial, ?_⟩
      show LVal.desig (α a) (π q + (1 + ν i * k)) = .desig (α a) (π (q + (1 + i * k)))
      rw [hK.reads.lit hq.2.1, hK.near q (1 + i * k) hq.2.2]
    · cases h
  · cases h

/-- A projection in the pattern is one in the state (B1.4.2–5). -/
theorem projects_on (h : Fit p α π S c) (hk : KInvCA S) {vs : List LVal} {v : LVal} (hv : Projects p.P vs v) (hl : ∀ u ∈ vs.flatMap LVal.designs, u.2 < p.P.length) : Projects S.P (vs.map (LVal.on ⟨α, π, ν⟩)) (v.on ⟨α, π, ν⟩) := by
  have key : ∀ w : LVal, (w.on ⟨α, π, ν⟩).designs = w.designs.map fun t => (α t.1, π t.2) := fun w => by cases w <;> rfl
  intro t' ht'
  rw [key] at ht'
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
  obtain ⟨u, hu, e, hp⟩ := hv t ht
  obtain ⟨w, hw, hu'⟩ := List.mem_flatMap.1 hu
  exact ⟨(α u.1, π u.2), List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hw, by rw [key]; exact List.mem_map_of_mem hu'⟩, congrArg α e, (h.part hk (hl u hu)).2 ⟨_, rfl, hp⟩⟩

/-- What an operation leaves of what is around the pattern. -/
def Around (p : Pat) (α π : Nat → Nat) (st : Shared) (p' : Pat) (α' : Nat → Nat) (st' : Shared) (c : Nat) : Prop := ∀ {q : Pat} {α₀ π₀ : Nat → Nat} {st₀ : Shared}, Within q α₀ π₀ c st₀ p α π st → Within q α₀ π₀ c st₀ p' α' π st'

/-- The request creates an authority, which has the greatest identity after it. -/
def _root_.Ern.ControlFlow.Demand.grows : Demand Θf → Bool
  | .derive _ _ _ => true
  | _ => false

/-- **The request on roles is executed in every state that contains the pattern.** -/
theorem next_sound (h : Here p α π st c) (hV : Contents p π ν V st) (hK : Knows K π ν) {d : Demand Θf} {R : Move} (hn : next K p V d = some R)
    (hout : ∀ b ∈ K.out, ∀ k < p.A.length, p.rooted k → st.S.flat.Active (α k) → EffAnchorOKC st.S (α k) (st.S.flat.pframe (π b)))
    (hsub : K.sub = true → ∀ b < p.P.length, ∀ k < p.A.length, p.based k → st.S.flat.Active (α k) → EffAnchorOKC st.S (α k) (st.S.flat.pframe (π b))) :
    Legal c (d.on ⟨α, π, ν⟩) st ∧ Covered Θf st.S (d.on ⟨α, π, ν⟩) ∧ ∀ m o w st', Adm m (d.on ⟨α, π, ν⟩) st o → Succ c (d.on ⟨α, π, ν⟩) st o w st' →
      ∃ α' : Nat → Nat, (∀ i < p.A.length, α' i = α i) ∧ p.A.length ≤ R.p.A.length ∧ w = (.normal, R.v.map (LVal.on ⟨α', π, ν⟩)) ∧ Here R.p α' π st' c ∧ Contents R.p π ν R.V st' ∧ (∀ k < p.P.length, k ∉ R.ch → st'.V (π k) = st.V (π k)) ∧ Around p α π st R.p α' st' c ∧
        if d.grows then α' p.A.length + 1 = st'.S.A.length else st'.S.A.length = st.S.A.length := by
  have hf := h.fit
  have hinj := hf.injP
  cases d with
  | derive i q m =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      cases hn
      obtain ⟨h₁, h₂⟩ := h.derive hp
      refine ⟨h₁, trivial, fun m' o w st' _ hs => ?_⟩
      obtain ⟨hw, hh, hv⟩ := h₂ o w st' hs
      refine ⟨_, fun i hi => grow_old hi, by simp [Pat.derive], hw, hh, hV.same hv rfl, fun _ _ _ => by rw [hv], fun hW => ?_, ?_⟩
      rotate_left
      · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        rw [ite_eq_left (show (Demand.derive i q m : Demand Θf).grows = true from rfl), grow_new, show st'.S = st.S.set (deriveEff (st.S.view c) (α i) (region st.S (π q)) m) from hS]
        show _ = (st.S.A ++ [_]).length; simp
      have hS : st'.S.A.length = st.S.A.length + 1 := by
        obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        rw [show st'.S = st.S.set (deriveEff (st.S.view c) (α i) (region st.S (π q)) m) from hS]
        show (st.S.A ++ [_]).length = _; simp
      have hP : st'.S.P = st.S.P := by
        obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        rw [show st'.S = st.S.set (deriveEff (st.S.view c) (α i) (region st.S (π q)) m) from hS]; rfl
      refine hW.op hs trivial (derive_spares hs) ⟨rfl, by simp [Pat.derive], rfl⟩ (by rw [hP]) ⟨fun i hi => grow_old hi, fun i h₁ h₂ => ?_⟩ fun b hb ⟨y, hy, _⟩ => ?_
      · have : i = p.A.length := by simp [Pat.derive] at h₁; omega
        rw [this, grow_new]; exact Nat.le_refl _
      · have := lt_of_getElem? (show st'.S.A[b]? = some y from hy)
        exact ⟨p.A.length, ⟨Nat.le_trans hp.1.1 (Nat.le_of_lt hp.1.2), by simp [Pat.derive]⟩, by rw [grow_new]; omega⟩
    · cases hn
  | release i =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      cases hn
      obtain ⟨h₁, h₂⟩ := h.release hp
      refine ⟨h₁, trivial, fun m' o w st' _ hs => ?_⟩
      obtain ⟨hw, hh, hv⟩ := h₂ o w st' hs
      have ha : p.s.Active i := by
        obtain ⟨hi, -, hm, -⟩ := hp
        obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
        rw [hy] at hm; exact ⟨y, hy, hm.1⟩
      have hr : (p.release i).ext = p.ext ∧ (p.release i).A.length = p.A.length ∧ (p.release i).P = p.P := by unfold Pat.release; split <;> simp
      have hS := h.release_spares hp.1 ha hs
      have hlen : st'.S.P.length = st.S.P.length ∧ st'.S.A.length = st.S.A.length := by
        obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        rw [show st'.S = st.S.set (releaseEff (st.S.view c) (α i)) from hS]
        constructor
        · show (releaseEff _ _).P.length = _; unfold releaseEff; split <;> rfl
        · show (releaseEff _ _).A.length = _; unfold releaseEff; split
          · simp; rfl
          · rfl
      exact ⟨α, fun _ _ => rfl, by rw [hr.2.1]; exact Nat.le_refl _, hw, hh, hV.same hv hr.2.2, fun _ _ _ => by rw [hv], fun hW => hW.op_same hs trivial hS ⟨hr.1, hr.2.1, by rw [hr.2.2]⟩ hlen.1 hlen.2, hlen.2⟩
    · cases hn
  | write i q vs =>
    match vs with
    | [] | _ :: _ :: _ => cases hn
    | [v] =>
      simp only [next] at hn
      split at hn
      · rename_i hp
        obtain ⟨hp, hl⟩ := hp
        cases hn
        obtain ⟨h₁, h₂⟩ := h.write hp (hK.reads.small v)
        refine ⟨h₁, trivial, fun m' o w st' _ hs => ?_⟩
        obtain ⟨hw, hh, hv, hv'⟩ := h₂ o w st' hs
        have hlen : st'.S.P.length = st.S.P.length ∧ st'.S.A.length = st.S.A.length := by
          obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
          rw [show st'.S = st.S.set (write3Eff (st.S.view c) (region st.S (π q))) from hS]; exact ⟨rfl, rfl⟩
        exact ⟨α, fun _ _ => rfl, Nat.le_refl _, hw, hh, hV.set hinj hp.2.1 hl hv hv' rfl, fun k hk hn => hv' _ fun e => hn (by rw [hinj k hk q hp.2.1 e]; exact .head _),
          fun hW => hW.op_same hs trivial (h.write_spares hp.2.1 hp.2.2.2.1 hs) ⟨rfl, rfl, rfl⟩ hlen.1 hlen.2, hlen.2⟩
      · cases hn
  | install x i q =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨hp, hl, hanc⟩ := hp
      cases hn
      obtain ⟨h₁, h₂⟩ := h.stow hp (hanc.imp id fun ⟨e, hb⟩ => by
        have hq := hp.2.2.2.1
        obtain ⟨y, hy⟩ : ∃ y, p.A[x]? = some y := ⟨_, List.getElem?_eq_getElem hp.1.2⟩
        have hya := hp.2.2.2.2.1
        rw [hy] at hya
        obtain ⟨z, hz, hza, -⟩ := hf.row x y hp.1.1 hy
        have := hsub e q hq x hp.1.2 hb ⟨z, hz, hza.trans hya.1⟩
        rwa [hf.frame (pframe_iff.1 hp.2.2.2.2.2.2.2.2.1)] at this)
      refine ⟨h₁, ordinaryF _, fun m' o w st' _ hs => ?_⟩
      obtain ⟨hw, hh, hv, hv'⟩ := h₂ o w st' hs
      have hq := hp.2.2.2.1
      have hr : (p.stow x q).ext = p.ext ∧ (p.stow x q).A.length = p.A.length ∧ (p.stow x q).P = p.P := by unfold Pat.stow; split <;> simp
      have hlen : st'.S.P.length = st.S.P.length ∧ st'.S.A.length = st.S.A.length := by
        obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        rw [show st'.S = st.S.set (storeEff (st.S.view c) (α x) (π q)) from hS]
        constructor
        · show (storeEff _ _ _).P.length = _; unfold storeEff; split <;> rfl
        · show (storeEff _ _ _).A.length = _; unfold storeEff; split
          · simp; rfl
          · rfl
      refine ⟨α, fun _ _ => rfl, by rw [hr.2.1]; exact Nat.le_refl _, hw, hh, hV.set hinj hq hl (x := none) ?_ hv' hr.2.2, fun k hk hn => hv' _ fun e => hn (by rw [hinj k hk q hq e]; exact .head _),
        fun hW => hW.op_same hs trivial (h.stow_spares hp.1 hq hs) ⟨hr.1, hr.2.1, by rw [hr.2.2]⟩ hlen.1 hlen.2, hlen.2⟩
      show st'.V (π q) ≠ some 49
      rw [hv]
      show some (50 + α x % 50) ≠ some 49
      intro e; have := Option.some.inj e; omega
    · cases hn
  | transfer i a j b =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨hp, hfr, hbare, honto⟩ := hp
      cases hn
      have hk := h.kernel
      have hact : ∀ k, p.bears a k → st.S.flat.Active (α k) := fun k hb => by
        obtain ⟨q, hq, hg, hb | ⟨hx, y, hy, ya, -⟩⟩ := hb
        · have hpq : partOf p.P q a := hg.resolve_right fun ho => by
            have : ∀ {u}, OwnedIn p.P a u → False := fun hu => by
              induction hu with
              | direct m₁ m₂ m₃ => exact hbare _ (lt_of_getElem? m₁) _ m₁ (by rw [m₂]; exact m₃)
              | step _ _ _ ih => exact ih
            exact this ho
          exact hk.1.2.1.1.2.2.1 _ (usable_of_partOf hk.1.1.2 _ _ _ (Nat.lt_succ_self _) ((hf.part hk hp.1.1).2 ⟨q, rfl, hpq⟩) (hf.usable h.live hp.1.2.2.1)) _ (((hf.deps q hq).1 _).2 ⟨k, hb, rfl⟩)
        · obtain ⟨z, h₁, h₂, -⟩ := hf.row k y hx hy
          exact ⟨z, h₁, h₂.trans ya⟩
      have hfar : (p.s.pframe b = some 1 ∧ (p.solo = true ∨ p.s.pframe a = some 1)) ∨ ∀ k < p.A.length, p.bears a k → EffAnchorOKC st.S (α k) (st.S.flat.pframe (π b)) := by
        rcases hfr with (hfr | ⟨e, hr⟩) | ⟨e, hr⟩
        · exact .inl hfr
        · exact .inr fun k hk' hb => hout b e k hk' (hr k hk' hb) (hact k hb)
        · exact .inr fun k hk' hb => hsub e b hp.1.2.1 k hk' (hr k hk' hb) (hact k hb)
      refine ⟨h.shift_legal hp hfar, fun l _ => ordinaryF l, fun m' o w st' _ hs => ?_⟩
      obtain ⟨hw, hh, hv₁, hv₂, hv₃⟩ := h.shift hp hs
      obtain ⟨⟨ha, hb, -, -⟩, -, hsh, -, -, -, hov, -⟩ := id hp
      obtain ⟨lp, la⟩ := shift_len (p := p) (a := a) (b := b)
      have hlen : st'.S.P.length = st.S.P.length ∧ st'.S.A.length = st.S.A.length := by
        obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        rw [show st'.S = st.S.set (transferEff (st.S.view c) (π a) (π b)) from hS]
        exact ⟨by show (st.S.P.map _).length = _; simp, by show (st.S.A.map _).length = _; simp⟩
      refine ⟨α, fun _ _ => rfl, by rw [la]; exact Nat.le_refl _, hw, hh, fun k hk' hlf => ?_, fun k hk' hn => ?_, fun hW => hW.op_same hs trivial (h.shift_spares hp hbare hs) ⟨rfl, la, lp⟩ hlen.1 hlen.2, hlen.2⟩
      · rw [lp] at hk'
        have hpar : ∀ r, parentOf (p.shift a b).P r = parentOf p.P r := fun r => by
          unfold parentOf
          rw [show (p.shift a b).P[r]? = _ from transfer_P_get p.s a b r]
          rw [show p.s.P[r]? = p.P[r]? from rfl]
          cases p.P[r]? with
          | none => rfl
          | some y => simp only [Option.map_some, Option.bind_some]; split <;> rfl
        have hlf : isLeaf p.P k := fun r hr e => hlf r (by rw [lp]; exact hr) ((hpar r).trans e)
        have hVk : (shiftV p V a b).getD k none = _ := getD_range hk'
        rw [hVk]
        by_cases hka : k ∈ footprint p.P a
        · rw [ite_eq_left hka, hv₂ k hka]; nofun
        · rw [ite_eq_right hka]
          cases hfd : (footprint p.P a).find? fun t => decide (corr p.P a b t = some k) with
          | some t =>
            have ht := List.mem_of_find?_eq_some hfd
            have hc : corr p.P a b t = some k := by simpa using List.find?_some hfd
            rw [hv₁ t ht k hc]; exact hV t (region_lt ht) (mem_footprint.1 ht).2.1
          | none =>
            have hkb : k ∉ footprint p.P b := fun hkb => by
              obtain ⟨t, ht, hc⟩ := honto k hkb
              have := List.find?_eq_none.1 hfd t ht
              simp [hc] at this
            rw [hv₃ _ (fun t ht e => hka (hinj k hk' t (region_lt ht) e ▸ ht)) fun t ht e => hkb (hinj k hk' t (region_lt ht) e ▸ ht)]
            exact hV k hk' hlf
      · refine hv₃ _ (fun t ht e => hn ?_) fun t ht e => hn ?_
        · rw [hinj k hk' t (region_lt ht) e]; exact List.mem_append_left _ ht
        · rw [hinj k hk' t (region_lt ht) e]; exact List.mem_append_right _ ht
    · cases hn
  | readV i q =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨v, hv, e⟩ := Option.map_eq_some_iff.1 hn
      cases e
      have hq := hp.2.1
      have hc := hV q hq (leaf_of hp.2.2.2.1)
      rw [hv] at hc
      have hc : st.V (π q) = some (ν v) := hc
      obtain ⟨h₁, h₂⟩ := h.read hp hc (hK.reads.small v)
      refine ⟨h₁, trivial, fun m' o w st' ho hs => ?_⟩
      obtain ⟨hw, hh, rfl⟩ := h₂ m' o w st' ho hs
      exact ⟨α, fun _ _ => rfl, Nat.le_refl _, hw, h, hV, fun _ _ _ => rfl, fun hW => hW, rfl⟩
    · cases hn
  | follow i q s =>
    simp only [next] at hn
    split at hn
    · rename_i hp
      obtain ⟨x, hx, hn⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨t, ht, e⟩ := Option.map_eq_some_iff.1 hn
      cases e
      have hx' : ((p.A[x]?).map (fun y => (y.origin.isSome, y.holder)) = some (true, .place q)) ∧ p.s.Active x := by simpa using List.find?_some hx
      have ht' : p.aims x t s := by simpa using List.find?_some ht
      obtain ⟨h₁, h₂⟩ := h.follow (s := s) hp ht'.1 (fun y hy => (by have h := ht'.2.2.1; rw [Option.mem_def.1 hy] at h; exact h.1 : y.active = true)) (h.aimed ht') hx'.1
      refine ⟨h₁, trivial, fun m' o w st' ho hs => ?_⟩
      obtain ⟨hw, hh, rfl⟩ := h₂ m' o w st' ho hs
      exact ⟨α, fun _ _ => rfl, Nat.le_refl _, hw, h, hV, fun _ _ _ => rfl, fun hW => hW, rfl⟩
    · cases hn
  | pure f vs =>
    obtain ⟨v, hv, e⟩ := Option.bind_eq_some_iff.1 (show (pureOn K f vs).bind _ = _ from hn)
    split at e <;> cases e
    rename_i hpj
    obtain ⟨h₁, h₂, h₃⟩ := pureOn_sound (α := α) hK hv
    refine ⟨⟨trivial, encap_of_no_entry h.lib trivial, h₁, h₂, by show Projects _ _ (wPureFn f _); rw [h₃]; exact projects_on h.fit h.kernel hpj.1 hpj.2⟩, trivial, fun m' o w st' ho hs => ?_⟩
    obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hsame : st' = st := by
      obtain ⟨S, V, L⟩ := st'
      have e₁ : S = st.S := hS
      have e₂ : V = st.V := hs.2.2.2.1
      have e₃ : L = st.L := hs.2.2.2.2.1
      rw [e₁, e₂, e₃]
    subst hsame
    exact ⟨α, fun _ _ => rfl, Nat.le_refl _, hs.2.2.2.2.2.trans (by show (Edge.normal, some (wPureFn f _)) = _; rw [h₃]; rfl), h, hV, fun _ _ _ => rfl, fun hW => hW, rfl⟩
  | _ => cases hn

/-- The sizes of the pattern after a request: a derivation has one more authority, and no request has another place. -/
theorem next_sizes {d : Demand Θf} {M : Move} (hn : next K p V d = some M) : M.p.P.length = p.P.length ∧ M.p.A.length = p.A.length + if d.grows then 1 else 0 := by
  cases d with
  | pure f vs =>
    obtain ⟨v, -, e⟩ := Option.bind_eq_some_iff.1 (show (pureOn K f vs).bind _ = _ from hn)
    split at e <;> cases e
    exact ⟨rfl, rfl⟩
  | readV i q =>
    simp only [next] at hn
    split at hn
    · obtain ⟨v, -, rfl⟩ := Option.map_eq_some_iff.1 hn; exact ⟨rfl, rfl⟩
    · cases hn
  | follow i q s =>
    simp only [next] at hn
    split at hn
    · obtain ⟨x, -, hn⟩ := Option.bind_eq_some_iff.1 hn
      obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hn; exact ⟨rfl, rfl⟩
    · cases hn
  | write i q vs =>
    match vs with
    | [] | _ :: _ :: _ => cases hn
    | [v] => simp only [next] at hn; split at hn <;> cases hn; exact ⟨rfl, rfl⟩
  | derive => simp only [next] at hn; split at hn <;> cases hn; exact ⟨rfl, by simp [Pat.derive, Demand.grows]⟩
  | release => simp only [next] at hn; split at hn <;> cases hn; unfold Pat.release; split <;> exact ⟨rfl, by simp [Demand.grows]⟩
  | install => simp only [next] at hn; split at hn <;> cases hn; unfold Pat.stow; split <;> exact ⟨rfl, by simp [Demand.grows]⟩
  | transfer => simp only [next] at hn; split at hn <;> cases hn; exact ⟨shift_len.1, by simp [shift_len.2, Demand.grows]⟩
  | _ => cases hn

/-- The sizes of the state after it. -/
theorem succ_sizes {d : Demand Θf} {M : Move} {r : Sense} (hn : next K p V d = some M) (hs : Succ c (d.on r) st o w st') : st'.S.P.length = st.S.P.length ∧ st'.S.A.length = st.S.A.length + if d.grows then 1 else 0 := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | pure | readV | follow | write => rw [hS]; exact ⟨rfl, rfl⟩
  | derive => rw [hS]; exact ⟨rfl, by show (st.S.A ++ [_]).length = _; simp [Demand.grows]⟩
  | release i =>
    rw [hS]
    show (releaseEff (st.S.view c) (r.a i)).P.length = _ ∧ (releaseEff (st.S.view c) (r.a i)).A.length = _
    unfold releaseEff
    split
    · exact ⟨rfl, List.length_set ..⟩
    · exact ⟨rfl, rfl⟩
  | install x i q =>
    rw [hS]
    show (storeEff (st.S.view c) (r.a x) (r.q q)).P.length = _ ∧ (storeEff (st.S.view c) (r.a x) (r.q q)).A.length = _
    unfold storeEff
    split
    · exact ⟨rfl, List.length_set ..⟩
    · exact ⟨rfl, rfl⟩
  | transfer i a j b =>
    rw [hS]
    show (transferEff (st.S.view c) (r.q a) (r.q b)).P.length = _ ∧ (transferEff (st.S.view c) (r.q a) (r.q b)).A.length = _
    have h₁ : (st.S.view c).P.length = st.S.P.length := rfl
    have h₂ : (st.S.view c).A.length = st.S.A.length := rfl
    rw [← h₁, ← h₂]
    exact ⟨by simp [transferEff], by simp [transferEff, Demand.grows]⟩
  | _ => cases hn

end

end Ern.Corpus.ControlFlow.Roles
