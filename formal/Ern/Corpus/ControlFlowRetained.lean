import Ern.Corpus.ControlFlowRunning

/-!
# Control flow corpus: the dependences that a call on roles leaves (test module)

* `Contents`: the contents of the roles, by codes that the contract gives and that its logical parameters interpret: a leaf without code owes nothing;
* `Retention`: what a contract declares for a place (B4.7.2; B6.9.4): it can receive new authorities, whose origins and leaves are named by their roles, given rights, and a duty;
* `Left.covers`: the bound covers what the call leaves, for every survivor of the state of the caller: a finite check on the patterns gives it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-! ## The contents -/

/-- The contents of the leaves of the roles: the leaf `k` contains what the code `V[k]` stands for; without a code, it is known only that it owes nothing. -/
def Contents (p : Pat) (π ν : Nat → Nat) (V : List (Option Nat)) (st : Shared) : Prop := ∀ k < p.P.length, isLeaf p.P k → match V.getD k none with
  | some v => st.V (π k) = some (ν v)
  | none => st.V (π k) ≠ some 49

/-- The interpretation of the codes: a code below 50 is the content itself; another one stands for a scalar of the program, below 49. The content 49 is that of a resource whose duty is due, and those from 50 on are the representations of the authorities. -/
def Reads (ν : Nat → Nat) : Prop := ∀ v, if v < 50 then ν v = v else ν v < 49

theorem Reads.small {ν : Nat → Nat} (h : Reads ν) (v : Nat) : ν v < 100 := by have := h v; split at this <;> omega
theorem Reads.lit {ν : Nat → Nat} (h : Reads ν) {v : Nat} (hv : v < 50) : ν v = v := by have := h v; rwa [ite_eq_left hv] at this
theorem Reads.due {ν : Nat → Nat} (h : Reads ν) {v : Nat} : ν v = 49 ↔ v = 49 := by have := h v; split at this <;> omega

/-- The content of a leaf owes its end exactly if its code says so. -/
theorem Contents.due {p : Pat} {π ν : Nat → Nat} {V : List (Option Nat)} {st : Shared} (h : Contents p π ν V st) (hν : Reads ν) {k : Nat} (hk : k < p.P.length) (hl : isLeaf p.P k) : st.V (π k) = some 49 ↔ V.getD k none = some 49 := by
  have := h k hk hl
  cases e : V.getD k none with
  | none => rw [e] at this; exact ⟨fun h' => absurd h' this, nofun⟩
  | some v =>
    rw [e] at this; rw [this]
    exact ⟨fun h' => by rw [hν.due.1 (Option.some.inj h')], fun h' => by rw [Option.some.inj h', hν.due.2 rfl]⟩

/-! ## The declared dependences (B4.7.2; B6.9.4) -/

/-- What an outcome can leave in the place `site`, by its roles: new authorities, whose origins are the roles `origins` with their own ones, and whose leaves are `leaves`; the rights `rights` that the call has received; and a duty. -/
structure Retention where
  site : Nat
  fresh : Bool := false
  rights : List Nat := []
  origins : List Nat := []
  leaves : List Nat := []
  duty : Bool := false
deriving DecidableEq

/-- The bound that the retentions `Rs` declare (B4.3), for the authorities `α` and the places `π` of the caller. -/
def allowed (Rs : List Retention) (α π : Nat → Nat) (st : Shared) : Allowance := fun s x => ∃ R ∈ Rs, s = .place (π R.site) ∧ match x with
  | .holds a | .anchor a => R.fresh = true ∧ st.S.A.length ≤ a ∨ ∃ j ∈ R.rights, a = α j
  | .origin a => ∃ j ∈ R.origins, a = α j ∨ a ∈ st.S.flat.ancs (α j)
  | .direct l => ∃ k ∈ R.leaves, l = π k
  | .duty r => R.duty = true ∧ r = π R.site
  | _ => False

/-! ## The finite check -/

/-- The authority `j` that the place `k` holds after the call is the same as before it, with the same origins and the same leaves. -/
def Pat.sameHold (q q' : Pat) (j k : Nat) : Prop := j < q.A.length ∧ q.A[j]? = q'.A[j]? ∧ q.s.ancs j = q'.s.ancs j ∧ (∀ y ∈ q.A[j]?, y.active = true ∧ y.holder = .place k)

instance (q q' : Pat) (j k : Nat) : Decidable (q.sameHold q' j k) := by unfold Pat.sameHold; infer_instance

/-- The retention `R` declares the authority `j`, with the leaves `f`. -/
def Pat.declares (q q' : Pat) (R : Retention) (j : Nat) (f : List Nat) : Prop := (R.fresh = true ∧ q.A.length ≤ j ∨ j < q.A.length ∧ j ∈ R.rights) ∧ (∀ t ∈ q'.s.ancs j, t < q.A.length ∧ t ∈ R.origins) ∧ ∀ k ∈ f, k < q'.P.length → k ∈ R.leaves

instance (q q' : Pat) (R : Retention) (j : Nat) (f : List Nat) : Decidable (q.declares q' R j f) := by unfold Pat.declares; infer_instance

/-- The leaves of the place `k` owe their end after the call exactly if they did before it. -/
def sameDue (q : Pat) (V V' : List (Option Nat)) (k : Nat) : Prop := ∀ t ∈ footprint q.P k, V.getD t none = some 49 ↔ V'.getD t none = some 49

instance (q : Pat) (V V' : List (Option Nat)) (k : Nat) : Decidable (sameDue q V V' k) := by unfold sameDue; infer_instance

/-- **The retentions declare all that is not the same** on the roles. -/
def Pat.covered (q q' : Pat) (V V' : List (Option Nat)) (Rs : List Retention) : Prop := (q.solo = true ∧ q'.solo = true) ∧ q'.P = q.P ∧ (q'.ext = q.ext ∧ q.A.length ≤ q'.A.length ∧ ∀ u < q.ext, q.s.org u = none) ∧ (∀ k < q.P.length, q'.s.dead k = q.s.dead k) ∧
  (∀ j < q'.A.length, q'.ext ≤ j → ∀ y ∈ q'.A[j]?, y.active = true → ∀ k < q'.P.length, y.holder = .place k → q.sameHold q' j k ∨ ∃ R ∈ Rs, R.site = k ∧ q.declares q' R j y.footprint) ∧
  (∀ k < q'.P.length, ∀ j ∈ q'.s.D k, (j < q.A.length ∧ j ∈ q.s.D k ∧ (j < q.ext ∨ q'.s.Active j)) ∨ ∃ R ∈ Rs, R.site = k ∧ (R.fresh = true ∧ q.A.length ≤ j ∨ j < q.A.length ∧ j ∈ R.rights)) ∧
  ∀ k < q'.P.length, isLeaf q'.P k → V'.getD k none = some 49 → sameDue q V V' k ∨ ∃ R ∈ Rs, R.site = k ∧ R.duty = true

set_option synthInstance.maxSize 1000 in
instance (q q' : Pat) (V V' : List (Option Nat)) (Rs : List Retention) : Decidable (q.covered q' V V' Rs) := by unfold Pat.covered; infer_instance

section
variable {q q' : Pat} {α π α' ν : Nat → Nat} {st st' : Shared} {c : Nat} {V V' : List (Option Nat)} {Rs : List Retention} {ps : List Nat}

/-- What an active authority that is no role derives from is the same after the call. -/
theorem Left.ancs (hl : Left q q' α π α' c st st') (hsq : q.solo = true) (hk : KInvCA st.S) (hf : Fit q α π (entry st.S c ps) c) (hc : st.S.stk c ≠ []) (hps : ∀ a ∈ ps, ∃ i, q.Inner i ∧ a = α i) : ∀ n b, b < n → st.S.flat.Active b → Outside q α b → st'.S.flat.ancs b = st.S.flat.ancs b
  | 0, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, b, hn, ⟨y, hy, ya⟩, ho => by
    have hy : st.S.A[b]? = some y := hy
    obtain ⟨y', hy', -, e⟩ := hl.spares.rows b y hy ho
    cases e ya
    have o₁ : st.S.flat.org b = y.origin := by unfold S3.org; rw [show st.S.flat.A[b]? = some y from hy]; rfl
    have o₂ : st'.S.flat.org b = y.origin := by unfold S3.org; rw [show st'.S.flat.A[b]? = some y from hy']; rfl
    cases hyo : y.origin with
    | none => rw [hyo] at o₁ o₂; rw [show st'.S.flat.ancs b = [] from chain_none o₂, show st.S.flat.ancs b = [] from chain_none o₁]
    | some t =>
      rw [hyo] at o₁ o₂
      have hlt := hk.1.1.2.origins b y t hy hyo
      rw [show st'.S.flat.ancs b = t :: st'.S.flat.ancs t from chain_cons o₂ hlt, show st.S.flat.ancs b = t :: st.S.flat.ancs t from chain_cons o₁ hlt]
      have hat : st.S.flat.Active t := (hk.1.2.1.1.2.1 b y t hy hyo).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩
      have hn : b ∉ ps := fun e => by obtain ⟨i, hi, e⟩ := hps b e; exact ho i hi e
      have hs := (hf.shut b y ((entered_get (lt_of_getElem? hy)).trans (by rw [hy, Option.map_some, ite_eq_right hn])) ya ho).1 t hyo
      rw [hl.ancs hsq hk hf hc hps n t (by omega) hat fun i hi e => Pat.unlent hsq i (hs i hi e)]

/-- The places that existed before the call keep their relations of part and of ownership. -/
theorem Left.belongs (hl : Left q q' α π α' c st st') (hk : KInvCA st.S) {u r : Nat} (hu : u < st.S.P.length) (h : Belongs st'.S u r) : Belongs st.S u r ∧ r < st.S.P.length := by
  have hw' : WF3 st'.S.flat := hl.calm.kernel.1.1.2
  have hw : WF3 st.S.flat := hk.1.1.2
  -- a part of an old place is old
  have parts : ∀ n r u, r < n → u < st.S.P.length → partOf st'.S.P r u → partOf st.S.P r u ∧ r < st.S.P.length := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro r u hr hu ⟨h₁, h₂⟩
      rcases h₂ with rfl | h₂
      · exact ⟨⟨hu, .inl rfl⟩, hu⟩
      · obtain ⟨t, ht, hlt, h₃⟩ := mem_chain h₂
        have htu : partOf st'.S.P t u := ⟨Nat.lt_trans hlt h₁, h₃.imp Eq.symm id⟩
        obtain ⟨h₄, h₅⟩ := ih t u (by omega) hu htu
        have hr' : r < st.S.P.length := Nat.lt_of_not_le fun hge => by have := hl.grown.1.fresh r t hge ht; omega
        rw [hl.grown.1.parent r hr'] at ht
        refine ⟨⟨hr', .inr ?_⟩, hr'⟩
        rw [chain_cons ht hlt]
        rcases h₄.2 with e | h₄
        · rw [e]; exact .head _
        · exact .tail _ h₄
  have own : ∀ {r}, OwnedIn st'.S.P u r → OwnedIn st.S.P u r ∧ r < st.S.P.length := fun {r} h => by
    -- what an old place owns is old
    have old : ∀ {r o' : Nat} {z : Place}, st'.S.P[r]? = some z → z.owner = .place o' → o' < st.S.P.length → r < st.S.P.length ∧ st.S.P[r]? = some z := fun {r o' z} hz ho ho' => by
      have hr : r < st.S.P.length := Nat.lt_of_not_le fun hge => by
        have e := (hl.lodged r z hge hz).1
        rw [ho] at e
        have e : st.S.P.length ≤ o' := e
        omega
      rw [hl.spares.spots r hr] at hz
      exact ⟨hr, hz⟩
    induction h with
    | direct h₁ h₂ h₃ =>
      obtain ⟨m₁, m₂⟩ := parts _ _ u (Nat.lt_succ_self _) hu h₃
      obtain ⟨n₁, n₂⟩ := old h₁ h₂ m₂; exact ⟨.direct n₂ h₂ m₁, n₁⟩
    | step h₁ h₂ _ ih => obtain ⟨n₁, n₂⟩ := old h₁ h₂ ih.2; exact ⟨.step n₂ h₂ ih.1, n₁⟩
  rcases h with h | h
  · obtain ⟨h₁, h₂⟩ := parts _ r u (Nat.lt_succ_self _) hu h; exact ⟨.inl h₁, h₂⟩
  · obtain ⟨h₁, h₂⟩ := own h; exact ⟨.inr h₁, h₂⟩

/-- The origins of a role are the images of those of the pattern. -/
theorem Fit.anc_image {p : Pat} {α π : Nat → Nat} {S : SC} (h : Fit p α π S c) (hd : ∀ (b : Nat) (y : Authority) (t : Nat), S.A[b]? = some y → y.origin = some t → t < b ∧ (y.active = true → S.flat.Active t)) (hx : ∀ u < p.ext, p.s.org u = none) :
    ∀ n i, i < n → p.ext ≤ i → p.s.Active i → ∀ t ∈ p.s.ancs i, α t ∈ S.flat.ancs (α i) ∧ t < i
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, i, hn, hi, ⟨y, hy, ya⟩, t, ht => by
    have hy : p.A[i]? = some y := hy
    obtain ⟨z, e₁, e₂, e₃⟩ := h.row i y hi hy
    obtain ⟨-, k₂, -, -, k₅, -⟩ := e₃ ya
    obtain ⟨u, hu, hlt, ht⟩ := mem_chain ht
    have hu' : y.origin = some u := (Pat.org_row (p := p) hy).symm.trans hu
    rw [hu'] at k₂
    have ho : S.flat.org (α i) = some (α u) := by unfold S3.org; rw [show S.flat.A[α i]? = some z from e₁]; exact k₂
    obtain ⟨hlt', hact⟩ := hd _ z _ e₁ k₂
    rw [show S.flat.ancs (α i) = α u :: S.flat.ancs (α u) from chain_cons ho hlt']
    rcases ht with rfl | ht
    · exact ⟨.head _, hlt⟩
    · by_cases hue : u < p.ext
      · rw [show Access.chain p.s.org u = [] from chain_none (hx u hue)] at ht; cases ht
      · obtain ⟨v, hv⟩ : ∃ v, p.A[u]? = some v := ⟨_, List.getElem?_eq_getElem (k₅ u hu')⟩
        obtain ⟨vS, m₁, m₂, -⟩ := h.row u v (Nat.le_of_not_lt hue) hv
        obtain ⟨w', hw₁, hw₂⟩ := hact (e₂.trans ya)
        cases (show S.A[α u]? = some w' from hw₁).symm.trans m₁
        obtain ⟨h₁, h₂⟩ := h.anc_image hd hx n u (by omega) (Nat.le_of_not_lt hue) ⟨v, hv, m₂.symm.trans hw₂⟩ t ht
        exact ⟨.tail _ h₁, Nat.lt_trans h₂ hlt⟩

/-- A value owes its end exactly if a leaf of its storage contains 49 (B2.3.2). -/
theorem owing_iff {st : Shared} {r : Nat} : Owing Θf st r ↔ st.S.flat.Usable r ∧ ∃ l ∈ region st.S r, st.V l = some 49 := by
  refine and_congr_right fun _ => ⟨fun ⟨c, k, h⟩ => Classical.byContradiction fun hn => h ?_, fun ⟨l, hl, e⟩ => ⟨0, .exit, fun h => ?_⟩⟩
  · show dueF ⟨c, st⟩ (partAt st r) k
    have key : ∀ x ∈ ((region st.S r).map fun l => (l, st.V l)).map (·.2), x ≠ some 49 := fun x hx e => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hy
      exact hn ⟨l, hl, e⟩
    unfold dueF partAt
    split <;> first | trivial | (rename_i e; cases e; exact key)
  · have h : ∀ x ∈ ((region st.S r).map fun l => (l, st.V l)).map (·.2), x ≠ some 49 := h
    exact h _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨l, hl, rfl⟩, rfl⟩) e

/-- **What the call leaves** (B4.7.2; B6.9.4), for every place and every context of the state of the caller: each dependence stays where it was, or is declared; and no context has come to life. -/
theorem Left.stays (hl : Left q q' α π α' c st st') (hk : Calm c st) (hc : st.S.stk c ≠ []) (hf : Fit q α π (entry st.S c ps) c) (hps : ∀ a ∈ ps, ∃ i, q.Inner i ∧ a = α i) (hν : Reads ν) (hV : Contents q π ν V st) (hV' : Contents q' π ν V' st')
    (hcv : q.covered q' V V' Rs) : (∀ d, st'.S.Live d → st.S.Live d) ∧
    ∀ u r x, Outlives st st' (.place u) → Belongs st'.S u r → OwnDep Θf st' r x → (Seat Θf st u r x ∧ ∀ a, x = .anchor a → st'.S.flat.Active a) ∨ Allowed (allowed Rs α π st) st'.S u r x := by
  obtain ⟨⟨hsq, hsq'⟩, c₁, ⟨c₂, c₂', c₇⟩, c₃, c₄, c₅, c₆⟩ := hcv
  have hw : WF3 st.S.flat := hk.kernel.1.1.2
  have hw' : WF3 st'.S.flat := hl.calm.kernel.1.1.2
  have hc' : st'.S.stk c ≠ [] := by rw [hl.stacks]; exact hc
  have hq := hl.fit
  obtain ⟨eP, eA, eC, ep⟩ := entry_nil st'.S c
  have hPe : (entry st.S c ps).P = st.S.P := List.append_nil _
  have hπ : ∀ {k}, k < q.P.length → π k < st.S.P.length := fun hk₀ => by have := hf.lenP _ hk₀; rwa [hPe] at this
  have hα : ∀ {i}, i < q.A.length → α i < st.S.A.length := fun hi => by
    have := hf.lenA _ hi
    rwa [show (entry st.S c ps).A.length = st.S.A.length from by show (mapI _ 0 st.S.A ++ []).length = _; simp [length_mapI]] at this
  -- an active authority that a place holds after the call
  have held : ∀ {a : Nat} {y : Authority} {r : Nat}, st'.S.A[a]? = some y → y.active = true → y.holder = .place r → r < st.S.P.length →
      (Outside q α a ∧ st.S.A[a]? = some y ∧ (∀ k < q.P.length, r ≠ π k)) ∨ ∃ j k z, q'.Inner j ∧ a = α' j ∧ k < q'.P.length ∧ r = π k ∧ q'.A[j]? = some z ∧ z.active = true ∧ z.holder = .place k ∧ ∀ l, l ∈ y.footprint ↔ ∃ t ∈ z.footprint, t < q'.P.length ∧ π t = l := fun {a y r} hy ya yh hr => by
    rcases inside_or q' α' a with ⟨j, hj, rfl⟩ | hout
    · obtain ⟨z, hz⟩ : ∃ z, q'.A[j]? = some z := ⟨_, List.getElem?_eq_getElem hj.2⟩
      obtain ⟨zS, e₁, e₂, e₃⟩ := hq.row j z hj.1 hz
      rw [eA, hy] at e₁; cases e₁
      obtain ⟨-, -, k₃, k₄, -, k₆⟩ := e₃ (e₂.symm.trans ya)
      cases hh : z.holder with
      | frame n => rw [hh, yh] at k₄; obtain rfl := (k₃ n hh).resolve_right fun h => (by rw [hsq'] at h; cases h.1); cases (show Holder.place r = .frame _ from k₄)
      | place k => rw [hh, yh] at k₄; cases (show Holder.place r = .place (π k) from k₄); exact .inr ⟨j, k, z, hj, rfl, hq.holders j k z hj.1 hz hh, rfl, hz, e₂.symm.trans ya, hh, k₆⟩
    · refine .inl ?_
      have ha : a < st.S.A.length := Nat.lt_of_not_le fun hge => by obtain ⟨j, hj, e⟩ := hl.only a hge ⟨y, hy, ya⟩; exact hout j hj e
      have hoq : Outside q α a := fun i hi e => hout i ⟨by rw [c₂]; exact hi.1, Nat.lt_of_lt_of_le hi.2 c₂'⟩ (by rw [hl.same i hi.2]; exact e)
      obtain ⟨y₀, hy₀⟩ : ∃ y, st.S.A[a]? = some y := ⟨_, List.getElem?_eq_getElem ha⟩
      obtain ⟨y', k₁, k₂, k₃⟩ := hl.spares.rows a y₀ hy₀ hoq
      cases k₁.symm.trans hy
      cases k₃ (k₂.symm.trans ya)
      exact ⟨hoq, hy₀, fun k hk₀ e => (hq.shut a y ((eA a).trans hy) ya hout).2.2 k (by rw [c₁]; exact hk₀) (by rw [yh, e])⟩
  -- the origins of a role
  have anc : ∀ n j, j < n → q'.ext ≤ j → q'.s.Active j → ∀ x ∈ st'.S.flat.ancs (α' j), ∃ t ∈ q'.s.ancs j, x = α' t ∨ t < q'.ext ∧ x ∈ st'.S.flat.ancs (α' t) := by
    intro n
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      rintro j hj hje ⟨z, hz, za⟩ x hx
      have hz : q'.A[j]? = some z := hz
      obtain ⟨zS, e₁, e₂, e₃⟩ := hq.row j z hje hz
      rw [eA] at e₁
      obtain ⟨-, k₂, -, -, k₅, -⟩ := e₃ za
      obtain ⟨t', ht', -, hx⟩ := mem_chain hx
      have ht' : zS.origin = some t' := by unfold S3.org at ht'; rw [show st'.S.flat.A[α' j]? = some zS from e₁] at ht'; exact ht'
      cases hzo : z.origin with
      | none => rw [hzo] at k₂; rw [k₂] at ht'; cases ht'
      | some t =>
        rw [hzo] at k₂; rw [k₂] at ht'; cases ht'
        have ho := (Pat.org_row (p := q') hz).trans hzo
        have hlt := hq.down.1 j t ho
        rw [show q'.s.ancs j = t :: q'.s.ancs t from chain_cons ho hlt]
        rcases hx with rfl | hx
        · exact ⟨t, .head _, .inl rfl⟩
        · by_cases hte : t < q'.ext
          · exact ⟨t, .head _, .inr ⟨hte, hx⟩⟩
          · have hat : q'.s.Active t := by
              obtain ⟨v, hv⟩ : ∃ v, q'.A[t]? = some v := ⟨_, List.getElem?_eq_getElem (k₅ t hzo)⟩
              obtain ⟨vS, m₁, m₂, -⟩ := hq.row t v (Nat.le_of_not_lt hte) hv
              rw [eA] at m₁
              obtain ⟨w', hw₁, hw₂⟩ := (hl.calm.kernel.1.2.1.1.2.1 (α' j) zS (α' t) e₁ k₂)
              cases (show st'.S.A[α' t]? = some w' from hw₁).symm.trans m₁
              exact ⟨v, hv, m₂.symm.trans (hw₂.2.2 (e₂.trans za))⟩
            obtain ⟨t'', h₁, h₂⟩ := ih t (by omega) (Nat.le_of_not_lt hte) hat x hx
            exact ⟨t'', .tail _ h₁, h₂⟩
  -- the state of the entry
  have erow : ∀ {b : Nat}, b < st.S.A.length → (entry st.S c ps).A[b]? = (st.S.A[b]?).map fun y => if b ∈ ps then { y with holder := .frame st.S.nF } else y := fun hb => entered_get hb
  have edown : ∀ (b : Nat) (y : Authority) (t : Nat), (entry st.S c ps).A[b]? = some y → y.origin = some t → t < b ∧ (y.active = true → (entry st.S c ps).flat.Active t) := fun b y t hy ho => by
    have hb : b < st.S.A.length := by have := lt_of_getElem? hy; rwa [show (entry st.S c ps).A.length = st.S.A.length from by show (mapI _ 0 st.S.A ++ []).length = _; simp [length_mapI]] at this
    rw [erow hb] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    have ho : y₀.origin = some t := by split at ho <;> exact ho
    exact ⟨hw.origins b y₀ t hy₀ ho, fun ya => entered_active ((hk.kernel.1.2.1.1.2.1 b y₀ t hy₀ ho).elim fun v hv => ⟨v, hv.1, hv.2.2.2 (by split at ya <;> exact ya)⟩)⟩
  -- a role that the callee has left as it was
  have same : ∀ {j k z}, q'.Inner j → k < q'.P.length → q'.A[j]? = some z → z.holder = .place k → q.sameHold q' j k → ∃ y₀, st.S.A[α j]? = some y₀ ∧ y₀.active = true ∧ y₀.holder = .place (π k) ∧ (∀ l, l ∈ y₀.footprint ↔ ∃ t ∈ z.footprint, t < q'.P.length ∧ π t = l) ∧
      ∀ x ∈ st'.S.flat.ancs (α' j), x ∈ st.S.flat.ancs (α j) := fun {j k z} hj hk₀ hz hh hs => by
    obtain ⟨s₁, s₂, s₃, s₄⟩ := hs
    have hz₀ : q.A[j]? = some z := s₂.trans hz
    have za := (s₄ z hz₀).1
    have hje : q.ext ≤ j := by rw [← c₂]; exact hj.1
    obtain ⟨y₁, e₁, e₂, e₃⟩ := hf.row j z hje hz₀
    obtain ⟨-, -, -, k₄, -, k₆⟩ := e₃ za
    rw [erow (hα s₁)] at e₁
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 e₁
    rw [hh] at k₄
    have hn : α j ∉ ps := fun e => by rw [ite_eq_left e] at k₄; cases (show Holder.frame _ = .place _ from k₄)
    rw [ite_eq_right hn] at e₂ k₄ k₆
    refine ⟨y₀, hy₀, e₂.trans za, k₄, fun l => (k₆ l).trans (by rw [c₁]), fun x hx => ?_⟩
    obtain ⟨t, ht, hx⟩ := anc _ j (Nat.lt_succ_self _) hj.1 ⟨z, hz, za⟩ x hx
    rw [← s₃] at ht
    obtain ⟨g₁, g₂⟩ := hf.anc_image edown c₇ _ j (Nat.lt_succ_self _) hje ⟨z, hz₀, za⟩ t ht
    have hts : α' t = α t := hl.same t (Nat.lt_trans g₂ s₁)
    have g₁ : α t ∈ st.S.flat.ancs (α j) := by have := entered_ancs (c := c) (ps := ps) (ls := []) (hα s₁); rw [← this]; exact g₁
    rcases hx with rfl | ⟨hte, hx⟩
    · rw [hts]; exact g₁
    · rw [hts] at hx
      rw [c₂] at hte
      have hat : st.S.flat.Active (α t) := by
        obtain ⟨-, y, hy, ya⟩ := hf.extern t hte
        have hy : (entry st.S c ps).A[α t]? = some y := hy
        rw [erow (hα (Nat.lt_trans g₂ s₁))] at hy
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hy
        exact ⟨v, hv, by split at ya <;> exact ya⟩
      rw [hl.ancs hsq hk.kernel hf hc hps _ _ (Nat.lt_succ_self _) hat (hf.outside_ext hte)] at hx
      exact chain_trans (fun i t ho => (by unfold S3.org at ho; obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.1 ho; exact hw.origins i y t hy e)) _ _ (Nat.lt_succ_self _) _ g₁ _ hx
  -- what was usable before
  have usable : ∀ {r}, st'.S.flat.Usable r → r < st.S.P.length → st.S.flat.Usable r := fun {r} hu => by
    have dead : ∀ {r}, r < st.S.P.length → st'.S.dead r = false → st.S.dead r = false := fun {r} hr hd => by
      by_cases hin : ∃ k < q.P.length, r = π k
      · obtain ⟨k, hk₀, rfl⟩ := hin
        obtain ⟨_, _, _, _, e, _⟩ := hf.spot k _ (List.getElem?_eq_getElem hk₀)
        obtain ⟨_, _, _, _, e', _⟩ := hq.spot k _ (List.getElem?_eq_getElem (by rw [c₁]; exact hk₀))
        rw [(eC _ (Nat.lt_of_lt_of_le hr hl.grown.1.len)).2.2, hd] at e'
        rw [show (entry st.S c ps).dead (π k) = st.S.dead (π k) from ite_eq_right (show ¬ st.S.P.length ≤ π k by omega)] at e
        rw [e, ← c₃ k hk₀, ← e']
      · rw [← (hl.spares.cells r hr fun k hk₀ e => hin ⟨k, hk₀, e⟩).2.1]; exact hd
    induction hu with
    | @frame r f z hz hd ho hfr =>
      intro hr
      refine .frame ((hl.spares.spots r hr).symm.trans hz) (dead hr hd) ho ?_
      obtain ⟨d, hd'⟩ := SC.mem_frames.1 (show f ∈ st'.S.frames from hfr)
      exact SC.mem_frames.2 ⟨d, by rw [← hl.stacks]; exact hd'⟩
    | @place r o' z hz hd ho _ ih =>
      intro hr
      have hz : st.S.P[r]? = some z := (hl.spares.spots r hr).symm.trans hz
      exact .place hz (dead hr hd) ho (ih (hw.owners.2.1 r z o' hz ho))
  -- what a role is a part of is a role
  have up : ∀ {k r}, k < q.P.length → partOf st.S.P (π k) r → ∃ t < q.P.length, r = π t ∧ partOf q.P k t := fun {k r} hk₀ h => by
    have hs := hf.sites
    rw [hPe] at hs
    rcases h.2 with e | h
    · exact ⟨k, hk₀, e.symm, hk₀, .inl rfl⟩
    · obtain ⟨t, ht, rfl⟩ := (hs.above (parents_before hw) (fun q hq hp => by have := hf.roots hsq hq hp; rwa [hPe] at this) _ k (Nat.lt_succ_self _) hk₀ r).1 h
      exact ⟨t, Nat.lt_trans (chain_lt ht) hk₀, rfl, hk₀, .inr ht⟩
  -- a place that is no role owes its end exactly if it did
  have due : ∀ {r}, r < st.S.P.length → (∀ k < q.P.length, r = π k → sameDue q V V' k) → ∀ t, partOf st.S.P t r → ((∃ l ∈ footprint st'.S.P t, st'.V l = some 49) ↔ ∃ l ∈ footprint st.S.P t, st.V l = some 49) := fun {r} hr hs t ht => by
    refine exists_congr fun l => ?_
    rw [hl.grown.1.footprint ht.1]
    refine and_congr_right fun hlt => ?_
    obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hlt
    by_cases hin : ∃ k < q.P.length, l = π k
    · obtain ⟨k, hk₀, rfl⟩ := hin
      obtain ⟨t', ht', rfl, hp⟩ := up hk₀ (SyncInitAux.partOf_trans hw h₃ ht)
      have hlk : isLeaf q.P k := (hf.leaf hk₀).1 (by rw [hPe]; exact h₂)
      rw [hV'.due hν (by rw [c₁]; exact hk₀) (by rw [c₁]; exact hlk), hV.due hν hk₀ hlk]
      exact (hs t' ht' rfl k (mem_footprint.2 ⟨hk₀, hlk, hp⟩)).symm
    · rw [(hl.spares.cells l h₁ fun k hk₀ e => hin ⟨k, hk₀, e⟩).2.2.2]
  -- the bearers of a duty are the same
  have bearer : ∀ {r}, r < st.S.P.length → (∀ k < q.P.length, r = π k → sameDue q V V' k) → Bearer Θf st' r → Bearer Θf st r := fun {r} hr hs ⟨h₁, h₂⟩ => by
    have hrr : partOf st.S.P r r := ⟨hr, .inl rfl⟩
    obtain ⟨hu, he⟩ := owing_iff.1 h₁
    refine ⟨owing_iff.2 ⟨usable hu hr, (due hr hs r hrr).1 he⟩, fun t ht hne ho => h₂ t ((hl.grown.1.partOf ht.1).2 ht) hne (owing_iff.2 ⟨?_, (due hr hs t ht).2 (owing_iff.1 ho).2⟩)⟩
    exact usable_of_partOf hw' _ t r (Nat.lt_succ_self t) ((hl.grown.1.partOf ht.1).2 ht) hu
  refine ⟨fun d hd => ?_, fun u r x hu hb hx => ?_⟩
  · have := hl.calm.kernel.1.1.1.nonempty d hd
    rw [hl.stacks] at this; exact SC.live_of_stk this
  obtain ⟨hu, hur⟩ := hu
  obtain ⟨hb₀, hr⟩ := hl.belongs hk.kernel hu hb
  -- a declared dependence
  have decl : ∀ {x x'}, x.Seen st'.S r r x' → allowed Rs α π st (.place r) x' → Allowed (allowed Rs α π st) st'.S u r x := fun h h' => ⟨r, hb, .inl ⟨hb.lt, .inl rfl⟩, _, h, h'⟩
  have hself : ∀ l, partOf st'.S.P r r ∧ (Dependence.direct l) = .direct l ∨ OwnedIn st'.S.P r r ∧ (Dependence.direct l) = .indirect l := fun l => .inl ⟨⟨hb.lt, .inl rfl⟩, rfl⟩
  -- the authority that a role holds: the same, or a declared one
  have holds : ∀ {j k z}, q'.Inner j → k < q'.P.length → q'.A[j]? = some z → z.active = true → z.holder = .place k → r = π k →
      (∃ y₀, st.S.A[α j]? = some y₀ ∧ y₀.active = true ∧ y₀.holder = .place r ∧ α' j = α j ∧ (∀ l, l ∈ y₀.footprint ↔ ∃ t ∈ z.footprint, t < q'.P.length ∧ π t = l) ∧ ∀ x ∈ st'.S.flat.ancs (α' j), x ∈ st.S.flat.ancs (α j)) ∨
        ∃ R ∈ Rs, r = π R.site ∧ (R.fresh = true ∧ st.S.A.length ≤ α' j ∨ ∃ i ∈ R.rights, α' j = α i) ∧ (∀ x ∈ st'.S.flat.ancs (α' j), ∃ i ∈ R.origins, x = α i ∨ x ∈ st.S.flat.ancs (α i)) ∧ ∀ t ∈ z.footprint, t < q'.P.length → t ∈ R.leaves := fun {j k z} hj hk₀ hz za hh e => by
    rcases c₄ j hj.2 hj.1 z hz za k hk₀ hh with hs | ⟨R, hR, h₁, h₂, h₃, h₄⟩
    · obtain ⟨y₀, g₁, g₂, g₃, g₄, g₅⟩ := same hj hk₀ hz hh hs
      exact .inl ⟨y₀, g₁, g₂, by rw [g₃, e], hl.same j hs.1, g₄, g₅⟩
    · refine .inr ⟨R, hR, by rw [h₁]; exact e, h₂.imp (fun h => ⟨h.1, hl.new j hj.2 h.2⟩) fun h => ⟨j, h.2, hl.same j h.1⟩, fun x hx => ?_, h₄⟩
      obtain ⟨t, ht, hx⟩ := anc _ j (Nat.lt_succ_self _) hj.1 ⟨z, hz, za⟩ x hx
      obtain ⟨g₁, g₂⟩ := h₃ t ht
      refine ⟨t, g₂, ?_⟩
      rw [hl.same t g₁] at hx
      refine hx.imp id fun ⟨hte, hx⟩ => ?_
      rw [c₂] at hte
      have hat : st.S.flat.Active (α t) := by
        obtain ⟨-, y, hy, ya⟩ := hf.extern t hte
        have hy : (entry st.S c ps).A[α t]? = some y := hy
        rw [erow (hα g₁)] at hy
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 hy
        exact ⟨v, hv, by split at ya <;> exact ya⟩
      rwa [hl.ancs hsq hk.kernel hf hc hps _ _ (Nat.lt_succ_self _) hat (hf.outside_ext hte)] at hx
  cases x with
  | holds a =>
    obtain ⟨y, hy, ya, yh⟩ := hx
    rcases held hy ya yh hr with ⟨-, hy₀, -⟩ | ⟨j, k, z, hj, rfl, hk₀, e, hz, za, hh, -⟩
    · exact .inl ⟨⟨hb₀, ⟨y, hy₀, ya, yh⟩, nofun⟩, nofun⟩
    · rcases holds hj hk₀ hz za hh e with ⟨y₀, g₁, g₂, g₃, g₄, -⟩ | ⟨R, hR, g₁, g₂, -⟩
      · exact .inl ⟨⟨hb₀, ⟨y₀, by rw [g₄]; exact g₁, g₂, g₃⟩, nofun⟩, nofun⟩
      · exact .inr (decl rfl ⟨R, hR, by rw [g₁], g₂⟩)
  | origin x =>
    obtain ⟨a, y, hy, ya, yh, hx⟩ := hx
    rcases held hy ya yh hr with ⟨ho, hy₀, -⟩ | ⟨j, k, z, hj, rfl, hk₀, e, hz, za, hh, -⟩
    · exact .inl ⟨⟨hb₀, ⟨a, y, hy₀, ya, yh, by rwa [hl.ancs hsq hk.kernel hf hc hps _ _ (Nat.lt_succ_self _) ⟨y, hy₀, ya⟩ ho] at hx⟩, nofun⟩, nofun⟩
    · rcases holds hj hk₀ hz za hh e with ⟨y₀, g₁, g₂, g₃, -, -, g₅⟩ | ⟨R, hR, g₁, -, g₃, -⟩
      · exact .inl ⟨⟨hb₀, ⟨_, y₀, g₁, g₂, g₃, g₅ x hx⟩, nofun⟩, nofun⟩
      · exact .inr (decl rfl ⟨R, hR, by rw [g₁], g₃ x hx⟩)
  | direct l =>
    obtain ⟨a, y, hy, ya, yh, hl'⟩ := hx
    rcases held hy ya yh hr with ⟨-, hy₀, -⟩ | ⟨j, k, z, hj, rfl, hk₀, e, hz, za, hh, hfp⟩
    · exact .inl ⟨⟨hb₀, ⟨a, y, hy₀, ya, yh, hl'⟩, nofun⟩, nofun⟩
    · rcases holds hj hk₀ hz za hh e with ⟨y₀, g₁, g₂, g₃, -, g₅, -⟩ | ⟨R, hR, g₁, -, -, g₄⟩
      · exact .inl ⟨⟨hb₀, ⟨_, y₀, g₁, g₂, g₃, (g₅ l).2 ((hfp l).1 hl')⟩, nofun⟩, nofun⟩
      · obtain ⟨t, ht, ht', rfl⟩ := (hfp l).1 hl'
        exact .inr (decl (hself _) ⟨R, hR, by rw [g₁], t, g₄ t ht ht', rfl⟩)
  | owns v =>
    obtain ⟨⟨pl, hpl, ho⟩, hv⟩ := hx
    have hv' : v < st.S.P.length := Nat.lt_of_not_le fun hge => by
      have e := (hl.lodged v pl hge hpl).1
      rw [ho] at e
      have e : st.S.P.length ≤ r := e
      omega
    exact .inl ⟨⟨hb₀, ⟨⟨pl, (hl.spares.spots v hv').symm.trans hpl, ho⟩, usable hv hv'⟩, nofun⟩, nofun⟩
  | anchor a =>
    have hx : a ∈ st'.S.D r := hx
    by_cases hin : ∃ k < q.P.length, r = π k
    · obtain ⟨k, hk₀, rfl⟩ := hin
      have hk₁ : k < q'.P.length := by rw [c₁]; exact hk₀
      obtain ⟨d₁, d₂⟩ := hq.deps k hk₁
      rw [(eC _ hb.lt).2.1] at d₁
      obtain ⟨j, hj, rfl⟩ := (d₁ a).1 hx
      rcases c₅ k hk₁ j hj with ⟨h₁, h₂, h₃⟩ | ⟨R, hR, h₁, h₂⟩
      · have hmem : α' j ∈ st.S.D (π k) := by
          have := (hf.deps k hk₀).1 (α' j)
          rw [show (entry st.S c ps).D (π k) = st.S.D (π k) from ite_eq_right (show ¬ st.S.P.length ≤ π k by omega)] at this
          exact this.2 ⟨j, h₂, (hl.same j h₁).symm⟩
        have hact : st'.S.flat.Active (α' j) := by
          by_cases hje : j < q'.ext
          · obtain ⟨-, y, hy, ya⟩ := hq.extern j hje
            exact ⟨y, (eA _).symm.trans hy, ya⟩
          · obtain ⟨z, hz, za⟩ := h₃.resolve_left (by rw [← c₂]; exact hje)
            obtain ⟨zS, e₁, e₂, -⟩ := hq.row j z (Nat.le_of_not_lt hje) hz
            exact ⟨zS, (eA _).symm.trans e₁, e₂.trans za⟩
        exact .inl ⟨⟨hb₀, hmem, fun _ e => by cases e; exact hk.pinned.2 _ hr _ hmem⟩, fun _ e => by cases e; exact hact⟩
      · exact .inr (decl rfl ⟨R, hR, by rw [h₁], h₂.imp (fun h => ⟨h.1, hl.new j (d₂ j hj) h.2⟩) fun h => ⟨j, h.2, hl.same j h.1⟩⟩)
    · have hn : ∀ k < q.P.length, r ≠ π k := fun k hk₀ e => hin ⟨k, hk₀, e⟩
      rw [(hl.spares.cells r hr hn).1] at hx
      obtain ⟨y, hy, ya⟩ := hk.pinned.2 r hr a hx
      have hpl : (entry st.S c ps).P[r]? = some st.S.P[r] := by rw [hPe]; exact List.getElem?_eq_getElem hr
      have ho : Outside q α a := fun i hi e => Pat.unlent hsq i ((hf.apart r _ hpl hn).2.2 a (by rw [show (entry st.S c ps).D r = st.S.D r from ite_eq_right (show ¬ st.S.P.length ≤ r by omega)]; exact hx) i hi e)
      obtain ⟨y', g₁, g₂, -⟩ := hl.spares.rows a y hy ho
      exact .inl ⟨⟨hb₀, hx, fun _ e => by cases e; exact ⟨y, hy, ya⟩⟩, fun _ e => by cases e; exact ⟨y', g₁, g₂.trans ya⟩⟩
  | duty v =>
    obtain ⟨rfl, hx⟩ := hx
    by_cases hd : ∃ k < q.P.length, v = π k ∧ ¬ sameDue q V V' k
    · obtain ⟨k, hk₀, rfl, hn⟩ := hd
      have hk₁ : k < q'.P.length := by rw [c₁]; exact hk₀
      -- a bearer is a leaf that owes its end
      have hlk : isLeaf q'.P k ∧ V'.getD k none = some 49 := by
        obtain ⟨hu, l, hl', he⟩ := owing_iff.1 hx.1
        have hs : Sites q'.P π st'.S.P := eP ▸ hq.sites
        obtain ⟨t, ht, rfl⟩ := (hs.region (parents_before hw') hk₁).1 hl'
        obtain ⟨g₁, g₂, g₃⟩ := mem_footprint.1 ht
        have hp := (hs.part (parents_before hw') hk₁).2 ⟨t, rfl, g₃⟩
        have e : t = k := Classical.byContradiction fun hne => hx.2 (π t) hp (fun e => hne (hq.injP t g₁ k hk₁ e))
          (owing_iff.2 ⟨usable_of_partOf hw' _ _ _ (Nat.lt_succ_self _) hp hu, π t, (hs.region (parents_before hw') g₁).2 ⟨t, mem_footprint.2 ⟨g₁, g₂, g₁, .inl rfl⟩, rfl⟩, he⟩)
        subst e
        exact ⟨g₂, (hV'.due hν g₁ g₂).1 he⟩
      obtain ⟨R, hR, h₁, h₂⟩ := (c₆ k hk₁ hlk.1 hlk.2).resolve_left hn
      exact .inr (decl rfl ⟨R, hR, by rw [h₁], h₂, by rw [h₁]⟩)
    · exact .inl ⟨⟨hb₀, ⟨rfl, bearer hr (fun k hk₀ e => Classical.byContradiction fun hn => hd ⟨k, hk₀, e, hn⟩) hx⟩, nofun⟩, nofun⟩
  | pin o =>
    obtain ⟨ob, h₁, h₂, h₃, h₄⟩ := hx
    exact .inl ⟨⟨hb₀, ⟨ob, by rw [← hl.spares.pins]; exact h₁, h₂, (hl.grown.1.leaf hr).1 h₃, h₄⟩, nofun⟩, nofun⟩
  | indirect | parent => exact hx.elim

/-- **The bound covers what the call leaves** (B4.7.2; B6.9.4), for every place and every context of the state of the caller. -/
theorem Left.covers (hl : Left q q' α π α' c st st') (hk : Calm c st) (hc : st.S.stk c ≠ []) (hf : Fit q α π (entry st.S c ps) c) (hps : ∀ a ∈ ps, ∃ i, q.Inner i ∧ a = α i) (hν : Reads ν) (hV : Contents q π ν V st) (hV' : Contents q' π ν V' st')
    (hcv : q.covered q' V V' Rs) : Covers Θf (allowed Rs α π st) st st' := by
  obtain ⟨h₁, h₂⟩ := hl.stays hk hc hf hps hν hV hV' hcv
  refine ⟨fun u r x hu hb hx => (h₂ u r x hu hb hx).imp_left fun ⟨g₁, g₂⟩ => ⟨g₁.belongs, ?_⟩, fun d _ hd _ => absurd (h₁ d hd.1) hd.2⟩
  cases x with
  | anchor a => exact ⟨a, g₁.own, by unfold Renewed; rw [List.find?_cons_of_pos (by simpa using g₂ a rfl)]⟩
  | _ => exact g₁.own

/-- The same coverage, for the operations of the call. -/
theorem Left.covers_own (hl : Left q q' α π α' c st st') (hk : Calm c st) (hc : st.S.stk c ≠ []) (hf : Fit q α π (entry st.S c ps) c) (hps : ∀ a ∈ ps, ∃ i, q.Inner i ∧ a = α i) (hν : Reads ν) (hV : Contents q π ν V st) (hV' : Contents q' π ν V' st')
    (hcv : q.covered q' V V' Rs) {B : Allowance} (hB : ∀ s x, allowed Rs α π st s x → B s x) {l : Past Θf Empty} : CoversOwn Θf B st l st' :=
  have ⟨h₁, h₂⟩ := hl.stays hk hc hf hps hν hV hV' hcv
  ⟨fun u r x hu hb hx => (h₂ u r x hu hb hx).imp_right fun ⟨v, g₁, g₂, x', g₃, g₄⟩ => .inr ⟨v, g₁, g₂, x', g₃, hB _ _ g₄⟩, fun d _ hd _ _ => absurd (h₁ d hd.1) hd.2⟩

end

end Ern.Corpus.ControlFlow.Roles
