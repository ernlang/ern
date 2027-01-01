import Ern.Corpus.ControlFlowContracted
import Ern.ControlFlow.Callable

/-!
# Control flow corpus: the integrity of the environments of the patterns (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.7.1. A public contract on roles names the environment that a callable receives. Here a finite check on the pattern of a case gives the integrity of this environment in any state that contains the pattern, before the call and after it.

* `Stock`, `Stock.schema`: a schema whose parts are scalars, pointer fields and resources with a duty; the only dependences that an instance has are those of its pointer fields and its duties;
* `Pat.stocks`, `stocks_whole`: the check, and what it gives;
* `Case.Keeps`, `Terms.callable`, `Terms.callable_pact`: the contract of the callable whose non-consuming invocations owe the integrity and the conditions of the use is the one on roles.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-! ## The schema -/

/-- The parts of an environment: its scalars, its pointer fields, and its resources, whose end is due. -/
structure Stock where
  shape : UnitShape
  scalars : List Nat := []
  grants : List Grant := []
  dues : List Nat := []

/-- The authority `a` is the one that a pointer field of the instance at `q` holds. -/
def Stock.Captured (E : Stock) (st : Shared) (q a : Nat) : Prop := ∃ g ∈ E.grants, ∃ l, E.shape.locate st.S.P q g.part = some l ∧ HeldBy st.S a l

/-- **The schema** (B6.7.1): each part is required; the scalars have the type of the scalars of the program; an instance holds the authorities of its pointer fields and no other one, with their origins and their leaves; its anchors are these authorities; it owns no storage, keeps no pin, and has the duties of its
resources only. -/
def Stock.schema (E : Stock) : Environment where
  shape := E.shape
  variations := [{ filled := E.scalars ++ E.dues, typed := fun k n => (k ∈ E.scalars → n < 49) ∧ (k ∈ E.dues → n = 49), grants := E.grants }]
  rests st q x := match x with
    | .holds a | .anchor a => E.Captured st q a
    | .origin b => ∃ a, E.Captured st q a ∧ b ∈ st.S.flat.ancs a
    | .direct l => ∃ a y, E.Captured st q a ∧ st.S.A[a]? = some y ∧ l ∈ y.footprint
    | .duty r => ∃ k ∈ E.dues, E.shape.locate st.S.P q k = some r
    | _ => False

/-! ## The finite check -/

/-- The scalars and the resources of the environment `e` are established, with contents of their types. -/
def Pat.fills (p : Pat) (V : List (Option Nat)) (E : Stock) (e : Nat) : Prop := ∀ k ∈ E.scalars ++ E.dues, ∃ r ∈ E.shape.locate p.P e k, (partOf p.P r e ∧ footprint p.P r = [r]) ∧ p.s.I r = .init ∧
  ∃ v ∈ V.getD r none, (k ∈ E.scalars → v ≠ 49 ∧ (v < 49 ∨ 50 ≤ v)) ∧ (k ∈ E.dues → v = 49)

/-- The pointer field `g` holds an authority of its mode on a place of the pattern. -/
def Pat.grants (p : Pat) (E : Stock) (e : Nat) (g : Grant) : Prop := g.target = leaf ∧ ∃ l ∈ E.shape.locate p.P e g.part, ∃ x < p.A.length, ∃ t < p.P.length, p.points x t leaf ∧ ∃ y ∈ p.A[x]?, y.origin.isSome = true ∧ y.mode = g.mode ∧ y.holder = .place l

/-- If the authority `y` is active and the part `r` holds it, then it is that of a pointer field. -/
def Pat.captured (p : Pat) (E : Stock) (e r : Nat) (y : Authority) : Prop := y.active = true ∧ y.holder = .place r → y.origin.isSome = true ∧ ∃ g ∈ E.grants, E.shape.locate p.P e g.part = some r

instance (p : Pat) (E : Stock) (e r : Nat) (y : Authority) : Decidable (p.captured E e r y) := by unfold Pat.captured; infer_instance

/-- An active authority that the part `r` holds is that of a pointer field. -/
def Pat.captures (p : Pat) (E : Stock) (e r : Nat) : Prop := ∀ i < p.A.length, p.ext ≤ i → ∀ y ∈ p.A[i]?, p.captured E e r y

/-- The anchors of the part `r` are active authorities that it holds. -/
def Pat.anchored (p : Pat) (r : Nat) : Prop := ∀ x ∈ p.s.D r, x < p.A.length ∧ p.ext ≤ x ∧ ∃ y ∈ p.A[x]?, y.active = true ∧ y.holder = .place r

instance (p : Pat) (r : Nat) : Decidable (p.anchored r) := by unfold Pat.anchored; infer_instance

/-- The parts of the environment have no other dependence than those of the schema. -/
def Pat.closes (p : Pat) (V : List (Option Nat)) (E : Stock) (e : Nat) : Prop := ∀ r < p.P.length, partOf p.P r e → p.anchored r ∧ p.captures E e r ∧ (isLeaf p.P r → V.getD r none = some 49 → ∃ k ∈ E.dues, E.shape.locate p.P e k = some r)

/-- The environment `e` of the pattern `p`, with the contents `V`, is one of the schema. -/
def Pat.stocks (p : Pat) (V : List (Option Nat)) (E : Stock) (e : Nat) : Prop :=
  (e < p.P.length ∧ p.s.Usable e ∧ HasShape p.P e E.shape ∧ p.bare e) ∧ p.fills V E e ∧ (∀ g ∈ E.grants, p.grants E e g) ∧ p.closes V E e

instance (o : Option Nat) (Q : Nat → Prop) [DecidablePred Q] : Decidable (∃ r ∈ o, Q r) := match o with
  | none => isFalse nofun
  | some r => if h : Q r then isTrue ⟨r, rfl, h⟩ else isFalse fun ⟨_, e, h'⟩ => by cases e; exact h h'

instance (o : Option Authority) (Q : Authority → Prop) [DecidablePred Q] : Decidable (∃ r ∈ o, Q r) := match o with
  | none => isFalse nofun
  | some r => if h : Q r then isTrue ⟨r, rfl, h⟩ else isFalse fun ⟨_, e, h'⟩ => by cases e; exact h h'

instance (p : Pat) (V : List (Option Nat)) (E : Stock) (e : Nat) : Decidable (p.fills V E e) := by unfold Pat.fills; infer_instance
instance (p : Pat) (E : Stock) (e : Nat) (g : Grant) : Decidable (p.grants E e g) := by unfold Pat.grants; infer_instance
instance (p : Pat) (E : Stock) (e r : Nat) : Decidable (p.captures E e r) := by unfold Pat.captures; infer_instance
instance (p : Pat) (V : List (Option Nat)) (E : Stock) (e : Nat) : Decidable (p.closes V E e) := by unfold Pat.closes; infer_instance
instance (p : Pat) (V : List (Option Nat)) (E : Stock) (e : Nat) : Decidable (p.stocks V E e) := by unfold Pat.stocks; infer_instance

section
variable {p : Pat} {α π ν : Nat → Nat} {st : Shared} {c : Nat} {ps : List Nat} {V : List (Option Nat)} {E : Stock} {e : Nat}

/-- No part of the environment owns a storage, whatever the state is (S1 §40). -/
theorem Fit.bare (h : Fit p α π S c) (hd : ∀ q r, parentOf S.P q = some r → r < q) {a : Nat} (ha : a < p.P.length) (hb : p.bare a) {r : Nat} : ¬ OwnedIn S.P (π a) r := by
  intro ho
  induction ho with
  | step _ _ _ ih => exact ih
  | @direct r o z hz hzo hp =>
    obtain ⟨k, rfl, hp'⟩ := (h.sites.part hd ha).1 hp
    by_cases hr : ∃ q < p.P.length, r = π q
    · obtain ⟨q, hq, rfl⟩ := hr
      obtain ⟨z', hz', -, hi, -, hx⟩ := h.spot q _ (List.getElem?_eq_getElem hq)
      cases hz.symm.trans hz'
      cases ho' : (p.P[q]).owner with
      | frame n =>
        rw [ho', hzo] at hi
        by_cases hn : n = 1
        · simp [Image, hn] at hi
        · exact (hx ⟨n, ho', hn⟩).2.2 k hp'.1 hzo
      | place o' =>
        rw [ho', hzo] at hi
        have e : π k = π o' := by simpa [Image] using hi
        have := h.injP k hp'.1 o' (h.owners q o' _ (List.getElem?_eq_getElem hq) ho') e
        subst this
        exact hb q hq _ (List.getElem?_eq_getElem hq) (by rw [ho']; exact hp')
    · exact (h.apart r z hz fun q hq e => hr ⟨q, hq, e⟩).2.1 k hp'.1 hzo

/-- The frame of an O6 is the current one (S1 §72). -/
theorem entry_live {S : SC} {c : Nat} {ps : List Nat} (hc : S.stk c ≠ []) : ((entry S c ps).view c).top ∈ (entry S c ps).frames := by
  have h : (entry S c ps).stk c = S.nF :: S.stk c := by have := PreservationAux.enter_stk (ps := ps) (ls := []) hc c; rwa [ite_eq_left rfl] at this
  rw [SC.view_top h]; exact SC.mem_frames_of (c := c) (by rw [h]; exact .head _)

/-- **The environment is whole** (B6.7.1) in every state that contains such a pattern, whatever the roles stand for: `ps` are the authorities that the frame yields at the O6. -/
theorem stocks_whole (hf : Fit p α π (entry st.S c ps) c) (hk : KInvCA st.S) (hc : st.S.stk c ≠ []) (hps : ∀ a ∈ ps, ∀ y, st.S.A[a]? = some y → ∃ n, y.holder = .frame n)
    (hV : Contents p π ν V st) (hν : Reads ν) (h : p.stocks V E e) : E.schema.Whole Θf st (π e) := by
  obtain ⟨⟨he, hu, hsh, hb⟩, hfill, hgr, hall⟩ := h
  have hPe : (entry st.S c ps).P = st.S.P := List.append_nil _
  have hw : WF3 st.S.flat := hk.1.1.2
  have hπ : ∀ {k}, k < p.P.length → π k < st.S.P.length := fun hk₀ => by have := hf.lenP _ hk₀; rwa [hPe] at this
  have hsites : Sites p.P π st.S.P := hPe ▸ hf.sites
  have hloc : ∀ k x, E.shape.locate p.P e k = some x → E.shape.locate st.S.P (π e) k = some (π x) ∧ x < p.P.length := fun k x hx => by
    obtain ⟨h₁, h₂⟩ := hsites.locate hf.order he (s := E.shape) _ k (Nat.lt_succ_self k)
    exact ⟨by rw [h₁, hx]; rfl, h₂ x hx⟩
  have hreg : ∀ {q}, q < p.P.length → ∀ l, l ∈ region st.S (π q) ↔ ∃ k ∈ footprint p.P q, π k = l := fun hq l => hsites.region (parents_before hw) hq
  -- the authority of a role that a place holds
  have row : ∀ {i y k}, p.ext ≤ i → p.A[i]? = some y → y.active = true → y.holder = .place k → ∃ z, st.S.A[α i]? = some z ∧ z.active = true ∧ z.mode = y.mode ∧ z.origin = y.origin.map α ∧ z.holder = .place (π k) ∧
      ∀ l, l ∈ z.footprint ↔ ∃ k ∈ y.footprint, k < p.P.length ∧ π k = l := fun {i y k} hi hy ya yh => by
    obtain ⟨z, hz, hza, hr⟩ := hf.row i y hi hy
    obtain ⟨h₁, h₂, -, h₄, -, h₆⟩ := hr ya
    have hlt : α i < st.S.A.length := by
      have := lt_of_getElem? hz; rwa [show (entry st.S c ps).A.length = st.S.A.length from by show (mapI _ 0 st.S.A ++ []).length = _; simp [length_mapI]] at this
    rw [show (entry st.S c ps).A[α i]? = _ from entered_get hlt] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := Option.map_eq_some_iff.1 hz
    rw [yh] at h₄
    by_cases hin : α i ∈ ps
    · rw [ite_eq_left hin] at h₄; cases (show Holder.frame _ = .place _ from h₄)
    · rw [ite_eq_right hin] at hza h₁ h₂ h₄ h₆; exact ⟨z₀, hz₀, hza.trans ya, h₁, h₂, h₄, h₆⟩
  -- an active authority that a part holds is that of a pointer field
  have held : ∀ {a : Nat} {y : Authority} {r : Nat}, st.S.A[a]? = some y → y.active = true → y.holder = .place r → partOf st.S.P r (π e) → E.Captured st (π e) a := fun {a y r} hy ya yh hp => by
    obtain ⟨k, rfl, hk'⟩ := (hsites.part (parents_before hw) he).1 hp
    have hin : a ∉ ps := fun hin => by obtain ⟨n, hn⟩ := hps a hin y hy; rw [yh] at hn; cases hn
    have hy' : (entry st.S c ps).A[a]? = some y := by
      rw [show (entry st.S c ps).A[a]? = _ from entered_get (lt_of_getElem? hy), hy]; simp [hin]
    by_cases hin : ∃ i, p.Inner i ∧ a = α i
    · obtain ⟨i, hi, rfl⟩ := hin
      obtain ⟨z, hz⟩ : ∃ z, p.A[i]? = some z := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨w, hw', hwa, hr⟩ := hf.row i z hi.1 hz
      cases hw'.symm.trans hy'
      have za : z.active = true := hwa.symm.trans ya
      obtain ⟨-, h₂, h₃, h₄, -⟩ := hr za
      have hh : z.holder = .place k := by
        cases hzh : z.holder with
        | frame n =>
          rcases h₃ n hzh with rfl | ⟨-, f, e⟩
          · rw [hzh, yh] at h₄; cases (show Holder.place _ = .frame _ from h₄)
          · rw [yh] at e; cases e
        | place t =>
          rw [hzh, yh] at h₄
          have h₄ : Holder.place (π k) = .place (π t) := h₄
          rw [hf.injP k hk'.1 t (hf.holders i t z hi.1 hz hzh) (by injection h₄)]
      obtain ⟨zo, g, hg, hl⟩ := (hall k hk'.1 hk').2.1 i hi.2 hi.1 z hz ⟨za, hh⟩
      exact ⟨g, hg, π k, (hloc _ _ hl).1, y, hy, ya, by rw [h₂]; cases ho : z.origin <;> simp_all, yh⟩
    · exact absurd yh ((hf.shut a _ hy' ya fun i hi e => hin ⟨i, hi, e⟩).2.2 k hk'.1)
  have belongs : ∀ {r}, Belongs st.S (π e) r → partOf st.S.P r (π e) := fun h => h.resolve_right fun h => hf.bare (hPe.symm ▸ parents_before hw) he hb (hPe.symm ▸ h)
  refine ⟨(entry_usable hk hc).1 (hf.usable (entry_live hc) hu), hsites.hasShape (parents_before hw) hf.order he hsh, ⟨_, .head _, fun k hk₀ => ?_, fun g hg => ?_⟩, fun x hx => ?_, trivial⟩
  · obtain ⟨r, hr, ⟨-, hfp⟩, hi, v, hv, h₁, h₂⟩ := hfill k hk₀
    obtain ⟨hl, hr'⟩ := hloc k r hr
    refine ⟨π r, hl, fun l hl => ?_⟩
    obtain ⟨t, ht, rfl⟩ := (hreg hr' l).1 hl
    rw [hfp] at ht; cases List.mem_singleton.1 ht
    have hlf : isLeaf p.P r := (mem_footprint.1 (show r ∈ footprint p.P r by rw [hfp]; exact .head _)).2.1
    refine ⟨?_, fun _ => ⟨ν v, ?_, fun hs => ?_, fun hd => ?_⟩⟩
    · have := hf.init r hr' hlf
      rw [show (entry st.S c ps).I (π r) = st.S.I (π r) from ite_eq_right (show ¬ st.S.P.length ≤ π r by have := hπ hr'; omega)] at this
      exact this.trans hi
    · have := hV r hr' hlf
      rw [show V.getD r none = some v from hv] at this; exact this
    · obtain ⟨h₁, h₂⟩ := h₁ hs
      have := hν v
      split at this <;> omega
    · rw [h₂ hd]; exact hν.lit (by decide)
  · obtain ⟨htg, l, hl, x, hx, t, ht, hpt, y, hy, yo, ym, yh⟩ := hgr g hg
    obtain ⟨hpi, -, hm, -, hfp⟩ := hpt
    have hy : p.A[x]? = some y := hy
    rw [hy] at hm
    obtain ⟨ya, hm⟩ := hm
    obtain ⟨z, hz, za, zm, zo, zh, zf⟩ := row hpi.1 hy ya yh
    refine ⟨π l, α x, π t, z, (hloc _ _ hl).1, ⟨z, hz, za, by rw [zo]; cases ho : y.origin <;> simp_all, zh⟩, hz, zm.trans ym, ?_, trivial⟩
    have hc₁ : footprint st.S.P (π t) = [π t] ∨ True := .inr trivial
    have hlf : isLeaf p.P t := (mem_footprint.1 (show t ∈ footprint p.P t by rw [hfp]; exact .head _)).2.1
    rw [htg]
    refine (pointee_iff hw hz).2 ⟨hπ ht, fun u => ?_, (hasShape_iff (parents_before hw) (hπ ht)).2 ⟨by decide, shaped_leaf ((hsites.leaf ht).2 hlf) (hπ ht)⟩⟩
    rw [zf, hreg ht]
    constructor
    · rintro ⟨k, h₁, h₂, rfl⟩; exact ⟨k, (hm k h₂).1 h₁, rfl⟩
    · rintro ⟨k, h₁, rfl⟩; exact ⟨k, (hm k (region_lt h₁)).2 h₁, region_lt h₁, rfl⟩
  · cases x with
    | holds a => obtain ⟨y, r, hy, ya, yh, hb⟩ := hx; exact held hy ya yh (belongs hb)
    | origin b => obtain ⟨a, y, r, hy, ya, yh, hb, hx⟩ := hx; exact ⟨a, held hy ya yh (belongs hb), hx⟩
    | direct l => obtain ⟨a, y, r, hy, ya, yh, hp, hx⟩ := hx; exact ⟨a, y, held hy ya yh hp, hy, hx⟩
    | indirect l => obtain ⟨a, y, r, hy, ya, yh, hp, hx⟩ := hx; exact hf.bare (hPe.symm ▸ parents_before hw) he hb (hPe.symm ▸ hp)
    | owns r => exact hf.bare (hPe.symm ▸ parents_before hw) he hb (hPe.symm ▸ hx.1)
    | anchor b =>
      obtain ⟨r, hr, hx⟩ := hx
      obtain ⟨k, rfl, hp⟩ := (hsites.part (parents_before hw) he).1 (belongs hr)
      have := (hf.deps k hp.1).1 b
      rw [show (entry st.S c ps).D (π k) = st.S.D (π k) from ite_eq_right (show ¬ st.S.P.length ≤ π k by have := hπ hp.1; omega)] at this
      obtain ⟨x, hx', rfl⟩ := this.1 hx
      obtain ⟨-, hxe, y, hy, ya, yh⟩ := (hall k hp.1 hp).1 x hx'
      obtain ⟨z, hz, za, -, -, zh, -⟩ := row hxe hy ya yh
      exact held hz za zh ((hsites.part (parents_before hw) he).2 ⟨k, rfl, hp⟩)
    | duty r =>
      obtain ⟨hr, hb'⟩ := hx
      obtain ⟨k, rfl, hp⟩ := (hsites.part (parents_before hw) he).1 (belongs hr)
      obtain ⟨-, l, hl, hx⟩ := owing_iff.1 hb'.1
      obtain ⟨t, ht, rfl⟩ := (hreg hp.1 l).1 hl
      have hlf := (mem_footprint.1 ht).2.1
      have htp : partOf p.P t k := (mem_footprint.1 ht).2.2
      have hte : t = k := Classical.byContradiction fun hne => hb'.2 (π t) ((hsites.part (parents_before hw) hp.1).2 ⟨t, rfl, htp⟩) (fun e => hne (hf.injP t htp.1 k hp.1 e))
        (owing_iff.2 ⟨usable_of_partOf hw _ (π t) (π k) (Nat.lt_succ_self _) ((hsites.part (parents_before hw) hp.1).2 ⟨t, rfl, htp⟩) (owing_iff.1 hb'.1).1, π t, (hreg htp.1 _).2 ⟨t, mem_footprint.2 ⟨htp.1, hlf, htp.1, .inl rfl⟩, rfl⟩, hx⟩)
      subst hte
      obtain ⟨d, hd, hl⟩ := (hall t hp.1 hp).2.2 hlf ((hV.due hν hp.1 hlf).1 hx)
      exact ⟨d, hd, (hloc _ _ hl).1⟩
    | pin o =>
      obtain ⟨ob, ho, oa, l, hl, r, hr, hlr⟩ := hx
      obtain ⟨k, rfl, hp⟩ := (hsites.part (parents_before hw) he).1 (belongs hr)
      obtain ⟨t, ht, rfl⟩ := (hreg hp.1 l).1 hlr
      have h₁ : st.S.flat.pin (π t) = false := hf.pins t (region_lt ht)
      have h₂ : st.S.flat.pin (π t) = true := List.any_eq_true.2 ⟨ob, List.mem_of_getElem? ho, by simp [oa, hl]⟩
      rw [h₁] at h₂; cases h₂
    | parent => exact hx

end

/-! ## The callable (B6.1.1; B6.7.1) -/

/-- The case names the environment that it receives, which is whole. -/
def Case.Brings (C : Case) (E : Stock) : Prop := ∃ e ∈ C.t.receiver, C.q.stocks C.V E e

instance (C : Case) (E : Stock) : Decidable (C.Brings E) := by unfold Case.Brings; infer_instance

/-- The case leaves whole the environment that it receives, with the same contents. -/
def Case.Keeps (C : Case) (E : Stock) : Prop := C.q'.P = C.q.P ∧ ∃ e ∈ C.t.receiver, C.q'.stocks C.V' E e ∧ ∀ k ∈ footprint C.q.P e, C.V'.getD k none = C.V.getD k none

instance (C : Case) (E : Stock) : Decidable (C.Keeps E) := by unfold Case.Keeps; infer_instance

/-- What a use asks of a whole environment: some case of the contract receives it, with the contents that its leaves have. -/
def Terms.takes (T : Terms) (st : Shared) (e : Nat) : Prop := ∃ C ∈ T.cases, ∃ r : Sense, ∃ k ∈ C.t.receiver, e = r.q k ∧ Reads r.v ∧ ∀ l ∈ footprint C.q.P k, ∀ v ∈ C.V.getD l none, st.V (r.q l) = some (r.v v)

/-- **The contract of the callable** (B6.1.1): the integrity of its environment by the schema `E`, what a use asks of it, and the relations of the cases. -/
def Terms.callable (T : Terms) (E : Stock) : Callable Θf Empty where
  sig := T.sig
  env := E.schema
  Param := T.pact.Param
  use _ := T.takes
  args := T.pact.pre
  during := T.pact.during
  halts := T.pact.halts
  post := T.pact.post
  bound := T.pact.bound

theorem receiver_on (t : Entering) (r : Sense) : (t.on r).receiver = t.receiver.map r.q := by
  unfold Entering.receiver Entering.on
  simp only [List.find?_map, Function.comp_def]
  cases t.args.find? fun v => decide (v.1 = 0) with
  | none => rfl
  | some v => cases hv : v.2 <;> simp [LVal.on, LVal.desig?, hv]

/-- The precondition of a case gives the integrity of the environment that it receives (B6.7.1). -/
theorem Case.brought {C : Case} {E : Stock} {r : Sense} {g : Sig} {c : Nat} {t : Entering} {st : Shared} (h : C.Brings E) (ho : Offered C r g c t st) : ∃ e ∈ C.t.receiver, C.q.stocks C.V E e ∧ t.receiver = some (r.q e) ∧ E.schema.Whole Θf st (r.q e) := by
  obtain ⟨e, he, h₁⟩ := h
  obtain ⟨B, hB⟩ := live_stack ho.live ho.calm.alone
  exact ⟨e, he, h₁, by rw [ho.args, receiver_on, Option.mem_def.1 he]; rfl, stocks_whole ho.seen ho.calm.kernel (by rw [hB]; nofun) (fun a ha y hy => ⟨_, ho.yielded a ha y hy⟩) ho.contents ho.reads h₁⟩

/-- An environment with a resource can bear a duty (B6.8.2): the state of an entry shows it. -/
theorem Terms.burdened {T : Terms} {E : Stock} (h : ∀ C ∈ T.cases, C.Brings E) (hd : E.dues ≠ []) {lam : Nat × Sense} {c : Nat} {t : Entering} {st : Shared} (hp : T.pact.pre lam c t st) : E.schema.Burdened Θf := by
  obtain ⟨C, hC, ho⟩ := hp
  obtain ⟨e, -, h₁, -, hw⟩ := Case.brought (h C (List.mem_of_getElem? hC)) ho
  obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ hd
  obtain ⟨r, -, ⟨hp, hfp⟩, -, v, hv, -, h₂⟩ := h₁.2.1 k (List.mem_append_right _ hk)
  have hPe : (entry st.S c (t.ceded T.sig)).P = st.S.P := List.append_nil _
  have hs : Sites C.q.P lam.2.q st.S.P := hPe ▸ ho.seen.sites
  have hker : WF3 st.S.flat := ho.calm.kernel.1.1.2
  have hpart := (hs.part (parents_before hker) h₁.1.1).2 ⟨r, rfl, hp⟩
  have hrf : r ∈ footprint C.q.P r := by rw [hfp]; exact .head _
  have hcv := ho.contents r hp.1 (mem_footprint.1 hrf).2.1
  rw [Option.mem_def.1 hv, h₂ hk] at hcv
  exact ⟨st, _, _, hw, .inl hpart, owing_iff.2 ⟨usable_of_partOf hker _ _ _ (Nat.lt_succ_self _) hpart hw.usable, _, (hs.region (parents_before hker) hp.1).2 ⟨r, hrf, rfl⟩, by rw [hcv, ho.reads.lit (by decide)]⟩⟩

/-- **The contract on roles is the one of the callable** (B6.7.1), if each case brings a whole environment and, for a function that does not consume its receiver, keeps it: the precondition gives the integrity of what it receives, and the relation that of what it leaves, on each outcome. -/
theorem Terms.callable_pact {T : Terms} {E : Stock} (h : ∀ C ∈ T.cases, C.Brings E) (h' : T.sig.consumes = false → ∀ C ∈ T.cases, C.Keeps E) : (T.callable E).contract = T.pact := by
  have pre : ∀ lam c t st, T.pact.pre lam c t st → ∃ q, t.receiver = some q ∧ E.schema.Whole Θf st q ∧ T.takes st q := fun lam c t st ⟨C, hC, ho⟩ => by
    obtain ⟨e, he, h₁, h₂, h₃⟩ := Case.brought (h C (List.mem_of_getElem? hC)) ho
    refine ⟨_, h₂, h₃, C, List.mem_of_getElem? hC, lam.2, e, he, rfl, ho.reads, fun l hl v hv => ?_⟩
    have := ho.contents l (region_lt hl) (mem_footprint.1 hl).2.1
    rwa [Option.mem_def.1 hv] at this
  have post : T.sig.consumes = false → ∀ lam c t st i h' st', T.pact.post lam c t st i h' st' → ∃ q, t.receiver = some q ∧ E.schema.Whole Θf st' q ∧ T.takes st' q := fun hc lam c t st i _ st' ⟨C, hC, ht, _, hr⟩ => by
    obtain ⟨hP, e, he, h₂, h₃⟩ := h' hc C (List.mem_of_getElem? hC)
    obtain ⟨α', hL⟩ := hr.left
    obtain ⟨B, hB⟩ := live_stack hr.live hL.calm.alone
    refine ⟨lam.2.q e, by rw [ht, receiver_on, Option.mem_def.1 he]; rfl, stocks_whole hL.fit hL.calm.kernel (by rw [hB]; nofun) (fun _ h => nomatch h) hr.contents hr.reads h₂, C, List.mem_of_getElem? hC, lam.2, e, he, rfl, hr.reads, fun l hl v hv => ?_⟩
    have := hr.contents l (by rw [hP]; exact region_lt hl) (by rw [hP]; exact (mem_footprint.1 hl).2.1)
    rwa [h₃ l hl, Option.mem_def.1 hv] at this
  have e₁ : (T.callable E).contract.pre = T.pact.pre := by
    funext lam c t st; exact propext ⟨fun h => h.2, fun hp => ⟨pre lam c t st hp, hp⟩⟩
  have e₂ : (T.callable E).contract.post = T.pact.post := by
    funext lam c t st i h' st'; exact propext ⟨fun h => h.1, fun hp => ⟨hp, fun hc => (post hc lam c t st i h' st' hp).imp fun q h => ⟨h.1, h.2.1, lam, h.2.2⟩⟩⟩
  show (⟨_, _, (T.callable E).contract.pre, _, _, (T.callable E).contract.post, _, _⟩ : Pact Θf Empty) = _
  rw [e₁, e₂]; rfl

end Ern.Corpus.ControlFlow.Roles
