import Ern.Corpus.ControlFlowSpared
import Ern.ControlFlow.Escape

/-!
# Control flow corpus: the O7 on a pattern of roles (test module)

* `Here.exits`: the O7 of a callee is legal, if no content of its frame owes its end (S1 §73);
* `Here.leave`: the state after it contains the pattern that remains, seen from a frame that holds nothing (`entry` without parameter): the public outcome of the call. A derived authority that survives has for origin the first one of its chain that survives (S1 §73.4; B6.10.3);
* `Here.exit_spares`: what is no role is the same.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable {p q : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-! ## The frame of a role -/

/-- The places of the current frame are the roles that the pattern puts in it. -/
theorem Fit.framed (h : Fit p α π st.S c) {r : Nat} (hr : FrameOf st.S.flat r (st.S.view c).top) : ∃ k < p.P.length, r = π k ∧ FrameOf p.s k 1 := by
  generalize hf : (st.S.view c).top = f at hr
  induction hr with
  | @frame r f z hz ho =>
    subst hf
    by_cases hin : ∃ k < p.P.length, r = π k
    · obtain ⟨k, hk, rfl⟩ := hin
      obtain ⟨z', hz', -, hi, -⟩ := h.spot k _ (List.getElem?_eq_getElem hk)
      cases (show st.S.P[π k]? = some z from hz).symm.trans hz'
      refine ⟨k, hk, rfl, ?_⟩
      cases ho' : (p.P[k]).owner with
      | frame n =>
        rw [ho', ho] at hi
        by_cases hn : n = 1
        · subst hn; exact .frame (List.getElem?_eq_getElem hk) ho'
        · simp [Image, hn] at hi
      | place => rw [ho', ho] at hi; cases (show Holder.frame _ = .place _ from hi)
    · exact absurd ho (h.apart r z hz fun k hk e => hin ⟨k, hk, e⟩).1
  | @place r o' f z hz ho _ ih =>
    obtain ⟨k', hk', rfl, hp⟩ := ih hf
    by_cases hin : ∃ k < p.P.length, r = π k
    · obtain ⟨k, hk, rfl⟩ := hin
      obtain ⟨z', hz', -, hi, -, hx⟩ := h.spot k _ (List.getElem?_eq_getElem hk)
      cases (show st.S.P[π k]? = some z from hz).symm.trans hz'
      refine ⟨k, hk, rfl, ?_⟩
      cases ho' : (p.P[k]).owner with
      | frame n =>
        rw [ho', ho] at hi
        by_cases hn : n = 1
        · subst hn; cases (show Holder.place _ = .frame _ from hi)
        · exact absurd ho ((hx ⟨n, ho', hn⟩).2.2 k' hk')
      | place o'' =>
        rw [ho', ho] at hi
        have e : π k' = π o'' := by simpa [Image] using hi
        have := h.injP k' hk' o'' (h.owners k o'' _ (List.getElem?_eq_getElem hk) ho') e
        subst this
        exact .place (List.getElem?_eq_getElem hk) ho' hp
    · exact absurd ho ((h.apart r z hz fun k hk e => hin ⟨k, hk, e⟩).2.1 k' hk')

theorem Fit.framed_role (h : Fit p α π st.S c) {k : Nat} (hk : k < p.P.length) : FrameOf st.S.flat (π k) (st.S.view c).top ↔ p.s.pframe k = some 1 := by
  constructor
  · intro hr
    obtain ⟨k', hk', e, hp⟩ := h.framed hr
    rw [h.injP k hk k' hk' e]; exact pframe_iff.2 hp
  · exact fun hp => pframe_iff.1 (h.frame (pframe_iff.1 hp))

/-! ## What survives (S1 §73.4) -/

/-- The role survives the frame: it is external, or a place that is not of the frame holds it, or it is a yielded one. -/
def Pat.outlasts (p : Pat) (i : Nat) : Prop := i < p.ext ∨ ∃ y ∈ p.A[i]?, y.active = true ∧ match y.holder with
  | .place k => p.s.pframe k ≠ some 1
  | .frame n => p.solo = false ∧ n ≠ 1

instance (p : Pat) (i : Nat) : Decidable (p.outlasts i) := by
  unfold Pat.outlasts
  refine @instDecidableOr _ _ _ ?_
  cases h : p.A[i]? with
  | none => exact isFalse nofun
  | some y =>
    refine @decidable_of_iff _ (y.active = true ∧ match y.holder with
      | .place k => p.s.pframe k ≠ some 1
      | .frame n => p.solo = false ∧ n ≠ 1) ⟨fun h => ⟨y, rfl, h⟩, fun ⟨_, e, h⟩ => by cases e; exact h⟩ (@instDecidableAnd _ _ _ ?_)
    split <;> infer_instance

/-- The holder of an active authority is live after the O7 exactly if it is another frame, or a place that is not of the frame. -/
theorem survives_iff (hk : KInvCA st.S) {f : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: rest) (hr : rest ≠ []) {b : Nat} {z : Authority} (hz : st.S.A[b]? = some z) (za : z.active = true) :
    Survives (st.S.view c) (st.S.view c).F.tail b ↔ (∀ g, z.holder = .frame g → g ≠ f) ∧ ∀ r, z.holder = .place r → ¬ FrameOf st.S.flat r f := by
  have hcall : (st.S.stk c).tail ≠ [] := by rw [hstk]; exact hr
  have hlive : st.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hpop := exitEffC_pop hk.1.1.1.nodup hcall
  rw [hstk] at hpop
  have htail : ∀ {h}, h ∈ (st.S.view c).F.tail ↔ h ∈ st.S.frames ∧ h ≠ f := fun {h} => (ReparentAux.Pop.view_tail hk.1.1.1.nodup hpop).trans (ReparentAux.Pop.mem_frames hk.1.1.1.nodup hpop)
  have hl := hk.1.1.2.holders b z hz za
  unfold Survives
  rw [show (st.S.view c).A[b]? = some z from hz]
  show z.active = true ∧ HolderLive _ z.holder ↔ _
  cases hh : z.holder with
  | frame g =>
    rw [hh] at hl
    exact ⟨fun h => ⟨fun g' e => by cases e; exact (htail.1 h.2).2, nofun⟩, fun h => ⟨za, htail.2 ⟨hl, h.1 g rfl⟩⟩⟩
  | place r =>
    rw [hh] at hl
    have hu : (st.S.view c).Usable r := (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F hlive).2 hl
    obtain ⟨h', k₁, k₂⟩ := hu.frameOf
    have k₁' : FrameOf st.S.flat r h' := (FrameOf.congr (s := st.S.flat) (s' := st.S.view c) rfl).1 k₁
    constructor
    · refine fun h => ⟨nofun, fun r' e hf => ?_⟩
      cases e
      obtain ⟨h'', m₁, m₂⟩ := S3.Usable.frameOf (s := { st.S.view c with F := (st.S.view c).F.tail }) h.2
      have m₁ : FrameOf st.S.flat r h'' := (FrameOf.congr (s := st.S.flat) (s' := { st.S.view c with F := (st.S.view c).F.tail }) rfl).1 m₁
      exact (htail.1 m₂).2 (m₁.det hf)
    · exact fun h => ⟨za, usable_in hu k₁ (htail.2 ⟨(SC.mem_view_F hlive).1 k₂, fun e => h.2 r rfl (e ▸ k₁')⟩)⟩

/-- An active authority that is no inner role survives the frame. -/
theorem Fit.outside_survives (h : Fit p α π st.S c) (hk : KInvCA st.S) {f : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: rest) (hr : rest ≠ []) {b : Nat} (hb : st.S.flat.Active b) (ho : Outside p α b) :
    Survives (st.S.view c) (st.S.view c).F.tail b := by
  obtain ⟨z, hz, za⟩ := hb
  have htop : (st.S.view c).top = f := SC.view_top hstk
  obtain ⟨-, h₂, h₃⟩ := h.shut b z hz za ho
  refine (survives_iff hk hstk hr hz za).2 ⟨fun g e e' => h₂ (by rw [e, e', htop]), fun r e hf => ?_⟩
  obtain ⟨k, hk', rfl, -⟩ := h.framed (by rw [htop]; exact hf)
  exact h₃ k hk' e

/-- An active role survives exactly if the pattern says so. -/
theorem Fit.outlasts (h : Fit p α π st.S c) (hk : KInvCA st.S) {f : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: rest) (hr : rest ≠ []) {i : Nat} (ha : p.ext ≤ i → p.s.Active i) :
    Survives (st.S.view c) (st.S.view c).F.tail (α i) ↔ p.outlasts i := by
  have htop : (st.S.view c).top = f := SC.view_top hstk
  by_cases hx : i < p.ext
  · exact ⟨fun _ => .inl hx, fun _ => h.outside_survives hk hstk hr (h.extern i hx).2 (h.outside_ext hx)⟩
  · obtain ⟨y, hy, ya⟩ := ha (Nat.le_of_not_lt hx)
    have hy : p.A[i]? = some y := hy
    obtain ⟨z, hz, hza, hrow⟩ := h.row i y (Nat.le_of_not_lt hx) hy
    obtain ⟨-, -, h₃, h₄, -⟩ := hrow ya
    rw [survives_iff hk hstk hr hz (hza.trans ya)]
    unfold Pat.outlasts
    rw [hy]
    cases hh : y.holder with
    | frame n =>
      rw [hh] at h₄
      by_cases hn : n = 1
      · subst hn
        have h₄ : z.holder = .frame (st.S.view c).top := h₄
        refine ⟨fun h' => absurd htop (h'.1 _ h₄), fun h' => h'.elim (fun h' => absurd h' hx) ?_⟩
        rintro ⟨_, e, -, h'⟩; cases e; rw [hh] at h'; exact absurd rfl h'.2
      · obtain ⟨hs, f', e⟩ := (h₃ n hh).resolve_left hn
        have h₄ : z.holder ≠ .frame (st.S.view c).top := by simpa [Image, hn] using h₄
        exact ⟨fun _ => .inr ⟨y, rfl, ya, by rw [hh]; exact ⟨hs, hn⟩⟩, fun _ => ⟨fun g e' eg => h₄ (by rw [e', eg, htop]), fun r e' => by rw [e] at e'; cases e'⟩⟩
    | place k =>
      rw [hh] at h₄
      have h₄ : z.holder = .place (π k) := h₄
      have hk' := h.holders i k y (Nat.le_of_not_lt hx) hy hh
      have hiff := h.framed_role hk'
      rw [htop] at hiff
      constructor
      · exact fun h' => .inr ⟨y, rfl, ya, by rw [hh]; exact fun e => h'.2 _ h₄ (hiff.2 e)⟩
      · rintro (h' | ⟨_, e, -, h'⟩)
        · exact absurd h' hx
        · cases e; rw [hh] at h'
          exact ⟨fun g e => (by rw [h₄] at e; cases e), fun r e => (by rw [h₄] at e; cases e; exact fun hf => h' (hiff.1 hf))⟩

/-- **The first origin that survives** is the role that the pattern gives (S1 §73.4). -/
theorem Fit.first (h : Fit p α π st.S c) (hk : KInvCA st.S) {f : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: rest) (hr : rest ≠ []) : ∀ n i, i < n → p.ext ≤ i → p.s.Active i → ∀ x, (p.s.ancs i).find? (fun j => decide (p.outlasts j)) = some x →
    firstSurv (st.S.view c) (st.S.view c).F.tail (st.S.flat.ancs (α i)) = some (α x) ∧ x < p.A.length
  | 0, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, i, hn, hi, ⟨y, hy, ya⟩, x, hx => by
    have hy : p.A[i]? = some y := hy
    obtain ⟨z, hz, hza, hrow⟩ := h.row i y hi hy
    obtain ⟨-, h₂, -, -, h₅, -⟩ := hrow ya
    have ho := Pat.org_row (p := p) hy
    cases hyo : y.origin with
    | none => rw [hyo] at ho; rw [show p.s.ancs i = [] from chain_none ho] at hx; cases hx
    | some t =>
      rw [hyo] at ho h₂
      have hlt := h.down.1 i t ho
      have htl := h₅ t hyo
      have hso : st.S.flat.org (α i) = some (α t) := by unfold S3.org; rw [show st.S.flat.A[α i]? = some z from hz]; exact h₂
      have hanc : st.S.flat.ancs (α i) = α t :: st.S.flat.ancs (α t) := chain_cons hso (hk.1.1.2.origins (α i) z (α t) hz h₂)
      rw [show p.s.ancs i = t :: p.s.ancs t from chain_cons ho hlt] at hx
      have hat : st.S.flat.Active (α t) := (hk.1.2.1.1.2.1 (α i) z (α t) hz h₂).elim fun v hv => ⟨v, hv.1, hv.2.2.2 (hza.trans ya)⟩
      have ha : p.ext ≤ t → p.s.Active t := fun ht => by
        obtain ⟨y', hy'⟩ : ∃ y, p.A[t]? = some y := ⟨_, List.getElem?_eq_getElem htl⟩
        obtain ⟨z', hz', hza', -⟩ := h.row t y' ht hy'
        obtain ⟨v, hv, va⟩ := hat
        cases (show st.S.A[α t]? = some v from hv).symm.trans hz'
        exact ⟨y', hy', hza'.symm.trans va⟩
      have hiff := h.outlasts hk hstk hr ha
      rw [hanc]
      unfold firstSurv
      by_cases hs : p.outlasts t
      · rw [List.find?_cons_of_pos (by simpa using hs)] at hx
        rw [List.find?_cons_of_pos (by simpa using hiff.2 hs)]
        cases hx; exact ⟨rfl, htl⟩
      · rw [List.find?_cons_of_neg (by simpa using hs)] at hx
        rw [List.find?_cons_of_neg (by simpa using fun e => hs (hiff.1 e))]
        have hte : p.ext ≤ t := Nat.le_of_not_lt fun e => hs (.inl e)
        exact h.first hk hstk hr n t (by omega) hte (ha hte) x hx

/-! ## The legality of the O7 (S1 §73) -/

/-- **The O7 of a callee is legal**, if no content of its frame owes its end. -/
theorem Here.exits (h : Here p α π st c) (hsolo : p.solo = true) {f g : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: g :: rest) (hd : ∀ k < p.P.length, p.s.pframe k = some 1 → isLeaf p.P k → st.V (π k) ≠ some 49) : Legal c (.exit : Demand Θf) st := by
  have hk := h.kernel
  have hf := h.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  have htop : (st.S.view c).top = f := SC.view_top hstk
  have hcall : (st.S.stk c).tail ≠ [] := by rw [hstk]; nofun
  refine exit_legal hk h.lib hstk (last_of_greatest (greatest_alone hk hstk (h.alone hsolo))) (fun j z h' hz za zo zh hne => ?_) (fun q hq hp l hl => ⟨?_, unpinnedF l⟩) fun q _ hq => ?_
  · rcases inside_or p α j with ⟨i, hi, rfl⟩ | hout
    · obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨z', hz', hza, hrow⟩ := hf.row i y hi.1 hy
      cases hz.symm.trans hz'
      obtain ⟨-, -, h₃, h₄, -⟩ := hrow (hza.symm.trans za)
      cases hh : y.holder with
      | frame n =>
        rw [hh, zh] at h₄; obtain rfl := (h₃ n hh).resolve_right fun h => by rw [hsolo] at h; cases h.1
        have h₄ : Holder.frame h' = .frame (st.S.view c).top := h₄
        exact absurd (Holder.frame.inj h₄) (by rw [htop]; exact hne)
      | place k => rw [hh, zh] at h₄; cases (show Holder.frame _ = .place _ from h₄)
    · obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.1 zo
      have hm : t ∈ st.S.flat.ancs j := by
        have : st.S.flat.org j = some t := by unfold S3.org; rw [show st.S.flat.A[j]? = some z from hz]; exact ht
        rw [show st.S.flat.ancs j = t :: st.S.flat.ancs t from chain_cons this (hw.origins j z t hz ht)]; exact .head _
      have hat : st.S.flat.Active t := (hk.1.2.1.1.2.1 j z t hz ht).elim fun v hv => ⟨v, hv.1, hv.2.2.2 za⟩
      exact ⟨t, hm, hf.outside_survives hk hstk nofun hat (hf.outside_chain hsolo hk _ j (Nat.lt_succ_self _) ⟨z, hz, za⟩ hout t hm)⟩
  · obtain ⟨k, hk', rfl, -⟩ := hf.framed (by rw [htop]; exact pframe_iff.1 hp)
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hk').1 hl
    exact hf.pins t (region_lt ht)
  · obtain ⟨hu, hn⟩ : st.S.flat.Usable q ∧ ¬ (exitEffC st.S c).flat.Usable q := hq.resolve_left id
    have hpop := exitEffC_pop hk.1.1.1.nodup hcall
    rw [hstk] at hpop
    have hfq : FrameOf st.S.flat q f := Classical.byContradiction fun hne => hn (by
      obtain ⟨h', k₁, k₂⟩ := hu.frameOf
      have hne' : h' ≠ f := fun e => hne (e ▸ k₁)
      exact S3.Usable.mono (s := (exitEffC st.S c).flat) (s' := { st.S.flat with F := (exitEffC st.S c).frames }) rfl (fun _ h => h) (fun _ h => h) (usable_in hu k₁ ((ReparentAux.Pop.mem_frames hk.1.1.1.nodup hpop).2 ⟨k₂, hne'⟩)))
    obtain ⟨k, hk', rfl, hpk⟩ := hf.framed (by rw [htop]; exact hfq)
    show ∀ v ∈ ((region st.S (π k)).map fun l => (l, st.V l)).map (·.2), v ≠ some 49
    intro v hv
    obtain ⟨_, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨t, ht, rfl⟩ := (hf.region hk hk').1 hl
    refine hd t (region_lt ht) ((hf.framed_role (region_lt ht)).1 ?_) (mem_footprint.1 ht).2.1
    obtain ⟨a', b', h₂, h₃, h₄⟩ := hw.ownerOf (mem_footprint.1 hl).2.2
    rw [htop]
    cases hfq with
    | frame hz ho => cases (show st.S.P[π k]? = some b' from h₃).symm.trans hz; exact .frame h₂ (h₄.trans ho)
    | place hz ho hfo => cases (show st.S.P[π k]? = some b' from h₃).symm.trans hz; exact .place h₂ (h₄.trans ho) hfo

/-! ## The state after it -/

/-- What an O7 changes: the places keep their records, and a place stays usable if it is not of the frame. -/
theorem exit_facts (hk : KInvCA st.S) (hs : Succ c (.exit : Demand Θf) st o w st') {f g : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: g :: rest) :
    st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead ∧ st'.S.I = st.S.I ∧ st'.S.pins = st.S.pins ∧ st'.S.nF = st.S.nF ∧ st'.S.A.length = st.S.A.length ∧ st'.L = st.L ∧ (∀ d, st'.S.stk d = if d = c then g :: rest else st.S.stk d) ∧
      (∀ q, st'.S.flat.Usable q ↔ st.S.flat.Usable q ∧ ¬ FrameOf st.S.flat q f) ∧ (∀ q, st'.S.D q = (st.S.D q).map fun x => (firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x)).getD x) ∧
      (∀ b, st'.S.A[b]? = (st.S.A[b]?).map (exitG (st.S.view c) (st.S.view c).F.tail b)) ∧ ∀ l, (isLeaf st.S.P l → st.S.flat.Usable l → ¬ FrameOf st.S.flat l f) → st'.V l = st.V l := by
  have hcall : (st.S.stk c).tail ≠ [] := by rw [hstk]; nofun
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = exitEffC st.S c := hS
  have hpop := exitEffC_pop hk.1.1.1.nodup hcall
  rw [hstk] at hpop
  have hus : ∀ q, st'.S.flat.Usable q ↔ st.S.flat.Usable q ∧ ¬ FrameOf st.S.flat q f := fun q => by
    by_cases hq : q < st.S.P.length
    · refine (succ_usable hk hs hq).trans (and_congr_right fun _ => not_congr ?_)
      show FrameOf st.S.flat q ((st.S.stk c).headD 0) ↔ _
      rw [hstk]; rfl
    · constructor
      · intro hu; have := hu.lt; rw [hS] at this; exact absurd this hq
      · exact fun hu => absurd hu.1.lt hq
  refine ⟨by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, by rw [hS]; rfl, ?_, hs.2.2.2.2.1, fun d => ?_, hus, fun q => by rw [hS]; rfl, fun b => by rw [hS]; exact exit_A_get _ _, fun l hl => ?_⟩
  · rw [hS]; show (mapI _ 0 st.S.A).length = _; rw [length_mapI]
  · rw [hS, hpop.stk d, hstk]; rfl
  · refine (congrFun hs.2.2.2.1 l).trans (ite_eq_right ?_)
    rintro (hm | ⟨h₁, h₂, h₃⟩)
    · cases hm
    · have h₃ : ¬ (exitEffC st.S c).flat.Usable l := h₃
      rw [← hS] at h₃
      exact h₃ ((hus l).2 ⟨h₂, hl h₁ h₂⟩)

/-- What is no role is the same after the O7 (S1 §73). -/
theorem Here.exit_spares (h : Here p α π st c) (hsolo : p.solo = true) (hs : Succ c (.exit : Demand Θf) st o w st') {f g : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: g :: rest) : Spares p α π st st' := by
  have hk := h.kernel
  have hf := h.fit
  have htop : (st.S.view c).top = f := SC.view_top hstk
  obtain ⟨hP, hdd, hI, hpn, -, -, -, -, -, hD, hA, hV⟩ := exit_facts hk hs hstk
  refine ⟨fun b y hy ho => ⟨_, by rw [hA, hy]; rfl, ?_, fun ya => ?_⟩, fun r _ => by rw [hP], fun r hr hn => ⟨?_, by rw [hdd], by rw [hI], hV r fun _ _ hfr => ?_⟩, hpn⟩
  · by_cases ya : y.active = true
    · unfold exitG
      rw [ite_eq_left (hf.outside_survives hk hstk nofun ⟨y, hy, ya⟩ ho)]
      split <;> rfl
    · unfold exitG
      split
      · split <;> rfl
      · simpa using ya
  · unfold exitG
    rw [ite_eq_left (hf.outside_survives hk hstk nofun ⟨y, hy, ya⟩ ho)]
    cases hyo : y.origin with
    | none => rfl
    | some t =>
      have hat : st.S.flat.Active t := (hk.1.2.1.1.2.1 b y t hy hyo).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩
      have hso : (st.S.view c).org b = some t := by unfold S3.org; rw [show (st.S.view c).A[b]? = some y from hy]; exact hyo
      have hanc : (st.S.view c).ancs b = t :: (st.S.view c).ancs t := chain_cons hso (hk.1.1.2.origins b y t hy hyo)
      have hm : t ∈ st.S.flat.ancs b := show t ∈ (st.S.view c).ancs b by rw [hanc]; exact .head _
      have hst := hf.outside_survives hk hstk nofun hat (hf.outside_chain hsolo hk _ b (Nat.lt_succ_self _) ⟨y, hy, ya⟩ ho t hm)
      show { y with origin := firstSurv _ _ _ } = y
      rw [hanc]; unfold firstSurv; rw [List.find?_cons_of_pos (by simpa using hst), ← hyo]
  · rw [hD]
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
    have hst := hf.outside_survives hk hstk nofun (h.pinned.2 hsolo r hr x hx) fun i hi e => Pat.unlent hsolo i ((hf.apart r _ (List.getElem?_eq_getElem hr) hn).2.2 x hx i hi e)
    unfold firstSurv
    rw [List.find?_cons_of_pos (by simpa using hst)]; rfl
  · obtain ⟨k, hk', e, -⟩ := hf.framed (by rw [htop]; exact hfr)
    exact hn k hk' e

/-- The place `k` of `p` remains in `q`: it is not of the frame, nor owned by a place of the frame. -/
def Pat.staysSite (p q : Pat) (k : Nat) (y : Place) : Prop := (q.P[k]? = some y ∧ y.owner ≠ .frame 1 ∧ ∀ t < p.P.length, y.owner = .place t → t < q.P.length) ∧ p.s.pframe k ≠ some 1 ∧ q.s.dead k = p.s.dead k ∧ q.s.I k = p.s.I k

instance (p q : Pat) (k : Nat) (y : Place) : Decidable (p.staysSite q k y) := by unfold Pat.staysSite; infer_instance

/-- The owner is the frame, or a place that does not remain among the first `n` ones. -/
def goneFrom (n : Nat) : Holder → Prop
  | .frame f => f = 1
  | .place t => n ≤ t

instance (n : Nat) (h : Holder) : Decidable (goneFrom n h) := by cases h <;> unfold goneFrom <;> infer_instance

/-- The place `k` of `p` is a root of the frame, or a part of one, or it is in a storage that a place of the frame has owned; it has no dependence. -/
def Pat.endsSite (p q : Pat) (k : Nat) : Prop := (∀ y ∈ p.P[k]?, goneFrom q.P.length y.owner) ∧ p.s.D k = [] ∧ ∀ t ∈ parentOf p.P k, q.P.length ≤ t

instance (p q : Pat) (k : Nat) : Decidable (p.endsSite q k) := by unfold Pat.endsSite; infer_instance

/-- The places of `q` are the first ones of `p`, and are not of the frame; the other ones are of the frame, or of its storages. -/
def Pat.leavesSites (p q : Pat) : Prop := (q.P.length ≤ p.P.length ∧ ∀ k < q.P.length, ∀ y ∈ p.P[k]?, p.staysSite q k y) ∧ ∀ k < p.P.length, q.P.length ≤ k → p.endsSite q k

instance (p q : Pat) : Decidable (p.leavesSites q) := by unfold Pat.leavesSites; infer_instance

/-- The holder is a frame, or one of the first `n` places. -/
def heldBelow (n : Nat) : Holder → Bool
  | .place t => decide (t < n)
  | .frame _ => true

/-- The record `y` of `q` is what the O7 leaves of the record `z` of the role `ia[j]`: nothing is said of the mode nor of the holder of an authority that has ended. -/
def Pat.leavesRow (p q : Pat) (ia : List Nat) (j : Nat) (y z : Authority) : Prop := (y.active = true ↔ p.outlasts (ia.getD j 0)) ∧ heldBelow q.P.length y.holder = true ∧
    (y.active = true → (y.mode = z.mode ∧ y.holder = z.holder) ∧ (∀ k < p.P.length, k ∈ z.footprint ↔ k ∈ y.footprint ∧ k < q.P.length) ∧ match z.origin, y.origin with
      | none, none => True
      | some _, some t => t < q.A.length ∧ (p.s.ancs (ia.getD j 0)).find? (fun x => decide (p.outlasts x)) = some (ia.getD t 0)
      | _, _ => False)

instance (p q : Pat) (ia : List Nat) (j : Nat) (y z : Authority) : Decidable (p.leavesRow q ia j y z) := by
  unfold Pat.leavesRow
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableForall _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ ?_))))
  split <;> infer_instance

def Pat.leavesRows (p q : Pat) (ia : List Nat) : Prop := (∀ j < q.ext, j < q.A.length ∧ ia.getD j 0 < p.ext) ∧
  (∀ j < q.A.length, q.ext ≤ j → p.ext ≤ ia.getD j 0 ∧ ∀ y ∈ q.A[j]?, ∀ z ∈ p.A[ia.getD j 0]?, p.leavesRow q ia j y z) ∧ (∀ j < q.A.length, ∀ t ∈ q.s.org j, t < j) ∧
  ∀ i < p.A.length, p.ext ≤ i → p.outlasts i → ∃ j < q.A.length, q.ext ≤ j ∧ ia.getD j 0 = i

instance (p q : Pat) (ia : List Nat) : Decidable (p.leavesRows q ia) := by unfold Pat.leavesRows; infer_instance

/-- The anchors of the places that remain are roles that remain. -/
def Pat.leavesDeps (p q : Pat) (ia : List Nat) : Prop := ∀ k < q.P.length, (∀ x ∈ p.s.D k, p.outlasts x ∧ ∃ j ∈ q.s.D k, ia.getD j 0 = x) ∧ ∀ j ∈ q.s.D k, j < q.A.length ∧ ia.getD j 0 ∈ p.s.D k

instance (p q : Pat) (ia : List Nat) : Decidable (p.leavesDeps q ia) := by unfold Pat.leavesDeps; infer_instance

/-- The roles `ia` are roles of `p`, each once. -/
def Pat.chosen (p q : Pat) (ia : List Nat) : Prop := ∀ j < q.A.length, ia.getD j 0 < p.A.length ∧ ∀ j' < q.A.length, ia.getD j 0 = ia.getD j' 0 → j = j'

instance (p q : Pat) (ia : List Nat) : Decidable (p.chosen q ia) := by unfold Pat.chosen; infer_instance

/-- **What remains of the pattern `p` after the O7** is the pattern `q`: its places are the first ones, which are not of the frame, and its authority `j` is the role `ia[j]`. The new roles are listed, so none of the authorities that survive is hidden; a temporary one of the callee is not public, and is not in `q`. -/
def Pat.departs (p q : Pat) (ia : List Nat) : Prop := (p.solo = true ∧ q.solo = true) ∧ p.chosen q ia ∧ p.leavesSites q ∧ p.leavesRows q ia ∧ p.leavesDeps q ia

instance (p q : Pat) (ia : List Nat) : Decidable (p.departs q ia) := by unfold Pat.departs; infer_instance

/-- The state seen from a frame that holds nothing. -/
theorem entry_nil (S : SC) (c : Nat) : (entry S c []).P = S.P ∧ (∀ b : Nat, (entry S c []).A[b]? = S.A[b]?) ∧ (∀ l < S.P.length, (entry S c []).I l = S.I l ∧ (entry S c []).D l = S.D l ∧ (entry S c []).dead l = S.dead l) ∧ (entry S c []).pins = S.pins := by
  refine ⟨List.append_nil _, fun b => ?_, fun l hl => ⟨ite_eq_right (show ¬ S.P.length ≤ l by omega), ite_eq_right (show ¬ S.P.length ≤ l by omega), ite_eq_right (show ¬ S.P.length ≤ l by omega)⟩, rfl⟩
  show (mapI _ 0 S.A ++ [])[b]? = _
  rw [List.append_nil, getElem?_mapI]
  cases S.A[b]? <;> simp

/-- A place is usable for the callee exactly if it was for its caller (S1 §72). -/
theorem entry_usable {S : SC} (hk : KInvCA S) {c : Nat} {ps : List Nat} (hc : S.stk c ≠ []) {r : Nat} : (entry S c ps).flat.Usable r ↔ S.flat.Usable r := by
  have hpush := PreservationAux.enter_push (ps := ps) (ls := []) hk.1.1.1 hc
  have hP : (entry S c ps).P = S.P := List.append_nil _
  constructor
  · intro h
    induction h with
    | @frame r f z hz hd ho hf =>
      have hz : S.P[r]? = some z := by rw [← hP]; exact hz
      have hr := lt_of_getElem? hz
      refine .frame hz (show S.dead r = false from (ite_eq_right (show ¬ S.P.length ≤ r by omega)).symm.trans hd) ho (((hpush.mem f).1 hf).resolve_left fun e => ?_)
      exact absurd (hk.1.1.2.owners.1 r z f hz ho) (by rw [e]; exact Nat.lt_irrefl _)
    | @place r o' z hz hd ho _ ih =>
      have hz : S.P[r]? = some z := by rw [← hP]; exact hz
      have hr := lt_of_getElem? hz
      exact .place hz (show S.dead r = false from (ite_eq_right (show ¬ S.P.length ≤ r by omega)).symm.trans hd) ho ih
  · intro h
    induction h with
    | @frame r f z hz hd ho hf =>
      have hr : r < S.P.length := lt_of_getElem? hz
      exact .frame (by show (entry S c ps).P[r]? = _; rw [hP]; exact hz) (show (if S.P.length ≤ r then false else S.dead r) = false by rw [ite_eq_right (by omega)]; exact hd) ho ((hpush.mem f).2 (.inr hf))
    | @place r o' z hz hd ho _ ih =>
      have hr : r < S.P.length := lt_of_getElem? hz
      exact .place (by show (entry S c ps).P[r]? = _; rw [hP]; exact hz) (show (if S.P.length ≤ r then false else S.dead r) = false by rw [ite_eq_right (by omega)]; exact hd) ho ih

/-- **The state after the O7 contains the pattern that remains** (S1 §73). -/
theorem Here.leave (h : Here p α π st c) (hs : Succ c (.exit : Demand Θf) st o w st') {f g : Nat} {rest : List Nat} (hstk : st.S.stk c = f :: g :: rest) {ia : List Nat} (hp : p.departs q ia) :
    Fit q (fun j => α (ia.getD j 0)) π (entry st'.S c []) c := by
  obtain ⟨⟨hsolo, hsq⟩, h₁, ⟨⟨h₂, h₃⟩, h₄⟩, ⟨h₅, h₆, h₇, h₁₀⟩, h₉⟩ := hp
  have hk := h.kernel
  have hf := h.fit
  have hw : WF3 st.S.flat := hk.1.1.2
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have htop : (st.S.view c).top = f := SC.view_top hstk
  obtain ⟨hP, hdd, hI, hpn, hnF, hlA, -, hstk', hus, hD, hA, hV⟩ := exit_facts hk hs hstk
  obtain ⟨eP, eA, eC, ep⟩ := entry_nil st'.S c
  have hc' : st'.S.stk c ≠ [] := by rw [hstk', ite_eq_left rfl]; nofun
  have etop : ((entry st'.S c []).view c).top = st.S.nF := (entered_top hc').trans hnF
  have hlen : ∀ {k}, k < q.P.length → k < p.P.length := fun hk => Nat.lt_of_lt_of_le hk h₂
  have hlS : ∀ {k}, k < q.P.length → π k < st'.S.P.length := fun hk => by rw [hP]; exact hf.lenP _ (hlen hk)
  have at' : ∀ {k}, k < q.P.length → ∃ y, p.P[k]? = some y ∧ q.P[k]? = some y ∧ y.owner ≠ .frame 1 ∧ (∀ t < p.P.length, y.owner = .place t → t < q.P.length) ∧ p.s.pframe k ≠ some 1 ∧ q.s.dead k = p.s.dead k ∧ q.s.I k = p.s.I k := fun {k} hk =>
    have ⟨⟨g₁, g₂, g₃⟩, g₄, g₅, g₆⟩ := h₃ k hk _ (List.getElem?_eq_getElem (hlen hk))
    ⟨_, List.getElem?_eq_getElem (hlen hk), g₁, g₂, g₃, g₄, g₅, g₆⟩
  have hpar : ∀ {k}, k < q.P.length → parentOf q.P k = parentOf p.P k := fun hk => by
    obtain ⟨y, e₁, e₂, -⟩ := at' hk
    unfold parentOf; rw [e₁, e₂]
  have hlf : ∀ {k}, k < q.P.length → isLeaf q.P k → isLeaf p.P k := fun {k} hk hl r hr e => by
    rcases Nat.lt_or_ge r q.P.length with hr' | hr'
    · exact hl r hr' ((hpar hr').trans e)
    · have := (h₄ r hr hr').2.2 k e; omega
  have away : ∀ {k}, k < q.P.length → ¬ FrameOf st.S.flat (π k) f := fun hk hfr => by
    obtain ⟨_, _, _, _, _, hne, _⟩ := at' hk
    exact hne ((hf.framed_role (hlen hk)).1 (by rw [htop]; exact hfr))
  -- an authority that is active after the O7
  have act : ∀ {b y'}, (entry st'.S c []).A[b]? = some y' → y'.active = true → ∃ y, st.S.A[b]? = some y ∧ y.active = true ∧ Survives (st.S.view c) (st.S.view c).F.tail b ∧ y'.mode = y.mode ∧ y'.footprint = y.footprint ∧ y'.holder = y.holder ∧ (y.origin = none → y'.origin = none) ∧
      ∀ t, y.origin = some t → y'.origin = firstSurv (st.S.view c) (st.S.view c).F.tail (st.S.flat.ancs b) := fun {b y'} hy' ya' => by
    rw [eA, hA] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    have hsv : Survives (st.S.view c) (st.S.view c).F.tail b := Classical.byContradiction fun hn => by unfold exitG at ya'; rw [ite_eq_right hn] at ya'; cases ya'
    unfold exitG at ya' ⊢
    rw [ite_eq_left hsv] at ya' ⊢
    cases hyo : y.origin with
    | none => rw [hyo] at ya'; exact ⟨y, hy, ya', hsv, rfl, rfl, rfl, fun _ => hyo, fun t e => by rw [hyo] at e; cases e⟩
    | some t => rw [hyo] at ya'; exact ⟨y, hy, ya', hsv, rfl, rfl, rfl, fun e => (by rw [hyo] at e; cases e), fun _ _ => rfl⟩
  exact {
    base := fun hb => by rw [hsq] at hb; cases hb
    down := ⟨fun i x hx => h₇ i (by unfold S3.org at hx; obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hx; exact lt_of_getElem? hy) x hx, fun r t e => hf.down.2 r t (by rw [← hpar (parent_in e)]; exact e)⟩
    lenA := fun j hj => by
      have : (entry st'.S c []).A.length = st'.S.A.length := by show (mapI _ 0 st'.S.A ++ []).length = _; simp [length_mapI]
      rw [this, hlA]; exact hf.lenA _ (h₁ j hj).1
    injA := fun j hj j' hj' e => (h₁ j hj).2 j' hj' (hf.injA _ (h₁ j hj).1 _ (h₁ j' hj').1 e)
    lenP := fun k hk => by rw [eP, hP]; exact hf.lenP k (hlen hk)
    injP := fun k hk k' hk' e => hf.injP k (hlen hk) k' (hlen hk') e
    extern := fun j hj => by
      obtain ⟨g₁, g₂⟩ := h₅ j hj
      obtain ⟨y, hy, ya⟩ := (exit_active hs _).2 (hf.outside_survives hk hstk nofun (hf.extern _ g₂).2 (hf.outside_ext g₂))
      exact ⟨g₁, y, (eA _).trans hy, ya⟩
    row := fun j y hj hy => by
      have hjl := lt_of_getElem? hy
      obtain ⟨g₁, g₂⟩ := h₆ j hjl hj
      have hil := (h₁ j hjl).1
      obtain ⟨z, hz⟩ : ∃ z, p.A[ia.getD j 0]? = some z := ⟨_, List.getElem?_eq_getElem hil⟩
      obtain ⟨m₁, -, m₅⟩ := g₂ y hy z hz
      obtain ⟨zS, hzS, hza, hrow⟩ := hf.row _ z g₁ hz
      refine ⟨_, by rw [eA, hA, hzS]; rfl, ?_, fun ya => ?_⟩
      · by_cases za : z.active = true
        · have hiff := hf.outlasts hk hstk nofun (fun _ => ⟨z, hz, za⟩ : p.ext ≤ ia.getD j 0 → p.s.Active (ia.getD j 0))
          unfold exitG
          by_cases ho : p.outlasts (ia.getD j 0)
          · rw [ite_eq_left (hiff.2 ho), m₁.2 ho]; split <;> exact hza.trans za
          · rw [ite_eq_right fun e => ho (hiff.1 e)]
            cases e : y.active with
            | true => exact absurd (m₁.1 e) ho
            | false => rfl
        · have hn : ¬ p.outlasts (ia.getD j 0) := fun ho => ho.elim (fun e => by omega) fun ⟨y', e, h', _⟩ => by cases hz.symm.trans e; exact za h'
          have : y.active = false := by cases e : y.active with
            | true => exact absurd (m₁.1 e) hn
            | false => rfl
          rw [this]; unfold exitG; split
          · have := hza; split <;> simp_all
          · rfl
      · have ho := m₁.1 ya
        have za : z.active = true := ho.elim (fun e => by omega) fun ⟨y', e, h', _⟩ => by cases hz.symm.trans e; exact h'
        have hsv := (hf.outlasts hk hstk nofun (fun _ => ⟨z, hz, za⟩ : p.ext ≤ ia.getD j 0 → p.s.Active (ia.getD j 0))).2 ho
        obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆⟩ := hrow za
        obtain ⟨⟨m₂, m₃⟩, n₁, n₂⟩ := m₅ ya
        rw [show exitG (st.S.view c) (st.S.view c).F.tail (α (ia.getD j 0)) zS = match zS.origin with
          | none => zS
          | some _ => { zS with origin := firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs (α (ia.getD j 0))) } from ite_eq_left hsv]
        have hpl : ∃ k, z.holder = .place k := by
          rcases ho with e | ⟨y', e, -, h'⟩
          · omega
          · cases hz.symm.trans e
            cases hh : z.holder with
            | frame => rw [hh] at h'; have := h'.1; rw [hsolo] at this; cases this
            | place k => exact ⟨k, rfl⟩
        obtain ⟨k, hh⟩ := hpl
        have himg : Image π ((entry st'.S c []).view c).top y.holder zS.holder := by rw [m₃, hh]; rw [hh] at k₄; exact k₄
        have hfp : ∀ l, l ∈ zS.footprint ↔ ∃ k ∈ y.footprint, k < q.P.length ∧ π k = l := fun l => (k₆ l).trans
          ⟨fun ⟨k, a₁, a₂, a₃⟩ => have a := (n₁ k a₂).1 a₁; ⟨k, a.1, a.2, a₃⟩, fun ⟨k, a₁, a₂, a₃⟩ => ⟨k, (n₁ k (hlen a₂)).2 ⟨a₁, a₂⟩, hlen a₂, a₃⟩⟩
        have hfr : ∀ n, y.holder = .frame n → n = 1 := fun n e => by rw [m₃, hh] at e; cases e
        cases hzo : z.origin with
        | none =>
          rw [hzo] at n₂ k₂
          have k₂ : zS.origin = none := k₂
          cases hyo : y.origin with
          | some => rw [hyo] at n₂; exact n₂.elim
          | none => rw [k₂]; exact ⟨k₁.trans m₂.symm, k₂, fun n e => .inl (hfr n e), himg, nofun, hfp⟩
        | some t₀ =>
          rw [hzo] at n₂ k₂
          have k₂ : zS.origin = some (α t₀) := k₂
          cases hyo : y.origin with
          | none => rw [hyo] at n₂; exact n₂.elim
          | some t =>
            rw [hyo] at n₂
            obtain ⟨a₁, a₂⟩ := n₂
            obtain ⟨a₃, -⟩ := hf.first hk hstk nofun _ _ (Nat.lt_succ_self _) g₁ ⟨z, hz, za⟩ _ a₂
            rw [k₂]
            exact ⟨k₁.trans m₂.symm, a₃, fun n e => .inl (hfr n e), himg, fun o' e => by cases e; exact a₁, hfp⟩
    spot := fun k r hr => by
      have hk₀ := lt_of_getElem? hr
      obtain ⟨y, e₁, e₂, e₃, e₄, e₅, e₆, -⟩ := at' hk₀
      cases e₂.symm.trans hr
      obtain ⟨z, g₁, g₂, g₃, g₄, g₅⟩ := hf.spot k _ e₁
      refine ⟨z, by rw [eP, hP]; exact g₁, g₂, ?_, ?_, fun hx => ?_⟩
      · rw [etop]
        cases ho : r.owner with
        | frame n =>
          rw [ho] at g₃ e₃
          have hn : n ≠ 1 := fun e => e₃ (by rw [e])
          simp only [Image, hn, ite_false] at g₃ ⊢
          exact fun e => Nat.lt_irrefl _ (hw.owners.1 _ z _ g₁ e)
        | place t => rw [ho] at g₃; exact g₃
      · rw [(eC _ (hlS hk₀)).2.2, hdd, g₄, e₆]
      · obtain ⟨n₁, n₂, n₃⟩ := g₅ hx
        refine ⟨(entry_usable hk' hc').2 ((hus _).2 ⟨n₁, away hk₀⟩), fun e => ?_, fun k' hk' => n₃ k' (hlen hk')⟩
        rw [etop] at e
        have e := (FrameOf.congr (s := st'.S.flat) (s' := (entry st'.S c []).flat) eP).1 (pframe_iff.1 e)
        obtain ⟨g', m₁, m₂⟩ := ((hus _).2 ⟨n₁, away hk₀⟩).frameOf
        rw [e.det m₁] at hnF
        exact Nat.lt_irrefl _ (by have := hk'.1.1.2.frames.2.2 g' m₂; rw [show st'.S.flat.nF = st'.S.nF from rfl, hnF] at this; exact this)
    owners := fun k t r hr ho => by
      obtain ⟨y, e₁, e₂, e₃, e₄, -⟩ := at' (lt_of_getElem? hr)
      cases e₂.symm.trans hr
      exact e₄ t (hf.owners k t _ e₁ ho) ho
    holders := fun j k y hj hy hh => by
      have hjl := lt_of_getElem? hy
      obtain ⟨g₁, g₂⟩ := h₆ j hjl hj
      obtain ⟨z, hz⟩ : ∃ z, p.A[ia.getD j 0]? = some z := ⟨_, List.getElem?_eq_getElem (h₁ j hjl).1⟩
      obtain ⟨-, m₂, -⟩ := g₂ y hy z hz
      rw [hh] at m₂; exact of_decide_eq_true m₂
    kids := fun r k hk₀ e => by
      rw [eP, hP] at e
      obtain ⟨k', hk', rfl⟩ := hf.kids r k (hlen hk₀) e
      rcases Nat.lt_or_ge k' q.P.length with hr' | hr'
      · exact ⟨k', hr', rfl⟩
      · rw [hf.parent hk'] at e
        obtain ⟨t, ht, e'⟩ := Option.map_eq_some_iff.1 e
        have := (h₄ k' hk' hr').2.2 t ht
        have := hf.injP t (Nat.lt_trans (hf.down.2 _ _ ht) hk') k (hlen hk₀) e'
        omega
    order := fun a b t e e' => hf.order a b t (by rw [← hpar (parent_in e)]; exact e) (by rw [← hpar (parent_in e')]; exact e')
    init := fun k hk₀ hl => by
      obtain ⟨y, -, -, -, -, -, -, e₇⟩ := at' hk₀
      rw [(eC _ (hlS hk₀)).1, hI, e₇]; exact hf.init k (hlen hk₀) (hlf hk₀ hl)
    deps := fun k hk₀ => by
      obtain ⟨g₁, g₂⟩ := h₉ k hk₀
      obtain ⟨d₁, d₂⟩ := hf.deps k (hlen hk₀)
      have hr := hf.lenP k (hlen hk₀)
      refine ⟨fun x => ?_, fun j hj => (g₂ j hj).1⟩
      rw [(eC _ (hlS hk₀)).2.1, hD]
      have hid : ((st.S.D (π k)).map fun x => (firstSurv (st.S.view c) (st.S.view c).F.tail (x :: (st.S.view c).ancs x)).getD x) = st.S.D (π k) := (List.map_congr_left fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (d₁ x).1 hx
        have hsv : Survives (st.S.view c) (st.S.view c).F.tail (α i) := (hf.outlasts hk hstk nofun fun hie => by
          obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem (d₂ i hi)⟩
          obtain ⟨z, hz, hza, -⟩ := hf.row i y hie hy
          obtain ⟨v, hv, va⟩ := h.pinned.2 hsolo _ hr _ hx
          cases (show st.S.A[α i]? = some v from hv).symm.trans hz
          exact ⟨y, hy, hza.symm.trans va⟩).2 (g₁ i hi).1
        unfold firstSurv
        rw [List.find?_cons_of_pos (by simpa using hsv)]; rfl).trans (List.map_id' _)
      rw [hid, d₁]
      constructor
      · rintro ⟨i, hi, rfl⟩
        obtain ⟨-, j, hj, rfl⟩ := g₁ i hi
        exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨_, (g₂ j hj).2, rfl⟩
    pins := fun k hk₀ => by
      have : (entry st'.S c []).flat.pin (π k) = st.S.flat.pin (π k) := by unfold S3.pin; show (entry st'.S c []).pins.any _ = st.S.pins.any _; rw [ep, hpn]
      rw [this]; exact hf.pins k (hlen hk₀)
    shut := fun b y' hy' ya' ho => by
      obtain ⟨y, hy, ya, hsv, -, -, e₃, e₄, e₅⟩ := act hy' ya'
      have hout : Outside p α b := fun i hi e => by
        subst e
        obtain ⟨x, hx⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
        obtain ⟨z, hz, hza, -⟩ := hf.row i x hi.1 hx
        cases hy.symm.trans hz
        obtain ⟨j, hj, hj', e⟩ := h₁₀ i hi.2 hi.1 ((hf.outlasts hk hstk nofun fun _ => ⟨x, hx, hza.symm.trans ya⟩).1 hsv)
        exact ho j ⟨hj', hj⟩ (by rw [e])
      obtain ⟨n₁, n₂, n₃⟩ := hf.shut b y hy ya hout
      refine ⟨fun t ht j hj e => ?_, fun e => ?_, fun k hk₀ => by rw [e₃]; exact n₃ k (hlen hk₀)⟩
      · cases hyo : y.origin with
        | none => rw [e₄ hyo] at ht; cases ht
        | some t₀ =>
          rw [e₅ t₀ hyo] at ht
          obtain ⟨a₁, a₂⟩ := h₁ j hj.2
          exact (hf.outside_chain hsolo hk _ b (Nat.lt_succ_self _) ⟨y, hy, ya⟩ hout t (firstSurv_some ht).1 (ia.getD j 0) ⟨(h₆ j hj.2 hj.1).1, a₁⟩ e).elim
      · have hl := hw.holders b y hy ya
        rw [← e₃, e, etop] at hl
        exact Nat.lt_irrefl _ (hw.frames.2.2 _ hl)
    apart := fun r z hz hn => by
      have hz : st.S.P[r]? = some z := by rw [← hP, ← eP]; exact hz
      have hr := lt_of_getElem? hz
      have hne : z.owner ≠ .frame ((entry st'.S c []).view c).top := fun e => by
        rw [etop] at e; exact Nat.lt_irrefl _ (hw.owners.1 r z _ hz e)
      by_cases hin : ∃ k < p.P.length, r = π k
      · obtain ⟨k, hk', rfl⟩ := hin
        have hge : q.P.length ≤ k := Nat.le_of_not_lt fun hlt => hn k hlt rfl
        obtain ⟨n₁, n₂, -⟩ := h₄ k hk' hge
        obtain ⟨z', hz', -, hi, -⟩ := hf.spot k _ (List.getElem?_eq_getElem hk')
        cases hz.symm.trans hz'
        have n₁ := n₁ _ (List.getElem?_eq_getElem hk')
        refine ⟨hne, fun k' hk₀ e => ?_, fun x hx => ?_⟩
        · cases ho : (p.P[k]).owner with
          | frame n =>
            rw [ho] at hi n₁
            obtain rfl : n = 1 := n₁
            have hi : z.owner = .frame (st.S.view c).top := hi
            rw [hi] at e; cases e
          | place t =>
            rw [ho] at hi n₁
            have hi : z.owner = .place (π t) := hi
            rw [hi] at e
            have := hf.injP t (hf.owners k t _ (List.getElem?_eq_getElem hk') ho) k' (hlen hk₀) (by injection e)
            have n₁ : q.P.length ≤ t := n₁
            omega
        rw [(eC _ (by rw [hP]; exact hr)).2.1, hD] at hx
        obtain ⟨x₀, hx₀, -⟩ := List.mem_map.1 hx
        obtain ⟨i, hi', -⟩ := ((hf.deps k hk').1 _).1 hx₀
        rw [n₂] at hi'; cases hi'
      · have hn' : ∀ k < p.P.length, r ≠ π k := fun k hk e => hin ⟨k, hk, e⟩
        obtain ⟨-, n₂, n₃⟩ := hf.apart r z hz hn'
        refine ⟨hne, fun k hk₀ => n₂ k (hlen hk₀), fun x hx j hj e => ?_⟩
        rw [(eC _ (by rw [hP]; exact hr)).2.1, ((h.exit_spares hsolo hs hstk).cells r hr hn').1] at hx
        exact absurd (n₃ x hx _ ⟨(h₆ j hj.2 hj.1).1, (h₁ j hj.2).1⟩ e) (Pat.unlent hsolo _) }

end

end Ern.Corpus.ControlFlow.Roles
