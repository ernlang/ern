import Ern.ControlFlow.Residue
import Ern.ControlFlow.Withdrawal

/-!
# What a step of any context leaves of an authority (B7.2.2, B7.9–11; S1 §60–§75; S2 C2)

`specs/ERN_Control_Flow_Specification_v0.md`, B4.7.2, B7.2.2, B7.9–11.

* `succ_auth`: an authority that is active after a successful request was active before it, with the same own mode and the same footprint; its origin is the same one, or an O7 or a C7 has replaced it;
* `succ_origin`: in every case its origin is the first authority of its previous chain that is active after the request: no surviving origin is skipped;
* `ancs_survive`: its whole chain is the previous one without the authorities that have ended;
* `Renewed.trans`: the renewal of an anchor composes along the steps.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- What a successful request leaves of an existing authority `y` that is still active (S1 §60–§75; S2 C4–C7, C16, C17): it was active, with this mode and this footprint. Its holder can have changed; its origin is the same,
unless the request ends a frame. -/
structure Survived (d : Demand Θ) (S : SC) (c a : Nat) (y z : Authority) : Prop where
  active : y.active = true
  mode : z.mode = y.mode
  footprint : z.footprint = y.footprint
  origin : z.origin = y.origin ∨ d.Pops ∧ Survives (S.view c) (S.view c).F.tail a ∧ y.origin ≠ none ∧ z.origin = firstSurv (S.view c) (S.view c).F.tail (S.flat.ancs a)

theorem succ_auth (hs : Succ c d st o w st') {a : Nat} {y z : Authority} (hy : st.S.A[a]? = some y) (hz : st'.S.A[a]? = some z) (za : z.active = true) : Survived d st.S c a y z := by
  obtain ⟨hsh, -, hout, -, -, -⟩ := hs
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hsh hout
  have same : z = y → Survived d st.S c a y z := fun e => by subst e; exact ⟨za, rfl, rfl, .inl rfl⟩
  have quiet : st'.S.A = st.S.A → Survived d st.S c a y z := fun e => same (by rw [e, hy] at hz; exact (Option.some.inj hz).symm)
  have grown : ∀ {l}, st'.S.A = st.S.A ++ l → Survived d st.S c a y z := fun e => same (by
    rw [e, List.getElem?_append_left (lt_of_getElem? hy), hy] at hz; exact (Option.some.inj hz).symm)
  have mapped : ∀ {f : Authority → Authority} {l}, st'.S.A = st.S.A.map f ++ l → (∀ y, (f y).active = true → y.active = true ∧ (f y).mode = y.mode ∧ (f y).footprint = y.footprint ∧ (f y).origin = y.origin) → Survived d st.S c a y z := fun {f l} e hf => by
    rw [e, List.getElem?_append_left (by rw [List.length_map]; exact lt_of_getElem? hy), List.getElem?_map, hy] at hz
    cases hz
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hf y za
    exact ⟨h₁, h₂, h₃, .inl h₄⟩
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, st'.S = enterEffC st.S c ps ls → Survived d st.S c a y z := fun {ps ls} e => by
    rw [show st'.S.A = mapI (fun j y => if j ∈ ps then { y with holder := .frame st.S.nF } else y) 0 st.S.A ++ (rootIdx ls.toShape).map (fun i => ⟨.modify, none, footprint (enterP (st.S.view c) ls) (st.S.P.length + i), shapeOwner ls.toShape (.frame st.S.nF) i, true⟩) by rw [e]; rfl, List.getElem?_append_left (by rw [length_mapI]; exact lt_of_getElem? hy), getElem?_mapI, hy] at hz
    cases hz
    split at za <;> rename_i hp <;> simp only [hp, ite_true, ite_false] <;> exact ⟨za, rfl, rfl, .inl rfl⟩
  have released : ∀ {b}, st'.S.A = (releaseEff (st.S.view c) b).A → Survived d st.S c a y z := fun {b} e => by
    cases hx : (st.S.view c).A[b]? with
    | none => exact quiet (by rw [e]; unfold releaseEff; rw [hx]; rfl)
    | some x =>
      rw [e, releaseEff_eq hx] at hz
      replace hz : (st.S.A.set b { x with active := false })[a]? = some z := hz
      by_cases hab : b = a
      · subst hab
        rw [List.getElem?_set_self (lt_of_getElem? hy)] at hz
        cases hz; cases za
      · rw [List.getElem?_set_ne hab, hy] at hz
        exact same (Option.some.inj hz).symm
  have left : d.Pops → st'.S.A = mapI (exitG (st.S.view c) (st.S.view c).F.tail) 0 st.S.A → Survived d st.S c a y z := fun hd e => by
    rw [e, getElem?_mapI, hy, Nat.zero_add] at hz
    cases hz
    have hv := exitG_active za
    have hy' : (st.S.view c).A[a]? = some y := hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold Survives at hv; rw [hy'] at hv; exact hv.1
    · exact (exitG_same _ _ _ _).1
    · exact (exitG_same _ _ _ _).2.1
    · rcases exitG_origin (s := st.S.view c) (F₀ := (st.S.view c).F.tail) (a := a) (y := y) with h | ⟨h₁, h₂, h₃⟩
      · exact .inl h
      · exact .inr ⟨hd, h₁, h₂, h₃⟩
  have cleaned : ∀ {t : S3}, (cleanup t).A[a]? = some z → (t.A[a]? = some z → z = y) → Survived d st.S c a y z := fun h h' => same (h' (EndFree.cleanup_active h za).1)
  cases d with
  | value | pure | readV | follow | observe | join => exact quiet (by rw [hS]; rfl)
  | write | store | rmw | pin | unpin | depend => exact quiet (by rw [hS]; rfl)
  | cas a p sc fl f e n =>
    cases o with
    | cas v b => cases b <;> exact quiet (by rw [hS]; rfl)
    | _ => exact hsh.elim
  | bootDerive | derive | split | alloc => exact grown (by rw [hS]; rfl)
  | release b => exact released (by rw [hS]; rfl)
  | install x b p =>
    cases hx : (st.S.view c).A[x]? with
    | none => exact quiet (by rw [hS]; show (storeEff (st.S.view c) x p).A = _; unfold storeEff; rw [hx]; rfl)
    | some x₀ =>
      rw [hS] at hz
      replace hz : (storeEff (st.S.view c) x p).A[a]? = some z := hz
      unfold storeEff at hz; rw [hx] at hz
      replace hz : (st.S.A.set x { x₀ with holder := .place p })[a]? = some z := hz
      by_cases hab : x = a
      · subst hab
        rw [List.getElem?_set_self (lt_of_getElem? hy)] at hz
        cases Option.some.inj ((show st.S.A[x]? = some x₀ from hx).symm.trans hy)
        cases hz; exact ⟨za, rfl, rfl, .inl rfl⟩
      · rw [List.getElem?_set_ne hab, hy] at hz
        exact same (Option.some.inj hz).symm
  | transfer b src b' dst =>
    refine mapped (l := []) (f := fun y => if heldIn st.S.P src y.holder then { y with holder := mvTo st.S.P src dst y.holder } else y) (by rw [hS, List.append_nil]; rfl) fun y h => ?_
    by_cases hh : heldIn st.S.P src y.holder
    · rw [ite_eq_left hh] at h ⊢; exact ⟨h, rfl, rfl, rfl⟩
    · rw [ite_eq_right hh] at h ⊢; exact ⟨h, rfl, rfl, rfl⟩
  | endV p =>
    have hz' : (cleanup (endUseS (st.S.view c) p)).A[a]? = some z := by rw [hS] at hz; exact hz
    refine cleaned hz' fun h => ?_
    replace h : (st.S.A.map fun y => if heldIn st.S.P p y.holder then { y with active := false } else y)[a]? = some z := h
    rw [List.getElem?_map, hy] at h
    have h := Option.some.inj h
    dsimp only at h
    split at h
    · subst h; cases za
    · exact h.symm
  | free p b =>
    have hz' : (cleanup (freeS (st.S.view c) p)).A[a]? = some z := by rw [hS] at hz; exact hz
    refine cleaned hz' fun h => ?_
    replace h : (st.S.A.map fun y => if (∃ l ∈ y.footprint, FreedPlace st.S.P p l) ∨ heldIn st.S.P p y.holder then { y with active := false } else y)[a]? = some z := h
    rw [List.getElem?_map, hy] at h
    have h := Option.some.inj h
    dsimp only at h
    split at h
    · subst h; cases za
    · exact h.symm
  | bootEnter => exact entered hS
  | enter => exact entered hS
  | launch ps s vs =>
    rw [hS] at hz
    obtain ⟨z', hz', k, -⟩ := launch_auth_old (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
    cases Option.some.inj (hz.symm.trans hz')
    exact ⟨k.active ▸ za, k.mode, k.footprint, .inl k.origin⟩
  | mutex op =>
    cases op with
    | acquire m s =>
      simp only [effS] at hS
      split at hS
      · exact grown (by rw [hS]; rfl)
      · exact quiet (by rw [hS])
    | unlock m g => exact released (by rw [hS]; rfl)
    | _ => exact quiet (by rw [hS]; rfl)
  | bootExit | exit | finish => exact left trivial (by rw [hS]; rfl)

/-- The authorities after the end of a frame (S1 §73, effect; S2 C6, C7). -/
theorem pops_auths (hd : d.Pops) (hs : Succ c d st o w st') : st'.S.A = mapI (exitG (st.S.view c) (st.S.view c).F.tail) 0 st.S.A := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d <;> first | exact hd.elim | (rw [hS]; rfl)

/-- An authority is active after the end of a frame exactly if it survives it (S1 §73, effect). -/
theorem pops_active (hd : d.Pops) (hs : Succ c d st o w st') (a : Nat) : st'.S.flat.Active a ↔ Survives (st.S.view c) (st.S.view c).F.tail a := by
  have hget : st'.S.A[a]? = ((st.S.view c).A[a]?).map (exitG (st.S.view c) (st.S.view c).F.tail a) := by
    rw [pops_auths hd hs, getElem?_mapI, Nat.zero_add]; rfl
  constructor
  · rintro ⟨y, hy, ya⟩
    have hy : st'.S.A[a]? = some y := hy
    rw [hget] at hy
    obtain ⟨y₀, hy₀, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact exitG_active ya
  · intro h
    cases hy : (st.S.view c).A[a]? with
    | none => unfold Survives at h; rw [hy] at h; exact h.elim
    | some y => exact ⟨_, by show st'.S.A[a]? = _; rw [hget, hy]; rfl, exitG_surv hy h⟩

/-- **The origin of what survives a step** (B7.2.2; B7.9–11; S1 §41, §73.4), whatever context makes it: the first authority of its previous chain that is active after the step. A root stays a root. -/
theorem succ_origin (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') {a : Nat} {y z : Authority} (hy : st.S.A[a]? = some y) (hz : st'.S.A[a]? = some z) (za : z.active = true) :
    z.origin = (st.S.flat.ancs a).find? fun x => decide (st'.S.flat.Active x) := by
  have h := succ_auth hs hy hz za
  rcases h.origin with h | ⟨hd, -, -, h⟩
  · cases hx : y.origin with
    | none =>
      rw [h, hx, show st.S.flat.ancs a = [] from chain_none (by simp [S3.org, show st.S.flat.A[a]? = some y from hy, hx])]; rfl
    | some x =>
      have h₁ : st.S.flat.org a = some x := by simp [S3.org, show st.S.flat.A[a]? = some y from hy, hx]
      have h₂ : st'.S.flat.org a = some x := by simp [S3.org, show st'.S.flat.A[a]? = some z from hz, h, hx]
      have hact : st'.S.flat.Active x := I2.ancs_active hk'.1.2.1.1.2.1 ⟨z, hz, za⟩ x (by
        rw [show st'.S.flat.ancs a = x :: st'.S.flat.ancs x from chain_cons h₂ (org_lt hk'.1.1.2 h₂)]; exact .head _)
      rw [h, hx, show st.S.flat.ancs a = x :: st.S.flat.ancs x from chain_cons h₁ (org_lt hk.1.1.2 h₁), List.find?_cons_of_pos (by simpa using hact)]
  · rw [h]; unfold firstSurv
    exact congrArg (fun p => (st.S.flat.ancs a).find? p) (funext fun a => decide_eq_decide.2 (pops_active hd hs a).symm)

/-- What follows an authority in a chain is its own chain (S1 §41). -/
theorem ancs_suffix {t : S3} (hw : WF3 t) {x : Nat} : ∀ {l l' : List Nat} {a : Nat}, t.ancs a = l ++ x :: l' → l' = t.ancs x := by
  have head : ∀ {a y : Nat} {l : List Nat}, t.ancs a = y :: l → l = t.ancs y := fun {a y l} h => by
    cases ho : t.org a with
    | none => rw [show t.ancs a = [] from chain_none ho] at h; cases h
    | some o => rw [show t.ancs a = o :: t.ancs o from chain_cons ho (org_lt hw ho)] at h; cases h; rfl
  intro l
  induction l with
  | nil => exact fun h => head h
  | cons y l ih => intro l' a h; exact ih (head h).symm

/-- **The chain of what survives a step is its previous chain without the authorities that have ended** (B7.9–11; S1 §41, §73.4). -/
theorem ancs_survive (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') {a : Nat} (ha : a < st.S.A.length) (hact : st'.S.flat.Active a) :
    st'.S.flat.ancs a = (st.S.flat.ancs a).filter fun x => decide (st'.S.flat.Active x) := by
  induction a using Nat.strongRecOn with
  | _ a ih =>
    obtain ⟨z, hz, za⟩ := hact
    have hy : st.S.A[a]? = some st.S.A[a] := List.getElem?_eq_getElem ha
    have ho := succ_origin hk hk' hs hy hz za
    have h₂ : st'.S.flat.org a = z.origin := by simp [S3.org, show st'.S.flat.A[a]? = some z from hz]
    cases hf : (st.S.flat.ancs a).find? fun x => decide (st'.S.flat.Active x) with
    | none =>
      rw [show st'.S.flat.ancs a = [] from chain_none (by rw [h₂, ho, hf])]
      exact (List.filter_eq_nil_iff.2 (List.find?_eq_none.1 hf)).symm
    | some x =>
      rw [ho, hf] at h₂
      obtain ⟨hx, l, l', hl, hn⟩ := List.find?_eq_some_iff_append.1 hf
      have hlt : x < a := org_lt hk'.1.1.2 h₂
      rw [show st'.S.flat.ancs a = x :: st'.S.flat.ancs x from chain_cons h₂ hlt, ih x hlt (Nat.lt_trans hlt ha) (of_decide_eq_true hx), hl, List.filter_append,
        List.filter_eq_nil_iff.2 (fun y (hy : y ∈ l) => by simpa using hn y hy), List.nil_append, List.filter_cons_of_pos (p := fun x => decide (st'.S.flat.Active x)) hx, ancs_suffix hk.1.1.2 hl]

/-- An authority that existed and is active after a request was active before it. -/
theorem active_before (hs : Succ c d st o w st') {a : Nat} (ha : a < st.S.A.length) (h : st'.S.flat.Active a) : st.S.flat.Active a :=
  let ⟨_, hz, za⟩ := h
  ⟨_, List.getElem?_eq_getElem ha, (succ_auth hs (List.getElem?_eq_getElem ha) hz za).active⟩

theorem find?_congr {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by rw [List.find?_cons, List.find?_cons, h x (.head _), find?_congr fun y hy => h y (.tail _ hy)]

/-- The renewal of an anchor over two intervals is that of the whole (S1 §73.4), if the second one keeps the chains as `ancs_survive` says and revives nothing. -/
theorem Renewed.trans {st₁ st₂ : Shared} (hw : WF3 st.S.flat) {x₀ x₁ x₂ : Nat} (h : Renewed st st₁ x₀ x₁) (h' : Renewed st₁ st₂ x₁ x₂) (hc : st₁.S.flat.ancs x₁ = (st.S.flat.ancs x₁).filter fun x => decide (st₁.S.flat.Active x))
    (hb : ∀ x ∈ x₀ :: st.S.flat.ancs x₀, st₂.S.flat.Active x → st₁.S.flat.Active x) : Renewed st st₂ x₀ x₂ := by
  obtain ⟨hx, l, l', hl, hn⟩ := List.find?_eq_some_iff_append.1 h
  have hl' : l' = st.S.flat.ancs x₁ := by
    cases l with
    | nil => exact (List.cons.inj hl).2.symm.trans (congrArg _ (List.cons.inj hl).1)
    | cons y l => exact ancs_suffix hw (List.cons.inj hl).2
  subst hl'
  unfold Renewed at h' ⊢
  rw [hl, List.find?_append, List.find?_eq_none.2 fun y hy h₂ => by
    have := hn y hy
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this (hb y (by rw [hl]; exact List.mem_append_left _ hy) (of_decide_eq_true h₂)), Option.none_or]
  rw [hc] at h'
  rw [← h']
  simp only [List.find?_cons, List.find?_filter]
  split
  · rfl
  · refine find?_congr fun y hy => ?_
    have := hb y (by rw [hl]; exact List.mem_append_right _ (.tail _ hy))
    by_cases h₂ : st₂.S.flat.Active y
    · simp [h₂, this h₂]
    · simp [h₂]

/-! ## The histories of one context (B4.7.2; B1.4.1) -/

section
variable {X : Type}

/-- What the steps from `st` to `s` have left of the authorities of `st` (S1 §41, §73.4): none comes back, and the chain of each one that remains is the previous one without those that have ended. -/
structure Chains (st s : Shared) : Prop where
  length : st.S.A.length ≤ s.S.A.length
  ended : ∀ a, a < st.S.A.length → s.S.flat.Active a → st.S.flat.Active a
  chain : ∀ a, a < st.S.A.length → s.S.flat.Active a → s.S.flat.ancs a = (st.S.flat.ancs a).filter fun x => decide (s.S.flat.Active x)

theorem Chains.refl (hk : KInvCA st.S) : Chains st st := by
  refine ⟨Nat.le_refl _, fun _ _ h => h, fun a _ h => (List.filter_eq_self.2 fun x hx => ?_).symm⟩
  exact decide_eq_true (I2.ancs_active hk.1.2.1.1.2.1 h x hx)

theorem Chains.step {s s' : Shared} (h : Chains st s) (hk : KInvCA s.S) (hk' : KInvCA s'.S) (hs : Succ c d s o w s') : Chains st s' := by
  have hl := (lrun_counted (succ_trace hs).restricted.run).1.auths
  have back : ∀ a, a < st.S.A.length → s'.S.flat.Active a → s.S.flat.Active a := fun a ha h' => active_before hs (Nat.lt_of_lt_of_le ha h.length) h'
  refine ⟨Nat.le_trans h.length hl, fun a ha h' => h.ended a ha (back a ha h'), fun a ha h' => ?_⟩
  rw [ancs_survive hk hk' hs (Nat.lt_of_lt_of_le ha h.length) h', h.chain a ha (back a ha h'), List.filter_filter]
  refine List.filter_congr fun x hx => ?_
  have := back x (Nat.lt_trans (chain_lt hx) ha)
  by_cases h₂ : s'.S.flat.Active x
  · simp [h₂, this h₂]
  · simp [h₂]

/-- An occurrence that no operation has touched, on a history of one context, was there at the start, up to the reanchoring of the ends of frames. -/
theorem untouched_alone (hdd : DDSound Θ.ks.toK) (hk : KInvCA st.S) (hb : IdsBound st.S) {h : Past Θ X} {s : Shared} (hp : Paced (fun s s' => s' = s) st h s) :
    lastOf st h = s ∧ KInvCA s.S ∧ Chains st s ∧ ∀ {q r x}, Untouched Θ st q r h x → Belongs st.S q r ∧ SameDep Θ st s r x := by
  have refl : ∀ {s s' : Shared} {a : Nat}, s'.S.flat.Active a → Renewed s s' a a := fun h => by unfold Renewed; rw [List.find?_cons_of_pos (by simpa using h)]
  induction hp with
  | start =>
    refine ⟨rfl, hk, .refl hk, fun {q r x} hu => ?_⟩
    generalize hl : ([] : Past Θ X) = l at hu
    cases hu with
    | start hs =>
      refine ⟨hs.belongs, ?_⟩
      cases x with
      | anchor a => exact ⟨a, hs.own, refl (hs.active a rfl)⟩
      | _ => exact hs.own
    | kept | found => simp at hl
  | wait _ e ih => subst e; exact ih
  | @done h y hg _ ih =>
    obtain ⟨e₁, hk₁, hc, hsame⟩ := ih
    obtain ⟨c, d, o, w, -, hs⟩ := hg
    have hk₂ : KInvCA y.post.S := lrun_kInvCA hdd (succ_trace hs).restricted.run hk₁
    refine ⟨lastOf_snoc, hk₂, hc.step hk₁ hk₂ hs, fun {q r x'} hu => ?_⟩
    -- the occurrence that the last operation has left
    have pass : ∀ {x}, Belongs st.S q r ∧ SameDep Θ st y.pre r x → y.Passes q r x x' → Belongs st.S q r ∧ SameDep Θ st y.post r x' := fun {x} ⟨hb₀, hx⟩ hp => by
      refine ⟨hb₀, ?_⟩
      have anchor : ∀ {a a'}, SameDep Θ st y.pre r (.anchor a) → Renewed y.pre y.post a a' → SameDep Θ st y.post r (.anchor a') := fun {a a'} ⟨a₀, ha₀, h₁⟩ h₂ => by
        have hlt : ∀ z ∈ a₀ :: st.S.flat.ancs a₀, z < st.S.A.length := fun z hz => by
          have := hb.deps r a₀ ha₀
          rcases List.mem_cons.1 hz with rfl | hz
          · exact this
          · exact Nat.lt_trans (chain_lt hz) this
        have hm : a ∈ a₀ :: st.S.flat.ancs a₀ := List.mem_of_find?_eq_some h₁
        have hact : y.pre.S.flat.Active a := by have := List.find?_some h₁; exact of_decide_eq_true this
        exact ⟨a₀, ha₀, h₁.trans hk.1.1.2 h₂ (hc.chain a (hlt a hm) hact) fun z hz h' => active_before hs (Nat.lt_of_lt_of_le (hlt z hz) hc.length) h'⟩
      rcases hp.same with rfl | ⟨-, a, a', rfl, rfl, h⟩
      · cases x' with
        | anchor a => exact anchor hx (refl (hp.after.active a rfl))
        | _ => exact hx
      · exact anchor hx h
    generalize hl : h ++ [y] = l at hu
    cases hu with
    | start => simp at hl
    | kept h₁ hp =>
      obtain ⟨rfl, e⟩ := List.append_inj' hl rfl
      cases e; exact pass (hsame h₁) hp
    | found hn hp =>
      obtain ⟨rfl, e⟩ := List.append_inj' hl rfl
      cases e; exact absurd (e₁ ▸ hp.before) hn

/-- **On a history of one context the coverage is that of its two ends** (B4.7.2; B7.9–12): no step separates the operations, and none of them creates a context. Each dependence that no operation has made was there before the call. -/
theorem CoversOwn.alone (hdd : DDSound Θ.ks.toK) (hk : KInvCA st.S) (hb : IdsBound st.S) {B : Allowance} {h : Past Θ X} {s : Shared} (hc : CoversOwn Θ B st h s) (hp : Paced (fun s s' => s' = s) st h s)
    (hlive : ∀ d, s.S.Live d → st.S.Live d) : Covers Θ B st s := by
  refine ⟨fun q r x hq hbl hx => ?_, fun d x hd hx => absurd (hlive d hd.1) hd.2⟩
  rcases hc.place q r x hq hbl hx with ⟨hs, ha⟩ | hu | h
  · refine .inl ⟨hs.belongs, ?_⟩
    cases x with
    | anchor a => exact ⟨a, hs.own, by unfold Renewed; rw [List.find?_cons_of_pos (by simpa using ha a rfl)]⟩
    | _ => exact hs.own
  · exact .inl ((untouched_alone hdd hk hb hp).2.2.2 hu)
  · exact .inr h

/-- On a history of one context the duties stay where the operations leave them (B5.6.4). -/
theorem Paced.stationary {h : Past Θ X} {s : Shared} (hp : Paced (fun s s' => s' = s) st h s) {p : Nat} : Stationary Θ st p h := by
  have last : ∀ {h : Past Θ X} {s : Shared}, Paced (fun s s' => s' = s) st h s → lastOf st h = s := fun hp => by
    induction hp with
    | start => rfl
    | wait _ e ih => subst e; exact ih
    | done => exact lastOf_snoc
  have before : ∀ {h : Past Θ X} {s : Shared}, Paced (fun s s' => s' = s) st h s → ∀ h₀ x h₁, h = h₀ ++ x :: h₁ → x.pre = lastOf st h₀ := fun {h s} hp => by
    induction hp with
    | start => intro h₀ x h₁ e; simp at e
    | wait _ _ ih => exact ih
    | @done h y _ hp ih =>
      intro h₀ x h₁ e
      rcases List.eq_nil_or_concat h₁ with rfl | ⟨h₂, z, rfl⟩
      · obtain ⟨e₁, e₂⟩ := List.append_inj' e rfl
        rw [← (List.cons.inj e₂).1, ← e₁]
        exact (last hp).symm
      · refine ih h₀ x h₂ ?_
        rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
        exact (List.append_inj' e rfl).1
  intro r _ hb h₀ x h₁ q e hc
  have e₁ := before hp h₀ x h₁ e
  refine ⟨?_, fun l _ => by rw [e₁]; exact ⟨rfl, rfl⟩⟩
  rw [e₁]
  generalize ho : some q = o at hc
  cases hc with
  | start => cases ho; exact hb.1
  | borne _ h => cases ho; rw [lastOf_snoc]; exact h.1
  | discharged | after => cases ho

/-- The coverage of the two ends gives that of the operations, if no anchor is a renewed one: each renewal has to be shown on the actual end of a frame (`Rec.Passes`). -/
theorem Covers.own {B : Allowance} {h : Past Θ X} {s : Shared} (hc : Covers Θ B st s) (hn : ∀ d, s.S.Live d → st.S.Live d)
    (hr : ∀ r a₀ a, a₀ ∈ st.S.D r → Renewed st s a₀ a → a ∈ s.S.D r → a ∈ st.S.D r ∧ st.S.flat.Active a) : CoversOwn Θ B st h s := by
  refine ⟨fun q r x hq hbl hx => ?_, fun d x hd _ _ => absurd (hn d hd.1) hd.2⟩
  rcases hc.place q r x hq hbl hx with ⟨h₁, h₂⟩ | h
  · refine .inl ?_
    cases x with
    | anchor a =>
      obtain ⟨a₀, ha₀, h₃⟩ := h₂
      obtain ⟨h₄, h₅⟩ := hr r a₀ a ha₀ h₃ hx
      exact ⟨⟨h₁, h₄, fun _ e => by cases e; exact h₅⟩, fun _ e => by cases e; have := List.find?_some h₃; exact of_decide_eq_true this⟩
    | _ => exact ⟨⟨h₁, h₂, nofun⟩, nofun⟩
  · exact .inr (.inr h)

/-- A request that creates no context makes none live (S2 C4–C7). -/
theorem live_back (hs : Succ c d st o w st') (hn : ∀ ps s vs, d ≠ .launch ps s vs) {e : Nat} (h : st'.S.Live e) : st.S.Live e := by
  by_cases hf : d = .finish
  · subst hf
    obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hS : st'.S = termEffC st.S c := hS
    rw [hS] at h
    by_cases hce : c = e
    · subst hce; exact absurd h termEffC_not_live
    · unfold SC.Live at h ⊢
      rw [termEffC_C_get] at h
      cases hx : st.S.C[e]? with
      | none => rw [hx] at h; exact h
      | some x =>
        rw [hx] at h
        simp only [Option.map_some, OptP, ite_eq_right hce] at h ⊢
        split at h <;> exact h
  · exact (succ_live (by cases d <;> first | trivial | exact absurd rfl hf | exact absurd rfl (hn _ _ _)) hs e).1 h

/-- On a history of one context without creation no context comes to life. -/
theorem Paced.live {h : Past Θ X} {s : Shared} (hp : Paced (fun s s' => s' = s) st h s) (hn : ∀ y ∈ h, ∀ e, ¬ y.Creates e) {e : Nat} (hl : s.S.Live e) : st.S.Live e := by
  induction hp with
  | start => exact hl
  | wait _ e ih => subst e; exact ih hn hl
  | @done h y hg _ ih =>
    obtain ⟨c, d, o, w, e₁, hs⟩ := hg
    refine ih (fun z hz => hn z (List.mem_append_left _ hz)) (live_back hs ?_ hl)
    rintro ps x vs rfl
    exact hn y (List.mem_append_right _ (.head _)) y.pre.S.C.length (by rw [e₁]; rfl)

/-- **What a contract owes at an outcome, on a history of one context** (B4.7.2; B5.6.4; B6.9.4): the coverage of the two ends and the three requirements on the receiver, against a table without contract of task. -/
theorem settles_alone {W : Crew Θ X} {K : Pact Θ X} {lam : K.Param} {t : Entering} {i : Reply} {h : Past Θ X} {s : Shared} (hW : ∀ f, W.tasks f = none) (hp : Paced (fun s s' => s' = s) st h s) (hc : Covers Θ (K.bound i lam c t st) st s)
    (hn : ∀ d, s.S.Live d → st.S.Live d) (hr : ∀ r a₀ a, a₀ ∈ st.S.D r → Renewed st s a₀ a → a ∈ s.S.D r → a ∈ st.S.D r ∧ st.S.flat.Active a)
    (he : K.sig.endSelf = true → ∃ p, t.receiver = some p ∧ Relinquished (K.bound i lam c t st) K.sig t p st i h s) : K.Settles W lam c t st i h s :=
  ⟨hc.own hn hr, fun h => let ⟨p, h₁, h₂⟩ := he h; ⟨p, h₁, h₂, hp.stationary⟩, Crew.declares_bare hW⟩

/-! ## The actual operations of a context, between their actual states -/

/-- The represented operation is one of the context `c`. -/
def Rec.ownOp (c : Nat) (r : Rec Θ X) : Bool := match r.act with
  | .op d (.core _) _ _ _ => decide (d = c)
  | _ => false

theorem Rec.of_own {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} : (Rec.of c d o st st' : Rec Θ X).ownOp c = true := by simp [Rec.of, Rec.ownOp]

/-- The records `rs` lead from the state `st` to the state `s`: each one starts where the previous one has ended. -/
def Chained : List (Rec Θ X) → Shared → Shared → Prop
  | [], st, s => s = st
  | r :: rs, st, s => r.pre = st ∧ Chained rs r.post s

theorem Chained.split : ∀ {l l' : List (Rec Θ X)} {st s : Shared}, Chained (l ++ l') st s → ∃ m, Chained l st m ∧ Chained l' m s
  | [], _, st, _, h => ⟨st, rfl, h⟩
  | _ :: _, _, _, _, ⟨e, h⟩ => let ⟨m, h₁, h₂⟩ := Chained.split h; ⟨m, ⟨e, h₁⟩, h₂⟩

/-- **The operations of `c` in an execution are separated by the steps that are not operations of `c`** (B4.3; B7.1), whatever these are. -/
theorem Chained.paced {R : Shared → Shared → Prop} {c : Nat} : ∀ {l : List (Rec Θ X)} {st s : Shared}, Chained l st s → (∀ r ∈ l, (r.ownOp c = true → r.Genuine) ∧ (r.ownOp c = false → R r.pre r.post)) → Paced R st (l.filter (·.ownOp c)) s
  | [], _, _, h, _ => by cases (show _ = _ from h); exact .start
  | r :: l, st, s, ⟨e, h⟩, hR => by
    subst e
    have ih := h.paced fun x hx => hR x (.tail _ hx)
    by_cases hr : r.ownOp c = true
    · rw [List.filter_cons_of_pos hr]
      exact (Paced.done (h := []) (r := r) ((hR r (.head _)).1 hr) .start).append ih
    · rw [List.filter_cons_of_neg hr]
      exact (Paced.wait .start ((hR r (.head _)).2 (by simpa using hr))).append ih

end

section
variable {P : Program Θ Empty} {m : Mach}

theorem records_chained {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') : Chained (records h (sharedAt s')) (sharedAt s) (sharedAt s') := by
  induction hr with
  | nil => exact rfl
  | cons _ hr ih => rw [records_cons hr]; exact ⟨rfl, ih⟩

theorem records_snoc : ∀ (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) (σ : Config (Ctl Θ Empty)) (a : Act Θ Empty) (e : Shared), records (h ++ [(σ, a)]) e = records h σ.st ++ [⟨a, σ.st, e⟩]
  | [], _, _, _ => rfl
  | [_], _, _, _ => rfl
  | _ :: y :: h, σ, a, e => congrArg (_ :: ·) (records_snoc (y :: h) σ a e)

/-- An operation of the history of `c` is a successful request between its actual states; another transition of `c` changes no shared component. A record that creates a context is that of a launch. -/
theorem records_genuine {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') {c : Nat} :
    ∀ r ∈ records h (sharedAt s'), (r.ownOp c = true → r.Genuine) ∧ (r.ownOp c = false → (∀ x ∈ h, x.2.ctx = c) → r.post = r.pre) ∧ (Unlaunched h → ∀ e, ¬ r.Creates e) := by
  induction hr with
  | nil => exact nofun
  | @cons σ a s₁ s₂ h hst hr ih =>
    rw [records_cons hr]
    refine List.forall_mem_cons.2 ⟨?_, fun r hr => ?_⟩
    · cases hst with
      | tau | complete | trap | exhausted => exact ⟨nofun, fun _ _ => rfl, fun _ _ h => h⟩
      | failed => exact (by assumption : Empty).elim
      | @op d q r o out hq hr _ hout =>
        cases r with
        | ext x => exact x.elim
        | core dm =>
          obtain ⟨w, hs, -, hlb, hf, -⟩ := hout
          refine ⟨fun _ => ⟨d, dm, o, w, ?_, hs⟩, fun ho hc => absurd (hc _ (.head _)) (decide_eq_false_iff_not.1 ho), fun hone e he => ?_⟩
          · show (⟨_, _, _⟩ : Rec Θ Empty) = ⟨_, _, _⟩
            rw [hlb, brings_recorded hr hf]
          · replace he : (P.brings q σ.st.S out).map Prod.fst = some e := he
            rw [brings_recorded hr hf] at he
            have hn := hone _ (.head _)
            cases dm <;> first | (cases he; done) | exact hn trivial
    · obtain ⟨g₁, g₂, g₃⟩ := ih r hr
      exact ⟨g₁, fun ho hc => g₂ ho fun x hx => hc x (.tail _ hx), fun hone => g₃ fun x hx => hone x (.tail _ hx)⟩

end

end Ern.ControlFlow
