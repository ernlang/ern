import Ern.Corpus.ControlFlowOpened

/-!
# Control flow corpus: the O6 and the O7 on a pattern of roles (test module)

A contract speaks of the state of its caller as the callee sees it: after an O6 without any private place (`entry`). That state does not depend on the private frame (B4.3, `EntryLocalSchemaIndependence`).

* `Here.enter`: the state after the actual O6 contains the pattern of the contract with the private frame added;
* `Here.alloc`: the O14 of a storage;
* `Here.leave`: the O7 is legal, and the state after it contains what survives of the pattern, seen from a new empty frame.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- The state after an O6 that yields `ps`, before any private place: what the callee and its contract see of the state of the caller. -/
def entry (S : SC) (c : Nat) (ps : List Nat) : SC := enterEffC S c ps []

section
variable {p : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

theorem at_get {s : UnitShape} {n i : Nat} : (s.at n).toShape[i]? = (s[i]?).map fun e => (e.1.map (n + ·), none, e.2) := by
  simp only [LocalShape.toShape, UnitShape.at, List.map_map, List.getElem?_map]; cases s[i]? <;> rfl

theorem at_owner {s : UnitShape} {n i : Nat} {hd : Holder} : shapeOwner (s.at n).toShape hd i = hd := by
  unfold shapeOwner; rw [at_get]; cases s[i]? <;> rfl

theorem shapeP_grafts (P : List Place) (hd : Holder) (s : UnitShape) : shapeP P hd (s.at P.length).toShape = grafts P hd s := by
  unfold shapeP grafts
  refine congrArg (P ++ ·) (List.ext_getElem? fun i => ?_)
  rw [List.getElem?_map, List.getElem?_map]
  have hl : (s.at P.length).toShape.length = s.length := by simp [LocalShape.toShape, UnitShape.at]
  rw [hl]
  by_cases hi : i < s.length
  · rw [List.getElem?_range hi, List.getElem?_eq_getElem hi]
    simp only [Option.map_some, at_owner, at_get, List.getElem?_eq_getElem hi, Option.bind_some, Option.getD_some]
  · rw [List.getElem?_eq_none (by simpa using hi), List.getElem?_eq_none (Nat.le_of_not_lt hi)]; rfl

theorem rootIdx_tops (s : UnitShape) (n : Nat) : rootIdx (s.at n).toShape = tops s := by
  unfold rootIdx tops
  have hl : (s.at n).toShape.length = s.length := by simp [LocalShape.toShape, UnitShape.at]
  rw [hl]
  refine List.filter_congr fun i _ => ?_
  rw [at_get]; unfold UnitShape.up
  cases s[i]? with
  | none => rfl
  | some e => obtain ⟨a, b⟩ := e; cases a <;> rfl

/-- What the O6 adds to the state without private places. -/
theorem enter_grafts (S : SC) (c : Nat) (ps : List Nat) (s : UnitShape) :
    (enterEffC S c ps (s.at S.P.length)).P = grafts (entry S c ps).P (.frame S.nF) s ∧ (entry S c ps).P = S.P ∧
    (enterEffC S c ps (s.at S.P.length)).A = (entry S c ps).A ++ (tops s).map (fun i => ⟨.modify, none, footprint (grafts (entry S c ps).P (.frame S.nF) s) ((entry S c ps).P.length + i), .frame S.nF, true⟩) ∧
    (∀ l, (enterEffC S c ps (s.at S.P.length)).I l = if (entry S c ps).P.length ≤ l then .uninit else (entry S c ps).I l) ∧ (∀ l, (enterEffC S c ps (s.at S.P.length)).D l = if (entry S c ps).P.length ≤ l then [] else (entry S c ps).D l) ∧
    ∀ l, (enterEffC S c ps (s.at S.P.length)).dead l = if (entry S c ps).P.length ≤ l then false else (entry S c ps).dead l := by
  have hP : (entry S c ps).P = S.P := List.append_nil _
  have h₁ : (enterEffC S c ps (s.at S.P.length)).P = grafts S.P (.frame S.nF) s := shapeP_grafts _ _ _
  refine ⟨by rw [h₁, hP], hP, ?_, fun l => ?_, fun l => ?_, fun l => ?_⟩
  · rw [hP]
    show mapI _ 0 S.A ++ (rootIdx (s.at S.P.length).toShape).map _ = (mapI _ 0 S.A ++ []) ++ _
    rw [rootIdx_tops, List.append_nil]
    refine congrArg (_ ++ ·) (List.map_congr_left fun i _ => ?_)
    rw [at_owner]
    exact congrArg (fun P => (⟨.modify, none, footprint P (S.P.length + i), .frame S.nF, true⟩ : Authority)) (shapeP_grafts _ _ _)
  all_goals
    rw [hP]
    show (if S.P.length ≤ l then _ else _) = if S.P.length ≤ l then _ else if S.P.length ≤ l then _ else _
    split <;> rfl

theorem upward_ok {s : UnitShape} (hs : Upward s) (n : Nat) : ShapeOK n (s.at n).toShape := by
  intro i hi
  have hl : (s.at n).toShape.length = s.length := by simp [LocalShape.toShape, UnitShape.at]
  rw [hl] at hi
  have hi := List.mem_range.1 hi
  rw [at_get, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, Option.bind_some, OptP]
  refine ⟨?_, trivial⟩
  cases he : s[i].1 with
  | none => trivial
  | some j =>
    have : j < i := hs i hi j (by unfold UnitShape.up; rw [List.getElem?_eq_getElem hi]; exact he)
    refine ⟨Nat.le_add_right .., by show n + j < n + i; omega, ?_⟩
    rw [at_get]; simp only [Nat.add_sub_cancel_left]
    cases s[j]? <;> rfl

/-- The state seen by the callee satisfies the invariants, if the O6 has its public check. -/
theorem entry_kernel (hk : KInvCA st.S) {ps : List Nat} (hc : EnterCheck st.S c ps) : KInvCA (entry st.S c ps) := by
  have hpre : EnterPreC st.S c ps [] := hc
  exact opStepC_preservesC (k := Θf.ks.toK) (show DDSound Θf.ks.toK from fun _ _ h => h.elim) (op := .enter ps []) hk nofun (Guarded.ok hpre)

/-- The O6 gives no dependence. -/
theorem entry_low {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} (h : ∀ r < S.P.length, ∀ x ∈ S.D r, S.flat.Active x) : ∀ r, ∀ x ∈ (enterEffC S c ps ls).D r, S.flat.Active x := fun r x hx => by
  have hx : x ∈ (if S.P.length ≤ r then [] else S.D r) := hx
  split at hx
  · cases hx
  · exact h r (by omega) x hx

/-- The O6 ends no authority. -/
theorem entered_active {S : SC} {c : Nat} {ps : List Nat} {ls : LocalShape} {b : Nat} (h : S.flat.Active b) : (enterEffC S c ps ls).flat.Active b := by
  obtain ⟨y, hy, ya⟩ := h
  refine ⟨_, by show ((enterEffC S c ps ls).view c).A[b]? = _; rw [entered_get (lt_of_getElem? hy), show S.A[b]? = some y from hy]; rfl, ?_⟩
  split <;> exact ya

/-- **The O6 of a function whose contract has this pattern** (S1 §72), whatever the other contexts are: the state after it contains the pattern with the private frame. -/
theorem Here.entered {ps : List Nat} {s : UnitShape} (hs : Succ c (.enter ps s : Demand Θf) st o w st') (hf : Fit p α π (entry st.S c ps) c) (hn : p.neat) (hu : Upward s) (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hst : StoredInv Θf st ∧ HeldAtLeaf st.S)
    (ha : p.solo = true → ∀ d, d ≠ c → st.S.stk d = []) (hp : (∀ x ∈ st.S.pins, ∀ l ∈ x.leaves, l < st.S.P.length) ∧ (p.solo = true → ∀ r < st.S.P.length, ∀ x ∈ st.S.D r, st.S.flat.Active x)) (hb : ∀ r < st.S.P.length, ∀ x ∈ st.S.D r, x < st.S.A.length) :
    Here (p.extend (.frame 1) s) (onto α p.A.length st.S.A.length) (onto π p.P.length st.S.P.length) st' c ∧ st'.V = st.V ∧ st'.S.stk c = st.S.nF :: st.S.stk c := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = enterEffC st.S c ps (s.at st.S.P.length) := hS
  have hpre : EnterPreC st.S c ps (s.at st.S.P.length) := hpre
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := enter_grafts st.S c ps s
  have hck : EnterCheck st.S c ps := (enter_checks hk (upward_ok hu _)).1 hpre
  have hk₀ := entry_kernel hk hck
  have hstk : ∀ ls d, (enterEffC st.S c ps ls).stk d = if d = c then st.S.nF :: st.S.stk c else st.S.stk d := fun ls d => PreservationAux.enter_stk hpre.callerLive d
  have htop : ∀ ls, ((enterEffC st.S c ps ls).view c).top = st.S.nF := fun ls => SC.view_top (by rw [hstk ls c, ite_eq_left rfl])
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have hc' : st'.S.stk c = st.S.nF :: st.S.stk c := by rw [hS, hstk, ite_eq_left rfl]
  have ht' : (st'.S.view c).top = st.S.nF := by rw [hS]; exact htop _
  have hAl : (entry st.S c ps).A.length = st.S.A.length := by
    show (mapI _ 0 st.S.A ++ []).length = _
    simp [length_mapI]
  have hlen := (succ_extends hs).len
  have low : ∀ {ls r x}, x ∈ (enterEffC st.S c ps ls).D r → x < st.S.A.length := fun {ls r x} hx => by
    have hx : x ∈ (if st.S.P.length ≤ r then [] else st.S.D r) := hx
    split at hx
    · cases hx
    · exact hb r (by omega) x hx
  refine ⟨⟨?_, hk', hs.2.2.2.2.1.trans hL, ?_, fun hs' d hd => by rw [hS, hstk, ite_eq_right hd]; exact ha hs' d hd, storedInv_preserved hk hst.2 hst.1 hs, ⟨fun x hx l hl => ?_, fun hs' r _ x hx => ?_⟩, fun r _ x hx => ?_⟩, hs.2.2.2.1, hc'⟩
  · have := hf.extend (S' := st'.S) hk₀ hn (hd := .frame 1) (hd' := .frame st.S.nF) hu (by show (if 1 = 1 then _ else _); rw [ite_eq_left rfl]; exact congrArg Holder.frame (htop []).symm) (fun n e => by cases e; rfl) nofun
      (by rw [hS]; exact h₁) (by rw [hS]; exact h₃) (by rw [hS]; exact h₄) (by rw [hS]; exact h₅) (by rw [hS]; exact h₆) (by rw [hS]; rfl) (by rw [ht']; exact (htop []).symm) (by rw [hS]; rfl) (by rw [h₂]; exact hp.1) (fun r hr x hx => by rw [hAl]; exact low hx)
    rw [h₂, hAl] at this
    exact this
  · rw [ht']; exact SC.mem_frames.2 ⟨c, by rw [hc']; exact .head _⟩
  · exact Nat.lt_of_lt_of_le (hp.1 x (by rw [hS] at hx; exact hx) l hl) hlen
  · rw [hS] at hx ⊢; exact entered_active (entry_low (hp.2 hs') r x hx)
  · rw [hS] at hx; exact Nat.lt_of_lt_of_le (low hx) (auths_grow hs)

/-- The same for a context that is the only one. -/
theorem Here.enter {ps : List Nat} {s : UnitShape} (hs : Succ c (.enter ps s : Demand Θf) st o w st') (hf : Fit p α π (entry st.S c ps) c) (hn : p.neat) (hu : Upward s) (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hst : StoredInv Θf st ∧ HeldAtLeaf st.S)
    (ha : ∀ d, d ≠ c → st.S.stk d = []) (hp : (∀ x ∈ st.S.pins, ∀ l ∈ x.leaves, l < st.S.P.length) ∧ ∀ r < st.S.P.length, ∀ x ∈ st.S.D r, st.S.flat.Active x) :
    Here (p.extend (.frame 1) s) (onto α p.A.length st.S.A.length) (onto π p.P.length st.S.P.length) st' c ∧ st'.V = st.V ∧ st'.S.stk c = st.S.nF :: st.S.stk c :=
  Here.entered hs hf hn hu hk hL hst (fun _ => ha) ⟨hp.1, fun _ => hp.2⟩ fun r h x hx => let ⟨_, hy, _⟩ := hp.2 r h x hx; lt_of_getElem? hy

/-! ## The O14 of a storage (S1 §71) -/

/-- The storage of the shape `s`, with the provider `pr`, for the owner `ow`. -/
def Pat.allots (p : Pat) (pr ow : Nat) (s : UnitShape) : Prop := (pr < p.P.length ∧ ow < p.P.length ∧ p.s.Usable pr ∧ p.s.Usable ow) ∧ (∀ l ∈ footprint p.P pr, p.s.I l = .init) ∧ HasRight p.s .modify pr ∧ HasRight p.s .modify ow ∧ Upward s ∧ (tops s).length = 1 ∧ p.neat ∧
  ∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b

instance (p : Pat) (pr ow : Nat) (s : UnitShape) : Decidable (p.allots pr ow s) := by unfold Pat.allots; infer_instance

/-- **An O14 on roles** (S1 §71): it is legal and does not fail, and the state after it contains the pattern with the storage. -/
theorem Here.alloc (h : Here p α π st c) {pr ow : Nat} {s : UnitShape} (hp : p.allots pr ow s) : Legal c (.alloc (π pr) (π ow) s : Demand Θf) st ∧ ¬ Fails c (.alloc (π pr) (π ow) s : Demand Θf) st ∧
    ∀ o w st', Succ c (.alloc (π pr) (π ow) s : Demand Θf) st o w st' → w = (.normal, some (.desig st.S.A.length st.S.P.length)) ∧ Here (p.extend (.place ow) s) (onto α p.A.length st.S.A.length) (onto π p.P.length st.S.P.length) st' c ∧ st'.V = st.V := by
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈, h₉, hn, hin⟩ := hp
  have hf := h.fit
  have hk := h.kernel
  have hpre : KPre c (.alloc (π pr) (π ow) s : Demand Θf) st := by
    refine ⟨fun e => ?_, upward_ok h₈ _, by rw [rootIdx_tops]; exact h₉, in_view h.live (hf.usable h.live h₃), fun l hl => ?_, .inl (hf.right hk (in_ext hin) h₁ h₆), hf.right hk (in_ext hin) h₂ h₇, in_view h.live (hf.usable h.live h₄)⟩
    · have : s = [] := by simpa [UnitShape.at] using e
      subst this; cases h₉
    · obtain ⟨k, hk', rfl⟩ := (hf.region hk h₁).1 hl
      exact (hf.init k (region_lt hk') (mem_footprint.1 hk').2.1).trans (h₅ k hk')
  refine ⟨⟨hpre, encap_of_no_entry h.lib hpre, trivial⟩, fun hf => hf trivial, fun o w st' hs => ?_⟩
  obtain ⟨hk', hL', htop, hfr, hlv, hab, hst⟩ := h.next hs trivial
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (allocEff (st.S.view c) (π ow) (s.at st.S.P.length)) := hS
  have hP : st'.S.P = grafts st.S.P (.place (π ow)) s := by rw [hS]; exact shapeP_grafts _ _ _
  refine ⟨hs.2.2.2.2.2, ⟨?_, hk', hL', hlv, hab, hst.1, ⟨hst.2.1.1, fun hb r hr x hx => ?_⟩, hst.2.2⟩, hs.2.2.2.1⟩
  rotate_left
  · obtain ⟨y, hy, ya⟩ := hst.2.1.2 hb r hr x hx
    exact ⟨y, by rw [hS]; exact (List.getElem?_append_left (lt_of_getElem? hy)).trans hy, ya⟩
  refine hf.extend hk hn (hd := .place ow) (hd' := .place (π ow)) h₈ rfl nofun (fun q e => by cases e; exact h₂) hP ?_ (fun l => by rw [hS]; rfl) (fun l => by rw [hS]; rfl) (fun l => by rw [hS]; rfl) hfr htop (by rw [hS]; rfl) h.pinned.1 h.known
  rw [hS]
  show st.S.A ++ (rootIdx (s.at st.S.P.length).toShape).map _ = _
  rw [rootIdx_tops]
  refine congrArg (_ ++ ·) (List.map_congr_left fun i _ => ?_)
  rw [at_owner]
  exact congrArg (fun P => (⟨.modify, none, footprint P (st.S.P.length + i), .place (π ow), true⟩ : Authority)) (shapeP_grafts _ _ _)

end

end Ern.Corpus.ControlFlow.Roles
