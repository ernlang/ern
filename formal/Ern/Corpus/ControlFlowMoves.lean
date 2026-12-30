import Ern.Corpus.ControlFlowRoles
import Ern.Corpus.ControlFlowRefused
import Ern.Corpus.ControlFlowQuiet
import Ern.Corpus.ControlFlowTries

/-!
# Control flow corpus: the operations on a pattern of roles (test module)

For each operation on roles, a finite condition on the pattern gives its legality in every state that contains it, and the pattern of the state after it (S1 §60–§73). The state is arbitrary outside the pattern (`Fit`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-! ## The contracts of these witnesses -/

/-- A value owes its end as long as one of its leaves contains 49, at each boundary that has no consumer (B2.3.2). The representation of an authority is never 49. -/
def dueF : EndPoint → EndPart → Boundary → Prop
  | _, .place _ ls, .endV _ | _, .place _ ls, .free _ | _, .place _ ls, .exit => ∀ l ∈ ls.map (·.2), l ≠ some 49
  | _, _, _ => True

instance (e : EndPoint) (p : EndPart) (k : Boundary) : Decidable (dueF e p k) := by unfold dueF; split <;> infer_instance

/-- The contracts of the witnesses with these duties: every leaf is ordinary, every provider has storage, and no leaf is pinned by a declaration. -/
abbrev Θf : Contracts := capΘ [] (fun _ _ _ => True) dueF

theorem ordinaryF (l : Nat) : Ordinary Θf l := by
  constructor
  · rintro ⟨-, a, b, h⟩
  · nofun

theorem unsyncedF (l : Nat) : Θf.ks.SharedDiscipline l ≠ some .synchronized := (ordinaryF l).2

theorem unpinnedF (l : Nat) : ¬ Θf.ks.toK.Pinned l := fun h => h

section
variable {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

/-! ## The legality on the state (S1 §60, §62, §66, §67) -/

theorem live_top (hf : (st.S.view c).top ∈ st.S.frames) : st.S.Live c := Decidable.byContradiction fun hn => by
  rw [SC.view_top_dead hn] at hf; exact SC.noFrame_not_mem hf

theorem usable_leaf (hk : KInvCA st.S) {q l : Nat} (hu : st.S.flat.Usable q) (hl : l ∈ region st.S q) : st.S.flat.Usable l :=
  usable_of_partOf hk.1.1.2 _ l q (Nat.lt_succ_self l) (mem_footprint.1 hl).2.2 hu

theorem anchors_valid (hk : KInvCA st.S) {l : Nat} (hu : st.S.flat.Usable l) : DepsValid (st.S.view c) l := fun q _ hq x hx =>
  hk.1.2.1.1.2.2.1 q (usable_up hk.1.1.2 hq hu) x hx

theorem in_view (hf : (st.S.view c).top ∈ st.S.frames) {q : Nat} (hu : st.S.flat.Usable q) : (st.S.view c).Usable q :=
  (usable_mem_congr (t := st.S.flat) (F' := (st.S.view c).F) fun _ => SC.mem_view_F (live_top hf)).2 hu

/-- The read of a usable place through an exercised authority (S1 §66; B1.4.2). -/
theorem read_ok (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hf : (st.S.view c).top ∈ st.S.frames) {a q : Nat} (hu : st.S.flat.Usable q) (he : (st.S.view c).ExercisableAt a .observe) (hm : ∀ l ∈ region st.S q, effective st.S.flat a l ≠ none)
    (hi : ∀ l ∈ region st.S q, st.S.I l = .init) (hv : ∀ l ∈ region st.S q, ∃ v, st.V l = some v ∧ v < 100) : Legal c (.readV a q : Demand Θf) st := by
  have hpre : KPre c (.readV a q : Demand Θf) st := ⟨fun l hl => ⟨q, List.mem_range.2 hu.lt, in_view hf hu, hl⟩, hi, he, hm, fun l hl => anchors_valid hk (usable_leaf hk hu hl)⟩
  refine ⟨hpre, encap_of_no_entry hL hpre, hu, fun l _ h => absurd h (unsyncedF l), fun l _ h => absurd h (ordinaryF l).1, fun l hl _ => ?_⟩
  obtain ⟨v, h₁, h₂⟩ := hv l hl
  rw [h₁]; exact h₂

/-- The write of a leaf through an authority with the effective mode `Modify` (S1 §67; B1.4.2–5): the leaf holds no authority. -/
theorem write_ok (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hf : (st.S.view c).top ∈ st.S.frames) {a q v : Nat} (hu : st.S.flat.Usable q) (hq : region st.S q = [q]) (he : (st.S.view c).ExercisableAt a .modify)
    (hm : effective st.S.flat a q = some .modify) (hh : ∀ b, ¬ HeldBy st.S b q) (hv : v < 100) : Legal c (.write a q [v] : Demand Θf) st := by
  have hs : ∀ {l}, l ∈ region st.S q → l = q := fun h => by rw [hq] at h; exact List.mem_singleton.1 h
  have hpre : KPre c (.write a q [v] : Demand Θf) st := ⟨fun l hl => ⟨q, List.mem_range.2 hu.lt, in_view hf hu, hl⟩, he, fun l hl => by rw [hs hl]; exact hm,
    fun l hl b _ hb => by rw [hs hl]; exact effective_exclusive hk.1.2.1.1.1 (Ne.symm hb) hm, fun l hl => anchors_valid hk (usable_leaf hk hu hl)⟩
  refine ⟨hpre, encap_of_no_entry hL hpre, hu, fun l _ h => absurd h (unsyncedF l), by rw [hq]; rfl, fun l hl v' h' => ?_, fun l hl _ b _ hb => ?_⟩
  · rw [hq] at h'; rw [hs hl] at h' ⊢
    simp [assoc] at h'; exact h' ▸ hv
  · rw [hs hl] at hb; exact (hh b hb).elim

/-- The derivation from an exercised authority, in a mode that its effective one permits (S1 §60): the exclusivity follows from the invariants. -/
theorem derive_ok (hk : KInvCA st.S) (hL : st.L = ⟨[], []⟩) (hf : (st.S.view c).top ∈ st.S.frames) {a q : Nat} {m : Mode} (hu : st.S.flat.Usable q) (he : (st.S.view c).ExercisableAt a m) (hm : ∀ l ∈ region st.S q, Access.Allows (effective st.S.flat a l) m) :
    Legal c (.derive a q m : Demand Θf) st := by
  obtain ⟨y, hy, ya⟩ : st.S.flat.Active a := by cases he with | base h₁ h₂ => exact ⟨_, h₁, h₂⟩ | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
  have cov : ∀ l ∈ region st.S q, ∃ e, effective st.S.flat a l = some e ∧ m.le e := fun l hl => by
    have := hm l hl
    cases he : effective st.S.flat a l with
    | none => rw [he] at this; exact this.elim
    | some e => rw [he] at this; exact ⟨e, rfl, this⟩
  have hpre : KPre c (.derive a q m : Demand Θf) st := by
    refine ⟨⟨y, hy, ya⟩, he, I2.ancs_active hk.1.2.1.1.2.1 ⟨y, hy, ya⟩, fun l hl => ⟨(mem_footprint.1 hl).1, (mem_footprint.1 hl).2.1⟩, fun l hl => ?_, hm, fun b _ => ?_, (SC.mem_view_F (live_top hf)).2 hf⟩
    · obtain ⟨e, h₁, -⟩ := cov l hl
      obtain ⟨x, hx, -, hxl, -⟩ := effective_some h₁
      cases (show st.S.flat.A[a]? = some y from hy).symm.trans hx
      unfold S3.afp; rw [show (st.S.view c).A[a]? = some y from hy]; exact hxl
    · show OptP (st.S.A[b]?) _ True
      cases hz : st.S.A[b]? with
      | none => trivial
      | some z =>
        intro za hna ⟨l, hl, zl⟩
        obtain ⟨e, h₁, h₂⟩ := cov l hl
        obtain ⟨x, hx, -, hxl, hxe⟩ := effective_some h₁
        cases (show st.S.flat.A[a]? = some y from hy).symm.trans hx
        have hne : b ≠ a := fun e => hna (e ▸ .head _)
        by_cases hd : a ∈ st.S.flat.ancs b
        · have hmem : z.mode ∈ descModes st.S.flat a l := Access.mem_descModes.2 ⟨b, z, hz, za, zl, hd, rfl⟩
          rcases effOf_cases hxe with ⟨h₃, -⟩ | ⟨-, h₃, rfl⟩
          · rw [h₃] at hmem; cases hmem
          · refine ⟨?_, by cases m <;> simp_all [Mode.le]⟩
            cases hzm : z.mode with
            | observe => rfl
            | modify => exact absurd (hzm ▸ hmem) h₃
        · obtain ⟨h₃, h₄⟩ := hk.1.2.1.1.1 b a z y l hne hz hy za ya zl hxl (fun h' => hna (.tail _ h')) hd
          refine ⟨h₃, ?_⟩
          have := Access.effective_le (s := st.S.flat) hy h₁
          rw [h₄] at this
          cases m with
          | observe => rfl
          | modify => rcases h₂ with h₂ | rfl <;> simp_all [Mode.le]
  exact ⟨hpre, encap_of_no_entry hL hpre, hu⟩

/-- The end of an authority that is the origin of no active one and the anchor of no other place (S1 §62). -/
theorem release_ok (hL : st.L = ⟨[], []⟩) {a : Nat} {y : Authority} (hy : st.S.A[a]? = some y) (ya : y.active = true) (yo : y.origin ≠ none) (hh : HolderRight (st.S.view c) y.holder)
    (hd : ∀ b, st.S.flat.Active b → a ∉ st.S.flat.ancs b) (hq : ∀ q, st.S.flat.Usable q → a ∈ st.S.D q → y.holder = .place q) (hf : (st.S.view c).top ∈ st.S.frames) : Legal c (.release a : Demand Θf) st := by
  have hy' : (st.S.view c).A[a]? = some y := hy
  have hpre : KPre c (.release a : Demand Θf) st := by
    refine ⟨⟨y, hy, ya⟩, by rw [hy']; exact yo, by rw [hy']; exact hh, fun b _ hb hba => hd b hba hb, fun q _ hu hq' => ?_⟩
    rw [hy']; exact congrArg some (hq q (PreservationAux.view_usable_flat (live_top hf) hu) hq')
  refine ⟨hpre, encap_of_no_entry hL hpre, ?_⟩
  show dueF _ (carrier st a) (.release a)
  unfold carrier; split <;> trivial

end

/-! ## The state of an activation -/

/-- The state contains the pattern, and it is one of a running activation: the invariants hold, no library entry is open, the current frame is live, its context is the only one with a frame if the pattern says so, and each pin is on places that exist. -/
structure Here (p : Pat) (α π : Nat → Nat) (st : Shared) (c : Nat) : Prop where
  fit : Fit p α π st.S c
  kernel : KInvCA st.S
  lib : st.L = ⟨[], []⟩
  live : (st.S.view c).top ∈ st.S.frames
  alone : p.solo = true → ∀ d, d ≠ c → st.S.stk d = []
  stored : StoredInv Θf st ∧ HeldAtLeaf st.S
  /-- What is pinned exists, and each dependence of a place, usable or not, is active, if the context is the only one. -/
  pinned : (∀ x ∈ st.S.pins, ∀ l ∈ x.leaves, l < st.S.P.length) ∧ (p.solo = true → ∀ r < st.S.P.length, ∀ x ∈ st.S.D r, st.S.flat.Active x)
  /-- The dependences are authorities of the state. -/
  known : ∀ r < st.S.P.length, ∀ x ∈ st.S.D r, x < st.S.A.length

theorem live_stack {S : SC} {c : Nat} (h : (S.view c).top ∈ S.frames) (ha : ∀ d, d ≠ c → S.stk d = []) : ∃ B, S.stk c = (S.view c).top :: B := by
  have hl : S.Live c := Decidable.byContradiction fun hn => by rw [SC.view_top_dead hn] at h; exact SC.noFrame_not_mem h
  obtain ⟨d, hd⟩ := SC.mem_frames.1 h
  have : d = c := Decidable.byContradiction fun hn => by rw [ha d hn] at hd; cases hd
  subst this
  cases hs : S.stk d with
  | nil => rw [hs] at hd; cases hd
  | cons f B => exact ⟨B, by rw [SC.view_top hs]⟩

/-- The stack of a live context starts with its current frame. -/
theorem running_stack {S : SC} {c : Nat} (hk : KInvCA S) (h : (S.view c).top ∈ S.frames) : ∃ B, S.stk c = (S.view c).top :: B := by
  have hl : S.Live c := Decidable.byContradiction fun hn => by rw [SC.view_top_dead hn] at h; exact SC.noFrame_not_mem h
  cases hs : S.stk c with
  | nil => exact absurd hs (hk.1.1.1.nonempty c hl)
  | cons f B => exact ⟨B, by rw [SC.view_top hs]⟩

theorem Here.above {p : Pat} {α π : Nat → Nat} {st : Shared} {c : Nat} (h : Here p α π st c) (hs : p.solo = true) : Topmost st.S (st.S.view c).top :=
  have ⟨_, hB⟩ := running_stack h.kernel h.live
  topmost_alone h.kernel hB (h.alone hs)

/-- The operations that open and close no frame, create and end no context, and read no mutex. -/
def Inward : Demand Θf → Prop
  | .bootEnter _ _ | .enter _ _ | .bootExit | .exit | .cas _ _ _ _ _ _ _ | .bootDerive _ _ _ | .pin _ _ | .unpin _ _ _ | .depend _ _ _ | .split _ _ _ | .endV _ | .launch _ _ _ | .finish | .mutex _ => False
  | _ => True

section
variable {p : Pat} {α π : Nat → Nat} {st st' : Shared} {c : Nat} {o : Obs} {w : Edge × Option LVal}

theorem succ_set {d : Demand Θf} (hs : Succ c d st o w st') (hd : Inward d) : ∃ t : S3, st'.S = st.S.set t := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d <;> first
    | exact hd.elim
    | exact ⟨_, hS⟩
    | exact ⟨st.S.flat, hS⟩

/-- No operation removes an authority from the list. -/
theorem auths_grow {d : Demand Θf} (hs : Succ c d st o w st') : st.S.A.length ≤ st'.S.A.length := (lrun_counted (succ_trace hs).restricted.run).1.auths

theorem Here.next (h : Here p α π st c) {d : Demand Θf} (hs : Succ c d st o w st') (hd : Inward d) :
    KInvCA st'.S ∧ st'.L = ⟨[], []⟩ ∧ (st'.S.view c).top = (st.S.view c).top ∧ st'.S.frames = st.S.frames ∧ (st'.S.view c).top ∈ st'.S.frames ∧ (p.solo = true → ∀ d, d ≠ c → st'.S.stk d = []) ∧ (StoredInv Θf st' ∧ HeldAtLeaf st'.S) ∧ ((∀ x ∈ st'.S.pins, ∀ l ∈ x.leaves, l < st'.S.P.length) ∧ (p.solo = true → ∀ r < st'.S.P.length, ∀ x ∈ st'.S.D r, st.S.flat.Active x)) ∧
      ∀ r < st'.S.P.length, ∀ x ∈ st'.S.D r, x < st'.S.A.length := by
  obtain ⟨t, hS⟩ := succ_set hs hd
  have hk' : KInvCA st'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) h.kernel hs
  have hlv : st.S.Live c := live_top h.live
  have htop : (st'.S.view c).top = (st.S.view c).top := by rw [hS]; exact view_top_kept hlv
  have hfr : st'.S.frames = st.S.frames := by rw [hS]; rfl
  obtain ⟨h₁, h₂⟩ := h.stored
  refine ⟨hk', hs.2.2.2.2.1.trans (by cases d <;> first | exact hd.elim | exact h.lib), htop, hfr, by rw [htop, hfr]; exact h.live, fun hb d hd' => by rw [hS]; exact h.alone hb d hd', storedInv_preserved h.kernel h₂ h₁ hs, ?_⟩
  have hl := (succ_extends hs).len
  obtain ⟨hpre, -, -, hS'⟩ := kout_ok hs.1 hs.2.2.1
  have hpn : st'.S.pins = st.S.pins := by
    rw [hS']
    cases d <;> first
      | exact hd.elim
      | rfl
      | (show (releaseEff _ _).pins = _; unfold releaseEff; split <;> rfl)
      | (show (storeEff _ _ _).pins = _; unfold storeEff; split <;> rfl)
  have hD : ∀ r, ∀ x ∈ st'.S.D r, r < st'.S.P.length → (∃ r' < st.S.P.length, x ∈ st.S.D r') ∨ st.S.flat.Active x := by
    rw [hS']
    cases d <;> first
      | exact hd.elim
      | exact fun r x hx hr => .inl ⟨r, hr, hx⟩
      | skip
    case release a =>
      intro r x hx hr
      have hx : x ∈ (releaseEff (st.S.view c) a).D r := hx
      have hr : r < st.S.P.length := by
        have hr : r < (releaseEff (st.S.view c) a).P.length := hr
        unfold releaseEff at hr; split at hr <;> exact hr
      unfold releaseEff at hx
      split at hx
      · dsimp only at hx; split at hx
        · exact .inl ⟨r, hr, (List.mem_filter.1 hx).1⟩
        · exact .inl ⟨r, hr, hx⟩
      · exact .inl ⟨r, hr, hx⟩
    case transfer a src b dst =>
      intro r x hx hr
      have hr : r < (st.S.P.map _).length := hr
      rw [List.length_map] at hr
      have hx : x ∈ (if partOf st.S.P r src then [] else st.S.D r ++ movedTo (st.S.view c) src dst r) := hx
      split at hx
      · cases hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact .inl ⟨r, hr, hx⟩
        · obtain ⟨r', hr', hx⟩ := List.mem_flatMap.1 hx; exact .inl ⟨r', List.mem_range.1 (List.mem_filter.1 hr').1, hx⟩
    case install y a q =>
      intro r x hx hr
      have hx : x ∈ (storeEff (st.S.view c) y q).D r := hx
      have hr : r < st.S.P.length := by
        have hr : r < (storeEff (st.S.view c) y q).P.length := hr
        unfold storeEff at hr; split at hr <;> exact hr
      unfold storeEff at hx
      split at hx
      · rename_i z hz
        dsimp only at hx; split at hx
        · rcases List.mem_append.1 hx with hx | hx
          · exact .inl ⟨q, hpre.usable.lt, hx⟩
          · rw [List.mem_singleton.1 hx]; 
            have := hpre.derivedHeld
            rw [hz] at this; exact .inr ⟨z, hz, this.1⟩
        · exact .inl ⟨r, hr, hx⟩
      · exact .inl ⟨r, hr, hx⟩
    case alloc pr ow s =>
      intro r x hx _
      have hx : x ∈ (if st.S.P.length ≤ r then [] else st.S.D r) := hx
      split at hx
      · cases hx
      · exact .inl ⟨r, by omega, hx⟩
  exact ⟨⟨fun x hx l hl' => Nat.lt_of_lt_of_le (h.pinned.1 x (hpn ▸ hx) l hl') hl, fun hb r hr x hx => (hD r x hx hr).elim (fun ⟨r', hr', hx⟩ => h.pinned.2 hb r' hr' x hx) id⟩,
    fun r hr x hx => Nat.lt_of_lt_of_le ((hD r x hx hr).elim (fun ⟨r', hr', hx⟩ => h.known r' hr' x hx) fun ⟨y, hy, _⟩ => lt_of_getElem? hy) (auths_grow hs)⟩

/-! ## The pattern after an operation that keeps the places -/

/-- What an operation that changes neither the places nor their owners has to give for the pattern after it. -/
theorem Fit.remake (h : Fit p α π st.S c) {p' : Pat} {α' : Nat → Nat} {S' : SC} (hP : S'.P = st.S.P) (hfr : S'.frames = st.S.frames) (htop : (S'.view c).top = (st.S.view c).top) (hdd : S'.dead = st.S.dead) (hpn : S'.pins = st.S.pins)
    (hp : p'.P = p.P) (hd : p'.dead = p.dead) (hso : p'.solo = p.solo)
    (down : ∀ i o, p'.s.org i = some o → o < i) (lenA : ∀ i < p'.A.length, α' i < S'.A.length) (injA : ∀ i < p'.A.length, ∀ j < p'.A.length, α' i = α' j → i = j) (extern : ∀ i < p'.ext, i < p'.A.length ∧ S'.flat.Active (α' i))
    (base : p'.solo = false → ∀ o < p'.ext, ∀ i, p'.Inner i → α' i ∉ S'.flat.ancs (α' o))
    (row : ∀ i y, p'.ext ≤ i → p'.A[i]? = some y → ∃ z, S'.A[α' i]? = some z ∧ z.active = y.active ∧ (y.active = true → z.mode = y.mode ∧ z.origin = y.origin.map α' ∧ (∀ n, y.holder = .frame n → n = 1 ∨ p'.solo = false ∧ ∃ f, z.holder = .frame f) ∧ Image π (st.S.view c).top y.holder z.holder ∧
      (∀ o, y.origin = some o → o < p'.A.length) ∧ ∀ l, l ∈ z.footprint ↔ ∃ k ∈ y.footprint, k < p.P.length ∧ π k = l))
    (holders : ∀ (i q : Nat) (y : Authority), p'.ext ≤ i → p'.A[i]? = some y → y.holder = .place q → q < p.P.length)
    (init : ∀ q < p.P.length, isLeaf p.P q → S'.I (π q) = p'.s.I q) (deps : ∀ q < p.P.length, (∀ x, x ∈ S'.D (π q) ↔ ∃ k ∈ p'.s.D q, α' k = x) ∧ ∀ k ∈ p'.s.D q, k < p'.A.length)
    (shut : ∀ b y, S'.A[b]? = some y → y.active = true → (∀ i, p'.Inner i → b ≠ α' i) → (∀ o, y.origin = some o → ∀ i, p'.Inner i → o = α' i → p'.Lent i) ∧ y.holder ≠ .frame (st.S.view c).top ∧ ∀ q < p.P.length, y.holder ≠ .place (π q))
    (apart : ∀ r < st.S.P.length, (∀ q < p.P.length, r ≠ π q) → ∀ x ∈ S'.D r, ∀ i, p'.Inner i → x = α' i → p'.Lent i) : Fit p' α' π S' c := by
  have hF : ∀ f, f ∈ S'.flat.F ↔ f ∈ st.S.flat.F := fun f => by show f ∈ S'.frames ↔ f ∈ st.S.frames; rw [hfr]
  have hu : ∀ {q}, S'.flat.Usable q ↔ st.S.flat.Usable q := fun {q} => S3.Usable.congr hP hfr hdd
  have hpf : ∀ q, S'.flat.pframe q = st.S.flat.pframe q := fun q => S3.pframe_congr hP q
  have hs : p'.s.dead = p.s.dead := by funext q; show p'.dead.getD q false = _; rw [hd]; rfl
  exact {
    down := ⟨down, by rw [hp]; exact h.down.2⟩
    lenA, injA, extern, base
    lenP := by rw [hp, hP]; exact h.lenP
    injP := by rw [hp]; exact h.injP
    row := by rw [hp, htop]; exact row
    spot := by
      rw [hp, hP, htop, hdd, hs]
      intro q r hr
      obtain ⟨z, h₁, h₂, h₃, h₄, h₅⟩ := h.spot q r hr
      exact ⟨z, h₁, by rw [hso]; exact h₂, h₃, h₄, fun hn => by rw [hu, hpf]; exact h₅ hn⟩
    owners := by rw [hp]; exact h.owners
    holders := by rw [hp]; exact holders
    kids := by rw [hp, hP]; exact h.kids
    order := by rw [hp]; exact h.order
    init := by rw [hp]; exact init
    deps := by rw [hp]; exact deps
    pins := by
      rw [hp]
      intro q hq
      have : S'.flat.pin (π q) = st.S.flat.pin (π q) := by unfold S3.pin; show S'.pins.any _ = st.S.pins.any _; rw [hpn]
      rw [this]; exact h.pins q hq
    shut := by rw [hp, htop]; exact shut
    apart := by
      rw [hp, hP, htop]
      intro r z hz hn
      obtain ⟨h₁, h₂, -⟩ := h.apart r z hz hn
      exact ⟨h₁, h₂, apart r (lt_of_getElem? hz) hn⟩ }

theorem ancs_same {S S' : SC} (h : ∀ i, S'.flat.org i = S.flat.org i) : S'.flat.ancs = S.flat.ancs := by
  funext x; unfold S3.ancs; rw [show S'.flat.org = S.flat.org from funext h]

/-! ## The derivation (S1 §60) -/

/-- The pattern after a derivation from `i` on the place `q`. -/
def Pat.derive (p : Pat) (i q : Nat) (m : Mode) : Pat := { p with A := p.A ++ [⟨m, some i, footprint p.P q, .frame 1, true⟩] }

/-- The new authority of the state has the next role. -/
def grow (α : Nat → Nat) (n a : Nat) : Nat → Nat := fun j => if j = n then a else α j

theorem grow_new {α : Nat → Nat} {n a : Nat} : grow α n a n = a := ite_eq_left rfl
theorem grow_old {α : Nat → Nat} {n a j : Nat} (h : j < n) : grow α n a j = α j := ite_eq_right (Nat.ne_of_lt h)

/-- The condition on the pattern. -/
def Pat.derives (p : Pat) (i q : Nat) (m : Mode) : Prop := p.Inner i ∧ q < p.P.length ∧ p.s.Usable q ∧ p.s.ExercisableAt i m ∧ (∀ l ∈ footprint p.P q, Access.Allows (effective p.s i l) m) ∧ ∀ b < p.A.length, p.s.ExercisableAt b m → p.ext ≤ b

instance (p : Pat) (i q : Nat) (m : Mode) : Decidable (p.derives i q m) := by unfold Pat.derives; infer_instance

theorem in_ext {m : Mode} (h : ∀ b < p.A.length, p.s.ExercisableAt b m → p.ext ≤ b) : ∀ b, p.s.ExercisableAt b m → p.ext ≤ b := fun b hb => h b (by cases hb <;> exact lt_of_getElem? ‹_›) hb

/-- **One more authority in the frame, for a role that has it**: the state after it contains the pattern after it, if it keeps the inherited invariants. -/
theorem Here.enlarge (h : Here p α π st c) {i q : Nat} {m : Mode} (hi : p.Inner i) (hq : q < p.P.length) (hS : st'.S = st.S.set (deriveEff (st.S.view c) (α i) (region st.S (π q)) m)) (hL : st'.L = st.L) (hk' : KInvCA st'.S) (hst : StoredInv Θf st' ∧ HeldAtLeaf st'.S) :
    Here (p.derive i q m) (grow α p.A.length st.S.A.length) π st' c := by
  have hf := h.fit
  have hreg := fun {l} => hf.region h.kernel hq (l := l)
  have htop : (st'.S.view c).top = (st.S.view c).top := by rw [hS]; exact view_top_kept (live_top h.live)
  have hfr : st'.S.frames = st.S.frames := by rw [hS]; rfl
  have hA : st'.S.A = st.S.A ++ [⟨m, some (α i), region st.S (π q), .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  have hw : WF3 st.S.flat := h.kernel.1.1.2
  have old : ∀ {b}, b < st.S.A.length → st'.S.A[b]? = st.S.A[b]? := fun hb => by rw [hA, List.getElem?_append_left hb]
  have len : st'.S.A.length = st.S.A.length + 1 := by rw [hA]; simp
  have act : ∀ {b}, st.S.flat.Active b → st'.S.flat.Active b := fun ⟨y, hy, ya⟩ => ⟨y, (old (lt_of_getElem? hy)).trans hy, ya⟩
  have oldP : ∀ {j}, j < p.A.length → (p.derive i q m).A[j]? = p.A[j]? := fun hj => List.getElem?_append_left hj
  have lenP : (p.derive i q m).A.length = p.A.length + 1 := by simp [Pat.derive]
  have lentD : ∀ {j}, j < p.A.length → p.Lent j → (p.derive i q m).Lent j := fun hj h => ⟨h.1, by rw [oldP hj]; exact h.2⟩
  have hαo : ∀ {j}, j < p.A.length → grow α p.A.length st.S.A.length j < st.S.A.length := fun hj => by rw [grow_old hj]; exact hf.lenA _ hj
  refine ⟨?_, hk', hL.trans h.lib, by rw [htop, hfr]; exact h.live, fun hb d hd => by rw [hS]; exact h.alone hb d hd, hst, ⟨by rw [hS]; exact h.pinned.1, fun hb r hr x hx => act (h.pinned.2 hb r (by rw [hS] at hr; exact hr) x (by rw [hS] at hx; exact hx))⟩, fun r hr x hx => by rw [len]; exact Nat.lt_succ_of_lt (h.known r (by rw [hS] at hr; exact hr) x (by rw [hS] at hx; exact hx))⟩
  refine hf.remake (p' := p.derive i q m) (by rw [hS]; rfl) hfr htop (by rw [hS]; rfl) (by rw [hS]; rfl) rfl rfl rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro j x hx
    have hj : j < p.A.length + 1 := by
      unfold S3.org at hx
      obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1 hx
      rw [← lenP]; exact lt_of_getElem? hy
    by_cases e : j = p.A.length
    · subst e
      unfold S3.org at hx
      rw [show (p.derive i q m).s.A[p.A.length]? = some ⟨m, some i, footprint p.P q, .frame 1, true⟩ from by show (p.A ++ [_])[p.A.length]? = _; simp] at hx
      cases hx; exact hi.2
    · have hj : j < p.A.length := by omega
      refine hf.down.1 j x ?_
      unfold S3.org at hx ⊢
      rwa [show (p.derive i q m).s.A[j]? = p.s.A[j]? from oldP hj] at hx
  · intro j hj
    rw [lenP] at hj; rw [len]
    by_cases e : j = p.A.length
    · subst e; rw [grow_new]; omega
    · have := hαo (show j < p.A.length by omega); omega
  · intro j hj j' hj' e
    rw [lenP] at hj hj'
    by_cases e₁ : j = p.A.length <;> by_cases e₂ : j' = p.A.length
    · omega
    · subst e₁; rw [grow_new] at e; have := hαo (show j' < p.A.length by omega); omega
    · subst e₂; rw [grow_new] at e; have := hαo (show j < p.A.length by omega); omega
    · rw [grow_old (by omega), grow_old (by omega)] at e; exact hf.injA j (by omega) j' (by omega) e
  · intro j hj
    obtain ⟨h₁, h₂⟩ := hf.extern j hj
    exact ⟨by rw [lenP]; omega, by rw [grow_old h₁]; exact act h₂⟩
  · intro hb o ho j hj
    obtain ⟨h₁, h₂⟩ := hf.extern o ho
    have hlo := hf.lenA o h₁
    have e : st'.S.flat.ancs (α o) = st.S.flat.ancs (α o) := by
      rw [show st'.S.flat.ancs = (st.S.flat.addAuth ⟨m, some (α i), region st.S (π q), .frame (st.S.view c).top, true⟩).ancs by rw [hS]; rfl]
      exact ancs_addAuth_lt hlo
    rw [grow_old h₁, e]
    by_cases ej : j = p.A.length
    · subst ej; rw [grow_new]; intro hm; have := chain_lt hm; omega
    · have hj' : j < p.A.length := by have := hj.2; rw [lenP] at this; omega
      rw [grow_old hj']; exact hf.base hb o ho j ⟨hj.1, hj'⟩
  · intro j y hj hy
    by_cases e : j = p.A.length
    · subst e
      have : y = ⟨m, some i, footprint p.P q, .frame 1, true⟩ := by
        rw [show (p.derive i q m).A[p.A.length]? = some ⟨m, some i, footprint p.P q, .frame 1, true⟩ from by show (p.A ++ [_])[p.A.length]? = _; simp] at hy
        exact (Option.some.inj hy).symm
      subst this
      refine ⟨⟨m, some (α i), region st.S (π q), .frame (st.S.view c).top, true⟩, by rw [grow_new, hA]; simp, rfl, fun _ => ⟨rfl, ?_, fun n e => .inl (by cases e; rfl), ?_, fun o' e => (by cases e; rw [lenP]; have := hi.2; omega), fun l => ?_⟩⟩
      · show some (α i) = some (grow _ _ _ i); rw [grow_old hi.2]
      · show (if 1 = 1 then _ else _); rw [ite_eq_left rfl]
      · exact hreg.trans ⟨fun ⟨k, h₁, h₂⟩ => ⟨k, h₁, region_lt h₁, h₂⟩, fun ⟨k, h₁, _, h₂⟩ => ⟨k, h₁, h₂⟩⟩
    · have hj' : j < p.A.length := by have := lt_of_getElem? hy; rw [lenP] at this; omega
      rw [oldP hj'] at hy
      obtain ⟨z, hz, hza, hr⟩ := hf.row j y hj hy
      refine ⟨z, (by rw [grow_old hj', old (lt_of_getElem? hz)]; exact hz), hza, fun ya => ?_⟩
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr ya
      refine ⟨h₁, h₂.trans ?_, h₃, h₄, fun o' e => (by rw [lenP]; have := h₅ o' e; omega), h₆⟩
      cases ho : y.origin with
      | none => rfl
      | some o' => show some _ = some _; rw [grow_old (h₅ o' ho)]
  · intro j k y hj hy hh
    by_cases e : j = p.A.length
    · subst e
      rw [show (p.derive i q m).A[p.A.length]? = some ⟨m, some i, footprint p.P q, .frame 1, true⟩ from by show (p.A ++ [_])[p.A.length]? = _; simp] at hy
      cases hy; cases hh
    · have hj' : j < p.A.length := by have := lt_of_getElem? hy; rw [lenP] at this; omega
      rw [oldP hj'] at hy; exact hf.holders j k y hj hy hh
  · intro k hk hl; rw [show st'.S.I = st.S.I by rw [hS]; rfl]; exact hf.init k hk hl
  · intro k hk
    obtain ⟨h₁, h₂⟩ := hf.deps k hk
    refine ⟨?_, fun x hx => by rw [lenP]; have := h₂ x hx; omega⟩
    rw [show st'.S.D = st.S.D by rw [hS]; rfl]
    exact fun x => (h₁ x).trans ⟨fun ⟨j, hj, e⟩ => ⟨j, hj, (grow_old (h₂ j hj)).trans e⟩, fun ⟨j, hj, e⟩ => ⟨j, hj, (grow_old (h₂ j hj)).symm.trans e⟩⟩
  · intro b y hy ya hb
    have hb' : b < st.S.A.length := by
      have := lt_of_getElem? hy; rw [len] at this
      rcases Nat.lt_or_ge b st.S.A.length with h | h
      · exact h
      · exact absurd (show b = _ by rw [grow_new]; omega) (hb p.A.length ⟨Nat.le_trans hi.1 (Nat.le_of_lt hi.2), by rw [lenP]; omega⟩)
    rw [old hb'] at hy
    obtain ⟨h₁, h₂, h₃⟩ := hf.shut b y hy ya fun j hj e => hb j ⟨hj.1, by rw [lenP]; have := hj.2; omega⟩ (by rw [grow_old hj.2]; exact e)
    refine ⟨fun x hx j hj e => ?_, h₂, h₃⟩
    by_cases ej : j = p.A.length
    · subst ej; rw [grow_new] at e
      have : x < b := hw.origins b y x hy hx
      omega
    · have hj' : j < p.A.length := by have := hj.2; rw [lenP] at this; omega
      rw [grow_old hj'] at e; exact lentD hj' (h₁ x hx j ⟨hj.1, hj'⟩ e)
  · intro r hr hn x hx j hj e
    rw [show st'.S.D = st.S.D by rw [hS]; rfl] at hx
    have hxl : x < st.S.A.length := h.known r hr x hx
    by_cases ej : j = p.A.length
    · subst ej; rw [grow_new] at e; omega
    · have hj' : j < p.A.length := by have := hj.2; rw [lenP] at this; omega
      rw [grow_old hj'] at e
      exact lentD hj' ((hf.apart r _ (List.getElem?_eq_getElem hr) hn).2.2 x hx j ⟨hj.1, hj'⟩ e)

/-- **A derivation on roles** (S1 §60): it is legal, its result designates the new role, and the state after it contains the pattern after it. -/
theorem Here.derive (h : Here p α π st c) {i q : Nat} {m : Mode} (hp : p.derives i q m) : Legal c (.derive (α i) (π q) m : Demand Θf) st ∧
    ∀ o w st', Succ c (.derive (α i) (π q) m : Demand Θf) st o w st' → w = (.normal, some (.desig (grow α p.A.length st.S.A.length p.A.length) (π q))) ∧ Here (p.derive i q m) (grow α p.A.length st.S.A.length) π st' c ∧ st'.V = st.V := by
  obtain ⟨hi, hq, hu, he, hm, hin⟩ := hp
  have hf := h.fit
  have hreg := fun {l} => hf.region h.kernel hq (l := l)
  refine ⟨derive_ok h.kernel h.lib h.live (hf.usable h.live hu) (hf.exercised h.kernel he hi.1 (in_ext hin)) fun l hl => ?_, fun o w st' hs => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := hreg.1 hl
    rw [hf.eff_own h.kernel he hi (region_lt hk)]; exact hm k hk
  · obtain ⟨hk', hL', htop, hfr, hlv, hab, hst⟩ := h.next hs trivial
    obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hS : st'.S = st.S.set (deriveEff (st.S.view c) (α i) (region st.S (π q)) m) := hS
    exact ⟨by rw [hs.2.2.2.2.2, grow_new]; rfl, h.enlarge hi hq hS hs.2.2.2.2.1 hk' hst.1, hs.2.2.2.1⟩

/-! ## The operations that change one authority in place (S1 §62, §65) -/

/-- The authority `i` takes the record `y'`, with the mode, the origin and the leaves that it had; the places are the same. -/
theorem Fit.touch (h : Fit p α π st.S c) {i : Nat} (hi : p.Inner i) {y y' z z' : Authority} (hy : p.A[i]? = some y) (hz : st.S.A[α i]? = some z) (hy' : y'.mode = y.mode ∧ y'.origin = y.origin ∧ y'.footprint = y.footprint)
    (hz' : z'.mode = z.mode ∧ z'.origin = z.origin ∧ z'.footprint = z.footprint) (ha : z'.active = y'.active) (haa : y'.active = true → y.active = true)
    (hh : y'.active = true → (∀ n, y'.holder = .frame n → n = 1 ∨ p.solo = false ∧ ∃ f, z'.holder = .frame f) ∧ Image π (st.S.view c).top y'.holder z'.holder) (hl : ∀ q, y'.holder = .place q → q < p.P.length)
    {S' : SC} (hA : S'.A = st.S.A.set (α i) z') (hP : S'.P = st.S.P) (hfr : S'.frames = st.S.frames) (htop : (S'.view c).top = (st.S.view c).top) (hdd : S'.dead = st.S.dead) (hpn : S'.pins = st.S.pins)
    {p' : Pat} (hpA : p'.A = p.A.set i y') (hpP : p'.P = p.P) (hpd : p'.dead = p.dead) (hpe : p'.ext = p.ext) (hps : p'.solo = p.solo) (hln : p.Lent i → p'.Lent i)
    (init : ∀ q < p.P.length, isLeaf p.P q → S'.I (π q) = p'.s.I q) (deps : ∀ q < p.P.length, (∀ x, x ∈ S'.D (π q) ↔ ∃ k ∈ p'.s.D q, α k = x) ∧ ∀ k ∈ p'.s.D q, k < p.A.length)
    (apart : ∀ r < st.S.P.length, (∀ q < p.P.length, r ≠ π q) → ∀ x ∈ S'.D r, x ∈ st.S.D r) : Fit p' α π S' c := by
  have len : p'.A.length = p.A.length := by rw [hpA]; simp
  have lenS : S'.A.length = st.S.A.length := by rw [hA]; simp
  have old : ∀ {b}, b ≠ α i → S'.A[b]? = st.S.A[b]? := fun hb => by rw [hA, List.getElem?_set_ne (Ne.symm hb)]
  have new : S'.A[α i]? = some z' := by rw [hA, List.getElem?_set_self (h.lenA i hi.2)]
  have oldP : ∀ {j}, j ≠ i → p'.A[j]? = p.A[j]? := fun hj => by rw [hpA, List.getElem?_set_ne (Ne.symm hj)]
  have newP : p'.A[i]? = some y' := by rw [hpA, List.getElem?_set_self hi.2]
  have lent : ∀ {j}, p.Lent j → p'.Lent j := fun {j} hl => by
    by_cases e : j = i
    · subst e; exact hln hl
    · exact ⟨hps.trans hl.1, by rw [oldP e]; exact hl.2⟩
  refine h.remake hP hfr htop hdd hpn hpP hpd hps ?_ ?_ ?_ ?_ ?_ ?_ ?_ init (fun q hq => by rw [len]; exact deps q hq) ?_ fun r hr hn x hx j hj => ?_
  · intro j x hx
    refine h.down.1 j x ?_
    unfold S3.org at hx ⊢
    by_cases e : j = i
    · subst e
      rw [show p'.s.A[j]? = some y' from newP] at hx
      rw [show p.s.A[j]? = some y from hy]
      have hx : y'.origin = some x := hx
      exact hy'.2.1.symm.trans hx
    · rwa [show p'.s.A[j]? = p.s.A[j]? from oldP e] at hx
  · rw [len, lenS]; exact h.lenA
  · rw [len]; exact h.injA
  · rw [hpe, len]
    intro j hj
    obtain ⟨h₁, w, hw, wa⟩ := h.extern j hj
    exact ⟨h₁, w, (old fun e => by have := h.injA j h₁ i hi.2 e; have := hi.1; omega).trans hw, wa⟩
  · rw [hpe, hps]
    have e : S'.flat.ancs = st.S.flat.ancs := ancs_same fun b => by
      unfold S3.org
      by_cases hb : b = α i
      · subst hb; rw [show S'.flat.A[α i]? = some z' from new, show st.S.flat.A[α i]? = some z from hz]; exact hz'.2.1
      · rw [show S'.flat.A[b]? = st.S.flat.A[b]? from old hb]
    rw [e]; exact fun hb o ho j hj => h.base hb o ho j ⟨hpe ▸ hj.1, len ▸ hj.2⟩
  · rw [hpe, len]
    intro j x hj hx
    by_cases e : j = i
    · subst e
      rw [newP] at hx; cases hx
      refine ⟨z', new, ha, fun hya => ?_⟩
      obtain ⟨w, hw, -, hr⟩ := h.row j y hj hy
      cases hz.symm.trans hw
      obtain ⟨h₁, h₂, -, -, h₅, h₆⟩ := hr (haa hya)
      exact ⟨by rw [hz'.1, hy'.1, h₁], by rw [hz'.2.1, hy'.2.1, h₂], by rw [hps]; exact (hh hya).1, (hh hya).2, by rw [hy'.2.1]; exact h₅, by rw [hz'.2.2, hy'.2.2]; exact h₆⟩
    · rw [oldP e] at hx
      obtain ⟨w, hw, h₁⟩ := h.row j x hj hx
      exact ⟨w, (old fun e' => e (h.injA j (lt_of_getElem? hx) i hi.2 e')).trans hw, by rw [hps]; exact h₁⟩
  · rw [hpe]
    intro j q x hj hx hq
    by_cases e : j = i
    · subst e; rw [newP] at hx; cases hx; exact hl q hq
    · rw [oldP e] at hx; exact h.holders j q x hj hx hq
  · intro b x hb hxa hn
    have hn' : ∀ j, p.Inner j → b ≠ α j := fun j hj => hn j ⟨hpe ▸ hj.1, len ▸ hj.2⟩
    rw [old (hn' i hi)] at hb
    obtain ⟨h₁, h₂⟩ := h.shut b x hb hxa hn'
    exact ⟨fun o' ho j hj e => lent (h₁ o' ho j ⟨hpe ▸ hj.1, len ▸ hj.2⟩ e), h₂⟩
  · exact fun e => lent ((h.apart r _ (List.getElem?_eq_getElem hr) hn).2.2 x (apart r hr hn x hx) j ⟨hpe ▸ hj.1, len ▸ hj.2⟩ e)

/-- The holder of a role is a role: the place that holds an authority of the pattern is the one that the pattern says. -/
theorem image_place {h h' : Holder} (hi : Image π (st.S.view c).top h h') (hf : Fit p α π st.S c) {q : Nat} (hq : q < p.P.length) (hl : ∀ r, h = .place r → r < p.P.length) (hn : ∀ n, h = .frame n → n = 1 ∨ p.solo = false ∧ ∃ f, h' = .frame f) : h' = .place (π q) ↔ h = .place q := by
  cases h with
  | frame n =>
    rcases hn n rfl with rfl | ⟨-, f, e⟩
    · have hi : h' = .frame (st.S.view c).top := hi
      rw [hi]; exact ⟨nofun, nofun⟩
    · rw [e]; exact ⟨nofun, nofun⟩
  | place r =>
    have hi : h' = .place (π r) := hi
    rw [hi]
    exact ⟨fun e => by rw [hf.injP r (hl r rfl) q hq (Holder.place.inj e)], fun e => by rw [Holder.place.inj e]⟩

theorem Pat.D_map {p : Pat} {f : Nat → List Nat → List Nat} {q : Nat} (h : p.D.length = p.P.length) (hq : q < p.P.length) : (p.D.mapIdx f).getD q [] = f q (p.D.getD q []) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_mapIdx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (h ▸ hq)]; rfl

/-! ### The end of an authority (S1 §62) -/

/-- The pattern after the end of the authority `i`. -/
def Pat.release (p : Pat) (i : Nat) : Pat := match p.A[i]? with
  | some y => { p with A := p.A.set i { y with active := false }, D := p.D.mapIdx fun q l => if y.holder = .place q then l.filter (· ≠ i) else l }
  | none => p

/-- The condition on the pattern: the role is active and derived, and held by the frame or by a place that it can modify; no other one derives from it, and no other place depends on it. -/
def Pat.releases (p : Pat) (i : Nat) : Prop := p.Inner i ∧ p.D.length = p.P.length ∧ (match p.A[i]? with
    | some y => y.active = true ∧ y.origin ≠ none ∧ (match y.holder with
        | .frame n => n = 1
        | .place q => HasRight p.s .modify q) ∧ ∀ q < p.P.length, i ∈ p.D.getD q [] → y.holder = .place q
    | none => False) ∧ (∀ j < p.A.length, i ∈ p.s.ancs j → ¬ p.s.Active j) ∧ ∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b

instance (p : Pat) (i : Nat) : Decidable (p.releases i) := by
  unfold Pat.releases
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ _))
  split
  · rename_i y _
    refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ _))
    split <;> infer_instance
  · infer_instance

theorem Here.release (h : Here p α π st c) {i : Nat} (hp : p.releases i) : Legal c (.release (α i) : Demand Θf) st ∧
    ∀ o w st', Succ c (.release (α i) : Demand Θf) st o w st' → w = (.normal, none) ∧ Here (p.release i) α π st' c ∧ st'.V = st.V := by
  obtain ⟨hi, hD, hm, hdesc, hin⟩ := hp
  have hf := h.fit
  obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
  rw [hy] at hm
  obtain ⟨ya, yo, yh, yq⟩ := hm
  obtain ⟨z, hz, hza, hr⟩ := hf.row i y hi.1 hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr ya
  have hw : WF3 st.S.flat := h.kernel.1.1.2
  have hn : ¬ p.Lent i := fun hl => by
    have := hl.2; rw [hy] at this
    obtain ⟨-, n, h₁, h₂⟩ := this
    cases hh : y.holder with
    | frame n' => rw [hh] at h₁ yh; cases h₁; exact h₂ yh
    | place => rw [hh] at h₁; cases h₁
  refine ⟨release_ok h.lib hz (hza.trans ya) (by rw [h₂]; cases ho : y.origin <;> simp_all) ?_ (fun b hb hba => ?_) (fun q hq ha => ?_) h.live, fun o w st' hs => ?_⟩
  · cases hh : y.holder with
    | frame n =>
      rw [hh] at h₄ yh; obtain rfl : n = 1 := yh
      have h₄ : z.holder = .frame (st.S.view c).top := h₄
      rw [h₄]; rfl
    | place q =>
      rw [hh] at h₄ yh
      have h₄ : z.holder = .place (π q) := h₄
      rw [h₄]; exact hf.right h.kernel (in_ext hin) (hf.holders i q y hi.1 hy hh) yh
  · rcases inside_or p α b with ⟨j, hj, rfl⟩ | hout
    · obtain ⟨x, hx⟩ : ∃ x, p.A[j]? = some x := ⟨_, List.getElem?_eq_getElem hj.2⟩
      obtain ⟨v, hv, hva, -⟩ := hf.row j x hj.1 hx
      obtain ⟨v', hv', va'⟩ := hb
      cases (show st.S.flat.A[α j]? = some v from hv).symm.trans hv'
      have xa : x.active = true := hva.symm.trans va'
      exact hdesc j hj.2 ((hf.ancs h.kernel _ j (Nat.lt_succ_self _) hj.1 x hx xa i hi).1 hba) ⟨x, hx, xa⟩
    · obtain ⟨j, hj, hl, e | hm⟩ := hf.outside_open h.kernel hb hout hi hba
      · subst e; exact hn hl
      · obtain ⟨x, hx⟩ : ∃ x, p.A[j]? = some x := ⟨_, List.getElem?_eq_getElem hj⟩
        refine hdesc j hj hm ⟨x, hx, ?_⟩
        have := hl.2; rw [hx] at this; exact this.1
  · by_cases hq' : ∃ k < p.P.length, q = π k
    · obtain ⟨k, hk, rfl⟩ := hq'
      obtain ⟨e, hlt⟩ := hf.deps k hk
      obtain ⟨x, hx, hxe⟩ := (e _).1 ha
      have := hf.injA x (hlt x hx) i hi.2 hxe
      subst this
      exact (image_place h₄ hf hk (fun r e => hf.holders x r y hi.1 hy e) h₃).2 (yq k hk hx)
    · exact absurd ((hf.apart q _ (List.getElem?_eq_getElem hq.lt) fun k hk e => hq' ⟨k, hk, e⟩).2.2 _ ha i hi rfl) hn
  · obtain ⟨hk', hL', htop, hfr, hlv, hab, hst⟩ := h.next hs trivial
    obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    have hS : st'.S = st.S.set (releaseEff (st.S.view c) (α i)) := hS
    rw [releaseEff_eq (show (st.S.view c).A[α i]? = some z from hz)] at hS
    have hpr : p.release i = { p with A := p.A.set i { y with active := false }, D := p.D.mapIdx fun q l => if y.holder = .place q then l.filter (· ≠ i) else l } := by unfold Pat.release; rw [hy]
    have hDS : ∀ q, st'.S.D q = if z.holder = .place q then (st.S.D q).filter (· != α i) else st.S.D q := fun q => by rw [hS]; rfl
    have hsl : (p.release i).solo = p.solo := by rw [hpr]
    have cl : p.solo = true → ∀ r < st'.S.P.length, ∀ x ∈ st'.S.D r, st'.S.flat.Active x := fun hb r hr x hx => by
      obtain ⟨v, hv, va⟩ := hst.2.1.2 hb r hr x hx
      have hne : x ≠ α i := fun e => by
        subst e
        rw [hDS] at hx
        by_cases hin' : ∃ k < p.P.length, r = π k
        · obtain ⟨k, hk, rfl⟩ := hin'
          split at hx
          · simpa using (List.mem_filter.1 hx).2
          · rename_i hne
            obtain ⟨e, hlt⟩ := hf.deps k hk
            obtain ⟨t, ht, hte⟩ := (e _).1 hx
            have := hf.injA t (hlt t ht) i hi.2 hte
            subst this
            exact hne ((image_place h₄ hf hk (fun r e => hf.holders t r y hi.1 hy e) h₃).2 (yq k hk ht))
        · have hx : α i ∈ st.S.D r := by
            split at hx
            · exact (List.mem_filter.1 hx).1
            · exact hx
          have hr : r < st.S.P.length := by rw [hS] at hr; exact hr
          exact hn ((hf.apart r _ (List.getElem?_eq_getElem hr) fun k hk e => hin' ⟨k, hk, e⟩).2.2 _ hx i hi rfl)
      exact ⟨v, by rw [hS]; show (st.S.A.set (α i) _)[x]? = _; rw [List.getElem?_set_ne (Ne.symm hne)]; exact hv, va⟩
    refine ⟨hs.2.2.2.2.2, ⟨?_, hk', hL', hlv, by rw [hsl]; exact hab, hst.1, ⟨hst.2.1.1, by rw [hsl]; exact cl⟩, hst.2.2⟩, hs.2.2.2.1⟩
    refine hf.touch hi hy hz (y' := { y with active := false }) (z' := { z with active := false }) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ rfl nofun nofun (fun q hq => hf.holders i q y hi.1 hy hq) (by rw [hS]; rfl) (by rw [hS]; rfl) hfr htop (by rw [hS]; rfl) (by rw [hS]; rfl)
      (by rw [hpr]) (by rw [hpr]) (by rw [hpr]) (by rw [hpr]) hsl (fun e => absurd e hn) (fun q hq hl => ?_) (fun q hq => ?_) fun r hr hn x hx => ?_
    · rw [show st'.S.I = st.S.I by rw [hS]; rfl, hf.init q hq hl, hpr]; rfl
    · obtain ⟨e, hlt⟩ := hf.deps q hq
      have hpD : (p.release i).s.D q = if y.holder = .place q then (p.s.D q).filter (· ≠ i) else p.s.D q := by rw [hpr]; exact Pat.D_map hD hq
      have hiff := image_place h₄ hf hq (fun r e => hf.holders i r y hi.1 hy e) h₃
      rw [hDS, hpD]
      by_cases hh : y.holder = .place q
      · rw [ite_eq_left (hiff.2 hh), ite_eq_left hh]
        refine ⟨fun x => ?_, fun x hx => hlt x (List.mem_filter.1 hx).1⟩
        rw [List.mem_filter, e]
        constructor
        · rintro ⟨⟨k, hk, rfl⟩, hne⟩
          exact ⟨k, List.mem_filter.2 ⟨hk, decide_eq_true fun e' => by subst e'; simp at hne⟩, rfl⟩
        · rintro ⟨k, hk, rfl⟩
          obtain ⟨h₇, h₈⟩ := List.mem_filter.1 hk
          exact ⟨⟨k, h₇, rfl⟩, bne_iff_ne.2 fun e' => of_decide_eq_true h₈ (hf.injA k (hlt k h₇) i hi.2 e')⟩
      · rw [ite_eq_right (fun e => hh (hiff.1 e)), ite_eq_right hh]; exact ⟨e, hlt⟩
    · rw [hDS] at hx; split at hx
      · exact (List.mem_filter.1 hx).1
      · exact hx

/-! ## The accesses (S1 §66–§67) -/

/-- The role `q` is read through the role `i`. -/
def Pat.reads (p : Pat) (i q : Nat) : Prop := p.Inner i ∧ q < p.P.length ∧ p.s.Usable q ∧ footprint p.P q = [q] ∧ p.s.ExercisableAt i .observe ∧ effective p.s i q ≠ none ∧ p.s.I q = .init ∧ ∀ b < p.A.length, p.s.ExercisableAt b .observe → p.ext ≤ b

instance (p : Pat) (i q : Nat) : Decidable (p.reads i q) := by unfold Pat.reads; infer_instance

/-- A leaf of the pattern is a leaf of the state. -/
theorem fit_cell (h : Fit p α π st.S c) {q : Nat} (hq : q < p.P.length) (hl : footprint p.P q = [q]) : region st.S (π q) = [π q] := by
  have hlf : isLeaf p.P q := (mem_footprint.1 (by rw [hl]; exact .head _ : q ∈ footprint p.P q)).2.1
  exact footprint_leaf ((h.leaf hq).2 hlf) (h.lenP q hq)

theorem leaf_of {P : List Place} {q : Nat} (hl : footprint P q = [q]) : isLeaf P q := (mem_footprint.1 (by rw [hl]; exact .head _ : q ∈ footprint P q)).2.1

theorem unchanged {d : Demand Θf} {a q : Nat} {s : UnitShape} (hd : d = .readV a q ∨ d = .follow a q s) (hs : Succ c d st o w st') : st'.S = st.S ∧ st'.V = st.V := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  rcases hd with rfl | rfl <;> exact ⟨hS, hs.2.2.2.1⟩

theorem Here.same (h : Here p α π st c) (hs : st'.S = st.S) (hV : st'.V = st.V) (hL : st'.L = st.L) : Here p α π st' c := by
  obtain ⟨S, V, L⟩ := st'; subst hs; subst hV; subst hL; exact h

theorem Here.legal_read (h : Here p α π st c) {i q v : Nat} (hp : p.reads i q) (hv : st.V (π q) = some v) (hv' : v < 100) : Legal c (.readV (α i) (π q) : Demand Θf) st := by
  obtain ⟨hi, hq, hu, hl, he, hm, hin', hin⟩ := hp
  have hf := h.fit
  have hc := fit_cell hf hq hl
  have hu' := hf.usable h.live hu
  have hI : st.S.I (π q) = .init := (hf.init q hq (leaf_of hl)).trans hin'
  refine read_ok h.kernel h.lib h.live hu' (hf.exercised h.kernel he hi.1 (in_ext hin)) (fun l hl' => ?_) (fun l hl' => ?_) fun l hl' => ?_ <;> rw [hc] at hl' <;> obtain rfl := List.mem_singleton.1 hl'
  · rw [hf.eff_own h.kernel he hi hq]; exact hm
  · exact hI
  · exact ⟨v, hv, hv'⟩

/-- **A read on roles** (S1 §66): it is legal, it gives the content of the leaf, and the state is the same. -/
theorem Here.read (h : Here p α π st c) {i q v : Nat} (hp : p.reads i q) (hv : st.V (π q) = some v) (hv' : v < 100) : Legal c (.readV (α i) (π q) : Demand Θf) st ∧
    ∀ m o w st', Adm m (.readV (α i) (π q) : Demand Θf) st o → Succ c (.readV (α i) (π q) : Demand Θf) st o w st' → w = (.normal, some (.data [v])) ∧ Here p α π st' c ∧ st' = st := by
  refine ⟨h.legal_read hp hv hv', fun m o w st' ho hs => ?_⟩
  obtain ⟨-, hq, -, hl, -⟩ := hp
  have hc := fit_cell h.fit hq hl
  obtain ⟨e, vs, -, hlen, h₁, h₂⟩ := readV_binds ho hs
  refine ⟨?_, e ▸ h, e⟩
  rw [hc] at hlen h₂
  match vs, hlen with
  | [x], _ =>
    have := h₂ (π q) (.head _) (ordinaryF _)
    rw [hv] at this
    have : x = v := by simpa [assoc] using this
    rw [h₁, this]

/-- The role `i` is on the place `q` alone, which has the shape `s`. -/
def Pat.points (p : Pat) (x q : Nat) (s : UnitShape) : Prop := p.Inner x ∧ q < p.P.length ∧ (match p.A[x]? with
  | some y => y.active = true ∧ ∀ l < p.P.length, l ∈ y.footprint ↔ l ∈ footprint p.P q
  | none => False) ∧ s = leaf ∧ footprint p.P q = [q]

instance (p : Pat) (x q : Nat) (s : UnitShape) : Decidable (p.points x q s) := by
  unfold Pat.points
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ _))
  split <;> infer_instance

/-- The place that the authority of a role designates is that of the pattern (B6.3.4–5), for a leaf. -/
theorem Here.pointee (h : Here p α π st c) {x q : Nat} (hp : p.points x q leaf) : pointee st.S leaf (α x) = some (π q) := by
  obtain ⟨hx, hq, hm, -, hl⟩ := hp
  have hf := h.fit
  obtain ⟨y, hy⟩ : ∃ y, p.A[x]? = some y := ⟨_, List.getElem?_eq_getElem hx.2⟩
  rw [hy] at hm
  obtain ⟨ya, hm⟩ := hm
  obtain ⟨z, hz, hza, hr⟩ := hf.row x y hx.1 hy
  obtain ⟨-, -, -, -, -, h₆⟩ := hr ya
  have hc := fit_cell hf hq hl
  refine (pointee_iff h.kernel.1.1.2 hz).2 ⟨hf.lenP q hq, fun l => ?_, ?_⟩
  · rw [h₆, show l ∈ region st.S (π q) ↔ l = π q by rw [hc]; simp]
    constructor
    · rintro ⟨k, h₁, h₂, rfl⟩
      have := (hm k h₂).1 h₁
      rw [hl] at this; rw [List.mem_singleton.1 this]
    · rintro rfl
      exact ⟨q, (hm q hq).2 (by rw [hl]; exact .head _), hq, rfl⟩
  · refine (hasShape_iff (parents_before h.kernel.1.1.2) (hf.lenP q hq)).2 ⟨by decide, shaped_leaf ((hf.leaf hq).2 (leaf_of hl)) (hf.lenP q hq)⟩

/-- **The read of a pointer field on roles** (B6.3.5; B3.9.1): it gives the authority of the role that the leaf holds and the place that it designates. -/
theorem Here.follow (h : Here p α π st c) {i q x t : Nat} {s : UnitShape} (hp : p.reads i q) (hx : p.Inner x) (ha : ∀ y ∈ p.A[x]?, y.active = true) (hpt : ControlFlow.pointee st.S s (α x) = some (π t)) (hh : (p.A[x]?).map (fun y => (y.origin.isSome, y.holder)) = some (true, .place q)) :
    Legal c (.follow (α i) (π q) s : Demand Θf) st ∧
      ∀ m o w st', Adm m (.follow (α i) (π q) s : Demand Θf) st o → Succ c (.follow (α i) (π q) s : Demand Θf) st o w st' → w = (.normal, some (.desig (α x) (π t))) ∧ Here p α π st' c ∧ st' = st := by
  obtain ⟨y, hy, e⟩ := Option.map_eq_some_iff.1 hh
  simp only [Prod.mk.injEq] at e
  obtain ⟨yo, yh⟩ := e
  have ya : y.active = true := ha y hy
  obtain ⟨z, hz, hza, hr⟩ := h.fit.row x y hx.1 hy
  obtain ⟨-, h₂, -, h₄, -⟩ := hr ya
  rw [yh] at h₄
  have h₄ : z.holder = .place (π q) := h₄
  have hheld : HeldBy st.S (α x) (π q) := ⟨z, hz, hza.trans ya, by rw [h₂]; cases ho : y.origin <;> simp_all, h₄⟩
  have hq := hp.2.1
  have hl := hp.2.2.2.1
  have hc := fit_cell h.fit hq hl
  have hI : st.S.I (π q) = .init := (h.fit.init q hq (leaf_of hl)).trans hp.2.2.2.2.2.2.1
  have hv : st.V (π q) = some (Θf.repr (α x)) := h.stored.1.storedRepr _ _ hheld ⟨(h.fit.leaf hq).2 (leaf_of hl), h.fit.usable h.live hp.2.2.1, hI, ordinaryF _⟩
  have hv' : Θf.repr (α x) < 100 := by show 50 + α x % 50 < 100; have := Nat.mod_lt (α x) (show 0 < 50 by decide); omega
  refine ⟨(follow_reads (m := .typed) (o := .none)).1.2 (h.legal_read hp hv hv'), fun m o w st' ho hs => ?_⟩
  obtain ⟨h₁, h₂⟩ := unchanged (.inr rfl) hs
  obtain ⟨S, V, L⟩ := st'
  have h₃ : L = st.L := hs.2.2.2.2.1
  have e : (⟨S, V, L⟩ : Shared) = st := by cases st; simp_all
  refine ⟨?_, e ▸ h, e⟩
  rw [hs.2.2.2.2.2]
  have hsh := hs.1
  cases o with
  | content vs =>
    show (Edge.normal, some (followed st.S (π q) s vs)) = _
    rw [follow_stored h.stored.1.storedUnique hc hheld hpt]
  | _ => exact hsh.elim

/-- No active authority of the pattern is held by the place `q`. -/
def Pat.unheld (p : Pat) (q : Nat) : Prop := ∀ j < p.A.length, p.ext ≤ j → ∀ y ∈ p.A[j]?, y.active = true → y.holder ≠ .place q

instance (p : Pat) (q : Nat) : Decidable (p.unheld q) := by unfold Pat.unheld; infer_instance

theorem Fit.unheld (h : Fit p α π st.S c) {q : Nat} (hq : q < p.P.length) (hu : p.unheld q) : ∀ (b : Nat) (z : Authority), st.S.A[b]? = some z → z.active = true → z.holder ≠ .place (π q) := by
  intro b z hz za hh
  rcases inside_or p α b with ⟨j, hj, rfl⟩ | hout
  · obtain ⟨y, hy⟩ : ∃ y, p.A[j]? = some y := ⟨_, List.getElem?_eq_getElem hj.2⟩
    obtain ⟨z', hz', hza, hr⟩ := h.row j y hj.1 hy
    cases hz.symm.trans hz'
    have ya := hza.symm.trans za
    obtain ⟨-, -, h₃, h₄, -⟩ := hr ya
    exact hu j hj.2 hj.1 y hy ya ((image_place h₄ h hq (fun r e => h.holders j r y hj.1 hy e) h₃).1 hh)
  · exact (h.shut b z hz za hout).2.2 q hq hh

/-- The role `i` writes the leaf `q`. -/
def Pat.writes (p : Pat) (i q : Nat) : Prop := p.Inner i ∧ q < p.P.length ∧ p.s.Usable q ∧ footprint p.P q = [q] ∧ p.s.ExercisableAt i .modify ∧ effective p.s i q = some .modify ∧ p.unheld q ∧ p.I.length = p.P.length ∧ ∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b

instance (p : Pat) (i q : Nat) : Decidable (p.writes i q) := by unfold Pat.writes; infer_instance

/-- The pattern after a write. -/
def Pat.filled (p : Pat) (q : Nat) : Pat := { p with I := p.I.set q .init }

theorem filled_I {q k : Nat} (h : p.I.length = p.P.length) (hq : q < p.P.length) : (p.filled q).s.I k = if k = q then .init else p.s.I k := by
  show (p.I.set q .init).getD k .uninit = if k = q then .init else p.I.getD k .uninit
  rw [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases e : k = q
  · subst e; simp [h ▸ hq]
  · simp [e, Ne.symm e, List.getD_eq_getElem?_getD]

/-- A change of the initialization of one leaf. -/
theorem Fit.fill (h : Fit p α π st.S c) {q : Nat} (hq : q < p.P.length) (hlen : p.I.length = p.P.length) {S' : SC} (hP : S'.P = st.S.P) (hfr : S'.frames = st.S.frames) (htop : (S'.view c).top = (st.S.view c).top) (hdd : S'.dead = st.S.dead) (hpn : S'.pins = st.S.pins)
    (hA : S'.A = st.S.A) (hD : S'.D = st.S.D) (hI : ∀ k < p.P.length, S'.I (π k) = if k = q then .init else st.S.I (π k)) : Fit (p.filled q) α π S' c := by
  refine h.remake hP hfr htop hdd hpn rfl rfl rfl h.down.1 (by rw [hA]; exact h.lenA) h.injA (fun j hj => ?_) (by rw [ancs_same (S := st.S) (S' := S') fun b => by unfold S3.org; rw [show S'.flat.A = st.S.flat.A from hA]]; exact h.base) (by rw [hA]; exact h.row) h.holders (fun k hk hl => ?_) (fun k hk => by rw [hD]; exact h.deps k hk) (by rw [hA]; exact h.shut) fun r hr hn x hx j hj => ?_
  · obtain ⟨h₁, y, hy, ya⟩ := h.extern j hj
    exact ⟨h₁, y, by show S'.A[_]? = _; rw [hA]; exact hy, ya⟩
  · rw [hI k hk, filled_I hlen hq]
    split
    · rfl
    · exact h.init k hk hl
  · rw [hD] at hx; exact (h.apart r _ (List.getElem?_eq_getElem hr) hn).2.2 x hx j hj

/-- **A write on roles** (S1 §67): it is legal, the leaf has the new content, and the other contents are the same. -/
theorem Here.write (h : Here p α π st c) {i q v : Nat} (hp : p.writes i q) (hv : v < 100) : Legal c (.write (α i) (π q) [v] : Demand Θf) st ∧
    ∀ o w st', Succ c (.write (α i) (π q) [v] : Demand Θf) st o w st' → w = (.normal, none) ∧ Here (p.filled q) α π st' c ∧ st'.V (π q) = some v ∧ (∀ l, l ≠ π q → st'.V l = st.V l) := by
  obtain ⟨hi, hq, hu, hl, he, hm, hh, hlen, hin⟩ := hp
  have hf := h.fit
  have hc := fit_cell hf hq hl
  refine ⟨write_ok h.kernel h.lib h.live (hf.usable h.live hu) hc (hf.exercised h.kernel he hi.1 (in_ext hin)) (by rw [hf.eff_own h.kernel he hi hq]; exact hm) (fun b ⟨z, hz, za, _, zh⟩ => hf.unheld hq hh b z hz za zh) hv, fun o w st' hs => ?_⟩
  obtain ⟨hk', hL', htop, hfr, hlv, hab, hst⟩ := h.next hs trivial
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (write3Eff (st.S.view c) (region st.S (π q))) := hS
  have hV : ∀ l, st'.V l = setContents Θf st.V (region st.S (π q)) [v] l := fun l => congrFun hs.2.2.2.1 l
  refine ⟨hs.2.2.2.2.2, ⟨?_, hk', hL', hlv, hab, hst.1, ⟨hst.2.1.1, fun hb r hr x hx => by rw [hS]; exact hst.2.1.2 hb r hr x hx⟩, hst.2.2⟩, ?_, fun l hl' => ?_⟩
  · refine hf.fill hq hlen (by rw [hS]; rfl) hfr htop (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) (by rw [hS]; rfl) fun k hk => ?_
    rw [hS]
    show (if π k ∈ region st.S (π q) then InitSt.init else st.S.I (π k)) = _
    rw [hc]
    by_cases e : k = q
    · subst e; simp
    · have : π k ≠ π q := fun e' => e (hf.injP k hk q hq e')
      simp [e, this]
  · rw [hV, hc]; simp [setContents, assoc, ordinaryF]
  · rw [hV, hc]; simp [setContents, assoc, hl']

/-! ## The store (S1 §65) -/

/-- The role `x`, which the frame holds, is stored in the leaf `q` of the frame, that the role `i` covers. -/
def Pat.stores (p : Pat) (x i q : Nat) : Prop := p.Inner x ∧ p.Inner i ∧ x ≠ i ∧ q < p.P.length ∧ (match p.A[x]? with
    | some y => y.active = true ∧ y.origin ≠ none ∧ y.holder = .frame 1 ∧ q ∉ y.footprint
    | none => False) ∧ (match p.A[i]? with
    | some y => y.active = true ∧ y.mode = .modify ∧ y.holder = .frame 1
    | none => False) ∧ effective p.s i q = some .modify ∧ footprint p.P q = [q] ∧ p.s.pframe q = some 1 ∧ p.unheld q ∧ (∀ r ∈ p.P, r.owner ≠ .place q) ∧ p.I.length = p.P.length ∧ p.D.length = p.P.length ∧ (p.solo = true ∨ p.nest = true)

instance (p : Pat) (x i q : Nat) : Decidable (p.stores x i q) := by
  unfold Pat.stores
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ _)))))
  all_goals split <;> infer_instance

/-- The pattern after a store. -/
def Pat.stow (p : Pat) (x q : Nat) : Pat := match p.A[x]? with
  | some y => { p with A := p.A.set x { y with holder := .place q }, D := p.D.mapIdx fun k l => if k = q then l ++ [x] else l, I := p.I.set q .init }
  | none => p

/-- **A store on roles** (S1 §65; B6.3.2): it is legal, the leaf holds the authority and contains its representation, and the other contents are the same. -/
theorem Here.stow (h : Here p α π st c) {x i q : Nat} (hp : p.stores x i q) (hanc : p.solo = true ∨ EffAnchorOKC st.S (α x) (some (st.S.view c).top)) : Legal c (.install (α x) (α i) (π q) : Demand Θf) st ∧
    ∀ o w st', Succ c (.install (α x) (α i) (π q) : Demand Θf) st o w st' → w = (.normal, none) ∧ Here (p.stow x q) α π st' c ∧ st'.V (π q) = some (Θf.repr (α x)) ∧ (∀ l, l ≠ π q → st'.V l = st.V l) := by
  obtain ⟨hx, hi, hne, hq, hmx, hmi, hm, hl, hfq, hh, hown, hlenI, hlenD, -⟩ := hp
  have hf := h.fit
  have hc := fit_cell hf hq hl
  obtain ⟨y, hy⟩ : ∃ y, p.A[x]? = some y := ⟨_, List.getElem?_eq_getElem hx.2⟩
  obtain ⟨y₁, hy₁⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
  rw [hy] at hmx; rw [hy₁] at hmi
  obtain ⟨ya, yo, yh, yq⟩ := hmx
  obtain ⟨ya₁, ym₁, yh₁⟩ := hmi
  obtain ⟨z, hz, hza, hr⟩ := hf.row x y hx.1 hy
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr ya
  obtain ⟨z₁, hz₁, hza₁, hr₁⟩ := hf.row i y₁ hi.1 hy₁
  obtain ⟨k₁, -, -, k₄, -⟩ := hr₁ ya₁
  rw [yh] at h₄; rw [yh₁] at k₄
  have h₄ : z.holder = .frame (st.S.view c).top := h₄
  have k₄ : z₁.holder = .frame (st.S.view c).top := k₄
  have hlf : isLeaf st.S.P (π q) := (hf.leaf hq).2 (leaf_of hl)
  have hst : Stowable st.S c (α x) (π q) := by
    refine ⟨⟨z, hz, hza.trans ya, fun e => yo (Option.map_eq_none_iff.1 (h₂.symm.trans e)), h₄, fun hm' => ?_⟩, ⟨hlf, hf.frame (pframe_iff.1 hfq)⟩, ⟨hf.unheld hq hh, fun r hr pl hpl ho => ?_⟩, α i, [], ⟨z₁, hz₁, hza₁.trans ya₁, by rw [k₁, ym₁]; trivial, k₄⟩, ?_, by rw [hf.eff h.kernel hi (fun ⟨_, hl⟩ => by rw [hy₁] at hl; obtain ⟨-, n, hn, hne⟩ := hl; rw [yh₁] at hn; cases hn; exact absurd rfl hne) hq]; exact hm⟩
    · obtain ⟨k, e₁, e₂, e₃⟩ := (h₆ _).1 hm'
      exact yq (hf.injP k e₂ q hq e₃ ▸ e₁)
    · by_cases hin : ∃ k < p.P.length, r = π k
      · obtain ⟨k, hk, rfl⟩ := hin
        obtain ⟨z', hz', -, hi', -, hx'⟩ := hf.spot k _ (List.getElem?_eq_getElem hk)
        cases hpl.symm.trans hz'
        cases ho' : (p.P[k]).owner with
        | frame n =>
          rw [ho', ho] at hi'
          by_cases hn : n = 1
          · simp [Image, hn] at hi'
          · exact (hx' ⟨n, ho', hn⟩).2.2 q hq ho
        | place o' =>
          rw [ho', ho] at hi'
          have e : π q = π o' := by simpa [Image] using hi'
          have := hf.injP q hq o' (hf.owners k o' _ (List.getElem?_eq_getElem hk) ho') e
          exact hown _ (List.getElem_mem hk) (this ▸ ho')
      · exact (hf.apart r pl hpl fun k hk e => hin ⟨k, hk, e⟩).2.1 q hq ho
    · intro hm'
      rcases List.mem_cons.1 hm' with e | e
      · exact hne (hf.injA x hx.2 i hi.2 e)
      · cases e
  refine ⟨hst.legal_at h.kernel h.lib (hanc.elim (fun hs => (h.above hs).anchor h.kernel ⟨z, hz, hza.trans ya⟩) id) (unsyncedF _) (fun _ => by show 50 + α x % 50 < 100; have := Nat.mod_lt (α x) (show 0 < 50 by decide); omega), fun o w st' hs => ?_⟩
  obtain ⟨hk', hL', htop, hfr, hlv, hab, hst'⟩ := h.next hs trivial
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (storeEff (st.S.view c) (α x) (π q)) := hS
  rw [PreservationAux.storeEff_eq (show (st.S.view c).A[α x]? = some z from hz)] at hS
  have hpr : p.stow x q = { p with A := p.A.set x { y with holder := .place q }, D := p.D.mapIdx fun k l => if k = q then l ++ [x] else l, I := p.I.set q .init } := by unfold Pat.stow; rw [hy]
  have hV := succ_install h.stored.1 hs
  have cl : p.solo = true → ∀ r < st'.S.P.length, ∀ a ∈ st'.S.D r, st'.S.flat.Active a := fun hb r hr a ha => by
    obtain ⟨v, hv, va⟩ := hst'.2.1.2 hb r hr a ha
    rw [hS]
    by_cases e : a = α x
    · subst e
      cases hz.symm.trans hv
      exact ⟨_, List.getElem?_set_self (lt_of_getElem? hz), va⟩
    · exact ⟨v, (List.getElem?_set_ne (Ne.symm e)).trans hv, va⟩
  have hsl : (p.stow x q).solo = p.solo := by rw [hpr]
  refine ⟨hs.2.2.2.2.2, ⟨?_, hk', hL', hlv, by rw [hsl]; exact hab, hst'.1, ⟨hst'.2.1.1, by rw [hsl]; exact cl⟩, hst'.2.2⟩, hV.2.1 (ordinaryF _), hV.2.2.2⟩
  refine hf.touch hx hy hz (y' := { y with holder := .place q }) (z' := { z with holder := .place (π q) }) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ hza id (fun _ => ⟨nofun, rfl⟩) (fun r e => by cases e; exact hq) (by rw [hS]; rfl) (by rw [hS]; rfl) hfr htop (by rw [hS]; rfl) (by rw [hS]; rfl)
    (by rw [hpr]) (by rw [hpr]) (by rw [hpr]) (by rw [hpr]) hsl (fun ⟨_, e⟩ => by rw [hy] at e; obtain ⟨-, n, hn, hne⟩ := e; rw [yh] at hn; cases hn; exact absurd rfl hne) (fun k hk hkl => ?_) (fun k hk => ?_) fun r hr hn a ha => ?_
  · rw [show st'.S.I (π k) = if π k = π q then .init else st.S.I (π k) by rw [hS]; rfl, show (p.stow x q).s.I k = (p.filled q).s.I k by rw [hpr]; rfl, filled_I hlenI hq]
    by_cases e : k = q
    · subst e; simp
    · have : π k ≠ π q := fun e' => e (hf.injP k hk q hq e')
      simp only [e, this, ite_false]; exact hf.init k hk hkl
  · obtain ⟨e, hlt⟩ := hf.deps k hk
    have hpD : (p.stow x q).s.D k = if k = q then p.s.D k ++ [x] else p.s.D k := by rw [hpr]; exact Pat.D_map hlenD hk
    have hSD : st'.S.D (π k) = if π k = π q then st.S.D (π q) ++ [α x] else st.S.D (π k) := by rw [hS]; rfl
    rw [hpD, hSD]
    by_cases e' : k = q
    · subst e'
      rw [ite_eq_left rfl, ite_eq_left rfl]
      refine ⟨fun a => ?_, fun a ha => (List.mem_append.1 ha).elim (hlt a) fun ha => by rw [List.mem_singleton.1 ha]; exact hx.2⟩
      rw [List.mem_append, e, List.mem_singleton]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact ⟨j, List.mem_append_left _ hj, rfl⟩
        · exact ⟨x, List.mem_append_right _ (.head _), rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact (List.mem_append.1 hj).imp (fun h => ⟨j, h, rfl⟩) fun h => by rw [List.mem_singleton.1 h]
    · rw [ite_eq_right (fun e'' => e' (hf.injP k hk q hq e'')), ite_eq_right e']; exact ⟨e, hlt⟩
  · have hSD : st'.S.D r = if r = π q then st.S.D (π q) ++ [α x] else st.S.D r := by rw [hS]; rfl
    rwa [hSD, ite_eq_right (hn q hq)] at ha

end

end Ern.Corpus.ControlFlow.Roles
