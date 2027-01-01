import Ern.ControlFlow.Screened

/-!
# The restitution of a yielded right (B7.11–12; B7.9–10; S1 §43; S2 C7, C8, C43)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.9–12, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C7, C8, C43, C45. The end of a use, the restitution of a right, the completion of a context, its observation and the order of the accesses are five things. Here are the first three; the order is a matter of the events.

* `OutstandingUse`: an active derivative of `a` that still covers a leaf; `effective_iff`: `a` has its own mode there exactly when there is none, and what is left of it under an observation or under a `Modify`;
* `Loaned`: which contexts the uses of a yielded derivative belong to, the delegated ones included; `loan_start`, `loan_step`: it is followed at each step of any other context, a delegation adds the context that it creates;
* `loan_returned`: once each of these contexts has ended, or once each use has, the provider has its own mode again. A context that is not among them says nothing; a use that a place holds is no use of a context, and has to be followed apart.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## What still uses a right (B7.11–12) -/

/-- **An outstanding use of the authority `a` on the leaf `l`** (B7.11–12): the active authority `j` derives from it, directly or not, and covers this leaf. A frame can hold it, of any context, or a place. -/
def OutstandingUse (S : SC) (a l j : Nat) : Prop := OptP (S.A[j]?) (fun z => z.active = true ∧ a ∈ S.flat.ancs j ∧ l ∈ z.footprint) False

instance (S : SC) (a l j : Nat) : Decidable (OutstandingUse S a l j) := by unfold OutstandingUse; infer_instance

theorem outstandingUse_iff {S : SC} {a l j : Nat} : OutstandingUse S a l j ↔ ∃ z, S.A[j]? = some z ∧ z.active = true ∧ a ∈ S.flat.ancs j ∧ l ∈ z.footprint := by
  unfold OutstandingUse
  cases S.A[j]? with
  | none => exact ⟨False.elim, fun ⟨_, h, _⟩ => by cases h⟩
  | some z => exact ⟨fun h => ⟨z, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩

/-- The modes that are read under `a` at `l` are those of the outstanding uses (S1 §43). -/
theorem mem_descModes {S : SC} {a l : Nat} {m : Mode} : m ∈ descModes S.flat a l ↔ ∃ j z, S.A[j]? = some z ∧ OutstandingUse S a l j ∧ z.mode = m := by
  unfold descModes
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨j, -, h⟩
    cases hz : S.flat.A[j]? with
    | none => rw [hz] at h; cases h
    | some z =>
      rw [hz] at h; dsimp only at h
      by_cases hc : z.active = true ∧ l ∈ z.footprint ∧ a ∈ S.flat.ancs j
      · rw [ite_eq_left hc] at h; cases h
        exact ⟨j, z, hz, outstandingUse_iff.2 ⟨z, hz, hc.1, hc.2.2, hc.2.1⟩, rfl⟩
      · rw [ite_eq_right hc] at h; cases h
  · rintro ⟨j, z, hz, hu, rfl⟩
    obtain ⟨z', hz', h₁, h₂, h₃⟩ := outstandingUse_iff.1 hu
    cases hz.symm.trans hz'
    refine ⟨j, List.mem_range.2 (lt_of_getElem? hz), ?_⟩
    rw [show S.flat.A[j]? = some z from hz]
    exact ite_eq_left ⟨h₁, h₃, h₂⟩

/-- **The threshold that a restitution gives back** (B7.11–12; S1 §43, cases 1–4): an active authority with its own mode `m` on the leaf has this mode there exactly if there is no outstanding use; with an outstanding `Modify` it has none; with observations only, it keeps an observation. -/
theorem effective_iff {S : SC} {a l : Nat} {y : Authority} (hy : S.A[a]? = some y) (ya : y.active = true) (hl : l ∈ y.footprint) :
    ((∀ j, ¬ OutstandingUse S a l j) → effective S.flat a l = some y.mode) ∧
      ((∃ j z, S.A[j]? = some z ∧ OutstandingUse S a l j ∧ z.mode = .modify) → effective S.flat a l = none) ∧
      ((∃ j, OutstandingUse S a l j) → (∀ j z, S.A[j]? = some z → OutstandingUse S a l j → z.mode = .observe) → effective S.flat a l = some .observe) := by
  rw [effective_eq (s := S.flat) hy ya hl]
  unfold effOf
  refine ⟨fun h => ite_eq_left (List.eq_nil_iff_forall_not_mem.2 fun m hm => ?_), fun h => ?_, fun ⟨j, hj⟩ h => ?_⟩
  · obtain ⟨j, _, _, hu, _⟩ := mem_descModes.1 hm; exact h j hu
  · have hm := mem_descModes.2 h
    rw [ite_eq_right (List.ne_nil_of_mem hm), ite_eq_left hm]
  · obtain ⟨z, hz, -⟩ := outstandingUse_iff.1 hj
    rw [ite_eq_right (List.ne_nil_of_mem (mem_descModes.2 ⟨j, z, hz, hj, rfl⟩)), ite_eq_right fun hm => ?_]
    obtain ⟨i, x, hx, hu, e⟩ := mem_descModes.1 hm
    rw [h i x hx hu] at e; cases e

/-! ## The contexts that use a yielded right (B7.11; B7.39, H1) -/

/-- **The uses of the authority `a` on the place `p` belong to the contexts `E`** (B7.11–12): the frame `f` of the context `c` holds `a`, which has its own mode `Modify`; each outstanding use is held by a frame of one of these contexts, suspended frames included. This follows the actual holders, not the parenthood. The storage is one that frames own themselves: a user could free another one (S1 §70), and end `a` with it. -/
structure Loaned (S : SC) (c f : Nat) (E : List Nat) (a p : Nat) : Prop where
  get : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ ∀ l ∈ region S p, l ∈ y.footprint
  uses : ∀ l ∈ region S p, ∀ j z, S.A[j]? = some z → z.active = true → a ∈ S.flat.ancs j → l ∈ z.footprint → ∃ e ∈ E, ∃ g ∈ S.stk e, z.holder = .frame g
  firm : ∀ y, S.A[a]? = some y → ∀ l ∈ y.footprint, ∃ g, AtHome S g l
  place : p < S.P.length

section
variable {st st' : Shared} {b c f a p t : Nat} {E E' : List Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- **Once each context that uses it has ended, a right is back** (B7.11–12; S2 C7): the provider has its own mode on the whole place. The completion of another context, or the parenthood, says nothing of it. -/
theorem loan_returned (h : Loaned st.S c f E a p) (hE : ∀ e ∈ E, st.S.stk e = []) : Master st.S f a p :=
  ⟨h.get, fun l hl j z hz za hj hlz => by obtain ⟨e, he, g, hg, -⟩ := h.uses l hl j z hz za hj hlz; rw [hE e he] at hg; cases hg⟩

/-- An O3 can give the right back before any completion (B7.11–12): what counts is that no use is left. It gives no order. -/
theorem loan_released (h : Loaned st.S c f E a p) (hn : ∀ l ∈ region st.S p, ∀ j, ¬ OutstandingUse st.S a l j) : Master st.S f a p :=
  ⟨h.get, fun l hl j z hz za hj hlz => hn l hl j (outstandingUse_iff.2 ⟨z, hz, za, hj, hlz⟩)⟩

/-- `E'` has the contexts `E`, and the context that the request creates if this one receives a use (B7.39, H1): a creation that yields none adds nobody. -/
def Accounts (S : SC) (d : Demand Θ) (a p : Nat) (E E' : List Nat) : Prop := (∀ e ∈ E, e ∈ E') ∧ ∀ ps s vs, d = .launch ps s vs → (∃ j ∈ ps, ∃ l ∈ region S p, OutstandingUse S a l j) → S.C.length ∈ E'

/-- More contexts can only weaken the statement. -/
theorem Loaned.mono {S : SC} {E' : List Nat} (h : Loaned S c f E a p) (hE : ∀ e ∈ E, e ∈ E') : Loaned S c f E' a p :=
  ⟨h.get, fun l hl j z hz za hj hlz => let ⟨e, he, r⟩ := h.uses l hl j z hz za hj hlz; ⟨e, hE e he, r⟩, h.firm, h.place⟩

/-- The uses are followed at a step that keeps the provider and derives nothing new from it directly: an O1 of a user is one of the same context; a call and a return keep them in it; a creation that yields one adds the context that it creates (`Accounts`); an end removes some. The only step that is asked apart is an O8, which gives a use to a place. -/
theorem loan_follow (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ b d st o w st') (hi : ∀ x q r, d = .install x q r → ∀ l ∈ region st.S p, ¬ OutstandingUse st.S a l x) (h : Loaned st.S c f E a p) (hE : Accounts st.S d a p E E')
    (kept : ∀ y, st.S.A[a]? = some y → ∃ z, st'.S.A[a]? = some z ∧ z.active = true ∧ z.holder = y.holder) (hnew : ∀ j x, st.S.A.length ≤ j → st'.S.A[j]? = some x → x.origin ≠ some a) :
    Loaned st'.S c f E' a p := by
  obtain ⟨y, hy, ya, ym, yh, hcov⟩ := h.get
  have hreg := succ_region hk hs h.place
  have huniq : ∀ {g e e'}, g ∈ st.S.stk e → g ∈ st.S.stk e' → e = e' := fun h₁ h₂ => ReparentAux.stk_unique hk.1.1.1.nodup h₁ h₂
  have htop : ∀ {g}, (st.S.view b).top = g → g ∈ st.S.frames → g ∈ st.S.stk b := fun {g} e hg => by
    have hl := SC.live_of_top_mem (s := st.S) (c := b) (by rw [e]; exact hg)
    cases hs : st.S.stk b with
    | nil => exact absurd hs (hk.1.1.1.nonempty b hl)
    | cons g' l => rw [SC.view_top hs] at e; rw [← e]; exact .head _
  obtain ⟨z, hz, za, zh⟩ := kept y hy
  have hsv := succ_auth hs hy hz za
  refine ⟨⟨z, hz, za, hsv.mode.trans ym, zh.trans yh, fun l hl => by rw [hsv.footprint]; exact hcov l ((hreg l).1 hl)⟩, fun l hl j x hx xa ha hlx => ?_, ?_, Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩
  · have hl := (hreg l).1 hl
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · -- an old use, still held by a frame of one of these contexts
      obtain ⟨x₀, hx₀, xa₀⟩ := active_before hs hj ⟨x, hx, xa⟩
      rw [ancs_survive hk hk' hs hj ⟨x, hx, xa⟩] at ha
      have hsx := succ_auth hs hx₀ hx xa
      have ha₀ := (List.mem_filter.1 ha).1
      have hl₀ : l ∈ x₀.footprint := by rw [← hsx.footprint]; exact hlx
      obtain ⟨e, he, g, hg, xh⟩ := h.uses l hl j x₀ hx₀ xa₀ ha₀ hl₀
      by_cases hbe : b = e
      · subst hbe
        by_cases hy : ∃ ps s vs, d = .launch ps s vs ∧ j ∈ ps
        · obtain ⟨ps, s, vs, rfl, hj⟩ := hy
          have hS : st'.S = launchEff st.S b ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
          obtain ⟨x', hx', -, hh⟩ := launch_auth_old (c := b) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hx₀
          rw [← hS] at hx'
          cases hx.symm.trans hx'
          refine ⟨st.S.C.length, hE.2 _ _ _ rfl ⟨j, hj, l, hl, outstandingUse_iff.2 ⟨x₀, hx₀, xa₀, ha₀, hl₀⟩⟩, st.S.nF, ?_, hh.elim (·.2) fun h => absurd hj h.1⟩
          unfold SC.stk
          rw [hS, launchEff_C, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; exact .head _
        · obtain ⟨g', hg', hh⟩ := own_held hk hs hx₀ xh hg hx xa (fun ps s vs e hm => hy ⟨ps, s, vs, e, hm⟩) fun q r e => hi j q r e l hl (outstandingUse_iff.2 ⟨x₀, hx₀, xa₀, ha₀, hl₀⟩)
          exact ⟨b, hE.1 _ he, g', hg', hh⟩
      · rcases foreign_held hk hs (Ne.symm hbe) hx₀ xa₀ xh hg with ⟨x', hx', -, hh⟩ | ⟨hn, -⟩
        · cases hx.symm.trans hx'
          exact ⟨e, hE.1 _ he, g, by rw [foreign_stack hk hs (Ne.symm hbe) (List.ne_nil_of_mem hg)]; exact hg, hh.trans xh⟩
        · exact absurd ⟨x, hx, xa⟩ hn
    · -- a new use derives from an old one
      rcases succ_new hs hj hx with ho | ⟨s, ho, hsrc, xh, hC⟩
      · have : st'.S.flat.ancs j = [] := chain_none (by unfold S3.org; rw [show st'.S.flat.A[j]? = some x from hx]; exact ho)
        rw [this] at ha; cases ha
      · obtain ⟨u, hu, -, hsub, hact⟩ := hk'.1.2.1.1.2.1 j x s hx ho
        have hsl : s < st.S.A.length := by
          rcases hsrc with ⟨m, h⟩ | ⟨_, _, _, h⟩
          · cases h with
            | base h₁ => exact lt_of_getElem? (show st.S.A[s]? = _ from h₁)
            | held h₁ => exact lt_of_getElem? (show st.S.A[s]? = _ from h₁)
          · obtain ⟨_, y₀, h₁, -⟩ := guardOf_stored h; exact lt_of_getElem? h₁
        have hanc : st'.S.flat.ancs j = s :: st'.S.flat.ancs s := chain_cons (by unfold S3.org; rw [show st'.S.flat.A[j]? = some x from hx]; exact ho) (Nat.lt_of_lt_of_le hsl hj)
        obtain ⟨u₀, hu₀, ua₀⟩ := active_before hs hsl ⟨u, hu, hact xa⟩
        have hsu := succ_auth hs hu₀ hu (hact xa)
        -- a user holds its origin
        have hheld : ∃ e g, g ∈ st.S.stk e ∧ u₀.holder = .frame g ∧ e ∈ E := by
          rw [hanc] at ha
          rcases List.mem_cons.1 ha with rfl | ha
          · exact absurd ho (hnew j x hj hx)
          · rw [ancs_survive hk hk' hs hsl ⟨u, hu, hact xa⟩] at ha
            obtain ⟨e, he, g, hg, uh⟩ := h.uses l hl s u₀ hu₀ ua₀ (List.mem_filter.1 ha).1 (by rw [← hsu.footprint]; exact hsub l hlx)
            exact ⟨e, g, hg, uh, he⟩
        obtain ⟨e, g, hg, uh, he⟩ := hheld
        have hge : (st.S.view b).top = g := by
          rcases hsrc with ⟨m, h⟩ | ⟨_, _, _, h⟩
          · cases h with
            | base h₁ _ _ h₄ => cases (show st.S.A[s]? = _ from h₁).symm.trans hu₀; rw [uh] at h₄; exact (Holder.frame.inj h₄).symm
            | held h₁ _ _ h₄ => cases (show st.S.A[s]? = _ from h₁).symm.trans hu₀; rw [uh] at h₄; cases h₄
          · obtain ⟨_, y₀, h₁, -, -, h₃⟩ := guardOf_stored h
            cases hu₀.symm.trans h₁; rw [uh] at h₃; cases h₃
        have hgb := htop hge (SC.mem_frames_of hg)
        obtain rfl : e = b := huniq hg hgb
        refine ⟨e, hE.1 _ he, g, ?_, xh.trans (by rw [hge])⟩
        rw [show st'.S.stk e = st.S.stk e by unfold SC.stk; rw [hC]]; exact hg
  · intro z' hz' l hl
    cases hz.symm.trans hz'
    rw [hsv.footprint] at hl
    obtain ⟨g, hg⟩ := h.firm y hy l hl
    exact ⟨g, atHome_step hs hg⟩

/-- **The uses are followed at each step of any other context** (B7.11–12; B7.39, H1), a user, a delegate or a third one: none of them derives from the provider itself, which a frame of `c` holds. -/
theorem loan_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ b d st o w st') (hbc : b ≠ c) (hf : f ∈ st.S.stk c) (hi : ∀ x q r, d = .install x q r → ∀ l ∈ region st.S p, ¬ OutstandingUse st.S a l x) (h : Loaned st.S c f E a p) (hE : Accounts st.S d a p E E') :
    Loaned st'.S c f E' a p := by
  obtain ⟨y, hy, ya, -, yh, -⟩ := h.get
  refine loan_follow hk hk' hs hi h hE (fun y' hy' => ?_) fun j x hj hx ho => ?_
  · cases hy.symm.trans hy'
    refine (foreign_held hk hs (Ne.symm hbc) hy ya yh hf).resolve_right ?_
    rintro ⟨-, q, b', g, rfl, ⟨l, hl, hfr⟩, -, -⟩
    obtain ⟨g', r, pr, hpr, hr, hro⟩ := h.firm y hy l hl
    have hw : WF3 st.S.flat := hk.1.1.2
    have hown : OwnedRoot (st.S.view b) q := ((kout_ok hs.1 hs.2.2.1).1 : FreePre Θ.ks.toK (st.S.view b) q b').ownedRoot
    unfold OwnedRoot at hown
    cases hpp : (st.S.view b).P[q]? with
    | none => rw [hpp] at hown; exact hown
    | some pp =>
      rw [hpp] at hown
      have hpp : st.S.P[q]? = some pp := hpp
      obtain ⟨pl, pr', h₁, h₂, h₃⟩ := hw.ownerOf hpr
      cases (show st.S.P[r]? = _ from h₂).symm.trans hr
      rcases hfr with hlp | hlo
      · obtain ⟨pl', pp', g₁, g₂, g₃⟩ := hw.ownerOf hlp
        cases (show st.S.P[q]? = _ from g₂).symm.trans hpp
        cases h₁.symm.trans g₁
        have := hown.2
        rw [← g₃, h₃, hro] at this; cases this
      · cases hlo with
        | direct g₁ g₂ | step g₁ g₂ => cases h₁.symm.trans g₁; rw [h₃, hro] at g₂; cases g₂
  · rcases succ_new hs hj hx with ho' | ⟨s, ho', hsrc, -, -⟩
    · rw [ho'] at ho; cases ho
    · cases ho'.symm.trans ho
      have hge : (st.S.view b).top = f := by
        rcases hsrc with ⟨m, h⟩ | ⟨_, _, _, h⟩
        · cases h with
          | base h₁ _ _ h₄ => cases (show st.S.A[a]? = _ from h₁).symm.trans hy; rw [yh] at h₄; exact (Holder.frame.inj h₄).symm
          | held h₁ _ _ h₄ => cases (show st.S.A[a]? = _ from h₁).symm.trans hy; rw [yh] at h₄; cases h₄
        · obtain ⟨_, y₀, h₁, -, -, h₃⟩ := guardOf_stored h
          cases hy.symm.trans h₁; rw [yh] at h₃; cases h₃
      have hl := SC.live_of_top_mem (s := st.S) (c := b) (by rw [hge]; exact SC.mem_frames_of hf)
      have hm : f ∈ st.S.stk b := by
        cases hs : st.S.stk b with
        | nil => exact absurd hs (hk.1.1.1.nonempty b hl)
        | cons g' l => rw [SC.view_top hs] at hge; rw [← hge]; exact .head _
      exact hbc (ReparentAux.stk_unique hk.1.1.1.nodup hm hf)

/-- **A creation that yields the only use of a right starts its restitution** (B7.5; B7.11): the uses are those of the created context. -/
theorem loan_start {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c (.launch ps s vs : Demand Θ) st o w st') (h : ∃ y, st.S.A[a]? = some y ∧ y.active = true ∧ y.mode = .modify ∧ y.holder = .frame f ∧ (∀ l ∈ region st.S p, l ∈ y.footprint) ∧ ∀ l ∈ y.footprint, ∃ g, AtHome st.S g l) (hp : p < st.S.P.length)
    (hu : ∀ l ∈ region st.S p, ∀ j, OutstandingUse st.S a l j → j = t) (ht : t ∈ ps) (ha : a ∉ ps) :
    Loaned st'.S c f [st.S.C.length] a p := by
  obtain ⟨y, hy, ya, ym, yh, hcov, hfirm⟩ := h
  have hS : st'.S = launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hreg := succ_region hk hs hp
  obtain ⟨z, hz, ⟨u₁, u₂, u₃, u₄⟩, hh⟩ := launch_auth_old (c := c) (ps := ps) (ls := s.at st.S.P.length) (vs := boards st.S vs) hy
  rw [← hS] at hz
  have hzh : z.holder = .frame f := by
    have := (hh.resolve_left fun h => ha h.1).2
    rw [yh] at this
    rcases this with e | ⟨_, _, e, -⟩
    · exact e
    · cases e
  refine ⟨⟨z, hz, u₁.trans ya, u₃.trans ym, hzh, fun l hl => by rw [u₄]; exact hcov l ((hreg l).1 hl)⟩, fun l hl j x hx xa hja hlx => ?_, fun z' hz' l hl => ?_, Nat.lt_of_lt_of_le hp (succ_extends hs).len⟩
  · have hx' := hx
    rw [hS] at hx'
    rcases launch_auth hx' with ⟨x₀, hx₀, ⟨v₁, v₂, v₃, v₄⟩, hh⟩ | ⟨-, hr⟩
    · have hj := lt_of_getElem? hx₀
      rw [ancs_survive hk hk' hs hj ⟨x, hx, xa⟩] at hja
      have := hu l ((hreg l).1 hl) j (outstandingUse_iff.2 ⟨x₀, hx₀, v₁ ▸ xa, (List.mem_filter.1 hja).1, by rw [← v₄]; exact hlx⟩)
      subst this
      refine ⟨st.S.C.length, .head _, st.S.nF, ?_, hh.elim (·.2) fun h => absurd ht h.1⟩
      unfold SC.stk
      rw [hS, launchEff_C, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; exact .head _
    · have : st'.S.flat.ancs j = [] := chain_none (by unfold S3.org; rw [show st'.S.flat.A[j]? = some x from hx]; exact hr.origin)
      rw [this] at hja; cases hja
  · cases hz.symm.trans hz'
    rw [u₄] at hl
    obtain ⟨g, hg⟩ := hfirm l hl
    exact ⟨g, atHome_step hs hg⟩

end

end Ern.ControlFlow
