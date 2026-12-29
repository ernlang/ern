import Ern.ControlFlow.Discipline
import Ern.ControlFlow.Prologue

/-!
# The destination of a result while its activation runs (B4.6.2–3)

* `Destined`: the authority `r` over the destination `D`: active, derived, of own mode `Modify`, held by the frame of the activation, on the leaves of `D`, and the
  origin of no authority (B4.6.3, first paragraph). It holds after the fresh O1 (`destined_fresh`) and goes to the new frame at the O6 (`destined_enter`);
* `foreign_spares`: a legal request of another frame neither yields, ends, stores nor derives from `r`, and acts on no leaf of `D`: no discipline is asked of it;
* `destined_step`: a step of another frame, or a disciplined one of the activation, keeps `r` and leaves the leaves of `D` as they are: usable, with their
  initialization, their content and their pins.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The result authority `r` of the frame `f` over the destination `D` (B4.6.1–3). -/
structure Destined (S : SC) (r f D : Nat) : Prop where
  auth : ∃ ls, HeldAuth S r f .modify ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S D
  childless : Childless S r
  place : D < S.P.length

section
variable {S : SC} {st st' : Shared} {c r f D : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

theorem Destined.sole (h : Destined S r f D) {l : Nat} (hl : l ∈ region S D) : Sole S r f l := by
  obtain ⟨ls, ⟨y, hy, ya, -, yh, ym, rfl⟩, hls⟩ := h.auth
  exact ⟨⟨y, hy, ya, ym, yh, (hls l).2 hl⟩, h.childless⟩

/-- The destination is usable, and `r` is its only effective right (B4.6.3; S1 §43, §50, §54): the ancestors of `r` have lost their mode on its leaves. -/
theorem Destined.usable (hk : KInvCA S) (h : Destined S r f D) : S.flat.Usable D ∧ (∀ l ∈ region S D, effective S.flat r l = some .modify) ∧
    ∀ l ∈ region S D, ∀ b, b ≠ r → effective S.flat b l = none := by
  obtain ⟨l, hl⟩ : ∃ l, l ∈ region S D := footprint_ne (parents_before hk.1.1.2) _ D (Nat.le_refl _) h.place
  exact ⟨usable_up hk.1.1.2 (mem_footprint.1 hl).2.2 (sole_guards hk (h.sole hl)).1, fun l hl => (sole_guards hk (h.sole hl)).2.1, fun l hl => (sole_guards hk (h.sole hl)).2.2⟩

/-- The frame of the activation exercises `r` over the destination when it is the current one (S1 §43). -/
theorem Destined.right (hk : KInvCA S) (h : Destined S r f D) (ht : (S.view c).top = f) : (S.view c).ExercisableAt r .modify ∧ HasRight (S.view c) .modify D := by
  obtain ⟨ls, ⟨y, hy, ya, -, yh, ym, -⟩, -⟩ := h.auth
  have he : (S.view c).ExercisableAt r .modify := .base hy ya (by rw [ym]; decide) (by rw [yh, ht])
  exact ⟨he, r, List.mem_range.2 (lt_of_getElem? hy), he, fun l hl => by rw [show effective (S.view c) r l = _ from (h.usable hk).2.1 l hl]; decide⟩

/-- The grant that a legal unlock ends is not one that another frame holds (S2 C17.2; S1 §62). -/
theorem unlock_foreign {v g : Nat × Nat} (hp : KPre c (.mutex (.unlock v g) : Demand Θ) st) {y : Authority} (hy : st.S.A[r]? = some y) (yh : y.holder = .frame f) (ht : (st.S.view c).top ≠ f) : g.1 ≠ r := by
  rintro rfl
  simp only [KPre] at hp
  cases hi : lockAt Θ.L st.S st.L.reg v.2 with
  | none => rw [hi] at hp; exact hp.elim
  | some i =>
    rw [hi] at hp
    obtain ⟨⟨e, g', he, -, hg', hr, -⟩, hg⟩ := hp
    rw [he] at hg
    cases Option.some.inj (hg'.symm.trans hg)
    have := hr.holderRight
    rw [show (st.S.view c).A[g.1]? = some y from hy] at this
    have : HolderRight (st.S.view c) y.holder := this
    rw [yh] at this; exact ht this.symm

/-- **A legal request of another frame spares an authority that a frame holds** (S1 §60–§75; B4.6.2–3): it neither yields, ends, stores nor derives from it, each of which
needs the authority to be held by the current frame or exercised by it. -/
theorem foreign_spares (hp : KPre c d st) {m : Mode} {ls : List Nat} (hh : HeldAuth st.S r f m ls) (ht : (st.S.view c).top ≠ f) : ¬ d.Names r ∧ ¬ d.Derives r := by
  obtain ⟨y, hy, -, -, yh, -⟩ := hh
  have ex : ∀ {m : Mode}, ¬ (st.S.view c).ExercisableAt r m := fun h => by
    cases h with
    | base hz _ _ hz' => cases Option.some.inj (hy.symm.trans hz); rw [yh] at hz'; cases hz'; exact ht rfl
    | held hz _ _ hz' => cases Option.some.inj (hy.symm.trans hz); rw [yh] at hz'; cases hz'
  have par : ∀ {ps : List Nat}, (∀ a ∈ ps, OptP ((st.S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (st.S.view c).top ∧ y.origin ≠ none) False) → r ∉ ps := fun h hr => by
    have := h r hr
    rw [show (st.S.view c).A[r]? = some y from hy] at this
    have := this.2.1; rw [yh] at this; cases this; exact ht rfl
  cases d
  case mutex op =>
    refine ⟨?_, id⟩
    cases op with
    | unlock v g => exact fun e => unlock_foreign hp hy yh ht e
    | _ => exact id
  case launch => exact ⟨par (LaunchPre.params hp), id⟩
  all_goals constructor
  all_goals first
    | exact id
    | exact fun e => ex (e ▸ hp.exercisable)
    | exact par hp.params
    | (rintro rfl
       have := hp.holderRight
       rw [show (st.S.view c).A[_]? = some y from hy] at this
       have : HolderRight (st.S.view c) y.holder := this
       rw [yh] at this; exact ht this.symm)
    | (rintro rfl
       have := hp.derivedHeld
       rw [show (st.S.view c).A[_]? = some y from hy] at this
       have := this.2.2; rw [yh] at this; cases this; exact ht rfl)

/-- What a step leaves of the leaves of the destination (B4.6.3): they are usable, with their initialization, their content if it is ordinary, and no new pin. -/
def SameLeaves (Θ : Contracts) (st st' : Shared) (D : Nat) : Prop := ∀ l ∈ region st.S D, st'.S.flat.Usable l ∧ st'.S.I l = st.S.I l ∧
  (Ordinary Θ l → st'.V l = st.V l) ∧ (st.S.flat.pin l = false → st'.S.flat.pin l = false)

/-- **A step that spares the result authority keeps the destination** (B4.6.3; S1 §60–§75): neither named by the request, nor released with a unit, `r` stays active, on
the same leaves, with no derivative; and each leaf of `D` that the request does not act on is as before. The transitive deaths of an O12 and of an O13,
the exits of the callees, the changes of an owner and the pins are in this statement. -/
theorem destined_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Destined st.S r f D) (hf' : f ∈ st'.S.frames)
    (hn : ¬ d.Names r) (ha : ∀ l ∈ region st.S D, (∀ p a, d = .free p a → l ∉ region st.S p) ∧ ¬ ActsOn st.S d l) :
    Destined st'.S r f D ∧ SameLeaves Θ st st' D := by
  obtain ⟨ls, hh, hls⟩ := h.auth
  have hreg := succ_region hk hs h.place
  obtain ⟨h₁, h₂⟩ := keeps_auth hk hs hh h.childless hn (fun p a e _ _ hall => by
    subst e
    obtain ⟨hpre, -⟩ := kout_ok hs.1 hs.2.2.1
    have hpl : p < st.S.P.length := by
      have := hpre.ownedRoot
      unfold OwnedRoot OptP at this
      split at this
      · rename_i y hy; exact lt_of_getElem? hy
      · exact this.elim
    obtain ⟨l, hl⟩ : ∃ l, l ∈ region st.S p := footprint_ne (parents_before hk.1.1.2) _ p (Nat.le_refl _) hpl
    exact (ha l ((hls l).1 (hall l hl))).1 p a rfl hl) hf'
  have hd' : Destined st'.S r f D := ⟨⟨ls, h₁, fun l => (hls l).trans (hreg l).symm⟩, h₂, Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩
  refine ⟨hd', fun l hl => ?_⟩
  have hu := (sole_guards hk' (hd'.sole ((hreg l).2 hl))).1
  obtain ⟨hlt, hlf, -⟩ := mem_footprint.1 hl
  exact ⟨hu, untouched_step hk hs hlt hlf hu (ha l hl).2⟩

/-- A step of another frame keeps the destination: of a callee, or of another context. -/
theorem destined_foreign (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Destined st.S r f D) (hf' : f ∈ st'.S.frames)
    (ht : (st.S.view c).top ≠ f) : Destined st'.S r f D ∧ SameLeaves Θ st st' D := by
  have hpre := (kout_ok hs.1 hs.2.2.1).1
  obtain ⟨ls, hh, -⟩ := h.auth
  refine destined_step hk hk' hs h hf' (foreign_spares hpre hh ht).1 fun l hl => ⟨fun p a e hlp => ?_, sole_untouched rfl hk (h.sole hl) hpre ht⟩
  subst e
  obtain ⟨b, -, hb, hall⟩ : HasRight (st.S.view c) .modify p := hpre.right
  exact ht ((h.sole hl).exercised hk hb (allows_present (hall l hlp))).2

/-- A disciplined step of the activation keeps the destination (B4.6.2). -/
theorem destined_own (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (h : Destined st.S r f D) (hf' : f ∈ st'.S.frames)
    {env : Env} {k : Ask Θ X} {Rs : Routes} (hr : k.request env = some (.core d)) (hd : Disciplined r (st.S.view c) env k Rs) :
    Destined st'.S r f D ∧ SameLeaves Θ st st' D := by
  obtain ⟨us, hu, ho⟩ := id hd
  exact destined_step hk hk' hs h hf' (fun e => (ho d hr).effects (.inl e)) fun l hl =>
    have h := disciplined_spares hk hd hr (h.sole hl)
    ⟨fun p a e => h.1 (p, .modify) (by rw [e]; exact .head _), h.2⟩

/-- **The fresh O1 of the result authority establishes it** (S1 §60; B4.4.2, phase 5; B4.6.3): active, derived, held by the caller, of own mode `Modify`, on the leaves
of the destination, and the origin of no authority. -/
theorem destined_fresh {a : Nat} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c (.derive a D .modify : Demand Θ) st o w st') (hD : D < st.S.P.length) :
    Destined st'.S st.S.A.length (st.S.view c).top D ∧ SameLeaves Θ st st' D := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = st.S.set (deriveEff (st.S.view c) a (region st.S D) .modify) := hS
  have hA : st'.S.A = st.S.A ++ [⟨.modify, some a, region st.S D, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  have hreg := succ_region hk hs hD
  have ha : a < st.S.A.length := by obtain ⟨y, hy, -⟩ := hpre.active; exact lt_of_getElem? hy
  have hn : st'.S.A[st.S.A.length]? = some ⟨.modify, some a, region st.S D, .frame (st.S.view c).top, true⟩ := by rw [hA]; simp
  have hd : Destined st'.S st.S.A.length (st.S.view c).top D := by
    refine ⟨⟨region st.S D, ⟨_, hn, rfl, nofun, rfl, rfl, rfl⟩, fun l => (hreg l).symm⟩, fun j z hz ho => ?_, by rw [hS]; exact hD⟩
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [hA, List.getElem?_append_left hj] at hz
      exact absurd (hk.1.1.2.origins j z _ hz ho) (by omega)
    · have : j = st.S.A.length := by
        have := lt_of_getElem? hz
        rw [hA, List.length_append] at this
        simp only [List.length_singleton] at this; omega
      subst this
      rw [hn] at hz; cases hz; cases ho; omega
  refine ⟨hd, fun l hl => ?_⟩
  obtain ⟨hlt, hlf, -⟩ := mem_footprint.1 hl
  have hu := (sole_guards hk' (hd.sole ((hreg l).2 hl))).1
  exact ⟨hu, untouched_step hk hs hlt hlf hu id⟩

/-- **The O6 gives the result authority to the activation** (S1 §72; B4.5.1, B4.6.2): its new holder is the new frame, and nothing changes on the destination. -/
theorem destined_enter {ps : List Nat} {s : UnitShape} (hk : KInvCA st.S) (hs : Succ c (.enter ps s : Demand Θ) st o w st') (hr : r ∈ ps) (h : Destined st.S r f D) :
    Destined st'.S r st.S.nF D := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have he := enterEffC_effect hpre
  have hS : st'.S = enterEffC st.S c ps (s.at st.S.P.length) := hS
  rw [← hS] at he
  obtain ⟨ls, ⟨y, hy, ya, yo, yh, ym, yl⟩, hls⟩ := h.auth
  obtain ⟨y', hy', hy''⟩ := he.yielded r hr
  cases Option.some.inj (hy.symm.trans hy')
  exact ⟨⟨ls, ⟨_, hy'', ya, yo, rfl, ym, yl⟩, fun l => (hls l).trans (succ_region hk hs h.place l).symm⟩, childless_step hs h.childless id nofun,
    Nat.lt_of_lt_of_le h.place (succ_extends hs).len⟩

end

/-! ## On the executions -/

section
variable {P : Program Θ Empty} {m : Mach} {c r f D : Nat}

/-- The step does not break the discipline of the activation of the frame `f` for its result authority `r` (B4.6.2): if this activation acts, that is if its frame is the
current one of `c`, its request is asked by its plan, and is disciplined for some declared routes. The O4 and the O7 that end the invocation are not asked by the
plan, so this excludes them. Nothing is said of the other steps. -/
def Heeds (P : Program Θ Empty) (c r f : Nat) (σ : Config (Ctl Θ Empty)) (a : Act Θ Empty) : Prop :=
  a.ctx = c → (σ.st.S.view c).top = f → ∀ q d, σ.Q c = some q → request P q = some (.core d) →
    ∃ k Rs, q.cur.ask P q.env = some k ∧ k.request q.env = some (.core d) ∧ Disciplined r (σ.st.S.view c) q.env k Rs

/-- A frame that is in a stack after a step was in it before, unless this step creates it (S1 §72, §73; B2.9.1). -/
theorem stack_before {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hk : KInvCA σ.st.S) (h : Step P (Ext.empty Θ) m σ a (.running σ')) {e : Nat} (he : f ∈ σ'.st.S.stk e)
    (hlt : f < σ.st.S.nF) : f ∈ σ.st.S.stk e := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  rcases (step_effect h hq₀).2 with e' | ⟨d, o, -, hs⟩
  · rw [← e']; exact he
  · have hst := succ_stk hk hs
    have same : (∀ d, σ'.st.S.stk d = σ.st.S.stk d) → f ∈ σ.st.S.stk e := fun h => by rw [← h]; exact he
    have enter : σ.st.S.stk a.ctx ≠ [] ∧ (∀ d, σ'.st.S.stk d = if d = a.ctx then σ.st.S.nF :: σ.st.S.stk a.ctx else σ.st.S.stk d) → f ∈ σ.st.S.stk e := fun ⟨_, h⟩ => by
      rw [h e] at he
      split at he
      · rename_i hd
        rcases List.mem_cons.1 he with h | h
        · omega
        · rw [hd]; exact h
      · exact he
    have exit : (σ.st.S.stk a.ctx).tail ≠ [] ∧ (∀ d, σ'.st.S.stk d = if d = a.ctx then (σ.st.S.stk a.ctx).tail else σ.st.S.stk d) → f ∈ σ.st.S.stk e := fun ⟨_, h⟩ => by
      rw [h e] at he
      split at he
      · rename_i hd; rw [hd]; exact List.mem_of_mem_tail he
      · exact he
    cases d with
    | launch ps s vs =>
      by_cases hd : e = σ.st.S.C.length
      · -- the frame of a created context is new
        obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        have hC : σ'.st.S.C = σ.st.S.C ++ [⟨[σ.st.S.nF], .live, (σ.st.S.stk a.ctx).head?⟩] := by rw [hS]; exact launchEff_C _ _ _ _ _
        have : σ'.st.S.stk e = [σ.st.S.nF] := by unfold SC.stk; rw [hC, hd]; simp
        rw [this, List.mem_singleton] at he; omega
      · rw [← hst e hd]; exact he
    | finish =>
      by_cases hd : e = a.ctx
      · obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
        have hpar : σ.st.S.ctxParent a.ctx ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
        have := (termEffC_pop hk.1.1.1.nodup hpre.initialOnly hpar).stk e
        rw [show σ'.st.S.stk e = (termEffC σ.st.S a.ctx).stk e by rw [hS]; rfl, this, ite_eq_left hd] at he
        rw [hd]; exact List.mem_of_mem_tail he
      · rw [← hst e hd]; exact he
    | _ => first | exact same hst | exact enter hst | exact exit hst

/-- The same for the live frames. -/
theorem frame_before {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hk : KInvCA σ.st.S) (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hf : f ∈ σ'.st.S.frames)
    (hlt : f < σ.st.S.nF) : f ∈ σ.st.S.frames :=
  let ⟨_, he⟩ := SC.mem_frames.1 hf
  SC.mem_frames.2 ⟨_, stack_before hk h he hlt⟩

/-- The places only grow along a transition (S1 §71, §72). -/
theorem step_extends {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ')) : Extends σ.st.S.P σ'.st.S.P := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  rcases (step_effect h hq₀).2 with e | ⟨d, o, -, hs⟩
  · rw [e]; exact .refl _
  · exact succ_extends hs

/-- One transition, of the activation, of a callee or of another context, keeps the result authority and the destination (B4.6.2–3). -/
theorem destined_move {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hdd : DDSound Θ.ks.toK) (hl : ControlLive σ) (hk : KInvCA σ.st.S) (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hstk : f ∈ σ.st.S.stk c) (hi : Destined σ.st.S r f D) (hf' : f ∈ σ'.st.S.frames) (hd : Heeds P c r f σ a) :
    Destined σ'.st.S r f D ∧ SameLeaves Θ σ.st σ'.st D := by
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hk
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  rcases (step_effect h hq₀).2 with e | ⟨d, o, hr, hs⟩
  · rw [e]
    exact ⟨hi, fun l hl => ⟨(sole_guards hk (hi.sole hl)).1, rfl, fun _ => rfl, id⟩⟩
  · by_cases ht : (σ.st.S.view a.ctx).top = f
    · have hac : a.ctx = c := by
        have hlive : σ.st.S.Live a.ctx := (hl _).1 (by rw [hq₀]; nofun)
        have := view_top_mem (hk.1.1.1.nonempty _ hlive)
        rw [ht] at this
        exact ReparentAux.stk_unique hk.1.1.1.nodup this hstk
      subst hac
      obtain ⟨k, Rs, -, hr', hdis⟩ := hd rfl ht q₀ d hq₀ hr
      exact destined_own hk hk' hs hi hf' hr' hdis
    · exact destined_foreign hk hk' hs hi hf' ht

/-- **The result authority and its destination, from the O6 to the state before the end of the activation** (B4.6.2–3; B4-O10), on every prefix of every execution: while the frame `f` is
live and the requests of its plan are disciplined, `r` stays active, held by `f`, on the leaves of `D`, with no derivative; these leaves stay usable, with the
initialization, the content and the absence of pin that they had. The steps of the callees and of the other contexts are included, and no hypothesis is made on them. -/
theorem destined_run (hdd : DDSound Θ.ks.toK) {s₀ s : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) s₀ h s) : ∀ {σ σ' : Config (Ctl Θ Empty)}, s₀ = .running σ → s = .running σ' → ControlLive σ → KInvCA σ.st.S → f ∈ σ.st.S.stk c →
      Destined σ.st.S r f D → f ∈ σ'.st.S.frames → (∀ x ∈ h, Heeds P c r f x.1 x.2) →
      (∀ x ∈ h, Destined x.1.st.S r f D ∧ SameLeaves Θ σ.st x.1.st D) ∧ Destined σ'.st.S r f D ∧ SameLeaves Θ σ.st σ'.st D := by
  induction hr with
  | nil =>
    intro σ σ' e e' hl hk hstk hi _ _
    cases e; cases e'
    exact ⟨nofun, hi, fun l hl => ⟨(sole_guards hk (hi.sole hl)).1, rfl, fun _ => rfl, id⟩⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ σ' e e' hl hk hstk hi hf hd
    cases e
    cases s₁ with
    | stopped σ₁ => cases hr; cases e'
    | running σ₁ =>
      have hk₁ : KInvCA σ₁.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons hst (.nil _)) hk
      have hl₁ := controlLive_step (Ext.empty_lawful m) hl hst
      have hfl : f ∈ σ₀.st.S.frames := SC.mem_frames_of (c := c) hstk
      have hlt : f < σ₀.st.S.nF := hk.1.1.1.bound f hfl
      -- the frame is live all along
      have hback : ∀ {s₁ s₂ : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s₁ h s₂ → KInvCA (stateAt s₁) →
          f < (stateAt s₁).nF → f ∈ (stateAt s₂).frames → f ∈ (stateAt s₁).frames := by
        intro s₁ s₂ h hr
        induction hr with
        | nil => exact fun _ _ h => h
        | @cons σ₂ a s₃ s₄ h hst hr ih =>
          intro hk hlt hf
          have hk₃ : KInvCA (stateAt s₃) := run_kInvCA (Ext.empty_lawful m) hdd (.cons hst (.nil _)) hk
          have hlt₃ : f < (stateAt s₃).nF := Nat.lt_of_lt_of_le hlt (run_counted (Ext.empty_lawful m) (.cons hst (.nil _))).1.frames
          have := ih hk₃ hlt₃ hf
          cases s₃ with
          | running σ₃ => exact frame_before hk hst this hlt
          | stopped σ₃ => cases hst <;> exact this
      have hf₁ : f ∈ σ₁.st.S.frames := by
        refine hback hr hk₁ (Nat.lt_of_lt_of_le hlt (run_counted (Ext.empty_lawful m) (.cons hst (.nil _))).1.frames) ?_
        cases e'; exact hf
      obtain ⟨h₁, h₂⟩ := destined_move hdd hl hk hst hstk hi hf₁ (hd _ (.head _))
      have hstk₁ : f ∈ σ₁.st.S.stk c := by
        obtain ⟨e, he⟩ := SC.mem_frames.1 hf₁
        rwa [ReparentAux.stk_unique hk.1.1.1.nodup (stack_before hk hst he hlt) hstk] at he
      obtain ⟨i₁, i₂, i₃⟩ := ih rfl e' hl₁ hk₁ hstk₁ h₁ hf fun x hx => hd x (.tail _ hx)
      have hreg : ∀ l, l ∈ region σ₀.st.S D → l ∈ region σ₁.st.S D := fun l hl => by
        show l ∈ footprint σ₁.st.S.P D
        rw [(step_extends hst).region_eq hi.place]; exact hl
      have tr : ∀ {st : Shared}, SameLeaves Θ σ₁.st st D → SameLeaves Θ σ₀.st st D := fun h l hl => by
        obtain ⟨a₁, a₂, a₃, a₄⟩ := h₂ l hl
        obtain ⟨b₁, b₂, b₃, b₄⟩ := h l (hreg l hl)
        exact ⟨b₁, b₂.trans a₂, fun ho => (b₃ ho).trans (a₃ ho), fun hp => b₄ (a₄ hp)⟩
      refine ⟨List.forall_mem_cons.2 ⟨⟨hi, fun l hl => ⟨(sole_guards hk (hi.sole hl)).1, rfl, fun _ => rfl, id⟩⟩, fun x hx => (i₁ x hx).imp_right tr⟩, i₂, tr i₃⟩

end

end Ern.ControlFlow
