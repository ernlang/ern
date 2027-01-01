import Ern.ControlFlow.Verify

/-!
# A derivation from an invariant of the control (B1.7, B3.6)

`derive_complete`: a relation on the controls and the states that the steps of a plan and the permitted interference
keep, and at whose points the head demand is formed, legal, without the failure of an O14 and covered, gives a
derivation of the plan, with nothing left to discharge. Its facts are the points of the relation at each position.
The converse direction is `derive_sound`. A static calculus owes such a relation, which it gets from its own facts;
it does not have to build a derivation by itself.

The relation is a parameter. It is not required to hold only the reached points, and no execution is assumed to
continue (`SafeRel`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The size of a plan, with the bodies of its registrations. -/
def Plan.size : Plan Θ X → Nat
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => p.size + q.size + 1
  | .loop p | .block _ _ p | .register _ p => p.size + 1
  | .scope _ p => p.size + 2
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => 0

theorem Plan.size_atEdge (w : Option Way) : ∀ p : Plan Θ X, (p.atEdge w).size ≤ p.size
  | .op _ _ p q | .seq p q | .cond _ p q => by
    have := size_atEdge w p; have := size_atEdge w q
    simp only [Plan.atEdge, Plan.size]; omega
  | .edge _ p q => by
    have := size_atEdge w p; have := size_atEdge w q
    simp only [Plan.atEdge, Plan.size]; split <;> omega
  | .loop p | .block _ _ p | .scope _ p => by
    have := size_atEdge w p
    simp only [Plan.atEdge, Plan.size]; omega
  | .register _ _ | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => Nat.le_refl _

/-! ## The domain of the predicates -/

/-- The fact domain whose facts are the predicates on the layers and the points. An obligation is a proposition. -/
abbrev Dom.all (rely : Nat → Shared → Shared → Prop) (Duty : Nat → X → List LVal → Shared → Out Θ X → Prop) :
    Dom Θ X :=
  { Fact := List (Layer Θ X) → Point → Prop, γ := fun A _ L pt => A L pt, rely := rely, Ob := Prop, Holds := id, Duty := Duty }

theorem Dom.all_plain (rely : Nat → Shared → Shared → Prop) (Duty : Nat → X → List LVal → Shared → Out Θ X → Prop) :
    (Dom.all (Θ := Θ) rely Duty).Plain := ⟨fun _ => ⟨rfl, rfl⟩, fun _ _ => trivial, fun _ _ _ _ => trivial⟩

/-- The control `q` has completed its plan. -/
def Ctl.Done (q : Ctl Θ X) : Prop := q.cur = .run .skip ∧ q.kont = []

/-- A relation on the controls of the context `c` and the states, kept by the permitted interference and by each step
of the control, at whose points the plan is completed, stops by `trap`, has a local step, or has a head demand
that is formed, legal and without the failure of an O14 (B1.7, B2.1.4). Each head demand is covered (B3.9.1). It has
no extension head, no call and no launch: the relation is on one invocation of one context (B4.3). -/
structure SafeRel (P : Program Θ X) (m : Mach) (c : Nat) (rely : Nat → Shared → Shared → Prop)
    (R : Ctl Θ X → Shared → Prop) : Prop where
  user : ∀ {q st}, R q st → q.phase.User
  env : ∀ {q st st'}, R q st → rely c st st' → R q st'
  tau : ∀ {q q' st}, R q st → tauStep q = some q' → R q' st
  op : ∀ {q st r o w st'}, R q st → ¬ q.Done → request P q = some (.core r) → Adm m r st o → Succ c r st o w st' →
    R (resumeDone P q w.1 w.2) st'
  moves : ∀ {q st}, R q st → ¬ q.Done → q.cur = .run .trap ∨ (∃ q', tauStep q = some q') ∨
    ∃ r, request P q = some (.core r) ∧ Legal c r st ∧ ¬ Fails c r st
  covered : ∀ {q st h x alt fail}, R q st → q.cur = .run (.op h x alt fail) →
    NoUncoveredAt m c (fun env s => env = q.env ∧ s = st) h
  single : ∀ {q st}, R q st → (∀ cl, q.cur ≠ .run (.call cl)) ∧ ∀ cl x, q.cur ≠ .run (.launch cl x)

/-! ## Positions -/

/-- A layer without the identity of its activation. -/
def Layer.anon : Layer Θ X → Layer Θ X
  | .opened A => .opened { A with id := 0 }
  | .shut v A t => .shut v { A with id := 0 } t
  | .entered h => .entered h

/-- A continuation without what depends on the execution. -/
def Kont.static : Kont Θ X → Kont Θ X
  | .scope A => .scope ⟨0, A.decl, none, [], []⟩
  | .closing w _ A a t => .closing w none ⟨0, A.decl, none, [], []⟩ a.static (t.map .static)
  | .seq q => .seq q
  | .loop p => .loop p
  | .block ℓ x => .block ℓ x
  | .frame I => .frame I

/-- The continuations `k` are at the static position `K`, and the bodies registered in each open scope have a size
smaller than the bound that `K` gives it. -/
def Situated : List (Kont Θ X × Nat) → List (Kont Θ X) → Prop
  | [], [] => True
  | (κ, n) :: K, f :: k => f.static = κ ∧ (∀ A, f = .scope A → ∀ a ∈ A.acts, a.body.size < n) ∧ Situated K k
  | _, _ => False

/-- The bound of the innermost open lexical scope (B2.7.1), if any. -/
def lexBound : List (Kont Θ X × Nat) → Option Nat
  | [] => none
  | (.scope A, n) :: K => if A.decl.region then lexBound K else some n
  | (.closing _ _ _ _ _, _) :: _ | (.frame _, _) :: _ => none
  | (.seq _, _) :: K | (.loop _, _) :: K | (.block _ _, _) :: K => lexBound K

/-- The points of `R` where the active evaluation is `cur`, at the position `K`. -/
def AtPos (R : Ctl Θ X → Shared → Prop) (K : List (Kont Θ X × Nat)) (cur : Cur Θ X) (L : List (Layer Θ X))
    (pt : Point) : Prop :=
  ∃ q, R q pt.st ∧ q.cur = cur ∧ q.env = pt.env ∧ q.pay = pt.pay ∧ Situated K q.kont ∧
    L.map Layer.anon = (layersOf q.kont).map Layer.anon

/-- The points of `R` in the closing of `d` by `w` with the rest `T`, at the position `K`. -/
def AtClose (R : Ctl Θ X → Shared → Prop) (K : List (Kont Θ X × Nat)) (w : Option Way) (d : ScopeDecl)
    (T : List (Todo Θ X)) (L : List (Layer Θ X)) (pt : Point) : Prop :=
  ∃ q A t, R q pt.st ∧ q.cur = .close w A t ∧ q.env = pt.env ∧ q.pay = pt.pay ∧ A.decl = d ∧ t.map .static = T ∧
    Situated K q.kont ∧ L.map Layer.anon = (.shut none A t :: layersOf q.kont).map Layer.anon

/-- The layers of a control that serves no invocation have no history. -/
theorem extend_anon {k : List (Kont Θ X)} (h : Past Θ X) : ∀ {L : List (Layer Θ X)}, L.map Layer.anon = (layersOf k).map Layer.anon →
    extend h L = L := by
  induction k with
  | nil =>
    intro L hL
    rw [List.map_eq_nil_iff.1 hL]; rfl
  | cons a k ih =>
    intro L hL
    cases a with
    | seq | loop | block => exact ih hL
    | frame => rw [List.map_eq_nil_iff.1 hL]; rfl
    | scope | closing =>
      cases L with
      | nil => cases hL
      | cons l L =>
        simp only [layersOf, layersAt, List.map_cons, List.cons.injEq] at hL
        cases l with
        | entered => cases hL.1
        | opened | shut => exact congrArg _ (ih hL.2)

/-- `Out` gives a fact to the exits that have a point, and this fact is the set of these points. -/
def Exact (R : Ctl Θ X → Shared → Prop) (K : List (Kont Θ X × Nat))
    (Out : Option Way → Option (List (Layer Θ X) → Point → Prop)) : Prop :=
  ∀ w B, Out w = some B ↔ B = AtPos R K (afterClose w) ∧ ∃ L pt, B L pt

theorem exact_exists (R : Ctl Θ X → Shared → Prop) (K : List (Kont Θ X × Nat)) : ∃ Out, Exact R K Out := by
  classical
  refine ⟨fun w => if ∃ L pt, AtPos R K (afterClose w) L pt then some (AtPos R K (afterClose w)) else none,
    fun w B => ?_⟩
  simp only
  split
  · rename_i h; constructor
    · rintro h'; cases h'; exact ⟨rfl, h⟩
    · rintro ⟨rfl, -⟩; rfl
  · rename_i h; constructor
    · intro h'; cases h'
    · rintro ⟨rfl, h'⟩; exact absurd h' h

section
variable {P : Program Θ X} {E : Ext Θ X} {m : Mach} {c : Nat} {rely : Nat → Shared → Shared → Prop}
  {Duty : Nat → X → List LVal → Shared → Out Θ X → Prop} {R : Ctl Θ X → Shared → Prop}

theorem AtPos.kept (hR : SafeRel P m c rely R) (K : List (Kont Θ X × Nat)) (cur : Cur Θ X) :
    Kept (Dom.all (Θ := Θ) rely Duty) c (AtPos R K cur) := by
  rintro L pt st' ⟨q, h, hc, he, hp, hk, hL⟩ hr
  exact ⟨q, hR.env h hr, hc, he, hp, hk, hL⟩

theorem AtClose.kept (hR : SafeRel P m c rely R) (K : List (Kont Θ X × Nat)) (w : Option Way) (d : ScopeDecl)
    (T : List (Todo Θ X)) : Kept (Dom.all (Θ := Θ) rely Duty) c (AtClose R K w d T) := by
  rintro L pt st' ⟨q, A, t, h, hc, he, hp, hd, ht, hk, hL⟩ hr
  exact ⟨q, A, t, hR.env h hr, hc, he, hp, hd, ht, hk, hL⟩

/-- A local step whose result is known leads from a position to another. -/
theorem AtPos.step (hR : SafeRel P m c rely R) {K K' : List (Kont Θ X × Nat)} {cur cur' : Cur Θ X}
    (h : ∀ (env : Env) (pay : Option LVal) (k : List (Kont Θ X)), Situated K k →
      ∃ k', tauCur env pay cur k = some (env, pay, cur', k') ∧ Situated K' k' ∧ layersOf k' = layersOf k) :
    Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R K cur) (AtPos R K' cur') := by
  rintro L pt ⟨q, hq, hc, he, hp, hk, hL⟩
  obtain ⟨k', ht, hk', hl⟩ := h q.env q.pay q.kont hk
  exact ⟨_, hR.tau hq (tauStep_iff.2 ⟨hR.user hq, .inr ⟨_, _, _, _, hc ▸ ht, rfl⟩⟩), rfl, he, hp, hk', hL.trans (by rw [hl])⟩

/-- An end of rights or an O13 without rejection has a success. -/
theorem succ_of {r : Demand Θ} {st : Shared} (hs : Shape st.S r .none) (hl : Legal c r st)
    (he : Enabled r st) (hf : ¬ Fails c r st) : ∃ w st', Succ c r st .none w st' :=
  ⟨_, ⟨effS st.S c r .none, effV st.S c st.V r .none, effL st r⟩,
    ⟨hs, hl.2, ((kout_agrees hs he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩⟩

/-- The claim of `derive_complete` on one plan, at every position whose registrations are bounded. -/
def Derived (m : Mach) (c : Nat) (rely : Nat → Shared → Shared → Prop)
    (Duty : Nat → X → List LVal → Shared → Out Θ X → Prop) (E : Ext Θ X) (R : Ctl Θ X → Shared → Prop)
    (p : Plan Θ X) : Prop :=
  ∀ K Out, Exact R K Out → (∀ n, lexBound K = some n → p.size ≤ n) → (∃ L pt, AtPos R K (.run p) L pt) →
    Derives (Dom.all rely Duty) E m c (AtPos R K (.run p)) (.run p) Out []

theorem settled_nil (D : Dom Θ X) : Settled D [] := fun _ h => by cases h

theorem AtPos.not_done {cur : Cur Θ X} {q : Ctl Θ X}
    (hc : q.cur = cur) (h : cur ≠ .run .skip) : ¬ q.Done := fun hd => h (hc ▸ hd.1)

/-- The exits of a position whose normal and transferred ends lead to the exits of another. -/
theorem Exact.passes {K K' : List (Kont Θ X × Nat)}
    {O₁ Out : Option Way → Option (List (Layer Θ X) → Point → Prop)} (h₁ : Exact R K' O₁) (h : Exact R K Out)
    {w : Way} {B : List (Layer Θ X) → Point → Prop} (hB : O₁ (some w) = some B)
    (hs : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R K' (.leave w)) (AtPos R K (.leave w))) :
    ∃ B', Out (some w) = some B' ∧ Implies (Dom.all rely Duty) c B B' := by
  obtain ⟨rfl, L, pt, hp⟩ := (h₁ _ _).1 hB
  exact ⟨_, (h _ _).2 ⟨rfl, L, pt, hs L pt hp⟩, hs⟩

theorem derived_core (hR : SafeRel P m c rely R) {h : Head Θ X} {x : Option Nat} {alt fail : Plan Θ X}
    (ih : Derived m c rely Duty E R alt) : Derived m c rely Duty E R (.op h x alt fail) := by
  intro K Out hO hn ⟨L₀, pt₀, hp₀⟩
  classical
  refine .core (O := []) (O' := [])
    (post := fun e => match e with
      | .normal => Out none
      | .casFailure => if ∃ L pt, AtPos R K (.run alt) L pt then some (AtPos R K (.run alt)) else none)
    (AtPos.kept hR _ _) (fun _ => ⟨?_, ?_⟩) ?_ ?_
  · rintro L pt ⟨q, hq, hc, he, hp, hk, hL⟩
    have hu := hR.user hq
    have hnd : ¬ q.Done := fun hd => by rw [hd.1] at hc; cases hc
    have hreq : request P q = h.request q.env := by
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only at hc; subst hc
      cases ph <;> first | exact hu.elim | rfl
    rcases hR.moves hq hnd with ht | ⟨q', ht⟩ | ⟨r, hr, hl, -⟩
    · rw [hc] at ht; cases ht
    · obtain ⟨-, ⟨d, p, hc', -⟩ | ⟨_, _, _, _, ht, -⟩⟩ := tauStep_iff.1 ht
      · rw [hc] at hc'; cases hc'
      · rw [hc] at ht; cases ht
    · refine ⟨r, by rw [← he, ← hreq]; exact hr, hl, fun o w st' ha hs => ?_⟩
      have hn := hR.op hq hnd hr ha hs
      have hres : resumeDone P q w.1 w.2 = { q with env := bind q.env x w.2, cur := .run (match w.1 with
          | .normal => .skip
          | .casFailure => alt) } := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hc; subst hc
        cases ph <;> first | exact hu.elim | rfl
      rw [hres] at hn
      obtain ⟨e, v⟩ := w
      cases e with
      | normal =>
        have hp' : AtPos R K (.run .skip) L ⟨bind pt.env x v, pt.pay, st'⟩ :=
          ⟨_, hn, rfl, by rw [he], hp, hk, hL⟩
        exact ⟨_, (hO none _).2 ⟨rfl, _, _, hp'⟩, by rw [extend_anon _ hL]; exact hp'⟩
      | casFailure =>
        have hp' : AtPos R K (.run alt) L ⟨bind pt.env x v, pt.pay, st'⟩ :=
          ⟨_, hn, rfl, by rw [he], hp, hk, hL⟩
        exact ⟨_, ite_eq_left ⟨_, _, hp'⟩, by rw [extend_anon _ hL]; exact hp'⟩
  · refine ⟨?_, [], fun _ _ _ => trivial⟩
    rintro env st ⟨L, pay, q, hq, hc, he, -⟩ r hr o w st' ha hs
    exact hR.covered hq hc env st ⟨he.symm, rfl⟩ r hr o w st' ha hs
  · intro B hB
    exact ⟨((hO _ _).1 hB).1 ▸ AtPos.kept hR _ _, hB⟩
  · intro B hB
    simp only at hB
    split at hB
    · rename_i hne
      cases hB
      exact ih K Out hO (fun n h => by have := hn n h; simp only [Plan.size] at this; omega) hne
    · cases hB

/-! ## The rest of a closing -/

theorem anon_shut {v : Option LVal} {A A' : Activation Θ X} {t t' : List (Todo Θ X)}
    (h : (Layer.shut v A' t').anon = (Layer.shut v A t).anon) :
    A'.decl = A.decl ∧ A'.unit = A.unit ∧ A'.binds = A.binds ∧ A'.acts = A.acts ∧ t' = t := by
  simp only [Layer.anon, Layer.shut.injEq, true_and, Activation.mk.injEq] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2, h.2⟩

theorem anon_opened {A A' : Activation Θ X} (h : (Layer.opened A').anon = (Layer.opened A).anon) :
    A'.decl = A.decl ∧ A'.unit = A.unit ∧ A'.binds = A.binds ∧ A'.acts = A.acts := by
  simp only [Layer.anon, Layer.opened.injEq, Activation.mk.injEq, true_and] at h
  exact h

/-- The control in a closing whose next element issues a request. -/
theorem close_request (hR : SafeRel P m c rely R) {q : Ctl Θ X} {st : Shared} (hq : R q st) {w : Option Way}
    {A : Activation Θ X} {t : List (Todo Θ X)} (hc : q.cur = .close w A t)
    (hn : (∃ e t', t = .fin e :: t') ∨ t = [] ∧ ∃ u, A.unit = some u) :
    ∃ r, request P q = some (.core r) ∧ Legal c r st ∧ ¬ Fails c r st := by
  rcases hR.moves hq (AtPos.not_done hc (by simp)) with ht | ⟨q', ht⟩ | h
  · rw [hc] at ht; cases ht
  · obtain ⟨-, ⟨d, p, hc', -⟩ | ⟨_, _, _, _, ht, -⟩⟩ := tauStep_iff.1 ht
    · rw [hc] at hc'; cases hc'
    · rw [hc] at ht
      rcases hn with ⟨e, t', rfl⟩ | ⟨rfl, u, hu⟩
      · simp [tauCur] at ht
      · simp [tauCur, hu] at ht
  · exact h

theorem end_success {e : EndOp} {env : Env} {r : Demand Θ} {st : Shared} (hr : e.request env = some r)
    (hl : Legal c r st) : ∃ w st', Adm m r st .none ∧ Succ c r st .none w st' := by
  cases e <;>
  · obtain ⟨t, -, rfl⟩ := Option.map_eq_some_iff.1 hr
    obtain ⟨w, st', h⟩ := succ_of (c := c) (st := st) (by exact rfl) hl trivial id
    exact ⟨w, st', ⟨rfl, trivial⟩, h⟩

theorem free_success {p a : Nat} {st : Shared} (hl : Legal c (.free p a : Demand Θ) st) :
    ∃ w st', Adm m (.free p a : Demand Θ) st .none ∧ Succ c (.free p a : Demand Θ) st .none w st' := by
  obtain ⟨w, st', h⟩ := succ_of (c := c) (st := st) (r := (.free p a : Demand Θ)) rfl hl trivial id
  exact ⟨w, st', ⟨rfl, trivial⟩, h⟩

/-- The rest of a closing, once the bodies of its actions are derived (B2.8.1, steps 3 to 5; B2.7.3). -/
theorem derived_close (hR : SafeRel P m c rely R) {K : List (Kont Θ X × Nat)}
    {Out : Option Way → Option (List (Layer Θ X) → Point → Prop)} (hO : Exact R K Out) (w : Option Way)
    (d : ScopeDecl) : ∀ T : List (Todo Θ X),
    (∀ a : Action Θ X, .act a ∈ T → Derived m c rely Duty E R (.scope a.decl.region (a.body.atEdge w))) →
    (∃ L pt, AtClose R K w d T L pt) →
    Derives (Dom.all rely Duty) E m c (AtClose R K w d T) (.close w d T) Out []
  | [], _, ⟨L₀, pt₀, hp₀⟩ => by
    have pops : Pops (Dom.all (Θ := Θ) rely Duty) c d (AtClose R K w d []) (AtPos R K (afterClose w)) := by
      rintro L A' pt hd hu ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩
      obtain rfl := List.map_eq_nil_iff.1 ht
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨h₁, h₂, h₃, -⟩ := anon_shut hL.1
      have := hR.tau hq (tauStep_iff.2 ⟨hR.user hq, .inr ⟨unbind q.env (A.binds ++ A.decl.names), q.pay, afterClose w,
        q.kont, by rw [hc]; simp [tauCur, ← h₂, hu], rfl⟩⟩)
      exact ⟨_, this, rfl, by rw [he, h₃, hd'], hp, hk, hL.2⟩
    have frees : Frees (Dom.all (Θ := Θ) rely Duty) c d (AtClose R K w d []) (AtClose R K w d []) := by
      refine ⟨⟨[], fun _ _ _ _ _ _ _ => trivial⟩, ?_⟩
      rintro L A' pt u hd hu ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩
      obtain rfl := List.map_eq_nil_iff.1 ht
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨h₁, h₂, h₃, h₄, -⟩ := anon_shut hL.1
      have hu' : A.unit = some u := h₂ ▸ hu
      obtain ⟨r, hr, hl, -⟩ := close_request hR hq hc (.inr ⟨rfl, u, hu'⟩)
      have hus := hR.user hq
      have hr' : r = .free u.root u.auth := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hc; subst hc
        cases ph <;> first
          | exact hus.elim
          | (simp only [request, hu', Option.map_some, Option.some.injEq, Req.core.injEq] at hr; exact hr.symm)
      subst hr'
      refine ⟨hl, fun o w' st' hs => ?_⟩
      have ho : o = .none := hs.1
      subst ho
      have hn := hR.op hq (AtPos.not_done hc (by simp)) hr ⟨rfl, trivial⟩ hs
      have hres : resumeDone P q w'.1 w'.2 = { q with cur := .close w { A with unit := none } [] } := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hc; subst hc
        cases ph <;> first | exact hus.elim | rfl
      rw [hres] at hn
      rw [extend_anon _ hL.2]
      exact ⟨_, { A with unit := none }, [], hn, rfl, he, hp, hd', rfl, hk, by
        simp only [List.map_cons, hL.2, Layer.anon, h₁, h₃, h₄]⟩
    have ne : ∃ L pt, AtPos R K (afterClose w) L pt := by
      obtain ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩ := id hp₀
      obtain rfl := List.map_eq_nil_iff.1 ht
      cases L₀ with
      | nil => cases hL
      | cons l L₀ =>
        have hp₁ : AtClose R K w d [] (.shut none A [] :: L₀) pt₀ := by
          refine ⟨q, A, [], hq, hc, he, hp, hd', rfl, hk, ?_⟩
          simp only [List.map_cons, List.cons.injEq] at hL ⊢
          exact ⟨trivial, hL.2⟩
        cases hu : A.unit with
        | none => exact ⟨_, _, pops L₀ A pt₀ hd' hu hp₁⟩
        | some u =>
          obtain ⟨hl, hs⟩ := frees.2 L₀ A pt₀ u hd' hu hp₁
          obtain ⟨w', st', -, h⟩ := free_success (m := m) hl
          exact ⟨_, _, pops _ { A with unit := none } _ hd' rfl (hs _ _ _ h)⟩
    exact .done (AtClose.kept hR _ _ _ _) (AtClose.kept hR _ _ _ _) (AtPos.kept hR _ _) ((hO _ _).2 ⟨rfl, ne⟩)
      (fun _ => frees) pops pops
  | .fin e :: T, hT, ⟨L₀, pt₀, hp₀⟩ => by
    have key : EndsWith (Dom.all (Θ := Θ) rely Duty) m c d e T (AtClose R K w d (.fin e :: T)) (AtClose R K w d T) := by
      refine ⟨⟨[], fun _ _ _ => trivial⟩, ?_⟩
      rintro L A' t' pt hd ht' ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨h₁, h₂, h₃, h₄, rfl⟩ := anon_shut hL.1
      obtain ⟨r, hr, hl, -⟩ := close_request hR hq hc (.inl ⟨_, _, rfl⟩)
      have hus := hR.user hq
      have hr' : e.request q.env = some r := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hc; subst hc
        cases ph <;> first
          | exact hus.elim
          | (simp only [request, Option.map_eq_some_iff, Req.core.injEq, exists_eq_right] at hr; exact hr)
      refine ⟨r, he ▸ hr', hl, fun o w' st' ha hs => ?_⟩
      have hn := hR.op hq (AtPos.not_done hc (by simp)) hr ha hs
      have hres : resumeDone P q w'.1 w'.2 = { q with cur := .close w A t' } := by
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hc; subst hc
        cases ph <;> first | exact hus.elim | rfl
      rw [hres] at hn
      rw [extend_anon _ hL.2]
      exact ⟨_, A, t', hn, rfl, he, hp, hd', ht', hk, by
        simp only [List.map_cons, hL.2, Layer.anon, h₁, h₂, h₃, h₄]⟩
    have ne : ∃ L pt, AtClose R K w d T L pt := by
      obtain ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩ := id hp₀
      cases t with
      | nil => cases ht
      | cons e' t =>
        simp only [List.map_cons, List.cons.injEq] at ht
        have he' : e' = .fin e := by cases e' <;> first | exact ht.1 | cases ht.1
        subst he'
        cases L₀ with
        | nil => cases hL
        | cons l L₀ =>
          simp only [List.map_cons, List.cons.injEq] at hL
          obtain ⟨r, hr, hl, hs⟩ := key.2 L₀ A t pt₀ hd' ht.2 ⟨q, A, _, hq, hc, he, hp, hd', by simp [ht.2, Todo.static],
            hk, by simp only [List.map_cons, hL.2]⟩
          obtain ⟨w', st', ha, h⟩ := end_success (m := m) hr hl
          exact ⟨_, _, hs _ _ _ ha h⟩
    exact .fin (O := []) (AtClose.kept hR _ _ _ _) (fun _ => key)
      (derived_close hR hO w d T (fun a h => hT a (List.mem_cons_of_mem _ h)) ne)
  | .act a :: T, hT, ⟨L₀, pt₀, hp₀⟩ => by
    obtain ⟨O₁, hO₁⟩ := exact_exists R
      ((.closing w none ⟨0, d, none, [], []⟩ a T, 0) :: K)
    have launch : Launches (Dom.all (Θ := Θ) rely Duty) c d a T (AtClose R K w d (.act a :: T))
        (AtPos R ((.closing w none ⟨0, d, none, [], []⟩ a T, 0) :: K) (.run (.scope a.decl.region (a.body.atEdge w)))) := by
      rintro L A' a' t' pt hd ha ht' ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩
      simp only [List.map_cons, List.cons.injEq] at hL
      obtain ⟨h₁, h₂, h₃, h₄, rfl⟩ := anon_shut hL.1
      have := hR.tau hq (tauStep_iff.2 ⟨hR.user hq, .inr ⟨_, _, _, _, by rw [hc]; rfl, rfl⟩⟩)
      refine ⟨_, this, ?_, by rw [he], rfl, ⟨?_, (fun _ h => by cases h), hk⟩, ?_⟩
      · rw [← ha]; rfl
      · simp only [Kont.static, hd', ha, ht']
      · simp only [List.map_cons, layersOf, layersAt, hL.2, Layer.anon, h₁, h₂, h₃, h₄, hp]
    have ne : ∃ L pt, AtPos R ((.closing w none ⟨0, d, none, [], []⟩ a T, 0) :: K)
        (.run (.scope a.decl.region (a.body.atEdge w))) L pt := by
      obtain ⟨q, A, t, hq, hc, he, hp, hd', ht, hk, hL⟩ := id hp₀
      cases t with
      | nil => cases ht
      | cons e' t =>
        simp only [List.map_cons, List.cons.injEq] at ht
        cases e' with
        | fin e => cases ht.1
        | act a' =>
          have ha : a'.static = a := by simpa [Todo.static] using ht.1
          cases L₀ with
          | nil => cases hL
          | cons l L₀ =>
            simp only [List.map_cons, List.cons.injEq] at hL
            exact ⟨_, _, launch L₀ A a' t pt₀ hd' ha ht.2 ⟨q, A, _, hq, hc, he, hp, hd', by
              simp [ht.2, Todo.static, ha], hk, by simp only [List.map_cons, hL.2]⟩⟩
    have resume : ∀ F, O₁ none = some F → Resumes (Dom.all (Θ := Θ) rely Duty) c d T F (AtClose R K w d T) ∧
        ∃ L pt, AtClose R K w d T L pt := by
      intro F hF
      obtain ⟨rfl, L₁, pt₁, hp₁⟩ := (hO₁ _ _).1 hF
      have key : ∀ (L : List (Layer Θ X)) (pt : Point), AtPos R ((.closing w none ⟨0, d, none, [], []⟩ a T, 0) :: K)
          (.run .skip) L pt → ∃ v A t L', A.decl = d ∧ t.map .static = T ∧
            L.map Layer.anon = (Layer.shut v A t).anon :: L' ∧
            ∀ L'', L''.map Layer.anon = L' → AtClose R K w d T (.shut none A t :: L'') ⟨pt.env, v, pt.st⟩ := by
        rintro L pt ⟨q, hq, hc, he, hp, hk, hL⟩
        obtain ⟨ph, env, pay, cur, k, nx⟩ := q
        simp only at hc hk he hp hL; subst hc
        cases k with
        | nil => exact hk.elim
        | cons f k =>
          obtain ⟨hf, -, hk⟩ := hk
          cases f with
          | closing w' v A a' t =>
            simp only [Kont.static, Kont.closing.injEq, Activation.mk.injEq, true_and, and_true] at hf
            obtain ⟨rfl, hd, -, ht⟩ := hf
            have := hR.tau hq (tauStep_iff.2 ⟨hR.user hq, .inr ⟨_, _, _, _, rfl, rfl⟩⟩)
            refine ⟨v, A, t, _, hd, ht, hL, fun L'' h => ?_⟩
            exact ⟨_, A, t, this, rfl, he, rfl, hd, ht, hk, by simp only [List.map_cons, h]⟩
          | _ => cases hf
      constructor
      · rintro L A' v t' pt hd ht' hp
        obtain ⟨v', A, t, L', hd', ht, hL, h⟩ := key _ _ hp
        simp only [List.map_cons, List.cons.injEq] at hL
        have hv : v = v' := by
          have := hL.1; simp only [Layer.anon, Layer.shut.injEq] at this; exact this.1
        subst hv
        obtain ⟨h₁, h₂, h₃, h₄, rfl⟩ := anon_shut hL.1
        obtain ⟨q, A₂, t₂, hq, hc, he, hp, hd₂, ht₂, hk, hL₂⟩ := h L hL.2
        refine ⟨q, A₂, t₂, hq, hc, he, hp, hd₂, ht₂, hk, ?_⟩
        rw [← hL₂]
        simp only [List.map_cons, Layer.anon, h₁, h₂, h₃, h₄]
      · obtain ⟨v', A, t, L', hd', ht, hL, h⟩ := key _ _ hp₁
        cases L₁ with
        | nil => cases hL
        | cons l L₁ =>
          simp only [List.map_cons, List.cons.injEq] at hL
          exact ⟨_, _, h L₁ hL.2⟩
    refine .act (o₁ := []) (o₂ := []) (AtClose.kept hR _ _ _ _) launch
      (hT a (List.mem_cons_self ..) _ O₁ hO₁ (fun n h => by cases h) ne) (fun w' => ?_)
      (fun F hF => (resume F hF).1)
      fun F hF => derived_close hR hO w d T (fun a h => hT a (List.mem_cons_of_mem _ h)) (resume F hF).2
    cases hw : O₁ (some w') with
    | none => rfl
    | some B =>
      obtain ⟨rfl, L, pt, q, hq, hc, -, -, hk, -⟩ := (hO₁ _ _).1 hw
      have hu := hR.user hq
      obtain ⟨ph, env, pay, cur, k, nx⟩ := q
      simp only [afterClose] at hc hk; subst hc
      cases k with
      | nil => exact hk.elim
      | cons f k =>
        obtain ⟨hf, -, -⟩ := hk
        cases f with
        | closing w'' v A a' t =>
          rcases hR.moves hq (AtPos.not_done rfl (by simp)) with h | ⟨q', h⟩ | ⟨r, h, -⟩
          · cases h
          · obtain ⟨-, ⟨d, p, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 h
            · cases h
            · simp [tauCur] at h
          · cases ph <;> first | exact hu.elim | cases h
        | _ => cases hf

/-! ## The forms of a plan -/

theorem onLayers_anon {f : Activation Θ X → Activation Θ X}
    (hf : ∀ A, { f A with id := 0 } = f { A with id := 0 }) : ∀ L : List (Layer Θ X),
    (onLayers f L).map (·.map Layer.anon) = onLayers f (L.map Layer.anon)
  | [] | .shut _ _ _ :: _ | .entered _ :: _ => rfl
  | .opened A :: L => by
    simp only [onLayers, List.map_cons, Layer.anon]
    split
    · rw [← onLayers_anon hf L, Option.map_map, Option.map_map]; rfl
    · simp only [Option.map_some, List.map_cons, Layer.anon, hf]

/-- An update of the innermost lexical activation keeps the position when it keeps the declaration and the bound. -/
theorem situated_onLexical {f : Activation Θ X → Activation Θ X} (hd : ∀ A, (f A).decl = A.decl) :
    ∀ {K : List (Kont Θ X × Nat)} {k k' : List (Kont Θ X)}, Situated K k → onLexical f k = some k' →
      (∀ n, lexBound K = some n → ∀ A : Activation Θ X, (∀ a ∈ A.acts, a.body.size < n) →
        ∀ a ∈ (f A).acts, a.body.size < n) → Situated K k' := by
  intro K k
  induction k generalizing K with
  | nil => intro k' _ h; cases h
  | cons g k ih =>
    intro k' hk h hb
    cases K with
    | nil => exact hk.elim
    | cons κ K =>
      obtain ⟨κ, n⟩ := κ
      obtain ⟨hs, ha, hk⟩ := hk
      cases g with
      | scope A =>
        simp only [Kont.static] at hs; subst hs
        simp only [onLexical] at h
        split at h
        · rename_i hr
          obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
          exact ⟨rfl, ha, ih hk h₁ (by simpa [lexBound, hr] using hb)⟩
        · rename_i hr
          cases h
          refine ⟨by simp only [Kont.static, hd], fun A' h => ?_, hk⟩
          cases h
          exact hb n (by simp [lexBound, hr]) A (ha A rfl)
      | closing | frame => simp [onLexical] at h
      | seq | loop | block =>
        simp only [Kont.static] at hs; subst hs
        simp only [onLexical] at h
        obtain ⟨k₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
        exact ⟨rfl, fun _ h => (by cases h), ih hk h₁ hb⟩

/-- The head of the control when its active evaluation is `run p` and no request is formed there. -/
theorem run_tau (hR : SafeRel P m c rely R) {q : Ctl Θ X} {st : Shared} (hq : R q st) {p : Plan Θ X}
    (hc : q.cur = .run p) (h₁ : p ≠ .skip) (h₂ : p ≠ .trap) (h₃ : ∀ h x a f, p ≠ .op h x a f) :
    ∃ q', tauStep q = some q' := by
  have hu := hR.user hq
  rcases hR.moves hq (AtPos.not_done hc (by simpa using h₁)) with h | h | ⟨r, h, -⟩
  · rw [hc] at h; exact absurd (by simpa using h) h₂
  · exact h
  · rcases request_user hu h with ⟨_, _, _, _, h, -⟩ | ⟨-, h, -⟩ | ⟨_, _, _, _, h, -⟩ | ⟨_, _, _, _, _, h, -⟩ |
      ⟨_, _, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, h, -⟩ | ⟨_, _, _, h, -⟩ | ⟨-, h, -⟩
    · rw [hc] at h; exact absurd (by simpa using h) (h₃ _ _ _ _)
    · rw [hc] at h; exact absurd (by simpa using h) h₁
    iterate 3 rw [hc] at h; cases h
    · exact absurd h ((hR.single hq).1 _)
    · rw [hc] at h; exact absurd (by simpa using h) h₁
    · exact absurd h ((hR.single hq).2 _ _)
    · rw [hc] at h; exact absurd (by simpa using h) h₁

/-- `derive_complete` on every plan, by induction on its size. -/
theorem derived_all (hR : SafeRel P m c rely R) : ∀ (n : Nat) (p : Plan Θ X), p.size < n →
    Derived m c rely Duty E R p
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, p, hn => by
    have ih := fun q h => derived_all hR n q h
    have sz : ∀ q : Plan Θ X, q.size < p.size → Derived m c rely Duty E R q := fun q h => ih q (by omega)
    intro K Out hO hb hne
    obtain ⟨L₀, pt₀, hp₀⟩ := id hne
    have kept : ∀ cur, Kept (Dom.all (Θ := Θ) rely Duty) c (AtPos R K cur) := AtPos.kept hR K
    cases p with
    | op h x a f => exact derived_core hR (sz a (by simp only [Plan.size]; omega)) K Out hO hb hne
    | skip => exact .skip (kept _) ((hO none _).2 ⟨rfl, hne⟩)
    | trap => exact .trap (kept _) fun _ _ _ => trivial
    | call cl => obtain ⟨q, hq, hc, -⟩ := hp₀; exact absurd hc ((hR.single hq).1 _)
    | launch cl x => obtain ⟨q, hq, hc, -⟩ := hp₀; exact absurd hc ((hR.single hq).2 _ _)
    | seq p q =>
      simp only [Plan.size] at hb sz
      obtain ⟨O₁, hO₁⟩ := exact_exists R ((.seq q, 0) :: K)
      have h₁ : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R K (.run (.seq p q)))
          (AtPos R ((.seq q, 0) :: K) (.run p)) :=
        AtPos.step hR fun env pay k hk => ⟨_, rfl, ⟨rfl, fun _ h => (by cases h), hk⟩, rfl⟩
      have h₂ : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R ((.seq q, 0) :: K) (.run .skip))
          (AtPos R K (.run q)) := AtPos.step hR fun env pay k hk => by
        cases k with
        | nil => exact hk.elim
        | cons f k => obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf; exact ⟨_, rfl, hk, rfl⟩
      refine .seq (o₁ := []) (o₂ := []) (kept _) (.conseq h₁ (sz p (by omega) _ O₁ hO₁
        (fun n h => by have := hb n h; omega) ⟨_, _, h₁ _ _ hp₀⟩) (.refl _) fun _ h => h) (fun B hB => ?_)
        fun w B hB => Exact.passes hO₁ hO hB (AtPos.step hR fun env pay k hk => ?_)
      · obtain ⟨rfl, L, pt, hp⟩ := (hO₁ _ _).1 hB
        exact .conseq h₂ (sz q (by omega) K Out hO (fun n h => by have := hb n h; omega) ⟨_, _, h₂ _ _ hp⟩) (.refl _)
          fun _ h => h
      · cases k with
        | nil => exact hk.elim
        | cons f k => obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf; exact ⟨_, rfl, hk, rfl⟩
    | cond t p q =>
      simp only [Plan.size] at hb sz
      have step : ∀ L pt, AtPos R K (.run (.cond t p q)) L pt → ∃ b, testOf pt.env t = some b ∧
          AtPos R K (.run (if b then p else q)) L pt := by
        rintro L pt ⟨z, hz, hc, he, hp, hk, hL⟩
        obtain ⟨z', ht⟩ := run_tau hR hz hc (by simp) (by simp) (by simp)
        have hz' := hR.tau hz ht
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨env', pay', cur', k', h, rfl⟩⟩ := tauStep_iff.1 ht
        · rw [hc] at h; cases h
        · rw [hc] at h
          obtain ⟨b, hb, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          exact ⟨b, he ▸ hb, _, hz', rfl, he, hp, hk, hL⟩
      classical
      refine .cond (O := []) (o₁ := []) (o₂ := [])
        (side := fun b => if ∃ L pt, AtPos R K (.run (if b then p else q)) L pt then
          some (AtPos R K (.run (if b then p else q))) else none) (kept _) (fun _ L pt hp => ?_) (fun B hB => ?_) fun B hB => ?_
      · obtain ⟨b, hb, hp⟩ := step L pt hp
        exact ⟨b, _, hb, ite_eq_left ⟨_, _, hp⟩, hp⟩
      · simp only [ite_true] at hB
        split at hB
        · rename_i h; cases hB
          exact sz p (by omega) K Out hO (fun n h => by have := hb n h; omega) h
        · cases hB
      · simp only [Bool.false_eq_true, ite_false] at hB
        split at hB
        · rename_i h; cases hB
          exact sz q (by omega) K Out hO (fun n h => by have := hb n h; omega) h
        · cases hB
    | loop p =>
      simp only [Plan.size] at hb sz
      obtain ⟨O₁, hO₁⟩ := exact_exists R ((.loop p, 0) :: K)
      have h₁ : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R K (.run (.loop p)))
          (AtPos R ((.loop p, 0) :: K) (.run p)) :=
        AtPos.step hR fun env pay k hk => ⟨_, rfl, ⟨rfl, fun _ h => (by cases h), hk⟩, rfl⟩
      refine .conseq h₁ (.loop (AtPos.kept hR _ _) (sz p (by omega) _ O₁ hO₁
        (fun n h => by have := hb n h; omega) ⟨_, _, h₁ _ _ hp₀⟩) (fun B hB => ?_)
        fun w B hB => Exact.passes hO₁ hO hB (AtPos.step hR fun env pay k hk => ?_)) (.refl _) fun _ h => h
      · obtain ⟨rfl, -⟩ := (hO₁ _ _).1 hB
        refine AtPos.step hR fun env pay k hk => ?_
        cases k with
        | nil => exact hk.elim
        | cons f k =>
          have hk' := hk
          obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf; exact ⟨_, rfl, hk', rfl⟩
      · cases k with
        | nil => exact hk.elim
        | cons f k => obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf; exact ⟨_, rfl, hk, rfl⟩
    | block ℓ x p =>
      simp only [Plan.size] at hb sz
      obtain ⟨O₁, hO₁⟩ := exact_exists R ((.block ℓ x, 0) :: K)
      have h₁ : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R K (.run (.block ℓ x p)))
          (AtPos R ((.block ℓ x, 0) :: K) (.run p)) :=
        AtPos.step hR fun env pay k hk => ⟨_, rfl, ⟨rfl, fun _ h => (by cases h), hk⟩, rfl⟩
      refine .conseq h₁ (.block (AtPos.kept hR _ _) (sz p (by omega) _ O₁ hO₁
        (fun n h => by have := hb n h; omega) ⟨_, _, h₁ _ _ hp₀⟩) (fun B hB => ?_) (fun w B hw hB => ?_)
        fun w B hw hB => Exact.passes hO₁ hO hB (AtPos.step hR fun env pay k hk => ?_)) (.refl _) fun _ h => h
      · obtain ⟨rfl, L, pt, hp⟩ := (hO₁ _ _).1 hB
        have h₂ : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R ((.block ℓ x, 0) :: K) (.run .skip))
            (AtPos R K (.run .skip)) := AtPos.step hR fun env pay k hk => by
          cases k with
          | nil => exact hk.elim
          | cons f k => obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf; exact ⟨_, rfl, hk, rfl⟩
        exact ⟨_, (hO none _).2 ⟨rfl, _, _, h₂ _ _ hp⟩, kept _, h₂⟩
      · obtain ⟨rfl, L, pt, hp⟩ := (hO₁ _ _).1 hB
        have h₂ : ∀ L pt, AtPos R ((.block ℓ x, 0) :: K) (.leave w) L pt →
            AtPos R K (.run .skip) L ⟨bind pt.env x pt.pay, none, pt.st⟩ := by
          rintro L pt ⟨z, hz, hc, he, hp, hk, hL⟩
          obtain ⟨ph, env, pay, cur, k, nx⟩ := z
          simp only at hc hk he hp hL; subst hc
          cases k with
          | nil => exact hk.elim
          | cons f k =>
            obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf
            have := hR.tau hz (tauStep_iff.2 ⟨hR.user hz, .inr ⟨_, _, _, _, ite_eq_left hw, rfl⟩⟩)
            exact ⟨_, this, rfl, by rw [he, hp], rfl, hk, hL⟩
        exact ⟨_, (hO none _).2 ⟨rfl, _, _, h₂ _ _ hp⟩, kept _, h₂⟩
      · cases k with
        | nil => exact hk.elim
        | cons f k =>
          obtain ⟨hf, -, hk⟩ := hk; cases f <;> cases hf
          exact ⟨_, ite_eq_right hw, hk, rfl⟩
    | exit w o =>
      have key : ∀ L pt, AtPos R K (.run (.exit w o)) L pt → ∃ v, (∀ o', o = some o' → o'.eval pt.env = v ∧ v ≠ none) ∧
          (o = none → v = none) ∧ AtPos R K (.leave w) L ⟨pt.env, v, pt.st⟩ := by
        rintro L pt ⟨z, hz, hc, he, hp, hk, hL⟩
        obtain ⟨z', ht⟩ := run_tau hR hz hc (by simp) (by simp) (by simp)
        have hz' := hR.tau hz ht
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨env', pay', cur', k', h, rfl⟩⟩ := tauStep_iff.1 ht
        · rw [hc] at h; cases h
        · rw [hc] at h
          cases o with
          | none => cases h; exact ⟨none, (fun _ h => by cases h), fun _ => rfl, _, hz', rfl, he, rfl, hk, hL⟩
          | some o =>
            obtain ⟨v, hv, h⟩ := Option.map_eq_some_iff.1 h
            cases h
            exact ⟨some v, (fun _ h => by cases h; exact ⟨he ▸ hv, by simp⟩), (fun h => by cases h), _, hz', rfl, he, rfl,
              hk, hL⟩
      obtain ⟨v, -, -, hp⟩ := key _ _ hp₀
      exact .exit (kept _) (kept _) ((hO (some w) _).2 ⟨rfl, _, _, hp⟩) key
    | edge w p q =>
      simp only [Plan.size] at hb sz
      have h₁ : Implies (Dom.all (Θ := Θ) rely Duty) c (AtPos R K (.run (.edge w p q))) (AtPos R K (.run q)) :=
        AtPos.step hR fun env pay k hk => ⟨_, rfl, hk, rfl⟩
      exact .edge (kept _) (.conseq h₁ (sz q (by omega) K Out hO (fun n h => by have := hb n h; omega)
        ⟨_, _, h₁ _ _ hp₀⟩) (.refl _) fun _ h => h)
    | intro x o =>
      have key : ∀ L pt, AtPos R K (.run (.intro x o)) L pt → ∃ v L', o.eval pt.env = some v ∧
          onLayers (·.introduce x) L = some L' ∧ AtPos R K (.run .skip) L' ⟨bind pt.env (some x) (some v), pt.pay, pt.st⟩ := by
        rintro L pt ⟨z, hz, hc, he, hp, hk, hL⟩
        obtain ⟨z', ht⟩ := run_tau hR hz hc (by simp) (by simp) (by simp)
        have hz' := hR.tau hz ht
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨env', pay', cur', k', h, rfl⟩⟩ := tauStep_iff.1 ht
        · rw [hc] at h; cases h
        · rw [hc] at h
          obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨k₁, hk₁, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          have hl := layersOf_onLexical (·.introduce x) z.kont
          rw [hk₁] at hl
          have ha := onLayers_anon (f := (·.introduce x)) (Θ := Θ) (X := X) (fun _ => rfl) L
          rw [hL, ← onLayers_anon (f := (·.introduce x)) (fun _ => rfl), ← hl] at ha
          obtain ⟨L', hL', e⟩ := Option.map_eq_some_iff.1 ha
          exact ⟨v, L', he ▸ hv, hL', _, hz', rfl, by rw [he], hp,
            situated_onLexical (f := (·.introduce x)) (fun _ => rfl) hk hk₁ (fun _ _ _ h => h), e⟩
      obtain ⟨v, L', -, -, hp⟩ := key _ _ hp₀
      exact .intro (kept _) (kept _) ((hO none _).2 ⟨rfl, _, _, hp⟩) fun _ => key
    | register a p =>
      simp only [Plan.size] at hb sz
      have key : ∀ L pt, AtPos R K (.run (.register a p)) L pt → ∃ vs L', capture pt.env a.prep = some vs ∧
          onLayers (·.enroll ⟨a, vs, p⟩) L = some L' ∧ AtPos R K (.run .skip) L' pt := by
        rintro L pt ⟨z, hz, hc, he, hp, hk, hL⟩
        obtain ⟨z', ht⟩ := run_tau hR hz hc (by simp) (by simp) (by simp)
        have hz' := hR.tau hz ht
        obtain ⟨-, ⟨_, _, h, -⟩ | ⟨env', pay', cur', k', h, rfl⟩⟩ := tauStep_iff.1 ht
        · rw [hc] at h; cases h
        · rw [hc] at h
          obtain ⟨vs, hv, h⟩ := Option.bind_eq_some_iff.1 h
          obtain ⟨k₁, hk₁, h⟩ := Option.map_eq_some_iff.1 h
          cases h
          have hl := layersOf_onLexical (·.enroll ⟨a, vs, p⟩) z.kont
          rw [hk₁] at hl
          have ha := onLayers_anon (f := (·.enroll ⟨a, vs, p⟩)) (fun _ => rfl) L
          rw [hL, ← onLayers_anon (f := (·.enroll ⟨a, vs, p⟩)) (fun _ => rfl), ← hl] at ha
          obtain ⟨L', hL', e⟩ := Option.map_eq_some_iff.1 ha
          refine ⟨vs, L', he ▸ hv, hL', _, hz', rfl, he, hp,
            situated_onLexical (f := (·.enroll ⟨a, vs, p⟩)) (fun _ => rfl) hk hk₁ (fun n hn A h b hb' => ?_), e⟩
          rcases List.mem_cons.1 hb' with rfl | hb'
          · have := hb n hn; show p.size < n; omega
          · exact h b hb'
      obtain ⟨v, L', -, -, hp⟩ := key _ _ hp₀
      exact .register (kept _) (kept _) ((hO none _).2 ⟨rfl, _, _, hp⟩) fun _ => key
    | scope d p =>
      simp only [Plan.size] at hb sz
      obtain ⟨O₁, hO₁⟩ := exact_exists R ((.scope ⟨0, d, none, [], []⟩, p.size) :: K)
      have enter : Enters (Dom.all (Θ := Θ) rely Duty) m c d (AtPos R K (.run (.scope d p)))
          (AtPos R ((.scope ⟨0, d, none, [], []⟩, p.size) :: K) (.run p)) := by
        refine ⟨fun _ _ => ⟨[], fun _ _ _ => trivial⟩, ?_⟩
        rintro L pt ⟨z, hz, hc, he, hp, hk, hL⟩
        have hu := hR.user hz
        have hz₁ := hR.tau hz (tauStep_iff.2 ⟨hu, .inl ⟨d, p, hc, rfl⟩⟩)
        cases hd : d.unit with
        | none =>
          intro i
          have hz₂ := hR.tau hz₁ (tauStep_iff.2 ⟨hu, .inr ⟨_, _, _, _, by simp only [tauCur, hd]; rfl, rfl⟩⟩)
          refine ⟨_, hz₂, rfl, he, hp, ⟨rfl, fun A h a ha => ?_, hk⟩, ?_⟩
          · cases h; cases ha
          · simp only [List.map_cons, layersOf, layersAt, Layer.anon, hL]
        | some u =>
          have hr : ∃ r, u.request z.env = some r ∧ Legal c r pt.st ∧ ¬ Fails c r pt.st ∧
              request P { z with cur := .opening ⟨z.next, d, none, [], []⟩ p, next := z.next + 1 } =
                some (.core r) := by
            obtain ⟨ph, env, pay, cur, k, nx⟩ := z
            rcases hR.moves hz₁ (AtPos.not_done rfl (by simp)) with h | ⟨z', h⟩ | ⟨r, h, hl, hf⟩
            · cases h
            · obtain ⟨-, ⟨_, _, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 h
              · cases h
              · simp [tauCur, hd] at h
            · have h' := h
              cases ph <;> first
                | exact hu.elim
                | (simp only [request, hd, Option.bind_some, Option.map_eq_some_iff, Req.core.injEq,
                    exists_eq_right] at h
                   exact ⟨r, h, hl, hf, h'⟩)
          obtain ⟨r, hr, hl, hf, hreq⟩ := hr
          refine ⟨r, he ▸ hr, hl, hf, fun o w st' ha hs i env a hcr => ?_⟩
          have hz₂ := hR.op hz₁ (AtPos.not_done rfl (by simp)) hreq ha hs
          have hcr' : (⟨z.next, d, none, [], []⟩ : Activation Θ X).created z.env w.2 = some (env, a) := by
            rw [he]; exact hcr
          have hres : resumeDone P { z with cur := .opening ⟨z.next, d, none, [], []⟩ p, next := z.next + 1 } w.1 w.2 =
              { z with env := env, cur := .run p, kont := .scope ⟨z.next, d, some a, [], []⟩ :: z.kont,
                       next := z.next + 1 } := by
            obtain ⟨ph, env₀, pay, cur, k, nx⟩ := z
            cases ph <;> first
              | exact hu.elim
              | (simp only [resumeDone]; simp only at hcr'; rw [hcr'])
          rw [hres] at hz₂
          rw [extend_anon _ hL]
          refine ⟨_, hz₂, rfl, rfl, hp, ⟨rfl, fun A h a ha => ?_, hk⟩, ?_⟩
          · cases h; cases ha
          · simp only [List.map_cons, layersOf, layersAt, Layer.anon, hL]
      have ne : ∃ L pt, AtPos R ((.scope ⟨0, d, none, [], []⟩, p.size) :: K) (.run p) L pt := by
        have := enter.2 _ _ hp₀
        cases hd : d.unit with
        | none => rw [hd] at this; exact ⟨_, _, this 0⟩
        | some u =>
          rw [hd] at this
          obtain ⟨r, hr, hl, hf, h⟩ := this
          obtain ⟨pr, ow, rfl, hcr⟩ := Activation.created_eq (A := (⟨0, d, none, [], []⟩ : Activation Θ X)) (S := pt₀.st.S)
            (o := .none) hd hr
          obtain ⟨w, st', hs⟩ := succ_of (c := c) (st := pt₀.st) (by exact rfl) hl trivial hf
          have hw : w = result pt₀.st.S (.alloc pr ow u.shape) .none := hs.2.2.2.2.2
          exact ⟨_, _, h _ _ _ ⟨rfl, trivial⟩ hs 0 _ _ (by rw [hw]; exact hcr)⟩
      have close : ∀ w F, O₁ w = some F → Shutting (Dom.all (Θ := Θ) rely Duty) c d w F (AtClose R K w d) := by
        rintro w F hF L A pt hd hp
        obtain ⟨rfl, -⟩ := (hO₁ _ _).1 hF
        obtain ⟨z, hz, hc, he, hp, hk, hL⟩ := hp
        obtain ⟨ph, env, pay, cur, k, nx⟩ := z
        simp only at hc hk he hp hL; subst hc
        cases k with
        | nil => exact hk.elim
        | cons f k =>
          obtain ⟨hf, -, hk⟩ := hk
          cases f with
          | scope A₀ =>
            simp only [layersOf, layersAt, List.map_cons, List.cons.injEq] at hL
            obtain ⟨h₁, h₂, h₃, h₄⟩ := anon_opened hL.1
            have hag : A.agenda w = A₀.agenda w := by simp only [Activation.agenda, h₁, h₂, h₄]
            have := hR.tau hz (tauStep_iff.2 ⟨hR.user hz, .inr ⟨env, pay, .close w A₀ (A₀.agenda w), k, by
              cases w <;> rfl, rfl⟩⟩)
            exact ⟨_, A₀, _, this, rfl, he, hp, h₁ ▸ hd, by rw [hag], hk, by
              simp only [List.map_cons, hL.2, Layer.anon, h₁, h₂, h₃, h₄, hag]⟩
          | _ => cases hf
      have small : ∀ w F, O₁ w = some F → ∀ T, Remains (Dom.all (Θ := Θ) rely Duty) c d w F T →
          (∀ a : Action Θ X, .act a ∈ T → a.body.size < p.size) ∧ ∃ L pt, AtClose R K w d T L pt := by
        rintro w F hF T ⟨L, A, pt, hd, hp, rfl⟩
        refine ⟨?_, _, _, close w F hF L A pt hd hp⟩
        obtain ⟨rfl, -⟩ := (hO₁ _ _).1 hF
        obtain ⟨z, hz, hc, he, hp, hk, hL⟩ := hp
        cases hkz : z.kont with
        | nil => rw [hkz] at hk; exact hk.elim
        | cons f k =>
          rw [hkz] at hk hL
          obtain ⟨hf, ha, -⟩ := hk
          cases f with
          | scope A₀ =>
            simp only [layersOf, layersAt, List.map_cons, List.cons.injEq] at hL
            obtain ⟨-, -, -, h₄⟩ := anon_opened hL.1
            intro a hm
            obtain ⟨t, hm, ht⟩ := List.mem_map.1 hm
            cases t with
            | fin e => cases ht
            | act b =>
              have hb : b ∈ A.acts := by
                simp only [Activation.agenda, ScopeDecl.toClose, List.mem_append, List.mem_flatMap, List.mem_map] at hm
                rcases hm with ((⟨_, _, h⟩ | ⟨b', hb', h | ⟨_, _, h⟩⟩) | ⟨_, _, h⟩) | h
                · cases h
                · split at h
                  · rw [List.mem_singleton] at h; cases h; exact hb'
                  · cases h
                · cases h
                · cases h
                · split at h
                  · obtain ⟨_, _, h⟩ := List.mem_map.1 h; cases h
                  · cases h
              have : b.static = a := by simpa [Todo.static] using ht
              rw [← this]
              exact ha A₀ rfl b (h₄ ▸ hb)
          | _ => cases hf
      refine .scope (O := []) (o₁ := []) (o₂ := []) (G := fun w => AtClose R K w d) (kept _) (fun _ => enter)
        (sz p (by omega) _ O₁ hO₁ (fun n h => ?_) ne) close fun w F T hF hT => ?_
      · simp only [lexBound] at h
        split at h
        · have := hb n h; omega
        · cases h; exact Nat.le_refl _
      · obtain ⟨h₁, h₂⟩ := small w F hF T hT
        refine derived_close hR hO w d T (fun a ha => sz _ ?_) h₂
        have := h₁ a ha
        have := Plan.size_atEdge w a.body
        simp only [Plan.size]; omega

/-- A relation kept by the steps of a control and without a bad head demand gives a derivation of its plan, with no
obligation left (B1.7, B3.6): the fact at each position is the set of the points of the relation there. No transfer
leaves the plan. -/
theorem derive_complete (hR : SafeRel P m c rely R) (E : Ext Θ X)
    (Duty : Nat → X → List LVal → Shared → Out Θ X → Prop) (p : Plan Θ X)
    (h₀ : ∃ q st, R q st ∧ q.cur = .run p ∧ q.kont = []) :
    ∃ Out : Outs (Dom.all (Θ := Θ) rely Duty), Derives (Dom.all rely Duty) E m c (AtPos R [] (.run p)) (.run p) Out [] ∧
      (∀ w, Out (some w) = none) ∧ ∀ B, Out none = some B → B = AtPos R [] (.run .skip) := by
  obtain ⟨Out, hO⟩ := exact_exists R ([] : List (Kont Θ X × Nat))
  obtain ⟨q, st, hq, hc, hk⟩ := h₀
  refine ⟨Out, derived_all hR (p.size + 1) p (Nat.lt_succ_self _) [] Out hO (fun n h => by cases h)
    ⟨[], ⟨q.env, q.pay, st⟩, q, hq, hc, rfl, rfl, by rw [hk]; trivial, by rw [hk]; rfl⟩, fun w => ?_,
    fun B hB => ((hO none B).1 hB).1⟩
  cases hw : Out (some w) with
  | none => rfl
  | some B =>
    obtain ⟨rfl, L, pt, z, hz, hc, -, -, hk, -⟩ := (hO _ _).1 hw
    have hu := hR.user hz
    obtain ⟨ph, env, pay, cur, k, nx⟩ := z
    simp only [afterClose] at hc hk; subst hc
    cases k with
    | cons f k => exact hk.elim
    | nil =>
      rcases hR.moves hz (AtPos.not_done rfl (by simp)) with h | ⟨q', h⟩ | ⟨r, h, -⟩
      · cases h
      · obtain ⟨-, ⟨d, p, h, -⟩ | ⟨_, _, _, _, h, -⟩⟩ := tauStep_iff.1 h
        · cases h
        · simp [tauCur] at h
      · cases ph <;> first | exact hu.elim | cases h

/-- The acceptance of a program without status from such a relation (B1.7), with the contract of its declarations and the facts of
its boot. -/
theorem SafeAccepted.of_rel {P : Program Θ X} (hst : P.status = none) (hs : P.Sited) (hR : SafeRel P m 0 rely R) (E : Ext Θ X)
    (Duty : Nat → X → List LVal → Shared → Out Θ X → Prop) (hP : InitContract P)
    (h₀ : ∃ q st, R q st ∧ q.cur = .run P.entry ∧ q.kont = [])
    {B : Nat → List (Layer Θ X) → Point → Prop}
    (hB : BootOK ((Dom.all (Θ := Θ) rely Duty).at []) P B (AtPos R [] (.run P.entry)) (AtPos R [] (.run .skip))) :
    SafeAccepted (Dom.all rely Duty) E m P := by
  obtain ⟨Out, h₁, h₂, h₃⟩ := derive_complete hR E Duty P.entry h₀
  exact ⟨hP, hs, nofun, nofun, ⟨B, _, _, Out, [], hB, h₁, h₃, h₂, settled_nil _⟩, by rw [hst]; exact nofun, by unfold Program.Channeled; rw [hst]; exact nofun⟩

end

end Ern.ControlFlow
