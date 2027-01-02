import Ern.ControlFlow.Verdict

/-!
# The represented states of a designated plan, with their bindings (TS-033, TS-055)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-033 ("consider every represented state at i") and TS-055. The guarantees of the declarations are about the states that a plan represents. They are not a parameter: they are those of the inherited judgment (S3 B3.6.1, B3.6.5; `ControlFlow.Carried`, `ControlFlow.Track`).

* `StateOf`: a state that the plan represents, with some control;
* `PointAt`: a state that the plan represents at its position `i`, **with the bindings of the names there**. A name of the frame has its own place, and another binding is no represented state;
* `point_reached`, `state_reached`: **every configuration that the program of the plan reaches in the code of the plan is among them**, from an accepted verdict. Before the plan there is the fixed prefix of the entry, and after it nothing is evaluated. So the notion is not too narrow, and the guarantees are about each execution;
* `always_of`: a query that the computed solution guarantees at each node is true of each represented state.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable {Θ : Contracts} (Γ : Decls) (G : Rules) (d : Plan Θ Empty)

/-- The plan represents the state: some control of the plan is there, at a node whose least solution represents both (S3 B3.6.1). -/
def StateOf (st : Shared) : Prop := ∃ q, Carried Γ G d q st

/-- **The plan represents the state at its position `i` with the bindings `env`** (TS-033): a control that evaluates the part of the plan at this position, with these bindings of its names, is represented together with the state. -/
def PointAt (i : Nat) (env : Env) (st : Shared) : Prop := ∃ q n, Carried Γ G d q st ∧ At d n q ∧ n.cur = .run i ∧ q.env = env

variable {Γ G d}

theorem PointAt.state {i : Nat} {env : Env} {st : Shared} (h : PointAt Γ G d i env st) : StateOf Γ G d st := h.elim fun q ⟨_, hc, _⟩ => ⟨q, hc⟩

theorem StateOf.content {st : Shared} (h : StateOf Γ G d st) : ContentInv Θ st := by
  obtain ⟨_, hc⟩ := h
  obtain ⟨_, _, _, _, _, _, hT⟩ := hc.here
  exact hT.rep.inv

/-- **What the solution guarantees at each node is true of each represented state** (S3 B3.6.2, B3.6.5), from one computation of the solution. -/
theorem always_of {Y : FSys Node} {m : Nat} {φ : Node → Query} (h : ((Y.solve m).any fun r => r.1.all fun v => (r.2.at (r.1.idxOf v)).all fun S => !(φ v).chk S false) = true) {v : Node} {t : Atom → Bool} (hv : Y.Reached v) (ht : (Y.Flows v).Has t) : (φ v).True t := by
  cases hs : Y.solve m with
  | none => rw [hs] at h; cases h
  | some r =>
    obtain ⟨R, T⟩ := r
    obtain ⟨hR, hT⟩ := FSys.solve_iff hs
    obtain ⟨S, hS, hf⟩ := hT v hv
    rw [hs] at h
    have h := List.all_eq_true.1 (show (R.all fun v => (T.at (R.idxOf v)).all fun S => !(φ v).chk S false) = true from h) v ((hR v).2 hv)
    rw [hS] at h
    have h : (φ v).chk S false = false := by simpa using h
    refine Query.must_holds ht true fun hm => ?_
    rw [Query.chk_iff.2 (Query.may_mono (fun f b => (hf f b).2) hm)] at h
    cases h

end

/-! ## Every reached configuration is represented -/

section
variable {Θ : Contracts} {Γ : Decls} {G : Rules} {b d : Plan Θ Empty} {R : Reserve} {s : LocalShape} {env : Env} {a v cap n : Nat} {nm : List (NKey × Nat × Nat)}

/-- A configuration of the program is one of the four before the plan, or it is reached from the start of the plan: the fixed prefix opens the frame and initializes the provider. -/
theorem framed_started {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framed s env a R.prov v d).init) h (.running σ)) :
    σ = (framed s env a R.prov v d).init ∨ σ = lone ⟨.entry, env, none, .run (framed s env a R.prov v d).entry, [], 0⟩ (framed₁ Θ s) ∨
      σ = lone ⟨.entry, env, none, .run (.op (.write (.lit (.desig a R.prov)) (.lit (.data [v]))) none .skip .skip), [.seq d], 0⟩ (framed₁ Θ s) ∨ σ = lone ⟨.entry, env, none, .run .skip, [.seq d], 0⟩ (framed₂ Θ s a R.prov v) ∨
      ∃ h, Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framedStart s env a R.prov v d)) h (.running σ) := by
  have key := Run.invariant (Step := Step (framed s env a R.prov v d) (.empty Θ) .typed) (Inv := fun σ => σ = (framed s env a R.prov v d).init ∨ σ = lone ⟨.entry, env, none, .run (framed s env a R.prov v d).entry, [], 0⟩ (framed₁ Θ s) ∨
      σ = lone ⟨.entry, env, none, .run (.op (.write (.lit (.desig a R.prov)) (.lit (.data [v]))) none .skip .skip), [.seq d], 0⟩ (framed₁ Θ s) ∨ σ = lone ⟨.entry, env, none, .run .skip, [.seq d], 0⟩ (framed₂ Θ s a R.prov v) ∨
      ∃ h, Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framedStart s env a R.prov v d)) h (.running σ)) ?_ hr ?_
  · exact key.2 σ (.inl rfl)
  · rintro σ a' σ' hI (hs | hs)
    · rcases hI with rfl | rfl | rfl | rfl | ⟨h, hr⟩
      · rcases lone_step (q := bootCtl) (by nofun) (fun _ h => by cases h; trivial) hs with ⟨_, ht, -⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht
        · cases hr
          obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
          cases (show o = .none from hs.1)
          exact .inr (.inl rfl)
      · rcases lone_step (by nofun) (fun _ h => by cases h <;> trivial) hs with ⟨_, ht, rfl⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht; exact .inr (.inr (.inl rfl))
        · cases hr
      · rcases lone_step (by nofun) (fun _ h => by cases h <;> trivial) hs with ⟨_, ht, rfl⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht
        · cases hr
          obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
          cases (show o = .none from hs.1)
          exact .inr (.inr (.inr (.inl rfl)))
      · rcases lone_step (by nofun) (fun _ h => by cases h <;> trivial) hs with ⟨_, ht, rfl⟩ | ⟨r, o, w, st', hr, hs, rfl⟩
        · cases ht; exact .inr (.inr (.inr (.inr ⟨[], .nil _⟩)))
        · cases hr
      · exact .inr (.inr (.inr (.inr ⟨_, hr.append (.cons hs (.nil _))⟩)))
    · cases hs <;> exact hI
  · rintro σ (hs | hs) <;> cases hs
    exact .inl rfl

theorem lone_own {q q' : Ctl Θ Empty} {st : Shared} (h : (lone q st).Q 0 = some q') : q' = q := by
  simp only [lone, ite_true, Option.some.injEq] at h; exact h.symm

/-- A control of the prefix is at no position of the plan. -/
theorem prefix_apart {q : Ctl Θ Empty} {m : Node} {i : Nat} (hm : At d m q) (hi : m.cur = .run i) (hq : q.cur = .run .skip ∨ (q.cur = .run (framed s env a R.prov v d).entry ∧ q.kont = []) ∨ q.kont = [.seq d]) : False := by
  obtain ⟨hc, hk⟩ := hm
  rw [hi] at hc
  rcases hq with h | ⟨h, h'⟩ | h
  · rw [h] at hc
    cases hc with
    | run hc =>
      rcases hc with ⟨e, -⟩ | ⟨j, p₀, -, -, hne, hr, e⟩
      · cases e
      · exact hne (Plan.placed_inv hr e)
  · rw [h] at hc; rw [h'] at hk
    cases hc with
    | run hc =>
      rcases hc with ⟨e, -⟩ | ⟨j, p₀, -, hs, -, hr, e⟩
      · cases e
      · obtain ⟨a₀, b₀, rfl, -, e⟩ := Plan.placed_inv hr e
        generalize m.kont = k at hk e
        cases hk
        have e : d = b₀ := e
        have := Plan.sub_size hs
        rw [← e] at this
        simp only [Plan.skel, Skel.size] at this; omega
  · rw [h] at hk
    generalize m.kont = k at hk
    generalize hl : ([.seq d] : List (Kont Θ Empty)) = l at hk
    cases hk with
    | @seq j p q' k K hs hk =>
      cases hl
      cases hk
      have := Plan.sub_size hs
      simp only [Plan.skel, Skel.size, wayOf, Plan.placed] at this; omega
    | _ => cases hl

variable (hv : judge Γ G n b = some (.ok [])) (hd : designate Γ n b = some (.ok d)) (hf : b.Formed [] false) (ht : b.Tidy R) (hp : b.peak ≤ cap) (hc : Contracted Γ G d R s env a v nm cap)
include hv hd hf ht hp hc

/-- **Every configuration that the program of an accepted plan reaches at the position `i` is represented there, with its bindings** (TS-033; S3 B3.6.5). The control is in the user code: at the start and after its return, it evaluates no position. -/
theorem point_reached {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framed s env a R.prov v d).init) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) {m : Node} {i : Nat}
    (hu : q.phase.User) (hm : At d m q) (hi : m.cur = .run i) : PointAt Γ (G.on Γ d) d i q.env σ.st := by
  obtain ⟨hj, hb, h₀⟩ := hc.premises hv hd hf ht hp
  have apart := prefix_apart (s := s) (env := env) (a := a) (v := v) (R := R) hm hi
  rcases framed_started hr with rfl | rfl | rfl | rfl | ⟨h, hr⟩
  · obtain rfl := lone_own (q := bootCtl) hq; exact hu.elim
  · obtain rfl := lone_own hq; exact (apart (.inr (.inl ⟨rfl, rfl⟩))).elim
  · obtain rfl := lone_own hq; exact (apart (.inr (.inr rfl))).elim
  · obtain rfl := lone_own hq; exact (apart (.inl rfl)).elim
  · obtain ⟨-, q', hq', h'⟩ := carried_run hj hb h₀ hr
    rw [hq] at hq'; cases hq'
    exact ⟨q, m, h'.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu), hm, hi, rfl⟩

/-- **Every state where the program of an accepted plan asks for an O3 or an O12 is represented**, those of the ends that close a scope included (TS-037, TS-038). -/
theorem state_reached {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framed s env a R.prov v d).init) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) {r : Demand Θ}
    (hreq : request (framed s env a R.prov v d) q = some (.core r)) (hk : (∃ x, r = .release x) ∨ ∃ p, r = .endV p) : StateOf Γ (G.on Γ d) d σ.st := by
  obtain ⟨hj, hb, h₀⟩ := hc.premises hv hd hf ht hp
  have no : ∀ {r' : Demand Θ}, request (framed s env a R.prov v d) q = some (.core r') → (∀ x, r' ≠ .release x) → (∀ p, r' ≠ .endV p) → False := fun h h₁ h₂ => by
    rw [hreq] at h; cases h
    rcases hk with ⟨x, rfl⟩ | ⟨p, rfl⟩
    · exact h₁ x rfl
    · exact h₂ p rfl
  rcases framed_started hr with rfl | rfl | rfl | rfl | ⟨h, hr⟩
  · obtain rfl := lone_own (q := bootCtl) hq; exact (no (r' := .bootEnter [] s) rfl nofun nofun).elim
  · obtain rfl := lone_own hq; cases hreq
  · obtain rfl := lone_own hq; exact (no (r' := .write a R.prov [v]) rfl nofun nofun).elim
  · obtain rfl := lone_own hq; cases hreq
  · obtain ⟨-, q', hq', h' | h' | h'⟩ := carried_run hj hb h₀ hr <;> rw [hq] at hq' <;> cases hq'
    · exact ⟨q, h'⟩
    all_goals
      obtain ⟨ph, env, pay, cur, K, nx⟩ := q
      cases h'; cases hreq

/-- An operation that the program asks for is that of some position of the plan, and its state is represented there. The prefix alone is apart. -/
theorem operation_reached {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step (framed s env a R.prov v d) (.empty Θ) .typed) (.running (framed s env a R.prov v d).init) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User)
    {o : Head Θ Empty} {x : Option Nat} {p p' : Plan Θ Empty} (ho : q.cur = .run (.op o x p p')) (hne : request (framed s env a R.prov v d) q ≠ some (.core (.write a R.prov [v]))) : ∃ i, PointAt Γ (G.on Γ d) d i q.env σ.st ∧ d.headAt i = some o := by
  obtain ⟨hj, hb, h₀⟩ := hc.premises hv hd hf ht hp
  rcases framed_started hr with rfl | rfl | rfl | rfl | ⟨h, hr⟩
  · obtain rfl := lone_own (q := bootCtl) hq; exact hu.elim
  · obtain rfl := lone_own hq; cases ho
  · obtain rfl := lone_own hq; exact absurd rfl hne
  · obtain rfl := lone_own hq; cases ho
  · obtain ⟨-, q', hq', h'⟩ := carried_run hj hb h₀ hr
    rw [hq] at hq'; cases hq'
    have hC := h'.resolve_right (by rintro (h | h) <;> rw [h] at hu <;> exact hu)
    obtain ⟨m, _, _, _, hm, hf', hT⟩ := hC.here
    have hat := hT.at_.1
    rw [ho] at hat
    generalize hs : m.cur = cur at hat
    cases hat with
    | run hrun =>
      obtain ⟨i, p₀, e, hsub, -, hres, hpl⟩ := hrun.run nofun
      obtain ⟨a₀, b₀, rfl, -, -⟩ := Plan.placed_inv hres hpl
      exact ⟨i, ⟨q, m, hC, hT.at_, hs.trans e, rfl⟩, by unfold Plan.headAt; rw [hsub]⟩

end

end Ern.TypeSystem
