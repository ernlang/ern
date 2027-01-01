import Ern.Corpus.ControlFlowIntact

/-!
# Control flow corpus: the returns of a channel of any shape, and their formation (test module)

* `giving`: the return of a constructor, whose requests establish the parts of its payload, then its code; the other leaves have given contents;
* `gives_formed`, `apart_rends`: the formation of such a return and of the plans that designate nothing in the place of the result, by a computation on their data (B4.6.1; B5.1.1–3; B5.2.2).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable (T : ResultSlot Θf) (h : Channel) (s : UnitShape)

/-- The return of the alternative `x` by the edge `e` (B5.1.3): the requests `pay` of its payload, the code of the alternative, and the contents `fill` of the leaves that remain. -/
def giving (x : Alternative) (pay : List (Head Θf Empty × Option Nat)) (fill : List (Nat × List Nat)) (e : Nat) : Returning Θf Empty :=
  { payload := pay ++ [(.write (T.out h.disc) (.lit (.data [h.code x])), none)], fill := fill, select := .known x e }

/-- The data of `giving` are formed (B5.1.1–3; B5.2.2). -/
def Gives (x : Alternative) (pay : List (Head Θf Empty × Option Nat)) (fill : List (Nat × List Nat)) : Prop :=
  (∀ a ∈ pay, Returning.Places T s a.1 ∧ a.2 ≠ some T.name) ∧ (∀ e ∈ fill, s.leaf e.1 = true) ∧
    (((giving T h x pay fill 0).asks T).flatMap fun a => Returning.covers T s a.1).Nodup ∧
    (∀ l < s.length, s.leaf l = true → l ∈ ((giving T h x pay fill 0).asks T).flatMap fun a => Returning.covers T s a.1) ∧
    ∀ k ∈ h.parts x, ∀ l ∈ s.leavesOf k, l ∈ (giving T h x pay fill 0).payload.flatMap fun a => Returning.covers T s a.1

instance (x : Alternative) (pay : List (Head Θf Empty × Option Nat)) (fill : List (Nat × List Nat)) : Decidable (Gives T h s x pay fill) := by unfold Gives; infer_instance

variable {T h s} {x : Alternative} {pay : List (Head Θf Empty × Option Nat)} {fill : List (Nat × List Nat)} {e : Nat}

theorem gives_formed (hg : Gives T h s x pay fill) : (giving T h x pay fill e).Formed T h s := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hg
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) h₂ h₃ h₄ ⟨List.mem_append_right _ (.head _), h₅⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact ⟨(h₁ a ha).1, fun y => y.elim, (h₁ a ha).2⟩
  · cases List.mem_singleton.1 ha; exact ⟨fun _ _ => nofun, nofun, nofun⟩

theorem gives_rends {A : Option Way → Prop} (hg : Gives T h s x pay fill) : Rends T h s A ((giving T h x pay fill e).plan T h) := .ret (gives_formed hg) fun _ h => (nomatch h)

theorem giving_sited {S : Nat → Option Sig} : Sited S ((giving T h x pay fill e).plan T h) := .scope (.seq .skip (line_sited (p := .exit _ _) .exit))

variable (T s) in
/-- The plan designates no element of the place of the result, and no transfer leaves it. -/
def apart : Plan Θf Empty → Bool
  | .skip | .trap | .intro _ _ | .call _ | .register _ _ => true
  | .op h _ p q => h.opds.all (fun o => (List.range s.length).all fun k => decide (o ≠ T.out k)) && apart p && apart q
  | .seq p q | .cond _ p q => apart p && apart q
  | .edge _ _ q => apart q
  | .scope _ p => apart p
  | _ => false

theorem apart_rends : ∀ {p : Plan Θf Empty} {A : Option Way → Prop}, apart T s p = true → A none → Rends T h s A p
  | .skip, _, _, h => .skip h
  | .trap, _, _, _ => .trap
  | .intro _ _, _, _, h => .intro h
  | .call _, _, _, h => .call h
  | .register _ _, _, _, h => .register h
  | .op hd _ p q, _, hp, h => by
    simp only [apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
    exact .op (fun o ho k hk => hp.1.1 o ho k (List.mem_range.2 hk)) (fun y => y.elim) h (apart_rends hp.1.2 h) (apart_rends hp.2 h)
  | .seq p q, _, hp, h => by simp only [apart, Bool.and_eq_true] at hp; exact .seq (apart_rends hp.1 trivial) (apart_rends hp.2 h)
  | .cond _ p q, _, hp, h => by simp only [apart, Bool.and_eq_true] at hp; exact .cond (apart_rends hp.1 h) (apart_rends hp.2 h)
  | .edge _ _ q, _, hp, h => .edge (apart_rends (p := q) hp h)
  | .scope _ p, _, hp, h => .scope (apart_rends (p := p) hp h)

/-- Plans that designate nothing there, then a plan that returns. -/
theorem chained_rends {A : Option Way → Prop} : ∀ {l : List (Plan Θf Empty)} {p : Plan Θf Empty}, (∀ q ∈ l, apart T s q = true) → Rends T h s A p → Rends T h s A (chained (l ++ [p]))
  | [], _, _, hp => hp
  | [q], _, hl, hp => .seq (apart_rends (hl q (.head _)) trivial) hp
  | q :: r :: l, _, hl, hp => .seq (apart_rends (hl q (.head _)) trivial) (chained_rends (l := r :: l) (fun x hx => hl x (.tail _ hx)) hp)

/-- The stages of a protocol, then what follows them. -/
theorem staging_rends {A : Option Way → Prop} {C : Plan Θf Empty} (hC : Rends T h s A C) : ∀ {l : List (SiteStage Θf Empty)}, (∀ t ∈ l, Rends T h s (outcome True A) t.plan) → Rends T h s A (staging l C)
  | [], _ => hC
  | t :: _, hl => .seq (hl t (.head _)) (staging_rends hC fun x hx => hl x (.tail _ hx))

/-- The evaluation of a value that a match consumes has the formation of its evaluation and of its branches. -/
theorem scrutinee_sited {S : Nat → Option Sig} {u : Scrutinee Θf Empty} {p q : Plan Θf Empty} (he : Sited S u.eval) (hp : Sited S p) (hq : Sited S q) : Sited S (u.plan p q) :=
  .scope (.seq he (.seq (.op .skip .skip) (.seq (.op .skip .skip) (.cond hp hq))))

end

/-! ## The executions in parts -/

open Ern.Corpus.ControlFlow.Paths in
/-- An execution of the machine `m` from the start of `P`, whose operations are `l`, leads to `σ`. -/
def Traced (P : Program Θf Empty) (m : Mach) (l : List Event) (σ : Config (Ctl Θf Empty)) : Prop := ∃ h, Ern.ControlFlow.Run (Step P (Ext.empty _) m) (.running P.init) h (.running σ) ∧ eventsOf h = l

/-- The configuration after `n` transitions of context 0. -/
def stepped (P : Program Θf Empty) (n : Nat) (σ : Config (Ctl Θf Empty)) : Config (Ctl Θf Empty) := after P σ (Paths.schedule P n [] σ)

/-- The same given to the continuation `k`, each state being evaluated before the next one: nothing is checked on the way. -/
def leap {β : Type} (P : Program Θf Empty) : Nat → Config (Ctl Θf Empty) → (Config (Ctl Θf Empty) → β) → β
  | 0, σ, k => k σ
  | n + 1, σ, k => force (advance P 0 (Paths.foresee P σ []).1 σ).2.st fun st => leap P n ⟨(advance P 0 (Paths.foresee P σ []).1 σ).2.Q, st⟩ k

section
variable {P : Program Θf Empty} {m : Mach} {l l' : List Paths.Event} {σ : Config (Ctl Θf Empty)}

theorem stepped_succ {n : Nat} : stepped P (n + 1) σ = stepped P n (advance P 0 (Paths.foresee P σ []).1 σ).2 := by
  have h : (Paths.foresee P σ []).2 = [] := by unfold Paths.foresee; split <;> first | rfl | (split <;> rfl)
  show after P σ ((0, _) :: Paths.schedule P n (Paths.foresee P σ []).2 _) = _
  rw [h]; rfl

theorem stepped_add {b : Nat} : ∀ {a : Nat} {σ : Config (Ctl Θf Empty)}, stepped P b (stepped P a σ) = stepped P (a + b) σ
  | 0, σ => by rw [Nat.zero_add]; rfl
  | a + 1, σ => by rw [show a + 1 + b = (a + b) + 1 by omega, stepped_succ, stepped_succ]; exact stepped_add

theorem leap_eq {β : Type} {k : Config (Ctl Θf Empty) → β} : ∀ {n : Nat} {σ : Config (Ctl Θf Empty)}, leap P n σ k = k (stepped P n σ)
  | 0, _ => rfl
  | n + 1, σ => by
    unfold leap
    rw [Force.eq, stepped_succ]
    exact leap_eq (n := n)

theorem Traced.start : Traced P m [] (stepped P 0 P.init) := ⟨[], .nil _, rfl⟩

/-- The next `n` transitions, with their operations: the first `N` ones are not checked again. -/
theorem Traced.next {N : Nat} (h : Traced P m l (stepped P N P.init)) (n : Nat) (hw : leap P N P.init (fun σ => (Paths.walk P .typed n [] σ []).map (·.1.reverse)) = some l') : Traced P m (l ++ l') (stepped P (N + n) P.init) := by
  rw [leap_eq] at hw
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨h₀, hr, hl⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := Paths.walk_spec hx
  have hr' := runs_run (Paths.runs_any m h₁)
  rw [show after P _ _ = stepped P n (stepped P N P.init) from rfl, stepped_add] at hr'
  refine ⟨_, hr.append hr', ?_⟩
  rw [h₂, ← hl]; exact List.filterMap_append

/-- The property of the state that is reached. -/
theorem Traced.walked {N : Nat} (h : Traced P m l (stepped P N P.init)) {φ : Config (Ctl Θf Empty) → Prop} [DecidablePred φ] (hφ : leap P N P.init (fun σ => decide (φ σ)) = true) : Paths.Walked P m l φ :=
  let ⟨h₀, hr, hl⟩ := h; ⟨h₀, _, hr, hl, of_decide_eq_true (by rwa [leap_eq] at hφ)⟩

/-- The last `n` transitions, with the property of the state that they reach. -/
theorem Traced.last {N : Nat} (h : Traced P m l (stepped P N P.init)) (n : Nat) {φ : Config (Ctl Θf Empty) → Prop} [DecidablePred φ] (hw : leap P N P.init (fun σ => (Paths.walk P .typed n [] σ []).map fun t => (t.1.reverse, decide (φ t.2))) = some (l', true)) : Paths.Walked P m (l ++ l') φ := by
  rw [leap_eq] at hw
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨rfl, hφ⟩ := Prod.mk.inj e
  obtain ⟨h₀, hr, hl⟩ := h
  obtain ⟨h₁, h₂, h₃⟩ := Paths.walk_spec hx
  have hr' := runs_run (Paths.runs_any m h₁)
  rw [h₃] at hr'
  exact ⟨_, x.2, hr.append hr', by rw [h₂, ← hl]; exact List.filterMap_append, of_decide_eq_true hφ⟩

/-- The precondition of a call that is reached (B1.7; B4.3). -/
theorem Traced.entered {N : Nat} (h : Traced P m l (stepped P N P.init)) {D : Dom Θf Empty} (hS : SafeAccepted D (Ext.empty Θf) m P) {f : Nat} {T : Terms} (hK : D.pacts f = some T.pact) {φ : Shared → Prop} [DecidablePred φ]
    (hc : leap P N P.init (fun σ => atCall f σ && decide (φ σ.st)) = true) (hN : ∀ f, D.tasks f = none := by exact fun _ => rfl) : Entered P m T φ :=
  let ⟨_, hr, _⟩ := h; enters hS hr hK (by rwa [leap_eq] at hc) hN

end

/-! ## The relations in a state -/

/-- The active authorities that places hold, with their origin, their leaves and their holder. -/
def held (st : Shared) : List (Nat × Option Nat × List Nat × Nat) := (List.range st.S.A.length).filterMap fun a => (st.S.A[a]?).bind fun y => match y.holder with
  | .place q => if y.active then some (a, y.origin, y.footprint, q) else none
  | .frame _ => none

end Ern.Corpus.ControlFlow.Roles
