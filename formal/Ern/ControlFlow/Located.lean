import Ern.ControlFlow.Defer
import Ern.ControlFlow.Hygiene
import Ern.ControlFlow.Static

/-!
# The executions follow the control graph (B3.2.1, B3.5.2, B3.6.4)

* `At`: a private control of the machine is at a node of the graph of its plan;
* `At.tau`, `At.done`: a local step and an operation follow an edge of the graph, that of the alternative tested or of the
  actual issue;
* `located`: on every prefix, the control of the user code is at a reached node;
* `located_flow`: it is at a vertex of the flow that the designation reads;
* `designated_located`: a designated plan follows its graph as soon as its base plan is formed.

The graph drops no successor of an execution. Nothing is said here of the facts of a node.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Positions of a plan -/

theorem Plan.sub_skel : ∀ (p : Plan Θ X) (i : Nat), p.skel.sub i = (p.sub i).map Plan.skel
  | p, 0 => by cases p <;> rfl
  | .op _ _ p q, i + 1 | .seq p q, i + 1 | .cond _ p q, i + 1 | .edge _ p q, i + 1 => by
    simp only [Plan.skel, Skel.sub, Plan.sub]
    split
    · exact p.sub_skel i
    · exact q.sub_skel _
  | .loop p, i + 1 | .block _ _ p, i + 1 | .scope _ p, i + 1 | .register _ p, i + 1 => by
    simp only [Plan.skel, Skel.sub, Plan.sub]; exact p.sub_skel i
  | .skip, _ + 1 | .exit _ _, _ + 1 | .trap, _ + 1 | .intro _ _, _ + 1 | .call _, _ + 1 | .launch _ _, _ + 1 => rfl

theorem Plan.sub_zero (p : Plan Θ X) : p.sub 0 = some p := by cases p <;> rfl

theorem Plan.sub_size {D p : Plan Θ X} {i : Nat} (h : D.sub i = some p) : i + p.skel.size ≤ D.skel.size :=
  Skel.sub_le (by rw [sub_skel, h]; rfl)

/-- The positions of a part follow that of its start. -/
theorem Plan.sub_add : ∀ {D p : Plan Θ X} {i j : Nat}, D.sub i = some p → j < p.skel.size → D.sub (i + j) = p.sub j
  | D, p, 0, j, h, _ => by rw [sub_zero] at h; cases h; rw [Nat.zero_add]
  | .op _ _ a b, p, i + 1, j, h, hj | .seq a b, p, i + 1, j, h, hj | .cond _ a b, p, i + 1, j, h, hj
  | .edge _ a b, p, i + 1, j, h, hj => by
    rw [show i + 1 + j = i + j + 1 by omega]
    simp only [Plan.sub] at h ⊢
    split at h
    · have := sub_size h
      rw [ite_eq_left (by omega)]; exact sub_add h hj
    · rw [ite_eq_right (by omega), show i + j - a.skel.size = i - a.skel.size + j by omega]; exact sub_add h hj
  | .loop a, p, i + 1, j, h, hj | .block _ _ a, p, i + 1, j, h, hj | .scope _ a, p, i + 1, j, h, hj
  | .register _ a, p, i + 1, j, h, hj => by
    rw [show i + 1 + j = i + j + 1 by omega]
    simp only [Plan.sub] at h ⊢; exact sub_add h hj
  | .skip, _, _ + 1, _, h, _ | .exit _ _, _, _ + 1, _, h, _ | .trap, _, _ + 1, _, h, _ | .intro _ _, _, _ + 1, _, h, _ | .call _, _, _ + 1, _, h, _ => by
    cases h

/-- The part of a plan that the closing edge `v` keeps, `v` being none outside the body of an action (`Plan.atEdge`). -/
def Plan.placed (v : Option (Option Way)) (p : Plan Θ X) : Plan Θ X := match v with
  | none => p
  | some w => p.atEdge w

/-- A placement by edge is resolved inside the body of an action, and stays a step of the control outside. -/
def Plan.Resolved (v : Option (Option Way)) (p : Plan Θ X) : Prop := v ≠ none → ∀ w a b, p ≠ .edge w a b

/-- From a plan to its alternative on the closing edge, at the distance `Skel.hop`. -/
theorem Plan.hop_sub (D : Plan Θ X) (v : Option (Option Way)) : ∀ {p : Plan Θ X} {i : Nat}, D.sub i = some p →
    ∃ p', D.sub (i + p.skel.hop v) = some p' ∧ p'.Resolved v ∧ p.placed v = p'.placed v
  | .edge w a b, i, h => by
    cases v with
    | none => exact ⟨_, h, fun hv => absurd rfl hv, rfl⟩
    | some v =>
      have ha : D.sub (i + 1) = some a := by
        rw [sub_add h (by have := a.skel.size_pos; simp only [skel, Skel.size]; omega)]
        simp only [sub, ite_eq_left a.skel.size_pos, sub_zero]
      have hb : D.sub (i + (1 + a.skel.size)) = some b := by
        rw [sub_add h (by have := b.skel.size_pos; simp only [skel, Skel.size]; omega), Nat.add_comm 1]
        simp only [sub, Nat.lt_irrefl, ite_false, Nat.sub_self, sub_zero]
      by_cases hw : v = w
      · obtain ⟨p', h₁, h₂, h₃⟩ := hop_sub D (some v) ha
        refine ⟨p', ?_, h₂, ?_⟩
        · simp only [skel, Skel.hop, hw, ite_true]; rw [← Nat.add_assoc, ← hw]; exact h₁
        · rw [← h₃]; simp only [placed, atEdge, hw, ite_true]
      · obtain ⟨p', h₁, h₂, h₃⟩ := hop_sub D (some v) hb
        refine ⟨p', ?_, h₂, ?_⟩
        · simp only [skel, Skel.hop, hw, ite_false]
          rw [show i + (1 + (a.skel.size + b.skel.hop (some v))) = i + (1 + a.skel.size) + b.skel.hop (some v) by omega]
          exact h₁
        · rw [← h₃]; simp only [placed, atEdge, hw, ite_false]
  | .skip, i, h | .op _ _ _ _, i, h | .seq _ _, i, h | .cond _ _ _, i, h | .loop _, i, h | .block _ _ _, i, h
  | .exit _ _, i, h | .trap, i, h | .scope _ _, i, h | .intro _ _, i, h | .register _ _, i, h | .call _, i, h | .launch _ _, i, h =>
    ⟨_, h, fun _ _ _ _ => nofun, rfl⟩

section
variable (D : Plan Θ X)

/-- The two parts of a plan at a position, or its only one. -/
theorem Plan.sub_one {D p : Plan Θ X} {i : Nat} (h : D.sub i = some p) : match p with
    | .op _ _ a b | .seq a b | .cond _ a b | .edge _ a b =>
        D.sub (i + 1) = some a ∧ D.sub (i + 1 + a.skel.size) = some b
    | .loop a | .block _ _ a | .scope _ a | .register _ a => D.sub (i + 1) = some a
    | _ => True := by
  have two : ∀ {a b : Plan Θ X}, p.skel.size = 1 + (a.skel.size + b.skel.size) →
      (∀ j, p.sub (j + 1) = if j < a.skel.size then a.sub j else b.sub (j - a.skel.size)) →
      D.sub (i + 1) = some a ∧ D.sub (i + 1 + a.skel.size) = some b := fun {a b} hs hj => by
    have ha := a.skel.size_pos
    have hb := b.skel.size_pos
    refine ⟨?_, ?_⟩
    · rw [sub_add h (by omega), hj 0, ite_eq_left ha, sub_zero]
    · rw [Nat.add_assoc, sub_add h (by omega), Nat.add_comm 1, hj, ite_eq_right (Nat.lt_irrefl _), Nat.sub_self, sub_zero]
  have one : ∀ {a : Plan Θ X}, p.skel.size = 1 + a.skel.size → p.sub 1 = a.sub 0 → D.sub (i + 1) = some a :=
    fun {a} hs hj => by
      have ha := a.skel.size_pos
      rw [sub_add h (by omega), hj, sub_zero]
  cases p with
  | op | seq | cond | edge => exact two rfl fun j => rfl
  | loop | block | scope | register => exact one rfl rfl
  | _ => trivial

/-! ## A control at a node -/

/-- Two lists related element by element. -/
inductive Along {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : Along R [] []
  | cons {a b l l'} : R a b → Along R l l' → Along R (a :: l) (b :: l')

theorem Along.append {α β : Type} {R : α → β → Prop} {l₁ l₂ : List α} {m₁ m₂ : List β} (h₁ : Along R l₁ m₁)
    (h₂ : Along R l₂ m₂) : Along R (l₁ ++ l₂) (m₁ ++ m₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h ih

theorem Along.mem {α β : Type} {R : α → β → Prop} {l : List α} {m : List β} (h : Along R l m) {a : α} (ha : a ∈ l) :
    ∃ b ∈ m, R a b := by
  induction h with
  | nil => cases ha
  | cons h _ ih =>
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self, h⟩
    · obtain ⟨b, hb, hr⟩ := ih ha; exact ⟨b, List.mem_cons_of_mem _ hb, hr⟩

/-- The evaluation of a plan at the static evaluation `s` (B3.2.1): a completed plan, or the plan of a position. -/
def RunAt (v : Option (Option Way)) (s : SCur) (p : Plan Θ X) : Prop :=
  (s = .done ∧ p = .skip) ∨
    ∃ i p₀, s = .run i ∧ D.sub i = some p₀ ∧ p₀ ≠ .skip ∧ p₀.Resolved v ∧ p = p₀.placed v

/-- An activation and its static form (B3.2.1). -/
structure FrmAt (F : Frm) (A : Activation Θ X) : Prop where
  decl : D.skel.declAt F.pos = some A.decl
  acts : Along (fun r a => D.sub r = some (.register a.decl a.body)) F.acts A.acts
  binds : ∀ x, x ∈ F.binds ↔ x ∈ A.binds
  made : F.made = A.unit.isSome

/-- What remains to do in a closing and its static form (B2.8.1). -/
inductive TodoAt : STodo → Todo Θ X → Prop where
  | fin (e : EndOp) : TodoAt (.fin e) (.fin e)
  | act {r : Nat} {a : Action Θ X} : D.sub r = some (.register a.decl a.body) → TodoAt (.act r) (.act a)

/-- The active evaluation of a control and its static form, under the static continuations `k`. -/
inductive CurAt (k : List SKont) : SCur → Cur Θ X → Prop where
  | run {s : SCur} {p : Plan Θ X} : RunAt D (wayOf k) s p → CurAt k s (.run p)
  | launch {r : Nat} {a : ActDecl} {b : Plan Θ X} {w : Option Way} : D.sub r = some (.register a b) →
      wayOf k = some w → CurAt k (.launch r) (.run (.scope a.region (b.atEdge w)))
  | leave (w : Way) : CurAt k (.leave w) (.leave w)
  | opening {i : Nat} {A : Activation Θ X} {p : Plan Θ X} : FrmAt D ⟨i, [], [], false⟩ A → D.sub (i + 1) = some p →
      CurAt k (.opening i) (.opening A (p.placed (wayOf k)))
  | close {w : Option Way} {F : Frm} {A : Activation Θ X} {t : List STodo} {t' : List (Todo Θ X)} : FrmAt D F A →
      Along (TodoAt D) t t' → CurAt k (.close w F t) (.close w A t')

/-- The continuations of a control and their static form. -/
inductive KontAt : List SKont → List (Kont Θ X) → Prop where
  | nil : KontAt [] []
  | seq {i : Nat} {p q : Plan Θ X} {k K} : D.sub i = some (.seq p q) → KontAt k K →
      KontAt (.seq i :: k) (.seq (q.placed (wayOf k)) :: K)
  | loop {i : Nat} {p : Plan Θ X} {k K} : D.sub i = some (.loop p) → KontAt k K →
      KontAt (.loop i :: k) (.loop (p.placed (wayOf k)) :: K)
  | block {i ℓ : Nat} {x : Option Nat} {p : Plan Θ X} {k K} : D.sub i = some (.block ℓ x p) → KontAt k K →
      KontAt (.block i :: k) (.block ℓ x :: K)
  | scope {F : Frm} {A : Activation Θ X} {k K} : FrmAt D F A → KontAt k K → KontAt (.scope F :: k) (.scope A :: K)
  | closing {w v F A r a t t' k K} : FrmAt D F A → D.sub r = some (.register a.decl a.body) →
      Along (TodoAt D) t t' → KontAt k K → KontAt (.closing w F r t :: k) (.closing w v A a t' :: K)

/-- The control `q` is at the node `n` of the graph of the plan (B3.2.1, B3.5.2). -/
structure At (n : Node) (q : Ctl Θ X) : Prop where
  cur : CurAt D n.kont n.cur q.cur
  kont : KontAt D n.kont q.kont

end

variable {D : Plan Θ X}

/-- The static control of a position is that of the plan at this position. -/
theorem goto_at {i : Nat} {p : Plan Θ X} (h : D.sub i = some p) (k : List SKont) :
    CurAt D k (D.skel.goto k i) (.run (p.placed (wayOf k))) := by
  obtain ⟨p', h₁, h₂, h₃⟩ := D.hop_sub (wayOf k) h
  refine .run ?_
  rw [h₃]
  unfold Skel.goto
  rw [D.sub_skel i, h]
  simp only [Option.map_some, Option.getD_some]
  rw [D.sub_skel, h₁]
  cases p' with
  | skip => exact .inl ⟨rfl, by unfold Plan.placed; split <;> rfl⟩
  | _ => exact .inr ⟨_, _, rfl, h₁, nofun, h₂, rfl⟩

theorem first_at {ph : Phase} {env : Env} {pay : Option LVal} {n : Nat} :
    At D D.skel.first ⟨ph, env, pay, .run D, [], n⟩ := ⟨goto_at D.sub_zero [], .nil⟩

/-- What a closing has to do and its static form. -/
theorem FrmAt.agenda {F : Frm} {A : Activation Θ X} (h : FrmAt D F A) (w : Option Way) :
    Along (TodoAt D) (D.skel.agenda F w) (A.agenda w) := by
  have fins : ∀ l : List EndOp, Along (TodoAt D) (l.map .fin) (l.map .fin) := fun l => by
    induction l with
    | nil => exact .nil
    | cons e l ih => exact .cons (.fin e) ih
  unfold Skel.agenda Activation.agenda ScopeDecl.toClose
  rw [h.decl]
  simp only
  refine .append (.append (.append (fins _) ?_) (fins _)) ?_
  · have := h.acts
    revert this
    generalize F.acts = l, A.acts = l'
    intro this
    induction this with
    | nil => exact .nil
    | @cons r a _ _ hr _ ih =>
      rw [List.flatMap_cons, List.flatMap_cons]
      refine .append ?_ ih
      rw [D.sub_skel, hr]
      simp only [Option.map_some, Plan.skel]
      refine .append ?_ (fins _)
      split
      · exact .cons (.act hr) .nil
      · exact .nil
  · rw [h.made]
    split
    · exact fins _
    · exact .nil

/-! ## The steps -/

/-- An update of the enclosing lexical activation, on both sides. -/
theorem KontAt.onLex {f : Frm → Option Frm} {g : Activation Θ X → Activation Θ X} {k : List SKont}
    {K K' : List (Kont Θ X)}
    (h : KontAt D k K) (hk : onLexical g K = some K')
    (hf : ∀ F A, lexical K = some A → FrmAt D F A → ∃ F', f F = some F' ∧ FrmAt D F' (g A)) :
    ∃ k', D.skel.onLex f k = some k' ∧ KontAt D k' K' ∧ wayOf k' = wayOf k := by
  induction h generalizing K' with
  | nil => cases hk
  | seq hs _ ih =>
    obtain ⟨K₁, hk₁, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨k', h₁, h₂, h₃⟩ := ih hk₁ hf
    exact ⟨.seq _ :: k', by rw [Skel.onLex, h₁]; rfl, by rw [← h₃]; exact .seq hs h₂, h₃⟩
  | loop hs _ ih =>
    obtain ⟨K₁, hk₁, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨k', h₁, h₂, h₃⟩ := ih hk₁ hf
    exact ⟨.loop _ :: k', by rw [Skel.onLex, h₁]; rfl, by rw [← h₃]; exact .loop hs h₂, h₃⟩
  | block hs _ ih =>
    obtain ⟨K₁, hk₁, rfl⟩ := Option.map_eq_some_iff.1 hk
    obtain ⟨k', h₁, h₂, h₃⟩ := ih hk₁ hf
    exact ⟨.block _ :: k', by rw [Skel.onLex, h₁]; rfl, by exact .block hs h₂, h₃⟩
  | @scope F A k K hF hK ih =>
    unfold onLexical at hk
    unfold Skel.onLex
    rw [hF.decl]
    simp only
    split at hk
    · rename_i hr
      obtain ⟨K₁, hk₁, rfl⟩ := Option.map_eq_some_iff.1 hk
      obtain ⟨k', h₁, h₂, h₃⟩ := ih hk₁ fun F A hA => hf F A (by simp only [lexical, hr, ite_true]; exact hA)
      exact ⟨_, by rw [ite_eq_left hr, h₁]; rfl, .scope hF h₂, h₃⟩
    · rename_i hr
      cases hk
      obtain ⟨F', h₁, h₂⟩ := hf F A (by simp only [lexical, hr]; rfl) hF
      exact ⟨_, by rw [ite_eq_right hr, h₁]; rfl, .scope h₂ hK, rfl⟩
  | closing => cases hk

theorem mem_insName {x y : Nat} : ∀ {l : List Nat}, y ∈ Skel.insName x l ↔ y = x ∨ y ∈ l
  | [] => by simp [Skel.insName]
  | z :: l => by
    unfold Skel.insName
    split
    · rename_i h; subst h; simp
    · split
      · simp
      · simp only [List.mem_cons, mem_insName, or_left_comm]

/-- The part of the plan from which a placed part comes. -/
theorem Plan.placed_inv {v : Option (Option Way)} {p₀ p : Plan Θ X} (hr : p₀.Resolved v) (h : p = p₀.placed v) :
    match p with
    | .skip => p₀ = .skip
    | .op h x a b => ∃ a₀ b₀, p₀ = .op h x a₀ b₀ ∧ a = a₀.placed v ∧ b = b₀.placed v
    | .seq a b => ∃ a₀ b₀, p₀ = .seq a₀ b₀ ∧ a = a₀.placed v ∧ b = b₀.placed v
    | .cond t a b => ∃ a₀ b₀, p₀ = .cond t a₀ b₀ ∧ a = a₀.placed v ∧ b = b₀.placed v
    | .loop a => ∃ a₀, p₀ = .loop a₀ ∧ a = a₀.placed v
    | .block ℓ x a => ∃ a₀, p₀ = .block ℓ x a₀ ∧ a = a₀.placed v
    | .scope d a => ∃ a₀, p₀ = .scope d a₀ ∧ a = a₀.placed v
    | .exit w o => p₀ = .exit w o
    | .trap => p₀ = .trap
    | .intro x o => p₀ = .intro x o
    | .register a b => p₀ = .register a b
    | .call c => p₀ = .call c
    | .launch c x => p₀ = .launch c x
    | .edge w a b => v = none ∧ p₀ = .edge w a b := by
  cases v with
  | none => simp only [placed] at h; subst h; cases p <;> simp [placed]
  | some v =>
    simp only [placed] at h
    cases p₀ with
    | edge w a b => exact absurd rfl (hr nofun w a b)
    | op | seq | cond => subst h; exact ⟨_, _, rfl, rfl, rfl⟩
    | loop | block | scope => subst h; exact ⟨_, rfl, rfl⟩
    | _ => subst h; exact rfl

theorem RunAt.done {v : Option (Option Way)} {s : SCur} (h : RunAt D v s .skip) : s = .done := by
  obtain ⟨rfl, -⟩ | ⟨i, p₀, rfl, -, hn, hr, hp⟩ := h
  · rfl
  · exact absurd (Plan.placed_inv hr hp) hn

theorem RunAt.run {v : Option (Option Way)} {s : SCur} {p : Plan Θ X} (h : RunAt D v s p) (hp : p ≠ .skip) :
    ∃ i p₀, s = .run i ∧ D.sub i = some p₀ ∧ D.skel.sub i = some p₀.skel ∧ p₀.Resolved v ∧ p = p₀.placed v := by
  obtain ⟨-, rfl⟩ | ⟨i, p₀, rfl, hs, -, hr, hp⟩ := h
  · exact absurd rfl hp
  · exact ⟨i, p₀, rfl, hs, by rw [D.sub_skel, hs]; rfl, hr, hp⟩

/-- The site of a registration is new in the enclosing lexical activation (B2.7.1). -/
theorem sitesK_lexical {i : Nat} : ∀ {K : List (Kont Θ X)} {A : Activation Θ X}, SitesK [i] K → lexical K = some A →
    i ∉ sitesOf A.acts
  | .scope B :: K, A, hs, hA => by
    unfold lexical at hA
    split at hA
    · rename_i hr; rw [sitesK_region hr] at hs; exact sitesK_lexical hs hA
    · rename_i hr
      cases hA
      rw [sitesK_scope (by simpa using hr)] at hs
      exact (List.nodup_cons.1 hs.1).1
  | .seq q :: K, A, hs, hA => sitesK_lexical (K := K) (SitesK.mono (k := K) hs (List.sublist_append_left _ _)) hA
  | .loop _ :: K, A, hs, hA | .block _ _ :: K, A, hs, hA => sitesK_lexical (K := K) hs hA
  | .closing _ _ _ _ _ :: _, _, _, hA | .frame _ :: _, _, _, hA | [], _, _, hA => by cases hA

/-- **A local step follows an edge** of the graph (B3.5.2, B3.6.4), that of the alternative tested for a condition. The
premise on the sites is that of a formed plan (`move_sites`). -/
theorem At.tau {n : Node} {q q' : Ctl Θ X} (h : At D n q) (ht : tauStep q = some q') (hs : SitesC q.kont q.cur) :
    ∃ e ∈ D.skel.succ n, At D e.2 q' ∧ ∀ t a b, q.cur = .run (.cond t a b) →
      ∃ v, testOf q.env t = some v ∧ e.1 = .branch v := by
  obtain ⟨s, ks⟩ := n
  obtain ⟨hc, hk⟩ := h
  have hm := tau_move ht
  simp only at hc hk
  generalize tauEvent q = ev at hm
  cases hm with
  | op | created | fin | epilogue | status | quit | complete | free | call | launch | ended | deliver | back =>
    obtain ⟨hu, ⟨d, p, hc, -⟩ | ⟨_, _, _, _, h', -⟩⟩ := tauStep_iff.1 ht
    · first | (cases hc; done) | exact hu.elim
    · first | (cases h'; done) | exact hu.elim | simp [tauCur, *] at h'
  | next =>
    cases hk with | @seq i p q _ _ hi hk =>
    cases hc with | run hc =>
    cases hc.done
    refine ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨?_, hk⟩, nofun⟩
    rw [D.sub_skel, hi]
    exact goto_at (Plan.sub_one hi).2 _
  | again =>
    cases hk with | @loop i p _ _ hi hk =>
    cases hc with | run hc =>
    cases hc.done
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _,
      ⟨goto_at (Plan.sub_one hi) (.loop i :: _), .loop hi hk⟩, nofun⟩
  | blockEnd =>
    cases hk with | @block i ℓ x p _ _ hi hk =>
    cases hc with | run hc =>
    cases hc.done
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.run (.inl ⟨rfl, rfl⟩), hk⟩, nofun⟩
  | seq =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Plan.placed_inv hr hp
    exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_singleton_self _,
      ⟨goto_at (Plan.sub_one hi).1 (.seq i :: _), .seq hi hk⟩, nofun⟩
  | @cond _ _ _ _ _ _ _ _ v _ hv =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, b, rfl, rfl, rfl⟩ := Plan.placed_inv hr hp
    have hsub := Plan.sub_one hi
    cases v with
    | true => exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_cons_self, ⟨goto_at hsub.1 _, hk⟩,
        fun _ _ _ h => by cases h; exact ⟨_, hv, rfl⟩⟩
    | false => exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_cons_of_mem _ List.mem_cons_self,
        ⟨goto_at hsub.2 _, hk⟩, fun _ _ _ h => by cases h; exact ⟨_, hv, rfl⟩⟩
  | edge =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨hv, rfl⟩ := Plan.placed_inv hr hp
    refine ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_singleton_self _, ⟨?_, hk⟩, nofun⟩
    have := goto_at (Plan.sub_one hi).2 ks
    rw [hv] at this
    exact this
  | loop =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, rfl, rfl⟩ := Plan.placed_inv hr hp
    exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_singleton_self _,
      ⟨goto_at (Plan.sub_one hi) (.loop i :: _), .loop hi hk⟩, nofun⟩
  | block =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    obtain ⟨a, rfl, rfl⟩ := Plan.placed_inv hr hp
    exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_singleton_self _,
      ⟨goto_at (Plan.sub_one hi) (.block i :: _), .block hi hk⟩, nofun⟩
  | exit =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    cases Plan.placed_inv hr hp
    exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_singleton_self _, ⟨.leave _, hk⟩, nofun⟩
  | passSeq =>
    cases hk with | seq hi hk =>
    cases hc
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.leave _, hk⟩, nofun⟩
  | passLoop =>
    cases hk with | loop hi hk =>
    cases hc
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.leave _, hk⟩, nofun⟩
  | passBlock _ hℓ =>
    cases hk with | block hi hk =>
    cases hc
    refine ⟨_, by simp only [Skel.succ, D.sub_skel, hi, Option.map_some, Plan.skel]; exact List.mem_singleton_self _,
      ⟨?_, hk⟩, nofun⟩
    rw [ite_eq_right hℓ]; exact .leave _
  | land _ hℓ =>
    cases hk with | block hi hk =>
    cases hc
    refine ⟨_, by simp only [Skel.succ, D.sub_skel, hi, Option.map_some, Plan.skel]; exact List.mem_singleton_self _,
      ⟨?_, hk⟩, nofun⟩
    rw [ite_eq_left hℓ]; exact .run (.inl ⟨rfl, rfl⟩)
  | @intro _ _ _ x o _ _ _ _ _ _ hl =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    cases Plan.placed_inv hr hp
    obtain ⟨k', h₁, h₂, -⟩ := hk.onLex (f := fun A => some { A with binds := Skel.insName x A.binds }) hl
      fun F A _ hF => ⟨_, rfl, ⟨hF.decl, hF.acts, fun y => by
        simp only [mem_insName, Activation.introduce, List.mem_cons, hF.binds], hF.made⟩⟩
    exact ⟨_, by simp only [Skel.succ, hi', Plan.skel, h₁]; exact List.mem_singleton_self _,
      ⟨.run (.inl ⟨rfl, rfl⟩), h₂⟩, nofun⟩
  | @register _ _ _ a p vs _ _ _ _ _ _ _ hl =>
    cases hc with | run hc =>
    obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
    cases Plan.placed_inv hr hp
    obtain ⟨k', h₁, h₂, -⟩ := hk.onLex (f := Skel.enlist i) hl
      fun F A hA hF => by
        have hn : i ∉ F.acts := fun hm => by
          obtain ⟨b, hb, hd⟩ := hF.acts.mem hm
          rw [hi] at hd
          have : a = b.decl := by cases b; cases hd; rfl
          exact sitesK_lexical hs hA (List.mem_map.2 ⟨b, hb, by rw [← this]⟩)
        exact ⟨{ F with acts := i :: F.acts }, by unfold Skel.enlist; rw [ite_eq_right hn],
          ⟨hF.decl, .cons hi hF.acts, hF.binds, hF.made⟩⟩
    exact ⟨_, by simp only [Skel.succ, hi', Plan.skel, h₁]; exact List.mem_singleton_self _,
      ⟨.run (.inl ⟨rfl, rfl⟩), h₂⟩, nofun⟩
  | @enter _ _ _ d _ _ n =>
    cases hc with
    | run hc =>
      obtain ⟨i, p₀, rfl, hi, hi', hr, hp⟩ := hc.run nofun
      obtain ⟨a, rfl, rfl⟩ := Plan.placed_inv hr hp
      exact ⟨_, by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_singleton_self _,
        ⟨.opening (A := ⟨n, d, none, [], []⟩) ⟨by simp only [Skel.declAt, hi', Plan.skel], .nil, fun _ => .rfl, rfl⟩
          (Plan.sub_one hi), hk⟩, nofun⟩
    | @launch r a b w hr hw =>
      refine ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨?_, hk⟩, nofun⟩
      have : b.atEdge w = b.placed (wayOf ks) := by rw [hw]; rfl
      rw [this]
      exact .opening ⟨by simp only [Skel.declAt, D.sub_skel, hr, Option.map_some, Plan.skel], .nil, fun _ => .rfl, rfl⟩
        (Plan.sub_one hr)
  | @opened _ _ _ A _ _ _ _ hu =>
    cases hc with | opening hF hi =>
    refine ⟨_, by simp only [Skel.succ, hF.decl, hu]; exact List.mem_singleton_self _, ⟨?_, ?_⟩, nofun⟩
    · exact goto_at hi (.scope _ :: ks)
    · exact .scope ⟨hF.decl, hF.acts, hF.binds, hF.made⟩ hk
  | bodyEnd =>
    cases hk with | scope hF hk =>
    cases hc with | run hc =>
    cases hc.done
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.close hF (hF.agenda _), hk⟩, nofun⟩
  | bodyLeft =>
    cases hk with | scope hF hk =>
    cases hc
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.close hF (hF.agenda _), hk⟩, nofun⟩
  | start =>
    cases hc with | close hF ht' =>
    cases ht' with | cons ha ht' =>
    cases ha with | act hr =>
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.launch hr rfl, .closing hF hr ht' hk⟩, nofun⟩
  | finish =>
    cases hk with | closing hF hr ht' hk =>
    cases hc with | run hc =>
    cases hc.done
    exact ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ⟨.close hF ht', hk⟩, nofun⟩
  | @retire _ _ _ w A _ _ _ hu =>
    cases hc with | close hF ht' =>
    cases ht'
    refine ⟨_, by simp only [Skel.succ, hF.made, hu]; exact List.mem_singleton_self _, ⟨?_, hk⟩, nofun⟩
    cases w with
    | none => exact .run (.inl ⟨rfl, rfl⟩)
    | some w => exact .leave w

/-- **An operation follows an edge** of the graph (B3.5.2, B3.6.4): that of its actual issue, the failure of a CAS having its
own. The epilogue of the entry and the C7 of a created context are the only requests at the end of the plan (B1.6, B7.11). The node is no call: the graph does not
go through one. -/
theorem At.done {P : Program Θ X} {n : Node} {q : Ctl Θ X} {d : Demand Θ} {S : SC} {o : Obs} (h : At D n q)
    (hf : ∀ i, n.cur = .run i → D.skel.sub i ≠ some .call) (hu : q.phase.User) (hr : request P q = some (.core d)) :
    (q.phase = .entry ∧ d = P.epilogue ∧ n = ⟨.done, []⟩ ∧
      (resumeDone P q (result S d o).1 (result S d o).2).phase = if P.status.isSome then .delivered else .returned) ∨
    (q.phase = .body ∧ d = .finish ∧ n = ⟨.done, []⟩) ∨
    ∃ e ∈ D.skel.succ n, At D e.2 (resumeDone P q (result S d o).1 (result S d o).2) ∧
      (resumeDone P q (result S d o).1 (result S d o).2).phase = q.phase ∧
      e.1 = match (result S d o).1 with | .normal => .ok | .casFailure => .alt := by
  obtain ⟨s, ks⟩ := n
  obtain ⟨hc, hk⟩ := h
  obtain ⟨ph, env, pay, cur, K, nx⟩ := q
  simp only at hc hk hu hf
  cases hc with
  | leave => cases ph <;> first | exact hu.elim | cases hr
  | launch => cases ph <;> first | exact hu.elim | cases hr
  | @run _ p hc => cases p with
    | skip =>
      cases hc.done
      cases ph with
      | entry => cases hk with
        | nil => cases hr; exact .inl ⟨rfl, rfl, rfl, rfl⟩
        | _ => cases hr
      | body => cases hk with
        | nil => cases hr; exact .inr (.inl ⟨rfl, rfl, rfl⟩)
        | _ => cases hr
      | _ => exact hu.elim
    | op g x alt fail =>
      obtain ⟨i, p₀, rfl, hi, hi', hres, hp⟩ := hc.run nofun
      obtain ⟨a, b, rfl, rfl, rfl⟩ := Plan.placed_inv hres hp
      have hreq : g.request env = some (.core d) := by
        cases ph with
        | entry | body => exact hr
        | _ => exact hu.elim
      right; right
      cases he : (result S d o).1 with
      | normal =>
        refine ⟨(.ok, ⟨.done, ks⟩), by simp only [Skel.succ, hi', Plan.skel]; exact List.mem_cons_self, ⟨?_, ?_⟩, ?_, rfl⟩
        all_goals cases ph with
          | entry | body => first | exact .run (.inl ⟨rfl, rfl⟩) | exact hk | rfl
          | _ => exact hu.elim
      | casFailure =>
        have hg : ∃ t, g.skel = .cas t := by
          have : ∃ a p s f q e n, d = .cas a p s f q e n := by
            unfold result at he
            split at he <;> first | (cases he; done) | exact ⟨_, _, _, _, _, _, _, rfl⟩
          obtain ⟨_, _, _, _, _, _, _, rfl⟩ := this
          cases g with
          | cas t => exact ⟨t, rfl⟩
          | fin e =>
            obtain ⟨_, h, e'⟩ := Option.map_eq_some_iff.1 hreq
            cases e'
            cases e <;> (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h)
          | _ => simp [Head.request, Option.bind_eq_some_iff] at hreq
        obtain ⟨t, hg⟩ := hg
        refine ⟨(.alt, ⟨D.skel.goto ks (i + 1), ks⟩), by
          simp only [Skel.succ, hi', Plan.skel, hg]; exact List.mem_cons_of_mem _ List.mem_cons_self, ⟨?_, ?_⟩, ?_, rfl⟩
        all_goals cases ph with
          | entry | body => first | exact goto_at (Plan.sub_one hi).1 _ | exact hk | rfl
          | _ => exact hu.elim
    | call c =>
      obtain ⟨i, p₀, rfl, hi, hi', hres, hp⟩ := hc.run nofun
      cases Plan.placed_inv hres hp
      exact absurd hi' (hf i rfl)
    | launch c x =>
      obtain ⟨i, p₀, rfl, hi, hi', hres, hp⟩ := hc.run nofun
      cases Plan.placed_inv hres hp
      exact absurd hi' (hf i rfl)
    | _ => cases ph <;> first | exact hu.elim | cases hr
  | @opening i A p hF hi =>
    have hreq : (A.decl.unit.bind (·.request env)) = some d := by
      cases ph with
      | entry | body =>
        obtain ⟨d', h, e⟩ := Option.map_eq_some_iff.1 hr
        cases e; exact h
      | _ => exact hu.elim
    obtain ⟨u, hu', hd⟩ := Option.bind_eq_some_iff.1 hreq
    obtain ⟨pr, ow, rfl, hcr⟩ := Activation.created_eq (S := S) (o := o) hu' hd
    refine .inr (.inr ⟨_, by simp only [Skel.succ, hF.decl]; exact List.mem_singleton_self _, ?_⟩)
    cases ph with
    | entry | body =>
      simp only [resumeDone, hcr]
      exact ⟨⟨goto_at hi (.scope _ :: ks), .scope ⟨hF.decl, hF.acts, hF.binds, by simp [hu']⟩ hk⟩, trivial,
        by simp [hu', result]⟩
    | _ => exact hu.elim
  | @close w F A t t' hF ht => cases ht with
    | nil =>
      have hreq : ∃ u, A.unit = some u ∧ d = .free u.root u.auth := by
        cases ph with
        | entry | body =>
          obtain ⟨u, h, e⟩ := Option.map_eq_some_iff.1 hr
          cases e; exact ⟨u, h, rfl⟩
        | _ => exact hu.elim
      obtain ⟨u, hA, rfl⟩ := hreq
      refine .inr (.inr ⟨_, by simp only [Skel.succ, hF.made, hA]; exact List.mem_singleton_self _, ?_⟩)
      cases ph with
      | entry | body => exact ⟨⟨.close ⟨hF.decl, hF.acts, hF.binds, rfl⟩ .nil, hk⟩, rfl, rfl⟩
      | _ => exact hu.elim
    | cons ha ht => cases ha with
      | act => cases ph <;> first | exact hu.elim | cases hr
      | fin e =>
        have hreq : e.request env = some d := by
          cases ph with
          | entry | body =>
            obtain ⟨d', h, e⟩ := Option.map_eq_some_iff.1 hr
            cases e; exact h
          | _ => exact hu.elim
        have he : (result S d o).1 = .normal := by
          cases e <;> (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hreq; rfl)
        refine .inr (.inr ⟨_, by unfold Skel.succ; exact List.mem_singleton_self _, ?_⟩)
        cases ph with
        | entry | body => exact ⟨⟨.close hF ht, hk⟩, rfl, by rw [he]⟩
        | _ => exact hu.elim

/-! ## The executions -/

/-- The nodes that the entry of the plan reaches (B3.5.2). -/
def Plan.Reaches (D : Plan Θ X) (n : Node) : Prop := Reach (fun v => (D.skel.succ v).map (·.2)) D.skel.first n

/-- **The control of an execution stays on the graph of its plan** (B3.5.2, B3.6.4): on every prefix of a formed plan, on both
machines and whatever the interleaving, the control of the user code is at a reached node, or the entry has returned, or has delivered its
status if it declares one (B5.9.1); the control of a created context is removed by its C7 (B7.11). The plan
has no call: the control of a callee is not on this graph.
No successor of an execution is thus missing in the graph. The plan starts anywhere in the user code, without enclosing
continuation. -/
theorem located {P : Program Θ Empty} {m : Mach} {c : Nat} {D : Plan Θ Empty}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    {σ σ' : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} (hr : Run (Step P (.empty Θ) m) (.running σ) h (.running σ'))
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run D) (hk : q.kont = [])
    (hf : D.Formed [] false) (hfree : D.CallFree) :
    (q.phase = .body ∧ σ'.Q c = none) ∨ ∃ q', σ'.Q c = some q' ∧
      ((q'.phase.User ∧ ∃ n, D.Reaches n ∧ At D n q') ∨ q'.phase = .returned ∨ q'.phase = .completed ∨ (q'.phase = .delivered ∧ P.status ≠ none)) := by
  generalize hph₀ : q.phase = ph₀ at hu
  let Inv : Config (Ctl Θ Empty) → Prop := fun σ => ControlLive σ ∧ lifeOf σ.st.S c ≠ none ∧ ((ph₀ = .body ∧ σ.Q c = none) ∨ ∃ q, σ.Q c = some q ∧
    ((q.phase.User ∧ q.phase = ph₀ ∧ q.Formed ∧ SitesC q.kont q.cur ∧ ∃ n, D.Reaches n ∧ At D n q) ∨
      q.phase = .returned ∨ q.phase = .completed ∨ (q.phase = .delivered ∧ P.status ≠ none)))
  have hE := Ext.empty_lawful (Θ := Θ) m
  have key : ∀ σ a σ', Inv σ → (Step P (.empty Θ) m σ a (.running σ') ∨ Step P (.empty Θ) m σ a (.stopped σ')) →
      Inv σ' := by
    rintro σ a σ' ⟨hl, hreg, hi⟩ (hs | hs)
    rotate_left
    · cases hs <;> exact ⟨hl, hreg, hi⟩
    refine ⟨controlLive_step hE hl hs, step_registered hE hs hreg, ?_⟩
    rcases hi with ⟨hb, hgone⟩ | ⟨q, hq, hi⟩
    · refine .inl ⟨hb, ?_⟩
      have hac : a.ctx ≠ c := fun e => by
        subst e
        cases hs with
        | tau h | op h | failed h | complete h => exact absurd (hgone.symm.trans h) nofun
      rw [step_keeps hE hs hac hreg]; exact hgone
    have hb : q.phase.Begun := by
      rcases hi with ⟨hu, -⟩ | h | h | ⟨h, -⟩
      · exact hu.begun
      all_goals intro n hn; rw [h] at hn; cases hn
    rcases step_move hE hl hs hq hb with ⟨-, h⟩ | ⟨hd, q', hmv, hq'⟩
    · exact .inr ⟨q, h, hi⟩
    subst hd
    cases hs with
    | @tau c q₀ q₁ hc ht =>
      rw [show σ.Q c = some q from hq] at hc; cases hc
      have hσ' : (σ.next c ⟨some q₁, none⟩ σ.st).Q c = some q₁ := by simp [Config.next, CtlChange.apply]
      cases hq' q₁ hσ'
      have hu : q.phase.User := (tauStep_iff.1 ht).1
      rcases hi with ⟨-, hph, hform, hsit, n, hn, hat⟩ | h | h | ⟨h, -⟩
      · obtain ⟨e, he, hat', -⟩ := hat.tau ht hsit
        have hph' := tauStep_phase ht
        exact .inr ⟨q', hσ', .inl ⟨hph' ▸ hu, hph'.trans hph, move_formed hmv hform, move_sites hmv hform hsit, _, hn.step
          (List.mem_map.2 ⟨e, he, rfl⟩), hat'⟩⟩
      all_goals rw [h] at hu; exact hu.elim
    | @op c q₀ r o out hc hreq ho hsu =>
      rw [show σ.Q c = some q from hq] at hc; cases hc
      have hself := next_self hE hl hq hreq hsu (st := out.st)
      cases r with
      | ext x => exact x.elim
      | core d =>
        obtain ⟨res, hs', hw, -, -, hrt⟩ := hsu
        have hres : res = result σ.st.S d o := hs'.2.2.2.2.2
        rw [hrt, hw] at hself
        have goes : d.retires = false → (σ.next c ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q c = some (resumeDone P q res.1 res.2) := fun h => by
          rw [hrt, hw]; refine Eq.trans hself ?_; rw [h]; rfl
        have plain : d ≠ .finish → d.retires = false := fun h => by cases d <;> first | rfl | exact absurd rfl h
        rcases hi with ⟨hu, hph, hform, hsit, n, hn, hat⟩ | h | h | ⟨h, -⟩
        · rcases hat.done (P := P) (S := σ.st.S) (o := o)
            (fun i _ => D.skel.called_spec.2 (Plan.callFree_iff.1 hfree) i) hu hreq with ⟨-, hd, -, h⟩ | ⟨hb, hd, -⟩ | ⟨e, he, hat', hph', -⟩
          · have hσ' := goes (by rw [hd]; exact (epilogue_stays P).retires)
            refine .inr ⟨_, hσ', ?_⟩
            rw [hres]
            cases hs : P.status with
            | none => rw [hs] at h; exact .inr (.inl h)
            | some t => rw [hs] at h; exact .inr (.inr (.inr ⟨h, nofun⟩))
          · subst hd
            exact .inl ⟨hph.symm.trans hb, by rw [hrt, hw]; exact hself⟩
          · by_cases hd : d = .finish
            · subst hd
              exact .inl ⟨hph.symm.trans (finish_end hreq).1, by rw [hrt, hw]; exact hself⟩
            have hσ' := goes (plain hd)
            cases hq' _ hσ'
            refine .inr ⟨_, hσ', ?_⟩
            rw [← hres] at hat' hph'
            exact .inl ⟨by rw [hph']; exact hu, hph'.trans hph, move_formed hmv hform, move_sites hmv hform hsit, _,
              hn.step (List.mem_map.2 ⟨e, he, rfl⟩), hat'⟩
        iterate 2
          obtain ⟨ph, env, pay, cur, K, nx⟩ := q
          cases h; cases hreq
        · rcases request_position hreq with ⟨n, hn, -⟩ | ⟨hn, -⟩ | ⟨-, hc, -, e⟩ | ⟨hu, -⟩
          · rw [hn] at h; cases h
          · rw [hn] at h; cases h
          · cases e
            obtain ⟨ph, env, pay, cur, K, nx⟩ := q
            simp only at h hc; subst h; subst hc
            exact .inr ⟨_, goes rfl, .inr (.inl rfl)⟩
          · rw [h] at hu; exact hu.elim
    | @failed _ _ x => exact x.elim
    | @complete q₀ hc hph =>
      rw [show σ.Q 0 = some q from hq] at hc; cases hc
      exact .inr ⟨_, by simp [Config.next, CtlChange.apply, Act.ctx]; rfl, .inr (.inr (.inl rfl))⟩
  obtain ⟨-, h⟩ := hr.invariant (Inv := Inv) key fun σ₁ h₁ => by
    have : σ₁ = σ := by rcases h₁ with h | h <;> cases h; rfl
    subst this
    refine ⟨hσ, by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp, .inr ⟨q, hq, .inl ⟨hph₀ ▸ hu, hph₀, formed_start hc hk hf, ?_, _, .start, ?_⟩⟩⟩
    · exact sites_start (by simp [Ctl.live, hc, hk, Cur.live, liveK])
    · obtain ⟨ph, env, pay, cur, K, nx⟩ := q
      cases hc; cases hk; exact first_at
  obtain ⟨-, -, hi | ⟨q', hq', hi⟩⟩ := h σ' (.inl rfl)
  · exact .inl hi
  · exact .inr ⟨q', hq', hi.imp (fun h => ⟨h.1, h.2.2.2.2⟩) id⟩

/-- `located` for the control of the entry (B1.6): it is never removed. -/
theorem located_entry {P : Program Θ Empty} {m : Mach} {c : Nat} {D : Plan Θ Empty}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    {σ σ' : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} (hr : Run (Step P (.empty Θ) m) (.running σ) h (.running σ'))
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase = .entry) (hc : q.cur = .run D) (hk : q.kont = [])
    (hf : D.Formed [] false) (hfree : D.CallFree) :
    ∃ q', σ'.Q c = some q' ∧
      ((q'.phase.User ∧ ∃ n, D.Reaches n ∧ At D n q') ∨ q'.phase = .returned ∨ q'.phase = .completed ∨ (q'.phase = .delivered ∧ P.status ≠ none)) :=
  (located hr hσ hq (by rw [hu]; trivial) hc hk hf hfree).resolve_left fun h => by rw [hu] at h; cases h.1

/-- Each reached node has a vertex in the flow of the designation, and conversely (B3.5.2): the resolution of the names and
of the roles removes no path. -/
theorem flow_covers {Γ : Decls} {n : Node} : D.Reaches n ↔ ∃ s, Γ.Reached D.skel (n, s) := by
  constructor
  · intro h
    induction h with
    | start => exact ⟨_, .start⟩
    | step _ hm ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      exact ⟨_, .step hs (List.mem_map.2 ⟨e, he, rfl⟩)⟩
  · rintro ⟨s, h⟩
    generalize hv : (n, s) = v at h
    induction h generalizing n s with
    | start => cases hv; exact .start
    | @step v v' _ hm ih =>
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
      cases hv
      exact .step (ih v.2 rfl) (List.mem_map.2 ⟨e, he, rfl⟩)

/-- The control of an execution is at a vertex of the flow that the designation reads (B3.5.2, B3.5.4). -/
theorem located_flow {P : Program Θ Empty} {m : Mach} {c : Nat} {D : Plan Θ Empty}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {q q' : Ctl Θ Empty}
    (hr : Run (Step P (.empty Θ) m) (.running σ) h (.running σ')) (hσ : ControlLive σ) (hq : σ.Q c = some q)
    (hu : q.phase.User) (hc : q.cur = .run D) (hk : q.kont = []) (hf : D.Formed [] false) (hfree : D.CallFree) (Γ : Decls)
    (hq' : σ'.Q c = some q') (hu' : q'.phase.User) : ∃ n s, Γ.Reached D.skel (n, s) ∧ At D n q' := by
  obtain ⟨-, h₁⟩ | ⟨q₁, h₁, ⟨-, n, hn, hat⟩ | h | h | ⟨h, -⟩⟩ := located hr hσ hq hu hc hk hf hfree
  · rw [hq'] at h₁; cases h₁
  · rw [hq'] at h₁; cases h₁
    obtain ⟨s, hs⟩ := flow_covers.1 hn
    exact ⟨n, s, hs, hat⟩
  all_goals rw [hq'] at h₁; cases h₁; rw [h] at hu'; exact hu'.elim

/-- The control of a designated plan stays on the graph of that plan (B3.1.1, B3.5.2, B3.6.4). The only formation asked is that of
the base plan. -/
theorem designated_located {P : Program Θ Empty} {m : Mach} {c : Nat} {Γ : Decls} {b D : Plan Θ Empty}
    {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}
    (hd : Designated Γ b D) (hb : b.Formed [] false) (hr : Run (Step P (.empty Θ) m) (.running σ) h (.running σ'))
    (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run D) (hk : q.kont = []) :
    (q.phase = .body ∧ σ'.Q c = none) ∨ ∃ q', σ'.Q c = some q' ∧
      ((q'.phase.User ∧ ∃ n, D.Reaches n ∧ At D n q') ∨ q'.phase = .returned ∨ q'.phase = .completed ∨ (q'.phase = .delivered ∧ P.status ≠ none)) :=
  located hr hσ hq hu hc hk (designated_formed hd hb) (designated_callFree hd).2

/-- The same results for a program without status (B1.6): its control has no other place to be. -/
theorem located_plain {P : Program Θ Empty} {m : Mach} {c : Nat} {D : Plan Θ Empty} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ' : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}
    (hst : P.status = none) (hr : Run (Step P (.empty Θ) m) (.running σ) h (.running σ')) (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run D) (hk : q.kont = [])
    (hf : D.Formed [] false) (hfree : D.CallFree) :
    (q.phase = .body ∧ σ'.Q c = none) ∨ ∃ q', σ'.Q c = some q' ∧ ((q'.phase.User ∧ ∃ n, D.Reaches n ∧ At D n q') ∨ q'.phase = .returned ∨ q'.phase = .completed) := by
  obtain h | ⟨q', h₁, h | h | h | ⟨-, h⟩⟩ := located hr hσ hq hu hc hk hf hfree
  · exact .inl h
  · exact .inr ⟨q', h₁, .inl h⟩
  · exact .inr ⟨q', h₁, .inr (.inl h)⟩
  · exact .inr ⟨q', h₁, .inr (.inr h)⟩
  · exact absurd hst h

end Ern.ControlFlow
