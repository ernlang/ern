import Ern.ControlFlow.Description
import Ern.ControlFlow.Matching

/-!
# The selection of an indirect call (B6.6.2, step 1; B6.12.4; B6.14.1)

* `selection_kept`: the name that designates the code keeps its value while the site prepares its operands, whatever this preparation does. The function that the O6 enters is that of the entry that was read first (`call_enters`);
* `modular_selects`, `accepted_selects`: at each call that an accepted program reaches, the selection finds a function, with the presented signature, a verified contract and a private association that holds on the actual operands and state of the entry;
* `unselected_refused`: a call whose selection finds nothing has no request, and no accepted program reaches it. The requests before it are actual ones.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The binding of the selected code (B6.6.2, steps 1 and 2) -/

/-- The names that the designation of the code reads. -/
def Site.selector (s : Site Θ X) : List Nat := (s.fn.opd?.bind Opd.name?).toList

theorem spares_line {y : Nat} {C : Plan Θ X} (hC : C.Spares y) : ∀ {l : List (Head Θ X × Option Nat)}, (∀ e ∈ l, e.2 ≠ some y) → (Site.line l C).Spares y
  | [], _ => hC
  | e :: _, h => ⟨⟨h e (.head _), trivial, trivial⟩, spares_line hC fun e' he => h e' (.tail _ he)⟩

/-- **No step of the preparation binds the designation of the code** (B6.6.2, step 1; B4.4.1), the withdrawals of the protocol included. -/
theorem Site.spares_selector {s : Site Θ X} {g : Sig} (hf : s.Formed g) {y : Nat} (hy : y ∈ s.selector) : (s.plan g).Spares y ∧ (s.sealed g).Spares y := by
  obtain ⟨-, -, hi, -, he, -⟩ := hf
  have hint : ∀ x ∈ s.internal, some x ≠ some y := fun x hx e => hi x hx (Option.some.inj e ▸ List.mem_append_left _ hy)
  have harg : ∀ w ∈ s.args, w.held ∈ s.internal ∧ w.taken ∈ s.internal := fun w hw =>
    ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩), List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩)⟩
  have hev : ∀ w ∈ s.evals, w.eval.Spares y := fun w hw => he w hw y (List.mem_append_left _ hy)
  have hp : ∀ e ∈ s.protocol g, e.2 ≠ some y := by
    intro e h
    simp only [Site.protocol, List.mem_append, List.mem_map] at h
    rcases h with ⟨w, -, rfl⟩ | ⟨w, hw, rfl⟩ | ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · nofun
    · exact hint _ (harg w (List.mem_filter.1 hw).1).2
    · exact hint _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (List.of_mem_zip ht).1)))
    · exact hint _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem ht)))
  have hb : (s.beyond g).Spares y := ⟨trivial, spares_line (C := .call (s.call g)) trivial hp⟩
  have ha : (s.admitting (s.beyond g)).Spares y := by
    unfold Site.admitting
    split
    · exact hb
    · rename_i r hr
      exact ⟨hev { param := 0, eval := r, opd := .lit (.data []), held := 0, taken := 0 } (List.mem_append_right _ (by unfold Site.admitted; rw [hr]; exact .head _)), hb⟩
  have ho : ∀ l : List (Written Θ X), (∀ w ∈ l, w ∈ s.args) → (Site.operands g l (s.admitting (s.beyond g))).Spares y := by
    intro l
    induction l with
    | nil => exact fun _ => ha
    | cons w l ih =>
      intro hl
      refine ⟨hev w (List.mem_append_left _ (hl w (.head _))), spares_line (ih fun w' h => hl w' (.tail _ h)) fun e h => ?_⟩
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 h
      exact hint _ (harg w (hl w (.head _))).1
  have := ho s.args fun _ h => h
  exact ⟨this, ⟨by unfold ScopeDecl.names protocolRegion; exact List.not_mem_nil, fun _ h => nomatch h⟩, this⟩

/-- The control is at the level of the continuations `K`, or in regions of its own above them. -/
def Level (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop := ∃ N : List (Kont Θ X), (∀ κ ∈ N, ∀ I, κ ≠ .frame I) ∧ q.kont.map Kont.bare = N.map Kont.bare ++ K.map Kont.bare

theorem Within.level {y : Nat} {v : LVal} {K : List (Kont Θ X)} {q : Ctl Θ X} (h : Within y v K q) (hl : Level K q) : q.env y = some v := by
  obtain ⟨-, h | ⟨M, I, N, K', h₁, -, -, h₂⟩⟩ := h
  · exact h.1
  · obtain ⟨N', hN, h₃⟩ := hl
    rw [h₁, List.map_append, List.map_cons, List.map_append, h₂, ← List.cons_append, ← List.append_assoc] at h₃
    have h₄ := List.append_cancel_right h₃
    have : Kont.bare (.frame I) ∈ N'.map (Kont.bare (Θ := Θ) (X := X)) := by rw [← h₄]; simp
    obtain ⟨κ, hκ, e⟩ := List.mem_map.1 this
    cases κ with
    | frame J => exact absurd rfl (hN _ hκ J)
    | _ => cases e

/-- **The selected identity does not change while the site prepares** (B6.6.2, steps 1 to 7; B6.14.1). From the start of a formed site, on every prefix of its traversal, at its own level and whatever the operands have run, the designation of the code selects what it selected at first. A
traversal that is over has left the site. The preparation can replace the entry of the table that was read: the binding is a copy of its content, and no read comes with the call. -/
theorem selection_kept {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat} {s : Site Θ X} {g : Sig} (hf : s.Formed g) {σ : Config (Ctl Θ X)} {q : Ctl Θ X} {z : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ) h z) (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run (s.sealed g) ∨ q.cur = .run (s.plan g))
    {F : Func Θ X} (hF : P.select q.env s.fn = some F) :
    ((∀ x ∈ h, ∀ q', x.1.Q c = some q' → Level q.kont q' → P.select q'.env s.fn = some F) ∧ ∀ q', ctlAt c z = some q' → Level q.kont q' → P.select q'.env s.fn = some F) ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧ σ₁.Q c = some q₁ ∧ Beyond q.kont q₁ ∧
        ∀ x ∈ h₁, ∀ q', x.1.Q c = some q' → Level q.kont q' → P.select q'.env s.fn = some F := by
  cases hn : s.fn.opd?.bind Opd.name? with
  | none =>
    have key : ∀ e : Env, P.select e s.fn = some F := by
      intro e
      cases hfn : s.fn with
      | code f => rw [hfn] at hF; exact hF
      | held d sg => rw [hfn] at hF hn; cases d <;> first | exact hF | cases hn
    exact .inl ⟨fun _ _ _ _ _ => key _, fun _ _ _ => key _⟩
  | some y =>
    have hy : y ∈ s.selector := by unfold Site.selector; rw [hn]; exact .head _
    cases hfn : s.fn with
    | code f => rw [hfn] at hn; cases hn
    | held d sg =>
      rw [hfn] at hF hn
      obtain ⟨v, hv⟩ : ∃ v, q.env y = some v := by
        cases d <;> cases hn <;> (
          have h := (select_some.1 hF).1
          simp only [Callee.target, Opd.eval] at h
          cases hv : q.env y with
          | some v => exact ⟨v, rfl⟩
          | none => rw [hv] at h; cases h)
      have key : ∀ q', Within y v q.kont q' → Level q.kont q' → P.select q'.env (.held d sg) = some F := by
        intro q' hw hl
        have he := hw.level hl
        have : d.eval q'.env = d.eval q.env := by cases d <;> cases hn <;> simp only [Opd.eval, he, hv]
        rw [← hF]; simp only [Program.select, Callee.target, this]
      have hsp : ∀ p, q.cur = .run p → p.Spares y := fun p h => by rcases hc with e | e <;> rw [h] at e <;> cases e <;> first | exact (s.spares_selector hf hy).2 | exact (s.spares_selector hf hy).1
      obtain ⟨p, hp⟩ : ∃ p, q.cur = .run p := hc.elim (fun h => ⟨_, h⟩) fun h => ⟨_, h⟩
      rcases kept hE hr hσ hq hu hp (hsp p hp) hv with ⟨h₁, h₂⟩ | ⟨h₁, h₂, σ₁, q₁, e₁, e₂, -, e₃, e₄, e₅⟩
      · exact .inl ⟨fun x hx q' hq' => key q' (h₁ x hx q' hq'), fun q' hq' => key q' (h₂ q' hq')⟩
      · exact .inr ⟨h₁, h₂, σ₁, q₁, e₁, e₂, e₃, e₄, fun x hx q' hq' => key q' (e₅ x hx q' hq')⟩

/-! ## The entry of the selected function (B6.6.2, step 8) -/

/-- The O6 enters the function that the selection has found: the frame that it opens has its name, and its code runs. -/
theorem call_enters {P : Program Θ X} {q : Ctl Θ X} {cl : Call} {t : Func Θ X × Entering} {S : SC} {ps : List Nat} {s : UnitShape} {o : Obs} (hu : q.phase.User) (hc : q.cur = .run (.call cl))
    (ht : P.entering q.env cl = some t) : ∃ I q', resumeDone P q (result S (.enter ps s : Demand Θ) o).1 (result S (.enter ps s : Demand Θ) o).2 = q' ∧ q'.kont = .frame I :: q.kont ∧
      cl.fn.target q.env = some I.fn ∧ P.resolve I.fn = some t.1 ∧ q'.cur = .run (t.1.code S.A.length S.P.length t.2) :=
  have h := select_some.1 (entering_some.1 ht).1
  ⟨_, _, ctl_call hu hc ht, rfl, h.1, h.2.1, rfl⟩

section
variable {T : Table Θ Empty} {m : Mach} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {P : Program Θ Empty} {b : List (Layer Θ Empty)} {os : List (OpenCall Θ)} {q : Ctl Θ Empty} {st : Shared}

/-- What the selection of a call has given, at the point of its O6 (B6.12.4; B6.14.1): the function of the designation, its contract in the table under the presented signature, its verification, its private association in this state, and the public condition and the precondition on the actual operands. -/
def Selected (T : Table Θ Empty) (m : Mach) (P : Program Θ Empty) (c : Nat) (q : Ctl Θ Empty) (st : Shared) (cl : Call) : Prop :=
  ∃ (K : Pact Θ Empty) (F : Func Θ Empty) (t : Entering) (lam : K.Param), cl.fn.target q.env = some F.name ∧ P.entering q.env cl = some (F, t) ∧ cl.fn.presents K.sig ∧ T.pacts F.name = some K ∧
    Verified T (Ext.empty Θ) m K F ∧ T.assoc F.name c t st ∧ Admits (Θ := Θ) K.sig c t st ∧ K.pre lam c t st

theorem stands_selects (hT : D₀.Follows T) (hv : TableOK T m P) (h : Stands T m c D₀ Out₀ b os q st) {cl : Call} (hc : q.cur = .run (.call cl)) : Selected T m P c q st cl := by
  have key : ∀ {D : Dom Θ Empty} {fr : Prop} {Out : Outs D} {b : List (Layer Θ Empty)}, D.Follows T → HoldsAt D (Ext.empty Θ) m c fr Out b q st → Selected T m P c q st cl := by
    intro D fr Out b hT h
    obtain ⟨K, F, t, lam, B, O₁, h₁, h₂, hV, hen, had, hpre, -⟩ := call_point hT hv h hc
    have hs := select_some.1 (entering_some.1 hen).1
    exact ⟨K, F, t, lam, hs.1, hen, hV.sig ▸ hs.2.2, h₁, hV, h₂, had, hpre⟩
  cases h with
  | entry _ h => exact key hT h
  | body h₁ h₂ _ _ _ h₆ _ => subst h₂; exact key h₁.pacts h₆
  | sent _ _ h => rw [h] at hc; cases hc

/-- **The selections of a derived control** (B6.12.4; B6.14.1), nested calls included: `modular_run`, at each call that it reaches. -/
theorem modular_selects (hdd : DDSound Θ.ks.toK) {A : D₀.Fact} {p : Plan Θ Empty} {σ₀ σ : Config (Ctl Θ Empty)} (h₀ : Launched P m c D₀ Out₀ A p σ₀) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h (.running σ)) (hR : Respects (D₀.at []) c h (.running σ)) (hρ : Enrolled D₀.cast P c h) (hq : σ.Q c = some q) (hu : q.phase.User) {cl : Call} (hc : q.cur = .run (.call cl)) :
    Selected D₀.table m P c q σ.st cl := by
  obtain ⟨os, hi, -⟩ := modular_run hdd h₀.backed h₀.holding hr hR hρ
  exact stands_selects D₀.follows h₀.backed (((hi.stands q hq).resolve_right fun h => by rcases h.1 with h | h | h <;> rw [h] at hu <;> exact hu).2) hc

/-- **The selections of an accepted program** (B6.12.4; B6.14.1): each call that a prefix reaches, at any depth, has found its function, with an association that holds at the point of use. -/
theorem accepted_selects {D : Dom Θ Empty} (hS : SafeAccepted D (Ext.empty Θ) m P) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) (hq : σ.Q 0 = some q) (hu : q.phase.User) {cl : Call} (hc : q.cur = .run (.call cl)) : Selected D.table m P 0 q σ.st cl := by
  obtain ⟨B, A, C, Out, O, hB, hj, -, -, hO⟩ := hS.checked
  have halone := alone_run hr hone fun σ h d hd => by rcases h with h | h <;> cases h; exact ite_eq_right hd
  rcases accepted_split hS.formed ⟨hS.verified, hS.undertaken⟩ hB hj hO hr with ⟨n, st, rfl, hp, hn⟩ | ⟨σ₁, h₀, h₁, rfl, hL, hr₁⟩
  · obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
  · exact modular_selects hS.formed.disjoint hL hr₁ (respects_alone fun x hx => halone.1 x (List.mem_append_right _ hx)) hone.right.enrolled hq hu hc

/-- **A call whose selection finds nothing has no request** (B6.14.1; B1.2): it is neither a rejection of the kernel nor a failure. -/
theorem unselected_silent {q : Ctl Θ X} {P : Program Θ X} (hu : q.phase.User) {cl : Call} (hc : q.cur = .run (.call cl)) (hn : P.select q.env cl.fn = none) : request P q = none := by
  have : P.entering q.env cl = none := by unfold Program.entering; rw [hn]; rfl
  obtain ⟨ph, env, pay, cur, k, nx⟩ := q
  simp only at hc this; subst hc
  cases ph <;> first | exact hu.elim | (simp only [request, this]; rfl)

/-- **No accepted program reaches such a call** (B6.14.1): the prefix before it is an actual one, and the acceptance is refused for the absence of the selection. -/
theorem unselected_refused {D : Dom Θ Empty} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hone : Unlaunched h) (hq : σ.Q 0 = some q)
    (hu : q.phase.User) {cl : Call} (hc : q.cur = .run (.call cl)) (hn : P.select q.env cl.fn = none) : ¬ SafeAccepted D (Ext.empty Θ) m P := fun hS => by
  obtain ⟨_, _, _, _, -, h, -⟩ := accepted_selects hS hr hone hq hu hc
  rw [(entering_some.1 h).1] at hn; cases hn

end

end Ern.ControlFlow
