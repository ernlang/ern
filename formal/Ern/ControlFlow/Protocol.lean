import Ern.ControlFlow.Hidden

/-!
# The authorities of the protocol of a site (B4.4.1–3, B4.5.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.4.1–4, B4.5.1. `SiteInv` is what holds at each configuration between the start of an
occurrence of a site and its O6: the stages done and the stages left, and, for each authority that the protocol has taken,
its internal name, its designation, the frame that holds it, its mode and its leaves, that no authority derives from it, and
that no control names it but through its internal name.

* `site_inv_step`: every transition of every context keeps it, the nested calls included, up to the call or to a transfer that leaves
  the site;
* `site_run`: so on every prefix;
* `protocol_apart`: at the O6 the yielded authorities are pairwise distinct and none is in the origin chain of another one, that of
  the result and the implicit accesses included (B4.5.1). It is a property of the elaborated site: the kernel accepts the yield of
  an authority with one that derives from it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The stages done -/

section
variable {X : Type}

/-- The name that a stage gives to the authority it takes. -/
def SiteStage.makes : SiteStage Θ X → Option Nat
  | .ask _ x => x
  | _ => none

/-- An authority of the protocol has been taken by the stage `t`, under the name `x` with the mode `md`, on the operand `o`. -/
def Takes (t : SiteStage Θ X) (x : Nat) (o : Opd) (md : Mode) : Prop := t = .ask (.derive o md) (some x)

/-- The stage `t` ends the reservation named `x`. -/
def EndsName (t : SiteStage Θ X) (x : Nat) : Prop := t = .ask (.release (.var x)) none

/-- What the evaluation of the operands of a site leaves alone: its internal names, with the values `v`. -/
def Site.own (s : Site Θ X) (v : Env) : Own := ⟨s.internal, v, fun _ => False, fun _ => False⟩

/-- Every stage that takes an authority before the evaluation of an operand takes an `Observe` (B4.4.1, B4.4.3): the replacements and
the authority of the result come after the last operand. -/
theorem early_observes {g : Sig} {s : Site Θ X} {done l : List (SiteStage Θ X)} {w : Written Θ X}
    (h : s.stages g = done ++ .eval w :: l) {x : Nat} {o : Opd} {md : Mode} (ht : (.ask (.derive o md) (some x) : SiteStage Θ X) ∈ done) :
    md = .observe := by
  have hlate : ∀ t ∈ s.late g, ∀ w', t ≠ .eval w' := fun t ht w' e => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 ht; cases e
  have hmem : (.ask (.derive o md) (some x) : SiteStage Θ X) ∈ s.early g := by
    unfold Site.stages at h
    rcases List.append_eq_append_iff.1 h with ⟨r, h₁, h₂⟩ | ⟨r, h₁, h₂⟩
    · -- the evaluation would come after the boundary
      cases r with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at h₂; cases h₂.1
      | cons t r =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        exact absurd rfl (hlate (.eval w) (by rw [h₂.2]; simp) w)
    · rw [h₁]; exact List.mem_append_left _ ht
  replace hmem := (List.mem_append.1 hmem).resolve_right fun h => by obtain ⟨_, -, e⟩ := List.mem_map.1 h; cases e
  obtain ⟨w', -, ht⟩ := List.mem_flatMap.1 hmem
  rcases List.mem_cons.1 ht with h | ht
  · cases h
  · obtain ⟨h', hh, he⟩ := List.mem_map.1 ht
    unfold Site.reserve at hh
    split at hh
    · cases hh
    · simp only [Option.toList_some, List.mem_singleton] at hh; subst hh; cases he; rfl

end

/-! ## The invariant -/

section
variable {P : Program Θ Empty} {m : Mach}

/-- Where the control of a site is, with the stages `l` left, and which identities its bindings name (B4.4.1–3): `R` is the set of the
identities that it may name, and `v` the values of the internal names. -/
inductive SitePos (R : IdSet) (O : Own) (C : Plan Θ Empty) (K : List (Kont Θ Empty)) : List (SiteStage Θ Empty) → Ctl Θ Empty → Prop where
  | start {l q} : q.cur = .run (staging l C) → q.kont.map Kont.bare = K.map Kont.bare → EnvIn R O q.env → PayIn R q.pay → SitePos R O C K l q
  | inside {w l q} : q.Inside R O (.seq (staging l C) :: K) → SitePos R O C K (.eval w :: l) q
  | asking {h x l q} : q.cur = .run (.op h x .skip .skip) → q.kont.map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare →
      EnvIn R O q.env → PayIn R q.pay → SitePos R O C K (.ask h x :: l) q
  | passed {l q} : q.cur = .run .skip → q.kont.map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare → EnvIn R O q.env →
      PayIn R q.pay → SitePos R O C K l q

/-- The authorities `au` that the protocol has taken are hidden from the controls. -/
abbrev shownBut (S : SC) (au : List (Nat × Nat)) : IdSet := shown S (fun a => a ∈ au.map (·.2)) fun _ => False

/-- The configuration is inside an occurrence of the site `s`, for the signature `g`, in context `c` above the continuations `K`, with
the stages `done` done and the stages `l` left. The authorities that its protocol has taken are `au`, each with its internal name;
`v` gives the values of the internal names; `f` is the frame of the activation and `B` the frames below those of the open calls
of `K`; `R₀` contains the identities that existed when the site started. -/
structure SiteInv (g : Sig) (s : Site Θ Empty) (c : Nat) (K : List (Kont Θ Empty)) (f : Nat) (B : List Nat) (N M : Nat)
    (done l : List (SiteStage Θ Empty)) (au : List (Nat × Nat)) (v : Env) (σ : Config (Ctl Θ Empty)) : Prop where
  stages : s.stages g = done ++ l
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  top : ∃ B', (framesOf K).map (·.frame) ++ B = f :: B'
  grown : N ≤ σ.st.S.A.length ∧ M ≤ σ.st.S.P.length
  pos : ∃ q, σ.Q c = some q ∧ q.phase.User ∧ σ.st.S.stk c = q.calls ++ B ∧
    SitePos (shownBut σ.st.S au) (s.own v) (.call (s.call g)) K l q
  others : OthersIn (shownBut σ.st.S au) c σ
  names : au.map (·.1) = done.filterMap SiteStage.makes
  distinct : (au.map (·.2)).Nodup
  taken : ∀ e ∈ au, N ≤ e.2 ∧ e.2 < σ.st.S.A.length ∧ Childless σ.st.S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧
    v e.1 = some (.desig e.2 p) ∧ p < σ.st.S.P.length ∧
    ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth σ.st.S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region σ.st.S p)
  unstored : ∀ e ∈ au, ∀ l, ¬ HeldBy σ.st.S e.2 l

/-- The read of a pointer field gives none of the authorities that no place holds (B4.4.3; B6.3.5): it reveals no reservation that is due, and no replacement that a frame keeps. -/
theorem open_but {S : SC} {au : List (Nat × Nat)} (hu : ∀ e ∈ au, ∀ l, ¬ HeldBy S e.2 l) : Open S (shownBut S au) :=
  open_free fun x l hx hm => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact hu e he l hx

/-- A request that names shown identities only names no authority of the protocol. -/
theorem Demand.Inside.not_names {S : SC} {au : List (Nat × Nat)} {d : Demand Θ} (hd : d.Inside (shownBut S au)) {e : Nat × Nat} (he : e ∈ au) :
    ¬ d.Names e.2 ∧ ¬ d.Derives e.2 := hd.not_named fun h => h.2 (List.mem_map_of_mem he)

/-- A request that names shown identities only stores no authority of the protocol. -/
theorem Demand.Inside.not_install {S : SC} {au : List (Nat × Nat)} {d : Demand Θ} (hd : d.Inside (shownBut S au)) {e : Nat × Nat} (he : e ∈ au) : ∀ a p, d ≠ .install e.2 a p :=
  fun _ _ h => (hd.not_names he).1 (h ▸ rfl)

/-- **The authorities taken by a site stay as they are through a request that neither names them nor derives from them** (B4.4.3): of another
context, of a nested call, or of the evaluation of an operand. -/
theorem taken_kept {c' f N : Nat} {done : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env} {d : Demand Θ} {st st' : Shared}
    {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c' d st o w st') (hd : ∀ e ∈ au, ¬ d.Names e.2 ∧ ¬ d.Derives e.2) (hus : ∀ e ∈ au, ∀ l, ¬ HeldBy st.S e.2 l) (hf : f ∈ st'.S.frames)
    (hfree : (st.S.view c').top = f → ∀ p a, d = .free p a → ∀ t ∈ done, ∀ x o md, Takes t x o md → md = .observe)
    (h : ∀ e ∈ au, N ≤ e.2 ∧ e.2 < st.S.A.length ∧ Childless st.S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧
      v e.1 = some (.desig e.2 p) ∧ p < st.S.P.length ∧
      ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth st.S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region st.S p)) :
    ∀ e ∈ au, N ≤ e.2 ∧ e.2 < st'.S.A.length ∧ Childless st'.S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧
      v e.1 = some (.desig e.2 p) ∧ p < st'.S.P.length ∧
      ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth st'.S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region st'.S p) := by
  intro e he
  obtain ⟨h₁, h₂, h₃, t, ht, o', md, p, h₄, h₅, h₆, h₇⟩ := h e he
  have hc : Counted st.S st'.S := (lrun_counted (succ_trace hs).restricted.run).1
  have hn := hd e he
  refine ⟨h₁, Nat.lt_of_lt_of_le h₂ hc.auths, childless_step hs h₃ hn.2 (fun _ _ _ hg => let ⟨l, h⟩ := guardOf_stored hg; hus e he l h), t, ht, o', md, p, h₄, h₅, Nat.lt_of_lt_of_le h₆ hc.places, fun hne => ?_⟩
  obtain ⟨ls, hh, hl⟩ := h₇ hne
  refine ⟨ls, (keeps_auth hk hs hh h₃ hn.1 (fun p' a hd' hm htop => ?_) hf).1, fun l => (hl l).trans (succ_region hk hs h₆ l).symm⟩
  have := hfree htop p' a hd' t ht _ _ _ h₄
  rw [this] at hm; cases hm

/-- The same for a request that names shown identities only. -/
theorem taken_step {c' f N : Nat} {done : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env} {d : Demand Θ} {st st' : Shared}
    {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c' d st o w st') (hd : d.Inside (shownBut st.S au)) (hus : ∀ e ∈ au, ∀ l, ¬ HeldBy st.S e.2 l) (hf : f ∈ st'.S.frames)
    (hfree : (st.S.view c').top = f → ∀ p a, d = .free p a → ∀ t ∈ done, ∀ x o md, Takes t x o md → md = .observe)
    (h : ∀ e ∈ au, N ≤ e.2 ∧ e.2 < st.S.A.length ∧ Childless st.S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧
      v e.1 = some (.desig e.2 p) ∧ p < st.S.P.length ∧
      ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth st.S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region st.S p)) :
    ∀ e ∈ au, N ≤ e.2 ∧ e.2 < st'.S.A.length ∧ Childless st'.S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧
      v e.1 = some (.desig e.2 p) ∧ p < st'.S.P.length ∧
      ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth st'.S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region st'.S p) :=
  taken_kept hk hs (fun _ he => hd.not_names he) hus hf hfree h

/-- What a site needs of its operands (B4.4.1–2; B3.2.1): the evaluations, the preparation of the entry and the designations name identities that exist when it starts,
and the evaluations forge no designation. -/
structure Site.Names (s : Site Θ Empty) (R : IdSet) : Prop where
  eval : ∀ w ∈ s.evals, w.eval.Inside R .none
  opd : ∀ w ∈ s.args, w.opd.Inside R .none
  implicit : ∀ t ∈ s.implicit, t.opd.Inside R .none
  dest : ∀ t ∈ s.dest, t.opd.Inside R .none

theorem Opd.Inside.owned {R : IdSet} {O : Own} {o : Opd} (h : o.Inside R .none) (hn : ∀ x ∈ O.names, o.Avoids x) : o.Inside R O := by
  cases o with
  | lit => exact h
  | var y | nth y => exact fun hy => hn y hy rfl

/-- A mute head whose exempt operands are those of nobody is in the set. -/
theorem Head.Owned.plain {X : Type} {R : IdSet} {h : Head Θ X} (hh : h.Inside R .none ∨ h.Owned R .none) : h.Inside R .none :=
  hh.elim id fun hh => hh.1.inside fun o ho => (hh.2 o ho).resolve_right id

private theorem inside_owned {X : Type} {R : IdSet} {p : Plan Θ X} : ∀ {O : Own}, p.Inside R .none → (∀ x ∈ O.names, p.Avoids x ∧ p.Spares x) → p.Inside R O := by
  have scope : ∀ {O : Own} {d : ScopeDecl}, d.Inside R .none → (∀ x ∈ O.names, d.Avoids x ∧ d.Spares x) → d.Inside R O := fun h hn =>
    ⟨h.parts, fun u hu => .inr (((h.unit u hu).resolve_left id).imp (fun h => h.owned fun x hx => ((hn x hx).1.1 u hu).1)
        fun h => h.owned fun x hx => ((hn x hx).1.1 u hu).2),
      fun e he => by
        have h₁ := h.ends e he
        have h₂ := fun x hx => (hn x hx).1.2 e he
        cases h' : e.2 <;> rw [h'] at h₁ h₂ <;> exact Opd.Inside.owned h₁ h₂,
      fun x hx => (hn x hx).2⟩
  induction p with
  | skip | trap => exact fun _ _ => trivial
  | op h x q r iq ir =>
    intro O hp hn
    have hh := Head.Owned.plain hp.1
    exact ⟨.inl ⟨fun o ho => (hh.opds o ho).owned fun x hx => (hn x hx).1.1 o ho, hh.lits, hh.honest⟩,
      fun y hy => (hn y hy).2.1, iq hp.2.2.1 fun x hx => ⟨(hn x hx).1.2.1, (hn x hx).2.2.1⟩,
      ir hp.2.2.2 fun x hx => ⟨(hn x hx).1.2.2, (hn x hx).2.2.2⟩⟩
  | seq q r iq ir | edge _ q r iq ir =>
    exact fun hp hn => ⟨iq hp.1 fun x hx => ⟨(hn x hx).1.1, (hn x hx).2.1⟩, ir hp.2 fun x hx => ⟨(hn x hx).1.2, (hn x hx).2.2⟩⟩
  | cond _ q r iq ir =>
    exact fun hp hn => ⟨hp.1, iq hp.2.1 fun x hx => ⟨(hn x hx).1.2.1, (hn x hx).2.1⟩, ir hp.2.2 fun x hx => ⟨(hn x hx).1.2.2, (hn x hx).2.2⟩⟩
  | loop q iq => exact fun hp hn => iq hp hn
  | block ℓ x q iq => exact fun hp hn => ⟨fun y hy => (hn y hy).2.1, iq hp.2 fun x hx => ⟨(hn x hx).1, (hn x hx).2.2⟩⟩
  | exit w o => exact fun hp hn e he => (hp e he).owned fun x hx => (hn x hx).1 e he
  | scope d q iq => exact fun hp hn => ⟨scope hp.1 fun x hx => ⟨(hn x hx).1.1, (hn x hx).2.1⟩, iq hp.2 fun x hx => ⟨(hn x hx).1.2, (hn x hx).2.2⟩⟩
  | intro y o => exact fun hp hn => ⟨fun hy => (hn y hy).2 rfl, hp.2.owned fun x hx => (hn x hx).1⟩
  | register d q iq =>
    exact fun hp hn => ⟨fun e he => ⟨fun hy => (hn _ hy).2.1.1 (List.mem_map_of_mem he), (hp.1 e he).2.owned fun x hx => (hn x hx).1.1 e he⟩,
      scope hp.2.1 fun x hx => ⟨(hn x hx).1.2.1, (hn x hx).2.1.2⟩, iq hp.2.2 fun x hx => ⟨(hn x hx).1.2.2, (hn x hx).2.2⟩⟩
  | call cl => exact fun hp hn o ho => (hp o ho).owned fun x hx => (hn x hx).1 o ho
  | launch cl x => exact fun hp hn => ⟨fun y hy => (hn y hy).2, fun o ho => (hp.2 o ho).owned fun x hx => (hn x hx).1 o ho⟩

/-- A plan that neither reads nor binds the owned names is in the same set for their owner. -/
theorem Plan.Inside.owned {X : Type} {R : IdSet} {O : Own} : ∀ {p : Plan Θ X}, p.Inside R .none →
    (∀ x ∈ O.names, p.Avoids x ∧ p.Spares x) → p.Inside R O := fun h hn => inside_owned h hn

/-! ## One transition -/

/-- A transition of a control that has no request is a local step. -/
theorem step_local {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (hr : request P q = none) :
    ∃ q', tauStep q = some q' ∧ σ'.Q a.ctx = some q' ∧ σ'.st = σ.st := by
  cases h with
  | tau hq₀ ht => cases Option.some.inj (hq₀.symm.trans hq); exact ⟨_, ht, setAt_same .., rfl⟩
  | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr₀; cases hr₀
  | failed => exact (by assumption : Empty).elim
  | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hu; exact hu.elim

/-- A transition of a control at an operation, or at another request, performs it. The control resumes, unless its evaluation is complete: a created context is then over (B7.11). -/
theorem step_request {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (ht : tauStep q = none) :
    ∃ d o, request P q = some (.core d) ∧ Succ a.ctx d σ.st o (result σ.st.S d o) σ'.st ∧
      ((q.cur = .run .skip → q.kont ≠ []) → σ'.Q a.ctx = some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2)) := by
  cases h with
  | tau hq₀ ht₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [ht] at ht₀; cases ht₀
  | failed => exact (by assumption : Empty).elim
  | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hu; exact hu.elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core d' =>
      have hnext := next_core hr hout (st := out.st)
      obtain ⟨res, hs, -⟩ := hout
      have hres := hs.2.2.2.2.2
      subst hres
      refine ⟨d', o, hr, hs, fun hne => hnext.trans (ite_eq_right fun h => ?_)⟩
      have : d' = .finish := by cases d' <;> first | rfl | cases h
      subst this
      exact hne (finish_end hr).2.1 (finish_end hr).2.2

/-- A transition keeps the shared components, or performs the request of its control, which goes on unless its evaluation is complete. -/
theorem step_effect {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hq : σ.Q a.ctx = some q) : ((q.cur = .run .skip → q.kont ≠ []) → ∃ q', σ'.Q a.ctx = some q') ∧
      (σ'.st = σ.st ∨ ∃ d o, request P q = some (.core d) ∧ Succ a.ctx d σ.st o (result σ.st.S d o) σ'.st) := by
  cases h with
  | tau => exact ⟨fun _ => ⟨_, setAt_same ..⟩, .inl rfl⟩
  | complete => exact ⟨fun _ => ⟨_, setAt_same σ.Q 0 _⟩, .inl rfl⟩
  | failed => exact (by assumption : Empty).elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core d' =>
      have hnext := next_core hr hout (st := out.st)
      obtain ⟨res, hs, -⟩ := hout
      have hres := hs.2.2.2.2.2
      subst hres
      refine ⟨fun hne => ⟨_, hnext.trans (ite_eq_right fun h => ?_)⟩, .inr ⟨d', o, hr, hs⟩⟩
      have : d' = .finish := by cases d' <;> first | rfl | cases h
      subst this
      exact hne (finish_end hr).2.1 (finish_end hr).2.2

/-- User code whose continuations are not empty stays in its phase. -/
theorem phase_next {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q q' : Ctl Θ Empty} (hσ : ControlLive σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (hk : q.kont ≠ [])
    (hq' : σ'.Q a.ctx = some q') : q'.phase = q.phase := by
  rcases step_move (Ext.empty_lawful m) hσ h hq hu.begun with ⟨hn, -⟩ | ⟨-, q₁, hm, h₁⟩
  · exact absurd rfl hn
  · rw [h₁ _ hq']
    generalize eventOf q σ.st.S a = ev at hm
    cases hm <;> first | rfl | exact absurd rfl hk | exact hu.elim

theorem calls_bare {X : Type} : ∀ {k k' : List (Kont Θ X)}, k.map Kont.bare = k'.map Kont.bare →
    (framesOf k).map (·.frame) = (framesOf k').map (·.frame)
  | [], [], _ => rfl
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | κ :: k, κ' :: k', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have := calls_bare h.2
    cases κ <;> cases κ' <;> first
      | exact this
      | (cases h.1; done)
      | (simp only [Kont.bare, Kont.frame.injEq, Invocation.mk.injEq] at h
         simp only [framesOf, List.map_cons, this, List.cons.injEq, and_true]; exact h.1.1)

/-- The stages that ask something, and what they ask (B4.4.1–2). -/
theorem ask_form {g : Sig} {s : Site Θ Empty} {h : Head Θ Empty} {x : Option Nat} (hm : .ask h x ∈ s.stages g) :
    (∃ o md y, h = .derive o md ∧ x = some y ∧ y ∈ s.internal ∧
      ((∃ w ∈ s.args, o = w.opd) ∨ (∃ t ∈ s.implicit, o = t.opd) ∨ ∃ t ∈ s.dest, o = t.opd)) ∨
      ∃ w ∈ s.args, h = .release (.var w.held) ∧ x = none ∧ (Site.reserve g w).isSome := by
  have arg : ∀ w ∈ s.args, w.held ∈ s.internal ∧ w.taken ∈ s.internal := fun w hw =>
    ⟨List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩), List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩)⟩
  have hrep : ∀ w ∈ s.replaced g, w ∈ s.args ∧ (Site.reserve g w).isSome := fun w hw => by
    obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hw
    refine ⟨h₁, ?_⟩
    unfold Site.reserve
    split
    · rename_i h₃; rw [h₃] at h₂; cases h₂
    · rfl
  rcases List.mem_append.1 hm with hm | hm
  · replace hm := (List.mem_append.1 hm).resolve_right fun h => by obtain ⟨_, -, e⟩ := List.mem_map.1 h; cases e
    obtain ⟨w, hw, hm⟩ := List.mem_flatMap.1 hm
    rcases List.mem_cons.1 hm with hm | hm
    · cases hm
    · obtain ⟨h', hh, he⟩ := List.mem_map.1 hm
      cases he
      unfold Site.reserve at hh
      split at hh
      · cases hh
      · simp only [Option.toList_some, List.mem_singleton] at hh; subst hh
        exact .inl ⟨_, _, _, rfl, rfl, (arg w hw).1, .inl ⟨w, hw, rfl⟩⟩
  · rcases List.mem_cons.1 hm with hm | hm
    · cases hm
    · obtain ⟨⟨h', x'⟩, hh, he⟩ := List.mem_map.1 hm
      cases he
      simp only [Site.protocol, List.mem_append, List.mem_map, Prod.mk.injEq] at hh
      rcases hh with ⟨w, hw, rfl, rfl⟩ | ⟨w, hw, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩
      · exact .inr ⟨w, (hrep w hw).1, rfl, rfl, (hrep w hw).2⟩
      · exact .inl ⟨_, _, _, rfl, rfl, (arg w (hrep w hw).1).2, .inl ⟨w, (hrep w hw).1, rfl⟩⟩
      · have := (List.of_mem_zip ht).1
        exact .inl ⟨_, _, _, rfl, rfl, List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem this)), .inr (.inl ⟨t.1, this, rfl⟩)⟩
      · have : t ∈ s.dest := by simpa using ht
        exact .inl ⟨_, _, _, rfl, rfl, List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem ht)), .inr (.inr ⟨t, this, rfl⟩)⟩

/-- Two elements of a list with the same image are the same one, if the images are distinct. -/
theorem nodup_inj {α β : Type} {f : α → β} {a b : α} : ∀ {l : List α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | [], _, h, _, _ => nomatch h
  | z :: l, hnd, h₁, h₂, h₃ => by
    obtain ⟨hz, hnd⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 h₁ with e₁ | h₁ <;> rcases List.mem_cons.1 h₂ with e₂ | h₂
    · rw [e₁, e₂]
    · exact absurd (List.mem_map.2 ⟨b, h₂, by rw [← h₃, e₁]⟩) hz
    · exact absurd (List.mem_map.2 ⟨a, h₁, by rw [h₃, e₂]⟩) hz
    · exact nodup_inj hnd h₁ h₂ h₃

/-- The reservation of an operand has a name, and a head (B4.4.1). -/
theorem reserve_early {g : Sig} {s : Site Θ Empty} {t : SiteStage Θ Empty} (ht : t ∈ s.early g) {h : Head Θ Empty} {x : Option Nat}
    (he : t = .ask h x) : ∃ w ∈ s.args, Site.reserve g w = some h ∧ x = some w.held := by
  replace ht := (List.mem_append.1 ht).resolve_right fun h => by obtain ⟨_, -, e⟩ := List.mem_map.1 h; rw [he] at e; cases e
  obtain ⟨w, hw, ht⟩ := List.mem_flatMap.1 ht
  rcases List.mem_cons.1 ht with e | ht
  · rw [he] at e; cases e
  · obtain ⟨h', hh, e⟩ := List.mem_map.1 ht
    rw [he] at e; cases e
    exact ⟨w, hw, by simpa using hh, rfl⟩

theorem mem_early {g : Sig} {s : Site Θ Empty} {w : Written Θ Empty} (hw : w ∈ s.args) {h : Head Θ Empty} (hr : Site.reserve g w = some h) :
    .ask h (some w.held) ∈ s.early g :=
  List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, List.mem_cons_of_mem _ (List.mem_map.2 ⟨h, by simp [hr], rfl⟩)⟩)

/-- A reservation is taken before the stage that ends it (B4.4.2). -/
theorem ended_made {g : Sig} {s : Site Θ Empty} {done l : List (SiteStage Θ Empty)} {x : Nat}
    (h : s.stages g = done ++ .ask (.release (.var x)) none :: l) : x ∈ done.filterMap SiteStage.makes := by
  have hm : (.ask (.release (.var x)) none : SiteStage Θ Empty) ∈ s.stages g := by rw [h]; simp
  rcases ask_form hm with ⟨_, _, _, h', -⟩ | ⟨w, hw, h', -, hr⟩
  · cases h'
  · cases h'
    obtain ⟨hd, hr⟩ := Option.isSome_iff_exists.1 hr
    refine List.mem_filterMap.2 ⟨.ask hd (some w.held), ?_, rfl⟩
    have hsub : ∀ t ∈ s.early g, t ∈ done := by
      unfold Site.stages at h
      rcases List.append_eq_append_iff.1 h with ⟨r, h₁, -⟩ | ⟨r, h₁, h₂⟩
      · rw [h₁]; exact fun t ht => List.mem_append_left _ ht
      · cases r with
        | nil => rw [List.append_nil] at h₁; rw [h₁]; exact fun _ => id
        | cons t r =>
          simp only [List.cons_append, List.cons.injEq] at h₂
          obtain ⟨_, -, -, e⟩ := reserve_early (g := g) (s := s) (by rw [h₁]; simp) h₂.1.symm
          cases e
    exact hsub _ (mem_early hw hr)

private theorem pairs_nodup : ∀ {l : List (Written Θ Empty)}, (l.flatMap fun w => [w.held, w.taken]).Nodup →
    (l.map (·.held)).Nodup ∧ (l.map (·.taken)).Nodup ∧ ∀ w ∈ l, ∀ w' ∈ l, w.held ≠ w'.taken
  | [], _ => ⟨.nil, .nil, nofun⟩
  | w :: l, h => by
    rw [List.flatMap_cons] at h
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.1 h
    obtain ⟨i₁, i₂, i₃⟩ := pairs_nodup h₂
    have hne : w.held ≠ w.taken := by simpa using (List.nodup_cons.1 h₁).1
    have out : ∀ w' ∈ l, ∀ y ∈ [w.held, w.taken], y ≠ w'.held ∧ y ≠ w'.taken := fun w' hw' y hy =>
      ⟨h₃ y hy _ (List.mem_flatMap.2 ⟨w', hw', by simp⟩), h₃ y hy _ (List.mem_flatMap.2 ⟨w', hw', by simp⟩)⟩
    refine ⟨List.nodup_cons.2 ⟨fun hm => ?_, i₁⟩, List.nodup_cons.2 ⟨fun hm => ?_, i₂⟩, ?_⟩
    · obtain ⟨w', hw', e⟩ := List.mem_map.1 hm; exact (out w' hw' _ (by simp)).1 e.symm
    · obtain ⟨w', hw', e⟩ := List.mem_map.1 hm; exact (out w' hw' _ (by simp)).2 e.symm
    · intro w₁ hw₁ w₂ hw₂
      rcases List.mem_cons.1 hw₁ with e₁ | hw₁ <;> rcases List.mem_cons.1 hw₂ with e₂ | hw₂
      · rw [e₁, e₂]; exact hne
      · rw [e₁]; exact (out w₂ hw₂ _ (by simp)).2
      · rw [e₂]; exact fun e => (out w₁ hw₁ _ (by simp)).1 e.symm
      · exact i₃ w₁ hw₁ w₂ hw₂

/-- The names of the authorities taken by the stages of a site are distinct (B3.2.1). -/
theorem makes_nodup {g : Sig} {s : Site Θ Empty} (hin : s.internal.Nodup) : ((s.stages g).filterMap SiteStage.makes).Nodup := by
  have hearly : (s.early g).filterMap SiteStage.makes = (s.args.filter fun w => (Site.reserve g w).isSome).map (·.held) := by
    have ha : (s.admitted.map SiteStage.eval).filterMap SiteStage.makes = [] := by unfold Site.admitted; cases s.admission <;> rfl
    unfold Site.early
    rw [List.filterMap_append, ha, List.append_nil]
    generalize s.args = l
    induction l with
    | nil => rfl
    | cons w l ih =>
      rw [List.flatMap_cons, List.filterMap_append, ih, List.filter_cons]
      cases Site.reserve g w <;> simp [SiteStage.makes, List.filterMap_cons]
  have hlate : (s.late g).filterMap SiteStage.makes = (s.replaced g).map (·.taken) ++
      ((s.implicit.zip g.implicit).map (·.1.name) ++ s.dest.toList.map (·.name)) := by
    have h₀ : ∀ {α : Type} (l : List α) (f : α → Head Θ Empty), (l.map fun a => (.ask (f a) none : SiteStage Θ Empty)).filterMap SiteStage.makes = [] :=
      fun l f => by induction l <;> simp_all [SiteStage.makes, List.filterMap_cons]
    have h₁ : ∀ {α : Type} (l : List α) (f : α → Head Θ Empty) (x : α → Nat),
        (l.map fun a => (.ask (f a) (some (x a)) : SiteStage Θ Empty)).filterMap SiteStage.makes = l.map x :=
      fun l f x => by induction l <;> simp_all [SiteStage.makes]
    unfold Site.late Site.protocol
    simp only [List.map_append, List.map_map, Function.comp_def, List.filterMap_append, h₀, h₁, List.nil_append]
  unfold Site.internal at hin
  obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.1 hin
  obtain ⟨h₄, h₅, h₆⟩ := pairs_nodup h₁
  obtain ⟨h₇, h₈, h₉⟩ := List.nodup_append.1 h₂
  have hzip : ((s.implicit.zip g.implicit).map (·.1.name)).Sublist (s.implicit.map (·.name)) := by
    generalize g.implicit = l'
    generalize s.implicit = l
    induction l generalizing l' with
    | nil => simp
    | cons a l ih => cases l' <;> simp [ih]
  have hrep : ∀ w ∈ s.replaced g, w ∈ s.args := fun w hw => (List.mem_filter.1 hw).1
  have harg : ∀ w ∈ s.args, w.held ∈ s.args.flatMap (fun w => [w.held, w.taken]) ∧ w.taken ∈ s.args.flatMap fun w => [w.held, w.taken] :=
    fun w hw => ⟨List.mem_flatMap.2 ⟨w, hw, by simp⟩, List.mem_flatMap.2 ⟨w, hw, by simp⟩⟩
  have hrest : ∀ y ∈ (s.implicit.zip g.implicit).map (·.1.name) ++ s.dest.toList.map (·.name),
      y ∈ s.implicit.map (·.name) ++ s.dest.toList.map (·.name) := fun y hy =>
    (List.mem_append.1 hy).elim (fun h => List.mem_append_left _ (hzip.subset h)) (List.mem_append_right _)
  unfold Site.stages
  rw [List.filterMap_append, List.filterMap_cons, hearly, hlate]
  refine List.nodup_append.2 ⟨h₄.sublist (List.filter_sublist.map _), List.nodup_append.2 ⟨h₅.sublist (List.filter_sublist.map _),
    List.nodup_append.2 ⟨h₇.sublist hzip, h₈, fun a ha b hb => h₉ a (hzip.subset ha) b hb⟩, fun a ha b hb => ?_⟩, fun a ha b hb => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    exact h₃ _ (harg w (hrep w hw)).2 b (hrest b hb)
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 ha
    have hw := (List.mem_filter.1 hw).1
    rcases List.mem_append.1 hb with hb | hb
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hb; exact h₆ w hw w' (hrep w' hw')
    · exact h₃ _ (harg w hw).1 b (hrest b hb)

theorem framesOf_append {X : Type} : ∀ k k' : List (Kont Θ X), framesOf (k ++ k') = framesOf k ++ framesOf k'
  | [], _ => rfl
  | κ :: k, k' => by cases κ <;> simp [framesOf, framesOf_append k k']

/-- One more stage that takes no authority and ends none leaves the inventory as it is. -/
theorem taken_done {S : SC} {f N : Nat} {done : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env} {t : SiteStage Θ Empty}
    (h : ∀ e ∈ au, N ≤ e.2 ∧ e.2 < S.A.length ∧ Childless S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧
      v e.1 = some (.desig e.2 p) ∧ p < S.P.length ∧
      ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S p)) :
    ∀ e ∈ au, N ≤ e.2 ∧ e.2 < S.A.length ∧ Childless S e.2 ∧ ∃ t' ∈ done ++ [t], ∃ o md p, Takes t' e.1 o md ∧
      v e.1 = some (.desig e.2 p) ∧ p < S.P.length ∧
      ((∀ t' ∈ done ++ [t], ¬ EndsName t' e.1) → ∃ ls, HeldAuth S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S p) := by
  intro e he
  obtain ⟨h₁, h₂, h₃, t', ht, o', md, p, h₄, h₅, h₆, h₇⟩ := h e he
  exact ⟨h₁, h₂, h₃, t', List.mem_append_left _ ht, o', md, p, h₄, h₅, h₆, fun hn => h₇ fun t ht => hn t (List.mem_append_left _ ht)⟩

/-- A transition of another context stores none of the authorities that it cannot name (B4.4.3; B6.3.5). -/
theorem unstored_others {c : Nat} {au : List (Nat × Nat)} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hac : a.ctx ≠ c) (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (ho : OthersIn (shownBut σ.st.S au) c σ) (hlt : ∀ e ∈ au, e.2 < σ.st.S.A.length) (hu : ∀ e ∈ au, ∀ l, ¬ HeldBy σ.st.S e.2 l) : ∀ e ∈ au, ∀ l, ¬ HeldBy σ'.st.S e.2 l := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  rcases (step_effect h hq₀).2 with e | ⟨d, o, hr, hsucc⟩
  · rw [e]; exact hu
  · refine fun e he => unstored_step hsucc (hlt e he) (hu e he) ?_
    rcases ho.asks hac hq₀ hr with h | ⟨t, rfl⟩
    · exact h.not_install he
    · nofun

/-- What a transition does to a site: it goes on; its call is reached; or an operand has left it by a transfer. -/
theorem site_inv_step (hP : P.Local) (hdd : DDSound Θ.ks.toK) {g : Sig} {s : Site Θ Empty} {c : Nat} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat}
    {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty}
    (hs : s.Formed g) (hn : s.Names (upTo N M)) (hi : SiteInv g s c K f B N M done l au v σ)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∃ done' l' au' v', SiteInv g s c K f B N M done' l' au' v' σ') ∨
      (a.ctx = c ∧ l = [] ∧ ∃ q, σ.Q c = some q ∧ q.cur = .run (.call (s.call g)) ∧ q.kont.map Kont.bare = K.map Kont.bare) ∨
      a.ctx = c ∧ ∃ q w, σ'.Q c = some q ∧ q.cur = .leave w ∧ q.kont.map Kont.bare = K.map Kont.bare := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel
  have hl' := controlLive_step (Ext.empty_lawful m) hi.live h
  have hA : ∀ b, b ∈ au.map (·.2) → b < σ.st.S.A.length := fun b hb => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb; exact (hi.taken e he).2.1
  have hgrown : N ≤ σ'.st.S.A.length ∧ M ≤ σ'.st.S.P.length := ⟨Nat.le_trans hi.grown.1 hc.auths, Nat.le_trans hi.grown.2 hc.places⟩
  have hle : (shownBut σ.st.S au).Le (shownBut σ'.st.S au) := shown_le hc
  have hoth := others_step hP h hA (fun _ h => h.elim) (fun _ => open_but hi.unstored) hi.others fun hl hac => by
    obtain ⟨q, hq, -, -, hpos⟩ := hi.pos
    obtain ⟨-, cl, x, hcur⟩ := launches_at h hl (hac ▸ hq)
    cases hpos with
    | inside hin => exact ⟨q, _, _, hq, hin⟩
    | start hc =>
      rw [hcur] at hc
      cases l with
      | nil => cases hc
      | cons => cases hc
    | asking hc => rw [hcur] at hc; cases hc
    | passed hc => rw [hcur] at hc; cases hc
  have hold : (upTo N M).Le (shownBut σ.st.S au) := ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb hi.grown.1, fun hm => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact absurd hb (Nat.not_lt.2 (hi.taken e he).1)⟩, fun p hp => ⟨Nat.lt_of_lt_of_le hp hi.grown.2, id⟩⟩
  obtain ⟨q, hq, hu, hstk, hpos⟩ := hi.pos
  obtain ⟨B', hB⟩ := hi.top
  -- the frame of the activation stays in the stack
  have rest : ∀ {R : IdSet} {q : Ctl Θ Empty} {l : List (SiteStage Θ Empty)}, q.Inside R (s.own v) (.seq (staging l (.call (s.call g))) :: K) →
      q.kont ≠ [] ∧ f ∈ q.calls ++ B := by
    rintro R q l ⟨M', K', hk, hb, -⟩
    constructor
    · intro e; rw [e] at hk
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.1 hk.symm; cases hb
    · have : (framesOf K').map (·.frame) = (framesOf K).map (·.frame) := by have := calls_bare hb; exact this
      unfold Ctl.calls
      rw [hk, framesOf_append, List.map_append, this, List.append_assoc, hB]; simp
  have hfc : f ∈ σ.st.S.stk c := by
    rw [hstk]
    cases hpos with
    | start _ h => unfold Ctl.calls; rw [calls_bare h, hB]; exact .head _
    | inside h => exact (rest h).2
    | asking _ h | passed _ h =>
      have := calls_bare h
      unfold Ctl.calls; rw [this]; show f ∈ (framesOf K).map (·.frame) ++ B; rw [hB]; exact .head _
  by_cases hac : a.ctx = c
  · subst hac
    -- a local step at the level of the site itself
    have move : ∀ {q' : Ctl Θ Empty}, tauStep q = some q' → request P q = none → q'.calls = q.calls → q'.phase = q.phase →
        ∀ {done' l'}, s.stages g = done' ++ l' → (done' = done ∨ ∃ t, done' = done ++ [t] ∧ t.makes = none) →
        SitePos (shownBut σ.st.S au) (s.own v) (.call (s.call g)) K l' q' →
        ∃ done' l' au' v', SiteInv g s a.ctx K f B N M done' l' au' v' σ' := by
      intro q' ht hr hcl hph done' l' hst hd hp
      obtain ⟨q'', ht', hq', hst'⟩ := step_local h hq hu hr
      cases Option.some.inj (ht.symm.trans ht')
      refine ⟨done', l', au, v, hst, hl', hk', hi.top, hgrown, ⟨q', hq', hph ▸ hu, by rw [hst', hcl]; exact hstk, hst' ▸ hp⟩, hoth, ?_, hi.distinct, ?_, hst' ▸ hi.unstored⟩
      · rcases hd with rfl | ⟨t, rfl, ht⟩
        · exact hi.names
        · rw [List.filterMap_append, ← hi.names]; simp [ht]
      · rw [hst']
        rcases hd with rfl | ⟨t, rfl, ht⟩
        · exact hi.taken
        · exact taken_done hi.taken
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases hpos with
    | @start l _ hcur hkt he hp =>
      simp only at hcur hkt he hp hu; subst hcur
      cases l with
      | nil => exact .inr (.inl ⟨rfl, rfl, _, hq, rfl, hkt⟩)
      | cons t l =>
        have ht : tauStep (⟨ph, env, pay, .run (staging (t :: l) (.call (s.call g))), k, n⟩ : Ctl Θ Empty) =
            some ⟨ph, env, pay, .run t.plan, .seq (staging l (.call (s.call g))) :: k, n⟩ := by
          cases ph <;> first | exact hu.elim | rfl
        have hr : request P (⟨ph, env, pay, .run (staging (t :: l) (.call (s.call g))), k, n⟩ : Ctl Θ Empty) = none := by
          cases ph <;> first | exact hu.elim | rfl
        have hkt' : (Kont.seq (staging l (.call (s.call g))) :: k).map Kont.bare = (Kont.seq (staging l (.call (s.call g))) :: K).map Kont.bare := by
          rw [List.map_cons, List.map_cons, hkt]
        cases t with
        | eval w =>
          refine .inl (move ht hr rfl rfl hi.stages (.inl rfl) (.inside ⟨[], _, rfl, hkt', he, hp, ?_, trivial⟩))
          have hw : w ∈ s.evals := by
            have : (.eval w : SiteStage Θ Empty) ∈ s.stages g := by rw [hi.stages]; simp
            rcases List.mem_append.1 this with h | h
            · rcases List.mem_append.1 h with h | h
              · obtain ⟨w', hw', h⟩ := List.mem_flatMap.1 h
                rcases List.mem_cons.1 h with h | h
                · cases h; exact List.mem_append_left _ hw'
                · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
              · obtain ⟨_, hw', h⟩ := List.mem_map.1 h; cases h; exact List.mem_append_right _ hw'
            · rcases List.mem_cons.1 h with h | h
              · cases h
              · obtain ⟨_, -, h⟩ := List.mem_map.1 h; cases h
          exact Plan.Inside.owned ((hn.eval w hw).mono hold) fun x hx => hs.2.2.2.1 w hw x hx
        | ask hd x => exact .inl (move ht hr rfl rfl hi.stages (.inl rfl) (.asking rfl hkt' he hp))
        | boundary => exact .inl (move ht hr rfl rfl (by rw [hi.stages]; simp) (.inr ⟨.boundary, rfl, rfl⟩) (.passed rfl hkt' he hp))
    | @passed l _ hcur hkt he hp =>
      simp only at hcur hkt he hp hu; subst hcur
      cases k with
      | nil => cases hkt
      | cons κ k =>
        simp only [List.map_cons, List.cons.injEq] at hkt
        obtain ⟨hκ, hkt⟩ := hkt
        cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq] at hκ
        subst hκ
        refine .inl (move (q' := ⟨ph, env, pay, .run (staging l (.call (s.call g))), k, n⟩) ?_ ?_ rfl rfl hi.stages (.inl rfl) (.start rfl hkt he hp))
        · cases ph <;> first | exact hu.elim | rfl
        · cases ph <;> first | exact hu.elim | rfl
    | @inside w l _ hin =>
      have hkne := (rest (hin.mono hle)).1
      obtain ⟨hgo, heff⟩ := step_effect h hq
      obtain ⟨q', hq'⟩ := hgo fun _ => hkne
      have hph := phase_next hi.live h hq hu hkne hq'
      rcases ctl_step hP h hA (fun _ h => h.elim) hq hq' hu.begun hu (fun _ => open_but hi.unstored) hin with ⟨-, hin'⟩ | ⟨-, hkt, hcur⟩
      · have hstk' : σ'.st.S.stk a.ctx = q'.calls ++ B := by
          rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' (hph ▸ hu) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨f₀, h₁, h₂⟩
          · rw [h₁, h₂]; exact hstk
          · rw [h₁, h₂, hstk]; rfl
          · rw [h₂, hstk, h₁]; rfl
        have hf : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by rw [hstk']; exact (rest hin').2)
        have both : (∀ e ∈ au, N ≤ e.2 ∧ e.2 < σ'.st.S.A.length ∧ Childless σ'.st.S e.2 ∧ ∃ t ∈ done, ∃ o md p, Takes t e.1 o md ∧ v e.1 = some (.desig e.2 p) ∧ p < σ'.st.S.P.length ∧
            ((∀ t ∈ done, ¬ EndsName t e.1) → ∃ ls, HeldAuth σ'.st.S e.2 f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region σ'.st.S p)) ∧ ∀ e ∈ au, ∀ l, ¬ HeldBy σ'.st.S e.2 l := by
          rcases heff with e | ⟨d, o, hr, hsucc⟩
          · rw [e]; exact ⟨hi.taken, hi.unstored⟩
          have hd : d.Inside (shownBut σ.st.S au) := ?_
          · exact ⟨taken_step hi.kernel hsucc hd hi.unstored hf (fun _ p b _ t ht x o md htk => early_observes hi.stages (htk ▸ ht)) hi.taken,
              fun e he => unstored_step hsucc (hi.taken e he).2.1 (hi.unstored e he) (hd.not_install he)⟩
          rcases hin.request hu hr with ⟨d', hd, h | ⟨_, _, _, -, -, h, -⟩ | h⟩ | ⟨hx, I, k', hk'', -⟩ | ⟨t, ht, -⟩
          · cases hd; exact h
          · exact h.elim
          · exact (h.none fun _ h => h).elim
          · have := hx.2.1; rw [hk''] at this; cases this
          · exact absurd ht.2.2.2 hkne
        exact .inl ⟨done, _, au, v, hi.stages, hl', hk', hi.top, hgrown, ⟨q', hq', hph ▸ hu, hstk', .inside hin'⟩, hoth, hi.names, hi.distinct, both.1, both.2⟩
      · -- the evaluation is over
        obtain ⟨M', K', hk, hb, he, hp, -⟩ := hin
        have hM : M' = [] := by
          simp only at hk; rw [hk] at hkt
          have h₁ := congrArg List.length hkt; have h₂ := congrArg List.length hb
          simp only [List.length_map, List.length_append] at h₁ h₂
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hM
        simp only [List.nil_append] at hk; subst hk
        cases k with
        | nil => cases hkt
        | cons κ k =>
          simp only [List.map_cons, List.cons.injEq] at hkt
          obtain ⟨hκ, hkt⟩ := hkt
          cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq] at hκ
          subst hκ
          rcases hcur with hcur | ⟨wy, hcur⟩ <;> simp only at hcur <;> subst hcur
          · refine .inl (move (q' := ⟨ph, env, pay, .run (staging l (.call (s.call g))), k, n⟩) ?_ ?_ rfl rfl
              (by rw [hi.stages]; simp) (.inr ⟨.eval w, rfl, rfl⟩) (.start rfl hkt he hp))
            · cases ph <;> first | exact hu.elim | rfl
            · cases ph <;> first | exact hu.elim | rfl
          · refine .inr (.inr ⟨rfl, ⟨ph, env, pay, .leave wy, k, n⟩, wy, ?_, rfl, hkt⟩)
            obtain ⟨q'', ht, hq'', -⟩ := step_local h hq hu (by cases ph <;> first | exact hu.elim | rfl)
            have : tauStep (⟨ph, env, pay, .leave wy, .seq (staging l (.call (s.call g))) :: k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .leave wy, k, n⟩ := by
              cases ph <;> first | exact hu.elim | rfl
            rw [this] at ht; cases ht; exact hq''
    | @asking hd x l _ hcur hkt he hp =>
      simp only at hcur hkt he hp hu; subst hcur
      have ht : tauStep (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty) = none := by
        cases ph <;> first | exact hu.elim | rfl
      have hreq : request P (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty) = hd.request env := by
        cases ph <;> first | exact hu.elim | rfl
      obtain ⟨d, o, hr, hsucc, hgo⟩ := step_request h hq hu ht
      have hq' := hgo nofun
      rw [hreq] at hr
      obtain ⟨-, -, -, hS⟩ := kout_ok hsucc.1 hsucc.2.2.1
      have hmem : (.ask hd x : SiteStage Θ Empty) ∈ s.stages g := by rw [hi.stages]; simp
      have hkne : k ≠ [] := fun e => by rw [e] at hkt; cases hkt
      have hph := phase_next hi.live h hq hu hkne hq'
      have hres : ∀ v, resumeDone P (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty) .normal v =
          ⟨ph, bind env x v, pay, .run .skip, k, n⟩ := by
        intro v; cases ph <;> first | exact hu.elim | rfl
      have hstg : s.stages g = (done ++ [.ask hd x]) ++ l := by rw [hi.stages]; simp
      have hstk' : ∀ q', σ'.Q a.ctx = some q' → q'.phase.User → q'.calls = (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty).calls →
          σ'.st.S.stk a.ctx = q'.calls ++ B := fun q' h₁ h₂ h₃ => by
        rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu h₁ h₂ with ⟨h₄, h₅⟩ | ⟨-, h₅⟩ | ⟨f₀, h₄, -⟩
        · rw [h₄, h₅]; exact hstk
        · rw [h₃] at h₅; exact absurd (congrArg List.length h₅) (by simp)
        · rw [h₃] at h₄; exact absurd (congrArg List.length h₄) (by simp)
      rcases ask_form hmem with ⟨opd, md, y, rfl, rfl, hy, hopd⟩ | ⟨w, hw, rfl, rfl, hrw⟩
      · -- an acquisition
        obtain ⟨⟨a₀, p⟩, hv, hd⟩ := Option.map_eq_some_iff.1 hr
        cases hd
        have hin : opd.Inside (shownBut σ.st.S au) (s.own v) := by
          have h₁ : opd.Inside (upTo N M) .none := by
            rcases hopd with ⟨w, hw, rfl⟩ | ⟨t, hm, rfl⟩ | ⟨t, hm, rfl⟩
            · exact hn.opd w hw
            · exact hn.implicit t hm
            · exact hn.dest t hm
          refine (h₁.mono hold).owned fun z hz => ?_
          have hfix := hs.2.2.1 z hz
          have : ∀ y, opd.name? = some y → y ∈ s.fixed := fun y hy => by
            unfold Site.fixed
            rcases hopd with ⟨w, hw, rfl⟩ | ⟨t, hm, rfl⟩ | ⟨t, hm, rfl⟩
            · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨w, hw, hy⟩))
            · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_filterMap.2 ⟨t, hm, hy⟩)))
            · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_filterMap.2 ⟨t, by simpa using hm, hy⟩)))
          cases opd with
          | lit => trivial
          | var y' | nth y' _ => exact fun e => hfix (e ▸ this y' rfl)
        have hap := Opd.Inside.desig he hin hv
        rw [show result σ.st.S (.derive a₀ p md : Demand Θ) o = (.normal, some (.desig σ.st.S.A.length p)) by rfl, hres] at hq'
        have hA' : σ'.st.S.A = σ.st.S.A ++ [⟨md, some a₀, region σ.st.S p, .frame (σ.st.S.view a.ctx).top, true⟩] := by rw [hS]; rfl
        have htop : (σ.st.S.view a.ctx).top = f := by
          refine SC.view_top (rest := B') ?_
          rw [hstk]; unfold Ctl.calls; rw [calls_bare hkt]; exact hB
        have hynew : y ∉ au.map (·.1) := by
          have := makes_nodup (g := g) hs.2.1
          rw [hstg, List.filterMap_append, List.filterMap_append, List.append_assoc] at this
          rw [hi.names]
          exact fun hm => (List.nodup_append.1 this).2.2 y hm y (by simp [SiteStage.makes]) rfl
        have hfresh : σ.st.S.A.length ∉ au.map (·.2) := fun hm => Nat.lt_irrefl _ (hA _ hm)
        have hle' : (shownBut σ.st.S au).Le (shownBut σ'.st.S (au ++ [(y, σ.st.S.A.length)])) :=
          ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb.1 hc.auths, fun hm => by
            rw [List.map_append] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hb.2 hm
            · rw [List.mem_singleton.1 hm] at hb; exact Nat.lt_irrefl _ hb.1⟩, fun b hb => ⟨Nat.lt_of_lt_of_le hb.1 hc.places, id⟩⟩
        have hbo : ∀ z, z ≠ y → bind env (some y) (some (.desig σ.st.S.A.length p)) z = env z := fun z hz => bind_other fun e => hz (Option.some.inj e).symm
        have hby : bind env (some y) (some (.desig σ.st.S.A.length p)) y = some (.desig σ.st.S.A.length p) := by simp [bind]
        have hreg := succ_region hi.kernel hsucc hap.2.1
        refine .inl ⟨done ++ [.ask (.derive opd md) (some y)], l, au ++ [(y, σ.st.S.A.length)],
          bind env (some y) (some (.desig σ.st.S.A.length p)), hstg, hl', hk', hi.top, hgrown,
          ⟨_, hq', hu, hstk' _ hq' hu rfl, .passed rfl hkt ⟨fun z hz w hw => ?_, fun _ _ => rfl⟩ (hp.mono hle')⟩, fun d hd q hq => ?_, ?_, ?_, ?_, fun e he' => ?_⟩
        · have hzy : z ≠ y := fun e => hz (e ▸ hy)
          simp only at hw; rw [hbo z hzy] at hw
          exact (he.1 z hz w hw).mono hle'
        · rw [others_same h (fun hl => by obtain ⟨-, _, _, e⟩ := launches_at h hl ‹_›; cases e) d hd] at hq
          exact (hi.others d hd q hq).imp_right fun h hu => (h hu).mono hle'
        · rw [List.map_append, List.filterMap_append, hi.names]; rfl
        · rw [List.map_append]
          exact List.nodup_append.2 ⟨hi.distinct, by simp, fun b hb b' hb' e => hfresh (by
            rw [List.mem_singleton.1 hb'] at e; have e : b = σ.st.S.A.length := e; exact e ▸ hb)⟩
        · intro e he'
          rcases List.mem_append.1 he' with he' | he'
          · obtain ⟨h₁, h₂, h₃, t, ht, o', md', p', h₄, h₅, h₆, h₇⟩ := hi.taken e he'
            have hne : e.1 ≠ y := fun hey => hynew (hey ▸ List.mem_map_of_mem he')
            refine ⟨h₁, Nat.lt_of_lt_of_le h₂ hc.auths, childless_step hsucc h₃ (fun e' => ?_) nofun, t, List.mem_append_left _ ht, o', md', p', h₄, ?_,
              Nat.lt_of_lt_of_le h₆ hc.places, fun hno => ?_⟩
            · exact hap.1.2 (by rw [show a₀ = e.2 from e']; exact List.mem_map_of_mem he')
            · rw [hbo _ hne]
              have hint : e.1 ∈ s.internal := by
                have : (e.1 : Nat) ∈ done.filterMap SiteStage.makes := hi.names ▸ List.mem_map_of_mem he'
                obtain ⟨t', ht', hm'⟩ := List.mem_filterMap.1 this
                cases t' with
                | eval | boundary => cases hm'
                | ask hd' x' =>
                  have hx' : x' = some e.1 := hm'
                  subst hx'
                  rcases ask_form (g := g) (s := s) (by rw [hi.stages]; exact List.mem_append_left _ ht') with ⟨_, _, y', -, hy', hin', -⟩ | ⟨_, _, -, hx, -⟩
                  · cases hy'; exact hin'
                  · cases hx
              exact (he.2 _ hint).trans h₅
            · obtain ⟨ls, hh, hls⟩ := h₇ fun t ht => hno t (List.mem_append_left _ ht)
              obtain ⟨z, hz, hz'⟩ := hh.get
              exact ⟨ls, ⟨z, by rw [hA', List.getElem?_append_left h₂]; exact hz, hz'⟩, fun l => (hls l).trans (succ_region hi.kernel hsucc h₆ l).symm⟩
          · rw [List.mem_singleton] at he'; subst he'
            refine ⟨hi.grown.1, by rw [hA', List.length_append]; exact Nat.lt_succ_self _, fun j z hz ho => ?_, _, List.mem_append_right _ (List.mem_singleton_self _), opd, md, p, rfl, hby,
              Nat.lt_of_lt_of_le hap.2.1 hc.places, fun _ => ⟨_, ⟨_, by rw [hA', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl, rfl, by nofun, by rw [htop], rfl, rfl⟩, fun l => (hreg l).symm⟩⟩
            have h₁ := hk'.1.1.2.origins j z _ hz ho
            have h₂ := lt_of_getElem? hz
            rw [hA', List.length_append] at h₂
            exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h₁ (Nat.le_of_lt_succ h₂))
        · rcases List.mem_append.1 he' with he' | he'
          · exact unstored_step hsucc (hA _ (List.mem_map_of_mem he')) (hi.unstored e he') nofun
          · rw [List.mem_singleton] at he'; subst he'
            rintro l ⟨z, hz, -, -, zh⟩
            rw [hA', List.getElem?_append_right (Nat.le_refl _), Nat.sub_self] at hz; cases hz; cases zh
      · -- the end of a reservation
        obtain ⟨⟨a₀, p₀⟩, hv, hd⟩ := Option.map_eq_some_iff.1 hr
        cases hd
        have hheld : w.held ∈ s.internal := List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, by simp⟩)
        obtain ⟨e₀, he₀, hn₀⟩ := List.mem_map.1 (hi.names ▸ ended_made hi.stages : w.held ∈ au.map (·.1))
        have ha₀ : a₀ = e₀.2 := by
          obtain ⟨-, -, -, _, -, _, _, p', -, h₅, -⟩ := hi.taken e₀ he₀
          have h₆ : env w.held = v w.held := he.2 _ hheld
          rw [hn₀] at h₅
          have : (Opd.var w.held).eval env = some (.desig e₀.2 p') := h₆.trans h₅
          rw [this] at hv; cases hv; rfl
        rw [show result σ.st.S (.release a₀ : Demand Θ) o = (.normal, none) by cases o <;> rfl, hres] at hq'
        have hstk'' := hstk' _ hq' hu rfl
        have hf : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by
          rw [hstk'']; show f ∈ (framesOf k).map (·.frame) ++ B; rw [calls_bare hkt]
          show f ∈ (framesOf K).map (·.frame) ++ B; rw [hB]; exact .head _)
        have hbn : bind env none none = env := rfl
        rw [hbn] at hq'
        refine .inl ⟨done ++ [.ask (.release (.var w.held)) none], l, au, v, hstg, hl', hk', hi.top, hgrown,
          ⟨_, hq', hu, hstk'', .passed rfl hkt (he.mono hle) (hp.mono hle)⟩, hoth, ?_, hi.distinct, fun e he' => ?_,
          fun e he' => unstored_step hsucc (hA _ (List.mem_map_of_mem he')) (hi.unstored e he') nofun⟩
        · rw [List.filterMap_append, ← hi.names]; simp [SiteStage.makes]
        · obtain ⟨h₁, h₂, h₃, t, ht, o', md', p', h₄, h₅, h₆, h₇⟩ := hi.taken e he'
          refine ⟨h₁, Nat.lt_of_lt_of_le h₂ hc.auths, childless_step hsucc h₃ id nofun, t, List.mem_append_left _ ht, o', md', p', h₄, h₅,
            Nat.lt_of_lt_of_le h₆ hc.places, fun hno => ?_⟩
          have hne : a₀ ≠ e.2 := fun e' => hno _ (List.mem_append_right _ (List.mem_singleton_self _)) (by
            have : e₀ = e := nodup_inj hi.distinct he₀ he' (ha₀.symm.trans e')
            show _ = _; rw [← this, hn₀])
          obtain ⟨ls, hh, hls⟩ := h₇ fun t ht => hno t (List.mem_append_left _ ht)
          exact ⟨ls, (keeps_auth hi.kernel hsucc hh h₃ hne (fun _ _ h => (nomatch h)) hf).1, fun l => (hls l).trans (succ_region hi.kernel hsucc h₆ l).symm⟩
  · -- another context
    have hq' : σ'.Q c = some q := others_kept hi.live h (Ne.symm hac) hq
    have hstk' : σ'.st.S.stk c = σ.st.S.stk c := by
      rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
      · exact h
      · exact absurd (congrArg List.length h) (by simp)
      · exact absurd (congrArg List.length h) (by simp)
    refine .inl ⟨done, l, au, v, hi.stages, hl', hk', hi.top, hgrown, ⟨q, hq', hu, hstk'.trans hstk, ?_⟩, hoth, hi.names, hi.distinct, ?_, ?_⟩
    · cases hpos with
      | start h₁ h₂ h₃ h₄ => exact .start h₁ h₂ (h₃.mono hle) (h₄.mono hle)
      | inside h => exact .inside (h.mono hle)
      | asking h₁ h₂ h₃ h₄ => exact .asking h₁ h₂ (h₃.mono hle) (h₄.mono hle)
      | passed h₁ h₂ h₃ h₄ => exact .passed h₁ h₂ (h₃.mono hle) (h₄.mono hle)
    · obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
        cases h with
        | tau h | op h | failed h | complete h => exact ⟨_, h⟩
      rcases (step_effect h hq₀).2 with e | ⟨d, o, hr, hsucc⟩
      · rw [e]; exact hi.taken
      · refine taken_kept hi.kernel hsucc (fun e he => ?_) hi.unstored (SC.mem_frames_of (hstk' ▸ hfc)) (fun htop p b hd t ht x o md htk => ?_) hi.taken
        · rcases hi.others.asks hac hq₀ hr with h | ⟨t, rfl⟩
          · exact h.not_names he
          · exact ⟨id, id⟩
        · -- the frame of the activation is current in no other context
          have hlive : σ.st.S.Live a.ctx := (hi.live _).1 (by rw [hq₀]; nofun)
          have := view_top_mem (hi.kernel.1.1.1.nonempty _ hlive)
          rw [htop] at this
          exact absurd (ReparentAux.stk_unique hi.kernel.1.1.1.nodup this hfc) hac
    · exact unstored_others hac h hi.others (fun e he => hA _ (List.mem_map_of_mem he)) hi.unstored

/-! ## Along an execution -/

/-- **What a site has taken, on every prefix** (B4.4.1–3): from any configuration of an occurrence of a site, each configuration is one of
this occurrence, with its inventory, up to the first one where its call is reached, or that an operand has left by a transfer.
A defined stop keeps the inventory as it is: it ends no reservation. -/
theorem site_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) {g : Sig} {s : Site Θ Empty} {c : Nat} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat}
    (hs : s.Formed g) (hn : s.Names (upTo N M)) {st₀ st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) st₀ h st) : ∀ {σ : Config (Ctl Θ Empty)} {done l au v}, st₀ = .running σ →
    SiteInv g s c K f B N M done l au v σ →
    ((∀ x ∈ h, ∃ done l au v, SiteInv g s c K f B N M done l au v x.1) ∧
        ∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ done l au v, SiteInv g s c K f B N M done l au v σ') ∨
      ∃ h₁ h₂ σ₁, h = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧
        (∀ x ∈ h₁, ∃ done l au v, SiteInv g s c K f B N M done l au v x.1) ∧
        ((∃ au v q, SiteInv g s c K f B N M (s.stages g) [] au v σ₁ ∧ σ₁.Q c = some q ∧ q.cur = .run (.call (s.call g)) ∧
            q.kont.map Kont.bare = K.map Kont.bare) ∨
          ∃ q w, σ₁.Q c = some q ∧ q.cur = .leave w ∧ q.kont.map Kont.bare = K.map Kont.bare) := by
  induction hr with
  | nil =>
    intro σ done l au v e hi
    subst e
    exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨_, _, _, _, hi⟩⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ done l au v e hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      cases hst <;> cases hr
      all_goals exact .inl ⟨by simpa using ⟨_, _, _, _, hi⟩, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨_, _, _, _, hi⟩⟩
    | running σ₁ =>
      rcases site_inv_step hP hdd hs hn hi hst with ⟨done', l', au', v', hi'⟩ | ⟨rfl, rfl, q, hq, hcur, hk⟩ | ⟨rfl, q, w, hq, hcur, hk⟩
      · rcases ih rfl hi' with ⟨h₁, h₂⟩ | ⟨h₁, h₂, σ₂, rfl, hr₁, hr₂, h₃, h₄⟩
        · exact .inl ⟨List.forall_mem_cons.2 ⟨⟨_, _, _, _, hi⟩, h₁⟩, h₂⟩
        · exact .inr ⟨(σ₀, a) :: h₁, h₂, σ₂, rfl, .cons hst hr₁, hr₂, List.forall_mem_cons.2 ⟨⟨_, _, _, _, hi⟩, h₃⟩, h₄⟩
      · have hd : done = s.stages g := by have := hi.stages; rw [List.append_nil] at this; exact this.symm
        exact .inr ⟨[], _, σ₀, rfl, .nil _, .cons hst hr, nofun, .inl ⟨au, v, q, hd ▸ hi, hq, hcur, hk⟩⟩
      · exact .inr ⟨[(σ₀, a)], h, σ₁, rfl, .cons hst (.nil _), hr, by simpa using ⟨_, _, _, _, hi⟩, .inr ⟨q, w, hq, hcur, hk⟩⟩

/-! ## The start of a site, and its O6 -/

theorem over_none : ∀ {k : List (Kont Θ Empty)}, (Own.none.over k) = .none
  | [] => rfl
  | κ :: k => by cases κ <;> first | rfl | exact over_none (k := k) | exact congrArg Own.strict (over_none (k := k))

/-- The elaboration of a site names what its operands name (B4.4.1–2). -/
theorem Site.names_of {g : Sig} {s : Site Θ Empty} {R : IdSet} (hs : s.Formed g) (h : (s.plan g).Inside R .none) : s.Names R := by
  rw [Site.plan_stages] at h
  have key : ∀ {l : List (SiteStage Θ Empty)} {C : Plan Θ Empty}, (staging l C).Inside R .none → (∀ t ∈ l, t.plan.Inside R .none) ∧ C.Inside R .none := by
    intro l C
    induction l with
    | nil => exact fun h => ⟨nofun, h⟩
    | cons t l ih => exact fun h => ⟨List.forall_mem_cons.2 ⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
  obtain ⟨hst, hcall⟩ := key h
  have hask : ∀ {o md x}, (.ask (.derive o md) x : SiteStage Θ Empty) ∈ s.stages g → o.Inside R .none := fun hm => (Head.Owned.plain (hst _ hm).1).opds _ (.head _)
  have hzip : ∀ {t}, t ∈ s.implicit → ∃ md, (t, md) ∈ s.implicit.zip g.implicit := by
    have := hs.1.2.1
    generalize s.implicit = l at this ⊢
    generalize g.implicit = l' at this ⊢
    induction l generalizing l' with
    | nil => intro t h; cases h
    | cons a l ih =>
      cases l' with
      | nil => cases this
      | cons b l' =>
        intro t ht
        rcases List.mem_cons.1 ht with rfl | ht
        · exact ⟨b, .head _⟩
        · obtain ⟨md, h⟩ := ih l' (Nat.succ.inj this) ht; exact ⟨md, .tail _ h⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · refine hst (.eval w) (List.mem_append_left _ ?_)
    rcases List.mem_append.1 hw with hw | hw
    · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨w, hw, List.mem_cons_self ..⟩)
    · exact List.mem_append_right _ (List.mem_map_of_mem hw)
  · by_cases hc : Site.modeOf g w = some .copy
    · have : w.opd ∈ (s.call g).opds := List.mem_append_right _ (List.mem_append_left _ (by
        refine List.mem_map.2 ⟨(w.param, Site.yielded g w), List.mem_map.2 ⟨w, hw, rfl⟩, ?_⟩
        simp only [Site.yielded, hc]))
      exact hcall _ this
    · have hr : Site.reserve g w = some (.derive w.opd .observe) := by
        unfold Site.reserve; split
        · rename_i h; exact absurd h hc
        · rfl
      exact hask (List.mem_append_left _ (mem_early hw hr))
  · obtain ⟨md, hm⟩ := hzip ht
    refine hask (o := t.opd) (md := md) (x := some t.name) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(.derive t.opd md, some t.name), ?_, rfl⟩)))
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨(t, md), hm, rfl⟩)))
  · refine hask (o := t.opd) (md := .modify) (x := some t.name) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(.derive t.opd .modify, some t.name), ?_, rfl⟩)))
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨t, by simpa using ht, rfl⟩)))

/-- All the controls name identities of the state only. -/
def NamesExisting (σ : Config (Ctl Θ Empty)) : Prop :=
  ∀ d q, σ.Q d = some q → q.phase.Begun ∧ (q.phase.User → q.Inside (shownBut σ.st.S []) .none [])

/-- **A site starts with an empty inventory** (B4.4.1): the identities that its operands designate exist, and those that its protocol
will take do not. -/
theorem site_start {g : Sig} {s : Site Θ Empty} {c f : Nat} {B B' : List Nat} {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} (hs : s.Formed g)
    (hσ : ControlLive σ) (hk : KInvCA σ.st.S) (hb : NamesExisting σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run (s.plan g))
    (hstk : σ.st.S.stk c = q.calls ++ B) (htop : σ.st.S.stk c = f :: B') :
    s.Names (upTo σ.st.S.A.length σ.st.S.P.length) ∧
      SiteInv g s c q.kont f B σ.st.S.A.length σ.st.S.P.length [] (s.stages g) [] q.env σ := by
  obtain ⟨M, K', hkt, -, he, hp, hc, -⟩ := (hb c q hq).2 hu
  rw [over_none] at he hc
  rw [hcur] at hc
  have hR : ∀ R : IdSet, (shownBut σ.st.S []).Le R → s.Names R := fun R h => Site.names_of hs (hc.mono h)
  refine ⟨hR _ ⟨fun _ h => h.1, fun _ h => h.1⟩, ⟨rfl, hσ, hk, ⟨B', hstk ▸ htop⟩, ⟨Nat.le_refl _, Nat.le_refl _⟩, ⟨q, hq, hu, hstk, .start ?_ rfl ⟨?_, fun _ _ => rfl⟩ hp⟩,
    fun d _ q hq => hb d q hq, rfl, .nil, nofun, nofun⟩⟩
  · rw [hcur, Site.plan_stages]
  · exact fun x _ w hw => he.1 x List.not_mem_nil w hw

/-- What a yielded operand is at the O6 (B4.4.1, B4.5.1): the authority `a` designates the place `p`, it was taken after the site started,
the caller holds it, active, with the mode `md` on the leaves of `p`, and no authority derives from it. -/
structure Given (S : SC) (f N : Nat) (md : Mode) (a p : Nat) : Prop where
  fresh : N ≤ a
  held : ∃ ls, HeldAuth S a f md ls ∧ ∀ l, l ∈ ls ↔ l ∈ region S p
  childless : Childless S a
  place : p < S.P.length

/-- The authority that an operand yields, with its mode (B4.4.1). -/
def Passing.yields : Passing → Option Mode
  | .observe => some .observe
  | .modify | .move => some .modify
  | .copy => none

/-- The internal name of the authority that a written operand yields (B4.4.1). -/
def Site.given (g : Sig) (w : Written Θ Empty) : Option Nat := (Site.modeOf g w).bind fun m => match m with
  | .observe => some w.held
  | .modify | .move => some w.taken
  | .copy => none

private theorem capture_mem {env : Env} : ∀ {l : List (Nat × Opd)} {vs : List (Nat × LVal)}, capture env l = some vs →
    ∀ v ∈ vs, ∃ e ∈ l, v.1 = e.1 ∧ e.2.eval env = some v.2
  | [], _, h => by cases h; nofun
  | (x, o) :: l, vs, h => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    refine List.forall_mem_cons.2 ⟨⟨_, .head _, rfl, hv⟩, fun v hv => ?_⟩
    obtain ⟨e, he, h⟩ := capture_mem h' v hv
    exact ⟨e, .tail _ he, h⟩

private theorem desigsOf_zip {env : Env} {α : Type} {f : α → Opd} : ∀ {l : List α} {l' : List Mode} {ts : List (Nat × Nat)},
    desigsOf env (l.map f) = some ts → ∀ i ∈ ts.zip l', ∃ t, (t, i.2) ∈ l.zip l' ∧ ((f t).eval env).bind LVal.desig? = some i.1
  | [], _, _, h => by cases h; intro i hi; simp at hi
  | a :: l, [], _, _ => by intro i hi; simp at hi
  | a :: l, b :: l', ts, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ts', h', rfl⟩ := Option.map_eq_some_iff.1 h
    intro i hi
    rcases List.mem_cons.1 hi with rfl | hi
    · exact ⟨a, .head _, ht⟩
    · obtain ⟨t, h₁, h₂⟩ := desigsOf_zip h' i hi; exact ⟨t, .tail _ h₁, h₂⟩

/-- The authority that a name designates. -/
private def authOf (env : Env) (x : Nat) : Nat := match env x with
  | some (.desig a _) => a
  | _ => 0

private theorem desigsOf_auths {env : Env} : ∀ {xs : List Nat} {ts : List (Nat × Nat)}, desigsOf env (xs.map .var) = some ts →
    ts.map (·.1) = xs.map (authOf env)
  | [], _, h => by cases h; rfl
  | x :: xs, _, h => by
    obtain ⟨t, ht, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨ts', h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨w, hw, ht⟩ := Option.bind_eq_some_iff.1 ht
    have hw : env x = some w := hw
    cases w <;> cases ht
    simp only [List.map_cons, desigsOf_auths h', authOf, hw]

private theorem given_nodup {g : Sig} : ∀ {l : List (Written Θ Empty)}, (l.flatMap fun w => [w.held, w.taken]).Nodup →
    (l.filterMap (Site.given g)).Nodup ∧ ∀ x ∈ l.filterMap (Site.given g), x ∈ l.flatMap fun w => [w.held, w.taken]
  | [], _ => ⟨.nil, nofun⟩
  | w :: l, h => by
    rw [List.flatMap_cons] at h ⊢
    obtain ⟨h₁, h₂, h₃⟩ := List.nodup_append.1 h
    obtain ⟨i₁, i₂⟩ := given_nodup (g := g) h₂
    have hw : ∀ x, Site.given g w = some x → x ∈ [w.held, w.taken] := fun x hx => by
      unfold Site.given at hx
      obtain ⟨m, -, hx⟩ := Option.bind_eq_some_iff.1 hx
      cases m <;> cases hx <;> simp
    rw [List.filterMap_cons]
    split
    · exact ⟨i₁, fun x hx => List.mem_append_right _ (i₂ x hx)⟩
    · rename_i x hx
      exact ⟨List.nodup_cons.2 ⟨fun hm => h₃ x (hw x hx) x (i₂ x hm) rfl, i₁⟩,
        List.forall_mem_cons.2 ⟨List.mem_append_left _ (hw x hx), fun y hy => List.mem_append_right _ (i₂ y hy)⟩⟩

private theorem yields_auths {g : Sig} {env : Env} : ∀ {l : List (Written Θ Empty)} {vs : List (Nat × LVal)},
    capture env (l.map fun w => (w.param, Site.yielded g w)) = some vs →
    (∀ w ∈ l, ∀ x, Site.given g w = some x → ∃ a p, env x = some (.desig a p)) →
    vs.filterMap g.yields = (l.filterMap (Site.given g)).map (authOf env)
  | [], _, h, _ => by cases h; rfl
  | w :: l, vs, h, hd => by
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨vs', h', rfl⟩ := Option.map_eq_some_iff.1 h
    have ih := yields_auths h' fun w hw => hd w (.tail _ hw)
    have hw := hd w (.head _)
    rw [List.filterMap_cons, List.filterMap_cons, ih]
    unfold Site.given Site.modeOf at hw ⊢
    unfold Sig.yields
    unfold Site.yielded Site.modeOf at hv
    simp only at hv ⊢
    cases hp : g.params[w.param]? with
    | none => simp
    | some q =>
      simp only [hp, Option.map_some, Option.bind_some] at hv hw ⊢
      cases hm : q.mode <;> simp only [hm] at hv hw ⊢
      case copy => simp
      all_goals
        obtain ⟨a, p, he⟩ := hw _ rfl
        have hv : env _ = some v := hv
        rw [he] at hv; cases hv
        simp [LVal.desig?, authOf, he]

/-- **What an elaborated site yields** (B4.4.1–2, B4.5.1), at its O6 on any execution: for each written operand but a copy, for each implicit
access, and for the destination, an authority taken by the protocol of this occurrence, with the mode of the parameter. They are
pairwise distinct, and none is in the origin chain of any authority of the state: so no two of them are related by derivation,
the implicit accesses and the authority of the result included. -/
theorem site_given {g : Sig} {s : Site Θ Empty} {c : Nat} {K : List (Kont Θ Empty)} {f : Nat} {B : List Nat} {N M : Nat} {au : List (Nat × Nat)} {v : Env}
    {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} (hs : s.Formed g) (hi : SiteInv g s c K f B N M (s.stages g) [] au v σ) (hq : σ.Q c = some q)
    (hcur : q.cur = .run (.call (s.call g))) {t : Entering} (ht : (s.call g).bound q.env = some t) (hf : t.Fits g) :
    (∀ v ∈ t.args, ∀ p₀, g.params[v.1]? = some p₀ → ∀ md, p₀.mode.yields = some md → ∃ a p, v.2 = .desig a p ∧ Given σ.st.S f N md a p) ∧
      (∀ i ∈ t.implicit.zip g.implicit, Given σ.st.S f N i.2 i.1.1 i.1.2) ∧ (∀ d ∈ t.dest, Given σ.st.S f N .modify d.1 d.2) ∧
      (t.ceded g).Nodup ∧ (∀ a ∈ t.ceded g, ∀ b, a ∉ σ.st.S.flat.ancs b) ∧ ∀ a ∈ t.ceded g, a ∈ au.map (·.2) := by
  obtain ⟨q₀, hq₀, -, -, hpos⟩ := hi.pos
  obtain rfl := Option.some.inj (hq.symm.trans hq₀)
  have henv : ∀ x ∈ s.internal, q.env x = v x := by
    cases hpos with
    | start _ _ he => exact he.2
    | passed h => rw [hcur] at h; cases h
  have hmk := makes_nodup (g := g) hs.2.1
  have hint := hs.2.1
  unfold Site.internal at hint
  obtain ⟨hin₁, hin₂, hin₃⟩ := List.nodup_append.1 hint
  obtain ⟨hheld, htaken, hne⟩ := pairs_nodup hin₁
  have harg : ∀ w ∈ s.args, w.held ∈ s.args.flatMap (fun w => [w.held, w.taken]) ∧ w.taken ∈ s.args.flatMap fun w => [w.held, w.taken] :=
    fun w hw => ⟨List.mem_flatMap.2 ⟨w, hw, by simp⟩, List.mem_flatMap.2 ⟨w, hw, by simp⟩⟩
  -- the ends are those of the replaced reservations
  have hend : ∀ {x}, (∃ t ∈ s.stages g, EndsName t x) → ∃ w ∈ s.replaced g, x = w.held := by
    rintro x ⟨t, ht, rfl⟩
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨_, -, -, e⟩ := reserve_early ht rfl; cases e
    · rcases List.mem_cons.1 ht with e | ht
      · cases e
      · obtain ⟨⟨hd, y⟩, hm, e⟩ := List.mem_map.1 ht
        cases e
        simp only [Site.protocol, List.mem_append, List.mem_map, Prod.mk.injEq] at hm
        rcases hm with ⟨w, hw, h, -⟩ | ⟨_, -, h, -⟩ | ⟨_, -, h, -⟩ | ⟨_, -, h, -⟩ <;> cases h
        exact ⟨w, hw, rfl⟩
  have look : ∀ {o md x}, (.ask (.derive o md) (some x) : SiteStage Θ Empty) ∈ s.stages g → (∀ w ∈ s.replaced g, x ≠ w.held) →
      ∃ a p, q.env x = some (.desig a p) ∧ Given σ.st.S f N md a p ∧ (x, a) ∈ au := by
    intro o md x hm hx
    obtain ⟨⟨x', a⟩, he, hx'⟩ := List.mem_map.1 (hi.names ▸ List.mem_filterMap.2 ⟨_, hm, rfl⟩ : x ∈ au.map (·.1))
    have hx' : x' = x := hx'
    subst hx'
    obtain ⟨h₁, h₂, h₃, t, ht, o', md', p, h₄, h₅, h₆, h₇⟩ := hi.taken _ he
    have hsame : t = .ask (.derive o md) (some x') := by
      have key : ∀ {l : List (SiteStage Θ Empty)} {t t' : SiteStage Θ Empty}, (l.filterMap SiteStage.makes).Nodup → t ∈ l → t' ∈ l →
          t.makes = some x' → t'.makes = some x' → t = t' := by
        intro l
        induction l with
        | nil => intro _ _ _ h; cases h
        | cons z l ih =>
          intro t t' hnd h₁ h₂ e₁ e₂
          rw [List.filterMap_cons] at hnd
          rcases List.mem_cons.1 h₁ with i₁ | h₁ <;> rcases List.mem_cons.1 h₂ with i₂ | h₂
          · rw [i₁, i₂]
          · rw [← i₁, e₁] at hnd; exact absurd (List.mem_filterMap.2 ⟨_, h₂, e₂⟩) (List.nodup_cons.1 hnd).1
          · rw [← i₂, e₂] at hnd; exact absurd (List.mem_filterMap.2 ⟨_, h₁, e₁⟩) (List.nodup_cons.1 hnd).1
          · refine ih ?_ h₁ h₂ e₁ e₂
            split at hnd
            · exact hnd
            · exact (List.nodup_cons.1 hnd).2
      exact key hmk ht hm (by rw [show t = _ from h₄]; rfl) rfl
    rw [show t = _ from h₄] at hsame
    cases hsame
    have hxi : x' ∈ s.internal := by
      rcases ask_form hm with ⟨_, _, y, -, hy, hin, -⟩ | ⟨_, _, h, -⟩
      · cases hy; exact hin
      · cases h
    exact ⟨a, p, (henv x' hxi).trans h₅, ⟨h₁, h₇ fun t ht hn => (by
      obtain ⟨w, hw, e⟩ := hend ⟨t, ht, hn⟩; exact hx w hw e), h₃, h₆⟩, he⟩
  obtain ⟨vs, hcap, ht⟩ := Option.bind_eq_some_iff.1 ht
  obtain ⟨is, his, ht⟩ := Option.bind_eq_some_iff.1 ht
  have hreplaced : ∀ {w m}, w ∈ s.args → Site.modeOf g w = some m → m.replaced = true → w ∈ s.replaced g := fun hw hm hr =>
    List.mem_filter.2 ⟨hw, by rw [hm]; exact hr⟩
  have hint : ∀ t ∈ s.implicit, ∀ w ∈ s.replaced g, t.name ≠ w.held := fun t ht w hw e =>
    hin₃ _ (harg w (List.mem_filter.1 hw).1).1 t.name (List.mem_append_left _ (List.mem_map_of_mem ht)) e.symm
  -- the yielded name of a written operand
  have hname : ∀ w ∈ s.args, ∀ x, Site.given g w = some x → ∀ md m, Site.modeOf g w = some m → m.yields = some md →
      ∃ a p, q.env x = some (.desig a p) ∧ Given σ.st.S f N md a p ∧ (x, a) ∈ au := by
    intro w hw x hx md m hm hmd
    unfold Site.given at hx
    rw [hm, Option.bind_some] at hx
    have late : m.replaced = true → (.ask (.derive w.opd .modify) (some w.taken) : SiteStage Θ Empty) ∈ s.stages g := fun hr =>
      List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(.derive w.opd .modify, some w.taken),
        List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨w, hreplaced hw hm hr, rfl⟩)), rfl⟩))
    cases m with
    | copy => cases hx
    | observe =>
      cases hx; cases hmd
      refine look (o := w.opd) (List.mem_append_left _ (mem_early hw (by unfold Site.reserve; rw [hm]))) fun w' hw' e => ?_
      obtain ⟨h₁, h₂⟩ := List.mem_filter.1 hw'
      rw [← nodup_inj hheld hw h₁ e, hm] at h₂; cases h₂
    | modify | move => cases hx; cases hmd; exact look (late rfl) fun w' hw' e => hne w' (List.mem_filter.1 hw').1 w hw e.symm
  have himp : ∀ t md, (t, md) ∈ s.implicit.zip g.implicit → ∃ a p, q.env t.name = some (.desig a p) ∧ Given σ.st.S f N md a p ∧ (t.name, a) ∈ au :=
    fun t md hm => look (o := t.opd) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(.derive t.opd md, some t.name),
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨(t, md), hm, rfl⟩))), rfl⟩)))
      (hint t (List.of_mem_zip hm).1)
  have hdst : ∀ t ∈ s.dest, ∃ a p, q.env t.name = some (.desig a p) ∧ Given σ.st.S f N .modify a p ∧ (t.name, a) ∈ au :=
    fun t hm => look (o := t.opd) (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(.derive t.opd .modify, some t.name),
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map.2 ⟨t, by simpa using hm, rfl⟩))), rfl⟩)))
      fun w hw e => hin₃ _ (harg w (List.mem_filter.1 hw).1).1 t.name (List.mem_append_right _ (List.mem_map_of_mem (by simpa using hm))) e.symm
  have hargs : ∀ v ∈ vs, ∀ p₀, g.params[v.1]? = some p₀ → ∀ md, p₀.mode.yields = some md → ∃ a p, v.2 = .desig a p ∧ Given σ.st.S f N md a p := by
    intro v hv p₀ hp₀ md hmd
    obtain ⟨e, he, h₁, h₂⟩ := capture_mem hcap v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 he
    have hm : Site.modeOf g w = some p₀.mode := by
      have h₁ : v.1 = w.param := h₁
      unfold Site.modeOf; rw [← h₁, hp₀]; rfl
    have hy : ∃ x, Site.given g w = some x ∧ Site.yielded g w = .var x := by
      unfold Site.given Site.yielded; rw [hm]
      cases h : p₀.mode <;> rw [h] at hmd <;> first | (cases hmd; done) | exact ⟨_, rfl, rfl⟩
    obtain ⟨x, hx, hy⟩ := hy
    obtain ⟨a, p, h₃, h₄, -⟩ := hname w hw x hx md _ hm hmd
    have h₂ : (Site.yielded g w).eval q.env = some v.2 := h₂
    rw [hy] at h₂
    exact ⟨a, p, Option.some.inj (h₂.symm.trans h₃), h₄⟩
  have himps : ∀ i ∈ is.zip g.implicit, Given σ.st.S f N i.2 i.1.1 i.1.2 := by
    intro i hm
    obtain ⟨t, h₁, h₂⟩ := desigsOf_zip his i hm
    obtain ⟨a, p, h₃, h₄, -⟩ := himp t i.2 h₁
    rw [show (Opd.var t.name).eval q.env = _ from h₃] at h₂
    have h₂ : (a, p) = i.1 := Option.some.inj h₂
    rw [← h₂]; exact h₄
  -- the set in one request
  have hset : ∀ (ds : List (Nat × Nat)) (names : List Nat), ds.map (·.1) = names.map (authOf q.env) → names = s.dest.toList.map (·.name) →
      (vs.filterMap g.yields ++ is.map (·.1) ++ ds.map (·.1)).Nodup ∧
        (∀ a ∈ vs.filterMap g.yields ++ is.map (·.1) ++ ds.map (·.1), ∀ b, a ∉ σ.st.S.flat.ancs b) ∧
          ∀ a ∈ vs.filterMap g.yields ++ is.map (·.1) ++ ds.map (·.1), a ∈ au.map (·.2) := by
    intro ds names hds hnm
    have hgm : ∀ w ∈ s.args, ∀ x, Site.given g w = some x → ∃ m md, Site.modeOf g w = some m ∧ m.yields = some md := fun w _ x hx => by
      unfold Site.given at hx
      obtain ⟨m, hm, hx⟩ := Option.bind_eq_some_iff.1 hx
      cases m <;> first | (cases hx; done) | exact ⟨_, _, hm, rfl⟩
    have h₁ : vs.filterMap g.yields = (s.args.filterMap (Site.given g)).map (authOf q.env) := yields_auths hcap fun w hw x hx => by
      obtain ⟨m, md, hm, hmd⟩ := hgm w hw x hx
      obtain ⟨a, p, h, -⟩ := hname w hw x hx md m hm hmd; exact ⟨a, p, h⟩
    have h₂ : is.map (·.1) = (s.implicit.map (·.name)).map (authOf q.env) := desigsOf_auths (by
      have : (s.call g).implicit = (s.implicit.map (·.name)).map .var := by simp [Site.call]
      rw [← this]; exact his)
    rw [h₁, h₂, hds, hnm, ← List.map_append, ← List.map_append]
    have hall : ∀ x ∈ s.args.filterMap (Site.given g) ++ s.implicit.map (·.name) ++ s.dest.toList.map (·.name), (x, authOf q.env x) ∈ au := by
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨w, hw, hx⟩ := List.mem_filterMap.1 hx
          obtain ⟨m, md, hm, hmd⟩ := hgm w hw x hx
          obtain ⟨a, p, h, -, h'⟩ := hname w hw x hx md m hm hmd
          unfold authOf; rw [h]; exact h'
        · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
          obtain ⟨md, hm⟩ : ∃ md, (t, md) ∈ s.implicit.zip g.implicit := by
            have hlen := hs.1.2.1
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 ht
            have hk' : k < g.implicit.length := hlen ▸ hk
            exact ⟨g.implicit[k], List.mem_iff_getElem.2 ⟨k, by rw [List.length_zip]; exact Nat.lt_min.2 ⟨hk, hk'⟩, by simp⟩⟩
          obtain ⟨a, p, h, -, h'⟩ := himp t md hm
          unfold authOf; rw [h]; exact h'
      · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hx
        obtain ⟨a, p, h, -, h'⟩ := hdst t (by simpa using ht)
        unfold authOf; rw [h]; exact h'
    have hnames : (s.args.filterMap (Site.given g) ++ s.implicit.map (·.name) ++ s.dest.toList.map (·.name)).Nodup := by
      obtain ⟨g₁, g₂⟩ := given_nodup (g := g) hin₁
      rw [List.append_assoc]
      exact List.nodup_append.2 ⟨g₁, hin₂, fun a ha b hb => hin₃ a (g₂ a ha) b hb⟩
    refine ⟨?_, ?_, ?_⟩
    · generalize s.args.filterMap (Site.given g) ++ s.implicit.map (·.name) ++ s.dest.toList.map (·.name) = l at hall hnames
      induction l with
      | nil => exact .nil
      | cons x l ih =>
        obtain ⟨hx, hl⟩ := List.nodup_cons.1 hnames
        refine List.nodup_cons.2 ⟨fun hm => ?_, ih (fun y hy => hall y (.tail _ hy)) hl⟩
        obtain ⟨y, hy, e⟩ := List.mem_map.1 hm
        have := nodup_inj hi.distinct (hall y (.tail _ hy)) (hall x (.head _)) e
        cases this; exact hx hy
    · intro a ha b
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact (hi.taken _ (hall x hx)).2.2.1.not_anc _ b (Nat.lt_succ_self b)
    · intro a ha
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
      exact List.mem_map.2 ⟨_, hall x hx, rfl⟩
  split at ht
  · rename_i hd
    cases ht
    have hnone : s.dest = none := by cases h : s.dest with
      | none => rfl
      | some => rw [Site.call, h] at hd; cases hd
    exact ⟨hargs, himps, nofun, hset [] [] rfl (by rw [hnone]; rfl)⟩
  · rename_i o hd
    obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨t, hdt, rfl⟩ : ∃ t, s.dest = some t ∧ o = .var t.name := by
      cases h : s.dest with
      | none => rw [Site.call, h] at hd; cases hd
      | some t => rw [Site.call, h] at hd; cases hd; exact ⟨t, rfl, rfl⟩
    obtain ⟨a, p, h₁, h₂, -⟩ := hdst t hdt
    rw [show (Opd.var t.name).eval q.env = _ from h₁] at hu; cases hu
    refine ⟨hargs, himps, fun d hd => by cases hd; exact h₂, hset [(a, p)] [t.name] ?_ (by rw [hdt]; rfl)⟩
    simp [authOf, h₁]

/-! ## The executions of a program -/

/-- The identities that exist when the declared user code starts (B1.6): the root authorities and the places of the statics, one authority
for each preparation, and those of the locals. -/
def Program.scope (P : Program Θ Empty) : IdSet :=
  upTo ((S3.init P.statics).A.length + P.prep.length + (rootIdx P.locals.toShape).length) ((S3.init P.statics).P.length + P.locals.length)

/-- The literals and the bindings of a program designate identities that exist (B1.1.1–3, B1.6, B4.5.1): those of the entry at its start, and
those of a function in its own frame. It is a condition of formation, on the declarations alone. -/
structure Program.Grounded (P : Program Θ Empty) : Prop where
  funs : P.Local
  entry : P.entry.Inside P.scope .none
  env : ∀ x v, P.entryEnv x = some v → v.Inside P.scope

/-- Before the entry, only the boot control exists; after it, the names of the controls exist (B1.6, B4.5.1). -/
theorem names_boot (hg : P.Grounded) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) : NamesExisting σ ∨ (∀ d, d ≠ 0 → σ.Q d = none) ∧ ∃ q n, σ.Q 0 = some q ∧ q.phase = .prep n := by
  let J : Config (Ctl Θ Empty) → Prop := fun σ => NamesExisting σ ∨
    (∀ d, d ≠ 0 → σ.Q d = none) ∧ ∃ q n, σ.Q 0 = some q ∧ q.phase = .prep n ∧ n ≤ P.prep.length ∧
      (S3.init P.statics).A.length + n ≤ σ.st.S.A.length ∧ (S3.init P.statics).P.length ≤ σ.st.S.P.length
  suffices J σ from this.imp_right fun ⟨h, q, n, hq, hp, _⟩ => ⟨h, q, n, hq, hp⟩
  have h0 : J P.init := .inr ⟨fun d hd => by simp [Program.init, hd], bootCtl, 0, by simp [Program.init], rfl, Nat.zero_le _, Nat.le_refl _, Nat.le_refl _⟩
  refine (hr.invariant (Inv := J) (fun σ a σ' hσ h => ?_) (fun σ₁ h => by rcases h with h | h <;> cases h; exact h0)).2 σ (.inl rfl)
  rcases h with h | h
  · rcases hσ with hb | ⟨hd, q, n, hq, hph, hn, hA, hpl⟩
    · refine .inl fun d q hq => ?_
      have := others_step (c := d + 1) (HA := fun a => a ∈ ([] : List (Nat × Nat)).map (·.2)) (HP := fun _ => False) hg.funs h
        (fun _ h => (nomatch h)) (fun _ h => h.elim) (fun _ => open_but nofun) (fun d _ q hq => hb d q hq)
        (fun hl hac => by
          obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
            cases h with
            | tau h | op h | failed h | complete h => exact ⟨_, h⟩
          exact ⟨q, _, _, hac ▸ hq, (hb _ q hq).2 (launches_at h hl hq).1⟩)
      exact this d (Nat.ne_of_lt (Nat.lt_succ_self d)) q hq
    · -- the boot control
      have hac : a.ctx = 0 := Decidable.byContradiction fun hne => by
        have : ∃ q, σ.Q a.ctx = some q := by
          cases h with
          | tau h | op h | failed h | complete h => exact ⟨_, h⟩
        rw [hd _ hne] at this; obtain ⟨_, h⟩ := this; cases h
      have hd' : ∀ d, d ≠ 0 → σ'.Q d = none := fun d hne => (others_same h (fun hl => by have := (launches_at h hl (hac ▸ hq)).1; rw [hph] at this; exact this) d (hac ▸ hne)).trans (hd d hne)
      have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
      cases h with
      | tau hq₀ ht =>
        simp only [Act.ctx] at hac; subst hac
        cases Option.some.inj (hq₀.symm.trans hq)
        have := (tauStep_iff.1 ht).1; rw [hph] at this; exact this.elim
      | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hph; cases hph
      | failed => exact (by assumption : Empty).elim
      | @op d q₀ r o out hq₀ hr _ hout =>
        simp only [Act.ctx] at hac; subst hac
        cases Option.some.inj (hq₀.symm.trans hq)
        cases r with
        | ext x => exact x.elim
        | core d' =>
          have hself := next_core hr hout (st := out.st)
          obtain ⟨res, hs, -⟩ := hout
          obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
          have hq' : (σ.next 0 ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st).Q 0 = some (resumeDone P q res.1 res.2) := by
            have hre := hs.2.2.2.2.2
            subst hre
            refine hself.trans (ite_eq_right fun h => ?_)
            have : d' = .finish := by cases d' <;> first | rfl | cases h
            subst this
            have := (finish_end hr).1; rw [hph] at this; cases this
          have hdone : resumeDone P q res.1 res.2 = if n < P.prep.length then { q with phase := .prep (n + 1) }
              else { phase := .entry, env := P.entryEnv, cur := .run P.entry } := by
            unfold resumeDone; rw [hph]
          rw [hdone] at hq'
          obtain ⟨ph, env, pay, cur, k, nx⟩ := q
          simp only at hph; subst hph
          simp only [request] at hr
          split at hr
          · rename_i src rg md hget
            cases hr
            have hlt := (List.getElem?_eq_some_iff.1 hget).1
            rw [ite_eq_left hlt] at hq'
            refine .inr ⟨hd', _, n + 1, hq', rfl, hlt, ?_, Nat.le_trans hpl hc.places⟩
            show _ ≤ out.st.S.A.length
            rw [hS]; show _ ≤ (σ.st.S.A ++ [_]).length
            rw [List.length_append]; simp only [List.length_singleton]; omega
          · rename_i hget
            cases hr
            have hge := List.getElem?_eq_none_iff.1 hget
            rw [ite_eq_right (Nat.not_lt.2 hge)] at hq'
            have he := enterEffC_effect hpre
            have hS' : out.st.S = enterEffC σ.st.S 0 P.params P.locals := hS
            rw [← hS'] at he
            have hle : P.scope.Le (shownBut out.st.S []) := ⟨fun b hb => ⟨by
                have hb : b < (S3.init P.statics).A.length + P.prep.length + (rootIdx P.locals.toShape).length := hb
                have := he.auths; omega, List.not_mem_nil⟩, fun p hp => ⟨by
                have hp : p < (S3.init P.statics).P.length + P.locals.length := hp
                have := he.places; omega, id⟩⟩
            refine .inl fun d q hq => ?_
            by_cases hne : d = 0
            · subst hne
              rw [hq'] at hq; cases hq
              exact ⟨fun _ h => (nomatch h), fun _ => ⟨[], [], rfl, rfl, ⟨fun x _ v hv => (hg.env x v hv).mono hle, nofun⟩, nofun,
                hg.entry.mono hle, trivial⟩⟩
            · rw [hd' d hne] at hq; cases hq
  · cases h <;> exact hσ

/-- **On every execution from the start, each control names identities of the state only** (B1.6, B2.1.4, B4.5.1), once the declared user code
has started. -/
theorem names_run (hg : P.Grounded) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hb : ∀ q, σ.Q 0 = some q → q.phase.Begun) : NamesExisting σ :=
  (names_boot hg hr).resolve_right fun ⟨_, q, n, hq, hp⟩ => hb q hq n hp

/-- The same as soon as a control has begun, that of a created context included. -/
theorem names_run_at (hg : P.Grounded) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hb : q.phase.Begun) : NamesExisting σ :=
  (names_boot hg hr).resolve_right fun ⟨h, q₀, n, hq₀, hp⟩ => by
    by_cases hc : c = 0
    · subst hc; cases Option.some.inj (hq.symm.trans hq₀); exact hb n hp
    · rw [h c hc] at hq; cases hq

end

end Ern.ControlFlow
