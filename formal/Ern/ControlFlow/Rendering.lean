import Ern.ControlFlow.Returning

/-!
# The control of a function with a channel (B4.6.1, B5.1.2–3)

The positions of the control in an activation of a function whose body returns by its constructs only (`Rends`), above the delimiter `Kb` of its invocation:

* `Installs`: in the prologue, that has neither a transfer nor a head on the place of the result;
* `InBody`: in the body, before any return has passed its boundary: at a part of the body whose outcomes are accepted by what encloses it (`accepts`, `Tail`), in a deferred action or in a call that it has opened, or in the
  evaluation of a return. `body_step`: a step stays there, or is at the boundary of a return (`Fronts`);
* `Leaves`: a transfer to the returns is on its way, through the activations that it leaves and through their actions. `leaves_step`: a step stays there, or the transfer has landed at the end of the body.

So the end of the body is reached by the transfer of a return only. These are laws of the control alone.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## What the continuations accept -/

section
variable (T : ResultSlot Θ) (h : Channel) (s : UnitShape)

/-- The outcomes that the continuations `M` accept, if what follows them accepts `A` (B1.2): a normal end goes on with the first of them, and a transfer passes them up to its target. -/
def accepts (A : Option Way → Prop) : List (Kont Θ X) → Option Way → Prop
  | [] => A
  | .seq p :: M => outcome (Rends T h s (accepts A M) p) (accepts A M)
  | .loop p :: M => outcome (Rends T h s (outcome True (accepts A M)) p) (accepts A M)
  | .block ℓ _ :: M => landing ℓ (accepts A M)
  | .scope _ :: M => accepts A M
  | .closing _ _ _ _ _ :: _ | .frame _ :: _ => fun _ => False

/-- A transfer to the returns passes the continuation (B2.6). -/
def Clears (κ : Kont Θ X) : Prop := ∀ w : Way, w.target = T.ret → κ.Passed w

/-- The region of a return, opened with the identity `i`. -/
def Returning.act (r : Returning Θ X) (i : Nat) : Activation Θ X := (r.guarded T h).act i

theorem Returning.act_bare (r : Returning Θ X) (i : Nat) : (Kont.scope (r.act T h i) : Kont Θ X).bare = .scope (r.act T h i) := rfl

/-- The end of the continuations of an evaluation, with the outcomes that it accepts: the block of the returns, which accepts none of them, since a transfer to the returns is that of a construct; or the evaluation of a return,
whose other stages come next. -/
inductive Tail (Kb : List (Kont Θ X)) : List (Kont Θ X) → (Option Way → Prop) → Prop where
  | base : Tail Kb (.block T.ret none :: Kb) (fun _ => False)
  | stage {r : Returning Θ X} {l : List (SiteStage Θ X)} {i : Nat} {M Kt : List (Kont Θ X)} {A : Option Way → Prop} : r.Formed T h s →
      (∀ t ∈ l, t ∈ r.stages) → (∀ w, .eval w ∈ l → Rends T h s (outcome True (accepts T h s A M)) w.eval) → (∀ κ ∈ M, Clears T κ) → Tail Kb Kt A →
      Tail Kb (.seq (staging l (r.guarded T h).rest) :: .scope (r.act T h i) :: (M ++ Kt)) (outcome True (accepts T h s A M))

/-- What an active evaluation can give is accepted. -/
def Cur.Accepted (A : Option Way → Prop) : Cur Θ X → Prop
  | .run p | .opening _ p => Rends T h s A p
  | .leave w => A (some w)
  | .close v _ _ => A v

/-- What a suspended closing or a suspended caller resumes with is accepted. -/
def Kont.Resumes (A : Option Way → Prop) : Kont Θ X → Prop
  | .closing v _ _ _ _ => A v
  | .frame _ => A none
  | _ => False

/-- The control is in the body, before the boundary of every return that it has started. -/
inductive InBody (Kb : List (Kont Θ X)) (q : Ctl Θ X) : Prop where
  | body {B : Plan Θ X} : q.cur = .run (.block T.ret none B) → q.kont.map Kont.bare = Kb → Rends T h s (fun _ => False) B → InBody Kb q
  | inside {M Kt : List (Kont Θ X)} {A : Option Way → Prop} : q.kont.map Kont.bare = M ++ Kt → Tail T h s Kb Kt A → (∀ κ ∈ M, Clears T κ) → q.cur.Accepted T h s (accepts T h s A M) → InBody Kb q
  | away {N M Kt : List (Kont Θ X)} {κ : Kont Θ X} {A : Option Way → Prop} : q.kont.map Kont.bare = N ++ κ :: (M ++ Kt) → Tail T h s Kb Kt A → (∀ κ ∈ M, Clears T κ) →
      κ.Resumes (accepts T h s A M) → InBody Kb q
  | opening {r : Returning Θ X} {i : Nat} {M Kt : List (Kont Θ X)} {A : Option Way → Prop} : q.cur = .opening (r.act T h i) (staging r.stages (r.guarded T h).rest) →
      q.kont.map Kont.bare = M ++ Kt → r.Formed T h s → (∀ w, .eval w ∈ r.stages → Rends T h s (outcome True (accepts T h s A M)) w.eval) → (∀ κ ∈ M, Clears T κ) → Tail T h s Kb Kt A → InBody Kb q
  | start {r : Returning Θ X} {i : Nat} {t : SiteStage Θ X} {l : List (SiteStage Θ X)} {M Kt : List (Kont Θ X)} {A : Option Way → Prop} :
      q.cur = .run (staging (t :: l) (r.guarded T h).rest) → q.kont.map Kont.bare = .scope (r.act T h i) :: (M ++ Kt) → r.Formed T h s → (∀ t' ∈ t :: l, t' ∈ r.stages) →
      (∀ w, .eval w ∈ t :: l → Rends T h s (outcome True (accepts T h s A M)) w.eval) → (∀ κ ∈ M, Clears T κ) → Tail T h s Kb Kt A → InBody Kb q

/-- The control is at the boundary of a return: its evaluations are complete, and nothing is established in `P` yet. -/
def Fronts (Kb : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  ∃ (r : Returning Θ X) (i : Nat) (J : List (Kont Θ X)), r.Formed T h s ∧ q.cur = .run (r.guarded T h).rest ∧ q.kont.map Kont.bare = .scope (r.act T h i) :: (J ++ .block T.ret none :: Kb) ∧
    ∀ κ ∈ J, Clears T κ

/-- A transfer by `w`, to the returns, is on its way (B2.8.1; B5.1.3): it passes the continuations, closes an activation, or one of the actions of this closing runs. -/
inductive Leaves (w : Way) (Kb : List (Kont Θ X)) (q : Ctl Θ X) : Prop where
  | path {J : List (Kont Θ X)} : q.kont.map Kont.bare = J ++ .block T.ret none :: Kb → (∀ κ ∈ J, Clears T κ) → (q.cur = .leave w ∨ ∃ A t, q.cur = .close (some w) A t) → Leaves w Kb q
  | away {N J : List (Kont Θ X)} {v : Option LVal} {A : Activation Θ X} {a : Action Θ X} {t : List (Todo Θ X)} :
      q.kont.map Kont.bare = N ++ .closing (some w) v A a t :: (J ++ .block T.ret none :: Kb) → (∀ κ ∈ J, Clears T κ) → Leaves w Kb q

/-- A plan of a prologue (B4.5.1): a sequence of heads that designate no element of `P`. -/
def Plan.Installs : Plan Θ X → Prop
  | .skip => True
  | .op hd _ p q => (∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k) ∧ (∀ y os, hd ≠ .ext y os) ∧ p.Installs ∧ q.Installs
  | .seq p q => p.Installs ∧ q.Installs
  | _ => False

/-- The control is in the prologue, before the body `B`. -/
def Installing (Kb : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  ∃ (M : List (Kont Θ X)) (B : Plan Θ X), q.kont.map Kont.bare = M ++ .seq (.block T.ret none B) :: Kb ∧ Rends T h s (fun _ => False) B ∧ (∀ κ ∈ M, ∃ p : Plan Θ X, κ = .seq p ∧ p.Installs T s) ∧
    ∃ p, q.cur = .run p ∧ p.Installs T s

end

/-! ## The derivation of a part of the body -/

section
variable {T : ResultSlot Θ} {h : Channel} {s : UnitShape} {A : Option Way → Prop}

/-- What a derivation says of a plan, by its form. -/
def RendsView (T : ResultSlot Θ) (h : Channel) (s : UnitShape) (A : Option Way → Prop) : Plan Θ X → Prop
  | .skip | .intro _ _ | .call _ | .launch _ _ | .register _ _ => A none
  | .trap => True
  | .exit w _ => w.target ≠ T.ret ∧ A (some w)
  | .op hd _ p q => (∀ o ∈ hd.opds, ∀ k < s.length, o ≠ T.out k) ∧ (∀ y os, hd ≠ .ext y os) ∧ A none ∧ Rends T h s A p ∧ Rends T h s A q
  | .seq p q => Rends T h s (outcome True A) p ∧ Rends T h s A q
  | .cond _ p q => Rends T h s A p ∧ Rends T h s A q
  | .edge _ _ q => Rends T h s A q
  | .loop p => Rends T h s (outcome True A) p
  | .block ℓ _ p => ℓ ≠ T.ret ∧ Rends T h s (landing ℓ A) p
  | .scope d p => Rends T h s A p ∨ ∃ r : Returning Θ X, d = (r.guarded T h).region ∧ p = staging r.stages (r.guarded T h).rest ∧ r.Formed T h s ∧ ∀ w, .eval w ∈ r.stages → Rends T h s (outcome True A) w.eval

theorem Rends.view {q : Plan Θ X} (H : Rends T h s A q) : RendsView T h s A q := by
  cases H with
  | ret hr he => exact .inr ⟨_, rfl, rfl, hr, he⟩
  | skip h | intro h | call h | launch h | register h => exact h
  | trap => trivial
  | exit h₁ h₂ => exact ⟨h₁, h₂⟩
  | op h₁ h₂ h₃ h₄ h₅ => exact ⟨h₁, h₂, h₃, h₄, h₅⟩
  | seq h₁ h₂ | cond h₁ h₂ => exact ⟨h₁, h₂⟩
  | edge h | loop h => exact h
  | block h₁ h₂ => exact ⟨h₁, h₂⟩
  | scope h => exact .inl h

/-- The end of the continuations of the body is that of its returns. -/
theorem Tail.clear {Kb Kt : List (Kont Θ X)} (ht : Tail T h s Kb Kt A) : ∃ J, Kt = J ++ .block T.ret none :: Kb ∧ ∀ κ ∈ J, Clears T κ := by
  induction ht with
  | base => exact ⟨[], rfl, fun _ h => (nomatch h)⟩
  | @stage r l i M Kt A _ _ _ hM _ ih =>
    obtain ⟨J, rfl, hJ⟩ := ih
    refine ⟨.seq (staging l (r.guarded T h).rest) :: .scope (r.act T h i) :: (M ++ J), by rw [List.cons_append, List.cons_append, List.append_assoc], fun κ hκ => ?_⟩
    rcases List.mem_cons.1 hκ with rfl | hκ
    · exact fun _ _ => trivial
    · rcases List.mem_cons.1 hκ with rfl | hκ
      · exact fun _ _ => trivial
      · exact (List.mem_append.1 hκ).elim (hM κ) (hJ κ)

theorem Tail.ne {Kb Kt : List (Kont Θ X)} (ht : Tail T h s Kb Kt A) : Kt ≠ [] := by cases ht <;> nofun

/-- The first stage of a protocol of a return is an evaluation of the body, or a head that designates nothing of `P`. -/
private theorem stage_rends {r : Returning Θ X} (hr : r.Formed T h s) {t : SiteStage Θ X} (ht : t ∈ r.stages) (he : ∀ w, t = .eval w → Rends T h s (outcome True A) w.eval) :
    Rends T h s (outcome True A) t.plan := by
  rcases hr.guarded.shape t ht with ⟨w, rfl⟩ | ⟨o, x, rfl | rfl, -⟩
  · exact he w rfl
  · exact .op (hr.staged _ _ ht) nofun trivial (.skip trivial) (.skip trivial)
  · exact .op (hr.staged _ _ ht) nofun trivial (.skip trivial) (.skip trivial)

/-! ## The steps -/

/-- The next stage of a return: another one, or its boundary. -/
private theorem next_stage {Kb : List (Kont Θ X)} {q : Ctl Θ X} {r : Returning Θ X} {i : Nat} {l : List (SiteStage Θ X)} {M Kt : List (Kont Θ X)} (hr : r.Formed T h s) (hl : ∀ t ∈ l, t ∈ r.stages)
    (he : ∀ w, .eval w ∈ l → Rends T h s (outcome True (accepts T h s A M)) w.eval) (hM : ∀ κ ∈ M, Clears T κ) (ht : Tail T h s Kb Kt A) (hc : q.cur = .run (staging l (r.guarded T h).rest))
    (hk : q.kont.map Kont.bare = .scope (r.act T h i) :: (M ++ Kt)) : InBody T h s Kb q ∨ Fronts T h s Kb q := by
  cases l with
  | cons t l => exact .inl (.start hc hk hr hl he hM ht)
  | nil =>
    obtain ⟨J, rfl, hJ⟩ := ht.clear
    exact .inr ⟨r, i, M ++ J, hr, hc, by rw [hk, List.append_assoc], fun κ hκ => (List.mem_append.1 hκ).elim (hM κ) (hJ κ)⟩

/-- **A step of the body stays in the body, or reaches the boundary of a return** (B5.1.2–3; B1.2): the body neither completes normally nor transfers to its returns by itself. -/
theorem body_step {Kb : List (Kont Θ X)} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (hu : q.phase.User) (hq : InBody T h s Kb q) (hm : Move Θ X q e q') : InBody T h s Kb q' ∨ Fronts T h s Kb q' := by
  cases hq with
  | body hc hk hB =>
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk hu; subst hc
    cases hm with
    | block =>
      have h₁ : Rends T h s (accepts (X := X) T h s (fun _ => False) []) _ := hB
      exact .inl (.inside (M := []) (Kt := .block T.ret none :: Kb) (A := fun _ => False) (by rw [List.map_cons, hk]; rfl) Tail.base (fun _ h => (nomatch h)) h₁)
    | complete => exact hu.elim
  | @opening r i M Kt A hc hk hr he hM ht =>
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk hu; subst hc
    cases hm with
    | opened => exact next_stage (i := i) hr (fun _ h => h) he hM ht rfl (by rw [List.map_cons, hk, Returning.act_bare])
    | created _ hd => cases hd
    | complete => exact hu.elim
  | @start r i t l M Kt A hc hk hr hl he hM ht =>
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk hu; subst hc
    cases hm with
    | seq =>
      refine .inl (.inside (M := []) (by rw [List.map_cons, hk]; rfl) (.stage (i := i) hr (fun t ht => hl t (.tail _ ht)) (fun w hw => he w (.tail _ hw)) hM ht) (fun _ h => (nomatch h)) ?_)
      exact stage_rends hr (hl t (.head _)) fun w hw => he w (hw ▸ .head _)
    | complete => exact hu.elim
  | @away N M Kt κ A hk ht hM hκ =>
    obtain ⟨N₀, k₁, hk₀, hN, hk₁⟩ := List.map_eq_append_iff.1 hk
    obtain ⟨κ₀, Z, rfl, hκ₀, hZ⟩ := List.map_eq_cons_iff.1 hk₁
    have hap : κ₀.Apart := by
      cases κ₀ <;> first | trivial | (rw [← hκ₀] at hκ; exact hκ.elim)
    rcases move_above hm hap hk₀ with ⟨rfl, hc⟩ | ⟨N', hk', -⟩
    · obtain ⟨ph, env, pay, cur, k, n⟩ := q
      simp only [List.nil_append] at hc hk₀ hu; subst hc; subst hk₀
      cases hm with
      | finish =>
        refine .inl (.inside (M := M) hZ ht hM ?_)
        rw [← hκ₀] at hκ; exact hκ
      | deliver =>
        refine .inl (.away (N := []) (κ := κ) (M := M) (by rw [List.map_cons, hZ, ← hκ₀]; rfl) ht hM hκ)
      | back =>
        refine .inl (.inside (M := M) hZ ht hM ?_)
        rw [← hκ₀] at hκ; exact .skip hκ
      | next | again | blockEnd | bodyEnd => exact hap.elim
      | complete => exact hu.elim
    · exact .inl (.away (N := N'.map Kont.bare) (by rw [hk', List.map_append, List.map_cons, hκ₀, hZ]) ht hM hκ)
  | @inside M Kt A hk ht hM hc =>
    have push : ∀ {κ : Kont Θ X} {k₁}, q'.kont = κ :: k₁ → k₁.map Kont.bare = q.kont.map Kont.bare → Clears T κ.bare → q'.cur.Accepted T h s (accepts T h s A (κ.bare :: M)) → InBody T h s Kb q' ∨ Fronts T h s Kb q' :=
      fun h₁ h₂ h₃ h₄ => .inl (.inside (M := _ :: M) (by rw [h₁, List.map_cons, h₂, hk]; rfl) ht (List.forall_mem_cons.2 ⟨h₃, hM⟩) h₄)
    have same : q'.kont.map Kont.bare = q.kont.map Kont.bare → q'.cur.Accepted T h s (accepts T h s A M) → InBody T h s Kb q' ∨ Fronts T h s Kb q' := fun h₁ h₂ => .inl (.inside (h₁.trans hk) ht hM h₂)
    have skips : ∀ {A' : Option Way → Prop}, A' none → (Cur.run .skip : Cur Θ X).Accepted T h s A' := fun h => .skip h
    -- a continuation is removed
    have pop : ∀ {κ : Kont Θ X} {k : List (Kont Θ X)}, q.kont = κ :: k → q'.kont = k → (∀ M', M = κ.bare :: M' → q'.cur.Accepted T h s (accepts T h s A M')) →
        (M = [] → InBody T h s Kb q' ∨ Fronts T h s Kb q') → InBody T h s Kb q' ∨ Fronts T h s Kb q' := by
      intro κ k h₁ h₂ h₃ h₄
      cases M with
      | nil => exact h₄ rfl
      | cons κ' M' =>
        rw [h₁, List.map_cons, List.cons_append, List.cons.injEq] at hk
        obtain ⟨rfl, hk⟩ := hk
        exact .inl (.inside (M := M') (by rw [h₂]; exact hk) ht (fun κ hκ => hM κ (.tail _ hκ)) (h₃ M' rfl))
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    have atEnd : M = [] → k.map Kont.bare = Kt := fun h => by subst h; exact hk
    cases hm with
    | next =>
      have hc : accepts T h s A M none := hc.view
      refine pop rfl rfl (fun M' h => by subst h; exact hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | stage hr hl he hM₁ ht₁ =>
        rw [List.map_cons, List.cons.injEq] at hk
        exact next_stage hr hl he hM₁ ht₁ (congrArg Cur.run (by have := hk.1; simpa [Kont.bare] using this)) hk.2
    | again =>
      have hc : accepts T h s A M none := hc.view
      cases M with
      | nil =>
        have hk := atEnd rfl
        cases ht with
        | base => exact hc.elim
        | stage => rw [List.map_cons, List.cons.injEq] at hk; cases hk.1
      | cons κ M =>
        rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
        obtain ⟨rfl, -⟩ := hk
        exact same rfl (Rends.mono hc fun e he => by cases e with
          | none => exact hc
          | some w => exact he)
    | blockEnd =>
      have hc : accepts T h s A M none := hc.view
      refine pop rfl rfl (fun M' h => by subst h; exact skips hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | stage => rw [List.map_cons, List.cons.injEq] at hk; cases hk.1
    | bodyEnd =>
      have hc : accepts T h s A M none := hc.view
      refine pop rfl rfl (fun M' h => by subst h; exact hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | stage => rw [List.map_cons, List.cons.injEq] at hk; cases hk.1
    | finish =>
      exfalso
      cases M with
      | nil =>
        have hk := atEnd rfl
        cases ht <;> (rw [List.map_cons, List.cons.injEq] at hk; cases hk.1)
      | cons κ M =>
        rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
        exact hM κ (.head _) ⟨T.ret, .ordinary, 0⟩ rfl |> fun h => by rw [← hk.1] at h; exact h
    | back =>
      exfalso
      cases M with
      | nil =>
        have hk := atEnd rfl
        cases ht <;> (rw [List.map_cons, List.cons.injEq] at hk; cases hk.1)
      | cons κ M =>
        rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
        exact hM κ (.head _) ⟨T.ret, .ordinary, 0⟩ rfl |> fun h => by rw [← hk.1] at h; exact h
    | deliver =>
      exfalso
      cases M with
      | nil =>
        have hk := atEnd rfl
        cases ht <;> (rw [List.map_cons, List.cons.injEq] at hk; cases hk.1)
      | cons κ M =>
        rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
        exact hM κ (.head _) ⟨T.ret, .ordinary, 0⟩ rfl |> fun h => by rw [← hk.1] at h; exact h
    | passSeq =>
      have hc : accepts T h s A M (some _) := hc
      refine pop rfl rfl (fun M' h => by subst h; exact hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | @stage r l i M₁ Kt₁ A₁ hr hl he hM₁ ht₁ =>
        rw [List.map_cons, List.cons.injEq] at hk
        exact .inl (.inside (M := .scope _ :: M₁) hk.2 ht₁ (List.forall_mem_cons.2 ⟨fun _ _ => trivial, hM₁⟩) hc)
    | passLoop | bodyLeft =>
      have hc : accepts T h s A M (some _) := hc
      refine pop rfl rfl (fun M' h => by subst h; exact hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | stage => rw [List.map_cons, List.cons.injEq] at hk; cases hk.1
    | passBlock _ hn =>
      have hc : accepts T h s A M (some _) := hc
      refine pop rfl rfl (fun M' h => by
        subst h
        have hc : landing _ _ (some _) := hc
        unfold landing at hc; simp only [hn, ite_false] at hc; exact hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | stage => rw [List.map_cons, List.cons.injEq] at hk; cases hk.1
    | land _ ht' =>
      have hc : accepts T h s A M (some _) := hc
      refine pop rfl rfl (fun M' h => by
        subst h
        have hc : landing _ _ (some _) := hc
        unfold landing at hc; simp only [ht', ite_true] at hc; exact skips hc) fun h => ?_
      have hk₀ := atEnd h; clear hk; have hk := hk₀; clear hk₀; subst h
      cases ht with
      | base => exact hc.elim
      | stage => rw [List.map_cons, List.cons.injEq] at hk; cases hk.1
    | seq =>
      have hc := hc.view
      exact push rfl rfl (fun _ _ => trivial) (Rends.mono hc.1 (outcome.mono (fun _ => hc.2) fun _ h => h))
    | cond => have hc := hc.view; exact same rfl (by split; exact hc.1; exact hc.2)
    | edge => exact same rfl hc.view
    | loop =>
      have hc : Rends T h s (outcome True (accepts T h s A M)) _ := hc.view
      exact push rfl rfl (fun _ _ => trivial) (Rends.mono hc (outcome.mono (fun _ => hc) fun _ h => h))
    | block => have hc := hc.view; exact push rfl rfl (fun w hw => by show w.target ≠ _; rw [hw]; exact Ne.symm hc.1) hc.2
    | exit => exact same rfl hc.view.2
    | intro _ _ hl => exact same (onLexical_bare (f := (·.introduce _)) (fun _ => rfl) hl) (skips hc.view)
    | register _ _ _ hl => exact same (onLexical_bare (f := (·.enroll _)) (fun _ => rfl) hl) (skips hc.view)
    | enter =>
      rcases hc.view with hc | ⟨r, rfl, rfl, hr, he⟩
      · exact same rfl hc
      · exact .inl (.opening rfl hk hr he hM ht)
    | opened | created => exact push rfl rfl (fun _ _ => trivial) hc
    | fin | free => exact same rfl hc
    | @start _ _ _ w A' a' t' => exact .inl (.away (N := []) (κ := .closing w pay A' a' t') (by rw [List.map_cons, hk]; rfl) ht hM hc)
    | @retire _ _ _ w =>
      refine same rfl ?_
      cases w with
      | none => exact skips hc
      | some w => exact hc
    | op _ _ hp =>
      have hc := hc.view
      refine same rfl ?_
      rcases hp with rfl | rfl | rfl | ⟨_, _, _, _, hx, rfl⟩
      · exact skips hc.2.2.1
      · exact hc.2.2.2.1
      · exact hc.2.2.2.2
      · exact absurd hx (hc.2.1 _ _)
    | call => exact .inl (.away (N := []) (κ := Kont.bare (.frame _)) (by show _ :: _ = _; rw [hk]; rfl) ht hM hc.view)
    | launch => exact same rfl (skips hc.view)
    | epilogue | status | quit | ended =>
      exfalso
      have := (List.append_eq_nil_iff.1 hk.symm).2
      exact ht.ne this
    | complete => exact hu.elim

/-- **A transfer to the returns stays on its way, or lands at the end of the body** (B2.8.1; B5.1.3): no other block, action nor activation retains it. -/
theorem leaves_step {w : Way} (hw : w.target = T.ret) {Kb : List (Kont Θ X)} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (hu : q.phase.User) (hq : Leaves T w Kb q) (hm : Move Θ X q e q') :
    Leaves T w Kb q' ∨ q'.cur = .run .skip ∧ q'.kont.map Kont.bare = Kb := by
  cases hq with
  | @away N J v A a t hk hJ =>
    obtain ⟨N₀, k₁, hk₀, hN, hk₁⟩ := List.map_eq_append_iff.1 hk
    obtain ⟨κ₀, Z, rfl, hκ₀, hZ⟩ := List.map_eq_cons_iff.1 hk₁
    obtain rfl : κ₀ = .closing (some w) v A a t := by cases κ₀ <;> first | exact hκ₀ | cases hκ₀
    rcases move_frame hm hk₀ with ⟨rfl, hc, -, rfl⟩ | ⟨N', hk', -⟩
    · exact .inl (.path hZ hJ (.inr ⟨_, _, rfl⟩))
    · exact .inl (.away (N := N'.map Kont.bare) (by rw [hk', List.map_append, List.map_cons, hZ]; rfl) hJ)
  | @path J hk hJ hc =>
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hk hc hu
    have pop : ∀ {κ : Kont Θ X} {k₁ : List (Kont Θ X)}, k = κ :: k₁ → κ.Passed w → q'.kont = k₁ → (q'.cur = .leave w ∨ ∃ A t, q'.cur = .close (some w) A t) → Leaves T w Kb q' := by
      intro κ k₁ h₁ h₂ h₃ h₄
      cases J with
      | nil =>
        rw [h₁, List.map_cons, List.nil_append, List.cons.injEq] at hk
        cases κ with
        | block => simp only [Kont.bare, Kont.block.injEq] at hk; exact absurd (hw.trans hk.1.1.symm) h₂
        | _ => cases hk.1
      | cons κ' J =>
        rw [h₁, List.map_cons, List.cons_append, List.cons.injEq] at hk
        exact .path (J := J) (by rw [h₃]; exact hk.2) (fun κ hκ => hJ κ (.tail _ hκ)) h₄
    rcases hc with rfl | ⟨A, t, rfl⟩
    · cases hm with
      | passSeq => exact .inl (pop rfl trivial rfl (.inl rfl))
      | passLoop => exact .inl (pop rfl trivial rfl (.inl rfl))
      | passBlock _ hn => exact .inl (pop rfl hn rfl (.inl rfl))
      | bodyLeft => exact .inl (pop rfl trivial rfl (.inr ⟨_, _, rfl⟩))
      | land _ ht =>
        cases J with
        | nil =>
          rw [List.map_cons, List.nil_append, List.cons.injEq] at hk
          exact .inr ⟨rfl, hk.2⟩
        | cons κ' J =>
          rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
          have := hJ κ' (.head _) w hw
          rw [← hk.1] at this; exact absurd ht this
      | complete => exact hu.elim
    · cases hm with
      | fin | free => exact .inl (.path hk hJ (.inr ⟨_, _, rfl⟩))
      | start => exact .inl (.away (N := []) (by rw [List.map_cons, hk]; rfl) hJ)
      | retire => exact .inl (.path hk hJ (.inl rfl))
      | complete => exact hu.elim

/-- **A step of the prologue stays in it, or starts the body** (B4.5.1). -/
theorem installing_step {Kb : List (Kont Θ X)} {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (hu : q.phase.User) (hq : Installing T h s Kb q) (hm : Move Θ X q e q') :
    Installing T h s Kb q' ∨ InBody T h s Kb q' := by
  obtain ⟨M, B, hk, hB, hM, p, hc, hp⟩ := hq
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hk hc hu; subst hc
  cases hm with
  | next =>
    cases M with
    | nil =>
      rw [List.map_cons, List.nil_append, List.cons.injEq] at hk
      exact .inr (.body (congrArg Cur.run (by have := hk.1; simpa [Kont.bare] using this)) hk.2 hB)
    | cons κ M =>
      rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
      obtain ⟨p, h₁, h₂⟩ := hM κ (.head _)
      have h₃ := hk.1.trans h₁
      simp only [Kont.bare, Kont.seq.injEq] at h₃
      exact .inl ⟨M, B, hk.2, hB, fun κ hκ => hM κ (.tail _ hκ), p, congrArg Cur.run h₃, h₂⟩
  | seq => exact .inl ⟨.seq _ :: M, B, by rw [List.map_cons, hk]; rfl, hB, List.forall_mem_cons.2 ⟨⟨_, rfl, hp.2⟩, hM⟩, _, rfl, hp.1⟩
  | op _ _ ho =>
    refine .inl ⟨M, B, hk, hB, hM, _, rfl, ?_⟩
    rcases ho with rfl | rfl | rfl | ⟨_, _, _, _, hx, rfl⟩
    · trivial
    · exact hp.2.2.1
    · exact hp.2.2.2
    · exact absurd hx (hp.2.1 _ _)
  | cond | edge | loop | block | exit | intro | register | enter | call | launch => exact hp.elim
  | again | blockEnd | bodyEnd | finish | deliver | back =>
    exfalso
    cases M with
    | nil => rw [List.map_cons, List.nil_append, List.cons.injEq] at hk; cases hk.1
    | cons κ M =>
      rw [List.map_cons, List.cons_append, List.cons.injEq] at hk
      obtain ⟨p, h₁, -⟩ := hM κ (.head _)
      cases hk.1.trans h₁
  | epilogue | status | quit | ended => cases M <;> cases hk
  | complete => exact hu.elim

end

end Ern.ControlFlow
