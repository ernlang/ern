import Ern.ControlFlow.ScopeFrame

/-!
# Structured control: exit paths, order of the actions, iterations

Exploratory formalization of block B2 of the control flow design text, sections B2.5.1, B2.6.1,
B2.7.2 and B2.8.1, on any operation interface.

* `ExitPath t K P B`: the continuation `K` is `P ++ B`, `P` the items the resolution of a transfer
  to `t` removes and `B` the continuation it lands on (B2.6.1); `exitPath_of_forms`: a
  well-formed transfer has one, and `exitItems`, `kept` read it.
* `Exiting`: the control state during that resolution; `exit_path`: along any run, up to the first
  landing, the kept part stays a suffix, the exit items removed so far are a prefix of
  `exitItems t K`, from the top down, and activations stacked meanwhile are above the item being
  closed.
* `actions_order`: the actions started for an activation being closed are a prefix of the selected
  actions, all of them once the activation is removed (B2.7.2).
* `iterations`: each iteration starts on the loop and the continuation at the entry of the loop
  (B2.5.1).
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-! ## Inversions -/

/-- A step of a control state in front of a transfer is a control step. -/
theorem tstep_xfer {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {t : Target} {cls : ExitClass} (h : TStep S c th l th') (hf : th.focus = .xfer t cls) :
    CtlShape th th' := by
  cases h with
  | ctl _ hc => exact ctlStep_shape hc
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op h _ => rw [hf] at h; cases h
    | scope h _ => rw [hf] at h; cases h
    | free h _ _ => rw [hf] at h; cases h
  | fail _ hh =>
    rcases (head_handler hh).2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> rw [hf] at h <;> cases h

/-- A step of a control state in front of the closing of an activation with no action left
removes it: a resumption, or the terminal request of a unit (B2.8.1). -/
theorem tstep_closing_end {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {kd : AKind} {res : ARes} {id : Nat} {k : List (SKont I)} (h : TStep S c th l th')
    (hf : th.focus = .ret) (hk : th.kont = .closing kd [] res id :: k) :
    ((∀ r, kd ≠ .unit r) ∧ ResumeShape th kd res k th') ∨
      ∃ u, kd = .unit u ∧ th' = { th with focus := res.after, kont := k } := by
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | retEnd _ hk' hnu hres =>
      rw [hk] at hk'; cases hk'; exact .inl ⟨hnu, hres⟩
    | retSeq _ hk' => rw [hk] at hk'; cases hk'
    | retAct _ hk' => rw [hk] at hk'; cases hk'
    | retStart _ hk' => rw [hk] at hk'; cases hk'
    | skip h => rw [hf] at h; cases h
    | seq h => rw [hf] at h; cases h
    | ite h => rw [hf] at h; cases h
    | xfer h => rw [hf] at h; cases h
    | block h => rw [hf] at h; cases h
    | loop h => rw [hf] at h; cases h
    | defer h _ => rw [hf] at h; cases h
    | xferSeq h _ => rw [hf] at h; cases h
    | xferAct h _ _ => rw [hf] at h; cases h
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op h _ => rw [hf] at h; cases h
    | scope h _ => rw [hf] at h; cases h
    | free _ hk' _ => rw [hk] at hk'; cases hk'; exact .inr ⟨_, rfl, rfl⟩
  | fail _ hh =>
    rcases (head_handler hh).2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> rw [hf] at h <;> cases h

/-- A step of a control state in front of the closing of an activation with actions left starts
the first one (B2.7.2). -/
theorem tstep_closing_start {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {kd : AKind} {a : SProg I} {rest : List (SProg I)} {res : ARes} {id : Nat}
    {k : List (SKont I)} (h : TStep S c th l th') (hf : th.focus = .ret)
    (hk : th.kont = .closing kd (a :: rest) res id :: k) :
    th'.focus = .run a ∧ th'.kont = .act .root [] th.fresh a :: .closing kd rest res id :: k ∧
      th'.fresh = th.fresh + 1 := by
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | retStart _ hk' => rw [hk] at hk'; cases hk'; exact ⟨rfl, rfl, rfl⟩
    | retEnd _ hk' _ _ => rw [hk] at hk'; cases hk'
    | retSeq _ hk' => rw [hk] at hk'; cases hk'
    | retAct _ hk' => rw [hk] at hk'; cases hk'
    | skip h => rw [hf] at h; cases h
    | seq h => rw [hf] at h; cases h
    | ite h => rw [hf] at h; cases h
    | xfer h => rw [hf] at h; cases h
    | block h => rw [hf] at h; cases h
    | loop h => rw [hf] at h; cases h
    | defer h _ => rw [hf] at h; cases h
    | xferSeq h _ => rw [hf] at h; cases h
    | xferAct h _ _ => rw [hf] at h; cases h
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op h _ => rw [hf] at h; cases h
    | scope h _ => rw [hf] at h; cases h
    | free _ hk' _ => rw [hk] at hk'; cases hk'
  | fail _ hh =>
    rcases (head_handler hh).2 with ⟨_, _, _, h, _⟩ | ⟨_, _, _, h, _⟩ <;> rw [hf] at h <;> cases h

/-- After the removal of an activation in front of `k`, the identities are those of `k` or the
next one (B2.8.1). -/
theorem closing_end_ids {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {kd : AKind} {res : ARes} {id : Nat} {k : List (SKont I)} (h : TStep S c th l th')
    (hf : th.focus = .ret) (hk : th.kont = .closing kd [] res id :: k) :
    ∀ i ∈ itemIds th'.kont, i ∈ itemIds k ∨ i = th.fresh := by
  intro i hi
  rcases tstep_closing_end h hf hk with ⟨-, hres⟩ | ⟨u, -, rfl⟩
  · cases hres with
    | doneIter =>
      rcases List.mem_cons.1 hi with rfl | hi
      · exact .inr rfl
      · exact .inl hi
    | next =>
      rcases List.mem_cons.1 hi with rfl | hi
      · exact .inr rfl
      · exact .inl hi
    | doneOther _ => exact .inl hi
    | brk => exact .inl hi
    | named => exact .inl hi
    | blockHit => exact .inl hi
    | blockMiss _ => exact .inl hi
    | unit => exact .inl hi
  · exact .inl hi

/-! ## Exit paths -/

/-- The continuation `K` is `P ++ B`, `P` being the items the resolution of a transfer to `t`
removes and `B` the continuation it lands on (B2.6.1): `brk` up to the first iteration and its
loop, `next` up to the first iteration, keeping its loop, `named n` up to the block `n`; root
activations and activations being closed are never crossed. -/
inductive ExitPath : Target → List (SKont I) → List (SKont I) → List (SKont I) → Prop where
  | seq {t : Target} {q : SProg I} {k P B : List (SKont I)} :
      ExitPath t k P B → ExitPath t (.seq q :: k) (.seq q :: P) B
  | unit {t : Target} {r : Nat} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
      {k P B : List (SKont I)} : ExitPath t k P B →
      ExitPath t (.act (.unit r) acts id bd :: k) (.act (.unit r) acts id bd :: P) B
  | blockMiss {t : Target} {n : Nat} {acts : List (DeferFilter × SProg I)} {id : Nat}
      {bd : SProg I} {k P B : List (SKont I)} : t ≠ .named n → ExitPath t k P B →
      ExitPath t (.act (.block n) acts id bd :: k) (.act (.block n) acts id bd :: P) B
  | blockHit {n : Nat} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
      {k : List (SKont I)} :
      ExitPath (.named n) (.act (.block n) acts id bd :: k) [.act (.block n) acts id bd] k
  | iterBrk {acts : List (DeferFilter × SProg I)} {id : Nat} {bd b : SProg I}
      {k : List (SKont I)} :
      ExitPath .brk (.act .iter acts id bd :: .loop b :: k) [.act .iter acts id bd, .loop b] k
  | iterNext {acts : List (DeferFilter × SProg I)} {id : Nat} {bd b : SProg I}
      {k : List (SKont I)} :
      ExitPath .next (.act .iter acts id bd :: .loop b :: k) [.act .iter acts id bd] (.loop b :: k)
  | iterNamed {n : Nat} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd b : SProg I}
      {k P B : List (SKont I)} : ExitPath (.named n) k P B →
      ExitPath (.named n) (.act .iter acts id bd :: .loop b :: k)
        (.act .iter acts id bd :: .loop b :: P) B

theorem ExitPath.append {t : Target} {K P B : List (SKont I)} (h : ExitPath t K P B) :
    K = P ++ B := by
  induction h with
  | seq _ ih => rw [ih]; rfl
  | unit _ ih => rw [ih]; rfl
  | blockMiss _ _ ih => rw [ih]; rfl
  | blockHit => rfl
  | iterBrk => rfl
  | iterNext => rfl
  | iterNamed _ ih => rw [ih]; rfl

/-- `kept` reads the landing continuation of an exit path (B2.6.1). -/
theorem ExitPath.kept_eq {t : Target} {K P B : List (SKont I)} (h : ExitPath t K P B) :
    kept t K = B := by
  induction h with
  | seq _ ih => exact ih
  | unit _ ih => exact ih
  | blockMiss hne _ ih => simp only [kept, hne, ↓reduceIte]; exact ih
  | blockHit => simp only [kept, ↓reduceIte]
  | iterBrk => rfl
  | iterNext => rfl
  | iterNamed _ ih => exact ih

/-- `exitItems` reads the activations of an exit path, from the top down (B2.6.1). -/
theorem ExitPath.items_eq {t : Target} {K P B : List (SKont I)} (h : ExitPath t K P B) :
    exitItems t K = itemsOf P := by
  induction h with
  | seq _ ih => exact ih
  | unit _ ih => simp only [exitItems, itemsOf_act, ih]
  | blockMiss hne _ ih => simp only [exitItems, hne, ↓reduceIte, itemsOf_act, ih]
  | blockHit => simp only [exitItems, ↓reduceIte]; rfl
  | iterBrk => rfl
  | iterNext => rfl
  | iterNamed _ ih => simp only [exitItems, itemsOf_act, itemsOf_loop, ih]

/-- An exit path removes at least one item. -/
theorem ExitPath.ne_nil {t : Target} {K P B : List (SKont I)} (h : ExitPath t K P B) : P ≠ [] := by
  cases h <;> intro h <;> cases h

/-- The first item of an exit path. -/
theorem ExitPath.head {t : Target} {x : SKont I} {k P B : List (SKont I)}
    (h : ExitPath t (x :: k) P B) : ∃ Q, P = x :: Q ∧ k = Q ++ B := by
  cases h with
  | seq h => exact ⟨_, rfl, h.append⟩
  | unit h => exact ⟨_, rfl, h.append⟩
  | blockMiss _ h => exact ⟨_, rfl, h.append⟩
  | blockHit => exact ⟨[], rfl, rfl⟩
  | iterBrk => exact ⟨[_], rfl, rfl⟩
  | iterNext => exact ⟨[], rfl, rfl⟩
  | iterNamed h => exact ⟨_, rfl, by rw [h.append]; rfl⟩

/-- **A well-formed transfer has an exit path** (B2.6.1, B2.7.3): from a continuation with the
forms of well-formedness, a transfer to a target it offers removes the items of `exitPre` and
lands on `kept t K`. -/
theorem exitPath_of_forms {t : Target} :
    ∀ (K : List (SKont I)), KOk WfP K → ¬ LoopHead K → t ∈ kscope K →
      ∃ P, ExitPath t K P (kept t K)
  | [], _, _, ht => absurd ht (List.not_mem_nil)
  | .seq q :: k, hk, _, ht => by
    obtain ⟨P, hP⟩ := exitPath_of_forms k hk.2.2.2 hk.2.2.1 ht
    exact ⟨_, .seq hP⟩
  | .loop _ :: _, _, hl, _ => absurd trivial hl
  | .closing _ _ _ _ :: _, _, _, ht => absurd ht (List.not_mem_nil)
  | .act .root _ _ _ :: _, _, _, ht => absurd ht (List.not_mem_nil)
  | .act (.unit r) acts id bd :: k, hk, _, ht => by
    obtain ⟨P, hP⟩ := exitPath_of_forms k hk.2.2 (fun h => by cases hk.2.1.2 h) ht
    exact ⟨_, .unit hP⟩
  | .act (.block n) acts id bd :: k, hk, _, ht => by
    by_cases htn : t = .named n
    · subst htn
      have : kept (.named n) (.act (.block n) acts id bd :: k) = k := by
        simp only [kept, ↓reduceIte]
      exact ⟨[.act (.block n) acts id bd], by rw [this]; exact .blockHit⟩
    · have ht' : t ∈ kscope k := by
        rcases List.mem_cons.1 ht with h | h
        · exact absurd h htn
        · exact h
      obtain ⟨P, hP⟩ := exitPath_of_forms k hk.2.2 (fun h => by cases hk.2.1.2 h) ht'
      have : kept t (.act (.block n) acts id bd :: k) = kept t k := by
        simp only [kept, htn, ↓reduceIte]
      rw [this]; exact ⟨_, .blockMiss htn hP⟩
  | .act .iter acts id bd :: k, hk, _, ht => by
    have hl := hk.2.1.1 rfl
    cases k with
    | nil => exact False.elim hl
    | cons y k =>
      cases y with
      | seq _ => exact False.elim hl
      | act _ _ _ _ => exact False.elim hl
      | closing _ _ _ _ => exact False.elim hl
      | loop b =>
        cases t with
        | brk => exact ⟨_, .iterBrk⟩
        | next => exact ⟨_, .iterNext⟩
        | named n =>
          have ht' : Target.named n ∈ kscope k := by
            rcases List.mem_cons.1 ht with h | h
            · cases h
            · rcases List.mem_cons.1 h with h | h
              · cases h
              · exact h
          obtain ⟨P, hP⟩ := exitPath_of_forms k hk.2.2.2.2 hk.2.2.2.1 ht'
          exact ⟨_, .iterNamed hP⟩

/-! ## The resolution of a transfer -/

/-- The control state right after the resolution of a transfer to `t` landing on `B` (B2.6.1): a
completion on `B`, or for `next` the next iteration of the loop at the top of `B`. -/
def LandedOn (t : Target) (B : List (SKont I)) (th : SThread I) : Prop :=
  match t with
  | .next => ∃ b k' id, B = .loop b :: k' ∧ th.focus = .run b ∧ th.kont = .act .iter [] id b :: B
  | _ => th.focus = .ret ∧ th.kont = B

theorem landedOn_landed {t : Target} {K : List (SKont I)} {th : SThread I}
    (h : LandedOn t (kept t K) th) : Landed t K th := by
  cases t with
  | brk => exact h
  | named _ => exact h
  | next =>
    obtain ⟨b, k', id, hB, hf, hk⟩ := h
    show match kept .next K with
      | .loop b :: k' => ∃ id, th.focus = .run b ∧ th.kont = .act .iter [] id b :: .loop b :: k'
      | _ => False
    rw [hB]; exact ⟨id, hf, by rw [hk, hB]⟩

/-- The control state during the resolution of a transfer to `t` of class `cls` that lands on `B`
(B2.6.1, B2.8.1), with the exit items still in the continuation: walking down the items to
remove, or closing one of them, with the activations stacked by its actions above it, all of
identity at least `f₀`. -/
inductive Exiting (t : Target) (cls : ExitClass) (B : List (SKont I)) (f₀ : Nat)
    (th : SThread I) : List (AKind × Nat) → Prop where
  | walk {M : List (SKont I)} : th.focus = .xfer t cls → ExitPath t th.kont M B →
      Exiting t cls B f₀ th (itemsOf M)
  | close {J : List (SKont I)} {kd : AKind} {rest : List (SProg I)} {id : Nat}
      {acts : List (DeferFilter × SProg I)} {bd : SProg I} {k Q : List (SKont I)} :
      th.kont = J ++ .closing kd rest (.going t cls) id :: k →
      ExitPath t (.act kd acts id bd :: k) (.act kd acts id bd :: Q) B →
      (∀ i ∈ itemIds J, f₀ ≤ i) → Exiting t cls B f₀ th ((kd, id) :: itemsOf Q)

/-- One step of the resolution of a transfer (B2.6.1, B2.8.1): the exit items still in the
continuation stay the same, or the first one is removed; or the last one is removed and the
control state has landed. -/
theorem exiting_step {S : ScopeOps I} {c : Nat} {t : Target} {cls : ExitClass}
    {B : List (SKont I)} {f₀ : Nat} {th th' : SThread I} {l : StepLabel I}
    {rem : List (AKind × Nat)} (hE : Exiting t cls B f₀ th rem) (h : TStep S c th l th')
    (hf₀ : f₀ ≤ th.fresh) :
    Exiting t cls B f₀ th' rem ∨ (∃ x rem', rem = x :: rem' ∧ Exiting t cls B f₀ th' rem') ∨
      ∃ x, rem = [x] ∧ LandedOn t B th' ∧ ∀ i ∈ itemIds th'.kont, i ∈ itemIds B ∨ f₀ ≤ i := by
  cases hE with
  | @walk M hf hp =>
    cases tstep_xfer h hf with
    | @xferSeq t' cls' q k hf' hk =>
      rw [hk] at hp
      cases hp with
      | @seq _ _ _ P _ hp' =>
        have := Exiting.walk (t := t) (cls := cls) (B := B) (f₀ := f₀)
          (th := { th with kont := k }) (M := P) hf hp'
        exact .inl this
    | xferAct hf' hk _ =>
      rw [hf] at hf'; cases hf'
      rw [hk] at hp
      obtain ⟨Q, rfl, -⟩ := hp.head
      exact .inl (.close (J := []) rfl hp (fun _ h => (by cases h)))
    | skip h0 => rw [hf] at h0; cases h0
    | seq h0 => rw [hf] at h0; cases h0
    | ite h0 => rw [hf] at h0; cases h0
    | xfer h0 => rw [hf] at h0; cases h0
    | block h0 => rw [hf] at h0; cases h0
    | loop h0 => rw [hf] at h0; cases h0
    | defer h0 _ => rw [hf] at h0; cases h0
    | retSeq h0 _ => rw [hf] at h0; cases h0
    | retAct h0 _ => rw [hf] at h0; cases h0
    | retStart h0 _ => rw [hf] at h0; cases h0
    | retEnd h0 _ _ _ => rw [hf] at h0; cases h0
  | @close J kd rest id acts bd k Q hk hp hJ =>
    cases tstep_frame h hk ⟨_, rfl⟩ with
    | keep J' hk' hid =>
      refine .inl (.close hk' hp (fun i hi => ?_))
      rcases hid i hi with hi | rfl
      · exact hJ i hi
      · exact hf₀
    | reg _ hR _ => cases hR
    | close _ hR _ => cases hR
    | start _ _ hR _ hk' =>
      cases hR
      refine .inl (.close (J := [.act .root [] th.fresh _]) hk' hp (fun i hi => ?_))
      rcases List.mem_cons.1 hi with rfl | hi
      · exact hf₀
      · cases hi
    | remove hJ0 hf hR =>
      cases hR; subst hJ0
      obtain ⟨Q', hQ, hkQ⟩ := hp.head
      cases hQ
      rcases tstep_closing_end h hf hk with ⟨hnu, hres⟩ | ⟨u, rfl, rfl⟩
      · cases hres with
        | brk =>
          cases hp with
          | iterBrk => exact .inr (.inr ⟨_, rfl, ⟨rfl, rfl⟩, fun i hi => .inl hi⟩)
        | next =>
          cases hp with
          | iterNext =>
            refine .inr (.inr ⟨_, rfl, ⟨_, _, _, rfl, rfl, rfl⟩, fun i hi => ?_⟩)
            rcases List.mem_cons.1 hi with rfl | hi
            · exact .inr hf₀
            · exact .inl hi
        | named =>
          cases hp with
          | @iterNamed _ _ _ _ _ _ P _ hp' =>
            exact .inr (.inl ⟨_, itemsOf P, rfl, .walk (M := P) rfl hp'⟩)
        | blockHit =>
          cases hp with
          | blockHit => exact .inr (.inr ⟨_, rfl, ⟨rfl, rfl⟩, fun i hi => .inl hi⟩)
          | blockMiss hne _ => exact absurd rfl hne
        | blockMiss hne =>
          cases hp with
          | blockHit => exact absurd rfl hne
          | blockMiss _ hp' => exact .inr (.inl ⟨_, _, rfl, .walk rfl hp'⟩)
        | unit => exact absurd rfl (hnu _)
      · cases hp with
        | unit hp' => exact .inr (.inl ⟨_, _, rfl, .walk rfl hp'⟩)

/-- No state of the run before its last one satisfies `p`. -/
def NoneBefore (p : SThread I → Prop) : List (StepLabel I × SThread I) → Prop
  | [] => True
  | [_] => True
  | (_, th) :: tr => ¬ p th ∧ NoneBefore p tr

theorem TRun.fresh_le {S : ScopeOps I} {c : Nat} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)}, TRun S c th tr th' →
      th.fresh ≤ th'.fresh
  | _, _, _, .nil => Nat.le_refl _
  | _, _, _, .cons h hr => by
    have := hr.fresh_le
    rcases ids_step h with ⟨hf, -⟩ | ⟨hf, -⟩
    · rw [← hf]; exact this
    · exact Nat.le_trans (by rw [hf]; exact Nat.le_succ _) this

/-- The facts an `Exiting` state gives on its continuation: the landing part is a suffix, the exit
items left are in the continuation, under activations of identity at least `f₀`. -/
theorem Exiting.facts {t : Target} {cls : ExitClass} {B : List (SKont I)} {f₀ : Nat}
    {th : SThread I} {rem : List (AKind × Nat)} (hE : Exiting t cls B f₀ th rem) :
    ∃ J Rest, th.kont = J ++ Rest ++ B ∧ (∀ i ∈ itemIds J, f₀ ≤ i) ∧ itemsOf Rest = rem := by
  cases hE with
  | walk _ hp => exact ⟨[], _, by rw [hp.append]; rfl, fun _ h => (by cases h), rfl⟩
  | @close J kd rest id acts bd k Q hk hp hJ =>
    obtain ⟨Q', hQ, hkQ⟩ := hp.head
    cases hQ
    exact ⟨J, .closing kd rest (.going t cls) id :: Q, by rw [hk, hkQ]; simp only [List.append_assoc, List.cons_append], hJ, rfl⟩

/-- The items of `X` a step removes from the continuation, in the order of `X`. -/
def removedBy (X : List (AKind × Nat)) (th th' : SThread I) : List (AKind × Nat) :=
  X.filter fun y => decide (y ∈ itemsOf th.kont) && !decide (y ∈ itemsOf th'.kont)

/-- The items of `X` a run removes from the continuation, step by step. -/
def removals (X : List (AKind × Nat)) : SThread I → List (StepLabel I × SThread I) →
    List (AKind × Nat)
  | _, [] => []
  | th, (_, th₁) :: tr => removedBy X th th₁ ++ removals X th₁ tr

theorem filter_eq_nil_of {α : Type} {p : α → Bool} :
    ∀ (l : List α), (∀ a ∈ l, p a = false) → l.filter p = []
  | [], _ => rfl
  | a :: l, h => by
    rw [List.filter_cons_of_neg (by rw [h a (List.mem_cons_self ..)]; exact Bool.false_ne_true)]
    exact filter_eq_nil_of l (fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem removedBy_eq {X pre mid post : List (AKind × Nat)} {th th' : SThread I}
    (hX : X = pre ++ mid ++ post) (hpre : ∀ y ∈ pre, y ∉ itemsOf th.kont)
    (hmid : ∀ y ∈ mid, y ∈ itemsOf th.kont ∧ y ∉ itemsOf th'.kont)
    (hpost : ∀ y ∈ post, y ∈ itemsOf th'.kont) : removedBy X th th' = mid := by
  unfold removedBy
  rw [hX, List.filter_append, List.filter_append]
  have h1 : pre.filter (fun y => decide (y ∈ itemsOf th.kont) && !decide (y ∈ itemsOf th'.kont))
      = [] := by
    apply filter_eq_nil_of
    intro y hy
    simp only [decide_eq_false (hpre y hy), Bool.false_and]
  have h2 : mid.filter (fun y => decide (y ∈ itemsOf th.kont) && !decide (y ∈ itemsOf th'.kont))
      = mid := by
    apply List.filter_eq_self.2
    intro y hy
    simp only [decide_eq_true (hmid y hy).1, decide_eq_false (hmid y hy).2, Bool.not_false,
      Bool.and_self]
  have h3 : post.filter (fun y => decide (y ∈ itemsOf th.kont) && !decide (y ∈ itemsOf th'.kont))
      = [] := by
    apply filter_eq_nil_of
    intro y hy
    simp only [decide_eq_true (hpost y hy), Bool.not_true, Bool.and_false]
  rw [h1, h2, h3, List.nil_append, List.append_nil]

/-- Along a run, up to the first landing, the exit items are removed one by one from the top: the
removals of the run continue the prefix already removed. -/
theorem exiting_removals {S : ScopeOps I} {c : Nat} {t : Target} {cls : ExitClass}
    {B : List (SKont I)} {f₀ : Nat} {X : List (AKind × Nat)}
    (hgood : ∀ (th : SThread I) (pre rem : List (AKind × Nat)), Exiting t cls B f₀ th rem →
      X = pre ++ rem → (∀ y ∈ pre, y ∉ itemsOf th.kont) ∧ (∀ y ∈ rem, y ∈ itemsOf th.kont))
    (hgoodL : ∀ th : SThread I, (∀ i ∈ itemIds th.kont, i ∈ itemIds B ∨ f₀ ≤ i) →
      ∀ y ∈ X, y ∉ itemsOf th.kont) :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)} {done rem : List (AKind × Nat)},
    TRun S c th tr th' → Exiting t cls B f₀ th rem → X = done ++ rem → f₀ ≤ th.fresh →
    NoneBefore (LandedOn t B) tr →
    ∃ pre rem', X = pre ++ rem' ∧ pre = done ++ removals X th tr ∧
      (Exiting t cls B f₀ th' rem' ∨
        (rem' = [] ∧ LandedOn t B th' ∧ ∀ i ∈ itemIds th'.kont, i ∈ itemIds B ∨ f₀ ≤ i))
  | _, _, _, done, rem, .nil, hE, hX, _, _ => ⟨done, rem, hX, by simp only [removals,
      List.append_nil], .inl hE⟩
  | th, _, _, done, rem, .cons (th₁ := th₁) (tr := tr) h hr, hE, hX, hf₀, hn => by
    have hf₁ : f₀ ≤ th₁.fresh := by
      rcases ids_step h with ⟨hf, -⟩ | ⟨hf, -⟩
      · rw [hf]; exact hf₀
      · rw [hf]; exact Nat.le_trans hf₀ (Nat.le_succ _)
    have hn' : NoneBefore (LandedOn t B) tr := by
      cases tr with
      | nil => trivial
      | cons _ _ => exact hn.2
    obtain ⟨hdone, hrem⟩ := hgood th done rem hE hX
    show ∃ pre rem', X = pre ++ rem' ∧ pre = done ++ (removedBy X th th₁ ++ removals X th₁ tr) ∧ _
    rcases exiting_step hE h hf₀ with hE₁ | ⟨x, rem₁, rfl, hE₁⟩ | ⟨x, rfl, hL, hids⟩
    · have hrb : removedBy X th th₁ = [] :=
        removedBy_eq (pre := done) (mid := []) (post := rem) (by rw [hX, List.append_nil]) hdone
          (fun _ h => (by cases h)) (hgood th₁ done rem hE₁ hX).2
      obtain ⟨pre, rem', h1, h2, h3⟩ := exiting_removals hgood hgoodL hr hE₁ hX hf₁ hn'
      exact ⟨pre, rem', h1, by rw [h2, hrb, List.nil_append], h3⟩
    · have hX₁ : X = (done ++ [x]) ++ rem₁ := by rw [hX, List.append_assoc]; rfl
      obtain ⟨hdone₁, hrem₁⟩ := hgood th₁ _ _ hE₁ hX₁
      have hrb : removedBy X th th₁ = [x] :=
        removedBy_eq (pre := done) (mid := [x]) (post := rem₁) hX₁ hdone
          (fun y hy => by
            rcases List.mem_singleton.1 hy with rfl
            exact ⟨hrem y (List.mem_cons_self ..),
              hdone₁ y (List.mem_append_right _ (List.mem_singleton_self _))⟩) hrem₁
      obtain ⟨pre, rem', h1, h2, h3⟩ := exiting_removals hgood hgoodL hr hE₁ hX₁ hf₁ hn'
      exact ⟨pre, rem', h1, by rw [h2, hrb, List.append_assoc], h3⟩
    · have hrb : removedBy X th th₁ = [x] :=
        removedBy_eq (pre := done) (mid := [x]) (post := []) (by rw [hX, List.append_nil]) hdone
          (fun y hy => by
            rcases List.mem_singleton.1 hy with rfl
            exact ⟨hrem y (List.mem_cons_self ..), hgoodL th₁ hids y (by
              rw [hX]; exact List.mem_append_right _ (List.mem_singleton_self _))⟩)
          (fun _ h => (by cases h))
      cases tr with
      | nil =>
        cases hr
        exact ⟨done ++ [x], [], by rw [hX, List.append_nil],
          by simp only [removals, hrb, List.append_nil], .inr ⟨rfl, hL, hids⟩⟩
      | cons _ _ => exact absurd hL hn.1

/-- **The exit path** (B2.6.1, B2.8.1). Let a control state of `c` have the focus `xfer t cls`
and the continuation `K`, with the forms of well-formedness and distinct identities below its next
identity `f₀`. For any run of `c`, whatever the interleaving (`srun_thr`), up to the first state
where `c` has landed (`Landed t K`), every state satisfies:

* (i) `kept t K` is a suffix of the continuation of `c`;
* (ii) the sequence of the items of `exitItems t K` removed by the run, step by step
  (`removals`), is a prefix `pre` of `exitItems t K`: they are removed from the top down, each at
  most once; they are no longer in the continuation, and the others, `rem`, are all still there.
  The removal of an item `unit r` is the operation step of `c` on `freeReq r`
  (`unit_item_removed`), so the roots freed for exit items are `unitsOf pre`, in order;
* (iii) either the resolution is in progress: the continuation is `J ++ Rest ++ kept t K`, where
  `Rest` holds the exit items left and `J` the activations stacked meanwhile by the bodies of
  actions, all of identity at least `f₀`, hence not exit items; an exit item is only removed at the
  top of the continuation (`Frame.remove`), so after them; or `c` has landed, and the sequence of
  removals is all of `exitItems t K`. -/
theorem exit_path {S : ScopeOps I} {c : Nat} {th₀ th : SThread I}
    {tr : List (StepLabel I × SThread I)} {t : Target} {cls : ExitClass}
    (hf : th₀.focus = .xfer t cls) (hF : Forms WfP th₀) (hI : IdsOk th₀)
    (hr : TRun S c th₀ tr th) (hn : NoneBefore (LandedOn t (kept t th₀.kont)) tr) :
    (∃ L, th.kont = L ++ kept t th₀.kont) ∧
    ∃ pre rem, exitItems t th₀.kont = pre ++ rem ∧
      removals (exitItems t th₀.kont) th₀ tr = pre ∧
      (∀ x ∈ pre, x ∉ itemsOf th.kont) ∧ (∀ x ∈ rem, x ∈ itemsOf th.kont) ∧
      ((∃ J Rest, th.kont = J ++ Rest ++ kept t th₀.kont ∧ (∀ i ∈ itemIds J, th₀.fresh ≤ i) ∧
          (∀ x ∈ itemsOf J, x ∉ exitItems t th₀.kont) ∧ itemsOf Rest = rem) ∨
        (rem = [] ∧ Landed t th₀.kont th)) := by
  have ht : t ∈ kscope th₀.kont := by
    have := hF.focus; rw [hf] at this
    simp only [FocusOk, WfP, SProg.wf, List.contains_iff_mem] at this
    exact this
  obtain ⟨P, hP⟩ := exitPath_of_forms th₀.kont hF.kont hF.noLoop ht
  generalize hX : exitItems t th₀.kont = X
  generalize hBd : kept t th₀.kont = B at hn ⊢
  have hXP : X = itemsOf P := by rw [← hX, hP.items_eq]
  have hK : th₀.kont = P ++ B := by rw [← hBd]; exact hP.append
  have hsplit : itemIds th₀.kont = X.map (·.2) ++ itemIds B := by
    rw [hK, itemIds_append, hXP]; rfl
  have hnd : (X.map (·.2) ++ itemIds B).Nodup := by rw [← hsplit]; exact hI.1
  have hex_lt : ∀ x ∈ X, x.2 < th₀.fresh := by
    intro x hx; apply hI.2; rw [hsplit]
    exact List.mem_append_left _ (List.mem_map.2 ⟨x, hx, rfl⟩)
  have hnotB : ∀ x ∈ X, x.2 ∉ itemIds B := by
    intro x hx hB
    exact (List.nodup_append.1 hnd).2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩) _ hB rfl
  have hJnot : ∀ (J : List (SKont I)), (∀ i ∈ itemIds J, th₀.fresh ≤ i) →
      ∀ x ∈ itemsOf J, x ∉ X := by
    intro J hJ x hx hx'
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hex_lt x hx') (hJ x.2 (List.mem_map.2 ⟨x, hx, rfl⟩)))
  have hgood : ∀ (th : SThread I) (pre rem : List (AKind × Nat)),
      Exiting t cls B th₀.fresh th rem → X = pre ++ rem →
      (∀ y ∈ pre, y ∉ itemsOf th.kont) ∧ (∀ y ∈ rem, y ∈ itemsOf th.kont) := by
    intro th pre rem hE hpr
    obtain ⟨J, Rest, hk, hJ, hR⟩ := hE.facts
    refine ⟨fun x hx hm => ?_, fun x hx => ?_⟩
    · rw [hk, itemsOf_append, itemsOf_append, hR] at hm
      have hpr' : x ∈ X := by rw [hpr]; exact List.mem_append_left _ hx
      rcases List.mem_append.1 hm with hm | hm
      · rcases List.mem_append.1 hm with hm | hm
        · exact hJnot J hJ x hm hpr'
        · have hnd' := (List.nodup_append.1 hnd).1
          rw [hpr, List.map_append] at hnd'
          exact (List.nodup_append.1 hnd').2.2 _ (List.mem_map.2 ⟨x, hx, rfl⟩) _
            (List.mem_map.2 ⟨x, hm, rfl⟩) rfl
      · exact hnotB x hpr' (List.mem_map.2 ⟨x, hm, rfl⟩)
    · rw [hk, itemsOf_append, itemsOf_append, hR]
      exact List.mem_append_left _ (List.mem_append_right _ hx)
  have hgoodL : ∀ th : SThread I, (∀ i ∈ itemIds th.kont, i ∈ itemIds B ∨ th₀.fresh ≤ i) →
      ∀ y ∈ X, y ∉ itemsOf th.kont := by
    intro th hids x hx hm
    rcases hids x.2 (List.mem_map.2 ⟨x, hm, rfl⟩) with hB | hle
    · exact hnotB x hx hB
    · exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hex_lt x hx) hle)
  have hE₀ : Exiting t cls B th₀.fresh th₀ (itemsOf P) := by
    rw [← hBd]; exact .walk hf (by rw [hBd]; exact hBd ▸ hP)
  obtain ⟨pre, rem, hre, hrm, hres⟩ :=
    exiting_removals hgood hgoodL hr hE₀ (done := []) hXP (Nat.le_refl _) hn
  rw [List.nil_append] at hrm
  rcases hres with hE | ⟨rfl, hL, hids⟩
  · obtain ⟨J, Rest, hk, hJ, hR⟩ := hE.facts
    obtain ⟨h1, h2⟩ := hgood th pre rem hE hre
    exact ⟨⟨J ++ Rest, hk⟩, pre, rem, hre, hrm.symm, h1, h2,
      .inl ⟨J, Rest, hk, hJ, hJnot J hJ, hR⟩⟩
  · have hL' : Landed t th₀.kont th := landedOn_landed (by rw [hBd]; exact hL)
    refine ⟨?_, pre, [], hre, hrm.symm, fun x hx => hgoodL th hids x
      (by rw [hre]; exact List.mem_append_left _ hx), fun _ h => (by cases h), .inr ⟨rfl, hL'⟩⟩
    cases t with
    | next => obtain ⟨b, k', id, -, -, hk⟩ := hL; exact ⟨[_], hk⟩
    | brk => exact ⟨[], hL.2⟩
    | named _ => exact ⟨[], hL.2⟩

end Ern.ControlFlow
