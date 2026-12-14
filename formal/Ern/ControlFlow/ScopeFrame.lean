import Ern.ControlFlow.ScopeForms

/-!
# Structured control: phantom identities and the frame of an activation

Exploratory formalization of block B2 of the control flow design text, sections B2.5.1 and B2.8.1:
each activation receives on opening a phantom identity distinct from all those already given in
its context, and keeps it while it is closed. A step only works at the top of the continuation:
an activation item under a part `J` is unchanged unless `J` is empty or holds only sequences.

* `itemIds`, `IdsOk`: the phantom identities of a continuation, pairwise distinct and below the
  next one; `ids_step`: preserved by every step, the only new identity being the next one.
* `Frame`: what a step does to a continuation `J ++ R :: B` around an activation item `R`;
  `tstep_frame`: every step does one of these things.
-/

set_option autoImplicit false

namespace Ern.ControlFlow

variable {I : OpInterface}

/-- The phantom identities of the activations of a continuation, from the top down. -/
def itemIds (k : List (SKont I)) : List Nat := (itemsOf k).map (·.2)

theorem itemIds_seq {q : SProg I} {k : List (SKont I)} : itemIds (.seq q :: k) = itemIds k := rfl
theorem itemIds_loop {b : SProg I} {k : List (SKont I)} : itemIds (.loop b :: k) = itemIds k := rfl
theorem itemIds_act {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
    {k : List (SKont I)} : itemIds (.act kd acts id bd :: k) = id :: itemIds k := rfl
theorem itemIds_closing {kd : AKind} {rest : List (SProg I)} {res : ARes} {id : Nat}
    {k : List (SKont I)} : itemIds (.closing kd rest res id :: k) = id :: itemIds k := rfl

theorem itemsOf_append (J k : List (SKont I)) : itemsOf (J ++ k) = itemsOf J ++ itemsOf k := by
  unfold itemsOf; exact List.filterMap_append

theorem itemIds_append (J k : List (SKont I)) : itemIds (J ++ k) = itemIds J ++ itemIds k := by
  unfold itemIds; rw [itemsOf_append, List.map_append]

/-- The phantom identities of a control state are pairwise distinct and below the next one
(B2.8.1). -/
def IdsOk (th : SThread I) : Prop :=
  (itemIds th.kont).Nodup ∧ ∀ i ∈ itemIds th.kont, i < th.fresh

/-- Registering an action keeps the identities of a continuation. -/
theorem register_ids {fa : DeferFilter × SProg I} {k k' : List (SKont I)}
    (h : register fa k = some k') : itemIds k' = itemIds k := by
  unfold itemIds; rw [register_items _ h]

/-- **Identities under a step** (B2.8.1): a step keeps a sublist of the identities and the next
identity, or opens one activation with the next identity and moves to the following one. -/
theorem ids_step {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    (h : TStep S c th l th') :
    (th'.fresh = th.fresh ∧ (itemIds th'.kont).Sublist (itemIds th.kont)) ∨
      (th'.fresh = th.fresh + 1 ∧ ∃ s, itemIds th'.kont = th.fresh :: s ∧
        s.Sublist (itemIds th.kont)) := by
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | skip _ => exact .inl ⟨rfl, .refl _⟩
    | seq _ => exact .inl ⟨rfl, .refl _⟩
    | ite _ => exact .inl ⟨rfl, .refl _⟩
    | xfer _ => exact .inl ⟨rfl, .refl _⟩
    | block _ => exact .inr ⟨rfl, _, rfl, .refl _⟩
    | loop _ => exact .inr ⟨rfl, _, rfl, .refl _⟩
    | defer _ hr => exact .inl ⟨rfl, by show (itemIds _).Sublist _; rw [register_ids hr]; exact .refl _⟩
    | retSeq _ hk => exact .inl ⟨rfl, by rw [hk, itemIds_seq]; exact .refl _⟩
    | retAct _ hk => exact .inl ⟨rfl, by rw [hk]; exact .refl _⟩
    | retStart _ hk => exact .inr ⟨rfl, _, rfl, by rw [hk]; exact .refl _⟩
    | retEnd _ hk _ hres =>
      rw [hk]
      cases hres with
      | doneIter => exact .inr ⟨rfl, _, rfl, .cons _ (.refl _)⟩
      | doneOther _ => exact .inl ⟨rfl, .cons _ (.refl _)⟩
      | brk => exact .inl ⟨rfl, .cons _ (.refl _)⟩
      | next => exact .inr ⟨rfl, _, rfl, .cons _ (.refl _)⟩
      | named => exact .inl ⟨rfl, .cons _ (.refl _)⟩
      | blockHit => exact .inl ⟨rfl, .cons _ (.refl _)⟩
      | blockMiss _ => exact .inl ⟨rfl, .cons _ (.refl _)⟩
      | unit => exact .inl ⟨rfl, .cons _ (.refl _)⟩
    | xferSeq _ hk => exact .inl ⟨rfl, by rw [hk, itemIds_seq]; exact .refl _⟩
    | xferAct _ hk _ => exact .inl ⟨rfl, by rw [hk]; exact .refl _⟩
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op _ _ => exact .inl ⟨rfl, .refl _⟩
    | scope _ _ => exact .inr ⟨rfl, _, rfl, .refl _⟩
    | free _ hk _ => exact .inl ⟨rfl, by rw [hk, itemIds_closing]; exact .cons _ (.refl _)⟩
  | @fail r h o _ =>
    cases h <;> exact .inl ⟨rfl, .refl _⟩

/-- **Identities stay distinct** (B2.8.1): `IdsOk` is preserved by every step; the identities
after a step are those before it or the next one, which only grows. -/
theorem idsOk_step {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    (h : TStep S c th l th') (hi : IdsOk th) :
    IdsOk th' ∧ th.fresh ≤ th'.fresh ∧
      ∀ i ∈ itemIds th'.kont, i ∈ itemIds th.kont ∨ th.fresh ≤ i := by
  rcases ids_step h with ⟨hf, hs⟩ | ⟨hf, s, hk, hs⟩
  · refine ⟨⟨hs.nodup hi.1, fun i hm => ?_⟩, by rw [hf]; exact Nat.le_refl _,
      fun i hm => .inl (hs.subset hm)⟩
    rw [hf]; exact hi.2 i (hs.subset hm)
  · refine ⟨⟨?_, fun i hm => ?_⟩, by rw [hf]; exact Nat.le_succ _, fun i hm => ?_⟩
    · rw [hk, List.nodup_cons]
      exact ⟨fun hm => Nat.lt_irrefl _ (hi.2 _ (hs.subset hm)), hs.nodup hi.1⟩
    · rw [hf]
      rw [hk] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (hi.2 i (hs.subset hm))
    · rw [hk] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact .inr (Nat.le_refl _)
      · exact .inl (hs.subset hm)

/-! ## The frame of an activation item -/

/-- Along a run of a context, identities stay distinct and below the next one; the next one never
decreases; an identity present at the end was present at the start or given during the run. -/
theorem idsOk_trun {S : ScopeOps I} {c : Nat} :
    ∀ {th th' : SThread I} {tr : List (StepLabel I × SThread I)}, TRun S c th tr th' → IdsOk th →
      IdsOk th' ∧ th.fresh ≤ th'.fresh ∧ ∀ i ∈ itemIds th'.kont, i ∈ itemIds th.kont ∨ th.fresh ≤ i
  | _, _, _, .nil, h => ⟨h, Nat.le_refl _, fun _ hi => .inl hi⟩
  | _, _, _, .cons hs hr, h => by
    obtain ⟨h₁, hle₁, hnew₁⟩ := idsOk_step hs h
    obtain ⟨h', hle', hnew'⟩ := idsOk_trun hr h₁
    refine ⟨h', Nat.le_trans hle₁ hle', fun i hi => ?_⟩
    rcases hnew' i hi with hi | hi
    · exact hnew₁ i hi
    · exact .inr (Nat.le_trans hle₁ hi)

/-- The start of a program has distinct identities below the next one (B2.8.1). -/
theorem idsOk_start (p : SProg I) : IdsOk (SThread.start p) :=
  ⟨List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, fun i hi => by
    rcases List.mem_cons.1 hi with rfl | hi
    · exact Nat.zero_lt_one
    · cases hi⟩

/-- Every context of a configuration has distinct identities below its next one. -/
def SConfig.AllIds (cfg : SConfig I) : Prop := ∀ c th, cfg.thr c = some th → IdsOk th

theorem allIds_step {S : ScopeOps I} {cfg cfg' : SConfig I} {l : StepLabel I}
    (hs : SStep S cfg l cfg') (h : cfg.AllIds) : cfg'.AllIds := by
  intro c th' hth'
  cases hth : cfg.thr c with
  | none => rw [sstep_thr_none hs hth] at hth'; cases hth'
  | some th =>
    obtain ⟨th₁, h₁, hc, hn⟩ := sstep_thr hs hth
    rw [hth'] at h₁; cases h₁
    by_cases hl : l.ctx = c
    · exact (idsOk_step (hc hl) (h c th hth)).1
    · rw [hn hl]; exact h c th hth

/-- **Phantom identities** (B2.8.1): along any run of configurations, every context keeps distinct
identities below its next one. -/
theorem allIds_run {S : ScopeOps I} :
    ∀ {cfg cfg' : SConfig I} {tr : List (StepLabel I × SConfig I)}, SRun S cfg tr cfg' →
      cfg.AllIds → cfg'.AllIds
  | _, _, _, .nil, h => h
  | _, _, _, .cons hs hr, h => allIds_run hr (allIds_step hs h)

/-- The item is a pending sequence. -/
def SKont.IsSeq : SKont I → Prop
  | .seq _ => True
  | _ => False

/-- What a step does to a continuation `J ++ R :: B` around an activation item `R` (B2.5.1,
B2.7, B2.8.1): it changes only `J`, with identities of `J` or the next one; or it registers an
action in `R` through sequences; or, with `J` empty, it starts the closing of `R`, starts an action
of `R`, or removes `R`. -/
inductive Frame (th th' : SThread I) (J : List (SKont I)) (R : SKont I) (B : List (SKont I)) :
    Prop where
  | keep (J' : List (SKont I)) : th'.kont = J' ++ R :: B →
      (∀ i ∈ itemIds J', i ∈ itemIds J ∨ i = th.fresh) → Frame th th' J R B
  | reg {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
      {fa : DeferFilter × SProg I} : (∀ x ∈ J, SKont.IsSeq x) → R = .act kd acts id bd →
      th'.kont = J ++ .act kd (fa :: acts) id bd :: B → Frame th th' J R B
  | close {kd : AKind} {acts : List (DeferFilter × SProg I)} {id : Nat} {bd : SProg I}
      {cls : ExitClass} {res : ARes} : J = [] → R = .act kd acts id bd →
      th'.kont = .closing kd (selectActs cls acts) res id :: B → Frame th th' J R B
  | start {kd : AKind} {a : SProg I} {rest : List (SProg I)} {res : ARes} {id : Nat} :
      J = [] → th.focus = .ret → R = .closing kd (a :: rest) res id →
      th'.focus = .run a → th'.kont = .act .root [] th.fresh a :: .closing kd rest res id :: B →
      Frame th th' J R B
  | remove {kd : AKind} {res : ARes} {id : Nat} :
      J = [] → th.focus = .ret → R = .closing kd [] res id → Frame th th' J R B

theorem cons_eq_append {x : SKont I} {k J : List (SKont I)} {R : SKont I} {B : List (SKont I)}
    (h : x :: k = J ++ R :: B) :
    (J = [] ∧ x = R ∧ k = B) ∨ ∃ J₁, J = x :: J₁ ∧ k = J₁ ++ R :: B := by
  cases J with
  | nil => injection h with h1 h2; exact .inl ⟨rfl, h1, h2⟩
  | cons y J₁ => injection h with h1 h2; subst h1; exact .inr ⟨J₁, rfl, h2⟩

/-- An item with an identity is neither a sequence nor a loop. -/
def SKont.HasId (x : SKont I) : Prop := ∃ y, x.idOf = some y

/-- Registering an action through `J ++ R :: B` changes `J` only, or reaches `R` through
sequences. -/
theorem register_frame {fa : DeferFilter × SProg I} {R : SKont I} {B : List (SKont I)}
    (hR : R.HasId) : ∀ (J : List (SKont I)) {k' : List (SKont I)},
    register fa (J ++ R :: B) = some k' →
    (∃ J', k' = J' ++ R :: B ∧ itemIds J' = itemIds J) ∨
      ((∀ x ∈ J, SKont.IsSeq x) ∧ ∃ kd acts id bd, R = .act kd acts id bd ∧
        k' = J ++ .act kd (fa :: acts) id bd :: B)
  | [], k', h => by
    cases R with
    | seq _ => obtain ⟨_, h⟩ := hR; cases h
    | loop _ => obtain ⟨_, h⟩ := hR; cases h
    | act kd acts id bd =>
      cases h
      exact .inr ⟨fun _ h => (by cases h), kd, acts, id, bd, rfl, rfl⟩
    | closing _ _ _ _ => cases h
  | .seq q :: J, k', h => by
    simp only [List.cons_append, register] at h
    cases hr : register fa (J ++ R :: B) with
    | none => rw [hr] at h; cases h
    | some k₁ =>
      rw [hr] at h; cases h
      rcases register_frame hR J hr with ⟨J', rfl, hid⟩ | ⟨hs, kd, acts, id, bd, hR', rfl⟩
      · exact .inl ⟨.seq q :: J', rfl, by rw [itemIds_seq, itemIds_seq, hid]⟩
      · refine .inr ⟨fun x hx => ?_, kd, acts, id, bd, hR', rfl⟩
        rcases List.mem_cons.1 hx with rfl | hx
        · trivial
        · exact hs x hx
  | .loop _ :: _, _, h => by cases h
  | .act kd acts id bd :: J, _, h => by
    cases h
    exact .inl ⟨.act kd (fa :: acts) id bd :: J, rfl, rfl⟩
  | .closing _ _ _ _ :: _, _, h => by cases h

theorem mem_ids_cons_of {x : SKont I} {J₁ : List (SKont I)} {i : Nat} (h : i ∈ itemIds J₁) :
    i ∈ itemIds (x :: J₁) := by
  cases x with
  | seq _ => exact h
  | loop _ => exact h
  | act _ _ _ _ => exact List.mem_cons_of_mem _ h
  | closing _ _ _ _ => exact List.mem_cons_of_mem _ h

/-- **The frame of an activation item** (B2.5.1, B2.7, B2.8.1): every step of a control state
whose continuation is `J ++ R :: B`, with `R` an activation item, has one of the effects of
`Frame`; in particular `B` is unchanged as long as `R` is there. -/
theorem tstep_frame {S : ScopeOps I} {c : Nat} {th th' : SThread I} {l : StepLabel I}
    {J : List (SKont I)} {R : SKont I} {B : List (SKont I)} (h : TStep S c th l th')
    (hk : th.kont = J ++ R :: B) (hR : R.HasId) : Frame th th' J R B := by
  have keepJ : th'.kont = th.kont → Frame th th' J R B := fun h' =>
    .keep J (by rw [h', hk]) (fun i hi => .inl hi)
  have noSeq : ∀ q, R ≠ .seq q := by
    intro q h; subst h; obtain ⟨_, h⟩ := hR; cases h
  have noLoop : ∀ b, R ≠ .loop b := by
    intro b h; subst h; obtain ⟨_, h⟩ := hR; cases h
  cases h with
  | ctl _ hc =>
    cases ctlStep_shape hc with
    | skip _ => exact keepJ rfl
    | seq _ => exact .keep (.seq _ :: J) (by rw [hk]; rfl) (fun i hi => .inl hi)
    | ite _ => exact keepJ rfl
    | xfer _ => exact keepJ rfl
    | block _ =>
      refine .keep (.act _ [] th.fresh _ :: J) (by rw [hk]; rfl) (fun i hi => ?_)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact .inr rfl
      · exact .inl hi
    | loop _ =>
      refine .keep (.act .iter [] th.fresh _ :: .loop _ :: J) (by rw [hk]; rfl) (fun i hi => ?_)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact .inr rfl
      · exact .inl hi
    | defer _ hr =>
      rw [hk] at hr
      rcases register_frame hR J hr with ⟨J', hk', hid⟩ | ⟨hs, kd, acts, id, bd, hR', hk'⟩
      · exact .keep J' hk' (fun i hi => .inl (by rw [← hid]; exact hi))
      · exact .reg hs hR' hk'
    | retSeq _ hk₀ =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨-, hx, -⟩ | ⟨J₁, rfl, hk₁⟩
      · exact absurd hx.symm (noSeq _)
      · exact .keep J₁ hk₁ (fun i hi => .inl hi)
    | retAct hf hk₀ =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨rfl, hx, hk₁⟩ | ⟨J₁, rfl, hk₁⟩
      · exact .close rfl hx.symm (by show SKont.closing _ _ _ _ :: _ = _; rw [hk₁])
      · exact .keep (.closing _ _ _ _ :: J₁) (by show SKont.closing _ _ _ _ :: _ = _; rw [hk₁]; rfl)
          (fun i hi => .inl hi)
    | retStart hf hk₀ =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨rfl, hx, hk₁⟩ | ⟨J₁, rfl, hk₁⟩
      · exact .start rfl hf hx.symm rfl (by show _ :: SKont.closing _ _ _ _ :: _ = _; rw [hk₁])
      · refine .keep (.act .root [] th.fresh _ :: .closing _ _ _ _ :: J₁)
          (by show _ :: SKont.closing _ _ _ _ :: _ = _; rw [hk₁]; rfl) (fun i hi => ?_)
        rcases List.mem_cons.1 hi with rfl | hi
        · exact .inr rfl
        · exact .inl hi
    | retEnd hf hk₀ _ hres =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨rfl, hx, -⟩ | ⟨J₁, rfl, hk₁⟩
      · exact .remove rfl hf hx.symm
      · cases hres with
        | @doneIter b k =>
          rcases cons_eq_append hk₁ with ⟨-, hy, -⟩ | ⟨J₂, rfl, hk₂⟩
          · exact absurd hy.symm (noLoop _)
          · refine .keep (.act .iter [] th.fresh b :: .loop b :: J₂)
              (by show _ :: _ :: _ = _; rw [hk₂]; rfl) (fun i hi => ?_)
            rcases List.mem_cons.1 hi with rfl | hi
            · exact .inr rfl
            · exact .inl (List.mem_cons_of_mem _ hi)
        | doneOther _ => exact .keep J₁ hk₁ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
        | @brk _ b k =>
          rcases cons_eq_append hk₁ with ⟨-, hy, -⟩ | ⟨J₂, rfl, hk₂⟩
          · exact absurd hy.symm (noLoop _)
          · exact .keep J₂ hk₂ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
        | @next _ b k =>
          rcases cons_eq_append hk₁ with ⟨-, hy, -⟩ | ⟨J₂, rfl, hk₂⟩
          · exact absurd hy.symm (noLoop _)
          · refine .keep (.act .iter [] th.fresh b :: .loop b :: J₂)
              (by show _ :: _ :: _ = _; rw [hk₂]; rfl) (fun i hi => ?_)
            rcases List.mem_cons.1 hi with rfl | hi
            · exact .inr rfl
            · exact .inl (List.mem_cons_of_mem _ hi)
        | @named _ _ b k =>
          rcases cons_eq_append hk₁ with ⟨-, hy, -⟩ | ⟨J₂, rfl, hk₂⟩
          · exact absurd hy.symm (noLoop _)
          · exact .keep J₂ hk₂ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
        | blockHit => exact .keep J₁ hk₁ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
        | blockMiss _ => exact .keep J₁ hk₁ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
        | unit => exact .keep J₁ hk₁ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
    | xferSeq _ hk₀ =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨-, hx, -⟩ | ⟨J₁, rfl, hk₁⟩
      · exact absurd hx.symm (noSeq _)
      · exact .keep J₁ hk₁ (fun i hi => .inl hi)
    | xferAct _ hk₀ _ =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨rfl, hx, hk₁⟩ | ⟨J₁, rfl, hk₁⟩
      · exact .close rfl hx.symm (by show SKont.closing _ _ _ _ :: _ = _; rw [hk₁])
      · exact .keep (.closing _ _ _ _ :: J₁) (by show SKont.closing _ _ _ _ :: _ = _; rw [hk₁]; rfl)
          (fun i hi => .inl hi)
  | op _ _ v st hh =>
    have hs := sokStep_shape hh v st
    generalize th.okStep S v st = th₁ at hs ⊢
    cases hs with
    | op _ _ => exact .keep J (by rw [hk]) (fun i hi => .inl hi)
    | scope _ _ =>
      refine .keep (.act _ [] th.fresh _ :: J) (by rw [hk]; rfl) (fun i hi => ?_)
      rcases List.mem_cons.1 hi with rfl | hi
      · exact .inr rfl
      · exact .inl hi
    | free hf hk₀ _ =>
      rw [hk] at hk₀
      rcases cons_eq_append hk₀.symm with ⟨rfl, hx, -⟩ | ⟨J₁, rfl, hk₁⟩
      · exact .remove rfl hf hx.symm
      · exact .keep J₁ hk₁ (fun i hi => .inl (List.mem_cons_of_mem _ hi))
  | @fail r h o _ =>
    cases h <;> exact keepJ rfl

end Ern.ControlFlow
