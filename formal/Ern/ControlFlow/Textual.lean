import Ern.ControlFlow.Solitary

/-!
# What the text of a program allows its controls (B1.1.3; B1.5; B7.3; B8.4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.1.3, B1.5, B2.7, B4.5.1 and B7.3. A condition on the text of the declarations, followed at each control of each execution: the alternatives, the bodies of the actions, the closings, the calls and the returns.

* `Rule`: the heads, the calls, the launches and the automatic units that a part of the text can have; `Plan.Within`: the plan has nothing else, and the bodies of its actions follow their own rule, since they run at a closing;
* `Advance`, `tau_advance`: what a local step does of the active evaluation and of the continuations, for every rule at once: it goes on and suspends parts of the same text; it takes the first continuation; or it changes the enclosing activation;
* `Ctl.Within`, `Ctl.Within.tau`, `Ctl.Within.resumed`: a control whose text follows a rule keeps it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

section
variable {Θ : Contracts} {X : Type}

variable (Θ X) in
/-- **What a part of the text can have** (B1.7; B2.1.4; B4.4; B7.3): the heads of its operations, its calls, its launches, automatic units, and calls that deliver a result. -/
structure Rule where
  head : Head Θ X → Prop
  call : Call → Prop
  launch : Call → Prop
  unit : Prop
  result : Prop

/-- The first rule allows no more than the second one. -/
structure Rule.Le (S R : Rule Θ X) : Prop where
  head : ∀ h, S.head h → R.head h
  call : ∀ c, S.call c → R.call c
  launch : ∀ c, S.launch c → R.launch c
  unit : S.unit → R.unit
  result : S.result → R.result

theorem Rule.Le.refl (R : Rule Θ X) : R.Le R := ⟨fun _ h => h, fun _ h => h, fun _ h => h, id, id⟩

/-- The rule does not depend on the frame where the text is placed (B4.5.1). -/
structure Rule.Placed (R : Rule Θ X) : Prop where
  head : ∀ h a p, R.head h → R.head (h.rebase a p)
  call : ∀ c a p, R.call c → R.call (c.rebase a p)
  launch : ∀ c a p, R.launch c → R.launch (c.rebase a p)

/-- **The plan follows the rule `R`, and the bodies of its actions the rule `S`** (B2.7; B5.6.2), in its alternatives too. -/
def Plan.Within (R S : Rule Θ X) : Plan Θ X → Prop
  | .op h _ p q => R.head h ∧ p.Within R S ∧ q.Within R S
  | .seq p q | .cond _ p q | .edge _ p q => p.Within R S ∧ q.Within R S
  | .loop p | .block _ _ p => p.Within R S
  | .scope d p => (d.unit ≠ none → R.unit) ∧ p.Within R S
  | .register a p => (a.region.unit ≠ none → S.unit) ∧ p.Within S S
  | .call c => R.call c
  | .launch c _ => R.launch c
  | .skip | .exit _ _ | .trap | .intro _ _ => True

/-- The rules of a plan are decided on its text, if they are on each part. -/
instance Plan.decWithin (R S : Rule Θ X) [DecidablePred R.head] [DecidablePred R.call] [DecidablePred R.launch] [Decidable R.unit] [DecidablePred S.head] [DecidablePred S.call] [DecidablePred S.launch] [Decidable S.unit] : (p : Plan Θ X) → Decidable (p.Within R S)
  | .op _ _ p q => haveI := Plan.decWithin R S p; haveI := Plan.decWithin R S q; inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | .seq p q | .cond _ p q | .edge _ p q => haveI := Plan.decWithin R S p; haveI := Plan.decWithin R S q; inferInstanceAs (Decidable (_ ∧ _))
  | .loop p | .block _ _ p => Plan.decWithin R S p
  | .scope _ p => haveI := Plan.decWithin R S p; inferInstanceAs (Decidable (_ ∧ _))
  | .register _ p => haveI := Plan.decWithin S S p; inferInstanceAs (Decidable (_ ∧ _))
  | .call c => inferInstanceAs (Decidable (R.call c))
  | .launch c _ => inferInstanceAs (Decidable (R.launch c))
  | .skip | .exit _ _ | .trap | .intro _ _ => isTrue trivial

variable {F : Rule Θ X → Prop} {R R' S : Rule Θ X}

theorem Plan.Within.mono (h : R.Le R') : ∀ {p : Plan Θ X}, p.Within R S → p.Within R' S
  | .op _ _ _ _, hp => ⟨h.head _ hp.1, hp.2.1.mono h, hp.2.2.mono h⟩
  | .seq _ _, hp | .cond _ _ _, hp | .edge _ _ _, hp => ⟨hp.1.mono h, hp.2.mono h⟩
  | .loop p, hp | .block _ _ p, hp => Plan.Within.mono (p := p) h hp
  | .scope _ _, hp => ⟨fun hu => h.unit (hp.1 hu), hp.2.mono h⟩
  | .register _ _, hp => hp
  | .call _, hp => h.call _ hp
  | .launch _ _, hp => h.launch _ hp
  | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ => trivial

theorem Plan.Within.rebase {S : Rule Θ X} {a p : Nat} (hS : S.Placed) : ∀ {R : Rule Θ X} {q : Plan Θ X}, R.Placed → q.Within R S → (q.rebase a p).Within R S
  | _, .op _ _ _ _, hR, hq => ⟨hR.head _ _ _ hq.1, hq.2.1.rebase hS hR, hq.2.2.rebase hS hR⟩
  | _, .seq _ _, hR, hq | _, .cond _ _ _, hR, hq | _, .edge _ _ _, hR, hq => ⟨hq.1.rebase hS hR, hq.2.rebase hS hR⟩
  | _, .loop q, hR, hq | _, .block _ _ q, hR, hq => Plan.Within.rebase (q := q) hS hR hq
  | _, .scope _ _, hR, hq => ⟨fun hu => hq.1 fun h => hu (by unfold ScopeDecl.rebase; rw [h]; rfl), hq.2.rebase hS hR⟩
  | _, .register _ q, _, hq => ⟨fun hu => hq.1 fun h => hu (by unfold ActDecl.rebase ScopeDecl.rebase; rw [h]; rfl), Plan.Within.rebase (q := q) hS hS hq.2⟩
  | _, .call _, hR, hq => hR.call _ _ _ hq
  | _, .launch _ _, hR, hq => hR.launch _ _ _ hq
  | _, .skip, _, _ | _, .exit _ _, _, _ | _, .trap, _, _ | _, .intro _ _, _, _ => trivial

theorem Plan.Within.atEdge {v : Option Way} : ∀ {q : Plan Θ X}, q.Within R S → (q.atEdge v).Within R S
  | .op _ _ _ _, hq => ⟨hq.1, hq.2.1.atEdge, hq.2.2.atEdge⟩
  | .seq _ _, hq | .cond _ _ _, hq => ⟨hq.1.atEdge, hq.2.atEdge⟩
  | .edge w p q, hq => by
    show (if v = w then p.atEdge v else q.atEdge v).Within R S
    split
    · exact hq.1.atEdge
    · exact hq.2.atEdge
  | .loop q, hq | .block _ _ q, hq => Plan.Within.atEdge (q := q) hq
  | .scope _ _, hq => ⟨hq.1, hq.2.atEdge⟩
  | .register _ _, hq | .call _, hq | .launch _ _, hq => hq
  | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ => trivial

/-! ## Activations, continuations and controls (B1.1.1–3) -/

/-- The body of a registered action follows its rule (B2.7.3). -/
def Action.Within (S : Rule Θ X) (a : Action Θ X) : Prop := (a.decl.region.unit ≠ none → S.unit) ∧ a.body.Within S S

/-- The unit of the activation is one that the rule allows, and its actions follow their own (B2.1.4; B2.7). -/
structure Activation.Within (R S : Rule Θ X) (A : Activation Θ X) : Prop where
  unit : A.decl.unit ≠ none ∨ A.unit ≠ none → R.unit
  acts : ∀ a ∈ A.acts, a.Within S

def Todo.Within (S : Rule Θ X) : Todo Θ X → Prop
  | .fin _ => True
  | .act a => a.Within S

def Kont.Within (R S : Rule Θ X) : Kont Θ X → Prop
  | .seq p | .loop p => p.Within R S
  | .block _ _ => True
  | .frame I => I.due ≠ none → R.result
  | .scope A => A.Within R S
  | .closing _ _ A _ t => A.Within R S ∧ ∀ x ∈ t, x.Within S

def Cur.Within (R S : Rule Θ X) : Cur Θ X → Prop
  | .run p => p.Within R S
  | .leave _ => True
  | .opening A p => A.Within R S ∧ p.Within R S
  | .close _ A t => A.Within R S ∧ ∀ x ∈ t, x.Within S

/-- **The text of the control follows the rule** (B1.1.3): its active evaluation and all that is suspended below it. -/
def Ctl.Within (R S : Rule Θ X) (q : Ctl Θ X) : Prop := q.cur.Within R S ∧ ∀ κ ∈ q.kont, κ.Within R S

theorem Activation.Within.agenda {A : Activation Θ X} (h : A.Within R S) (w : Option Way) : ∀ x ∈ A.agenda w, x.Within S := by
  intro x hx
  cases x with
  | fin e => exact trivial
  | act a => exact h.acts a (mem_agenda hx)

theorem Activation.Within.mono (h : R.Le R') {A : Activation Θ X} (hA : A.Within R S) : A.Within R' S := ⟨fun hu => h.unit (hA.unit hu), hA.acts⟩

theorem Kont.Within.mono (h : R.Le R') : ∀ {κ : Kont Θ X}, κ.Within R S → κ.Within R' S
  | .seq _, hκ | .loop _, hκ => Plan.Within.mono h hκ
  | .block _ _, _ => trivial
  | .frame _, hκ => fun hd => h.result (hκ hd)
  | .scope _, hκ => Activation.Within.mono h hκ
  | .closing _ _ _ _ _, hκ => ⟨hκ.1.mono h, hκ.2⟩

theorem Cur.Within.mono (h : R.Le R') : ∀ {c : Cur Θ X}, c.Within R S → c.Within R' S
  | .run _, hc => Plan.Within.mono h hc
  | .leave _, _ => trivial
  | .opening _ _, hc => ⟨hc.1.mono h, hc.2.mono h⟩
  | .close _ _ _, hc => ⟨hc.1.mono h, hc.2⟩

/-- The two continuations are the same, but for what an introduction or a registration changes in an activation, which follows then each rule that it followed, and for the delivery of an invocation. -/
inductive Alike (S : Rule Θ X) : Kont Θ X → Kont Θ X → Prop where
  | same (κ : Kont Θ X) : Alike S κ κ
  | scope {A A' : Activation Θ X} (h : ∀ R, A.Within R S → A'.Within R S) : Alike S (.scope A) (.scope A')
  | frame {I I' : Invocation} (h : I'.due = I.due) : Alike S (.frame I) (.frame I')

theorem Alike.within {κ κ' : Kont Θ X} (h : Alike S κ κ') (hκ : κ.Within R S) : κ'.Within R S := by
  cases h with
  | same => exact hκ
  | scope h => exact h R hκ
  | frame h => exact fun hd => hκ (h ▸ hd)

/-- The same for all the continuations, one after the other. -/
inductive Alikes (S : Rule Θ X) : List (Kont Θ X) → List (Kont Θ X) → Prop where
  | nil : Alikes S [] []
  | cons {κ κ' : Kont Θ X} {k k' : List (Kont Θ X)} : Alike S κ κ' → Alikes S k k' → Alikes S (κ :: k) (κ' :: k')

theorem Alikes.refl : ∀ k : List (Kont Θ X), Alikes S k k
  | [] => .nil
  | κ :: k => .cons (.same κ) (Alikes.refl k)

theorem Alikes.within {k k' : List (Kont Θ X)} (h : Alikes S k k') (hk : ∀ κ ∈ k, κ.Within R S) : ∀ κ ∈ k', κ.Within R S := by
  induction h with
  | nil => exact hk
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨h.within (hk _ (.head _)), ih fun κ h => hk κ (.tail _ h)⟩

/-- An update of the enclosing activation that keeps the rules changes one continuation (B2.2.2). -/
theorem onLexical_alike {f : Activation Θ X → Activation Θ X} (hf : ∀ R A, A.Within R S → (f A).Within R S) : ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' → Alikes S k k'
  | .scope A :: k, k', h => by
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      exact .cons (.same _) (onLexical_alike hf h')
    · cases h; exact .cons (.scope fun R => hf R A) (.refl k)
  | .seq _ :: _, _, h | .loop _ :: _, _, h | .block _ _ :: _, _, h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    exact .cons (.same _) (onLexical_alike hf h')
  | .closing _ _ _ _ _ :: _, _, h | .frame _ :: _, _, h | [], _, h => by cases h

/-- **What a step does of the text of a control** (B1.2; B2.2–B2.8), for every rule of the family `F` that the active evaluation or a continuation follows: it goes on in the same text, and suspends parts of it; it takes the first continuation, `κ`, whose rule it then follows; or it changes the enclosing activation. -/
inductive Advance (F : Rule Θ X → Prop) (S : Rule Θ X) (cur : Cur Θ X) (k : List (Kont Θ X)) (cur' : Cur Θ X) (k' : List (Kont Θ X)) : Prop where
  | on (new : List (Kont Θ X)) (hk : k' = new ++ k) (h : ∀ R, F R → cur.Within R S → cur'.Within R S ∧ ∀ κ ∈ new, κ.Within R S) : Advance F S cur k cur' k'
  | off (κ : Kont Θ X) (rest : List (Kont Θ X)) (hk : k = κ :: rest) (h : ∀ R, F R → κ.Within R S → cur'.Within R S ∧ (k' = rest ∨ k' = κ :: rest))
      (hs : ∀ q, κ = .seq q → k' = rest ∧ (cur' = .run q ∨ ∃ w, cur' = .leave w)) : Advance F S cur k cur' k'
  | lexical (hc : cur' = .run .skip) (h : Alikes S k k') : Advance F S cur k cur' k'

/-- The activation that a scope enters follows the rule of its text (B2.2.2). -/
theorem entered_within {d : ScopeDecl} {p : Plan Θ X} {n : Nat} (h : (Plan.scope d p).Within R S) : (Cur.opening ⟨n, d, none, [], []⟩ p : Cur Θ X).Within R S :=
  ⟨⟨fun hu => h.1 (hu.resolve_right fun h => h rfl), fun _ h => absurd h List.not_mem_nil⟩, h.2⟩

theorem chosen_within {p q : Plan Θ X} {b : Bool} (h : p.Within R S ∧ q.Within R S) : (Cur.run (if b then p else q) : Cur Θ X).Within R S := by
  cases b
  · exact h.2
  · exact h.1

theorem never {P : Kont Θ X → Prop} : ∀ κ ∈ ([] : List (Kont Θ X)), P κ := fun _ h => absurd h List.not_mem_nil

theorem only {P : Kont Θ X → Prop} {κ₀ : Kont Θ X} (h : P κ₀) : ∀ κ ∈ [κ₀], P κ := fun κ hκ => by cases List.mem_singleton.1 hκ; exact h

/-- **Each local step is of this kind** (B1.1.3; B2.7.1; B2.8.1). -/
theorem tauCur_advance (hF : ∀ R, F R → S.Le R) {env env' : Env} {pay pay' : Option LVal} {cur cur' : Cur Θ X} {k k' : List (Kont Θ X)} (h' : tauCur env pay cur k = some (env', pay', cur', k')) (hreg : ∀ a p, cur = .run (.register a p) → (Action.mk a [] p).Within S) : Advance F S cur k cur' k' := by
  unfold tauCur at h'
  split at h'
  case h_1 => cases h'; exact .off _ _ rfl (fun R _ h => ⟨h, .inl rfl⟩) fun _ e => by cases e; exact ⟨rfl, .inl rfl⟩
  case h_2 => cases h'; exact .off _ _ rfl (fun R _ h => ⟨h, .inr rfl⟩) nofun
  case h_3 => cases h'; exact .off _ _ rfl (fun R _ h => ⟨trivial, .inl rfl⟩) nofun
  case h_4 => cases h'; exact .on [.seq _] rfl fun R _ hc => ⟨hc.1, only (κ₀ := .seq _) hc.2⟩
  case h_5 => obtain ⟨b, -, h'⟩ := Option.map_eq_some_iff.1 h'; cases h'; exact .on [] rfl fun R _ hc => ⟨chosen_within hc, never⟩
  case h_6 => cases h'; exact .on [] rfl fun R _ hc => ⟨hc.2, never⟩
  case h_7 => cases h'; exact .on [.loop _] rfl fun R _ hc => ⟨hc, only (κ₀ := .loop _) hc⟩
  case h_8 => cases h'; exact .on [.block _ _] rfl fun R _ hc => ⟨hc, only (κ₀ := .block _ _) trivial⟩
  case h_9 => cases h'; exact .on [] rfl fun R _ _ => ⟨trivial, never⟩
  case h_10 => obtain ⟨b, -, h'⟩ := Option.map_eq_some_iff.1 h'; cases h'; exact .on [] rfl fun R _ _ => ⟨trivial, never⟩
  case h_11 => cases h'; exact .off _ _ rfl (fun R _ _ => ⟨trivial, .inl rfl⟩) fun _ _ => ⟨rfl, .inr ⟨_, rfl⟩⟩
  case h_12 => cases h'; exact .off _ _ rfl (fun R _ _ => ⟨trivial, .inl rfl⟩) nofun
  case h_13 => split at h' <;> cases h' <;> exact .off _ _ rfl (fun R _ _ => ⟨trivial, .inl rfl⟩) nofun
  case h_14 =>
    obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨k₁, h₁, h'⟩ := Option.map_eq_some_iff.1 h'
    cases h'; exact .lexical rfl (onLexical_alike (f := (·.introduce _)) (fun R A h => ⟨h.unit, h.acts⟩) h₁)
  case h_15 =>
    obtain ⟨v, -, h'⟩ := Option.bind_eq_some_iff.1 h'
    obtain ⟨k₁, h₁, h'⟩ := Option.map_eq_some_iff.1 h'
    cases h'
    have ha := hreg _ _ rfl
    exact .lexical rfl (onLexical_alike (f := (·.enroll ⟨_, v, _⟩)) (fun R A h => ⟨h.unit, List.forall_mem_cons.2 ⟨ha, h.acts⟩⟩) h₁)
  case h_16 => split at h' <;> cases h'; exact .on [.scope _] rfl fun R _ hc => ⟨hc.2, only (κ₀ := .scope _) hc.1⟩
  case h_17 => cases h'; exact .off _ _ rfl (fun R _ h => ⟨⟨h, Activation.Within.agenda h _⟩, .inl rfl⟩) nofun
  case h_18 => cases h'; exact .off _ _ rfl (fun R _ h => ⟨⟨h, Activation.Within.agenda h _⟩, .inl rfl⟩) nofun
  case h_19 =>
    cases h'
    refine .on [.closing _ _ _ _ _] rfl fun R hR hc => ?_
    have hR := hF R hR
    have ha : Todo.Within S (.act _) := hc.2 _ (.head _)
    exact ⟨⟨fun hu => hR.unit (ha.1 hu), (ha.2.mono hR).atEdge⟩, only (κ₀ := .closing _ _ _ _ _) ⟨hc.1, fun x h => hc.2 x (.tail _ h)⟩⟩
  case h_20 => cases h'; exact .off _ _ rfl (fun R _ h => ⟨h, .inl rfl⟩) nofun
  case h_21 =>
    split at h' <;> cases h'
    refine .on [] rfl fun R _ _ => ⟨?_, never⟩
    cases (by assumption : Option Way) <;> exact trivial
  case h_22 => cases h'

theorem tau_advance (hF : ∀ R, F R → S.Le R) {q q' : Ctl Θ X} (h : tauStep q = some q') (hreg : ∀ a p, q.cur = .run (.register a p) → (Action.mk a [] p).Within S) : Advance F S q.cur q.kont q'.cur q'.kont := by
  obtain ⟨-, ⟨d, p, hcur, rfl⟩ | ⟨env', pay', cur', k', h', rfl⟩⟩ := tauStep_iff.1 h
  · rw [hcur]
    exact Advance.on (F := F) (S := S) (cur := .run (.scope d p)) (k := q.kont) (cur' := .opening ⟨q.next, d, none, [], []⟩ p) (k' := q.kont) [] rfl fun R _ hc => ⟨entered_within hc, never⟩
  · exact tauCur_advance hF h' hreg

/-- A step of a control that follows a rule everywhere keeps it. -/
theorem Advance.keeps {cur cur' : Cur Θ X} {k k' : List (Kont Θ X)} (h : Advance F S cur k cur' k') (hR : F R) (hc : cur.Within R S) (hk : ∀ κ ∈ k, κ.Within R S) : cur'.Within R S ∧ ∀ κ ∈ k', κ.Within R S := by
  cases h with
  | on new e h =>
    obtain ⟨h₁, h₂⟩ := h R hR hc
    exact ⟨h₁, e ▸ fun κ hκ => (List.mem_append.1 hκ).elim (h₂ κ) (hk κ)⟩
  | off κ rest e h _ =>
    subst e
    obtain ⟨h₁, h₂⟩ := h R hR (hk _ (.head _))
    refine ⟨h₁, ?_⟩
    rcases h₂ with rfl | rfl
    · exact fun κ h => hk κ (.tail _ h)
    · exact hk
  | lexical e h => subst e; exact ⟨trivial, h.within hk⟩

/-- **A local step keeps the rule of a control** (B1.1.3). -/
theorem Ctl.Within.tau (hR : S.Le R) {q q' : Ctl Θ X} (hq : q.Within R S) (h : tauStep q = some q') : q'.Within R S :=
  (tau_advance (F := (· = R)) (fun _ e => e ▸ hR) h fun a p e => by have := hq.1; rw [e] at this; exact ⟨this.1, this.2⟩).keeps rfl hq.1 hq.2

/-! ## The operations (B1.2; B4.4.2; B4.6.1) -/

/-- **Each resumption after an operation is of this kind** (B1.2; B1.6; B4.4.2; B4.6.1), in the user code: a call goes on in the code of the function that it enters, above the frame of its invocation. -/
theorem resumed_advance {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (e : Edge) (res : Option LVal) (hcall : ∀ c t, q.cur = .run (.call c) → P.entering q.env c = some t → ∀ a p, ∀ R, F R → R.call c → (t.1.code a p t.2).Within R S ∧ (t.1.delivery a p t.2 ≠ none → R.result)) :
    Advance F S q.cur q.kont (resumeDone P q e res).cur (resumeDone P q e res).kont := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  dsimp only at hcall ⊢
  have mk : ∀ {ph env pay n} {cur' : Cur Θ X} {k' : List (Kont Θ X)} {q : Ctl Θ X}, q = ⟨ph, env, pay, cur', k', n⟩ → Advance F S cur k cur' k' → Advance F S cur k q.cur q.kont := by
    rintro _ _ _ _ _ _ _ rfl h; exact h
  have same : Advance F S cur k cur k := .on [] rfl fun R _ h => ⟨h, never⟩
  have back : ∀ (ph : Phase) (I : Invocation) (k₀ : List (Kont Θ X)), cur = .run .skip → k = .frame I :: k₀ → Advance F S cur k (Ctl.back (⟨ph, env, pay, cur, k, n⟩ : Ctl Θ X) I k₀).cur (Ctl.back (⟨ph, env, pay, cur, k, n⟩ : Ctl Θ X) I k₀).kont := by
    rintro ph I k₀ rfl rfl
    unfold Ctl.back
    split
    · exact mk rfl (.lexical rfl (.cons (.frame rfl) (.refl k₀)))
    · exact mk rfl (.off _ _ rfl (fun R _ _ => ⟨trivial, .inl rfl⟩) nofun)
  unfold resumeDone
  dsimp only
  split
  · exact absurd hu id
  · split
    · exact back _ _ _ rfl rfl
    · exact mk rfl same
  · exact absurd hu id
  · split
    · exact back _ _ _ rfl rfl
    · exact mk rfl same
  · rename_i c
    split
    · rename_i ht
      exact mk (cur' := .run _) rfl (.on [.frame _] rfl fun R hR hc => ⟨(hcall _ _ rfl ht _ _ R hR hc).1, only (κ₀ := .frame _) (hcall _ _ rfl ht _ _ R hR hc).2⟩)
    · exact mk rfl same
  · exact mk (cur' := .run .skip) rfl (.on [] rfl fun R _ _ => ⟨trivial, never⟩)
  · split
    · exact mk (cur' := .run .skip) rfl (.on [] rfl fun R _ _ => ⟨trivial, never⟩)
    · exact mk (cur' := .run _) rfl (.on [] rfl fun R _ hc => ⟨hc.2.1, never⟩)
  · split
    · rename_i he
      refine mk (cur' := .run _) (k' := .scope _ :: k) rfl (.on [.scope _] rfl fun R _ hc => ⟨hc.2, only (κ₀ := .scope _) ⟨fun _ => hc.1.unit (.inl fun h => ?_), hc.1.acts⟩⟩)
      unfold Activation.created at he; rw [h] at he; cases he
    · exact mk rfl same
  · exact mk (cur' := .close _ _ _) rfl (.on [] rfl fun R _ hc => ⟨⟨hc.1, fun x h => hc.2 x (.tail _ h)⟩, never⟩)
  · exact mk (cur' := .close _ _ _) rfl (.on [] rfl fun R _ hc => ⟨⟨⟨fun h => hc.1.unit (h.imp_right fun h => absurd rfl h), hc.1.acts⟩, hc.2⟩, never⟩)
  · exact mk rfl same

/-- **An operation keeps the rule of a control** (B1.2), if the code of each function that it can call follows it. -/
theorem Ctl.Within.resumed {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) (hq : q.Within R S) (e : Edge) (res : Option LVal)
    (hcall : ∀ c t, q.cur = .run (.call c) → P.entering q.env c = some t → ∀ a p, R.call c → (t.1.code a p t.2).Within R S ∧ (t.1.delivery a p t.2 ≠ none → R.result)) : (resumeDone P q e res).Within R S :=
  (resumed_advance (F := (· = R)) hu e res fun c t h₁ h₂ a p _ h => h ▸ hcall c t h₁ h₂ a p).keeps rfl hq.1 hq.2

end

end Ern.ControlFlow
