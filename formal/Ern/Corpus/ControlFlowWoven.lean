import Ern.Corpus.ControlFlowErrand

/-!
# Control flow corpus: derivations under interference, with several ways (test module)

A tool for the code of a context that has neighbours: `Weft` says that the judgment derives a plan from a fact, with a fact for each exit of the plan (`JudgeFor`, B1.7). Each fact goes through every step that the interference allows (B7.1): it is a part of the data.

* `Weave`, `weaving`: the context, what it owes at each prefix, the contracts of the tasks, the created contexts and the interference;
* `Sure`: a fact on the history and the point, with its stability;
* `Weft.op`, `Weft.launch`, `Weft.call`, `Weft.seq`, `Weft.cond`, `Weft.loop`, `Weft.block`, `Weft.exit`: the forms of a plan.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Woven

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Straight

variable {Θ : Contracts}

/-- What fixes the judgment of the code of one context. -/
structure Weave (Θ : Contracts) where
  ctx : Nat
  rely : Nat → Shared → Shared → Prop
  pacts : Nat → Option (Pact Θ Empty) := fun _ => none
  assoc : Nat → Nat → Entering → Shared → Prop := fun _ _ _ _ => True
  tasks : Nat → Option (Task Θ Empty) := fun _ => none
  cast : Nat → Option TaskUse := fun _ => none
  owed : Past Θ Empty → Prop := fun _ => True
  /-- The authorities that the code respects: that of the status of the entry (B4.6.2; B5.9.1). -/
  dest : List Nat := []

/-- What each prefix owes, on its layers. -/
def Weave.Due (W : Weave Θ) (L : List (Layer Θ Empty)) : Prop := ∀ h, .entered h ∈ L → W.owed h

/-- The domain of these facts: predicates on the layers and the point that give what the prefix owes, and that the interference around the context keeps. -/
abbrev weaving (W : Weave Θ) : Dom Θ Empty where
  Fact := { A : Fact Θ // (∀ L pt, A L pt → W.Due L) ∧ ∀ L pt s', A L pt → W.rely W.ctx pt.st s' → A L { pt with st := s' } }
  γ A _ L pt := A.1 L pt
  rely := W.rely
  Ob := Unit
  Holds _ := True
  Duty _ _ _ _ _ := True
  pacts := W.pacts
  assoc := W.assoc
  tasks := W.tasks
  cast := W.cast
  due := W.Due
  stops _ _ := False
  guard k Rs c pt := ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env k Rs

/-! ### The scopes around a plan (B2.2.2; B2.8.1) -/

/-- What remains to do in a closing, on the actions of its activation: an end of rights, or the action of a rank. -/
inductive Do where
  | fin (e : EndOp)
  | act (k : Nat)
deriving DecidableEq

/-- An activation around the plan: open, or in a closing whose rest is `T`, while one of its actions runs. -/
inductive Shelf where
  | opened (d : ScopeDecl)
  | shut (d : ScopeDecl) (T : List Do)

def Shelf.decl : Shelf → ScopeDecl
  | .opened d | .shut d _ => d

/-- The registered actions of the activations around the plan, the innermost one first. -/
abbrev Regs (Θ : Contracts) := List (List (Action Θ Empty))

/-- The action of no rank. -/
def noAction : Action Θ Empty := ⟨{ site := 0, region := { id := 0 } }, [], .skip⟩

/-- What is to do, with the actions `a`. -/
def Do.on (a : List (Action Θ Empty)) : Do → Todo Θ Empty
  | .fin e => .fin e
  | .act k => .act (a.getD k noAction)

/-- The layers of a control under the activations `ds`, whose registered actions are `as`, on the operations `h` of the context (`b`), or on none. -/
def Above (b : Bool) : List Shelf → Regs Θ → Past Θ Empty → List (Layer Θ Empty) → Prop
  | [], as, h, L => as = [] ∧ L = if b then [.entered h] else []
  | .opened d :: ds, as, h, L => ∃ i a as' L', as = a :: as' ∧ L = .opened ⟨i, d, none, [], a⟩ :: L' ∧ Above b ds as' h L'
  | .shut d T :: ds, as, h, L => ∃ i a as' L', as = a :: as' ∧ L = .shut none ⟨i, d, none, [], a⟩ (T.map (Do.on a)) :: L' ∧ Above b ds as' h L'

theorem Above.extend {b : Bool} {r : Past Θ Empty} : ∀ {ds : List Shelf} {as : Regs Θ} {h : Past Θ Empty} {L : List (Layer Θ Empty)}, Above b ds as h L → Above b ds as (h ++ r) (extend r L)
  | [], as, h, L, ⟨e₀, e⟩ => ⟨e₀, by cases b <;> (cases e; rfl)⟩
  | .opened d :: ds, as, h, L, ⟨i, a, as', L', e₀, e, hL⟩ => by subst e; exact ⟨i, a, as', _, e₀, rfl, hL.extend⟩
  | .shut d T :: ds, as, h, L, ⟨i, a, as', L', e₀, e, hL⟩ => by subst e; exact ⟨i, a, as', _, e₀, rfl, hL.extend⟩

theorem Above.entered {b : Bool} : ∀ {ds : List Shelf} {as : Regs Θ} {h h' : Past Θ Empty} {L : List (Layer Θ Empty)}, Above b ds as h L → .entered h' ∈ L → h' = h
  | [], as, h, h', L, ⟨_, e⟩, hm => by
    cases b
    · cases e; cases hm
    · cases e; cases List.mem_singleton.1 hm; rfl
  | .opened d :: ds, as, h, h', L, ⟨i, a, as', L', _, e, hL⟩, hm => by subst e; exact hL.entered ((List.mem_cons.1 hm).resolve_left nofun)
  | .shut d T :: ds, as, h, h', L, ⟨i, a, as', L', _, e, hL⟩, hm => by subst e; exact hL.entered ((List.mem_cons.1 hm).resolve_left nofun)

/-- A fact on the history and the point that the interference keeps. -/
structure Sure (W : Weave Θ) where
  holds : At Θ
  steady : ∀ l pt s', holds l pt → W.rely W.ctx pt.st s' → holds l { pt with st := s' }

/-- The same, on the registered actions too. -/
structure Guise (W : Weave Θ) where
  holds : Regs Θ → At Θ
  steady : ∀ as l pt s', holds as l pt → W.rely W.ctx pt.st s' → holds as l { pt with st := s' }

/-- A fact where the registered actions are `as`. -/
def Sure.with {W : Weave Θ} (P : Sure W) (as : Regs Θ) : Guise W := ⟨fun as' l pt => as' = as ∧ P.holds l pt, fun _ l pt s' ⟨e, h⟩ hr => ⟨e, P.steady l pt s' h hr⟩⟩

/-- The empty fact. -/
def Guise.never (W : Weave Θ) : Guise W := ⟨fun _ _ _ => False, fun _ _ _ _ h _ => h.elim⟩

/-- The fact `P` under the activations `ds`, on the operations of the context (`b`), or on none. -/
def under (W : Weave Θ) (b : Bool) (ds : List Shelf) (P : Guise W) : (weaving W).Fact :=
  ⟨fun L pt => ∃ as h, Above b ds as h L ∧ W.owed h ∧ P.holds as h pt, fun _ _ ⟨_, _, hL, ho, _⟩ _ hm => by rw [hL.entered hm]; exact ho, fun _ _ s' ⟨as, h, hL, ho, hp⟩ hr => ⟨as, h, hL, ho, P.steady _ _ _ s' hp hr⟩⟩

/-- The plan is one of those of this tool, with its exits among `A`. -/
def Frag (W : Weave Θ) : (Option Way → Bool) → Plan Θ Empty → Prop
  | A, .skip => A none = true
  | A, .op h _ p q => A none = true ∧ p = .skip ∧ q = .skip ∧ ∀ z args, h ≠ .ext z args
  | A, .seq p q => Frag W (fun | none => true | some w => A (some w)) p ∧ Frag W A q
  | A, .cond _ p q => Frag W A p ∧ Frag W A q
  | A, .loop p => Frag W (fun | none => true | some w => A (some w)) p
  | A, .block ℓ _ p => A none = true ∧ Frag W (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w o => o = none ∧ A (some w) = true
  | A, .edge _ p q => Frag W A p ∧ Frag W A q
  | A, .launch cl _ => A none = true ∧ ∃ f K, cl.fn = .code f ∧ W.tasks f = some K
  | A, .call _ => A none = true
  | A, .register _ _ => A none = true
  | A, .scope d p => d.unit = none ∧ Frag W A p
  | _, _ => False

/-- The placement by edge keeps the form of the plan (B3.5.5). -/
theorem Frag.atEdge {W : Weave Θ} {v : Option Way} : ∀ {p : Plan Θ Empty} {A : Option Way → Bool}, Frag W A p → Frag W A (p.atEdge v)
  | .op _ _ _ _, _, ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, by subst h₂; rfl, by subst h₃; rfl, h₄⟩
  | .seq _ _, _, ⟨h₁, h₂⟩ => ⟨h₁.atEdge, h₂.atEdge⟩
  | .cond _ _ _, _, ⟨h₁, h₂⟩ => ⟨h₁.atEdge, h₂.atEdge⟩
  | .loop p, _, h => Frag.atEdge (p := p) h
  | .block _ _ _, _, ⟨h₁, h₂⟩ => ⟨h₁, h₂.atEdge⟩
  | .scope _ _, _, ⟨h₁, h₂⟩ => ⟨h₁, h₂.atEdge⟩
  | .edge w p q, A, ⟨h₁, h₂⟩ => by
    show Frag W A (if v = w then p.atEdge v else q.atEdge v)
    split
    · exact h₁.atEdge
    · exact h₂.atEdge
  | .skip, _, h | .exit _ _, _, h | .launch _ _, _, h | .register _ _, _, h | .call _, _, h => h

/-- The exits of a plan, each one with its fact. -/
def outs (W : Weave Θ) (b : Bool) (ds : List Shelf) (A : Option Way → Bool) (Q : Option Way → Guise W) : Outs (weaving W) := fun w => if A w then some (under W b ds (Q w)) else none

section
variable {W : Weave Θ} {m : Mach} {b : Bool} {ds : List Shelf}

theorem outs_some {A : Option Way → Bool} {Q : Option Way → Guise W} {w : Option Way} {B : (weaving W).Fact} (h : outs W b ds A Q w = some B) : A w = true ∧ B = under W b ds (Q w) := by
  unfold outs at h; split at h
  · rename_i hA; exact ⟨hA, (Option.some.inj h).symm⟩
  · cases h

theorem outs_at {A : Option Way → Bool} {Q : Option Way → Guise W} {w : Option Way} (h : A w = true) : outs W b ds A Q w = some (under W b ds (Q w)) := ite_eq_left h

theorem kept (B : (weaving W).Fact) : Kept (weaving W) W.ctx B := fun L pt st' h hr => B.2.2 L pt st' h hr

theorem under_mono {P Q : Guise W} (h : ∀ as l pt, W.owed l → P.holds as l pt → Q.holds as l pt) : Implies (weaving W) W.ctx (under W b ds P) (under W b ds Q) := fun _ _ ⟨as, l, hL, ho, hp⟩ => ⟨as, l, hL, ho, h as l _ ho hp⟩

variable (W m b) in
/-- **The judgment derives the plan `p` from the fact `P`, under the activations `ds`, with the fact `Q w` at each exit `w`.** -/
def Weft (ds : List Shelf) (P : Guise W) (p : Plan Θ Empty) (Q : Option Way → Guise W) : Prop :=
  ∀ A, Frag W A p → Derives (weaving W) (Ext.empty Θ) m W.ctx (under W b ds P) (.run p) (outs W b ds A Q) []

variable {P R : Guise W} {Q Q' : Option Way → Guise W} {p q : Plan Θ Empty}

theorem Weft.mono {P' : Guise W} (h : Weft W m b ds P p Q) (hp : ∀ as l pt, W.owed l → P'.holds as l pt → P.holds as l pt) (hq : ∀ w as l pt, W.owed l → (Q w).holds as l pt → (Q' w).holds as l pt) : Weft W m b ds P' p Q' := fun A hf =>
  .conseq (under_mono hp) (h A hf) (fun w B hB => by obtain ⟨hA, rfl⟩ := outs_some hB; exact ⟨_, outs_at hA, under_mono (hq w)⟩) fun _ h => h

theorem Weft.skip (h : ∀ as l pt, P.holds as l pt → (Q none).holds as l pt) : Weft W m b ds P .skip Q := fun _ hf =>
  .conseq (under_mono (Q := Q none) fun as l pt _ => h as l pt) (.skip (kept _) (outs_at hf)) (.refl _) fun _ h => h

/-- What an operation needs: its request is formed, legal and covered, and each success gives the fact `Q`, with what the prefix owes. -/
def Asks (W : Weave Θ) (m : Mach) (P : Sure W) (h : Head Θ Empty) (x : Option Nat) (Q : Sure W) : Prop :=
  ∀ l pt, W.owed l → P.holds l pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal W.ctx d pt.st ∧ Covered Θ pt.st.S d ∧
    ∀ o w st', Adm m d pt.st o → Succ W.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of W.ctx d o pt.st st']) ∧ Q.holds (l ++ [Rec.of W.ctx d o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- The same, for facts on the registered actions. -/
def Poses (W : Weave Θ) (m : Mach) (P : Guise W) (h : Head Θ Empty) (x : Option Nat) (Q : Guise W) : Prop :=
  ∀ as l pt, W.owed l → P.holds as l pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal W.ctx d pt.st ∧ Covered Θ pt.st.S d ∧
    ∀ o w st', Adm m d pt.st o → Succ W.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of W.ctx d o pt.st st']) ∧ Q.holds as (l ++ [Rec.of W.ctx d o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- What is asked respects the reserved authorities, with routes that are fixed for the whole fact (B4.6.2). -/
def Minds (W : Weave Θ) (P : Guise W) (k : Ask Θ Empty) : Prop := ∃ Rs, ∀ as l pt, W.owed l → P.holds as l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view W.ctx) pt.env k Rs

theorem Weft.op {h : Head Θ Empty} {x : Option Nat} (H : Poses W m P h x (Q none)) (hm : Minds W P (.head h)) : Weft W m b ds P (.op h x .skip .skip) Q := fun A hf => by
  refine .core (O := []) (O' := []) (post := fun | .normal => some (under W b ds (Q none)) | .casFailure => none) (kept _) (fun _ => ⟨?_, ?_, let ⟨Rs, h⟩ := hm; ⟨Rs, fun _ pt ⟨as, l, _, ho, hp⟩ => h as l pt ho hp⟩⟩) (fun B hB => by cases hB; exact ⟨kept _, outs_at hf.1⟩) nofun
  · rintro L pt ⟨as, l, hL, ho, hp⟩
    obtain ⟨d, h₁, h₂, -, h₃⟩ := H as l pt ho hp
    refine ⟨d, h₁, h₂, fun o w st' hd hs => ?_⟩
    obtain ⟨h₄, h₅, h₆⟩ := h₃ o w st' hd hs
    exact ⟨under W b ds (Q none), by rw [h₄], as, _, hL.extend, h₅, h₆⟩
  · rintro env st ⟨L, pay, as, l, -, ho, hp⟩ r hr o w st' - -
    obtain ⟨d, h₁, -, h₃, -⟩ := H as l ⟨env, pay, st⟩ ho hp
    cases h₁.symm.trans hr; exact h₃

theorem Weft.seq {R : Option Way → Guise W} (h₁ : Weft W m b ds P p R) (h₂ : Weft W m b ds (R none) q Q) (h₃ : ∀ w as l pt, W.owed l → (R (some w)).holds as l pt → (Q (some w)).holds as l pt) : Weft W m b ds P (.seq p q) Q := fun A hf =>
  .seq (o₁ := []) (o₂ := []) (kept _) (h₁ _ hf.1) (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact h₂ A hf.2)
    fun w B hB => by obtain ⟨h, rfl⟩ := outs_some hB; exact ⟨_, outs_at h, under_mono (h₃ w)⟩

/-- A test whose value the fact gives, or that goes both ways. -/
theorem Weft.cond {t : Opd} {S : Bool → Guise W} (ht : ∀ as l pt, W.owed l → P.holds as l pt → ∃ i, testOf pt.env t = some i ∧ (S i).holds as l pt) (h₁ : Weft W m b ds (S true) p Q) (h₂ : Weft W m b ds (S false) q Q) : Weft W m b ds P (.cond t p q) Q := fun A hf =>
  .cond (O := []) (o₁ := []) (o₂ := []) (side := fun i => some (under W b ds (S i))) (kept _) (fun _ L pt ⟨as, l, hL, ho, hp⟩ => by obtain ⟨i, g₁, g₂⟩ := ht as l pt ho hp; exact ⟨i, _, g₁, rfl, as, l, hL, ho, g₂⟩)
    (fun B hB => by cases hB; exact h₁ A hf.1) fun B hB => by cases hB; exact h₂ A hf.2

/-- A repetition, with the invariant `P`: it ends by a transfer only (B1.7). -/
theorem Weft.loop {R : Option Way → Guise W} (h : Weft W m b ds P p R) (h₁ : ∀ as l pt, W.owed l → (R none).holds as l pt → P.holds as l pt) (h₂ : ∀ w as l pt, W.owed l → (R (some w)).holds as l pt → (Q (some w)).holds as l pt) : Weft W m b ds P (.loop p) Q := fun A hf =>
  .loop (o := []) (kept _) (h _ hf) (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact under_mono h₁) fun w B hB => by obtain ⟨h, rfl⟩ := outs_some hB; exact ⟨_, outs_at h, under_mono (h₂ w)⟩

/-- A block: the transfers to its label carry no payload, and join its normal end. -/
theorem Weft.block {ℓ : Nat} {R : Option Way → Guise W} (h : Weft W m b ds P p R) (h₀ : ∀ w as l pt, (R w).holds as l pt → pt.pay = none) (h₁ : ∀ as l pt, W.owed l → (R none).holds as l pt → (Q none).holds as l pt)
    (h₂ : ∀ w as l pt, W.owed l → (R (some w)).holds as l pt → if w.target = ℓ then (Q none).holds as l pt else (Q (some w)).holds as l pt) : Weft W m b ds P (.block ℓ none p) Q := fun A hf =>
  .block (o := []) (kept _) (h _ hf.2) (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact ⟨_, outs_at hf.1, kept _, under_mono h₁⟩)
    (fun w B hw hB => by
      obtain ⟨-, rfl⟩ := outs_some hB
      refine ⟨_, outs_at hf.1, kept _, fun L pt ⟨as, l, hL, ho, hp⟩ => ⟨as, l, hL, ho, ?_⟩⟩
      have := h₂ w as l pt ho hp
      rw [ite_eq_left hw] at this
      have hz := h₀ _ as l pt hp
      obtain ⟨env, pay, st⟩ := pt
      cases (show pay = none from hz); exact this)
    fun w B hw hB => by
      obtain ⟨h, rfl⟩ := outs_some hB
      exact ⟨_, outs_at ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw)), under_mono fun as l pt ho hp => by have := h₂ w as l pt ho hp; rwa [ite_eq_right hw] at this⟩

theorem Weft.exit {w : Way} (h : ∀ as l pt, W.owed l → P.holds as l pt → pt.pay = none ∧ (Q (some w)).holds as l pt) : Weft W m b ds P (.exit w none) Q := fun A hf =>
  .exit (B := under W b ds (Q (some w))) (kept _) (kept _) (outs_at hf.2) fun L pt ⟨as, l, hL, ho, hp⟩ => ⟨none, nofun, fun _ => rfl, as, l, hL, ho, by
    obtain ⟨h₁, h₂⟩ := h as l pt ho hp
    obtain ⟨env, pay, st⟩ := pt
    cases (show pay = none from h₁); exact h₂⟩

theorem Weft.edge {v : Option Way} (h : Weft W m b ds P q Q) : Weft W m b ds P (.edge v p q) Q := fun A hf => .edge (kept _) (h A hf.2)

/-- What a launch needs (`LaunchOK`): the operands, the precondition of the task, the legality for every private frame, and the fact of the continuation, with what the prefix owes. -/
def Sending (W : Weave Θ) (m : Mach) (P : Sure W) (cl : Call) (x : Option Nat) (Q : Sure W) : Prop := ∃ f K, cl.fn = .code f ∧ W.tasks f = some K ∧ ∀ l pt, W.owed l → P.holds l pt → ∃ t, cl.bound pt.env = some t ∧ W.assoc f W.ctx t pt.st ∧ t.Boards K.pact.sig ∧
  K.pact.pre (K.param W.ctx t pt.st) W.ctx t pt.st ∧ ∀ F : Func Θ Empty, F.sig = K.pact.sig → F.Formed → Legal W.ctx (F.departs t) pt.st ∧ ∀ o w st', Adm m (F.departs t) pt.st o → Succ W.ctx (F.departs t) pt.st o w st' →
    W.cast pt.st.S.C.length = some ⟨f, W.ctx, t, pt.st⟩ → W.owed (l ++ [Rec.of W.ctx (F.departs t) o pt.st st']) ∧ Q.holds (l ++ [Rec.of W.ctx (F.departs t) o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- The same, for facts on the registered actions. -/
def Starting (W : Weave Θ) (m : Mach) (P : Guise W) (cl : Call) (x : Option Nat) (Q : Guise W) : Prop := ∃ f K, cl.fn = .code f ∧ W.tasks f = some K ∧ ∀ as l pt, W.owed l → P.holds as l pt → ∃ t, cl.bound pt.env = some t ∧ W.assoc f W.ctx t pt.st ∧ t.Boards K.pact.sig ∧
  K.pact.pre (K.param W.ctx t pt.st) W.ctx t pt.st ∧ ∀ F : Func Θ Empty, F.sig = K.pact.sig → F.Formed → Legal W.ctx (F.departs t) pt.st ∧ ∀ o w st', Adm m (F.departs t) pt.st o → Succ W.ctx (F.departs t) pt.st o w st' →
    W.cast pt.st.S.C.length = some ⟨f, W.ctx, t, pt.st⟩ → W.owed (l ++ [Rec.of W.ctx (F.departs t) o pt.st st']) ∧ Q.holds as (l ++ [Rec.of W.ctx (F.departs t) o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩

theorem Weft.launch {cl : Call} {x : Option Nat} (H : Starting W m P cl x (Q none)) (hm : ∀ f K, cl.fn = .code f → W.tasks f = some K → ∀ F : Func Θ Empty, F.sig = K.pact.sig → Minds W P (.launch cl F)) : Weft W m b ds P (.launch cl x) Q := fun A hf => by
  obtain ⟨f, K, hcl, hK, H⟩ := H
  refine .launch (B := under W b ds (Q none)) (O := []) (K := K) (kept _) (kept _) (by rw [hcl]; exact hK) (outs_at hf.1) fun _ => ⟨fun L pt ⟨as, l, hL, ho, hp⟩ => ?_, fun F hF => let ⟨Rs, h⟩ := hm f K hcl hK F hF; ⟨Rs, fun _ pt ⟨as, l, _, ho, hp⟩ => h as l pt ho hp⟩⟩
  obtain ⟨t, h₁, h₂, h₃, h₄, h₅⟩ := H as l pt ho hp
  refine ⟨t, f, h₁, by rw [hcl]; rfl, hK, h₂, h₃, h₄, fun F hs hF => ?_⟩
  obtain ⟨g₁, g₂⟩ := h₅ F hs hF
  exact ⟨g₁, fun o w st' hd hs' hc => ⟨as, _, hL.extend, g₂ o w st' hd hs' hc⟩⟩

/-- What a direct call needs (`CallOK`; B4.3; B4.4.2, phase 6), against the contract `K` of its function: the operands, the public condition of the O6, the precondition for some logical parameters, what the caller owes on each prefix of the callee, no `trap`, and the fact of the continuation from
the relation of each outcome. -/
def Calling (W : Weave Θ) (P : Guise W) (cl : Call) (K : Pact Θ Empty) (Q : Guise W) : Prop := ∀ as l pt, W.owed l → P.holds as l pt → ∃ t, cl.bound pt.env = some t ∧ (∃ f, cl.fn.target pt.env = some f ∧ W.pacts f = some K ∧ W.assoc f W.ctx t pt.st) ∧
  Admits (Θ := Θ) K.sig W.ctx t pt.st ∧ ∃ lam, K.pre lam W.ctx t pt.st ∧ (∀ h s, Paced (W.rely W.ctx) pt.st h s → K.during lam W.ctx t pt.st h → W.owed (l ++ h)) ∧ (∀ h, ¬ K.halts lam W.ctx t pt.st h .trap) ∧
    ∀ i h st', K.sig.Gives t st' i → K.post lam W.ctx t pt.st i h st' → K.Settles ⟨W.tasks, W.cast⟩ lam W.ctx t pt.st i h st' → Paced (W.rely W.ctx) pt.st h st' → W.owed (l ++ h) ∧ Q.holds as (l ++ h) ⟨pt.env, pt.pay, st'⟩

/-- **A direct call beside other contexts** (B4.3; B7.1), against the public contract of its function only. -/
theorem Weft.call {cl : Call} {K : Pact Θ Empty} (hK : Presented (weaving W) cl.fn K) (H : Calling W P cl K (Q none)) (hm : ∀ s, Minds W P (.call cl K.sig s)) : Weft W m b ds P (.call cl) Q := fun A hf => by
  refine .call (B := under W b ds (Q none)) (O := []) (K := K) (kept _) (kept _) hK (outs_at hf) fun _ => ⟨fun L pt ⟨as, l, hL, ho, hp⟩ => ?_, fun s => let ⟨Rs, h⟩ := hm s; ⟨Rs, fun _ pt ⟨as, l, _, ho, hp⟩ => h as l pt ho hp⟩⟩
  obtain ⟨t, h₁, h₂, h₃, lam, h₄, h₅, h₆, h₇⟩ := H as l pt ho hp
  refine ⟨t, h₁, h₂, h₃, lam, h₄, fun h s hp' hd h' hm' => ?_, fun h hh => absurd hh (h₆ h), fun i h st' k₁ k₂ k₃ k₄ => ⟨as, l ++ h, hL.extend, h₇ i h st' k₁ k₂ k₃ k₄⟩⟩
  rw [hL.extend.entered hm']; exact h₅ h s hp' hd

/-! ### The scopes and the deferred actions (B2.2.1–2; B2.7; B2.8.1) -/

/-- The registration of an action (B2.7.1): its values are captured, and it goes to the nearest scope. -/
theorem Weft.register {d : ScopeDecl} {a : ActDecl} (hd : d.region = false) (H : ∀ as l pt, W.owed l → P.holds as l pt → ∃ a₀ as' vs, as = a₀ :: as' ∧ capture pt.env a.prep = some vs ∧ (Q none).holds ((⟨a, vs, p⟩ :: a₀) :: as') l pt) :
    Weft W m b (.opened d :: ds) P (.register a p) Q := fun A hf =>
  .register (B := under W b (.opened d :: ds) (Q none)) (O := []) (kept _) (kept _) (outs_at hf) fun _ L pt ⟨as, l, hL, ho, hp⟩ => by
    obtain ⟨a₀, as', vs, rfl, hv, hq⟩ := H as l pt ho hp
    obtain ⟨i, a₁, as₁, L', e₀, rfl, hL⟩ := hL
    cases e₀
    refine ⟨vs, _, hv, ?_, _, l, ⟨i, _, _, L', rfl, rfl, hL⟩, ho, hq⟩
    show (if d.region then _ else some _) = _
    rw [hd]; rfl

/-- The static part of what is to do, for the static actions `σ`. -/
def Do.still (σ : List (Action Θ Empty)) (t : Do) : Todo Θ Empty := (t.on σ).static

/-- What a closing of the scope `d` by `w` has to do for its registered actions, from the rank `n` on (B2.8.1; B5.6.1–2). -/
def tasksFrom (d : ScopeDecl) (w : Option Way) : Nat → List ActDecl → List Do
  | _, [] => []
  | n, a :: l => (if a.selected (reasonOf w) then [.act n] else []) ++ (d.endsAt w (.after a.site)).map .fin ++ tasksFrom d w (n + 1) l

def tasksOf (d : ScopeDecl) (w : Option Way) (l : List ActDecl) : List Do := (d.endsAt w .start).map .fin ++ tasksFrom d w 0 l ++ (d.endsAt w .last).map .fin

theorem tasks_on {d : ScopeDecl} {w : Option Way} {i : Nat} {a : List (Action Θ Empty)} : (⟨i, d, none, [], a⟩ : Activation Θ Empty).agenda w = (tasksOf d w (a.map (·.decl))).map (Do.on a) := by
  have fins : ∀ l : List EndOp, (l.map Do.fin).map (Do.on a) = l.map (Todo.fin (Θ := Θ) (X := Empty)) := fun l => by rw [List.map_map]; rfl
  have key : ∀ (l pre : List (Action Θ Empty)), a = pre ++ l → (tasksFrom d w pre.length (l.map (·.decl))).map (Do.on a) = l.flatMap fun x => (if x.decl.selected (reasonOf w) then [Todo.act x] else []) ++ (d.endsAt w (.after x.decl.site)).map .fin := fun l => by
    induction l with
    | nil => exact fun _ _ => rfl
    | cons x l ih =>
      intro pre e
      have := ih (pre ++ [x]) (by rw [e]; simp)
      rw [List.length_append, List.length_singleton] at this
      rw [List.map_cons, tasksFrom, List.map_append, List.map_append, fins, List.flatMap_cons, this]
      congr 2
      split
      · show [Todo.act (a.getD pre.length noAction)] = _
        rw [e]; simp [List.getD_eq_getElem?_getD]
      · rfl
  show ScopeDecl.toClose d false a w = _
  unfold ScopeDecl.toClose tasksOf
  rw [List.map_append, List.map_append, fins, fins, show List.map (Do.on a) (tasksFrom d w 0 _) = _ from key a [] rfl]
  simp

/-- The registered actions of the closing activation have the static parts `σ`. -/
def Guise.Fixed (P : Guise W) (σ : List (Action Θ Empty)) : Prop := ∀ as l pt, P.holds as l pt → pt.pay = none ∧ ∃ a as', as = a :: as' ∧ a.map Action.static = σ

theorem Do.on_static {a σ : List (Action Θ Empty)} (h : a.map Action.static = σ) (t : Do) : (t.on a).static = t.still σ := by
  cases t with
  | fin => rfl
  | act k =>
    subst h
    show Todo.act (a.getD k noAction).static = Todo.act ((a.map Action.static).getD k noAction).static
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases a[k]? <;> rfl

variable (W m b) in
/-- **The judgment derives the rest `T` of a closing of `d` by `w`** from the fact `P`, with the fact `Q` after it (B2.8.1, steps 3 to 5), for registered actions whose static parts are `σ`. -/
def Closes (ds : List Shelf) (w : Option Way) (d : ScopeDecl) (σ : List (Action Θ Empty)) (T : List Do) (P Q : Guise W) : Prop :=
  ∀ Out : Outs (weaving W), Out w = some (under W b ds Q) → Derives (weaving W) (Ext.empty Θ) m W.ctx (under W b (.shut d T :: ds) P) (.close w d (T.map (Do.still σ))) Out []

variable {w : Option Way} {d : ScopeDecl} {σ : List (Action Θ Empty)} {T : List Do} {S : Guise W}

/-- The end of a closing: the names of the scope are gone. -/
theorem Closes.nil (h : ∀ a as l pt, W.owed l → P.holds (a :: as) l pt → S.holds as l ⟨unbind pt.env d.names, pt.pay, pt.st⟩) : Closes W m b ds w d σ [] P S := fun Out hO =>
  .done (M := under W b (.shut d [] :: ds) (.never W)) (B := under W b ds S) (O := []) (kept _) (kept _) (kept _) hO
    (fun _ => ⟨⟨[], fun L A' pt u _ hu ⟨_, _, ⟨_, _, _, _, _, e, _⟩, _⟩ => by cases e; cases hu⟩, fun L A' pt u _ hu ⟨_, _, ⟨_, _, _, _, _, e, _⟩, _⟩ => by cases e; cases hu⟩)
    (fun L A' pt _ _ ⟨as, l, ⟨i, a, as', L', e₀, e, hL⟩, ho, hp⟩ => by cases e; subst e₀; exact ⟨as', l, hL, ho, h a as' l pt ho hp⟩) fun _ _ _ _ _ ⟨_, _, _, _, h⟩ => h.elim

/-- An end of rights of a closing (B2.8.1, step 3). -/
theorem Closes.fin {e : EndOp} (H : Poses W m P (.fin e) none R) (hm : Minds W P (.head (.fin e))) (h : Closes W m b ds w d σ T R S) : Closes W m b ds w d σ (.fin e :: T) P S := fun Out hO =>
  .fin (B := under W b (.shut d T :: ds) R) (O := []) (o := []) (kept _) (fun _ => ⟨let ⟨Rs, h⟩ := hm; ⟨Rs, fun _ pt ⟨as, l, _, ho, hp⟩ => h as l pt ho hp⟩, fun L A' t pt _ _ ⟨as, l, ⟨i, a, as', L', e₀, e', hL⟩, ho, hp⟩ => by
    cases e'
    subst e₀
    obtain ⟨r, h₁, h₂, -, h₃⟩ := H _ l pt ho hp
    obtain ⟨r', h₁, e⟩ := Option.map_eq_some_iff.1 h₁
    cases e
    exact ⟨r, h₁, h₂, fun o w' st' ha hs => let ⟨_, k₂, k₃⟩ := h₃ o w' st' ha hs; ⟨_, _, ⟨i, a, as', _, rfl, rfl, hL.extend⟩, k₂, k₃⟩⟩⟩) (h Out hO)

/-- A deferred action of a closing (B2.7.3; B5.6.2): its values are bound, its body runs in its region, on the edge that closes, and no transfer leaves it; then the closing goes on. -/
theorem Closes.act {k : Nat} {P₁ : Guise W} (hfix : P.Fixed σ) (h₁ : ∀ a as l pt, W.owed l → P.holds (a :: as) l pt → P₁.holds (a :: as) l ⟨install pt.env (a.getD k noAction).vals, none, pt.st⟩)
    (hf : Frag W (·.isNone) (.scope (σ.getD k noAction).decl.region ((σ.getD k noAction).body.atEdge w))) (h₂ : Weft W m b (.shut d T :: ds) P₁ (.scope (σ.getD k noAction).decl.region ((σ.getD k noAction).body.atEdge w)) Q) (h₀ : ∀ as l pt, (Q none).holds as l pt → pt.pay = none)
    (h : Closes W m b ds w d σ T (Q none) S) : Closes W m b ds w d σ (.act k :: T) P S := fun Out hO => by
  refine .act (B := under W b (.shut d T :: ds) P₁) (O₁ := outs W b (.shut d T :: ds) (·.isNone) Q) (G := under W b (.shut d T :: ds) (Q none)) (o₁ := []) (o₂ := []) (kept _) ?_ (h₂ _ hf) (fun _ => rfl) (fun F hF => ?_) fun _ _ => h Out hO
  · rintro L A' a' t pt - - - ⟨as, l, ⟨i, a, as', L', e₀, e, hL⟩, ho, hp⟩
    cases e
    subst e₀
    exact ⟨_, l, ⟨i, a, as', _, rfl, by rw [(hfix _ l pt hp).1], hL⟩, ho, h₁ a as' l pt ho hp⟩
  · obtain ⟨-, rfl⟩ := outs_some hF
    rintro L A' v t pt - - ⟨as, l, ⟨i, a, as', L', e₀, e, hL⟩, ho, hp⟩
    cases e
    have := h₀ _ l pt hp
    obtain ⟨env, pay, st⟩ := pt
    cases (show pay = none from this)
    exact ⟨as, l, ⟨i, a, as', _, e₀, rfl, hL⟩, ho, hp⟩

theorem Closes.mono {S' : Guise W} (h : Closes W m b ds w d σ T P S) (hs : ∀ as l pt, W.owed l → S.holds as l pt → S'.holds as l pt) : Closes W m b ds w d σ T P S' := fun Out hO =>
  .conseq (.refl _) (h (fun w' => if w' = w then some (under W b ds S) else none) (ite_eq_left rfl)) (fun w' B hB => by
    dsimp only at hB
    split at hB
    · rename_i e; cases hB; subst e; exact ⟨_, hO, under_mono hs⟩
    · cases hB) fun _ h => h

/-- **A scope without automatic unit** (B2.2.1–2; B2.8.1): its body, then, at each exit that is reached, the closing for the actions that are registered there: they are the same ones for each point of this exit. -/
theorem Weft.scope {R : Option Way → Guise W} (σ : Option Way → List (Action Θ Empty)) (h₁ : ∀ as l pt, W.owed l → P.holds as l pt → S.holds ([] :: as) l pt) (h : Weft W m b (.opened d :: ds) S p R)
    (hfix : ∀ w, (R w).Fixed (σ w)) (H : ∀ w, (∃ as l pt, (R w).holds as l pt) → Closes W m b ds w d (σ w) (tasksOf d w ((σ w).map (·.decl))) (R w) (Q w)) : Weft W m b ds P (.scope d p) Q := fun A hf => by
  have decls : ∀ {a σ : List (Action Θ Empty)}, a.map Action.static = σ → a.map (·.decl) = σ.map (·.decl) := fun e => by subst e; rw [List.map_map]; rfl
  refine .scope (B := under W b (.opened d :: ds) S) (O := []) (o₁ := []) (o₂ := []) (G := fun w _ => under W b (.shut d (tasksOf d w ((σ w).map (·.decl))) :: ds) (R w)) (kept _) (fun _ => ⟨fun u hu => (by rw [hf.1] at hu; cases hu), fun L pt ⟨as, l, hL, ho, hp⟩ => ?_⟩) (h A hf.2) (fun w F hF => ?_) fun w F T hF hT => ?_
  · rw [hf.1]; exact fun i => ⟨_, l, ⟨i, [], as, L, rfl, rfl, hL⟩, ho, h₁ as l pt ho hp⟩
  · obtain ⟨-, rfl⟩ := outs_some hF
    rintro L A' pt - ⟨as, l, ⟨i, a, as', L', e₀, e, hL⟩, ho, hp⟩
    cases e
    subst e₀
    obtain ⟨-, _, _, e, hσ⟩ := hfix w _ l pt hp
    cases e
    exact ⟨_, l, ⟨i, a, as', L, rfl, by rw [tasks_on, decls hσ], hL⟩, ho, hp⟩
  · obtain ⟨hA, rfl⟩ := outs_some hF
    obtain ⟨L, A', pt, -, ⟨as, l, ⟨i, a, as', L', e₀, e, hL⟩, ho, hp⟩, rfl⟩ := hT
    cases e
    subst e₀
    obtain ⟨-, _, _, e, hσ⟩ := hfix w _ l pt hp
    cases e
    rw [tasks_on, decls hσ, List.map_map, show (Todo.static ∘ Do.on a) = Do.still (σ w) from funext fun t => Do.on_static hσ t]
    exact H w ⟨_, l, pt, hp⟩ _ (outs_at hA)

end

end Ern.Corpus.ControlFlow.Woven
