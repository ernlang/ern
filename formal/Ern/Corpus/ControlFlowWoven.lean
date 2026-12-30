import Ern.Corpus.ControlFlowErrand

/-!
# Control flow corpus: derivations under interference, with several ways (test module)

A tool for the code of a context that has neighbours: `Weft` says that the judgment derives a plan from a fact, with a fact for each exit of the plan (`JudgeFor`, B1.7). Each fact goes through every step that the interference allows (B7.1): it is a part of the data.

* `Weave`, `weaving`: the context, what it owes at each prefix, the contracts of the tasks, the created contexts and the interference;
* `Sure`: a fact on the history and the point, with its stability;
* `Weft.op`, `Weft.launch`, `Weft.seq`, `Weft.cond`, `Weft.loop`, `Weft.block`, `Weft.exit`: the forms of a plan.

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

/-- A fact on the history and the point that the interference keeps. -/
structure Sure (W : Weave Θ) where
  holds : At Θ
  steady : ∀ l pt s', holds l pt → W.rely W.ctx pt.st s' → holds l { pt with st := s' }

/-- The empty fact. -/
def Sure.never (W : Weave Θ) : Sure W := ⟨fun _ _ => False, fun _ _ _ h _ => h.elim⟩

/-- One of two facts. -/
def Sure.or {W : Weave Θ} (P Q : Sure W) : Sure W := ⟨fun l pt => P.holds l pt ∨ Q.holds l pt, fun l pt s' h hr => h.imp (P.steady l pt s' · hr) (Q.steady l pt s' · hr)⟩

/-- The fact `P` under the scopes `ds`, on the operations of the context (`b`), or on none. -/
def under (W : Weave Θ) (b : Bool) (ds : List Opened) (P : Sure W) : (weaving W).Fact :=
  ⟨fun L pt => ∃ h, Above b ds h L ∧ W.owed h ∧ P.holds h pt, fun _ _ ⟨_, hL, ho, _⟩ _ hm => by rw [hL.entered hm]; exact ho, fun _ _ s' ⟨h, hL, ho, hp⟩ hr => ⟨h, hL, ho, P.steady _ _ s' hp hr⟩⟩

/-- The plan is one of those of this tool, with its exits among `A`. -/
def Frag (W : Weave Θ) : (Option Way → Bool) → Plan Θ Empty → Prop
  | A, .skip => A none = true
  | A, .op h _ p q => A none = true ∧ p = .skip ∧ q = .skip ∧ ∀ z args, h ≠ .ext z args
  | A, .seq p q => Frag W (fun | none => true | some w => A (some w)) p ∧ Frag W A q
  | A, .cond _ p q => Frag W A p ∧ Frag W A q
  | A, .loop p => Frag W (fun | none => true | some w => A (some w)) p
  | A, .block ℓ _ p => A none = true ∧ Frag W (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w o => o = none ∧ A (some w) = true
  | A, .edge _ _ q => Frag W A q
  | A, .launch cl _ => A none = true ∧ ∃ f K, cl.fn = .code f ∧ W.tasks f = some K
  | _, _ => False

/-- The exits of a plan, each one with its fact. -/
def outs (W : Weave Θ) (b : Bool) (ds : List Opened) (A : Option Way → Bool) (Q : Option Way → Sure W) : Outs (weaving W) := fun w => if A w then some (under W b ds (Q w)) else none

section
variable {W : Weave Θ} {m : Mach} {b : Bool} {ds : List Opened}

theorem outs_some {A : Option Way → Bool} {Q : Option Way → Sure W} {w : Option Way} {B : (weaving W).Fact} (h : outs W b ds A Q w = some B) : A w = true ∧ B = under W b ds (Q w) := by
  unfold outs at h; split at h
  · rename_i hA; exact ⟨hA, (Option.some.inj h).symm⟩
  · cases h

theorem outs_at {A : Option Way → Bool} {Q : Option Way → Sure W} {w : Option Way} (h : A w = true) : outs W b ds A Q w = some (under W b ds (Q w)) := ite_eq_left h

theorem kept (B : (weaving W).Fact) : Kept (weaving W) W.ctx B := fun L pt st' h hr => B.2.2 L pt st' h hr

theorem under_mono {P Q : Sure W} (h : ∀ l pt, W.owed l → P.holds l pt → Q.holds l pt) : Implies (weaving W) W.ctx (under W b ds P) (under W b ds Q) := fun _ _ ⟨l, hL, ho, hp⟩ => ⟨l, hL, ho, h l _ ho hp⟩

variable (W m b) in
/-- **The judgment derives the plan `p` from the fact `P`, under the scopes `ds`, with the fact `Q w` at each exit `w`.** -/
def Weft (ds : List Opened) (P : Sure W) (p : Plan Θ Empty) (Q : Option Way → Sure W) : Prop :=
  ∀ A, Frag W A p → Derives (weaving W) (Ext.empty Θ) m W.ctx (under W b ds P) (.run p) (outs W b ds A Q) []

variable {P R : Sure W} {Q Q' : Option Way → Sure W} {p q : Plan Θ Empty}

theorem Weft.mono {P' : Sure W} (h : Weft W m b ds P p Q) (hp : ∀ l pt, W.owed l → P'.holds l pt → P.holds l pt) (hq : ∀ w l pt, W.owed l → (Q w).holds l pt → (Q' w).holds l pt) : Weft W m b ds P' p Q' := fun A hf =>
  .conseq (under_mono hp) (h A hf) (fun w B hB => by obtain ⟨hA, rfl⟩ := outs_some hB; exact ⟨_, outs_at hA, under_mono (hq w)⟩) fun _ h => h

theorem Weft.skip (h : ∀ l pt, P.holds l pt → (Q none).holds l pt) : Weft W m b ds P .skip Q := fun _ hf =>
  .conseq (under_mono (Q := Q none) fun l pt _ => h l pt) (.skip (kept _) (outs_at hf)) (.refl _) fun _ h => h

/-- What an operation needs: its request is formed, legal and covered, and each success gives the fact `Q`, with what the prefix owes. -/
def Asks (W : Weave Θ) (m : Mach) (P : Sure W) (h : Head Θ Empty) (x : Option Nat) (Q : Sure W) : Prop :=
  ∀ l pt, W.owed l → P.holds l pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal W.ctx d pt.st ∧ Covered Θ pt.st.S d ∧
    ∀ o w st', Adm m d pt.st o → Succ W.ctx d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of W.ctx d o pt.st st']) ∧ Q.holds (l ++ [Rec.of W.ctx d o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩

/-- What is asked respects the reserved authorities, with routes that are fixed for the whole fact (B4.6.2). -/
def Minds (W : Weave Θ) (P : Sure W) (k : Ask Θ Empty) : Prop := ∃ Rs, ∀ l pt, P.holds l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view W.ctx) pt.env k Rs

theorem Weft.op {h : Head Θ Empty} {x : Option Nat} (H : Asks W m P h x (Q none)) (hm : Minds W P (.head h)) : Weft W m b ds P (.op h x .skip .skip) Q := fun A hf => by
  refine .core (O := []) (O' := []) (post := fun | .normal => some (under W b ds (Q none)) | .casFailure => none) (kept _) (fun _ => ⟨?_, ?_, let ⟨Rs, h⟩ := hm; ⟨Rs, fun _ pt ⟨l, _, _, hp⟩ => h l pt hp⟩⟩) (fun B hB => by cases hB; exact ⟨kept _, outs_at hf.1⟩) nofun
  · rintro L pt ⟨l, hL, ho, hp⟩
    obtain ⟨d, h₁, h₂, -, h₃⟩ := H l pt ho hp
    refine ⟨d, h₁, h₂, fun o w st' hd hs => ?_⟩
    obtain ⟨h₄, h₅, h₆⟩ := h₃ o w st' hd hs
    exact ⟨under W b ds (Q none), by rw [h₄], _, hL.extend, h₅, h₆⟩
  · rintro env st ⟨L, pay, l, -, ho, hp⟩ r hr o w st' - -
    obtain ⟨d, h₁, -, h₃, -⟩ := H l ⟨env, pay, st⟩ ho hp
    cases h₁.symm.trans hr; exact h₃

theorem Weft.seq {R : Option Way → Sure W} (h₁ : Weft W m b ds P p R) (h₂ : Weft W m b ds (R none) q Q) (h₃ : ∀ w l pt, W.owed l → (R (some w)).holds l pt → (Q (some w)).holds l pt) : Weft W m b ds P (.seq p q) Q := fun A hf =>
  .seq (o₁ := []) (o₂ := []) (kept _) (h₁ _ hf.1) (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact h₂ A hf.2)
    fun w B hB => by obtain ⟨h, rfl⟩ := outs_some hB; exact ⟨_, outs_at h, under_mono (h₃ w)⟩

/-- The two sides of a condition: the fact `P` is split, or both are derived from the same one. -/
theorem Weft.cond {t : Opd} {S : Bool → Sure W} (ht : ∀ l pt, W.owed l → P.holds l pt → ∃ i, testOf pt.env t = some i ∧ (S i).holds l pt) (h₁ : Weft W m b ds (S true) p Q) (h₂ : Weft W m b ds (S false) q Q) : Weft W m b ds P (.cond t p q) Q := fun A hf =>
  .cond (O := []) (o₁ := []) (o₂ := []) (side := fun i => some (under W b ds (S i))) (kept _) (fun _ L pt ⟨l, hL, ho, hp⟩ => by obtain ⟨i, g₁, g₂⟩ := ht l pt ho hp; exact ⟨i, _, g₁, rfl, l, hL, ho, g₂⟩)
    (fun B hB => by cases hB; exact h₁ A hf.1) fun B hB => by cases hB; exact h₂ A hf.2

/-- A repetition, with the invariant `P`: it ends by a transfer only (B1.7). -/
theorem Weft.loop {R : Option Way → Sure W} (h : Weft W m b ds P p R) (h₁ : ∀ l pt, W.owed l → (R none).holds l pt → P.holds l pt) (h₂ : ∀ w l pt, W.owed l → (R (some w)).holds l pt → (Q (some w)).holds l pt) : Weft W m b ds P (.loop p) Q := fun A hf =>
  .loop (o := []) (kept _) (h _ hf) (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact under_mono h₁) fun w B hB => by obtain ⟨h, rfl⟩ := outs_some hB; exact ⟨_, outs_at h, under_mono (h₂ w)⟩

/-- A block: the transfers to its label carry no payload, and join its normal end. -/
theorem Weft.block {ℓ : Nat} {R : Option Way → Sure W} (h : Weft W m b ds P p R) (h₀ : ∀ w l pt, (R w).holds l pt → pt.pay = none) (h₁ : ∀ l pt, W.owed l → (R none).holds l pt → (Q none).holds l pt)
    (h₂ : ∀ w l pt, W.owed l → (R (some w)).holds l pt → if w.target = ℓ then (Q none).holds l pt else (Q (some w)).holds l pt) : Weft W m b ds P (.block ℓ none p) Q := fun A hf =>
  .block (o := []) (kept _) (h _ hf.2) (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact ⟨_, outs_at hf.1, kept _, under_mono h₁⟩)
    (fun w B hw hB => by
      obtain ⟨-, rfl⟩ := outs_some hB
      refine ⟨_, outs_at hf.1, kept _, fun L pt ⟨l, hL, ho, hp⟩ => ⟨l, hL, ho, ?_⟩⟩
      have := h₂ w l pt ho hp
      rw [ite_eq_left hw] at this
      have hz := h₀ _ l pt hp
      obtain ⟨env, pay, st⟩ := pt
      cases (show pay = none from hz); exact this)
    fun w B hw hB => by
      obtain ⟨h, rfl⟩ := outs_some hB
      exact ⟨_, outs_at ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw)), under_mono fun l pt ho hp => by have := h₂ w l pt ho hp; rwa [ite_eq_right hw] at this⟩

theorem Weft.exit {w : Way} (h : ∀ l pt, W.owed l → P.holds l pt → pt.pay = none ∧ (Q (some w)).holds l pt) : Weft W m b ds P (.exit w none) Q := fun A hf =>
  .exit (B := under W b ds (Q (some w))) (kept _) (kept _) (outs_at hf.2) fun L pt ⟨l, hL, ho, hp⟩ => ⟨none, nofun, fun _ => rfl, l, hL, ho, by
    obtain ⟨h₁, h₂⟩ := h l pt ho hp
    obtain ⟨env, pay, st⟩ := pt
    cases (show pay = none from h₁); exact h₂⟩

theorem Weft.edge {v : Option Way} (h : Weft W m b ds P q Q) : Weft W m b ds P (.edge v p q) Q := fun A hf => .edge (kept _) (h A hf)

/-- What a launch needs (`LaunchOK`): the operands, the precondition of the task, the legality for every private frame, and the fact of the continuation, with what the prefix owes. -/
def Sending (W : Weave Θ) (m : Mach) (P : Sure W) (cl : Call) (x : Option Nat) (Q : Sure W) : Prop := ∃ f K, cl.fn = .code f ∧ W.tasks f = some K ∧ ∀ l pt, W.owed l → P.holds l pt → ∃ t, cl.bound pt.env = some t ∧ W.assoc f W.ctx t pt.st ∧ t.Boards K.pact.sig ∧
  K.pact.pre (K.param W.ctx t pt.st) W.ctx t pt.st ∧ ∀ F : Func Θ Empty, F.sig = K.pact.sig → F.Formed → Legal W.ctx (F.departs t) pt.st ∧ ∀ o w st', Adm m (F.departs t) pt.st o → Succ W.ctx (F.departs t) pt.st o w st' →
    W.cast pt.st.S.C.length = some ⟨f, W.ctx, t, pt.st⟩ → W.owed (l ++ [Rec.of W.ctx (F.departs t) o pt.st st']) ∧ Q.holds (l ++ [Rec.of W.ctx (F.departs t) o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩

theorem Weft.launch {cl : Call} {x : Option Nat} (H : Sending W m P cl x (Q none)) (hm : ∀ f K, cl.fn = .code f → W.tasks f = some K → ∀ F : Func Θ Empty, F.sig = K.pact.sig → Minds W P (.launch cl F)) : Weft W m b ds P (.launch cl x) Q := fun A hf => by
  obtain ⟨f, K, hcl, hK, H⟩ := H
  refine .launch (B := under W b ds (Q none)) (O := []) (K := K) (kept _) (kept _) (by rw [hcl]; exact hK) (outs_at hf.1) fun _ => ⟨fun L pt ⟨l, hL, ho, hp⟩ => ?_, fun F hF => let ⟨Rs, h⟩ := hm f K hcl hK F hF; ⟨Rs, fun _ pt ⟨l, _, _, hp⟩ => h l pt hp⟩⟩
  obtain ⟨t, h₁, h₂, h₃, h₄, h₅⟩ := H l pt ho hp
  refine ⟨t, f, h₁, by rw [hcl]; rfl, hK, h₂, h₃, h₄, fun F hs hF => ?_⟩
  obtain ⟨g₁, g₂⟩ := h₅ F hs hF
  exact ⟨g₁, fun o w st' hd hs' hc => ⟨_, hL.extend, g₂ o w st' hd hs' hc⟩⟩

end

end Ern.Corpus.ControlFlow.Woven
