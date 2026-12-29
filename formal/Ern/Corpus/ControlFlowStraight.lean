import Ern.Corpus.ControlFlowPoints

/-!
# Control flow corpus: derivations along one path (test module)

A tool for the functions whose path is known in each case of their contract: `Tri` says that the judgment derives a plan from a fact, with one exit that has a fact. The other exits and the alternatives that are not taken have the empty fact. A fact reads the history of the operations and the point.

* `owing`: the domain, with what each prefix owes (`Pact.during`) and the discipline of the result authority;
* `Tri.op`, `Tri.seq`, `Tri.cond`, `Tri.block`, `Tri.exit`, `Tri.call`, `Tri.scope`, `Tri.unit`: the forms of a plan;
* `implements_of_path`: a function whose code has such a derivation at each state that its O6 gives implements the use of its contract, its prefixes included.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Straight

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

variable {Θ : Contracts}

/-- What an activation owes at each point: `owed` on the operations that it has done, and the discipline of the authority of its result. -/
structure Owing (Θ : Contracts) where
  pacts : Nat → Option (Pact Θ Empty)
  assoc : Nat → Nat → Entering → Shared → Prop := fun _ _ _ _ => True
  owed : Past Θ Empty → Prop := fun _ => True
  dest : Option Nat := none

/-- What each prefix owes, on its layers. -/
def Owing.Due (W : Owing Θ) (L : List (Layer Θ Empty)) : Prop := ∀ h, .entered h ∈ L → W.owed h

/-- The domain of these facts: predicates on the layers and the point that give what the prefix owes. -/
abbrev owing (W : Owing Θ) : Dom Θ Empty where
  Fact := { A : Fact Θ // ∀ L pt, A L pt → W.Due L }
  γ A _ L pt := A.1 L pt
  rely _ s s' := s' = s
  Ob := Unit
  Holds _ := True
  Duty _ _ _ _ _ := True
  pacts := W.pacts
  assoc := W.assoc
  due := W.Due
  stops _ _ := False
  guard k Rs c pt := ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env k Rs

/-- A fact on the history and the point. -/
abbrev At (Θ : Contracts) := Past Θ Empty → Point → Prop

/-- An open scope, with its unit if it has one. -/
abbrev Opened := ScopeDecl × Option UnitRef

/-- The layers of the open scopes `ds`, above the invocation (`b`), or above none, with the history `h`. -/
def Above (b : Bool) : List Opened → Past Θ Empty → List (Layer Θ Empty) → Prop
  | [], h, L => L = if b then [.entered h] else []
  | d :: ds, h, L => ∃ i L', L = .opened ⟨i, d.1, d.2, [], []⟩ :: L' ∧ Above b ds h L'

theorem Above.extend {b : Bool} {r : Past Θ Empty} : ∀ {ds : List Opened} {h : Past Θ Empty} {L : List (Layer Θ Empty)}, Above b ds h L → Above b ds (h ++ r) (extend r L)
  | [], h, L, e => by cases b <;> (cases e; rfl)
  | d :: ds, h, L, ⟨i, L', e, hL⟩ => by subst e; exact ⟨i, _, rfl, hL.extend⟩

theorem Above.entered {b : Bool} : ∀ {ds : List Opened} {h h' : Past Θ Empty} {L : List (Layer Θ Empty)}, Above b ds h L → .entered h' ∈ L → h' = h
  | [], h, h', L, e, hm => by
    cases b
    · cases e; cases hm
    · cases e; cases List.mem_singleton.1 hm; rfl
  | d :: ds, h, h', L, ⟨i, L', e, hL⟩, hm => by subst e; exact hL.entered ((List.mem_cons.1 hm).resolve_left nofun)

/-- The fact `P` under the scopes `ds`. -/
def under (W : Owing Θ) (b : Bool) (ds : List Opened) (P : At Θ) : (owing W).Fact := ⟨fun L pt => ∃ h, Above b ds h L ∧ W.owed h ∧ P h pt, fun _ _ ⟨_, hL, ho, _⟩ _ hm => by rw [hL.entered hm]; exact ho⟩

/-- The call presents a contract: the function that it names has one, or it presents a signature. -/
def known (W : Owing Θ) : Callee → Prop
  | .code f => ∃ K, W.pacts f = some K
  | .held _ _ => True

/-- The plan is one of those of this tool, with its exits among `A`: no repetition, no failure to handle, no deferred action and no payload. -/
def Frag (W : Owing Θ) : (Option Way → Bool) → Plan Θ Empty → Prop
  | A, .skip => A none = true
  | A, .op _ _ p q => A none = true ∧ p = .skip ∧ q = .skip
  | A, .seq p q => Frag W (fun | none => true | some w => A (some w)) p ∧ Frag W A q
  | A, .cond _ p q => Frag W A p ∧ Frag W A q
  | A, .block ℓ _ p => A none = true ∧ Frag W (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w o => o = none ∧ A (some w) = true
  | A, .edge _ _ q => Frag W A q
  | A, .scope _ p => Frag W A p
  | A, .call cl => A none = true ∧ known W cl.fn
  | _, _ => False

section
variable {W : Owing Θ} {m : Mach} {c : Nat} {b : Bool} {ds : List Opened}

theorem kept (B : (owing W).Fact) : Kept (owing W) c B := fun _ _ st' h hr => by
  have hr : st' = _ := hr
  subst hr; exact h

private abbrev never : (owing W).Fact := ⟨fun _ _ => False, fun _ _ h => h.elim⟩

/-- The exits of a plan of which one is taken, `w`, with the fact `Q`. -/
def out (A : Option Way → Bool) (w : Option Way) (Q : (owing W).Fact) : Outs (owing W) := fun w' => if A w' then some (if w' = w then Q else never) else none

theorem out_some {A : Option Way → Bool} {w w' : Option Way} {Q B : (owing W).Fact} (h : out (W := W) A w Q w' = some B) : A w' = true ∧ B = if w' = w then Q else never := by
  unfold out at h; split at h
  · rename_i hA; exact ⟨hA, (Option.some.inj h).symm⟩
  · cases h

theorem out_of {A : Option Way → Bool} {w w' : Option Way} {Q : (owing W).Fact} (h : A w' = true) : out (W := W) A w Q w' = some (if w' = w then Q else never) := ite_eq_left h
theorem out_at {A : Option Way → Bool} {w : Option Way} {Q : (owing W).Fact} (h : A w = true) : out (W := W) A w Q w = some Q := by rw [out_of h, ite_eq_left rfl]

private theorem other {a b : Option Way} {F B : (owing W).Fact} (h : a ≠ b) : Implies (owing W) c (if a = b then F else never) B := fun L pt hp => by
  have hp : (if a = b then F else never).1 L pt := hp
  rw [ite_eq_right h] at hp; exact hp.elim

/-- The exits when none is taken. -/
private def none' (A : Option Way → Bool) : Outs (owing W) := fun w => if A w then some never else none

private theorem none_some {A : Option Way → Bool} {w : Option Way} {B : (owing W).Fact} (h : none' (W := W) A w = some B) : A w = true ∧ B = never := by
  unfold none' at h; split at h
  · rename_i hA; exact ⟨hA, (Option.some.inj h).symm⟩
  · cases h
private theorem none_of {A : Option Way → Bool} {w : Option Way} (h : A w = true) : none' (W := W) A w = some never := ite_eq_left h

private theorem known_presented {fn : Callee} (h : known W fn) : ∃ K, Presented (owing W) fn K := by
  cases fn with
  | code f => exact h
  | held d s => exact ⟨⟨s, Unit, fun _ _ _ _ => False, fun _ _ _ _ _ => False, fun _ _ _ _ _ _ => False, fun _ _ _ _ _ _ _ => False, {}, fun _ _ _ _ _ _ _ => False⟩, rfl⟩

private theorem never_run : ∀ (p : Plan Θ Empty) (A : Option Way → Bool), Frag W A p → Derives (owing W) (Ext.empty Θ) m c never (.run p) (none' A) []
  | .skip, A, h => .skip (kept _) (none_of h)
  | .op h x p q, A, hf => by
    obtain ⟨h₁, rfl, rfl⟩ := hf
    exact .core (O := []) (O' := []) (post := fun _ => none) (kept _) (fun _ => ⟨fun _ _ h => h.elim, fun _ _ h => (let ⟨_, _, h⟩ := h; h.elim), [], fun _ _ h => h.elim⟩) nofun nofun
  | .seq p q, A, hf => .seq (o₁ := []) (o₂ := []) (kept _) (never_run p _ hf.1) (fun B hB => by obtain ⟨-, rfl⟩ := none_some hB; exact never_run q A hf.2)
      fun w B hB => by obtain ⟨h, rfl⟩ := none_some hB; exact ⟨_, none_of h, .refl _⟩
  | .cond t p q, A, hf => .cond (O := []) (o₁ := []) (o₂ := []) (side := fun _ => some never) (kept _) (fun _ _ _ h => h.elim) (fun B hB => by cases hB; exact never_run p A hf.1) fun B hB => by cases hB; exact never_run q A hf.2
  | .block ℓ x p, A, hf => .block (o := []) (kept _) (never_run p _ hf.2) (fun B hB => by obtain ⟨-, rfl⟩ := none_some hB; exact ⟨_, none_of hf.1, kept _, .refl _⟩)
      (fun w B _ hB => by obtain ⟨-, rfl⟩ := none_some hB; exact ⟨_, none_of hf.1, kept _, fun _ _ h => h.elim⟩)
      fun w B hw hB => by
        obtain ⟨h, rfl⟩ := none_some hB
        exact ⟨_, none_of ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw)), .refl _⟩
  | .exit w o, A, hf => .exit (B := never) (kept _) (kept _) (none_of hf.2) fun _ _ h => h.elim
  | .call cl, A, hf => by
    obtain ⟨K, hK⟩ := known_presented hf.2
    exact .call (B := never) (O := []) (K := K) (kept _) (kept _) hK (none_of hf.1) fun _ => ⟨fun _ _ h => h.elim, fun _ => ⟨[], fun _ _ h => h.elim⟩⟩
  | .edge _ _ q, A, hf => .edge (kept _) (never_run q A hf)
  | .scope d p, A, hf => .scope (B := never) (O := []) (o₁ := []) (o₂ := []) (G := fun _ _ => never) (kept _) (fun _ => ⟨fun _ _ => ⟨[], fun _ _ h => h.elim⟩, fun _ _ h => h.elim⟩)
      (never_run p A hf) (fun w F hF => by obtain ⟨-, rfl⟩ := none_some hF; exact fun _ _ _ _ h => h.elim)
      fun w F T hF hT => by obtain ⟨-, rfl⟩ := none_some hF; obtain ⟨_, _, _, _, h, _⟩ := hT; exact h.elim

variable (W m c b) in
/-- **The judgment derives the plan `p` from the fact `P`, under the scopes `ds`, with the exit `w` and the fact `Q` there.** -/
def Tri (ds : List Opened) (P : At Θ) (p : Plan Θ Empty) (w : Option Way) (Q : At Θ) : Prop :=
  ∀ A, Frag W A p → Derives (owing W) (Ext.empty Θ) m c (under W b ds P) (.run p) (out A w (under W b ds Q)) []

theorem never_derives {p : Plan Θ Empty} {A : Option Way → Bool} {w : Option Way} {Q : (owing W).Fact} (h : Frag W A p) : Derives (owing W) (Ext.empty Θ) m c never (.run p) (out A w Q) [] :=
  .conseq (.refl _) (never_run p A h) (fun w' B hB => by obtain ⟨h, rfl⟩ := none_some hB; exact ⟨_, out_of h, fun _ _ h => h.elim⟩) fun _ h => h

variable {P Q R : At Θ} {p q : Plan Θ Empty} {w : Option Way}

theorem Tri.skip : Tri W m c b ds P .skip none P := fun _ h => .skip (kept _) (out_at h)

/-- What an operation needs: its request is formed, legal, covered and disciplined, and each success gives the fact `Q`. -/
def Asks (W : Owing Θ) (m : Mach) (c : Nat) (P : At Θ) (h : Head Θ Empty) (x : Option Nat) (Q : At Θ) : Prop :=
  (∀ l pt, P l pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal c d pt.st ∧ Covered Θ pt.st.S d ∧ ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' → w.1 = .normal ∧ W.owed (l ++ [Rec.of c d o pt.st st']) ∧ Q (l ++ [Rec.of c d o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩) ∧
  ∃ Rs, ∀ l pt, P l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env (.head h) Rs

theorem Tri.op {h : Head Θ Empty} {x : Option Nat} (H : Asks W m c P h x Q) : Tri W m c b ds P (.op h x .skip .skip) none Q := fun A hf => by
  refine .core (O := []) (O' := []) (post := fun | .normal => some (under W b ds Q) | .casFailure => none) (kept _) (fun _ => ⟨?_, ?_, ?_⟩) (fun B hB => by cases hB; exact ⟨kept _, out_at hf.1⟩) nofun
  · rintro L pt ⟨l, hL, -, hp⟩
    obtain ⟨d, h₁, h₂, -, h₃⟩ := H.1 l pt hp
    refine ⟨d, h₁, h₂, fun o w st' ho hs => ?_⟩
    obtain ⟨h₄, h₅, h₆⟩ := h₃ o w st' ho hs
    exact ⟨under W b ds Q, by rw [h₄], _, hL.extend, h₅, h₆⟩
  · rintro env st ⟨L, pay, l, -, -, hp⟩ r hr o w st' - -
    obtain ⟨d, h₁, -, h₃, -⟩ := H.1 l ⟨env, pay, st⟩ hp
    cases h₁.symm.trans hr; exact h₃
  · obtain ⟨Rs, h⟩ := H.2
    exact ⟨Rs, fun L pt ⟨l, _, _, hp⟩ => h l pt hp⟩

theorem Tri.seq (h₁ : Tri W m c b ds P p none R) (h₂ : Tri W m c b ds R q w Q) : Tri W m c b ds P (.seq p q) w Q := fun A hf =>
  .seq (o₁ := []) (o₂ := []) (kept _) (h₁ _ hf.1) (fun B hB => by obtain ⟨-, rfl⟩ := out_some hB; rw [ite_eq_left rfl]; exact h₂ A hf.2)
    fun w' B hB => by obtain ⟨h, rfl⟩ := out_some hB; exact ⟨_, out_of h, other nofun⟩

theorem Tri.seq_out {w : Way} (h₁ : Tri W m c b ds P p (some w) Q) : Tri W m c b ds P (.seq p q) (some w) Q := fun A hf =>
  .seq (o₁ := []) (o₂ := []) (kept _) (h₁ _ hf.1) (fun B hB => by obtain ⟨-, rfl⟩ := out_some hB; rw [ite_eq_right nofun]; exact never_derives hf.2)
    fun w' B hB => by obtain ⟨h, rfl⟩ := out_some hB; exact ⟨_, out_of h, .refl _⟩

theorem Tri.cond {t : Opd} {i : Bool} (ht : ∀ l pt, P l pt → testOf pt.env t = some i) (h : Tri W m c b ds P (if i then p else q) w Q) : Tri W m c b ds P (.cond t p q) w Q := fun A hf =>
  .cond (O := []) (o₁ := []) (o₂ := []) (side := fun j => some (if j = i then under W b ds P else never)) (kept _) (fun _ L pt ⟨l, hL, ho, hp⟩ => ⟨i, _, ht l pt hp, rfl, by rw [ite_eq_left rfl]; exact ⟨l, hL, ho, hp⟩⟩)
    (fun B hB => by
      cases hB; cases i
      · exact never_derives hf.1
      · exact h A hf.1)
    fun B hB => by
      cases hB; cases i
      · exact h A hf.2
      · exact never_derives hf.2

/-- A block whose body ends normally. -/
theorem Tri.block {ℓ : Nat} {x : Option Nat} (h : Tri W m c b ds P p none Q) : Tri W m c b ds P (.block ℓ x p) none Q := fun A hf =>
  .block (o := []) (kept _) (h _ hf.2) (fun B hB => by obtain ⟨-, rfl⟩ := out_some hB; exact ⟨_, out_at hf.1, kept _, by rw [ite_eq_left rfl]; exact .refl _⟩)
    (fun w B _ hB => by obtain ⟨-, rfl⟩ := out_some hB; exact ⟨_, out_at hf.1, kept _, fun L pt h => (other (W := W) (F := under W b ds Q) (c := c) (a := some w) (b := none) nofun (B := never) L pt h).elim⟩)
    fun w B hw hB => by obtain ⟨h, rfl⟩ := out_some hB; exact ⟨_, out_of ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw)), other nofun⟩

/-- A block whose body leaves by its label, without payload. -/
theorem Tri.block_hit {ℓ : Nat} {w : Way} (hw : w.target = ℓ) (hq : ∀ l pt, Q l pt → pt.pay = none) (h : Tri W m c b ds P p (some w) Q) : Tri W m c b ds P (.block ℓ none p) none Q := fun A hf =>
  .block (o := []) (kept _) (h _ hf.2) (fun B hB => by obtain ⟨-, rfl⟩ := out_some hB; exact ⟨_, out_at hf.1, kept _, other nofun⟩)
    (fun w' B _ hB => by
      obtain ⟨-, rfl⟩ := out_some hB
      refine ⟨_, out_at hf.1, kept _, fun L pt hp => ?_⟩
      by_cases e : some w' = some w
      · have hp : (if some w' = some w then under W b ds Q else never).1 L pt := hp
        rw [ite_eq_left e] at hp
        obtain ⟨l, hL, ho, hp⟩ := hp
        refine ⟨l, hL, ho, ?_⟩
        have := hq l pt hp
        obtain ⟨env, pay, st⟩ := pt
        cases this; exact hp
      · exact (other (W := W) (c := c) e (B := never) L pt hp).elim)
    fun w' B hw' hB => by
      obtain ⟨h, rfl⟩ := out_some hB
      exact ⟨_, out_of ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw')), other fun e => hw' (by cases e; exact hw)⟩

/-- A block that is crossed. -/
theorem Tri.block_miss {ℓ : Nat} {x : Option Nat} {w : Way} (hw : w.target ≠ ℓ) (h : Tri W m c b ds P p (some w) Q) : Tri W m c b ds P (.block ℓ x p) (some w) Q := fun A hf =>
  .block (o := []) (kept _) (h _ hf.2) (fun B hB => by obtain ⟨-, rfl⟩ := out_some hB; exact ⟨_, out_of hf.1, kept _, other nofun⟩)
    (fun w' B hw' hB => by
      obtain ⟨-, rfl⟩ := out_some hB
      exact ⟨_, out_of hf.1, kept _, fun L pt hp => (other (W := W) (F := under W b ds Q) (c := c) (a := some w') (b := some w) (fun e => hw (by cases e; exact hw')) (B := never) L pt hp).elim⟩)
    fun w' B hw' hB => by obtain ⟨h, rfl⟩ := out_some hB; exact ⟨_, out_of ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw')), .refl _⟩

theorem Tri.exit {w : Way} (hp : ∀ l pt, P l pt → pt.pay = none) : Tri W m c b ds P (.exit w none) (some w) P := fun A hf =>
  .exit (B := under W b ds P) (kept _) (kept _) (out_at hf.2) fun L pt ⟨l, hL, ho, h⟩ => ⟨none, nofun, fun _ => rfl, l, hL, ho, by
    have := hp l pt h
    obtain ⟨env, pay, st⟩ := pt
    cases this; exact h⟩

theorem Tri.edge {v : Option Way} (h : Tri W m c b ds P q w Q) : Tri W m c b ds P (.edge v p q) w Q := fun A hf => .edge (kept _) (h A hf)

/-- What a call needs (`CallOK`), for a contract that permits no `trap`. -/
def Calling (W : Owing Θ) (c : Nat) (P : At Θ) (cl : Call) (Q : At Θ) : Prop := ∃ K, Presented (owing W) cl.fn K ∧ (∀ s, ∃ Rs, ∀ l pt, P l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env (.call cl K.sig s : Ask Θ Empty) Rs) ∧
  ∀ l pt, P l pt → ∃ t, cl.bound pt.env = some t ∧ (∃ f, cl.fn.target pt.env = some f ∧ W.pacts f = some K ∧ W.assoc f c t pt.st) ∧ Admits (Θ := Θ) K.sig c t pt.st ∧ ∃ lam, K.pre lam c t pt.st ∧
    (∀ h, K.during lam c t pt.st h → W.owed (l ++ h)) ∧ (∀ h, ¬ K.halts lam c t pt.st h .trap) ∧ ∀ i h st', K.sig.Gives t st' i → K.post lam c t pt.st i h st' → K.Settles {} lam c t pt.st i h st' → Paced (fun s s' => s' = s) pt.st h st' → W.owed (l ++ h) ∧ Q (l ++ h) ⟨pt.env, pt.pay, st'⟩

theorem Tri.call {cl : Call} (H : Calling W c P cl Q) : Tri W m c b ds P (.call cl) none Q := fun A hf => by
  obtain ⟨K, hK, h₁, h₂⟩ := H
  refine .call (B := under W b ds Q) (O := []) (K := K) (kept _) (kept _) hK (out_at hf.1) fun _ => ⟨fun L pt ⟨l, hL, _, hp⟩ => ?_, fun s => ?_⟩
  · obtain ⟨t, g₁, g₂, g₃, lam, g₄, g₅, g₆, g₇⟩ := h₂ l pt hp
    refine ⟨t, g₁, g₂, g₃, lam, g₄, fun h _ _ hh h' hm => ?_, fun h hh => g₆ h hh, fun i h st' k₁ k₂ k₃ k₄ => ⟨l ++ h, hL.extend, g₇ i h st' k₁ k₂ k₃ k₄⟩⟩
    rw [hL.extend.entered hm]; exact g₅ h hh
  · obtain ⟨Rs, h⟩ := h₁ s
    exact ⟨Rs, fun L pt ⟨l, _, _, hp⟩ => h l pt hp⟩

/-! ## The closing of a scope (B2.8.1) -/

/-- The ends of rights `es` of a closing, one after the other, lead from `P` to `Q`. -/
def Ending (W : Owing Θ) (m : Mach) (c : Nat) : List EndOp → At Θ → At Θ → Prop
  | [], P, Q => ∀ l pt, P l pt → Q l pt
  | e :: es, P, Q => ∃ R : At Θ, ((∀ l pt, P l pt → ∃ r : Demand Θ, e.request pt.env = some r ∧ Legal c r pt.st ∧ ∀ o w st', Adm m r pt.st o → Succ c r pt.st o w st' → W.owed (l ++ [Rec.of c r o pt.st st']) ∧ R (l ++ [Rec.of c r o pt.st st']) ⟨pt.env, pt.pay, st'⟩) ∧
      ∃ Rs, ∀ l pt, P l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env (.head (.fin e) : Ask Θ Empty) Rs) ∧ Ending W m c es R Q

private abbrev shut (b : Bool) (ds : List Opened) (d : Opened) (es : List EndOp) (P : At Θ) : (owing W).Fact := ⟨fun L pt => ∃ i l L', L = .shut none ⟨i, d.1, d.2, [], []⟩ (es.map .fin) :: L' ∧ Above b ds l L' ∧ W.owed l ∧ P l pt,
  fun _ _ ⟨_, _, _, e, hL, ho, _⟩ _ hm => by subst e; rw [hL.entered ((List.mem_cons.1 hm).resolve_left nofun)]; exact ho⟩

/-- The O14 of the unit `u`, which gives the unit `a` and the bindings of its parts, leads from `P` to `Q` (B2.1.4; B2.2.1). -/
def Opening (W : Owing Θ) (m : Mach) (c : Nat) (P : At Θ) (d : ScopeDecl) (u : UnitDecl) (a : UnitRef) (Q : At Θ) : Prop :=
  (∃ Rs, ∀ l pt, P l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env (.unit u : Ask Θ Empty) Rs) ∧
    ∀ l pt, P l pt → ∃ r : Demand Θ, u.request pt.env = some r ∧ Legal c r pt.st ∧ ¬ Fails c r pt.st ∧ ∀ o w st', Adm m r pt.st o → Succ c r pt.st o w st' →
      ∃ env, (⟨0, d, none, [], []⟩ : Activation Θ Empty).created pt.env w.2 = some (env, a) ∧ W.owed (l ++ [Rec.of c r o pt.st st']) ∧ Q (l ++ [Rec.of c r o pt.st st']) ⟨env, pt.pay, st'⟩

/-- The O13 of the unit `a` leads from `P` to `Q` (B2.1.5; B2.8.1). -/
def Freeing (W : Owing Θ) (c : Nat) (a : UnitRef) (P Q : At Θ) : Prop :=
  (∃ Rs, ∀ l pt, P l pt → ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env (.free a : Ask Θ Empty) Rs) ∧
    ∀ l pt, P l pt → Legal c (.free a.root a.auth : Demand Θ) pt.st ∧ ∀ o w st', Succ c (.free a.root a.auth : Demand Θ) pt.st o w st' →
      W.owed (l ++ [Rec.of c (.free a.root a.auth) o pt.st st']) ∧ Q (l ++ [Rec.of c (.free a.root a.auth) o pt.st st']) ⟨pt.env, pt.pay, st'⟩

/-- The end of the unit of a closing, if it has one. -/
def Releasing (W : Owing Θ) (c : Nat) : Option UnitRef → At Θ → At Θ → Prop
  | none, P, Q => ∀ l pt, P l pt → Q l pt
  | some a, P, Q => Freeing W c a P Q

private theorem closes {d : ScopeDecl} {u : Option UnitRef} {A : Option Way → Bool} (hw : A w = true) (hu : Releasing W c u Q R) : ∀ {es : List EndOp} {P : At Θ}, Ending W m c es P Q →
    Derives (owing W) (Ext.empty Θ) m c (shut b ds (d, u) es P) (.close w d (es.map .fin)) (out A w (under W b ds fun l pt => ∃ env, R l ⟨env, pt.pay, pt.st⟩ ∧ pt.env = unbind env d.names)) []
  | [], P, H => by
    cases u with
    | none =>
      exact .done (M := never) (O := []) (kept _) (kept _) (kept _) (out_at hw) (fun _ => ⟨⟨[], fun L A' pt u _ hu ⟨_, _, _, e, _⟩ => by cases e; cases hu⟩, fun L A' pt u _ hu ⟨_, _, _, e, _⟩ => by cases e; cases hu⟩)
        (fun L A' pt _ _ ⟨i, l, L', e, hL, ho, hp⟩ => by cases e; exact ⟨l, hL, ho, pt.env, hu l pt (H l pt hp), rfl⟩) fun _ _ _ _ _ h => h.elim
    | some a =>
      obtain ⟨⟨Rs, hR⟩, hF⟩ := hu
      exact .done (M := shut b ds (d, none) [] R) (O := []) (kept _) (kept _) (kept _) (out_at hw) (fun _ => ⟨⟨Rs, fun L A' pt u _ hu ⟨_, l, _, e, _, _, hp⟩ => by cases e; cases hu; exact hR l pt (H l pt hp)⟩, fun L A' pt u _ hu ⟨i, l, L', e, hL, ho, hp⟩ => by
          cases e; cases hu
          obtain ⟨h₁, h₂⟩ := hF l pt (H l pt hp)
          exact ⟨h₁, fun o w st' hs => ⟨i, _, _, rfl, hL.extend, h₂ o w st' hs⟩⟩⟩)
        (fun L A' pt _ hn ⟨i, l, L', e, hL, ho, hp⟩ => by cases e; cases hn) fun L A' pt _ _ ⟨i, l, L', e, hL, ho, hp⟩ => by cases e; exact ⟨l, hL, ho, pt.env, hp, rfl⟩
  | e :: es, P, ⟨S, ⟨H, Rs, hR⟩, H'⟩ => .fin (B := shut b ds (d, u) es S) (O := []) (o := []) (kept _) (fun _ => ⟨⟨Rs, fun L pt ⟨_, l, _, _, _, _, hp⟩ => hR l pt hp⟩, fun L A' t pt _ _ ⟨i, l, L', e', hL, _, hp⟩ => by
      cases e'
      obtain ⟨r, h₁, h₂, h₃⟩ := H l pt hp
      exact ⟨r, h₁, h₂, fun o w st' ho hs => ⟨i, _, _, rfl, hL.extend, h₃ o w st' ho hs⟩⟩⟩) (closes hw hu H')

/-- The ends that a closing designates without an action, before the O13 of a created unit (B2.8.1). -/
def closing (d : ScopeDecl) (u : Option UnitRef) (w : Option Way) : List EndOp := d.endsAt w .start ++ d.endsAt w .last ++ if u.isSome then d.endsAt w .free else []

private theorem crossed {d : ScopeDecl} {u : Option UnitRef} {S : At Θ} (he : Enters (owing W) m c d (under W b ds P) (under W b ((d, u) :: ds) S)) (h : Tri W m c b ((d, u) :: ds) S p w R) (H : Ending W m c (closing d u w) R Q) {Q' : At Θ} (hu : Releasing W c u Q Q') :
    Tri W m c b ds P (.scope d p) w fun l pt => ∃ env, Q' l ⟨env, pt.pay, pt.st⟩ ∧ pt.env = unbind env d.names := fun A hf => by
  have hag : ∀ (i : Nat) (w' : Option Way), (⟨i, d, u, [], []⟩ : Activation Θ Empty).agenda w' = (closing d u w').map .fin := fun i w' => by
    unfold closing Activation.agenda ScopeDecl.toClose; cases u <;> simp
  have hst : ∀ es : List EndOp, (es.map (Todo.fin (Θ := Θ) (X := Empty))).map Todo.static = es.map (Todo.fin (Θ := Θ) (X := Empty)) := fun es => by rw [List.map_map]; rfl
  refine .scope (B := under W b ((d, u) :: ds) S) (O := []) (o₁ := []) (o₂ := []) (G := fun w' _ => if w' = w then shut b ds (d, u) (closing d u w) R else never) (kept _) (fun _ => he) (h A hf) (fun w' F hF => ?_) fun w' F T hF hT => ?_
  · obtain ⟨-, rfl⟩ := out_some hF
    by_cases e : w' = w
    · subst e
      rw [ite_eq_left rfl, ite_eq_left rfl]
      rintro L A' pt - ⟨l, ⟨i, L', e, hL⟩, ho, hp⟩
      cases e
      exact ⟨i, l, _, by rw [hag], hL, ho, hp⟩
    · rw [ite_eq_right e]; exact fun _ _ _ _ h => h.elim
  · obtain ⟨hA, rfl⟩ := out_some hF
    obtain ⟨L, A', pt, -, hp, rfl⟩ := hT
    by_cases e : w' = w
    · subst e
      rw [ite_eq_left rfl] at hp ⊢
      obtain ⟨l, ⟨i, L', e, hL⟩, -, hp⟩ := hp
      cases e
      rw [hag, hst]
      exact closes hA hu H
    · rw [ite_eq_right e] at hp; exact hp.elim

/-- **A scope without unit nor action** (B2.2.1–2; B2.8.1): its body, then the ends that it designates on the way that is taken, and its names are gone. -/
theorem Tri.scope {d : ScopeDecl} (hu : d.unit = none) (h : Tri W m c b ((d, none) :: ds) P p w R) (H : Ending W m c (closing d none w) R Q) :
    Tri W m c b ds P (.scope d p) w fun l pt => ∃ env, Q l ⟨env, pt.pay, pt.st⟩ ∧ pt.env = unbind env d.names :=
  crossed (u := none) ⟨fun u hu' => (by rw [hu] at hu'; cases hu'), fun L pt ⟨l, hL, ho, hp⟩ => (by rw [hu]; exact fun i => ⟨l, ⟨i, L, rfl, hL⟩, ho, hp⟩)⟩ h H fun _ _ h => h

/-- **A scope with a unit** (B2.1.4–5; B2.2.1–2; B2.8.1): the O14 of its unit, its body, the ends that it designates on the way that is taken, and the O13. -/
theorem Tri.unit {d : ScopeDecl} {u : UnitDecl} {a : UnitRef} {S Q' : At Θ} (hu : d.unit = some u) (ho : Opening W m c P d u a S) (h : Tri W m c b ((d, some a) :: ds) S p w R) (H : Ending W m c (closing d (some a) w) R Q) (H' : Freeing W c a Q Q') :
    Tri W m c b ds P (.scope d p) w fun l pt => ∃ env, Q' l ⟨env, pt.pay, pt.st⟩ ∧ pt.env = unbind env d.names := by
  obtain ⟨⟨Rs, hR⟩, ho⟩ := ho
  refine crossed (u := some a) ⟨fun u' hu' => ?_, fun L pt ⟨l, hL, _, hp⟩ => ?_⟩ h H H'
  · cases hu.symm.trans hu'; exact ⟨Rs, fun L pt ⟨l, _, _, hp⟩ => hR l pt hp⟩
  · rw [hu]
    obtain ⟨r, h₁, h₂, h₃, h₄⟩ := ho l pt hp
    refine ⟨r, h₁, h₂, h₃, fun o w st' g₁ g₂ i env a' hc => ?_⟩
    obtain ⟨env', k₁, k₂, k₃⟩ := h₄ o w st' g₁ g₂
    cases k₁.symm.trans hc
    exact ⟨_, ⟨i, _, rfl, hL.extend⟩, k₂, k₃⟩

theorem Tri.mono {P' Q' : At Θ} (h : Tri W m c b ds P p w Q) (hp : ∀ l pt, P' l pt → P l pt) (hq : ∀ l pt, Q l pt → Q' l pt) : Tri W m c b ds P' p w Q' := fun A hf =>
  .conseq (A' := under W b ds P) (fun L pt ⟨l, hL, ho, h⟩ => ⟨l, hL, ho, hp l pt h⟩) (h A hf) (fun w' B hB => by
    obtain ⟨hA, rfl⟩ := out_some hB
    refine ⟨_, out_of hA, fun L pt h => ?_⟩
    by_cases e : w' = w
    · rw [ite_eq_left e] at h ⊢; exact let ⟨l, hL, ho, h⟩ := h; ⟨l, hL, ho, hq l pt h⟩
    · rw [ite_eq_right e] at h; exact h.elim) fun _ h => h

end

/-! ## The verification of a function (B4.3) -/

/-- **A function whose code has a derivation from each state that its O6 gives implements this use of its contract** (B4.3), its prefixes included. -/
theorem implements_of_path {W : Owing Θ} {T : Table Θ Empty} {m : Mach} {F : Func Θ Empty} {e : Engaged Θ Empty} {P Q : At Θ} (hT : T.pacts = W.pacts ∧ T.assoc = W.assoc ∧ ∀ c s s', T.rely c s s' → s' = s) (hN : T.tasks = (fun _ => none) ∧ T.cast = fun _ => none) (hd : ∀ d ∈ e.args.dest, d.1 ∈ W.dest)
    (hdur : ∀ h, W.owed h → e.During h) (hf : Frag W (fun w => w.isNone) (F.code e.auth e.place e.args)) (hw : Tri W m e.ctx true [] P (F.code e.auth e.place e.args) none Q)
    (hs : ∀ o w st, Adm m (e.enter F) e.st o → Succ e.ctx (e.enter F) e.st o w st → W.owed [Rec.of e.ctx (e.enter F) o e.st st] ∧ P [Rec.of e.ctx (e.enter F) o e.st st] ⟨F.env e.auth e.place e.args, none, st⟩)
    (hq : ∀ h pt, Q h pt → Paced (fun s s' => s' = s) e.st h pt.st → match F.delivery e.auth e.place e.args with
      | none => e.Leaves {} h pt.st
      | some v => Legal e.ctx (v.demand : Demand Θ) pt.st ∧ ∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ e.ctx (v.demand : Demand Θ) pt.st o w st' → W.owed (h ++ [Rec.of e.ctx v.demand o pt.st st']) ∧ e.Leaves {} (h ++ [Rec.of e.ctx v.demand o pt.st st']) st') :
    ∃ D A Out O, Implements T (Ext.empty Θ) m F e D A Out O := by
  have hW : T.crew = {} := by unfold Table.crew; rw [hN.1, hN.2]
  refine ⟨owing W, _, _, [], ⟨hT.1.symm, hT.2.1.symm, hN.1.symm, hN.2.symm⟩, fun s s' h => hT.2.2 _ s s' h, hw _ hf, nofun, fun _ => rfl, fun o w st ho hs' => ⟨_, rfl, hs o w st ho hs'⟩, fun B L pt h => B.2 L pt h, fun L h hm hD => hdur h (hD h hm), (fun _ _ _ h => h.elim), (fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun f => by rw [hW])),
    fun d hd' k Rs pt h => h d.1 (hd d hd'), fun B hB h pt hp hpc => ?_⟩
  obtain ⟨-, rfl⟩ := out_some hB
  rw [ite_eq_left rfl] at hp
  obtain ⟨h', hL, -, hp⟩ := hp
  cases hL
  have := hq h pt hp (hpc.mono fun s s' h => hT.2.2 _ s s' h)
  rw [hW]
  cases hv : F.delivery e.auth e.place e.args with
  | none => rw [hv] at this; exact this
  | some v =>
    rw [hv] at this
    refine ⟨this.1, under W true [] (fun h pt => e.Leaves {} h pt.st), kept _, fun o w st' ho hs => ⟨_, rfl, this.2 o w st' ho hs⟩, ?_⟩
    rintro h' pt' ⟨h'', hL, -, h₁⟩ -
    cases hL; exact h₁

end Ern.Corpus.ControlFlow.Straight
