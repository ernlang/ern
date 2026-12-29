import Ern.ControlFlow.Outcomes
import Ern.ControlFlow.Complete

/-!
# Control flow corpus: derivations by weakest preconditions (test module)

A tool for the acceptance of the witnesses with functions (B1.7, B4.3). Its facts are predicates on the layers and on the points; there is no interference, no permitted `trap`, and no repetition.

* `wp`: what must hold at a point so that a plan, or the rest of a closing, asks only for legal requests, disciplined for the result authority of its activation, and leaves by an exit whose fact holds. A call is read by the parameter `κ`;
* `wp_derives`: the judgment derives each such code from this fact;
* `byPact`: the reading of a call by the contracts of a table; `implements_of_wp`: a function whose code has this precondition at each state that its O6 gives implements the use of its contract.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Points

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts}

/-- A predicate on the layers and the point of an activation. -/
abbrev Fact (Θ : Contracts) := List (Layer Θ Empty) → Point → Prop

/-- What an activation owes to its result authority (B4.6.2): this authority, if it has one, and the declared routes of what its plan asks. -/
structure Watching (Θ : Contracts) where
  dest : Option Nat
  routes : Ask Θ Empty → Routes
  frees : ScopeDecl → Routes

def Watching.ok (W : Watching Θ) (c : Nat) (k : Ask Θ Empty) (Rs : Routes) (pt : Point) : Prop := ∀ r ∈ W.dest, Disciplined r (pt.st.S.view c) pt.env k Rs

/-- The domain of these facts. -/
abbrev dom (pacts : Nat → Option (Pact Θ Empty)) (W : Watching Θ) : Dom Θ Empty where
  Fact := Fact Θ
  γ A _ L pt := A L pt
  rely _ s s' := s' = s
  Ob := Unit
  Holds _ := True
  Duty _ _ _ _ _ := True
  pacts := pacts
  stops _ _ := False
  guard k Rs c pt := W.ok c k Rs pt

/-! ## The precondition -/

section
variable (κ : Call → Fact Θ → Fact Θ) (W : Watching Θ) (m : Mach) (c : Nat)

/-- The way of an action: its normal end only (B2.7.3). -/
def alone : Option Way → Bool
  | none => true
  | some _ => false

/-- The call names a function of `S`. A designation of code that is read in the state is outside this tool. -/
def Calls₀ (S : Nat → Prop) : Callee → Prop
  | .code f => S f
  | .held _ _ => False

variable (S : Nat → Prop) in
/-- The plan is one of those of this tool, with its exits among `A`: no repetition and no extension head, and each function that it calls is in `S`. -/
def Fits : (Option Way → Bool) → Plan Θ Empty → Prop
  | A, .skip | A, .intro _ _ | A, .register _ _ => A none = true
  | _, .trap => True
  | A, .op h _ p _ => A none = true ∧ (∀ y os, h ≠ .ext y os) ∧ Fits A p
  | A, .seq p q => Fits (fun | none => true | some w => A (some w)) p ∧ Fits A q
  | A, .cond _ p q => Fits A p ∧ Fits A q
  | _, .loop _ => False
  | A, .block ℓ _ p => A none = true ∧ Fits (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w _ => A (some w) = true
  | A, .call cl => A none = true ∧ Calls₀ S cl.fn
  | _, .launch _ _ => False
  | A, .edge _ _ q => Fits A q
  | A, .scope _ p => Fits A p

/-- The weakest precondition of a code, for the exits `q`, up to `n` nested constructs (B1.7): each request is formed, legal, without the failure of an O14, covered and disciplined, and what follows each of its successes holds. -/
def wp (S : Nat → Prop) : Nat → Code Θ Empty → (Option Way → Fact Θ) → Fact Θ
  | 0, _, _ => fun _ _ => False
  | n + 1, .run p, q => match p with
    | .skip => q none
    | .trap | .loop _ | .launch _ _ => fun _ _ => False
    | .op h x alt _ => fun L pt => ∃ d, h.request pt.env = some (.core d) ∧ Legal c d pt.st ∧ W.ok c (.head h) (W.routes (.head h)) pt ∧
        ∀ o w st', Adm m d pt.st o → Succ c d pt.st o w st' → Covered Θ pt.st.S d ∧ match w.1 with
          | .normal => q none (extend [Rec.of c d o pt.st st'] L) ⟨bind pt.env x w.2, pt.pay, st'⟩
          | .casFailure => wp S n (.run alt) q (extend [Rec.of c d o pt.st st'] L) ⟨bind pt.env x w.2, pt.pay, st'⟩
    | .seq p₁ p₂ => wp S n (.run p₁) (fun | none => wp S n (.run p₂) q | some w => q (some w))
    | .cond t p₁ p₂ => fun L pt => ∃ b, testOf pt.env t = some b ∧ (if b then wp S n (.run p₁) q L pt else wp S n (.run p₂) q L pt)
    | .block ℓ x p₁ => wp S n (.run p₁) (fun | none => q none | some w => if w.target = ℓ then fun L pt => q none L ⟨bind pt.env x pt.pay, none, pt.st⟩ else q (some w))
    | .exit w e => fun L pt => ∃ v, (∀ o, e = some o → o.eval pt.env = v ∧ v ≠ none) ∧ (e = none → v = none) ∧ q (some w) L ⟨pt.env, v, pt.st⟩
    | .call cl => κ cl (q none)
    | .edge _ _ p₂ => wp S n (.run p₂) q
    | .intro x e => fun L pt => ∃ v L', e.eval pt.env = some v ∧ onLayers (·.introduce x) L = some L' ∧ q none L' ⟨bind pt.env (some x) (some v), pt.pay, pt.st⟩
    | .register a p₁ => fun L pt => ∃ vs L', capture pt.env a.prep = some vs ∧ onLayers (·.enroll ⟨a, vs, p₁⟩) L = some L' ∧ q none L' pt
    | .scope d p₁ => fun L pt =>
        let shut : Option Way → Fact Θ := fun w L' pt' => ∃ A L₀, L' = .opened A :: L₀ ∧ A.decl = d ∧ (∀ a ∈ A.acts, Fits S alone (a.body.atEdge w)) ∧
          wp S n (.close w d ((A.agenda w).map .static)) q (.shut none A (A.agenda w) :: L₀) pt'
        match d.unit with
        | none => ∀ i, wp S n (.run p₁) shut (.opened ⟨i, d, none, [], []⟩ :: L) pt
        | some u => W.ok c (.unit u) (W.routes (.unit u)) pt ∧ ∃ r : Demand Θ, u.request pt.env = some r ∧ Legal c r pt.st ∧ ¬ Fails c r pt.st ∧
            ∀ o w st', Adm m r pt.st o → Succ c r pt.st o w st' → ∀ i env a, (⟨i, d, none, [], []⟩ : Activation Θ Empty).created pt.env w.2 = some (env, a) →
              wp S n (.run p₁) shut (.opened ⟨i, d, some a, [], []⟩ :: extend [Rec.of c r o pt.st st'] L) ⟨env, pt.pay, st'⟩
  | n + 1, .close w d (.fin e :: T), q => fun L pt => ∃ A t L₀, L = .shut none A (.fin e :: t) :: L₀ ∧ A.decl = d ∧ t.map .static = T ∧ W.ok c (.head (.fin e)) (W.routes (.head (.fin e))) pt ∧
      ∃ r : Demand Θ, e.request pt.env = some r ∧ Legal c r pt.st ∧ ∀ o w' st', Adm m r pt.st o → Succ c r pt.st o w' st' →
        wp S n (.close w d T) q (.shut none A t :: extend [Rec.of c r o pt.st st'] L₀) ⟨pt.env, pt.pay, st'⟩
  | n + 1, .close w d (.act a :: T), q => fun L pt => ∃ A a' t L₀, L = .shut none A (.act a' :: t) :: L₀ ∧ A.decl = d ∧ a'.static = a ∧ t.map .static = T ∧
      wp S n (.run (.scope a.decl.region (a.body.atEdge w))) (fun
        | none => fun L' pt' => ∃ A' v t' L₁, L' = .shut v A' t' :: L₁ ∧ A'.decl = d ∧ t'.map .static = T ∧ wp S n (.close w d T) q (.shut none A' t' :: L₁) ⟨pt'.env, v, pt'.st⟩
        | some _ => fun _ _ => False) (.shut pt.pay A t :: L₀) ⟨install pt.env a'.vals, none, pt.st⟩
  | _ + 1, .close w d [], q => fun L pt => ∃ A L₀, L = .shut none A [] :: L₀ ∧ A.decl = d ∧ match A.unit with
      | none => q w L₀ ⟨unbind pt.env (A.binds ++ d.names), pt.pay, pt.st⟩
      | some u => W.ok c (.free u) (W.frees d) pt ∧ Legal c (.free u.root u.auth : Demand Θ) pt.st ∧ ∀ o w' st', Succ c (.free u.root u.auth : Demand Θ) pt.st o w' st' →
          q w (extend [Rec.of c (.free u.root u.auth) o pt.st st'] L₀) ⟨unbind pt.env (A.binds ++ d.names), pt.pay, st'⟩

end

/-! ## The derivation -/

section
variable {pacts : Nat → Option (Pact Θ Empty)} {W : Watching Θ} {m : Mach} {c : Nat}

/-- The exits of a derivation: those of `A`, with their facts. -/
def outs (A : Option Way → Bool) (q : Option Way → Fact Θ) : Outs (dom pacts W) := fun w => if A w then some (q w) else none

theorem kept (B : Fact Θ) : Kept (dom pacts W) c B := fun _ _ st' h hr => by
  have hr : st' = _ := hr
  subst hr; exact h

theorem outs_some {A : Option Way → Bool} {q : Option Way → Fact Θ} {w : Option Way} {B : Fact Θ} (h : outs (pacts := pacts) (W := W) A q w = some B) : A w = true ∧ B = q w := by
  unfold outs at h; split at h
  · rename_i hA; cases h; exact ⟨hA, rfl⟩
  · cases h

theorem outs_of {A : Option Way → Bool} {q : Option Way → Fact Θ} {w : Option Way} (h : A w = true) : outs (pacts := pacts) (W := W) A q w = some (q w) := ite_eq_left h

/-- What a function of the table is known by. -/
abbrev Known (pacts : Nat → Option (Pact Θ Empty)) (f : Nat) : Prop := (pacts f).isSome = true

theorem calls_known {pacts : Nat → Option (Pact Θ Empty)} {fn : Callee} (h : Calls₀ (Known pacts) fn) : ∃ f, fn = .code f ∧ ∃ K, pacts f = some K := by
  cases fn with
  | code f => exact ⟨f, rfl, Option.isSome_iff_exists.1 h⟩
  | held => exact h.elim

private abbrev never : Fact Θ := fun _ _ => False

/-- From a fact without point, every plan of the tool is derived. -/
theorem false_derives : ∀ (p : Plan Θ Empty) (A : Option Way → Bool) (q : Option Way → Fact Θ), Fits (Known pacts) A p → Derives (dom pacts W) (Ext.empty Θ) m c never (.run p) (outs A q) []
  | .skip, A, q, h => .conseq (A' := q none) (O₁ := outs A q) (o := []) (fun _ _ h => h.elim) (.skip (kept _) (outs_of h)) (.refl _) (fun _ h => h)
  | .trap, _, _, _ => .trap (kept _) fun _ _ h => h.elim
  | .op h x alt fail, A, q, hf => .core (O := []) (O' := []) (post := fun | .normal => some (q none) | .casFailure => some never) (kept _)
      (fun _ => ⟨fun _ _ h => h.elim, fun _ _ h => (let ⟨_, _, h⟩ := h; h.elim), [], fun _ _ h => h.elim⟩) (fun B hB => by cases hB; exact ⟨kept _, outs_of hf.1⟩)
      fun B hB => by cases hB; exact false_derives alt A q hf.2.2
  | .seq p₁ p₂, A, q, hf => .seq (o₁ := []) (o₂ := []) (O₁ := outs (fun | none => true | some w => A (some w)) (fun | none => never | some w => q (some w))) (kept _) (false_derives p₁ _ _ hf.1)
      (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact false_derives p₂ A q hf.2) fun w B hB => by obtain ⟨h, rfl⟩ := outs_some hB; exact ⟨_, outs_of h, .refl _⟩
  | .cond t p₁ p₂, A, q, hf => .cond (O := []) (o₁ := []) (o₂ := []) (side := fun _ => some never) (kept _) (fun _ _ _ h => h.elim) (fun B hB => by cases hB; exact false_derives p₁ A q hf.1)
      fun B hB => by cases hB; exact false_derives p₂ A q hf.2
  | .block ℓ x p₁, A, q, hf => .block (o := []) (O₁ := outs (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) (fun _ => never)) (kept _) (false_derives p₁ _ _ hf.2)
      (fun B hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact ⟨_, outs_of hf.1, kept _, fun _ _ h => h.elim⟩)
      (fun w B _ hB => by obtain ⟨-, rfl⟩ := outs_some hB; exact ⟨_, outs_of hf.1, kept _, fun _ _ h => h.elim⟩)
      fun w B hw hB => by
        obtain ⟨h, rfl⟩ := outs_some hB
        exact ⟨_, outs_of ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw)), fun _ _ h => h.elim⟩
  | .exit w e, A, q, hf => .exit (B := q (some w)) (kept _) (kept _) (outs_of hf) fun _ _ h => h.elim
  | .call cl, A, q, hf => by
      obtain ⟨f, hfn, K, hK⟩ := calls_known hf.2
      exact .call (B := q none) (O := []) (K := K) (kept _) (kept _) (by rw [hfn]; exact hK) (outs_of hf.1) fun _ => ⟨fun _ _ h => h.elim, fun _ => ⟨[], fun _ _ h => h.elim⟩⟩
  | .edge _ _ p₂, A, q, hf => .edge (kept _) (false_derives p₂ A q hf)
  | .intro x e, A, q, hf => .intro (B := q none) (O := []) (kept _) (kept _) (outs_of hf) fun _ _ _ h => h.elim
  | .register a p₁, A, q, hf => .register (B := q none) (O := []) (kept _) (kept _) (outs_of hf) fun _ _ _ h => h.elim
  | .scope d p₁, A, q, hf => .scope (B := never) (O := []) (o₁ := []) (o₂ := []) (O₁ := outs A fun _ => never) (G := fun _ _ => never) (kept _) (fun _ => ⟨fun _ _ => ⟨[], fun _ _ h => h.elim⟩, fun _ _ h => h.elim⟩)
      (false_derives p₁ A _ hf) (fun w F hF => by obtain ⟨-, rfl⟩ := outs_some hF; exact fun _ _ _ _ h => h.elim)
      fun w F T hF hT => by obtain ⟨-, rfl⟩ := outs_some hF; obtain ⟨_, _, _, _, h, _⟩ := hT; exact h.elim

/-- The same for the rest of a closing. -/
theorem false_closes {w : Option Way} {d : ScopeDecl} {A : Option Way → Bool} {q : Option Way → Fact Θ} (hw : A w = true) : ∀ (T : List (Todo Θ Empty)),
    (∀ a, .act a ∈ T → Fits (Known pacts) alone (a.body.atEdge w)) → Derives (dom pacts W) (Ext.empty Θ) m c never (.close w d T) (outs A q) []
  | [], _ => .done (M := never) (B := q w) (O := []) (kept _) (kept _) (kept _) (outs_of hw) (fun _ => ⟨⟨[], fun _ _ _ _ _ _ h => h.elim⟩, fun _ _ _ _ _ _ h => h.elim⟩) (fun _ _ _ _ _ h => h.elim) fun _ _ _ _ _ h => h.elim
  | .fin e :: T, h => .fin (B := never) (O := []) (o := []) (kept _) (fun _ => ⟨⟨[], fun _ _ h => h.elim⟩, fun _ _ _ _ _ _ h => h.elim⟩) (false_closes hw T fun a ha => h a (.tail _ ha))
  | .act a :: T, h => .act (B := never) (G := never) (O₁ := outs alone fun _ => never) (o₁ := []) (o₂ := []) (kept _) (fun _ _ _ _ _ _ _ _ h => h.elim) (false_derives (.scope a.decl.region (a.body.atEdge w)) alone _ (h a (.head _))) (fun _ => rfl)
      (fun F hF => by obtain ⟨-, rfl⟩ := outs_some hF; exact fun _ _ _ _ _ _ _ h => h.elim) fun _ _ => false_closes hw T fun a ha => h a (.tail _ ha)

variable (pacts W m c) in
/-- The reading of a call by the contract of its function (B4.3): `CallOK`, for a contract that permits no `trap`. -/
def byPact (cl : Call) (Q : Fact Θ) : Fact Θ := fun L pt => ∃ K t, (∃ f, cl.fn = .code f ∧ pacts f = some K) ∧ cl.bound pt.env = some t ∧ Admits (Θ := Θ) K.sig c t pt.st ∧ (∀ s, W.ok c (.call cl K.sig s) (W.routes (.call cl K.sig s)) pt) ∧
  ∃ lam, K.pre lam c t pt.st ∧ (∀ h, ¬ K.halts lam c t pt.st h .trap) ∧ ∀ i h st', K.sig.Gives t st' i → K.post lam c t pt.st i h st' → K.Settles {} lam c t pt.st i h st' → Paced (fun s s' => s' = s) pt.st h st' → Q (extend h L) ⟨pt.env, pt.pay, st'⟩

/-- **The judgment derives each code from its precondition** (B1.7). -/
theorem wp_derives : ∀ n, (∀ (p : Plan Θ Empty) (A : Option Way → Bool) (q : Option Way → Fact Θ), Fits (Known pacts) A p →
      Derives (dom pacts W) (Ext.empty Θ) m c (wp (byPact pacts W c) W m c (Known pacts) n (.run p) q) (.run p) (outs A q) []) ∧
    ∀ (w : Option Way) (d : ScopeDecl) (T : List (Todo Θ Empty)) (A : Option Way → Bool) (q : Option Way → Fact Θ), A w = true → (∀ a, .act a ∈ T → Fits (Known pacts) alone (a.body.atEdge w)) →
      Derives (dom pacts W) (Ext.empty Θ) m c (wp (byPact pacts W c) W m c (Known pacts) n (.close w d T) q) (.close w d T) (outs A q) []
  | 0 => ⟨fun p A q hf => false_derives p A q hf, fun w d T A q hw hT => false_closes hw T hT⟩
  | n + 1 => by
    obtain ⟨ihr, ihc⟩ := wp_derives n
    refine ⟨fun p A q hf => ?_, fun w d T A q hw hT => ?_⟩
    · cases p with
      | skip => exact .skip (kept _) (outs_of hf)
      | trap => exact false_derives _ A q hf
      | loop | launch => exact hf.elim
      | op h x alt fail =>
        refine .core (O := []) (O' := []) (post := fun | .normal => some (q none) | .casFailure => some (wp (byPact pacts W c) W m c (Known pacts) n (.run alt) q)) (kept _) (fun _ => ⟨?_, ?_, W.routes (.head h), ?_⟩)
          (fun B hB => by cases hB; exact ⟨kept _, outs_of hf.1⟩) fun B hB => by cases hB; exact ihr alt A q hf.2.2
        · rintro L pt ⟨d, h₁, h₂, -, h₃⟩
          refine ⟨d, h₁, h₂, fun o w st' ho hs => ?_⟩
          have h₄ := (h₃ o w st' ho hs).2
          obtain ⟨e, v⟩ := w
          cases e <;> exact ⟨_, rfl, h₄⟩
        · rintro env st ⟨L, pay, d, h₁, -, -, h₃⟩ r hr o w st' ho hs
          cases h₁.symm.trans hr
          exact (h₃ o w st' ho hs).1
        · rintro L pt ⟨d, -, -, h₃, -⟩; exact h₃
      | seq p₁ p₂ =>
        refine .seq (o₁ := []) (o₂ := []) (kept _) (ihr p₁ _ _ hf.1) (fun B hB => ?_) fun w B hB => ?_
        · obtain ⟨-, rfl⟩ := outs_some hB; exact ihr p₂ A q hf.2
        · obtain ⟨h, rfl⟩ := outs_some hB; exact ⟨_, outs_of h, .refl _⟩
      | cond t p₁ p₂ =>
        refine .cond (O := []) (o₁ := []) (o₂ := []) (side := fun b => some (wp (byPact pacts W c) W m c (Known pacts) n (.run (if b then p₁ else p₂)) q)) (kept _) (fun _ L pt hp => ?_)
          (fun B hB => by cases hB; exact ihr p₁ A q hf.1) fun B hB => by cases hB; exact ihr p₂ A q hf.2
        obtain ⟨b, hb, h⟩ := hp
        exact ⟨b, _, hb, rfl, by cases b <;> exact h⟩
      | block ℓ x p₁ =>
        refine .block (o := []) (kept _) (ihr p₁ _ _ hf.2) (fun B hB => ?_) (fun w B hw hB => ?_) fun w B hw hB => ?_
        · obtain ⟨-, rfl⟩ := outs_some hB; exact ⟨_, outs_of hf.1, kept _, .refl _⟩
        · obtain ⟨-, rfl⟩ := outs_some hB
          refine ⟨_, outs_of hf.1, kept _, fun L pt hp => ?_⟩
          simp only [hw, ite_true] at hp; exact hp
        · obtain ⟨h, rfl⟩ := outs_some hB
          refine ⟨_, outs_of ((Bool.or_eq_true_iff.1 h).resolve_left (by simpa using hw)), fun L pt hp => ?_⟩
          simp only [hw, ite_false] at hp; exact hp
      | exit w e => exact .exit (kept _) (kept (q (some w))) (outs_of hf) fun L pt ⟨v, h₁, h₂, h₃⟩ => ⟨v, h₁, h₂, h₃⟩
      | call cl =>
        obtain ⟨f, hfn, K, hK⟩ := calls_known hf.2
        refine .call (B := q none) (O := []) (K := K) (kept _) (kept _) (by rw [hfn]; exact hK) (outs_of hf.1) fun _ => ⟨?_, fun s => ⟨W.routes (.call cl K.sig s), ?_⟩⟩
        · rintro L pt ⟨K', t, ⟨f', hfn', hK'⟩, h₁, h₂, -, lam, h₃, h₄, h₅⟩
          cases hfn.symm.trans hfn'; cases hK.symm.trans hK'
          exact ⟨t, h₁, ⟨f, by rw [hfn]; rfl, hK, trivial⟩, h₂, lam, h₃, fun _ _ _ _ => trivial, fun h hh => absurd hh (h₄ h), h₅⟩
        · rintro L pt ⟨K', t, ⟨f', hfn', hK'⟩, -, -, h₂, -⟩
          cases hfn.symm.trans hfn'; cases hK.symm.trans hK'
          exact h₂ s
      | edge _ _ p₂ => exact .edge (kept _) (ihr p₂ A q hf)
      | intro x e => exact .intro (O := []) (kept _) (kept (q none)) (outs_of hf) fun _ L pt ⟨v, L', h₁, h₂, h₃⟩ => ⟨v, L', h₁, h₂, h₃⟩
      | register a p₁ => exact .register (O := []) (kept _) (kept (q none)) (outs_of hf) fun _ L pt ⟨v, L', h₁, h₂, h₃⟩ => ⟨v, L', h₁, h₂, h₃⟩
      | scope d p₁ =>
        -- the start of the closing
        let shut : Option Way → Fact Θ := fun w L' pt' => ∃ A L₀, L' = .opened A :: L₀ ∧ A.decl = d ∧ (∀ a ∈ A.acts, Fits (Known pacts) alone (a.body.atEdge w)) ∧
          wp (byPact pacts W c) W m c (Known pacts) n (.close w d ((A.agenda w).map .static)) q (.shut none A (A.agenda w) :: L₀) pt'
        refine .scope (B := wp (byPact pacts W c) W m c (Known pacts) n (.run p₁) shut) (O := []) (o₁ := []) (o₂ := []) (O₁ := outs A shut) (G := fun w T => wp (byPact pacts W c) W m c (Known pacts) n (.close w d T) q) (kept _)
          (fun _ => ⟨fun u hu => ⟨W.routes (.unit u), fun L pt hp => ?_⟩, fun L pt hp => ?_⟩) (ihr p₁ A shut hf) (fun w F hF => ?_) fun w F T hF hT => ?_
        · simp only [wp, hu] at hp; exact hp.1
        · cases hu : d.unit with
          | none => simp only [wp, hu] at hp; exact hp
          | some u => simp only [wp, hu] at hp; exact hp.2
        · obtain ⟨-, rfl⟩ := outs_some hF
          rintro L A' pt - ⟨A'', L₀, hL, -, -, h⟩
          cases hL; exact h
        · obtain ⟨hA, rfl⟩ := outs_some hF
          obtain ⟨L, A', pt, -, ⟨A'', L₀, hL, -, h, -⟩, rfl⟩ := hT
          cases hL
          refine ihc w d _ A q hA fun a ha => ?_
          obtain ⟨x, hx, e⟩ := List.mem_map.1 ha
          cases x with
          | fin => cases e
          | act a' => cases e; exact h a' (agenda_act hx).1
    · cases T with
      | nil =>
        refine .done (M := fun L pt => ∃ A' L₀, L = .shut none A' [] :: L₀ ∧ A'.decl = d ∧ q w L₀ ⟨unbind pt.env (A'.binds ++ d.names), pt.pay, pt.st⟩) (B := q w) (O := []) (kept _) (kept _) (kept _) (outs_of hw)
          (fun _ => ⟨⟨W.frees d, ?_⟩, ?_⟩) ?_ ?_
        · rintro L A' pt u - hu ⟨A'', L₀, hL, -, h⟩
          cases hL; rw [hu] at h; exact h.1
        · rintro L A' pt u hd hu ⟨A'', L₀, hL, -, h⟩
          cases hL; rw [hu] at h
          exact ⟨h.2.1, fun o w' st' hs => ⟨_, _, rfl, hd, h.2.2 o w' st' hs⟩⟩
        · rintro L A' pt - hu ⟨A'', L₀, hL, -, h⟩
          cases hL; rw [hu] at h; exact h
        · rintro L A' pt - - ⟨A'', L₀, hL, -, h⟩
          cases hL; exact h
      | cons x T =>
        cases x with
        | fin e =>
          refine .fin (B := wp (byPact pacts W c) W m c (Known pacts) n (.close w d T) q) (O := []) (o := []) (kept _) (fun _ => ⟨⟨W.routes (.head (.fin e)), ?_⟩, ?_⟩) (ihc w d T A q hw fun a ha => hT a (.tail _ ha))
          · rintro L pt ⟨A', t, L₀, -, -, -, h, -⟩; exact h
          · rintro L A' t pt - - ⟨A'', t', L₀, hL, -, -, -, h⟩
            cases hL; exact h
        | act a =>
          refine .act (B := wp (byPact pacts W c) W m c (Known pacts) n (.run (.scope a.decl.region (a.body.atEdge w))) _) (G := wp (byPact pacts W c) W m c (Known pacts) n (.close w d T) q) (o₁ := []) (o₂ := []) (kept _) ?_
            (ihr (.scope a.decl.region (a.body.atEdge w)) alone (fun
              | none => fun L' pt' => ∃ A' v t' L₁, L' = .shut v A' t' :: L₁ ∧ A'.decl = d ∧ t'.map .static = T ∧ wp (byPact pacts W c) W m c (Known pacts) n (.close w d T) q (.shut none A' t' :: L₁) ⟨pt'.env, v, pt'.st⟩
              | some _ => fun _ _ => False) (hT a (.head _))) (fun _ => rfl) (fun F hF => ?_) fun _ _ => ihc w d T A q hw fun a ha => hT a (.tail _ ha)
          · rintro L A' a' t pt - - - ⟨A'', a'', t', L₀, hL, -, -, -, h⟩
            cases hL; exact h
          · obtain ⟨-, rfl⟩ := outs_some hF
            rintro L A' v t pt - - ⟨A'', v', t', L₁, hL, -, -, h⟩
            cases hL; exact h

end

/-! ## The verification of a function (B4.3) -/

/-- The end of an activation that serves the use `e` of a contract (B4.6.1): the delivery of its result, then its O7, are legal, and the outcome has its relation. -/
def ends (F : Func Θ Empty) (e : Engaged Θ Empty) (m : Mach) : Option Way → Fact Θ
  | some _ => fun _ _ => False
  | none => fun L pt => ∃ h, L = [.entered h] ∧ (Paced (fun s s' => s' = s) e.st h pt.st → match F.delivery e.auth e.place e.args with
    | none => e.Leaves {} h pt.st
    | some v => Legal e.ctx (v.demand : Demand Θ) pt.st ∧ ∀ o w st', Adm m (v.demand : Demand Θ) pt.st o → Succ e.ctx (v.demand : Demand Θ) pt.st o w st' → e.Leaves {} (h ++ [Rec.of e.ctx v.demand o pt.st st']) st')

/-- **A function whose code has the precondition of its contract at each state after its O6 implements this use** (B4.3). -/
theorem implements_of_wp {pacts : Nat → Option (Pact Θ Empty)} {W : Watching Θ} {m : Mach} {F : Func Θ Empty} {e : Engaged Θ Empty} (n : Nat) (hd : ∀ d ∈ e.args.dest, d.1 ∈ W.dest) (hdur : ∀ h, e.During h)
    (hf : Fits (Known pacts) alone (F.code e.auth e.place e.args))
    (hw : ∀ o w st, Adm m (e.enter F) e.st o → Succ e.ctx (e.enter F) e.st o w st →
      wp (byPact pacts W e.ctx) W m e.ctx (Known pacts) n (.run (F.code e.auth e.place e.args)) (ends F e m) [.entered [Rec.of e.ctx (e.enter F) o e.st st]] ⟨F.env e.auth e.place e.args, none, st⟩) :
    ∃ D A Out O, Implements { pacts := pacts, rely := fun _ s s' => s' = s } (Ext.empty Θ) m F e D A Out O := by
  refine ⟨dom pacts W, _, _, [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, (wp_derives n).1 _ alone (ends F e m) hf, (fun _ h => nomatch h), fun _ => rfl, hw, fun _ _ _ _ => trivial, fun _ h _ _ => hdur h, (fun _ _ _ h => h.elim), (fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun _ => rfl)),
    fun d hd' k Rs pt h => h d.1 (hd d hd'), fun B hB h pt hp hpc => ?_⟩
  obtain ⟨-, rfl⟩ := outs_some hB
  obtain ⟨h', hL, hp⟩ := hp
  cases hL
  replace hp := hp hpc
  cases hv : F.delivery e.auth e.place e.args with
  | none => rw [hv] at hp; exact hp
  | some v =>
    rw [hv] at hp
    refine ⟨hp.1, fun L pt => ∃ h, L = [.entered h] ∧ e.Leaves {} h pt.st, kept _, fun o w st' ho hs => ⟨_, rfl, hp.2 o w st' ho hs⟩, ?_⟩
    rintro h' pt' ⟨h'', hL, h₁⟩ -
    cases hL; exact h₁

/-! ## The comparison of two readings -/

section
variable {W : Watching Θ} {m : Mach} {c : Nat} {S : Nat → Prop} {J : Type} {κ₀ κ₁ : Call → Fact Θ → Fact Θ} {κ : J → Call → Fact Θ → Fact Θ}

/-- What the readings `κ₀` and `κ j` establish together is established by `κ₁`. -/
def Joins (κ₀ κ₁ : Call → Fact Θ → Fact Θ) (κ : J → Call → Fact Θ → Fact Θ) : Prop := ∀ cl (Q₀ Q₁ : Fact Θ) (Q : J → Fact Θ), (∀ L pt, Q₀ L pt → (∀ j, Q j L pt) → Q₁ L pt) →
  ∀ L pt, κ₀ cl Q₀ L pt → (∀ j, κ j cl (Q j) L pt) → κ₁ cl Q₁ L pt

/-- **The preconditions of several exits are joined** (B1.7): the requests of a code are determined by its point, so what holds at each exit for each of the readings holds together. -/
theorem wp_joins (hκ : Joins κ₀ κ₁ κ) : ∀ (n : Nat) (k : J → Nat) (code : Code Θ Empty) (q₀ q₁ : Option Way → Fact Θ) (q : J → Option Way → Fact Θ),
    (∀ w L pt, q₀ w L pt → (∀ j, q j w L pt) → q₁ w L pt) → ∀ L pt, wp κ₀ W m c S n code q₀ L pt → (∀ j, wp (κ j) W m c S (k j) code (q j) L pt) → wp κ₁ W m c S n code q₁ L pt
  | 0, _, _, _, _, _, _, _, _, h, _ => h.elim
  | n + 1, k, code, q₀, q₁, q, hq, L, pt, h, h' => by
    have hk : ∀ j, ∃ i, k j = i + 1 := fun j => by
      cases hj : k j with
      | zero => have := h' j; rw [hj] at this; exact this.elim
      | succ i => exact ⟨i, rfl⟩
    obtain ⟨i, hi⟩ : ∃ i : J → Nat, ∀ j, k j = i j + 1 := ⟨fun j => k j - 1, fun j => by obtain ⟨i, hi⟩ := hk j; show k j = (k j - 1) + 1; omega⟩
    replace h' : ∀ j, wp (κ j) W m c S (i j + 1) code (q j) L pt := fun j => hi j ▸ h' j
    have ih := wp_joins hκ n i
    cases code with
    | run p =>
      cases p with
      | skip => exact hq none L pt h h'
      | trap | loop | launch => exact h.elim
      | op hd x alt fail =>
        obtain ⟨d, h₁, h₂, h₃, h₄⟩ := h
        refine ⟨d, h₁, h₂, h₃, fun o w st' ho hs => ⟨(h₄ o w st' ho hs).1, ?_⟩⟩
        have hb := (h₄ o w st' ho hs).2
        have hj : ∀ j, match w.1 with
            | .normal => q j none (extend [Rec.of c d o pt.st st'] L) ⟨bind pt.env x w.2, pt.pay, st'⟩
            | .casFailure => wp (κ j) W m c S (i j) (.run alt) (q j) (extend [Rec.of c d o pt.st st'] L) ⟨bind pt.env x w.2, pt.pay, st'⟩ := fun j => by
          obtain ⟨d', g₁, -, -, g₄⟩ := h' j
          cases h₁.symm.trans g₁
          exact (g₄ o w st' ho hs).2
        obtain ⟨e, v⟩ := w
        cases e with
        | normal => exact hq none _ _ hb hj
        | casFailure => exact ih _ _ _ _ hq _ _ hb hj
      | seq p₁ p₂ =>
        refine ih _ _ _ _ (fun w L pt g g' => ?_) _ _ h h'
        cases w with
        | none => exact ih _ _ _ _ hq _ _ g g'
        | some w => exact hq _ _ _ g g'
      | cond t p₁ p₂ =>
        obtain ⟨b, hb, h⟩ := h
        have hj : ∀ j, if b then wp (κ j) W m c S (i j) (.run p₁) (q j) L pt else wp (κ j) W m c S (i j) (.run p₂) (q j) L pt := fun j => by
          obtain ⟨b', hb', g⟩ := h' j
          cases hb.symm.trans hb'; exact g
        refine ⟨b, hb, ?_⟩
        cases b
        · exact ih _ _ _ _ hq _ _ h hj
        · exact ih _ _ _ _ hq _ _ h hj
      | block ℓ x p₁ =>
        refine ih _ _ _ _ (fun w L pt g g' => ?_) _ _ h h'
        cases w with
        | none => exact hq none _ _ g g'
        | some w =>
          by_cases hw : w.target = ℓ
          · simp only [hw, ite_true] at g g' ⊢; exact hq none _ _ g g'
          · simp only [hw, ite_false] at g g' ⊢; exact hq _ _ _ g g'
      | exit w e =>
        obtain ⟨v, h₁, h₂, h₃⟩ := h
        refine ⟨v, h₁, h₂, hq _ _ _ h₃ fun j => ?_⟩
        obtain ⟨v', g₁, g₂, g₃⟩ := h' j
        have : v' = v := by
          cases e with
          | none => rw [h₂ rfl, g₂ rfl]
          | some o => rw [← (h₁ o rfl).1, ← (g₁ o rfl).1]
        subst this; exact g₃
      | call cl => exact hκ cl _ _ _ (hq none) L pt h h'
      | edge w p₁ p₂ => exact ih _ _ _ _ hq _ _ h h'
      | intro x e =>
        obtain ⟨v, L', h₁, h₂, h₃⟩ := h
        refine ⟨v, L', h₁, h₂, hq _ _ _ h₃ fun j => ?_⟩
        obtain ⟨v', L'', g₁, g₂, g₃⟩ := h' j
        cases h₁.symm.trans g₁; cases h₂.symm.trans g₂; exact g₃
      | register a p₁ =>
        obtain ⟨vs, L', h₁, h₂, h₃⟩ := h
        refine ⟨vs, L', h₁, h₂, hq _ _ _ h₃ fun j => ?_⟩
        obtain ⟨vs', L'', g₁, g₂, g₃⟩ := h' j
        cases h₁.symm.trans g₁; cases h₂.symm.trans g₂; exact g₃
      | scope d p₁ =>
        have shuts : ∀ w L' pt', (∃ A L₀, L' = .opened A :: L₀ ∧ A.decl = d ∧ (∀ a ∈ A.acts, Fits S alone (a.body.atEdge w)) ∧ wp κ₀ W m c S n (.close w d ((A.agenda w).map .static)) q₀ (.shut none A (A.agenda w) :: L₀) pt') →
            (∀ j, ∃ A L₀, L' = .opened A :: L₀ ∧ A.decl = d ∧ (∀ a ∈ A.acts, Fits S alone (a.body.atEdge w)) ∧ wp (κ j) W m c S (i j) (.close w d ((A.agenda w).map .static)) (q j) (.shut none A (A.agenda w) :: L₀) pt') →
            ∃ A L₀, L' = .opened A :: L₀ ∧ A.decl = d ∧ (∀ a ∈ A.acts, Fits S alone (a.body.atEdge w)) ∧ wp κ₁ W m c S n (.close w d ((A.agenda w).map .static)) q₁ (.shut none A (A.agenda w) :: L₀) pt' := by
          rintro w L' pt' ⟨A, L₀, rfl, g₁, g₂, g₃⟩ g
          refine ⟨A, L₀, rfl, g₁, g₂, ih _ _ _ _ hq _ _ g₃ fun j => ?_⟩
          obtain ⟨A', L₁, e, -, -, g₄⟩ := g j
          cases e; exact g₄
        cases hu : d.unit with
        | none =>
          simp only [wp, hu] at h h' ⊢
          exact fun x => ih _ _ _ _ shuts _ _ (h x) fun j => h' j x
        | some u =>
          simp only [wp, hu] at h h' ⊢
          obtain ⟨h₀, r, h₁, h₂, h₃, h₄⟩ := h
          refine ⟨h₀, r, h₁, h₂, h₃, fun o w st' ho hs x env a hc => ih _ _ _ _ shuts _ _ (h₄ o w st' ho hs x env a hc) fun j => ?_⟩
          obtain ⟨-, r', g₁, -, -, g₄⟩ := h' j
          cases h₁.symm.trans g₁
          exact g₄ o w st' ho hs x env a hc
    | close w d T =>
      cases T with
      | nil =>
        obtain ⟨A, L₀, rfl, h₁, h₂⟩ := h
        have hj : ∀ j, match A.unit with
            | none => q j w L₀ ⟨unbind pt.env (A.binds ++ d.names), pt.pay, pt.st⟩
            | some u => W.ok c (.free u) (W.frees d) pt ∧ Legal c (.free u.root u.auth : Demand Θ) pt.st ∧ ∀ o w' st', Succ c (.free u.root u.auth : Demand Θ) pt.st o w' st' →
                q j w (extend [Rec.of c (.free u.root u.auth) o pt.st st'] L₀) ⟨unbind pt.env (A.binds ++ d.names), pt.pay, st'⟩ := fun j => by
          obtain ⟨A', L₁, e, -, g⟩ := h' j
          cases e; exact g
        refine ⟨A, L₀, rfl, h₁, ?_⟩
        cases hu : A.unit with
        | none => simp only [hu] at h₂ hj ⊢; exact hq _ _ _ h₂ hj
        | some u => simp only [hu] at h₂ hj ⊢; exact ⟨h₂.1, h₂.2.1, fun o w' st' hs => hq _ _ _ (h₂.2.2 o w' st' hs) fun j => (hj j).2.2 o w' st' hs⟩
      | cons x T =>
        cases x with
        | fin e =>
          obtain ⟨A, t, L₀, rfl, h₁, h₂, h₃, r, h₄, h₅, h₆⟩ := h
          refine ⟨A, t, L₀, rfl, h₁, h₂, h₃, r, h₄, h₅, fun o w' st' ho hs => ih _ _ _ _ hq _ _ (h₆ o w' st' ho hs) fun j => ?_⟩
          obtain ⟨A', t', L₁, e', -, -, -, r', g₄, -, g₆⟩ := h' j
          cases e'; cases h₄.symm.trans g₄
          exact g₆ o w' st' ho hs
        | act a =>
          obtain ⟨A, a', t, L₀, rfl, h₁, h₂, h₃, h₄⟩ := h
          refine ⟨A, a', t, L₀, rfl, h₁, h₂, h₃, ih _ _ _ (fun j => fun
            | none => fun L' pt' => ∃ A' v t' L₁, L' = .shut v A' t' :: L₁ ∧ A'.decl = d ∧ t'.map .static = T ∧ wp (κ j) W m c S (i j) (.close w d T) (q j) (.shut none A' t' :: L₁) ⟨pt'.env, v, pt'.st⟩
            | some _ => fun _ _ => False) (fun w L pt g g' => ?_) _ _ h₄ fun j => ?_⟩
          · cases w with
            | none =>
              obtain ⟨A₁, v, t₁, L₁, rfl, k₁, k₂, k₃⟩ := g
              refine ⟨A₁, v, t₁, L₁, rfl, k₁, k₂, ih _ _ _ _ hq _ _ k₃ fun j => ?_⟩
              obtain ⟨A₂, v₂, t₂, L₂, e, -, -, l₃⟩ := g' j
              cases e; exact l₃
            | some w => exact g.elim
          · obtain ⟨A', a'', t', L₁, e, -, -, -, g₄⟩ := h' j
            cases e; exact g₄

/-- A precondition is monotone in the exits and in the reading of the calls. -/
theorem wp_mono (hκ : ∀ cl (Q Q' : Fact Θ), (∀ L pt, Q L pt → Q' L pt) → ∀ L pt, κ₀ cl Q L pt → κ₁ cl Q' L pt) {n : Nat} {code : Code Θ Empty} {q q' : Option Way → Fact Θ} (hq : ∀ w L pt, q w L pt → q' w L pt) {L : List (Layer Θ Empty)}
    {pt : Point} (h : wp κ₀ W m c S n code q L pt) : wp κ₁ W m c S n code q' L pt :=
  wp_joins (J := Empty) (κ := fun j => j.elim) (fun cl Q₀ Q₁ _ h L pt g _ => hκ cl Q₀ Q₁ (fun L pt g => h L pt g fun j => j.elim) L pt g) n (fun j => j.elim) code q q' (fun j => j.elim) (fun w L pt g _ => hq w L pt g) L pt h fun j => j.elim

end

end Ern.Corpus.ControlFlow.Points
