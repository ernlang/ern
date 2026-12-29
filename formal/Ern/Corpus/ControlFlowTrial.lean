import Ern.Corpus.ControlFlowExact
import Ern.Corpus.ControlFlowComplete
import Ern.Corpus.ControlFlowForce

/-!
# Control flow corpus: the evaluation of a precondition (test module)

The precondition of `wp` is evaluated on a given state, for the contracts of the witnesses: `chk` follows each successful observation of each request, both answers of a comparison included, and says whether what is asked is legal, covered and disciplined, and
whether each exit satisfies its fact. A call is evaluated in the same way (`call`), up to a depth.

* `bare`: the layers without the identities of their activations, which are arbitrary, nor the observed values of their history, which a comparison leaves arbitrary;
* `Verdicts`: what an evaluation gives, one part for each answer of an exchange; `Verdicts.along` evaluates those that start by given answers, so that each execution can be checked apart;
* `chk_sound`: what `chk` accepts satisfies `wp`;
* `accepted_of_trial`: a program whose start and entry are accepted by the evaluation is accepted by the judgment.

The evaluation decides nothing about a program: it proves its acceptance or says nothing. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Points

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable {Θ : Contracts}

/-! ## The layers without their arbitrary parts -/

/-- An operation without its observed values. -/
def _root_.Ern.ControlFlow.Rec.bare (x : Rec Θ Empty) : Rec Θ Empty := match x.act with
  | .op c d _ _ n => ⟨.op c d .none [] n, x.pre, x.post⟩
  | _ => x

/-- The operation of the demand `d`, without its observed values. -/
def mark (d : Demand Θ) (st st' : Shared) : Rec Θ Empty := ⟨.op 0 (.core d) .none [] (d.fresh st.S), st, st'⟩

def bareA (A : Activation Θ Empty) : Activation Θ Empty := { A with id := 0 }

/-- A layer without the identity of its activation, nor the observed values of its history. -/
def bare : Layer Θ Empty → Layer Θ Empty
  | .opened A => .opened (bareA A)
  | .shut v A t => .shut v (bareA A) t
  | .entered h => .entered (h.map .bare)

/-- What the code below an activation leaves as it is in its layers: the declarations, and the rest of the suspended closings. -/
def core : Layer Θ Empty → Option (ScopeDecl × List (Todo Θ Empty))
  | .opened A => some (A.decl, [])
  | .shut _ A t => some (A.decl, t.map .static)
  | .entered _ => none

def Keeps (L L' : List (Layer Θ Empty)) : Prop := L'.map core = L.map core

theorem Keeps.refl (L : List (Layer Θ Empty)) : Keeps L L := rfl
theorem Keeps.trans {L L' L'' : List (Layer Θ Empty)} (h : Keeps L L') (h' : Keeps L' L'') : Keeps L L'' := Eq.trans h' h
theorem Keeps.tail {l l' : Layer Θ Empty} {L L' : List (Layer Θ Empty)} (h : Keeps (l :: L) (l' :: L')) : Keeps L L' := (List.cons.inj h).2
theorem Keeps.head {l l' : Layer Θ Empty} {L L' : List (Layer Θ Empty)} (h : Keeps (l :: L) (l' :: L')) : core l' = core l := (List.cons.inj h).1

theorem keeps_extend (h : Past Θ Empty) : ∀ L : List (Layer Θ Empty), Keeps L (extend h L)
  | [] => rfl
  | .entered _ :: _ => rfl
  | .opened _ :: L | .shut _ _ _ :: L => congrArg (List.cons _) (keeps_extend h L)

theorem bare_extend (h : Past Θ Empty) : ∀ L : List (Layer Θ Empty), (extend h L).map bare = extend (h.map .bare) (L.map bare)
  | [] => rfl
  | .entered _ :: _ => by simp [extend, bare]
  | .opened _ :: L | .shut _ _ _ :: L => congrArg (List.cons _) (bare_extend h L)

theorem bare_of (d : Demand Θ) (o : Obs) (st st' : Shared) : [Rec.of (X := Empty) 0 d o st st'].map .bare = [mark d st st'] := rfl

theorem bare_onLayers {f : Activation Θ Empty → Activation Θ Empty} (hf : ∀ A, bareA (f A) = f (bareA A)) (hd : ∀ A, (f A).decl = A.decl) : ∀ {L L' : List (Layer Θ Empty)}, onLayers f (L.map bare) = some L' →
    ∃ L'', onLayers f L = some L'' ∧ L''.map bare = L' ∧ Keeps L L''
  | [], _, h => by cases h
  | .entered _ :: _, _, h | .shut _ _ _ :: _, _, h => by cases h
  | .opened A :: L, L', h => by
    have h : (if A.decl.region then (onLayers f (L.map bare)).map (.opened (bareA A) :: ·) else some (.opened (f (bareA A)) :: L.map bare)) = some L' := h
    unfold onLayers
    split at h
    · rename_i hr
      obtain ⟨L₁, h₁, rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨L₂, h₂, rfl, h₃⟩ := bare_onLayers hf hd h₁
      exact ⟨.opened A :: L₂, by rw [ite_eq_left hr, h₂]; rfl, rfl, congrArg (List.cons _) h₃⟩
    · rename_i hr
      cases h
      exact ⟨.opened (f A) :: L, by rw [ite_eq_right hr], by rw [List.map_cons, ← hf]; rfl, by unfold Keeps; simp [core, hd]⟩

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-! ## Values in evaluated form -/

instance {α β : Type} [Force α] [Force β] : Force (α × β) where
  force p k := match p with
    | (a, b) => force a fun a => force b fun b => k (a, b)
  eq p _ := by cases p; simp [Force.eq]

instance : Force LVal where
  force v k := match v with
    | .data l => force l fun l => k (.data l)
    | .desig a p => force a fun a => force p fun p => k (.desig a p)
    | .desigs l => force l fun l => k (.desigs l)
  eq v _ := by cases v <;> simp [Force.eq]

instance : Force Entering where
  force t k := match t with
    | ⟨a, b, c⟩ => force a fun a => force b fun b => force c fun c => k ⟨a, b, c⟩
  eq t _ := by cases t; simp [Force.eq]

instance : Force UnitRef where
  force u k := match u with
    | ⟨a, b, c⟩ => force a fun a => force b fun b => force c fun c => k ⟨a, b, c⟩
  eq u _ := by cases u; simp [Force.eq]

instance {Θ : Contracts} : Force (Demand Θ) where
  force d k := match d with
    | .value τ v => force v fun v => k (.value τ v)
    | .pure f args => force args fun args => k (.pure f args)
    | .readV a p => force a fun a => force p fun p => k (.readV a p)
    | .follow a p s => force a fun a => force p fun p => k (.follow a p s)
    | .write a p vs => force a fun a => force p fun p => force vs fun vs => k (.write a p vs)
    | .endV p => force p fun p => k (.endV p)
    | .cas a p sc fl q e n => force a fun a => force p fun p => force e fun e => force n fun n => k (.cas a p sc fl q e n)
    | .derive a p m => force a fun a => force p fun p => force m fun m => k (.derive a p m)
    | .release a => force a fun a => k (.release a)
    | .transfer a p b q => force a fun a => force p fun p => force b fun b => force q fun q => k (.transfer a p b q)
    | .depend a q x => force a fun a => force q fun q => force x fun x => k (.depend a q x)
    | .install x a p => force x fun x => force a fun a => force p fun p => k (.install x a p)
    | .alloc p o s => force p fun p => force o fun o => force s fun s => k (.alloc p o s)
    | .free p a => force p fun p => force a fun a => k (.free p a)
    | .enter ps s => force ps fun ps => force s fun s => k (.enter ps s)
    | d => k d
  eq d _ := by cases d <;> simp [Force.eq]

/-! ## The answers -/

/-- What an evaluation gives: a verdict, or one evaluation for each answer of an exchange. -/
inductive Verdicts where
  | leaf (b : Bool)
  | fork (yes no : Verdicts)

namespace Verdicts

def all : Verdicts → Bool
  | .leaf b => b
  | .fork l r => l.all && r.all

/-- The evaluation goes on if `b` holds. -/
def guard (b : Bool) (t : Verdicts) : Verdicts := match b with
  | true => t
  | false => .leaf false

theorem all_guard {b : Bool} {t : Verdicts} : (guard b t).all = true ↔ b = true ∧ t.all = true := by cases b <;> simp [guard, all]
theorem all_fork {l r : Verdicts} : (fork l r).all = true ↔ l.all = true ∧ r.all = true := by simp [all]
theorem all_leaf {b : Bool} : (leaf b).all = b := rfl

/-- The evaluation of the executions whose first answers are `a`. -/
def along : List Bool → Verdicts → Bool
  | [], t => t.all
  | _ :: _, .leaf b => b
  | true :: a, .fork l _ => along a l
  | false :: a, .fork _ r => along a r

/-- Each answer is evaluated apart. -/
theorem along_both : ∀ (a : List Bool) {t : Verdicts}, along (a ++ [true]) t = true → along (a ++ [false]) t = true → along a t = true
  | [], .leaf _, h, _ => h
  | [], .fork _ _, h, h' => all_fork.2 ⟨h, h'⟩
  | true :: _, .leaf _, h, _ | false :: _, .leaf _, h, _ => h
  | true :: a, .fork _ _, h, h' | false :: a, .fork _ _, h, h' => along_both a h h'

theorem all_of {t : Verdicts} (h : along [] t = true) : t.all = true := h

end Verdicts

open Verdicts (guard)

/-! ## The requests -/

/-- An evaluated fact. -/
abbrev Trial (at4 : List Nat) (sat : Sat) (ends : EndPoint → EndPart → Boundary → Prop) := List (Layer (capΘ at4 sat ends) Empty) → Point → Verdicts

def vacant (st : Shared) : Bool := match st.L with
  | ⟨[], []⟩ => true
  | _ => false

theorem vacant_eq {st : Shared} (h : vacant st = true) : st.L = ⟨[], []⟩ := by
  unfold vacant at h; split at h
  · assumption
  · cases h

def Watching.okay (W : Watching (capΘ at4 sat ends)) (k : Ask (capΘ at4 sat ends) Empty) (Rs : Routes) (pt : Point) : Bool := match W.dest with
  | none => true
  | some r => decide (Disciplined r (pt.st.S.view 0) pt.env k Rs)

theorem Watching.okay_ok {W : Watching (capΘ at4 sat ends)} {k : Ask (capΘ at4 sat ends) Empty} {Rs : Routes} {pt : Point} (h : W.okay k Rs pt = true) : W.ok 0 k Rs pt := by
  intro r hr
  unfold Watching.okay at h
  rw [Option.mem_def.1 hr] at h
  exact of_decide_eq_true h

/-- The only observation of a request that has one: none, or the contents of an ordinary leaf. -/
def sight (d : Demand (capΘ at4 sat ends)) (st : Shared) : Obs := match d with
  | .readV _ p | .follow _ p _ => .content ((region st.S p).filterMap st.V)
  | _ => .none

/-- What follows a request with one observation, on its success. -/
def after (d : Demand (capΘ at4 sat ends)) (st : Shared) (k : Option LVal → Shared → Verdicts) : Verdicts :=
  guard (decide (Sole d st (sight d st))) <| match result st.S d (sight d st) with
    | (.normal, v) => force v fun v => force (effect 0 d (sight d st) st) (k v)
    | (.casFailure, _) => .leaf false

theorem after_sound {m : Mach} {d : Demand (capΘ at4 sat ends)} {st : Shared} {k : Option LVal → Shared → Verdicts} (h : (after d st k).all = true) {o : Obs} {w : Edge × Option LVal} {st' : Shared} (ho : Adm m d st o) (hs : Succ 0 d st o w st') :
    w.1 = .normal ∧ (k w.2 st').all = true := by
  simp only [after, Verdicts.all_guard, decide_eq_true_eq] at h
  obtain ⟨h₁, h₂⟩ := h
  cases h₁.eq ho
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  cases hr : result st.S d (sight d st) with
  | mk e v =>
    rw [hr] at h₂
    cases e with
    | casFailure => cases h₂
    | normal => exact ⟨rfl, (congrArg Verdicts.all ((Force.eq v _).trans (Force.eq (effect 0 d (sight d st) st) (k v)))).symm.trans h₂⟩

/-! ## The evaluation of a code -/

/-- The plan is one of those of `wp` (`Fits`), evaluated. -/
def fitting (S : Nat → Bool) : (Option Way → Bool) → Plan (capΘ at4 sat ends) Empty → Bool
  | A, .skip | A, .intro _ _ | A, .register _ _ => A none
  | _, .trap => true
  | A, .op _ _ p _ => A none && fitting S A p
  | A, .seq p q => fitting S (fun | none => true | some w => A (some w)) p && fitting S A q
  | A, .cond _ p q => fitting S A p && fitting S A q
  | _, .loop _ | _, .launch _ _ => false
  | A, .block ℓ _ p => A none && fitting S (fun | none => true | some w => decide (w.target = ℓ) || A (some w)) p
  | A, .exit w _ => A (some w)
  | A, .call cl => A none && match cl.fn with | .code f => S f | .held _ _ => false
  | A, .edge _ _ q => fitting S A q
  | A, .scope _ p => fitting S A p

theorem calls_fits {S : Nat → Bool} {S' : Nat → Prop} (hS : ∀ f, S f = true → S' f) {fn : Callee} (h : (match fn with | .code f => S f | .held _ _ => false) = true) : Calls₀ S' fn := by
  cases fn with
  | code f => exact hS f h
  | held => cases h

theorem calls_rebase {S : Nat → Prop} {a b : Nat} {fn : Callee} : Calls₀ S (fn.rebase a b) ↔ Calls₀ S fn := by cases fn <;> exact Iff.rfl

theorem fitting_fits {S : Nat → Bool} {S' : Nat → Prop} (hS : ∀ f, S f = true → S' f) : ∀ (p : Plan (capΘ at4 sat ends) Empty) {A : Option Way → Bool}, fitting S A p = true → Fits S' A p
  | .skip, _, h | .intro _ _, _, h | .register _ _, _, h | .exit _ _, _, h => h
  | .trap, _, _ => trivial
  | .op hd _ p _, _, h => by
    simp only [fitting, Bool.and_eq_true] at h
    exact ⟨h.1, fun y _ _ => y.elim, fitting_fits hS p h.2⟩
  | .seq p q, _, h | .cond _ p q, _, h => by simp only [fitting, Bool.and_eq_true] at h; exact ⟨fitting_fits hS p h.1, fitting_fits hS q h.2⟩
  | .loop _, _, h | .launch _ _, _, h => by cases h
  | .block _ _ p, _, h => by simp only [fitting, Bool.and_eq_true] at h; exact ⟨h.1, fitting_fits hS p h.2⟩
  | .call _, _, h => by simp only [fitting, Bool.and_eq_true] at h; exact ⟨h.1, calls_fits hS h.2⟩
  | .edge _ _ q, _, h | .scope _ q, _, h => fitting_fits hS q h

section
variable [∀ e p k, Decidable (ends e p k)]

/-- The legality of a request, evaluated. -/
def lawful (d : Demand (capΘ at4 sat ends)) (st : Shared) : Bool := vacant st && decide (Check 0 d st.S st.V) && decide (EndsMet 0 d st)

theorem lawful_legal {d : Demand (capΘ at4 sat ends)} {st : Shared} (h : lawful d st = true) : Legal 0 d st := by
  simp only [lawful, Bool.and_eq_true, decide_eq_true_eq] at h
  exact legal_of_checks (vacant_eq h.1.1) h.1.2 h.2

variable [∀ p ls s, Decidable (sat p ls s)]

section
variable (κ : Call → Trial at4 sat ends → Trial at4 sat ends) (W : Watching (capΘ at4 sat ends)) (S : Nat → Bool)

/-- The evaluation of `wp`, on a plan, or on the rest of the closing of the innermost activation by the way `w`. -/
def chk : Nat → Plan (capΘ at4 sat ends) Empty ⊕ Option Way → (Option Way → Trial at4 sat ends) → Trial at4 sat ends
  | 0, _, _ => fun _ _ => .leaf false
  | n + 1, .inl p, q => match p with
    | .skip => q none
    | .trap | .loop _ | .launch _ _ => fun _ _ => .leaf false
    | .op h x alt _ => fun L pt => match h.request pt.env with
      | some (.core d) => force d fun d => guard (lawful d pt.st && W.okay (.head h) (W.routes (.head h)) pt && decide (Covered _ pt.st.S d)) <| match d with
        | .cas _ _ _ _ _ e _ => guard x.isNone <| .fork (force (effect 0 d (.cas e true) pt.st) fun st' => q none (extend [mark d pt.st st'] L) ⟨pt.env, pt.pay, st'⟩)
            (force (effect 0 d (.cas 0 false) pt.st) fun st' => chk n (.inl alt) q (extend [mark d pt.st st'] L) ⟨pt.env, pt.pay, st'⟩)
        | _ => after d pt.st fun v st' => q none (extend [mark d pt.st st'] L) ⟨bind pt.env x v, pt.pay, st'⟩
      | _ => .leaf false
    | .seq p₁ p₂ => chk n (.inl p₁) (fun | none => chk n (.inl p₂) q | some w => q (some w))
    | .cond t p₁ p₂ => fun L pt => match testOf pt.env t with
      | some b => if b then chk n (.inl p₁) q L pt else chk n (.inl p₂) q L pt
      | none => .leaf false
    | .block ℓ x p₁ => chk n (.inl p₁) (fun | none => q none | some w => if w.target = ℓ then fun L pt => q none L ⟨bind pt.env x pt.pay, none, pt.st⟩ else q (some w))
    | .exit w e => fun L pt => match e with
      | none => q (some w) L ⟨pt.env, none, pt.st⟩
      | some o => match o.eval pt.env with
        | none => .leaf false
        | some v => force v fun v => q (some w) L ⟨pt.env, some v, pt.st⟩
    | .call cl => κ cl (q none)
    | .edge _ _ p₂ => chk n (.inl p₂) q
    | .intro x e => fun L pt => match e.eval pt.env, onLayers (·.introduce x) L with
      | some v, some L' => force v fun v => q none L' ⟨bind pt.env (some x) (some v), pt.pay, pt.st⟩
      | _, _ => .leaf false
    | .register a p₁ => fun L pt => match capture pt.env a.prep with
      | some vs => force vs fun vs => match onLayers (·.enroll ⟨a, vs, p₁⟩) L with
        | some L' => q none L' pt
        | none => .leaf false
      | none => .leaf false
    | .scope d p₁ => fun L pt =>
        let shut : Option Way → Trial at4 sat ends := fun w L' pt' => match L' with
          | .opened A :: L₀ => guard (A.acts.all fun a => fitting S alone (a.body.atEdge w)) <| chk n (.inr w) q (.shut none A (A.agenda w) :: L₀) pt'
          | _ => .leaf false
        match d.unit with
        | none => chk n (.inl p₁) shut (.opened ⟨0, d, none, [], []⟩ :: L) pt
        | some u => guard (W.okay (.unit u) (W.routes (.unit u)) pt) <| match u.request pt.env with
          | some r => force r fun r => guard (lawful r pt.st && decide (Provided 0 r pt.st.S)) <| after r pt.st fun v st' => match (⟨0, d, none, [], []⟩ : Activation (capΘ at4 sat ends) Empty).created pt.env v with
            | some (env, a) => force a fun a => chk n (.inl p₁) shut (.opened ⟨0, d, some a, [], []⟩ :: extend [mark r pt.st st'] L) ⟨env, pt.pay, st'⟩
            | none => .leaf true
          | none => .leaf false
  | n + 1, .inr w, q => fun L pt => match L with
    | .shut none A (.fin e :: t) :: L₀ => guard (W.okay (.head (.fin e)) (W.routes (.head (.fin e))) pt) <| match e.request pt.env with
      | some r => force r fun r => guard (lawful r pt.st) <| after r pt.st fun _ st' => chk n (.inr w) q (.shut none A t :: extend [mark r pt.st st'] L₀) ⟨pt.env, pt.pay, st'⟩
      | none => .leaf false
    | .shut none A (.act a :: t) :: L₀ => chk n (.inl (.scope a.decl.region (a.body.atEdge w))) (fun
        | none => fun L' pt' => match L' with
          | .shut v A' t' :: L₁ => chk n (.inr w) q (.shut none A' t' :: L₁) ⟨pt'.env, v, pt'.st⟩
          | _ => .leaf false
        | some _ => fun _ _ => .leaf false) (.shut pt.pay A t :: L₀) ⟨install pt.env a.vals, none, pt.st⟩
    | .shut none A [] :: L₀ => match A.unit with
      | none => q w L₀ ⟨unbind pt.env (A.binds ++ A.decl.names), pt.pay, pt.st⟩
      | some u => guard (W.okay (.free u) (W.frees A.decl) pt && lawful (.free u.root u.auth : Demand (capΘ at4 sat ends)) pt.st) <|
          force (effect 0 (.free u.root u.auth : Demand (capΘ at4 sat ends)) .none pt.st) fun st' => q w (extend [mark (.free u.root u.auth) pt.st st'] L₀) ⟨unbind pt.env (A.binds ++ A.decl.names), pt.pay, st'⟩
    | _ => .leaf false

end

/-! ## Its correctness -/

/-- The evaluated fact `k` says `q` on the layers that keep those of `L`. -/
def Truth (L : List (Layer (capΘ at4 sat ends) Empty)) (k : Trial at4 sat ends) (q : Fact (capΘ at4 sat ends)) : Prop := ∀ L' pt, Keeps L L' → (k (L'.map bare) pt).all = true → q L' pt

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
theorem Truth.mono {L L' : List (Layer (capΘ at4 sat ends) Empty)} {k : Trial at4 sat ends} {q : Fact (capΘ at4 sat ends)} (h : Truth L k q) (hk : Keeps L L') : Truth L' k q := fun _ _ h' => h _ _ (hk.trans h')

variable {κB : Call → Trial at4 sat ends → Trial at4 sat ends} {κ : Call → Fact (capΘ at4 sat ends) → Fact (capΘ at4 sat ends)} {W : Watching (capΘ at4 sat ends)} {SB : Nat → Bool} {S : Nat → Prop} {m : Mach}

/-- **What the evaluation accepts satisfies the precondition**, if it is so for the reading of the calls. -/
theorem chk_sound (hκ : ∀ cl k q L, Truth L k q → ∀ pt, (κB cl k (L.map bare) pt).all = true → κ cl q L pt) (hS : ∀ f, SB f = true → S f) : ∀ n,
    (∀ p k q L, (∀ w, Truth L (k w) (q w)) → ∀ pt, (chk κB W SB n (.inl p) k (L.map bare) pt).all = true → wp κ W m 0 S n (.run p) q L pt) ∧
    ∀ w A (t : List (Todo (capΘ at4 sat ends) Empty)) L k q, (∀ w, Truth L (k w) (q w)) → ∀ pt, (chk κB W SB n (.inr w) k (.shut none (bareA A) t :: L.map bare) pt).all = true →
      wp κ W m 0 S n (.close w A.decl (t.map .static)) q (.shut none A t :: L) pt
  | 0 => ⟨(fun _ _ _ _ _ _ h => by cases h), (fun _ _ _ _ _ _ _ _ h => by cases h)⟩
  | n + 1 => by
    obtain ⟨ih, ih'⟩ := chk_sound hκ hS n
    -- the layers after an operation
    have grown : ∀ {k : Trial at4 sat ends} {q : Fact (capΘ at4 sat ends)} {L : List (Layer (capΘ at4 sat ends) Empty)}, Truth L k q → ∀ d o st st' pt, (k (extend [mark d st st'] (L.map bare)) pt).all = true → q (extend [Rec.of 0 d o st st'] L) pt :=
      fun hq d o st st' pt h => hq _ _ (keeps_extend _ _) (by rw [bare_extend, bare_of]; exact h)
    refine ⟨fun p k q L hq pt h => ?_, fun w A t L k q hq pt h => ?_⟩
    · cases p with
      | skip => exact hq none _ _ (.refl _) h
      | trap | loop _ | launch => cases h
      | op hd x alt fail =>
        simp only [chk] at h
        split at h
        · rename_i d hd'
          rw [Force.eq] at h
          simp only [Verdicts.all_guard, Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
          refine ⟨d, hd', lawful_legal h₁, W.okay_ok h₂, fun o w st' ho hs => ⟨h₃, ?_⟩⟩
          split at h₄
          · rename_i a p sc fl cmp e nv
            simp only [Verdicts.all_guard, Verdicts.all_fork, Force.eq, Option.isNone_iff_eq_none] at h₄
            obtain ⟨rfl, h₅, h₆⟩ := h₄
            obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
            cases o with
            | cas v b =>
              cases b with
              | true =>
                have : e = v := ho.2.2.1 rfl
                subst this
                exact grown (hq none) _ _ _ _ _ h₅
              | false => exact ih _ _ _ _ (fun w => (hq w).mono (keeps_extend _ _)) _ (by rw [bare_extend, bare_of]; exact h₆)
            | _ => exact ho.1.elim
          · obtain ⟨h₅, h₆⟩ := after_sound h₄ ho hs
            rw [h₅]
            exact grown (hq none) _ _ _ _ _ h₆
        · cases h
      | seq p₁ p₂ =>
        refine ih _ _ _ _ (fun w => ?_) pt h
        cases w with
        | none => exact fun L' pt' hk h => ih _ _ _ _ (fun w => (hq w).mono hk) pt' h
        | some w => exact hq (some w)
      | cond t p₁ p₂ =>
        simp only [chk] at h
        split at h
        · rename_i b hb
          refine ⟨b, hb, ?_⟩
          cases b
          · exact ih _ _ _ _ hq pt h
          · exact ih _ _ _ _ hq pt h
        · cases h
      | block ℓ x p₁ =>
        refine ih _ _ _ _ (fun w => ?_) pt h
        cases w with
        | none => exact hq none
        | some w =>
          intro L' pt' hk h
          by_cases hw : w.target = ℓ
          · simp only [hw, ite_true] at h ⊢; exact hq none _ _ hk h
          · simp only [hw, ite_false] at h ⊢; exact hq _ _ _ hk h
      | exit w e =>
        cases e with
        | none => exact ⟨none, nofun, fun _ => rfl, hq _ _ _ (.refl _) h⟩
        | some o =>
          simp only [chk] at h
          split at h
          · cases h
          · rename_i v hv
            rw [Force.eq] at h
            exact ⟨some v, fun o' ho => by cases ho; exact ⟨hv, nofun⟩, nofun, hq _ _ _ (.refl _) h⟩
      | call cl => exact hκ cl _ _ _ (hq none) pt h
      | edge w p₁ p₂ => exact ih _ _ _ _ hq pt h
      | intro x e =>
        simp only [chk] at h
        split at h
        · rename_i v L' hv hL
          rw [Force.eq] at h
          obtain ⟨L'', h₁, rfl, h₂⟩ := bare_onLayers (f := (·.introduce x)) (fun _ => rfl) (fun _ => rfl) hL
          exact ⟨v, L'', hv, h₁, hq none _ _ h₂ h⟩
        · cases h
      | register a p₁ =>
        simp only [chk] at h
        split at h
        · rename_i vs hv
          rw [Force.eq] at h
          split at h
          · rename_i L' hL
            obtain ⟨L'', h₁, rfl, h₂⟩ := bare_onLayers (f := (·.enroll ⟨a, vs, p₁⟩)) (fun _ => rfl) (fun _ => rfl) hL
            exact ⟨vs, L'', hv, h₁, hq none _ _ h₂ h⟩
          · cases h
        · cases h
      | scope d p₁ =>
        have shuts : ∀ {A₀ : Activation (capΘ at4 sat ends) Empty} {L₀ : List (Layer (capΘ at4 sat ends) Empty)} (w : Option Way), A₀.decl = d → Keeps L L₀ → Truth (.opened A₀ :: L₀) (fun L' pt' => match L' with
              | .opened A :: L₀ => guard (A.acts.all fun a => fitting SB alone (a.body.atEdge w)) <| chk κB W SB n (.inr w) k (.shut none A (A.agenda w) :: L₀) pt'
              | _ => .leaf false)
            (fun L' pt' => ∃ A L₀, L' = .opened A :: L₀ ∧ A.decl = d ∧ (∀ a ∈ A.acts, Fits S alone (a.body.atEdge w)) ∧ wp κ W m 0 S n (.close w d ((A.agenda w).map .static)) q (.shut none A (A.agenda w) :: L₀) pt') := by
          intro A₀ L₀ w hA hL L' pt' hk h
          cases L' with
          | nil => cases h
          | cons l L' =>
            cases l with
            | shut | entered => cases h
            | opened A =>
              have h : (guard (A.acts.all fun a => fitting SB alone (a.body.atEdge w)) <| chk κB W SB n (.inr w) k (.shut none (bareA A) (A.agenda w) :: L'.map bare) pt').all = true := h
              simp only [Verdicts.all_guard, List.all_eq_true] at h
              have hd : A.decl = d := by
                have : some (A.decl, []) = some (A₀.decl, ([] : List (Todo (capΘ at4 sat ends) Empty))) := hk.head
                exact (Prod.mk.inj (Option.some.inj this)).1.trans hA
              refine ⟨A, L', rfl, hd, fun a ha => fitting_fits hS _ (h.1 a ha), ?_⟩
              rw [← hd]
              exact ih' _ _ _ _ _ _ (fun w => (hq w).mono (hL.trans hk.tail)) _ h.2
        simp only [chk] at h
        cases hu : d.unit with
        | none =>
          simp only [wp, hu] at h ⊢
          exact fun i => ih _ _ _ _ (fun w => shuts w rfl (.refl _)) pt h
        | some u =>
          simp only [wp, hu] at h ⊢
          simp only [Verdicts.all_guard] at h
          obtain ⟨h₁, h⟩ := h
          split at h
          · rename_i r hr
            rw [Force.eq] at h
            simp only [Verdicts.all_guard, Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨⟨h₂, h₃⟩, h₄⟩ := h
            refine ⟨W.okay_ok h₁, r, hr, lawful_legal h₂, h₃.not_fails, fun o w st' ho hs i env a hc => ?_⟩
            obtain ⟨-, h₅⟩ := after_sound h₄ ho hs
            have hc : (⟨0, d, none, [], []⟩ : Activation (capΘ at4 sat ends) Empty).created pt.env w.2 = some (env, a) := hc
            rw [hc] at h₅
            replace h₅ := (congrArg Verdicts.all (Force.eq a _)).symm.trans h₅
            refine ih _ _ _ _ (fun w => shuts w rfl (keeps_extend _ _)) _ ?_
            rw [List.map_cons, bare_extend, bare_of]; exact h₅
          · cases h
    · cases t with
      | nil =>
        simp only [chk] at h
        refine ⟨A, L, rfl, rfl, ?_⟩
        cases hu : A.unit with
        | none => rw [show (bareA A).unit = none from hu] at h; exact hq w _ _ (.refl _) h
        | some u =>
          rw [show (bareA A).unit = some u from hu] at h
          simp only [Verdicts.all_guard, Bool.and_eq_true, Force.eq] at h
          refine ⟨W.okay_ok h.1.1, lawful_legal h.1.2, fun o w' st' hs => ?_⟩
          have hsh := hs.1
          cases (show o = .none from hsh)
          obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
          exact grown (hq w) _ _ _ _ _ h.2
      | cons x t =>
        cases x with
        | fin e =>
          simp only [chk, Verdicts.all_guard] at h
          obtain ⟨h₁, h⟩ := h
          split at h
          · rename_i r hr
            rw [Force.eq] at h
            simp only [Verdicts.all_guard] at h
            refine ⟨A, t, L, rfl, rfl, rfl, W.okay_ok h₁, r, hr, lawful_legal h.1, fun o w' st' ho hs => ?_⟩
            obtain ⟨-, h₂⟩ := after_sound h.2 ho hs
            refine ih' _ _ _ _ _ _ (fun w => (hq w).mono (keeps_extend _ _)) _ ?_
            rw [bare_extend, bare_of]; exact h₂
          · cases h
        | act a =>
          simp only [chk] at h
          refine ⟨A, a, t, L, rfl, rfl, rfl, rfl, ih _ _ _ (.shut pt.pay A t :: L) (fun w' => ?_) _ h⟩
          cases w' with
          | some => exact fun _ _ _ h => by cases h
          | none =>
            intro L' pt' hk h
            cases L' with
            | nil => cases h
            | cons l L' =>
              cases l with
              | opened | entered => cases h
              | shut v A' t' =>
                have he : some (A'.decl, t'.map .static) = some (A.decl, t.map (Todo.static (Θ := capΘ at4 sat ends) (X := Empty))) := hk.head
                injection he with he
                injection he with h₁ h₂
                refine ⟨A', v, t', L', rfl, h₁, h₂, ?_⟩
                have := ih' w A' t' L' _ _ (fun w => (hq w).mono hk.tail) ⟨pt'.env, v, pt'.st⟩ h
                rw [h₁, h₂] at this; exact this

end

/-! ## The activation of a function (B4.6.1) -/

/-- The shape of a place, evaluated: it is that of the parameter, placed there. -/
def moulded (Pl : List Place) (p : Nat) (s : UnitShape) : Bool := decide (s.OneRoot) && decide (p + s.length ≤ Pl.length ∧ (∀ i ∈ List.range s.length, parentOf Pl (p + i) = (s.up i).map (p + ·)) ∧
  (∀ q ∈ List.range Pl.length, OptP (parentOf Pl q) (fun r => r < q ∧ (p ≤ r → r < p + s.length → p ≤ q ∧ q < p + s.length)) True)) && decide (SameShape Pl p p)

theorem moulded_shaped {Pl : List Place} {p : Nat} {s : UnitShape} (h : moulded Pl p s = true) : Shaped Pl p s := by
  simp only [moulded, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅⟩ := h
  have hlt : ∀ {q r : Nat}, parentOf Pl q = some r → q < Pl.length := fun {q r} h => by
    cases hq : Pl[q]? with
    | none => unfold parentOf at h; rw [hq] at h; cases h
    | some => exact lt_of_getElem? hq
  have key : ∀ q r, parentOf Pl q = some r → r < q ∧ (p ≤ r → r < p + s.length → p ≤ q ∧ q < p + s.length) := fun q r hr => by
    have := h₄ q (List.mem_range.2 (hlt hr))
    rw [hr] at this; exact this
  have hg : Grafted Pl p s := ⟨h₂, fun i hi => h₃ i (List.mem_range.2 hi), fun q r hr h h' => (key q r hr).2 h h'⟩
  have hpos : 0 < s.length := List.length_pos_iff.2 h₁.1
  exact fun P' b hP hb => (graft_moves h₁ hg hb (fun q r hr => (key q r hr).1) (.refl _) hP (by omega)).2 h₅

def holding (S : SC) (b : ReborrowBinding) : Bool := match S.A[b.auth]? with
  | none => false
  | some y => y.active && y.origin.isSome && decide (y.holder = .frame (S.view 0).top) && decide (y.mode = b.mode) && decide ((∀ l ∈ y.footprint, l ∈ region S b.place) ∧ ∀ l ∈ region S b.place, l ∈ y.footprint) &&
      decide (b.place < S.P.length) && b.shape.all (moulded S.P b.place)

theorem holding_holds {S : SC} {b : ReborrowBinding} (h : holding S b = true) : b.Holds S 0 := by
  unfold holding at h
  split at h
  · cases h
  · rename_i y hy
    simp only [Bool.and_eq_true, decide_eq_true_eq, Option.all_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅, h₆⟩, h₇⟩, h₈⟩ := h
    exact ⟨⟨y.footprint, ⟨⟨y, hy, h₁, (fun h => by rw [h] at h₂; cases h₂), h₃, h₄, rfl⟩⟩, fun l => ⟨h₅ l, h₆ l⟩⟩, h₇, fun s hs => moulded_shaped (h₈ s hs)⟩

/-- The public condition of the O6 of a call, evaluated (B4.3; B4.6.3). -/
def admitting (g : Sig) (t : Entering) (st : Shared) : Bool := vacant st && decide (t.Fits g) && (t.bindings g).all (holding st.S) && t.dest.all (fun d => st.S.A.all fun z => decide (z.origin ≠ some d.1)) && decide (EnterCheck st.S 0 (t.ceded g))

theorem admitting_admits {g : Sig} {t : Entering} {st : Shared} (h : admitting g t st = true) : Admits (Θ := capΘ at4 sat ends) g 0 t st := by
  simp only [admitting, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Option.all_eq_true] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  refine ⟨h₂, fun b hb => holding_holds (h₃ b hb), fun d hd => ?_, h₅, fun s => encap_empty (vacant_eq h₁)⟩
  have hb : (⟨d.1, d.2, .modify, g.result⟩ : ReborrowBinding).Holds st.S 0 := holding_holds (h₃ _ (List.mem_append_right _ (by rw [Option.mem_def.1 hd]; exact .head _)))
  exact ⟨hb.1, fun j z hz => h₄ d hd z (List.mem_of_getElem? hz), hb.2.1⟩

/-- The outcome that a state gives (`Sig.Gives`), evaluated. -/
def answer (g : Sig) (t : Entering) (st : Shared) : Option Reply := match g.channel with
  | none => some .returned
  | some h => t.dest.bind fun d => g.result.bind fun s => (s.locate st.S.P d.2 h.disc).bind fun l => (st.V l).bind fun v => if v = h.success then some .success else if v = h.failure then some .failure else none

theorem answer_gives {g : Sig} {t : Entering} {st : Shared} {i : Reply} (h : answer g t st = some i) : g.Gives t st i := by
  unfold answer at h
  cases hc : g.channel with
  | none => rw [hc] at h; cases h; exact (Sig.gives_plain hc).2 rfl
  | some c =>
    rw [hc] at h
    unfold Sig.Gives; rw [hc]
    obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨v, hv, h⟩ := Option.bind_eq_some_iff.1 h
    split at h
    · rename_i hv'; cases h; exact ⟨.success, rfl, d, hd, s, hs, l, hl, v, hv, hv'⟩
    · split at h
      · rename_i hv'; cases h; exact ⟨.failure, rfl, d, hd, s, hs, l, hl, v, hv, hv'⟩
      · cases h

/-- What a return owes besides its relation (`Extra`), evaluated on the operations without their observed values. -/
abbrev More (at4 : List Nat) (sat : Sat) (ends : EndPoint → EndPart → Boundary → Prop) := Func (capΘ at4 sat ends) Empty → Entering → Shared → Reply → Past (capΘ at4 sat ends) Empty → Shared → Bool

section
variable [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)]
variable (Δ : Declared (capΘ at4 sat ends)) (tbl : List (Func (capΘ at4 sat ends) Empty)) (N : Nat) (more : More at4 sat ends)

def leaving (F : Func (capΘ at4 sat ends) Empty) (t : Entering) (R : Reply → Past (capΘ at4 sat ends) Empty → Shared → Verdicts) (h : Past (capΘ at4 sat ends) Empty) (st₁ : Shared) : Verdicts :=
  guard (lawful (.exit : Demand (capΘ at4 sat ends)) st₁) <| force (effect 0 (.exit : Demand (capΘ at4 sat ends)) .none st₁) fun st' => match answer F.sig t st' with
    | some i => R i (h ++ [mark .exit st₁ st']) st'
    | none => .leaf false

def closing (F : Func (capΘ at4 sat ends) Empty) (t : Entering) (st : Shared) (R : Reply → Past (capΘ at4 sat ends) Empty → Shared → Verdicts) : Option Way → Trial at4 sat ends
  | some _ => fun _ _ => .leaf false
  | none => fun L pt => match L with
    | [.entered h] => match F.delivery st.S.A.length st.S.P.length t with
      | none => leaving F t R h pt.st
      | some v => guard (lawful (v.demand : Demand (capΘ at4 sat ends)) pt.st) <| after (v.demand : Demand (capΘ at4 sat ends)) pt.st fun _ st' => leaving F t R (h ++ [mark v.demand pt.st st']) st'
    | _ => .leaf false

/-- The routes of what is asked, from that of each operand: one for each need. -/
def routed (r : Opd → List Opd) : Ask (capΘ at4 sat ends) Empty → Routes
  | .head (.value _ _) | .head (.pure _ _) | .head (.join _) | .head (.ext _ _) | .head (.mutex _) | .call _ _ _ | .launch _ _ => []
  | .head (.readV d) | .head (.follow d _) | .head (.observe d _) | .head (.store d _ _) | .head (.rmw d _ _ _) | .head (.cas d _ _ _ _ _) | .head (.write d _) | .head (.endV d) | .head (.fin (.endV d)) | .head (.depend d _) | .head (.install _ d) | .head (.pin d)
  | .head (.unpin d _) | .head (.derive d _) | .head (.release d) | .head (.fin (.release d)) | .head (.split d _) => [r d]
  | .head (.transfer s d) => [r s, r d]
  | .unit u => [r u.prov, r u.owner]
  | .free _ => [[]]

/-- The declared routes of a call do not depend on the private frame of its callee. -/
def Declared.Uniform (Δ : Declared (capΘ at4 sat ends)) : Prop := (∀ f a p cl g s, Δ.routes f a p (.call cl g s) = Δ.routes f a p (.call cl g [])) ∧ ∀ cl g s, Δ.entry.1 (.call cl g s) = Δ.entry.1 (.call cl g [])

/-- The functions of the table, by their names. -/
def known (f : Nat) : Bool := (tbl.find? fun F => decide (F.name = f)).isSome

/-- `Act`, evaluated. -/
def acting (κ : Watching (capΘ at4 sat ends) → Call → Trial at4 sat ends → Trial at4 sat ends) (F : Func (capΘ at4 sat ends) Empty) (t : Entering) (st : Shared) (R : Reply → Past (capΘ at4 sat ends) Empty → Shared → Verdicts) : Verdicts :=
  force st.S.A.length fun a => force st.S.P.length fun p => force (.enter (t.ceded F.sig) F.frame : Demand (capΘ at4 sat ends)) fun d => after d st fun _ st₁ =>
    chk (κ ⟨t.dest.map (·.1), Δ.routes F.name a p, Δ.frees F.name a p⟩) ⟨t.dest.map (·.1), Δ.routes F.name a p, Δ.frees F.name a p⟩ (known tbl) N (.inl (F.code a p t)) (closing F t st R) [.entered [mark d st st₁]] ⟨F.env a p t, none, st₁⟩

/-- The evaluation of a call by its activation (`inl`). -/
def call : Nat → Watching (capΘ at4 sat ends) → Call → Trial at4 sat ends → Trial at4 sat ends
  | 0, _, _, _ => fun _ _ => .leaf false
  | k + 1, W, cl, Q => fun L pt => match cl.bound pt.env, tbl.find? fun F => decide (cl.fn = .code F.name) with
    | some t, some F => force t fun t => guard (admitting F.sig t pt.st && W.okay (.call cl F.sig []) (W.routes (.call cl F.sig [])) pt) <| acting Δ tbl N (call k) F t pt.st fun i h st' => guard (more F t pt.st i h st') <| Q (extend h L) ⟨pt.env, pt.pay, st'⟩
    | _, _ => .leaf false

end

section
variable [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)]
variable {P : Program (capΘ at4 sat ends) Empty} {m : Mach} {Δ : Declared (capΘ at4 sat ends)} {tbl : List (Func (capΘ at4 sat ends) Empty)} {N : Nat} {more : More at4 sat ends}

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
theorem mark_append (h : Past (capΘ at4 sat ends) Empty) (d : Demand (capΘ at4 sat ends)) (o : Obs) (st st' : Shared) : (h ++ [Rec.of 0 d o st st']).map .bare = h.map .bare ++ [mark d st st'] := by simp [Rec.bare, Rec.of, mark]

omit [∀ p ls s, Decidable (sat p ls s)] in
theorem leaving_gone {F : Func (capΘ at4 sat ends) Empty} {t : Entering} {R : Reply → Past (capΘ at4 sat ends) Empty → Shared → Verdicts} {R' : Reply → Past (capΘ at4 sat ends) Empty → Shared → Prop}
    (hR : ∀ i h st', (R i (h.map .bare) st').all = true → R' i h st') {h : Past (capΘ at4 sat ends) Empty} {st₁ : Shared} (hg : (leaving F t R (h.map .bare) st₁).all = true) : Gone F t R' h st₁ := by
  simp only [leaving, Verdicts.all_guard, Force.eq] at hg
  refine ⟨lawful_legal hg.1, fun o w st' hs => ?_⟩
  have hsh := hs.1
  cases (show o = .none from hsh)
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  have hg := hg.2
  split at hg
  · rename_i i hi
    exact ⟨i, answer_gives hi, hR _ _ _ (by rw [mark_append]; exact hg)⟩
  · cases hg

theorem acting_act {κB : Watching (capΘ at4 sat ends) → Call → Trial at4 sat ends → Trial at4 sat ends} {κ : Watching (capΘ at4 sat ends) → Call → Fact (capΘ at4 sat ends) → Fact (capΘ at4 sat ends)}
    (htbl : ∀ f, known tbl f = true → (P.resolve f).isSome = true) {F : Func (capΘ at4 sat ends) Empty} {t : Entering} {st : Shared} (hκ : ∀ cl k q L, Truth L k q → ∀ pt, (κB (watch Δ F t st) cl k (L.map bare) pt).all = true → κ (watch Δ F t st) cl q L pt)
    {R : Reply → Past (capΘ at4 sat ends) Empty → Shared → Verdicts} {R' : Reply → Past (capΘ at4 sat ends) Empty → Shared → Prop} (hR : ∀ i h st', (R i (h.map .bare) st').all = true → R' i h st') (h : (acting Δ tbl N κB F t st R).all = true) : Act P m Δ κ F t st R' := by
  refine ⟨N, fun o w st₁ ho hs => ?_⟩
  unfold acting at h
  simp only [Force.eq] at h
  obtain ⟨-, h⟩ := after_sound h ho hs
  refine (chk_sound hκ htbl N).1 _ (closing F t st R) _ [.entered [Rec.of 0 (.enter (t.ceded F.sig) F.frame) o st st₁]] (fun w => ?_) _ h
  cases w with
  | some => exact fun _ _ _ h => by cases h
  | none =>
    intro L' pt' hk h
    match L', hk with
    | [.entered h₀], _ =>
      refine ⟨h₀, rfl, ?_⟩
      have h : (closing F t st R none [.entered (h₀.map Rec.bare)] pt').all = true := h
      simp only [closing] at h
      cases hv : F.delivery st.S.A.length st.S.P.length t with
      | none => rw [hv] at h; exact leaving_gone hR h
      | some v =>
        rw [hv] at h
        simp only [Verdicts.all_guard] at h
        refine ⟨lawful_legal h.1, fun o w st' ho hs => leaving_gone hR ?_⟩
        rw [mark_append]; exact (after_sound h.2 ho hs).2

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
/-- The routes of a call do not depend on the private frame. -/
theorem call_any {r : Nat} {s : S3} {env : Env} {cl : Call} {g : Sig} {Rs : Routes} (h : Disciplined r s env (.call cl g [] : Ask (capΘ at4 sat ends) Empty) Rs) (s' : UnitShape) :
    Disciplined r s env (.call cl g s' : Ask (capΘ at4 sat ends) Empty) Rs := by
  obtain ⟨us, h₁, h₂⟩ := h
  refine ⟨us, h₁, fun d hd => ?_⟩
  obtain ⟨t, ht, hd⟩ := Option.bind_eq_some_iff.1 (show (cl.bound env).bind (fun t => if t.Fits g then some (.core (.enter (t.ceded g) s')) else none) = some (.core d : Req (capΘ at4 sat ends) Empty) from hd)
  split at hd
  · rename_i hf
    cases hd
    have := h₂ (.enter (t.ceded g) []) (show (cl.bound env).bind (fun t => if t.Fits g then some (.core (.enter (t.ceded g) [])) else none) = some (.core _ : Req (capΘ at4 sat ends) Empty) by rw [ht]; exact ite_eq_left hf)
    exact ⟨this.agrees, this.spares, this.effects⟩
  · cases hd

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
theorem known_resolved (htbl : ∀ F ∈ tbl, P.resolve F.name = some F) (f : Nat) (h : known tbl f = true) : (P.resolve f).isSome = true := by
  obtain ⟨F, hF⟩ := Option.isSome_iff_exists.1 h
  have := htbl F (List.mem_of_find?_eq_some hF)
  have hn := List.find?_some hF
  rw [of_decide_eq_true hn] at this; rw [this]; rfl

theorem call_sound (htbl : ∀ F ∈ tbl, P.resolve F.name = some F) (hr : ∀ f a p cl g s, Δ.routes f a p (.call cl g s) = Δ.routes f a p (.call cl g [])) (hm : ∀ F t st i h st', more F t st i (h.map .bare) st' = true → Extra Δ F t st i h st') :
    ∀ k (W : Watching (capΘ at4 sat ends)), (∀ cl g s, W.routes (.call cl g s) = W.routes (.call cl g [])) → ∀ cl q Q L, Truth L q Q → ∀ pt, (call Δ tbl N more k W cl q (L.map bare) pt).all = true → inl P m Δ k W cl Q L pt
  | 0, _, _, _, _, _, _, _, _, h => by cases h
  | k + 1, W, hW, cl, q, Q, L, hq, pt, h => by
    simp only [call] at h
    split at h
    · rename_i t F ht hF
      rw [Force.eq] at h
      simp only [Verdicts.all_guard, Bool.and_eq_true] at h
      have hF' := List.find?_some hF
      have hres := htbl F (List.mem_of_find?_eq_some hF)
      refine ⟨t, F, ht, ⟨of_decide_eq_true hF', hres⟩, admitting_admits h.1.1, fun s r hr' => ?_, ?_⟩
      · rw [hW]; exact call_any (W.okay_ok h.1.2 r hr') s
      · refine acting_act (known_resolved htbl) (call_sound htbl hr hm k (watch Δ F t pt.st) (hr F.name _ _)) (fun i h' st' hh => ?_) h.2
        · simp only [Verdicts.all_guard] at hh
          exact ⟨hm _ _ _ _ _ _ hh.1, hq _ _ (keeps_extend _ _) (by rw [bare_extend]; exact hh.2)⟩
    · cases h

/-! ## A program (B1.6; B1.7) -/

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
/-- The formation of the plan of a function: its returns, and nothing else, leave its body by a transfer. -/
theorem fits_rebase {S : Nat → Prop} {a b : Nat} : ∀ (p : Plan (capΘ at4 sat ends) Empty) {A : Option Way → Bool}, Fits S A p → Fits S A (p.rebase a b)
  | .skip, _, h | .intro _ _, _, h | .register _ _, _, h | .exit _ _, _, h => h
  | .trap, _, _ => trivial
  | .op _ _ p _, _, h => ⟨h.1, fun y _ _ => y.elim, fits_rebase p h.2.2⟩
  | .seq p q, _, h | .cond _ p q, _, h => ⟨fits_rebase p h.1, fits_rebase q h.2⟩
  | .loop _, _, h => h.elim
  | .block _ _ p, _, h => ⟨h.1, fits_rebase p h.2⟩
  | .call _, _, h => ⟨h.1, calls_rebase.2 h.2⟩
  | .edge _ _ q, _, h | .scope _ q, _, h => fits_rebase q h

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
theorem fits_code {S : Nat → Prop} {F : Func (capΘ at4 sat ends) Empty} (h : Fits S (fun | none => true | some w => decide (w.target = F.schema.ret) || false) F.body) (a p : Nat) (t : Entering) : Fits S alone (F.code a p t) := by
  have hin : ∀ v, Fits S (fun | none => true | some w => alone (some w)) (F.installs a p v) := fun v => by
    unfold Func.installs; split
    · exact ⟨rfl, nofun, rfl⟩
    · exact ⟨rfl, nofun, rfl⟩
    · exact rfl
  have hfold : ∀ l : List (Nat × LVal), Fits S (fun | none => true | some w => alone (some w)) (l.foldr (fun v q => .seq (F.installs a p v) q) .skip) := fun l => by
    induction l with
    | nil => exact rfl
    | cons v l ih => exact ⟨hin v, ih⟩
  exact ⟨⟨⟨rfl, nofun, rfl⟩, hfold _⟩, rfl, fits_rebase _ h⟩

section
variable (P : Program (capΘ at4 sat ends) Empty) (Δ : Declared (capΘ at4 sat ends)) (tbl : List (Func (capΘ at4 sat ends) Empty)) (N : Nat) (more : More at4 sat ends) (rest : Shared → Bool)

/-- The end of the entry, evaluated; `rest` evaluates the conditions on a status in the base. -/
def finishing : Option Way → Trial at4 sat ends
  | some _ => fun _ _ => .leaf false
  | none => fun _ pt => match P.status with
    | none => .leaf (lawful (.bootExit : Demand (capΘ at4 sat ends)) pt.st)
    | some t => guard (lawful (t.demand : Demand (capΘ at4 sat ends)) pt.st) <| after (t.demand : Demand (capΘ at4 sat ends)) pt.st fun _ st' => guard (lawful (.bootExit : Demand (capΘ at4 sat ends)) st') <| after (.bootExit : Demand (capΘ at4 sat ends)) st' fun _ st'' => .leaf (rest st'')

def booting (A : Trial at4 sat ends) : Nat → Shared → Verdicts
  | 0, st => guard (lawful (.bootEnter P.params P.locals : Demand (capΘ at4 sat ends)) st) <| after (.bootEnter P.params P.locals : Demand (capΘ at4 sat ends)) st fun _ st' => A [] ⟨P.entryEnv, none, st'⟩
  | r + 1, st => match P.prep[P.prep.length - (r + 1)]? with
    | some (src, rg, md) => guard (lawful (.bootDerive src rg md : Demand (capΘ at4 sat ends)) st) <| after (.bootDerive src rg md : Demand (capΘ at4 sat ends)) st fun _ st' => booting A r st'
    | none => .leaf true

/-- The evaluation of a program from its initial state, with calls up to the depth `k`. -/
def trial (k : Nat) : Verdicts := booting P (chk (call Δ tbl N more k (watchEntry P Δ)) (watchEntry P Δ) (known tbl) N (.inl P.entry) (finishing P rest)) P.prep.length P.initShared

end

omit [∀ e p k, Decidable (ends e p k)] [∀ p ls s, Decidable (sat p ls s)] in
theorem after_adm {m : Mach} {d : Demand (capΘ at4 sat ends)} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (h : ∀ o, Shape st.S d o → Adm m d st o) (hs : Succ 0 d st o w st') : Adm m d st o := h o hs.1

/-- **A program that the evaluation accepts is accepted by the judgment** (B1.7), on both machines: its formation apart, each of its requests is legal on each execution, and each of its functions implements its contract. -/
theorem accepted_of_trial {rest : Shared → Bool} {k : Nat} (h : (trial P Δ tbl N more rest k).all = true) (hP : InitContract P) (hs : P.Sited) (htbl : ∀ F ∈ tbl, P.resolve F.name = some F) (hall : ∀ F ∈ P.funs, F ∈ tbl)
    (hfit : (∀ F ∈ tbl, fitting (known tbl) (fun | none => true | some w => decide (w.target = F.schema.ret) || false) F.body = true) ∧ fitting (known tbl) alone P.entry = true)
    (hch : (∀ F ∈ tbl, ∀ h ∈ F.sig.channel, ∃ s, F.Channeled h s) ∧ P.Channeled) (hr : Δ.Uniform)
    (hm : ∀ F t st i h st', more F t st i (h.map .bare) st' = true → Extra Δ F t st i h st') (hrest : ∀ t ∈ P.status, ∀ st, rest st = true → Autonomous (Θ := capΘ at4 sat ends) st t.d ∧ ∃ x, t.Carries st x) :
    SafeAccepted (dom (pactsOf P m Δ) (watchEntry P Δ)) (Ext.empty (capΘ at4 sat ends)) m P := by
  have hkn := known_resolved (P := P) htbl
  refine accepted (k := k) (n := N) hP hs (fun f F hF => ?_) hch.2 (fitting_fits hkn _ hfit.2) ?_
  · obtain ⟨h₁, -, h₃, -⟩ := resolve_some hF
    have hF' := hall F h₁
    exact ⟨h₃, hs.2 F h₁, hch.1 F hF', fits_code (fitting_fits hkn _ (hfit.1 F hF'))⟩
  · have hfin : ∀ w, Truth [] (finishing P rest w) (finish P w) := fun w => by
      cases w with
      | some => exact fun _ _ _ h => by cases h
      | none =>
        intro L pt _ h
        cases hst : P.status with
        | none => simp only [finishing, hst] at h; unfold finish; rw [hst]; exact lawful_legal h
        | some t =>
          simp only [finishing, hst, Verdicts.all_guard] at h
          unfold finish; rw [hst]
          refine ⟨lawful_legal h.1, fun o w st' hs => ?_⟩
          have h₁ := (after_sound (m := m) h.2 (after_adm (fun o ho => ⟨ho, by cases ho; trivial⟩) hs) hs).2
          simp only [Verdicts.all_guard] at h₁
          refine ⟨lawful_legal h₁.1, fun o w st'' hs => hrest t hst _ ?_⟩
          exact (after_sound (m := m) h₁.2 (after_adm (fun o ho => ⟨ho, by cases ho; trivial⟩) hs) hs).2
    have hb : ∀ r st, (booting P (chk (call Δ tbl N more k (watchEntry P Δ)) (watchEntry P Δ) (known tbl) N (.inl P.entry) (finishing P rest)) r st |>.all) = true →
        boots P (wp (inl P m Δ k (watchEntry P Δ)) (watchEntry P Δ) m 0 (fun f => (P.resolve f).isSome = true) N (.run P.entry) (finish P)) r st := fun r => by
      induction r with
      | zero =>
        intro st h
        simp only [booting, Verdicts.all_guard] at h
        refine ⟨lawful_legal h.1, fun o w st' hs => ?_⟩
        have h₁ := (after_sound (m := m) h.2 (after_adm (fun o ho => ⟨ho, by cases ho; trivial⟩) hs) hs).2
        exact (chk_sound (call_sound htbl hr.1 hm k (watchEntry P Δ) hr.2) hkn N).1 _ _ _ [] hfin _ h₁
      | succ r ih =>
        intro st h src rg md hp
        simp only [booting, hp, Verdicts.all_guard] at h
        exact ⟨lawful_legal h.1, fun o w st' hs => ih _ (after_sound (m := m) h.2 (after_adm (fun o ho => ⟨ho, by cases ho; trivial⟩) hs) hs).2⟩
    exact hb _ _ h

end

end

end Ern.Corpus.ControlFlow.Points
