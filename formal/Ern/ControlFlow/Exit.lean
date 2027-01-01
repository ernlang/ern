import Ern.ControlFlow.Scope

/-!
# Structured exits and the closing of the units (B2.6, B2.8.1–2)

`specs/ERN_Control_Flow_Specification_v0.1.md`:

* the static formation of a plan (`Request.Plan.Formed`; B2.6.1, B2.7.1, B2.7.3): resolved targets, carriers of the
  registrations and of the bindings, one carrier for each turn of a repetition, no transfer out of a
  deferred body. It is preserved by every step of a control (`move_formed`), so the target of a transfer
  is active when it departs (`departs`);
* the exit path of a closing (`OnPath`; B2.8.1): the activations beyond the retained prefix, removed from the
  innermost one, each once, then the landing (`Landed`), on every prefix (`exit_path`, `run_path`);
* the payload: prepared at the departure, kept by the whole path, delivered at the landing (B2.6.2);
* the units: each created one has exactly one O13 before its activation is removed, and an activation
  without a created unit has none (`run_units`; B2.1.5, B2.8.1–2).

No step closes a scope at once: every statement holds on every prefix, whatever the interleaving. Nothing here
assumes or concludes that an O13 is legal (B2.8.1, step 4; `Obligations`).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Formation of a plan -/

/-- A formed body keeps its sites once placed on an edge (B2.7.1). -/
theorem Plan.atEdge_sites (v : Option Way) : ∀ {p : Plan Θ X} {T : List Nat} {l : Bool}, p.Formed T l →
    (p.atEdge v).sites = p.sites
  | .op _ _ p q, _, _, h | .seq p q, _, _, h | .cond _ p q, _, _, h => by
    simp only [Plan.atEdge, Plan.sites, atEdge_sites v h.1, atEdge_sites v h.2]
  | .loop p, _, _, h => atEdge_sites (p := p) v h
  | .block _ _ p, _, _, h => atEdge_sites (p := p) v h
  | .scope d p, _, _, h => by
    simp only [Plan.atEdge, Plan.sites, atEdge_sites v h.1]
  | .edge w p q, _, _, h => by
    unfold Plan.atEdge
    split
    · exact atEdge_sites v h.1
    · exact (atEdge_sites v h.2.1).trans h.2.2.symm
  | .register _ _, _, _, _ | .skip, _, _, _ | .exit _ _, _, _, _ | .trap, _, _, _ | .intro _ _, _, _, _ | .call _, _, _, _ | .launch _ _, _, _, _ => rfl

/-- A formed body stays formed once placed on an edge (B2.6.1; B2.7.3). -/
theorem Plan.Formed.atEdge (v : Option Way) : ∀ {p : Plan Θ X} {T : List Nat} {l : Bool},
    p.Formed T l → (p.atEdge v).Formed T l
  | .op _ _ _ _, _, _, h | .seq _ _, _, _, h | .cond _ _ _, _, _, h => ⟨atEdge v h.1, atEdge v h.2⟩
  | .loop p, _, _, h => atEdge (p := p) v h
  | .block _ _ p, _, _, h => atEdge (p := p) v h
  | .scope _ p, _, _, h => ⟨atEdge (p := p) v h.1, fun hr => by rw [atEdge_sites v h.1]; exact h.2 hr⟩
  | .edge w _ _, _, _, h => by
    unfold Plan.atEdge
    split
    · exact atEdge v h.1
    · exact atEdge v h.2.1
  | .register _ _, _, _, h | .skip, _, _, h | .exit _ _, _, _, h | .trap, _, _, h | .intro _ _, _, _, h | .call _, _, _, h | .launch _ _, _, _, h => h

/-- The registration sites of a body do not depend on the frame where it runs (B4.5.1). -/
theorem Plan.rebase_sites (a b : Nat) : ∀ p : Plan Θ X, (p.rebase a b).sites = p.sites
  | .op _ _ p q | .seq p q | .cond _ p q => by
    simp only [Plan.rebase, Plan.sites, rebase_sites a b p, rebase_sites a b q]
  | .loop p => rebase_sites a b p
  | .block _ _ p => rebase_sites a b p
  | .edge _ p _ => rebase_sites a b p
  | .scope d p => by simp only [Plan.rebase, Plan.sites, ScopeDecl.rebase, rebase_sites a b p]
  | .register _ _ | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => rfl

/-- The formation of a body does not depend on the frame where it runs (B2.6.1, B4.5.1). -/
theorem Plan.Formed.rebase (a b : Nat) : ∀ {p : Plan Θ X} {T : List Nat} {l : Bool},
    p.Formed T l → (p.rebase a b).Formed T l
  | .op _ _ _ _, _, _, h | .seq _ _, _, _, h | .cond _ _ _, _, _, h => ⟨rebase a b h.1, rebase a b h.2⟩
  | .loop p, _, _, h => rebase (p := p) a b h
  | .block _ _ p, _, _, h => rebase (p := p) a b h
  | .scope _ p, _, _, h => ⟨rebase (p := p) a b h.1, fun hr => by rw [Plan.rebase_sites]; exact h.2 hr⟩
  | .edge _ p q, _, _, h => ⟨rebase a b h.1, rebase a b h.2.1, by rw [Plan.rebase_sites, Plan.rebase_sites]; exact h.2.2⟩
  | .register _ p, _, _, h => ⟨h.1, rebase (p := p) a b h.2.1, fun hr => by rw [Plan.rebase_sites]; exact h.2.2 hr⟩
  | .skip, _, _, h | .exit _ _, _, _, h | .trap, _, _, h | .intro _ _, _, _, h | .call _, _, _, h | .launch _ _, _, _, h => h

/-- What an activation evaluates is formed without any outer target (B2.6.1, B4.5.1): the generated prologue has no transfer,
and the returns of the body end its own block. -/
theorem Func.code_formed {g : Func Θ X} (h : g.Formed) (a p : Nat) (t : Entering) : (g.code a p t).Formed [] false := by
  refine ⟨⟨⟨trivial, trivial⟩, ?_⟩, h.2.2.2.2.rebase a p⟩
  generalize t.args = l
  induction l with
  | nil => trivial
  | cons v l ih =>
    refine ⟨?_, ih⟩
    unfold Func.installs
    split <;> first | trivial | exact ⟨trivial, trivial⟩

/-- The body of an action, in its region, is formed without any outer target (B2.7.3). -/
def Action.Formed (a : Action Θ X) : Prop := (Plan.scope a.decl.region a.body).Formed [] false

/-- The active targets of the continuations (B2.6.1), up to the start of a deferred body (B2.7.3) or of the invocation: the
targets of a caller are not those of its callee (B4.6.1). -/
def targets : List (Kont Θ X) → List Nat
  | .block ℓ _ :: k => ℓ :: targets k
  | .seq _ :: k | .loop _ :: k | .scope _ :: k => targets k
  | .closing _ _ _ _ _ :: _ | .frame _ :: _ | [] => []

/-- An enclosing lexical activation of the current turn exists (B2.7.1–2). -/
def carried : List (Kont Θ X) → Bool
  | .scope A :: k => !A.decl.region || carried k
  | .seq _ :: k | .block _ _ :: k => carried k
  | .loop _ :: _ | .closing _ _ _ _ _ :: _ | .frame _ :: _ | [] => false

/-- The target of the way of a closing is active; the normal end has none (B2.6.1). -/
def WayOK (w : Option Way) (k : List (Kont Θ X)) : Prop := ∀ w', w = some w' → w'.target ∈ targets k

/-- The actions that remain in a closing are formed (B2.7.3). -/
def TodoOK (t : List (Todo Θ X)) : Prop := ∀ a, .act a ∈ t → a.Formed

/-- The registered actions of an activation are formed (B2.7.3). -/
def Activation.Formed (A : Activation Θ X) : Prop := ∀ a ∈ A.acts, a.Formed

/-- The formation of the continuations. -/
def KFormed : List (Kont Θ X) → Prop
  | .seq q :: k => q.Formed (targets k) (carried k) ∧ KFormed k
  | .loop p :: k => p.Formed (targets k) false ∧ KFormed k
  | .block _ _ :: k | .frame _ :: k => KFormed k
  | .scope A :: k => A.Formed ∧ KFormed k
  | .closing w _ A a t :: k => WayOK w k ∧ A.Formed ∧ a.Formed ∧ TodoOK t ∧ KFormed k
  | [] => True

/-- The formation of an active evaluation. -/
def CurFormed (k : List (Kont Θ X)) : Cur Θ X → Prop
  | .run p => p.Formed (targets k) (carried k)
  | .leave w => w.target ∈ targets k
  | .opening A p => A.Formed ∧ p.Formed (targets k) (carried k || !A.decl.region)
  | .close w A t => WayOK w k ∧ A.Formed ∧ TodoOK t

/-- The formation of a control. The start of a formed plan without enclosing continuation is formed. -/
def Ctl.Formed (q : Ctl Θ X) : Prop := CurFormed q.kont q.cur ∧ KFormed q.kont

theorem formed_start {q : Ctl Θ X} {p : Plan Θ X} (hc : q.cur = .run p) (hk : q.kont = [])
    (hp : p.Formed [] false) : q.Formed := by
  unfold Ctl.Formed; rw [hc, hk]; exact ⟨hp, trivial⟩

/-- An update of the enclosing lexical activation that keeps its declaration keeps the formation. -/
theorem onLexical_formed {f : Activation Θ X → Activation Θ X} (hd : ∀ A, (f A).decl = A.decl)
    (hf : ∀ A, A.Formed → (f A).Formed) : ∀ {k k' : List (Kont Θ X)}, onLexical f k = some k' →
    targets k' = targets k ∧ carried k' = carried k ∧ (KFormed k → KFormed k')
  | .scope A :: k, k', h => by
    unfold onLexical at h
    split at h
    · obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h₁, h₂, h₃⟩ := onLexical_formed hd hf h'
      exact ⟨h₁, by simp only [carried, h₂], fun h => ⟨h.1, h₃ h.2⟩⟩
    · cases h; exact ⟨rfl, by simp only [carried, hd], fun h => ⟨hf _ h.1, h.2⟩⟩
  | .seq q :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, h₂, h₃⟩ := onLexical_formed hd hf h'
    exact ⟨h₁, h₂, fun h => ⟨by rw [h₁, h₂]; exact h.1, h₃ h.2⟩⟩
  | .loop q :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, h₂, h₃⟩ := onLexical_formed hd hf h'
    exact ⟨h₁, rfl, fun h => ⟨by rw [h₁]; exact h.1, h₃ h.2⟩⟩
  | .block ℓ x :: k, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, h₂, h₃⟩ := onLexical_formed hd hf h'
    exact ⟨by simp only [targets, h₁], h₂, h₃⟩
  | .closing _ _ _ _ _ :: _, _, h => by cases h
  | .frame _ :: _, _, h => by cases h
  | [], _, h => by cases h

/-- The agenda of a closing contains registered actions only (B5.6.1). -/
theorem agenda_act {A : Activation Θ X} {w : Option Way} {a : Action Θ X} (h : .act a ∈ A.agenda w) :
    a ∈ A.acts ∧ a.decl.selected (reasonOf w) = true := by
  simp only [Activation.agenda, ScopeDecl.toClose, List.mem_append, List.mem_map, List.mem_flatMap,
    reduceCtorEq, and_false, exists_false, or_false, false_or] at h
  rcases h with ⟨b, hb, h⟩ | h
  · split at h
    · rename_i hs
      simp only [List.mem_singleton, Todo.act.injEq] at h
      subst h; exact ⟨hb, hs⟩
    · cases h
  · split at h
    · simp at h
    · cases h

/-- Every step of a control keeps its formation (B2.6.1, B2.7.3). -/
theorem move_formed {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') (hq : q.Formed) :
    q'.Formed := by
  unfold Ctl.Formed at hq ⊢
  cases h with
  | next => exact ⟨hq.2.1, hq.2.2⟩
  | again => exact ⟨hq.2.1, hq.2⟩
  | blockEnd => exact ⟨trivial, hq.2⟩
  | seq => exact ⟨hq.1.1, hq.1.2, hq.2⟩
  | @cond _ _ _ _ _ _ _ _ b => cases b <;> first | exact ⟨hq.1.1, hq.2⟩ | exact ⟨hq.1.2, hq.2⟩
  | edge => exact ⟨hq.1.2.1, hq.2⟩
  | loop => exact ⟨hq.1, hq.1, hq.2⟩
  | block => exact ⟨hq.1, hq.2⟩
  | exit => exact ⟨hq.1, hq.2⟩
  | passSeq => exact ⟨hq.1, hq.2.2⟩
  | passLoop => exact ⟨hq.1, hq.2.2⟩
  | passBlock _ hne => exact ⟨(List.mem_cons.1 hq.1).resolve_left hne, hq.2⟩
  | land => exact ⟨trivial, hq.2⟩
  | intro _ _ hk => exact ⟨trivial, (onLexical_formed (f := (·.introduce _)) (fun _ => rfl) (fun _ h => h) hk).2.2 hq.2⟩
  | @register _ _ _ a p vs _ _ _ _ _ _ _ hk =>
    refine ⟨trivial, (onLexical_formed (f := (·.enroll _)) (fun _ => rfl) (fun A h => ?_) hk).2.2 hq.2⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨by simpa using hq.1.2.1, hq.1.2.2⟩
    · exact h b hb
  | enter => exact ⟨⟨fun a ha => (by cases ha), hq.1.1⟩, hq.2⟩
  | opened => exact ⟨by simpa [CurFormed, carried, targets, Bool.or_comm] using hq.1.2, hq.1.1, hq.2⟩
  | created => exact ⟨by simpa [CurFormed, carried, targets, Bool.or_comm] using hq.1.2, hq.1.1, hq.2⟩
  | bodyEnd =>
    exact ⟨⟨fun _ h => (by cases h), hq.2.1, fun a ha => hq.2.1 a (agenda_act ha).1⟩, hq.2.2⟩
  | bodyLeft =>
    exact ⟨⟨fun _ h => (by cases h; exact hq.1), hq.2.1, fun a ha => hq.2.1 a (agenda_act ha).1⟩, hq.2.2⟩
  | fin => exact ⟨⟨hq.1.1, hq.1.2.1, fun a ha => hq.1.2.2 a (.tail _ ha)⟩, hq.2⟩
  | start =>
    exact ⟨Plan.Formed.atEdge (p := .scope _ _) _ (hq.1.2.2 _ (.head _)), hq.1.1, hq.1.2.1, hq.1.2.2 _ (.head _),
      fun a ha => hq.1.2.2 a (.tail _ ha), hq.2⟩
  | finish => exact ⟨⟨hq.2.1, hq.2.2.1, hq.2.2.2.2.1⟩, hq.2.2.2.2.2⟩
  | free => exact ⟨⟨hq.1.1, hq.1.2.1, hq.1.2.2⟩, hq.2⟩
  | @retire _ _ _ w => cases w with
    | none => exact ⟨trivial, hq.2⟩
    | some w => exact ⟨hq.1.1 w rfl, hq.2⟩
  | op _ _ hp =>
    refine ⟨?_, hq.2⟩
    rcases hp with rfl | rfl | rfl | ⟨_, _, _, _, rfl, rfl⟩
    · trivial
    · exact hq.1.1
    · exact hq.1.2
    · exact hq.1
  | call _ hg => exact ⟨Func.code_formed hg _ _ _, hq.2⟩
  | launch => exact ⟨trivial, hq.2⟩
  | ended => exact hq
  | deliver => exact ⟨trivial, hq.2⟩
  | back => exact ⟨trivial, hq.2⟩
  | epilogue | status | quit => exact hq
  | complete => exact hq

theorem moves_formed {q q' : Ctl Θ X} {es : List (Ev Θ X)} (h : Moves Θ X q es q') (hq : q.Formed) :
    q'.Formed := by
  induction h with
  | refl => exact hq
  | step _ hm ih => exact move_formed hm ih

/-! ## The exit path -/

/-- The identities of the activations held by continuations, the innermost first. -/
def ids (k : List (Kont Θ X)) : List Nat := (liveK k).map (·.1.id)

/-- A continuation that a transfer by `w` crosses: it is neither its target nor the start of a deferred body
or of the invocation (B2.6.1, B2.7.3). -/
def Kont.Passed (w : Way) : Kont Θ X → Prop
  | .block ℓ _ => w.target ≠ ℓ
  | .closing _ _ _ _ _ | .frame _ => False
  | _ => True

/-- The active suffix `J` beyond the retained prefix `K` (B2.8.1, `ExitPath`): that of a transfer goes up to
its innermost active target, which begins the retained prefix; the normal end of an activation has no other
activation to leave. -/
def Suffix : Option Way → List (Kont Θ X) → List (Kont Θ X) → Prop
  | none, J, _ => J = []
  | some w, J, K => (∀ κ ∈ J, κ.Passed w) ∧ ∃ x R, K = .block w.target x :: R

/-- An active target determines the suffix to leave and the retained prefix. -/
theorem suffix_of_target {w : Way} {k : List (Kont Θ X)} (h : w.target ∈ targets k) :
    ∃ J K, k = J ++ K ∧ Suffix (some w) J K := by
  induction k with
  | nil => cases h
  | cons κ k ih =>
    have pass : κ.Passed w → w.target ∈ targets k → ∃ J K, κ :: k = J ++ K ∧ Suffix (some w) J K := by
      intro hp h
      obtain ⟨J, K, rfl, h₁, h₂⟩ := ih h
      exact ⟨κ :: J, K, rfl, List.forall_mem_cons.2 ⟨hp, h₁⟩, h₂⟩
    cases κ with
    | block ℓ x =>
      by_cases he : w.target = ℓ
      · subst he; exact ⟨[], .block w.target x :: k, rfl, by simp, x, k, rfl⟩
      · exact pass he ((List.mem_cons.1 h).resolve_left he)
    | closing | frame => cases h
    | _ => exact pass trivial h

/-- B2.6.1, B2.8.1: at the departure of a transfer of a formed control, its target is active in the same
invocation, inside the same deferred body if there is one; the active continuations are the suffix to leave
and the retained prefix, which begins with this target. The payload is evaluated by the departure itself,
before any closing (B2.6.2). -/
theorem departs {q q' : Ctl Θ X} {e : Option (Ev Θ X)} {w : Way} {o : Option Opd} (hq : q.Formed)
    (hu : q.phase.User) (hc : q.cur = .run (.exit w o)) (h : Move Θ X q e q') :
    ∃ J K, q'.kont = J ++ K ∧ Suffix (some w) J K ∧ q'.cur = .leave w ∧ q'.kont = q.kont ∧
      q'.env = q.env ∧ e = none ∧ (o = none → q'.pay = none) ∧
      ∀ x, o = some x → x.eval q.env = q'.pay ∧ q'.pay ≠ none := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  simp only at hc; subst hc
  cases h with
  | exit hu h₁ h₂ =>
    obtain ⟨J, K, hk, hs⟩ := suffix_of_target hq.1
    exact ⟨J, K, hk, hs, rfl, rfl, rfl, rfl, h₂, h₁⟩
  | complete => exact hu.elim

/-- The state of a closing by `w` with the payload `v`, whose retained prefix is `K` (B2.8.1, B5.6.2). The
index is the list of the activations that remain to leave, the innermost first: the transfer crosses the
suffix, closes the activation `A`, or runs one of the actions of `A`. In the last case the control of the
action is above the suspended closing, with activations entered since the departure, whose identities start
at `n₀`. The payload is that of the departure, or is kept by the suspended closing. -/
inductive OnPath (n₀ : Nat) (w : Option Way) (v : Option LVal) (K : List (Kont Θ X)) :
    List Nat → Ctl Θ X → Prop where
  | leave {ph env w' J n} : w = some w' → Suffix w J K → n₀ ≤ n →
      OnPath n₀ w v K (ids J) ⟨ph, env, v, .leave w', J ++ K, n⟩
  | close {ph env A t J n} : Suffix w J K → n₀ ≤ n →
      OnPath n₀ w v K (A.id :: ids J) ⟨ph, env, v, .close w A t, J ++ K, n⟩
  | act {ph env pay cur N A a t J n} : Suffix w J K → n₀ ≤ n →
      (∀ p ∈ cur.live ++ liveK N, n₀ ≤ p.1.id) →
      OnPath n₀ w v K (A.id :: ids J) ⟨ph, env, pay, cur, N ++ .closing w v A a t :: (J ++ K), n⟩

/-- The landing of a closing (B2.6.1–2, B2.8.1, step 5): the continuation of the target resumes, and
receives the payload of the departure if it binds a result; after a normal end it is the continuation of the
closed activation. -/
def Landed (v : Option LVal) (K : List (Kont Θ X)) (q : Ctl Θ X) : Option Way → Prop
  | none => ∃ ph env n, q = ⟨ph, env, v, .run .skip, K, n⟩
  | some w => ∃ ph env x R n, K = .block w.target x :: R ∧ q = ⟨ph, bind env x v, none, .run .skip, R, n⟩

/-- The identity removed by an event (B2.8.1, step 5). -/
def Ev.retired? : Ev Θ X → Option Nat
  | .retire i => some i
  | _ => none

/-- The activations removed by a history, in order. -/
def removals (es : List (Ev Θ X)) : List Nat := es.filterMap Ev.retired?

theorem removals_append (es es' : List (Ev Θ X)) : removals (es ++ es') = removals es ++ removals es' :=
  List.filterMap_append

/-- The continuations that delimit an evaluation apart (B2.7.3, B4.6.1): the closing that a deferred action suspends, and the
invocation that a callee serves. -/
def Kont.Apart : Kont Θ X → Prop
  | .closing _ _ _ _ _ | .frame _ => True
  | _ => False

/-- An update of the enclosing lexical activation stays above a delimiter (B2.7.1, B4.6.1). -/
theorem onLexical_above {f : Activation Θ X → Activation Θ X} {κ : Kont Θ X} (hκ : κ.Apart) {Z : List (Kont Θ X)} :
    ∀ {N k' : List (Kont Θ X)}, onLexical f (N ++ κ :: Z) = some k' →
      lexical (N ++ κ :: Z) = lexical N ∧ ∃ N', onLexical f N = some N' ∧ k' = N' ++ κ :: Z
  | [], k', h => by cases κ <;> first | cases h | exact hκ.elim
  | .scope B :: N, k', h => by
    simp only [List.cons_append, onLexical, lexical] at h ⊢
    split at h
    · rename_i hB
      obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨h₁, N', h₂, rfl⟩ := onLexical_above hκ h'
      simp [hB, h₁, h₂]
    · rename_i hB
      cases h; simp [hB]
  | .seq q :: N, k', h | .loop q :: N, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, N', h₂, rfl⟩ := onLexical_above hκ h'
    exact ⟨h₁, _, by simp only [onLexical, h₂, Option.map_some]; rfl, rfl⟩
  | .block ℓ x :: N, k', h => by
    obtain ⟨k₁, h', rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h₁, N', h₂, rfl⟩ := onLexical_above hκ h'
    exact ⟨h₁, _, by simp only [onLexical, h₂, Option.map_some]; rfl, rfl⟩
  | .closing _ _ _ _ _ :: _, _, h => by cases h
  | .frame _ :: _, _, h => by cases h

/-- An update of the enclosing lexical activation stays above a suspended closing (B2.7.1). -/
theorem onLexical_frame {f : Activation Θ X → Activation Θ X} {w v A a t} {Z : List (Kont Θ X)}
    {N k' : List (Kont Θ X)} (h : onLexical f (N ++ .closing w v A a t :: Z) = some k') :
      lexical (N ++ .closing w v A a t :: Z) = lexical N ∧
        ∃ N', onLexical f N = some N' ∧ k' = N' ++ .closing w v A a t :: Z :=
  onLexical_above (κ := .closing w v A a t) trivial h

/-- A step of a control above a delimiter is a step of the evaluation above it alone, unless this evaluation has completed
(B2.7.3, B4.6.1). -/
theorem move_above {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') {κ : Kont Θ X} (hκ : κ.Apart)
    {Z : List (Kont Θ X)} {N : List (Kont Θ X)} (hk : q.kont = N ++ κ :: Z) :
    (N = [] ∧ q.cur = .run .skip) ∨
    ∃ N', q'.kont = N' ++ κ :: Z ∧ Move Θ X { q with kont := N } e { q' with kont := N' } := by
  cases h with
  | finish hu =>
    cases N with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons κ N => cases hk; exact .inr ⟨N, rfl, .finish hu⟩
  | next hu => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .next hu⟩ | exact hκ.elim
  | again hu => cases N <;> cases hk <;> first | exact .inr ⟨_ :: _, rfl, .again hu⟩ | exact hκ.elim
  | blockEnd hu => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .blockEnd hu⟩ | exact hκ.elim
  | passSeq hu => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .passSeq hu⟩ | exact hκ.elim
  | passLoop hu => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .passLoop hu⟩ | exact hκ.elim
  | passBlock hu hn => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .passBlock hu hn⟩ | exact hκ.elim
  | land hu hn => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .land hu hn⟩ | exact hκ.elim
  | bodyEnd hu => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .bodyEnd hu⟩ | exact hκ.elim
  | bodyLeft hu => cases N <;> cases hk <;> first | exact .inr ⟨_, rfl, .bodyLeft hu⟩ | exact hκ.elim
  | epilogue | status | quit | ended => cases N <;> cases hk
  | intro hu ho hl =>
    cases hk
    obtain ⟨-, N', h₁, rfl⟩ := onLexical_above hκ hl
    exact .inr ⟨N', rfl, .intro hu ho h₁⟩
  | register hu hv ha hl =>
    cases hk
    obtain ⟨h₀, N', h₁, rfl⟩ := onLexical_above hκ hl
    exact .inr ⟨N', rfl, .register hu hv (h₀ ▸ ha) h₁⟩
  | seq hu => cases hk; exact .inr ⟨_ :: N, rfl, .seq hu⟩
  | cond hu ht => cases hk; exact .inr ⟨N, rfl, .cond hu ht⟩
  | edge hu => cases hk; exact .inr ⟨N, rfl, .edge hu⟩
  | loop hu => cases hk; exact .inr ⟨_ :: N, rfl, .loop hu⟩
  | block hu => cases hk; exact .inr ⟨_ :: N, rfl, .block hu⟩
  | exit hu h₁ h₂ => cases hk; exact .inr ⟨N, rfl, .exit hu h₁ h₂⟩
  | enter hu => cases hk; exact .inr ⟨N, rfl, .enter hu⟩
  | opened hu hn => cases hk; exact .inr ⟨_ :: N, rfl, .opened hu hn⟩
  | created hu hn => cases hk; exact .inr ⟨_ :: N, rfl, .created hu hn⟩
  | fin hu => cases hk; exact .inr ⟨N, rfl, .fin hu⟩
  | start hu => cases hk; exact .inr ⟨_ :: N, rfl, .start hu⟩
  | free hu hn => cases hk; exact .inr ⟨N, rfl, .free hu hn⟩
  | retire hu hn => cases hk; exact .inr ⟨N, rfl, .retire hu hn⟩
  | op hu h₁ h₂ => cases hk; exact .inr ⟨N, rfl, .op hu h₁ h₂⟩
  | call hu h₁ h₂ h₃ => cases hk; exact .inr ⟨_ :: N, rfl, .call hu h₁ h₂ h₃⟩
  | launch hu => cases hk; exact .inr ⟨N, rfl, .launch hu⟩
  | deliver hu h₁ h₂ =>
    cases N with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons => cases hk; exact .inr ⟨_ :: _, rfl, .deliver hu h₁ h₂⟩
  | back hu h₁ =>
    cases N with
    | nil => exact .inl ⟨rfl, rfl⟩
    | cons => cases hk; exact .inr ⟨_, rfl, .back hu h₁⟩
  | complete => cases hk; exact .inr ⟨N, rfl, .complete⟩

/-- While an action runs, a step of its context is a step of the control of this action alone, or its
completion, which resumes the suspended closing with its payload (B2.7.3, B5.6.2). -/
theorem move_frame {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') {w v A a t}
    {Z : List (Kont Θ X)} {N : List (Kont Θ X)} (hk : q.kont = N ++ .closing w v A a t :: Z) :
    (N = [] ∧ q.cur = .run .skip ∧ e = some (.finish A.id a) ∧
      q' = ⟨q.phase, q.env, v, .close w A t, Z, q.next⟩) ∨
    ∃ N', q'.kont = N' ++ .closing w v A a t :: Z ∧
      Move Θ X { q with kont := N } e { q' with kont := N' } := by
  rcases move_above h (κ := .closing w v A a t) trivial hk with ⟨rfl, hc⟩ | h
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk; subst hc; subst hk
    cases h with
    | finish => exact .inl ⟨rfl, rfl, rfl, rfl⟩
    | complete => exact .inr ⟨[], rfl, .complete⟩
  · exact .inr h

/-- B4.6.1: while an invocation is open, a step of its context is a step of the control of its callee alone; or, once the code
of the callee has completed, its delivery if it is due, which leaves only the O7, or its O7, after which the caller resumes
with its bindings, its payload and its continuations, as they were at the call. -/
theorem move_invocation {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') {I : Invocation}
    {Z : List (Kont Θ X)} {N : List (Kont Θ X)} (hk : q.kont = N ++ .frame I :: Z) :
    (N = [] ∧ q.cur = .run .skip ∧ e = none ∧
      (I.due.isSome ∧ I.sent = false ∧ q' = { q with kont := .frame { I with sent := true } :: Z } ∨
        (I.due = none ∨ I.sent = true) ∧ q' = { q with env := I.env, pay := I.pay, kont := Z })) ∨
    ∃ N', q'.kont = N' ++ .frame I :: Z ∧ Move Θ X { q with kont := N } e { q' with kont := N' } := by
  rcases move_above h (κ := .frame I) trivial hk with ⟨rfl, hc⟩ | h
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk; subst hc; subst hk
    cases h with
    | deliver _ h₁ h₂ => exact .inl ⟨rfl, rfl, rfl, .inl ⟨h₁, h₂, rfl⟩⟩
    | back _ h₁ => exact .inl ⟨rfl, rfl, rfl, .inr ⟨h₁, rfl⟩⟩
    | complete => exact .inr ⟨[], rfl, .complete⟩
  · exact .inr h

/-- The activations entered from the identity `n₀` on are the only ones concerned by the steps of a control
that holds no other. -/
theorem Shift.above {n₀ n n' : Nat} {L L' : List (Activation Θ X × Stage Θ X)} {e : Option (Ev Θ X)}
    (h : Shift Θ X n L e n' L') (hn : n₀ ≤ n) (hL : ∀ p ∈ L, n₀ ≤ p.1.id) :
    n₀ ≤ n' ∧ (∀ p ∈ L', n₀ ≤ p.1.id) ∧ ∀ e', e = some e' → n₀ ≤ e'.id := by
  cases h with
  | stay => exact ⟨hn, hL, by simp⟩
  | enter d => exact ⟨by omega, List.forall_mem_cons.2 ⟨hn, hL⟩, by simp [Ev.id, hn]⟩
  | intro | enroll =>
    simp only [List.mem_append, List.mem_cons] at hL
    refine ⟨hn, fun p hp => ?_, fun e' he => by
      cases he <;> (have h := hL _ (.inr (.inl rfl)); exact h)⟩
    simp only [List.mem_append, List.mem_cons] at hp
    rcases hp with hp | rfl | hp
    · exact hL _ (.inl hp)
    · have h := hL _ (.inr (.inl rfl)); exact h
    · exact hL _ (.inr (.inr hp))
  | retire => exact ⟨hn, (List.forall_mem_cons.1 hL).2, by simp [Ev.id, (List.forall_mem_cons.1 hL).1]⟩
  | _ =>
    exact ⟨hn, List.forall_mem_cons.2 (List.forall_mem_cons.1 hL), by
      simp [Ev.id, (List.forall_mem_cons.1 hL).1]⟩

/-- An event of a closing by `w` that has the activations `D` to leave: it concerns one of them, or an
activation entered since the departure, whose identity is from `n₀` on; the closing of one of the first is by
the same way, so with the same reason (B5.6.1). -/
def Ev.OnWay (n₀ : Nat) (w : Option Way) (D : List Nat) (e : Ev Θ X) : Prop :=
  (e.id ∈ D ∨ n₀ ≤ e.id) ∧ ∀ i w', e = .close i w' → i < n₀ → w' = w

/-- One step on the exit path (B2.8.1): it stays on the path, or it lands. It removes at most one activation
of the suffix, the innermost one that remains, or one entered since the departure; its event concerns no
activation of the retained prefix. -/
theorem path_move {n₀ : Nat} {w : Option Way} {v : Option LVal} {K : List (Kont Θ X)} {D : List Nat}
    {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (hp : OnPath n₀ w v K D q) (hD : ∀ i ∈ D, i < n₀)
    (h : Move Θ X q e q') :
    ∃ D', D = (removals e.toList).filter (· < n₀) ++ D' ∧ (∀ e', e = some e' → e'.OnWay n₀ w D) ∧
      (OnPath n₀ w v K D' q' ∨ D' = [] ∧ Landed v K q' w ∧ q.phase.User ∧
        ∀ p, q.cur ≠ .run p) := by
  cases hp with
  | @leave ph env w' J n hw hs hn =>
    subst hw
    obtain ⟨hJ, x, R, rfl⟩ := hs
    cases J with
    | nil =>
      cases h with
      | passBlock _ hne => exact absurd rfl hne
      | land hu => exact ⟨[], rfl, by simp, .inr ⟨rfl, ⟨_, _, _, _, _, rfl, rfl⟩, hu, by simp⟩⟩
      | complete => exact ⟨[], rfl, by simp, .inl (.leave (J := []) rfl ⟨hJ, x, R, rfl⟩ hn)⟩
    | cons κ J =>
      have hs' : Suffix (some w') J (.block w'.target x :: R) := ⟨(List.forall_mem_cons.1 hJ).2, x, R, rfl⟩
      cases h with
      | passSeq => exact ⟨ids J, rfl, by simp, .inl (.leave rfl hs' hn)⟩
      | passLoop => exact ⟨ids J, rfl, by simp, .inl (.leave rfl hs' hn)⟩
      | passBlock => exact ⟨ids J, rfl, by simp, .inl (.leave rfl hs' hn)⟩
      | land _ he => exact absurd he (List.forall_mem_cons.1 hJ).1
      | bodyLeft => exact ⟨_, rfl, by simp [ids, liveK, Ev.OnWay, Ev.id], .inl (.close hs' hn)⟩
      | complete => exact ⟨_, rfl, by simp, .inl (.leave (J := κ :: J) rfl ⟨hJ, x, R, rfl⟩ hn)⟩
  | @close ph env A t J n hs hn =>
    have hA := (List.forall_mem_cons.1 hD).1
    cases h with
    | fin => exact ⟨_, rfl, by simp, .inl (.close hs hn)⟩
    | start => exact ⟨_, rfl, by simp [Ev.OnWay, Ev.id], .inl (.act (N := []) hs hn (by simp [Cur.live, liveK]))⟩
    | free => exact ⟨_, rfl, by simp [Ev.OnWay, Ev.id], .inl (.close (A := { A with unit := none }) hs hn)⟩
    | retire hu =>
      refine ⟨ids J, by simp [removals, Ev.retired?, hA], by simp [Ev.OnWay, Ev.id], ?_⟩
      cases w with
      | none =>
        have hJ : J = [] := hs
        subst hJ
        exact .inr ⟨rfl, ⟨_, _, _, rfl⟩, hu, by simp⟩
      | some w => exact .inl (.leave rfl hs hn)
    | complete => exact ⟨_, rfl, by simp, .inl (.close hs hn)⟩
  | @act ph env pay cur N A a t J n hs hn hN =>
    rcases move_frame h rfl with ⟨rfl, h₁, rfl, rfl⟩ | ⟨N', h₁, hm⟩
    · exact ⟨_, rfl, by simp [Ev.OnWay, Ev.id], .inl (.close hs hn)⟩
    · obtain ⟨h₂, h₃, h₄⟩ := (move_shift hm).above hn hN
      obtain ⟨ph', env', pay', cur', k', n'⟩ := q'
      simp only at h₁; subst h₁
      refine ⟨_, ?_, fun e' he => ⟨.inr (h₄ e' he), fun i w' hc hi => ?_⟩, .inl (.act hs h₂ h₃)⟩
      · cases e with
        | none => rfl
        | some e =>
          have := h₄ e rfl
          cases e <;>
            first | rfl | (simp only [Ev.id] at this; simp [removals, Ev.retired?, Nat.not_lt.2 this])
      · have := h₄ e' he
        subst hc; exact absurd hi (Nat.not_lt.2 this)

/-- A local position of the exit path is kept by the transition of the machine that makes it: only an
operation of a user form, or the C7 at the end of its entry function, can end the context of the control (B1.1.3, B7.11). -/
theorem step_control {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} (hσ : ControlLive σ)
    (h : Step P E m σ a (.running σ')) (hq : σ.Q a.ctx = some q) (hu : q.phase.User)
    (hc : ∀ h x b f, q.cur ≠ .run (.op h x b f)) (hend : q.cur = .run .skip → q.kont ≠ []) (hk : ∀ q₁, σ'.Q a.ctx = some q₁ → q₁ = q') :
    σ'.Q a.ctx = some q' := by
  have hreg : lifeOf σ.st.S a.ctx ≠ none := by rw [live_iff_life.1 ((hσ _).1 (by simp [hq]))]; simp
  have some_of : σ'.Q a.ctx ≠ none → σ'.Q a.ctx = some q' := by
    intro hne
    cases h' : σ'.Q a.ctx with
    | none => exact absurd h' hne
    | some q₁ => rw [hk q₁ h']
  apply some_of
  cases h with
  | tau => simp [Config.next, CtlChange.apply, Act.ctx]
  | complete => simp [Config.next, CtlChange.apply, Act.ctx]
  | failed => simp [Config.next, CtlChange.apply, Act.ctx]
  | @op d q₀ r o out hd hr ho hout =>
    rw [show σ.Q d = some q from hq] at hd; cases hd
    cases r with
    | ext y args =>
      rcases request_user hu hr with ⟨_, _, _, _, h, -⟩ | ⟨-, -, -, h⟩ | ⟨_, _, _, _, -, -, -, h⟩ |
        ⟨_, _, _, _, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨-, -, -, h⟩
      · exact absurd h (hc _ _ _ _)
      all_goals cases h
    | core d' =>
      have hret : out.retire = false := by
        obtain ⟨-, -, -, -, -, hret⟩ := id hout
        rw [hret]
        cases d' <;> first | rfl | exact absurd (finish_end hr).2.2 (hend (finish_end hr).2.1)
      show Config.Q (σ.next d ⟨if out.retire then none else some (resume P q out.w), P.brings q σ.st.S out⟩ out.st) d ≠ none
      rw [next_self hE hσ (show σ.Q d = some q from hq) hr hout, hret]; simp

/-- A context whose control has been removed at its termination has no later event (B1.1.3, B1.6). -/
theorem gone_trail {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {s₀ s : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) s₀ h s) :
    ∀ σ, s₀ = .running σ → ControlLive σ → lifeOf σ.st.S c ≠ none → σ.Q c = none →
      trail c h = [] ∧ ctlAt c s = none := by
  induction hr with
  | nil => intro σ hs _ _ hq; subst hs; exact ⟨rfl, hq⟩
  | @cons σ₁ a s₁ s₂ h hs hr' ih =>
    intro σ h₀ hσ hl hq
    cases h₀
    have he : eventAt c (σ₁, a) = [] := by simp only [eventAt, hq]; split <;> rfl
    have hcons : trail c ((σ₁, a) :: h) = trail c h := by
      show eventAt c (σ₁, a) ++ trail c h = _
      rw [he]; rfl
    cases s₁ with
    | stopped σ₂ =>
      have hsame : σ₂ = σ₁ := by cases hs <;> rfl
      subst hsame; cases hr'
      exact ⟨hcons.trans rfl, hq⟩
    | running σ₂ =>
      have hσ₂ := controlLive_step hE hσ hs
      have hdone : lifeOf σ₁.st.S c = some .done := by
        cases hl' : lifeOf σ₁.st.S c with
        | none => exact absurd hl' hl
        | some x => cases x with
          | done => rfl
          | live => exact absurd hq ((hσ c).2 (live_iff_life.2 hl'))
      have hq₂ : σ₂.Q c = none := by
        cases hq₂ : σ₂.Q c with
        | none => rfl
        | some q₁ =>
          have := live_iff_life.1 ((hσ₂ c).1 (by simp [hq₂]))
          rw [step_dead hE hs hdone] at this; cases this
      rw [hcons]
      exact ih σ₂ rfl hσ₂ (step_registered hE hs hl) hq₂

/-- B2.6.1–2, B2.8.1, B5.6.2–3, on every prefix of every execution that starts on an exit path, whatever the
interleaving, the waits and the interruptions; the identities of the suffix are below `n₀`. Its events
concern the suffix, or activations entered since the departure. Either the closing has not landed: its
removals below `n₀` are an ordered prefix of the suffix `D`, and the rest is still to leave; or the prefix
has a first landing: every configuration before it is on the path, all the suffix has been removed in order,
and the continuation of the target has received the payload of the departure. -/
theorem run_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n₀ : Nat}
    {w : Option Way} {v : Option LVal} {K : List (Kont Θ X)} {s₀ s : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) s₀ h s) :
    ∀ (σ : Config (Ctl Θ X)) (q : Ctl Θ X) (D : List Nat), s₀ = .running σ → ControlLive σ →
      σ.Q c = some q → q.phase.Begun → OnPath n₀ w v K D q → (∀ i ∈ D, i < n₀) →
      (∃ q' D', (∀ q₁, ctlAt c s = some q₁ → q₁ = q') ∧ OnPath n₀ w v K D' q' ∧
        D = (removals (trail c h)).filter (· < n₀) ++ D' ∧ ∀ e ∈ trail c h, e.OnWay n₀ w D) ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) s₀ h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ Landed v K q₁ w ∧
        (∀ p ∈ h₁, ∃ q' D', p.1.Q c = some q' ∧ OnPath n₀ w v K D' q') ∧
        (removals (trail c h₁)).filter (· < n₀) = D ∧ ∀ e ∈ trail c h₁, e.OnWay n₀ w D := by
  induction hr with
  | nil s =>
    intro σ q D h₀ _ hq _ hp _
    subst h₀
    exact .inl ⟨q, D, fun q₁ h => by rw [show σ.Q c = some q₁ from h] at hq; exact Option.some.inj hq,
      hp, rfl, by simp [trail]⟩
  | @cons σ a s₁ s₂ h hs hr' ih =>
    intro σ₀ q D h₀ hσ hq hb hp hD
    cases h₀
    have hcons : trail c ((σ, a) :: h) = eventAt c (σ, a) ++ trail c h := rfl
    cases s₁ with
    | stopped σ₂ =>
      have hsame : σ₂ = σ := by cases hs <;> rfl
      subst hsame
      have he : eventAt c (σ₂, a) = [] := by
        cases hs with
        | trap | exhausted => simp only [eventAt, eventOf]; split <;> simp
      cases hr'
      rw [hcons, he]
      exact .inl ⟨q, D, fun q₁ h => by rw [show σ₂.Q c = some q₁ from h] at hq; exact Option.some.inj hq,
        hp, rfl, by simp [trail]⟩
    | running σ₂ =>
      have hσ₂ := controlLive_step hE hσ hs
      rcases step_move hE hσ hs hq hb with ⟨hn, hk⟩ | ⟨hd, q₂, hmv, hk⟩
      · -- another context
        have he : eventAt c (σ, a) = [] := by simp [eventAt, hn]
        rcases ih σ₂ q D rfl hσ₂ hk hb hp hD with h' | ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, h₃, h₄, h₅, h₆⟩
        · rw [hcons, he]; exact .inl h'
        · refine .inr ⟨(σ, a) :: h₁, h₂, σ₁, q₁, rfl, .cons hs hr₁, hr₂, h₃, h₄,
            List.forall_mem_cons.2 ⟨⟨q, D, hq, hp⟩, h₅⟩, ?_⟩
          have hcons' : trail c ((σ, a) :: h₁) = trail c h₁ := by
            show eventAt c (σ, a) ++ trail c h₁ = _
            rw [he]; rfl
          rw [hcons']; exact h₆
      · -- a step of `c`
        have he : eventAt c (σ, a) = (eventOf q σ.st.S a).toList := by simp [eventAt, hd, hq]
        obtain ⟨D', hD', hev, hnext⟩ := path_move hp hD hmv
        have hsub : ∀ i ∈ D', i ∈ D := fun i hi => by rw [hD']; simp [hi]
        have hev' : ∀ e ∈ eventAt c (σ, a), e.OnWay n₀ w D := by
          rw [he]; intro e hm; exact hev e (by simpa using hm)
        have join : ∀ {g : List (Config (Ctl Θ X) × Act Θ X)}, (∀ e ∈ trail c g, e.OnWay n₀ w D') →
            ∀ e ∈ trail c ((σ, a) :: g), e.OnWay n₀ w D := by
          intro g hg e hm
          rcases List.mem_append.1 (show e ∈ eventAt c (σ, a) ++ trail c g from hm) with hm | hm
          · exact hev' e hm
          · exact ⟨(hg e hm).1.imp (hsub _) id, (hg e hm).2⟩
        have cat : ∀ g : List (Config (Ctl Θ X) × Act Θ X),
            (removals (trail c ((σ, a) :: g))).filter (· < n₀) =
              (removals (eventOf q σ.st.S a).toList).filter (· < n₀) ++
                (removals (trail c g)).filter (· < n₀) := by
          intro g
          show (removals (eventAt c (σ, a) ++ trail c g)).filter _ = _
          rw [he, removals_append, List.filter_append]
        rcases hnext with hp' | ⟨rfl, hland, hu, hcur⟩
        · cases hq₂ : σ₂.Q c with
          | none =>
            have hreg : lifeOf σ₂.st.S c ≠ none :=
              step_registered hE hs (by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp)
            obtain ⟨h₁, h₂⟩ := gone_trail hE hr' σ₂ rfl hσ₂ hreg hq₂
            refine .inl ⟨q₂, D', (fun q₁ h => by rw [h₂] at h; cases h), hp', ?_, join (by simp [h₁])⟩
            rw [cat, h₁]; simpa [removals] using hD'
          | some q₃ =>
            obtain rfl := hk q₃ hq₂
            rcases ih σ₂ q₃ D' rfl hσ₂ hq₂ hmv.begun hp' (fun i hi => hD i (hsub i hi)) with
              ⟨q', D'', h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, h₃, h₄, h₅, h₆, h₇⟩
            · refine .inl ⟨q', D'', h₁, h₂, ?_, join h₄⟩
              rw [cat, List.append_assoc, ← h₃]; exact hD'
            · refine .inr ⟨(σ, a) :: h₁, h₂, σ₁, q₁, rfl, .cons hs hr₁, hr₂, h₃, h₄,
                List.forall_mem_cons.2 ⟨⟨q, D, hq, hp⟩, h₅⟩, ?_, join h₇⟩
              rw [cat, h₆]; exact hD'.symm
        · subst hd
          refine .inr ⟨[(σ, a)], h, σ₂, q₂, rfl, .cons hs (.nil _), hr', step_control hE hσ hs hq hu (fun _ _ _ _ => hcur _) (fun h => absurd h (hcur _)) hk,
            hland, by simpa using ⟨q, hq, D, hp⟩, ?_, join (by simp [trail])⟩
          rw [cat]; simpa [trail, removals] using hD'.symm

theorem liveK_append (J K : List (Kont Θ X)) : liveK (J ++ K) = liveK J ++ liveK K := by
  induction J with
  | nil => rfl
  | cons κ J ih => cases κ <;> simp [liveK, ih]

theorem Moves.begun {q q' : Ctl Θ X} {es : List (Ev Θ X)} (h : Moves Θ X q es q') (hb : q.phase.Begun) :
    q'.phase.Begun := by
  cases h with
  | refl => exact hb
  | step _ h => exact h.begun

theorem controlLive_run {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ σ' : Config (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)} (hσ : ControlLive σ)
    (hr : Run (Step P E m) (.running σ) h (.running σ')) : ControlLive σ' :=
  (hr.invariant (Inv := ControlLive) (fun σ a σ' hσ h => by
    rcases h with h | h
    · exact controlLive_step hE hσ h
    · cases h <;> exact hσ) (fun σ₁ h => by rcases h with h | h <;> cases h; exact hσ)).2 σ' (.inl rfl)

/-- The start of a structured control (B1.6, B2.2.2): the code of an entry or of a new context runs, no
activation is live, and the plan is formed. -/
structure Ctl.Starts (q : Ctl Θ X) : Prop where
  user : q.phase.User
  live : q.live = []
  formed : q.Formed

/-- The start of a formed plan. -/
theorem starts {q : Ctl Θ X} {p : Plan Θ X} (hu : q.phase.User) (hc : q.cur = .run p) (hk : q.kont = [])
    (hp : p.Formed [] false) : q.Starts :=
  ⟨hu, by simp [Ctl.live, hc, hk, Cur.live, liveK], formed_start hc hk hp⟩

/-- The control reached by any prefix from a start is formed, and holds its activations inside each other:
their identities decrease from the innermost one, below the next identity (B2.2.2, B2.6.1). -/
theorem reached {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q q' : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (hq' : ctlAt c s = some q') :
    q'.Formed ∧ q'.phase.Begun ∧ Ledger Θ X q.next (trail c h) q'.next q'.live := by
  obtain ⟨q₁, hm, hL, hc⟩ := run_ledger hE hr hσ hq h0.user.begun h0.live
  obtain rfl := hc q' hq'
  exact ⟨moves_formed hm h0.formed, hm.begun h0.user.begun, hL⟩

/-- The identities of a part of the live activations are distinct and below the next identity. -/
theorem Ledger.part {n₀ n : Nat} {es : List (Ev Θ X)} {L : List (Activation Θ X × Stage Θ X)}
    (h : Ledger Θ X n₀ es n L) {D : List Nat} (hs : D.Sublist (L.map (·.1.id))) :
    D.Nodup ∧ ∀ i ∈ D, i < n := by
  refine ⟨(h.sorted.sublist hs).imp fun h => (Nat.ne_of_lt h).symm, fun i hi => ?_⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (hs.subset hi)
  exact (h.bound p hp).2

/-- The path of a closing of a control that a start has reached, on every prefix from it: the general form of
`exit_path` and `end_path`. -/
theorem path_of {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₀ h : List (Config (Ctl Θ X) × Act Θ X)} {σ₀ σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q₀ q : Ctl Θ X} {w : Option Way} {K : List (Kont Θ X)} {D : List Nat}
    (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀)
    (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q)
    (hr : Run (Step P E m) (.running σ) h s) (hp : OnPath q.next w q.pay K D q)
    (hs : D.Sublist (q.live.map (·.1.id))) :
    D.Nodup ∧
    ((∃ q' D', (∀ q₁, ctlAt c s = some q₁ → q₁ = q') ∧ OnPath q.next w q.pay K D' q' ∧
        D = (removals (trail c h)).filter (· ∈ D) ++ D' ∧ ∀ e ∈ trail c h, e.OnWay q.next w D) ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ Landed q.pay K q₁ w ∧
        (∀ p ∈ h₁, ∃ q' D', p.1.Q c = some q' ∧ OnPath q.next w q.pay K D' q') ∧
        (removals (trail c h₁)).filter (· ∈ D) = D ∧ ∀ e ∈ trail c h₁, e.OnWay q.next w D) := by
  obtain ⟨-, hb, hL⟩ := reached hE hr₀ hσ hq₀ h0 (show ctlAt c (.running σ) = some q from hq)
  obtain ⟨hnd, hlt⟩ := hL.part hs
  have hσ₁ : ControlLive σ := controlLive_run hE hσ hr₀
  have conv : ∀ es : List (Ev Θ X), (∀ e ∈ es, e.OnWay q.next w D) →
      (removals es).filter (· < q.next) = (removals es).filter (· ∈ D) := by
    intro es hes
    refine List.filter_congr fun i hi => ?_
    obtain ⟨e, he, hi⟩ := List.mem_filterMap.1 hi
    have hid : e.id = i := by cases e <;> simp_all [Ev.retired?, Ev.id]
    have := (hes e he).1
    rw [hid] at this
    by_cases hd : i ∈ D
    · simp [hd, hlt i hd]
    · simp [hd, Nat.not_lt.2 (this.resolve_left hd)]
  refine ⟨hnd, ?_⟩
  rcases run_path hE hr σ q D rfl hσ₁ hq hb hp hlt with
    ⟨q', D', h₁, h₂, h₃, h₄⟩ | ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, h₃, h₄, h₅, h₆, h₇⟩
  · exact .inl ⟨q', D', h₁, h₂, by rw [← conv _ h₄]; exact h₃, h₄⟩
  · exact .inr ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, h₃, h₄, h₅, by rw [← conv _ h₇]; exact h₆, h₇⟩

/-- B2.6.1–2, B2.8.1, on every prefix after the departure of a transfer by `w`, in every execution from a
well-formed start and whatever the interleaving. The target is active at the departure: the continuations are
a suffix `J` and a retained prefix `K` that begins with the target. Then:

* before the landing, the control is on the exit path: `K` is unchanged, the payload of the departure is
  held by the path, through the actions too, and the removals projected onto the identities of the suffix
  are an ordered prefix of them, each once; the rest is still to leave;
* or the prefix has a first landing, before which the control was on the path: every activation of the suffix
  has been removed, in order and once, and the continuation of the target has received the payload.

No event concerns an activation of the retained prefix before the landing, and each activation of the suffix
is closed by `w` itself, so with its reason (B5.6.1). -/
theorem exit_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₀ h : List (Config (Ctl Θ X) × Act Θ X)} {σ₀ σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q₀ q : Ctl Θ X} {w : Way} (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ))
    (hσ : ControlLive σ₀) (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q)
    (hc : q.cur = .leave w) (hr : Run (Step P E m) (.running σ) h s) :
    ∃ J K, q.kont = J ++ K ∧ Suffix (some w) J K ∧ (ids J).Nodup ∧
      ((∃ q' D', (∀ q₁, ctlAt c s = some q₁ → q₁ = q') ∧ OnPath q.next (some w) q.pay K D' q' ∧
          ids J = (removals (trail c h)).filter (· ∈ ids J) ++ D' ∧
          ∀ e ∈ trail c h, e.OnWay q.next (some w) (ids J)) ∨
        ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧
          Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ Landed q.pay K q₁ (some w) ∧
          (∀ p ∈ h₁, ∃ q' D', p.1.Q c = some q' ∧ OnPath q.next (some w) q.pay K D' q') ∧
          (removals (trail c h₁)).filter (· ∈ ids J) = ids J ∧
          ∀ e ∈ trail c h₁, e.OnWay q.next (some w) (ids J)) := by
  obtain ⟨hf, -, -⟩ := reached hE hr₀ hσ hq₀ h0 (show ctlAt c (.running σ) = some q from hq)
  have ht : w.target ∈ targets q.kont := by have := hf.1; rwa [hc] at this
  obtain ⟨J, K, hk, hs⟩ := suffix_of_target ht
  refine ⟨J, K, hk, hs, path_of hE hr₀ hσ hq₀ h0 hq hr ?_ ?_⟩
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc hk; subst hc; subst hk
    exact .leave rfl hs (Nat.le_refl _)
  · simp [Ctl.live, hc, hk, Cur.live, liveK_append, ids]

/-- B2.8.1, B5.6.2–3: the same for the normal end of an activation `A`, whose path has only this activation,
and which lands at the continuation that encloses it. -/
theorem end_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₀ h : List (Config (Ctl Θ X) × Act Θ X)} {σ₀ σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q₀ q : Ctl Θ X} {A : Activation Θ X} {t : List (Todo Θ X)}
    (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀)
    (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q) (hc : q.cur = .close none A t)
    (hr : Run (Step P E m) (.running σ) h s) :
    (∃ q' D', (∀ q₁, ctlAt c s = some q₁ → q₁ = q') ∧ OnPath q.next none q.pay q.kont D' q' ∧
        [A.id] = (removals (trail c h)).filter (· ∈ [A.id]) ++ D' ∧
        ∀ e ∈ trail c h, e.OnWay q.next none [A.id]) ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Run (Step P E m) (.running σ) h₁ (.running σ₁) ∧
        Run (Step P E m) (.running σ₁) h₂ s ∧ σ₁.Q c = some q₁ ∧ Landed q.pay q.kont q₁ none ∧
        (∀ p ∈ h₁, ∃ q' D', p.1.Q c = some q' ∧ OnPath q.next none q.pay q.kont D' q') ∧
        (removals (trail c h₁)).filter (· ∈ [A.id]) = [A.id] ∧
        ∀ e ∈ trail c h₁, e.OnWay q.next none [A.id] := by
  refine (path_of hE hr₀ hσ hq₀ h0 hq hr ?_ ?_).2
  · obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hc; subst hc
    exact .close (J := []) rfl (Nat.le_refl _)
  · simp [Ctl.live, hc, Cur.live]

/-- An exit path is not a landing (B5.6.3): in particular the state in which every removal of the suffix is
done, and the target not reached yet, is still on the path. -/
theorem OnPath.not_landed {n₀ : Nat} {w : Option Way} {v : Option LVal} {K : List (Kont Θ X)}
    {D : List Nat} {q : Ctl Θ X} (h : OnPath n₀ w v K D q) : ¬ Landed v K q w := by
  intro hl
  have long : ∀ {N J R : List (Kont Θ X)} {κ : Kont Θ X}, N ++ κ :: (J ++ K) = R → R.length ≤ K.length →
      False := fun h hl => by
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons] at this
    omega
  cases h with
  | leave hw => subst hw; obtain ⟨_, _, _, _, _, -, h⟩ := hl; cases congrArg Ctl.cur h
  | close =>
    cases w with
    | none => obtain ⟨_, _, _, h⟩ := hl; cases congrArg Ctl.cur h
    | some w => obtain ⟨_, _, _, _, _, -, h⟩ := hl; cases congrArg Ctl.cur h
  | act =>
    cases w with
    | none => obtain ⟨_, _, _, h⟩ := hl; exact long (congrArg Ctl.kont h) (Nat.le_refl _)
    | some w => obtain ⟨_, _, _, _, _, hK, h⟩ := hl; exact long (congrArg Ctl.kont h) (by simp [hK])

/-- The control that performs an event of a history. -/
theorem Moves.split {q q' : Ctl Θ X} {es : List (Ev Θ X)} (h : Moves Θ X q es q') :
    ∀ {es₁ es₂ : List (Ev Θ X)} {e : Ev Θ X}, es = es₁ ++ e :: es₂ →
      ∃ q₁ q₂, Moves Θ X q es₁ q₁ ∧ Move Θ X q₁ (some e) q₂ := by
  induction h with
  | refl => intro es₁ es₂ e h; simp at h
  | @step q₁ q₂ es e₀ hm hmv ih =>
    intro es₁ es₂ e h
    cases e₀ with
    | none => exact ih (by simpa using h)
    | some e₀ =>
      rcases List.eq_nil_or_concat es₂ with rfl | ⟨es₃, e₁, rfl⟩
      · obtain ⟨rfl, h'⟩ := List.append_inj' h rfl
        cases h'; exact ⟨_, _, hm, hmv⟩
      · refine ih (es₂ := es₃) ?_
        rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
        exact (List.append_inj' h rfl).1

/-- The history of a removed activation contains its removal (B2.2.2). -/
theorem Story.gone {i : Nat} {E : List (Ev Θ X)} (h : Story Θ X i E none) : .retire i ∈ E := by
  cases h; simp

/-- The steps of a closing concern the innermost live activation. -/
theorem Shift.innermost {n n' : Nat} {L L' : List (Activation Θ X × Stage Θ X)} {e : Ev Θ X}
    (h : Shift Θ X n L (some e) n' L') (hd : ∀ i d, e ≠ .enter i d) (ha : ∀ i a, e ≠ .enroll i a) :
    ∃ A s L₀, L = (A, s) :: L₀ ∧ A.id = e.id := by
  cases h with
  | enter => exact absurd rfl (hd _ _)
  | enroll => exact absurd rfl (ha _ _)
  | _ => exact ⟨_, _, _, rfl, rfl⟩

/-- B2.8.1, B5.6.2: when an activation is removed, frees its unit, or completes one of its actions, every
activation entered inside it before has been removed. In particular the activations of an action are removed
before the activation that carries it, and the cursor of a closing advances only after the action and
all its nested closings are complete. -/
theorem nested_first {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) {es₁ es₂ : List (Ev Θ X)} {e : Ev Θ X}
    (ht : trail c h = es₁ ++ e :: es₂) (hd : ∀ i d, e ≠ .enter i d) (ha : ∀ i a, e ≠ .enroll i a) :
    ∀ j d, .enter j d ∈ es₁ → e.id < j → .retire j ∈ es₁ := by
  intro j d hj hij
  obtain ⟨q', hm, -⟩ := run_moves hE hr hσ hq h0.user.begun
  obtain ⟨q₁, q₂, h₁, h₂⟩ := hm.split ht
  have hL := moves_ledger h₁ h0.live
  obtain ⟨A, s, L, hl, hid⟩ := (move_shift h₂).innermost hd ha
  rw [hl] at hL
  have hin : j ∈ es₁.filterMap Ev.entered? := List.mem_filterMap.2 ⟨_, hj, rfl⟩
  rw [hL.entered, List.mem_range'] at hin
  obtain ⟨x, hx, rfl⟩ := hin
  have hgone := hL.gone (q.next + 1 * x) (by omega) (by omega) fun hm => by
    rcases List.mem_cons.1 hm with h | h
    · simp only at h; omega
    · have := (List.pairwise_cons.1 hL.sorted).1 _ h; simp only at this; omega
  exact (List.mem_filter.1 hgone.gone).1

/-! ## The closing of the units -/

/-- The unit created by an event for its activation (B2.1.4). -/
def Ev.created? : Ev Θ X → Option UnitRef
  | .create _ u => some u
  | _ => none

/-- The unit freed by an event for its activation (B2.1.5). -/
def Ev.freed? : Ev Θ X → Option UnitRef
  | .free _ u => some u
  | _ => none

/-- The units created for the activation `i` in a history, and those that its O13 have freed. -/
def created (i : Nat) (es : List (Ev Θ X)) : List UnitRef := (eventsOf i es).filterMap Ev.created?
def freed (i : Nat) (es : List (Ev Θ X)) : List UnitRef := (eventsOf i es).filterMap Ev.freed?

/-- In the history of one activation, the created unit is freed, or still due; there is at most one
(B2.1.3–5). -/
theorem Story.units {i : Nat} {E : List (Ev Θ X)} {x : Option (Activation Θ X × Stage Θ X)}
    (h : Story Θ X i E x) :
    E.filterMap Ev.created? = E.filterMap Ev.freed? ++ (x.bind (·.1.unit)).toList ∧
      (E.filterMap Ev.created?).length ≤ 1 ∧
      ∀ A, x = some (A, .opening) → A.unit = none ∧ E.filterMap Ev.created? = [] := by
  induction h with
  | enter d => simp [List.filterMap_cons, Ev.created?, Ev.freed?]
  | opened _ _ ih | intro _ _ ih | fin _ ih => exact ⟨by simpa [Activation.introduce] using ih.1, ih.2.1, by simp⟩
  | create u _ _ ih =>
    obtain ⟨h₁, -, h₃⟩ := ih
    obtain ⟨hu, hc⟩ := h₃ _ rfl
    have hf : List.filterMap Ev.freed? _ = [] := (List.append_eq_nil_iff.1 (hc ▸ h₁).symm).1
    simp [List.filterMap_cons, Ev.created?, Ev.freed?, hc, hf]
  | enroll _ _ ih | close _ _ ih | start _ ih | finish _ ih =>
    exact ⟨by simpa [List.filterMap_cons, Activation.enroll, Ev.created?, Ev.freed?] using ih.1,
      by simpa [List.filterMap_cons, Ev.created?] using ih.2.1, by simp⟩
  | free _ hu ih =>
    exact ⟨by simpa [List.filterMap_cons, Ev.created?, Ev.freed?, hu] using ih.1, by simpa [List.filterMap_cons, Ev.created?] using ih.2.1, by simp⟩
  | retire _ hu ih =>
    exact ⟨by simpa [List.filterMap_cons, Ev.created?, Ev.freed?, hu] using ih.1, by simpa [List.filterMap_cons, Ev.created?] using ih.2.1, by simp⟩

/-- B2.1.3–5, B2.8.1, step 4, on every prefix `h` of every execution, for the activation `i` of a context
that started without any: at most one unit is created for it; only a created unit is freed, once; it is
due as long as the activation is live and its own O13 has not succeeded; once the activation is removed, the
O13 of each unit created for it has succeeded. An activation without a created unit has no O13. As the
statement holds for each shorter prefix, the creation precedes the O13, which precedes the removal. -/
theorem run_units {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (i : Nat) :
    (created i (trail c h)).length ≤ 1 ∧ (freed i (trail c h)) <+: (created i (trail c h)) ∧
      (.retire i ∈ trail c h → created i (trail c h) = freed i (trail c h)) ∧
      ∀ q', ctlAt c s = some q' → ∀ p ∈ q'.live, p.1.id = i →
        created i (trail c h) = freed i (trail c h) ++ p.1.unit.toList := by
  obtain ⟨q₁, -, hL, hc⟩ := run_ledger hE hr hσ hq h0.user.begun h0.live
  have live : ∀ p ∈ q₁.live, p.1.id = i → Story Θ X i (eventsOf i (trail c h)) (some p) := by
    rintro p hp rfl; exact hL.live p hp
  have hall : eventsOf i (trail c h) = [] ∨ ∃ x, Story Θ X i (eventsOf i (trail c h)) x := by
    by_cases hr : q.next ≤ i ∧ i < q₁.next
    · by_cases hl : i ∈ q₁.live.map (·.1.id)
      · obtain ⟨p, hp, hi⟩ := List.mem_map.1 hl
        exact .inr ⟨_, live p hp hi⟩
      · exact .inr ⟨_, hL.gone i hr.1 hr.2 hl⟩
    · exact .inl (hL.other i (by omega))
  refine ⟨?_, ?_, fun hret => ?_, fun q' hq' p hp hi => ?_⟩
  · rcases hall with h' | ⟨x, h'⟩
    · simp [created, h']
    · exact h'.units.2.1
  · rcases hall with h' | ⟨x, h'⟩
    · simp [created, freed, h']
    · exact ⟨_, h'.units.1.symm⟩
  · have hret' : .retire i ∈ eventsOf i (trail c h) := List.mem_filter.2 ⟨hret, by simp [Ev.id]⟩
    rcases hall with h' | ⟨x, h'⟩
    · rw [h'] at hret'; cases hret'
    · cases x with
      | none => simpa [created, freed] using h'.units.1
      | some p => exact absurd hret' (h'.live (by simp))
  · obtain rfl := hc q' hq'
    exact (live p hp hi).units.1

/-- B2.1.5, B2.8.1, step 4: the O13 of a unit is a legal request of its own closing, whose rest is done, for
the unit that the activation has created. After it every place of the unit, and of the storage that the
unit owns, is dead (S1 §70). Conversely every O13 of the user code of a context is one of these. -/
theorem free_step {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {s : RunState (Ctl Θ X)} {q : Ctl Θ X} (h : Step P E m σ a s) (hq : σ.Q a.ctx = some q)
    (hb : q.phase.Begun) :
    (∀ i u, eventOf q σ.st.S a = some (.free i u) → ∃ w A o ls, q.cur = .close w A [] ∧ A.id = i ∧
      A.unit = some u ∧ a = .op a.ctx (.core (.free u.root u.auth)) o ls none ∧
      Legal a.ctx (.free u.root u.auth : Demand Θ) σ.st ∧
      ∀ p, FreedPlace σ.st.S.P u.root p → (stateAt s).dead p = true) ∧
    ∀ p b o ls n, a = .op a.ctx (.core (.free p b)) o ls n →
      ∃ i u, eventOf q σ.st.S a = some (.free i u) := by
  cases h with
  | tau hq' ht =>
    refine ⟨fun i u he => ?_, by simp⟩
    simp only [eventOf, tauEvent] at he
    split at he <;> first | (cases he; done) | (simp [Option.bind_eq_some_iff, Option.map_eq_some_iff] at he)
  | complete => exact ⟨by simp [eventOf], by simp⟩
  | failed => exact ⟨by simp [eventOf], by simp⟩
  | trap | exhausted => exact ⟨by simp [eventOf], by simp⟩
  | @op c q₀ r o out hq' hr ho hout =>
    rw [show σ.Q c = some q from hq] at hq'; cases hq'
    obtain ⟨-, h₂, -, h₄⟩ := unit_event (S := σ.st.S) (o := o) hb hr
    refine ⟨fun i u he => ?_, fun p b o' ls n he => ?_⟩
    · obtain ⟨w, A, hcur, hid, hu, rfl⟩ := (h₂ i u).1 he
      obtain ⟨res, hs, -, -, hf, -⟩ := hout
      obtain ⟨hk, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
      refine ⟨w, A, o, out.lbls, hcur, hid, hu, by rw [brings_core hr trivial hf]; rfl, ⟨hk, hs.2.1⟩, fun p hp => ?_⟩
      show out.st.S.dead p = true
      rw [hS]
      exact (free_unit_dead (Guarded.ok_iff.2 ⟨hk, rfl⟩) hp).1
    · simp only [Act.op.injEq] at he
      exact h₄ p b he.2.1

/-- B2.8.1, B1.2: while the request at the head of a context is illegal or waits, the context has no event, so
it frees no unit and removes no activation. -/
theorem pending_trail {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ : Config (Ctl Θ X)} {c : Nat} (h : Pending P E σ c .reject ∨ Pending P E σ c .waiting)
    {a : Act Θ X} {s : RunState (Ctl Θ X)} (hs : Step P E m σ a s) : eventAt c (σ, a) = [] := by
  simp [eventAt, pending_no_step hE h hs]

/-- B2.8.2: no O13 and no removal follows a defined global stop (B1-D01), even if a unit is still due. -/
theorem stopped_trail {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.stopped σ) h s) : trail c h = [] := by
  rw [hr.stopped.1]; rfl

/-- B2.8.2: at the request of the O7 of the entry, no activation is live and no automatic unit of the
invocation is due: every activation entered has been removed, and every unit created has been freed by its
own O13. -/
theorem epilogue_units {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ σ' : Config (Ctl Θ X)} {q q' : Ctl Θ X}
    (hr : Run (Step P E m) (.running σ) h (.running σ')) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (hq' : σ'.Q c = some q')
    (ho : request P q' = some (.core .bootExit)) :
    q'.live = [] ∧ (∀ i d, .enter i d ∈ trail c h → .retire i ∈ trail c h) ∧
      ∀ i, created i (trail c h) = freed i (trail c h) := by
  obtain ⟨-, hb, hL⟩ := reached hE hr hσ hq h0 (show ctlAt c (.running σ') = some q' from hq')
  have hlive : q'.live = [] := by
    by_cases hu : q'.phase.User
    · rcases request_user hu ho with ⟨hd, _, _, _, -, h⟩ | ⟨-, h₁, h₂, -⟩ | ⟨A, _, u, d, -, -, h, hd⟩ |
        ⟨_, _, e, _, d, -, h, hd⟩ | ⟨_, _, _, -, -, h⟩ | ⟨_, _, -, -, h⟩ | ⟨I, k, -, -, h⟩ | ⟨_, _, _, -, -, h⟩ | ⟨-, -, -, h⟩
      · cases hd <;> simp [Head.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
        rename_i e
        cases e <;> simp [EndOp.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      · simp [Ctl.live, h₁, h₂, Cur.live, liveK]
      · cases hd
        simp [UnitDecl.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      · cases hd
        cases e <;> simp [EndOp.request, Option.map_eq_some_iff, Option.bind_eq_some_iff] at h
      · cases h
      · cases h
      · rcases back_cases (Θ := Θ) q' I k with ⟨t, -, -, he, -⟩ | ⟨-, he, -⟩ <;> rw [he] at h <;> cases h
      · cases h
      · cases h
    · obtain ⟨ph, env, pay, cur, k, n⟩ := q'
      cases ph with
      | prep n => exact absurd rfl (hb n)
      | returned => simp [request] at ho
      | completed => simp [request] at ho
      | delivered =>
        cases cur with
        | run p => cases p <;> cases k <;> cases ho; simp [Ctl.live, Cur.live, liveK]
        | _ => cases ho
      | entry => exact absurd trivial hu
      | body => exact absurd trivial hu
  rw [hlive] at hL
  have hret : ∀ i, q.next ≤ i → i < q'.next → .retire i ∈ trail c h := fun i h₁ h₂ =>
    (List.mem_filter.1 (hL.gone i h₁ h₂ (by simp)).gone).1
  refine ⟨hlive, fun i d hi => ?_, fun i => ?_⟩
  · have hin : i ∈ (trail c h).filterMap Ev.entered? := List.mem_filterMap.2 ⟨_, hi, rfl⟩
    rw [hL.entered, List.mem_range'] at hin
    obtain ⟨x, hx, rfl⟩ := hin
    exact hret _ (by omega) (by omega)
  · by_cases hi : q.next ≤ i ∧ i < q'.next
    · exact (run_units hE hr hσ hq h0 i).2.2.1 (hret i hi.1 hi.2)
    · simp [created, freed, hL.other i (by omega)]

end Ern.ControlFlow
