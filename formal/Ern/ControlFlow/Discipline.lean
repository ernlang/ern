import Ern.ControlFlow.Installation

/-!
# The witnesses of an activation and the discipline of its result authority (B3.2.2–3, B4.6.2)

* `ExercisedVia`: the exercise of an authority through the declared chain of its holders, and no other one;
* `Ask`: what an activation asks: an operation head, the unit of a scope and its end, or a prepared call. It is read on the plan, not on the
  request, which keeps no witness of an O12, of an O13, nor of the end of an authority that a place holds;
* `Ask.needs`: the witness that each independent operand requires, with its mode and its places; a declaration gives each one its route
  (`Ask.uses`), and a missing or a supernumerary witness is a formation error;
* `needs_acts`, `needs_rights`: the needs are complete. They cover each leaf on which the request acts and each right that the kernel asks for, whatever the
  provider that it finds, and whether the request is legal or not;
* `Disciplined`: the agreement of the witnesses with the state, their non-use of the result authority, and the effects that the request must not have on it;
* `disciplined_spares`: a disciplined request acts on no leaf that the result authority covers.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The exercise by a declared route -/

/-- The current frame exercises `a` in the mode `m` through the holder chain `R` (S1 §43; B3.2.2, `route`): it holds `a` itself for the empty chain; otherwise a
place holds `a`, and the first authority of the chain, itself exercised through the rest, allows `m` on each leaf of this place. -/
inductive ExercisedVia (s : S3) (m : Mode) : Nat → List Nat → Prop where
  | base {a : Nat} {y : Authority} : s.A[a]? = some y → y.active = true → m.le y.mode → y.holder = .frame s.top → ExercisedVia s m a []
  | held {a p b : Nat} {y : Authority} {R : List Nat} : s.A[a]? = some y → y.active = true → m.le y.mode → y.holder = .place p → ExercisedVia s m b R →
      (∀ l ∈ footprint s.P p, Access.Allows (effective s b l) m) → ExercisedVia s m a (b :: R)

/-- A declared route is one of the chains among which the kernel looks for one. -/
theorem ExercisedVia.exercisable {s : S3} {m : Mode} {a : Nat} {R : List Nat} (h : ExercisedVia s m a R) : s.ExercisableAt a m := by
  induction h with
  | base h₁ h₂ h₃ h₄ => exact .base h₁ h₂ h₃ h₄
  | held h₁ h₂ h₃ h₄ _ h₅ ih => exact .held h₁ h₂ h₃ h₄ ih h₅

/-- The kernel finds a route for each exercisable authority: the declaration chooses one, and creates no right. -/
theorem exercisedVia_of {s : S3} {m : Mode} {a : Nat} (h : s.ExercisableAt a m) : ∃ R, ExercisedVia s m a R := by
  induction h with
  | base h₁ h₂ h₃ h₄ => exact ⟨[], .base h₁ h₂ h₃ h₄⟩
  | held h₁ h₂ h₃ h₄ _ h₅ ih => obtain ⟨R, h⟩ := ih; exact ⟨_ :: R, .held h₁ h₂ h₃ h₄ h h₅⟩

/-- One check of a route (S1 §43): the authority `a`, exercised in the mode `m` through the holder chain `R`. -/
def viaB (s : S3) (m : Mode) : Nat → List Nat → Bool
  | a, [] => match s.A[a]? with
    | some y => y.active && decide (m.le y.mode) && decide (y.holder = .frame s.top)
    | none => false
  | a, b :: R => match s.A[a]? with
    | some y => y.active && decide (m.le y.mode) && (match y.holder with
      | .place p => viaB s m b R && decide (∀ l ∈ footprint s.P p, Access.Allows (effective s b l) m)
      | .frame _ => false)
    | none => false

theorem viaB_iff {s : S3} {m : Mode} : ∀ {R : List Nat} {a : Nat}, viaB s m a R = true ↔ ExercisedVia s m a R
  | [], a => by
    unfold viaB
    constructor
    · intro h
      split at h
      · rename_i y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        exact .base hy h.1.1 h.1.2 h.2
      · cases h
    · rintro (⟨h₁, h₂, h₃, h₄⟩)
      rw [h₁]; simp [h₂, h₃, h₄]
  | b :: R, a => by
    unfold viaB
    constructor
    · intro h
      split at h
      · rename_i y hy
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
        split at h₃
        · rename_i p hp
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h₃
          exact .held hy h₁ h₂ hp (viaB_iff.1 h₃.1) h₃.2
        · cases h₃
      · cases h
    · rintro (⟨⟩ | ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩)
      rw [h₁]; simp only [h₂, h₃, h₄, viaB_iff.2 h₅, decide_true, Bool.and_true, Bool.true_and, decide_eq_true_eq]
      exact h₆

instance (s : S3) (m : Mode) (a : Nat) (R : List Nat) : Decidable (ExercisedVia s m a R) := decidable_of_iff _ viaB_iff

/-! ## Needs and uses -/

/-- A witness that an operand requires (B3.2.2, table): the authority `a` exercised in the mode `m` on the leaves of the places `ps`; or, for an O3, the
right over the holder of `a`, if a place holds it. -/
inductive Need where
  | access (a : Nat) (ps : List Nat) (m : Mode)
  | holder (a : Nat)
deriving DecidableEq, Repr

/-- The designated authority of a need. -/
def Need.auth : Need → Nat
  | .access a _ _ | .holder a => a

/-- A witness (B3.2.2, `AuthorityWitness`): the need, and the declared route of its exercise. -/
structure Use where
  need : Need
  route : List Nat
deriving DecidableEq, Repr

/-- The right of the current frame over the holder of an authority that it releases (S1 §62.2; B3.2.3), through a declared route: it holds the authority itself, or it
exercises `Modify`, by the first authority of the route, over the place that holds it. -/
def HeldVia (s : S3) : Holder → List Nat → Prop
  | .frame f, R => f = s.top ∧ R = []
  | .place p, b :: R => ExercisedVia s .modify b R ∧ ∀ l ∈ footprint s.P p, Access.Allows (effective s b l) .modify
  | .place _, [] => False

instance (s : S3) (h : Holder) (R : List Nat) : Decidable (HeldVia s h R) := by
  cases h <;> cases R <;> unfold HeldVia <;> infer_instance

/-- The agreement of a witness with the state (B3.2.2; S1 §43, §62.2): the designated authority is exercised by its route in the required mode, and it has this
effective mode on each actual leaf of its places; for an O3, see `HeldVia`. -/
def Use.Agrees (s : S3) (u : Use) : Prop := match u.need with
  | .access a ps m => ExercisedVia s m a u.route ∧ ∀ p ∈ ps, ∀ l ∈ footprint s.P p, Access.Allows (effective s a l) m
  | .holder a => OptP (s.A[a]?) (fun y => HeldVia s y.holder u.route) False

instance (s : S3) (u : Use) : Decidable (u.Agrees s) := by unfold Use.Agrees; split <;> infer_instance

/-- What an activation asks at a point of its plan (B4.6.2): an operation head, the O14 of the unit of a scope, its O13, or the O6 of a prepared call. -/
inductive Ask (Θ : Contracts) (X : Type) where
  | head (h : Head Θ X)
  | unit (u : UnitDecl)
  | free (u : UnitRef)
  | call (c : Call) (g : Sig) (s : UnitShape)

/-- What the active evaluation asks, if its next step is not local. The O4 and the O7 that end an invocation are those of the protocol, and not of the plan. -/
def Cur.ask (P : Program Θ X) (env : Env) : Cur Θ X → Option (Ask Θ X)
  | .run (.op h _ _ _) => some (.head h)
  | .run (.call c) => (P.select env c.fn).map fun F => .call c F.sig F.frame
  | .opening A _ => A.decl.unit.map .unit
  | .close _ _ (.fin e :: _) => some (.head (.fin e))
  | .close _ A [] => A.unit.map .free
  | _ => none

/-- The witnesses that a head requires (B3.2.2, table), under the bindings `env`. The authority is the one that the operand designates. An anchor of an O5 and the
authority that an O8 stores are effects and need no exercise. -/
def Head.needs (env : Env) (h : Head Θ X) : Option (List Need) :=
  let on := fun (d : Opd) (m : Mode) => ((d.eval env).bind LVal.desig?).map fun t => [Need.access t.1 [t.2] m]
  match h with
  | .value _ _ | .pure _ _ | .join _ | .ext _ _ => some []
  | .readV d | .follow d _ | .observe d _ | .store d _ _ | .rmw d _ _ _ | .cas d _ _ _ _ _ => on d .observe
  | .write d _ | .endV d | .fin (.endV d) | .depend d _ | .install _ d | .pin d | .unpin d _ => on d .modify
  | .derive d m => on d m
  | .release d | .fin (.release d) => ((d.eval env).bind LVal.desig?).map fun t => [.holder t.1]
  | .split d rs => ((d.eval env).bind LVal.desig?).bind fun t => (regionsOf env rs).map fun ps => [.access t.1 ps.flatten .modify]
  | .transfer s d => ((s.eval env).bind LVal.desig?).bind fun t => ((d.eval env).bind LVal.desig?).map fun u => [.access t.1 [t.2] .modify, .access u.1 [u.2] .modify]

/-- The witnesses that an activation needs for what it asks: a unit exercises its provider and its owner; its end, the root of the unit. A call yields
authorities that the frame holds, and exercises none. -/
def Ask.needs (env : Env) : Ask Θ X → Option (List Need)
  | .head h => h.needs env
  | .unit u => ((u.prov.eval env).bind LVal.desig?).bind fun t => ((u.owner.eval env).bind LVal.desig?).map fun o => [.access t.1 [t.2] .modify, .access o.1 [o.2] .modify]
  | .free u => some [.access u.auth [u.root] .modify]
  | .call _ _ _ => some []

/-- The request of what is asked. -/
def Ask.request (env : Env) : Ask Θ X → Option (Req Θ X)
  | .head h => h.request env
  | .unit u => (u.request env).map .core
  | .free u => some (.core (.free u.root u.auth))
  | .call c g s => (c.bound env).bind fun t => if t.Fits g then some (.core (.enter (t.ceded g) s)) else none

/-- The declared routes, one for each need: each is a list of operands, whose designations name the authorities of the chain. They are fixed on the plan, before
any state is considered. -/
abbrev Routes := List (List Opd)

/-- The authorities of a declared route under the bindings of the point. -/
def routeOf (env : Env) (r : List Opd) : Option (List Nat) := (desigsOf env r).map (·.map (·.1))

/-- The witnesses declared for the needs `ns` by the routes `Rs` (B3.2.2, B4.6.2): one for each need. A missing one, a supernumerary one, or a route that is not bound is a
formation error. -/
def declared (env : Env) : List Need → Routes → Option (List Use)
  | [], [] => some []
  | n :: ns, r :: Rs => (routeOf env r).bind fun R => (declared env ns Rs).map (⟨n, R⟩ :: ·)
  | _, _ => none

/-- The declared witnesses of what is asked. -/
def Ask.uses (env : Env) (k : Ask Θ X) (Rs : Routes) : Option (List Use) := (k.needs env).bind fun ns => declared env ns Rs

theorem declared_needs {env : Env} : ∀ {ns : List Need} {Rs : Routes} {us : List Use}, declared env ns Rs = some us → us.map (·.need) = ns
  | [], [], _, h => by cases h; rfl
  | n :: ns, r :: Rs, _, h => by
    obtain ⟨R, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [List.map_cons, declared_needs hu]
  | [], _ :: _, _, h | _ :: _, [], _, h => by cases h

/-! ## The completeness of the needs -/

/-- The request yields the authority `r`, ends it, stores it, derives from it, or cites it as an anchor: the effects that are not exercises
(B4.6.2). -/
def Demand.Cites (r : Nat) (d : Demand Θ) : Prop := d.Names r ∨ match d with
  | .depend _ _ x => x = r
  | _ => False

/-- The rights that the kernel asks for on places, each with its mode (S1 §60–§75): for an O2, on the places of the regions; for an O14, on the provider and on the
owner. The right over the holder of a released authority is apart (S1 §62.2). -/
def Demand.rights : Demand Θ → List (Nat × Mode)
  | .readV _ p | .follow _ p _ | .observe _ p _ | .store _ p _ _ | .rmw _ p _ _ _ | .cas _ p _ _ _ _ _ => [(p, .observe)]
  | .write _ p _ | .endV p | .depend _ p _ | .install _ _ p | .pin _ p | .unpin _ p _ | .free p _ => [(p, .modify)]
  | .derive _ p m => [(p, m)]
  | .split _ _ rs => rs.flatten.map (·, .modify)
  | .transfer _ src _ dst => [(src, .modify), (dst, .modify)]
  | .alloc pr ow _ => [(pr, .modify), (ow, .modify)]
  | _ => []

/-- A request acts on places over which it needs a right only. -/
theorem acts_rights {S : SC} {d : Demand Θ} {l : Nat} (hl : ActsOn S d l) : ∃ x ∈ d.rights, l ∈ region S x.1 := by
  cases d with
  | transfer a src a' dst => exact hl.elim (fun h => ⟨(src, .modify), .head _, h⟩) fun h => ⟨(dst, .modify), .tail _ (.head _), h⟩
  | write | store | rmw | cas | endV | pin | install => exact ⟨_, .head _, hl⟩
  | _ => exact hl.elim

/-- **The needs cover each right that the request requires** (B3.2.2; B4.6.2, "Witness completeness"), with its mode, whether it is legal or not: they are read on the
plan, and the kernel looks for a provider only afterwards. For an O3, the need is that of the holder of the released authority. -/
theorem needs_cover {env : Env} {k : Ask Θ X} {d : Demand Θ} {ns : List Need} (hr : k.request env = some (.core d)) (hn : k.needs env = some ns) :
    (∀ x ∈ d.rights, ∃ a ps, Need.access a ps x.2 ∈ ns ∧ x.1 ∈ ps) ∧ ∀ a, d = .release a → .holder a ∈ ns := by
  have one : ∀ {a p : Nat} {m : Mode}, ns = [.access a [p] m] → ∀ x ∈ [(p, m)], ∃ a ps, Need.access a ps x.2 ∈ ns ∧ x.1 ∈ ps := fun h x hx => by
    rw [List.mem_singleton.1 hx, h]; exact ⟨_, _, .head _, .head _⟩
  cases k with
  | call c g s =>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 hr
    split at h <;> cases h
    exact ⟨nofun, nofun⟩
  | free u => cases hr; cases hn; exact ⟨one rfl, nofun⟩
  | unit u =>
    obtain ⟨_, h, h'⟩ := Option.map_eq_some_iff.1 hr
    cases h'
    obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨o, h₂, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [Ask.needs, h₁, h₂, Option.bind_some, Option.map_some, Option.some.injEq] at hn
    subst hn
    refine ⟨fun x hx => ?_, nofun⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, _, .head _, .head _⟩
    · rw [List.mem_singleton.1 hx]; exact ⟨_, _, .tail _ (.head _), .head _⟩
  | head h =>
    have hr : h.request env = some (.core d) := hr
    have hn : h.needs env = some ns := hn
    cases h with
    | value => cases hr; exact ⟨nofun, nofun⟩
    | ext x args => obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hr; cases h
    | pure f args => obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hr; cases h; exact ⟨nofun, nofun⟩
    | join t => obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hr; cases h; exact ⟨nofun, nofun⟩
    | readV e | follow e _ | endV e | observe e _ | derive e _ | pin e =>
      obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨t', h₂, rfl⟩ := Option.map_eq_some_iff.1 hn
      cases h₁.symm.trans h₂; cases h; exact ⟨one rfl, nofun⟩
    | release e =>
      obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 hr
      obtain ⟨t', h₂, rfl⟩ := Option.map_eq_some_iff.1 hn
      cases h₁.symm.trans h₂; cases h; exact ⟨nofun, fun a h => by cases h; exact .head _⟩
    | fin e =>
      obtain ⟨_, h₀, h⟩ := Option.map_eq_some_iff.1 hr
      cases h
      cases e with
      | release e =>
        obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 h₀
        obtain ⟨t', h₂, rfl⟩ := Option.map_eq_some_iff.1 hn
        cases h₁.symm.trans h₂; cases h; exact ⟨nofun, fun a h => by cases h; exact .head _⟩
      | endV e =>
        obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 h₀
        obtain ⟨t', h₂, rfl⟩ := Option.map_eq_some_iff.1 hn
        cases h₁.symm.trans h₂; cases h; exact ⟨one rfl, nofun⟩
    | write e _ | store e _ _ | rmw e _ _ _ | cas e _ _ _ _ _ | depend e _ | unpin e _ =>
      obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨t', h₂, rfl⟩ := Option.map_eq_some_iff.1 hn
      cases h₁.symm.trans h₂
      first
        | (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨one rfl, nofun⟩)
        | (obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
           obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨one rfl, nofun⟩)
    | install y e =>
      obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨t, h₁, h⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨t', h₂, rfl⟩ := Option.map_eq_some_iff.1 hn
      cases h₁.symm.trans h₂; cases h; exact ⟨one rfl, nofun⟩
    | split e rs =>
      obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨ps, h₂, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      simp only [Head.needs, h₁, h₂, Option.bind_some, Option.map_some, Option.some.injEq] at hn
      subst hn
      refine ⟨fun x hx => ?_, nofun⟩
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      exact ⟨_, _, .head _, hq⟩
    | transfer e e' =>
      obtain ⟨t, h₁, h⟩ := Option.bind_eq_some_iff.1 hr
      obtain ⟨u, h₂, h⟩ := Option.map_eq_some_iff.1 h
      cases h
      simp only [Head.needs, h₁, h₂, Option.bind_some, Option.map_some, Option.some.injEq] at hn
      subst hn
      refine ⟨fun x hx => ?_, nofun⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨_, _, .head _, .head _⟩
      · rw [List.mem_singleton.1 hx]; exact ⟨_, _, .tail _ (.head _), .head _⟩

/-- A witness that agrees with the state gives the kernel the right that it asks for (S1 §43): the adequacy of the declaration to its operand. -/
theorem Use.Agrees.right {s : S3} {a : Nat} {ps : List Nat} {m : Mode} {R : List Nat} (h : Use.Agrees s ⟨.access a ps m, R⟩) : s.ExercisableAt a m ∧
    ∀ p ∈ ps, HasRight s m p := by
  have he := h.1.exercisable
  refine ⟨he, fun p hp => ⟨a, ?_, he, h.2 p hp⟩⟩
  cases he with
  | base h₁ | held h₁ => exact List.mem_range.2 (lt_of_getElem? h₁)

/-! ## The discipline of the result authority (B4.6.2) -/

/-- The request that an activation forms respects its result authority `r` (B4.6.2), under the declared witnesses `us`:

* agreement: each designated witness agrees with the state;
* non-use: no witness is `r`, and `r` is in none of their chains;
* effects: the request does not derive from `r`, end it, store it, yield it, nor cite it as an anchor.

A route that uses `r` is refused even if the kernel has another provider: the declaration says how the request exercises its right. -/
structure Obeys (r : Nat) (s : S3) (us : List Use) (d : Demand Θ) : Prop where
  agrees : ∀ u ∈ us, u.Agrees s
  spares : ∀ u ∈ us, r ∉ u.need.auth :: u.route
  effects : ¬ d.Cites r

/-- What an activation asks at a point is disciplined (B4.6.2): each need has its declared witness, and the request respects `r`. The condition bears on
the plan and on the state before the request: it does not suppose that the request is legal, nor that it succeeds. -/
def Disciplined (r : Nat) (s : S3) (env : Env) (k : Ask Θ X) (Rs : Routes) : Prop :=
  ∃ us, k.uses env Rs = some us ∧ ∀ d, k.request env = some (.core d) → Obeys r s us d

instance (r : Nat) (d : Demand Θ) : Decidable (d.Cites r) := by
  cases d <;> unfold Demand.Cites Demand.Names <;> infer_instance

instance (r : Nat) (s : S3) (us : List Use) (d : Demand Θ) : Decidable (Obeys r s us d) :=
  decidable_of_iff ((∀ u ∈ us, u.Agrees s) ∧ (∀ u ∈ us, r ∉ u.need.auth :: u.route) ∧ ¬ d.Cites r) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2, h.3⟩⟩

instance (r : Nat) (s : S3) (env : Env) (k : Ask Θ X) (Rs : Routes) : Decidable (Disciplined r s env k Rs) := by
  unfold Disciplined
  cases hu : k.uses env Rs with
  | none => exact isFalse fun ⟨_, h, _⟩ => by cases h
  | some us =>
    cases hr : k.request env with
    | none => exact isTrue ⟨us, rfl, nofun⟩
    | some r' =>
      cases r' with
      | ext => exact isTrue ⟨us, rfl, fun _ h => by cases h⟩
      | core d =>
        exact if h : Obeys r s us d then isTrue ⟨us, rfl, fun d' h' => by cases h'; exact h⟩ else
          isFalse fun ⟨us', h', ho⟩ => h (by cases h'; exact ho d rfl)

/-- **A disciplined request acts on no leaf that the result authority covers** (S1 §43, §50; B4.6.2–3): on such a leaf `r` is the only authority with an effective mode, so
the designated witness of an act on it would be `r`. No hypothesis of isolation is made. -/
theorem disciplined_spares {S : SC} (hk : KInvCA S) {c r f : Nat} {env : Env} {k : Ask Θ X} {Rs : Routes} (hd : Disciplined r (S.view c) env k Rs) {d : Demand Θ}
    (hr : k.request env = some (.core d)) {l : Nat} (hs : Sole S r f l) : (∀ x ∈ d.rights, l ∉ region S x.1) ∧ ¬ ActsOn S d l := by
  obtain ⟨us, hu, ho⟩ := hd
  obtain ⟨ns, hn, hdec⟩ := Option.bind_eq_some_iff.1 hu
  have ho := ho d hr
  have key : ∀ x ∈ d.rights, l ∉ region S x.1 := fun x hx hl => by
    obtain ⟨a, ps, hm, hp⟩ := (needs_cover hr hn).1 x hx
    rw [← declared_needs hdec] at hm
    obtain ⟨u, hu, he⟩ := List.mem_map.1 hm
    have hag := ho.agrees u hu
    have hsp := ho.spares u hu
    unfold Use.Agrees at hag
    rw [he] at hag hsp
    have := hag.2 _ hp l hl
    refine allows_present this ((sole_guards hk hs).2.2 a fun e => hsp (e ▸ .head _))
  exact ⟨key, fun hl => let ⟨x, hx, h⟩ := acts_rights hl; key x hx h⟩

/-- What a control asks is its request (B1.1.7), but the O4 and the O7 of the end of an invocation, and the O7 of the epilogue. -/
theorem request_ask {P : Program Θ X} {q : Ctl Θ X} (hu : q.phase.User) {r : Req Θ X} (hr : request P q = some r) :
    (∃ k, q.cur.ask P q.env = some k ∧ k.request q.env = some r) ∨ q.cur = .run .skip := by
  rcases request_user hu hr with ⟨hd, x, a, f, h, hreq⟩ | ⟨-, h, -⟩ | ⟨A, p, u, d, h, hau, hreq, rfl⟩ | ⟨w, A, e, t, d, h, hreq, rfl⟩ | ⟨w, A, u, h, hau, rfl⟩ |
    ⟨c, t, h, hent, rfl⟩ | ⟨_, _, h, -⟩
  · exact .inl ⟨.head hd, by rw [h]; rfl, hreq⟩
  · exact .inr h
  · exact .inl ⟨.unit u, by rw [h]; show Option.map _ _ = _; rw [hau]; rfl, by show Option.map _ _ = _; rw [hreq]; rfl⟩
  · exact .inl ⟨.head (.fin e), by rw [h]; rfl, by show Option.map _ _ = _; rw [hreq]; rfl⟩
  · exact .inl ⟨.free u, by rw [h]; show Option.map _ _ = _; rw [hau]; rfl, rfl⟩
  · obtain ⟨h₁, h₂, h₃⟩ := entering_some.1 hent
    refine .inl ⟨.call c t.1.sig t.1.frame, by rw [h]; show Option.map _ _ = _; rw [h₁]; rfl, ?_⟩
    show Option.bind _ _ = _
    rw [h₂, Option.bind_some, ite_eq_left h₃]
  · exact .inr h

end Ern.ControlFlow
