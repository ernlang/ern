import Ern.MemoryModel.Access.Main

/-!
# B4 — exercise along a designated route

Levels 2 and 3 of block B4 (control flow design text, B4.7): a request of B4 names the authority
it exercises and the route of holders through which it is exercisable; B4 refuses a request whose
designated route is blocked, even when another authority of the kernel would ground it.

* `RouteEx`: exercisable in a mode by a given chain of authorities, decidable.
* `routeEx_exercisable` (E2): a route-exercisable head is `S3.ExercisableAt` in that mode. The
  converse is not claimed, and the implication does not establish the right over a footprint: the
  effective modes on the leaves of the request are checked separately by the operation.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B4

open Ern.MemoryModel.Access

/-- The holder of a link of a route accepts the next authority (S1 §43): a place on whose every
leaf the next authority has an effective mode permitting `m`. -/
def LinkOK (s : S3) (m : Mode) (b : Nat) : Holder → Prop
  | .place p => ∀ l ∈ footprint s.P p, Allows (effective s b l) m
  | .frame _ => False

instance (s : S3) (m : Mode) (b : Nat) (h : Holder) : Decidable (LinkOK s m b h) := by
  cases h <;> unfold LinkOK <;> infer_instance

/-- **Exercise along a designated route** (B4.7; S1 §43): the route lists the exercised
authority, then the authority grounding its holder, and so on up to an authority held by the
current frame; each link is active with an own mode permitting `m`.

Not represented: the effective modes on the leaves of the request itself (§60–§75, checked by
each operation), routes through anchors, administration rights. -/
def RouteEx (s : S3) (m : Mode) : List Nat → Prop
  | [] => False
  | [a] => OptP (s.A[a]?) (fun y => y.active = true ∧ m.le y.mode ∧ y.holder = .frame s.top) False
  | a :: b :: rest => OptP (s.A[a]?) (fun y => y.active = true ∧ m.le y.mode ∧ LinkOK s m b y.holder)
      False ∧ RouteEx s m (b :: rest)

/-- Decidability of `RouteEx`. -/
instance decRouteEx (s : S3) (m : Mode) : (r : List Nat) → Decidable (RouteEx s m r)
  | [] => isFalse id
  | [a] => by unfold RouteEx; infer_instance
  | a :: b :: rest => by
    unfold RouteEx
    have := decRouteEx s m (b :: rest)
    infer_instance

/-- **A route-exercisable authority is exercisable** (S1 §43; B4.7, E2): the head of a route
along which the exercise holds is `ExercisableAt` in the same mode. -/
theorem routeEx_exercisable {s : S3} {m : Mode} :
    ∀ {a : Nat} {rest : List Nat}, RouteEx s m (a :: rest) → s.ExercisableAt a m
  | a, [], h => by
    unfold RouteEx OptP at h
    split at h
    · rename_i y hy; exact .base hy h.1 h.2.1 h.2.2
    · exact h.elim
  | a, b :: rest, h => by
    obtain ⟨h₁, h₂⟩ := h
    have hb := routeEx_exercisable h₂
    unfold OptP at h₁
    split at h₁
    · rename_i y hy
      obtain ⟨ya, ym, hl⟩ := h₁
      cases hh : y.holder with
      | frame f => rw [hh] at hl; exact hl.elim
      | place p =>
        rw [hh] at hl
        exact .held hy ya ym hh hb hl
    · exact h₁.elim

end Ern.ControlFlow.B4
