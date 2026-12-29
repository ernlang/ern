import Ern.Corpus.ControlFlowIntact

/-!
# Control flow corpus: the returns of a channel of any shape, and their formation (test module)

* `giving`: the return of a constructor, whose requests establish the parts of its payload, then its code; the other leaves have given contents;
* `gives_formed`, `apart_rends`: the formation of such a return and of the plans that designate nothing in the place of the result, by a computation on their data (B4.6.1; B5.1.1–3; B5.2.2).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

section
variable (T : ResultSlot Θf) (h : Channel) (s : UnitShape)

/-- The return of the alternative `x` by the edge `e` (B5.1.3): the requests `pay` of its payload, the code of the alternative, and the contents `fill` of the leaves that remain. -/
def giving (x : Alternative) (pay : List (Head Θf Empty × Option Nat)) (fill : List (Nat × List Nat)) (e : Nat) : Returning Θf Empty :=
  { payload := pay ++ [(.write (T.out h.disc) (.lit (.data [h.code x])), none)], fill := fill, select := .known x e }

/-- The data of `giving` are formed (B5.1.1–3; B5.2.2). -/
def Gives (x : Alternative) (pay : List (Head Θf Empty × Option Nat)) (fill : List (Nat × List Nat)) : Prop :=
  (∀ a ∈ pay, Returning.Places T s a.1 ∧ a.2 ≠ some T.name) ∧ (∀ e ∈ fill, s.leaf e.1 = true) ∧
    (((giving T h x pay fill 0).asks T).flatMap fun a => Returning.covers T s a.1).Nodup ∧
    (∀ l < s.length, s.leaf l = true → l ∈ ((giving T h x pay fill 0).asks T).flatMap fun a => Returning.covers T s a.1) ∧
    ∀ k ∈ h.parts x, ∀ l ∈ s.leavesOf k, l ∈ (giving T h x pay fill 0).payload.flatMap fun a => Returning.covers T s a.1

instance (x : Alternative) (pay : List (Head Θf Empty × Option Nat)) (fill : List (Nat × List Nat)) : Decidable (Gives T h s x pay fill) := by unfold Gives; infer_instance

variable {T h s} {x : Alternative} {pay : List (Head Θf Empty × Option Nat)} {fill : List (Nat × List Nat)} {e : Nat}

theorem gives_formed (hg : Gives T h s x pay fill) : (giving T h x pay fill e).Formed T h s := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hg
  refine Returning.formed_plain (fun _ h => (nomatch h)) rfl (fun a ha => ?_) h₂ h₃ h₄ ⟨List.mem_append_right _ (.head _), h₅⟩
  rcases List.mem_append.1 ha with ha | ha
  · exact ⟨(h₁ a ha).1, fun y => y.elim, (h₁ a ha).2⟩
  · cases List.mem_singleton.1 ha; exact ⟨fun _ _ => nofun, nofun, nofun⟩

theorem gives_rends {A : Option Way → Prop} (hg : Gives T h s x pay fill) : Rends T h s A ((giving T h x pay fill e).plan T h) := .ret (gives_formed hg) fun _ h => (nomatch h)

theorem giving_sited {S : Nat → Option Sig} : Sited S ((giving T h x pay fill e).plan T h) := .scope (.seq .skip (line_sited (p := .exit _ _) .exit))

variable (T s) in
/-- The plan designates no element of the place of the result, and no transfer leaves it. -/
def apart : Plan Θf Empty → Bool
  | .skip | .trap | .intro _ _ | .call _ | .register _ _ => true
  | .op h _ p q => h.opds.all (fun o => (List.range s.length).all fun k => decide (o ≠ T.out k)) && apart p && apart q
  | .seq p q | .cond _ p q => apart p && apart q
  | .edge _ _ q => apart q
  | .scope _ p => apart p
  | _ => false

theorem apart_rends : ∀ {p : Plan Θf Empty} {A : Option Way → Prop}, apart T s p = true → A none → Rends T h s A p
  | .skip, _, _, h => .skip h
  | .trap, _, _, _ => .trap
  | .intro _ _, _, _, h => .intro h
  | .call _, _, _, h => .call h
  | .register _ _, _, _, h => .register h
  | .op hd _ p q, _, hp, h => by
    simp only [apart, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hp
    exact .op (fun o ho k hk => hp.1.1 o ho k (List.mem_range.2 hk)) (fun y => y.elim) h (apart_rends hp.1.2 h) (apart_rends hp.2 h)
  | .seq p q, _, hp, h => by simp only [apart, Bool.and_eq_true] at hp; exact .seq (apart_rends hp.1 trivial) (apart_rends hp.2 h)
  | .cond _ p q, _, hp, h => by simp only [apart, Bool.and_eq_true] at hp; exact .cond (apart_rends hp.1 h) (apart_rends hp.2 h)
  | .edge _ _ q, _, hp, h => .edge (apart_rends (p := q) hp h)
  | .scope _ p, _, hp, h => .scope (apart_rends (p := p) hp h)

/-- Plans that designate nothing there, then a plan that returns. -/
theorem chained_rends {A : Option Way → Prop} : ∀ {l : List (Plan Θf Empty)} {p : Plan Θf Empty}, (∀ q ∈ l, apart T s q = true) → Rends T h s A p → Rends T h s A (chained (l ++ [p]))
  | [], _, _, hp => hp
  | [q], _, hl, hp => .seq (apart_rends (hl q (.head _)) trivial) hp
  | q :: r :: l, _, hl, hp => .seq (apart_rends (hl q (.head _)) trivial) (chained_rends (l := r :: l) (fun x hx => hl x (.tail _ hx)) hp)

end

end Ern.Corpus.ControlFlow.Roles
