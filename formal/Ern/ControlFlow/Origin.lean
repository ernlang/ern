import Ern.ControlFlow.Designated

/-!
# The positions of the base plan in the designated plan (B3.1.1)

The contracts of a source name the positions of its base plan. The judgment reads the designated plan. `Plan.trace` gives,
for each position of the second one, the position of the first one that the insertion moved there.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-- The position in the base plan of each position of a plan with inserted ends, in preorder (B3.1.1), `b` being that of its
start: that of the part which `Plan.erase` keeps, none for an inserted end or for a form of the insertion. -/
def Plan.trace : Nat → Plan Θ X → List (Option Nat)
  | b, .op _ _ p q => some b :: (p.trace (b + 1) ++ q.trace (b + 1 + p.erase.skel.size))
  | b, .seq p q =>
      if p.isFins then none :: (List.replicate p.skel.size none ++ q.trace b)
      else if q.isFins then none :: (p.trace b ++ List.replicate q.skel.size none)
      else some b :: (p.trace (b + 1) ++ q.trace (b + 1 + p.erase.skel.size))
  | b, .cond _ p q => some b :: (p.trace (b + 1) ++ q.trace (b + 1 + p.erase.skel.size))
  | b, .loop p => some b :: p.trace (b + 1)
  | b, .block _ _ (.seq (.op h y (.seq p e) q) r) =>
      if h.skel.isCas && r.isFins then
        none :: none :: some b :: ((none :: (p.trace (b + 1) ++ List.replicate e.skel.size none)) ++
          q.trace (b + 1 + p.erase.skel.size)) ++ List.replicate r.skel.size none
      else some b :: Plan.trace (b + 1) (.seq (.op h y (.seq p e) q) r)
  | b, .block _ _ p => some b :: p.trace (b + 1)
  | b, .scope d p => if d.ends = [] then some b :: p.trace (b + 1) else none :: p.trace b
  | b, .register _ p => some b :: p.trace (b + 1)
  | b, .edge _ p q => none :: (p.trace b ++ q.trace b)
  | b, .skip | b, .exit _ _ | b, .trap | b, .intro _ _ | b, .call _ | b, .launch _ _ => [some b]

/-- The operations of a plan at its positions, in preorder. -/
def Plan.heads : Plan Θ X → List (Option (Head Θ X))
  | .op h _ p q => some h :: (p.heads ++ q.heads)
  | .seq p q | .cond _ p q | .edge _ p q => none :: (p.heads ++ q.heads)
  | .loop p | .block _ _ p | .scope _ p | .register _ p => none :: p.heads
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => [none]

theorem Plan.length_heads : ∀ p : Plan Θ X, p.heads.length = p.skel.size
  | .op _ _ p q | .seq p q | .cond _ p q | .edge _ p q => by
    simp only [heads, skel, Skel.size, List.length_cons, List.length_append, length_heads p, length_heads q]; omega
  | .loop p | .block _ _ p | .scope _ p | .register _ p => by
    simp only [heads, skel, Skel.size, List.length_cons, length_heads p]; omega
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => rfl

theorem Plan.length_trace (b : Nat) (p : Plan Θ X) : (p.trace b).length = p.skel.size := by
  induction b, p using Plan.trace.induct with
  | case6 b p ih => simp only [trace, skel, Skel.size, List.length_cons, ih]; omega
  | case7 b ℓ x h y p e q r hc ih₁ ih₂ =>
    rw [trace, ite_eq_left hc]
    simp only [skel, Skel.size, List.length_cons, List.length_append, List.length_replicate, ih₁, ih₂]; omega
  | case8 b ℓ x h y p e q r hc ih =>
    rw [trace, ite_eq_right hc, List.length_cons, ih]; simp only [skel, Skel.size]; omega
  | _ => simp_all [Plan.trace, Plan.skel, Skel.size] <;> omega

/-- The operations `H'` from the position `b` contain those of `H` at the positions `t`. -/
def KeepsHeads (b : Nat) (t : List (Option Nat)) (H H' : List (Option (Head Θ X))) : Prop :=
  ∀ (i j : Nat) (h : Head Θ X), t[i]? = some (some j) → H[i]? = some (some h) → b ≤ j ∧ H'[j - b]? = some (some h)

theorem KeepsHeads.pass {b : Nat} {t : List (Option Nat)} {o : Option (Head Θ X)} {H H' : List (Option (Head Θ X))}
    (h : KeepsHeads b t H H') : KeepsHeads b (none :: t) (o :: H) H' := fun i j e h₁ h₂ => by
  cases i with
  | zero => cases h₁
  | succ i => exact h i j e h₁ h₂

theorem KeepsHeads.cons {b : Nat} {t : List (Option Nat)} {o : Option (Head Θ X)} {H H' : List (Option (Head Θ X))}
    (h : KeepsHeads (b + 1) t H H') : KeepsHeads b (some b :: t) (o :: H) (o :: H') := fun i j e h₁ h₂ => by
  cases i with
  | zero => cases h₁; exact ⟨Nat.le_refl _, by simpa using h₂⟩
  | succ i =>
    obtain ⟨h₃, h₄⟩ := h i j e h₁ h₂
    refine ⟨by omega, ?_⟩
    rw [show j - b = j - (b + 1) + 1 by omega]; exact h₄

theorem KeepsHeads.append {b : Nat} {t t' : List (Option Nat)} {H K H' K' : List (Option (Head Θ X))}
    (h : KeepsHeads b t H H') (h' : KeepsHeads (b + H'.length) t' K K') (hl : t.length = H.length) :
    KeepsHeads b (t ++ t') (H ++ K) (H' ++ K') := fun i j e h₁ h₂ => by
  by_cases hi : i < t.length
  · rw [List.getElem?_append_left hi] at h₁
    rw [List.getElem?_append_left (hl ▸ hi)] at h₂
    obtain ⟨h₃, h₄⟩ := h i j e h₁ h₂
    exact ⟨h₃, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₄).1]; exact h₄⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h₁
    rw [List.getElem?_append_right (hl ▸ Nat.le_of_not_lt hi), ← hl] at h₂
    obtain ⟨h₃, h₄⟩ := h' _ j e h₁ h₂
    refine ⟨by omega, ?_⟩
    rw [List.getElem?_append_right (by omega), Nat.sub_sub]; exact h₄

theorem KeepsHeads.blank {b n : Nat} {H H' : List (Option (Head Θ X))} : KeepsHeads b (List.replicate n none) H H' :=
  fun i j e h₁ _ => by
    rw [List.getElem?_replicate] at h₁; split at h₁ <;> cases h₁

theorem KeepsHeads.left {b : Nat} {t t' : List (Option Nat)} {H K H' : List (Option (Head Θ X))}
    (h : KeepsHeads b t H H') (h' : KeepsHeads b t' K H') (hl : t.length = H.length) :
    KeepsHeads b (t ++ t') (H ++ K) H' := fun i j e h₁ h₂ => by
  by_cases hi : i < t.length
  · rw [List.getElem?_append_left hi] at h₁
    rw [List.getElem?_append_left (hl ▸ hi)] at h₂
    exact h i j e h₁ h₂
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)] at h₁
    rw [List.getElem?_append_right (hl ▸ Nat.le_of_not_lt hi), ← hl] at h₂
    exact h' _ j e h₁ h₂

/-- The alternatives by closing edge have the same operations, the inserted ends apart (B3.5.5, B5.6.2). -/
def Plan.Shared : Plan Θ X → Prop
  | .op _ _ p q | .seq p q | .cond _ p q => p.Shared ∧ q.Shared
  | .loop p | .block _ _ p | .scope _ p | .register _ p => p.Shared
  | .edge _ p q => p.erase = q.erase ∧ p.Shared ∧ q.Shared
  | .skip | .exit _ _ | .trap | .intro _ _ | .call _ | .launch _ _ => True

/-- An operation that has a position in the base plan is the operation of the base plan at this position (B3.1.1). -/
theorem Plan.trace_heads (b : Nat) (p : Plan Θ X) (hs : p.Shared) : KeepsHeads b (p.trace b) p.heads p.erase.heads := by
  induction b, p using Plan.trace.induct with
  | case1 b h x p q ih₁ ih₂ =>
    rw [trace, erase]
    exact .cons ((ih₁ hs.1).append (by rw [length_heads]; exact ih₂ hs.2) (by rw [length_trace, length_heads]))
  | case2 b p q h ih =>
    rw [trace, erase, ite_eq_left h, ite_eq_left h]
    exact .pass (.left .blank (ih hs.2) (by rw [List.length_replicate, length_heads]))
  | case3 b p q h h' ih =>
    rw [trace, erase, ite_eq_right h, ite_eq_right h, ite_eq_left h', ite_eq_left h']
    exact .pass (.left (ih hs.1) .blank (by rw [length_trace, length_heads]))
  | case4 b p q h h' ih₁ ih₂ =>
    rw [trace, erase, ite_eq_right h, ite_eq_right h, ite_eq_right h', ite_eq_right h']
    exact .cons ((ih₁ hs.1).append (by rw [length_heads]; exact ih₂ hs.2) (by rw [length_trace, length_heads]))
  | case5 b t p q ih₁ ih₂ =>
    rw [trace, erase]
    exact .cons ((ih₁ hs.1).append (by rw [length_heads]; exact ih₂ hs.2) (by rw [length_trace, length_heads]))
  | case6 b p ih => rw [trace, erase]; exact .cons (ih hs)
  | case7 b ℓ x h y p e q r hc ih₁ ih₂ =>
    rw [trace, erase, ite_eq_left hc, ite_eq_left hc]
    refine .pass (.pass ?_)
    have h₁ : KeepsHeads (b + 1) (none :: (p.trace (b + 1) ++ List.replicate e.skel.size none))
        (none :: (p.heads ++ e.heads)) p.erase.heads := .pass (.left (ih₁ hs.1.1.1) .blank (by rw [length_trace, length_heads]))
    have h₂ := h₁.append (K := q.heads) (K' := q.erase.heads) (t' := q.trace (b + 1 + p.erase.skel.size))
      (by rw [length_heads]; exact ih₂ hs.1.2) (by
        simp only [List.length_cons, List.length_append, List.length_replicate, length_trace, length_heads])
    exact KeepsHeads.left (h₂.cons (o := some h)) .blank (by
      simp only [List.length_cons, List.length_append, List.length_replicate, length_trace, length_heads, skel, Skel.size]; omega)
  | case8 b ℓ x h y p e q r hc ih => rw [trace, erase, ite_eq_right hc, ite_eq_right hc]; exact .cons (ih hs)
  | case9 b ℓ x p hn ih => rw [trace, erase]; exact .cons (ih hs); all_goals exact hn
  | case10 b d p h ih => rw [trace, erase, ite_eq_left h, ite_eq_left h]; exact .cons (ih hs)
  | case11 b d p h ih => rw [trace, erase, ite_eq_right h, ite_eq_right h]; exact .pass (ih hs)
  | case12 b a p ih => rw [trace, erase]; exact .cons (ih hs)
  | case13 b w p q ih₁ ih₂ =>
    rw [trace, erase]
    exact .pass (.left (hs.1 ▸ ih₁ hs.2.1) (ih₂ hs.2.2) (by rw [length_trace, length_heads]))
  | _ => exact .cons fun i j h h₁ _ => by cases h₁

theorem shared_finsOf : ∀ {es : List EndOp}, (finsOf es : Plan Θ X).Shared
  | [] => trivial
  | [_] => ⟨trivial, trivial⟩
  | _ :: e' :: es => ⟨⟨trivial, trivial⟩, shared_finsOf (es := e' :: es)⟩

theorem shared_before {es : List EndOp} {p : Plan Θ X} (h : p.Shared) : (before es p).Shared := by
  unfold before; split
  · exact h
  · exact ⟨shared_finsOf, h⟩

theorem shared_base : ∀ {p : Plan Θ X}, p.skel.Base → p.Shared
  | .op _ _ _ _, h => ⟨shared_base h.2.1, shared_base h.2.2⟩
  | .seq _ _, h | .cond _ _ _, h => ⟨shared_base h.1, shared_base h.2⟩
  | .loop p, h | .block _ _ p, h => shared_base (p := p) h
  | .scope _ p, h | .register _ p, h => shared_base (p := p) h.2
  | .edge _ _ _, h => h.elim
  | .skip, _ | .exit _ _, _ | .trap, _ | .intro _ _, _ | .call _, _ | .launch _ _, _ => trivial

theorem shared_choose {f : Option Way → Plan Θ X} {p : Plan Θ X} (hp : p.Shared)
    (hf : ∀ w, (f w).Shared ∧ (f w).erase = p.erase) : ∀ {ws : List (Option Way)}, (choose f p ws).Shared
  | [] => hp
  | w :: _ => ⟨(hf w).2.trans erase_choose.symm, (hf w).1, shared_choose hp hf⟩

theorem shared_weave {ins : Slot → List EndOp} {ws : List (Option Way)} {ℓ : Nat} : ∀ {p : Plan Θ X}, p.skel.Base →
    ∀ (v : Option (Option Way)) (i : Nat), (p.weave ins ws ℓ v i).Shared
  | .op o x p q, h, v, i => by
    have hp := shared_weave (ins := ins) (ws := ws) (ℓ := ℓ) (p := p) h.2.1 v (i + 1)
    have hq := shared_weave (ins := ins) (ws := ws) (ℓ := ℓ) (p := q) h.2.2 v (i + 1 + p.skel.size)
    simp only [Plan.weave]
    split
    · exact ⟨shared_before hp, hq⟩
    · split
      · exact ⟨⟨⟨shared_before hp, trivial⟩, hq⟩, shared_finsOf⟩
      · exact ⟨⟨shared_before hp, hq⟩, shared_finsOf⟩
  | .seq p q, h, v, i => ⟨shared_weave h.1 .., shared_weave h.2 ..⟩
  | .cond t p q, h, v, i => ⟨shared_before (shared_weave h.1 ..), shared_before (shared_weave h.2 ..)⟩
  | .loop p, h, v, i | .block _ _ p, h, v, i => shared_weave (p := p) h ..
  | .scope d p, h, v, i => by
    simp only [Plan.weave]
    split <;> exact shared_before (shared_weave (p := p) h.2 ..)
  | .register a p, h, v, i => shared_choose (p := p) (shared_base h.2) fun w =>
      ⟨shared_before (shared_weave h.2 ..), by rw [erase_before, erase_weave h.2, erase_base h.2]⟩
  | .edge _ _ _, h, _, _ => h.elim
  | .skip, _, _, _ | .exit _ _, _, _, _ | .trap, _, _, _ | .intro _ _, _, _, _ | .call _, _, _, _ | .launch _ _, _, _, _ => trivial

theorem shared_designated {Γ : Decls} {b d : Plan Θ X} (h : Designated Γ b d) : d.Shared := by
  obtain ⟨hc, ins, -, rfl⟩ := h
  exact shared_before (shared_weave (Classical.byContradiction fun hb => hc .prepared hb) ..)

end Ern.ControlFlow
