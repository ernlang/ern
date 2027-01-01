import Ern.ControlFlow.Withdrawal

/-!
# The literal of an aggregate: its order (B5.4.1, B8.2.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B5.4.1–2 and B8.2.1.

* `LiteralOrder` says, without the elaboration, which requests a literal can issue and in which order: the expressions in the textual order, each followed by the request of its field; then the ends of the reservations to replace, the replacements, and the
  establishments, each in the order of the fields. `literal_path`, `literal_order`: every prefix of every execution follows it, at any depth;
* `own_requests`, `no_early_commitment`: the literal issues no call and no yield of its own, and commits no direct move before the end of its last expression;
* `Literal.guarded`: a literal is a guarded protocol, so that its interruption has the results of `Withdrawal` (B4.4.3; B5.5.1–4).
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The protocol of a literal (B5.4.1; B4.4.3) -/

/-- The protocol of a literal followed by `C`: its expressions with their requests, then what follows its boundary. -/
def Literal.guarded (L : Literal Θ X) (C : Plan Θ X) : Guarded Θ X := ⟨L.id, L.early, .seq .skip (Site.line L.engagement C), L.names⟩

theorem Literal.guarded_plan {L : Literal Θ X} {C : Plan Θ X} : (L.guarded C).plan = L.followed C := rfl

theorem Literal.mem_early {L : Literal Θ X} {t : SiteStage Θ X} (h : t ∈ L.early) : ∃ f ∈ L.fields, t = .eval f.written ∨ ∃ a, f.takes.position = some a ∧ t = .ask a.1 (some a.2) := by
  obtain ⟨f, hf, h⟩ := List.mem_flatMap.1 h
  refine ⟨f, hf, ?_⟩
  rcases List.mem_cons.1 h with h | h
  · exact .inl h
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 h
    exact .inr ⟨a, by simpa using ha, rfl⟩

/-- **The formation of a literal gives that of its protocol** (B5.4.1; B4.4.1–3; B5.5.2). -/
theorem Literal.Formed.guarded {L : Literal Θ X} (h : L.Formed) {C : Plan Θ X} : (L.guarded C).Formed := by
  refine ⟨fun t ht => ?_, fun w hw x hx => ?_, ?_, h.separate, _, rfl⟩
  · obtain ⟨f, hf, rfl | ⟨a, ha, rfl⟩⟩ := Literal.mem_early ht
    · exact .inl ⟨_, rfl⟩
    · have hn : ∀ x ∈ f.takes.names, x ∈ L.names := fun x hx => List.mem_flatMap.2 ⟨f, hf, hx⟩
      have hs := fun z hz => (h.fixed f hf z hz).1
      cases ht : f.takes with
      | move o x y => rw [ht] at ha hn hs; cases ha; exact .inr ⟨o, x, .inl rfl, hn x (.head _), hs⟩
      | share o x | lend o x _ => rw [ht] at ha hn hs; cases ha; exact .inr ⟨o, x, .inl rfl, hn x (.head _), hs⟩
      | copy o x => rw [ht] at ha hn hs; cases ha; exact .inr ⟨o, x, .inr rfl, hn x (.head _), hs⟩
      | nested => rw [ht] at ha; cases ha
  · obtain ⟨f, hf, e | ⟨a, -, e⟩⟩ := Literal.mem_early hw
    · cases e; exact h.evals f hf x hx
    · cases e
  · have key : ∀ l : List (Field Θ X), ((l.flatMap fun f => SiteStage.eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)).filterMap SiteStage.makes).Sublist (l.flatMap (·.takes.names)) := by
      intro l
      induction l with
      | nil => exact .slnil
      | cons f l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, List.filterMap_append]
        refine .append ?_ ih
        obtain ⟨ev, t, k, d⟩ := f
        cases t with
        | move _ h t | lend _ h t => exact .cons_cons h (.cons t .slnil)
        | share | copy | nested => exact List.Sublist.refl _
    exact List.Nodup.sublist (key L.fields) h.names

/-! ## The order (B5.4.1; B8.2.1) -/

/-- The request at the position of a field. -/
def Field.asks (f : Field Θ X) : List (Head Θ X) := (f.takes.position.map (·.1)).toList

/-- `Fields z l is rs e`: the fields `l` can issue the requests `is` before the engagement, after which they are left by `e`, or cut (B5.4.1): each expression in the textual order, then the request of its field. `rs` are the fields whose own request has
been issued. The requests of an expression, those of a nested call included, are those of its own protocol. -/
inductive Fields (z : Option Nat) : List (Field Θ X) → List (Item Θ X) → List (Field Θ X) → Leave → Prop where
  | done : Fields z [] [] [] .normal
  | inside {f : Field Θ X} {l : List (Field Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} : Path z f.eval is R e → e ≠ .normal → Fields z (f :: l) is [] e
  | evaluated {f : Field Θ X} {l : List (Field Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)} : Path z f.eval is R .normal → Fields z (f :: l) is [] .cut
  | taken {f : Field Θ X} {l rs : List (Field Θ X)} {is is' : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} : Path z f.eval is R .normal → Fields z l is' rs e →
      Fields z (f :: l) (is ++ (f.asks.map (.head z) ++ is')) (f :: rs) e

/-- What a literal issues from its engagement on (B5.4.1; B6.3.2; B8.2.1): the O3 of the reservation of each direct move and of each `&mut`, in the order of the fields; an O1 `Modify` for each of them, in this order; then each field in this order: the O4 of the replacement and
its only O3, the O8 of a reservation or that of a replacement, the O10 of what was read, or the O4 of a nested value. -/
def Literal.after (L : Literal Θ X) : List (Item Θ X) :=
  (L.fields.filterMap fun f => match f.takes with | .move _ h _ | .lend _ h _ => some (.head (some L.id) (.release (.var h))) | _ => none) ++
    ((L.fields.filterMap fun f => match f.takes with | .move o _ _ | .lend o _ _ => some (.head (some L.id) (.derive o .modify)) | _ => none) ++
      L.fields.flatMap fun f => match f.takes with
        | .move _ _ t => [.head (some L.id) (.transfer (.var t) f.into), .head (some L.id) (.release (.var t))]
        | .share _ h => [.head (some L.id) (.install (.var h) f.into)]
        | .lend _ _ t => [.head (some L.id) (.install (.var t) f.into)]
        | .copy _ x => [.head (some L.id) (.write f.into (.var x))]
        | .nested o => [.head (some L.id) (.transfer o f.into)])

/-- The reservation that a field still has before the engagement (B6.3.2; B8.2.1): that of a direct move, the observation that a `&x` is to store, and that of a `&mut x`. -/
def Field.reserved (f : Field Θ X) : Option Nat := match f.takes with
  | .move _ h _ | .share _ h | .lend _ h _ => some h
  | .copy _ _ | .nested _ => none

/-- `LiteralOrder L is o e`: an occurrence of the literal `L` can issue the requests `is`, after which it is left by `e`, or cut (B5.4.1; B8.2.1; B4.4.3; B5.5.3). Before its engagement (`o = none`), they are those of its fields; if a transfer abandons it,
the O3 of the reservations taken and still due follow, the last acquired first. After it (`o = some i`), `i` is what it has issued since. -/
inductive LiteralOrder (L : Literal Θ X) : List (Item Θ X) → Option (List (Item Θ X)) → Leave → Prop where
  | before {is : List (Item Θ X)} {rs : List (Field Θ X)} : Fields (some L.id) L.fields is rs .cut → LiteralOrder L is none .cut
  | abandoning {is js : List (Item Θ X)} {rs : List (Field Θ X)} {w : Way} : Fields (some L.id) L.fields is rs (.transfer w) →
      js <+: (rs.filterMap Field.reserved).reverse.map (fun x => .fin L.id (.release (.var x))) → LiteralOrder L (is ++ js) none .cut
  | abandoned {is : List (Item Θ X)} {rs : List (Field Θ X)} {w : Way} : Fields (some L.id) L.fields is rs (.transfer w) →
      LiteralOrder L (is ++ (rs.filterMap Field.reserved).reverse.map (fun x => .fin L.id (.release (.var x)))) none (.transfer w)
  | beyond {is i : List (Item Θ X)} {rs : List (Field Θ X)} : Fields (some L.id) L.fields is rs .normal → i <+: L.after → LiteralOrder L (is ++ i) (some i) .cut
  | complete {is : List (Item Θ X)} {rs : List (Field Θ X)} : Fields (some L.id) L.fields is rs .normal → LiteralOrder L (is ++ L.after) (some (L.after)) .normal

/-! ## The paths of the elaboration -/

/-- A plan is left by one of its transfers (B2.6; B4.4.3). -/
theorem path_ways {z : Option Nat} {p : Plan Θ X} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (h : Path z p is R e) {w : Way} (he : e = .transfer w) : w ∈ p.ways := by
  subst he
  generalize he : Leave.transfer w = e at h
  have H := Path.rec (motive_1 := fun _ p _ _ e _ => ∀ w, e = .transfer w → w ∈ p.ways) (motive_2 := fun _ _ _ _ _ _ _ => True)
    (cut := fun _ _ _ h => nomatch h) (skip := fun _ h => nomatch h) (op := fun _ h => nomatch h) (opAlt := fun _ ih w h => List.mem_append_left _ (ih w h)) (opFail := fun _ ih w h => List.mem_append_right _ (ih w h))
    (opMore := fun _ ih w h => ih w h) (seqLeft := fun _ _ ih w h => List.mem_append_left _ (ih w h)) (seqRight := fun _ _ _ ih w h => List.mem_append_right _ (ih w h))
    (condTrue := fun _ ih w h => List.mem_append_left _ (ih w h)) (condFalse := fun _ ih w h => List.mem_append_right _ (ih w h)) (edge := fun _ ih w h => List.mem_append_right _ (ih w h))
    (loopLeave := fun _ _ ih w h => ih w h) (loopNext := fun _ _ _ ih w h => ih w h) (block := fun _ hn ih w h => List.mem_filter.2 ⟨ih w h, decide_eq_true (hn w h)⟩)
    (blockTarget := fun _ _ _ _ h => nomatch h) (exit := fun w h => by cases h; exact .head _) (intro := fun _ h => nomatch h) (register := fun _ h => nomatch h) (call := fun _ h => nomatch h) (launch := fun _ h => nomatch h)
    (scopeCut := fun _ _ _ h => nomatch h) (scope := fun {_ _ _ _ _ _ w' b} _ _ ih _ w h => ih w (by cases b with | true => exact h | false => cases h))
    (fun _ _ _ _ => trivial) trivial trivial (fun _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ => trivial) h
  exact H w he.symm

section
variable {z : Option Nat}

private theorem line_skip : ∀ {l : List (Head Θ X × Option Nat)} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, (∀ h ∈ l, ∀ y os, h.1 ≠ .ext y os) → Path z (Site.line l .skip) is R e →
    (e = .cut ∧ is <+: l.map fun h => .head z h.1) ∨ (e = .normal ∧ is = l.map fun h => .head z h.1)
  | [], is, R, e, _, hp => by
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | skip => exact .inr ⟨rfl, rfl⟩
  | h :: l, is, R, e, hx, hp => by
    have hx₁ := hx h List.mem_cons_self
    have hx₂ := fun h' hm => hx h' (List.mem_cons_of_mem _ hm)
    cases hp with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | seqLeft hn hp =>
      rcases (op_path (x := h.2) hx₁ hp).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
      · exact .inl ⟨rfl, List.nil_prefix⟩
      · exact .inl ⟨rfl, by simp⟩
      · exact absurd rfl hn
    | seqRight hp hq =>
      rcases (op_path (x := h.2) hx₁ hp).2 with ⟨-, h'⟩ | ⟨rfl, -⟩
      · cases h'
      · rcases line_skip hx₂ hq with ⟨rfl, hi⟩ | ⟨rfl, rfl⟩
        · exact .inl ⟨rfl, by simpa using hi⟩
        · exact .inr ⟨rfl, by simp⟩

private theorem after_heads (L : Literal Θ X) : (L.engagement.map fun h => Item.head (some L.id) h.1) = L.after := by
  unfold Literal.engagement Literal.after
  generalize L.fields = l
  rw [List.map_append, List.map_append, List.map_flatMap, List.map_flatMap, List.map_flatMap]
  congr 1
  · induction l with
    | nil => rfl
    | cons f l ih =>
      rw [List.flatMap_cons, List.filterMap_cons, ih]
      obtain ⟨ev, t, k, d⟩ := f; cases t <;> rfl
  · congr 1
    · induction l with
      | nil => rfl
      | cons f l ih =>
        rw [List.flatMap_cons, List.filterMap_cons, ih]
        obtain ⟨ev, t, k, d⟩ := f; cases t <;> rfl
    · induction l with
      | nil => rfl
      | cons f l ih =>
        rw [List.flatMap_cons, List.flatMap_cons, ih]
        obtain ⟨ev, t, k, d⟩ := f; cases t <;> rfl

theorem engagement_heads (L : Literal Θ X) : ∀ h ∈ L.engagement, ∀ y os, h.1 ≠ .ext y os := by
  intro h hm y os
  unfold Literal.engagement at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨ev, t, k, d⟩, -, hm⟩ := List.mem_flatMap.1 hm
    cases t with
    | move | lend => rw [List.mem_singleton.1 hm]; nofun
    | _ => cases hm
  · rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨⟨ev, t, k, d⟩, -, hm⟩ := List.mem_flatMap.1 hm
      cases t with
      | move | lend => rw [List.mem_singleton.1 hm]; nofun
      | _ => cases hm
    · obtain ⟨⟨ev, t, k, d⟩, -, hm⟩ := List.mem_flatMap.1 hm
      cases t with
      | move => rcases List.mem_cons.1 hm with rfl | hm
                · nofun
                · rw [List.mem_singleton.1 hm]; nofun
      | _ => rw [List.mem_singleton.1 hm]; nofun

/-- The paths of the expressions of a literal, with what follows them. -/
private theorem early_path {B : Plan Θ X} : ∀ {l : List (Field Θ X)} {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave},
    Path z (staging (l.flatMap fun f => .eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)) B) is R e →
      (∃ rs, Fields z l is rs e ∧ e ≠ .normal) ∨ ∃ i₁ i₂ rs R', is = i₁ ++ i₂ ∧ Fields z l i₁ rs .normal ∧ Path z B i₂ R' e
  | [], is, R, e, hp => .inr ⟨[], is, [], R, rfl, .done, hp⟩
  | f :: l, is, R, e, hp => by
    -- what follows the request of the field
    have next : ∀ {i₁ i₂ : List (Item Θ X)} {R₁ R₂ : List (Action Θ X)} {e : Leave}, Path z f.eval i₁ R₁ .normal →
        Path z (staging (l.flatMap fun f => .eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)) B) i₂ R₂ e →
        (∃ rs, Fields z (f :: l) (i₁ ++ (f.asks.map (.head z) ++ i₂)) rs e ∧ e ≠ .normal) ∨
          ∃ j₁ j₂ rs R', i₁ ++ (f.asks.map (.head z) ++ i₂) = j₁ ++ j₂ ∧ Fields z (f :: l) j₁ rs .normal ∧ Path z B j₂ R' e := by
      intro i₁ i₂ R₁ R₂ e h₁ h₂
      rcases early_path h₂ with ⟨rs, h₃, h₄⟩ | ⟨j₁, j₂, rs, R', rfl, h₃, h₄⟩
      · exact .inl ⟨f :: rs, .taken h₁ h₃, h₄⟩
      · exact .inr ⟨i₁ ++ (f.asks.map (.head z) ++ j₁), j₂, f :: rs, R', by simp, .taken h₁ h₃, h₄⟩
    rw [List.flatMap_cons] at hp
    cases hp with
    | cut => exact .inl ⟨[], .inside (.cut z f.eval) nofun, nofun⟩
    | seqLeft hn hp => exact .inl ⟨[], .inside hp hn, hn⟩
    | seqRight hp hq =>
      cases ha : f.takes.position (Θ := Θ) (X := X) with
      | none =>
        rw [ha] at hq
        have := next hp hq
        rw [show f.asks = [] by unfold Field.asks; rw [ha]; rfl] at this; exact this
      | some a =>
        rw [ha] at hq
        have has : f.asks = [a.1] := by unfold Field.asks; rw [ha]; rfl
        have hx : ∀ y os, a.1 ≠ .ext y os := by
          intro y os
          cases ht : f.takes <;> rw [ht] at ha <;> cases ha <;> nofun
        cases hq with
        | cut => rw [List.append_nil]; exact .inl ⟨[], .evaluated hp, nofun⟩
        | seqLeft hn hq =>
          rcases (op_path (x := some a.2) hx hq).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
          · rw [List.append_nil]; exact .inl ⟨[], .evaluated hp, nofun⟩
          · have := next hp (.cut z _)
            rw [has] at this; exact this
          · exact absurd rfl hn
        | seqRight hp' hq =>
          rcases (op_path (x := some a.2) hx hp').2 with ⟨-, h'⟩ | ⟨rfl, -⟩
          · cases h'
          · have := next hp hq
            rw [has] at this; exact this

/-- A transfer leaves the expression that follows the fields already taken, by one of its ways. -/
theorem Fields.left {l rs : List (Field Θ X)} {is : List (Item Θ X)} {e : Leave} (h : Fields z l is rs e) {w : Way} (he : e = .transfer w) : ∃ f l', l = rs ++ f :: l' ∧ w ∈ f.eval.ways := by
  induction h with
  | done | evaluated => cases he
  | @inside f l _ _ _ hp => exact ⟨f, l, rfl, path_ways hp he⟩
  | @taken f _ _ _ _ _ _ _ _ ih => obtain ⟨f', l', rfl, h⟩ := ih he; exact ⟨f', l', rfl, h⟩

private theorem closes_ends {i : Nat} {w : Way} : ∀ {l : List EndOp} {is : List (Item Θ X)} {b : Bool}, Closes i (some w) (l.map .fin : List (Todo Θ X)) false is b →
    (b = false ∧ is <+: l.map (.fin i)) ∨ (b = true ∧ is = l.map (.fin i))
  | [], _, _, h => by
    cases h with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | done => exact .inr ⟨rfl, rfl⟩
  | e :: l, _, _, h => by
    cases h with
    | cut => exact .inl ⟨rfl, List.nil_prefix⟩
    | fin hc =>
      rcases closes_ends hc with ⟨rfl, hp⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, by simpa using hp⟩
      · exact .inr ⟨rfl, rfl⟩

theorem early_reserves : ∀ {l : List (Field Θ X)},
    (l.flatMap fun f => SiteStage.eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)).filterMap SiteStage.reserves = l.filterMap Field.reserved
  | [] => rfl
  | f :: l => by
    rw [List.flatMap_cons, List.filterMap_append, early_reserves, List.filterMap_cons]
    obtain ⟨ev, t, k, d⟩ := f; cases t <;> rfl

/-- **The paths of the elaboration of a formed literal are those of its order** (B5.4.1; B8.2.1; B5.5.3). -/
theorem literal_path {L : Literal Θ X} (hL : L.Formed) {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave} (hp : Path z L.plan is R e) : ∃ o, LiteralOrder L is o e := by
  have body : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)} {e : Leave}, Path (some L.id) (staging L.early (.seq .skip (Site.line L.engagement .skip))) is R e →
      (∃ rs, Fields (some L.id) L.fields is rs e ∧ e ≠ .normal) ∨ (e = .cut ∧ ∃ o, LiteralOrder L is o .cut) ∨ (e = .normal ∧ ∃ o, LiteralOrder L is o .normal) := by
    intro is R e hp
    rcases early_path hp with h | ⟨i₁, i₂, rs, R', rfl, h₁, h₂⟩
    · exact .inl h
    · have key : (e = .cut ∧ i₂ <+: L.after) ∨ (e = .normal ∧ i₂ = L.after) := by
        cases h₂ with
        | cut => exact .inl ⟨rfl, List.nil_prefix⟩
        | seqLeft hn h₃ => cases h₃ with
          | cut => exact .inl ⟨rfl, List.nil_prefix⟩
          | skip => exact absurd rfl hn
        | seqRight h₃ h₄ => cases h₃ with
          | skip => rw [← after_heads]; exact line_skip (engagement_heads L) h₄
      rcases key with ⟨rfl, h⟩ | ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, _, .beyond h₁ h⟩)
      · exact .inr (.inr ⟨rfl, _, .complete h₁⟩)
  have cuts : ∀ {is : List (Item Θ X)} {R : List (Action Θ X)}, Path (some L.id) (staging L.early (.seq .skip (Site.line L.engagement .skip))) is R .cut → ∃ o, LiteralOrder L is o .cut := fun hp => by
    rcases body hp with ⟨rs, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩
    · exact ⟨_, .before h⟩
    · exact h
    · cases h
  have hop : ∀ (R : List (Action Θ X)), (protocolRegion L.id L.early).owned R = [] := fun R => by unfold ScopeDecl.owned protocolRegion; rfl
  cases hp with
  | cut => exact cuts (.cut _ _)
  | scopeCut hp => exact cuts hp
  | @scope _ _ _ is is' R w b hp hc =>
    show ∃ o, LiteralOrder L ([] ++ is ++ is') o _
    rw [List.nil_append]
    rw [hop] at hc
    replace hc : Closes L.id w ((protocolRegion L.id L.early).toClose false [] w) false is' b := hc
    cases w with
    | none =>
      have ht : (protocolRegion L.id L.early).toClose (Θ := Θ) (X := X) false [] none = [] := by
        unfold ScopeDecl.toClose; rw [withdrawals_else (.inr rfl), withdrawals_else (.inr rfl)]; rfl
      rw [ht] at hc
      rcases body hp with ⟨_, -, h⟩ | ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd rfl h
      · cases h
      · cases hc with
        | done => rw [List.append_nil]; exact h
        | cut =>
          rw [List.append_nil]
          obtain ⟨o, h⟩ := h
          cases h with
          | complete h => exact ⟨_, .beyond h (List.prefix_refl _)⟩
    | some w =>
      rcases body hp with ⟨rs, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · obtain ⟨f, l', hl, hw⟩ := h.left rfl
        have hd : (w, (rs.filterMap Field.reserved).reverse) ∈ departures [] L.early := by
          have := departures_at (done := rs.flatMap fun f => SiteStage.eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)) (due := []) (w := f.written)
            (l := (f.takes.position.toList.map fun a => .ask a.1 (some a.2)) ++ l'.flatMap fun f => SiteStage.eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)) hw
          rw [early_reserves, List.append_nil] at this
          have he : L.early = (rs.flatMap fun f => SiteStage.eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)) ++
              .eval f.written :: ((f.takes.position.toList.map fun a => .ask a.1 (some a.2)) ++ l'.flatMap fun f => SiteStage.eval f.written :: f.takes.position.toList.map fun a => .ask a.1 (some a.2)) := by
            unfold Literal.early; rw [hl, List.flatMap_append, List.flatMap_cons]; rfl
          rw [he]; exact this
        have ht : (protocolRegion L.id L.early).toClose (Θ := Θ) (X := X) false [] (some w) = ((rs.filterMap Field.reserved).reverse.map fun x => EndOp.release (.var x)).map .fin := by
          unfold ScopeDecl.toClose
          rw [withdrawals_at hL.separate hd, withdrawals_else (p := .last) (.inl nofun)]
          simp
        rw [ht] at hc
        rcases closes_ends hc with ⟨rfl, h'⟩ | ⟨rfl, rfl⟩
        · exact ⟨_, .abandoning h (by rw [List.map_map] at h'; exact h')⟩
        · rw [List.map_map]; exact ⟨_, .abandoned h⟩
      · cases h
      · cases h

end

/-- **The order of each occurrence of a literal** (B5.4.1; B8.2.1; B1.5), on every prefix of every execution, whatever the other contexts, at any depth, from any point where an activation starts to evaluate it: the requests that the activation performs,
with the one at its head, are those of `LiteralOrder`, followed by those of what comes after it. The requests of the calls of its expressions are those of their own activations. -/
theorem literal_order {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c n : Nat} {L : Literal Θ X} (hL : L.Formed) {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)}
    {st : RunState (Ctl Θ X)} {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h st) (hσ : ControlLive σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hc : q.cur = .run L.plan) (hn : q.depth = n)
    (hw : StaysIn n c h) : ∃ i₁ i₂ o e, itemsAt n c h ++ pendingAt n c st = i₁ ++ i₂ ∧ LiteralOrder L i₁ o e ∧ (e = .cut → i₂ = []) := by
  have ha := AllowsAt.pending (n := n) P c st fun h0 σ' q' he hq' => run_user hE h0 hr hσ hq hu hw σ' q' he hq'
  have hp := (PathIn.user hu hn).1 (run_in hE hr hσ hq (.inl hu) hw ha.2)
  rw [hc] at hp
  obtain ⟨i₁, i₂, R, e, h₁, h₂, h₃⟩ := hp
  obtain ⟨o, h₁⟩ := literal_path hL h₁
  exact ⟨i₁, i₂, o, e, h₂, h₁, fun he => by subst he; exact KPath.cut_iff.1 h₃⟩

/-! ## What the literal does not issue (B5.4.1) -/

/-- **The engagement of a literal has neither a call nor an O6** (B5.4.1): its own requests are heads of S1 §60, §62, §63, §65 and §67, and a read before it. An O6 of its expressions is that of their calls. -/
theorem own_requests {L : Literal Θ X} : (∀ f ∈ L.fields, ∀ h ∈ f.asks, (∃ o, h = .derive o .observe) ∨ ∃ o, h = .readV o) ∧
    ∀ i ∈ L.after, ∃ h : Head Θ X, i = .head (some L.id) h ∧ ((∃ o, h = .release o) ∨ (∃ o, h = .derive o .modify) ∨ (∃ o d, h = .transfer o d) ∨ (∃ o d, h = .install o d) ∨ ∃ d o, h = .write d o) := by
  refine ⟨fun f _ h hh => ?_, fun i hi => ?_⟩
  · unfold Field.asks at hh
    cases ht : f.takes <;> rw [ht] at hh <;> simp only [Feeding.position, Option.map_some, Option.map_none, Option.toList_some, Option.toList_none, List.mem_singleton, List.not_mem_nil] at hh
    · exact .inl ⟨_, hh⟩
    · exact .inl ⟨_, hh⟩
    · exact .inl ⟨_, hh⟩
    · exact .inr ⟨_, hh⟩
  · unfold Literal.after at hi
    rcases List.mem_append.1 hi with hi | hi
    · obtain ⟨f, -, hi⟩ := List.mem_filterMap.1 hi
      split at hi <;> cases hi
      all_goals exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
    · rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨f, -, hi⟩ := List.mem_filterMap.1 hi
        split at hi <;> cases hi
        all_goals exact ⟨_, rfl, .inr (.inl ⟨_, rfl⟩)⟩
      · obtain ⟨f, -, hi⟩ := List.mem_flatMap.1 hi
        split at hi <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        · rcases hi with rfl | rfl
          · exact ⟨_, rfl, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩
          · exact ⟨_, rfl, .inl ⟨_, rfl⟩⟩
        · subst hi; exact ⟨_, rfl, .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))⟩
        · subst hi; exact ⟨_, rfl, .inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))⟩
        · subst hi; exact ⟨_, rfl, .inr (.inr (.inr (.inr ⟨_, _, rfl⟩)))⟩
        · subst hi; exact ⟨_, rfl, .inr (.inr (.inl ⟨_, _, rfl⟩))⟩

/-- **No direct move is committed early** (B5.4.1): as long as an expression is not complete, what the literal has issued is only what its expressions and its reservations, or its reads, have issued. -/
theorem no_early_commitment {L : Literal Θ X} {is i : List (Item Θ X)} {e : Leave} (h : LiteralOrder L is (some i) e) : ∃ j rs, Fields (some L.id) L.fields j rs .normal ∧ rs = L.fields ∧ is = j ++ i := by
  have all : ∀ {z : Option Nat} {l rs : List (Field Θ X)} {j : List (Item Θ X)} {e : Leave}, Fields z l j rs e → e = .normal → rs = l := fun h he => by
    induction h with
    | done => rfl
    | inside _ hn => exact absurd he hn
    | evaluated => cases he
    | taken _ _ ih => rw [ih he]
  cases h with
  | beyond h₁ _ => exact ⟨_, _, h₁, all h₁ rfl, rfl⟩
  | complete h₁ => exact ⟨_, _, h₁, all h₁ rfl, rfl⟩

end Ern.ControlFlow
