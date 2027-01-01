import Ern.ControlFlow.Reasons
import Ern.ControlFlow.Delivery
import Ern.ControlFlow.Verdict

/-!
# The closing of a selected return, up to the O7 (B5.3.3, B5.6.1–2)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B2.7.2, B2.8.1, B4.6.1, B5.3.3, B5.6.1–2. For a return that an activation of a function with a channel has selected (`Reasons`), on every prefix:

* `ClosingCursor`: the cursor of an activation that the return leaves (B5.6.2): nothing is started before its closing; then the completed occurrences are a prefix of those that the reason selects, the last registered first, and at most the next one is running;
* `return_closed`: the activations left by the return are removed once, in order; at the landing each has completed the actions that its reason selects, all of them for `Error`; no local failure replaces this reason, nor what `P` contains;
* `return_delivered`: from the landing, the next request of the activation is the only final O4, of the result that was prepared; the next local request is then the O7. No prefix without them invents them.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {T : ResultSlot Θ} {h : Channel} {s : UnitShape} {P : Program Θ Empty} {m : Mach} {c : Nat} {I : Invocation} {K : List (Kont Θ Empty)} {B : List Nat}

/-- A return that is selected has its result prepared, up to the final O4 (B5.1.3). -/
theorem Renders.chosen {n : Nat} {w : Way} {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n (some w) σ) : Chosen T h s w n σ.st := by
  obtain ⟨q, -, -, -, -, -, hs⟩ := hi.pos
  cases hs <;> assumption

/-- Two decompositions at the first element that has not the property are the same. -/
private theorem first_unique {α : Type} {p : α → Prop} : ∀ {A A' C C' : List α} {b b' : α}, (∀ x ∈ A, p x) → (∀ x ∈ A', p x) → ¬ p b → ¬ p b' → A ++ b :: C = A' ++ b' :: C' → A = A' ∧ b = b' ∧ C = C'
  | [], [], _, _, _, _, _, _, _, _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | [], x :: A', _, _, _, _, _, h', hb, _, h => by cases h; exact absurd (h' _ (.head _)) hb
  | x :: A, [], _, _, _, _, h', _, _, hb, h => by cases h; exact absurd (h' _ (.head _)) hb
  | x :: A, x' :: A', _, _, _, _, h₁, h₂, h₃, h₄, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, h₅⟩ := first_unique (fun y hy => h₁ y (.tail _ hy)) (fun y hy => h₂ y (.tail _ hy)) h₃ h₄ h
    exact ⟨rfl, h₅⟩

/-- Where the control starts to leave by the selected return, at the level of the activation, the continuations are the suffix that this return leaves, then its block, just above the invocation (B2.6; B4.6.1). -/
theorem Renders.suffix {n : Nat} {w : Way} {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n (some w) σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hcur : q.cur = .leave w) {N : List (Kont Θ Empty)}
    (hN : q.kont = N ++ .frame I :: K) (hlev : ∀ κ ∈ N, ¬ κ.Apart) : ∃ J, q.kont = J ++ .block w.target none :: .frame I :: K ∧ ∀ κ ∈ J, κ.Passed w := by
  have hw := hi.chosen.target
  obtain ⟨q₀, hq₀, -, -, -, -, hs⟩ := hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  have passed : ∀ {κ : Kont Θ Empty}, κ.bare.Passed w ↔ κ.Passed w := fun {κ} => by cases κ <;> exact Iff.rfl
  cases hs with
  | selected hc | landed hc => rw [hcur] at hc; cases hc
  | leaves hs =>
    cases hs with
    | @path J hk hJ hc =>
      rw [hN, List.map_append, show J ++ .block T.ret none :: (Kont.frame I :: K).map Kont.bare = (J ++ [.block T.ret none]) ++ (Kont.frame I :: K).map Kont.bare by simp] at hk
      have h₁ := List.append_cancel_right hk
      obtain ⟨J₀, N₁, rfl, h₂, h₃⟩ := List.map_eq_append_iff.1 h₁
      obtain ⟨κ, h₄, h₅⟩ : ∃ κ, N₁ = [κ] ∧ κ.bare = .block T.ret none := by
        cases N₁ with
        | nil => cases h₃
        | cons κ N₁ =>
          simp only [List.map_cons, List.cons.injEq, List.map_eq_nil_iff] at h₃
          exact ⟨κ, by rw [h₃.2], h₃.1⟩
      subst h₄
      have h₆ : κ = .block T.ret none := by cases κ <;> cases h₅; rfl
      subst h₆
      refine ⟨J₀, by rw [hN, hw]; simp, fun κ hκ => passed.1 ?_⟩
      exact hJ _ (h₂ ▸ List.mem_map_of_mem hκ) w hw
    | @away N₁ J v A a t hk =>
      exfalso
      rw [hN, List.map_append, show N₁ ++ .closing (some w) v A a t :: (J ++ .block T.ret none :: (Kont.frame I :: K).map Kont.bare) = (N₁ ++ .closing (some w) v A a t :: (J ++ [.block T.ret none])) ++ (Kont.frame I :: K).map Kont.bare by simp] at hk
      have h₁ := List.append_cancel_right hk
      have : Kont.closing (some w) v A a t ∈ N.map Kont.bare := by rw [h₁]; simp
      obtain ⟨κ₀, h₂, h₃⟩ := List.mem_map.1 this
      exact hlev κ₀ h₂ (by cases κ₀ <;> cases h₃; trivial)

/-- The cursor of the activation `i`, which the way `w` leaves, after the history `h` (B5.6.2): its closing has not started, and no action either; or `w` closes it, and no other way: the completed occurrences are a prefix of those that the reason of `w`
selects among the registered ones, the last registered first; the started ones are the same, and at most the next one, which is running. -/
def ClosingCursor (c : Nat) (w : Way) (i : Nat) (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) : Prop :=
  (closings i (trail c h) = [] ∧ started i (trail c h) = [] ∧ finished i (trail c h) = []) ∨
    closings i (trail c h) = [some w] ∧ finished i (trail c h) <+: chosen (some w) (enrolled i (trail c h)) ∧
      (started i (trail c h) = finished i (trail c h) ∨ ∃ a, started i (trail c h) = finished i (trail c h) ++ [a] ∧ finished i (trail c h) ++ [a] <+: chosen (some w) (enrolled i (trail c h)))

/-- For the reason `Error` every registered occurrence is selected, the `errdefer` included (B5.6.1); for `Ordinary` the `defer` only. -/
theorem chosen_error {w : Way} {X : Type} (hw : w.reason = .error) (as : List (Action Θ X)) : chosen (some w) as = as.reverse := by
  unfold chosen
  exact List.filter_eq_self.2 fun a _ => by unfold ActDecl.selected reasonOf; simp [hw]

/-- **The closing of a selected return** (B2.7.2; B2.8.1; B5.3.2–3; B5.6.1–2), on every prefix after its departure, in an execution where the context has started with a formed plan. `J` is the suffix that the return leaves, up to the block of the returns.

* The activations of `J` are distinct, and each one is at the cursor of `ClosingCursor`, whatever the actions, their own closings and the failures that they treat locally do.
* Before the landing, the return is still the selected one, with the same reason, and the leaves of `P` are as they were at the departure; the removed activations are the first ones of `J`, each once, and the others remain.
* After the landing, each activation of `J` has been removed once, in order, and has completed all the occurrences that the reason selects: those of `defer`, and for `Error` those of `errdefer` too, each once, the last registered first. No longer prefix reopens it. -/
theorem return_closed (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hf : h.Formed s) (hord : Ordinary Θ (T.place + h.disc)) {h₀ hist : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₀ σ : Config (Ctl Θ Empty)}
    {st : RunState (Ctl Θ Empty)} {q₀ q : Ctl Θ Empty} (hr₀ : Run (Step P (Ext.empty Θ) m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀) (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) {n : Nat} {w : Way}
    (hi : Renders T h s P c I K B n (some w) σ) (hq : σ.Q c = some q) (hcur : q.cur = .leave w) {N : List (Kont Θ Empty)} (hN : q.kont = N ++ .frame I :: K) (hlev : ∀ κ ∈ N, ¬ κ.Apart)
    (hr : Run (Step P (Ext.empty Θ) m) (.running σ) hist st) :
    ∃ J, q.kont = J ++ .block w.target none :: .frame I :: K ∧ (∀ κ ∈ J, κ.Passed w) ∧ (ids J).Nodup ∧ (∀ i ∈ ids J, ClosingCursor c w i (h₀ ++ hist)) ∧
      ((∃ D, ids J = (removals (trail c hist)).filter (· ∈ ids J) ++ D ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' →
          (∃ q', σ'.Q c = some q' ∧ OnPath q.next (some w) q.pay (.block w.target none :: .frame I :: K) D q') ∧ (∃ n', Renders T h s P c I K B n' (some w) σ') ∧ SameStage T s σ.st σ'.st) ∨
        ∃ h₁ h₂ σ₁ q₁ n₁, hist = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧ σ₁.Q c = some q₁ ∧ q₁.cur = .run .skip ∧
          q₁.kont = .frame I :: K ∧ Renders T h s P c I K B n₁ (some w) σ₁ ∧ SameStage T s σ.st σ₁.st ∧ (removals (trail c h₁)).filter (· ∈ ids J) = ids J ∧
          ∀ i ∈ ids J, closings i (trail c (h₀ ++ hist)) = [some w] ∧ finished i (trail c (h₀ ++ hist)) = chosen (some w) (enrolled i (trail c (h₀ ++ hist)))) := by
  have hE : (Ext.empty Θ).Lawful m := Ext.empty_lawful m
  obtain ⟨J, hk, hJ⟩ := hi.suffix hq hcur hN hlev
  have hsuf : Suffix (some w) J (.block w.target none :: .frame I :: K : List (Kont Θ Empty)) := ⟨hJ, _, _, rfl⟩
  have hopen := suffix_open hE hr₀ hσ hq₀ h0 hq hk hsuf
  have hpath : OnPath q.next (some w) q.pay (.block w.target none :: .frame I :: K) (ids J) q := by
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    simp only at hcur hk; subst hcur; subst hk
    exact .leave rfl hsuf (Nat.le_refl _)
  have hsub : (ids J).Sublist (q.live.map (·.1.id)) := by simp [Ctl.live, hcur, hk, Cur.live, liveK_append, ids]
  obtain ⟨hnd, hcase⟩ := path_of hE hr₀ hσ hq₀ h0 hq hr hpath hsub
  have htot : Run (Step P (Ext.empty Θ) m) (.running σ₀) (h₀ ++ hist) st := hr₀.append hr
  -- the ways that close the suffix
  have ways : ∀ {hist' : List (Config (Ctl Θ Empty) × Act Θ Empty)}, (∀ e ∈ trail c hist', e.OnWay q.next (some w) (ids J)) → ∀ i ∈ ids J, ∀ w' ∈ closings i (trail c (h₀ ++ hist')), w' = some w := fun {hist'} hway i hi w' hm => by
    have hcat : closings i (trail c (h₀ ++ hist')) = closings i (trail c h₀) ++ closings i (trail c hist') := by unfold closings; rw [trail_append, eventsOf_append, List.filterMap_append]
    rw [hcat, (hopen i hi).2, List.nil_append] at hm
    obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 hm
    obtain ⟨hmem, hid⟩ := List.mem_filter.1 he
    cases e with
    | close j w'' =>
      have : j = i := of_decide_eq_true hid
      subst this; cases he'
      exact (hway _ hmem).2 _ _ rfl (hopen _ hi).1
    | _ => cases he'
  have prog : ∀ i, (∀ w' ∈ closings i (trail c (h₀ ++ hist)), w' = some w) → ClosingCursor c w i (h₀ ++ hist) := fun i hw => by
    rcases run_actions hE htot hσ hq₀ h0 i with ⟨h₁, h₂, h₃, -⟩ | ⟨w', h₁, h₂, h₃, h₄, -⟩
    · exact .inl ⟨h₁, h₂, h₃⟩
    · cases hw w' (by rw [h₁]; exact .head _)
      exact .inr ⟨h₁, h₂, h₄.imp id fun ⟨a, ha⟩ => ⟨a, ha, by rw [← ha]; exact h₃⟩⟩
  -- on the path the continuations are longer than at the final O4
  have short : ∀ {D : List Nat} {q' : Ctl Θ Empty}, OnPath q.next (some w) q.pay (.block w.target none :: .frame I :: K) D q' → q'.kont ≠ .frame I :: K := fun ho hk' => by
    have := congrArg List.length hk'
    cases ho <;> simp at this <;> omega
  refine ⟨J, hk, hJ, hnd, ?_⟩
  by_cases hland : ∃ h₁ h₂ σ₁ q₁, hist = h₁ ++ h₂ ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧ σ₁.Q c = some q₁ ∧
      Landed q.pay (.block w.target none :: .frame I :: K) q₁ (some w) ∧ (∀ p ∈ h₁, ∃ q' D', p.1.Q c = some q' ∧ OnPath q.next (some w) q.pay (.block w.target none :: .frame I :: K) D' q') ∧
      (removals (trail c h₁)).filter (· ∈ ids J) = ids J ∧ ∀ e ∈ trail c h₁, e.OnWay q.next (some w) (ids J)
  · obtain ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, hq₁, hl, hon, hrem, hway⟩ := hland
    have hr₀₁ := hr₀.append hr₁
    have hfix : ∀ i ∈ ids J, closings i (trail c (h₀ ++ (h₁ ++ h₂))) = [some w] ∧ finished i (trail c (h₀ ++ (h₁ ++ h₂))) = chosen (some w) (enrolled i (trail c (h₀ ++ (h₁ ++ h₂)))) := fun i hi => by
      obtain ⟨g₁, -⟩ := exit_actions hE hr₀₁ hσ hq₀ h0 (fun i hi => (hopen i hi).1) (fun i hi => (hopen i hi).2) hrem hway i hi
      have htot' : Run (Step P (Ext.empty Θ) m) (.running σ₀) ((h₀ ++ h₁) ++ h₂) st := by rw [List.append_assoc]; exact htot
      obtain ⟨-, g₃⟩ := closing_fixed hE htot' hσ hq₀ h0 (i := i) (by rw [g₁]; simp)
      rw [List.append_assoc] at g₃
      have hret : .retire i ∈ trail c (h₀ ++ (h₁ ++ h₂)) := by
        have : i ∈ (removals (trail c h₁)).filter (· ∈ ids J) := by rw [hrem]; exact hi
        obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 (List.mem_filter.1 this).1
        cases e <;> simp [Ev.retired?] at he'
        subst he'
        rw [trail_append, trail_append]; exact List.mem_append_right _ (List.mem_append_left _ he)
      rcases run_actions hE htot hσ hq₀ h0 i with ⟨-, -, -, hn⟩ | ⟨w', g₄, -, -, -, g₅⟩
      · exact absurd hret hn
      · rw [g₃, g₁] at g₄; cases g₄
        exact ⟨by rw [g₃, g₁], g₅ hret⟩
    refine ⟨fun i hi => prog i fun w' hw' => by rw [(hfix i hi).1] at hw'; exact List.mem_singleton.1 hw', .inr ⟨h₁, h₂, σ₁, q₁, ?_⟩⟩
    obtain ⟨ph, env, x, R, nx, hK, rfl⟩ := hl
    cases hK
    rcases renders_run hP hdd hf hord hr₁ rfl hi with hR | ⟨g₁, g₂, σ₂, σ₃, a, q₂, o, ls, k, w', rfl, -, -, -, -, -, hq₂, hk₂, -⟩
    · obtain ⟨δ', hR, hδ⟩ := hR σ₁ (.inl rfl)
      obtain ⟨rfl, hs⟩ := hδ w rfl
      exact ⟨_, rfl, hr₁, hr₂, hq₁, rfl, rfl, hR, hs, hrem, hfix⟩
    · obtain ⟨q', D', hq', ho⟩ := hon (σ₂, a) (by simp)
      cases Option.some.inj (hq₂.symm.trans hq')
      exact absurd hk₂ (short ho)
  · rcases hcase with ⟨q', D, h₁, h₂, h₃, h₄⟩ | h'
    · refine ⟨fun i hi => prog i (ways h₄ i hi), .inl ⟨D, h₃, fun σ' hst => ?_⟩⟩
      -- the activation has not delivered: the control is still on the path
      rcases renders_run hP hdd hf hord hr rfl hi with hR | ⟨g₁, g₂, σ₂, σ₃, a, q₂, o, ls, k, w', rfl, hg₁, hst₂, hg₂, -, -, hq₂, hk₂, -⟩
      · obtain ⟨δ', hR, hδ⟩ := hR σ' hst
        obtain ⟨rfl, hs⟩ := hδ w rfl
        obtain ⟨q'', hq'', -⟩ := id hR.pos
        have : ctlAt c st = some q'' := by rcases hst with rfl | rfl <;> exact hq''
        cases h₁ _ this
        exact ⟨⟨_, hq'', h₂⟩, ⟨_, hR⟩, hs⟩
      · exfalso
        rcases (path_of hE hr₀ hσ hq₀ h0 hq hg₁ hpath hsub).2 with ⟨q₃, D₃, g₃, g₄, -⟩ | ⟨h₅, h₆, σ₅, q₅, rfl, g₃, g₄, g₅⟩
        · cases g₃ q₂ hq₂; exact short g₄ hk₂
        · exact hland ⟨h₅, h₆ ++ (σ₂, a) :: g₂, σ₅, q₅, by simp, g₃, g₄.append (.cons hst₂ hg₂), g₅⟩
    · exact absurd h' hland

/-! ## The delivery (B4.6.1; B5.3.3) -/

/-- As long as the delivery is not done, a context that has completed the body of its activation performs nothing: its next request is this delivery. -/
private theorem idle_prefix (hs : I.sent = false) {s₀ st : RunState (Ctl Θ Empty)} {hist : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s₀ hist st) :
    ∀ {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty}, s₀ = .running σ → ControlLive σ → σ.Q c = some q → q.phase.User → q.cur = .run .skip → q.kont = .frame I :: K → (∃ t, I.due = some t) →
      (∀ x ∈ hist, ∃ q', x.1.Q c = some q' ∧ Unsent I K q') → (∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Unsent I K q') →
      (∀ x ∈ hist, x.2.ctx ≠ c) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → σ'.Q c = some q := by
  induction hr with
  | nil => intro σ q e _ hq _ _ _ _ _ _; subst e; exact ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact hq⟩
  | @cons σ₀ a s₁ s₂ hist hst hr ih =>
    intro σ q e hl₀ hq hu hcur hk hdue hall hend
    cases e
    cases s₁ with
    | stopped σ₁ =>
      have hs' : σ₁ = σ₀ := by cases hst <;> rfl
      subst hs'
      cases hr
      refine ⟨fun x hx => ?_, fun σ' h => by rcases h with h | h <;> cases h; exact hq⟩
      rw [List.mem_singleton.1 hx]
      intro hac
      cases hst with
      | exhausted hq₀ hr₀ =>
        cases hac; cases Option.some.inj (hq₀.symm.trans hq)
        obtain ⟨-, cl, -, -, h, -⟩ := enter_call hr₀
        rw [hcur] at h; cases h
      | trap hq₀ _ hc₀ => cases hac; cases Option.some.inj (hq₀.symm.trans hq); rw [hcur] at hc₀; cases hc₀
    | running σ₁ =>
      by_cases hac : a.ctx = c
      · exfalso
        obtain ⟨o, -, -, hq₁⟩ := ending_step hst hac hq hu hcur hk
        obtain ⟨q', hq', hu', N, hN⟩ : ∃ q', σ₁.Q c = some q' ∧ Unsent I K q' := by
          cases hr with
          | nil => exact hend σ₁ (.inl rfl)
          | cons => exact hall _ (.tail _ (.head _))
        cases Option.some.inj (hq₁.symm.trans hq')
        obtain ⟨t, ht⟩ := hdue
        unfold Ctl.back at hN
        rw [ite_eq_left (by simp [hs, ht])] at hN
        dsimp only at hN
        have hl := congrArg List.length hN
        simp only [List.length_cons, List.length_append] at hl
        have : N = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simp only [List.nil_append, List.cons.injEq, Kont.frame.injEq] at hN
        exact absurd (congrArg Invocation.sent hN.1) (by simp)
      · have hq₁ : σ₁.Q c = some q := others_kept hl₀ hst (Ne.symm hac) hq
        obtain ⟨g₁, g₂⟩ := ih rfl (controlLive_step (Ext.empty_lawful m) hl₀ hst) hq₁ hu hcur hk hdue (fun x hx => hall x (.tail _ hx)) hend
        exact ⟨List.forall_mem_cons.2 ⟨hac, g₁⟩, g₂⟩

/-- **The delivery of a closed return** (B4.6.1, steps 3 and 4; B5.3.3), from its landing, on every prefix. Either the context has performed nothing since, whatever the others do; or its first request was the final O4, the only one, of the result that was
prepared at the selection, whose alternative is the one that fixed the reason; and then either it has performed nothing more, or its next request was the O7 of this activation, after which the caller resumes. Both legalities are apart: a state without
successor ends the prefix there. -/
theorem return_delivered (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hf : h.Formed s) (hord : Ordinary Θ (T.place + h.disc)) (hsent : I.sent = false) {t : Delivery} (hdue : I.due = some t) {n : Nat} {w : Way}
    {σ : Config (Ctl Θ Empty)} (hi : Renders T h s P c I K B n (some w) σ) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hcur : q.cur = .run .skip) (hk : q.kont = .frame I :: K) {st : RunState (Ctl Θ Empty)}
    {hist : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ) hist st) :
    ((∀ x ∈ hist, x.2.ctx ≠ c) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → σ'.Q c = some q) ∨
      ∃ h₁ σ₁ a₁ h₂ o₁ n₁, hist = h₁ ++ (σ₁, a₁) :: h₂ ∧ (∀ x ∈ h₁, x.2.ctx ≠ c) ∧ σ₁.Q c = some q ∧ a₁ = .op c (.core (.transfer t.a t.p t.r t.d)) o₁ (labels σ₁.st c (.transfer t.a t.p t.r t.d : Demand Θ) o₁) none ∧
        Chosen T h s w n₁ σ₁.st ∧ SameStage T s σ.st σ₁.st ∧
        ((∀ x ∈ h₂, x.2.ctx ≠ c ∧ ∃ q', x.1.Q c = some q' ∧ Sent I K q') ∧ (∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Sent I K q') ∨
          ∃ h₃ σ₂ a₂ h₄ o₂ σ₃ q₃, h₂ = h₃ ++ (σ₂, a₂) :: h₄ ∧ (∀ x ∈ h₃, x.2.ctx ≠ c ∧ ∃ q', x.1.Q c = some q' ∧ Sent I K q') ∧
            a₂ = .op c (.core .exit) o₂ (labels σ₂.st c (.exit : Demand Θ) o₂) none ∧ Step P (Ext.empty Θ) m σ₂ a₂ (.running σ₃) ∧ σ₃.Q c = some q₃ ∧ BackTo I K q₃) := by
  obtain ⟨q₀, hq₀, hu, -⟩ := id hi.pos
  cases Option.some.inj (hq.symm.trans hq₀)
  have hI : ({ I with sent := false } : Invocation) = I := by rw [← hsent]
  rcases delivers_once hdue hr rfl hi.live hq ⟨hu, [], by rw [hI]; exact hk⟩ with ⟨h₁, h₂⟩ | ⟨h₁, σ₁, a₁, h₂, q₁, o₁, rfl, g₁, g₂, g₃, -, -, g₆, g₇⟩
  · exact .inl (idle_prefix hsent hr rfl hi.live hq hu hcur hk ⟨t, hdue⟩ h₁ h₂)
  · right
    obtain ⟨s₁, hr₁, hr₂⟩ := hr.split
    obtain ⟨g₄, g₅⟩ : ((∀ x ∈ h₁, x.2.ctx ≠ c) ∧ ∀ σ', s₁ = .running σ' ∨ s₁ = .stopped σ' → σ'.Q c = some q) ∧ s₁ = .running σ₁ := by
      cases hr₂ with
      | cons => exact ⟨idle_prefix hsent hr₁ rfl hi.live hq hu hcur hk ⟨t, hdue⟩ g₁ fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q₁, g₂, g₃⟩, rfl⟩
    subst g₅
    rcases renders_run hP hdd hf hord hr₁ rfl hi with hR | ⟨e₁, e₂, σ₂, σ₃, a, q₂, o, ls, k, w', rfl, -, -, -, -, -, -, -, ha, -⟩
    · obtain ⟨δ', hR, hδ⟩ := hR σ₁ (.inl rfl)
      obtain ⟨rfl, hs⟩ := hδ w rfl
      exact ⟨h₁, σ₁, a₁, h₂, o₁, _, rfl, g₄.1, g₄.2 σ₁ (.inl rfl), g₆, hR.chosen, hs, g₇⟩
    · exact absurd (by rw [ha]; rfl) (g₄.1 (σ₂, a) (by simp))

end

/-! ## An action in progress, and a body that is not selected (B5.6.1–2) -/

section
variable {X : Type} {P : Program Θ X} {E : Ext Θ X} {m : Mach} {c : Nat}

/-- **An action is complete only after its body and all their closings** (B5.6.2; B5.6.3), on every prefix: when the activation `i` completes an occurrence, each activation entered inside it, by its body, by the calls of this body and by their own actions, has
been removed. A failure that they treat, or a transfer of theirs, has landed inside. With `ClosingCursor`, the cursor of `i` stays on this occurrence until then, and advances once. -/
theorem action_complete (hE : E.Lawful m) {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {st : RunState (Ctl Θ X)} {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h st) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) {es₁ es₂ : List (Ev Θ X)} {i : Nat} {a : Action Θ X} (ht : trail c h = es₁ ++ .finish i a :: es₂) : ∀ j d, .enter j d ∈ es₁ → i < j → .retire j ∈ es₁ :=
  nested_first hE hr hσ hq h0 ht nofun nofun

/-- **A body that the reason does not select** (B5.6.1): it is not in what the closing has to do, so its visit does nothing; and the ends that the plan designates at the beginning of this edge, those of the supports that only this body needed, come before
the first action of the closing. Each designated end is there once for each of its designations. -/
theorem skipped_body {A : Activation Θ X} {w : Option Way} {a : Action Θ X} (hs : a.decl.selected (reasonOf w) = false) :
    .act a ∉ A.agenda w ∧ ∃ l, A.agenda w = (A.decl.endsAt w .start).map .fin ++ l := by
  refine ⟨fun h => ?_, ?_⟩
  · have := (agenda_act h).2
    rw [hs] at this; cases this
  · unfold Activation.agenda ScopeDecl.toClose
    split <;> exact ⟨_, by simp only [List.append_assoc]; rfl⟩

end

/-! ## The start of the entry (B1.6) -/

/-- **On every execution of a program whose entry is formed, a control in user code comes from a start** (B1.6; B2.2.2): the state after the O6 of the entry, from which the results on closings hold. -/
theorem entry_starts {P : Program Θ Empty} {m : Mach} (hP : InitContract P) (hf : P.entry.Formed [] false) {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {q : Ctl Θ Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) :
    ∃ h₀ h₁ σ₀ q₀, h = h₀ ++ h₁ ∧ Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ₀) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₀) h₁ (.running σ) ∧ ControlLive σ₀ ∧ σ₀.Q 0 = some q₀ ∧ q₀.Starts ∧ trail 0 h₀ = [] := by
  have hE := Ext.empty_lawful (Θ := Θ) m
  have key : ∀ {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h s' → ∀ {n : Nat} {st : Shared},
      s = .running (lone { bootCtl with phase := .prep n } st) → s' = .running σ → ControlLive (lone ({ bootCtl with phase := .prep n } : Ctl Θ Empty) st) →
      ∃ h₀ h₁ σ₀ q₀, h = h₀ ++ h₁ ∧ Run (Step P (Ext.empty Θ) m) s h₀ (.running σ₀) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₀) h₁ (.running σ) ∧ ControlLive σ₀ ∧ σ₀.Q 0 = some q₀ ∧ q₀.Starts ∧ trail 0 h₀ = [] := by
    intro s s' h hr
    induction hr with
    | nil => intro n st e e' _; rw [e'] at e; cases e; cases hq; exact hu.elim
    | @cons σ₀ a s₁ s₂ h hst hr ih =>
      intro n st e e' hl
      cases e
      cases s₁ with
      | stopped σ₂ => obtain ⟨-, rfl⟩ := hr.stopped; cases e'
      | running σ₂ =>
        have hl₂ := controlLive_step hE hl hst
        have noev : eventAt 0 (lone { bootCtl with phase := .prep n } st, a) = [] := by
          unfold eventAt; split
          · simp only [lone, ite_true]; cases a with
            | op d r o ls k => cases r <;> cases o <;> rfl
            | _ => rfl
          · rfl
        rcases lone_step (q := { bootCtl with phase := .prep n }) (by nofun) (fun _ h => by simp only [request] at h; split at h <;> cases h <;> trivial) hst with ⟨_, ht, -⟩ | ⟨r, o, w, st', hreq, hs, rfl⟩
        · simp [tauStep, Phase.User] at ht
        · by_cases hlt : n < P.prep.length
          · have hres : resumeDone P ({ bootCtl with phase := .prep n } : Ctl Θ Empty) w.1 w.2 = { bootCtl with phase := .prep (n + 1) } := by simp [resumeDone, hlt]
            rw [hres] at hl₂ hr ih hst
            obtain ⟨h₀, h₁, σ₁, q₁, rfl, g₁, g₂, g₃, g₄, g₅, g₆⟩ := ih rfl e' hl₂
            exact ⟨_ :: h₀, h₁, σ₁, q₁, rfl, .cons hst g₁, g₂, g₃, g₄, g₅, by show eventAt 0 _ ++ trail 0 h₀ = []; rw [g₆, noev]; rfl⟩
          · have hres : resumeDone P ({ bootCtl with phase := .prep n } : Ctl Θ Empty) w.1 w.2 = ⟨.entry, P.entryEnv, none, .run P.entry, [], 0⟩ := by simp [resumeDone, hlt]
            rw [hres] at hl₂ hr hst
            subst e'
            exact ⟨[_], h, _, _, rfl, .cons hst (.nil _), hr, hl₂, rfl, starts trivial rfl rfl hf, by show eventAt 0 _ ++ [] = []; rw [noev]; rfl⟩
  exact key hr (n := 0) (st := P.initShared) rfl rfl (init_contentInv hP).2

/-- **From the start of a program, for each call of a function with a channel, at any depth, recursion included** (B5.3.3; B5.6.1–2): as long as its activation is open, a transfer to its returns at its level is that of a selected return, and its closing, its
actions and its landing are those of `return_closed`. The premises are the formation of the program and of its declarations: no verdict, no progress and no success. -/
theorem call_closed {P : Program Θ Empty} {m : Mach} {s : UnitShape} {h : Channel} (hP : InitContract P) (hg : P.Grounded) (hstat : P.StatusIn) (hform : P.entry.Formed [] false)
    {hist h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ σ₁ σ₂ : Config (Ctl Θ Empty)} {st : RunState (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) hist (.running σ)) (hone : Unlaunched hist) {a : Act Θ Empty}
    (hstep : Step P (Ext.empty Θ) m σ a (.running σ₁)) {q : Ctl Θ Empty} (hq : σ.Q a.ctx = some q) (hu : q.phase.User) {cl : Call} (hcur : q.cur = .run (.call cl)) {g : Func Θ Empty} {t : Entering}
    (hent : P.entering q.env cl = some (g, t)) (hc : g.Channeled h s) (hord : Ordinary Θ (σ.st.S.P.length + g.place g.stage + h.disc))
    (hr₁ : Run (Step P (Ext.empty Θ) m) (.running σ₁) h₁ (.running σ₂)) (hr₂ : Run (Step P (Ext.empty Θ) m) (.running σ₂) h₂ st) :
    let T := g.slotAt σ.st.S.A.length σ.st.S.P.length
    let I : Invocation := ⟨σ.st.S.nF, cl.site, g.name, t.ceded g.sig, q.env, q.pay, g.delivery σ.st.S.A.length σ.st.S.P.length t, false⟩
    (∀ x ∈ h₁, ∃ q', x.1.Q a.ctx = some q' ∧ ∃ N, q'.kont = N ++ .frame I :: q.kont) →
      ∀ {q₂ : Ctl Θ Empty} {w : Way} {N : List (Kont Θ Empty)}, σ₂.Q a.ctx = some q₂ → q₂.cur = .leave w → w.target = T.ret → q₂.kont = N ++ .frame I :: q.kont → (∀ κ ∈ N, ¬ κ.Apart) →
        ∃ B J, Renders T h s P a.ctx I q.kont B (discriminations T h a.ctx h₁) (some w) σ₂ ∧ q₂.kont = J ++ .block w.target none :: .frame I :: q.kont ∧ (ids J).Nodup ∧
          (∀ i ∈ ids J, ClosingCursor a.ctx w i ((hist ++ (σ, a) :: h₁) ++ h₂)) ∧
          ((∃ D, ids J = (removals (trail a.ctx h₂)).filter (· ∈ ids J) ++ D ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' →
              (∃ q', σ'.Q a.ctx = some q' ∧ OnPath q₂.next (some w) q₂.pay (.block w.target none :: .frame I :: q.kont) D q') ∧ (∃ n', Renders T h s P a.ctx I q.kont B n' (some w) σ') ∧ SameStage T s σ₂.st σ'.st) ∨
            ∃ h₃ h₄ σ₃ q₃ n₃, h₂ = h₃ ++ h₄ ∧ Run (Step P (Ext.empty Θ) m) (.running σ₂) h₃ (.running σ₃) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₃) h₄ st ∧ σ₃.Q a.ctx = some q₃ ∧ q₃.cur = .run .skip ∧
              q₃.kont = .frame I :: q.kont ∧ Renders T h s P a.ctx I q.kont B n₃ (some w) σ₃ ∧ SameStage T s σ₂.st σ₃.st ∧ (removals (trail a.ctx h₃)).filter (· ∈ ids J) = ids J ∧
              ∀ i ∈ ids J, closings i (trail a.ctx ((hist ++ (σ, a) :: h₁) ++ h₂)) = [some w] ∧
                finished i (trail a.ctx ((hist ++ (σ, a) :: h₁) ++ h₂)) = chosen (some w) (enrolled i (trail a.ctx ((hist ++ (σ, a) :: h₁) ++ h₂)))) := by
  intro T I hopen q₂ w N hq₂ hcur₂ hw hN hlev
  obtain ⟨B, hR⟩ := call_renders hP hg hstat hr hstep hq hu hcur hent hc
  have hor : Ordinary Θ (T.place + h.disc) := hord
  have hloc : P.Local := hg.funs
  have hctx : a.ctx = 0 := Classical.byContradiction fun hne => by rw [run_alone hr hone σ (.inl rfl) _ hne] at hq; cases hq
  -- the return is selected
  have hsel : Renders T h s P a.ctx I q.kont B (discriminations T h a.ctx h₁) (some w) σ₂ := by
    rcases renders_run hloc hP.disjoint hc.formed hor hr₁ rfl hR with hR' | ⟨e₁, e₂, σ₄, σ₅, a', q₄, o, ls, k, w', rfl, -, hst₄, hr₅, hR₄, -, hq₄, hk₄, ha, -⟩
    · obtain ⟨δ', hR', -⟩ := hR' σ₂ (.inl rfl)
      rw [Nat.zero_add] at hR'
      obtain ⟨rfl, -⟩ := departed_prepared hR' hw hq₂ (.inl hcur₂) hN hlev
      exact hR'
    · exfalso
      obtain ⟨q₅, hq₅, hu₅, -⟩ := hR₄.pos
      cases Option.some.inj (hq₄.symm.trans hq₅)
      have hcur₄ : q₄.cur = .run .skip := by
        have hst₄' := hst₄
        rw [ha] at hst₄'
        cases hst₄' with
        | op hq₆ hr₆ =>
          cases Option.some.inj (hq₆.symm.trans hq₄)
          obtain ⟨_, hq₇, _, _, _, -, hs⟩ := hR₄.pos
          cases Option.some.inj (hq₄.symm.trans hq₇)
          generalize 0 + discriminations T h a.ctx e₁ = k₀ at hs
          have short : ∀ {J' : List (Kont Θ Empty)} {κ : Kont Θ Empty}, q₄.kont.map Kont.bare ≠ J' ++ κ :: (Kont.frame I :: q.kont).map Kont.bare := fun {J' κ} h => by
            rw [hk₄] at h; have := congrArg List.length h; simp only [List.length_map, List.length_append, List.length_cons] at this; omega
          cases hs with
          | selected _ hkk => exact absurd hkk short
          | leaves hs =>
            cases hs with
            | path hkk => exact absurd hkk short
            | @away N₁ J₁ v A a₁ t₁ hkk => exact (short (J' := N₁ ++ .closing (some w') v A a₁ t₁ :: J₁) (κ := .block T.ret none) (hkk.trans (by rw [List.append_assoc]; rfl))).elim
          | landed hc => exact hc
      obtain ⟨o', -, -, hq₅'⟩ := ending_step hst₄ (by rw [ha]; rfl) hq₄ hu₅ hcur₄ hk₄
      obtain ⟨q', hq', N', hN'⟩ : ∃ q', σ₅.Q a.ctx = some q' ∧ ∃ N, q'.kont = N ++ .frame I :: q.kont := by
        cases hr₅ with
        | nil => exact ⟨q₂, hq₂, N, hN⟩
        | cons => exact hopen _ (List.mem_append_right _ (.tail _ (.head _)))
      cases Option.some.inj (hq₅'.symm.trans hq')
      unfold Ctl.back at hN'
      split at hN' <;> dsimp only at hN'
      · have hl := congrArg List.length hN'
        simp only [List.length_cons, List.length_append] at hl
        have : N' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst this
        simp only [List.nil_append, List.cons.injEq, Kont.frame.injEq] at hN'
        exact absurd (congrArg Invocation.sent hN'.1) (by simp [I])
      · have hl := congrArg List.length hN'
        simp only [List.length_cons, List.length_append] at hl; omega
  have hr₀₂ := hr.append (.cons hstep hr₁)
  have hu₂ : q₂.phase.User := by obtain ⟨q', hq', hu', -⟩ := hsel.pos; cases Option.some.inj (hq₂.symm.trans hq'); exact hu'
  obtain ⟨e₀, e₁, σ₀, q₀, he, -, g₂, g₃, g₄, g₅, g₆⟩ := entry_starts hP hform hr₀₂ (hctx ▸ hq₂) hu₂
  have htr : ∀ l, trail a.ctx ((hist ++ (σ, a) :: h₁) ++ l) = trail a.ctx (e₁ ++ l) := fun l => by rw [he, List.append_assoc, trail_append, hctx, g₆, List.nil_append]
  obtain ⟨J, k₁, -, k₂, k₃, k₄⟩ := return_closed hloc hP.disjoint hc.formed hor g₂ g₃ (hctx ▸ g₄) g₅ hsel hq₂ hcur₂ hN hlev hr₂
  refine ⟨B, J, hsel, k₁, k₂, fun i hi => ?_, ?_⟩
  · have := k₃ i hi; unfold ClosingCursor at this ⊢; rw [htr]; exact this
  · rw [htr]; exact k₄

end Ern.ControlFlow
