import Ern.ControlFlow.Phases

/-!
# What a creation, a completion and an observation order (B7.26–29; S2 C28, C32, C33, C47)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.26–29, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C28, C32, C33, C46, C47. The graph is any one on the events of the history: nothing here depends on `rf` nor on `mo`.

* `event_context`: an event belongs to the context that acts, which is live, or is the first one of the created context;
* `transmitted`: the events of the creator up to the publication, its losses and constructions included, precede `spawn`, which synchronizes with `start`, which precedes each event of the created context. A later event of the creator is not published by this creation;
* `restituted`: each event of a context, its losses and the ends that its C7 causes included, precedes its `complete`, which synchronizes with each C8 that observes it, which precedes what the observer does then. The parenthood gives no edge.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ}

/-- The graph on the events of a history, for some `rf` and `mo` (B7.23–25; S2 C31): these relations are data. -/
abbrev Realization.graph (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) := (ρ.chronicle H).graph ρ.bytes rf mo

section
variable {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

theorem graph_ctx {e : (ρ.chronicle H).Ev} {x : Happening Θ} (hx : H e.1 = some x) (hk : e.2.1 < (ρ.events x).length) : (ρ.graph H rf mo).ctx e = (ρ.events x)[e.2.1].1 := by
  obtain ⟨x', hx', hk', he⟩ := Realization.event e
  cases hx.symm.trans hx'
  exact congrArg Event.ctx he

/-- **An event belongs to the context that acts, or is the first one of the created context** (S2 C28): the acting context is live in the state of its entry; the other one is born there. -/
theorem event_context (h : Unfolding H s) (e : (ρ.chronicle H).Ev) : (s e.1).S.Live ((ρ.graph H rf mo).ctx e) ∨
    (ρ.graph H rf mo).ctx e = (s e.1).S.C.length ∧ (ρ.graph H rf mo).sync? e = some (.start (s e.1).S.C.length) ∧ ∃ c ps sh vs o, H e.1 = some (.done c (.launch ps sh vs) o (s e.1) (s (e.1 + 1))) := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  have hctx := graph_ctx (rf := rf) (mo := mo) hx hk
  have hrole : (ρ.graph H rf mo).sync? e = _ := Realization.event_role e x hx hk
  cases x with
  | initial ws st =>
    obtain ⟨-, -, -, ⟨statics, hS⟩, -⟩ := h.initial _ _ _ hx
    refine .inl ?_
    obtain ⟨m, -, e'⟩ := List.mem_map.1 (show _ ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from List.getElem_mem hk)
    rw [hctx, ← e', hS]; exact show (SC.ofS3 (S3.init statics)).Live 0 by simp [SC.Live, SC.ofS3, OptP]
  | tried c d v st =>
    obtain ⟨rfl, -, hl⟩ := h.tried _ _ _ _ _ hx
    refine .inl ?_
    obtain ⟨m, -, e'⟩ := List.mem_map.1 (show _ ∈ (ρ.tests (s e.1) d v).map (c, ·) from List.getElem_mem hk)
    rw [hctx, ← e']; exact hl
  | begun c d o st st' n =>
    obtain ⟨rfl, -, hl, -⟩ := h.begun _ _ _ _ _ _ _ hx
    refine .inl ?_
    obtain ⟨m, -, e'⟩ := List.mem_map.1 (show _ ∈ ((ρ.beat c (s e.1) st' d o).before.take n).map (c, ·) from List.getElem_mem hk)
    rw [hctx, ← e']; exact hl
  | done c d o st st' =>
    obtain ⟨e₁, e₂, hlv, w, hs⟩ := h.done _ _ _ _ _ _ hx
    subst e₁; subst e₂
    have hm : (ρ.events (.done c d o (s e.1) (s (e.1 + 1))))[e.2.1] ∈ (ρ.beat c (s e.1) (s (e.1 + 1)) d o).all.map (c, ·) ++ (d.fresh (s e.1).S).toList.map fun n => (n, Trait.role (.start n)) := List.getElem_mem hk
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨m, -, e'⟩ := List.mem_map.1 hm
      refine .inl ?_
      rw [hctx, ← e']; exact hlv
    · obtain ⟨n, hn, e'⟩ := List.mem_map.1 hm
      have hn : d.fresh (s e.1).S = some n := by simpa using hn
      cases d with
      | launch ps sh vs => cases hn; exact .inr ⟨by rw [hctx, ← e'], by rw [hrole, ← e']; rfl, c, ps, sh, vs, o, hx⟩
      | _ => cases hn

/-- The event at the position `k` of an entry. -/
def produced {i : Nat} {x : Happening Θ} (hx : H i = some x) (k : Nat) (hk : k < (ρ.events x).length) : (ρ.chronicle H).Ev := ⟨i, ⟨k, by simpa [Realization.chronicle, hx] using hk⟩⟩

theorem produced_ctx {i : Nat} {x : Happening Θ} (hx : H i = some x) {k : Nat} (hk : k < (ρ.events x).length) : (ρ.graph H rf mo).ctx (produced hx k hk) = (ρ.events x)[k].1 := graph_ctx (e := produced hx k hk) hx hk

theorem produced_role {i : Nat} {x : Happening Θ} (hx : H i = some x) {k : Nat} (hk : k < (ρ.events x).length) : (ρ.graph H rf mo).sync? (produced hx k hk) = ((ρ.events x)[k].2).role? := Realization.event_role (produced hx k hk) x hx hk

theorem ev_ext {T : Chronicle Nat Nat Nat} {a b : T.Ev} (h₁ : a.1 = b.1) (h₂ : a.2.1 = b.2.1) : a = b := by
  obtain ⟨i, ⟨k, hk⟩⟩ := a
  obtain ⟨j, ⟨l, hl⟩⟩ := b
  cases h₁; cases h₂; rfl

/-- A context has an event in the entries after its creation only, but for its first event (S2 C28; B7.23–29). -/
theorem before_start (h : Unfolding H s) {i c n : Nat} {ps : List Nat} {sh : UnitShape} {vs : List (Nat × Nat × Nat)} {o : Obs} (hi : H i = some (.done c (.launch ps sh vs) o (s i) (s (i + 1)))) (hn : n = (s i).S.C.length) {e : (ρ.chronicle H).Ev}
    (he : (ρ.graph H rf mo).ctx e = n) : i < e.1 ∨ i = e.1 ∧ (ρ.graph H rf mo).sync? e = some (.start n) := by
  obtain ⟨-, -, hlv, w, hs⟩ := h.done _ _ _ _ _ _ hi
  have hgrow : (s (i + 1)).S.C.length = n + 1 := by rw [succ_created hs, hn]; rfl
  rcases event_context h e with hl | ⟨h₁, h₂, c', ps', sh', vs', o', he'⟩
  · rw [he] at hl
    have hlt := lifeOf_ne_none.1 (show lifeOf (s e.1).S n ≠ none by rw [live_iff_life.1 hl]; nofun)
    refine .inl (Nat.lt_of_not_le fun hle => ?_)
    have := (h.lives hle).1
    omega
  · rw [he] at h₁
    obtain ⟨-, -, -, w', hs'⟩ := h.done _ _ _ _ _ _ he'
    rcases Nat.lt_trichotomy i e.1 with hlt | heq | hgt
    · exact .inl hlt
    · exact .inr ⟨heq, by rw [h₂, ← h₁]⟩
    · have h₃ := (h.lives (show e.1 + 1 ≤ i from hgt)).1
      have h₄ : (s (e.1 + 1)).S.C.length = (s e.1).S.C.length + 1 := succ_created hs'
      omega

/-- **What a creation publishes** (B7.26, first row; B7.5; S2 C32.2, C47): its publication `p` is an event of the creator and `q` is the first one of the created context, with an edge between them; every event of the creator in the earlier entries, and in this one, precedes `p`: the accesses, the losses, the births and the constructions; `q` precedes every other event of the created context. -/
theorem transmitted (h : Unfolding H s) {i c n : Nat} {ps : List Nat} {sh : UnitShape} {vs : List (Nat × Nat × Nat)} {o : Obs} (hi : H i = some (.done c (.launch ps sh vs) o (s i) (s (i + 1)))) (hn : n = (s i).S.C.length) :
    ∃ p q : (ρ.chronicle H).Ev, p.1 = i ∧ q.1 = i ∧ (ρ.graph H rf mo).ctx p = c ∧ (ρ.graph H rf mo).ctx q = n ∧ (ρ.graph H rf mo).sync? p = some (.spawn n) ∧ (ρ.graph H rf mo).sync? q = some (.start n) ∧ (ρ.graph H rf mo).SW p q ∧
      (∀ a, (ρ.graph H rf mo).ctx a = c → a.1 ≤ i → a = p ∨ (ρ.graph H rf mo).po a p) ∧ ∀ b, (ρ.graph H rf mo).ctx b = n → b = q ∨ (ρ.graph H rf mo).po q b := by
  obtain ⟨-, -, hlv, w, hs⟩ := h.done _ _ _ _ _ _ hi
  have hcn : c ≠ n := fun e => by
    have := lifeOf_ne_none.1 (show lifeOf (s i).S c ≠ none by rw [live_iff_life.1 hlv]; nofun)
    omega
  -- the events of the entry
  obtain ⟨L, hL⟩ : ∃ L : List Trait, ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1))) = L.map (c, ·) ++ [(c, .role (.spawn n)), (n, .role (.start n))] :=
    ⟨opens (s i) (s (i + 1)) ++ (vs.flatMap fun v => copies (s (i + 1)).S.P ((Demand.launch ps sh vs : Demand Θ).conveyed (s i) o) v.2.1 ((s i).S.P.length + v.2.2)) ++ [.loss], by
      rw [hn]
      show ((_ ++ _ : List Trait) ++ [Trait.role (.spawn (s i).S.C.length)]).map (c, ·) ++ [((s i).S.C.length, Trait.role (.start (s i).S.C.length))] = _
      rw [List.map_append, List.append_assoc]; rfl⟩
  have hlen : (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1)))).length = L.length + 2 := by rw [hL]; simp
  have hp : L.length < (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1)))).length := by omega
  have hq : L.length + 1 < (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1)))).length := by omega
  have gp : (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1))))[L.length] = (c, .role (.spawn n)) := by simp only [hL]; simp
  have gq : (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1))))[L.length + 1] = (n, .role (.start n)) := by simp only [hL]; simp
  have low : ∀ k (hk : k < (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1)))).length), k ≤ L.length → ((ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1))))[k]).1 = c := fun k hk hle => by
    rcases Nat.lt_or_eq_of_le hle with hlt | rfl
    · simp only [hL]; rw [List.getElem_append_left (by rw [List.length_map]; exact hlt)]; simp
    · rw [gp]
  have hrp : (ρ.graph H rf mo).sync? (produced hi L.length hp) = some (.spawn n) := by rw [produced_role, gp]; rfl
  have hrq : (ρ.graph H rf mo).sync? (produced hi (L.length + 1) hq) = some (.start n) := by rw [produced_role, gq]; rfl
  have hcp : (ρ.graph H rf mo).ctx (produced hi L.length hp) = c := by rw [produced_ctx, gp]
  have hcq : (ρ.graph H rf mo).ctx (produced hi (L.length + 1) hq) = n := by rw [produced_ctx, gq]
  have pos : ∀ (a : (ρ.chronicle H).Ev), a.1 = i → ∃ hk : a.2.1 < (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1)))).length, (ρ.graph H rf mo).ctx a = ((ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1))))[a.2.1]).1 := by
    rintro ⟨j, k⟩ rfl
    obtain ⟨x, hx, hk, -⟩ := Realization.event (⟨j, k⟩ : (ρ.chronicle H).Ev)
    cases hi.symm.trans hx
    exact ⟨hk, graph_ctx hi hk⟩
  refine ⟨produced hi L.length hp, produced hi (L.length + 1) hq, rfl, rfl, hcp, hcq, hrp, hrq, .inr (.inl ⟨n, hrp, hrq⟩), fun a ha hle => ?_, fun b hb => ?_⟩
  · rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · exact .inr ⟨ha.trans hcp.symm, .inl hlt⟩
    · obtain ⟨hk, hc⟩ := pos a heq
      have hne : a.2.1 ≠ L.length + 1 := fun e => by
        rw [ha] at hc
        have : (ρ.events (.done c (.launch ps sh vs) o (s i) (s (i + 1))))[a.2.1] = (n, .role (.start n)) := by simp only [e, gq]
        rw [this] at hc; exact hcn hc
      rcases Nat.lt_or_ge a.2.1 L.length with hlt | hge
      · exact .inr ⟨ha.trans hcp.symm, .inr ⟨heq, hlt⟩⟩
      · exact .inl (ev_ext heq (show a.2.1 = L.length by omega))
  · rcases before_start h hi hn hb with hlt | ⟨heq, -⟩
    · exact .inr ⟨hcq.trans hb.symm, .inl hlt⟩
    · obtain ⟨hk, hc⟩ := pos b heq.symm
      refine .inl (ev_ext heq.symm (show b.2.1 = L.length + 1 from ?_))
      refine Classical.byContradiction fun hne => ?_
      rw [hb, low b.2.1 hk (by omega)] at hc
      exact hcn hc.symm

/-- **What a completion closes** (B7.27, second row; B7.11; S2 C28): `p` is the completion of the context `n`, and every other event of `n`, whatever it is, precedes it: its accesses, its losses, the ends that its C7 causes, and its attempts. -/
theorem completed_last (h : Unfolding H s) {t n : Nat} {o : Obs} (ht : H t = some (.done n .finish o (s t) (s (t + 1)))) :
    ∃ p : (ρ.chronicle H).Ev, p.1 = t ∧ (ρ.graph H rf mo).ctx p = n ∧ (ρ.graph H rf mo).sync? p = some (.complete n) ∧ ∀ a, (ρ.graph H rf mo).ctx a = n → a = p ∨ (ρ.graph H rf mo).po a p := by
  obtain ⟨-, -, hlv, w, hs⟩ := h.done _ _ _ _ _ _ ht
  have hdone : lifeOf (s (t + 1)).S n = some .done := (finish_effect (h.kernels t) hs).2.2.1
  obtain ⟨L, hL⟩ : ∃ L : List Trait, ρ.events (.done n .finish o (s t) (s (t + 1))) = L.map (n, ·) ++ [(n, .role (.complete n))] :=
    ⟨shuts (s t) (s (t + 1)) ++ [.loss], by
      show (shuts (s t) (s (t + 1)) ++ [Trait.loss, Trait.role (.complete n)]).map (n, ·) ++ [] = _
      simp⟩
  have hlen : (ρ.events (.done n .finish o (s t) (s (t + 1)))).length = L.length + 1 := by rw [hL]; simp
  have hp : L.length < (ρ.events (.done n .finish o (s t) (s (t + 1)))).length := by omega
  have gp : (ρ.events (.done n .finish o (s t) (s (t + 1))))[L.length] = (n, .role (.complete n)) := by simp only [hL]; simp
  have hrp : (ρ.graph H rf mo).sync? (produced ht L.length hp) = some (.complete n) := by rw [produced_role, gp]; rfl
  have hcp : (ρ.graph H rf mo).ctx (produced ht L.length hp) = n := by rw [produced_ctx, gp]
  refine ⟨produced ht L.length hp, rfl, hcp, hrp, fun a ha => ?_⟩
  -- a context that has ended has no later event
  have hle : a.1 ≤ t := Nat.le_of_not_lt fun hgt => by
    have hd := (h.lives (show t + 1 ≤ a.1 from hgt)).2 n hdone
    rcases event_context h a with hl | ⟨h₁, -⟩
    · rw [ha] at hl; exact not_live_of_done hd hl
    · rw [ha] at h₁
      have := lifeOf_ne_none.1 (show lifeOf (s a.1).S n ≠ none by rw [hd]; nofun)
      omega
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact .inr ⟨ha.trans hcp.symm, .inl hlt⟩
  · have hk : a.2.1 < (ρ.events (.done n .finish o (s t) (s (t + 1)))).length := by
      obtain ⟨x, hx, hk, -⟩ := Realization.event a
      cases ht.symm.trans (heq ▸ hx); exact hk
    rcases Nat.lt_or_ge a.2.1 L.length with hlt | hge
    · exact .inr ⟨ha.trans hcp.symm, .inr ⟨heq, hlt⟩⟩
    · exact .inl (ev_ext heq (show a.2.1 = L.length by omega))

/-- **What an observed completion restitutes** (B7.27, second row; S2 C32.3, C47): `p` is the completion of the context `n` and `r` its observation by `c`, with an edge between them; every event of `n`, whatever it is, precedes `p`; `r` precedes every later event of `c`. -/
theorem restituted (h : Unfolding H s) {t q c n : Nat} {o o' : Obs} (ht : H t = some (.done n .finish o (s t) (s (t + 1)))) (hq : H q = some (.done c (.join n) o' (s q) (s (q + 1)))) :
    ∃ p r : (ρ.chronicle H).Ev, p.1 = t ∧ r.1 = q ∧ (ρ.graph H rf mo).ctx p = n ∧ (ρ.graph H rf mo).ctx r = c ∧ (ρ.graph H rf mo).sync? p = some (.complete n) ∧ (ρ.graph H rf mo).sync? r = some (.join n) ∧ (ρ.graph H rf mo).SW p r ∧
      (∀ a, (ρ.graph H rf mo).ctx a = n → a = p ∨ (ρ.graph H rf mo).po a p) ∧ ∀ b, (ρ.graph H rf mo).ctx b = c → q < b.1 → (ρ.graph H rf mo).po r b := by
  obtain ⟨p, hp, hcp, hrp, hlast⟩ := completed_last (ρ := ρ) (rf := rf) (mo := mo) h ht
  have hr₀ : 0 < (ρ.events (.done c (.join n) o' (s q) (s (q + 1)))).length := Nat.zero_lt_one
  have hrr : (ρ.graph H rf mo).sync? (produced hq 0 hr₀) = some (.join n) := by rw [produced_role]; rfl
  have hcr : (ρ.graph H rf mo).ctx (produced hq 0 hr₀) = c := by rw [produced_ctx]; rfl
  exact ⟨p, produced hq 0 hr₀, hp, rfl, hcp, hcr, hrp, hrr, .inr (.inr ⟨n, hrp, hrr⟩), hlast, fun b hb hlt => ⟨hcr.trans hb.symm, .inl hlt⟩⟩

end

end Ern.ControlFlow
