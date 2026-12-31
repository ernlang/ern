import Ern.ControlFlow.Assured
import Ern.Corpus.ControlFlowSalvaged

/-!
# Control flow corpus: two sections of a lock, and a modification order against the history (test module)

B7.21; B7.28; P37; S2 C31–C34, C46, C48, C49. Two contexts that are created before the sections, and observed after both, have no other synchronization. The history is an acquisition and a release of the first one, then those of the second one, with a write of the protected leaf in each section.

* `Turned`: the same events, with `mo` and `rf` on the controller in the order of the sections turned around: the second section acquires the lock from its registration, and the first one from the release of the second one;
* `turned_consistent`: this graph has the seven clauses of C34 and a finite causal past, and the correspondence K1 to K4 of the events and the steps; `turned_against`: in it the write of the second section comes before that of the first one, so the pair is no race; and the loss of the grant of the first section does not come before the write of the second one: C46 fails in the order of the history;
* `turned_nonlinear`: this `mo` does not follow the protocol (`Linear`): it is not one of the graphs of this program;
* `sections_conform`: the graph that follows the history has all the conditions.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Linearized

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Scripted

/-- The two contexts end, and the initial one observes both. -/
def closing : List Act₂ := [(1, .release 3, .none), (1, .finish, .none), (2, .release 4, .none), (2, .finish, .none), (0, .join 1, .none), (0, .join 2, .none)]

/-! ## An order that another chronicle gives -/

section
variable {U V S : Type} {T T' : Chronicle U V S}

/-- **The order of another chronicle on the same events** (S2 C28, C31–C34), where the events of each context keep their order. -/
theorem carried {uRange : U → Range} (θ : T'.Ev → T.Ev) (θ' : T.Ev → T'.Ev) (h₁ : ∀ a, θ (θ' a) = a) (h₂ : ∀ a, θ' (θ a) = a) (hc : ∀ a, ((T a.1)[a.2.1]).attrs = ((T' (θ' a).1)[(θ' a).2.1]).attrs)
    (own : ∀ a b, (T.bare uRange).po a b → T'.Before (θ' a) (θ' b)) (hS : T'.Sound uRange) : T.Ranking uRange fun a b => T'.Before (θ' a) (θ' b) := by
  have hsync : ∀ a, (T.bare uRange).sync? a = (T'.bare uRange).sync? (θ' a) := fun a => by
    unfold Graph.sync?; rw [show ((T.bare uRange).ev a).attrs = ((T'.bare uRange).ev (θ' a)).attrs from hc a]
  have hacc : ∀ a, (T.bare uRange).acc? a = (T'.bare uRange).acc? (θ' a) := fun a => by
    unfold Graph.acc?; rw [show ((T.bare uRange).ev a).attrs = ((T'.bare uRange).ev (θ' a)).attrs from hc a]
  have hunit : ∀ a, (T.bare uRange).unitOf a = (T'.bare uRange).unitOf (θ' a) := fun a => by unfold Graph.unitOf; rw [hacc]
  have hkind : ∀ a, (T.bare uRange).kind? a = (T'.bare uRange).kind? (θ' a) := fun a => by unfold Graph.kind?; rw [hacc]
  have hmod : ∀ a u, (T.bare uRange).ModOn a u ↔ (T'.bare uRange).ModOn (θ' a) u := fun a u => by unfold Graph.ModOn Graph.Writes; rw [hunit, hkind]
  have hread : ∀ a u, (T.bare uRange).ReadOn a u ↔ (T'.bare uRange).ReadOn (θ' a) u := fun a u => by unfold Graph.ReadOn Graph.Reads; rw [hunit, hkind]
  refine ⟨fun _ => Chronicle.Before.irrefl, fun _ _ _ h h' => h.trans h', fun a b hne => Chronicle.Before.total fun e => hne (by rw [← h₁ a, e, h₁]), own, fun e => ?_, fun a b c ha hb => ?_, fun a b c ha hb => ?_, fun r u hr => ?_⟩
  · obtain ⟨L, hL⟩ := hS.ranking.past (θ' e)
    exact ⟨L.map θ, fun d hd => List.mem_map.2 ⟨_, hL _ hd, h₁ d⟩⟩
  · exact hS.spawned _ _ c (by rw [← hsync]; exact ha) (by rw [← hsync]; exact hb)
  · exact hS.completed _ _ c (by rw [← hsync]; exact ha) (by rw [← hsync]; exact hb)
  · obtain ⟨w, g₁, g₂, g₃, v, g₄, g₅⟩ := hS.sourced _ u ((hread r u).1 hr)
    refine ⟨θ w, by rw [h₂]; exact g₁, (hmod _ u).2 (by rw [h₂]; exact g₂), fun x hx hx' hm => g₃ (θ' x) (by rw [h₂] at hx; exact hx) hx' ((hmod x u).1 hm), v, ?_, ?_⟩
    · unfold Graph.valW; rw [hacc, h₂]; exact g₄
    · unfold Graph.valR; rw [hacc]; exact g₅

end

/-! ## Two sections -/

/-- A in its section, then B in its own. -/
def forth : List Act₂ := sharing ++ [(1, .mutex (.unlock (3, 0) (5, 3)), .none), (2, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (2, .write 6 3 [8], .none), (2, .mutex (.unlock (4, 0) (6, 3)), .none)] ++ closing

/-- B in its section, then A in its own. -/
def back : List Act₂ := building ++ [(0, .derive 0 0 .observe, .none), (0, .derive 0 0 .observe, .none), (0, .launch [3] [] [], .none), (0, .launch [4] [] [], .none), (2, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (2, .write 5 3 [8], .none), (2, .mutex (.unlock (4, 0) (5, 3)), .none),
  (1, .mutex (.acquire (3, 0) [Scripts.cell]), .none), (1, .write 6 3 [7], .none), (1, .mutex (.unlock (3, 0) (6, 3)), .none)] ++ closing

theorem sections_conform : Orders (reference Θm) forth (fun st => st.S.C.length = 3) ∧ Orders (reference Θm) back (fun st => st.S.C.length = 3) := ⟨orders (by decide +kernel), orders (by decide +kernel)⟩

/-- The events of each entry of a script. -/
def evs (l : List Act₂) (i : Nat) : List (Nat × Trait) := (historyAt l (origin [] blank) i).elim [] (reference Θm).events

/-- The section of the context `c`, which writes `v`. -/
def section_ (c v : Nat) : List (List (Nat × Trait)) := [[(c, .update 2 .acquire 0 1), (c, .marker)], [(c, .write 3 v)], [(c, .loss), (c, .store 2 .release 0)]]

/-- The table of these events, the two sections being given. -/
def table (x y : List (List (Nat × Trait))) : List (List (Nat × Trait)) := [[(0, .begins 1), (0, .begins 2), (0, .loss)], [(0, .write 1 0), (0, .write 2 0)], [(0, .begins 3), (0, .loss)], [(0, .write 3 5)], [(0, .loss)], [(0, .write 1 52), (0, .loss)], [(0, .write 2 0), (0, .loss)], [(0, .loss)], [(0, .loss)], [(0, .loss), (0, .role (.spawn 1)), (1, .role (.start 1))],
  [(0, .loss), (0, .role (.spawn 2)), (2, .role (.start 2))]] ++ x ++ y ++ [[(1, .loss)], [(1, .loss), (1, .role (.complete 1))], [(2, .loss)], [(2, .loss), (2, .role (.complete 2))], [(0, .role (.join 1))], [(0, .role (.join 2))]]

theorem forth_table : (List.range 23).map (evs forth) = table (section_ 1 7) (section_ 2 8) := by decide +kernel

theorem back_table : (List.range 23).map (evs back) = table (section_ 2 8) (section_ 1 7) := by decide +kernel

/-- The place of an entry of `forth` in `back`: the two sections are turned around. -/
def turn (i : Nat) : Nat := if 11 ≤ i ∧ i < 14 then i + 3 else if 14 ≤ i ∧ i < 17 then i - 3 else i

theorem turn_turn (i : Nat) : turn (turn i) = i := by unfold turn; split <;> split <;> (try split) <;> omega

theorem evs_late {l : List Act₂} {i : Nat} (h : l.length ≤ i) : evs l i = [] := by unfold evs historyAt; rw [List.getElem?_eq_none h]; rfl

theorem evs_table {l : List Act₂} {t : List (List (Nat × Trait))} (h : (List.range 23).map (evs l) = t) {i : Nat} (hi : i < 23) : t[i]? = some (evs l i) := by
  rw [← h, List.getElem?_map, List.getElem?_range hi]; rfl

/-- The entries have the same events in the two scripts, at their places. -/
theorem evs_turn (i : Nat) : evs back (turn i) = evs forth i := by
  by_cases hi : i < 23
  · have hi' : turn i < 23 := by unfold turn; split <;> (try split) <;> omega
    have h : ∀ i < 23, (table (section_ 2 8) (section_ 1 7))[turn i]? = (table (section_ 1 7) (section_ 2 8))[i]? := by decide
    exact Option.some.inj ((evs_table back_table hi').symm.trans ((h i hi).trans (evs_table forth_table hi)))
  · have e : turn i = i := by unfold turn; split <;> (try split) <;> omega
    rw [e, evs_late (l := back) (Nat.le_of_not_lt hi), evs_late (l := forth) (Nat.le_of_not_lt hi)]

/-- The chronicle of a script. -/
abbrev told (l : List Act₂) : Chronicle Nat Nat Nat := (reference Θm).chronicle (historyAt l (origin [] blank))

theorem told_length (l : List Act₂) (i : Nat) : (told l i).length = (evs l i).length := List.length_mapIdx

theorem told_get (l : List Act₂) (a : (told l).Ev) : ((told l a.1)[a.2.1]).ctx = ((evs l a.1)[a.2.1]'(told_length l a.1 ▸ a.2.2)).1 ∧ ((told l a.1)[a.2.1]).attrs = (reference Θm).mark ((evs l a.1)[a.2.1]'(told_length l a.1 ▸ a.2.2)).2 := by
  have : (told l a.1)[a.2.1] = _ := List.getElem_mapIdx
  rw [this]; exact ⟨rfl, rfl⟩

attribute [local irreducible] evs historyAt

/-- An event of a script, at its place in the other one. -/
def moved {l l' : List Act₂} (h : ∀ i, evs l' (turn i) = evs l i) (a : (told l).Ev) : (told l').Ev := ⟨turn a.1, ⟨a.2.1, Nat.lt_of_lt_of_eq a.2.2 (by rw [told_length, told_length]; exact congrArg List.length (h a.1).symm)⟩⟩

theorem moved_before {l l' : List Act₂} (h : ∀ i, evs l' (turn i) = evs l i) {a b : (told l).Ev} : (told l').Before (moved h a) (moved h b) ↔ turn a.1 < turn b.1 ∨ turn a.1 = turn b.1 ∧ a.2.1 < b.2.1 := Iff.rfl

theorem evs_back (i : Nat) : evs forth (turn i) = evs back i := by rw [← evs_turn, turn_turn]

theorem moved_moved {l l' : List Act₂} (h : ∀ i, evs l' (turn i) = evs l i) (h' : ∀ i, evs l (turn i) = evs l' i) (a : (told l).Ev) : moved h' (moved h a) = a := by
  obtain ⟨i, k⟩ := a
  have : ∀ {j : Nat} (e : j = i) (hk : k.1 < (told l j).length), (⟨j, ⟨k.1, hk⟩⟩ : (told l).Ev) = ⟨i, k⟩ := fun e hk => by subst e; rfl
  exact this (turn_turn i) _

/-- The contexts of the events of each entry. -/
theorem actors : (table (section_ 1 7) (section_ 2 8)).map (·.map (·.1)) = [[0, 0, 0], [0, 0], [0, 0], [0], [0], [0, 0], [0, 0], [0], [0], [0, 0, 1], [0, 0, 2], [1, 1], [1], [1, 1], [2, 2], [2], [2, 2], [1], [1, 1], [2], [2, 2], [0], [0]] := by decide

theorem turn_own (i j : Nat) (hi : i < 23) (hj : j < 23) (hij : i < j) (h : turn j ≤ turn i) {e e' : Nat × Trait} (he : e ∈ evs forth i) (he' : e' ∈ evs forth j) : e.1 ≠ e'.1 := fun hee => by
  have key : ∀ i < 23, ∀ j < 23, i < j → turn j ≤ turn i → (11 ≤ i ∧ i < 14) ∧ 14 ≤ j ∧ j < 17 := fun i _ j _ h₁ h₂ => by unfold turn at h₂; split at h₂ <;> split at h₂ <;> (try split at h₂) <;> (try split at h₂) <;> omega
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := key i hi j hj hij h
  have at_ : ∀ {i : Nat} {c : List Nat}, i < 23 → ((table (section_ 1 7) (section_ 2 8)).map (·.map (·.1)))[i]? = some c → (evs forth i).map (·.1) = c := fun hi h => by
    rw [List.getElem?_map, evs_table forth_table hi] at h; exact Option.some.inj h
  have m₁ : ∀ {i : Nat} {c : List Nat} {e : Nat × Trait}, i < 23 → ((table (section_ 1 7) (section_ 2 8)).map (·.map (·.1)))[i]? = some c → e ∈ evs forth i → e.1 ∈ c := fun hi h he => at_ hi h ▸ List.mem_map_of_mem he
  rw [actors] at m₁
  have g₁ : e.1 = 1 := by
    obtain rfl | rfl | rfl : i = 11 ∨ i = 12 ∨ i = 13 := by omega
    all_goals have := m₁ (by omega) rfl he; simpa using this
  have g₂ : e'.1 = 2 := by
    obtain rfl | rfl | rfl : j = 14 ∨ j = 15 ∨ j = 16 := by omega
    all_goals have := m₁ (by omega) rfl he'; simpa using this
  omega

theorem forth_length : forth.length = 23 := by decide

theorem told_lt (a : (told forth).Ev) : a.1 < 23 := Nat.lt_of_not_le fun h => by
  have h₁ : (told forth a.1).length = 0 := by rw [told_length, evs_late (by rw [forth_length]; exact h)]; rfl
  exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq a.2.2 h₁)

/-- The context of an event of a script. -/
theorem told_ctx {l : List Act₂} {a : (told l).Ev} {c : Nat} (h : ((told l a.1)[a.2.1]).ctx = c) : ∃ e ∈ evs l a.1, e.1 = c := ⟨_, List.getElem_mem _, (told_get l a).1.symm.trans h⟩

/-- The events of each context keep their order. -/
theorem moved_own (a b : (told forth).Ev) (h : ((told forth).bare (reference Θm).bytes).po a b) : (told back).Before (moved evs_turn a) (moved evs_turn b) := by
  obtain ⟨hc, hb⟩ := h
  rcases hb with hb | ⟨hb, hp⟩
  · refine (moved_before evs_turn).2 (.inl (Nat.lt_of_not_le fun hn => ?_))
    obtain ⟨e, he, h₁⟩ := told_ctx hc
    obtain ⟨e', he', h₂⟩ := told_ctx (a := b) rfl
    exact turn_own a.1 b.1 (told_lt a) (told_lt b) hb hn he he' (h₁.trans h₂.symm)
  · exact (moved_before evs_turn).2 (.inr ⟨congrArg turn hb, hp⟩)

/-- What is computed on a script: each request can be made, and each atomic read has its source. -/
theorem told_sound {l : List Act₂} (h : pass l (origin [] blank) 0 [] (fun ys _ => decide (FedIn (reference Θm) (fun _ => none) ys)) = true) : Unfolding (historyAt l (origin [] blank)) (stateAt l (origin [] blank)) ∧ (told l).Sound (reference Θm).bytes := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  have hU := went_unfolding (Θ := Θm) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  exact ⟨hU, ((of_decide_eq_true h₂ : FedIn (reference Θm) _ _).sources pass_lists).sound hU⟩

theorem forth_sound : Unfolding (historyAt forth (origin [] blank)) (stateAt forth (origin [] blank)) ∧ (told forth).Sound (reference Θm).bytes := told_sound (by decide +kernel)

theorem back_sound : (told back).Sound (reference Θm).bytes := (told_sound (by decide +kernel)).2

theorem same_get {α : Type} {l l' : List α} (e : l' = l) {k : Nat} (h : k < l.length) (h' : k < l'.length) : l[k] = l'[k] := by subst e; rfl

theorem moved_attrs {l l' : List Act₂} (h : ∀ i, evs l' (turn i) = evs l i) (a : (told l).Ev) : ((told l a.1)[a.2.1]).attrs = ((told l' (moved h a).1)[(moved h a).2.1]).attrs :=
  (told_get l a).2.trans ((congrArg (fun e => (reference Θm).mark e.2) (same_get (h a.1) _ _)).trans (told_get l' (moved h a)).2.symm)

/-- The order of the turned sections, on the events of the history. -/
def turned {l l' : List Act₂} (h : ∀ i, evs l' (turn i) = evs l i) (a b : (told l).Ev) : Prop := (told l').Before (moved h a) (moved h b)

theorem turned_ranked {l l' : List Act₂} (h : ∀ i, evs l' (turn i) = evs l i) (h' : ∀ i, evs l (turn i) = evs l' i) (own : ∀ a b, ((told l).bare (reference Θm).bytes).po a b → (told l').Before (moved h a) (moved h b)) (hS : (told l').Sound (reference Θm).bytes) : (told l).Ranking (reference Θm).bytes (turned h) :=
  carried (moved h') (moved h) (moved_moved h h') (moved_moved h' h) (moved_attrs h) own hS

theorem turned_ranking : (told forth).Ranking (reference Θm).bytes (turned evs_turn) := turned_ranked evs_turn evs_back moved_own back_sound

/-- **The graph of the turned sections**: the events of the history, with `mo` and `rf` in the order of the other one. -/
def Turned : Graph (told forth).Ev Nat Nat Nat Nat := (told forth).ranked (reference Θm).bytes (turned evs_turn)

/-- **It satisfies the seven clauses of C34 and has a finite causal past, and the events correspond to the steps** (S2 C34; K1 to K4: C26–C29, C32, C47). -/
theorem turned_consistent : (Turned.EventConsistent ∧ Turned.FiniteCausalPast) ∧ ∃ K, Depicts (reference Θm) (historyAt forth (origin [] blank)) 23 K ∧ Corresponds Turned (publicState (historyAt forth (origin [] blank)) (stateAt forth (origin [] blank)) 23) ((publics (historyAt forth (origin [] blank)) 23).map (·.2)) K := by
  refine ⟨Chronicle.ranked_consistent turned_ranking, ?_⟩
  obtain ⟨K, hK⟩ := depicted forth_sound.1 (reference Θm) 23
  exact ⟨K, hK, corresponds forth_sound.1 (fun i hi => by unfold historyAt; rw [List.getElem?_eq_none (by rw [forth_length]; exact hi)]; rfl) hK _ _⟩

/-- The event at the position `k` of the entry `i`. -/
def Shows (a : (told forth).Ev) (i k c : Nat) (m : Trait) : Prop := a.1 = i ∧ a.2.1 = k ∧ Turned.ctx a = c ∧ (Turned.ev a).attrs = (reference Θm).mark m

theorem shown {i k c : Nat} {m : Trait} (h : ∃ hk : k < (evs forth i).length, (evs forth i)[k] = (c, m)) : ∃ a, Shows a i k c m := by
  obtain ⟨hk, h⟩ := h
  refine ⟨⟨i, ⟨k, by rw [told_length]; exact hk⟩⟩, rfl, rfl, ?_, ?_⟩
  · exact ((told_get forth _).1.trans (congrArg Prod.fst h))
  · exact ((told_get forth _).2.trans (congrArg (fun e => (reference Θm).mark e.2) h))

theorem entry {i : Nat} {L : List (Nat × Trait)} (hi : i < 23) (h : (table (section_ 1 7) (section_ 2 8))[i]? = some L) : evs forth i = L := Option.some.inj ((evs_table forth_table hi).symm.trans h)

theorem shown_at {i k c : Nat} {m : Trait} {L : List (Nat × Trait)} (hi : i < 23) (h : (table (section_ 1 7) (section_ 2 8))[i]? = some L) (hk : L[k]? = some (c, m)) : ∃ a, Shows a i k c m := shown (by rw [entry hi h]; exact List.getElem?_eq_some_iff.1 hk)

section
variable {a b : (told forth).Ev} {i j k n c d : Nat} {m m' : Trait}

theorem on_unit {E : Type} {G : Graph E Nat Nat Nat Nat} {e : E} {u : Nat} {o : MemOrder} {x : UKind Nat} (h : G.acc? e = some (.atomic u o x)) : (x.kind.Writes → G.ModOn e u) ∧ (x.kind.Reads → G.ReadOn e u) := by
  have h₁ : G.unitOf e = some u := by unfold Graph.unitOf; rw [h]
  have h₂ : G.kind? e = some x.kind := by unfold Graph.kind?; rw [h]
  exact ⟨fun hw => ⟨h₁, _, h₂, hw⟩, fun hr => ⟨h₁, _, h₂, hr⟩⟩

theorem Shows.acc (h : Shows a i k c m) : Turned.acc? a = accOf ((reference Θm).mark m) := by
  unfold Graph.acc?; rw [h.2.2.2]; cases (reference Θm).mark m <;> rfl

theorem Shows.bare (h : Shows a i k c m) : ((told forth).bare (reference Θm).bytes).acc? a = accOf ((reference Θm).mark m) := h.acc

theorem Shows.turned (h : Shows a i k c m) (h' : Shows b j n d m') : turned evs_turn a b ↔ turn i < turn j ∨ turn i = turn j ∧ k < n := by
  obtain ⟨rfl, rfl, -⟩ := h
  obtain ⟨rfl, rfl, -⟩ := h'
  exact moved_before evs_turn

theorem Shows.po (h : Shows a i k c m) (h' : Shows b j n c m') (hlt : i < j ∨ i = j ∧ k < n) : Turned.po a b := by
  obtain ⟨rfl, rfl, hc, -⟩ := h
  obtain ⟨rfl, rfl, hc', -⟩ := h'
  exact ⟨hc.trans hc'.symm, hlt⟩

/-- `hb` follows the order of the turned sections. -/
theorem turned_forward (h : Turned.HB a b) : Linearized.turned evs_turn a b := Chronicle.trans_ranked turned_ranking.trans (fun h => Chronicle.ranked_forward turned_ranking (.inl (h.elim .inl fun h => .inr (.inl h)))) h

end

/-- **Against the history** (B7.21; B7.28; S2 C33, C46, C48, C49): the write of B, which comes later, precedes that of A for `hb`, through the release of B that the acquisition of A reads. The two writes are no race; and neither the write of A nor the loss of its grant comes before the write of B: the condition of C46 does not hold in the order of the history. -/
theorem turned_against : ∃ a b l, Shows a 12 0 1 (.write 3 7) ∧ Shows b 15 0 2 (.write 3 8) ∧ Shows l 13 0 1 .loss ∧ Turned.HB b a ∧ ¬ Turned.Race a b ∧ ¬ Turned.HB a b ∧ ¬ Turned.HB l b := by
  obtain ⟨a, ha⟩ := shown_at (i := 12) (k := 0) (by decide) rfl rfl
  obtain ⟨b, hb⟩ := shown_at (i := 15) (k := 0) (by decide) rfl rfl
  obtain ⟨l, hl⟩ := shown_at (i := 13) (k := 0) (by decide) rfl rfl
  obtain ⟨r, hr⟩ := shown_at (i := 16) (k := 1) (by decide) rfl rfl
  obtain ⟨q, hq⟩ := shown_at (i := 11) (k := 0) (by decide) rfl rfl
  have hba : Turned.HB b a := by
    refine .tail (.tail (.single (.inl (hb.po hr (.inl (by decide))))) (.inr (.inl ⟨2, r, ⟨_, _, hr.acc, trivial, .inl rfl⟩, ⟨_, _, hq.acc, trivial, .inl rfl⟩, .inl rfl, ?_⟩))) (.inl (hq.po ha (.inl (by decide))))
    refine ⟨(hr.turned hq).2 (.inl (by decide)), 2, (on_unit hr.bare).1 trivial, (on_unit hq.bare).2 trivial, fun x hx hx' _ => ?_⟩
    have h₁ := (moved_before evs_turn).1 hx
    have h₂ := (moved_before evs_turn).1 hx'
    have e : turn r.1 = 13 ∧ turn q.1 = 14 := by rw [hr.1, hq.1]; decide
    have e₁ := hr.2.1
    have e₂ := hq.2.1
    have hx₁ : turn x.1 = 13 := by omega
    have hx₂ : x.1 = 16 := by rw [← turn_turn x.1, hx₁]; decide
    have hl : (told forth x.1).length = 2 := by rw [told_length, hx₂, entry (i := 16) (by decide) rfl]; rfl
    have := x.2.2
    omega
  exact ⟨a, b, l, ha, hb, hl, hba, fun h => h.2.2.2.2 hba, fun h => absurd ((ha.turned hb).1 (turned_forward h)) (by decide), fun h => absurd ((hl.turned hb).1 (turned_forward h)) (by decide)⟩

/-- The entry is a success of the protocol on the controller 2. -/
def Passes (h : Option (Happening Θm)) : Prop := match h with
  | some (.done _ (.mutex op) _ st _) => controllerAt Θm.L st.S op.value.2 = some 2
  | _ => False

instance (h : Option (Happening Θm)) : Decidable (Passes h) := by unfold Passes; split <;> infer_instance

theorem passes_on {a : (told forth).Ev} (h : Passes (historyAt forth (origin [] blank) a.1)) (hm : ((told forth).bare (reference Θm).bytes).ModOn a 2) : OnController (reference Θm) (historyAt forth (origin [] blank)) a 2 := by
  unfold Passes at h
  split at h
  · rename_i c op o st st' e; exact ⟨c, op, o, st, st', e, h, hm⟩
  · exact h.elim

/-- **The graph is none of this history** (B7.21; P37; S2 C48, C49): its `mo` does not follow the successes of the protocol on the controller. The correspondence asks for it (`Mirrors`), and without this condition the graph would be one. -/
theorem turned_nonlinear : ¬ Linear (reference Θm) (historyAt forth (origin [] blank)) Turned.mo := fun h => by
  obtain ⟨a, ha⟩ := shown_at (i := 13) (k := 1) (by decide) rfl rfl
  obtain ⟨b, hb⟩ := shown_at (i := 16) (k := 1) (by decide) rfl rfl
  have hp : Passes (historyAt forth (origin [] blank) 13) ∧ Passes (historyAt forth (origin [] blank) 16) := by decide +kernel
  have := h a b 2 (passes_on (by rw [ha.1]; exact hp.1) ((on_unit ha.bare).1 trivial)) (passes_on (by rw [hb.1]; exact hp.2) ((on_unit hb.bare).1 trivial)) (.inl (by rw [ha.1, hb.1]; decide))
  exact absurd ((ha.turned hb).1 this.1) (by decide)

end Ern.Corpus.ControlFlow.Linearized
