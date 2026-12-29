import Ern.ControlFlow.Facts
import Ern.ControlFlow.Finite

/-!
# The forward static judgment (B3.6)

* `Query.holds`, `Query.may_of`, `Query.must_holds`: the queries are sound for the represented states, exact on a state
  without unknown, monotone and, as guarantees, antitone (B3.6.2, B3.6.5);
* `Sys.Flows`: the least solution of the forward equations (B3.6.5). It is the normative object: the joins, the
  loop returns and the exits are those of the graph, and no edge disappears because of an obligation (B3.6.3);
* `Sys.solve`: its computation, by a worklist bounded by a fuel. It ends for some fuel, and its result is the least solution;
* `Static`: the static judgment of a plan (B3.6.6): every obligation of every node of the graph is guaranteed by the
  least solution. `verdict` decides it.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

/-! ## The queries (B3.6.2) -/

/-- The truth of a query in one concrete state, an unknown truth being given by `u`. -/
def Query.holds (u : Bool) (t : Atom → Bool) : Query → Bool
  | .tt => true
  | .ff => false
  | .any => u
  | .fact f => t f
  | .not φ => !φ.holds u t
  | .con φ ψ => φ.holds u t && (ψ ()).holds u t
  | .dis φ ψ => φ.holds u t || (ψ ()).holds u t

/-- The information order of the states (B3.6.5): inclusion of the possibilities, `Unreachable` being the least. -/
def AState.Le (S S' : AState) : Prop := ∀ f b, S f b → S' f b

/-- The join of two states (B3.6.2): the union of the possibilities of each atom. -/
def AState.join (S S' : AState) : AState := fun f b => S f b ∨ S' f b

/-- The concrete truths `t` are represented by the state `S` (B3.6.1). -/
def AState.Has (S : AState) (t : Atom → Bool) : Prop := ∀ f, S f (t f)

theorem AState.join_le {S S' T : AState} : (S.join S').Le T ↔ S.Le T ∧ S'.Le T :=
  ⟨fun h => ⟨fun f b h' => h f b (.inl h'), fun f b h' => h f b (.inr h')⟩, fun h f b h' => h'.elim (h.1 f b) (h.2 f b)⟩

/-- The possible truths of a query are monotone in the information order (B3.6.5). -/
theorem Query.may_mono {S S' : AState} (h : S.Le S') : ∀ {φ : Query} {b : Bool}, φ.may S b → φ.may S' b
  | .tt, _, h' | .ff, _, h' | .any, _, h' => h'
  | .fact _, _, h' => h _ _ h'
  | .not _, _, h' => may_mono h (b := !_) h'
  | .con _ _, true, h' => ⟨may_mono h h'.1, may_mono h h'.2⟩
  | .con _ _, false, h' => h'.imp (may_mono h) (may_mono h)
  | .dis _ _, true, h' => h'.imp (may_mono h) (may_mono h)
  | .dis _ _, false, h' => ⟨may_mono h h'.1, may_mono h h'.2⟩

/-- A guarantee is antitone in the information order (B3.6.5): more possibilities never prove it. -/
theorem Query.must_anti {S S' : AState} (h : S.Le S') {φ : Query} (h' : φ.Must S') : φ.Must S :=
  fun hm => h' (may_mono h hm)

/-- The truth of a query in a represented state is one of its possible truths (B3.6.2). -/
theorem Query.may_of {S : AState} {t : Atom → Bool} (h : S.Has t) (u : Bool) : ∀ φ : Query, φ.may S (φ.holds u t)
  | .tt | .ff => rfl
  | .any => trivial
  | .fact f => h f
  | .not φ => by simpa only [holds, may, Bool.not_not] using may_of h u φ
  | .con φ ψ => by
    have h₁ := may_of h u φ; have h₂ := may_of h u (ψ ())
    simp only [holds]
    cases e₁ : φ.holds u t <;> cases e₂ : (ψ ()).holds u t <;> rw [e₁] at h₁ <;> rw [e₂] at h₂
    · exact .inl h₁
    · exact .inl h₁
    · exact .inr h₂
    · exact ⟨h₁, h₂⟩
  | .dis φ ψ => by
    have h₁ := may_of h u φ; have h₂ := may_of h u (ψ ())
    simp only [holds]
    cases e₁ : φ.holds u t <;> cases e₂ : (ψ ()).holds u t <;> rw [e₁] at h₁ <;> rw [e₂] at h₂
    · exact ⟨h₁, h₂⟩
    · exact .inr h₂
    · exact .inl h₁
    · exact .inl h₁

/-- A guaranteed query is true in every represented state (B3.6.2). -/
theorem Query.must_holds {S : AState} {t : Atom → Bool} (h : S.Has t) (u : Bool) {φ : Query} (hm : φ.Must S) :
    φ.holds u t = true := by
  have := may_of h u φ
  cases e : φ.holds u t with
  | true => rfl
  | false => rw [e] at this; exact absurd this hm

/-- A query without unknown constant. -/
def Query.Plain : Query → Prop
  | .any => False
  | .not φ => φ.Plain
  | .con φ ψ | .dis φ ψ => φ.Plain ∧ (ψ ()).Plain
  | _ => True

/-- On a state without unknown, a query has exactly its truth (B3.6.2). -/
theorem Query.may_exact {t : Atom → Bool} {u : Bool} : ∀ {φ : Query} {b : Bool}, φ.Plain →
    (φ.may (fun f b => t f = b) b ↔ φ.holds u t = b)
  | .tt, _, _ | .ff, _, _ => by simp only [may, holds]; exact eq_comm
  | .fact _, _, _ => Iff.rfl
  | .not φ, b, h => by
    rw [may, may_exact (φ := φ) (u := u) h, holds]
    cases φ.holds u t <;> cases b <;> simp
  | .con φ ψ, b, h => by
    cases b <;> simp only [may, holds, may_exact (φ := φ) (u := u) h.1, may_exact (φ := ψ ()) (u := u) h.2] <;>
      cases φ.holds u t <;> cases (ψ ()).holds u t <;> simp
  | .dis φ ψ, b, h => by
    cases b <;> simp only [may, holds, may_exact (φ := φ) (u := u) h.1, may_exact (φ := ψ ()) (u := u) h.2] <;>
      cases φ.holds u t <;> cases (ψ ()).holds u t <;> simp

/-- The state after an effect, given by the queries that tell the truths of the atoms (B3.6.3). -/
def AState.step (S : AState) (σ : Atom → Query) : AState := fun f b => (σ f).may S b

/-- A query on the state after an effect is a query on the state before it (B3.6.3). -/
theorem Query.may_subst {S : AState} {σ : Atom → Query} : ∀ {φ : Query} {b : Bool},
    (φ.subst σ).may S b ↔ φ.may (S.step σ) b
  | .tt, _ | .ff, _ | .any, _ | .fact _, _ => Iff.rfl
  | .not φ, _ => may_subst (φ := φ)
  | .con φ ψ, true => and_congr (may_subst (φ := φ)) (may_subst (φ := ψ ()))
  | .con φ ψ, false => or_congr (may_subst (φ := φ)) (may_subst (φ := ψ ()))
  | .dis φ ψ, true => or_congr (may_subst (φ := φ)) (may_subst (φ := ψ ()))
  | .dis φ ψ, false => and_congr (may_subst (φ := φ)) (may_subst (φ := ψ ()))

/-- The transfer of an effect is monotone (B3.6.5). -/
theorem AState.step_mono {S S' : AState} (h : S.Le S') (σ : Atom → Query) : (S.step σ).Le (S'.step σ) :=
  fun _ _ => Query.may_mono h

/-- The transfer covers the effect on every represented state (B3.6.3). -/
theorem AState.Has.step {S : AState} {t : Atom → Bool} (h : S.Has t) (u : Bool) (σ : Atom → Query) :
    (S.step σ).Has fun f => (σ f).holds u t := fun f => Query.may_of h u (σ f)

theorem Query.may_all {α : Type} {S : AState} {l : List α} {φ : α → Query} :
    (Query.all l φ).may S false ↔ ∃ a ∈ l, (φ a).may S false := by
  induction l with
  | nil => simp [Query.all, may]
  | cons a l ih =>
    show ((φ a).may S false ∨ (Query.all l φ).may S false) ↔ _
    rw [ih]; simp

theorem Query.may_ex {α : Type} {S : AState} {l : List α} {φ : α → Query} :
    (Query.ex l φ).may S true ↔ ∃ a ∈ l, (φ a).may S true := by
  induction l with
  | nil => simp [Query.ex, may]
  | cons a l ih =>
    show ((φ a).may S true ∨ (Query.ex l φ).may S true) ↔ _
    rw [ih]; simp

theorem Query.may_ex_false {α : Type} {S : AState} {l : List α} {φ : α → Query} :
    (Query.ex l φ).may S false ↔ ∀ a ∈ l, (φ a).may S false := by
  induction l with
  | nil => simp [Query.ex, may]
  | cons a l ih =>
    show ((φ a).may S false ∧ (Query.ex l φ).may S false) ↔ _
    rw [ih]; simp

theorem Query.holds_all {α : Type} {u : Bool} {t : Atom → Bool} {l : List α} {φ : α → Query} :
    (Query.all l φ).holds u t = true ↔ ∀ a ∈ l, (φ a).holds u t = true := by
  induction l with
  | nil => simp [Query.all, holds]
  | cons a l ih =>
    show ((φ a).holds u t && (Query.all l φ).holds u t) = true ↔ _
    rw [Bool.and_eq_true, ih]; simp

theorem Query.holds_ex {α : Type} {u : Bool} {t : Atom → Bool} {l : List α} {φ : α → Query} :
    (Query.ex l φ).holds u t = true ↔ ∃ a ∈ l, (φ a).holds u t = true := by
  induction l with
  | nil => simp [Query.ex, holds]
  | cons a l ih =>
    show ((φ a).holds u t || (Query.ex l φ).holds u t) = true ↔ _
    rw [Bool.or_eq_true, ih]; simp

/-- The possible truths of an atom after an effect (B3.6.3): it may be true if it may be kept or established; it may be false
if it may be lost or absent, and no condition that establishes it is guaranteed. -/
theorem Eff.may_post {S : AState} {E : Eff} {f : Atom} :
    ((E.post f).may S true ↔ (S f true ∧ (E.keep f).may S true) ∨ ∃ g ∈ E.gain, g.1 = f ∧ g.2.may S true) ∧
    ((E.post f).may S false ↔ (S f false ∨ (E.keep f).may S false) ∧ ∀ g ∈ E.gain, g.1 = f → g.2.may S false) := by
  constructor
  · show ((S f true ∧ _) ∨ (Query.ex _ _).may S true) ↔ _
    rw [Query.may_ex]; simp [and_assoc]
  · show ((S f false ∨ _) ∧ (Query.ex _ _).may S false) ↔ _
    rw [Query.may_ex_false]; simp

/-! ## The forward equations (B3.6.5) -/

/-- A system of forward equations: the graph, the announced effect of each edge, and the facts of the entry, all the others
being false there. -/
structure FSys (V : Type) where
  first : V
  succ : V → List (Issue × V)
  eff : V → Issue → Eff
  entry : List Atom

namespace FSys

section
variable {V : Type} (Y : FSys V)

/-- The nodes of the graph that the entry reaches (B3.5.2): a path is never removed (B3.6.3). -/
def Reached (v : V) : Prop := Reach (fun v => (Y.succ v).map (·.2)) Y.first v

/-- The state of the entry. -/
def init : AState := fun f b => b = decide (f ∈ Y.entry)

/-- The states `T` satisfy the equations: they contain the entry, and the effect of each edge out of a reached node. -/
structure Closed (T : V → AState) : Prop where
  entry : Y.init.Le (T Y.first)
  edge : ∀ v, Y.Reached v → ∀ e ∈ Y.succ v, ((T v).step (Y.eff v e.1).post).Le (T e.2)

/-- The least solution (B3.6.5). -/
def Flows (v : V) : AState := fun f b => ∀ T, Y.Closed T → T v f b

theorem flows_least {T : V → AState} (h : Y.Closed T) (v : V) : (Y.Flows v).Le (T v) := fun _ _ h' => h' T h

/-- The least solution is a solution. -/
theorem flows_closed : Y.Closed Y.Flows where
  entry := fun f b h _ hT => hT.entry f b h
  edge := fun v hv e he f b h _ hT => hT.edge v hv e he f b (AState.step_mono (Y.flows_least hT v) _ f b h)

/-- The state of a node is the join of the entry, if it is the first one, and of the effects of all the edges that arrive
there, the returns of the loops included (B3.6.5). A node that the entry does not reach is `Unreachable`. -/
theorem flows_iff {v : V} {f : Atom} {b : Bool} : Y.Flows v f b ↔
    (v = Y.first ∧ Y.init f b) ∨
      ∃ u, Y.Reached u ∧ ∃ e ∈ Y.succ u, e.2 = v ∧ (Y.Flows u).step (Y.eff u e.1).post f b := by
  constructor
  · intro h
    refine h (fun v f b => (v = Y.first ∧ Y.init f b) ∨
      ∃ u, Y.Reached u ∧ ∃ e ∈ Y.succ u, e.2 = v ∧ (Y.Flows u).step (Y.eff u e.1).post f b)
      ⟨fun f b h => .inl ⟨rfl, h⟩, fun u hu e he f b h => .inr ⟨u, hu, e, he, rfl, ?_⟩⟩
    refine AState.step_mono (fun f b h => ?_) _ f b h
    rcases h with ⟨rfl, h'⟩ | ⟨w, hw, e', he', rfl, h'⟩
    · exact Y.flows_closed.entry f b h'
    · exact Y.flows_closed.edge w hw e' he' f b h'
  · rintro (⟨rfl, h⟩ | ⟨u, hu, e, he, rfl, h⟩)
    · exact Y.flows_closed.entry f b h
    · exact Y.flows_closed.edge u hu e he f b h

/-- A reached node represents at least one state, if the entry does: no path is `Unreachable`. -/
theorem flows_total {v : V} (h : Y.Reached v) : ∃ t, (Y.Flows v).Has t := by
  induction h with
  | start => exact ⟨fun f => decide (f ∈ Y.entry), fun f => Y.flows_closed.entry _ _ rfl⟩
  | @step u w hu hw ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hw
    exact ⟨_, fun f => Y.flows_closed.edge u hu e he f _ (ht.step true _ f)⟩

end

end FSys

/-! ## Finite states -/

/-- A key of an atom. Only the speed of the searches depends on it. -/
def Atom.code : Atom → Nat
  | .bound k => k.2.1 * 32
  | .right k j a => (k.2.1 * 64 + j * 16 + a.site * 4 + a.ix) * 32 + 1
  | .place k j p => (k.2.1 * 64 + j * 16 + p.site * 4 + p.ix) * 32 + 2
  | .fits k ts => (k.2.1 * 64 + ts.length) * 32 + 3
  | .oblig k i => (k.2.1 * 64 + i) * 32 + 4
  | .act a => (a.site * 8 + a.ix) * 32 + 5
  | .excl a => (a.site * 8 + a.ix) * 32 + 6
  | .framed a => (a.site * 8 + a.ix) * 32 + 7
  | .held a h => ((a.site * 8 + a.ix) * 512 + h.site * 8 + h.ix) * 32 + 8
  | .via a h => ((a.site * 8 + a.ix) * 512 + h.site * 8 + h.ix) * 32 + 9
  | .org a h => ((a.site * 8 + a.ix) * 512 + h.site * 8 + h.ix) * 32 + 10
  | .foot a h => ((a.site * 8 + a.ix) * 512 + h.site * 8 + h.ix) * 32 + 11
  | .live p => (p.site * 8 + p.ix) * 32 + 12
  | .ini l s => ((l.site * 8 + l.ix) * 4 + match s with | .uninit => 0 | .init => 1 | .moved => 2) * 32 + 13
  | .own i h => (i * 512 + h.site * 8 + h.ix) * 32 + 14
  | .dep q h => ((q.site * 8 + q.ix) * 512 + h.site * 8 + h.ix) * 32 + 15
  | .pinned i h => (i * 512 + h.site * 8 + h.ix) * 32 + 16
  | .due l => (l.site * 8 + l.ix) * 32 + 17
  | .caller => 18
  | .owing k t => (k.2.1 * 64 + t) * 32 + 19

/-- A search tree on the bits of the codes. -/
inductive Tree where
  | nil
  | node (l : Tree) (c : Nat) (g : Atom) (r : Tree)

namespace Tree

/-- The search of `f`, of code `c`, along the bits of `k`. -/
def look (f : Atom) (c : Nat) : Nat → Tree → Bool
  | _, nil => false
  | k, node l c' g r =>
      if Nat.beq c c' && decide (f = g) then true
      else if Nat.beq (k % 2) 0 then look f c (k / 2) l else look f c (k / 2) r

/-- The insertion of `f`, of code `c`, along the bits of `k`. -/
def put (f : Atom) (c : Nat) : Nat → Tree → Tree
  | _, nil => node nil c f nil
  | k, node l c' g r =>
      if Nat.beq c c' && decide (f = g) then node l c' g r
      else if Nat.beq (k % 2) 0 then node (put f c (k / 2) l) c' g r else node l c' g (put f c (k / 2) r)

/-- `f` is in the tree. -/
def has (t : Tree) (f : Atom) : Bool := look f f.code f.code t

/-- The tree with `f`. -/
def add (t : Tree) (f : Atom) : Tree := put f f.code f.code t

def list : Tree → List Atom
  | nil => []
  | node l _ g r => g :: (l.list ++ r.list)

def ofList (l : List Atom) : Tree := l.foldl add nil

theorem look_node {f g : Atom} {c c' k : Nat} {l r : Tree} : look f c k (node l c' g r) =
    ((Nat.beq c c' && decide (f = g)) || if Nat.beq (k % 2) 0 then look f c (k / 2) l else look f c (k / 2) r) := by
  rw [look]; cases Nat.beq c c' && decide (f = g) <;> simp

theorem look_put {f g : Atom} : ∀ {t : Tree} {k k' : Nat}, (f = g → k = k') →
    look g g.code k' (put f f.code k t) = (decide (g = f) || look g g.code k' t)
  | nil, k, k', _ => by
    by_cases h : g = f
    · subst h; simp [put, look]
    · simp [put, look, h]
  | node l c' e r, k, k', hk => by
    have h₂ : f = g → k / 2 = k' / 2 := fun e => by rw [hk e]
    rw [put]
    split
    · rename_i hf
      by_cases h : g = f
      · subst h; rw [look_node, hf]; simp
      · simp [h]
    · by_cases h : g = f
      · subst h
        cases hk rfl
        split <;> rename_i hb <;> rw [look_node, look_node]
        · rw [ite_eq_left hb, look_put h₂]; simp
        · rw [ite_eq_right hb, look_put h₂]; simp
      · have hd : decide (g = f) = false := decide_eq_false h
        split <;> rw [look_node, look_node, look_put h₂, hd, Bool.false_or, Bool.false_or]

theorem has_add {t : Tree} {f g : Atom} : (t.add f).has g = (decide (g = f) || t.has g) :=
  look_put (by rintro rfl; rfl)

theorem list_put {f g : Atom} {c : Nat} : ∀ {t : Tree} {k : Nat}, g ∈ (put f c k t).list → g = f ∨ g ∈ t.list
  | nil, _, h => by simpa [put, list] using h
  | node l c' e r, k, h => by
    simp only [put] at h
    split at h
    · exact .inr h
    · split at h <;> simp only [list, List.mem_cons, List.mem_append] at h ⊢
      · rcases h with h | h | h
        · exact .inr (.inl h)
        · exact (list_put h).imp id fun h => .inr (.inl h)
        · exact .inr (.inr (.inr h))
      · rcases h with h | h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
        · exact (list_put h).imp id fun h => .inr (.inr h)

theorem look_list {f : Atom} {c : Nat} : ∀ {t : Tree} {k : Nat}, look f c k t = true → f ∈ t.list
  | nil, _, h => by cases h
  | node l c' e r, k, h => by
    simp only [look] at h
    split at h
    · rename_i h'
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
      exact h'.2 ▸ List.mem_cons_self ..
    · split at h
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (look_list h))
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (look_list h))

/-- The searches find what the tree contains. -/
def Good (t : Tree) : Prop := ∀ f ∈ t.list, t.has f = true

theorem Good.mem {t : Tree} (h : t.Good) {f : Atom} : f ∈ t.list ↔ t.has f = true := ⟨h f, look_list⟩

theorem good_nil : nil.Good := fun _ h => by cases h

theorem Good.add {t : Tree} (h : t.Good) (f : Atom) : (t.add f).Good := fun g hg => by
  rw [has_add]
  rcases list_put hg with rfl | hg
  · simp
  · simp [h g hg]

theorem Good.adds {t : Tree} (h : t.Good) (l : List Atom) : (l.foldl Tree.add t).Good := by
  induction l generalizing t with
  | nil => exact h
  | cons f l ih => exact ih (h.add f)

theorem has_adds {t : Tree} {l : List Atom} {f : Atom} : (l.foldl Tree.add t).has f = true ↔ f ∈ l ∨ t.has f = true := by
  induction l generalizing t with
  | nil => simp
  | cons g l ih =>
    show (l.foldl Tree.add (t.add g)).has f = true ↔ _
    rw [ih, has_add]
    simp only [Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

theorem has_ofList {l : List Atom} {f : Atom} : (ofList l).has f = true ↔ f ∈ l := by
  rw [ofList, has_adds]
  simp [has, look]

end Tree

/-- A finite state: the atoms that may be true, and those that may not be false. The others are false. -/
structure Facts where
  may : Tree
  must : Tree

/-- The possible truths that the state gives. -/
def Facts.poss (S : Facts) (f : Atom) : Bool → Bool
  | true => S.may.has f
  | false => !S.must.has f

/-- The state that it represents. -/
def Facts.state (S : Facts) : AState := fun f b => S.poss f b = true

/-- The possible truths of a query on a finite state (B3.6.2). -/
def Query.chk (S : Facts) : Query → Bool → Bool
  | .tt, b => b
  | .ff, b => !b
  | .any, _ => true
  | .fact f, b => S.poss f b
  | .not φ, b => φ.chk S !b
  | .con φ ψ, true => φ.chk S true && (ψ ()).chk S true
  | .con φ ψ, false => φ.chk S false || (ψ ()).chk S false
  | .dis φ ψ, true => φ.chk S true || (ψ ()).chk S true
  | .dis φ ψ, false => φ.chk S false && (ψ ()).chk S false

theorem Query.chk_iff {S : Facts} : ∀ {φ : Query} {b : Bool}, φ.chk S b = true ↔ φ.may S.state b
  | .tt, b => Iff.rfl
  | .ff, b => by cases b <;> simp [chk, may]
  | .any, _ => by simp [chk, may]
  | .fact _, _ => Iff.rfl
  | .not φ, b => chk_iff (φ := φ)
  | .con φ ψ, true => by rw [chk, Bool.and_eq_true, chk_iff (φ := φ), chk_iff (φ := ψ ())]; rfl
  | .con φ ψ, false => by rw [chk, Bool.or_eq_true, chk_iff (φ := φ), chk_iff (φ := ψ ())]; rfl
  | .dis φ ψ, true => by rw [chk, Bool.or_eq_true, chk_iff (φ := φ), chk_iff (φ := ψ ())]; rfl
  | .dis φ ψ, false => by rw [chk, Bool.and_eq_true, chk_iff (φ := φ), chk_iff (φ := ψ ())]; rfl

/-- The atoms that may be true after an effect, and those that may not be false (`Eff.may_post`). -/
def Facts.mays (S : Facts) (E : Eff) : List Atom :=
  (S.may.list.filter fun f => (E.keep f).chk S true) ++ (E.gain.filter fun g => g.2.chk S true).map (·.1)
def Facts.musts (S : Facts) (E : Eff) : List Atom :=
  (S.must.list.filter fun f => !(E.keep f).chk S false) ++ (E.gain.filter fun g => !g.2.chk S false).map (·.1)

/-- The searches in the two trees find their atoms. -/
def Facts.Good (S : Facts) : Prop := S.may.Good ∧ S.must.Good

theorem Facts.mem_mays {S : Facts} (h : S.Good) {E : Eff} {f : Atom} :
    f ∈ S.mays E ↔ S.state.step E.post f true := by
  show _ ↔ (E.post f).may S.state true
  rw [Eff.may_post.1]
  simp only [mays, List.mem_append, List.mem_filter, List.mem_map, h.1.mem, Query.chk_iff]
  exact or_congr Iff.rfl ⟨fun ⟨g, h, e⟩ => ⟨g, h.1, e, h.2⟩, fun ⟨g, h, e, h'⟩ => ⟨g, ⟨h, h'⟩, e⟩⟩

theorem Facts.mem_musts {S : Facts} (h : S.Good) {E : Eff} {f : Atom} :
    f ∈ S.musts E ↔ ¬ S.state.step E.post f false := by
  show _ ↔ ¬ (E.post f).may S.state false
  have hs : S.state f false ↔ ¬ S.must.has f = true := by simp [state, poss]
  rw [Eff.may_post.2, hs, ← h.2.mem]
  simp only [musts, List.mem_append, List.mem_filter, List.mem_map, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    Query.chk_iff]
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨g, ⟨h₁, h₂⟩, rfl⟩) ⟨h₃, h₄⟩
    · exact h₃.elim (fun h => h h₁) h₂
    · exact h₂ (h₄ g h₁ rfl)
  · intro h
    by_cases h₁ : f ∈ S.must.list ∧ ¬ (E.keep f).may S.state false
    · exact .inl h₁
    · refine .inr (Classical.byContradiction fun hn => h ⟨?_, fun g hg e => Classical.byContradiction fun hm =>
        hn ⟨g, ⟨hg, hm⟩, e⟩⟩)
      by_cases h₂ : f ∈ S.must.list
      · exact .inr (Classical.byContradiction fun hm => h₁ ⟨h₂, hm⟩)
      · exact .inl h₂

/-- The join of a state with the atoms `ms` that may be true and the atoms `us` that may not be false: `none` if it adds
no possibility (B3.6.2). -/
def Facts.meet : Option Facts → List Atom → List Atom → Option Facts
  | none, ms, us => some ⟨Tree.ofList ms, Tree.ofList us⟩
  | some S, ms, us =>
    let new := ms.filter fun f => !S.may.has f
    let u := Tree.ofList us
    let old := S.must.list
    if new.isEmpty && old.all u.has then none
    else some ⟨new.foldl Tree.add S.may, Tree.ofList (old.filter u.has)⟩

theorem Facts.good_ofLists {ms us : List Atom} : (Facts.mk (Tree.ofList ms) (Tree.ofList us)).Good :=
  ⟨Tree.good_nil.adds ms, Tree.good_nil.adds us⟩

/-- The possibilities of an optional state: none is `Unreachable`. -/
def stateOf : Option Facts → AState
  | none => fun _ _ => False
  | some S => S.state

/-- The state given by the atoms that may be true and those that may not be false. -/
def given (ms us : List Atom) : AState
  | f, true => f ∈ ms
  | f, false => f ∉ us

/-- The state of an effect, computed (B3.6.3). -/
theorem Facts.given_step {S : Facts} (h : S.Good) {E : Eff} {f : Atom} {b : Bool} :
    given (S.mays E) (S.musts E) f b ↔ S.state.step E.post f b := by
  cases b
  · exact (not_congr (mem_musts h)).trans Classical.not_not
  · exact mem_mays h

/-- A change of a state by a join adds the possibilities of the atoms given (B3.6.2). -/
theorem Facts.meet_some {o : Option Facts} {ms us : List Atom} {S : Facts} (h : Facts.meet o ms us = some S)
    (hg : ∀ S ∈ o, S.Good) : S.Good ∧ ∀ f b, S.state f b ↔ stateOf o f b ∨ given ms us f b := by
  cases o with
  | none =>
    cases h
    refine ⟨good_ofLists, fun f b => ?_⟩
    cases b <;> simp [state, poss, stateOf, given, ← Tree.has_ofList]
  | some S₀ =>
    have hg := hg S₀ rfl
    simp only [meet] at h
    split at h
    · cases h
    · cases h
      refine ⟨⟨hg.1.adds _, Tree.good_nil.adds _⟩, fun f b => ?_⟩
      cases b
      · have : (Tree.ofList (S₀.must.list.filter (Tree.ofList us).has)).has f = true ↔ S₀.must.has f = true ∧ f ∈ us := by
          rw [Tree.has_ofList, List.mem_filter, hg.2.mem, Tree.has_ofList]
        simp only [state, poss, stateOf, given, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, this]
        exact Classical.not_and_iff_not_or_not
      · simp only [state, poss, stateOf, given, Tree.has_adds, List.mem_filter]
        by_cases h : S₀.may.has f = true <;> simp [h]

/-- A join without change: the possibilities of the atoms given were there. -/
theorem Facts.meet_none {o : Option Facts} {ms us : List Atom} (h : Facts.meet o ms us = none) (hg : ∀ S ∈ o, S.Good) :
    (given ms us).Le (stateOf o) := by
  cases o with
  | none => cases h
  | some S =>
    have hg := hg S rfl
    simp only [meet] at h
    split at h
    · rename_i h'
      simp only [Bool.and_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true, Tree.has_ofList] at h'
      intro f b hb
      cases b
      · simp only [stateOf, state, poss, Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
        exact fun hf => hb (h'.2 f (hg.2.mem.2 hf))
      · simpa [stateOf, state, poss] using h'.1 f hb
    · cases h

/-! ## The computation of the least solution (B3.6.5) -/

/-- The states of the nodes, by index: none for a node not yet met. -/
abbrev Tab := List (Option Facts)

/-- The edges out of each node, by index, with their effects. -/
abbrev Edges := List (List (Eff × Nat))

def Tab.at (T : Tab) (v : Nat) : Option Facts := T[v]?.join

/-- The effect of one edge out of a node whose state is `S`: the state of its end, and that end among those that change. -/
def push (S : Facts) (acc : Tab × List Nat) (e : Eff × Nat) : Tab × List Nat :=
  match Facts.meet (acc.1.at e.2) (S.mays e.1) (S.musts e.1) with
  | none => acc
  | some S' => (acc.1.set e.2 (some S'), e.2 :: acc.2)

/-- The insertion of a node to visit, by the rank `rk`. -/
def queue (rk : Nat → Nat) (v : Nat) : List Nat → List Nat
  | [] => [v]
  | u :: l => if u = v then u :: l else if rk v < rk u then v :: u :: l else u :: queue rk v l

/-- The worklist: the edges out of the first node are followed, and the nodes whose state changes are visited again. -/
def run (D : Edges) (rk : Nat → Nat) : Nat → Tab → List Nat → Option Tab
  | _, T, [] => some T
  | 0, _, _ :: _ => none
  | n + 1, T, v :: todo => match T.at v with
    | none => run D rk n T todo
    | some S =>
      let r := (D.getD v []).foldl (push S) (T, [])
      run D rk n r.1 (r.2.foldl (fun l u => queue rk u l) todo)

theorem run_mono {D : Edges} {rk : Nat → Nat} : ∀ {n m : Nat} {T T' : Tab} {todo : List Nat}, run D rk n T todo = some T' →
    n ≤ m → run D rk m T todo = some T'
  | n, m, T, T', [], h, _ => by cases n <;> cases m <;> exact h
  | 0, _, _, _, _ :: _, h, _ => by cases h
  | n + 1, 0, _, _, _ :: _, _, hm => by cases hm
  | n + 1, m + 1, T, T', v :: todo, h, hm => by
    unfold run at h ⊢
    split at h <;> exact run_mono h (Nat.le_of_succ_le_succ hm)

/-- The order of a depth-first search, reversed: the start first. Only the speed depends on it. -/
def dfs (D : Edges) : Nat → List Nat × List Nat → Nat → List Nat × List Nat
  | 0, st, _ => st
  | n + 1, st, v => if v ∈ st.1 then st else
      let r := (D.getD v []).foldl (fun st e => dfs D n st e.2) (v :: st.1, st.2)
      (r.1, v :: r.2)

theorem mem_queue {rk : Nat → Nat} {v u : Nat} : ∀ {l : List Nat}, u ∈ queue rk v l ↔ u = v ∨ u ∈ l
  | [] => by simp [queue]
  | w :: l => by
    unfold queue
    split
    · rename_i h; subst h; simp
    · split
      · simp
      · simp only [List.mem_cons, mem_queue (l := l)]
        exact ⟨fun h => h.elim (fun h => .inr (.inl h)) fun h => h.imp id .inr,
          fun h => h.elim (fun h => .inr (.inl h)) fun h => h.imp id .inr⟩

theorem mem_queues {rk : Nat → Nat} {u : Nat} {us : List Nat} : ∀ {l : List Nat},
    u ∈ us.foldl (fun l u => queue rk u l) l ↔ u ∈ us ∨ u ∈ l := by
  induction us with
  | nil => simp
  | cons w us ih =>
    intro l
    rw [List.foldl_cons, ih, mem_queue, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => .inl (.inr h)) fun h => h.elim (fun h => .inl (.inl h)) .inr,
      fun h => h.elim (fun h => h.elim (fun h => .inr (.inl h)) .inl) fun h => .inr (.inr h)⟩

theorem Tab.at_set {T : Tab} {v u : Nat} {S : Facts} (hv : v < T.length) :
    Tab.at (T.set v (some S)) u = if u = v then some S else T.at u := by
  unfold Tab.at
  rw [List.getElem?_set]
  by_cases h : v = u
  · subst h; simp [hv]
  · simp [h, Ne.symm h]

/-- The searches in the states of a table find their atoms. -/
def Tab.Good (T : Tab) : Prop := ∀ v, ∀ S ∈ T.at v, S.Good

/-- A table has at least the possibilities of another one. -/
def Tab.Le (T T' : Tab) : Prop := T.length = T'.length ∧ ∀ v, (stateOf (T.at v)).Le (stateOf (T'.at v)) ∧
  ((T.at v).isSome → (T'.at v).isSome)

theorem Tab.le_refl (T : Tab) : T.Le T := ⟨rfl, fun _ => ⟨fun _ _ h => h, id⟩⟩

theorem Tab.Le.trans {T T' T'' : Tab} (h : T.Le T') (h' : T'.Le T'') : T.Le T'' :=
  ⟨h.1.trans h'.1, fun v => ⟨fun f b e => (h'.2 v).1 f b ((h.2 v).1 f b e), fun e => (h'.2 v).2 ((h.2 v).2 e)⟩⟩

/-- The table contains the effect of the edge `e` out of a node of state `S`. -/
def Tab.Sees (T : Tab) (S : Facts) (e : Eff × Nat) : Prop :=
  (T.at e.2).isSome ∧ (S.state.step e.1.post).Le (stateOf (T.at e.2))

theorem Tab.Sees.mono {T T' : Tab} {S : Facts} {e : Eff × Nat} (h : T.Sees S e) (hl : T.Le T') : T'.Sees S e :=
  ⟨(hl.2 _).2 h.1, fun f b h' => (hl.2 _).1 f b (h.2 f b h')⟩

section
variable {S : Facts} (hS : S.Good)
include hS

theorem push_spec {acc : Tab × List Nat} {e : Eff × Nat} (hg : acc.1.Good) (he : e.2 < acc.1.length) :
    (push S acc e).1.Good ∧ acc.1.Le (push S acc e).1 ∧ (push S acc e).1.Sees S e ∧
      (∀ u, (push S acc e).1.at u = acc.1.at u ∨ u ∈ (push S acc e).2) ∧ (∀ u ∈ acc.2, u ∈ (push S acc e).2) ∧
      (∀ u ∈ (push S acc e).2, u ∈ acc.2 ∨ u = e.2) ∧
      ∀ u f b, stateOf ((push S acc e).1.at u) f b → stateOf (acc.1.at u) f b ∨ (u = e.2 ∧ S.state.step e.1.post f b) := by
  unfold push
  split
  · rename_i h
    refine ⟨hg, Tab.le_refl _, ⟨?_, fun f b h' => ?_⟩, fun _ => .inl rfl, fun _ h => h, fun _ h => .inl h, fun _ _ _ h => .inl h⟩
    · cases ho : acc.1.at e.2 with
      | none => rw [ho] at h; cases h
      | some _ => rfl
    · exact Facts.meet_none h (hg _) f b ((Facts.given_step hS).2 h')
  · rename_i S' h
    obtain ⟨h₁, h₂⟩ := Facts.meet_some h (hg _)
    have h₃ : ∀ f b, stateOf (some S') f b ↔ stateOf (acc.1.at e.2) f b ∨ S.state.step e.1.post f b := fun f b =>
      (h₂ f b).trans (or_congr Iff.rfl (Facts.given_step hS))
    refine ⟨fun u S'' hu => ?_, ⟨(List.length_set ..).symm, fun u => ?_⟩, ⟨?_, fun f b h' => ?_⟩, fun u => ?_,
      fun u hu => List.mem_cons_of_mem _ hu, fun u hu => (List.mem_cons.1 hu).symm, fun u f b h' => ?_⟩
    · rw [Tab.at_set he] at hu
      split at hu
      · cases hu; exact h₁
      · exact hg u S'' hu
    · rw [Tab.at_set he]
      split
      · rename_i hu; subst hu; exact ⟨fun f b h => (h₃ f b).2 (.inl h), fun _ => rfl⟩
      · exact ⟨fun _ _ h => h, id⟩
    · rw [Tab.at_set he]; simp
    · rw [Tab.at_set he, ite_eq_left rfl]; exact (h₃ f b).2 (.inr h')
    · rw [Tab.at_set he]
      split
      · rename_i hu; subst hu; exact .inr (List.mem_cons_self ..)
      · exact .inl rfl
    · rw [Tab.at_set he] at h'
      split at h'
      · rename_i hu; subst hu; exact ((h₃ f b).1 h').imp id fun h => ⟨rfl, h⟩
      · exact .inl h'

theorem pushes_spec : ∀ {es : List (Eff × Nat)} {acc : Tab × List Nat}, acc.1.Good → (∀ e ∈ es, e.2 < acc.1.length) →
    (es.foldl (push S) acc).1.Good ∧ acc.1.Le (es.foldl (push S) acc).1 ∧
      (∀ e ∈ es, (es.foldl (push S) acc).1.Sees S e) ∧
      (∀ u, (es.foldl (push S) acc).1.at u = acc.1.at u ∨ u ∈ (es.foldl (push S) acc).2) ∧
      (∀ u ∈ acc.2, u ∈ (es.foldl (push S) acc).2) ∧
      (∀ u ∈ (es.foldl (push S) acc).2, u ∈ acc.2 ∨ ∃ e ∈ es, u = e.2) ∧
      ∀ u f b, stateOf ((es.foldl (push S) acc).1.at u) f b →
        stateOf (acc.1.at u) f b ∨ ∃ e ∈ es, u = e.2 ∧ S.state.step e.1.post f b
  | [], acc, hg, _ => ⟨hg, Tab.le_refl _, fun _ h => (by cases h), fun _ => .inl rfl, fun _ h => h, fun _ h => .inl h,
      fun _ _ _ h => .inl h⟩
  | e :: es, acc, hg, he => by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := push_spec hS hg (he e (List.mem_cons_self ..))
    obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := pushes_spec (es := es) a₁ fun e' h =>
      a₂.1 ▸ he e' (List.mem_cons_of_mem _ h)
    simp only [List.foldl_cons]
    refine ⟨b₁, a₂.trans b₂, fun e' h => ?_, fun u => ?_, fun u hu => b₅ u (a₅ u hu), fun u hu => ?_, fun u f b h => ?_⟩
    · rcases List.mem_cons.1 h with rfl | h
      · exact a₃.mono b₂
      · exact b₃ e' h
    · rcases b₄ u with h | h
      · exact (a₄ u).imp h.trans (b₅ u)
      · exact .inr h
    · rcases b₆ u hu with h | ⟨e', h, h'⟩
      · exact (a₆ u h).imp id fun h => ⟨e, List.mem_cons_self .., h⟩
      · exact .inr ⟨e', List.mem_cons_of_mem _ h, h'⟩
    · rcases b₇ u f b h with h | ⟨e', h, h'⟩
      · exact (a₇ u f b h).imp id fun h => ⟨e, List.mem_cons_self .., h⟩
      · exact .inr ⟨e', List.mem_cons_of_mem _ h, h'⟩

end

/-- The table contains the effects of the edges out of the node `v`. -/
def Tab.Done (D : Edges) (T : Tab) (v : Nat) : Prop := ∀ S ∈ T.at v, ∀ e ∈ D.getD v [], T.Sees S e

/-- The ends of the edges are nodes. -/
def Edges.Wf (D : Edges) (n : Nat) : Prop := ∀ v, ∀ e ∈ D.getD v [], e.2 < n

/-- A result of the worklist contains what it was given and the effect of every edge, and has only the possibilities of any
family of states `A` that contains them. -/
theorem run_spec {D : Edges} {rk : Nat → Nat} {A : Nat → AState}
    (hA : ∀ v, ∀ e ∈ D.getD v [], ((A v).step e.1.post).Le (A e.2)) : ∀ {n : Nat} {T T' : Tab} {todo : List Nat},
    run D rk n T todo = some T' → T.Good → D.Wf T.length → (∀ v, v ∈ todo ∨ T.Done D v) →
    (∀ v, (stateOf (T.at v)).Le (A v)) → T.Le T' ∧ (∀ v, T'.Done D v) ∧ ∀ v, (stateOf (T'.at v)).Le (A v)
  | n, T, T', [], h, _, _, hd, hs => by
    have : T = T' := by cases n <;> exact Option.some.inj h
    subst this
    exact ⟨Tab.le_refl _, fun v => (hd v).elim (fun h => by cases h) id, hs⟩
  | 0, _, _, _ :: _, h, _, _, _, _ => by cases h
  | n + 1, T, T', v :: todo, h, hg, hw, hd, hs => by
    unfold run at h
    split at h
    · rename_i hv
      refine run_spec hA h hg hw (fun u => ?_) hs
      rcases hd u with hu | hu
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact .inr fun S hS => by rw [hv] at hS; cases hS
        · exact .inl hu
      · exact .inr hu
    · rename_i S hv
      have hS := hg v S hv
      obtain ⟨h₁, h₂, h₃, h₄, -, h₆, h₇⟩ := pushes_spec (acc := (T, [])) hS hg (hw v)
      refine (fun g => ⟨h₂.trans g.1, g.2⟩) (run_spec hA h h₁ (h₂.1 ▸ hw) (fun u => ?_) fun u f b hu => ?_)
      · rcases h₄ u with hu | hu
        · by_cases huv : u = v
          · subst huv
            refine .inr fun S' hS' => ?_
            rw [hu, hv] at hS'
            cases hS'
            exact h₃
          · rcases hd u with hu' | hu'
            · rcases List.mem_cons.1 hu' with rfl | hu'
              · exact absurd rfl huv
              · exact .inl (mem_queues.2 (.inr hu'))
            · refine .inr fun S' hS' e he => ?_
              rw [hu] at hS'
              exact (hu' S' hS' e he).mono h₂
        · exact .inl (mem_queues.2 (.inl hu))
      · rcases h₇ u f b hu with h' | ⟨e, he, rfl, h'⟩
        · exact hs u f b h'
        · exact hA v e he f b (AState.step_mono (fun f b h => hs v f b (by rw [hv]; exact h)) _ f b h')

/-! ### The worklist ends -/

/-- What remains to be added to a state, on the atoms `U`. -/
def room (U : List Atom) : Option Facts → Nat
  | none => 2 * U.length + 1
  | some S => U.countP (fun f => !S.may.has f) + U.countP S.must.has

theorem countP_lt {α : Type} {p q : α → Bool} : ∀ {l : List α}, (∀ a, p a = true → q a = true) →
    (∃ a ∈ l, q a = true ∧ p a = false) → l.countP p < l.countP q
  | [], _, ⟨_, h, _⟩ => by cases h
  | a :: l, h, ⟨b, hb, h₁, h₂⟩ => by
    rw [List.countP_cons, List.countP_cons]
    have hm : l.countP p ≤ l.countP q := List.countP_mono_left fun a _ => h a
    rcases List.mem_cons.1 hb with rfl | hb
    · simp only [h₁, h₂, ite_true, Bool.false_eq_true, ite_false]; omega
    · have := countP_lt h ⟨b, hb, h₁, h₂⟩
      cases hp : p a
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [h a hp, ite_true]; omega

/-- A change of a state leaves less room. -/
theorem room_lt {U : List Atom} {o : Option Facts} {ms us : List Atom} {S : Facts} (h : Facts.meet o ms us = some S)
    (hg : ∀ S ∈ o, S.Good) (hm : ∀ f ∈ ms, f ∈ U) (hu : ∀ S ∈ o, ∀ f ∈ S.must.list, f ∈ U) :
    room U (some S) < room U o := by
  obtain ⟨-, h₂⟩ := Facts.meet_some h hg
  cases o with
  | none =>
    have h₁ : U.countP (fun f => !S.may.has f) ≤ U.length := List.countP_le_length
    have h₂ : U.countP S.must.has ≤ U.length := List.countP_le_length
    simp only [room]; omega
  | some S₀ =>
    have hg := hg S₀ rfl
    have t₁ : ∀ f, (!S.may.has f) = true → (!S₀.may.has f) = true := fun f hf => by
      have := (h₂ f true).2
      simp only [Facts.state, Facts.poss, stateOf] at this
      cases e : S₀.may.has f
      · rfl
      · rw [this (.inl e)] at hf; cases hf
    have t₂ : ∀ f, S.must.has f = true → S₀.must.has f = true := fun f hf => by
      have := (h₂ f false).2
      simp only [Facts.state, Facts.poss, stateOf] at this
      cases e : S₀.must.has f
      · rw [e] at this; rw [hf] at this; exact this (.inl rfl)
      · rfl
    have m₁ := List.countP_mono_left (l := U) fun f _ => t₁ f
    have m₂ := List.countP_mono_left (l := U) fun f _ => t₂ f
    simp only [room]
    simp only [Facts.meet] at h
    split at h
    · cases h
    · rename_i hn
      by_cases hc : ∃ f ∈ ms, S₀.may.has f = false
      · obtain ⟨f, hf, e⟩ := hc
        have : S.may.has f = true := by
          have := (h₂ f true).2 (.inr hf)
          exact this
        have := countP_lt (l := U) t₁ ⟨f, hm f hf, by simp [e], by simp [this]⟩
        omega
      · have : ∃ f ∈ S₀.must.list, f ∉ us := Classical.byContradiction fun hx => hn (by
          simp only [Bool.and_eq_true, List.isEmpty_iff, List.filter_eq_nil_iff, List.all_eq_true, Tree.has_ofList]
          exact ⟨fun f hf e => hc ⟨f, hf, by simpa using e⟩,
            fun f hf => Classical.byContradiction fun h => hx ⟨f, hf, h⟩⟩)
        obtain ⟨f, hf, e⟩ := this
        have h' : S.must.has f = false := by
          have := (h₂ f false).2 (.inr e)
          simpa [Facts.state, Facts.poss] using this
        have := countP_lt (l := U) t₂ ⟨f, hu S₀ rfl f hf, hg.2.mem.1 hf, h'⟩
        omega

/-- The atoms of a table are in `U`. -/
def Tab.In (U : List Atom) (T : Tab) : Prop := ∀ v, ∀ S ∈ T.at v, (∀ f ∈ S.may.list, f ∈ U) ∧ ∀ f ∈ S.must.list, f ∈ U

/-- The room of a table. -/
def Tab.room (U : List Atom) (T : Tab) : Nat := (T.map (Ern.ControlFlow.room U)).sum

theorem sum_set {l : List Nat} {v x : Nat} (hv : v < l.length) : (l.set v x).sum + l.getD v 0 = l.sum + x := by
  induction l generalizing v with
  | nil => cases hv
  | cons a l ih =>
    cases v with
    | zero => simp; omega
    | succ v => have := ih (v := v) (by simpa using hv); simp at this ⊢; omega

theorem Tree.list_ofList {l : List Atom} {f : Atom} (h : f ∈ (Tree.ofList l).list) : f ∈ l :=
  Tree.has_ofList.1 ((Tree.good_nil.adds l).mem.1 h)

theorem Tree.list_adds {t : Tree} {l : List Atom} {f : Atom} (ht : t.Good) (h : f ∈ (l.foldl Tree.add t).list) :
    f ∈ l ∨ f ∈ t.list := by
  rcases Tree.has_adds.1 ((ht.adds l).mem.1 h) with h | h
  · exact .inl h
  · exact .inr (ht.mem.2 h)

theorem push_room {U : List Atom} {S : Facts} (hS : ∀ f ∈ S.may.list, f ∈ U) (hS' : ∀ f ∈ S.must.list, f ∈ U) {acc : Tab × List Nat}
    {e : Eff × Nat} (hg : acc.1.Good) (hi : acc.1.In U) (he : e.2 < acc.1.length) (hu : ∀ g ∈ e.1.gain, g.1 ∈ U) :
    (push S acc e).1.In U ∧
      (push S acc e).1.room U + (push S acc e).2.length ≤ acc.1.room U + acc.2.length := by
  unfold push
  split
  · exact ⟨hi, Nat.le_refl _⟩
  · rename_i S' h
    have h₁ : ∀ f ∈ S.mays e.1, f ∈ U := fun f hf => by
      rcases List.mem_append.1 hf with h | h
      · exact hS f (List.mem_filter.1 h).1
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h; exact hu g (List.mem_filter.1 hg).1
    have h₂ : ∀ f ∈ S.musts e.1, f ∈ U := fun f hf => by
      rcases List.mem_append.1 hf with h | h
      · exact hS' f (List.mem_filter.1 h).1
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 h; exact hu g (List.mem_filter.1 hg).1
    have hlt := room_lt h (hg _) h₁ fun S hS => (hi _ S hS).2
    refine ⟨fun u S'' hS'' => ?_, ?_⟩
    · rw [Tab.at_set he] at hS''
      split at hS''
      · cases hS''
        cases ho : acc.1.at e.2 with
        | none =>
          rw [ho] at h; cases h
          exact ⟨fun f hf => h₁ f (Tree.list_ofList hf), fun f hf => h₂ f (Tree.list_ofList hf)⟩
        | some S₀ =>
          rw [ho] at h
          simp only [Facts.meet] at h
          split at h
          · cases h
          · cases h
            exact ⟨fun f hf => (Tree.list_adds (hg _ _ ho).1 hf).elim (fun h => h₁ f (List.mem_filter.1 h).1) ((hi _ _ ho).1 f),
              fun f hf => (hi _ _ ho).2 f (List.mem_filter.1 (Tree.list_ofList hf)).1⟩
      · exact hi u S'' hS''
    · have hs := sum_set (l := acc.1.map (Ern.ControlFlow.room U)) (v := e.2) (x := Ern.ControlFlow.room U (some S'))
        (by simpa using he)
      have hr : (acc.1.map (Ern.ControlFlow.room U)).getD e.2 0 = Ern.ControlFlow.room U (acc.1.at e.2) := by
        unfold Tab.at
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem he]
        rfl
      rw [hr] at hs
      simp only [Tab.room, List.map_set, List.length_cons]
      omega

theorem pushes_room {U : List Atom} {S : Facts} (hg₀ : S.Good) (hS : ∀ f ∈ S.may.list, f ∈ U) (hS' : ∀ f ∈ S.must.list, f ∈ U) :
    ∀ {es : List (Eff × Nat)} {acc : Tab × List Nat}, acc.1.Good → acc.1.In U → (∀ e ∈ es, e.2 < acc.1.length) →
      (∀ e ∈ es, ∀ g ∈ e.1.gain, g.1 ∈ U) → (es.foldl (push S) acc).1.In U ∧
        (es.foldl (push S) acc).1.room U + (es.foldl (push S) acc).2.length ≤ acc.1.room U + acc.2.length
  | [], _, _, hi, _, _ => ⟨hi, Nat.le_refl _⟩
  | e :: es, acc, hg, hi, he, hu => by
    obtain ⟨h₁, h₂⟩ := push_room hS hS' hg hi (he e (List.mem_cons_self ..)) (hu e (List.mem_cons_self ..))
    obtain ⟨g₁, g₂, -⟩ := push_spec hg₀ hg (he e (List.mem_cons_self ..))
    obtain ⟨h₃, h₄⟩ := pushes_room hg₀ hS hS' (es := es) g₁ h₁ (fun e' h => g₂.1 ▸ he e' (List.mem_cons_of_mem _ h))
      fun e' h => hu e' (List.mem_cons_of_mem _ h)
    exact ⟨h₃, Nat.le_trans h₄ h₂⟩

theorem length_queue {rk : Nat → Nat} {v : Nat} : ∀ {l : List Nat}, (queue rk v l).length ≤ l.length + 1
  | [] => by simp [queue]
  | u :: l => by
    unfold queue
    split
    · simp
    · split
      · simp
      · have := length_queue (rk := rk) (v := v) (l := l); simp only [List.length_cons]; omega

theorem length_queues {rk : Nat → Nat} {us : List Nat} : ∀ {l : List Nat},
    (us.foldl (fun l u => queue rk u l) l).length ≤ us.length + l.length := by
  induction us with
  | nil => intro l; simp
  | cons u us ih =>
    intro l
    have := ih (l := queue rk u l)
    have := length_queue (rk := rk) (v := u) (l := l)
    simp only [List.foldl_cons, List.length_cons]; omega

/-- The worklist ends (B3.6.5): the atoms are those of the table and of the effects, so the states have a finite height. -/
theorem run_total {D : Edges} {rk : Nat → Nat} {U : List Atom} (hu : ∀ v, ∀ e ∈ D.getD v [], ∀ g ∈ e.1.gain, g.1 ∈ U) :
    ∀ {n : Nat} {T : Tab} {todo : List Nat}, T.Good → T.In U → D.Wf T.length → T.room U + todo.length ≤ n →
      ∃ T', run D rk n T todo = some T'
  | n, T, [], _, _, _, _ => ⟨T, by cases n <;> rfl⟩
  | 0, _, _ :: _, _, _, _, h => by simp at h
  | n + 1, T, v :: todo, hg, hi, hw, h => by
    simp only [List.length_cons] at h
    unfold run
    split
    · exact run_total hu hg hi hw (by omega)
    · rename_i S hv
      obtain ⟨h₁, h₂, -⟩ := pushes_spec (acc := (T, [])) (hg v S hv) hg (hw v)
      obtain ⟨h₃, h₄⟩ := pushes_room (acc := (T, [])) (hg v S hv) (hi v S hv).1 (hi v S hv).2 hg hi (hw v) (hu v)
      have := length_queues (rk := rk) (us := (List.foldl (push S) (T, []) (D.getD v [])).2) (l := todo)
      simp only [List.length_nil] at h₄
      exact run_total hu h₁ h₃ (h₂.1 ▸ hw) (by omega)

/-! ### The computation on a graph -/

namespace FSys

section
variable {V : Type} [DecidableEq V] (Y : FSys V)

/-- The edges out of the nodes `R`, by index. -/
def edges (R : List V) : Edges := R.map fun v => (Y.succ v).map fun e => (Y.eff v e.1, R.idxOf e.2)

/-- The table of the start: the state of the entry at the first node (B3.6.5). -/
def start (R : List V) : Tab :=
  (List.replicate R.length none).set (R.idxOf Y.first) (some ⟨Tree.ofList Y.entry, Tree.ofList Y.entry⟩)

/-- The least solution (B3.6.5), with the nodes of the graph and at most `n` steps of each computation. -/
def solve (n : Nat) : Option (List V × Tab) :=
  (explore (fun v => (Y.succ v).map (·.2)) n [] [Y.first]).bind fun R =>
    let D := Y.edges R
    let i := R.idxOf Y.first
    let o := (dfs D (R.length + 1) ([], []) i).2
    (run D (fun v => o.idxOf v) n (Y.start R) [i]).map fun T => (R, T)

variable {Y}

theorem mem_edges {R : List V} {i : Nat} {e : Eff × Nat} : e ∈ (Y.edges R).getD i [] ↔
    ∃ v, R[i]? = some v ∧ ∃ x ∈ Y.succ v, e = (Y.eff v x.1, R.idxOf x.2) := by
  unfold edges
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases R[i]? with
  | none => simp
  | some v => simp [eq_comm]

theorem getElem?_idxOf {R : List V} {v : V} (h : v ∈ R) : R[R.idxOf v]? = some v := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]

omit [DecidableEq V] in
theorem entry_state {f : Atom} {b : Bool} :
    (Facts.mk (Tree.ofList Y.entry) (Tree.ofList Y.entry)).state f b ↔ Y.init f b := by
  have h := Tree.has_ofList (l := Y.entry) (f := f)
  unfold Facts.state Facts.poss init
  by_cases hf : f ∈ Y.entry
  · rw [h.2 hf, decide_eq_true hf]; cases b <;> simp
  · rw [Bool.eq_false_iff.2 (fun e => hf (h.1 e)), decide_eq_false hf]; cases b <;> simp

section
variable {R : List V} (hR : ∀ v, v ∈ R ↔ Y.Reached v)
include hR

theorem edges_wf : (Y.edges R).Wf (Y.start R).length := fun i e he => by
  obtain ⟨v, hv, x, hx, rfl⟩ := mem_edges.1 he
  simp only [start, List.length_set, List.length_replicate]
  exact List.idxOf_lt_length_of_mem ((hR _).2 (((hR v).1 (List.mem_of_getElem? hv)).step (List.mem_map.2 ⟨x, hx, rfl⟩)))

theorem start_at {i : Nat} : (Y.start R).at i = if i = R.idxOf Y.first then
    some ⟨Tree.ofList Y.entry, Tree.ofList Y.entry⟩ else none := by
  have h : R.idxOf Y.first < (List.replicate R.length (none : Option Facts)).length := by
    rw [List.length_replicate]; exact List.idxOf_lt_length_of_mem ((hR _).2 .start)
  rw [start, Tab.at_set h]
  split
  · rfl
  · unfold Tab.at; rw [List.getElem?_replicate]; split <;> rfl

theorem start_good : (Y.start R).Good := fun i S hS => by
  rw [start_at hR] at hS
  split at hS <;> cases hS
  exact Facts.good_ofLists

theorem start_state {i : Nat} {f : Atom} {b : Bool} (h : stateOf ((Y.start R).at i) f b) :
    i = R.idxOf Y.first ∧ Y.init f b := by
  rw [start_at hR] at h
  split at h
  · rename_i hi
    exact ⟨hi, entry_state.1 h⟩
  · cases h

end

/-- The table is the least solution (B3.6.5): the state of each reached node, and no other. -/
theorem solve_iff {n : Nat} {R : List V} {T : Tab} (h : Y.solve n = some (R, T)) : (∀ v, v ∈ R ↔ Y.Reached v) ∧
    ∀ v, Y.Reached v → ∃ S, T.at (R.idxOf v) = some S ∧ ∀ f b, S.state f b ↔ Y.Flows v f b := by
  unfold solve at h
  obtain ⟨R', hR', h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T', hT, h⟩ := Option.map_eq_some_iff.1 h
  cases h
  have hR : ∀ v, v ∈ R ↔ Y.Reached v := explore_iff hR'
  refine ⟨hR, ?_⟩
  have hat : ∀ {v}, Y.Reached v → R[R.idxOf v]? = some v := fun h => getElem?_idxOf ((hR _).2 h)
  obtain ⟨h₁, h₂, h₃⟩ := run_spec (A := fun i f b => ∃ v, R[i]? = some v ∧ Y.Reached v ∧ Y.Flows v f b)
    (fun i e he f b h => by
      obtain ⟨v, hv, x, hx, rfl⟩ := mem_edges.1 he
      have hr := (hR v).1 (List.mem_of_getElem? hv)
      have hr' : Y.Reached x.2 := hr.step (List.mem_map.2 ⟨x, hx, rfl⟩)
      refine ⟨x.2, hat hr', hr', Y.flows_closed.edge v hr x hx f b (AState.step_mono (fun f b h => ?_) _ f b h)⟩
      obtain ⟨v', hv', -, h⟩ := h
      rw [hv] at hv'; cases hv'; exact h)
    hT (start_good hR) (edges_wf hR) (fun i => by
      by_cases hi : i = R.idxOf Y.first
      · exact .inl (by simp [hi])
      · exact .inr fun S hS => by rw [start_at hR, ite_eq_right hi] at hS; cases hS)
    fun i f b h => by
      obtain ⟨rfl, h'⟩ := start_state hR h
      exact ⟨Y.first, hat .start, .start, Y.flows_closed.entry f b h'⟩
  have hs : ∀ {v}, Y.Reached v → ∃ S, T.at (R.idxOf v) = some S := fun {v} hv => by
    induction hv with
    | start => exact Option.isSome_iff_exists.1 ((h₁.2 _).2 (by rw [start_at hR, ite_eq_left rfl]; rfl))
    | @step u w hu hw ih =>
      obtain ⟨S, hS⟩ := ih
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw
      exact Option.isSome_iff_exists.1 (h₂ _ S hS _ (mem_edges.2 ⟨u, hat hu, x, hx, rfl⟩)).1
  have hc : Y.Closed fun v f b => Y.Reached v → stateOf (T.at (R.idxOf v)) f b := by
    refine ⟨fun f b h _ => (h₁.2 _).1 f b ?_, fun v hv x hx f b h _ => ?_⟩
    · rw [start_at hR, ite_eq_left rfl]
      exact entry_state.2 h
    · obtain ⟨S, hS⟩ := hs hv
      refine (h₂ _ S hS _ (mem_edges.2 ⟨v, hat hv, x, hx, rfl⟩)).2 f b (AState.step_mono (fun f b h => ?_) _ f b h)
      have := h hv
      rw [hS] at this
      exact this
  intro v hv
  obtain ⟨S, hS⟩ := hs hv
  refine ⟨S, hS, fun f b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨v', hv', -, h⟩ := h₃ (R.idxOf v) f b (by rw [hS]; exact h)
    rw [hat hv] at hv'; cases hv'; exact h
  · have := Y.flows_least hc v f b h hv
    rw [hS] at this
    exact this

theorem solve_mono {n m : Nat} {r : List V × Tab} (h : Y.solve n = some r) (hm : n ≤ m) : Y.solve m = some r := by
  unfold solve at h ⊢
  obtain ⟨R, hR, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨T, hT, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [explore_mono hR hm, Option.bind_some]
  exact congrArg (Option.map fun T => (R, T)) (run_mono hT hm)

/-- The computation ends (B3.6.5), if the graph has finitely many reached nodes: no bound on the iterations is part of the
judgment. -/
theorem solve_total (hf : Bounded Y.Reached) : ∃ n r, Y.solve n = some r := by
  obtain ⟨n, R, hn⟩ := explore_total (next := fun v => (Y.succ v).map (·.2)) (Q := Y.Reached)
    (fun v hv u hu => hv.step hu) hf (todo := [Y.first]) fun v hv => by
      rw [List.mem_singleton.1 hv]; exact .start
  have hR : ∀ v, v ∈ R ↔ Y.Reached v := explore_iff hn
  let U := Y.entry ++ R.flatMap fun v => (Y.succ v).flatMap fun e => (Y.eff v e.1).gain.map (·.1)
  have hU : ∀ v, ∀ e ∈ (Y.edges R).getD v [], ∀ g ∈ e.1.gain, g.1 ∈ U := fun i e he g hg => by
    obtain ⟨v, hv, x, hx, rfl⟩ := mem_edges.1 he
    exact List.mem_append_right _ (List.mem_flatMap.2 ⟨v, List.mem_of_getElem? hv, List.mem_flatMap.2
      ⟨x, hx, List.mem_map.2 ⟨g, hg, rfl⟩⟩⟩)
  let i := R.idxOf Y.first
  let o := (dfs (Y.edges R) (R.length + 1) ([], []) i).2
  let m := (Y.start R).room U + 1
  have hi : (Y.start R).In U := fun j S hS => by
    rw [start_at hR] at hS
    split at hS <;> cases hS
    exact ⟨fun f hf => List.mem_append_left _ (Tree.list_ofList hf), fun f hf => List.mem_append_left _ (Tree.list_ofList hf)⟩
  obtain ⟨T, hT⟩ := run_total (rk := fun v => o.idxOf v) hU (n := max n m) (todo := [i]) (start_good hR) hi (edges_wf hR)
    (Nat.le_max_right _ _)
  exact ⟨max n m, (R, T), by
    unfold solve
    rw [explore_mono hn (Nat.le_max_left _ _), Option.bind_some]
    exact congrArg (Option.map fun T => (R, T)) hT⟩

end

end FSys

/-! ## The static judgment of a plan (B3.6.6) -/

section
variable {Θ : Contracts} {X : Type}

/-- The part of a plan at a position, as `Skel.sub`. -/
def Plan.sub : Plan Θ X → Nat → Option (Plan Θ X)
  | p, 0 => some p
  | .op _ _ p q, i + 1 | .seq p q, i + 1 | .cond _ p q, i + 1 | .edge _ p q, i + 1 =>
      if i < p.skel.size then p.sub i else q.sub (i - p.skel.size)
  | .loop p, i + 1 | .block _ _ p, i + 1 | .scope _ p, i + 1 | .register _ p, i + 1 => p.sub i
  | .skip, _ + 1 | .exit _ _, _ + 1 | .trap, _ + 1 | .intro _ _, _ + 1 | .call _, _ + 1 | .launch _ _, _ + 1 => none

/-- The operation of a position, and the operand that a condition tests. -/
def Plan.headAt (p : Plan Θ X) (i : Nat) : Option (Head Θ X) := match p.sub i with
  | some (.op h _ _ _) => some h
  | _ => none
def Plan.testAt (p : Plan Θ X) (i : Nat) : Option Opd := match p.sub i with
  | some (.cond t _ _) => some t
  | _ => none

variable (Γ : Decls) (G : Rules) (p : Plan Θ X)

/-- The forward equations of a plan (B3.6.3–5): its control graph, with the announced effects. -/
def Plan.flow : FSys Node where
  first := p.skel.first
  succ := p.skel.succ
  eff := edgeEff Γ p.skel G p.headAt
  entry := G.entry

/-- The obligations of a node of the plan. -/
def Plan.obls (n : Node) : List Obl := oblsAt Γ p.skel G p.headAt p.testAt n

/-- The static judgment of a plan (B3.6.6): on the least solution of the forward equations, every obligation of every
reached node is guaranteed. A node keeps its successors whether its obligations hold or not (B3.6.3). -/
def Static : Prop := ∀ n, (p.flow Γ G).Reached n → ∀ c ∈ p.obls Γ G n, c.2.Must ((p.flow Γ G).Flows n)

/-- The obligations that are not guaranteed, by node, on a table of states. -/
def Plan.unmet (r : List Node × Tab) : List (Node × Clause) :=
  r.1.flatMap fun n => match r.2.at (r.1.idxOf n) with
    | some S => ((p.obls Γ G n).filter fun c => c.2.chk S false).map fun c => (n, c.1)
    | none => []

/-- The obligations that are not guaranteed, computed with at most `n` steps of each computation. -/
def Plan.check (n : Nat) : Option (List (Node × Clause)) := ((p.flow Γ G).solve n).map (p.unmet Γ G)

variable {Γ G p}

theorem Plan.mem_unmet {n : Nat} {l : List (Node × Clause)} (h : p.check Γ G n = some l) {v : Node} {c : Clause} :
    (v, c) ∈ l ↔ (p.flow Γ G).Reached v ∧ ∃ φ, (c, φ) ∈ p.obls Γ G v ∧ ¬ φ.Must ((p.flow Γ G).Flows v) := by
  obtain ⟨⟨R, T⟩, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨hR, hT⟩ := FSys.solve_iff hr
  have hm : ∀ {v S}, (∀ f b, S.state f b ↔ (p.flow Γ G).Flows v f b) → ∀ φ : Query,
      φ.chk S false = true ↔ ¬ φ.Must ((p.flow Γ G).Flows v) := fun h φ => by
    rw [Query.chk_iff, Query.Must, Classical.not_not]
    exact ⟨Query.may_mono fun f b => (h f b).1, Query.may_mono fun f b => (h f b).2⟩
  simp only [unmet, List.mem_flatMap]
  constructor
  · rintro ⟨w, hw, h₁⟩
    obtain ⟨S, hS, hf⟩ := hT w ((hR w).1 hw)
    rw [hS] at h₁
    obtain ⟨⟨c', φ⟩, h₂, e⟩ := List.mem_map.1 h₁
    cases e
    exact ⟨(hR _).1 hw, φ, (List.mem_filter.1 h₂).1, (hm hf φ).1 (List.mem_filter.1 h₂).2⟩
  · rintro ⟨hv, φ, h, hn⟩
    obtain ⟨S, hS, hf⟩ := hT v hv
    refine ⟨v, (hR v).2 hv, ?_⟩
    rw [hS]
    exact List.mem_map.2 ⟨(c, φ), List.mem_filter.2 ⟨h, (hm hf φ).2 hn⟩, rfl⟩

/-- The computed verdict is the static judgment (B3.6.6), whether it accepts or refuses. -/
theorem Plan.check_iff {n : Nat} {l : List (Node × Clause)} (h : p.check Γ G n = some l) : l = [] ↔ Static Γ G p := by
  constructor
  · rintro rfl v hv ⟨c, φ⟩ hc
    exact Classical.byContradiction fun hn => by cases (mem_unmet h (v := v) (c := c)).2 ⟨hv, φ, hc, hn⟩
  · intro hs
    refine List.eq_nil_iff_forall_not_mem.2 fun ⟨v, c⟩ hv => ?_
    obtain ⟨hr, φ, hc, hn⟩ := (mem_unmet h).1 hv
    exact hn (hs v hr _ hc)

theorem Plan.check_mono {n m : Nat} {l : List (Node × Clause)} (h : p.check Γ G n = some l) (hm : n ≤ m) :
    p.check Γ G m = some l := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [check, FSys.solve_mono hr hm]; rfl

/-- The computation of the verdict ends for every plan (B3.6.5): its control graph is finite (B3.2.1). -/
theorem Plan.check_total (Γ : Decls) (G : Rules) (p : Plan Θ X) : ∃ n l, p.check Γ G n = some l := by
  obtain ⟨n, r, h⟩ := FSys.solve_total (Y := p.flow Γ G) p.skel.reached_bounded
  exact ⟨n, _, by rw [check, h]; rfl⟩

end

end Ern.ControlFlow
