import Ern.TypeSystem.Layout
import Ern.ControlFlow.Channel
import Ern.ControlFlow.Structured

/-!
# The units of the storage (TS-014)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.1.md`, TS-014, with TS-007; `specs/ERN_Control_Flow_Specification_v0.1.md` B2.1.3–5, B2.2.1 and B2.8.1.

* `LaidOut`: the unit of a `Layout` has the shape of a form, and its `parts` are the positions of the paths that its names designate;
* `LaidOut.valid`, `LaidOut.apart`: each name has one valid position, and two names of distinct paths have distinct ones: two bindings cannot be aliases by construction;
* `LaidOut.decl`: the scope of the plan keeps the identity, the unit and the positions, and each end that the layout designates at a departure and a position;
* `pos_append`, `unit_corr`: the correspondence of an O4 between two parts of the same form keeps the paths;
* `end_accounts`, `free_accounts`: a legal O12 or O13 accounts for the contents of each storage that dies with it, whatever the initialization of the owner is (TS-015, TS-032).
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {κ : Option LeafTy → Nat} {f : Form} {ν : List (Nat × List Nat)} {L : Layout} {u : UnitDecl}

/-- **The layout realizes the form `f`, with the names `ν`** (TS-014): its unit has the shape of `f`; each internal name `x` is given with its path `p`, and its part is the position of `p`; and a name is given once. -/
structure LaidOut (κ : Option LeafTy → Nat) (f : Form) (ν : List (Nat × List Nat)) (L : Layout) (u : UnitDecl) : Prop where
  unit : L.unit = some u
  shape : u.shape = f.shape κ
  parts : u.parts = ν.map fun e => (e.1, (f.pos e.2).getD 0)
  names : (ν.map (·.1)).Nodup
  paths : ∀ e ∈ ν, (f.pos e.2).isSome = true

/-- A name that is given once has one path. -/
private theorem one_path {x : Nat} {p q : List Nat} : ∀ {l : List (Nat × List Nat)}, (l.map (·.1)).Nodup → (x, p) ∈ l → (x, q) ∈ l → p = q
  | e :: l, hl, hp, hq => by
    obtain ⟨h₁, h₂⟩ := List.nodup_cons.1 hl
    rcases List.mem_cons.1 hp with h | h <;> rcases List.mem_cons.1 hq with h' | h'
    · rw [← h'] at h; exact (Prod.mk.inj h).2
    · exact absurd (List.mem_map.2 ⟨_, h', by rw [← h]⟩) h₁
    · exact absurd (List.mem_map.2 ⟨_, h, by rw [← h']⟩) h₁
    · exact one_path h₂ h h'

/-- A part of the unit is the position of the path of its name. -/
theorem LaidOut.path (h : LaidOut κ f ν L u) {x k : Nat} (hx : (x, k) ∈ u.parts) : ∃ p, (x, p) ∈ ν ∧ f.pos p = some k := by
  rw [h.parts] at hx
  obtain ⟨⟨y, p⟩, hp, e⟩ := List.mem_map.1 hx
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (h.paths _ hp)
  cases e
  exact ⟨p, hp, by rw [show f.pos p = some j from hj]; rfl⟩

/-- **Each name has one position, and it is valid** (TS-014: "Give each internal name a unique valid position"). -/
theorem LaidOut.valid (h : LaidOut κ f ν L u) {x k : Nat} (hx : (x, k) ∈ u.parts) : k < u.shape.length ∧ ∀ k', (x, k') ∈ u.parts → k' = k := by
  obtain ⟨p, hp, hk⟩ := h.path hx
  refine ⟨by rw [h.shape, f.shape_length]; exact f.pos_lt p k hk, fun k' hx' => ?_⟩
  obtain ⟨q, hq, hk'⟩ := h.path hx'
  obtain rfl := one_path h.names hp hq
  rw [hk] at hk'; cases hk'; rfl

/-- **Two names of distinct paths have distinct positions** (TS-014: "Independent bindings cannot alias by construction"). -/
theorem LaidOut.apart (h : LaidOut κ f ν L u) {x y k : Nat} {p q : List Nat} (hx : (x, p) ∈ ν) (hy : (y, q) ∈ ν) (hxk : (x, k) ∈ u.parts) (hyk : (y, k) ∈ u.parts) : p = q := by
  obtain ⟨p', hp', hk⟩ := h.path hxk
  obtain ⟨q', hq', hk'⟩ := h.path hyk
  rw [one_path h.names hx hp', one_path h.names hy hq']
  exact f.pos_inj _ _ _ hk hk'

/-- **The scope of the plan realizes the layout** (TS-014: "Associate its identity, optional unit and ends with the prescribed departure and position pairs"; B2.2.1, B2.8.1): it has its identity, its unit at the same positions, whose names are the variables of the layout names, and the ends that the layout designates at each departure and position. -/
theorem LaidOut.decl (h : LaidOut κ f ν L u) (J : Nat) (r : Bool) (xs : List Nat) : (L.decl J r xs).id = L.id ∧
    (∃ v, (L.decl J r xs).unit = some v ∧ v.prov = u.prov ∧ v.owner = u.owner ∧ v.shape = f.shape κ ∧ v.parts = ν.map fun e => (nameVar e.1, (f.pos e.2).getD 0)) ∧
    ∀ x p, ∀ e ∈ L.endsAt x p, e ∈ (L.decl J r xs).endsAt (x.way J) p := by
  refine ⟨rfl, ⟨{ u with parts := u.parts.map fun p => (nameVar p.1, p.2) }, by unfold Layout.decl; rw [h.unit]; rfl, rfl, rfl, h.shape, ?_⟩, fun x p e he => ?_⟩
  · show u.parts.map _ = _
    rw [h.parts, List.map_map]; rfl
  · obtain ⟨⟨⟨y, q⟩, e'⟩, hm, rfl⟩ := List.mem_map.1 he
    obtain ⟨hm, hq⟩ := List.mem_filter.1 hm
    cases of_decide_eq_true hq
    exact List.mem_map.2 ⟨((x.way J, p), e'), List.mem_filter.2 ⟨List.mem_map.2 ⟨_, hm, rfl⟩, by simp⟩, rfl⟩

/-! ## The paths along a correspondence (TS-007, TS-014) -/

mutual
/-- The position of a path in a part is the position of this part, then that of the rest of the path in it. -/
theorem pos_append : ∀ (f : Form) (p q : List Nat) (j : Nat) (g : Form), f.pos p = some j → f.at p = some g → f.pos (p ++ q) = (g.pos q).map (j + ·)
  | f, [], q, j, g, h, hg => by
    rw [f.pos_nil] at h; rw [f.at_nil] at hg; cases h; cases hg
    cases h : f.pos q <;> simp [h]
  | .leaf _, _ :: _, _, _, _, h, _ => by cases h
  | .node fs, i :: p, q, j, g, h, hg => by
    simp only [Form.pos] at h
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    simp only [List.cons_append, Form.pos]
    rw [poss_append fs i p q k g hk (by simpa only [Form.at] using hg)]
    cases g.pos q <;> simp <;> omega
theorem poss_append : ∀ (fs : List Form) (i : Nat) (p q : List Nat) (j : Nat) (g : Form), Form.poss fs i p = some j → Form.ats fs i p = some g → Form.poss fs i (p ++ q) = (g.pos q).map (j + ·)
  | [], _, _, _, _, _, h, _ => by cases h
  | f :: _, 0, p, q, j, g, h, hg => by
    simp only [Form.poss] at h ⊢; simp only [Form.ats] at hg
    exact pos_append f p q j g h hg
  | f :: fs, i + 1, p, q, j, g, h, hg => by
    simp only [Form.poss] at h ⊢; simp only [Form.ats] at hg
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [poss_append fs i p q k g hk hg]
    cases g.pos q <;> simp <;> omega
end

/-- The rank of an element in a list without repetition. -/
private theorem posIn_range {φ : Nat → Nat} {n m : Nat} (hφ : ∀ i < n, φ i = φ m → i = m) (hm : m < n) : posIn (φ m) ((List.range n).map φ) = m := by
  have key : ∀ (k b : Nat), b ≤ m → m < b + k → posIn (φ m) ((List.range' b k).map φ) = m - b := by
    intro k
    induction k with
    | zero => intro b h₁ h₂; omega
    | succ k ih =>
      intro b h₁ h₂
      simp only [List.range'_succ, List.map_cons, posIn]
      split
      · rename_i e; rw [hφ b (by omega) e]; omega
      · rename_i e
        have : b ≠ m := fun h => e (by rw [h])
        rw [ih (b + 1) (by omega) (by omega)]; omega
  rw [List.range_eq_range']
  simpa using key n 0 (Nat.zero_le _) (by omega)

/-- **The correspondence of an O4 keeps the paths** (TS-014: "preserved under child traversal and transfer correspondence"; S1 §63.2). The forms `f` and `f'` are placed at `b` and `b'`, and their parts at the paths `p` and `p'` have one form `g`: the correspondent of the part of `g` at the path `q` is the part of the destination at the same
path. So the phase leaf of a resource keeps its role when it moves. -/
theorem unit_corr {f' g : Form} {P : List Place} {b b' : Nat} (hg : Grafted P b (f.shape κ)) (hg' : Grafted P b' (f'.shape κ)) {p p' : List Nat} {j j' : Nat} (hp : f.pos p = some j) (hp' : f'.pos p' = some j') (ha : f.at p = some g)
    (ha' : f'.at p' = some g) : ∀ (q : List Nat) (k : Nat), g.pos q = some k → corr P (b + j) (b' + j') (b + j + k) = some (b' + j' + k) := by
  have step : ∀ (n : Nat) (q : List Nat) (k : Nat), q.length = n → g.pos q = some k → corr P (b + j) (b' + j') (b + j + k) = some (b' + j' + k) := by
    intro n
    induction n with
    | zero =>
      intro q k hn hq
      obtain rfl := List.eq_nil_of_length_eq_zero hn
      rw [g.pos_nil] at hq; cases hq; exact corr_src ..
    | succ n ih =>
      intro q k hn hq
      rcases List.eq_nil_or_concat q with rfl | ⟨q, i, rfl⟩
      · cases hn
      rw [List.concat_eq_append] at hq hn
      have hq₀ : (g.pos q).isSome := by
        cases h : g.pos q with
        | some => rfl
        | none =>
          have h₁ := (Form.shape_root (κ := κ) (g.pos_lt _ _ hq)).1 ((Form.shape_up hq).trans h)
          rw [h₁, ← g.pos_nil] at hq
          exact absurd (g.pos_inj _ _ 0 (hq.trans g.pos_nil) g.pos_nil) (by simp)
      obtain ⟨k₀, hk₀⟩ := Option.isSome_iff_exists.1 hq₀
      have hlt := g.pos_lt_child q i k₀ k hk₀ hq
      have e₁ : ∀ r, f.pos (p ++ r) = (g.pos r).map (j + ·) := fun r => pos_append f p r j g hp ha
      have e₂ : ∀ r, f'.pos (p' ++ r) = (g.pos r).map (j' + ·) := fun r => pos_append f' p' r j' g hp' ha'
      have hk₁ : f.pos (p ++ q) = some (j + k₀) := by rw [e₁, hk₀]; rfl
      have hk₂ : f'.pos (p' ++ q) = some (j' + k₀) := by rw [e₂, hk₀]; rfl
      have hk₃ : f.pos ((p ++ q) ++ [i]) = some (j + k) := by rw [List.append_assoc, e₁, hq]; rfl
      have hpar : parentOf P (b + j + k) = some (b + j + k₀) := by
        have := hg.parent (j + k) (by rw [f.shape_length]; exact f.pos_lt _ _ hk₃)
        rw [Form.shape_up hk₃, hk₁] at this
        rw [Nat.add_assoc, this, Nat.add_assoc]; rfl
      obtain ⟨n₁, h₁, hc₁⟩ := grafted_kids hg hk₁
      obtain ⟨n₂, h₂, hc₂⟩ := grafted_kids hg' hk₂
      have hi₁ : i < n₁ := (h₁ i).2 (by rw [hk₃]; rfl)
      have hi₂ : i < n₂ := (h₂ i).2 (by rw [List.append_assoc, e₂, hq]; rfl)
      rw [corr_step (by omega) hpar (by omega), ih q k₀ (by simpa using hn) hk₀, Option.bind_some, Nat.add_assoc b j k₀, hc₁, Nat.add_assoc b' j' k₀, hc₂]
      have hφ : (fun i => b + (f.pos ((p ++ q) ++ [i])).getD 0) i = b + j + k := by show b + _ = _; rw [hk₃]; simp [Nat.add_assoc]
      have hr : posIn (b + j + k) ((List.range n₁).map fun i => b + (f.pos ((p ++ q) ++ [i])).getD 0) = i := by
        rw [← hφ]
        refine posIn_range (φ := fun i => b + (f.pos ((p ++ q) ++ [i])).getD 0) (fun m hm e => ?_) hi₁
        obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 ((h₁ m).1 hm)
        simp only [ha, hk₃, Option.getD_some] at e
        have := f.pos_inj _ _ _ ha (by rw [hk₃]; congr 1; omega)
        simpa using this
      rw [hr, List.getElem?_map, List.getElem?_range hi₂]
      simp only [Option.map_some, List.append_assoc, e₂, hq, Option.getD_some]
      rw [Nat.add_assoc]
  exact fun q k hq => step q.length q k rfl hq

/-! ## The storages that an end kills (TS-015, TS-032) -/

section
variable {Θ : Contracts} {st : Shared} {c p q : Nat}

/-- **A legal O12 accounts for each storage that the value owns** (TS-015: "Inventory live owned storage independently of the owner's initialization"; B2.3.2): the contents of this storage are admissible at this end. No premise speaks of the initialization of the owner. -/
theorem end_accounts (h : Legal c (.endV p : Demand Θ) st) (hq : st.S.flat.Usable q) (ho : OwnedIn st.S.P p q) : Θ.EndAdmissible ⟨c, st⟩ (partAt st q) (.endV p) :=
  h.2.2 q (List.mem_range.2 hq.lt) (.inr ⟨hq, fun hu => by
    have := EndFree.dead_false hu
    rw [show (effS st.S c (.endV p : Demand Θ) .none).flat.dead q = (st.S.dead q || decide (OwnedIn st.S.P p q)) from rfl] at this
    simp [ho] at this⟩)

/-- A legal O13 accounts for each place of the unit and for each storage that one of them owns. -/
theorem free_accounts {a : Nat} (h : Legal c (.free p a : Demand Θ) st) (hq : st.S.flat.Usable q) (ho : FreedPlace st.S.P p q) : Θ.EndAdmissible ⟨c, st⟩ (partAt st q) (.free p) :=
  h.2.2 q (List.mem_range.2 hq.lt) (.inr ⟨hq, fun hu => by
    have := EndFree.dead_false hu
    rw [show (effS st.S c (.free p a : Demand Θ) .none).flat.dead q = (st.S.dead q || decide (FreedPlace st.S.P p q)) from rfl, decide_eq_true ho, Bool.or_true] at this
    cases this⟩)

end

end Ern.TypeSystem
