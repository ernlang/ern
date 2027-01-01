/-!
# Least solutions on finite graphs

Two finite computations, with the inductive predicates that they decide:

* `Reach`, the vertices reached from a start, and `explore`;
* `Least`, the least set of requirements and suspensions of a system of demands (`Sys`), and `solve`.

The predicates are the reference: the functions compute them, and a computation that runs out of fuel has no result.
The clauses that these systems transcribe are cited where the systems are built (`Ern.ControlFlow.Demand`).
-/

namespace Ern.ControlFlow

/-! ## Reachability -/

section
variable {V : Type}

/-- The vertices reached from `v₀`. -/
inductive Reach (next : V → List V) (v₀ : V) : V → Prop where
  | start : Reach next v₀ v₀
  | step {v v' : V} : Reach next v₀ v → v' ∈ next v → Reach next v₀ v'

variable [DecidableEq V]

/-- The exploration from the vertices `todo`, the vertices `seen` being done. -/
def explore (next : V → List V) : Nat → List V → List V → Option (List V)
  | _, seen, [] => some seen
  | 0, _, _ :: _ => none
  | n + 1, seen, v :: todo =>
      if v ∈ seen then explore next n seen todo else explore next n (v :: seen) (next v ++ todo)

theorem explore_sound {next : V → List V} {Q : V → Prop} (hQ : ∀ v, Q v → ∀ u ∈ next v, Q u) :
    ∀ {n : Nat} {seen todo R : List V},
    explore next n seen todo = some R → (∀ v ∈ seen, Q v) → (∀ v ∈ todo, Q v) → ∀ v ∈ R, Q v
  | _, _, [], _, h, hs, _ => by simp only [explore, Option.some.injEq] at h; exact h ▸ hs
  | 0, _, _ :: _, _, h, _, _ => by cases h
  | n + 1, seen, v :: todo, R, h, hs, ht => by
    have hv := ht v (List.mem_cons_self ..)
    have ht' : ∀ u ∈ todo, Q u := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    simp only [explore] at h
    split at h
    · exact explore_sound hQ h hs ht'
    · refine explore_sound hQ h (fun u hu => ?_) (fun u hu => ?_)
      · rcases List.mem_cons.1 hu with rfl | hu
        · exact hv
        · exact hs u hu
      · rcases List.mem_append.1 hu with hu | hu
        · exact hQ _ hv _ hu
        · exact ht' u hu

theorem explore_closed {next : V → List V} : ∀ {n : Nat} {seen todo R : List V},
    explore next n seen todo = some R → (∀ v ∈ seen, ∀ u ∈ next v, u ∈ seen ∨ u ∈ todo) →
    (∀ v, v ∈ seen ∨ v ∈ todo → v ∈ R) ∧ ∀ v ∈ R, ∀ u ∈ next v, u ∈ R
  | _, _, [], _, h, hc => by
    simp only [explore, Option.some.injEq] at h
    subst h
    exact ⟨fun v hv => hv.elim id (fun h => by cases h),
      fun v hv u hu => (hc v hv u hu).elim id (fun h => by cases h)⟩
  | 0, _, _ :: _, _, h, _ => by cases h
  | n + 1, seen, v :: todo, R, h, hc => by
    simp only [explore] at h
    split at h
    · rename_i hv
      obtain ⟨h₁, h₂⟩ := explore_closed h (fun w hw u hu => (hc w hw u hu).elim .inl fun h => by
        rcases List.mem_cons.1 h with rfl | h
        · exact .inl hv
        · exact .inr h)
      refine ⟨fun w hw => ?_, h₂⟩
      rcases hw with hw | hw
      · exact h₁ w (.inl hw)
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact h₁ w (.inl hv)
        · exact h₁ w (.inr hw)
    · obtain ⟨h₁, h₂⟩ := explore_closed h (fun w hw u hu => by
        rcases List.mem_cons.1 hw with rfl | hw
        · exact .inr (List.mem_append_left _ hu)
        · rcases hc w hw u hu with h | h
          · exact .inl (List.mem_cons_of_mem _ h)
          · rcases List.mem_cons.1 h with rfl | h
            · exact .inl (List.mem_cons_self ..)
            · exact .inr (List.mem_append_right _ h))
      refine ⟨fun w hw => ?_, h₂⟩
      rcases hw with hw | hw
      · exact h₁ w (.inl (List.mem_cons_of_mem _ hw))
      · rcases List.mem_cons.1 hw with rfl | hw
        · exact h₁ w (.inl (List.mem_cons_self ..))
        · exact h₁ w (.inr (List.mem_append_right _ hw))

theorem explore_nodup {next : V → List V} : ∀ {n : Nat} {seen todo R : List V},
    explore next n seen todo = some R → seen.Nodup → R.Nodup
  | _, _, [], _, h, hs => by simp only [explore, Option.some.injEq] at h; exact h ▸ hs
  | 0, _, _ :: _, _, h, _ => by cases h
  | n + 1, seen, v :: todo, R, h, hs => by
    simp only [explore] at h
    split at h
    · exact explore_nodup h hs
    · rename_i hv; exact explore_nodup h (List.nodup_cons.2 ⟨hv, hs⟩)

/-- A completed exploration gives exactly the vertices that the starting ones reach. -/
theorem explore_from {next : V → List V} {n : Nat} {l R : List V} (h : explore next n [] l = some R) (v : V) :
    v ∈ R ↔ ∃ u ∈ l, Reach next u v := by
  constructor
  · exact explore_sound (Q := fun v => ∃ u ∈ l, Reach next u v) (fun _ ⟨u, hu, hv⟩ _ hw => ⟨u, hu, .step hv hw⟩) h
      (fun _ h => by cases h) (fun u hu => ⟨u, hu, .start⟩) v
  · obtain ⟨h₁, h₂⟩ := explore_closed h (fun _ h => by cases h)
    rintro ⟨u, hu, hv⟩
    induction hv with
    | start => exact h₁ _ (.inr hu)
    | step _ hw ih => exact h₂ _ ih _ hw

theorem explore_iff {next : V → List V} {v₀ : V} {n : Nat} {R : List V} (h : explore next n [] [v₀] = some R) (v : V) :
    v ∈ R ↔ Reach next v₀ v := by simp [explore_from h]

end

/-! ## Requirements and suspensions -/

section
variable {V R : Type}

/-- An edge of a system of demands: its end, the correspondence of the roles that go on along it, and the roles that it
creates. -/
structure Link (V R : Type) where
  dst : V
  map : List (R × R)
  new : List R

/-- A system of demands on the vertices that `vert` selects: at each of them the roles that are required there, the pairs
`(x, y)` such that `x` needs `y`, the pairs `(c, x)` such that `c` stands on the recorded route of `x`, and the edges out
of it. -/
structure Sys (V R : Type) where
  vert : V → Prop
  need : V → List R
  sup : V → List (R × R)
  bars : V → List (R × R)
  links : V → List (Link V R)

/-- The unknowns of a system: a role required at a vertex, and a suspension that has arisen. -/
inductive Fact (V R : Type) where
  | req (v : V) (r : R)
  | arisen (v : V) (c x : R)

/-- The least solution of the equations: requirements go backward along the edges and are closed by the supports; a
suspension arises on the edge that creates `c` if `x` is required after it, goes forward with the two roles, and makes `c`
need `x` where `c` still stands on the route of `x`. -/
inductive Least (S : Sys V R) : Fact V R → Prop where
  | need {v : V} {r : R} : S.vert v → r ∈ S.need v → Least S (.req v r)
  | back {v : V} {e : Link V R} {r r' : R} : S.vert v → e ∈ S.links v → (r, r') ∈ e.map → Least S (.req e.dst r') →
      Least S (.req v r)
  | sup {v : V} {x y : R} : Least S (.req v x) → (x, y) ∈ S.sup v → Least S (.req v y)
  | bar {v : V} {c x : R} : Least S (.req v c) → Least S (.arisen v c x) → (c, x) ∈ S.bars v → Least S (.req v x)
  | arise {v : V} {e : Link V R} {c x : R} : S.vert v → e ∈ S.links v → c ∈ e.new → (c, x) ∈ S.bars e.dst →
      Least S (.req e.dst x) → Least S (.arisen e.dst c x)
  | carry {v : V} {e : Link V R} {c x c' x' : R} : S.vert v → e ∈ S.links v → Least S (.arisen v c x) →
      (c, c') ∈ e.map → (x, x') ∈ e.map → Least S (.arisen e.dst c' x')

/-- A set of facts that satisfies the equations of `S`. -/
structure Solves (S : Sys V R) (F : Fact V R → Prop) : Prop where
  need : ∀ v, S.vert v → ∀ r ∈ S.need v, F (.req v r)
  back : ∀ v, S.vert v → ∀ e ∈ S.links v, ∀ p ∈ e.map, F (.req e.dst p.2) → F (.req v p.1)
  sup : ∀ v, ∀ p ∈ S.sup v, F (.req v p.1) → F (.req v p.2)
  bar : ∀ v, ∀ p ∈ S.bars v, F (.req v p.1) → F (.arisen v p.1 p.2) → F (.req v p.2)
  arise : ∀ v, S.vert v → ∀ e ∈ S.links v, ∀ p ∈ S.bars e.dst, p.1 ∈ e.new → F (.req e.dst p.2) →
    F (.arisen e.dst p.1 p.2)
  carry : ∀ v, S.vert v → ∀ e ∈ S.links v, ∀ p ∈ e.map, ∀ q ∈ e.map, F (.arisen v p.1 q.1) → F (.arisen e.dst p.2 q.2)

/-- `Least` satisfies the equations, and it is the least set that does. -/
theorem least_solves (S : Sys V R) : Solves S (Least S) ∧ ∀ F, Solves S F → ∀ f, Least S f → F f := by
  refine ⟨⟨fun v hv r h => .need hv h, fun v hv e he p hp h => .back hv he hp h, fun v p hp h => .sup h hp,
    fun v p hp h h' => .bar h h' hp, fun v hv e he p hp hn h => .arise hv he hn hp h,
    fun v hv e he p hp q hq h => .carry hv he h hp hq⟩, fun F hF f h => ?_⟩
  induction h with
  | need hv h => exact hF.need _ hv _ h
  | back hv he hp _ ih => exact hF.back _ hv _ he _ hp ih
  | sup _ hp ih => exact hF.sup _ _ hp ih
  | bar _ _ hp ih ih' => exact hF.bar _ _ hp ih ih'
  | arise hv he hn hp _ ih => exact hF.arise _ hv _ he _ hp hn ih
  | carry hv he _ hp hq ih => exact hF.carry _ hv _ he _ hp _ hq ih

/-- Equality of a requirement with its equation: a role is required at a vertex exactly for one of the four declared
reasons. -/
theorem req_iff (S : Sys V R) (v : V) (r : R) : Least S (.req v r) ↔
    (S.vert v ∧ r ∈ S.need v) ∨ (S.vert v ∧ ∃ e ∈ S.links v, ∃ r', (r, r') ∈ e.map ∧ Least S (.req e.dst r')) ∨
    (∃ x, Least S (.req v x) ∧ (x, r) ∈ S.sup v) ∨
    ∃ c, Least S (.req v c) ∧ Least S (.arisen v c r) ∧ (c, r) ∈ S.bars v := by
  constructor
  · intro h
    cases h with
    | need hv h => exact .inl ⟨hv, h⟩
    | back hv he hp h => exact .inr (.inl ⟨hv, _, he, _, hp, h⟩)
    | sup h hp => exact .inr (.inr (.inl ⟨_, h, hp⟩))
    | bar h h' hp => exact .inr (.inr (.inr ⟨_, h, h', hp⟩))
  · rintro (⟨hv, h⟩ | ⟨hv, e, he, r', hp, h⟩ | ⟨x, h, hp⟩ | ⟨c, h, h', hp⟩)
    · exact .need hv h
    · exact .back hv he hp h
    · exact .sup h hp
    · exact .bar h h' hp

/-- The system on the images of the vertices by `f`, `g` being its inverse. -/
theorem least_image {W : Type} {S : Sys V R} {S' : Sys W R} (f : V → W)
    (hinj : ∀ u v, S.vert u → S.vert v → f u = f v → u = v)
    (hvert : ∀ w, S'.vert w ↔ ∃ v, S.vert v ∧ f v = w)
    (hdst : ∀ v, S.vert v → ∀ e ∈ S.links v, S.vert e.dst)
    (hneed : ∀ v, S.vert v → S'.need (f v) = S.need v) (hsup : ∀ v, S.vert v → S'.sup (f v) = S.sup v)
    (hbars : ∀ v, S.vert v → S'.bars (f v) = S.bars v)
    (hlinks : ∀ v, S.vert v → S'.links (f v) = (S.links v).map fun e => ⟨f e.dst, e.map, e.new⟩) :
    (∀ v r, S.vert v → (Least S (.req v r) ↔ Least S' (.req (f v) r))) ∧
      ∀ v c x, S.vert v → (Least S (.arisen v c x) ↔ Least S' (.arisen (f v) c x)) := by
  have h₁ : ∀ g, Least S g → match g with
      | .req v r => S.vert v → Least S' (.req (f v) r)
      | .arisen v c x => S.vert v → Least S' (.arisen (f v) c x) := by
    intro g h
    have mem : ∀ {v : V} {e : Link V R}, S.vert v → e ∈ S.links v → (⟨f e.dst, e.map, e.new⟩ : Link W R) ∈ S'.links (f v) :=
      fun hv he => hlinks _ hv ▸ List.mem_map.2 ⟨_, he, rfl⟩
    induction h with
    | need hv h => exact fun _ => .need ((hvert _).2 ⟨_, hv, rfl⟩) (hneed _ hv ▸ h)
    | back hv he hp _ ih => exact fun _ => .back ((hvert _).2 ⟨_, hv, rfl⟩) (mem hv he) hp (ih (hdst _ hv _ he))
    | sup _ hp ih => exact fun hv => .sup (ih hv) (hsup _ hv ▸ hp)
    | bar _ _ hp ih ih' => exact fun hv => .bar (ih hv) (ih' hv) (hbars _ hv ▸ hp)
    | arise hv he hn hp _ ih =>
      exact fun hd => Least.arise (S := S') ((hvert _).2 ⟨_, hv, rfl⟩) (mem hv he) hn
        (show _ ∈ S'.bars (f _) from hbars _ hd ▸ hp) (ih hd)
    | carry hv he _ hp hq ih =>
      exact fun _ => Least.carry (S := S') ((hvert _).2 ⟨_, hv, rfl⟩) (mem hv he) (ih hv) hp hq
  have h₂ : ∀ g, Least S' g → match g with
      | .req w r => ∀ v, S.vert v → f v = w → Least S (.req v r)
      | .arisen w c x => ∀ v, S.vert v → f v = w → Least S (.arisen v c x) := by
    intro g h
    induction h with
    | need _ h => rintro v hv rfl; exact .need hv (hneed _ hv ▸ h)
    | back _ he hp _ ih =>
      rintro v hv rfl
      rw [hlinks _ hv] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      exact .back hv he' hp (ih _ (hdst _ hv _ he') rfl)
    | sup _ hp ih => rintro v hv rfl; exact .sup (ih _ hv rfl) (hsup _ hv ▸ hp)
    | bar _ _ hp ih ih' => rintro v hv rfl; exact .bar (ih _ hv rfl) (ih' _ hv rfl) (hbars _ hv ▸ hp)
    | arise hw he hn hp _ ih =>
      obtain ⟨u, hu, rfl⟩ := (hvert _).1 hw
      rw [hlinks _ hu] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      intro v hv hf
      obtain rfl := hinj _ _ hv (hdst _ hu _ he') hf
      exact .arise hu he' hn (hbars _ hv ▸ hp) (ih _ hv rfl)
    | carry hw he _ hp hq ih =>
      obtain ⟨u, hu, rfl⟩ := (hvert _).1 hw
      rw [hlinks _ hu] at he
      obtain ⟨e', he', rfl⟩ := List.mem_map.1 he
      intro v hv hf
      obtain rfl := hinj _ _ hv (hdst _ hu _ he') hf
      exact .carry hu he' (ih _ hu rfl) hp hq
  exact ⟨fun v r hv => ⟨fun h => h₁ _ h hv, fun h => h₂ _ h v hv rfl⟩,
    fun v c x hv => ⟨fun h => h₁ _ h hv, fun h => h₂ _ h v hv rfl⟩⟩

/-! ### The computation -/

/-- The data of a vertex. -/
structure Row (R : Type) where
  need : List R := []
  sup : List (R × R) := []
  bars : List (R × R) := []
  links : List (Link Nat R) := []

/-- The system whose vertices are the indices of the rows. -/
def sysOf (D : List (Row R)) : Sys Nat R where
  vert v := v < D.length
  need v := (D.getD v {}).need
  sup v := (D.getD v {}).sup
  bars v := (D.getD v {}).bars
  links v := (D.getD v {}).links

variable [DecidableEq R]

/-- The insertion of the elements of a list in another one, without repetition. -/
def addAll {A : Type} [DecidableEq A] (xs row : List A) : List A :=
  xs.foldl (fun l x => if x ∈ l then l else x :: l) row

theorem mem_addAll {A : Type} [DecidableEq A] {xs row : List A} {a : A} : a ∈ addAll xs row ↔ a ∈ xs ∨ a ∈ row := by
  induction xs generalizing row with
  | nil => simp [addAll]
  | cons x xs ih =>
    show a ∈ addAll xs (if x ∈ row then row else x :: row) ↔ _
    rw [ih]
    by_cases h : x ∈ row
    · simp only [h, ite_true, List.mem_cons]
      exact ⟨fun h' => h'.elim (fun h => .inl (.inr h)) .inr, fun h' => h'.elim (fun h' => h'.elim
        (fun e => .inr (e ▸ h)) .inl) .inr⟩
    · simp only [h, ite_false, List.mem_cons]
      exact ⟨fun h' => h'.elim (fun h => .inl (.inr h)) (fun h => h.elim (fun h => .inl (.inl h)) .inr),
        fun h' => h'.elim (fun h' => h'.elim (fun e => .inr (.inl e)) .inl) (fun h => .inr (.inr h))⟩

/-- For each vertex, the roles required there and the suspensions that have arisen. -/
abbrev Tbl (R : Type) := List (List R × List (R × R))

/-- The entry of a vertex. -/
def entryOf (T : Tbl R) (v : Nat) : List R × List (R × R) := T.getD v ([], [])

variable (D : List (Row R))

/-- What the equations require at `v`, from the entries of `T`. -/
def reqs (T : Tbl R) (v : Nat) : List R :=
  let d := D.getD v {}
  let t := entryOf T v
  d.need ++
  d.links.flatMap (fun e => (e.map.filter fun p => decide (p.2 ∈ (entryOf T e.dst).1)).map (·.1)) ++
  (d.sup.filter fun p => decide (p.1 ∈ t.1)).map (·.2) ++
  (d.bars.filter fun p => decide (p.1 ∈ t.1 ∧ p ∈ t.2)).map (·.2)

/-- The suspensions that the edges out of `v` put at their ends, from the entries of `T`. -/
def arisens (T : Tbl R) (v : Nat) : List (Nat × (R × R)) :=
  (D.getD v {}).links.flatMap fun e =>
    ((((D.getD e.dst {}).bars.filter fun p => decide (p.1 ∈ e.new ∧ p.2 ∈ (entryOf T e.dst).1)) ++
    (entryOf T v).2.flatMap fun q =>
      (e.map.filter fun p => decide (p.1 = q.1)).flatMap fun p =>
        (e.map.filter fun p' => decide (p'.1 = q.2)).map fun p' => (p.2, p'.2)).map fun p => (e.dst, p))

/-- The addition of a suspension at a vertex. -/
def mark (T : Tbl R) (q : Nat × (R × R)) : Tbl R :=
  T.set q.1 ((entryOf T q.1).1, addAll [q.2] (entryOf T q.1).2)

/-- The entries after the equations of the vertex `v` have been applied. -/
def bump (T : Tbl R) (v : Nat) : Tbl R :=
  (arisens D T v).foldl mark (T.set v (addAll (reqs D T v) (entryOf T v).1, (entryOf T v).2))

/-- The entries satisfy the equations. -/
def Steady (T : Tbl R) : Prop :=
  T.length = D.length ∧ ∀ v ∈ List.range D.length, (∀ r ∈ reqs D T v, r ∈ (entryOf T v).1) ∧
    ∀ q ∈ arisens D T v, q.2 ∈ (entryOf T q.1).2

instance (T : Tbl R) : Decidable (Steady D T) := by unfold Steady; infer_instance

/-- The iteration of the equations over the vertices `vs`, until the entries are stable. -/
def solveFrom (vs : List Nat) : Nat → Tbl R → Option (Tbl R)
  | 0, T => if Steady D T then some T else none
  | n + 1, T => if Steady D T then some T else solveFrom vs n (vs.foldl (bump D) T)

/-- The least solution of the system of the rows, computed. -/
def solve (n : Nat) : Option (Tbl R) :=
  solveFrom D ((List.range D.length).flatMap fun v => [v, v, v]) n (List.replicate D.length ([], []))

/-- The facts of the entries. -/
def Tbl.Has (T : Tbl R) : Fact Nat R → Prop
  | .req v r => r ∈ (entryOf T v).1
  | .arisen v c x => (c, x) ∈ (entryOf T v).2

variable {D}

theorem reqs_sound {T : Tbl R} (h : ∀ f, T.Has f → Least (sysOf D) f) {v : Nat} (hv : v < D.length) :
    ∀ r ∈ reqs D T v, Least (sysOf D) (.req v r) := by
  intro r hr
  simp only [reqs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  rcases hr with ((hr | ⟨e, he, p, ⟨hp, hd⟩, rfl⟩) | ⟨p, ⟨hp, hd⟩, rfl⟩) | ⟨p, ⟨hp, hd, ha⟩, rfl⟩
  · exact .need hv hr
  · exact .back hv he hp (h (.req _ _) hd)
  · exact .sup (h (.req _ _) hd) hp
  · exact .bar (h (.req _ _) hd) (h (.arisen _ _ _) ha) hp

theorem arisens_sound {T : Tbl R} (h : ∀ f, T.Has f → Least (sysOf D) f) {v : Nat} (hv : v < D.length) :
    ∀ q ∈ arisens D T v, Least (sysOf D) (.arisen q.1 q.2.1 q.2.2) := by
  intro q hq
  simp only [arisens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨e, he, p, ⟨hp, hn, hr⟩ | ⟨q, hq, p₁, ⟨h₁, e₁⟩, p₂, ⟨h₂, e₂⟩, rfl⟩, rfl⟩ := hq
  · exact .arise hv he hn hp (h (.req _ _) hr)
  · exact .carry hv he (h (.arisen _ _ _) hq) (e₁ ▸ h₁) (e₂ ▸ h₂)

omit [DecidableEq R] in
theorem entryOf_set {T : Tbl R} {v u : Nat} {x : List R × List (R × R)} :
    entryOf (T.set v x) u = if v = u ∧ v < T.length then x else entryOf T u := by
  unfold entryOf
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hv : v = u
  · subst hv
    by_cases hl : v < T.length
    · simp [hl]
    · simp [hl]
  · simp [hv]

omit [DecidableEq R] in
theorem set_sound {S : Sys Nat R} {T : Tbl R} {v : Nat} {x : List R × List (R × R)}
    (h : ∀ f, T.Has f → Least S f) (h₁ : ∀ r ∈ x.1, Least S (.req v r))
    (h₂ : ∀ p ∈ x.2, Least S (.arisen v p.1 p.2)) : ∀ f, Tbl.Has (T.set v x) f → Least S f := by
  rintro (⟨u, r⟩ | ⟨u, c, y⟩) hf <;> simp only [Tbl.Has, entryOf_set] at hf <;> split at hf
  · rename_i hu; exact hu.1 ▸ h₁ r hf
  · exact h (.req _ _) hf
  · rename_i hu; exact hu.1 ▸ h₂ _ hf
  · exact h (.arisen _ _ _) hf

theorem bump_sound {T : Tbl R} (h : ∀ f, T.Has f → Least (sysOf D) f) {v : Nat} (hv : v < D.length) :
    ∀ f, (bump D T v).Has f → Least (sysOf D) f := by
  have ha := arisens_sound h hv
  unfold bump
  revert ha
  generalize arisens D T v = qs
  have h₀ : ∀ f, Tbl.Has (T.set v (addAll (reqs D T v) (entryOf T v).1, (entryOf T v).2)) f →
      Least (sysOf D) f := set_sound h (fun r hr => (mem_addAll.1 hr).elim (reqs_sound h hv r) fun hr => h (.req _ _) hr)
      fun p hp => h (.arisen _ _ _) hp
  revert h₀
  generalize T.set v (addAll (reqs D T v) (entryOf T v).1, (entryOf T v).2) = T'
  intro h₀ ha
  induction qs generalizing T' with
  | nil => exact h₀
  | cons q qs ih =>
    refine ih (mark T' q) (set_sound h₀ (fun r hr => h₀ (.req _ _) hr) fun p hp => ?_)
      fun q' hq' => ha q' (List.mem_cons_of_mem _ hq')
    rcases mem_addAll.1 hp with hp | hp
    · rw [List.mem_singleton.1 hp]; exact ha q (List.mem_cons_self ..)
    · exact h₀ (.arisen _ _ _) hp

theorem solveFrom_sound {vs : List Nat} (hvs : ∀ v ∈ vs, v < D.length) : ∀ {n : Nat} {T T' : Tbl R},
    solveFrom D vs n T = some T' → (∀ f, T.Has f → Least (sysOf D) f) →
      Steady D T' ∧ ∀ f, T'.Has f → Least (sysOf D) f
  | 0, T, T', h, hT => by
    simp only [solveFrom] at h
    split at h
    · cases h; exact ⟨by assumption, hT⟩
    · cases h
  | n + 1, T, T', h, hT => by
    simp only [solveFrom] at h
    split at h
    · cases h; exact ⟨by assumption, hT⟩
    · refine solveFrom_sound hvs h ?_
      rename_i hs
      clear h hs
      induction vs generalizing T with
      | nil => exact hT
      | cons v vs ih =>
        exact ih (T := bump D T v) (fun u hu => hvs u (List.mem_cons_of_mem _ hu))
          (bump_sound hT (hvs v (List.mem_cons_self ..)))

theorem stable_complete {T : Tbl R} (hT : Steady D T) : ∀ f, Least (sysOf D) f → T.Has f := by
  have hl : ∀ {v x}, x ∈ (entryOf T v).1 → v < D.length := by
    intro v x hx
    by_cases hv : v < T.length
    · exact hT.1 ▸ hv
    · have h0 : entryOf T v = ([], []) := by
        simp only [entryOf, List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hv), Option.getD_none]
      rw [h0] at hx; cases hx
  intro f h
  induction h with
  | need hv h =>
    refine (hT.2 _ (List.mem_range.2 hv)).1 _ ?_
    simp only [reqs, List.mem_append]; exact .inl (.inl (.inl h))
  | @back v e r r' hv he hp _ ih =>
    refine (hT.2 _ (List.mem_range.2 hv)).1 _ ?_
    simp only [reqs, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact .inl (.inl (.inr ⟨e, he, (r, r'), ⟨hp, ih⟩, rfl⟩))
  | @sup v x y _ hp ih =>
    refine (hT.2 _ (List.mem_range.2 (hl ih))).1 _ ?_
    simp only [reqs, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact .inl (.inr ⟨(x, y), ⟨hp, ih⟩, rfl⟩)
  | @bar v c x _ _ hp ih ih' =>
    refine (hT.2 _ (List.mem_range.2 (hl ih))).1 _ ?_
    simp only [reqs, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact .inr ⟨(c, x), ⟨hp, ih, ih'⟩, rfl⟩
  | @arise v e c x hv he hn hp _ ih =>
    refine (hT.2 _ (List.mem_range.2 hv)).2 (e.dst, (c, x)) ?_
    simp only [arisens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨e, he, (c, x), .inl ⟨hp, hn, ih⟩, rfl⟩
  | @carry v e c x c' x' hv he _ hp hq ih =>
    refine (hT.2 _ (List.mem_range.2 hv)).2 (e.dst, (c', x')) ?_
    simp only [arisens, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨e, he, (c', x'), .inr ⟨(c, x), ih, (c, c'), ⟨hp, rfl⟩, (x, x'), ⟨hq, rfl⟩, rfl⟩, rfl⟩

/-- A completed computation gives exactly the least solution. -/
theorem solve_iff {n : Nat} {T : Tbl R} (h : solve D n = some T) (f : Fact Nat R) : T.Has f ↔ Least (sysOf D) f := by
  have h0 : ∀ v, entryOf (List.replicate D.length (([], []) : List R × List (R × R))) v = ([], []) := by
    intro v
    simp only [entryOf, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  obtain ⟨h₁, h₂⟩ := solveFrom_sound (fun v hv => by
    simp only [List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false, or_self] at hv
    obtain ⟨u, hu, rfl⟩ := hv; exact hu) h (fun f hf => by
      cases f <;> simp only [Tbl.Has, h0] at hf <;> cases hf)
  exact ⟨h₂ f, stable_complete h₁ f⟩

end

end Ern.ControlFlow
