import Ern.ControlFlow.Composed

/-!
# Whose effect and whose stop it is, in a program with several contexts (B4.7.2, B5.9.3, B7.1, B7.9–12; B1-D01)

`CoversOwn` and `Crew.Declares` speak of the operations of one invocation and of the bounds of the tasks that it launches. Here these local conditions are put together on the actual history of an accepted program:

* `Concerted.worked`: each created context, live or completed, satisfies its contract of task on all that it has done;
* `Onward`, `Makes`, `seat_made`: the actual course of a dependence of a survivor: it was there at the start of the interval and each step has left it, up to the substitutions of the ends of frames; or one step has made it;
* `Team`: the contexts that an invocation launches, or that these launch in turn;
* `made_by_task`: what a created context makes is declared by its own contract, or was there before its creation; `team_bound`: what the team can leave is declared by the bound of the invocation at its outcome. What is left has another maker: a context that the invocation has not launched, whose contract answers for it;
* `concurrent_stop`: a `trap` is permitted by each open invocation of its context, by its contract of task, and, up the actual chain of creations, by each task and each invocation still open whose operations contain the creation.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {P : Program Θ Empty} {m : Mach} {N : Concert Θ Empty} {ρ : Roster} {D : Roster → Dom Θ Empty}

/-! ## What each created context has done -/

/-- **Each created context satisfies its contract of task on all its operations** (B7.1; B7.11), whether it lives or has completed. -/
theorem Concerted.worked (hS : SafeConcurrent N D (Ext.empty Θ) m P) {Out : Outs (D ρ)} {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)} (hi : Concerted N (D ρ) m P ρ Out rs σ) {d : Nat} (hd : d ≠ 0) (hl : lifeOf σ.st.S d ≠ none) :
    ∃ u K rs₁ r₀ rs₂, rs = rs₁ ++ r₀ :: rs₂ ∧ Born N ρ d u K rs₁ r₀ ∧ K.During u (N.crew ρ) (rs.filter (·.ownOp d)) := by
  obtain ⟨hjt, hjc, hjr⟩ := hS.judged ρ
  have hW : (D ρ).table.crew = N.crew ρ := by show (D ρ).crew = _; unfold Dom.crew Concert.crew; rw [hjt, hjc]
  rcases live_or_done hl with hl | hl
  · have hq := (hi.live d).2 hl
    obtain ⟨u, K, rs₁, r₀, rs₂, he, hb, ⟨F, Dₑ, A, Out', O, os, -, hU, hf, -⟩, hbody⟩ := hi.tasks d hd hq
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hq
    obtain ⟨L, hL, hdue⟩ := hf.due (by rw [← hb.ctx]; exact hU.owes) hq (by rw [hbody q hq]; trivial)
    have := hU.during L _ hL hdue
    rw [hW] at this
    exact ⟨u, K, rs₁, r₀, rs₂, he, hb, by rw [he, hb.own]; exact this⟩
  · obtain ⟨u, K, rs₂, r₁, rs₃, ⟨rs₁, r₀, he, hb⟩, -, hdu, -, hn⟩ := hi.ended d hl
    refine ⟨u, K, rs₁, r₀, _, he, hb, ?_⟩
    rw [he, hb.own]
    have : rs₂ ++ r₁ :: rs₃ = (rs₂ ++ [r₁]) ++ rs₃ := by simp
    have h₀ : rs₃.filter (·.ownOp d) = [] := List.filter_eq_nil_iff.2 fun r hr => by rw [hn r hr]; exact Bool.false_ne_true
    rw [this, List.filter_append, h₀, List.append_nil]
    exact hdu

/-- The creation of a context is one of the operations of its creator (B7.3; B7.5). -/
theorem Born.sent {d : Nat} {u : TaskUse} {K : Task Θ Empty} {rs₁ rs₂ : List (Rec Θ Empty)} {r₀ : Rec Θ Empty} (hb : Born N ρ d u K rs₁ r₀) : r₀ ∈ (rs₁ ++ r₀ :: rs₂).filter (·.ownOp u.creator) :=
  List.mem_filter.2 ⟨List.mem_append_right _ (.head _), hb.creator⟩

/-! ## The course of a dependence (B4.7.2; S1 §73.4) -/

/-- Each step of `l` has left the occurrence where it was, up to the substitutions of the ends of frames. -/
inductive Onward (Θ : Contracts) (q r : Nat) : List (Rec Θ Empty) → Dependence → Dependence → Prop where
  | nil {x : Dependence} : Onward Θ q r [] x x
  | cons {y : Rec Θ Empty} {l : List (Rec Θ Empty)} {x x₁ x₂ : Dependence} : y.Passes q r x x₁ → Onward Θ q r l x₁ x₂ → Onward Θ q r (y :: l) x x₂

theorem Onward.snoc {q r : Nat} {l : List (Rec Θ Empty)} {y : Rec Θ Empty} {x x₁ x₂ : Dependence} (h : Onward Θ q r l x x₁) (hy : y.Passes q r x₁ x₂) : Onward Θ q r (l ++ [y]) x x₂ := by
  induction h with
  | nil => exact .cons hy .nil
  | cons h _ ih => exact .cons h (ih hy)

/-- **The operation makes the occurrence** (B4.7.2): it is there after it, and is not one that the operation has left in its place. An attachment, a transfer, a store, a derivation held by the place are of this kind; the substitution of an end of a frame is not. -/
def Makes (y : Rec Θ Empty) (q r : Nat) (x : Dependence) : Prop := Seat Θ y.post q r x ∧ ∀ x₀, ¬ y.Passes q r x₀ x

/-- **A dependence at the end of an interval was there at its start and each step has left it, or one step has made it** (B4.7.2; B7.9–12), and the later ones have left it. The steps are the actual ones, of all the contexts, between their actual states. Equal states at both ends prove nothing of what is between them. -/
theorem seat_made {q r : Nat} {st : Shared} : ∀ (n : Nat) {l : List (Rec Θ Empty)} {s : Shared} {x : Dependence}, l.length = n → Chained l st s → Seat Θ s q r x →
    (∃ x₀, Seat Θ st q r x₀ ∧ Onward Θ q r l x₀ x) ∨ ∃ l₁ y l₂ x₁, l = l₁ ++ y :: l₂ ∧ Makes y q r x₁ ∧ Onward Θ q r l₂ x₁ x := by
  intro n
  induction n with
  | zero =>
    intro l s x hn hc hs
    cases List.eq_nil_of_length_eq_zero hn
    cases (show s = st from hc)
    exact .inl ⟨x, hs, .nil⟩
  | succ n ih =>
    intro l s x hn hc hs
    rcases List.eq_nil_or_concat l with rfl | ⟨l', y, rfl⟩
    · cases hn
    rw [List.concat_eq_append] at hn hc ⊢
    obtain ⟨t, h₁, h₂⟩ := hc.split
    obtain ⟨e, h₂⟩ := h₂
    cases (show s = y.post from h₂)
    by_cases hp : ∃ x₀, y.Passes q r x₀ x
    · obtain ⟨x₀, hp⟩ := hp
      rcases ih (by simpa using hn) h₁ (e ▸ hp.before) with ⟨x₁, g₁, g₂⟩ | ⟨l₁, z, l₂, x₁, rfl, g₁, g₂⟩
      · exact .inl ⟨x₁, g₁, g₂.snoc hp⟩
      · exact .inr ⟨l₁, z, l₂ ++ [y], x₁, by simp, g₁, g₂.snoc hp⟩
    · exact .inr ⟨l', y, [], x, rfl, ⟨hs, fun x₀ h => hp ⟨x₀, h⟩⟩, .nil⟩

/-- An occurrence that no operation of an activation has made is not made by its last one. -/
theorem Untouched.not_made {st : Shared} {q r : Nat} {h : Past Θ Empty} {y : Rec Θ Empty} {x : Dependence} (hu : Untouched Θ st q r (h ++ [y]) x) : ¬ Makes y q r x := by
  generalize hg : h ++ [y] = l at hu
  cases hu with
  | start => cases h <;> cases hg
  | kept _ hp => obtain ⟨-, e⟩ := List.append_inj' hg rfl; cases e; exact fun hm => hm.2 _ hp
  | found _ hp => obtain ⟨-, e⟩ := List.append_inj' hg rfl; cases e; exact fun hm => hm.2 _ hp

/-- **What a created context makes is declared by its contract** (B4.7.2; B7.1; B7.9–12), at the very operation that makes it: a dependence of a place that existed before the creation, and that is still usable, is one that this place had before the creation, or is in the bound of the task. -/
theorem made_by_task (hS : SafeConcurrent N D (Ext.empty Θ) m P) {Out : Outs (D ρ)} {rs : List (Rec Θ Empty)} {y : Rec Θ Empty} {σ : Config (Ctl Θ Empty)} (hi : Concerted N (D ρ) m P ρ Out (rs ++ [y]) σ) {d : Nat} (hd : d ≠ 0) (hy : y.ownOp d = true) :
    ∃ u K, ρ d = some u ∧ N.Hires u K ∧ ∀ q r x, q < u.before.S.P.length → y.post.S.flat.Usable q → Makes y q r x → (Seat Θ u.before q r x ∧ ∀ a, x = .anchor a → y.post.S.flat.Active a) ∨ Allowed (K.Bound u) y.post.S q r x := by
  obtain ⟨u, K, _, _, _, -, hb, hdu⟩ := hi.worked hS hd (hi.actors y (List.mem_append_right _ (.head _)) d hy)
  refine ⟨u, K, hb.cast, hb.hires, fun q r x hq hu hm => ?_⟩
  have hc := hdu.covers
  rw [own_snoc, hy, ite_eq_left rfl, lastOf_snoc] at hc
  rcases hc.place q r x ⟨hq, hu⟩ hm.1.belongs hm.1.own with h | h | h
  · exact .inl h
  · exact absurd hm h.not_made
  · exact .inr h

/-! ## The contexts that an invocation has launched (B7.1; B7.10) -/

/-- **The contexts that the operations `h` have launched, or that these launch in turn** (B7.1; B7.10), on the actual creations. Neither the parent of a frame nor the holder of a right is read. -/
inductive Team (N : Concert Θ Empty) (ρ : Roster) (h : Past Θ Empty) : Nat → Prop where
  | sent {d : Nat} {u : TaskUse} {K : Task Θ Empty} : (∃ r ∈ h, r.Creates d) → ρ d = some u → N.tasks u.fn = some K → Team N ρ h d
  | nested {d : Nat} {u : TaskUse} {K : Task Θ Empty} : Team N ρ h u.creator → ρ d = some u → N.tasks u.fn = some K → Team N ρ h d

/-- The places are never removed (S1 §40): those of a state exist in every later one. -/
theorem chained_places : ∀ {l : List (Rec Θ Empty)} {st s : Shared}, Chained l st s → (∀ y ∈ l, y.pre.S.P.length ≤ y.post.S.P.length) → st.S.P.length ≤ s.S.P.length
  | [], _, _, h, _ => by cases (show _ = _ from h); exact Nat.le_refl _
  | y :: l, _, _, ⟨e, h⟩, hy => by subst e; exact Nat.le_trans (hy y (.head _)) (chained_places h fun z hz => hy z (.tail _ hz))

/-- **What the team of an invocation can leave is declared by the bound of the invocation** (B4.7.2; B7.1; B7.10): for each context that its operations have launched, directly or not, the dependences that the contract of this context permits on a survivor that existed at the O6 are in the bound of the invocation, if this bound declares those of
the contexts that it has launched itself (`Pact.Settles`). A created context that is still alive after the return stays in this bound. -/
theorem team_bound (hS : SafeConcurrent N D (Ext.empty Θ) m P) {Out : Outs (D ρ)} {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)} (hi : Concerted N (D ρ) m P ρ Out rs σ) {h : Past Θ Empty} {st : Shared} {B : Allowance} (hB : (N.crew ρ).Declares h st B)
    (hP : ∀ d u, Team N ρ h d → ρ d = some u → st.S.P.length ≤ u.before.S.P.length) (hreg : ∀ d, Team N ρ h d → d ≠ 0 ∧ lifeOf σ.st.S d ≠ none) {d : Nat} (hd : Team N ρ h d) :
    ∀ u K, ρ d = some u → N.tasks u.fn = some K → ∀ s x, (∀ q, s = .place q → q < st.S.P.length) → K.Bound u s x → B s x := by
  induction hd with
  | @sent d u K hr hu hK =>
    intro u' K' h₁ h₂ s x hs hx
    exact hB d u' K' ⟨hr, h₁, h₂⟩ s x hs hx
  | @nested d u K hb hu hK ih =>
    intro u' K' h₁ h₂ s x hs hx
    cases hu.symm.trans h₁
    cases hK.symm.trans h₂
    obtain ⟨hb0, hbl⟩ := hreg _ hb
    obtain ⟨ub, Kb, rs₁, r₀, rs₂, -, hbb, hdu⟩ := hi.worked hS hb0 hbl
    obtain ⟨hd0, hdl⟩ := hreg d (.nested hb hu hK)
    obtain ⟨u₁, K₁, l₁, z₀, l₂, he, hbd, -⟩ := hi.worked hS hd0 hdl
    cases hu.symm.trans hbd.cast
    refine ih ub Kb hbb.cast hbb.hires.task s x hs (hdu.declares d u K ⟨⟨z₀, ?_, hbd.creates⟩, hu, hK⟩ s x (fun q hq => ?_) hx)
    · rw [he]; exact hbd.sent
    · exact Nat.lt_of_lt_of_le (hs q hq) (hP _ ub hb hbb.cast)

/-! ## The stops (B4.3; B5.9.3; B1-D01) -/

section
variable {T : Table Θ Empty} {c : Nat} {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {b : List (Layer Θ Empty)} {os : List (OpenCall Θ)} {st : Shared}

/-- An open invocation permits the `trap` of what its operations have launched, whatever its place in the stack is (B4.3; B5.9.3). -/
theorem waits_answers {e : Engaged Θ Empty} {I : Invocation} {k : List (Kont Θ Empty)} {h : Past Θ Empty} (hw : Waits T m c D₀ Out₀ b e I k h os) : Paced (T.rely c) e.st h st → e.During h → ∀ x ∈ os, T.crew.MayTrap x.2 → x.1.Halts x.2 .trap := by
  induction hw with
  | entry => exact fun _ _ => nofun
  | @nested e e' I I' k k' h h' F D A B Out O₁ O os h₁ _ _ _ _ _ _ _ h₉ _ _ hp₀ _ ih =>
    intro hpc hd
    have hdue := h₉ h st hpc hd
    have hm : Layer.entered (h' ++ h) ∈ extend h (layersAt [Layer.entered h'] k) := by rw [extend_layersAt]; exact mem_layersAt (.head _) k
    exact List.forall_mem_cons.2 ⟨h₁.answers _ _ hm hdue, ih (hp₀.append hpc) (h₁.during _ _ hm hdue)⟩

theorem stands_answers {q : Ctl Θ Empty} (h : Stands T m c D₀ Out₀ b os q st) : ∀ x ∈ os, T.crew.MayTrap x.2 → x.1.Halts x.2 .trap := by
  cases h with
  | entry => exact nofun
  | @body e h F D A Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ hpc h₇ =>
    subst h₂
    obtain ⟨B, L, pt, hp, hL⟩ := holdsAt_point h₆
    have hd := h₁.owes B L pt hp
    exact List.forall_mem_cons.2 ⟨h₁.answers L h (hL _ (.head _)) hd, waits_answers h₇ hpc (h₁.during L h (hL _ (.head _)) hd)⟩
  | @sent e h F D A M Out O I k os _ _ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ hpc h₁₀ =>
    subst h₂
    have hd := h₁.owes M _ _ h₈
    exact List.forall_mem_cons.2 ⟨h₁.answers _ h (.head _) hd, waits_answers h₁₀ hpc (h₁.during _ h (.head _) hd)⟩

theorem Follower.answers {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)} (hf : Follower T m c D₀ Out₀ rs σ os) {q : Ctl Θ Empty} (hq : σ.Q c = some q) : ∀ x ∈ os, T.crew.MayTrap x.2 → x.1.Halts x.2 .trap := by
  rcases hf.holding.stands q hq with ⟨-, h⟩ | ⟨-, h⟩
  · exact stands_answers h
  · rw [h]; exact nofun

theorem Follower.halts {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)} (hf : Follower T m c D₀ Out₀ rs σ os) {q : Ctl Θ Empty} (hq : σ.Q c = some q) (hu : q.phase.User) (ht : q.cur = .run .trap) :
    (∀ x ∈ os, x.1.Halts x.2 .trap) ∧ ∃ L, .entered (rs.filter (·.ownOp c)) ∈ L ∧ D₀.stops L .trap := by
  rcases hf.holding.stands q hq with ⟨-, h⟩ | ⟨h | h | h, -⟩
  · obtain ⟨h₁, L, h₂, h₃⟩ := stands_halts h ht; exact ⟨h₁, L, h₂ _ (.head _), h₃⟩
  all_goals rw [h] at hu; exact hu.elim

end

/-- The contract of task of the context `d` permits a `trap`, after some history. -/
def Halting (N : Concert Θ Empty) (ρ : Roster) (d : Nat) : Prop := ∃ u K h, ρ d = some u ∧ N.tasks u.fn = some K ∧ K.Halts u h .trap

/-- **The context `a` permits a stop that comes from the context `b`, which it has launched** (B4.3; B5.9.3; B1-D01): by the contract of task of `a`, or by the entry while its code is open; and by each of its invocations that is still open and whose operations contain the creation of `b`, directly or by a nested call that has returned since. An invocation that has
returned before keeps its outcome, and an invocation of another context has nothing to permit. -/
structure Permits (N : Concert Θ Empty) (ρ : Roster) (D : Dom Θ Empty) (m : Mach) (rs : List (Rec Θ Empty)) (σ : Config (Ctl Θ Empty)) (a b : Nat) : Prop where
  task : a ≠ 0 → Halting N ρ a
  entry : a = 0 → ∀ q, σ.Q 0 = some q → q.phase.User → ∃ L h, .entered h ∈ L ∧ D.stops L .trap
  invocations : ∀ q, σ.Q a = some q → q.phase.User → ∃ (rs₁ rs₂ : List (Rec Θ Empty)) (os : List (OpenCall Θ)), rs = rs₁ ++ rs₂ ∧ Tracked (N.crew ρ) a rs₂ os ∧ os.map (·.1.frame) = q.calls ∧ ∀ x ∈ os, (∃ r ∈ x.2, r.Creates b) → x.1.Halts x.2 .trap

/-- A created context whose contract permits a `trap`: its creator permits it. -/
theorem Concerted.permits (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hi : Concerted N (D ρ) m P ρ Out rs σ) {d : Nat} {u : TaskUse} (hd : d ≠ 0) (hl : lifeOf σ.st.S d ≠ none) (hu : ρ d = some u) (hh : Halting N ρ d) : Permits N ρ (D ρ) m rs σ u.creator d := by
  obtain ⟨hjt, hjc, hjr⟩ := hS.judged ρ
  have hW : (D ρ).table.crew = N.crew ρ := by show (D ρ).crew = _; unfold Dom.crew Concert.crew; rw [hjt, hjc]
  obtain ⟨u₁, K₁, rs₁, r₀, rs₂, he, hb, -⟩ := hi.worked hS hd hl
  cases hu.symm.trans hb.cast
  obtain ⟨u', K', h', h₁, h₂, h₃⟩ := hh
  cases hu.symm.trans h₁
  cases hb.hires.task.symm.trans h₂
  have may : ∀ {h : Past Θ Empty}, (∃ r ∈ h, r.Creates d) → (N.crew ρ).MayTrap h := fun hr => ⟨d, u, K₁, h', ⟨hr, hu, hb.hires.task⟩, h₃⟩
  have hmem : ∃ r ∈ rs.filter (·.ownOp u.creator), r.Creates d := ⟨r₀, by rw [he]; exact hb.sent, hb.creates⟩
  have hreg : lifeOf σ.st.S u.creator ≠ none := hi.actors r₀ (by rw [he]; exact List.mem_append_right _ (.head _)) _ hb.creator
  have inv : ∀ {D₀ : Dom Θ Empty} {Out₀ : Outs D₀} {l₁ l₂ : List (Rec Θ Empty)} {os : List (OpenCall Θ)}, rs = l₁ ++ l₂ → Follower (D ρ).table m u.creator D₀ Out₀ l₂ σ os → ∀ q, σ.Q u.creator = some q → q.phase.User →
      ∃ (rs₁ rs₂ : List (Rec Θ Empty)) (os : List (OpenCall Θ)), rs = rs₁ ++ rs₂ ∧ Tracked (N.crew ρ) u.creator rs₂ os ∧ os.map (·.1.frame) = q.calls ∧ ∀ x ∈ os, (∃ r ∈ x.2, r.Creates d) → x.1.Halts x.2 .trap := by
    intro D₀ Out₀ l₁ l₂ os e hf q hq hu
    refine ⟨l₁, l₂, os, e, by rw [← hW]; exact hf.tracked, ?_, fun x hx hr => hf.answers hq x hx (by rw [hW]; exact may hr)⟩
    rcases hf.holding.stands q hq with ⟨-, h⟩ | ⟨h | h | h, -⟩
    · exact stands_frames h
    all_goals rw [h] at hu; exact hu.elim
  refine ⟨fun h0 => ?_, fun h0 q hq hqu => ?_, fun q hq hqu => ?_⟩
  · obtain ⟨ua, Ka, _, _, _, -, hba, hda⟩ := hi.worked hS h0 hreg
    exact ⟨ua, Ka, _, hba.cast, hba.hires.task, hda.answers (may hmem)⟩
  · obtain ⟨l₁, l₂, os, e, hbt, hen⟩ := hi.entry
    obtain ⟨L, hL, hdue⟩ := hen.follower.due hE.owes hq hqu
    refine ⟨L, _, hL, hE.answers L _ hL hdue (may ?_)⟩
    obtain ⟨r, hr, hc⟩ := hmem
    rw [e, h0, List.filter_append] at hr
    rcases List.mem_append.1 hr with hr | hr
    · exact absurd hc (hbt r (List.mem_filter.1 hr).1 d)
    · exact ⟨r, hr, hc⟩
  · by_cases h0 : u.creator = 0
    · obtain ⟨l₁, l₂, os, e, -, hen⟩ := hi.entry
      rw [h0] at inv hq ⊢
      exact inv e hen.follower q hq hqu
    · obtain ⟨ua, Ka, l₁, z, l₂, e, -, ⟨F, Dₑ, A', Out', O', os, -, -, hf, -⟩, -⟩ := hi.tasks _ h0 (by rw [hq]; nofun)
      exact inv (l₁ := l₁ ++ [z]) (by rw [e]; simp) hf q hq hqu

/-- The creators of the context `c`, up the actual chain of creations (B7.1): `Launcher ρ c a b` if `b` is `c`, or a creator up this chain, and `a` has created `b`. -/
inductive Launcher (ρ : Roster) (c : Nat) : Nat → Nat → Prop where
  | direct {u : TaskUse} : ρ c = some u → Launcher ρ c u.creator c
  | above {a b : Nat} {u : TaskUse} : Launcher ρ c a b → a ≠ 0 → ρ a = some u → Launcher ρ c u.creator a

/-- Each creator up the chain of a context that traps permits it (B5.9.3; B1-D01). -/
theorem Concerted.chain (hS : SafeConcurrent N D (Ext.empty Θ) m P) {B : Nat → (D ρ).Fact} {A C : (D ρ).Fact} {Out : Outs (D ρ)} {O : List (D ρ).Ob} (hE : N.Enters (D ρ) ρ (Ext.empty Θ) m P B A C Out O) {rs : List (Rec Θ Empty)} {σ : Config (Ctl Θ Empty)}
    (hi : Concerted N (D ρ) m P ρ Out rs σ) {c : Nat} (hc : c ≠ 0) (hl : lifeOf σ.st.S c ≠ none) (hh : Halting N ρ c) {a b : Nat} (h : Launcher ρ c a b) : Permits N ρ (D ρ) m rs σ a b ∧ lifeOf σ.st.S a ≠ none := by
  have creator : ∀ {d u}, d ≠ 0 → lifeOf σ.st.S d ≠ none → ρ d = some u → lifeOf σ.st.S u.creator ≠ none := fun {d u} hd hl hu => by
    obtain ⟨u₁, K₁, l₁, z, l₂, e, hb, -⟩ := hi.worked hS hd hl
    cases hu.symm.trans hb.cast
    exact hi.actors z (by rw [e]; exact List.mem_append_right _ (.head _)) _ hb.creator
  induction h with
  | direct hu => exact ⟨hi.permits hS hE hc hl hu hh, creator hc hl hu⟩
  | above _ ha hu ih => exact ⟨hi.permits hS hE ha ih.2 hu (ih.1.task ha), creator ha ih.2 hu⟩

/-- **A `trap` stops the whole program, and those who answer for it have permitted it** (B1-D01; B4.3; B5.9.3): each open invocation of the context that traps, on its actual operations; the contract of task of this context, or the entry; and, for each context `a` up the actual chain of creations, by its child `b` in this chain, `Permits`. The
configuration is kept: neither an exit, nor a withdrawal, nor a cleanup, nor a publication, nor a completion is invented. -/
theorem concurrent_stop (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ σ' : Config (Ctl Θ Empty)} {c : Nat} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hs : Step P (Ext.empty Θ) m σ (.trap c) (.stopped σ')) :
    σ' = σ ∧ ∃ (ρ : Roster) (rs₁ rs : List (Rec Θ Empty)) (q : Ctl Θ Empty) (os : List (OpenCall Θ)), (∀ c, Enrolled ρ P c h) ∧ records h σ.st = rs₁ ++ rs ∧ σ.Q c = some q ∧ Modular (D ρ).table P c rs σ q os ∧ (∀ x ∈ os, x.1.Halts x.2 .trap) ∧
      (c ≠ 0 → Halting N ρ c) ∧ (c = 0 → ∃ L, (D ρ).stops L .trap) ∧ ∀ a b, Launcher ρ c a b → c ≠ 0 → Permits N ρ (D ρ) m (records h σ.st) σ a b := by
  cases hs with
  | @trap _ q hq hu ht =>
    refine ⟨rfl, ?_⟩
    obtain ⟨ρ, hρ⟩ := enrolls hr
    obtain ⟨B, A, C, Out, O, hE, hi⟩ := concurrent_state hS hr hρ
    have hv : TableOK (D ρ).table m P := ⟨(hS.accepted ρ).verified, (hS.accepted ρ).undertaken⟩
    rcases hi with ⟨k, st, hp⟩ | hi
    · obtain ⟨rfl, -, -, -, -⟩ := hp
      obtain ⟨-, rfl⟩ := lone_own hq; exact hu.elim
    · by_cases hc : c = 0
      · subst hc
        obtain ⟨rs₁, rs₂, os, he, -, hf⟩ := hi.entry
        obtain ⟨h₁, L, -, h₂⟩ := hf.follower.halts hq hu ht
        exact ⟨ρ, rs₁, rs₂, q, os, hρ, he, hq, holding_modular hf.follower.follows hv (.inr ⟨_, rfl⟩) hf.follower.holding hf.follower.tracked hq hu, h₁, fun h => absurd rfl h, fun _ => ⟨L, h₂⟩, fun _ _ _ h => absurd rfl h⟩
      · obtain ⟨u, K, rs₁, r₀, rs₂, he, hb, ⟨F, Dₑ, A', Out', O', os, -, hU, hf, -⟩, -⟩ := hi.tasks c hc (by rw [hq]; nofun)
        obtain ⟨h₁, L, h₂, h₃⟩ := hf.halts hq hu ht
        have hh : Halting N ρ c := ⟨u, K, _, hb.cast, hb.hires.task, hU.halts L _ h₂ h₃⟩
        refine ⟨ρ, rs₁ ++ [r₀], rs₂, q, os, hρ, by rw [he]; simp, hq, holding_modular hf.follows hv (.inr ⟨_, rfl⟩) hf.holding hf.tracked hq hu, h₁, fun _ => hh, fun h => absurd h hc, fun a b hl _ => ?_⟩
        exact (hi.chain hS hE hc (hi.live.known hq) hh hl).1

end Ern.ControlFlow
