import Ern.Corpus.ControlFlowYard
import Ern.Corpus.ControlFlowManned

/-!
# Control flow corpus: tasks that count under a lock (test module)

Two tasks share a lock value (B7.19–21; B7.35). Each one acquires it, adds one to the counter that it protects, sets its own mark there, and releases it. This module gives their public contracts, written before any body, and the verification of the function against them.

* `Tallied`: the marks are bits, and the counter is their sum whenever the lock is available: the invariant of the protected contents (B7.19–20, exercise of the grant);
* `Turns`, `Abides`: what each step of a task guarantees, and what it tolerates: the invariants are kept, the other mark is the same, and the registry changes only at the hand of the context that holds the grant, or from an available entry;
* `tally`: the contract of the task whose mark is the number `i`. Its precondition asks for an access in observation to the lock value, and that its mark is not set;
* `Steady`: the interference of these terms; `Holds.steady`, `Grip.steady`: what the frame holds goes through it, with the contents that the grant protects;
* `count`, `count_undertaken`: the function, verified for every use of its contract.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Yard

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven

/-- The shape of the lock value. -/
abbrev frameM : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]

/-- The lock is available. -/
def Open (s : Shared) : Prop := s.L = ⟨[⟨3, none⟩], []⟩

/-- **The invariant of the protected contents**: the marks are bits, and the counter is their sum when the lock is available. -/
def Tallied (s : Shared) : Prop := ∃ k₀ k₁, k₀ ≤ 1 ∧ k₁ ≤ 1 ∧ s.V 5 = some k₀ ∧ s.V 6 = some k₁ ∧ (Open s → s.V 4 = some (k₀ + k₁))

/-- **What each step of the context `d` guarantees**, for the mark of number `i` (B7.1). -/
structure Turns (i d : Nat) (x x' : Shared) : Prop where
  count : x'.S.C.length = x.S.C.length
  keeps : Yard x → Tallied x → Yard x' ∧ Tallied x'
  other : x'.V (6 - i) = x.V (6 - i)
  lock : ∀ (g n : Nat) (y : Authority), x.L = ⟨[⟨3, some g⟩], []⟩ → x.S.A[g]? = some y → y.holder = .frame n → n ∉ x.S.stk d → x'.L = x.L
  done : lifeOf x'.S d = some .done → x'.V (5 + i) = some 1

/-- **What the context `d` tolerates of the others**, for the mark of number `i` (B7.1). -/
structure Abides (i d : Nat) (x x' : Shared) : Prop where
  own : x'.V (5 + i) = x.V (5 + i)
  lock : ∀ (g n : Nat) (y : Authority), x.L = ⟨[⟨3, some g⟩], []⟩ → x.S.A[g]? = some y → y.holder = .frame n → n ∈ x.S.stk d → x'.L = x.L

/-- **The precondition of a task** (B7.1; B7.3): its operand is an access in observation to the lock value, that the creator yields; the invariants hold, and the mark is not set. -/
structure Enrolled (i c : Nat) (t : Entering) (s : Shared) : Prop where
  args : ∃ a, t = ⟨[(0, .desig a 0)], [], none⟩ ∧ 4 ≤ a ∧ Yard.Holds s c (s.S.view c).top a .observe [1, 2]
  yard : Yard s
  tallied : Tallied s
  mark : s.V (5 + i) = some 0

/-- The public signature of the tasks. -/
def tallySig : Sig := { params := [⟨.observe, frameM⟩] }

/-- **The public contract of the task whose mark is the number `i`** (B7.1; B6.15.2). Its entry need is the observation of the controller (B7.2.2). -/
def tally (i : Nat) : Task Θy Empty where
  pact := {
    sig := tallySig
    Param := Unit
    pre := fun _ c t s => Enrolled i c t s
    during := fun _ _ _ _ _ => True
    halts := fun _ _ _ _ _ _ => False
    post := fun _ _ _ _ _ _ s' => s'.V (5 + i) = some 1 }
  param := fun _ _ _ => ()
  gives := fun _ _ _ s x x' => Turns i s.S.C.length x x'
  takes := fun _ _ _ s x x' => Abides i s.S.C.length x x'
  needs := fun _ _ _ _ => [(2, .observe)]

/-! ## The interference of these terms -/

/-- A step of another context that the context `c` tolerates, between two states of the invariants. -/
def Steady (i c : Nat) (s s' : Shared) : Prop := s' = s ∨ (Yard s' ∧ Tallied s' ∧ Abides i c s s' ∧ ∃ (b : Nat) (d : Demand Θy) (o : Obs) (w : Edge × Option LVal), b ≠ c ∧ Succ b d s o w s')

/-- What is exercised is active (S1 §43). -/
theorem exercised_active {S : S3} {a : Nat} {m : Mode} (h : S.ExercisableAt a m) : S.Active a := by
  cases h with
  | base h₁ h₂ => exact ⟨_, h₁, h₂⟩
  | held h₁ h₂ => exact ⟨_, h₁, h₂⟩

section
variable {s s' : Shared} {b c f i : Nat} {d : Demand Θy} {o : Obs} {w : Edge × Option LVal}

/-- An authority of the frame, which is none of the first ones, stays as it is (B7.2): nobody else can exercise it, so no one ends its leaves. -/
theorem Yard.Holds.steady (h : Yard s) (h' : Yard s') (hs : Succ b d s o w s') (hb : c ≠ b) {a : Nat} {m : Mode} {ls : List Nat} (hh : Yard.Holds s c f a m ls) (ha : 4 ≤ a) : Yard.Holds s' c f a m ls := by
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  have hk := h.kernel
  have hstk : s'.S.stk c = s.S.stk c := foreign_stack hk hs hb (List.ne_nil_of_mem hh.live)
  have ht : (s'.S.view c).top = f := by
    obtain ⟨B, R, hB⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hh.live)
    rw [SC.view_top (hstk.trans hB), ← hh.top, SC.view_top hB]
  refine ⟨ht, hstk ▸ hh.live, ?_⟩
  rcases foreign_auth hk h'.kernel hs hb hy ya yh hh.live with ⟨z, hz, za, zm, zl, zh, -⟩ | ⟨-, p, r, g, rfl, -, hg, hm⟩
  · exact ⟨z, hz, za, zm.trans ym, zh.trans yh, zl.trans yl⟩
  · -- the provider of the O13 would descend from it
    have hact : s.S.flat.Active g := exercised_active (S := s.S.view b) hg.2.1
    exact absurd hm (h.above ha hact)

/-- The grant of the frame derives from `guarded`. -/
theorem Yard.Holds.steady_origin (h : Yard s) (h' : Yard s') (hs : Succ b d s o w s') {a : Nat} {m : Mode} {ls : List Nat} (hh : Yard.Holds s c f a m ls) (hh' : Yard.Holds s' c f a m ls) (ho : s.S.flat.org a = some 3) : s'.S.flat.org a = some 3 := by
  obtain ⟨y, hy, ya, -⟩ := hh.row
  obtain ⟨z, hz, za, -⟩ := hh'.row
  have hzo := succ_origin h.kernel h'.kernel hs hy hz za
  have hlt : 3 < a := h.kernel.1.1.2.origins a y 3 hy (by unfold S3.org at ho; rw [show s.S.flat.A[a]? = _ from hy] at ho; exact ho)
  have hanc : s.S.flat.ancs a = 3 :: s.S.flat.ancs 3 := chain_cons ho hlt
  unfold S3.org
  rw [show s'.S.flat.A[a]? = _ from hz]
  show z.origin = _
  rw [hzo, hanc]
  exact List.find?_cons_of_pos (decide_eq_true ⟨_, h'.slot, rfl⟩)

/-- A content that the frame can change is the same after a step of another context (S2 C43, C45). -/
theorem Yard.Holds.steady_content (h : Yard s) (h' : Yard s') (hs : Succ b d s o w s') (hb : c ≠ b) {a : Nat} {ls : List Nat} (hh : Yard.Holds s c f a .modify ls) (hh' : Yard.Holds s' c f a .modify ls) (ha : 4 ≤ a) {l : Nat} (hl : l ∈ ls) (h2 : l ≠ 2) : s'.V l = s.V l := by
  have key : ∀ {t : Shared}, Yard t → Yard.Holds t c f a .modify ls → cap t.S t.L.reg c l ≠ none := fun {t} ht hht => by
    obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hht.row
    exact allows_present (cap_covers_of ht.kernel.1.1.1 (ht.free hht (Mode.le_refl _)) (by rw [ht.effective_at ha hy ya (yl ▸ hl), ym]; exact .inr rfl))
  exact (foreign_leaf h.kernel h'.kernel hs (confined_free s) hb (key h hh) (key h' hh') (ordinary_iff.2 fun e => h2 (List.mem_singleton.1 e))).2.2

/-! ## What a task holds at its points -/

/-- Between two sections: the invariants, the only frame of the task, and its access to the lock value. -/
structure At (c f a : Nat) (s : Shared) : Prop where
  yard : Yard s
  tallied : Tallied s
  frame : f ≠ 0
  stack : s.S.stk c = [f]
  high : 4 ≤ a
  hold : Yard.Holds s c f a .observe [1, 2]

/-- In the section: the grant `g`, that the entry records, and the contents that it protects: the counter `x`, the mark `y` of the task and the other one, `n` (B7.19–20). -/
structure Grip (i c f a g n x y : Nat) (s : Shared) : Prop extends At c f a s where
  grant : Yard.Holds s c f g .modify [4, 5, 6]
  above : 4 ≤ g ∧ a ≠ g
  origin : s.S.flat.org g = some 3
  entry : s.L = ⟨[⟨3, some g⟩], []⟩
  counter : s.V 4 = some x ∧ x < 40
  mark : s.V (5 + i) = some y ∧ y ≤ 1
  other : s.V (6 - i) = some n ∧ n ≤ 1

theorem At.steady {a : Nat} (h : At c f a s) (hr : Steady i c s s') : At c f a s' := by
  rcases hr with rfl | ⟨h₁, h₂, -, b, d, o, w, hb, hs⟩
  · exact h
  · refine ⟨h₁, h₂, h.frame, (foreign_stack h.yard.kernel hs (Ne.symm hb) (by rw [h.stack]; nofun)).trans h.stack, h.high, h.hold.steady h.yard h₁ hs (Ne.symm hb) h.high⟩

theorem At.marked {a v : Nat} (_ : At c f a s) (hm : s.V (5 + i) = some v) (hr : Steady i c s s') : s'.V (5 + i) = some v := by
  rcases hr with rfl | ⟨-, -, h, -⟩
  · exact hm
  · exact h.own.trans hm

/-- **The section goes through what the others do**: the grant, its record and the protected contents (B7.20; S2 C43, C45). -/
theorem Grip.steady {a g n x y : Nat} (hi : i < 2) (h : Grip i c f a g n x y s) (hr : Steady i c s s') : Grip i c f a g n x y s' := by
  have hat := h.toAt.steady hr
  rcases hr with rfl | ⟨h₁, h₂, h₃, b, d, o, w, hb, hs⟩
  · exact h
  · have hg := h.grant.steady h.yard h₁ hs (Ne.symm hb) h.above.1
    have same : ∀ {l}, l ∈ [4, 5, 6] → s'.V l = s.V l := fun {l} hl => h.grant.steady_content h.yard h₁ hs (Ne.symm hb) hg h.above.1 hl (by rintro rfl; exact absurd hl (by decide))
    obtain ⟨z, hz, -, -, zh, -⟩ := h.grant.row
    refine ⟨hat, hg, h.above, h.grant.steady_origin h.yard h₁ hs hg h.origin, (h₃.lock g f z h.entry hz zh h.grant.live).trans h.entry, ⟨(same (by decide)).trans h.counter.1, h.counter.2⟩, ⟨(same ?_).trans h.mark.1, h.mark.2⟩, ⟨(same ?_).trans h.other.1, h.other.2⟩⟩
    all_goals match i, hi with
      | 0, _ | 1, _ => decide

end

/-! ## The function -/

/-- The section of the task whose mark is the element `k` of the storage: `let g = lock(m); g.counter += 1; g.mark = 1; unlock(m, g)`. -/
def counting (k : Nat) : List (Plan Θy Empty) := [once (.mutex (.acquire (.var 10) Yard.frameT)) (some 30), once (.pure (.field 1) [.var 30]) (some 31), once (.readV (.var 31)) (some 32), once (.pure .plus [.var 32, datum 1]) (some 33), once (.write (.var 31) (.var 33)),
  once (.pure (.field k) [.var 30]) (some 34), once (.write (.var 34) (datum 1)), once (.mutex (.unlock (.var 10) (.var 30)))]

/-- `count(m)`, for the mark of number `i`. -/
def count (i : Nat) : Func Θy Empty where
  name := 20 + i
  sig := tallySig
  schema := { params := [10] }
  body := series (counting (2 + i))

theorem count_code {i a p : Nat} : (count i).served a p = .seq (.seq (once (.write (.lit (.desig a p)) (datum 0))) .skip) (.block 0 none (series (counting (2 + i)))) := by
  rfl

/-! ## What the operations of a task have satisfied -/

/-- What the operations `h` of the task `u` have satisfied (B7.1; B7.2; B4.7.2): its guarantee; no dependence made at a place that was there before it; no creation; the discipline; and the invariant after them. -/
structure Led (i : Nat) (u : TaskUse) (C : Crew Θy Empty) (h : Past Θy Empty) : Prop where
  gives : ∀ y ∈ h, Turns i u.ctx y.pre y.post
  mild : ∀ y ∈ h, Mild (Φ := Φ) u.before.S.P.length y
  quiet : ∀ y ∈ h, ∀ e, ¬ y.Creates e
  governs : C.Governed u.ctx h
  yard : Yard (lastOf u.before h)

theorem Led.during {i : Nat} {u : TaskUse} {C : Crew Θy Empty} {h : Past Θy Empty} (hl : Led i u C h) : (tally i).During u C h where
  prefix_ := trivial
  gives := hl.gives
  governs := hl.governs
  covers := covers_seats hl.mild hl.quiet fun _ r x _ _ hx => by
    obtain ⟨-, rfl⟩ := hl.yard.deps r x hx
    exact ⟨_, hl.yard.slot, rfl⟩
  declares := Crew.declares_none hl.quiet
  answers := fun ⟨_, _, _, _, ⟨⟨r, hr, hd⟩, _⟩, _⟩ => absurd hd (hl.quiet r hr _)

theorem Led.nil {i : Nat} {u : TaskUse} {C : Crew Θy Empty} (h : Yard u.before) : Led i u C [] :=
  ⟨fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, fun _ h => absurd h List.not_mem_nil, Crew.governed_nil, h⟩

/-- One more operation, that keeps the places. -/
theorem Led.snoc {i : Nat} {u : TaskUse} {C : Crew Θy Empty} {h : Past Θy Empty} (hl : Led i u C h) {s s' : Shared} {d : Demand Θy} {o : Obs} {w : Edge × Option LVal} (hy : Yard s) (hy' : Yard s') (hs : Succ u.ctx d s o w s') (hP : s'.S.P = s.S.P) (hfree : d.Free) (hg : Turns i u.ctx s s') :
    Led i u C (h ++ [Rec.of u.ctx d o s s']) := by
  refine ⟨fun y hm => ?_, fun y hm => ?_, fun y hm e => ?_, Crew.governed_snoc hl.governs (fun d' o' e => ?_) (confined_free _), by rw [lastOf_snoc]; exact hy'⟩
  · rcases List.mem_append.1 hm with hm | hm
    · exact hl.gives y hm
    · cases List.mem_singleton.1 hm; exact hg
  · rcases List.mem_append.1 hm with hm | hm
    · exact hl.mild y hm
    · cases List.mem_singleton.1 hm; exact fun q r x _ hx => hy.same_seats hy' hs hP hx
  · rcases List.mem_append.1 hm with hm | hm
    · exact hl.quiet y hm e
    · cases List.mem_singleton.1 hm
      cases d <;> first | exact hfree.elim | exact fun h => (nomatch h)
  · cases (show (⟨.op _ (.core d) _ _ _, s, s'⟩ : Rec Θy Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); exact Crew.orderly_free hfree

/-- The judgment of the task `u` (B7.1). -/
def tallyWeave (T : Table Θy Empty) (i : Nat) (u : TaskUse) : Weave Θy := { ctx := u.ctx, rely := T.rely, pacts := T.pacts, assoc := T.assoc, tasks := T.tasks, cast := T.cast, owed := Led i u T.crew }

/-- A fact on the point, without deferred action nor payload. -/
def plainly {W : Weave Θy} (P : Point → Prop) (hP : ∀ pt s', P pt → W.rely W.ctx pt.st s' → P { pt with st := s' }) : Guise W := ⟨fun as _ pt => as = [] ∧ pt.pay = none ∧ P pt, fun _ _ pt s' ⟨h₁, h₂, h₃⟩ hr => ⟨h₁, h₂, hP pt s' h₃ hr⟩⟩

/-- A sequence of plans, each one with its fact before and after it. -/
theorem weft_series {W : Weave Θy} {m : Mach} {b : Bool} {ds : List Shelf} : ∀ (l : List (Plan Θy Empty)) (F : Nat → Guise W), l ≠ [] → (∀ (k : Nat) (hk : k < l.length), Weft W m b ds (F k) l[k] fun | none => F (k + 1) | some _ => .never W) →
    Weft W m b ds (F 0) (series l) fun | none => F l.length | some _ => .never W
  | [], _, h, _ => absurd rfl h
  | [_], _, _, h => h 0 (Nat.succ_pos _)
  | _ :: q :: l, F, _, h => .seq (h 0 (Nat.succ_pos _)) (weft_series (q :: l) (fun k => F (k + 1)) nofun fun k hk => h (k + 1) (Nat.succ_lt_succ hk)) fun _ _ _ _ _ h => h

section
variable {s s' : Shared} {c f i : Nat}

/-- The invariant of the contents, by the marks of the task and of the other one. -/
theorem tallied_of (hi : i < 2) {y n : Nat} (hy : s.V (5 + i) = some y ∧ y ≤ 1) (hn : s.V (6 - i) = some n ∧ n ≤ 1) (hx : Open s → s.V 4 = some (y + n)) : Tallied s := by
  match i, hi with
  | 0, _ => exact ⟨y, n, hy.2, hn.2, hy.1, hn.1, hx⟩
  | 1, _ => exact ⟨n, y, hn.2, hy.2, hn.1, hy.1, fun h => (hx h).trans (by rw [Nat.add_comm])⟩

/-- The marks of an available lock, and its counter. -/
theorem Tallied.split (hi : i < 2) (h : Tallied s) : ∃ y n, (s.V (5 + i) = some y ∧ y ≤ 1) ∧ (s.V (6 - i) = some n ∧ n ≤ 1) ∧ (Open s → s.V 4 = some (y + n)) := by
  obtain ⟨k₀, k₁, h₀, h₁, e₀, e₁, h₂⟩ := h
  match i, hi with
  | 0, _ => exact ⟨k₀, k₁, ⟨e₀, h₀⟩, ⟨e₁, h₁⟩, h₂⟩
  | 1, _ => exact ⟨k₁, k₀, ⟨e₁, h₁⟩, ⟨e₀, h₀⟩, fun h => (h₂ h).trans (by rw [Nat.add_comm])⟩

/-- The guarantee, for an operation that ends no context: the registry changes from an available lock, or from a grant that the frame holds. -/
theorem turns_of (h' : Yard s') (hC : s'.S.C = s.S.C) (hstk : s.S.stk c = [f]) (ht : Tallied s') (ho : s'.V (6 - i) = s.V (6 - i)) (hL : s'.L = s.L ∨ Open s ∨ ∃ (g : Nat) (y : Authority), s.L = ⟨[⟨3, some g⟩], []⟩ ∧ s.S.A[g]? = some y ∧ y.holder = .frame f) : Turns i c s s' := by
  refine ⟨by rw [hC], fun _ _ => ⟨h', ht⟩, ho, fun g n y hg hy hn hnot => ?_, fun hd => ?_⟩
  · rcases hL with e | e | ⟨g', y', e, hy', hh⟩
    · exact e
    · cases (show s.L = _ from e).symm.trans hg
    · cases e.symm.trans hg
      cases hy'.symm.trans hy
      cases hh.symm.trans hn
      exact absurd (by rw [hstk]; exact .head _) hnot
  · have hl : s'.S.Live c := SC.live_of_stk (by unfold SC.stk at hstk ⊢; rw [hC, hstk]; nofun)
    exact absurd hl (not_live_of_done hd)

end

/-- A pure operation on the state of the invariant (B1.4.6): it changes nothing. -/
theorem pure_ok {s : Shared} (h : Yard s) {c : Nat} {f : Θy.PureOp} {vs : List LVal} (h₁ : Θy.pureDom f vs) (h₂ : Θy.LocalOK (Θy.pureTy f) (Θy.pureFn f vs)) (h₃ : Projects s.S.P vs (Θy.pureFn f vs)) :
    Legal c (.pure f vs : Demand Θy) s ∧ ∀ o w s', Succ c (.pure f vs : Demand Θy) s o w s' → s' = s ∧ w = (.normal, some (Θy.pureFn f vs)) :=
  ⟨⟨trivial, h.encapsulated fun _ _ hl => absurd hl List.not_mem_nil, h₁, h₂, h₃⟩, fun _ _ _ hs => ⟨Yard.still (kout_ok hs.1 hs.2.2.1).2.2.2 hs.2.2.2.1 hs.2.2.2.2.1, hs.2.2.2.2.2⟩⟩

/-- An element of the protected storage, by the grant (B1.4.6, projections). -/
theorem field_ok {s : Shared} (h : Yard s) {c g k : Nat} (hk : k ∈ [1, 2, 3]) : Legal c (.pure (.field k) [.desig g 3] : Demand Θy) s ∧ ∀ o w s', Succ c (.pure (.field k) [.desig g 3] : Demand Θy) s o w s' → s' = s ∧ w = (.normal, some (.desig g (3 + k))) :=
  have hk' : 3 + k < ground.length ∧ partOf ground (3 + k) 3 := (by decide : ∀ k ∈ [1, 2, 3], 3 + k < ground.length ∧ partOf ground (3 + k) 3) k hk
  pure_ok h trivial trivial fun t ht => by
    cases List.mem_singleton.1 ht
    exact ⟨(g, 3), by simp [LVal.designs], rfl, (h.base.partOf hk'.1).2 hk'.2⟩

/-- An operation that changes nothing satisfies the guarantee. -/
theorem At.idle {s : Shared} {c f a i : Nat} (h : At c f a s) : Turns i c s s := turns_of h.yard rfl h.stack h.tallied rfl (.inl rfl)

/-- **A write of one element of the protected storage, under the grant** (O10; B7.20). -/
theorem Grip.writes {s : Shared} {i c f a g n x y l v : Nat} (hg : Grip i c f a g n x y s) (hl : l ∈ [4, 5, 6]) (hv : v < 40) : Legal c (.write g l [v] : Demand Θy) s ∧ ∀ o w s', Succ c (.write g l [v] : Demand Θy) s o w s' →
    w = (.normal, none) ∧ Yard s' ∧ s'.S.P = s.S.P ∧ s'.S.C = s.S.C ∧ s'.S.A = s.S.A ∧ s'.L = s.L ∧ s'.V l = some v ∧ ∀ k, k ≠ l → s'.V k = s.V k := by
  have hY := hg.yard
  have hl7 : l < 7 := (by decide : ∀ l ∈ [4, 5, 6], l < 7) l hl
  have hreg : region s.S l = [l] := (hY.region_at hl7).trans ((by decide : ∀ l ∈ [4, 5, 6], footprint ground l = [l]) l hl)
  have h12 := (by decide : ∀ l ∈ [4, 5, 6], l ≠ 2 ∧ l ≠ 1) l hl
  refine ⟨hY.writes hg.grant hg.above.1 (hY.usable hl7) (fun k hk => ?_) (by rw [hreg]; rfl) (fun k hk => by cases List.mem_singleton.1 hk; omega), fun o w s' hs => ?_⟩
  · rw [hreg] at hk; cases List.mem_singleton.1 hk; exact ⟨hl, h12⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hY.wrote hs (by rw [hreg]; exact fun e => h12.1 (List.mem_singleton.1 e).symm) (fun k hk => by cases List.mem_singleton.1 hk; omega)
    refine ⟨h₂, h₁, ?_, h₄, h₃, h₅, ?_, fun k hk => ?_⟩
    · rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; rfl
    · rw [h₆, hreg]; simp [assoc]
    · rw [h₆, hreg, ite_eq_right (fun e => hk (List.mem_singleton.1 e))]

/-- The section goes on after such a write, with the new contents. -/
theorem Grip.after {s s' : Shared} {i c f a g n x y x' y' : Nat} (hi : i < 2) (hg : Grip i c f a g n x y s) (h : Yard s') (hC : s'.S.C = s.S.C) (hA : s'.S.A = s.S.A) (hL : s'.L = s.L) (hx : s'.V 4 = some x' ∧ x' < 40) (hy : s'.V (5 + i) = some y' ∧ y' ≤ 1) (hn : s'.V (6 - i) = s.V (6 - i)) :
    Grip i c f a g n x' y' s' ∧ Turns i c s s' := by
  have hn' := hg.other
  rw [← hn] at hn'
  have hstk : s'.S.stk c = [f] := by unfold SC.stk; rw [hC]; exact hg.stack
  have hold : ∀ {b : Nat} {m : Mode} {ls : List Nat}, Yard.Holds s c f b m ls → Yard.Holds s' c f b m ls := fun hh => ⟨SC.view_top hstk, by rw [hstk]; exact .head _, by rw [hA]; exact hh.row⟩
  have htal : Tallied s' := tallied_of hi hy hn' fun e => by cases ((show s'.L = _ from e).symm.trans hL).trans hg.entry
  exact ⟨⟨⟨h, htal, hg.frame, hstk, hg.high, hold hg.hold⟩, hold hg.grant, hg.above, by unfold S3.org; rw [show s'.S.flat.A = s.S.flat.A from hA]; exact hg.origin, hL.trans hg.entry, hx, hy, hn'⟩, turns_of h hC hg.stack htal hn (.inl hL)⟩

/-- **An operation of a task, on its facts.** -/
theorem weft_op {T : Table Θy Empty} {i : Nat} {u : TaskUse} {m : Mach} {b : Bool} {ds : List Shelf} {P Q : Point → Prop} {hP : ∀ pt s', P pt → T.rely u.ctx pt.st s' → P { pt with st := s' }} {hQ : ∀ pt s', Q pt → T.rely u.ctx pt.st s' → Q { pt with st := s' }} {h : Head Θy Empty} {x : Option Nat}
    (H : ∀ pt, pt.pay = none → P pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal u.ctx d pt.st ∧ d.Free ∧ Covered Θy pt.st.S d ∧ Yard pt.st ∧ ∀ o w st', Adm m d pt.st o → Succ u.ctx d pt.st o w st' → w.1 = .normal ∧ Yard st' ∧ st'.S.P = pt.st.S.P ∧ Turns i u.ctx pt.st st' ∧ Q ⟨bind pt.env x w.2, none, st'⟩) :
    Weft (tallyWeave T i u) m b ds (plainly P hP) (.op h x .skip .skip) (fun | none => plainly Q hQ | some _ => .never _) := by
  refine Weft.op (fun as l pt ho ⟨has, hpay, hp⟩ => ?_) ⟨[], fun _ _ _ _ _ r hr => absurd hr List.not_mem_nil⟩
  obtain ⟨d, h₁, h₂, h₃, h₄, h₅, h₆⟩ := H pt hpay hp
  refine ⟨d, h₁, h₂, h₄, fun o w st' hd hs => ?_⟩
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h₆ o w st' hd hs
  exact ⟨g₁, Led.snoc ho h₅ g₂ hs g₃ h₃ g₄, has, hpay, by rw [← hpay] at g₅; exact g₅⟩

/-- **The facts of a task at its points**: before the section, after each of its operations, and after its release. -/
def Stage (i c f a : Nat) : Nat → Point → Prop
  | 0, pt => At c f a pt.st ∧ pt.st.V (5 + i) = some 0 ∧ pt.env 10 = some (.desig a 0)
  | 1, pt => ∃ g n, Grip i c f a g n n 0 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3)
  | 2, pt => ∃ g n, Grip i c f a g n n 0 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3) ∧ pt.env 31 = some (.desig g 4)
  | 3, pt => ∃ g n, Grip i c f a g n n 0 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3) ∧ pt.env 31 = some (.desig g 4) ∧ pt.env 32 = some (.data [n])
  | 4, pt => ∃ g n, Grip i c f a g n n 0 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3) ∧ pt.env 31 = some (.desig g 4) ∧ pt.env 33 = some (.data [n + 1])
  | 5, pt => ∃ g n, Grip i c f a g n (n + 1) 0 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3)
  | 6, pt => ∃ g n, Grip i c f a g n (n + 1) 0 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3) ∧ pt.env 34 = some (.desig g (5 + i))
  | 7, pt => ∃ g n, Grip i c f a g n (n + 1) 1 pt.st ∧ pt.env 10 = some (.desig a 0) ∧ pt.env 30 = some (.desig g 3)
  | _, pt => At c f a pt.st ∧ pt.st.V (5 + i) = some 1

theorem Stage.steady {i c f a : Nat} (hi : i < 2) : ∀ {k : Nat} {pt : Point} {s' : Shared}, Stage i c f a k pt → Steady i c pt.st s' → Stage i c f a k { pt with st := s' }
  | 0, _, _, ⟨h₁, h₂, h₃⟩, hr => ⟨h₁.steady hr, h₁.marked h₂ hr, h₃⟩
  | 1, _, _, ⟨g, n, h, h'⟩, hr | 2, _, _, ⟨g, n, h, h'⟩, hr | 3, _, _, ⟨g, n, h, h'⟩, hr | 4, _, _, ⟨g, n, h, h'⟩, hr | 5, _, _, ⟨g, n, h, h'⟩, hr | 6, _, _, ⟨g, n, h, h'⟩, hr | 7, _, _, ⟨g, n, h, h'⟩, hr => ⟨g, n, h.steady hi hr, h'⟩
  | _ + 8, _, _, ⟨h₁, h₂⟩, hr => ⟨h₁.steady hr, h₁.marked h₂ hr⟩

section
variable {T : Table Θy Empty} {i : Nat} {u : TaskUse} {m : Mach} {b : Bool} {ds : List Shelf} {f a : Nat}

/-- The fact of the stage `k`. -/
def staged (T : Table Θy Empty) (i : Nat) (u : TaskUse) (f a : Nat) (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') (k : Nat) : Guise (tallyWeave T i u) := plainly (Stage i u.ctx f a k) fun _ _ h h' => h.steady hi (hr _ _ h')

/-- The acquisition (S2 C16): the grant, and what the invariant gives of the contents. -/
theorem step0 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 0) (once (.mutex (.acquire (.var 10) Yard.frameT)) (some 30)) fun | none => staged T i u f a hi hr 1 | some _ => .never _ :=
  weft_op fun pt _ ⟨hat, hm, h10⟩ => by
  have hY := hat.yard
  obtain ⟨x, hL⟩ := hY.reg
  refine ⟨.mutex (.acquire (a, 0) Yard.frameT), by simp [Head.request, MutexOp.bound, Opd.eval, h10, LVal.desig?], hY.acquires hat.hold hat.high hL, trivial, trivial, hY, fun o w st' _ hs => ?_⟩
  obtain ⟨hY', hw, ho, hL', hA, hC, hV⟩ := hY.acquired hs rfl
  obtain ⟨y, n, hy, hn, hx⟩ := hat.tallied.split hi
  cases hy.1.symm.trans hm
  have hx := hx ho
  rw [Nat.zero_add] at hx
  have hstk : st'.S.stk u.ctx = [f] := by unfold SC.stk; rw [hC]; exact hat.stack
  have ht : (st'.S.view u.ctx).top = f := SC.view_top hstk
  have hlt := lt_of_getElem? hat.hold.row.choose_spec.1
  have h3 := lt_of_getElem? hY.slot
  have hget : st'.S.A[pt.st.S.A.length]? = some ⟨.modify, some 3, [4, 5, 6], .frame f, true⟩ := by
    rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hat.hold.top]; rfl
  have hhold : Yard.Holds st' u.ctx f a .observe [1, 2] := by
    obtain ⟨z, hz, hz'⟩ := hat.hold.row
    exact ⟨ht, by rw [hstk]; exact .head _, z, by rw [hA, List.getElem?_append_left hlt]; exact hz, hz'⟩
  have htal : Tallied st' := tallied_of hi (y := 0) (n := n) ⟨by rw [hV]; exact hm, by decide⟩ ⟨by rw [hV]; exact hn.1, hn.2⟩ fun e => by cases (show st'.L = _ from hL').symm.trans e
  refine ⟨by rw [hw], hY', ?_, turns_of hY' hC hat.stack htal (by rw [hV]) (.inr (.inl ho)), pt.st.S.A.length, n, ⟨⟨hY', htal, hat.frame, hstk, hat.high, hhold⟩, ⟨ht, by rw [hstk]; exact .head _, _, hget, rfl, rfl, rfl, rfl⟩, ⟨h3, Nat.ne_of_lt hlt⟩, ?_, hL', ⟨by rw [hV]; exact hx, Nat.lt_of_le_of_lt hn.2 (by decide)⟩, ⟨by rw [hV]; exact hm, by decide⟩, ⟨by rw [hV]; exact hn.1, hn.2⟩⟩, by rw [hw]; exact h10, by rw [hw]; rfl⟩
  · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
    rw [hS]; simp only [effS]; split <;> rfl
  · unfold S3.org; rw [show st'.S.flat.A[_]? = _ from hget]; rfl

/-- The designation of the counter. -/
theorem step1 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 1) (once (.pure (.field 1) [.var 30]) (some 31)) fun | none => staged T i u f a hi hr 2 | some _ => .never _ :=
  weft_op fun pt _ ⟨g, n, hg, h10, h30⟩ => by
  obtain ⟨h₁, h₂⟩ := field_ok hg.yard (c := u.ctx) (g := g) (k := 1) (by decide)
  refine ⟨.pure (.field 1) [.desig g 3], by simp [Head.request, evalAll, Opd.eval, h30], h₁, trivial, trivial, hg.yard, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := h₂ o w st' hs
  exact ⟨rfl, hg.yard, rfl, hg.toAt.idle, g, n, hg, h10, h30, rfl⟩

/-- The read of the counter, under the grant. -/
theorem step2 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 2) (once (.readV (.var 31)) (some 32)) fun | none => staged T i u f a hi hr 3 | some _ => .never _ :=
  weft_op fun pt _ ⟨g, n, hg, h10, h30, h31⟩ => by
  have hY := hg.yard
  have hreg : region pt.st.S 4 = [4] := (hY.region_at (by decide)).trans (by decide)
  have hcell : ∀ {l}, l ∈ region pt.st.S 4 → l = 4 := fun h => by rw [hreg] at h; exact List.mem_singleton.1 h
  refine ⟨.readV g 4, by simp [Head.request, Opd.eval, h31, LVal.desig?], hY.reads hg.grant hg.above.1 (hY.usable (by decide)) fun l hl => (by
    cases hcell hl; exact ⟨by decide, by decide, hY.init 4 (by decide) (by decide) (by decide), n, Nat.lt_trans hg.counter.2 (by decide), hg.counter.1⟩), trivial, trivial, hY, fun o w st' ho hs => ?_⟩
  obtain ⟨rfl, vs, -, hlen, rfl, hv⟩ := readV_binds ho hs
  have hv := hv 4 (by rw [hreg]; exact .head _) (ordinary_iff.2 (by decide))
  rw [hreg] at hlen hv
  match vs, hlen with
  | [x], _ =>
    have hx : some x = some n := by have : assoc [4] [x] 4 = some x := by simp [assoc]
                                    exact this.symm.trans (hv.trans hg.counter.1)
    cases hx
    exact ⟨rfl, hY, rfl, hg.toAt.idle, g, n, hg, h10, h30, h31, rfl⟩

/-- The new value. -/
theorem step3 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 3) (once (.pure .plus [.var 32, datum 1]) (some 33)) fun | none => staged T i u f a hi hr 4 | some _ => .never _ :=
  weft_op fun pt _ ⟨g, n, hg, h10, h30, h31, h32⟩ => by
  obtain ⟨h₁, h₂⟩ := pure_ok hg.yard (c := u.ctx) (f := .plus) (vs := [.data [n], .data [1]]) trivial (rfl : [(n + 1) % 100].length = 1) projects_data
  refine ⟨.pure .plus [.data [n], .data [1]], by simp [Head.request, evalAll, Opd.eval, h32], h₁, trivial, trivial, hg.yard, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := h₂ o w st' hs
  refine ⟨rfl, hg.yard, rfl, hg.toAt.idle, g, n, hg, h10, h30, h31, ?_⟩
  have e : (n + 1) % 100 = n + 1 := Nat.mod_eq_of_lt (by have := hg.other.2; omega)
  exact congrArg (fun k => some (LVal.data [k])) e

/-- The write of the counter: the invariant does not hold here. -/
theorem step4 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 4) (once (.write (.var 31) (.var 33))) fun | none => staged T i u f a hi hr 5 | some _ => .never _ :=
  weft_op fun pt _ ⟨g, n, hg, h10, h30, h31, h33⟩ => by
  obtain ⟨h₁, h₂⟩ := hg.writes (l := 4) (v := n + 1) (by decide) (by have := hg.other.2; omega)
  refine ⟨.write g 4 [n + 1], by simp [Head.request, Opd.eval, h31, h33, LVal.desig?, LVal.data?], h₁, trivial, trivial, hg.yard, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := h₂ o w st' hs
  obtain ⟨k₁, k₂⟩ := hg.after hi g₁ g₃ g₄ g₅ ⟨g₆, by have := hg.other.2; omega⟩ ⟨(g₇ _ (by omega)).trans hg.mark.1, hg.mark.2⟩ (g₇ _ (by omega))
  exact ⟨rfl, g₁, g₂, k₂, g, n, k₁, h10, h30⟩

/-- The designation of the mark. -/
theorem step5 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 5) (once (.pure (.field (2 + i)) [.var 30]) (some 34)) fun | none => staged T i u f a hi hr 6 | some _ => .never _ := by
  have hk : 2 + i ∈ [1, 2, 3] := by match i, hi with | 0, _ | 1, _ => decide
  have e : 5 + i = 3 + (2 + i) := by omega
  generalize 2 + i = k at hk e
  refine weft_op fun pt _ ⟨g, n, hg, h10, h30⟩ => ?_
  obtain ⟨h₁, h₂⟩ := field_ok hg.yard (c := u.ctx) (g := g) hk
  refine ⟨.pure (.field k) [.desig g 3], by simp [Head.request, evalAll, Opd.eval, h30], h₁, trivial, trivial, hg.yard, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, rfl⟩ := h₂ o w st' hs
  exact ⟨rfl, hg.yard, rfl, hg.toAt.idle, g, n, hg, h10, h30, by rw [e]; rfl⟩

/-- The write of the mark, which gives the relation back. -/
theorem step6 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 6) (once (.write (.var 34) (datum 1))) fun | none => staged T i u f a hi hr 7 | some _ => .never _ :=
  weft_op fun pt _ ⟨g, n, hg, h10, h30, h34⟩ => by
  obtain ⟨l, hl⟩ : ∃ l, l = 5 + i := ⟨_, rfl⟩
  have h34 : pt.env 34 = some (.desig g l) := by rw [hl]; exact h34
  have hm : l ∈ [4, 5, 6] := by have : l = 5 ∨ l = 6 := by omega
                                rcases this with rfl | rfl <;> decide
  obtain ⟨h₁, h₂⟩ := hg.writes (l := l) (v := 1) hm (by decide)
  refine ⟨.write g l [1], by simp [Head.request, Opd.eval, h34, LVal.desig?, LVal.data?], h₁, trivial, trivial, hg.yard, fun o w st' _ hs => ?_⟩
  obtain ⟨rfl, g₁, g₂, g₃, g₄, g₅, g₆, g₇⟩ := h₂ o w st' hs
  obtain ⟨k₁, k₂⟩ := hg.after hi g₁ g₃ g₄ g₅ ⟨(g₇ _ (by omega)).trans hg.counter.1, hg.counter.2⟩ ⟨hl ▸ g₆, by decide⟩ (g₇ _ (by omega))
  exact ⟨rfl, g₁, g₂, k₂, g, n, k₁, h10, h30⟩

/-- The release (S2 C17), where the invariant holds. -/
theorem step7 (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr 7) (once (.mutex (.unlock (.var 10) (.var 30)))) fun | none => staged T i u f a hi hr 8 | some _ => .never _ :=
  weft_op fun pt _ ⟨g, n, hg, h10, h30⟩ => by
  have hY := hg.yard
  obtain ⟨z, hz, za, zm, zh, zl⟩ := id hg.grant.row
  refine ⟨.mutex (.unlock (a, 0) (g, 3)), by simp [Head.request, MutexOp.bound, Opd.eval, h10, h30, LVal.desig?], hY.unlocks hg.hold hg.high hg.grant hg.origin hg.above.1 hg.above.2 hg.entry, trivial, trivial, hY, fun o w st' _ hs => ?_⟩
  obtain ⟨g₁, rfl, hL, hA, hC, hV⟩ := hY.released hs hz zh hg.above.1
  have hstk : st'.S.stk u.ctx = [f] := by unfold SC.stk; rw [hC]; exact hg.stack
  have hm : st'.V (5 + i) = some 1 := by rw [hV]; exact hg.mark.1
  have htal : Tallied st' := tallied_of hi (y := 1) (n := n) ⟨hm, by decide⟩ ⟨by rw [hV]; exact hg.other.1, hg.other.2⟩ fun _ => by rw [hV, hg.counter.1, Nat.add_comm]
  refine ⟨rfl, g₁, ?_, turns_of g₁ hC hg.stack htal (by rw [hV]) (.inr (.inr ⟨g, z, hg.entry, hz, zh⟩)), ⟨g₁, htal, hg.frame, hstk, hg.high, SC.view_top hstk, by rw [hstk]; exact .head _, ?_⟩, hm⟩
  · rw [(kout_ok hs.1 hs.2.2.1).2.2.2]
    show (releaseEff (pt.st.S.view u.ctx) g).P = _
    unfold releaseEff; rw [show (pt.st.S.view u.ctx).A[g]? = some z from hz]; rfl
  · obtain ⟨y, hy, hy'⟩ := hg.hold.row
    exact ⟨y, by rw [hA, List.getElem?_set_ne (Ne.symm hg.above.2)]; exact hy, hy'⟩

theorem count_steps (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : ∀ (k : Nat) (hk : k < (counting (2 + i)).length), Weft (tallyWeave T i u) m b ds (staged T i u f a hi hr k) (counting (2 + i))[k] fun | none => staged T i u f a hi hr (k + 1) | some _ => .never _
  | 0, _ => step0 hi hr
  | 1, _ => step1 hi hr
  | 2, _ => step2 hi hr
  | 3, _ => step3 hi hr
  | 4, _ => step4 hi hr
  | 5, _ => step5 hi hr
  | 6, _ => step6 hi hr
  | 7, _ => step7 hi hr
  | k + 8, hk => absurd hk (by simp [counting])

/-! ## The start and the end of a task -/

/-- The fact of the start: that of the stage 0, with the cell of the frame, `z`, and its root authority, `r`. -/
def Begun (i c f a r z : Nat) (pt : Point) : Prop := Stage i c f a 0 pt ∧ Yard.Holds pt.st c f r .modify [z] ∧ region pt.st.S z = [z] ∧ 4 ≤ r ∧ 7 ≤ z

theorem Begun.steady {c r z : Nat} (hi : i < 2) {pt : Point} {s' : Shared} (h : Begun i c f a r z pt) (hr : Steady i c pt.st s') : Begun i c f a r z { pt with st := s' } := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := h
  refine ⟨h₀.steady hi hr, ?_⟩
  rcases hr with e | ⟨g₁, -, -, b, d, o, w, hb, hs⟩
  · subst e; exact ⟨h₁, h₂, h₃, h₄⟩
  · have hz : z < pt.st.S.P.length := by
      have : z ∈ region pt.st.S z := by rw [h₂]; exact .head _
      exact (mem_footprint.1 this).1
    exact ⟨h₁.steady h₀.1.yard g₁ hs (Ne.symm hb) h₃, ((succ_extends hs).region_eq hz).trans h₂, h₃, h₄⟩

/-- **The code of a task**, from its start to its normal end (B7.1; B7.20). -/
theorem count_weft (hi : i < 2) (hr : ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Weft (tallyWeave T i u) m b ds (plainly (Begun i u.ctx f a u.auth u.place) fun _ _ h h' => h.steady hi (hr _ _ h')) ((count i).served u.auth u.place) fun | none => staged T i u f a hi hr 8 | some _ => .never _ := by
  rw [count_code]
  refine Weft.seq (R := fun | none => staged T i u f a hi hr 0 | some _ => .never _) (Weft.seq (R := fun | none => staged T i u f a hi hr 0 | some _ => .never _) (weft_op fun pt _ ⟨⟨hat, hm, h10⟩, hr₀, hreg, hr4, hz⟩ => ?_) (Weft.skip fun _ _ _ h => h) fun _ _ _ _ _ h => h) ?_ fun _ _ _ _ _ h => h
  · -- the cell of the frame
    have hY := hat.yard
    obtain ⟨y, hy, ya, -, -, yl⟩ := id hr₀.row
    have hzr : u.place ∈ region pt.st.S u.place := by rw [hreg]; exact .head _
    have hu : pt.st.S.flat.Usable u.place := Decidable.byContradiction fun hn => hY.kernel.1.2.1.2.2 _ y hy ya u.place hn u.place hzr (by rw [yl]; exact .head _)
    refine ⟨.write u.auth u.place [0], by simp [Head.request, Opd.eval, LVal.desig?, LVal.data?], hY.writes hr₀ hr4 hu (fun l hl => ?_) (by rw [hreg]; rfl) (by decide), trivial, trivial, hY, fun o w st' _ hs => ?_⟩
    · rw [hreg] at hl; cases List.mem_singleton.1 hl; exact ⟨.head _, by omega, by omega⟩
    · obtain ⟨g₁, rfl, hA, hC, hL, hV⟩ := hY.wrote hs (by rw [hreg]; exact fun e => by have := List.mem_singleton.1 e; omega) (by decide)
      have same : ∀ {l}, l < 7 → st'.V l = pt.st.V l := fun {l} hl => by rw [hV, hreg, ite_eq_right fun e => by have := List.mem_singleton.1 e; omega]
      have hstk : st'.S.stk u.ctx = [f] := by unfold SC.stk; rw [hC]; exact hat.stack
      have hopen : Open st' → Open pt.st := fun e => hL.symm.trans e
      have htal : Tallied st' := by
        obtain ⟨k₀, k₁, h₀, h₁, e₀, e₁, h₂⟩ := hat.tallied
        exact ⟨k₀, k₁, h₀, h₁, (same (by decide)).trans e₀, (same (by decide)).trans e₁, fun e => (same (by decide)).trans (h₂ (hopen e))⟩
      exact ⟨rfl, g₁, by rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; rfl, turns_of g₁ hC hat.stack htal (same (by omega)) (.inl hL), ⟨g₁, htal, hat.frame, hstk, hat.high, SC.view_top hstk, by rw [hstk]; exact .head _, by rw [hA]; exact hat.hold.row⟩, (same (by omega)).trans hm, h10⟩
  · refine Weft.block (R := fun | none => staged T i u f a hi hr 8 | some _ => .never _) (weft_series (counting (2 + i)) (staged T i u f a hi hr) nofun (count_steps hi hr)) (fun w as l pt h => ?_) (fun _ _ _ _ h => h) fun w as l pt _ h => h.elim
    cases w with
    | none => exact h.2.1
    | some => exact h.elim

/-- **The C7 of a task** (B7.11): it is legal after the release, and it satisfies the guarantee and the relation of the end. -/
theorem count_closes (hi : i < 2) (hc : u.ctx ≠ 0) {C : Crew Θy Empty} {h : Past Θy Empty} (hl : Led i u C h) {pt : Point} (hp : Stage i u.ctx f a 8 pt) :
    Legal u.ctx (.finish : Demand Θy) pt.st ∧ ∀ o w st', Succ u.ctx (.finish : Demand Θy) pt.st o w st' → (tally i).During u C (h ++ [Rec.of u.ctx .finish o pt.st st']) ∧ (tally i).Post u C (h ++ [Rec.of u.ctx .finish o pt.st st']) st' := by
  obtain ⟨hat, hm⟩ := hp
  have hY := hat.yard
  refine ⟨hY.finishes hc hat.frame hat.stack, fun o w st' hs => ?_⟩
  obtain ⟨g₁, hL, hV⟩ := hY.popped (d := .finish) trivial hat.frame hat.stack hs
  have hm' : st'.V (5 + i) = some 1 := (hV _ (by omega)).trans hm
  have htal : Tallied st' := by
    obtain ⟨k₀, k₁, h₀, h₁, e₀, e₁, h₂⟩ := hat.tallied
    exact ⟨k₀, k₁, h₀, h₁, (hV 5 (by decide)).trans e₀, (hV 6 (by decide)).trans e₁, fun e => (hV 4 (by decide)).trans (h₂ (hL.symm.trans e))⟩
  have hP : st'.S.P = pt.st.S.P := by rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; rfl
  have hled := hl.snoc hY g₁ hs hP trivial ⟨succ_created hs, fun _ _ => ⟨g₁, htal⟩, hV _ (by omega), fun _ _ _ _ _ _ _ => hL, fun _ => hm'⟩
  have hdu := hled.during
  refine ⟨hdu, hm', ?_, nofun, hdu.declares⟩
  have := hdu.covers
  rw [lastOf_snoc] at this; exact this

/-- **The start of a task** (B7.3; B7.5): after the creation, the frame holds the access that its creator has yielded, and its cell. -/
theorem count_starts (hen : Enrolled i u.creator u.args u.before) (ht : u.args = ⟨[(0, .desig a 0)], [], none⟩) {o : Obs} {w : Edge × Option LVal} {st : Shared} (hs : Succ u.creator (u.depart (count i)) u.before o w st) :
    Begun i u.ctx u.before.S.nF a u.auth u.place ⟨(count i).env u.auth u.place u.args, none, st⟩ := by
  obtain ⟨⟨a', ht', ha, hh⟩, hY, htal, hm⟩ := hen
  cases ht.symm.trans ht'
  have hd : u.depart (count i) = .launch [a] [(none, 0)] [] := by unfold TaskUse.depart Func.departs; rw [ht]; rfl
  rw [hd] at hs
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  obtain ⟨g₁, hL, hV, hstk, hAa, -, -⟩ := hY.created hs hy ha
  obtain ⟨hr, hreg, hu⟩ := hY.celled hs
  have hf : u.before.S.nF ≠ 0 := Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) (hY.kernel.1.1.1.bound 0 hY.frame₀))
  have htop := SC.view_top hstk
  have hlive : u.before.S.nF ∈ st.S.stk u.ctx := by rw [show st.S.stk u.ctx = _ from hstk]; exact .head _
  have h7 : ground.length ≤ u.before.S.P.length := hY.base.len
  have hge : ground.length = 7 := rfl
  have h3 := lt_of_getElem? hY.slot
  refine ⟨⟨⟨g₁, ?_, hf, hstk, ha, htop, hlive, _, hAa, ya, ym, rfl, yl⟩, by rw [hV]; exact hm, ?_⟩, ⟨htop, hlive, _, hr, rfl, rfl, rfl, rfl⟩, hreg, h3, Nat.le_trans (Nat.le_of_eq hge.symm) h7⟩
  · unfold Tallied Open; rw [hV, hL]; exact htal
  · rw [ht]; rfl

theorem count_formed : ∀ i < 2, (count i).Formed := by decide

theorem counting_sited {S : Nat → Option Sig} {k : Nat} (p : Plan Θy Empty) (hp : p ∈ counting k) : Sited S p := by
  simp only [counting, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact .op .skip .skip

/-- A sequence of such plans is one. -/
theorem series_frag {W : Weave Θy} : ∀ (l : List (Plan Θy Empty)) (A : Option Way → Bool), A none = true → (∀ p ∈ l, ∀ B : Option Way → Bool, B none = true → Frag W B p) → Frag W A (series l) := fun l => by
  induction l with
  | nil => exact fun _ h _ => h
  | cons p l ih =>
    intro A h hl
    cases l with
    | nil => exact hl p (.head _) A h
    | cons q l => exact ⟨hl p (.head _) _ rfl, ih A h fun x hx => hl x (.tail _ hx)⟩

theorem counting_frag {W : Weave Θy} {k : Nat} : Frag W (fun | none => true | some w => decide (w.target = 0) || false) (series (counting k)) := by
  refine series_frag _ _ rfl fun p hp B hB => ?_
  simp only [counting, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨hB, rfl, rfl, nofun⟩

/-- The plan of a task is one of the forms of the tool. -/
theorem count_frag {W : Weave Θy} {i a p : Nat} : Frag W (·.isNone) ((count i).served a p) := by
  rw [count_code]
  exact ⟨⟨⟨rfl, rfl, rfl, nofun⟩, rfl⟩, rfl, counting_frag⟩

/-- **The function is verified against its contract** (B7.1; B6.15.2), for every use of it, under every interference that it tolerates, on both machines. -/
theorem count_undertaken {i : Nat} (hi : i < 2) (hr : ∀ u, T.cast u.ctx = some u → u.fn = 20 + i → KInvCA u.before.S → ∀ s s', T.rely u.ctx s s' → Steady i u.ctx s s') : Undertaken T (Ext.empty Θy) m (tally i) (count i) := by
  refine ⟨rfl, ?_, ?_, ⟨rfl, rfl⟩, fun u hfn hcast _ hen _ hk => ?_⟩
  · exact count_formed i hi
  · exact series_sited fun p hp => counting_sited p hp
  have hen : Enrolled i u.creator u.args u.before := hen
  have hr := hr u hcast hfn hk
  have hc0 : u.ctx ≠ 0 := fun e => by
    have := hk.1.1.1.initial
    have e : u.before.S.C.length = 0 := e
    rw [List.getElem?_eq_none (by omega)] at this; exact this
  obtain ⟨a, ht, -⟩ := id hen.args
  -- the access of the frame is the operand of the creation
  let F₀ : Guise (tallyWeave T i u) := plainly (fun pt => Begun i u.ctx u.before.S.nF a u.auth u.place pt) fun _ _ h h' => h.steady hi (hr _ _ h')
  let Q : Option Way → Guise (tallyWeave T i u) := fun | none => staged T i u u.before.S.nF a hi hr 8 | some _ => .never _
  refine ⟨weaving (tallyWeave T i u), under _ true [] F₀, outs _ true [] (·.isNone) Q, [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, count_weft hi hr _ count_frag, fun _ h => absurd h List.not_mem_nil, fun _ => rfl, fun o w st _ hsu => ?_, fun B L pt h => B.2.1 L pt h, fun L h hm hD => (hD h hm).during, fun _ _ _ h => h.elim, fun B hB h pt hp _ => ?_⟩
  · refine ⟨[], [], ⟨rfl, rfl⟩, Led.nil hen.yard, rfl, rfl, ?_⟩
    exact count_starts (i := i) hen ht hsu
  · obtain ⟨-, rfl⟩ := outs_some hB
    obtain ⟨as, h', hL, ho, hp⟩ := hp
    have hL : [Layer.entered h] = [Layer.entered h'] := hL.2
    cases hL
    have hp : Stage i u.ctx u.before.S.nF a 8 pt := hp.2.2
    exact count_closes hi hc0 ho hp

end

end Ern.Corpus.ControlFlow.Yard
