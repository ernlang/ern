import Ern.Corpus.ControlFlowCounting

/-!
# Control flow corpus: a counter under a lock, with two tasks (test module)

`entry()`: it builds a durable lock value (B7.19), launches two tasks that count under it (B7.20), awaits them, then acquires the lock in its turn and reads what it protects.

* `terms`: the public terms: the invariants of the lock and of its contents, the uses of the two contracts, and what the entry guarantees and tolerates;
* `terms_kept`, `terms_agree`: each guaranteed step keeps the invariants, and every other context tolerates it (B7.1);
* `program`, `counter_accepted`, `counter_safe`, `counter_grounded`: the program and its acceptance, on both machines: at the end of the entry the read has given 2, 1, 1;
* `counter_total`: on every execution, the lock protects 2, 1, 1 once the two tasks have ended.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Yard

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Woven

/-! ## The public terms -/

/-- The contracts of the two functions, by their names. -/
def tallies (f : Nat) : Option (Task Θy Empty) := if f = 20 then some (tally 0) else if f = 21 then some (tally 1) else none

theorem tallies_some {f : Nat} {K : Task Θy Empty} (h : tallies f = some K) : ∃ i, i < 2 ∧ f = 20 + i ∧ K = tally i := by
  unfold tallies at h
  split at h
  · rename_i e; cases h; exact ⟨0, by decide, e, rfl⟩
  · split at h
    · rename_i e; cases h; exact ⟨1, by decide, e, rfl⟩
    · cases h

/-- The context `d` has been created, for the use `u`. -/
def Hired (ρ : Roster) (s : Shared) (d : Nat) (u : TaskUse) : Prop := d ≠ 0 ∧ lifeOf s.S d ≠ none ∧ ρ d = some u

/-- **The uses of the created contexts** (B7.1): each one is of one of the two contracts, one for each; and the mark of a task that has ended is set. -/
structure Team (ρ : Roster) (s : Shared) : Prop where
  marks : ∀ d u, Hired ρ s d u → ∃ i, i < 2 ∧ u.fn = 20 + i ∧ (lifeOf s.S d = some .done → s.V (5 + i) = some 1)
  apart : ∀ d d' u u', Hired ρ s d u → Hired ρ s d' u' → u.fn = u'.fn → d = d'

/-- What holds once a context has been created. -/
def Common (ρ : Roster) (s : Shared) : Prop := Yard s ∧ Tallied s ∧ Team ρ s

/-- **The public terms of the program** (B7.1). Before the first creation the entry is alone, and builds the lock. After it, it leaves the marks, and touches the registry only from an available lock or by its own grant; and it tolerates that the created contexts do as much, each with its mark. -/
def terms : Concert Θy Empty where
  tasks := tallies
  inv ρ s := s.S.C.length = 1 ∨ Common ρ s
  gives ρ s s' := s'.S.C.length = 1 ∨ Common ρ s' ∧ (1 < s.S.C.length → s'.V 5 = s.V 5 ∧ s'.V 6 = s.V 6 ∧ ∀ (g n : Nat) (y : Authority), s.L = ⟨[⟨3, some g⟩], []⟩ → s.S.A[g]? = some y → y.holder = .frame n → n ∉ s.S.stk 0 → s'.L = s.L)
  takes ρ s s' := s'.S.C.length = s.S.C.length ∧ (∀ i < 2, (∀ d u, Hired ρ s d u → u.fn ≠ 20 + i) → s'.V (5 + i) = s.V (5 + i)) ∧
    ∀ (g n : Nat) (y : Authority), s.L = ⟨[⟨3, some g⟩], []⟩ → s.S.A[g]? = some y → y.holder = .frame n → n ∈ s.S.stk 0 → s'.L = s.L

section
variable {ρ : Roster} {m : Mach} {s s' : Shared} {a c : Nat}

/-- Two contexts have no frame in common (S2 C3). -/
theorem stacks_apart {S : SC} (hk : KInvCA S) {a b n : Nat} (ha : n ∈ S.stk a) (hb : n ∈ S.stk b) : a = b := ReparentAux.stk_unique hk.1.1.1.nodup ha hb

/-- The step of a created context, by its contract. -/
theorem terms_turn (hc : c ≠ 0) (hop : terms.Operates m ρ c s s') (hg : terms.Gives ρ c s s') : ∃ u i, Hired ρ s c u ∧ i < 2 ∧ u.fn = 20 + i ∧ Turns i c s s' := by
  obtain ⟨u, K, h₁, h₂, h₃, -⟩ := hop.staffed c hc (by rw [live_iff_life.1 hop.live]; nofun)
  unfold Concert.Gives at hg
  rw [ite_eq_right hc] at hg
  have hg := hg u K h₁ h₃.task
  obtain ⟨i, hi, hf, rfl⟩ := tallies_some h₃.task
  refine ⟨u, i, ⟨hc, by rw [live_iff_life.1 hop.live]; nofun, h₁⟩, hi, hf, ?_⟩
  have hg : Turns i u.before.S.C.length s s' := hg
  rw [show u.before.S.C.length = c from h₂] at hg; exact hg

/-- A state with a created context has its invariants. -/
theorem common_of (h : terms.inv ρ s) (hl : lifeOf s.S c ≠ none) (hc : c ≠ 0) : Common ρ s := h.resolve_left fun e => by
  have := lifeOf_ne_none.1 hl
  omega

/-- **Each guaranteed step keeps the common invariant** (B7.1). -/
theorem terms_kept (hi : terms.inv ρ s) (hop : terms.Operates m ρ c s s') (hg : terms.Gives ρ c s s') : terms.inv ρ s' := by
  by_cases hc : c = 0
  · subst hc; exact (show terms.gives ρ s s' from hg).imp_right (·.1)
  · obtain ⟨u, i, hu, hi2, hf, ht⟩ := terms_turn hc hop hg
    obtain ⟨hY, hT, hR⟩ := common_of hi hu.2.1 hc
    obtain ⟨hY', hT'⟩ := ht.keeps hY hT
    refine .inr ⟨hY', hT', ?_⟩
    have old : ∀ {d v}, Hired ρ s' d v → Hired ρ s d v := fun {d v} ⟨h₁, h₂, h₃⟩ => ⟨h₁, lifeOf_ne_none.2 (ht.count ▸ lifeOf_ne_none.1 h₂), h₃⟩
    refine ⟨fun d v hd => ?_, fun d d' v v' hd hd' e => hR.apart d d' v v' (old hd) (old hd') e⟩
    have hd₀ := old hd
    obtain ⟨j, hj, hv, hm⟩ := hR.marks d v hd₀
    refine ⟨j, hj, hv, fun hdone => ?_⟩
    by_cases hdc : d = c
    · subst hdc
      cases hd₀.2.2.symm.trans hu.2.2
      have : j = i := by omega
      rw [this]; exact ht.done hdone
    · have hij : j ≠ i := fun e => hdc (hR.apart d c v u hd₀ hu (by rw [hv, hf, e]))
      obtain ⟨dm, o, w, -, -, hs, -⟩ := hop.op
      have hdone₀ : lifeOf s.S d = some .done := by
        cases hl : lifeOf s.S d with
        | none => exact absurd hl hd₀.2.1
        | some l =>
          cases l with
          | done => rfl
          | live => exact absurd (life_by_finish hY.kernel hs hl hdone).1.symm hdc
      rw [show 5 + j = 6 - i by omega, ht.other, show 6 - i = 5 + j by omega]
      exact hm hdone₀

/-- **Each guaranteed step is tolerated by every other context** (B7.1). -/
theorem terms_agree (hac : a ≠ c) (hl : s.S.Live c) (hi : terms.inv ρ s) (hop : terms.Operates m ρ a s s') (hg : terms.Gives ρ a s s') : terms.Takes ρ c s s' := by
  obtain ⟨dm, o, w, -, -, hs, -⟩ := hop.op
  have disj : ∀ {n : Nat}, n ∈ s.S.stk c → n ∉ s.S.stk a := fun hn hn' => hac (stacks_apart hop.kernel hn' hn)
  by_cases hc : c = 0
  · subst hc
    obtain ⟨u, i, hu, hi2, hf, ht⟩ := terms_turn hac hop hg
    refine ⟨ht.count, fun j hj hno => ?_, fun g n y hL hy hh hn => ht.lock g n y hL hy hh (disj hn)⟩
    have : j ≠ i := fun e => hno a u hu (by rw [hf, e])
    rw [show 5 + j = 6 - i by omega]; exact ht.other
  · have hlc : lifeOf s.S c ≠ none := by rw [live_iff_life.1 hl]; nofun
    obtain ⟨-, -, hR⟩ := common_of hi hlc hc
    unfold Concert.Takes
    rw [ite_eq_right hc]
    intro u K hu hK
    obtain ⟨u', -, h₁, h₂, -⟩ := hop.staffed c hc hlc
    cases hu.symm.trans h₁
    obtain ⟨i, hi2, hf, rfl⟩ := tallies_some hK
    show Abides i u.before.S.C.length s s'
    rw [show u.before.S.C.length = c from h₂]
    have hlen := lifeOf_ne_none.1 hlc
    by_cases ha : a = 0
    · subst ha
      rcases (show terms.gives ρ s s' from hg) with e | ⟨-, hg⟩
      · have := succ_created hs
        omega
      · obtain ⟨h5, h6, hL⟩ := hg (by omega)
        refine ⟨?_, fun g n y e hy hh hn => hL g n y e hy hh (disj hn)⟩
        match i, hi2 with
        | 0, _ => exact h5
        | 1, _ => exact h6
    · obtain ⟨v, j, hv, hj, hfj, ht⟩ := terms_turn ha hop hg
      have : i ≠ j := fun e => hac (hR.apart a c v u hv ⟨hc, hlc, hu⟩ (by rw [hfj, hf, e]))
      exact ⟨by rw [show 5 + i = 6 - j by omega]; exact ht.other, fun g n y e hy hh hn => ht.lock g n y e hy hh (disj hn)⟩

end

/-! ## The program -/

/-- The launch of the task whose mark is the number `i`, with a reborrow of the access to the lock value. -/
def launching (i : Nat) : Launch Θy Empty where
  site := { fn := .code (20 + i), site := 1 + i, args := [{ param := 0, opd := .var 1, held := 22 + i, taken := 24 + i }] }
  task := 26 + i

/-- The names of the entry: the lock value and its parts, by the access of its parameter; the protected storage, by its root authority, which the lock value holds. -/
def names : Names := [(1, .desig 2 0), (2, .desig 2 1), (3, .desig 2 2), (4, .desig 1 3)]

/-- **The construction** (B7.19): the contents, the controller, the authority `guarded` and its slot, then the registration; and an access to the lock value that stays with the entry. -/
def building : List (Plan Θy Empty) := [once (.write (.var 4) (.lit (.data [0, 0, 0]))), once (.write (.var 3) (datum 0)), once (.derive (.var 4) .modify) (some 5), once (.install (.var 5) (.var 2)), once (.mutex (.create (.var 1))),
  once (.derive (.var 1) .observe) (some 6)]

/-- The last section, after the end of the two tasks. -/
def checking : List (Plan Θy Empty) := [once (.mutex (.acquire (.var 6) Yard.frameT)) (some 30), once (.readV (.var 30)) (some 31), once (.mutex (.unlock (.var 6) (.var 30)))]

/-- The code of the entry. -/
def running : List (Plan Θy Empty) := building ++ [(launching 0).plan tallySig, (launching 1).plan tallySig, once (.join (.var 26)), once (.join (.var 27))] ++ checking

/-- **A counter under a lock, and two tasks** (B7.19–21; B7.35). -/
def program : Program Θy Empty where
  statics := durable
  initV := fun _ => none
  prep := [(0, [1, 2], .modify)]
  params := [2]
  locals := []
  entryEnv := Roles.look names
  entry := series running
  funs := [count 0, count 1]

/-! ## The construction, exactly -/

/-- The operations of the construction, each with the name of its result. -/
def crafts : List (Demand Θy × Option Nat) := [(.write 1 3 [0, 0, 0], none), (.write 2 2 [0], none), (.derive 1 3 .modify, some 5), (.install 3 2 1, none), (.mutex (.create (2, 0)), none), (.derive 2 0 .observe, some 6)]

/-- The point of the entry before the operation number `k` of the construction. -/
def craft : Nat → Point
  | 0 => ⟨program.entryEnv, none, effect 0 (.bootEnter [2] [] : Demand Θy) .none (effect 0 (.bootDerive 0 [1, 2] .modify : Demand Θy) .none program.initShared)⟩
  | k + 1 => match crafts[k]? with
    | some (d, x) => ⟨bind (craft k).env x (result (craft k).st.S d .none).2, none, effect 0 d .none (craft k).st⟩
    | none => craft k

theorem crafts_bound : ∀ k < 6, OptP (crafts[k]?) (fun d => Paths.Bound 0 d.1 (craft k).st) False ∧ (craft (k + 1)).st.S.C.length = 1 := by decide +kernel

/-- No operation of the construction conveys a value that it would observe (B8.3). -/
theorem crafts_dry {k : Nat} {d : Demand Θy} {x : Option Nat} (hd : crafts[k]? = some (d, x)) (S : SC) : d.relayed S = [] := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 => cases hd; rfl
  | _ + 6 => cases hd

/-- An operation that observes nothing has one success, that of its effect. -/
theorem crafted {d : Demand Θy} {s s' : Shared} {o : Obs} {w : Edge × Option LVal} (hb : Paths.Blunt d ∧ (∀ a p, d ≠ .readV a p) ∧ ∀ a p sh, d ≠ .follow a p sh) (hq : d.relayed s.S = []) (hs : Succ 0 d s o w s') : o = .none ∧ w = result s.S d .none ∧ s' = effect 0 d .none s := by
  obtain ⟨hb, hr, hf⟩ := hb
  have ho : o = .none := by
    have := hs.1
    cases d <;> first | exact this | exact hb.elim | exact absurd rfl (hr _ _) | exact absurd rfl (hf _ _ _) | (cases o with
      | none => rfl
      | content => exact absurd hq this.1
      | _ => exact this.elim)
  subst ho
  refine ⟨rfl, hs.2.2.2.2.2, ?_⟩
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  exact (show s' = ⟨s'.S, s'.V, s'.L⟩ from rfl).trans (by rw [hS, hs.2.2.2.1, hs.2.2.2.2.1]; rfl)

/-- The inherited invariants. -/
def Firm (s : Shared) : Prop := KInvCA s.S ∧ LibInv Θy.L s.kern ∧ IdsBound s.S

theorem Firm.next {s s' : Shared} {c : Nat} {d : Demand Θy} {o : Obs} {w : Edge × Option LVal} (h : Firm s) (hs : Succ c d s o w s') : Firm s' :=
  have hdd : DDSound Θy.ks.toK := fun _ _ h => h.elim
  ⟨Ern.ConcurrencyModel.lrun_kInvCA hdd (succ_trace hs).restricted.run h.1, (trace_inv hdd (succ_trace hs).restricted h.1 h.2.1).2, succ_idsBound hdd h.1 hs h.2.2⟩

theorem crafted_auths : (craft 6).st.S.P = ground ∧ ((∀ q < 7, (craft 6).st.S.dead q = false) ∧ (craft 6).st.S.A[0]? = some ⟨.modify, none, [1, 2], .frame 0, true⟩ ∧ (craft 6).st.S.A[1]? = some ⟨.modify, none, [4, 5, 6], .place 0, true⟩ ∧ (craft 6).st.S.A[3]? = some ⟨.modify, some 1, [4, 5, 6], .place 1, true⟩ ∧
      (∀ q < 7, q ≠ 0 → q ≠ 3 → (craft 6).st.S.I q = .init) ∧ (craft 6).st.S.stk 0 = [1, 0] ∧ (craft 6).st.S.A[2]? = some ⟨.modify, some 0, [1, 2], .frame 1, true⟩ ∧ (craft 6).st.S.A[4]? = some ⟨.observe, some 2, [1, 2], .frame 1, true⟩) ∧
    ∀ j < (craft 6).st.S.A.length, OptP ((craft 6).st.S.A[j]?) (fun z => (z.active = true → ∀ q, z.holder = .place q → j = 1 ∧ q = 0 ∨ j = 3 ∧ q = 1) ∧ (z.active = true → ∀ o, z.origin = some o → o < 4) ∧ (z.active = true → z.origin = some 2 → z.mode = .observe) ∧ (j = 2 → z.origin = some 0)) True := by
  obtain ⟨h₁, h₂, h₃⟩ : (craft 6).st.S.P = ground ∧ (craft 6).st.S.A = [⟨.modify, none, [1, 2], .frame 0, true⟩, ⟨.modify, none, [4, 5, 6], .place 0, true⟩, ⟨.modify, some 0, [1, 2], .frame 1, true⟩, ⟨.modify, some 1, [4, 5, 6], .place 1, true⟩, ⟨.observe, some 2, [1, 2], .frame 1, true⟩] ∧
      (∀ q < 7, (craft 6).st.S.dead q = false) ∧ (∀ q < 7, q ≠ 0 → q ≠ 3 → (craft 6).st.S.I q = .init) ∧ (craft 6).st.S.stk 0 = [1, 0] := by decide +kernel
  refine ⟨h₁, ⟨h₃.1, by rw [h₂]; rfl, by rw [h₂]; rfl, by rw [h₂]; rfl, h₃.2.1, h₃.2.2, by rw [h₂]; rfl, by rw [h₂]; rfl⟩, fun j hj => ?_⟩
  rw [h₂] at hj ⊢
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => refine ⟨fun _ q e => ?_, fun _ o e => ?_, fun _ e => ?_, fun e => ?_⟩ <;> first | (cases e; done) | (cases e; simp; done) | rfl | simp_all
  | j + 5, hj => exact absurd hj (by simp)

/-- **After the construction, the invariant holds**, the lock is available, and the marks are not set. -/
theorem crafted_yard (h : Firm (craft 6).st) : Yard (craft 6).st ∧ Open (craft 6).st ∧ (craft 6).st.V 4 = some 0 ∧ (craft 6).st.V 5 = some 0 ∧ (craft 6).st.V 6 = some 0 := by
  obtain ⟨g₁, g₂, g₃⟩ := crafted_auths
  have at_ : ∀ {j : Nat} {z : Authority}, (craft 6).st.S.A[j]? = some z → _ := fun {j z} hz => (by have := g₃ j (lt_of_getElem? hz); rw [hz] at this; exact this)
  refine ⟨⟨h.1, h.2.2, h.2.1, by rw [g₁]; exact .refl _, fun q _ => by rw [g₁], g₂.1, g₂.2.1, g₂.2.2.1, fun y hy _ => (at_ hy).2.2.2 rfl, g₂.2.2.2.1, g₂.2.2.2.2.1, ⟨none, rfl⟩, fun q x hx => ?_, rfl, fun j z q hz za zh => (at_ hz).1 za q zh, fun j z o hz za zo => (at_ hz).2.1 za o zo, fun j z hz za zo => (at_ hz).2.2.1 za zo, fun l e => ?_⟩, rfl, by decide +kernel⟩
  · match q with
    | 0 | 2 | 3 | 4 | 5 | 6 => cases hx
    | 1 => exact ⟨rfl, List.mem_singleton.1 hx⟩
    | q + 7 => cases hx
  · match l with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => revert e; decide +kernel
    | l + 7 => cases e

/-! ## What the entry holds at its points -/

section
variable {ρ : Roster} {m : Mach} {n : Nat} {pt : Point} {s s' : Shared}

/-- **The facts of the entry once it has created `n` contexts**: the invariants, its two frames, its accesses to the lock value, the uses of the created contexts, and the marks of the tasks that are still to be created. -/
structure Desk (ρ : Roster) (n : Nat) (pt : Point) : Prop where
  yard : Yard pt.st
  tallied : Tallied pt.st
  team : Team ρ pt.st
  count : pt.st.S.C.length = 1 + n
  stack : pt.st.S.stk 0 = [1, 0]
  access : Yard.Holds pt.st 0 1 2 .modify [1, 2]
  mine : Yard.Holds pt.st 0 1 4 .observe [1, 2]
  sent : ∀ j < n, ∃ u, ρ (1 + j) = some u ∧ u.fn = 20 + j
  unset : ∀ i, n ≤ i → i < 2 → pt.st.V (5 + i) = some 0
  names : pt.env 1 = some (.desig 2 0) ∧ pt.env 6 = some (.desig 4 0) ∧ ∀ j < n, pt.env (26 + j) = some (.data [1 + j])

/-- What the interference around the entry is (B7.1). -/
theorem desk_rely (h : terms.rely m ρ 0 s s') : s' = s ∨ (Common ρ s' ∧ terms.takes ρ s s' ∧ ∃ (a : Nat) (d : Demand Θy) (o : Obs) (w : Edge × Option LVal), 0 ≠ a ∧ s.S.Live a ∧ Succ a d s o w s') := by
  rcases h with e | ⟨-, -, hi', hst, ht, a, ha, hop⟩
  · exact .inl e
  · obtain ⟨d, o, w, -, -, hs, -⟩ := hop.op
    have hlt := lifeOf_ne_none.1 (show lifeOf s.S a ≠ none by rw [live_iff_life.1 hop.live]; nofun)
    refine .inr ⟨hi'.resolve_left fun e => ?_, ht, a, d, o, w, Ne.symm ha, hop.live, hs⟩
    have := succ_created hs
    omega

/-- The access of the entry goes through what the others do: what derives from it is in observation, so nobody ends its leaves. -/
theorem access_steady {a : Nat} {d : Demand Θy} {o : Obs} {w : Edge × Option LVal} (h : Yard s) (h' : Yard s') (hs : Succ a d s o w s') (ha : 0 ≠ a) (hh : Yard.Holds s 0 1 2 .modify [1, 2]) : Yard.Holds s' 0 1 2 .modify [1, 2] := by
  obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
  have hk := h.kernel
  have hstk : s'.S.stk 0 = s.S.stk 0 := foreign_stack hk hs ha (List.ne_nil_of_mem hh.live)
  have ht : (s'.S.view 0).top = 1 := by
    obtain ⟨B, R, hB⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hh.live)
    rw [SC.view_top (hstk.trans hB), ← hh.top, SC.view_top hB]
  refine ⟨ht, hstk ▸ hh.live, ?_⟩
  rcases foreign_auth hk h'.kernel hs ha hy ya yh hh.live with ⟨z, hz, za, zm, zl, zh, -⟩ | ⟨-, p, r, g, rfl, -, hg, hm⟩
  · exact ⟨z, hz, za, zm.trans ym, zh.trans yh, zl.trans yl⟩
  · -- the provider of the O13 would derive from it, in `Modify`
    exfalso
    have hx : (s.S.view a).ExercisableAt g .modify := hg.2.1
    obtain ⟨z, hz, za, zm⟩ : ∃ z, s.S.A[g]? = some z ∧ z.active = true ∧ Mode.modify.le z.mode := by
      cases hx with
      | base h₁ h₂ h₃ => exact ⟨_, h₁, h₂, h₃⟩
      | held h₁ h₂ h₃ => exact ⟨_, h₁, h₂, h₃⟩
    rw [h.shares g z hz za (h.direct hz za hm)] at zm
    cases zm with
    | inl e => cases e
    | inr e => cases e

theorem Desk.steady (h : Desk ρ n pt) (hr : terms.rely m ρ 0 pt.st s') : Desk ρ n { pt with st := s' } := by
  rcases desk_rely hr with e | ⟨⟨h₁, h₂, h₃⟩, ⟨t₁, t₂, -⟩, a, d, o, w, ha, -, hs⟩
  · subst e; exact h
  · refine ⟨h₁, h₂, h₃, t₁.trans h.count, (foreign_stack h.yard.kernel hs ha (by rw [h.stack]; nofun)).trans h.stack, access_steady h.yard h₁ hs ha h.access, h.mine.steady h.yard h₁ hs ha (by decide), h.sent, fun i hn hi => (t₂ i hi fun d' u ⟨hd, hl, hu⟩ e => ?_).trans (h.unset i hn hi), h.names⟩
    -- the created contexts are those of the first marks
    have hlt := lifeOf_ne_none.1 hl
    have hlen := h.count
    obtain ⟨j, rfl⟩ : ∃ j, d' = 1 + j := ⟨d' - 1, by omega⟩
    obtain ⟨u', hu', hf⟩ := h.sent j (by omega)
    cases hu.symm.trans hu'
    omega

/-- Every created context has ended. -/
def Over (pt : Point) : Prop := ∀ d, d ≠ 0 → lifeOf pt.st.S d ≠ none → lifeOf pt.st.S d = some .done

/-- Then nothing changes around the entry. -/
theorem Over.rests (h : Over pt) (hr : terms.rely m ρ 0 pt.st s') : s' = pt.st := by
  rcases desk_rely hr with e | ⟨-, -, a, -, -, -, ha, hl, -⟩
  · exact e
  · exact absurd hl (not_live_of_done (h a (Ne.symm ha) (by rw [live_iff_life.1 hl]; nofun)))

end

/-! ## The judgment of the entry -/

/-- The judgment of the entry: each prefix satisfies its guarantee and the discipline (B7.1). -/
def deskWeave (m : Mach) (ρ : Roster) : Weave Θy where
  ctx := 0
  rely := terms.rely m ρ
  tasks := tallies
  cast := ρ
  owed h := (∀ y ∈ h, terms.gives ρ y.pre y.post) ∧ (terms.crew ρ).Governed 0 h

section
variable {ρ : Roster} {m : Mach} {n : Nat} {pt : Point} {b : Bool} {ds : List Shelf}

/-- A context that has ended stays so (S2 C7). -/
theorem done_steady {c d : Nat} (h : lifeOf pt.st.S d = some .done) {s' : Shared} (hr : terms.rely m ρ c pt.st s') : lifeOf s'.S d = some .done := by
  rcases hr with e | ⟨-, -, -, -, -, a, -, hop⟩
  · rw [e]; exact h
  · obtain ⟨dm, o, w, -, -, hs, -⟩ := hop.op
    exact (lrun_done (succ_trace hs).restricted.run d).2 (.inl h)

/-- In the last section: the grant `g`, and what the lock protects once the two tasks have ended. -/
structure Tenure (ρ : Roster) (g : Nat) (pt : Point) : Prop where
  desk : Desk ρ 2 pt
  over : Over pt
  grant : Yard.Holds pt.st 0 1 g .modify [4, 5, 6]
  above : 4 < g
  origin : pt.st.S.flat.org g = some 3
  entry : pt.st.L = ⟨[⟨3, some g⟩], []⟩
  cells : pt.st.V 4 = some 2 ∧ pt.st.V 5 = some 1 ∧ pt.st.V 6 = some 1
  name : pt.env 30 = some (.desig g 3)

/-- **The facts of the entry before the element number `k` of its code.** -/
def Plot (ρ : Roster) : Nat → Point → Prop
  | 6, pt => Desk ρ 0 pt
  | 7, pt => Desk ρ 1 pt
  | 8, pt => Desk ρ 2 pt
  | 9, pt => Desk ρ 2 pt ∧ lifeOf pt.st.S 1 = some .done
  | 10, pt => Desk ρ 2 pt ∧ Over pt
  | 11, pt => ∃ g, Tenure ρ g pt
  | 12, pt => ∃ g, Tenure ρ g pt ∧ pt.env 31 = some (.data [2, 1, 1])
  | 13, pt => (Desk ρ 2 pt ∧ Over pt) ∧ pt.env 31 = some (.data [2, 1, 1])
  | k, pt => pt = craft k ∧ Firm pt.st

theorem craft_alone : ∀ k, (craft k).st.S.C.length = 1
  | 0 => by decide +kernel
  | k + 1 => by
    by_cases hk : k < 6
    · exact (crafts_bound k hk).2
    · have e : craft (k + 1) = craft k := by
        show (match crafts[k]? with | some (d, x) => _ | none => craft k) = _
        rw [List.getElem?_eq_none (by simp [crafts]; omega)]
      rw [e]; exact craft_alone k

theorem Plot.steady : ∀ {k : Nat} {pt : Point} {s' : Shared}, Plot ρ k pt → terms.rely m ρ 0 pt.st s' → Plot ρ k { pt with st := s' } := fun {k pt s'} h hr => by
  have still : s' = pt.st → Plot ρ k { pt with st := s' } := fun e => by subst e; exact h
  unfold Plot at h
  split at h
  · exact h.steady hr
  · exact h.steady hr
  · exact h.steady hr
  · exact ⟨h.1.steady hr, done_steady h.2 hr⟩
  · exact still (h.2.rests hr)
  · obtain ⟨g, h⟩ := h; exact still (h.over.rests hr)
  · obtain ⟨g, h, -⟩ := h; exact still (h.over.rests hr)
  · exact still (h.1.2.rests hr)
  · obtain ⟨e, -⟩ := h
    refine still (Over.rests (m := m) (ρ := ρ) (fun d hd hl => ?_) hr)
    have := lifeOf_ne_none.1 hl
    rw [e, craft_alone] at this
    omega

def plotted (m : Mach) (ρ : Roster) (k : Nat) : Guise (deskWeave m ρ) := ⟨fun as _ pt => as = [] ∧ pt.pay = none ∧ Plot ρ k pt, fun _ _ _ _ ⟨h₁, h₂, h₃⟩ hr => ⟨h₁, h₂, h₃.steady hr⟩⟩

/-- One more operation of the entry satisfies its guarantee. -/
theorem desk_owed {h : Past Θy Empty} (hl : (deskWeave m ρ).owed h) {s s' : Shared} {d : Demand Θy} {o : Obs} (hg : terms.gives ρ s s') (hd : (terms.crew ρ).Orderly 0 h d s) : (deskWeave m ρ).owed (h ++ [Rec.of 0 d o s s']) := by
  refine ⟨fun y hy => ?_, Crew.governed_snoc hl.2 (fun d' o' e => ?_) (confined_free _)⟩
  · rcases List.mem_append.1 hy with hy | hy
    · exact hl.1 y hy
    · cases List.mem_singleton.1 hy; exact hg
  · cases (show (⟨.op _ (.core d) _ _ _, s, s'⟩ : Rec Θy Empty) = ⟨.op _ (.core d') _ _ _, _, _⟩ from e); exact hd

/-- **An operation of the entry, on its facts.** -/
theorem desk_op {P Q : Guise (deskWeave m ρ)} {h : Head Θy Empty} {x : Option Nat} (H : ∀ as l pt, P.holds as l pt → ∃ d, h.request pt.env = some (.core d) ∧ Legal 0 d pt.st ∧ d.Free ∧ Covered Θy pt.st.S d ∧ ∀ o w st', Adm m d pt.st o → Succ 0 d pt.st o w st' → w.1 = .normal ∧ terms.gives ρ pt.st st' ∧ Q.holds as (l ++ [Rec.of 0 d o pt.st st']) ⟨bind pt.env x w.2, pt.pay, st'⟩) :
    Weft (deskWeave m ρ) m b ds P (.op h x .skip .skip) (fun | none => Q | some _ => .never _) := by
  refine Weft.op (fun as l pt ho hp => ?_) ⟨[], fun _ _ _ _ _ r hr => absurd hr List.not_mem_nil⟩
  obtain ⟨d, h₁, h₂, h₃, h₄, h₅⟩ := H as l pt hp
  refine ⟨d, h₁, h₂, h₄, fun o w st' hd hs => ?_⟩
  obtain ⟨g₁, g₂, g₃⟩ := h₅ o w st' hd hs
  exact ⟨g₁, desk_owed ho g₂ (Crew.orderly_free h₃), g₃⟩

/-- After the construction, the entry has its facts, and nobody else lives. -/
theorem crafted_desk (h : Firm (craft 6).st) : Desk ρ 0 (craft 6) := by
  obtain ⟨hY, ho, h4, h5, h6⟩ := crafted_yard h
  obtain ⟨-, ⟨-, -, -, -, -, hstk, h2, hm⟩, -⟩ := crafted_auths
  have no : ∀ {d u}, ¬ Hired ρ (craft 6).st d u := fun {d u} ⟨hd, hl, _⟩ => by
    have := lifeOf_ne_none.1 hl
    rw [craft_alone] at this; omega
  have hlive : 1 ∈ (craft 6).st.S.stk 0 := by rw [hstk]; exact .head _
  exact ⟨hY, ⟨0, 0, by decide, by decide, h5, h6, fun _ => h4⟩, ⟨fun _ _ hd => absurd hd no, fun _ _ _ _ hd => absurd hd no⟩, craft_alone 6, hstk, ⟨SC.view_top hstk, hlive, _, h2, rfl, rfl, rfl, rfl⟩, ⟨SC.view_top hstk, hlive, _, hm, rfl, rfl, rfl, rfl⟩, nofun,
    fun i _ hi => by match i, hi with | 0, _ => exact h5 | 1, _ => exact h6, by decide +kernel, by decide +kernel, nofun⟩

/-- Before the end of the construction, the point is the exact one. -/
theorem plot_low {k : Nat} (hk : k < 6) {pt : Point} : Plot ρ k pt ↔ pt = craft k ∧ Firm pt.st := by
  match k, hk with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => exact Iff.rfl

/-- An operation of the construction, on the state that the earlier ones have left (B7.19). -/
theorem craft_step {k : Nat} (hk : k < 6) {h : Head Θy Empty} {x : Option Nat} {d : Demand Θy} (hd : crafts[k]? = some (d, x)) (hreq : h.request (craft k).env = some (.core d)) (hb : Paths.Blunt d ∧ (∀ a p, d ≠ .readV a p) ∧ ∀ a p sh, d ≠ .follow a p sh) (hfree : d.Free) (hcov : Covered Θy (craft k).st.S d) (hres : (result (craft k).st.S d .none).1 = .normal) :
    Weft (deskWeave m ρ) m b ds (plotted m ρ k) (.op h x .skip .skip) fun | none => plotted m ρ (k + 1) | some _ => .never _ := by
  refine desk_op fun as l pt ⟨has, hpay, hp⟩ => ?_
  obtain ⟨rfl, hF⟩ := (plot_low hk).1 hp
  obtain ⟨hbd, hone⟩ := crafts_bound k hk
  rw [hd] at hbd
  have hnext : craft (k + 1) = ⟨bind (craft k).env x (result (craft k).st.S d .none).2, none, effect 0 d .none (craft k).st⟩ := by
    show (match crafts[k]? with | some (d, x) => _ | none => craft k) = _
    rw [hd]
  refine ⟨d, hreq, Paths.legal_bound hbd, hfree, hcov, fun o w st' _ hs => ?_⟩
  obtain ⟨-, hw, hst⟩ := crafted hb (crafts_dry hd _) hs
  have hst' : st' = (craft (k + 1)).st := by rw [hnext]; exact hst
  have hF' : Firm (craft (k + 1)).st := hst' ▸ hF.next hs
  refine ⟨by rw [hw]; exact hres, .inl (by rw [hst']; exact hone), has, hpay, ?_⟩
  have e : (⟨bind (craft k).env x w.2, (craft k).pay, st'⟩ : Point) = craft (k + 1) := by rw [hnext, hw, hst, hpay]
  rw [e]
  by_cases h5 : k = 5
  · subst h5; exact crafted_desk hF'
  · exact (plot_low (by omega)).2 ⟨rfl, hF'⟩

theorem building_steps : ∀ (k : Nat) (hk : k < building.length), Weft (deskWeave m ρ) m b ds (plotted m ρ k) building[k] fun | none => plotted m ρ (k + 1) | some _ => .never _
  | 0, _ => craft_step (d := .write 1 3 [0, 0, 0]) (by decide) rfl rfl ⟨trivial, nofun, nofun⟩ trivial trivial rfl
  | 1, _ => craft_step (d := .write 2 2 [0]) (by decide) rfl rfl ⟨trivial, nofun, nofun⟩ trivial trivial rfl
  | 2, _ => craft_step (d := .derive 1 3 .modify) (by decide) rfl rfl ⟨trivial, nofun, nofun⟩ trivial trivial rfl
  | 3, _ => craft_step (d := .install 3 2 1) (by decide) rfl rfl ⟨trivial, nofun, nofun⟩ trivial (ordinary_iff.2 (by decide)) rfl
  | 4, _ => craft_step (d := .mutex (.create (2, 0))) (by decide) rfl rfl ⟨trivial, nofun, nofun⟩ trivial trivial rfl
  | 5, _ => craft_step (d := .derive 2 0 .observe) (by decide) rfl rfl ⟨trivial, nofun, nofun⟩ trivial trivial rfl
  | k + 6, hk => absurd hk (by simp [building])

/-! ## The launches (B7.3–5) -/

theorem launching_plan {i : Nat} : (launching i).plan tallySig = .seq .skip (.seq (once (.derive (.var 1) .observe) (some (22 + i))) (.seq .skip (.seq (.launch { site := 1 + i, fn := .code (20 + i), args := [(0, .var (22 + i))] } (some (26 + i))) .skip))) := rfl

/-- After the reservation of the operand: the fresh access `x`, that the creation yields. -/
def Reserved (ρ : Roster) (n : Nat) (pt : Point) : Prop := Desk ρ n pt ∧ ∃ x, pt.env (22 + n) = some (.desig x 0) ∧ 4 < x ∧ Yard.Holds pt.st 0 1 x .observe [1, 2] ∧ pt.st.S.flat.org x = some 2

theorem Reserved.steady (h : Reserved ρ n pt) {s' : Shared} (hr : terms.rely m ρ 0 pt.st s') : Reserved ρ n { pt with st := s' } := by
  obtain ⟨hd, x, he, hx, hh, ho⟩ := h
  have hd' := hd.steady hr
  refine ⟨hd', x, he, hx, ?_⟩
  rcases desk_rely hr with e | ⟨-, -, a, d, o, w, ha, -, hs⟩
  · subst e; exact ⟨hh, ho⟩
  · have hh' := hh.steady hd.yard hd'.yard hs ha (Nat.le_of_lt hx)
    refine ⟨hh', ?_⟩
    obtain ⟨y, hy, ya, -⟩ := hh.row
    obtain ⟨z, hz, za, -⟩ := hh'.row
    have hzo := succ_origin hd.yard.kernel hd'.yard.kernel hs hy hz za
    have hanc : pt.st.S.flat.ancs x = 2 :: pt.st.S.flat.ancs 2 := chain_cons ho (by omega)
    obtain ⟨y₂, hy₂, ya₂, -⟩ := hd'.access.row
    unfold S3.org
    rw [show s'.S.flat.A[x]? = _ from hz]
    show z.origin = _
    rw [hzo, hanc]
    exact List.find?_cons_of_pos (decide_eq_true ⟨y₂, hy₂, ya₂⟩)

/-- What the own steps of the entry leave of its facts: the created contexts, its accesses and its names are the same. -/
theorem Desk.after (h : Desk ρ n pt) {s' : Shared} {env' : Env} {pay' : Option LVal} (hY : Yard s') (hT : Tallied s') (hC : s'.S.C = pt.st.S.C) (h2 : s'.S.A[2]? = pt.st.S.A[2]?) (h4 : s'.S.A[4]? = pt.st.S.A[4]?) (hV : s'.V 5 = pt.st.V 5 ∧ s'.V 6 = pt.st.V 6)
    (he : env' 1 = pt.env 1 ∧ env' 6 = pt.env 6 ∧ ∀ j < n, env' (26 + j) = pt.env (26 + j)) (hL : s'.L = pt.st.L ∨ Open pt.st ∨ ∃ (g : Nat) (y : Authority), pt.st.L = ⟨[⟨3, some g⟩], []⟩ ∧ pt.st.S.A[g]? = some y ∧ y.holder = .frame 1) :
    Desk ρ n ⟨env', pay', s'⟩ ∧ terms.gives ρ pt.st s' := by
  have hstk : s'.S.stk 0 = [1, 0] := by unfold SC.stk; rw [hC]; exact h.stack
  have hlife : ∀ d, lifeOf s'.S d = lifeOf pt.st.S d := fun d => by unfold lifeOf; rw [hC]
  have hlive : 1 ∈ s'.S.stk 0 := by rw [hstk]; exact .head _
  have hm : ∀ i < 2, s'.V (5 + i) = pt.st.V (5 + i) := fun i hi => by match i, hi with | 0, _ => exact hV.1 | 1, _ => exact hV.2
  have team : Team ρ s' := by
    have old : ∀ {d u}, Hired ρ s' d u → Hired ρ pt.st d u := fun {d u} ⟨h₁, h₂, h₃⟩ => ⟨h₁, by rw [← hlife]; exact h₂, h₃⟩
    refine ⟨fun d u hd => ?_, fun d d' u u' hd hd' => h.team.apart d d' u u' (old hd) (old hd')⟩
    obtain ⟨i, hi, hf, hdn⟩ := h.team.marks d u (old hd)
    exact ⟨i, hi, hf, fun e => (hm i hi).trans (hdn (by rw [← hlife]; exact e))⟩
  refine ⟨⟨hY, hT, team, (by rw [hC]; exact h.count), hstk, ⟨SC.view_top hstk, hlive, by rw [h2]; exact h.access.row⟩, ⟨SC.view_top hstk, hlive, by rw [h4]; exact h.mine.row⟩, h.sent, fun i hn hi => (hm i hi).trans (h.unset i hn hi), he.1.trans h.names.1, he.2.1.trans h.names.2.1, fun j hj => (he.2.2 j hj).trans (h.names.2.2 j hj)⟩,
    .inr ⟨⟨hY, hT, team⟩, fun _ => ⟨hV.1, hV.2, fun g k y hg hy hn hno => ?_⟩⟩⟩
  rcases hL with e | e | ⟨g', y', e, hy', hh⟩
  · exact e
  · cases (show pt.st.L = _ from e).symm.trans hg
  · cases e.symm.trans hg
    cases hy'.symm.trans hy
    cases hh.symm.trans hn
    exact absurd (by rw [h.stack]; exact .head _) hno

/-- **The launch of the task number `n`** (B7.3–5): the reservation, then the creation, whose precondition is the contract's. -/
theorem launch_step (hn : n < 2) {F G : Nat} (hF : ∀ pt, Plot ρ F pt ↔ Desk ρ n pt) (hG : ∀ pt, Plot ρ G pt ↔ Desk ρ (n + 1) pt) : Weft (deskWeave m ρ) m b ds (plotted m ρ F) ((launching n).plan tallySig) fun | none => plotted m ρ G | some _ => .never _ := by
  rw [launching_plan]
  have out : ∀ (w : Way) (as : Regs Θy) (l : Past Θy Empty) (pt : Point), (deskWeave m ρ).owed l → (Guise.never (deskWeave m ρ)).holds as l pt → (Guise.never (deskWeave m ρ)).holds as l pt := fun _ _ _ _ _ h => h
  let R : Guise (deskWeave m ρ) := ⟨fun as _ pt => as = [] ∧ pt.pay = none ∧ Reserved ρ n pt, fun _ _ _ _ ⟨h₁, h₂, h₃⟩ hr => ⟨h₁, h₂, h₃.steady hr⟩⟩
  refine Weft.seq (R := fun | none => plotted m ρ F | some _ => .never _) (Weft.skip fun _ _ _ h => h) (Weft.seq (R := fun | none => R | some _ => .never _) (desk_op fun as l pt ⟨has, hpay, hp⟩ => ?_)
    (Weft.seq (R := fun | none => R | some _ => .never _) (Weft.skip fun _ _ _ h => h) (Weft.seq (R := fun | none => plotted m ρ G | some _ => .never _) (Weft.launch ?_ fun _ _ _ _ _ _ => ⟨[], fun _ _ _ _ _ r hr => absurd hr List.not_mem_nil⟩) (Weft.skip fun _ _ _ h => h) out) out) out) out
  · -- the reservation
    have hp := (hF pt).1 hp
    refine ⟨.derive 2 0 .observe, by simp [Head.request, Opd.eval, hp.names.1, LVal.desig?], hp.yard.derives hp.access, trivial, trivial, fun o w st' _ hs => ?_⟩
    obtain ⟨g₁, rfl, hL, hV, hC, hA⟩ := hp.yard.derived hs
    have hreg : region pt.st.S 0 = [1, 2] := (hp.yard.region_at (by decide)).trans (by decide)
    obtain ⟨y₂, hy₂, -⟩ := hp.access.row
    obtain ⟨y₄, hy₄, -⟩ := hp.mine.row
    have hx := lt_of_getElem? hy₄
    have hget : st'.S.A[pt.st.S.A.length]? = some ⟨.observe, some 2, [1, 2], .frame 1, true⟩ := by
      rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hreg, hp.access.top]; rfl
    have hT : Tallied st' := by unfold Tallied Open; rw [hV, hL]; exact hp.tallied
    obtain ⟨hd', hgv⟩ := hp.after (env' := bind pt.env (some (22 + n)) (some (.desig pt.st.S.A.length 0))) (pay' := pt.pay) g₁ hT hC (by rw [hA, List.getElem?_append_left (lt_of_getElem? hy₂)]) (by rw [hA, List.getElem?_append_left hx]) ⟨by rw [hV], by rw [hV]⟩
      ⟨ite_eq_right (by omega), ite_eq_right (by omega), fun j hj => ite_eq_right (by omega)⟩ (.inl hL)
    exact ⟨rfl, hgv, has, hpay, hd', pt.st.S.A.length, ite_eq_left rfl, hx, ⟨hd'.access.top, hd'.access.live, _, hget, rfl, rfl, rfl, rfl⟩, by unfold S3.org; rw [show st'.S.flat.A[_]? = _ from hget]; rfl⟩
  · -- the creation
    have htask : tallies (20 + n) = some (tally n) := by match n, hn with | 0, _ | 1, _ => rfl
    refine ⟨20 + n, tally n, rfl, htask, fun as l pt ho ⟨has, hpay, hd, x, he, hx, hh, hox⟩ => ?_⟩
    obtain ⟨y, hy, ya, ym, yh, yl⟩ := id hh.row
    refine ⟨⟨[(0, .desig x 0)], [], none⟩, by simp [Call.bound, capture, desigsOf, Opd.eval, he], trivial, ⟨.refl _, by simp [LVal.desig?], rfl, rfl, rfl, rfl⟩, ⟨⟨x, rfl, Nat.le_of_lt hx, by show Yard.Holds pt.st 0 (pt.st.S.view 0).top x .observe [1, 2]; rw [hh.top]; exact hh⟩, hd.yard, hd.tallied, hd.unset n (Nat.le_refl _) hn⟩, fun F hFs hFf => ?_⟩
    have hdep : F.departs ⟨[(0, .desig x 0)], [], none⟩ = .launch [x] F.frame [] := by
      unfold Func.departs
      rw [moves_none (by rw [hFs]; exact (by decide : ∀ q ∈ tallySig.params, q.mode.byValue = false)), hFs]; rfl
    rw [hdep]
    refine ⟨hd.yard.launches (hFf.frame_shape _) hh hox, fun o w st' _ hs hcast => ?_⟩
    obtain ⟨g₁, hL, hV, hstk, hAx, same, hC⟩ := hd.yard.created hs hy (Nat.le_of_lt hx)
    have hw : w = (.normal, some (.data [pt.st.S.C.length])) := hs.2.2.2.2.2
    have hlen := hd.count
    have hnew : ρ (1 + n) = some ⟨20 + n, 0, ⟨[(0, .desig x 0)], [], none⟩, pt.st⟩ := by rw [← hlen]; exact hcast
    have hstk₀ : st'.S.stk 0 = [1, 0] := by unfold SC.stk; rw [hC, List.getElem?_append_left (by omega)]; exact hd.stack
    have hlive : 1 ∈ st'.S.stk 0 := by rw [hstk₀]; exact .head _
    have hold : ∀ {d}, d < 1 + n → lifeOf st'.S d = lifeOf pt.st.S d := fun {d} h => by unfold lifeOf; rw [hC, List.getElem?_append_left (by omega)]
    have hlast : lifeOf st'.S (1 + n) = some .live := by unfold lifeOf; rw [hC, ← hlen, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
    have hT : Tallied st' := by unfold Tallied Open; rw [hV, hL]; exact hd.tallied
    have hsent : ∀ j < n + 1, ∃ u, ρ (1 + j) = some u ∧ u.fn = 20 + j := fun j hj => by
      by_cases e : j = n
      · subst e; exact ⟨_, hnew, rfl⟩
      · exact hd.sent j (by omega)
    -- the created contexts are those of the marks up to `n`
    have who : ∀ {d u}, Hired ρ st' d u → ∃ j, d = 1 + j ∧ j < n + 1 ∧ u.fn = 20 + j := fun {d u} ⟨h₁, h₂, h₃⟩ => by
      have h₂ := lifeOf_ne_none.1 h₂
      rw [hC, List.length_append, hlen] at h₂
      have h₂ : d < 1 + n + 1 := h₂
      obtain ⟨j, rfl⟩ : ∃ j, d = 1 + j := ⟨d - 1, by omega⟩
      obtain ⟨u', hu', hf⟩ := hsent j (by omega)
      cases h₃.symm.trans hu'
      exact ⟨j, rfl, by omega, hf⟩
    have team : Team ρ st' := by
      refine ⟨fun d u hdu => ?_, fun d d' u u' hdu hdu' e => ?_⟩
      · obtain ⟨j, rfl, hj, hf⟩ := who hdu
        by_cases e : j = n
        · subst e; exact ⟨j, hn, hf, fun h => by rw [hlast] at h; cases h⟩
        · have hlt : 1 + j < 1 + n := by omega
          obtain ⟨i, hi, hfi, hm⟩ := hd.team.marks (1 + j) u ⟨hdu.1, by rw [← hold hlt]; exact hdu.2.1, hdu.2.2⟩
          exact ⟨i, hi, hfi, fun h => by rw [hV]; exact hm (by rw [← hold hlt]; exact h)⟩
      · obtain ⟨j, rfl, -, hf⟩ := who hdu
        obtain ⟨j', rfl, -, hf'⟩ := who hdu'
        omega
    obtain ⟨y₂, hy₂, h₂⟩ := hd.access.row
    obtain ⟨y₄, hy₄, h₄⟩ := hd.mine.row
    have hLend : (terms.crew ρ).Lending 0 [x] F.frame [] pt.st := by
      refine ⟨nofun, nofun, fun u K hu hK z hz => ?_, fun u K hu hK v _ hv => ?_, nofun⟩
      · cases hu.symm.trans hcast
        cases (show tallies (20 + n) = some K from hK).symm.trans htask
        cases List.mem_singleton.1 (show z ∈ [(2, Mode.observe)] from hz)
        rw [show launchEff pt.st.S 0 [x] (F.frame.at pt.st.S.P.length) (boards pt.st.S []) = st'.S from ((kout_ok hs.1 hs.2.2.1).2.2.2).symm, ← hL]
        have hhold : Yard.Holds st' pt.st.S.C.length pt.st.S.nF x .observe [1, 2] := ⟨SC.view_top hstk, by rw [hstk]; exact .head _, _, hAx, ya, ym, rfl, yl⟩
        exact cap_covers_of g₁.kernel.1.1.1 (g₁.free hhold (Mode.le_refl _)) (by rw [g₁.effective_at (Nat.le_of_lt hx) hAx ya (by show 2 ∈ y.footprint; rw [yl]; decide)]; exact .inl rfl)
      · cases hu.symm.trans hcast
        cases (show tallies (20 + n) = some K from hK).symm.trans htask
        cases hv
    refine ⟨desk_owed ho (.inr ⟨⟨g₁, hT, team⟩, fun _ => ⟨by rw [hV], by rw [hV], fun _ _ _ _ _ _ _ => hL⟩⟩) hLend, has, hpay, (hG _).2 ⟨g₁, hT, team, ?_, hstk₀, ⟨SC.view_top hstk₀, hlive, y₂, same 2 _ (by omega) hy₂, h₂⟩, ⟨SC.view_top hstk₀, hlive, y₄, same 4 _ (by omega) hy₄, h₄⟩, hsent, fun i hi hi2 => ?_, ?_, ?_, fun j hj => ?_⟩⟩
    · rw [hC, List.length_append, hlen]; rfl
    · rw [hV]; exact hd.unset i (by omega) hi2
    · rw [hw]; exact (ite_eq_right (by omega)).trans hd.names.1
    · rw [hw]; exact (ite_eq_right (by omega)).trans hd.names.2.1
    · rw [hw]
      by_cases e : j = n
      · subst e; exact (ite_eq_left rfl).trans (by rw [hlen])
      · exact (ite_eq_right (by omega)).trans (hd.names.2.2 j (by omega))

/-! ## The awaitings and the last section (B7.12; B7.20) -/

/-- **An awaiting of the created context number `j`** (B7.12; S2 C8): it changes nothing, and gives the end of its target. -/
theorem join_step {j F G : Nat} (hj : j < 2) (hF : ∀ pt, Plot ρ F pt → Desk ρ 2 pt) (hG : ∀ pt, Plot ρ F pt → lifeOf pt.st.S (1 + j) = some .done → Plot ρ G pt) : Weft (deskWeave m ρ) m b ds (plotted m ρ F) (once (.join (.var (26 + j)))) fun | none => plotted m ρ G | some _ => .never _ := by
  refine desk_op fun as l pt ⟨has, hpay, hp⟩ => ?_
  have hd := hF pt hp
  have hlive : pt.st.S.Live 0 := SC.live_of_stk (by rw [hd.stack]; nofun)
  have hleg : Legal 0 (.join (1 + j) : Demand Θy) pt.st := ⟨⟨hlive, fun e => by have := List.getElem?_eq_none_iff.1 e; have := hd.count; omega⟩, hd.yard.encapsulated fun o lbl hl => (by cases List.mem_singleton.1 hl; exact ⟨trivial, nofun, trivial⟩), trivial⟩
  refine ⟨.join (1 + j), by simp [Head.request, Opd.eval, hd.names.2.2 j hj, LVal.one?], hleg, trivial, trivial, fun o w st' _ hs => ?_⟩
  obtain ⟨hdone, hS⟩ := join_ok (show JoinStep pt.st.S 0 (1 + j) (.ok st'.S) from hs.2.2.1)
  cases Yard.still hS hs.2.2.2.1 hs.2.2.2.2.1
  have hw : w = (.normal, none) := hs.2.2.2.2.2
  subst hw
  exact ⟨rfl, (hd.after (env' := pt.env) (pay' := none) hd.yard hd.tallied rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, fun _ _ => rfl⟩ (.inl rfl)).2, has, hpay, hG pt hp hdone⟩

/-- Once the two tasks have ended, their marks are set, and nobody else lives. -/
theorem over_marks (h : Desk ρ 2 pt) (h₁ : lifeOf pt.st.S 1 = some .done) (h₂ : lifeOf pt.st.S 2 = some .done) : Over pt ∧ pt.st.V 5 = some 1 ∧ pt.st.V 6 = some 1 := by
  have mark : ∀ j < 2, lifeOf pt.st.S (1 + j) = some .done → pt.st.V (5 + j) = some 1 := fun j hj hdn => by
    obtain ⟨u, hu, hf⟩ := h.sent j hj
    obtain ⟨i, -, hf', hm⟩ := h.team.marks (1 + j) u ⟨by omega, by rw [hdn]; nofun, hu⟩
    have : i = j := by omega
    exact this ▸ hm hdn
  refine ⟨fun d hd hl => ?_, mark 0 (by decide) h₁, mark 1 (by decide) h₂⟩
  have := lifeOf_ne_none.1 hl
  have := h.count
  obtain rfl | rfl : d = 1 ∨ d = 2 := by omega
  · exact h₁
  · exact h₂

/-- The acquisition by the entry (B7.20). -/
theorem check_acquire : Weft (deskWeave m ρ) m b ds (plotted m ρ 10) (once (.mutex (.acquire (.var 6) Yard.frameT)) (some 30)) fun | none => plotted m ρ 11 | some _ => .never _ := by
  refine desk_op fun as l pt ⟨has, hpay, hd, hov⟩ => ?_
  have hY := hd.yard
  obtain ⟨x, hL⟩ := hY.reg
  have ended : ∀ j < 2, lifeOf pt.st.S (1 + j) = some .done := fun j hj => hov _ (by omega) (lifeOf_ne_none.2 (by have := hd.count; omega))
  obtain ⟨-, h5, h6⟩ := over_marks hd (ended 0 (by decide)) (ended 1 (by decide))
  refine ⟨.mutex (.acquire (4, 0) Yard.frameT), by simp [Head.request, MutexOp.bound, Opd.eval, hd.names.2.1, LVal.desig?], hY.acquires hd.mine (by decide) hL, trivial, trivial, fun o w st' _ hs => ?_⟩
  obtain ⟨g₁, hw, ho, hL', hA, hC, hV⟩ := hY.acquired hs rfl
  obtain ⟨k₀, k₁, -, -, e₀, e₁, h4⟩ := hd.tallied
  cases h5.symm.trans e₀
  cases h6.symm.trans e₁
  have h4 : pt.st.V 4 = some 2 := h4 ho
  have hT : Tallied st' := ⟨1, 1, by decide, by decide, by rw [hV]; exact h5, by rw [hV]; exact h6, fun e => by cases (show st'.L = _ from hL').symm.trans e⟩
  obtain ⟨y₂, hy₂, -⟩ := hd.access.row
  obtain ⟨y₄, hy₄, -⟩ := hd.mine.row
  have hlt := lt_of_getElem? hy₄
  have hget : st'.S.A[pt.st.S.A.length]? = some ⟨.modify, some 3, [4, 5, 6], .frame 1, true⟩ := by
    rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hd.mine.top]; rfl
  obtain ⟨hd', hgv⟩ := hd.after (env' := bind pt.env (some 30) (some (.desig pt.st.S.A.length 3))) (pay' := pt.pay) g₁ hT hC (by rw [hA, List.getElem?_append_left (lt_of_getElem? hy₂)]) (by rw [hA, List.getElem?_append_left hlt]) ⟨by rw [hV], by rw [hV]⟩
    ⟨rfl, rfl, fun j hj => ite_eq_right (by omega)⟩ (.inr (.inl ho))
  subst hw
  exact ⟨rfl, hgv, has, hpay, pt.st.S.A.length, hd', fun d hd hl => (by unfold lifeOf at hl ⊢; rw [hC] at hl ⊢; exact hov d hd hl), ⟨hd'.mine.top, hd'.mine.live, _, hget, rfl, rfl, rfl, rfl⟩, hlt, by unfold S3.org; rw [show st'.S.flat.A[_]? = _ from hget]; rfl, hL', ⟨by rw [hV]; exact h4, by rw [hV]; exact h5, by rw [hV]; exact h6⟩, rfl⟩

/-- The read of the protected storage under the grant: the invariant and the ends of the tasks give its contents. -/
theorem check_read : Weft (deskWeave m ρ) m b ds (plotted m ρ 11) (once (.readV (.var 30)) (some 31)) fun | none => plotted m ρ 12 | some _ => .never _ := by
  refine desk_op fun as l pt ⟨has, hpay, g, ht⟩ => ?_
  have hY := ht.desk.yard
  obtain ⟨h4, h5, h6⟩ := ht.cells
  have hreg : region pt.st.S 3 = [4, 5, 6] := (hY.region_at (by decide)).trans (by decide)
  have val : ∀ k ∈ [4, 5, 6], ∃ v < 100, pt.st.V k = some v := fun k hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact ⟨2, by decide, h4⟩
    · exact ⟨1, by decide, h5⟩
    · exact ⟨1, by decide, h6⟩
  refine ⟨.readV g 3, by simp [Head.request, Opd.eval, ht.name, LVal.desig?], hY.reads ht.grant (Nat.le_of_lt ht.above) (hY.usable (by decide)) fun k hk => (by
    rw [hreg] at hk
    obtain ⟨n₁, n₂, n₃, n₄⟩ := (by decide : ∀ k ∈ [4, 5, 6], k < 7 ∧ k ≠ 0 ∧ k ≠ 3 ∧ k ≠ 2) k hk
    exact ⟨hk, n₄, hY.init k n₁ n₂ n₃, val k hk⟩), trivial, trivial, fun o w st' ho hs => ?_⟩
  obtain ⟨rfl, vs, -, hlen, rfl, hv⟩ := readV_binds ho hs
  rw [hreg] at hlen hv
  have at_ : ∀ k ∈ [4, 5, 6], assoc [4, 5, 6] vs k = pt.st.V k := fun k hk => hv k hk (ordinary_iff.2 ((by decide : ∀ k ∈ [4, 5, 6], k ∉ Φ) k hk))
  match vs, hlen with
  | [a, b, c], _ =>
    have ha : some a = some 2 := (at_ 4 (by decide)).trans h4
    have hb : some b = some 1 := (at_ 5 (by decide)).trans h5
    have hc : some c = some 1 := (at_ 6 (by decide)).trans h6
    cases ha; cases hb; cases hc
    obtain ⟨hd', hgv⟩ := ht.desk.after (env' := bind pt.env (some 31) (some (.data [2, 1, 1]))) (pay' := pt.pay) hY ht.desk.tallied rfl rfl rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, fun j hj => ite_eq_right (by omega)⟩ (.inl rfl)
    exact ⟨rfl, hgv, has, hpay, g, ⟨hd', ht.over, ht.grant, ht.above, ht.origin, ht.entry, ht.cells, ht.name⟩, rfl⟩

/-- The release by the entry (B7.21). -/
theorem check_unlock : Weft (deskWeave m ρ) m b ds (plotted m ρ 12) (once (.mutex (.unlock (.var 6) (.var 30)))) fun | none => plotted m ρ 13 | some _ => .never _ := by
  refine desk_op fun as l pt ⟨has, hpay, g, ht, h31⟩ => ?_
  have hY := ht.desk.yard
  obtain ⟨h4, h5, h6⟩ := ht.cells
  obtain ⟨z, hz, -, -, zh, -⟩ := id ht.grant.row
  refine ⟨.mutex (.unlock (4, 0) (g, 3)), by simp [Head.request, MutexOp.bound, Opd.eval, ht.desk.names.2.1, ht.name, LVal.desig?], hY.unlocks ht.desk.mine (by decide) ht.grant ht.origin (Nat.le_of_lt ht.above) (Nat.ne_of_lt ht.above) ht.entry, trivial, trivial, fun o w st' _ hs => ?_⟩
  obtain ⟨g₁, rfl, hL, hA, hC, hV⟩ := hY.released hs hz zh (Nat.le_of_lt ht.above)
  have hT : Tallied st' := ⟨1, 1, by decide, by decide, by rw [hV]; exact h5, by rw [hV]; exact h6, fun _ => by rw [hV]; exact h4⟩
  have hg := ht.above
  obtain ⟨hd', hgv⟩ := ht.desk.after (env' := pt.env) (pay' := pt.pay) g₁ hT hC (by rw [hA, List.getElem?_set_ne (by omega)]) (by rw [hA, List.getElem?_set_ne (by omega)]) ⟨by rw [hV], by rw [hV]⟩ ⟨rfl, rfl, fun _ _ => rfl⟩ (.inr (.inr ⟨g, z, ht.entry, hz, zh⟩))
  exact ⟨rfl, hgv, has, hpay, ⟨hd', fun d hd hl => (by unfold lifeOf at hl ⊢; rw [hC] at hl ⊢; exact ht.over d hd hl)⟩, h31⟩

theorem entry_steps : ∀ (k : Nat) (hk : k < running.length), Weft (deskWeave m ρ) m b ds (plotted m ρ k) running[k] fun | none => plotted m ρ (k + 1) | some _ => .never _
  | 0, _ => building_steps 0 (by decide)
  | 1, _ => building_steps 1 (by decide)
  | 2, _ => building_steps 2 (by decide)
  | 3, _ => building_steps 3 (by decide)
  | 4, _ => building_steps 4 (by decide)
  | 5, _ => building_steps 5 (by decide)
  | 6, _ => launch_step (n := 0) (by decide) (fun _ => Iff.rfl) fun _ => Iff.rfl
  | 7, _ => launch_step (n := 1) (by decide) (fun _ => Iff.rfl) fun _ => Iff.rfl
  | 8, _ => join_step (j := 0) (by decide) (fun _ h => h) fun _ h h' => ⟨h, h'⟩
  | 9, _ => join_step (j := 1) (by decide) (fun _ h => h.1) fun _ h h' => ⟨h.1, (over_marks h.1 h.2 h').1⟩
  | 10, _ => check_acquire
  | 11, _ => check_read
  | 12, _ => check_unlock
  | k + 13, hk => absurd hk (by simp [running, building, checking])

/-! ## The end of the entry (B4.6.1; B7.13) -/

/-- **The O7 of the entry** is legal at the end of its code, and keeps the common invariant: the lock value is durable, and outlives the entry. -/
theorem desk_exits (h : Plot ρ 13 pt) : Legal 0 (.bootExit : Demand Θy) pt.st ∧ ∀ o w st', Succ 0 (.bootExit : Demand Θy) pt.st o w st' → terms.gives ρ pt.st st' ∧ ConfinedOnce Θy.ks st' := by
  obtain ⟨⟨hd, hov⟩, -⟩ := h
  have hY := hd.yard
  refine ⟨hY.leaves (f := 1) (by decide) hd.stack, fun o w st' hs => ?_⟩
  obtain ⟨g₁, hL, hV⟩ := hY.popped (d := .bootExit) trivial (by decide) hd.stack hs
  have done : ∀ j < 2, lifeOf pt.st.S (1 + j) = some .done := fun j hj => hov _ (by omega) (lifeOf_ne_none.2 (by have := hd.count; omega))
  obtain ⟨-, h5, h6⟩ := over_marks hd (done 0 (by decide)) (done 1 (by decide))
  have h5' := (hV 5 (by decide)).trans h5
  have h6' := (hV 6 (by decide)).trans h6
  have hT : Tallied st' := by
    obtain ⟨k₀, k₁, h₀, h₁, e₀, e₁, h₂⟩ := hd.tallied
    exact ⟨k₀, k₁, h₀, h₁, (hV 5 (by decide)).trans e₀, (hV 6 (by decide)).trans e₁, fun e => (hV 4 (by decide)).trans (h₂ (hL.symm.trans e))⟩
  have hlen : st'.S.C.length = pt.st.S.C.length := succ_created hs
  have old : ∀ {d u}, Hired ρ st' d u → Hired ρ pt.st d u := fun {d u} ⟨h₁, h₂, h₃⟩ => ⟨h₁, lifeOf_ne_none.2 (hlen ▸ lifeOf_ne_none.1 h₂), h₃⟩
  have team : Team ρ st' := ⟨fun d u hdu => (by
    obtain ⟨i, hi, hf, -⟩ := hd.team.marks d u (old hdu)
    exact ⟨i, hi, hf, fun _ => by match i, hi with | 0, _ => exact h5' | 1, _ => exact h6'⟩), fun d d' u u' hdu hdu' => hd.team.apart d d' u u' (old hdu) (old hdu')⟩
  exact ⟨.inr ⟨⟨g₁, hT, team⟩, fun _ => ⟨hV 5 (by decide), hV 6 (by decide), fun _ _ _ _ _ _ _ => hL⟩⟩, confined_free _⟩

/-! ## The acceptance -/

/-- The interference that a task meets is the one that its contract tolerates (B7.1). -/
theorem task_rely {i : Nat} (hi : i < 2) {u : TaskUse} (hu : ρ u.ctx = some u) (hf : u.fn = 20 + i) (hk : KInvCA u.before.S) {s s' : Shared} (hr : terms.rely m ρ u.ctx s s') : Steady i u.ctx s s' := by
  have hc0 : u.ctx ≠ 0 := fun e => by
    have := hk.1.1.1.initial
    have e : u.before.S.C.length = 0 := e
    rw [List.getElem?_eq_none (by omega)] at this; exact this
  rcases hr with e | ⟨hl, -, hi', hst, ht, a, ha, hop⟩
  · exact .inl e
  · obtain ⟨d, o, w, -, -, hs, -⟩ := hop.op
    have hlt := lifeOf_ne_none.1 (show lifeOf s.S u.ctx ≠ none by rw [live_iff_life.1 hl]; nofun)
    have hlen := succ_created hs
    obtain ⟨h₁, h₂, -⟩ := hi'.resolve_left (by omega)
    unfold Concert.Takes at ht
    rw [ite_eq_right hc0] at ht
    exact .inr ⟨h₁, h₂, ht u (tally i) hu (by show tallies u.fn = _; rw [hf]; match i, hi with | 0, _ | 1, _ => rfl), a, d, o, w, ha, hs⟩

/-- The state of the boot before its preparations, and after them (B1.6). -/
def boot : Nat → Point
  | 0 => ⟨fun _ => none, none, program.initShared⟩
  | _ => ⟨fun _ => none, none, effect 0 (.bootDerive 0 [1, 2] .modify : Demand Θy) .none program.initShared⟩

theorem program_formed : InitContract program where
  disjoint := show DDSound Θy.ks.toK from fun _ _ h => h.elim
  statics := by decide
  sources l := ⟨fun h => absurd rfl h, fun ⟨_, hl, hi, _⟩ => by
    have hlt : l < 7 := hl.lt
    have : ∀ l < 7, program.initShared.S.I l = .uninit := by decide
    rw [this l hlt] at hi; cases hi⟩
  valid _ _ h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl hi => by rw [(by decide : ∀ l < 7, program.initShared.S.I l = .uninit) l hl] at hi; cases hi)
  typed := And.right (plain_start (fun _ => rfl) fun l hl hi => by rw [(by decide : ∀ l < 7, program.initShared.S.I l = .uninit) l hl] at hi; cases hi)
  holders a q h := absurd h (init_no_holder _ a q)

theorem program_sited : program.Sited := by
  have h₀ : program.sigs 20 = some tallySig := congrArg (Option.map Func.sig) (resolves (P := program) (F := count 0) rfl (by decide +kernel))
  have h₁ : program.sigs 21 = some tallySig := congrArg (Option.map Func.sig) (resolves (P := program) (F := count 1) rfl (by decide +kernel))
  refine ⟨series_sited fun p hp => ?_, fun g hg => ?_⟩
  · simp only [running, building, checking, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact .op .skip .skip | exact .launch h₀ (by decide) (by decide) (silent_sited rfl) | exact .launch h₁ (by decide) (by decide) (silent_sited rfl)
  · simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> exact series_sited fun p hp => counting_sited p hp

theorem running_frag {W : Weave Θy} (hW : W.tasks = tallies) : Frag W (·.isNone) (series running) := by
  refine series_frag _ _ rfl fun p hp B hB => ?_
  have hL : ∀ i < 2, Frag W B ((launching i).plan tallySig) := fun i hi => by
    rw [launching_plan]
    have ht : ∃ K, W.tasks (20 + i) = some K := by rw [hW]; match i, hi with | 0, _ | 1, _ => exact ⟨_, rfl⟩
    exact ⟨rfl, ⟨rfl, rfl, rfl, nofun⟩, rfl, ⟨rfl, 20 + i, _, rfl, ht.choose_spec⟩, hB⟩
  simp only [running, building, checking, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact ⟨hB, rfl, rfl, nofun⟩ | exact hL 0 (by decide) | exact hL 1 (by decide)

theorem resolved : program.resolve 20 = some (count 0) ∧ program.resolve 21 = some (count 1) := ⟨resolves (F := count 0) rfl (by decide +kernel), resolves (F := count 1) rfl (by decide +kernel)⟩

/-- The signatures of the terms are those of the program. -/
theorem terms_sigs : (weaving (deskWeave m ρ)).table.sigs = program.sigs := by
  funext f
  show ((none : Option (Pact Θy Empty)).map (·.sig)).or ((tallies f).map (·.pact.sig)) = (program.resolve f).map (·.sig)
  rw [Option.map_none, Option.none_or]
  by_cases h0 : f = 20
  · subst h0; rw [resolved.1]; rfl
  · by_cases h1 : f = 21
    · subst h1; rw [resolved.2]; rfl
    · have e : program.funs.filter (fun g => decide (g.name = f)) = [] := by
        refine List.filter_eq_nil_iff.2 fun g hg => ?_
        simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact fun e => h0 (of_decide_eq_true e : (20 : Nat) = f).symm
        · exact fun e => h1 (of_decide_eq_true e : (21 : Nat) = f).symm
      unfold tallies Program.resolve
      rw [e, ite_eq_right h0, ite_eq_right h1]; rfl

theorem boot_bound : Paths.Bound 0 (.bootDerive 0 [1, 2] .modify : Demand Θy) program.initShared ∧ Paths.Bound 0 (.bootEnter [2] [] : Demand Θy) (boot 1).st ∧ (boot 1).st.S.C.length = 1 := by decide +kernel

/-- The facts of the boot. -/
def booted (m : Mach) (ρ : Roster) (k : Nat) : Guise (deskWeave m ρ) := ⟨fun as _ pt => as = [] ∧ pt = boot k ∧ Firm pt.st, fun as l pt s' ⟨h₁, h₂, h₃⟩ hr => by
  have e : s' = pt.st := Over.rests (m := m) (ρ := ρ) (fun d hd hl => by
    have := lifeOf_ne_none.1 hl
    rw [h₂, show (boot k).st.S.C.length = 1 by cases k with | zero => rfl | succ k => exact boot_bound.2.2] at this
    omega) hr
  subst e; exact ⟨h₁, h₂, h₃⟩⟩

/-- **The program is accepted with its concurrent terms** (B1.7; B7.1), on each machine: the acceptance covers every interleaving. -/
theorem counter_accepted (m : Mach) : SafeConcurrent terms (fun ρ => weaving (deskWeave m ρ)) (Ext.empty Θy) m program := by
  let A : ∀ (_ : Bool) ρ, (weaving (deskWeave m ρ)).Fact := fun b ρ => under (deskWeave m ρ) b [] (plotted m ρ 0)
  let Q : ∀ (_ : Bool) ρ, Outs (weaving (deskWeave m ρ)) := fun b ρ => outs (deskWeave m ρ) b [] (·.isNone) fun | none => plotted m ρ 13 | some _ => .never _
  let B : ∀ (_ : Bool) ρ, Nat → (weaving (deskWeave m ρ)).Fact := fun b ρ k => under (deskWeave m ρ) b [] (booted m ρ k)
  let C : ∀ (_ : Bool) ρ, (weaving (deskWeave m ρ)).Fact := fun b ρ => under (deskWeave m ρ) b [] (plotted m ρ 13)
  have hW : ∀ b ρ, Derives (weaving (deskWeave m ρ)) (Ext.empty Θy) m 0 (A b ρ) (.run program.entry) (Q b ρ) [] := fun b ρ => weft_series running (plotted m ρ) nofun entry_steps _ (running_frag rfl)
  have hQ : ∀ b ρ C', Q b ρ none = some C' → C' = C b ρ := fun b ρ C' hC => (Option.some.inj ((outs_at (w := none) rfl).symm.trans hC)).symm
  have hfirm : Firm program.initShared := by
    obtain ⟨h₁, h₂⟩ := init_inv (show DDSound Θy.ks.toK from fun _ _ h => h.elim) program_formed.statics Θy.L
    exact ⟨h₁, h₂, init_idsBound program_formed⟩
  have owed₀ : ∀ ρ, (deskWeave m ρ).owed [] := fun ρ => ⟨fun _ h => absurd h List.not_mem_nil, Crew.governed_nil⟩
  -- the boot
  have hprep : ∀ b ρ n src rg md, program.prep[n]? = some (src, rg, md) → ∀ L pt, (B b ρ n).1 L pt → Legal 0 (.bootDerive src rg md : Demand Θy) pt.st ∧ ∀ o w st', Succ 0 (.bootDerive src rg md : Demand Θy) pt.st o w st' → (B b ρ (n + 1)).1 L { pt with st := st' } := fun b ρ n src rg md h L pt hp => by
    match n, h with
    | 0, h =>
      cases h
      obtain ⟨as, l, hL, ho, has, rfl, hF⟩ := hp
      refine ⟨Paths.legal_bound boot_bound.1, fun o w st' hs => ⟨as, l, hL, ho, has, ?_, hF.next hs⟩⟩
      obtain ⟨-, -, e⟩ := crafted (d := .bootDerive 0 [1, 2] .modify) ⟨trivial, nofun, nofun⟩ rfl hs
      show (⟨_, _, st'⟩ : Point) = _; rw [e]; rfl
  have hstart : ∀ b ρ L pt, (B b ρ 1).1 L pt → Legal 0 (.bootEnter program.params program.locals : Demand Θy) pt.st ∧ ∀ o w st', Succ 0 (.bootEnter program.params program.locals : Demand Θy) pt.st o w st' → (A b ρ).1 L ⟨program.entryEnv, none, st'⟩ ∧ st'.S.C.length = 1 := fun b ρ L pt hp => by
    obtain ⟨as, l, hL, ho, has, rfl, hF⟩ := hp
    refine ⟨Paths.legal_bound boot_bound.2.1, fun o w st' hs => ?_⟩
    obtain ⟨-, -, e⟩ := crafted (d := .bootEnter [2] []) ⟨trivial, nofun, nofun⟩ rfl hs
    have e : st' = (craft 0).st := e
    refine ⟨⟨as, l, hL, ho, has, rfl, (plot_low (by decide)).2 ⟨?_, hF.next hs⟩⟩, by rw [e]; exact craft_alone 0⟩
    rw [e]; rfl
  have b₀ : ∀ b ρ, (B b ρ 0).1 (if b then [.entered []] else []) ⟨fun _ => none, none, program.initShared⟩ := fun b ρ => ⟨[], [], ⟨rfl, rfl⟩, owed₀ ρ, rfl, rfl, hfirm⟩
  refine ⟨fun ρ => ⟨rfl, rfl, rfl⟩, fun ρ => ⟨program_formed, program_sited, nofun, fun f K hK => ?_, ⟨B false ρ, A false ρ, C false ρ, Q false ρ, [], ⟨b₀ false ρ, fun n pt st' h hr => kept (W := deskWeave m ρ) _ [] pt st' h hr, fun n src rg md h pt hp => hprep false ρ n src rg md h [] pt hp, fun pt hp => ?_, ?_⟩, hW false ρ, hQ false ρ, fun w => rfl, fun _ h => absurd h List.not_mem_nil⟩, nofun, by unfold Program.Channeled; nofun⟩,
    fun ρ => ⟨B true ρ, A true ρ, C true ρ, Q true ρ, [], ?_⟩, fun ρ c s s' hi hop hg _ => terms_kept hi hop hg, fun ρ a c s s' hac hl hi _ hop hg => terms_agree hac hl hi hop hg⟩
  · -- the functions that a launch starts
    obtain ⟨i, hi, rfl, rfl⟩ := tallies_some hK
    refine ⟨count i, ?_, count_undertaken hi fun u hu hf hk s s' hr => task_rely hi hu hf hk hr⟩
    match i, hi with
    | 0, _ => exact resolved.1
    | 1, _ => exact resolved.2
  · obtain ⟨h₁, h₂⟩ := hstart false ρ [] pt hp
    exact ⟨h₁, fun o w st' hs => (h₂ o w st' hs).1⟩
  · rintro pt ⟨as, l, -, -, -, -, hp⟩
    exact (desk_exits hp).1
  · refine ⟨b₀ true ρ, fun n src rg md h pt hp => hprep true ρ n src rg md h _ pt hp, fun pt hp => ?_, hW true ρ, hQ true ρ, fun w => rfl, fun _ h => absurd h List.not_mem_nil, ?_, fun F L pt h => F.2.1 L pt h, fun L h hm hD => (hD h hm).1, fun L h hm hD => (hD h hm).2, fun L h _ _ ht => ?_⟩
    · obtain ⟨h₁, h₂⟩ := hstart true ρ _ pt hp
      exact ⟨h₁, fun o w st' hs => ⟨(h₂ o w st' hs).1, .inl (h₂ o w st' hs).2, confined_free _⟩⟩
    · rintro h pt ⟨as, l, -, -, -, -, hp⟩
      exact desk_exits hp
    · obtain ⟨_, u, K, _, ⟨_, _, hK⟩, ht⟩ := ht
      obtain ⟨i, -, -, rfl⟩ := tallies_some hK
      exact ht.elim

theorem counter_safe (m : Mach) (ρ : Roster) : SafeAccepted (weaving (deskWeave m ρ)) (Ext.empty Θy) m program := (counter_accepted m).accepted ρ

theorem counter_grounded : program.Grounded :=
  series_grounded (names := names) (fun _ => rfl) (by decide) (n := 3) (m := 7) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- **What the lock protects once the two tasks have ended** (B7.19–20): on every execution, in every state where they have both completed and the lock is available, the counter is 2 and the two marks are set, whatever the order of the two sections. -/
theorem counter_total {h : List (Config (Ctl Θy Empty) × Act Θy Empty)} {σ : Config (Ctl Θy Empty)} (hr : Run (Step program (Ext.empty Θy) m) (.running program.init) h (.running σ)) (h₁ : lifeOf σ.st.S 1 = some .done) (h₂ : lifeOf σ.st.S 2 = some .done) (ho : Open σ.st) :
    σ.st.V 4 = some 2 ∧ σ.st.V 5 = some 1 ∧ σ.st.V 6 = some 1 := by
  obtain ⟨ρ, hρ⟩ := enrolls hr
  obtain ⟨B, A, C, Out, O, -, hi⟩ := concurrent_state (counter_accepted m) hr hρ
  rcases hi with ⟨k, st, hp⟩ | hi
  · -- no context is created before the code of the entry
    have := lifeOf_ne_none.1 (show lifeOf σ.st.S 1 ≠ none by rw [h₁]; nofun)
    rw [hp.control] at this
    exact absurd this (by show ¬ 1 < st.S.C.length; rw [hp.alone]; decide)
  · have l₁ : lifeOf σ.st.S 1 ≠ none := by rw [h₁]; nofun
    have l₂ : lifeOf σ.st.S 2 ≠ none := by rw [h₂]; nofun
    obtain ⟨-, hT, hR⟩ := common_of (c := 1) hi.inv l₁ (by decide)
    obtain ⟨u₁, -, e₁, -⟩ := hi.staffed 1 (by decide) l₁
    obtain ⟨u₂, -, e₂, -⟩ := hi.staffed 2 (by decide) l₂
    obtain ⟨i, hi2, f₁, m₁⟩ := hR.marks 1 u₁ ⟨by decide, l₁, e₁⟩
    obtain ⟨j, hj2, f₂, m₂⟩ := hR.marks 2 u₂ ⟨by decide, l₂, e₂⟩
    have hij : i ≠ j := fun e => absurd (hR.apart 1 2 u₁ u₂ ⟨by decide, l₁, e₁⟩ ⟨by decide, l₂, e₂⟩ (by rw [f₁, f₂, e])) (by decide)
    have m₁ := m₁ h₁
    have m₂ := m₂ h₂
    have h56 : σ.st.V 5 = some 1 ∧ σ.st.V 6 = some 1 := by
      match i, hi2, j, hj2 with
      | 0, _, 1, _ => exact ⟨m₁, m₂⟩
      | 1, _, 0, _ => exact ⟨m₂, m₁⟩
      | 0, _, 0, _ | 1, _, 1, _ => exact absurd rfl hij
    obtain ⟨k₀, k₁, -, -, g₀, g₁, h4⟩ := hT
    cases h56.1.symm.trans g₀
    cases h56.2.symm.trans g₁
    exact ⟨h4 ho, h56⟩

end

end Ern.Corpus.ControlFlow.Yard
