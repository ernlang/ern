import Ern.ControlFlow.Outstanding
import Ern.ControlFlow.Protocol

/-!
# A protocol before its engagement (B4.4.3, B5.5.1–3)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.4.3 and B5.5.1–3. The preparation of a call and that of an aggregate take their reservations in the same way: in the region of the protocol, evaluations, each
followed by the O1 `Observe` or by the read of its operand. `Guarded` is this common part, up to the boundary, with what follows it.

* `reservedOf`: the identities that are still due, read on the actual history: those that the O1 of the protocol have bound to its internal names, without those that an O3, an O8 or an O6
  has disposed of. It mentions neither the plan nor its designated ends;
* `EarlyInv`: what holds before the boundary; `early_step`: a step of any context keeps it, reaches the boundary, or is the transfer that abandons the protocol, by a way whose designated ends are those of the
  identities still due, the last one first.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The identities that are due (B5.5.1) -/

/-- The fresh identity that the transition gives to a reservation of the protocol (B5.5.1): the O1 `Observe` that the activation of depth `n` of the context `c` binds to one of the internal names `xs`. An O1 of a
nested activation, or of an evaluation, is not one of them. -/
def acquires (xs : List Nat) (n c : Nat) (x : Config (Ctl Θ X) × Act Θ X) : Option Nat := match x.2 with
  | .op d (.core (.derive _ _ .observe)) _ _ _ => if d = c then (x.1.Q c).bind fun q => match q.cur with
      | .run (.op _ (some y) _ _) => if q.depth = n ∧ y ∈ xs then some x.1.st.S.A.length else none
      | _ => none
    else none
  | _ => none

/-- The identities whose role a transition of the context `c` ends (B5.5.1): by an O3, by the storage of an O8, or by the yield of an O6. -/
def disposes (c : Nat) (x : Config (Ctl Θ X) × Act Θ X) : List Nat := match x.2 with
  | .op d (.core r) _ _ _ => if d = c then (match r with
      | .release a => [a]
      | .install a _ _ => [a]
      | .enter ps _ => ps
      | _ => []) else []
  | _ => []

/-- The identities that are due after one more transition. -/
def dueAfter (xs : List Nat) (n c : Nat) (l : List Nat) (x : Config (Ctl Θ X) × Act Θ X) : List Nat :=
  (l.filter fun a => decide (a ∉ disposes c x)) ++ (acquires xs n c x).toList

/-- **The reservations that are due after a history** (B5.5.1), in the order of their acquisition. -/
def reservedOf (xs : List Nat) (n c : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : List Nat := h.foldl (dueAfter xs n c) []

theorem reservedOf_snoc {xs : List Nat} {n c : Nat} {h : List (Config (Ctl Θ X) × Act Θ X)} {x : Config (Ctl Θ X) × Act Θ X} :
    reservedOf xs n c (h ++ [x]) = dueAfter xs n c (reservedOf xs n c h) x := by
  unfold reservedOf; rw [List.foldl_append]; rfl

theorem dueAfter_none {xs : List Nat} {n c : Nat} {l : List Nat} {x : Config (Ctl Θ X) × Act Θ X} (h₁ : ∀ a ∈ l, a ∉ disposes c x) (h₂ : acquires xs n c x = none) :
    dueAfter xs n c l x = l := by
  unfold dueAfter; rw [h₂, List.filter_eq_self.2 (by simpa using h₁)]; exact List.append_nil _

/-! ## The common part of the protocols (B4.4.1–3; B5.4.1) -/

/-- A protocol up to its boundary: its number, its stages, what follows the boundary, and its internal names. -/
structure Guarded (Θ : Contracts) (X : Type) where
  id : Nat
  stages : List (SiteStage Θ X)
  rest : Plan Θ X
  names : List Nat

namespace Guarded
variable (G : Guarded Θ X)

/-- Its elaboration: the stages and the rest, in the region of the protocol, which ends the reservations still due on the transfers that abandon it (B4.4.3; B5.5.3). -/
def region : ScopeDecl := protocolRegion G.id G.stages
def plan : Plan Θ X := .scope G.region (staging G.stages G.rest)

/-- Its formation (B4.4.1; B3.2.1; B5.5.2): each stage is an evaluation, or an O1 `Observe` or a read whose result has an internal name and whose operand has none of them; the evaluations neither read nor bind
an internal name; each name is bound once; the transfers that leave it with different reservations due have different edges; and the rest starts with the boundary, a position of the plan even if nothing
follows it (B4.4.2). -/
structure Formed : Prop where
  shape : ∀ t ∈ G.stages, (∃ w, t = .eval w) ∨ ∃ o x, (t = .ask (.derive o .observe) (some x) ∨ t = .ask (.readV o) (some x)) ∧ x ∈ G.names ∧ ∀ z ∈ G.names, o.Avoids z
  evals : ∀ w, .eval w ∈ G.stages → ∀ x ∈ G.names, w.eval.Avoids x ∧ w.eval.Spares x
  once : (G.stages.filterMap SiteStage.makes).Nodup
  separate : Separate G.stages
  boundary : ∃ p, G.rest = .seq .skip p

/-- What the protocol names (B4.4.1; B5.5.2): identities of `R`. -/
def Names (R : IdSet) : Prop := ∀ t ∈ G.stages, t.plan.Inside R .none

/-- What its evaluations leave alone: its internal names, with their values. -/
def own (v : Env) : Own := ⟨G.names, v, fun _ => False, fun _ => False⟩

/-- The activation of its region, opened with the identity `i`. -/
def act (i : Nat) : Activation Θ X := { id := i, decl := G.region }

end Guarded

/-- The reservations due at a stage are those of the stages before it, the last one first (B5.5.3). -/
theorem departures_at : ∀ {done : List (SiteStage Θ X)} {due : List Nat} {w : Written Θ X} {l : List (SiteStage Θ X)} {y : Way}, y ∈ w.eval.ways →
    (y, (done.filterMap SiteStage.reserves).reverse ++ due) ∈ departures due (done ++ .eval w :: l)
  | [], due, w, l, y, h => by
    show (y, [] ++ due) ∈ _; rw [List.nil_append, List.nil_append]
    exact List.mem_append_left _ (List.mem_map_of_mem h)
  | t :: done, due, w, l, y, h => by
    have ih := departures_at (done := done) (due := t.reserves.toList ++ due) (l := l) h
    have e : ((t :: done).filterMap SiteStage.reserves).reverse ++ due = (done.filterMap SiteStage.reserves).reverse ++ (t.reserves.toList ++ due) := by
      rw [List.filterMap_cons]; cases t.reserves <;> simp
    rw [e]
    cases t with
    | eval w' => exact List.mem_append_right _ ih
    | ask | boundary => exact ih

/-! ## Before the boundary -/

section
variable {P : Program Θ Empty} {m : Mach}

/-- Where the control of a protocol is, with the stages `l` left (B4.4.1–3), what it names, and by which transfers an evaluation can leave it. -/
inductive EarlyPos (R : IdSet) (O : Own) (C : Plan Θ Empty) (K : List (Kont Θ Empty)) : List (SiteStage Θ Empty) → Ctl Θ Empty → Prop where
  | start {l q} : q.cur = .run (staging l C) → q.kont.map Kont.bare = K.map Kont.bare → EnvIn R O q.env → PayIn R q.pay → EarlyPos R O C K l q
  | inside {w l q} : q.Inside R O (.seq (staging l C) :: K) → q.WaysIn (· ∈ w.eval.ways) (.seq (staging l C) :: K) → EarlyPos R O C K (.eval w :: l) q
  | asking {h x l q} : q.cur = .run (.op h x .skip .skip) → q.kont.map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare →
      EnvIn R O q.env → PayIn R q.pay → EarlyPos R O C K (.ask h x :: l) q
  | passed {l q} : q.cur = .run .skip → q.kont.map Kont.bare = (Kont.seq (staging l C) :: K).map Kont.bare → EnvIn R O q.env →
      PayIn R q.pay → EarlyPos R O C K l q

theorem EarlyPos.mono {R R' : IdSet} {O : Own} {C : Plan Θ Empty} {K : List (Kont Θ Empty)} {l : List (SiteStage Θ Empty)} {q : Ctl Θ Empty} (h : R.Le R') (hp : EarlyPos R O C K l q) :
    EarlyPos R' O C K l q := by
  cases hp with
  | start h₁ h₂ h₃ h₄ => exact .start h₁ h₂ (h₃.mono h) (h₄.mono h)
  | inside h₁ h₂ => exact .inside (h₁.mono h) h₂
  | asking h₁ h₂ h₃ h₄ => exact .asking h₁ h₂ (h₃.mono h) (h₄.mono h)
  | passed h₁ h₂ h₃ h₄ => exact .passed h₁ h₂ (h₃.mono h) (h₄.mono h)

/-- The configuration is inside an occurrence of the protocol `G`, before its boundary, in the context `c`, above the continuations `K`, with the stages `done` done and the stages `l` left. The reservations
that it has taken are `au`, each with its internal name, in the order of their acquisition; `v` gives the values of the internal names, `f` is the frame of the activation, `B` the frames below those of the open
calls of `K`, and `i` the identity of the region. Every reservation is due (`Outstanding`): active, held by `f`, without derivative nor anchored place; and no control names it but through its internal name. -/
structure EarlyInv (G : Guarded Θ Empty) (c i : Nat) (K : List (Kont Θ Empty)) (f : Nat) (B : List Nat) (N M : Nat) (done l : List (SiteStage Θ Empty)) (au : List (Nat × Nat)) (v : Env)
    (σ : Config (Ctl Θ Empty)) : Prop where
  stages : G.stages = done ++ l
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  bound : IdsBound σ.st.S
  top : ∃ B', (framesOf K).map (·.frame) ++ B = f :: B'
  grown : N ≤ σ.st.S.A.length ∧ M ≤ σ.st.S.P.length
  pos : ∃ q, σ.Q c = some q ∧ q.phase.User ∧ σ.st.S.stk c = q.calls ++ B ∧ q.Holds (G.act i) K ∧
    EarlyPos (shownBut σ.st.S au) (G.own v) G.rest (.scope (G.act i) :: K) l q
  others : OthersIn (shownBut σ.st.S au) c σ
  names : au.map (·.1) = done.filterMap SiteStage.reserves
  distinct : (au.map (·.2)).Nodup
  fresh : ∀ e ∈ au, N ≤ e.2
  taken : ∀ e ∈ au, e.1 ∈ G.names ∧ ∃ p, v e.1 = some (.desig e.2 p) ∧ Outstanding σ.st.S f e.2 p

/-- The configuration is at the withdrawal of an abandoned protocol, by the way `y` (B4.4.3; B5.5.3): the transfer has reached its region, or the region is being closed. The reservations of `rest` are still due, in
the order in which they are to be ended. -/
structure LeavingInv (G : Guarded Θ Empty) (c i : Nat) (K : List (Kont Θ Empty)) (f : Nat) (B : List Nat) (y : Way) (rest au : List (Nat × Nat)) (v : Env)
    (σ : Config (Ctl Θ Empty)) : Prop where
  live : ControlLive σ
  kernel : KInvCA σ.st.S
  top : ∃ B', (framesOf K).map (·.frame) ++ B = f :: B'
  pos : ∃ q, σ.Q c = some q ∧ q.phase.User ∧ σ.st.S.stk c = q.calls ++ B ∧ (∀ x ∈ G.names, q.env x = v x) ∧
    ((q.cur = .leave y ∧ ∃ k, q.kont = .scope (G.act i) :: k ∧ k.map Kont.bare = K.map Kont.bare ∧ (G.act i : Activation Θ Empty).agenda (some y) = rest.map fun e => .fin (.release (.var e.1))) ∨
      (q.cur = .close (some y) (G.act i) (rest.map fun e => .fin (.release (.var e.1))) ∧ q.kont.map Kont.bare = K.map Kont.bare))
  others : OthersIn (shownBut σ.st.S au) c σ
  sub : ∀ e ∈ rest, e ∈ au
  distinct : (rest.map (·.2)).Nodup
  bounded : ∀ e ∈ au, e.2 < σ.st.S.A.length
  unstored : ∀ e ∈ au, ∀ l, ¬ HeldBy σ.st.S e.2 l
  taken : ∀ e ∈ rest, e.1 ∈ G.names ∧ ∃ p, v e.1 = some (.desig e.2 p) ∧ Outstanding σ.st.S f e.2 p

/-- The activation that evaluates above continuations without open call owns the names of the one at their end. -/
theorem over_calls {O : Own} : ∀ {M : List (Kont Θ Empty)}, framesOf M = [] → (O.over M).names = O.names
  | [], _ => rfl
  | κ :: M, h => by
    cases κ with
    | frame => cases h
    | _ => exact over_calls (M := M) h

/-- A transition of a control that has no local step performs its request. -/
theorem step_performs {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty} (h : Step P (Ext.empty Θ) m σ a (.running σ'))
    (hq : σ.Q a.ctx = some q) (hu : q.phase.User) (ht : tauStep q = none) :
    ∃ d o ls n, a = .op a.ctx (.core d) o ls n ∧ request P q = some (.core d) ∧ Succ a.ctx d σ.st o (result σ.st.S d o) σ'.st ∧
      ((q.cur = .run .skip → q.kont ≠ []) → σ'.Q a.ctx = some (resumeDone P q (result σ.st.S d o).1 (result σ.st.S d o).2)) := by
  cases h with
  | tau hq₀ ht₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [ht] at ht₀; cases ht₀
  | failed => exact (by assumption : Empty).elim
  | complete hq₀ hp => cases Option.some.inj (hq₀.symm.trans hq); rw [hp] at hu; exact hu.elim
  | @op d q₀ r o out hq₀ hr _ hout =>
    cases Option.some.inj (hq₀.symm.trans hq)
    cases r with
    | ext x => exact x.elim
    | core d' =>
      have hnext := next_core hr hout (st := out.st)
      obtain ⟨res, hs, -⟩ := hout
      have hres := hs.2.2.2.2.2
      subst hres
      refine ⟨d', o, _, _, rfl, hr, hs, fun hne => hnext.trans (ite_eq_right fun h => ?_)⟩
      have : d' = .finish := by cases d' <;> first | rfl | cases h
      subst this
      obtain ⟨-, h₁, h₂⟩ := finish_end hr
      exact hne h₁ h₂

/-- What a request disposes of is designated by it (B5.5.2). -/
theorem disposes_designates {c d : Nat} {r : Demand Θ} {σ : Config (Ctl Θ Empty)} {o : Obs} {ls : List Label} {n : Option Nat} {b : Nat}
    (h : b ∈ disposes c (σ, (.op d (.core r) o ls n : Act Θ Empty))) : d = c ∧ r.Designates b := by
  simp only [disposes] at h
  split at h
  · rename_i hd
    refine ⟨hd, ?_⟩
    cases r <;> simp only [List.not_mem_nil, List.mem_singleton] at h <;> first
      | exact h.symm
      | exact .inl h.symm
      | exact h
  · cases h

/-- A transition without request changes no due reservation, and neither does one of another context. -/
theorem due_other {xs : List Nat} {n c : Nat} {l : List Nat} {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : a.ctx ≠ c ∨ a.req? = none) : dueAfter xs n c l (σ, a) = l := by
  refine dueAfter_none (fun b _ hb => ?_) ?_
  · cases a with
    | op d r o ls k =>
      cases r with
      | core r => rcases h with h | h
                  · exact h (disposes_designates hb).1
                  · cases h
      | ext x => cases hb
    | _ => cases hb
  · cases a with
    | op d r o ls k =>
      cases r with
      | core r =>
        unfold acquires
        split
        · rename_i e; cases e; exact ite_eq_right (h.resolve_right nofun)
        · rfl
      | ext x => rfl
    | _ => rfl

/-- What an evaluation of the protocol performs changes no due reservation (B5.5.1–2): it designates none of them, and binds no internal name at the depth of the protocol. -/
theorem due_inside {xs : List Nat} {c : Nat} {K : List (Kont Θ Empty)} {au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} {q : Ctl Θ Empty}
    (hq : σ.Q c = some q) (hin : q.Inside (shownBut σ.st.S au) ⟨xs, v, fun _ => False, fun _ => False⟩ K)
    (hd : ∀ d r o ls k, a = .op d (.core r) o ls k → d = c → ∀ e ∈ au, ¬ r.Designates e.2) : dueAfter xs (framesOf K).length c (au.map (·.2)) (σ, a) = au.map (·.2) := by
  refine dueAfter_none (fun b hb hm => ?_) ?_
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    cases a with
    | op d r o ls k =>
      cases r with
      | core r => obtain ⟨h₁, h₂⟩ := disposes_designates hm; exact hd _ _ _ _ _ rfl h₁ e he h₂
      | ext x => cases hm
    | _ => cases hm
  · unfold acquires
    split
    · split
      · rw [hq, Option.bind_some]
        obtain ⟨M, K', hk, hb, -, -, hc, -⟩ := hin
        split
        · rename_i hcur
          refine ite_eq_right fun ⟨hdp, hy⟩ => ?_
          have hM : framesOf M = [] := by
            have h₁ := congrArg List.length (calls_bare hb)
            unfold Ctl.depth at hdp
            rw [hk, framesOf_append, List.length_append] at hdp
            simp only [List.length_map] at h₁
            exact List.eq_nil_of_length_eq_zero (by omega)
          rw [hcur] at hc
          exact hc.2.1 _ (by rw [over_calls hM]; exact hy) rfl
        · rfl
      · rfl
    · rfl

/-- A transition of another context keeps the reservations that are due (B4.4.3; B5.5.1): it designates none of them. -/
theorem taken_others {c f : Nat} {xs : List Nat} {au rest : List (Nat × Nat)} {v : Env} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hac : a.ctx ≠ c)
    (h : Step P (Ext.empty Θ) m σ a (.running σ')) (ho : OthersIn (shownBut σ.st.S au) c σ) (hk : KInvCA σ.st.S) (hf : f ∈ σ'.st.S.frames)
    (ht : ∀ e ∈ rest, e.1 ∈ xs ∧ ∃ p, v e.1 = some (.desig e.2 p) ∧ Outstanding σ.st.S f e.2 p) (hs : ∀ e ∈ rest, e ∈ au := by exact fun _ h => h) :
    ∀ e ∈ rest, e.1 ∈ xs ∧ ∃ p, v e.1 = some (.desig e.2 p) ∧ Outstanding σ'.st.S f e.2 p := by
  obtain ⟨q₀, hq₀⟩ : ∃ q, σ.Q a.ctx = some q := by
    cases h with
    | tau h | op h | failed h | complete h => exact ⟨_, h⟩
  rcases (step_effect h hq₀).2 with e | ⟨d, o, hr, hsucc⟩
  · rw [e]; exact ht
  · intro e he
    obtain ⟨g₁, p, g₂, g₃⟩ := ht e he
    refine ⟨g₁, p, g₂, outstanding_step hk hsucc g₃ ?_ hf⟩
    rcases ho.asks hac hq₀ hr with h | ⟨t, rfl⟩
    · exact fun h' => h.not_designates (fun h => h.2 (List.mem_map_of_mem (hs e he))) h'.designates
    · exact id

/-- The ends that the region of a protocol designates on a transfer that leaves the stage after `done` (B4.4.3; B5.5.3). -/
theorem Guarded.Formed.agenda {G : Guarded Θ Empty} (hG : G.Formed) {i : Nat} {done l : List (SiteStage Θ Empty)} {w : Written Θ Empty} (hst : G.stages = done ++ .eval w :: l) {y : Way}
    (hy : y ∈ w.eval.ways) : (G.act i : Activation Θ Empty).agenda (some y) = (done.filterMap SiteStage.reserves).reverse.map fun x => .fin (.release (.var x)) := by
  have h : (y, (done.filterMap SiteStage.reserves).reverse) ∈ departures [] G.stages := by
    have := departures_at (done := done) (due := []) (l := l) hy
    rwa [List.append_nil, ← hst] at this
  show (G.region).toClose false [] (some y) = _
  unfold ScopeDecl.toClose Guarded.region
  rw [withdrawals_at hG.separate h, withdrawals_else (p := .last) (.inl fun e => by cases e)]
  simp

/-- The length of continuations that agree but for what their activations have introduced. -/
theorem bare_length {k k' : List (Kont Θ Empty)} (h : k.map Kont.bare = k'.map Kont.bare) : k.length = k'.length := by
  have := congrArg List.length h; simpa using this

section
variable {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat} {N M : Nat}

/-- What a transition adds to the reservations of a protocol (B4.4.1; B5.5.1; B6.3.4): nothing, and their names keep their values; or the reservation of the first stage left, which is the O1 `Observe` on the authority and the place that its operand designates in the state of this request,
with the fresh identity bound to its name. -/
def Links (G : Guarded Θ Empty) (c i : Nat) (K : List (Kont Θ Empty)) (done l : List (SiteStage Θ Empty)) (au : List (Nat × Nat)) (v : Env) (σ : Config (Ctl Θ Empty)) (a : Act Θ Empty)
    (done' l' : List (SiteStage Θ Empty)) (au' : List (Nat × Nat)) (v' : Env) : Prop :=
  (∀ e ∈ au, v' e.1 = v e.1) ∧ ((au' = au ∧ ∃ t, done' = done ++ t) ∨
    ∃ (o : Opd) (y b p : Nat) (ob : Obs) (ls : List Label) (fr : Option Nat) (q : Ctl Θ Empty), l = .ask (.derive o .observe) (some y) :: l' ∧ done' = done ++ [.ask (.derive o .observe) (some y)] ∧ au' = au ++ [(y, σ.st.S.A.length)] ∧
      a = .op c (.core (.derive b p .observe)) ob ls fr ∧ σ.Q c = some q ∧ q.cur = .run (.op (.derive o .observe) (some y) .skip .skip) ∧ q.kont.map Kont.bare = (Kont.seq (staging l' G.rest) :: .scope (G.act i) :: K).map Kont.bare ∧
      o.eval q.env = some (.desig b p) ∧ v' y = some (.desig σ.st.S.A.length p))

/-- **One transition of any context, before the boundary** (B4.4.1–3; B5.5.1–3): the protocol goes on, and the reservations it holds are those that the actual history leaves due; or its boundary is reached; or a
transfer abandons it, and what its region then designates is the end of each of the reservations still due, the last one first. -/
theorem early_step_links (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hG : G.Formed) (hn : G.Names (upTo N M)) {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env}
    {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : EarlyInv G c i K f B N M done l au v σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∃ done' l' au' v', EarlyInv G c i K f B N M done' l' au' v' σ' ∧ au'.map (·.2) = dueAfter G.names (framesOf K).length c (au.map (·.2)) (σ, a) ∧ Links G c i K done l au v σ a done' l' au' v') ∨
      (a.ctx = c ∧ l = [] ∧ ∃ q, σ.Q c = some q ∧ q.cur = .run G.rest ∧ q.kont.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare) ∨
      a.ctx = c ∧ a.req? = none ∧ ∃ w l' y, l = .eval w :: l' ∧ y ∈ w.eval.ways ∧ LeavingInv G c i K f B y au.reverse au v σ' := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel
  have hb' : IdsBound σ'.st.S := (idsBound_of hdd (Ext.empty_lawful m) Ext.empty_keepsIds (.cons h (.nil _)) hi.kernel hi.bound).2
  have hl' := controlLive_step (Ext.empty_lawful m) hi.live h
  have hA : ∀ b, b ∈ au.map (·.2) → b < σ.st.S.A.length := fun b hb => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb
    obtain ⟨-, p, -, r⟩ := hi.taken e he; exact r.lt
  have hgrown : N ≤ σ'.st.S.A.length ∧ M ≤ σ'.st.S.P.length := ⟨Nat.le_trans hi.grown.1 hc.auths, Nat.le_trans hi.grown.2 hc.places⟩
  have hle : (shownBut σ.st.S au).Le (shownBut σ'.st.S au) := shown_le hc
  have hun : ∀ e ∈ au, ∀ l, ¬ HeldBy σ.st.S e.2 l := fun e he => by obtain ⟨-, p, -, ho⟩ := hi.taken e he; exact ho.unstored
  have hoth := others_step hP h hA (fun _ h => h.elim) (fun _ => open_but hun) hi.others fun hl hac => by
    obtain ⟨q, hq, -, -, -, hpos⟩ := hi.pos
    obtain ⟨-, cl, x, hcur⟩ := launches_at h hl (hac ▸ hq)
    cases hpos with
    | start hc =>
      exfalso
      cases l with
      | nil => obtain ⟨p, hp⟩ := hG.boundary; rw [hcur, show staging [] G.rest = G.rest from rfl, hp] at hc; cases hc
      | cons => rw [hcur] at hc; cases hc
    | inside hin => exact ⟨q, _, _, hq, hin⟩
    | asking hc | passed hc => rw [hcur] at hc; cases hc
  have hold : (upTo N M).Le (shownBut σ.st.S au) := ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb hi.grown.1, fun hm => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm; exact absurd hb (Nat.not_lt.2 (hi.fresh e he))⟩, fun p hp => ⟨Nat.lt_of_lt_of_le hp hi.grown.2, id⟩⟩
  have hhid : ∀ e ∈ au, ¬ (shownBut σ.st.S au).auth e.2 := fun e he h => h.2 (List.mem_map_of_mem he)
  obtain ⟨q, hq, hu, hstk, hhold, hpos⟩ := hi.pos
  obtain ⟨B', hB⟩ := hi.top
  have hKs : ∀ {k : List (Kont Θ Empty)}, k.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare → (framesOf k).map (·.frame) ++ B = f :: B' := fun h => by
    rw [calls_bare h]; exact hB
  have hKq : ∀ {k : List (Kont Θ Empty)} {p : Plan Θ Empty}, k.map Kont.bare = (Kont.seq p :: .scope (G.act i) :: K).map Kont.bare → (framesOf k).map (·.frame) ++ B = f :: B' := fun h => by
    rw [calls_bare h]; exact hB
  -- the frame of the activation stays in the stack
  have rest : ∀ {R : IdSet} {O : Own} {q : Ctl Θ Empty} {l : List (SiteStage Θ Empty)}, q.Inside R O (.seq (staging l G.rest) :: .scope (G.act i) :: K) →
      q.kont ≠ [] ∧ f ∈ q.calls ++ B := by
    rintro R O q l ⟨M', K', hk, hb, -⟩
    constructor
    · intro e; rw [e] at hk
      obtain ⟨-, rfl⟩ := List.append_eq_nil_iff.1 hk.symm; cases hb
    · unfold Ctl.calls
      rw [hk, framesOf_append, List.map_append, List.append_assoc, hKq hb]; simp
  have hfc : f ∈ σ.st.S.stk c := by
    rw [hstk]
    cases hpos with
    | start _ h => unfold Ctl.calls; rw [hKs h]; exact .head _
    | inside h => exact (rest h).2
    | asking _ h | passed _ h => unfold Ctl.calls; rw [hKq h]; exact .head _
  by_cases hac : a.ctx = c
  · subst hac
    -- the region stays open
    have hreg : (∀ k, q.kont = .scope (G.act i) :: k → k.map Kont.bare = K.map Kont.bare → q.cur ≠ .run .skip ∧ ∀ w, q.cur ≠ .leave w) →
        ∀ q', σ'.Q a.ctx = some q' → q'.Holds (G.act i) K := fun hne q' hq' => by
      rcases step_move (Ext.empty_lawful m) hi.live h hq hu.begun with ⟨h₁, -⟩ | ⟨-, q₁, hm, h₁⟩
      · exact absurd rfl h₁
      · rw [h₁ _ hq']
        rcases holds_step rfl hhold hm with h₂ | ⟨⟨k, h₂, h₃⟩, h₄⟩
        · exact h₂
        · obtain ⟨g₁, g₂⟩ := hne k h₂ h₃
          rcases h₄ with h₄ | ⟨w, h₄⟩
          · exact absurd h₄ g₁
          · exact absurd h₄ (g₂ w)
    have deep : ∀ {κ : Kont Θ Empty} {N' : List (Kont Θ Empty)}, q.kont.map Kont.bare = (N' ++ κ :: .scope (G.act i) :: K).map Kont.bare →
        ∀ k, q.kont = .scope (G.act i) :: k → k.map Kont.bare = K.map Kont.bare → q.cur ≠ .run .skip ∧ ∀ w, q.cur ≠ .leave w := fun h₁ k h₂ h₃ => by
      have h₄ := bare_length h₁; have h₅ := bare_length h₃
      rw [h₂] at h₄; simp only [List.length_cons, List.length_append] at h₄; omega
    -- a local step at the level of the protocol itself
    have move : ∀ {q' : Ctl Θ Empty}, tauStep q = some q' → request P q = none → q'.calls = q.calls → q'.phase = q.phase →
        (∀ k, q.kont = .scope (G.act i) :: k → k.map Kont.bare = K.map Kont.bare → q.cur ≠ .run .skip ∧ ∀ w, q.cur ≠ .leave w) →
        ∀ {done' l'}, G.stages = done' ++ l' → (done' = done ∨ ∃ t, done' = done ++ [t] ∧ t.reserves = none) →
        EarlyPos (shownBut σ.st.S au) (G.own v) G.rest (.scope (G.act i) :: K) l' q' →
        ∃ done' l' au' v', EarlyInv G a.ctx i K f B N M done' l' au' v' σ' ∧ au'.map (·.2) = dueAfter G.names (framesOf K).length a.ctx (au.map (·.2)) (σ, a) ∧ Links G a.ctx i K done l au v σ a done' l' au' v' := by
      intro q' ht hr hcl hph hne done' l' hst hd hp
      obtain ⟨q'', ht', hq', hst'⟩ := step_local h hq hu hr
      cases Option.some.inj (ht.symm.trans ht')
      have hnr : a.req? = none := by
        cases h with
        | tau | complete => rfl
        | failed => exact (by assumption : Empty).elim
        | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr₀; cases hr₀
      refine ⟨done', l', au, v, ⟨hst, hl', hk', hb', hi.top, hgrown, ⟨q', hq', hph ▸ hu, by rw [hst', hcl]; exact hstk, hreg hne q' hq', hst' ▸ hp⟩, hoth, ?_, hi.distinct, hi.fresh, ?_⟩,
        (due_other (.inr hnr)).symm, fun _ _ => rfl, .inl ⟨rfl, hd.elim (fun e => ⟨[], by rw [e, List.append_nil]⟩) fun ⟨t, e, _⟩ => ⟨[t], e⟩⟩⟩
      · rcases hd with rfl | ⟨t, rfl, ht⟩
        · exact hi.names
        · rw [List.filterMap_append, ← hi.names]; simp [ht]
      · rw [hst']; exact hi.taken
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    cases hpos with
    | @start l _ hcur hkt he hp =>
      simp only at hcur hkt he hp hu; subst hcur
      cases l with
      | nil => exact .inr (.inl ⟨rfl, rfl, _, hq, rfl, hkt⟩)
      | cons t l =>
        have ht : tauStep (⟨ph, env, pay, .run (staging (t :: l) G.rest), k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .run t.plan, .seq (staging l G.rest) :: k, n⟩ := by
          cases ph <;> first | exact hu.elim | rfl
        have hr : request P (⟨ph, env, pay, .run (staging (t :: l) G.rest), k, n⟩ : Ctl Θ Empty) = none := by
          cases ph <;> first | exact hu.elim | rfl
        have hkt' : (Kont.seq (staging l G.rest) :: k).map Kont.bare = (Kont.seq (staging l G.rest) :: .scope (G.act i) :: K).map Kont.bare := by
          rw [List.map_cons, List.map_cons, hkt]
        have hne : ∀ k', k = .scope (G.act i) :: k' → k'.map Kont.bare = K.map Kont.bare →
            (Cur.run (staging (t :: l) G.rest) : Cur Θ Empty) ≠ .run .skip ∧ ∀ w, (Cur.run (staging (t :: l) G.rest) : Cur Θ Empty) ≠ .leave w := fun _ _ _ => ⟨nofun, nofun⟩
        have hmem : t ∈ G.stages := by rw [hi.stages]; simp
        cases t with
        | eval w =>
          refine .inl (move ht hr rfl rfl hne hi.stages (.inl rfl) (.inside ⟨[], _, rfl, hkt', he, hp, ?_, trivial⟩ (ways_start rfl hkt')))
          exact Plan.Inside.owned ((hn _ hmem).mono hold) fun x hx => hG.evals w hmem x hx
        | ask hd x => exact .inl (move ht hr rfl rfl hne hi.stages (.inl rfl) (.asking rfl hkt' he hp))
        | boundary => rcases hG.shape _ hmem with ⟨_, h⟩ | ⟨_, _, h | h, -⟩ <;> cases h
    | @passed l _ hcur hkt he hp =>
      simp only at hcur hkt he hp hu; subst hcur
      have hne := deep (N' := []) hkt
      cases k with
      | nil => cases hkt
      | cons κ k =>
        simp only [List.map_cons, List.cons.injEq] at hkt
        obtain ⟨hκ, hkt⟩ := hkt
        cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq] at hκ
        subst hκ
        refine .inl (move (q' := ⟨ph, env, pay, .run (staging l G.rest), k, n⟩) ?_ ?_ rfl rfl hne hi.stages (.inl rfl) (.start rfl (by simpa using hkt) he hp))
        · cases ph <;> first | exact hu.elim | rfl
        · cases ph <;> first | exact hu.elim | rfl
    | @inside w l _ hin hways =>
      obtain ⟨hq', heff⟩ := step_effect h hq
      have hkne := (rest hin).1
      obtain ⟨q', hq'⟩ := hq' fun _ => hkne
      have hph := phase_next hi.live h hq hu hkne hq'
      have hdeep : ∀ k', k = .scope (G.act i) :: k' → k'.map Kont.bare = K.map Kont.bare → cur ≠ .run .skip ∧ ∀ w, cur ≠ .leave w := by
        obtain ⟨M', K', hk, hb, -⟩ := id hin
        refine deep (N' := M') (κ := .seq (staging l G.rest)) ?_
        show k.map Kont.bare = _
        rw [show k = M' ++ K' from hk, List.map_append, hb, List.map_append]
      rcases ctl_step hP h hA (fun _ h => h.elim) hq hq' hu.begun hu (fun _ => open_but hun) hin with ⟨-, hin'⟩ | ⟨-, hkt, hcur⟩
      · have hstk' : σ'.st.S.stk a.ctx = q'.calls ++ B := by
          rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' (hph ▸ hu) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨f₀, h₁, h₂⟩
          · rw [h₁, h₂]; exact hstk
          · rw [h₁, h₂, hstk]; rfl
          · rw [h₂, hstk, h₁]; rfl
        have hf : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by rw [hstk']; exact (rest hin').2)
        -- the request of the evaluation designates no reservation
        have hdes : ∀ d, request P (⟨ph, env, pay, cur, k, n⟩ : Ctl Θ Empty) = some (.core d) → ∀ e ∈ au, ¬ d.Designates e.2 := fun d hr e he' => by
          rcases hin.request hu hr with ⟨d', hd, h | ⟨_, _, _, -, -, h, -⟩ | h⟩ | ⟨hx, I, k', hk'', -⟩ | ⟨t, ht, -⟩
          · cases hd; exact h.not_designates (hhid e he')
          · exact h.elim
          · exact (h.none fun _ h => h).elim
          · have := hx.2.1; rw [hk''] at this; cases this
          · exact absurd ht.2.2.2 hkne
        have hways' : q'.WaysIn (· ∈ w.eval.ways) (.seq (staging l G.rest) :: .scope (G.act i) :: K) := by
          rcases step_move (Ext.empty_lawful m) hi.live h hq hu.begun with ⟨h₁, -⟩ | ⟨-, q₁, hm, h₁⟩
          · exact absurd rfl h₁
          · rw [h₁ _ hq']
            rcases ways_step hways hm with h₂ | ⟨h₂, h₃⟩
            · exact h₂
            · -- the evaluation is over, but the control is still in it
              exfalso
              obtain ⟨M', K', hk, hb, -⟩ := hin'
              have h₄ := bare_length h₂; have h₅ := bare_length hb
              rw [h₁ _ hq'] at hk
              have h₆ := congrArg List.length hk
              rw [List.length_append] at h₆
              generalize eventOf _ σ.st.S a = ev at hm
              rcases h₃ with h₃ | ⟨wy, h₃, -⟩ <;> simp only at h₃ h₂ h₄ <;> subst h₃
              all_goals
                cases k with
                | nil => cases h₂
                | cons κ k =>
                  simp only [List.map_cons, List.cons.injEq] at h₂
                  cases κ <;> simp only [Kont.bare, reduceCtorEq, false_and] at h₂
                  cases hm <;> simp only [List.length_cons] at h₄ h₅ h₆ <;> first | omega | exact hu.elim
        refine .inl ⟨done, _, au, v, ⟨hi.stages, hl', hk', hb', hi.top, hgrown, ⟨q', hq', hph ▸ hu, hstk', hreg hdeep q' hq', .inside hin' hways'⟩, hoth, hi.names, hi.distinct, hi.fresh, ?_⟩,
          (due_inside (K := .seq (staging l G.rest) :: .scope (G.act i) :: K) hq hin fun d r o ls k' e _ e₀ he₀ => ?_).symm, fun _ _ => rfl, .inl ⟨rfl, [], (List.append_nil _).symm⟩⟩
        · rcases heff with e | ⟨d, o, hr, hsucc⟩
          · rw [e]; exact hi.taken
          · intro e he'
            obtain ⟨g₁, p, g₂, g₃⟩ := hi.taken e he'
            exact ⟨g₁, p, g₂, outstanding_step hi.kernel hsucc g₃ (fun h => hdes d hr e he' h.designates) hf⟩
        · subst e
          cases h with
          | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); exact hdes r hr₀ e₀ he₀
      · -- the evaluation is over
        obtain ⟨M', K', hk, hb, he, hp, -⟩ := hin
        have hM : M' = [] := by
          simp only at hk; rw [hk] at hkt
          have h₁ := congrArg List.length hkt; have h₂ := congrArg List.length hb
          simp only [List.length_map, List.length_append] at h₁ h₂
          exact List.eq_nil_of_length_eq_zero (by omega)
        subst hM
        simp only [List.nil_append] at hk; subst hk
        cases k with
        | nil => cases hkt
        | cons κ k =>
          simp only [List.map_cons, List.cons.injEq] at hkt
          obtain ⟨hκ, hkt⟩ := hkt
          cases κ <;> simp only [Kont.bare, reduceCtorEq, Kont.seq.injEq] at hκ
          subst hκ
          rcases hcur with hcur | ⟨wy, hcur⟩ <;> simp only at hcur <;> subst hcur
          · refine .inl (move (q' := ⟨ph, env, pay, .run (staging l G.rest), k, n⟩) ?_ ?_ rfl rfl hdeep
              (by rw [hi.stages]; simp) (.inr ⟨.eval w, rfl, rfl⟩) (.start rfl (by simpa using hkt) he hp))
            · cases ph <;> first | exact hu.elim | rfl
            · cases ph <;> first | exact hu.elim | rfl
          · -- a transfer leaves the protocol
            have hr : request P (⟨ph, env, pay, .leave wy, .seq (staging l G.rest) :: k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
            obtain ⟨q'', ht, hq'', hst'⟩ := step_local h hq hu hr
            have : tauStep (⟨ph, env, pay, .leave wy, .seq (staging l G.rest) :: k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .leave wy, k, n⟩ := by
              cases ph <;> first | exact hu.elim | rfl
            rw [this] at ht; cases ht
            have hy : wy ∈ w.eval.ways := by
              obtain ⟨M', h₁, h₂, -⟩ := hways
              have : M' = [] := by
                have h₃ := congrArg List.length h₁
                have h₄ := congrArg List.length hkt
                simp only [List.length_map, List.length_append, List.length_cons] at h₃ h₄
                exact List.eq_nil_of_length_eq_zero (by omega)
              subst this; exact h₂
            obtain ⟨N', k', hk₁, hk₂⟩ := hreg hdeep _ hq''
            have hN : N' = [] := by
              have h₁ := bare_length hk₂
              have h₂ := congrArg List.length hkt
              have h₃ := congrArg List.length hk₁
              simp only [List.length_map, List.length_append, List.length_cons] at h₂ h₃
              exact List.eq_nil_of_length_eq_zero (by omega)
            subst hN
            have hnr : a.req? = none := by
              cases h with
              | tau | complete => rfl
              | failed => exact (by assumption : Empty).elim
              | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr₀; cases hr₀
            refine .inr (.inr ⟨rfl, hnr, w, l, wy, rfl, hy, hl', hk', hi.top, ⟨_, hq'', hu, by rw [hst']; exact hstk, he.2, .inl ⟨rfl, k', hk₁, hk₂, ?_⟩⟩, hoth, fun e he => List.mem_reverse.1 he, ?_,
              fun e he => Nat.lt_of_lt_of_le (hA _ (List.mem_map_of_mem he)) hc.auths, by rw [hst']; exact hun, fun e he => ?_⟩)
            · rw [hG.agenda hi.stages hy, ← hi.names, ← List.map_reverse, List.map_map]; rfl
            · rw [List.map_reverse]; exact List.pairwise_reverse.2 (hi.distinct.imp Ne.symm)
            · rw [hst']; exact hi.taken e (List.mem_reverse.1 he)
    | @asking hd x l _ hcur hkt he hp =>
      have hne := deep (N' := []) hkt
      simp only at hcur hkt he hp hu; subst hcur
      have ht : tauStep (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty) = none := by
        cases ph <;> first | exact hu.elim | rfl
      have hreq : request P (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty) = hd.request env := by
        cases ph <;> first | exact hu.elim | rfl
      obtain ⟨d, o, ls, fr, ha, hr, hsucc, hq'⟩ := step_performs h hq hu ht
      rw [hreq] at hr
      have hmem : (.ask hd x : SiteStage Θ Empty) ∈ G.stages := by rw [hi.stages]; simp
      have hstg : G.stages = (done ++ [.ask hd x]) ++ l := by rw [hi.stages]; simp
      obtain ⟨op, y, hform, hy, hav⟩ : ∃ o y, ((.ask hd x : SiteStage Θ Empty) = .ask (.derive o .observe) (some y) ∨ (.ask hd x : SiteStage Θ Empty) = .ask (.readV o) (some y)) ∧
          y ∈ G.names ∧ ∀ z ∈ G.names, o.Avoids z := by
        rcases hG.shape _ hmem with ⟨_, h⟩ | h
        · cases h
        · exact h
      -- the name is that of no earlier stage
      have hynew : ∀ e ∈ au, e.1 ≠ y := fun e he' hey => by
        have h₁ := hG.once
        rw [hstg, List.filterMap_append, List.filterMap_append, List.append_assoc] at h₁
        have h₂ : e.1 ∈ done.filterMap SiteStage.reserves := hi.names ▸ List.mem_map_of_mem he'
        have h₃ : e.1 ∈ done.filterMap SiteStage.makes := by
          obtain ⟨t, ht, h₄⟩ := List.mem_filterMap.1 h₂
          refine List.mem_filterMap.2 ⟨t, ht, ?_⟩
          unfold SiteStage.reserves at h₄; split at h₄
          · exact h₄
          · cases h₄
        refine (List.nodup_append.1 h₁).2.2 _ h₃ y ?_ hey
        rcases hform with h | h <;> cases h <;> simp [SiteStage.makes]
      have hin : hd.Inside (shownBut σ.st.S au) (G.own v) := by
        have h₁ : hd.Inside (upTo N M) .none := Head.Owned.plain (hn _ hmem).1
        have h₂ := h₁.mono hold
        refine ⟨fun o' ho' => (h₂.opds o' ho').owned fun z hz => ?_, h₂.lits, h₂.honest⟩
        rcases hform with h | h <;> cases h <;> rw [List.mem_singleton.1 ho'] <;> exact hav z hz
      obtain ⟨d', hd', hdin⟩ := hin.request he hr
      cases hd'
      have hdes : ∀ e ∈ au, ¬ d.Designates e.2 := fun e he' => hdin.not_designates (hhid e he')
      have hkne : k ≠ [] := fun e => by rw [e] at hkt; cases hkt
      have hres : ∀ v, resumeDone P (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty) .normal v = ⟨ph, bind env x v, pay, .run .skip, k, n⟩ := by
        intro v; cases ph <;> first | exact hu.elim | rfl
      have hstk' : ∀ q', σ'.Q a.ctx = some q' → q'.phase.User → q'.calls = (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty).calls →
          σ'.st.S.stk a.ctx = q'.calls ++ B := fun q' h₁ h₂ h₃ => by
        rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu h₁ h₂ with ⟨h₄, h₅⟩ | ⟨-, h₅⟩ | ⟨f₀, h₄, -⟩
        · rw [h₄, h₅]; exact hstk
        · rw [h₃] at h₅; exact absurd (congrArg List.length h₅) (by simp)
        · rw [h₃] at h₄; exact absurd (congrArg List.length h₄) (by simp)
      have hdepth : (⟨ph, env, pay, .run (.op hd x .skip .skip), k, n⟩ : Ctl Θ Empty).depth = (framesOf K).length := by
        have h₁ := congrArg List.length (calls_bare hkt)
        rw [List.length_map, List.length_map] at h₁; exact h₁
      -- the frame of the activation is the current one
      have htop : (σ.st.S.view a.ctx).top = f := by
        refine SC.view_top (rest := B') ?_
        rw [hstk]; unfold Ctl.calls; exact hKq hkt
      have hnorm : (result σ.st.S d o).1 = .normal := by
        rcases hform with h | h <;> cases h <;> obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 hr <;> cases h
        · rfl
        · show (result σ.st.S (.readV _ _ : Demand Θ) o).1 = _; cases o <;> rfl
      generalize hrv : (result σ.st.S d o).2 = rv at hq'
      rw [hnorm, hres] at hq'
      replace hq' := hq' nofun
      have hstk'' := hstk' _ hq' hu rfl
      have hf : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by rw [hstk'']; show f ∈ (framesOf k).map (·.frame) ++ B; rw [hKq hkt]; exact .head _)
      have hbo : ∀ z, z ≠ y → x = some y → bind env x rv z = env z := fun z hz hx => by subst hx; cases rv <;> simp [bind, hz]
      have keep : ∀ {p : Nat} {e : Nat × Nat}, e ∈ au → v e.1 = some (.desig e.2 p) → x = some y → bind env x rv e.1 = some (.desig e.2 p) := fun he' hv hx => by
        rw [hbo _ (hynew _ he') hx]; exact (he.2 _ (hi.taken _ he').1).trans hv
      rcases hform with hform | hform
      · -- an acquisition
        cases hform
        obtain ⟨⟨a₀, p⟩, hv, hd⟩ := Option.map_eq_some_iff.1 hr
        cases hd
        have hap : (shownBut σ.st.S au).auth a₀ ∧ (shownBut σ.st.S au).place p := hdin
        have hr₀ : rv = some (.desig σ.st.S.A.length p) := hrv ▸ rfl
        have hle' : (shownBut σ.st.S au).Le (shownBut σ'.st.S (au ++ [(y, σ.st.S.A.length)])) :=
          ⟨fun b hb => ⟨Nat.lt_of_lt_of_le hb.1 hc.auths, fun hm => by
            rw [List.map_append] at hm
            rcases List.mem_append.1 hm with hm | hm
            · exact hb.2 hm
            · rw [List.mem_singleton.1 hm] at hb; exact Nat.lt_irrefl _ hb.1⟩, fun b hb => ⟨Nat.lt_of_lt_of_le hb.1 hc.places, id⟩⟩
        refine .inl ⟨done ++ [.ask (.derive op .observe) (some y)], l, au ++ [(y, σ.st.S.A.length)], bind env (some y) rv,
          ⟨hstg, hl', hk', hb', hi.top, hgrown, ⟨_, hq', hu, hstk'', hreg hne _ hq', .passed rfl hkt ⟨fun z hz w hw => ?_, fun _ _ => rfl⟩ (hp.mono hle')⟩, fun d hd q hq => ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
        · have hzy : z ≠ y := fun e => hz (e ▸ hy)
          simp only at hw; rw [hbo z hzy rfl] at hw
          exact (he.1 z hz w hw).mono hle'
        · rw [others_same h (fun hl => by rw [ha] at hl; exact hl) d hd] at hq
          exact (hi.others d hd q hq).imp_right fun h hu => (h hu).mono hle'
        · rw [List.map_append, List.filterMap_append, hi.names]; rfl
        · rw [List.map_append]
          exact List.nodup_append.2 ⟨hi.distinct, by simp, fun b hb b' hb' e => by
            rw [List.mem_singleton.1 hb'] at e; have e : b = σ.st.S.A.length := e; exact Nat.lt_irrefl _ (e ▸ hA b hb)⟩
        · intro e he'
          rcases List.mem_append.1 he' with he' | he'
          · exact hi.fresh e he'
          · rw [List.mem_singleton.1 he']; exact hi.grown.1
        · intro e he'
          rcases List.mem_append.1 he' with he' | he'
          · obtain ⟨g₁, p', g₂, g₃⟩ := hi.taken e he'
            exact ⟨g₁, p', keep he' g₂ rfl, outstanding_step hi.kernel hsucc g₃ (fun h => hdes e he' h.designates) hf⟩
          · rw [List.mem_singleton.1 he']
            exact ⟨hy, p, by rw [hr₀]; simp [bind], htop ▸ outstanding_fresh hk' hi.bound hap.2.1 hsucc hi.kernel⟩
        · rw [List.map_append]
          unfold dueAfter
          rw [ha]
          congr 1
          · exact (List.filter_eq_self.2 fun b hb => by
              obtain ⟨e, he', rfl⟩ := List.mem_map.1 hb
              exact decide_eq_true fun hm => hdes e he' (disposes_designates hm).2).symm
          · have : acquires G.names (framesOf K).length a.ctx (σ, (.op a.ctx (.core (.derive a₀ p .observe)) o ls fr : Act Θ Empty)) = some σ.st.S.A.length := by
              simp only [acquires, ite_true, hq, Option.bind_some]
              exact ite_eq_left ⟨hdepth, hy⟩
            exact (congrArg Option.toList this).symm
        · have hv' : op.eval env = some (.desig a₀ p) := by
            cases he₀ : op.eval env with
            | none => rw [he₀] at hv; cases hv
            | some u => rw [he₀] at hv; cases u <;> cases hv; rfl
          exact ⟨fun e he' => (hbo _ (hynew _ he') rfl).trans (he.2 _ (hi.taken _ he').1), .inr ⟨op, y, a₀, p, o, ls, fr, _, rfl, rfl, rfl, ha, hq, rfl, hkt, hv', by rw [hr₀]; simp [bind]⟩⟩
      · -- a read
        cases hform
        obtain ⟨⟨a₀, p⟩, hv, hd⟩ := Option.map_eq_some_iff.1 hr
        cases hd
        refine .inl ⟨done ++ [.ask (.readV op) (some y)], l, au, bind env (some y) rv,
          ⟨hstg, hl', hk', hb', hi.top, hgrown, ⟨_, hq', hu, hstk'', hreg hne _ hq', .passed rfl hkt ⟨fun z hz w hw => ?_, fun _ _ => rfl⟩ (hp.mono hle)⟩, hoth, ?_, hi.distinct, hi.fresh, ?_⟩, ?_, ?_⟩
        · have hzy : z ≠ y := fun e => hz (e ▸ hy)
          simp only at hw; rw [hbo z hzy rfl] at hw
          exact (he.1 z hz w hw).mono hle
        · rw [List.filterMap_append, ← hi.names]; simp [SiteStage.reserves]
        · intro e he'
          obtain ⟨g₁, p', g₂, g₃⟩ := hi.taken e he'
          exact ⟨g₁, p', keep he' g₂ rfl, outstanding_step hi.kernel hsucc g₃ (fun h => hdes e he' h.designates) hf⟩
        · refine (dueAfter_none (fun b hb hm => ?_) ?_).symm
          · obtain ⟨e, he', rfl⟩ := List.mem_map.1 hb
            rw [ha] at hm; exact hdes e he' (disposes_designates hm).2
          · rw [ha]; rfl
        · exact ⟨fun e he' => (hbo _ (hynew _ he') rfl).trans (he.2 _ (hi.taken _ he').1), .inl ⟨rfl, _, rfl⟩⟩
  · -- another context
    have hq' : σ'.Q c = some q := others_kept hi.live h (Ne.symm hac) hq
    have hstk' : σ'.st.S.stk c = σ.st.S.stk c := by
      rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
      · exact h
      · exact absurd (congrArg List.length h) (by simp)
      · exact absurd (congrArg List.length h) (by simp)
    refine .inl ⟨done, l, au, v, ⟨hi.stages, hl', hk', hb', hi.top, hgrown, ⟨q, hq', hu, hstk'.trans hstk, hhold, hpos.mono hle⟩, hoth, hi.names, hi.distinct, hi.fresh, ?_⟩, (due_other (.inl hac)).symm, fun _ _ => rfl, .inl ⟨rfl, [], (List.append_nil _).symm⟩⟩
    exact taken_others hac h hi.others hi.kernel (SC.mem_frames_of (hstk' ▸ hfc)) hi.taken

/-! ## The withdrawal (B4.4.3; B5.5.3) -/

/-- The same without what the transition has acquired. -/
theorem early_step (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hG : G.Formed) (hn : G.Names (upTo N M)) {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env}
    {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hi : EarlyInv G c i K f B N M done l au v σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (∃ done' l' au' v', EarlyInv G c i K f B N M done' l' au' v' σ' ∧ au'.map (·.2) = dueAfter G.names (framesOf K).length c (au.map (·.2)) (σ, a)) ∨
      (a.ctx = c ∧ l = [] ∧ ∃ q, σ.Q c = some q ∧ q.cur = .run G.rest ∧ q.kont.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare) ∨
      a.ctx = c ∧ a.req? = none ∧ ∃ w l' y, l = .eval w :: l' ∧ y ∈ w.eval.ways ∧ LeavingInv G c i K f B y au.reverse au v σ' :=
  (early_step_links hP hdd hG hn hi h).imp_left fun ⟨done', l', au', v', h₁, h₂, _⟩ => ⟨done', l', au', v', h₁, h₂⟩

/-- The O3 that a transition of the context `c` performs, by the identity that it ends. -/
def withdraws (c : Nat) (x : Config (Ctl Θ X) × Act Θ X) : Option Nat := match x.2 with
  | .op d (.core (.release a)) _ _ _ => if d = c then some a else none
  | _ => none

/-- **One transition of any context, during the withdrawal** (B4.4.3; B5.5.3): the reservations still due stay so; the only operation of this activation is the O3 of the first of them; and the transfer
goes on once none is left. -/
theorem leaving_step (hP : P.Local) (hdd : DDSound Θ.ks.toK) {y : Way} {rest au : List (Nat × Nat)} {v : Env} {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty}
    (hi : LeavingInv G c i K f B y rest au v σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) :
    (LeavingInv G c i K f B y rest au v σ' ∧ (a.ctx ≠ c ∨ a.req? = none)) ∨
      (∃ e rest' o ls n, rest = e :: rest' ∧ a = .op c (.core (.release e.2)) o ls n ∧ LeavingInv G c i K f B y rest' au v σ') ∨
      (a.ctx = c ∧ a.req? = none ∧ rest = [] ∧ σ'.st = σ.st ∧ ∃ q, σ'.Q c = some q ∧ q.phase.User ∧ q.cur = .leave y ∧ q.kont.map Kont.bare = K.map Kont.bare) := by
  have hc : Counted σ.st.S σ'.st.S := (run_counted (Ext.empty_lawful m) (.cons h (.nil _))).1
  have hk' : KInvCA σ'.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons h (.nil _)) hi.kernel
  have hl' := controlLive_step (Ext.empty_lawful m) hi.live h
  have hoth := others_step hP h (fun b hb => by obtain ⟨e, he, rfl⟩ := List.mem_map.1 hb; exact hi.bounded e he) (fun _ h => h.elim) (fun _ => open_but hi.unstored) hi.others fun hl hac => by
    obtain ⟨q, hq, -, -, -, hpos⟩ := hi.pos
    obtain ⟨-, cl, x, hcur⟩ := launches_at h hl (hac ▸ hq)
    rcases hpos with ⟨hc, -⟩ | ⟨hc, -⟩ <;> (rw [hcur] at hc; cases hc)
  have hbd : ∀ e ∈ au, e.2 < σ'.st.S.A.length := fun e he => Nat.lt_of_lt_of_le (hi.bounded e he) hc.auths
  obtain ⟨q, hq, hu, hstk, henv, hpos⟩ := hi.pos
  obtain ⟨B', hB⟩ := hi.top
  have hfc : f ∈ q.calls ++ B := by
    rcases hpos with ⟨-, k, hk, hb, -⟩ | ⟨-, hb⟩
    · unfold Ctl.calls; rw [hk]; show f ∈ (framesOf k).map (·.frame) ++ B; rw [calls_bare hb, hB]; exact .head _
    · unfold Ctl.calls; rw [calls_bare hb, hB]; exact .head _
  by_cases hac : a.ctx = c
  · subst hac
    obtain ⟨ph, env, pay, cur, k, n⟩ := q
    have silent : request P (⟨ph, env, pay, cur, k, n⟩ : Ctl Θ Empty) = none → a.req? = none := fun hr => by
      cases h with
      | tau | complete => rfl
      | failed => exact (by assumption : Empty).elim
      | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq); rw [hr] at hr₀; cases hr₀
    rcases hpos with ⟨hcur, k', hk, hb, hag⟩ | ⟨hcur, hb⟩
    · -- the region starts to close
      simp only at hcur hk hu; subst hcur; subst hk
      have hr : request P (⟨ph, env, pay, .leave y, .scope (G.act i) :: k', n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
      obtain ⟨q', ht, hq', hst⟩ := step_local h hq hu hr
      have : tauStep (⟨ph, env, pay, .leave y, .scope (G.act i) :: k', n⟩ : Ctl Θ Empty) =
          some ⟨ph, env, pay, .close (some y) (G.act i) ((G.act i : Activation Θ Empty).agenda (some y)), k', n⟩ := by cases ph <;> first | exact hu.elim | rfl
      rw [this] at ht; cases ht
      rw [hag] at hq'
      exact .inl ⟨⟨hl', hk', ⟨B', hB⟩, ⟨_, hq', hu, by rw [hst]; exact hstk, henv, .inr ⟨rfl, hb⟩⟩, hoth, hi.sub, hi.distinct, hbd, by rw [hst]; exact hi.unstored, by rw [hst]; exact hi.taken⟩, .inr (silent hr)⟩
    · simp only at hcur hb hu; subst hcur
      cases rest with
      | nil =>
        -- nothing remains to do
        have hr : request P (⟨ph, env, pay, .close (some y) (G.act i) [], k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
        obtain ⟨q', ht, hq', hst⟩ := step_local h hq hu hr
        have : tauStep (⟨ph, env, pay, .close (some y) (G.act i) [], k, n⟩ : Ctl Θ Empty) = some ⟨ph, unbind env [], pay, .leave y, k, n⟩ := by cases ph <;> first | exact hu.elim | rfl
        cases Option.some.inj (this.symm.trans ht)
        exact .inr (.inr ⟨rfl, silent hr, rfl, hst, _, hq', hu, rfl, hb⟩)
      | cons e rest =>
        obtain ⟨g₁, p, g₂, g₃⟩ := hi.taken e (.head _)
        have ht : tauStep (⟨ph, env, pay, .close (some y) (G.act i) ((e :: rest).map fun e => .fin (.release (.var e.1))), k, n⟩ : Ctl Θ Empty) = none := by
          cases ph <;> first | exact hu.elim | rfl
        have he : env e.1 = some (.desig e.2 p) := (henv _ g₁).trans g₂
        have hreq : request P (⟨ph, env, pay, .close (some y) (G.act i) ((e :: rest).map fun e => .fin (.release (.var e.1))), k, n⟩ : Ctl Θ Empty) = some (.core (.release e.2)) := by
          have : (EndOp.release (.var e.1)).request (Θ := Θ) env = some (.release e.2) := by simp [EndOp.request, Opd.eval, he, LVal.desig?]
          cases ph <;> first | exact hu.elim | exact congrArg (Option.map Req.core) this
        obtain ⟨d, o, ls, fr, ha, hr, hsucc, hq'⟩ := step_performs h hq hu ht
        rw [hreq] at hr; cases hr
        rw [show result σ.st.S (.release e.2 : Demand Θ) o = (.normal, none) by cases o <;> rfl] at hq'
        have hres : resumeDone P (⟨ph, env, pay, .close (some y) (G.act i) ((e :: rest).map fun e => .fin (.release (.var e.1))), k, n⟩ : Ctl Θ Empty) .normal none =
            ⟨ph, env, pay, .close (some y) (G.act i) (rest.map fun e => .fin (.release (.var e.1))), k, n⟩ := by cases ph <;> first | exact hu.elim | rfl
        rw [hres] at hq'
        replace hq' := hq' nofun
        have hstk' : σ'.st.S.stk a.ctx = σ.st.S.stk a.ctx := by
          rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
          · exact h
          · exact absurd (congrArg List.length h) (by simp [Ctl.calls])
          · exact absurd (congrArg List.length h) (by simp [Ctl.calls])
        have hf : f ∈ σ'.st.S.frames := SC.mem_frames_of (c := a.ctx) (by rw [hstk', hstk]; exact hfc)
        refine .inr (.inl ⟨e, rest, o, ls, fr, rfl, ha, hl', hk', ⟨B', hB⟩, ⟨_, hq', hu, hstk'.trans hstk, henv, .inr ⟨rfl, hb⟩⟩, hoth, fun e he => hi.sub e (.tail _ he),
          (List.nodup_cons.1 hi.distinct).2, hbd, fun e he => unstored_step hsucc (hi.bounded e he) (hi.unstored e he) nofun, fun e' he' => ?_⟩)
        obtain ⟨g₄, p', g₅, g₆⟩ := hi.taken e' (.tail _ he')
        exact ⟨g₄, p', g₅, outstanding_step hi.kernel hsucc g₆ (fun h => (List.nodup_cons.1 hi.distinct).1 (by
          have h : e.2 = e'.2 := h
          show e.2 ∈ _; rw [h]; exact List.mem_map_of_mem he')) hf⟩
  · -- another context
    have hq' : σ'.Q c = some q := others_kept hi.live h (Ne.symm hac) hq
    have hstk' : σ'.st.S.stk c = σ.st.S.stk c := by
      rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hi.live hi.kernel h hq hu hq' hu with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
      · exact h
      · exact absurd (congrArg List.length h) (by simp)
      · exact absurd (congrArg List.length h) (by simp)
    exact .inl ⟨⟨hl', hk', ⟨B', hB⟩, ⟨q, hq', hu, hstk'.trans hstk, henv, hpos⟩, hoth, hi.sub, hi.distinct, hbd, unstored_others hac h hi.others hi.bounded hi.unstored,
      taken_others hac h hi.others hi.kernel (SC.mem_frames_of (c := c) (by rw [hstk', hstk]; exact hfc)) hi.taken hi.sub⟩, .inl hac⟩

/-- **The withdrawal of the first reservation that is due is legal** (B5.5.3–4; S1 §62.1–5), in the state where it is requested and whatever remains after it: the request of the control is this O3, and nothing
is assumed of the ones that follow. The frame that has taken the reservation is the current one, after the exits of the nested calls included. -/
theorem leaving_legal (hE : ReservationsEnd Θ) {y : Way} {e : Nat × Nat} {rest au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)} (hL : σ.st.L = ⟨[], []⟩)
    (hi : LeavingInv G c i K f B y (e :: rest) au v σ) : ∃ q, σ.Q c = some q ∧ (σ.st.S.view c).top = f ∧ Legal c (.release e.2 : Demand Θ) σ.st ∧
      ((q.cur = .leave y ∧ request P q = none) ∨ request P q = some (.core (.release e.2))) := by
  obtain ⟨q, hq, hu, hstk, henv, hpos⟩ := hi.pos
  obtain ⟨B', hB⟩ := hi.top
  obtain ⟨g₁, p, g₂, g₃⟩ := hi.taken e (.head _)
  have htop : (σ.st.S.view c).top = f := by
    refine SC.view_top (rest := B') ?_
    rw [hstk]
    rcases hpos with ⟨-, k, hk, hb, -⟩ | ⟨-, hb⟩
    · unfold Ctl.calls; rw [hk]; show (framesOf k).map (·.frame) ++ B = _; rw [calls_bare hb, hB]
    · unfold Ctl.calls; rw [calls_bare hb, hB]
  refine ⟨q, hq, htop, outstanding_legal hE hL g₃ htop, ?_⟩
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  rcases hpos with ⟨hcur, k', hk, -, -⟩ | ⟨hcur, -⟩
  · simp only at hcur hk hu; subst hcur; subst hk
    exact .inl ⟨rfl, by cases ph <;> first | exact hu.elim | rfl⟩
  · simp only at hcur hu; subst hcur
    have he : env e.1 = some (.desig e.2 p) := (henv _ g₁).trans g₂
    have : (EndOp.release (.var e.1)).request (Θ := Θ) env = some (.release e.2) := by simp [EndOp.request, Opd.eval, he, LVal.desig?]
    exact .inr (by cases ph <;> first | exact hu.elim | exact congrArg (Option.map Req.core) this)

/-! ## Along an execution (B5.5.1–3) -/

theorem withdraws_other {σ : Config (Ctl Θ Empty)} {a : Act Θ Empty} (h : a.ctx ≠ c ∨ a.req? = none) : withdraws c (σ, a) = none := by
  unfold withdraws
  split
  · rename_i e; cases e; exact ite_eq_right (h.resolve_right nofun)
  · rfl

/-- Along an execution that starts at a withdrawal (B4.4.3; B5.5.3): what the context has performed of it is the beginning of the due list, the last acquired first, and what remains is still due; or the whole
list has been performed, once and alone, and the transfer has left the region. -/
theorem leaving_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) {y : Way} {s st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h st) :
    ∀ {σ : Config (Ctl Θ Empty)} {rest au : List (Nat × Nat)} {v : Env}, s = .running σ → LeavingInv G c i K f B y rest au v σ →
      (∃ out rest', rest = out ++ rest' ∧ h.filterMap (withdraws c) = out.map (·.2) ∧ h.foldl (dueAfter G.names (framesOf K).length c) (rest.map (·.2)).reverse = (rest'.map (·.2)).reverse ∧
          ∀ σ', st = .running σ' ∨ st = .stopped σ' → LeavingInv G c i K f B y rest' au v σ') ∨
        ∃ h₂ h₃ σ₂ q, h = h₂ ++ h₃ ∧ Run (Step P (Ext.empty Θ) m) s h₂ (.running σ₂) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₂) h₃ st ∧ h₂.filterMap (withdraws c) = rest.map (·.2) ∧
          h₂.foldl (dueAfter G.names (framesOf K).length c) (rest.map (·.2)).reverse = [] ∧ σ₂.Q c = some q ∧ q.phase.User ∧ q.cur = .leave y ∧ q.kont.map Kont.bare = K.map Kont.bare := by
  induction hr with
  | nil =>
    intro σ rest au v e hi
    subst e
    exact .inl ⟨[], rest, rfl, rfl, rfl, fun σ' h => by rcases h with h | h <;> cases h; exact hi⟩
  | @cons σ₀ a s₁ s₂ h hst hr ih =>
    intro σ rest au v e hi
    cases e
    cases s₁ with
    | stopped σ₁ =>
      have hs : σ₁ = σ₀ ∧ a.req? = none := by cases hst <;> exact ⟨rfl, rfl⟩
      obtain ⟨rfl, hn⟩ := hs
      cases hr
      refine .inl ⟨[], rest, rfl, ?_, ?_, fun σ' h => by rcases h with h | h <;> cases h; exact hi⟩
      · rw [List.filterMap_cons, withdraws_other (.inr hn)]; rfl
      · rw [List.foldl_cons, due_other (.inr hn)]; rfl
    | running σ₁ =>
      rcases leaving_step hP hdd hi hst with ⟨hi', hn⟩ | ⟨e, rest₁, o, ls, fr, rfl, ha, hi'⟩ | ⟨rfl, hn, rfl, -, q, hq, hu, hcur, hk⟩
      · rcases ih rfl hi' with ⟨out, rest', h₁, h₂, h₃, h₄⟩ | ⟨h₂, h₃, σ₂, q, rfl, g₁, g₂, g₃, g₄, g₅⟩
        · exact .inl ⟨out, rest', h₁, by rw [List.filterMap_cons, withdraws_other hn]; exact h₂, by rw [List.foldl_cons, due_other hn]; exact h₃, h₄⟩
        · exact .inr ⟨(σ₀, a) :: h₂, h₃, σ₂, q, rfl, .cons hst g₁, g₂, by rw [List.filterMap_cons, withdraws_other hn]; exact g₃, by rw [List.foldl_cons, due_other hn]; exact g₄, g₅⟩
      · have hw : withdraws c (σ₀, a) = some e.2 := by rw [ha]; exact ite_eq_left rfl
        have hd : dueAfter G.names (framesOf K).length c ((e :: rest₁).map (·.2)).reverse (σ₀, a) = (rest₁.map (·.2)).reverse := by
          have h₁ : disposes c (σ₀, a) = [e.2] := by rw [ha]; exact ite_eq_left rfl
          have h₂ : acquires G.names (framesOf K).length c (σ₀, a) = none := by rw [ha]; rfl
          unfold dueAfter
          rw [h₁, h₂, List.map_cons, List.reverse_cons, List.filter_append]
          have h₃ := (List.nodup_cons.1 hi.distinct).1
          have h₄ : (rest₁.map (·.2)).reverse.filter (fun b => decide (b ∉ [e.2])) = (rest₁.map (·.2)).reverse :=
            List.filter_eq_self.2 fun b hb => decide_eq_true fun hm => h₃ (by have h := List.mem_singleton.1 hm; subst h; exact List.mem_reverse.1 hb)
          rw [h₄]; simp
        rcases ih rfl hi' with ⟨out, rest', h₁, h₂, h₃, h₄⟩ | ⟨h₂, h₃, σ₂, q, rfl, g₁, g₂, g₃, g₄, g₅⟩
        · exact .inl ⟨e :: out, rest', by rw [h₁]; rfl, by rw [List.filterMap_cons, hw]; exact congrArg (e.2 :: ·) h₂, by rw [List.foldl_cons, hd]; exact h₃, h₄⟩
        · exact .inr ⟨(σ₀, a) :: h₂, h₃, σ₂, q, rfl, .cons hst g₁, g₂, by rw [List.filterMap_cons, hw]; exact congrArg (e.2 :: ·) g₃, by rw [List.foldl_cons, hd]; exact g₄, g₅⟩
      · exact .inr ⟨[(σ₀, a)], h, σ₁, q, rfl, .cons hst (.nil _), hr, by rw [List.filterMap_cons, withdraws_other (.inr hn)]; rfl, by rw [List.foldl_cons, due_other (.inr hn)]; rfl, hq, hu, hcur, hk⟩

/-- What an execution has done of an occurrence of a protocol since its start (B4.4.1–3; B5.5.1–3), read on its actual history `h`, for its state `st`. -/
inductive Traversed (P : Program Θ Empty) (m : Mach) (G : Guarded Θ Empty) (c i : Nat) (K : List (Kont Θ Empty)) (f : Nat) (B : List Nat) (N M : Nat) (s₀ : RunState (Ctl Θ Empty))
    (h : List (Config (Ctl Θ Empty) × Act Θ Empty)) (st : RunState (Ctl Θ Empty)) : Prop where
  /-- It is before its boundary: the identities that it holds are those that the history leaves due. -/
  | open : (∀ x ∈ h, ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1) →
      (∀ σ, st = .running σ ∨ st = .stopped σ → ∃ done l au v, EarlyInv G c i K f B N M done l au v σ ∧ reservedOf G.names (framesOf K).length c h = au.map (·.2)) → Traversed P m G c i K f B N M s₀ h st
  /-- It has reached its boundary, with all its reservations. -/
  | engaged {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₁ : Config (Ctl Θ Empty)} {au : List (Nat × Nat)} {v : Env} {q : Ctl Θ Empty} : h = h₁ ++ h₂ →
      (∀ x ∈ h₁, ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1) → Run (Step P (Ext.empty Θ) m) s₀ h₁ (.running σ₁) → Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st → EarlyInv G c i K f B N M G.stages [] au v σ₁ →
      reservedOf G.names (framesOf K).length c h₁ = au.map (·.2) → σ₁.Q c = some q → q.cur = .run G.rest → q.kont.map Kont.bare = (Kont.scope (G.act i) :: K).map Kont.bare →
      Traversed P m G c i K f B N M s₀ h st
  /-- A transfer by `y` has abandoned it: the O3 done since are the beginning of the due list, the last acquired first, and the others are still due. -/
  | leaving {h₁ h₂ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₁ : Config (Ctl Θ Empty)} {au out rest : List (Nat × Nat)} {v : Env} {y : Way} {done l : List (SiteStage Θ Empty)}
      {w : Written Θ Empty} : h = h₁ ++ h₂ → (∀ x ∈ h₁, ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1) → Run (Step P (Ext.empty Θ) m) s₀ h₁ (.running σ₁) → Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st →
      G.stages = done ++ .eval w :: l → y ∈ w.eval.ways → LeavingInv G c i K f B y au.reverse au v σ₁ → reservedOf G.names (framesOf K).length c h₁ = au.map (·.2) → au.reverse = out ++ rest →
      h₂.filterMap (withdraws c) = out.map (·.2) → reservedOf G.names (framesOf K).length c h = (rest.map (·.2)).reverse →
      (∀ σ, st = .running σ ∨ st = .stopped σ → LeavingInv G c i K f B y rest au v σ) → Traversed P m G c i K f B N M s₀ h st
  /-- The transfer has left its region: all the due list has been ended, once, and no other O3 was done. -/
  | left {h₁ h₂ h₃ : List (Config (Ctl Θ Empty) × Act Θ Empty)} {σ₁ σ₂ : Config (Ctl Θ Empty)} {au : List (Nat × Nat)} {v : Env} {y : Way} {done l : List (SiteStage Θ Empty)} {w : Written Θ Empty}
      {q : Ctl Θ Empty} : h = h₁ ++ (h₂ ++ h₃) → (∀ x ∈ h₁, ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1) → Run (Step P (Ext.empty Θ) m) s₀ h₁ (.running σ₁) → Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ (.running σ₂) →
      Run (Step P (Ext.empty Θ) m) (.running σ₂) h₃ st → G.stages = done ++ .eval w :: l → y ∈ w.eval.ways → LeavingInv G c i K f B y au.reverse au v σ₁ →
      reservedOf G.names (framesOf K).length c h₁ = au.map (·.2) → h₂.filterMap (withdraws c) = (reservedOf G.names (framesOf K).length c h₁).reverse →
      reservedOf G.names (framesOf K).length c (h₁ ++ h₂) = [] → σ₂.Q c = some q → q.phase.User → q.cur = .leave y → q.kont.map Kont.bare = K.map Kont.bare → Traversed P m G c i K f B N M s₀ h st

/-- **The due reservations of a protocol, and their withdrawal, on every prefix of every execution** (B4.4.3; B5.5.1–3), whatever the contexts that act: from the start of an occurrence of the protocol, each prefix is
in one of the cases of `Traversed`. A cut, a wait, a blocked request or a global stop completes nothing: the prefix stays where it is. -/
theorem protocol_run (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hG : G.Formed) (hn : G.Names (upTo N M)) {σ₀ : Config (Ctl Θ Empty)} {v₀ : Env} (h₀ : EarlyInv G c i K f B N M [] G.stages [] v₀ σ₀)
    {st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ₀) h st) :
    Traversed P m G c i K f B N M (.running σ₀) h st := by
  have key : ∀ {s st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h st →
      ∀ {σ : Config (Ctl Θ Empty)} {hp : List (Config (Ctl Θ Empty) × Act Θ Empty)} {done l : List (SiteStage Θ Empty)} {au : List (Nat × Nat)} {v : Env}, s = .running σ →
        Run (Step P (Ext.empty Θ) m) (.running σ₀) hp (.running σ) → (∀ x ∈ hp, ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1) → EarlyInv G c i K f B N M done l au v σ → reservedOf G.names (framesOf K).length c hp = au.map (·.2) →
        Traversed P m G c i K f B N M (.running σ₀) (hp ++ h) st := by
    intro s st h hr
    induction hr with
    | nil =>
      intro σ hp done l au v e hrp hpe hi hd
      subst e
      exact .open (by rw [List.append_nil]; exact hpe) fun σ' h => by rcases h with h | h <;> cases h; rw [List.append_nil]; exact ⟨_, _, _, _, hi, hd⟩
    | @cons σ₁ a s₁ s₂ h hst hr ih =>
      intro σ hp done l au v e hrp hpe hi hd
      cases e
      have hpe' : ∀ x ∈ hp ++ [(σ₁, a)], ∃ done l au v, EarlyInv G c i K f B N M done l au v x.1 := fun x hx => by
        rcases List.mem_append.1 hx with hx | hx
        · exact hpe x hx
        · rw [List.mem_singleton.1 hx]; exact ⟨_, _, _, _, hi⟩
      cases s₁ with
      | stopped σ₂ =>
        have hs : σ₂ = σ₁ ∧ a.req? = none := by cases hst <;> exact ⟨rfl, rfl⟩
        obtain ⟨rfl, hn⟩ := hs
        cases hr
        exact .open hpe' fun σ' h => by rcases h with h | h <;> cases h; exact ⟨_, _, _, _, hi, by rw [reservedOf_snoc, hd, due_other (.inr hn)]⟩
      | running σ₂ =>
        have hrp' := hrp.append (.cons hst (.nil _))
        rcases early_step hP hdd hG hn hi hst with ⟨done', l', au', v', hi', hd'⟩ | ⟨rfl, rfl, q, hq, hcur, hk⟩ | ⟨rfl, hnr, w, l', y, rfl, hy, hi'⟩
        · have := ih rfl hrp' hpe' hi' (by rw [reservedOf_snoc, hd]; exact hd'.symm)
          rwa [List.append_assoc] at this
        · have hdn : done = G.stages := by have := hi.stages; rw [List.append_nil] at this; exact this.symm
          exact .engaged rfl hpe hrp (.cons hst hr) (hdn ▸ hi) hd hq hcur hk
        · have hd₁ : reservedOf G.names (framesOf K).length a.ctx (hp ++ [(σ₁, a)]) = au.map (·.2) := by rw [reservedOf_snoc, hd, due_other (.inr hnr)]
          have hrev : (au.reverse.map (·.2)).reverse = au.map (·.2) := by rw [← List.map_reverse, List.reverse_reverse]
          rcases leaving_run hP hdd hr rfl hi' with ⟨out, rest, h₁, h₂, h₃, h₄⟩ | ⟨h₂, h₃, σ₃, q, rfl, g₁, g₂, g₃, g₄, g₅, g₆, g₇, g₈⟩
          · refine .leaving (h₁ := hp ++ [(σ₁, a)]) (h₂ := h) (by simp) hpe' hrp' hr hi.stages hy hi' hd₁ h₁ h₂ ?_ h₄
            rw [show hp ++ (σ₁, a) :: h = (hp ++ [(σ₁, a)]) ++ h by simp]
            unfold reservedOf at hd₁ ⊢
            rw [List.foldl_append, hd₁, ← hrev]; exact h₃
          · refine .left (h₁ := hp ++ [(σ₁, a)]) (h₂ := h₂) (h₃ := h₃) (by simp) hpe' hrp' g₁ g₂ hi.stages hy hi' hd₁ ?_ ?_ g₅ g₆ g₇ g₈
            · rw [hd₁, ← List.map_reverse]; exact g₃
            · unfold reservedOf at hd₁ ⊢
              rw [List.foldl_append, hd₁, ← hrev]; exact g₄
  have := key hr rfl (.nil _) nofun h₀ rfl
  simpa using this

/-! ## The start of an occurrence -/

/-- Every transition keeps the names of the controls among the identities of the state (B4.5.1). -/
theorem names_step (hP : P.Local) {σ σ' : Config (Ctl Θ Empty)} {a : Act Θ Empty} (hb : NamesExisting σ) (h : Step P (Ext.empty Θ) m σ a (.running σ')) : NamesExisting σ' := fun d q hq =>
  others_step (c := d + 1) (HA := fun a => a ∈ ([] : List (Nat × Nat)).map (·.2)) (HP := fun _ => False) hP h (fun _ h => (nomatch h)) (fun _ h => h.elim) (fun _ => open_but nofun) (fun d _ q hq => hb d q hq)
    (fun hl hac => by
      obtain ⟨q, hq⟩ : ∃ q, σ.Q a.ctx = some q := by
        cases h with
        | tau h | op h | failed h | complete h => exact ⟨_, h⟩
      exact ⟨q, _, _, hac ▸ hq, (hb _ q hq).2 (launches_at h hl hq).1⟩)
    d (Nat.ne_of_lt (Nat.lt_succ_self d)) q hq

/-- The control that enters the protocol (B2.2.2): at its start, or with its region opened. -/
def Entering₀ (G : Guarded Θ Empty) (q q' : Ctl Θ Empty) : Prop :=
  q' = q ∨ q' = { q with cur := .opening (G.act q.next) (staging G.stages G.rest), next := q.next + 1 }

/-- **From the start of a protocol on any execution** (B4.4.1; B5.5.1): as long as its region is not open, its context has performed nothing; then the protocol starts with no reservation, and its execution is one of those
of `Traversed`. -/
theorem protocol_start (hP : P.Local) (hdd : DDSound Θ.ks.toK) (hG : G.Formed) {σ : Config (Ctl Θ Empty)} {q : Ctl Θ Empty} (hσ : ControlLive σ) (hk : KInvCA σ.st.S) (hb : IdsBound σ.st.S)
    (hn : NamesExisting σ) (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run G.plan) {B' : List Nat} (hstk : σ.st.S.stk c = q.calls ++ B) (hB : σ.st.S.stk c = f :: B')
    {st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h st) :
    G.Names (upTo σ.st.S.A.length σ.st.S.P.length) ∧
      (((∀ x ∈ h, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Entering₀ G q q') ∨
        ∃ h₀ h₁ σ₁, h = h₀ ++ h₁ ∧ (∀ x ∈ h₀, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₀ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₁ st ∧
          EarlyInv G c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length [] G.stages [] q.env σ₁ ∧
          Traversed P m G c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length (.running σ₁) h₁ st) := by
  have inside : ∀ {σ₁ : Config (Ctl Θ Empty)} {q₁ : Ctl Θ Empty}, NamesExisting σ₁ → σ₁.Q c = some q₁ → q₁.phase.User →
      EnvIn (shownBut σ₁.st.S []) .none q₁.env ∧ PayIn (shownBut σ₁.st.S []) q₁.pay ∧ q₁.cur.Inside (shownBut σ₁.st.S []) .none := fun hn hq hu => by
    obtain ⟨M, K', -, -, he, hp, hc, -⟩ := (hn c _ hq).2 hu
    rw [over_none] at he hc; exact ⟨he, hp, hc⟩
  have hnames : G.Names (upTo σ.st.S.A.length σ.st.S.P.length) := by
    obtain ⟨-, -, hc⟩ := inside hn hq hu
    rw [hcur] at hc
    have key : ∀ {R : IdSet} {l : List (SiteStage Θ Empty)} {C : Plan Θ Empty}, (staging l C).Inside R .none → ∀ t ∈ l, t.plan.Inside R .none := by
      intro R l C
      induction l with
      | nil => exact fun _ => nofun
      | cons t l ih => exact fun h => List.forall_mem_cons.2 ⟨h.1, ih h.2⟩
    have hle : (shownBut σ.st.S []).Le (upTo σ.st.S.A.length σ.st.S.P.length) := ⟨fun _ h => h.1, fun _ h => h.1⟩
    exact key (hc.2.mono hle)
  refine ⟨hnames, ?_⟩
  have key : ∀ {s st : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)}, Run (Step P (Ext.empty Θ) m) s h st →
      ∀ {σ₁ : Config (Ctl Θ Empty)} {q₁ : Ctl Θ Empty}, s = .running σ₁ → ControlLive σ₁ → KInvCA σ₁.st.S → IdsBound σ₁.st.S → NamesExisting σ₁ → σ₁.Q c = some q₁ → Entering₀ G q q₁ →
        σ₁.st.S.stk c = σ.st.S.stk c → σ.st.S.A.length ≤ σ₁.st.S.A.length ∧ σ.st.S.P.length ≤ σ₁.st.S.P.length →
        ((∀ x ∈ h, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Entering₀ G q q') ∨
          ∃ h₀ h₁ σ₂, h = h₀ ++ h₁ ∧ (∀ x ∈ h₀, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ Run (Step P (Ext.empty Θ) m) s h₀ (.running σ₂) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₂) h₁ st ∧
            EarlyInv G c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length [] G.stages [] q.env σ₂ := by
    intro s st h hr
    induction hr with
    | nil =>
      intro σ₁ q₁ e _ _ _ _ hq₁ he _ _
      subst e
      exact .inl ⟨nofun, fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q₁, hq₁, he⟩⟩
    | @cons σ₀ a s₁ s₂ h hst hr ih =>
      intro σ₁ q₁ e hl₁ hk₁ hb₁ hn₁ hq₁ he hs₁ hg₁
      cases e
      cases s₁ with
      | stopped σ₂ =>
        have hs : σ₂ = σ₀ ∧ a.req? = none := by cases hst <;> exact ⟨rfl, rfl⟩
        obtain ⟨rfl, hn⟩ := hs
        cases hr
        exact .inl ⟨by simp [hn], fun σ' h => by rcases h with h | h <;> cases h; exact ⟨q₁, hq₁, he⟩⟩
      | running σ₂ =>
        have hc : Counted σ₀.st.S σ₂.st.S := (run_counted (Ext.empty_lawful m) (.cons hst (.nil _))).1
        have hk₂ : KInvCA σ₂.st.S := run_kInvCA (Ext.empty_lawful m) hdd (.cons hst (.nil _)) hk₁
        have hb₂ : IdsBound σ₂.st.S := (idsBound_of hdd (Ext.empty_lawful m) Ext.empty_keepsIds (.cons hst (.nil _)) hk₁ hb₁).2
        have hl₂ := controlLive_step (Ext.empty_lawful m) hl₁ hst
        have hn₂ := names_step hP hn₁ hst
        have hg₂ : σ.st.S.A.length ≤ σ₂.st.S.A.length ∧ σ.st.S.P.length ≤ σ₂.st.S.P.length := ⟨Nat.le_trans hg₁.1 hc.auths, Nat.le_trans hg₁.2 hc.places⟩
        have hu₁ : q₁.phase.User := by rcases he with rfl | rfl <;> exact hu
        have go : (a.ctx ≠ c ∨ a.req? = none) → ∀ {q₂}, σ₂.Q c = some q₂ → Entering₀ G q q₂ → σ₂.st.S.stk c = σ.st.S.stk c →
            ((∀ x ∈ (σ₀, a) :: h, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ ∀ σ', s₂ = .running σ' ∨ s₂ = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Entering₀ G q q') ∨
              ∃ h₀ h₁ σ₃, (σ₀, a) :: h = h₀ ++ h₁ ∧ (∀ x ∈ h₀, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₀) h₀ (.running σ₃) ∧
                Run (Step P (Ext.empty Θ) m) (.running σ₃) h₁ s₂ ∧ EarlyInv G c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length [] G.stages [] q.env σ₃ := fun hw q₂ hq₂ he₂ hs₂ => by
          rcases ih rfl hl₂ hk₂ hb₂ hn₂ hq₂ he₂ hs₂ hg₂ with ⟨g₁, g₂⟩ | ⟨h₀, h₁, σ₃, rfl, g₁, g₂, g₃, g₄⟩
          · exact .inl ⟨List.forall_mem_cons.2 ⟨hw, g₁⟩, g₂⟩
          · exact .inr ⟨(σ₀, a) :: h₀, h₁, σ₃, rfl, List.forall_mem_cons.2 ⟨hw, g₁⟩, .cons hst g₂, g₃, g₄⟩
        by_cases hac : a.ctx = c
        · subst hac
          have silent : request P q₁ = none → a.req? = none := fun hrq => by
            cases hst with
            | tau | complete => rfl
            | failed => exact (by assumption : Empty).elim
            | op hq₀ hr₀ => cases Option.some.inj (hq₀.symm.trans hq₁); rw [hrq] at hr₀; cases hr₀
          obtain ⟨ph, env, pay, cur, k, n⟩ := q
          simp only at hcur; subst hcur
          rcases he with rfl | rfl
          · -- the region is entered
            have hr' : request P (⟨ph, env, pay, .run G.plan, k, n⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
            obtain ⟨q', ht, hq', hst'⟩ := step_local hst hq₁ hu₁ hr'
            have : tauStep (⟨ph, env, pay, .run G.plan, k, n⟩ : Ctl Θ Empty) = some ⟨ph, env, pay, .opening (G.act n) (staging G.stages G.rest), k, n + 1⟩ := by
              cases ph <;> first | exact hu.elim | rfl
            cases Option.some.inj (this.symm.trans ht)
            exact go (.inr (silent hr')) hq' (.inr rfl) (by rw [hst']; exact hs₁)
          · -- it is open
            have hr' : request P (⟨ph, env, pay, .opening (G.act n) (staging G.stages G.rest), k, n + 1⟩ : Ctl Θ Empty) = none := by cases ph <;> first | exact hu.elim | rfl
            obtain ⟨q', ht, hq', hst'⟩ := step_local hst hq₁ hu₁ hr'
            have : tauStep (⟨ph, env, pay, .opening (G.act n) (staging G.stages G.rest), k, n + 1⟩ : Ctl Θ Empty) =
                some ⟨ph, env, pay, .run (staging G.stages G.rest), .scope (G.act n) :: k, n + 1⟩ := by cases ph <;> first | exact hu.elim | rfl
            cases Option.some.inj (this.symm.trans ht)
            obtain ⟨g₁, g₂, -⟩ := inside hn₂ hq' hu
            refine .inr ⟨[(σ₀, a)], h, σ₂, rfl, fun x hx => (by rw [List.mem_singleton.1 hx]; exact .inr (silent hr')), .cons hst (.nil _), hr, rfl, hl₂, hk₂, hb₂, ⟨B', hstk ▸ hB⟩, hg₂,
              ⟨_, hq', hu, by rw [hst', hs₁]; exact hstk, ⟨[], k, rfl, rfl⟩, .start rfl rfl ⟨fun x _ => g₁.1 x List.not_mem_nil, fun _ _ => rfl⟩ g₂⟩, fun d _ q hq => hn₂ d q hq, rfl, .nil, nofun, nofun⟩
        · have hq₂ : σ₂.Q c = some q₁ := others_kept hl₁ hst (Ne.symm hac) hq₁
          refine go (.inl hac) hq₂ he ?_
          rcases step_stack (Ext.empty_lawful m) Ext.empty_keepsFrames hl₁ hk₁ hst hq₁ hu₁ hq₂ hu₁ with ⟨h, -⟩ | ⟨-, h⟩ | ⟨f, h, -⟩
          · exact h.trans hs₁
          · exact absurd (congrArg List.length h) (by simp)
          · exact absurd (congrArg List.length h) (by simp)
  rcases key hr rfl hσ hk hb hn hq (.inl rfl) rfl ⟨Nat.le_refl _, Nat.le_refl _⟩ with h | ⟨h₀, h₁, σ₁, e, g₁, g₂, g₃, g₄⟩
  · exact .inl h
  · exact .inr ⟨h₀, h₁, σ₁, e, g₁, g₂, g₃, g₄, protocol_run hP hdd hG hnames g₄ g₃⟩

end

end

end Ern.ControlFlow
