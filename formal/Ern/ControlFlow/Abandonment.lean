import Ern.ControlFlow.Provenance
import Ern.ControlFlow.Resumed

/-!
# The withdrawals under interference (B4.4.3, B5.5, B7.2.5, B7.7)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B4.4.3, B5.5.1–4, B7.2.5, B7.3, B7.7, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C22.

* `release_encapsulated`: the O3 of an authority that the current frame holds satisfies the encapsulation, whatever mutexes are registered;
* `Launch.guarded`: the protocol of a launch up to its boundary is one of those of B5.5; `launch_withdrawn`: its reservations on every execution;
* `withdrawal_admitted`: each O3 that an abandoned protocol owes is legal in the state where it is due, whatever the other contexts have done, their mutexes included; `concurrent_withdrawal`: in an accepted program with several contexts;
* `Outstanding.secluded`: a due reservation is a secluded authority; `reservation_unattached`: no disciplined O5 of another context attaches it;
* `late_unattached`, `available_later`: an anchor whose last route is lost cannot be attached until a new justification exists.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

/-! ## The encapsulation of an O3 (S2 C22) -/

/-- **The O3 of an authority that the current frame holds is encapsulated** (S2 C22.1–6): it reads no right through a guarded one, and it acts on no leaf of a controller. The registries are any ones. -/
theorem release_encapsulated {c a : Nat} {st : Shared} {y : Authority} (hy : st.S.A[a]? = some y) (yh : y.holder = .frame (st.S.view c).top) : Encap c (.release a : Demand Θ) st := by
  intro _ o _ lbl hl
  cases List.mem_singleton.1 (show lbl ∈ [Label.kernel c (.release a)] from hl)
  refine ⟨trivial, ?_, ?_⟩
  · intro i _
    cases hi : st.kern.2.1[i]? with
    | none => trivial
    | some e =>
      intro _
      cases hc : ControlOf Θ.L st.kern.1 e with
      | none => trivial
      | some ctl => exact fun h => False.elim h
  · show OptP (st.S.A[a]?) _ False
    rw [hy]
    show HolderRightFree _ c y.holder
    rw [yh]; rfl

/-- **The O3 of a due reservation is legal in the state where it is due** (B5.5.3–4; S1 §62.1–5), whatever mutexes are registered (S2 C22). -/
theorem outstanding_admitted {st : Shared} (hE : ReservationsEnd Θ) {c f h p : Nat} (r : Outstanding st.S f h p) (ht : (st.S.view c).top = f) : Legal c (.release h : Demand Θ) st := by
  have hpre : KPre c (.release h : Demand Θ) st := outstanding_release r ht
  obtain ⟨_, ⟨y, hy, -, -, yh, -⟩, -⟩ := r.held
  refine ⟨hpre, release_encapsulated hy (yh.trans (by rw [ht])), ?_⟩
  show Θ.EndAdmissible ⟨c, st⟩ (carrier st h) (.release h)
  have : carrier st h = .authority h := by
    unfold carrier; rw [hy]
    obtain ⟨m, og, fp, hd, ac⟩ := y
    simp only at yh; subst yh; rfl
  rw [this]; exact hE _ _

/-! ## The protocol of a launch (B7.3; B7.7) -/

namespace Launch
variable {X : Type} (g : Sig) (L : Launch Θ X)

/-- The protocol of a launch up to its boundary (B7.3): the operands with their reservations, the preparation of the resources, then what follows the boundary, the creation included. -/
def guarded : Guarded Θ X := ⟨L.site.site, L.site.early g, L.beyond g, L.site.internal⟩

variable {g L}

/-- The elaboration of a launch is its stages before the boundary, then the rest. -/
theorem plan_early : L.plan g = staging (L.site.early g) (L.beyond g) := by
  have h₁ : ∀ (l : List (Written Θ X)) (C : Plan Θ X), Site.operands g l C = staging (l.flatMap fun w => .eval w :: (Site.reserve g w).toList.map fun h => .ask h (some w.held)) C := by
    intro l C
    induction l with
    | nil => rfl
    | cons w l ih =>
      show Plan.seq _ _ = _
      rw [List.flatMap_cons, staging_append, ← ih]
      show Plan.seq w.eval (Site.line _ _) = Plan.seq w.eval (staging _ _)
      congr 1
      cases Site.reserve g w <;> rfl
  unfold Launch.plan Site.early
  rw [h₁, staging_append]
  congr 1
  unfold Site.admitting Site.admitted
  cases L.site.admission <;> rfl

/-- The sealed elaboration of a launch is that of its protocol (B7.7; B5.5.3). -/
theorem guarded_plan : (L.guarded g).plan = L.sealed g := by unfold Launch.sealed; rw [plan_early]; rfl

/-- The formation of a sealed launch gives that of its protocol (B7.3; B4.4.1; B3.2.1). -/
theorem guarded_formed {L : Launch Θ Empty} (hs : L.Formed g) (hsep : Separate (L.site.early g)) : (L.guarded g).Formed :=
  have h := Site.guarded_formed hs.1 hsep
  ⟨h.shape, h.evals, h.once, h.separate, _, rfl⟩

end Launch

section
variable {m : Mach} {P : Program Θ Empty} {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat}

/-- **The O3 of a withdrawal is legal when it is due, on every execution of a program** (B5.5.3–4; B7.7; S1 §62.1–5): in the state where the region asks for it, after the actual steps of all the contexts, the ones on mutexes included, for the frame that has taken the reservation. Each one is examined again in the state that the previous ones have left. The only
premise on the contracts is that they let a reservation end; nothing is supposed of what the other contexts do. -/
theorem withdrawal_admitted (hE : ReservationsEnd Θ) {y : Way} {e : Nat × Nat} {rest au : List (Nat × Nat)} {v : Env} {σ : Config (Ctl Θ Empty)} (hi : LeavingInv G c i K f B y (e :: rest) au v σ) :
    ∃ q, σ.Q c = some q ∧ (σ.st.S.view c).top = f ∧ Legal c (.release e.2 : Demand Θ) σ.st ∧ ((q.cur = .leave y ∧ request P q = none) ∨ request P q = some (.core (.release e.2))) := by
  obtain ⟨q, hq, hu, hstk, henv, hpos⟩ := hi.pos
  obtain ⟨B', hB⟩ := hi.top
  obtain ⟨g₁, p, g₂, g₃⟩ := hi.taken e (.head _)
  have htop : (σ.st.S.view c).top = f := by
    refine SC.view_top (rest := B') ?_
    rw [hstk]
    rcases hpos with ⟨-, k, hk, hb, -⟩ | ⟨-, hb⟩
    · unfold Ctl.calls; rw [hk]; show (framesOf k).map (·.frame) ++ B = _; rw [calls_bare hb, hB]
    · unfold Ctl.calls; rw [calls_bare hb, hB]
  refine ⟨q, hq, htop, outstanding_admitted hE g₃ htop, ?_⟩
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  rcases hpos with ⟨hcur, k', hk, -, -⟩ | ⟨hcur, -⟩
  · simp only at hcur hk hu; subst hcur; subst hk
    exact .inl ⟨rfl, by cases ph <;> first | exact hu.elim | rfl⟩
  · simp only at hcur hu; subst hcur
    have he : env e.1 = some (.desig e.2 p) := (henv _ g₁).trans g₂
    have : (EndOp.release (.var e.1)).request (Θ := Θ) env = some (.release e.2) := by simp [EndOp.request, Opd.eval, he, LVal.desig?]
    exact .inr (by cases ph <;> first | exact hu.elim | exact congrArg (Option.map Req.core) this)

/-- **A due reservation is a secluded authority** (B5.5.1; B7.2.5, first row): it has no derivative, and its frame is one of its context. -/
theorem Outstanding.secluded {S : SC} {h p : Nat} (r : Outstanding S f h p) (hf : f ∈ S.stk c) : Secluded S c h := by
  obtain ⟨_, ⟨y, hy, ya, -, yh, -⟩, -⟩ := r.held
  exact ⟨⟨y, f, hy, ya, yh, hf⟩, fun b _ _ _ hb => absurd hb (r.childless.not_anc _ b (Nat.lt_succ_self b))⟩

end

/-! ## The time of an attachment (B7.2.5) -/

section
variable {X : Type} {W : Crew Θ X} {c x : Nat}

/-- The operation is an O5 of the context `c` that attaches the anchor `x`. -/
def Rec.Attaches (c x : Nat) (y : Rec Θ X) : Prop := ∃ a q o, y = Rec.of c (.depend a q x) o y.pre y.post

/-- **After the loss of its last admissible route an anchor is attached no more** (B7.2.5; B7.2.1): in a disciplined history, no operation of an interval where `x` is not available attaches it. An obligation that asks for this O5 has been satisfied before, or it is not any more on this basis: a representation, a plan or a recalled history does not replace it. -/
theorem late_unattached {h r : Past Θ X} (hg : W.Governed c (h ++ r)) (hn : ∀ r₀ y r₁, r = r₀ ++ y :: r₁ → ¬ Available c (h ++ r₀) y.pre x) : ∀ y ∈ r, ¬ y.Attaches c x := by
  rintro y hy ⟨a, q, o, e⟩
  obtain ⟨r₀, r₁, rfl⟩ := List.append_of_mem hy
  exact hn r₀ y r₁ rfl ((hg (h ++ r₀) y r₁ (by rw [List.append_assoc])).1 _ _ e)

/-- **What makes an anchor available again** (B7.2.1; B7.2.5): from a state `st₀` where `x` is not available, it is available later only by a route that reaches it then, by the end of a frame that has put an anchor in the place of another one since, or because an anchor that was available in `st₀` has ended and `x` is its first surviving origin. Nothing of it
speaks of the interval before: a later route does not make a missed attachment. -/
theorem available_later (hdd : DDSound Θ.ks.toK) {h r : Past Θ X} {s₀ st₀ st : Shared} (hk : KInvCA s₀.S) (hp₀ : Paced (AnyStep Θ) s₀ h st₀) (hch : Chains st₀ st) (hn : ¬ Available c h st₀ x) (ha : Available c (h ++ r) st x) :
    Routed st.S st.L.reg c x ∨ (∃ r₀ y r₁ x₀ x₁, r = r₀ ++ y :: r₁ ∧ Available c (h ++ r₀) y.pre x₀ ∧ y.Substitutes c x₀ x₁ ∧ Since y.post.S st.S x₁ x) ∨ ∃ x', x' ≠ x ∧ Available c h st₀ x' ∧ Since st₀.S st.S x' x := by
  generalize hl : h ++ r = l at ha
  cases ha with
  | routed hr => exact .inl hr
  | @replaced h₀ h₁ y _ x₀ x₁ _ hx₀ hsu hsi =>
    refine .inr ?_
    have before : ∀ b', h = h₀ ++ y :: b' → ∃ x', x' ≠ x ∧ Available c h st₀ x' ∧ Since st₀.S st.S x' x := fun b' e => by
      obtain ⟨k₀, k₂⟩ := paced_split hdd hp₀ hk
      obtain ⟨-, g₂, g₃, ⟨_, d, o, w, -, hs⟩, g₅⟩ := k₂ h₀ y b' e
      have hactx : st.S.flat.Active x := of_decide_eq_true (List.find?_some (p := fun z => decide (st.S.flat.Active z)) hsi)
      have hx₀l : x₀ < y.pre.S.A.length := let ⟨_, hz, _⟩ := hsu.2.2.1; lt_of_getElem? hz
      have hlen : y.pre.S.A.length ≤ y.post.S.A.length := (lrun_counted (succ_trace hs).restricted.run).1.auths
      have hlt : ∀ z ∈ x₁ :: y.post.S.flat.ancs x₁, z < y.post.S.A.length := fun z hz => by
        have h₁ : x₁ ≤ x₀ := hsu.2.2.2.2.1.le
        rcases List.mem_cons.1 hz with rfl | hz
        · omega
        · have := chain_lt hz; omega
      have back : ∀ z ∈ x₁ :: y.post.S.flat.ancs x₁, st.S.flat.Active z → st₀.S.flat.Active z := fun z hz h => hch.ended z (Nat.lt_of_lt_of_le (hlt z hz) g₅.length) h
      have hmx := List.mem_of_find?_eq_some hsi
      obtain ⟨x', hx'⟩ : ∃ x', (x₁ :: y.post.S.flat.ancs x₁).find? (fun z => decide (st₀.S.flat.Active z)) = some x' := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, hmx, decide_eq_true (back x hmx hactx)⟩)
      have hav : Available c h st₀ x' := e ▸ .replaced (h₁ := b') hx₀ hsu hx'
      refine ⟨x', fun e' => hn (e' ▸ hav), hav, ?_⟩
      -- the first survivor is the same one, read from `x'`
      obtain ⟨hact', l₁, l₂, el, hno⟩ := List.find?_eq_some_iff_append.1 hx'
      have hact' : st₀.S.flat.Active x' := of_decide_eq_true hact'
      have hl₂ : l₂ = y.post.S.flat.ancs x' := by
        cases l₁ with
        | nil => obtain ⟨e₁, e₂⟩ := List.cons.inj el; subst e₁; exact e₂.symm
        | cons z l₁ => exact ancs_suffix g₃.1.1.2 (List.cons.inj el).2
      have hsi' : (x₁ :: y.post.S.flat.ancs x₁).find? (fun z => decide (st.S.flat.Active z)) = some x := hsi
      rw [el, List.find?_append, List.find?_eq_none.2 fun z hz h => by
        have h₁ := hno z hz
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h₁
        exact h₁ (back z (by rw [el]; exact List.mem_append_left _ hz) (of_decide_eq_true h)), Option.none_or, hl₂] at hsi'
      show (x' :: st₀.S.flat.ancs x').find? _ = some x
      rw [g₅.chain x' (hlt x' (by rw [el]; exact List.mem_append_right _ (.head _))) hact']
      simp only [List.find?_cons, List.find?_filter] at hsi' ⊢
      cases hd' : decide (st.S.flat.Active x') with
      | true => rw [hd'] at hsi'; exact hsi'
      | false =>
        rw [hd'] at hsi'
        rw [← hsi']
        refine find?_congr fun z hz => ?_
        have hz' : z ∈ x₁ :: y.post.S.flat.ancs x₁ := by rw [el, hl₂]; exact List.mem_append_right _ (.tail _ hz)
        by_cases ha : st.S.flat.Active z
        · simp [ha, back z hz' ha]
        · simp [ha]
    rcases List.append_eq_append_iff.1 hl with ⟨a, e₁, e₂⟩ | ⟨a, e₁, e₂⟩
    · exact .inl ⟨a, y, h₁, x₀, x₁, e₂, e₁ ▸ hx₀, hsu, hsi⟩
    · cases a with
      | nil =>
        rw [List.append_nil] at e₁
        exact .inl ⟨[], y, h₁, x₀, x₁, e₂.symm, by rw [List.append_nil, e₁]; exact hx₀, hsu, hsi⟩
      | cons z a => obtain ⟨rfl, -⟩ := List.cons.inj e₂; exact .inr (before a e₁)

end

/-! ## On the executions of an accepted program -/

section
variable {m : Mach} {P : Program Θ Empty}

/-- Each record of an execution is that of a successful request between its actual states, or changes no shared component. -/
theorem records_any {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') :
    ∀ r ∈ records h (sharedAt s'), (∃ (b : Nat) (d : Demand Θ) (o : Obs) (w : Edge × Option LVal), r = Rec.of b d o r.pre r.post ∧ Succ b d r.pre o w r.post) ∨ r.post = r.pre ∧ ∀ c, r.ownOp c = false := by
  induction hr with
  | nil => exact nofun
  | @cons σ a s₁ s₂ h hst hr ih =>
    rw [records_cons hr]
    refine List.forall_mem_cons.2 ⟨?_, ih⟩
    cases hst with
    | tau | complete | trap | exhausted => exact .inr ⟨rfl, fun _ => rfl⟩
    | failed => exact (by assumption : Empty).elim
    | @op d q r o out hq hr _ hout =>
      cases r with
      | ext x => exact x.elim
      | core dm =>
        obtain ⟨w, hs, -, hlb, hf, -⟩ := hout
        refine .inl ⟨d, dm, o, w, ?_, hs⟩
        show (⟨_, _, _⟩ : Rec Θ Empty) = ⟨_, _, _⟩
        rw [hlb, brings_recorded hr hf]

/-- A record of an execution is a step of some context, or none. -/
theorem records_moves {s s' : RunState (Ctl Θ Empty)} {h : List (Config (Ctl Θ Empty) × Act Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) s h s') : ∀ r ∈ records h (sharedAt s'), AnyStep Θ r.pre r.post := fun r hm =>
  (records_any hr r hm).elim (fun ⟨b, d, o, w, _, hs⟩ => .inr ⟨b, d, o, w, hs⟩) fun h => .inl h.1

/-- **An authority that a context keeps for itself is secluded from its O1 on** (B7.2.5, first row): on every interval where the operations of its own context neither yield it to a created one, nor store it, nor end it. Nothing is asked of the operations of the others. -/
theorem secluded_since (hdd : DDSound Θ.ks.toK) {c x : Nat} : ∀ {l : List (Rec Θ Empty)} {st s : Shared}, Chained l st s → KInvCA st.S → Secluded st.S c x →
    (∀ r ∈ l, (∃ (b : Nat) (d : Demand Θ) (o : Obs) (w : Edge × Option LVal), r = Rec.of b d o r.pre r.post ∧ Succ b d r.pre o w r.post) ∨ r.post = r.pre ∧ ∀ c, r.ownOp c = false) →
    (∀ r ∈ l, ∀ d o, r = Rec.of c d o r.pre r.post → ¬ d.Exposes r.pre.S x ∧ r.post.S.flat.Active x) → Secluded s.S c x ∧ ∀ r ∈ l, Secluded r.pre.S c x
  | [], st, s, h, _, hx, _, _ => by cases (show _ = _ from h); exact ⟨hx, nofun⟩
  | r :: l, st, s, ⟨e, h⟩, hk, hx, hR, hown => by
    subst e
    have next : KInvCA r.post.S ∧ Secluded r.post.S c x := by
      rcases hR r (.head _) with ⟨b, d, o, w, hr, hs⟩ | ⟨e, -⟩
      · have hk' := lrun_kInvCA hdd (succ_trace hs).restricted.run hk
        refine ⟨hk', ?_⟩
        by_cases hb : b = c
        · subst hb
          obtain ⟨g₁, g₂⟩ := hown r (.head _) d o hr
          exact secluded_own hk hk' hs hx g₁ g₂
        · exact secluded_step hk hk' hs hb hx
      · rw [e]; exact ⟨hk, hx⟩
    obtain ⟨g₁, g₂⟩ := secluded_since hdd h next.1 next.2 (fun r hr => hR r (.tail _ hr)) fun r hr => hown r (.tail _ hr)
    exact ⟨g₁, List.forall_mem_cons.2 ⟨hx, g₂⟩⟩

variable {N : Concert Θ Empty} {D : Roster → Dom Θ Empty}

/-- **In an accepted program no other context attaches an authority that a context keeps for itself** (B7.2.1; B7.2.5; P4), such as a reservation, a separate witness or a kept origin: after the O1 `r₀` of the context `c` that has created it, as long as the operations of `c` neither yield it to a created context, nor store it, nor end it, it is secluded, and each
O5 that another context asks for has another anchor, which does not derive from it either. The conclusion is on the request that is pending, before it is executed. -/
theorem concurrent_unattached (hS : SafeConcurrent N D (Ext.empty Θ) m P) {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c : Nat} {rs₁ rs₂ : List (Rec Θ Empty)} {r₀ : Rec Θ Empty} (hrs : records h σ.st = rs₁ ++ r₀ :: rs₂)
    {e p : Nat} {md : Mode} {o : Obs} (h₀ : r₀ = Rec.of c (.derive e p md) o r₀.pre r₀.post) (hown : ∀ r ∈ rs₂, ∀ d o, r = Rec.of c d o r.pre r.post → ¬ d.Exposes r.pre.S r₀.pre.S.A.length ∧ r.post.S.flat.Active r₀.pre.S.A.length) :
    Secluded σ.st.S c r₀.pre.S.A.length ∧ ∀ a q e' p' b, a ≠ c → σ.Q a = some q → request P q = some (.core (.depend e' p' b)) → ¬ (b = r₀.pre.S.A.length ∨ r₀.pre.S.A.length ∈ σ.st.S.flat.ancs b) := by
  have hf := (hS.accepted fun _ => none).formed
  have hdd := hf.disjoint
  have hk₀ : KInvCA P.initShared.S := (init_contentInv hf).1.kernel
  have hch : Chained (rs₁ ++ r₀ :: rs₂) P.initShared σ.st := hrs ▸ records_chained hr
  have hany : ∀ r ∈ rs₁ ++ r₀ :: rs₂, _ := hrs ▸ records_any hr
  obtain ⟨s₁, hc₁, e₁, hc₂⟩ := hch.split
  -- the invariants and the sizes along the records
  have along : ∀ {l : List (Rec Θ Empty)} {st s : Shared}, Chained l st s → KInvCA st.S → (∀ r ∈ l, (∃ (b : Nat) (d : Demand Θ) (o : Obs) (w : Edge × Option LVal), r = Rec.of b d o r.pre r.post ∧ Succ b d r.pre o w r.post) ∨ r.post = r.pre ∧ ∀ c, r.ownOp c = false) →
      KInvCA s.S ∧ st.S.A.length ≤ s.S.A.length ∧ ∀ r ∈ l, r.pre.S.A.length ≤ s.S.A.length := by
    intro l
    induction l with
    | nil => intro st s h hk _; cases (show _ = _ from h); exact ⟨hk, Nat.le_refl _, nofun⟩
    | cons r l ih =>
      rintro st s ⟨e, h⟩ hk hR
      subst e
      have next : KInvCA r.post.S ∧ r.pre.S.A.length ≤ r.post.S.A.length := by
        rcases hR r (.head _) with ⟨b, d, o, w, -, hs⟩ | ⟨e, -⟩
        · exact ⟨lrun_kInvCA hdd (succ_trace hs).restricted.run hk, (lrun_counted (succ_trace hs).restricted.run).1.auths⟩
        · rw [e]; exact ⟨hk, Nat.le_refl _⟩
      obtain ⟨g₁, g₂, g₃⟩ := ih h next.1 fun r hr => hR r (.tail _ hr)
      exact ⟨g₁, Nat.le_trans next.2 g₂, List.forall_mem_cons.2 ⟨Nat.le_trans next.2 g₂, g₃⟩⟩
  obtain ⟨k₁, -, k₂⟩ := along hc₁ hk₀ fun r hr => hany r (List.mem_append_left _ hr)
  rw [← e₁] at k₁ k₂
  obtain ⟨w, hs₀⟩ : ∃ w, Succ c (.derive e p md : Demand Θ) r₀.pre o w r₀.post := by
    rcases hany r₀ (List.mem_append_right _ (.head _)) with ⟨b, d, o', w, hr₀, hs⟩ | ⟨-, hn⟩
    · rw [h₀] at hr₀
      cases (show (⟨.op _ (.core _) _ _ _, r₀.pre, r₀.post⟩ : Rec Θ Empty) = ⟨.op _ (.core _) _ _ _, _, _⟩ from hr₀)
      exact ⟨w, hs⟩
    · have := hn c
      rw [h₀] at this
      exact absurd this (by simp [Rec.ownOp, Rec.of])
  have k₃ := lrun_kInvCA hdd (succ_trace hs₀).restricted.run k₁
  obtain ⟨g₁, g₂⟩ := secluded_since hdd hc₂ k₃ (secluded_fresh k₁ k₃ hs₀) (fun r hr => hany r (List.mem_append_right _ (.tail _ hr))) hown
  refine ⟨g₁, fun a q e' p' b hac hq hreq => ?_⟩
  obtain ⟨ρ, -, -, hord⟩ := concurrent_orderly hS hr hq hreq
  have hp : Paced (AnyStep Θ) P.initShared ((records h σ.st).filter (·.ownOp a)) σ.st := (records_chained hr).paced fun r hr' => ⟨(records_genuine hr (c := a) r hr').1, fun _ => records_moves hr r hr'⟩
  refine secluded_unattached hdd hac hk₀ hp g₁ (fun y hy => ?_) hord
  have hy := (List.mem_filter.1 hy).1
  rw [hrs] at hy
  rcases List.mem_append.1 hy with hy | hy
  · exact .inr (k₂ y hy)
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact .inr (Nat.le_refl _)
    · exact .inl (g₂ y hy)

/-- **The withdrawals of an abandoned protocol in an accepted program with several contexts** (B4.4.3; B5.5.3–4; B7.2.5; B7.7), for a site, a literal or a launch, in any context: each O3 that is still due is legal in the state where the region asks for it, after the actual steps of all the contexts, and disciplined. -/
theorem concurrent_withdrawal (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hE : ReservationsEnd Θ) {G : Guarded Θ Empty} {c i f : Nat} {K : List (Kont Θ Empty)} {B : List Nat} {y : Way} {e : Nat × Nat} {rest au : List (Nat × Nat)} {v : Env}
    {h : Trail Θ} {σ : Config (Ctl Θ Empty)} (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) (hi : LeavingInv G c i K f B y (e :: rest) au v σ) :
    (∀ q, σ.Q c = some q → ∀ d, request P q = some (.core d) → d = .release e.2 ∧ Legal c d σ.st) ∧ Legal c (.release e.2 : Demand Θ) σ.st ∧ (σ.st.S.view c).top = f := by
  obtain ⟨q, hq, ht, hl, hreq⟩ := withdrawal_admitted hE hi
  refine ⟨fun q' hq' d hd => ?_, hl, ht⟩
  cases Option.some.inj (hq.symm.trans hq')
  rcases hreq with ⟨-, hn⟩ | hn
  · rw [hn] at hd; cases hd
  · rw [hn] at hd; cases hd
    exact ⟨rfl, ((concurrent_safe hS hr).2 q _ hq hn).1⟩

/-- **The reservations of a launch on every execution of a grounded program** (B7.3; B7.7; B5.5.1–3): each prefix from an occurrence of a formed launch is one of those of `protocol_withdrawn`: before its boundary the reservations taken are due, in the reverse order of their acquisitions; and a transfer that leaves it ends them, and them only. No verdict, no progress and no
success is assumed, of its context nor of the others. -/
theorem launch_withdrawn (hP : InitContract P) (hg : P.Grounded) {g : Sig} {L : Launch Θ Empty} (hL : L.Formed g) (hsep : Separate (L.site.early g)) {h₀ : Trail Θ} {σ : Config (Ctl Θ Empty)} {c : Nat} {q : Ctl Θ Empty}
    (hr₀ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₀ (.running σ)) (hq : σ.Q c = some q) (hu : q.phase.User) (hcur : q.cur = .run (L.sealed g)) {st : RunState (Ctl Θ Empty)} {h : Trail Θ} (hr : Run (Step P (Ext.empty Θ) m) (.running σ) h st) :
    ∃ f B, σ.st.S.stk c = q.calls ++ B ∧ (σ.st.S.view c).top = f ∧
      (((∀ x ∈ h, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ ∀ σ', st = .running σ' ∨ st = .stopped σ' → ∃ q', σ'.Q c = some q' ∧ Entering₀ (L.guarded g) q q') ∨
        ∃ h₁ h₂ σ₁, h = h₁ ++ h₂ ∧ (∀ x ∈ h₁, x.2.ctx ≠ c ∨ x.2.req? = none) ∧ Run (Step P (Ext.empty Θ) m) (.running σ) h₁ (.running σ₁) ∧ Run (Step P (Ext.empty Θ) m) (.running σ₁) h₂ st ∧
          EarlyInv (L.guarded g) c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length [] (L.site.early g) [] q.env σ₁ ∧
          Traversed P m (L.guarded g) c q.next q.kont f B σ.st.S.A.length σ.st.S.P.length (.running σ₁) h₂ st) := by
  obtain ⟨f, B, h₁, h₂, -, h₃⟩ := protocol_withdrawn hP hg (Launch.guarded_formed hL hsep) hr₀ hq hu (by rw [Launch.guarded_plan]; exact hcur) hr
  exact ⟨f, B, h₁, h₂, h₃⟩

end

end Ern.ControlFlow
