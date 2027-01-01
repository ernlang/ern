import Ern.ControlFlow.Abandonment
import Ern.ControlFlow.HeadLink

/-!
# The ancestry on the executions (B7.33, F9.b–c)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.33; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C3, C4, C6, C7.

* `Restack`: what a step does to the stacks of the contexts;
* `later_never_above`: F9.b, on every prefix;
* `concurrent_headLink`, `concurrent_exercise`: F9.c on every execution of an accepted program, and its consequence for the exercise.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts}

/-- **What a step of `a` does to the stacks** (S1 §72, §73; S2 C3, C4, C6, C7): nothing; a new frame on the stack of `a`; a new context with a new frame; or the end of the current frame of `a`, the frames that it leaves reparented. -/
inductive Restack (S S' : SC) (a : Nat) : Prop where
  | same : S'.C = S.C → S'.nF = S.nF → Restack S S' a
  | enter : S.stk a ≠ [] → (∀ i, S'.stk i = if i = a then S.nF :: S.stk a else S.stk i) → S'.nF = S.nF + 1 → S.C.length ≤ S'.C.length → Restack S S' a
  | launch : (∀ i, S'.stk i = if i < S.C.length then S.stk i else if i = S.C.length then [S.nF] else []) → S'.nF = S.nF + 1 → S'.C.length = S.C.length + 1 → Restack S S' a
  | leave {f p : Nat} : ReparentAux.Pop S S' a f p → Restack S S' a

section
variable {a d : Nat} {r : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- The transfers of a C5 enter no frame. -/
theorem transfers_nF (a : Nat) : ∀ (vs : List (Nat × Nat)) (S : SC), (transfersEff a S vs).nF = S.nF
  | [], _ => rfl
  | v :: vs, S => transfers_nF a vs (transferEffC S a v.1 v.2)

theorem succ_restack (hk : KInvCA st.S) (hs : Succ a r st o w st') : Restack st.S st'.S a := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have released : ∀ x, (releaseEff (st.S.view a) x).nF = st.S.nF := fun x => by unfold releaseEff; split <;> rfl
  cases r with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin | derive | bootDerive | split | endV | free | alloc | transfer => exact .same (by rw [hS]; rfl) (by rw [hS]; rfl)
  | cas => exact .same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)) (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | release x => exact .same (by rw [hS]; rfl) (by rw [hS]; exact released x)
  | install x a' p => exact .same (by rw [hS]; rfl) (by rw [hS]; show (storeEff (st.S.view a) x p).nF = _; unfold storeEff; split <;> rfl)
  | mutex op =>
    cases op with
    | create | recover => exact .same (by rw [hS]; rfl) (by rw [hS]; rfl)
    | unlock m g => exact .same (by rw [hS]; rfl) (by rw [hS]; exact released g.1)
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact .same (by rw [hS]; simp only [effS, hg]) (by rw [hS]; simp only [effS, hg])
      | some g => exact .same (by rw [hS]; simp only [effS, hg]; rfl) (by rw [hS]; simp only [effS, hg]; rfl)
  | launch ps s vs =>
    have hS : st'.S = launchEff st.S a ps (s.at st.S.P.length) (boards st.S vs) := hS
    have hC : st'.S.C = (spawnEff st.S a ps (s.at st.S.P.length)).C := by
      rw [hS]
      cases boards st.S vs with
      | nil => rfl
      | cons v vs => exact transfersEff_C a (spawnCreate st.S a (s.at st.S.P.length)) (v :: vs)
    refine .launch (fun i => ?_) ?_ (by rw [hC]; simp [spawnEff])
    · rw [← PreservationAux.spawn_stk (s := st.S) (c := a) (ps := ps) (ls := s.at st.S.P.length) i]; unfold SC.stk; rw [hC]
    · rw [hS]
      cases boards st.S vs with
      | nil => rfl
      | cons v vs => exact transfers_nF a (v :: vs) (spawnCreate st.S a (s.at st.S.P.length))
  | bootEnter ps ls₀ =>
    have hpre : EnterPreC st.S a ps ls₀ := hpre
    exact .enter hpre.callerLive (fun i => by rw [hS]; exact PreservationAux.enter_stk hpre.callerLive i) (by rw [hS]; rfl) (by rw [hS]; exact Nat.le_of_eq (List.length_modify ..).symm)
  | enter ps s =>
    have hpre : EnterPreC st.S a ps (s.at st.S.P.length) := hpre
    exact .enter hpre.callerLive (fun i => by rw [hS]; exact PreservationAux.enter_stk hpre.callerLive i) (by rw [hS]; rfl) (by rw [hS]; exact Nat.le_of_eq (List.length_modify ..).symm)
  | bootExit | exit =>
    have hpre : ExitPreC Θ.ks.toK st.S a := hpre
    exact .leave (by rw [hS]; exact exitEffC_pop hk.1.1.1.nodup hpre.hasCaller)
  | finish =>
    have hpre : TermPre Θ.ks.toK st.S a := hpre
    exact .leave (by rw [hS]; exact termEffC_pop hk.1.1.1.nodup hpre.initialOnly fun e => by have := hpre.hasParent; rw [e] at this; exact this)

/-- **The instant of an entry and the identity of the frame** (B7.33, F9.b; S2 C2, C3), from `S₁` to a later state: the frames that have been entered since are younger than all those of `S₁`; the initial frame of a context stays the oldest one of its stack; and a finished context has no frame again. -/
structure Aged (S₁ S : SC) : Prop where
  grown : S₁.nF ≤ S.nF
  more : S₁.C.length ≤ S.C.length
  later : ∀ g ∈ S.frames, g ∈ S₁.frames ∨ S₁.nF ≤ g
  initial : ∀ d f₀, (S₁.stk d).getLast? = some f₀ → S.stk d = [] ∨ (S.stk d).getLast? = some f₀
  gone : ∀ d < S₁.C.length, S₁.stk d = [] → S.stk d = []

theorem Aged.refl (S : SC) : Aged S S := ⟨Nat.le_refl _, Nat.le_refl _, fun _ h => .inl h, fun _ _ h => .inr h, fun _ _ h => h⟩

theorem Aged.trans {S₁ S₂ S₃ : SC} (h₁ : Aged S₁ S₂) (h₂ : Aged S₂ S₃) : Aged S₁ S₃ where
  grown := Nat.le_trans h₁.grown h₂.grown
  more := Nat.le_trans h₁.more h₂.more
  later g hg := (h₂.later g hg).elim (h₁.later g) fun h => .inr (Nat.le_trans h₁.grown h)
  initial d f₀ h := by
    have hd : d < S₁.C.length := Classical.byContradiction fun hn => by
      rw [show S₁.stk d = [] from by unfold SC.stk; rw [List.getElem?_eq_none (Nat.le_of_not_lt hn)]] at h; cases h
    rcases h₁.initial d f₀ h with h | h
    · exact .inl (h₂.gone d (Nat.lt_of_lt_of_le hd h₁.more) h)
    · exact h₂.initial d f₀ h
  gone d hd h := h₂.gone d (Nat.lt_of_lt_of_le hd h₁.more) (h₁.gone d hd h)

/-- One step. -/
theorem Restack.aged {S S' : SC} (h : Restack S S' a) : Aged S S' := by
  have out : ∀ {i}, S.C.length ≤ i → S.stk i = [] := fun hi => by unfold SC.stk; rw [List.getElem?_eq_none hi]
  cases h with
  | same hC hn =>
    have hs : ∀ d, S'.stk d = S.stk d := fun d => by unfold SC.stk; rw [hC]
    refine ⟨Nat.le_of_eq hn.symm, by rw [hC]; exact Nat.le_refl _, fun g hg => .inl ?_, fun d f₀ h => .inr (by rw [hs]; exact h), fun d _ h => by rw [hs]; exact h⟩
    obtain ⟨d, hd⟩ := SC.mem_frames.1 hg
    exact SC.mem_frames_of (c := d) (by rw [← hs]; exact hd)
  | enter hne hs hn hl =>
    refine ⟨by omega, hl, fun g hg => ?_, fun d f₀ h => .inr ?_, fun d _ h => ?_⟩
    · obtain ⟨d, hd⟩ := SC.mem_frames.1 hg
      rw [hs] at hd
      split at hd
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact .inr (Nat.le_refl _)
        · exact .inl (SC.mem_frames_of hd)
      · exact .inl (SC.mem_frames_of hd)
    · rw [hs]
      split
      · rename_i e; subst e
        cases e : S.stk d with
        | nil => exact absurd e hne
        | cons x l => rw [List.getLast?_cons_cons, ← e]; exact h
      · exact h
    · rw [hs, ite_eq_right (fun e : d = a => hne (e ▸ h))]; exact h
  | launch hs hn hl =>
    refine ⟨by omega, by omega, fun g hg => ?_, fun d f₀ h => .inr ?_, fun d hd h => by rw [hs, ite_eq_left hd]; exact h⟩
    · obtain ⟨d, hd⟩ := SC.mem_frames.1 hg
      rw [hs] at hd
      split at hd
      · exact .inl (SC.mem_frames_of hd)
      · split at hd
        · rw [List.mem_singleton.1 hd]; exact .inr (Nat.le_refl _)
        · cases hd
    · have hd : d < S.C.length := Classical.byContradiction fun hn => by rw [out (Nat.le_of_not_lt hn)] at h; cases h
      rw [hs, ite_eq_left hd]; exact h
  | leave hp =>
    refine ⟨Nat.le_of_eq hp.nF.symm, Nat.le_of_eq hp.len.symm, fun g hg => .inl ?_, fun d f₀ h => ?_, fun d _ h => ?_⟩
    · obtain ⟨d, hd⟩ := SC.mem_frames.1 hg
      rw [hp.stk] at hd
      split at hd
      · exact SC.mem_frames_of (List.mem_of_mem_tail hd)
      · exact SC.mem_frames_of hd
    · rw [hp.stk]
      split
      · rename_i e; subst e
        by_cases ht : (S.stk d).tail = []
        · exact .inl ht
        · exact .inr (by rw [getLast?_tail ht]; exact h)
      · exact .inr h
    · rw [hp.stk]
      split
      · rename_i e; subst e; rw [h]; rfl
      · exact h

/-- Along the transitions of a history (B1.1.8). -/
theorem aged_chain {X : Type} (hdd : DDSound Θ.ks.toK) : ∀ {l : List (Rec Θ X)} {st s : Shared}, Chained l st s → KInvCA st.S → (∀ r ∈ l, AnyStep Θ r.pre r.post) → Aged st.S s.S ∧ KInvCA s.S
  | [], st, s, h, hk, _ => by cases (show _ = _ from h); exact ⟨.refl _, hk⟩
  | r :: l, st, s, h, hk, hm => by
    obtain ⟨h₁, h₂⟩ := h
    subst h₁
    have hstep : Aged r.pre.S r.post.S ∧ KInvCA r.post.S := by
      rcases hm r (.head _) with e | ⟨b, d, o, w, hs⟩
      · rw [e]; exact ⟨.refl _, hk⟩
      · exact ⟨(succ_restack hk hs).aged, lrun_kInvCA hdd (succ_trace hs).restricted.run hk⟩
    obtain ⟨g₁, g₂⟩ := aged_chain hdd h₂ hstep.2 fun r hr => hm r (.tail _ hr)
    exact ⟨hstep.1.trans g₁, g₂⟩

end

section
variable {N : Concert Θ Empty} {D : Roster → Dom Θ Empty} {m : Mach} {P : Program Θ Empty} {h h₁ h₂ : Trail Θ} {σ : Config (Ctl Θ Empty)}

/-- **`H-FrameHistory`** (B7.33, F9.b; S2 C3, C4, C6, C7), on every prefix of every execution, whatever the interleaving: a frame that another context has entered after an instant where `d` had its initial frame never becomes an ancestor of a frame of `d`, through the entries, the creations, the ends and the reparentings that they do. No discipline is asked for, and no
acceptance: the frames that are entered later have greater identities, and the parent of a frame has a smaller one. -/
theorem later_never_above (hP : InitContract P) {s₁ s₂ : RunState (Ctl Θ Empty)} (hr₁ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₁ s₁) (hr₂ : Run (Step P (Ext.empty Θ) m) s₁ h₂ s₂) {d f g : Nat} (hd : (sharedAt s₁).S.stk d ≠ []) (hf : f ∈ (sharedAt s₂).S.stk d)
    (hg : g ∈ (sharedAt s₂).S.frames) (hnew : g ∉ (sharedAt s₁).S.frames) (hother : g ∉ (sharedAt s₂).S.stk d) : ¬ (sharedAt s₂).S.ancestorC g f := by
  have hk₁ := (aged_chain hP.disjoint (records_chained hr₁) (init_contentInv hP).1.kernel (records_moves hr₁)).2
  obtain ⟨ha, hk₂⟩ := aged_chain hP.disjoint (records_chained hr₂) hk₁ (records_moves hr₂)
  obtain ⟨f₀, h₀⟩ : ∃ f₀, ((sharedAt s₁).S.stk d).getLast? = some f₀ := ⟨_, List.getLast?_eq_some_getLast hd⟩
  have hlt : f₀ < (sharedAt s₁).S.nF := hk₁.1.1.1.bound f₀ (SC.mem_frames_of (List.mem_of_getLast? h₀))
  have h₀' := (ha.initial d f₀ h₀).resolve_left fun e => by rw [e] at hf; cases hf
  exact later_apart hk₂.1.1.1 h₀' hf (Nat.lt_of_lt_of_le hlt ((ha.later g hg).resolve_left hnew)) hother

/-- **A finished context has no frame again** (B7.34, third configuration; S2 C7, C8): a later execution on the same physical worker is another semantic context. Which worker executes it is an obligation on the realization. -/
theorem finished_stays (hP : InitContract P) {s₁ s₂ : RunState (Ctl Θ Empty)} (hr₁ : Run (Step P (Ext.empty Θ) m) (.running P.init) h₁ s₁) (hr₂ : Run (Step P (Ext.empty Θ) m) s₁ h₂ s₂) {d : Nat} (hd : d < (sharedAt s₁).S.C.length) (he : (sharedAt s₁).S.stk d = []) : (sharedAt s₂).S.stk d = [] :=
  (aged_chain hP.disjoint (records_chained hr₂) (aged_chain hP.disjoint (records_chained hr₁) (init_contentInv hP).1.kernel (records_moves hr₁)).2 (records_moves hr₂)).1.gone d hd he

/-- **No operation gives an authority to a frame that exists** (B7.34, first configuration; S1 §60–§75; S2 C4, C5): what a frame of another context holds after a step, it held before. An authority goes from a frame to another one at an entry and at a creation only, to the new frame. -/
theorem nothing_given {a c b f : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ a d st o w st') (hac : c ≠ a) (hf : f ∈ st.S.stk c) {z : Authority} (hz : st'.S.A[b]? = some z) (za : z.active = true) (zo : z.origin ≠ none) (zh : z.holder = .frame f) :
    ∃ y, st.S.A[b]? = some y ∧ y.active = true ∧ y.holder = .frame f := by
  have hfn := hk.1.1.1.bound f (SC.mem_frames_of hf)
  rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
  · obtain ⟨y, hy, ya⟩ := active_before hs hlt ⟨z, hz, za⟩
    exact ⟨y, hy, ya, (holder_back hs hy hz za zh).resolve_right fun h => by omega⟩
  · rcases succ_new hs hge hz with h | ⟨-, -, -, hh, -⟩
    · exact absurd h zo
    · rw [zh] at hh; cases hh
      exfalso
      have hm : (st.S.view a).top ∈ st.S.stk a := by
        have hl := SC.live_of_top_mem (SC.mem_frames_of hf)
        cases e : st.S.stk a with
        | nil => exact absurd e (hk.1.1.1.nonempty a hl)
        | cons g l => rw [SC.view_top e]; exact .head _
      exact hac (ReparentAux.stk_unique hk.1.1.1.nodup hf hm)

/-- **An O4 to the frame of its source, or to an ancestor of it, is not concerned by the check on the derivatives of the others** (B7.33, R1-M). -/
theorem homeward_orderly {X : Type} {W : Crew Θ X} {c src dst a a' : Nat} {p : Past Θ X} {st : Shared} (hh : Homeward st.S src dst) : W.Orderly c p (.transfer a src a' dst : Demand Θ) st := .inl hh

/-- A sequence of steps of any contexts from `st` to `s`, each one disciplined (B7.33: "the discipline from initialization"), for contracts and histories that can change from a step to the next one. No plan, no judgment and no acceptance is in it. -/
inductive DisciplinedSteps (Θ : Contracts) (X : Type) (st : Shared) : Shared → Prop where
  | start : DisciplinedSteps Θ X st st
  | step {s s' : Shared} {W : Crew Θ X} {p : Past Θ X} {a : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} : DisciplinedSteps Θ X st s → W.Orderly a p d s → Succ a d s o w s' → DisciplinedSteps Θ X st s'

/-- **`H-HeadLink` on the internal domain** (B7.33, F9.c): in each state that disciplined steps reach from the initialization, whatever the interleaving, each active derivative that a frame of the stack of `c` holds, the current one or a suspended one, covers only leaves of places of the current frame of `c` or of its ancestors. -/
theorem disciplined_headLink {X : Type} {Q : Program Θ X} (hP : InitContract Q) {s : Shared} (h : DisciplinedSteps Θ X Q.initShared s) : KInvCA s.S ∧ HeadLink s.S := by
  induction h with
  | start => exact ⟨(init_contentInv hP).1.kernel, headLink_init⟩
  | step _ ho hs ih =>
    have hk := lrun_kInvCA hP.disjoint (succ_trace hs).restricted.run ih.1
    exact ⟨hk, headLink_step ih.1 hk hs ho ih.2⟩

/-- **`H-HeadLink` on every execution of an accepted program** (B7.33, F9.c): from the initialization on, whatever the interleaving, each active derivative that a frame of a live context holds, the current one or a suspended one, covers only leaves of places of the current frame of this context or of its ancestors. The admission does not suppose it, and no other result here does. -/
theorem concurrent_headLink (hS : SafeConcurrent N D (Ext.empty Θ) m P) : ∀ (n : Nat) {h : Trail Θ} {σ : Config (Ctl Θ Empty)}, h.length = n → Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ) → HeadLink σ.st.S := by
  have hP := (hS.accepted fun _ => none).formed
  intro n
  induction n with
  | zero =>
    intro h σ hn hr
    cases List.eq_nil_of_length_eq_zero hn
    cases hr
    exact headLink_init
  | succ n ih =>
    intro h σ hn hr
    rcases List.eq_nil_or_concat h with rfl | ⟨h', ⟨σ₂, a⟩, rfl⟩
    · cases hn
    rw [List.concat_eq_append] at hr hn
    obtain ⟨s₁, hr₁, hr₂⟩ := hr.split
    obtain ⟨rfl, hst⟩ : s₁ = .running σ₂ ∧ Step P (Ext.empty Θ) m σ₂ a (.running σ) := by
      cases hr₂ with
      | cons h h' => cases h'; exact ⟨rfl, h⟩
    have hH := ih (by simpa using hn) hr₁
    rcases step_operation hst with ⟨e, -, -⟩ | ⟨q, dm, o, w, hq, hreq, -, hs, -, -⟩
    · rw [e]; exact hH
    · obtain ⟨ρ, -, -, ho⟩ := concurrent_orderly hS hr₁ hq hreq
      have hk : KInvCA σ₂.st.S := (aged_chain hP.disjoint (records_chained hr₁) (init_contentInv hP).1.kernel (records_moves hr₁)).2
      exact headLink_step hk (lrun_kInvCA hP.disjoint (succ_trace hs).restricted.run hk) hs ho hH

/-- **The consequence for the exercise** (B7.33, F9.c), apart: in an accepted program, a context exercises rights only on the storage of its current frame and of its ancestors. The ancestry gives no right: the converse is not said. -/
theorem concurrent_exercise (hS : SafeConcurrent N D (Ext.empty Θ) m P) (hr : Run (Step P (Ext.empty Θ) m) (.running P.init) h (.running σ)) {c x l : Nat} {md : Mode} {y : Authority} (hx : (σ.st.S.view c).ExercisableAt x md) (hy : σ.st.S.A[x]? = some y) (hl : l ∈ y.footprint) :
    Beneath σ.st.S (σ.st.S.view c).top l :=
  (concurrent_headLink hS _ rfl hr).exercised (aged_chain (hS.accepted fun _ => none).formed.disjoint (records_chained hr) (init_contentInv (hS.accepted fun _ => none).formed).1.kernel (records_moves hr)).2 hx hy hl

end

end Ern.ControlFlow
