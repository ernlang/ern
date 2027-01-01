import Ern.ControlFlow.Foreign

/-!
# The provenance of the anchors (B7.2.1, B7.2.5; P4)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.2.1, B7.2.5 (first row), B5.5.3–4, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C43.

* `Available.dec`: the availability of an anchor is decided on the state and on the represented operations of the context, the actual substitutions included;
* `available_of_cap`: what gives a context its capability on a leaf is available to it; the availability asks for one provider of each whole holder, and not for its effective mode;
* `Secluded`: a fresh authority that a frame of one context holds, with all what derives from it: nothing of it has been yielded nor stored;
* `secluded_unavailable`: no other context can attach it (P4), whatever it has done; `secluded_unexercised`: none derives from it nor ends it by an O3; `secluded_step`: these premises go through the steps of the others; the only end of it that another context can cause is that of its support, by an O13.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## The decision (B7.2.1) -/

/-- The anchor that `y` has put in the place of another one, on the finite state (decision procedure for `Rec.Substitutes`). -/
def Rec.substitutesB (c : Nat) (y : Rec Θ X) (x₀ x₁ : Nat) : Prop :=
  y.ownOp c = true ∧ y.Pops ∧ y.pre.S.flat.Active x₀ ∧ ¬ y.post.S.flat.Active x₀ ∧ Renewed y.pre y.post x₀ x₁ ∧
    ((∃ a ∈ List.range y.pre.S.A.length, Routed y.post.S y.post.L.reg c a ∧ y.pre.S.flat.org a = some x₀ ∧ y.post.S.flat.org a = some x₁) ∨
      ∃ q ∈ List.range y.post.S.P.length, OptP (y.post.S.flat.pframe q) (fun f => y.post.S.flat.Usable q ∧ f ∈ y.post.S.stk c ∧ x₀ ∈ y.pre.S.D q ∧ x₁ ∈ y.post.S.D q) False)

theorem Rec.substitutes_iff {c : Nat} {y : Rec Θ X} {x₀ x₁ : Nat} : y.Substitutes c x₀ x₁ ↔ y.substitutesB c x₀ x₁ := by
  unfold Rec.Substitutes Rec.substitutesB
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => or_congr ?_ ?_
  · refine exists_congr fun a => ⟨fun h => ⟨List.mem_range.2 ?_, h⟩, fun h => h.2⟩
    have := h.2.1
    unfold S3.org at this
    obtain ⟨z, hz, -⟩ := Option.bind_eq_some_iff.1 this
    exact lt_of_getElem? hz
  · constructor
    · rintro ⟨q, f, h₁, h₂, h₃⟩
      exact ⟨q, List.mem_range.2 h₁.lt, by rw [h₂]; exact ⟨h₁, h₃⟩⟩
    · rintro ⟨q, -, h⟩
      cases hf : y.post.S.flat.pframe q with
      | none => rw [hf] at h; exact h.elim
      | some f => rw [hf] at h; exact ⟨q, f, h.1, hf, h.2⟩

instance (y : Rec Θ X) : Decidable y.Pops := by
  unfold Rec.Pops; split <;> infer_instance

instance (st st' : Shared) (x₀ x : Nat) : Decidable (Renewed st st' x₀ x) := by unfold Renewed; infer_instance

instance (c : Nat) (y : Rec Θ X) (x₀ x₁ : Nat) : Decidable (y.substitutesB c x₀ x₁) := by
  unfold Rec.substitutesB
  refine @instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableAnd _ _ _ (@instDecidableOr _ _ ?_ ?_))))) <;> infer_instance

instance (c : Nat) (y : Rec Θ X) (x₀ x₁ : Nat) : Decidable (y.Substitutes c x₀ x₁) := decidable_of_iff _ Rec.substitutes_iff.symm

/-- The availability of `x` through at most `n` substitutions (decision procedure for `Available`). -/
def Traced (c : Nat) : Nat → Past Θ X → Shared → Nat → Prop
  | 0, _, st, x => Routed st.S st.L.reg c x
  | n + 1, h, st, x => Routed st.S st.L.reg c x ∨ ∃ i ∈ List.range h.length, OptP (h[i]?) (fun y => ∃ x₀ ∈ List.range y.pre.S.A.length, ∃ x₁ ∈ List.range y.pre.S.A.length,
      Traced c n (h.take i) y.pre x₀ ∧ y.Substitutes c x₀ x₁ ∧ Since y.post.S st.S x₁ x) False

instance Traced.dec (c : Nat) : ∀ (n : Nat) (h : Past Θ X) (st : Shared) (x : Nat), Decidable (Traced c n h st x)
  | 0, _, st, x => inferInstanceAs (Decidable (Routed st.S st.L.reg c x))
  | n + 1, h, st, x => by
    unfold Traced
    haveI : ∀ (h : Past Θ X) (st : Shared) (x : Nat), Decidable (Traced c n h st x) := Traced.dec c n
    infer_instance

/-- An anchor that has replaced another one existed with it. -/
theorem Renewed.le {st st' : Shared} {x₀ x : Nat} (h : Renewed st st' x₀ x) : x ≤ x₀ := by
  rcases List.mem_cons.1 (List.mem_of_find?_eq_some h) with rfl | hm
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (chain_lt hm)

theorem traced_available {c : Nat} : ∀ {n : Nat} {h : Past Θ X} {st : Shared} {x : Nat}, Traced c n h st x → Available c h st x
  | 0, _, _, _, h => .routed h
  | n + 1, h, st, x, ht => by
    rcases ht with ht | ⟨i, hi, ht⟩
    · exact .routed ht
    · have hi := List.mem_range.1 hi
      rw [List.getElem?_eq_getElem hi] at ht
      obtain ⟨x₀, -, x₁, -, h₁, h₂, h₃⟩ := ht
      have := Available.replaced (h₁ := h.drop (i + 1)) (traced_available h₁) h₂ h₃
      rwa [← List.drop_eq_getElem_cons hi, List.take_append_drop] at this

theorem available_traced {c : Nat} {h : Past Θ X} {st : Shared} {x : Nat} (ha : Available c h st x) : ∀ {n : Nat}, h.length ≤ n → Traced c n h st x := by
  induction ha with
  | routed hr => intro n _; cases n with
    | zero => exact hr
    | succ n => exact .inl hr
  | @replaced h₀ h₁ y st x₀ x₁ x _ hs hc ih =>
    intro n hn
    rw [List.length_append, List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      refine .inr ⟨h₀.length, List.mem_range.2 (by rw [List.length_append, List.length_cons]; omega), ?_⟩
      rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
      obtain ⟨z, hz, -⟩ := hs.2.2.1
      have hlt := lt_of_getElem? hz
      refine ⟨x₀, List.mem_range.2 hlt, x₁, List.mem_range.2 (Nat.lt_of_le_of_lt hs.2.2.2.2.1.le hlt), ?_, hs, hc⟩
      rw [List.take_left]; exact ih (by omega)

/-- **The availability of an anchor is decided** (B7.2.1), on the state and on the represented operations of the context: nothing else gives one. -/
instance Available.dec (c : Nat) (h : Past Θ X) (st : Shared) (x : Nat) : Decidable (Available c h st x) := decidable_of_iff (Traced c h.length h st x) ⟨traced_available, fun h => available_traced h (Nat.le_refl _)⟩

/-- **What gives a context its capability on a leaf is available to it** (B7.2.1; S2 C43): one authority attributed to it allows it, and each holder of its chain has one provider that covers it whole. The effective mode is not asked for by the availability: the converse fails for a route that a descendant suspends. -/
theorem available_of_cap {st : Shared} {c l : Nat} (h : cap st.S st.L.reg c l ≠ none) {past : Past Θ X} : ∃ x m, CapAttr st.S st.L.reg c x m ∧ Access.Allows (effective st.S.flat x l) m ∧ Available c past st x := by
  obtain ⟨m, x, -, hx, he⟩ := cap_present h
  exact ⟨x, m, hx, he, .routed (routed_of_capAttr hx)⟩

/-! ## A secluded authority (B7.2.5, first row) -/

/-- **The authority `x` is secluded in the context `c`** (B7.2.5, "fresh frame-confined authority"): it is active, a frame of `c` holds it, and so does a frame of `c` each active authority that derives from it. Nothing of it has been yielded to another context, nor stored in a place. -/
structure Secluded (S : SC) (c x : Nat) : Prop where
  held : ∃ y f, S.A[x]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ f ∈ S.stk c
  kept : ∀ (b : Nat) (z : Authority), S.A[b]? = some z → z.active = true → x ∈ S.flat.ancs b → ∃ f ∈ S.stk c, z.holder = .frame f

section
variable {S : SC} {a c x : Nat}

/-- What derives from it, itself included, is held by a frame of `c`. -/
theorem Secluded.holder (h : Secluded S c x) {b : Nat} {z : Authority} (hz : S.A[b]? = some z) (za : z.active = true) (hb : b = x ∨ x ∈ S.flat.ancs b) : ∃ f ∈ S.stk c, z.holder = .frame f := by
  rcases hb with rfl | hb
  · obtain ⟨y, f, hy, -, yh, hf⟩ := h.held
    cases hz.symm.trans hy; exact ⟨f, hf, yh⟩
  · exact h.kept b z hz za hb

/-- **No other context reaches it** (B7.2.1; S2 C43), nor what derives from it. -/
theorem Secluded.unrouted (h : Secluded S c x) (hnd : S.frames.Nodup) (hac : a ≠ c) {reg : SyncReg} {b : Nat} (hr : Routed S reg a b) : ¬ (b = x ∨ x ∈ S.flat.ancs b) := fun hb => by
  cases hr with
  | base _ hy ya yh hf =>
    obtain ⟨g, hg, e⟩ := h.holder hy ya hb
    rw [yh] at e; cases e
    exact hac (ReparentAux.stk_unique hnd hf hg)
  | held _ hy ya yh =>
    obtain ⟨g, hg, e⟩ := h.holder hy ya hb
    rw [yh] at e; cases e

/-- The current frame that holds an active authority is in the stack of its context (S1 §42, §49.8; S2 C2). -/
theorem top_held (hk : KInvCA S) {b : Nat} {z : Authority} (hz : S.A[b]? = some z) (za : z.active = true) (zh : z.holder = .frame (S.view a).top) : (S.view a).top ∈ S.stk a := by
  have hl := hk.1.1.2.holders b z hz za
  rw [zh] at hl
  have hlive : S.Live a := Decidable.byContradiction fun hn => by rw [SC.view_top_dead hn] at hl; exact SC.noFrame_not_mem hl
  cases e : S.stk a with
  | nil => exact absurd e (hk.1.1.1.nonempty a hlive)
  | cons f l => rw [SC.view_top e]; exact .head _

/-- **No other context exercises it** (S1 §43), nor what derives from it. -/
theorem Secluded.unexercised (h : Secluded S c x) (hk : KInvCA S) (hac : a ≠ c) {b : Nat} {m : Mode} (hx : (S.view a).ExercisableAt b m) : ¬ (b = x ∨ x ∈ S.flat.ancs b) := fun hb => by
  cases hx with
  | base hy ya _ yh =>
    obtain ⟨g, hg, e⟩ := h.holder hy ya hb
    have htop := top_held hk hy ya yh
    rw [yh] at e; cases e
    exact hac (ReparentAux.stk_unique hk.1.1.1.nodup htop hg)
  | held hy ya _ yh =>
    obtain ⟨g, hg, e⟩ := h.holder hy ya hb
    rw [yh] at e; cases e

/-- A chain is cut by a first surviving authority: what is above it was in the chain (S1 §41, §73.4). -/
theorem renewed_above (hw : WF3 S.flat) {p : Nat → Prop} [DecidablePred p] {x₀ x₁ : Nat} (h : (x₀ :: S.flat.ancs x₀).find? (fun z => decide (p z)) = some x₁) {x : Nat} (hx : x₁ = x ∨ x ∈ S.flat.ancs x₁) : x₀ = x ∨ x ∈ S.flat.ancs x₀ := by
  have hm := List.mem_of_find?_eq_some h
  rcases List.mem_cons.1 hm with rfl | hm
  · exact hx
  · rcases hx with rfl | hx
    · exact .inr hm
    · obtain ⟨l, l', e⟩ := List.append_of_mem hm
      have : l' = S.flat.ancs x₁ := ancs_suffix hw e
      rw [e, this]; exact .inr (List.mem_append_right _ (.tail _ hx))

end

/-- Any step of any context, or none. -/
def AnyStep (Θ : Contracts) (s s' : Shared) : Prop := s' = s ∨ ∃ (b : Nat) (d : Demand Θ) (o : Obs) (w : Edge × Option LVal), Succ b d s o w s'

/-- An operation of a history on actual states, and what the later steps have left of the chains (S1 §41, §73.4). -/
theorem paced_split (hdd : DDSound Θ.ks.toK) {st₀ st : Shared} {h : Past Θ X} (hp : Paced (AnyStep Θ) st₀ h st) (hk : KInvCA st₀.S) :
    KInvCA st.S ∧ ∀ h₀ (y : Rec Θ X) h₁, h = h₀ ++ y :: h₁ → Paced (AnyStep Θ) st₀ h₀ y.pre ∧ KInvCA y.pre.S ∧ KInvCA y.post.S ∧ y.Genuine ∧ Chains y.post st := by
  induction hp with
  | start => exact ⟨hk, fun h₀ y h₁ e => by cases h₀ <;> cases e⟩
  | wait _ hm ih =>
    obtain ⟨k₁, k₂⟩ := ih
    rcases hm with rfl | ⟨b, d, o, w, hs⟩
    · exact ⟨k₁, k₂⟩
    · have k₁' := lrun_kInvCA hdd (succ_trace hs).restricted.run k₁
      refine ⟨k₁', fun h₀ y h₁ e => ?_⟩
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k₂ h₀ y h₁ e
      exact ⟨g₁, g₂, g₃, g₄, g₅.step k₁ k₁' hs⟩
  | @done h r hg hp ih =>
    obtain ⟨k₁, k₂⟩ := ih
    obtain ⟨b, d, o, w, -, hs⟩ := id hg
    have k₁' := lrun_kInvCA hdd (succ_trace hs).restricted.run k₁
    refine ⟨k₁', fun h₀ y h₁ e => ?_⟩
    rcases List.eq_nil_or_concat h₁ with rfl | ⟨h₂, z, rfl⟩
    · obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      cases e'; exact ⟨hp, k₁, k₁', hg, .refl k₁'⟩
    · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at e
      obtain ⟨rfl, e'⟩ := List.append_inj' e rfl
      cases e'
      obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k₂ h₀ y h₂ rfl
      exact ⟨g₁, g₂, g₃, g₄, g₅.step k₁ k₁' hs⟩

/-- **No other context can attach it** (B7.2.1; B7.2.5; P4): whatever the operations of `a` have been, ends of its frames and actual substitutions included, neither `x` nor anything that derives from it is available to `a`, if `x` was secluded in `c` at each of these operations, or did not exist yet. No remote summary of the attachments
is needed for this exclusion. -/
theorem secluded_unavailable (hdd : DDSound Θ.ks.toK) {a c x : Nat} (hac : a ≠ c) {h : Past Θ X} {st₀ st : Shared} (hk : KInvCA st₀.S) (hp : Paced (AnyStep Θ) st₀ h st) (hs : Secluded st.S c x ∨ st.S.A.length ≤ x) (hh : ∀ y ∈ h, Secluded y.pre.S c x ∨ y.pre.S.A.length ≤ x) {b : Nat}
    (ha : Available a h st b) : ¬ (b = x ∨ x ∈ st.S.flat.ancs b) := by
  induction ha with
  | @routed h st b hr =>
    have hk' := (paced_split hdd hp hk).1
    rcases hs with hs | hs
    · exact hs.unrouted hk'.1.1.1.nodup hac hr
    · obtain ⟨z, hz, -⟩ := hr.active
      have hbl : b < st.S.A.length := lt_of_getElem? hz
      rintro (rfl | hb)
      · omega
      · have := chain_lt hb; omega
  | @replaced h₀ h₁ y st x₀ x₁ b _ hsu hc ih =>
    obtain ⟨-, k₂⟩ := paced_split hdd hp hk
    obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k₂ h₀ y h₁ rfl
    have ih := ih g₁ (hh y (List.mem_append_right _ (.head _))) fun z hz => hh z (List.mem_append_left _ hz)
    obtain ⟨-, -, hact, -, hren, -⟩ := hsu
    obtain ⟨d', d, o, w, -, hs'⟩ := g₄
    have hlt : x₀ < y.pre.S.A.length := let ⟨_, hz, _⟩ := hact; lt_of_getElem? hz
    have hlt₁ : x₁ < y.pre.S.A.length := Nat.lt_of_le_of_lt hren.le hlt
    have hact₁ : y.post.S.flat.Active x₁ := of_decide_eq_true (List.find?_some (p := fun z => decide (y.post.S.flat.Active z)) hren)
    have hactb : st.S.flat.Active b := of_decide_eq_true (List.find?_some (p := fun z => decide (st.S.flat.Active z)) hc)
    have hb₁ : b ≤ x₁ := by
      rcases List.mem_cons.1 (List.mem_of_find?_eq_some hc) with rfl | hm
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (chain_lt hm)
    have hlen : y.pre.S.A.length ≤ y.post.S.A.length := (lrun_counted (succ_trace hs').restricted.run).1.auths
    intro hb
    have h₁ : b = x ∨ x ∈ y.post.S.flat.ancs b := hb.imp_right fun hm => by
      rw [g₅.chain b (by omega) hactb] at hm; exact (List.mem_filter.1 hm).1
    have h₂ : x₁ = x ∨ x ∈ y.post.S.flat.ancs x₁ := renewed_above g₃.1.1.2 hc h₁
    have h₃ : x₁ = x ∨ x ∈ y.pre.S.flat.ancs x₁ := h₂.imp_right fun hm => by
      rw [ancs_survive g₂ g₃ hs' hlt₁ hact₁] at hm; exact (List.mem_filter.1 hm).1
    exact ih (renewed_above g₂.1.1.2 hren h₃)

/-- **A disciplined O5 of another context does not attach it** (B7.2.1; B7.2.5, first row), nor anything that derives from it. -/
theorem secluded_unattached (hdd : DDSound Θ.ks.toK) {W : Crew Θ X} {a c x : Nat} (hac : a ≠ c) {h : Past Θ X} {st₀ st : Shared} (hk : KInvCA st₀.S) (hp : Paced (AnyStep Θ) st₀ h st) (hs : Secluded st.S c x) (hh : ∀ y ∈ h, Secluded y.pre.S c x ∨ y.pre.S.A.length ≤ x)
    {e q b : Nat} (hd : W.Orderly a h (.depend e q b) st) : ¬ (b = x ∨ x ∈ st.S.flat.ancs b) := secluded_unavailable hdd hac hk hp (.inl hs) hh hd

section
variable {a c x : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- **No legal request of another context derives from it nor ends it by an O3** (S1 §60–§62; B7.2.5). -/
theorem secluded_untaken (hk : KInvCA st.S) (hs : Secluded st.S c x) (hac : a ≠ c) (hl : Legal a d st) {b : Nat} (hb : b = x ∨ x ∈ st.S.flat.ancs b) : ¬ d.Names b ∧ ¬ d.Derives b := by
  have hpre := hl.1
  -- what the current frame holds is not it, and what it exercises neither
  have frame : ∀ {z : Authority}, st.S.A[b]? = some z → z.active = true → z.holder ≠ .frame (st.S.view a).top := fun hz za e => by
    obtain ⟨g, hg, e'⟩ := hs.holder hz za hb
    have htop := top_held hk hz za e
    rw [e] at e'; cases e'
    exact hac (ReparentAux.stk_unique hk.1.1.1.nodup htop hg)
  have exer : ∀ {m}, ¬ (st.S.view a).ExercisableAt b m := fun hx => hs.unexercised hk hac hx hb
  have right : ∀ {z : Authority}, st.S.A[b]? = some z → z.active = true → ¬ HolderRight (st.S.view a) z.holder := fun hz za h => by
    obtain ⟨g, hg, e'⟩ := hs.holder hz za hb
    rw [e'] at h
    exact frame hz za (by rw [e']; exact congrArg Holder.frame h)
  have given : ∀ {ps : List Nat}, (∀ a' ∈ ps, OptP ((st.S.view a).A[a']?) (fun y => y.active = true ∧ y.holder = .frame (st.S.view a).top ∧ y.origin ≠ none) False) → b ∉ ps := fun hp hm => by
    have := hp b hm
    cases hz : (st.S.view a).A[b]? with
    | none => rw [hz] at this; exact this
    | some z => rw [hz] at this; exact frame hz this.1 this.2.1
  have ended : ReleasePre (st.S.view a) b → False := fun h => by
    obtain ⟨z, hz, za⟩ := h.active
    have := h.holderRight
    rw [show (st.S.view a).A[b]? = some z from hz] at this
    exact right hz za this
  cases d with
  | derive | split | bootDerive => exact ⟨fun e => by cases e; exact exer hpre.exercisable, fun e => by cases e; exact exer hpre.exercisable⟩
  | release => exact ⟨fun e => by cases e; exact ended hpre, id⟩
  | install =>
    refine ⟨fun e => ?_, id⟩
    cases e
    have := hpre.derivedHeld
    cases hz : (st.S.view a).A[b]? with
    | none => rw [hz] at this; exact this
    | some z => rw [hz] at this; exact frame hz this.1 this.2.2
  | enter | bootEnter => exact ⟨given hpre.params, id⟩
  | launch ps s vs =>
    refine ⟨?_, id⟩
    have hpre : LaunchPre Θ.ks.toK st.S a ps (s.at st.S.P.length) (boards st.S vs) := hpre
    cases hv : boards st.S vs with
    | nil => rw [hv] at hpre; exact given hpre.params
    | cons v vs => rw [hv] at hpre; exact given hpre.params
  | mutex op =>
    cases op with
    | unlock m g =>
      refine ⟨fun e => ?_, id⟩
      subst e
      have hpre : OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => UnlockPre Θ.L st.S st.L.reg a i ∧ (st.L.reg[i]?).bind (·.grant) = some g.1) False := hpre
      cases hi : lockAt Θ.L st.S st.L.reg m.2 with
      | none => rw [hi] at hpre; exact hpre
      | some i =>
        rw [hi] at hpre
        obtain ⟨⟨e, g', he, -, hg, hr, -⟩, hg'⟩ := hpre
        rw [he] at hg'
        cases (show e.grant = some g.1 from hg').symm.trans hg
        exact ended hr
    | _ => exact ⟨id, id⟩
  | _ => exact ⟨id, id⟩

/-- **What a step creates derives from what its context exercises, or from what a mutex stores** (S1 §60, §61, §71, §72; S2 C4, C15): a new authority is a root, or the current frame of the acting context holds it, and its origin is exercised by this frame, or, for the grant of an acquisition, is in the slot of the value. -/
theorem succ_new (hs : Succ a d st o w st') {b : Nat} {z : Authority} (hb : st.S.A.length ≤ b) (hz : st'.S.A[b]? = some z) : z.origin = none ∨ ∃ s, z.origin = some s ∧ ((∃ m, (st.S.view a).ExercisableAt s m) ∨ ∃ m sh, d = .mutex (.acquire m sh) ∧ guardOf Θ.L st.S m.2 = some s) ∧ z.holder = .frame (st.S.view a).top ∧ st'.S.C = st.S.C := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have grown : st'.S.A.length = st.S.A.length → False := fun e => by have := lt_of_getElem? hz; omega
  have append : ∀ l : List Authority, st'.S.A = st.S.A ++ l → (∀ z ∈ l, z.origin = none ∨ ∃ s, z.origin = some s ∧ ((∃ m, (st.S.view a).ExercisableAt s m) ∨ ∃ m sh, d = .mutex (.acquire m sh) ∧ guardOf Θ.L st.S m.2 = some s) ∧ z.holder = .frame (st.S.view a).top ∧ st'.S.C = st.S.C) →
      z.origin = none ∨ ∃ s, z.origin = some s ∧ ((∃ m, (st.S.view a).ExercisableAt s m) ∨ ∃ m sh, d = .mutex (.acquire m sh) ∧ guardOf Θ.L st.S m.2 = some s) ∧ z.holder = .frame (st.S.view a).top ∧ st'.S.C = st.S.C := fun l e hl => by
    rw [e, List.getElem?_append_right hb] at hz; exact hl z (List.mem_of_getElem? hz)
  have same : st'.S.A = st.S.A → z.origin = none ∨ ∃ s, z.origin = some s ∧ ((∃ m, (st.S.view a).ExercisableAt s m) ∨ ∃ m sh, d = .mutex (.acquire m sh) ∧ guardOf Θ.L st.S m.2 = some s) ∧ z.holder = .frame (st.S.view a).top ∧ st'.S.C = st.S.C := fun e => (grown (by rw [e])).elim
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S a ps ls₀ → st'.S = enterEffC st.S a ps ls₀ → z.origin = none := by
    intro ps ls₀ hpre e
    have he := enterEffC_effect hpre
    rw [← e] at he
    exact (he.roots b z hb hz).2.1
  have ended : st'.S.A = (exitEff (st.S.view a)).A → z.origin = none ∨ ∃ s, z.origin = some s ∧ ((∃ m, (st.S.view a).ExercisableAt s m) ∨ ∃ m sh, d = .mutex (.acquire m sh) ∧ guardOf Θ.L st.S m.2 = some s) ∧ z.holder = .frame (st.S.view a).top ∧ st'.S.C = st.S.C := fun e => (grown (by rw [e]; show (mapI _ 0 _).length = _; rw [length_mapI]; rfl)).elim
  have released : ∀ x, st'.S.A = (releaseEff (st.S.view a) x).A → z.origin = none ∨ ∃ s, z.origin = some s ∧ ((∃ m, (st.S.view a).ExercisableAt s m) ∨ ∃ m sh, d = .mutex (.acquire m sh) ∧ guardOf Θ.L st.S m.2 = some s) ∧ z.holder = .frame (st.S.view a).top ∧ st'.S.C = st.S.C := fun x e => (grown (by
    rw [e]; unfold releaseEff
    split
    · exact List.length_set ..
    · rfl)).elim
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact same (by rw [hS]; rfl)
  | cas => exact same (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl))
  | launch ps s vs =>
    rw [hS] at hz
    rcases launch_auth hz with ⟨y, hy, -⟩ | ⟨-, hr⟩
    · exact absurd (lt_of_getElem? hy) (Nat.not_lt.2 hb)
    · exact .inl hr.origin
  | mutex op =>
    cases op with
    | create | recover => exact same (by rw [hS]; rfl)
    | unlock m g => exact released g.1 (by rw [hS]; rfl)
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact same (by rw [hS]; simp only [effS, hg])
      | some g =>
        refine append [_] (by rw [hS]; simp only [effS, hg]; rfl) fun z hz => ?_
        rw [List.mem_singleton.1 hz]; exact .inr ⟨g, rfl, .inr ⟨m, s, rfl, hg⟩, rfl, by rw [hS]; simp only [effS, hg]; rfl⟩
  | finish => exact ended (by rw [hS]; rfl)
  | derive x p md | bootDerive x p md =>
    refine append [_] (by rw [hS]; rfl) fun z hz => ?_
    rw [List.mem_singleton.1 hz]; exact .inr ⟨x, rfl, .inl ⟨_, hpre.exercisable⟩, rfl, by rw [hS]; rfl⟩
  | split x p rs =>
    refine append _ (by rw [hS]; rfl) fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; exact .inr ⟨x, rfl, .inl ⟨_, hpre.exercisable⟩, rfl, by rw [hS]; rfl⟩
  | alloc pr ow s =>
    refine append _ (by rw [hS]; rfl) fun z hz => ?_
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hz; exact .inl rfl
  | release x => exact released x (by rw [hS]; rfl)
  | install x b' p => exact (grown (by
      rw [hS]; show (storeEff (st.S.view a) x p).A.length = _; unfold storeEff
      split
      · exact List.length_set ..
      · rfl)).elim
  | transfer => exact (grown (by rw [hS]; exact List.length_map ..)).elim
  | endV p | free p => exact (grown (by rw [hS]; exact (List.length_map ..).trans (List.length_map ..))).elim
  | bootEnter ps ls₀ => exact .inl (entered hpre hS)
  | enter ps s => exact .inl (entered hpre hS)
  | bootExit | exit => exact ended (by rw [hS]; rfl)

/-- **A secluded authority goes through every step of another context** (B7.2.5, first row; S1 §60–§75; S2 C4–C8, C16, C17), with its seclusion: the other one neither ends it, nor derives from it, nor takes what derives from it. It asks for no discipline of the other. As long as it covers a leaf, an O13 of another context cannot free this
storage either: it would need to exercise a descendant of it. Its support can die with its own frame only, or by its own context. -/
theorem secluded_step (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hac : a ≠ c) (hx : Secluded st.S c x) : Secluded st'.S c x := by
  obtain ⟨y, f, hy, ya, yh, hf⟩ := hx.held
  have hstk := foreign_stack hk hs (Ne.symm hac) (fun e => by rw [e] at hf; cases hf)
  have free : ∀ {g : Nat}, (∃ m, (st.S.view a).ExercisableAt g m) → ¬ (g = x ∨ x ∈ st.S.flat.ancs g) := fun ⟨_, h⟩ => hx.unexercised hk hac h
  have stays : ∀ {b f : Nat} {z : Authority}, st.S.A[b]? = some z → z.active = true → z.holder = .frame f → f ∈ st.S.stk c → (b = x ∨ x ∈ st.S.flat.ancs b) → ∃ z', st'.S.A[b]? = some z' ∧ z'.active = true ∧ z'.holder = z.holder := fun {b f z} hz za zh hf hb => by
    rcases foreign_held hk hs (Ne.symm hac) hz za zh hf with h | ⟨-, p, b', g, -, -, hg, hm⟩
    · exact h
    · refine absurd ?_ (free ⟨_, hg.2.1⟩)
      rcases hb with rfl | hb
      · exact .inr hm
      · obtain ⟨l, l', e⟩ := List.append_of_mem hm
        rw [e, ancs_suffix hk.1.1.2 e]; exact .inr (List.mem_append_right _ (.tail _ hb))
  refine ⟨?_, fun b z' hz' za' hb => ?_⟩
  · obtain ⟨z, hz, za, zh⟩ := stays hy ya yh hf (.inl rfl)
    exact ⟨z, f, hz, za, zh.trans yh, by rw [hstk]; exact hf⟩
  · rw [hstk]
    rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
    · obtain ⟨z, hz, za⟩ := active_before hs hlt ⟨z', hz', za'⟩
      rw [ancs_survive hk hk' hs hlt ⟨z', hz', za'⟩] at hb
      have hb := (List.mem_filter.1 hb).1
      obtain ⟨g, hg, zh⟩ := hx.holder hz za (.inr hb)
      obtain ⟨z₂, h₁, -, h₃⟩ := stays hz za zh hg (.inr hb)
      cases (show st'.S.A[b]? = some z' from hz').symm.trans h₁
      exact ⟨g, hg, h₃.trans zh⟩
    · exfalso
      rcases succ_new hs hge hz' with ho | ⟨s, ho, hsrc, -, -⟩
      · rw [show st'.S.flat.ancs b = [] from chain_none (by unfold S3.org; rw [show st'.S.flat.A[b]? = some z' from hz']; exact ho)] at hb; cases hb
      · have horg : st'.S.flat.org b = some s := by unfold S3.org; rw [show st'.S.flat.A[b]? = some z' from hz']; exact ho
        rw [show st'.S.flat.ancs b = s :: st'.S.flat.ancs s from chain_cons horg (hk'.1.1.2.origins b z' s hz' ho)] at hb
        have hsrc := hsrc.imp_right fun ⟨_, _, _, h⟩ => guardOf_stored h
        have hsa : st.S.flat.Active s := by
          rcases hsrc with ⟨m, h⟩ | ⟨l, y₀, h₁, h₂, -⟩
          · cases h with
            | base h₁ h₂ => exact ⟨_, h₁, h₂⟩
            | held h₁ h₂ => exact ⟨_, h₁, h₂⟩
          · exact ⟨y₀, h₁, h₂⟩
        obtain ⟨zs, hzs, zsa⟩ := hsa
        have hs' : st'.S.flat.Active s := (hk'.1.2.1.1.2.1 b z' s hz' ho).elim fun v hv => ⟨v, hv.1, hv.2.2.2 za'⟩
        have hb : s = x ∨ x ∈ st.S.flat.ancs s := by
          rcases List.mem_cons.1 hb with rfl | hb
          · exact .inl rfl
          · rw [ancs_survive hk hk' hs (lt_of_getElem? hzs) hs'] at hb; exact .inr (List.mem_filter.1 hb).1
        rcases hsrc with h | ⟨l, y₀, h₁, -, -, h₄⟩
        · exact free h hb
        · obtain ⟨g, -, e⟩ := hx.holder hzs zsa hb
          cases (show st.S.A[s]? = some zs from hzs).symm.trans h₁
          rw [e] at h₄; cases h₄

/-- **At its O1 an authority is secluded in its context** (B7.2.5, first row; S1 §60): its identity is fresh, and the current frame holds it. -/
theorem secluded_fresh (hk : KInvCA st.S) (hk' : KInvCA st'.S) {e p : Nat} {m : Mode} (hs : Succ c (.derive e p m : Demand Θ) st o w st') : Secluded st'.S c st.S.A.length := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hA : st'.S.A = st.S.A ++ [⟨m, some e, region st.S p, .frame (st.S.view c).top, true⟩] := by rw [hS]; rfl
  have hstk : st'.S.stk c = st.S.stk c := succ_stk hk hs c
  have hnew : st'.S.A[st.S.A.length]? = some ⟨m, some e, region st.S p, .frame (st.S.view c).top, true⟩ := by rw [hA, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
  have htop : (st.S.view c).top ∈ st.S.stk c := by
    have ht : (st'.S.view c).top = (st.S.view c).top := by
      cases e' : st.S.stk c with
      | nil => exact absurd e' (hk.1.1.1.nonempty c (SC.live_of_exercisable hpre.exercisable))
      | cons f l => rw [SC.view_top e', SC.view_top (hstk.trans e')]
    have := top_held (a := c) hk' hnew rfl (by rw [ht])
    rwa [ht, hstk] at this
  refine ⟨⟨_, _, hnew, rfl, rfl, by rw [hstk]; exact htop⟩, fun b z hz _ hm => ?_⟩
  have h₁ := chain_lt hm
  have h₂ := lt_of_getElem? hz
  rw [hA, List.length_append] at h₂
  exact absurd h₁ (Nat.not_lt.2 (Nat.le_of_lt_succ h₂))

/-- The request gives to another context, or stores in a place, an authority that derives from `x`, itself included (B7.2.5, second row): its seclusion ends there. -/
def Demand.Exposes (S : SC) (x : Nat) : Demand Θ → Prop
  | .launch ps _ _ => ∃ b ∈ ps, b = x ∨ x ∈ S.flat.ancs b
  | .install b _ _ => b = x ∨ x ∈ S.flat.ancs b
  | _ => False

/-- **What the own step of a context leaves of an authority that one of its frames holds** (S1 §60–§75; S2 C4–C7, C15–C17): if it is still active, a frame of the context still holds it, unless the step yields it to a created context or stores it. -/
theorem own_held (hk : KInvCA st.S) (hs : Succ c d st o w st') {b f : Nat} {z z' : Authority} (hz : st.S.A[b]? = some z) (zh : z.holder = .frame f) (hf : f ∈ st.S.stk c) (hz' : st'.S.A[b]? = some z') (za' : z'.active = true)
    (hl : ∀ ps s vs, d = .launch ps s vs → b ∉ ps) (hi : ∀ a p, d ≠ .install b a p) : ∃ g ∈ st'.S.stk c, z'.holder = .frame g := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hlt := lt_of_getElem? hz
  have hstk := succ_stk hk hs
  have hnd := hk.1.1.1.nodup
  have keep : (∀ e, st'.S.stk e = st.S.stk e) → z'.holder = z.holder → ∃ g ∈ st'.S.stk c, z'.holder = .frame g := fun h e => ⟨f, by rw [h]; exact hf, e.trans zh⟩
  have quiet : st'.S.A = st.S.A → z'.holder = z.holder := fun e => by rw [e, hz] at hz'; cases hz'; rfl
  have grown : ∀ {l : List Authority}, st'.S.A = st.S.A ++ l → z'.holder = z.holder := fun e => by rw [e, List.getElem?_append_left hlt, hz] at hz'; cases hz'; rfl
  have mapped : ∀ {g : Authority → Authority}, st'.S.A = st.S.A.map g → (g z).holder = z.holder → z'.holder = z.holder := fun e hg => by
    rw [e, List.getElem?_map, hz] at hz'; cases hz'; exact hg
  have set : ∀ {x : Nat} {y : Authority}, st'.S.A = st.S.A.set x y → (x = b → y.holder = z.holder) → z'.holder = z.holder := fun {x y} e hy => by
    rw [e] at hz'
    by_cases h : x = b
    · subst h; rw [List.getElem?_set_self hlt] at hz'; cases hz'; exact hy rfl
    · rw [List.getElem?_set_ne h, hz] at hz'; cases hz'; rfl
  have released : ∀ {x}, st'.S.A = (releaseEff (st.S.view c) x).A → z'.holder = z.holder := fun {x} e => by
    cases hx : (st.S.view c).A[x]? with
    | none => exact quiet (e.trans (by unfold releaseEff; rw [hx]; rfl))
    | some y => exact set (e.trans (by rw [releaseEff_eq hx]; rfl)) fun h => by subst h; cases (show st.S.A[x]? = some y from hx).symm.trans hz; rfl
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S c ps ls₀ → st'.S = enterEffC st.S c ps ls₀ → (∀ e, st'.S.stk e = if e = c then st.S.nF :: st.S.stk c else st.S.stk e) → ∃ g ∈ st'.S.stk c, z'.holder = .frame g := fun {ps ls₀} hpre e hst => by
    have he := enterEffC_effect hpre
    rw [← e] at he
    rw [hst, ite_eq_left rfl]
    by_cases hb : b ∈ ps
    · obtain ⟨z₀, hz₀, hz₁⟩ := he.yielded b hb
      rw [hz'] at hz₁; cases hz₁; exact ⟨_, .head _, rfl⟩
    · rw [he.others b hlt hb, hz] at hz'; cases hz'; exact ⟨f, .tail _ hf, zh⟩
  have left : ∀ {g : Nat}, ReparentAux.Pop st.S st'.S c ((st.S.stk c).headD 0) g → st'.S.A = (exitEff (st.S.view c)).A → ∃ g ∈ st'.S.stk c, z'.holder = .frame g := fun hp e => by
    rw [e] at hz'
    obtain ⟨z₀, hz₀, rfl⟩ := exit_get (s := st.S.view c) hz'
    cases (show st.S.A[b]? = some z₀ from hz₀).symm.trans hz
    have hsv := exitG_active za'
    have hh : (exitG (st.S.view c) (st.S.view c).F.tail b z).holder = z.holder := by unfold exitG; split <;> first | rfl | (split <;> rfl)
    refine ⟨f, ?_, hh.trans zh⟩
    unfold Survives at hsv
    rw [show (st.S.view c).A[b]? = some z from hz₀] at hsv
    have hfl : HolderLive { st.S.view c with F := (st.S.view c).F.tail } z.holder := hsv.2
    rw [zh] at hfl
    have hne := ((ReparentAux.Pop.mem_frames hnd hp).1 ((ReparentAux.Pop.view_tail hnd hp).1 hfl)).2
    rw [hp.stk, ite_eq_left rfl]
    cases e' : st.S.stk c with
    | nil => rw [e'] at hf; cases hf
    | cons g₀ l =>
      rw [e'] at hf hne
      exact (List.mem_cons.1 hf).resolve_left fun h => hne h
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact keep hstk (quiet (by rw [hS]; rfl))
  | cas => exact keep hstk (quiet (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)))
  | launch ps s vs =>
    have hc : c ≠ st.S.C.length := fun e => by
      unfold SC.stk at hf; rw [List.getElem?_eq_none (by omega)] at hf; cases hf
    rw [hS] at hz'
    rcases launch_auth hz' with ⟨y, hy, -, ⟨hm, -⟩ | ⟨-, hr⟩⟩ | ⟨hge, -⟩
    · exact absurd hm (hl ps s vs rfl)
    · cases hy.symm.trans hz
      rw [zh] at hr
      exact ⟨f, by rw [hstk c hc]; exact hf, hr.frame⟩
    · omega
  | mutex op =>
    cases op with
    | create | recover => exact keep hstk (quiet (by rw [hS]; rfl))
    | unlock m g => exact keep hstk (released (x := g.1) (by rw [hS]; rfl))
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact keep hstk (quiet (by rw [hS]; simp only [effS, hg]))
      | some g => exact keep hstk (grown (l := [_]) (by rw [hS]; simp only [effS, hg]; rfl))
  | finish =>
    have hpar : st.S.ctxParent c ≠ none := fun e => by have := hpre.hasParent; rw [e] at this; exact this
    exact left (by rw [hS]; exact termEffC_pop hnd hpre.initialOnly hpar) (by rw [hS]; rfl)
  | derive | bootDerive | split | alloc => exact keep hstk (grown (by rw [hS]; rfl))
  | release x => exact keep hstk (released (x := x) (by rw [hS]; rfl))
  | install x a p =>
    refine keep hstk ?_
    have hA : st'.S.A = (storeEff (st.S.view c) x p).A := by rw [hS]; rfl
    cases hx : (st.S.view c).A[x]? with
    | none => exact quiet (hA.trans (by unfold storeEff; rw [hx]; rfl))
    | some y => exact set (hA.trans (by unfold storeEff; rw [hx]; rfl)) fun e => absurd rfl (hi a p ∘ fun h => by subst e; exact h)
  | transfer a src a' dst => exact keep hstk (mapped (by rw [hS]; rfl) (by split <;> first | rfl | (rename_i h; rw [zh] at h; cases h)))
  | endV p => exact keep hstk (mapped (by rw [hS]; exact List.map_map ..) (by dsimp only [Function.comp_apply]; split <;> split <;> rfl))
  | free p => exact keep hstk (mapped (by rw [hS]; exact List.map_map ..) (by dsimp only [Function.comp_apply]; split <;> split <;> rfl))
  | bootEnter ps ls₀ => exact entered hpre hS hstk.2
  | enter ps s => exact entered hpre hS hstk.2
  | bootExit | exit => exact left (exitEffC_pop hnd hpre.hasCaller |> fun h => by rw [hS]; exact h) (by rw [hS]; rfl)

/-- **The operations of its own context keep it secluded** (B7.2.5) as long as it is active, but for the yield to a created context and the storage of what derives from it. A yield to a nested call stays in the context. -/
theorem secluded_own (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hx : Secluded st.S c x) (hd : ¬ d.Exposes st.S x) (ha : st'.S.flat.Active x) : Secluded st'.S c x := by
  have stays : ∀ {b : Nat} {z z' : Authority}, st.S.A[b]? = some z → st'.S.A[b]? = some z' → z'.active = true → (∃ f ∈ st.S.stk c, z.holder = .frame f) → (b = x ∨ x ∈ st.S.flat.ancs b) → ∃ f ∈ st'.S.stk c, z'.holder = .frame f := fun hz hz' za' ⟨f, hf, zh⟩ hb =>
    own_held hk hs hz zh hf hz' za' (fun ps s vs e hm => hd (by subst e; exact ⟨_, hm, hb⟩)) fun a p e => hd (by subst e; exact hb)
  obtain ⟨y, f, hy, ya, yh, hf⟩ := hx.held
  refine ⟨?_, fun b z' hz' za' hb => ?_⟩
  · obtain ⟨z, hz, za⟩ := ha
    obtain ⟨g, hg, e⟩ := stays hy hz za ⟨f, hf, yh⟩ (.inl rfl)
    exact ⟨z, g, hz, za, e, hg⟩
  · rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
    · obtain ⟨z, hz, za⟩ := active_before hs hlt ⟨z', hz', za'⟩
      rw [ancs_survive hk hk' hs hlt ⟨z', hz', za'⟩] at hb
      have hb := (List.mem_filter.1 hb).1
      exact stays hz hz' za' (hx.holder hz za (.inr hb)) (.inr hb)
    · rcases succ_new hs hge hz' with ho | ⟨s, ho, -, hh, hC⟩
      · rw [show st'.S.flat.ancs b = [] from chain_none (by unfold S3.org; rw [show st'.S.flat.A[b]? = some z' from hz']; exact ho)] at hb; cases hb
      · -- a new derivative is held by the frame that was current, which is still in the stack
        refine ⟨_, ?_, hh⟩
        rw [show st'.S.stk c = st.S.stk c from by unfold SC.stk; rw [hC]]
        cases e' : st.S.stk c with
        | nil => rw [e'] at hf; cases hf
        | cons g l => rw [SC.view_top e']; exact .head _

end

end Ern.ControlFlow
