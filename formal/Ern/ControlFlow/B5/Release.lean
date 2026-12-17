import Ern.MemoryModel.Access.Preserve.DeriveSplitRelease

/-!
# B5 — withdrawal of reservations by O3: commutation and lists

General statements of block B5 of the control flow design text (errors, cleanup and abnormal
termination), sections B5.5.3 and B5.5.4, over every state `S3` of the frozen access kernel
(S1 §62).

* `releaseEff_frame`, `release_get_ne`, `frameHeld_release`: the release of an authority held by a
  frame changes the authority table only, and keeps every entry and its holder.
* `releasePre_after_frame`, `release_commute_frame_held`: two distinct frame-held authorities,
  each releasable: each release keeps the other releasable and the two orders give equal states.
* `releaseStep_commute_frame_held`: the same on the step relation `ReleaseStep`.
* `ReleaseRun`, `releaseAll`, `ReleasableList`, `release_list_keeps`, `release_list_run`,
  `release_list_reverse`, `release_list_perm`: a finite list of distinct frame-held releasable
  authorities: each release keeps the remaining ones releasable, the reverse order is a run of
  accepted releases to the end, and every permutation is a run reaching the same state.

These are sufficient domains, not maximality claims. Not represented: S1 §62.5 (applicable
abstraction contracts remain satisfied); `ReleasePre` develops §62.1–§62.4 only, and the
preservation of abstraction contracts is a separate obligation. An equality of states `S3` says
nothing of the order of events nor of an equivalence under interference by other contexts
(B5.5.4 [O]). The designated order of withdrawal stays the reverse order of acquisition (B5.5.3):
these theorems permit no reordering of events.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B5

open Ern.MemoryModel.Access

/-! ## Two releases (B5.5.4) -/

/-- **The release of an authority held by a frame changes the authority table only** (S1 §62,
`ok` effect: a frame-held authority is no anchor of a holding place). -/
theorem releaseEff_frame {s : S3} {a f : Nat} {x : Authority} (hx : s.A[a]? = some x)
    (hf : x.holder = .frame f) :
    releaseEff s a = { s with A := s.A.set a { x with active := false } } := by
  have hD : (fun q => if x.holder = Holder.place q then (s.D q).filter (· != a) else s.D q) =
      s.D := by
    funext q; rw [hf]; simp
  rw [releaseEff_eq hx, hD]

/-- A release keeps the entry of every other authority (S1 §62, `ok` effect). -/
theorem release_get_ne {s : S3} {a b : Nat} (hab : a ≠ b) : (releaseEff s a).A[b]? = s.A[b]? := by
  unfold releaseEff
  split
  · show (s.A.set a _)[b]? = s.A[b]?
    rw [List.getElem?_set_ne hab]
  · rfl

/-- An authority held by a frame (S1 §42, §62.2). -/
def FrameHeld (s : S3) (a : Nat) : Prop := ∃ x f, s.A[a]? = some x ∧ x.holder = .frame f

/-- A release keeps every entry and its holder, the released one included (S1 §62, `ok`
effect). -/
theorem frameHeld_release {s : S3} {a b : Nat} (h : FrameHeld s b) :
    FrameHeld (releaseEff s a) b := by
  obtain ⟨y, g, hy, hg⟩ := h
  by_cases hab : a = b
  · subst hab
    rw [releaseEff_eq hy]
    refine ⟨{ y with active := false }, g, ?_, hg⟩
    show (s.A.set a _)[a]? = _
    rw [List.getElem?_set_self (lt_of_getElem? hy)]
  · exact ⟨y, g, by rw [release_get_ne hab]; exact hy, hg⟩

/-- After the release of a frame-held authority `a`, the preconditions of the release of another
frame-held authority `b` still hold (S1 §62.1–§62.4). -/
theorem releasePre_after_frame {s : S3} {a b f g : Nat} {x y : Authority} (hab : a ≠ b)
    (hx : s.A[a]? = some x) (hf : x.holder = .frame f)
    (hy : s.A[b]? = some y) (hg : y.holder = .frame g)
    (hb : ReleasePre s b) : ReleasePre (releaseEff s a) b := by
  have hE := releaseEff_frame hx hf
  have hA : (releaseEff s a).A[b]? = some y := by
    rw [hE]; show (s.A.set a _)[b]? = some y
    rw [List.getElem?_set_ne hab]; exact hy
  have hact : ∀ j, (releaseEff s a).Active j → s.Active j := by
    intro j ⟨z, hz, hza⟩
    rw [hE] at hz
    have hz' : (s.A.set a { x with active := false })[j]? = some z := hz
    by_cases hja : a = j
    · subst hja
      rw [List.getElem?_set_self (lt_of_getElem? hx)] at hz'
      cases hz'; cases hza
    · rw [List.getElem?_set_ne hja] at hz'
      exact ⟨z, hz', hza⟩
  have hlen : (releaseEff s a).A.length = s.A.length := by rw [hE]; simp
  have hP : (releaseEff s a).P = s.P := by rw [hE]
  have hF : (releaseEff s a).F = s.F := by rw [hE]
  have hd : (releaseEff s a).dead = s.dead := by rw [hE]
  have hDD : (releaseEff s a).D = s.D := by rw [hE]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨y', hy', hya⟩ := hb.active
    rw [hy] at hy'; cases hy'
    exact ⟨y, hA, hya⟩
  · have h := hb.derived
    rw [hy] at h; rw [hA]; exact h
  · have h := hb.holderRight
    rw [hy] at h
    have h1 : HolderRight s y.holder := h
    rw [hA]
    show HolderRight (releaseEff s a) y.holder
    rw [hg] at h1 ⊢
    have h' : g = s.top := h1
    show g = (releaseEff s a).top
    rw [h']; show s.F.headD 0 = (releaseEff s a).F.headD 0
    rw [hF]
  · intro j hj hbj hj'
    rw [release_ancs hx] at hbj
    rw [hlen] at hj
    exact hb.noActiveDesc j hj hbj (hact j hj')
  · intro q hq hU hbq
    rw [hP] at hq
    rw [hDD] at hbq
    rw [hA]
    have h := hb.anchors q hq ((S3.Usable.congr hP hF hd).1 hU) hbq
    rw [hy] at h; exact h

/-- Two releases of distinct frame-held authorities give the same state in both orders, whatever
their preconditions (S1 §62, `ok` effect). -/
theorem release_comm_frame {s : S3} {a b f g : Nat} {x y : Authority} (hab : a ≠ b)
    (hx : s.A[a]? = some x) (hf : x.holder = .frame f)
    (hy : s.A[b]? = some y) (hg : y.holder = .frame g) :
    releaseEff (releaseEff s a) b = releaseEff (releaseEff s b) a := by
  have hyA : (releaseEff s a).A[b]? = some y := by rw [release_get_ne hab]; exact hy
  have hxB : (releaseEff s b).A[a]? = some x := by rw [release_get_ne (Ne.symm hab)]; exact hx
  rw [releaseEff_frame hyA hg, releaseEff_frame hxB hf, releaseEff_frame hx hf,
    releaseEff_frame hy hg]
  show ({ s with A := (s.A.set a { x with active := false }).set b { y with active := false } } : S3)
    = { s with A := (s.A.set b { y with active := false }).set a { x with active := false } }
  rw [List.set_comm _ _ hab]

/-- **Commutation of two withdrawals** (B5.5.4; S1 §62.1–§62.4). For every state, two distinct
authorities with existing entries held by frames, each releasable: each release keeps the other
releasable, and the two orders give equal states. No mode, no global invariant and no absence of
derivation is assumed. A sufficient domain, not a maximality claim; §62.5 is not represented. -/
theorem release_commute_frame_held {s : S3} {a b f g : Nat} {x y : Authority} (hab : a ≠ b)
    (hx : s.A[a]? = some x) (hf : x.holder = .frame f)
    (hy : s.A[b]? = some y) (hg : y.holder = .frame g)
    (ha : ReleasePre s a) (hb : ReleasePre s b) :
    ReleasePre (releaseEff s a) b ∧ ReleasePre (releaseEff s b) a ∧
    releaseEff (releaseEff s a) b = releaseEff (releaseEff s b) a :=
  ⟨releasePre_after_frame hab hx hf hy hg hb, releasePre_after_frame (Ne.symm hab) hy hg hx hf ha,
    release_comm_frame hab hx hf hy hg⟩

/-- **Commutation on the step relation** (B5.5.4; S1 §62): two accepted releases from the same
state, of distinct frame-held authorities, can each be followed by the other, and both orders
reach the same state. §62.5 is not represented. -/
theorem releaseStep_commute_frame_held {s t t' : S3} {a b f g : Nat} {x y : Authority}
    (hab : a ≠ b) (hx : s.A[a]? = some x) (hf : x.holder = .frame f)
    (hy : s.A[b]? = some y) (hg : y.holder = .frame g)
    (ha : ReleaseStep a s (.ok t)) (hb : ReleaseStep b s (.ok t')) :
    ∃ u, ReleaseStep b t (.ok u) ∧ ReleaseStep a t' (.ok u) := by
  obtain ⟨hpa, rfl⟩ := Guarded.ok_iff.1 ha
  obtain ⟨hpb, rfl⟩ := Guarded.ok_iff.1 hb
  obtain ⟨h1, h2, h3⟩ := release_commute_frame_held hab hx hf hy hg hpa hpb
  exact ⟨_, Guarded.ok_iff.2 ⟨h1, rfl⟩, Guarded.ok_iff.2 ⟨h2, h3⟩⟩

/-! ## Lists of withdrawals (B5.5.3, B5.5.4) -/

/-- A run of accepted releases of the authorities of a list, in its order (S1 §62, §58). -/
inductive ReleaseRun : S3 → List Nat → S3 → Prop where
  | nil (s : S3) : ReleaseRun s [] s
  | cons {s t u : S3} {a : Nat} {l : List Nat} : ReleaseStep a s (.ok t) → ReleaseRun t l u →
      ReleaseRun s (a :: l) u

/-- The effects of the releases of a list, in its order (S1 §62, `ok` effect). -/
def releaseAll : S3 → List Nat → S3
  | s, [] => s
  | s, a :: l => releaseAll (releaseEff s a) l

/-- The premises of a list of withdrawals (B5.5.3, B5.5.4): distinct authorities, each with an
entry held by a frame and releasable in `s` (S1 §62.1–§62.4; §62.5 not represented). -/
structure ReleasableList (s : S3) (l : List Nat) : Prop where
  nodup : l.Nodup
  held : ∀ a ∈ l, FrameHeld s a
  pre : ∀ a ∈ l, ReleasePre s a

/-- **Each withdrawal keeps the remaining ones releasable** (B5.5.4; S1 §62.1–§62.4). -/
theorem release_list_keeps {s : S3} {l : List Nat} (h : ReleasableList s l) :
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ReleasePre (releaseEff s a) b ∧ FrameHeld (releaseEff s a) b := by
  intro a ha b hb hab
  obtain ⟨x, f, hx, hf⟩ := h.held a ha
  obtain ⟨y, g, hy, hg⟩ := h.held b hb
  exact ⟨releasePre_after_frame hab hx hf hy hg (h.pre b hb), frameHeld_release ⟨y, g, hy, hg⟩⟩

/-- Every list without repetition of authorities that are frame-held and releasable in `s` is a
run of accepted releases from `s` to `releaseAll s l` (S1 §62). -/
theorem release_run_of : ∀ {s : S3} {l : List Nat}, l.Nodup →
    (∀ a ∈ l, FrameHeld s a ∧ ReleasePre s a) → ReleaseRun s l (releaseAll s l)
  | s, [], _, _ => .nil s
  | s, a :: l, hn, h => by
    obtain ⟨⟨x, f, hx, hf⟩, ha⟩ := h a List.mem_cons_self
    have hn' := List.nodup_cons.1 hn
    refine .cons (Guarded.ok_iff.2 ⟨ha, rfl⟩) (release_run_of hn'.2 fun b hb => ?_)
    have hab : a ≠ b := fun e => hn'.1 (e ▸ hb)
    obtain ⟨⟨y, g, hy, hg⟩, hpb⟩ := h b (List.mem_cons_of_mem _ hb)
    exact ⟨frameHeld_release ⟨y, g, hy, hg⟩, releasePre_after_frame hab hx hf hy hg hpb⟩

/-- **Every order of a sublist is accepted to the end** (B5.5.4; S1 §62): every list without
repetition whose members belong to a releasable list is a run of accepted releases. -/
theorem release_list_run {s : S3} {l : List Nat} (h : ReleasableList s l) {l' : List Nat}
    (hn : l'.Nodup) (hsub : ∀ a ∈ l', a ∈ l) : ReleaseRun s l' (releaseAll s l') :=
  release_run_of hn fun a ha => ⟨h.held a (hsub a ha), h.pre a (hsub a ha)⟩

/-- **The reverse order is accepted to the end** (B5.5.3, B5.5.4; S1 §62): the designated order
of withdrawal, the reverse of the order of acquisition, is a run of accepted releases. -/
theorem release_list_reverse {s : S3} {l : List Nat} (h : ReleasableList s l) :
    ReleaseRun s l.reverse (releaseAll s l.reverse) :=
  release_list_run h ((List.reverse_perm l).nodup_iff.2 h.nodup) fun _ ha => List.mem_reverse.1 ha

/-- Two permuted lists of frame-held authorities have the same effects (S1 §62, `ok` effect). -/
theorem releaseAll_perm {l₁ l₂ : List Nat} (hp : l₁.Perm l₂) :
    ∀ {s : S3}, (∀ a ∈ l₁, FrameHeld s a) → releaseAll s l₁ = releaseAll s l₂ := by
  induction hp with
  | nil => intro s _; rfl
  | cons x _ ih =>
    intro s h
    exact ih fun a ha => frameHeld_release (h a (List.mem_cons_of_mem _ ha))
  | swap x y l =>
    intro s h
    show releaseAll (releaseEff (releaseEff s y) x) l = releaseAll (releaseEff (releaseEff s x) y) l
    by_cases hxy : x = y
    · subst hxy; rfl
    · obtain ⟨u, f, hu, hf⟩ := h x (List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨v, g, hv, hg⟩ := h y List.mem_cons_self
      rw [release_comm_frame (Ne.symm hxy) hv hg hu hf]
  | trans h₁₂ _ ih₁ ih₂ =>
    intro s h
    rw [ih₁ h, ih₂ fun a ha => h a (h₁₂.symm.subset ha)]

/-- **Every permutation is accepted and reaches the same state** (B5.5.4; S1 §62): for a
releasable list, every permutation of it is a run of accepted releases, and its final state is
that of the list. Equal states `S3` imply no equivalence of events or under interference
(B5.5.4 [O]); §62.5 is not represented. -/
theorem release_list_perm {s : S3} {l : List Nat} (h : ReleasableList s l) {l' : List Nat}
    (hp : l'.Perm l) :
    ReleaseRun s l' (releaseAll s l') ∧ releaseAll s l' = releaseAll s l :=
  ⟨release_list_run h (hp.nodup_iff.2 h.nodup) fun _ ha => hp.subset ha,
    releaseAll_perm hp fun a ha => h.held a (hp.subset ha)⟩

end Ern.ControlFlow.B5
