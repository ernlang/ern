import Ern.ControlFlow.Movement
import Ern.ControlFlow.Provenance

/-!
# The routes and the ancestry (B7.33, F9.a–c)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.31–34; `specs/ERN_Memory_Model_Specification_v0.1.md`, §39, §40, §43, §44; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C3.

* `Under`: the place is of the frame `f`, or of one of its ancestors;
* `anchor_leaf`: the effective anchor of an authority has the frame of each leaf that it covers; `route_link`: one link of an actual route; `route_ancestry`: the whole route, which leads to an authority that the current frame holds itself;
* `later_apart`: a frame of another context that has been entered after the creation of a context is no ancestor of its frames.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {S : SC} {c : Nat}

/-- The ancestry goes on (S1 §39; S2 C3). -/
theorem ancestorC_trans (hfr : FramesC S) {f g h : Nat} (h₁ : S.ancestorC f g) (h₂ : S.ancestorC g h) : S.ancestorC f h := by
  refine ⟨h₂.1, ?_⟩
  have key : ∀ n h, h < n → h ∈ S.frames → ∀ g ∈ chain S.parC h, ∀ f ∈ chain S.parC g, f ∈ chain S.parC h := fun n => by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro h hn hh g hg f hf
      obtain ⟨o, ho, hlt, hg⟩ := mem_chain hg
      rw [chain_cons ho hlt]
      rcases hg with rfl | hg
      · exact .tail _ hf
      · exact .tail _ (ih o (by omega) (hfr.parent h hh o ho).1 g hg f hf)
  rcases h₂.2 with rfl | hm
  · exact h₁.2
  · rcases h₁.2 with rfl | hf
    · exact .inr hm
    · exact .inr (key _ h (Nat.lt_succ_self _) h₂.1 g hm f hf)

/-- The place `l` is of the frame `f`, or of one of its ancestors (B7.33; S1 §39, §40; S2 C3). -/
def Beneath (S : SC) (f l : Nat) : Prop := ∃ g, S.flat.pframe l = some g ∧ S.ancestorC g f

/-- A part has the frame of its place (S1 §40, §49.2). -/
theorem part_frame (hw : WF3 S.flat) {r q : Nat} (h : partOf S.P r q) : S.flat.pframe r = S.flat.pframe q := by
  obtain ⟨pr, ps, h₁, h₂, h₃⟩ := hw.ownerOf h
  exact pframe_eq_of_owner h₂ h₁ h₃

/-- The frame of a place is that of its owner (S1 §40). -/
theorem owner_frame {q : Nat} {pl : Place} (h : S.P[q]? = some pl) : S.flat.pframe q = S.flat.hframe pl.owner := by
  cases ho : pl.owner with
  | frame f => exact pframe_iff.2 (.frame h ho)
  | place o =>
    show _ = S.flat.pframe o
    cases e : S.flat.pframe o with
    | some f => exact pframe_iff.2 (.place h ho (pframe_iff.1 e))
    | none =>
      cases e' : S.flat.pframe q with
      | none => rfl
      | some f =>
        cases pframe_iff.1 e' with
        | frame h₁ h₂ => cases (show S.P[q]? = _ from h₁).symm.trans h; rw [ho] at h₂; cases h₂
        | place h₁ h₂ h₃ => cases (show S.P[q]? = _ from h₁).symm.trans h; cases ho.symm.trans h₂; rw [pframe_iff.2 h₃] at e; cases e

/-- **The effective anchor of an authority has the frame of each leaf that it covers** (S1 §44, §49.6–7): it is the root authority of the storage of this leaf, held by the owner of this storage. The derivation history alone says nothing of it. -/
theorem anchor_leaf (hk : KInvCA S) {a l : Nat} {y : Authority} (hy : S.A[a]? = some y) (hl : l ∈ y.footprint) : ∃ z, S.A[S.flat.effAnchor a]? = some z ∧ S.flat.hframe z.holder = S.flat.pframe l := by
  have hw : WF3 S.flat := hk.1.1.2
  obtain ⟨-, hlf⟩ := hw.footprints a y hy l hl
  obtain ⟨x, z, r, hx, hz, ho, hr, hp, hfp⟩ := hw.rootChain a y l hy hl hlf
  have hxr : S.flat.org x = none := by unfold S3.org; rw [hz]; exact ho
  have he : S.flat.effAnchor a = x := effAnchor_eq _ a (Nat.lt_succ_self _) x hx hxr
  have hlz : l ∈ z.footprint := (hfp l).2 (mem_footprint.2 ⟨hp.1, hlf, hp⟩)
  obtain ⟨pr, hpr, hh⟩ := hk.2.1 x z l r hz ho hlz hr hp
  refine ⟨z, by rw [he]; exact hz, ?_⟩
  rw [hh, part_frame hw hp, owner_frame hpr]

/-- **One link of an actual route** (B7.33, F9.3; S1 §43, §44): an active authority that a usable place holds covers only leaves whose frame is that of this place, or an ancestor of it. The order of the anchors of the held authorities gives it, for the effective anchor of this very authority. -/
theorem route_link (hk : KInvCA S) {a p l : Nat} {y : Authority} (hy : S.A[a]? = some y) (ya : y.active = true) (hh : y.holder = .place p) (hl : l ∈ y.footprint) : ∃ g f, S.flat.pframe l = some g ∧ S.flat.pframe p = some f ∧ S.ancestorC g f := by
  have hu : S.flat.Usable p := by have := hk.1.1.2.holders a y hy ya; rw [hh] at this; exact this
  have ho := hk.1.2.2.1 p hu a y hy ya hh
  obtain ⟨z, hz, hzf⟩ := anchor_leaf hk hy hl
  unfold EffAnchorOKC at ho
  rw [hz] at ho
  have ho : OptP (S.flat.hframe z.holder) (fun g => OptP (S.flat.pframe p) (fun f => S.ancestorC g f) False) False := ho
  cases hg : S.flat.hframe z.holder with
  | none => rw [hg] at ho; exact ho.elim
  | some g =>
    rw [hg] at ho
    cases hf : S.flat.pframe p with
    | none => rw [hf] at ho; exact ho.elim
    | some f => rw [hf] at ho; exact ⟨g, f, by rw [← hzf, hg], rfl, ho⟩

/-- **The lemma of the route** (B7.33, F9.3; S1 §43–§44): an authority that the current frame of `c` exercises leads, by the provider that covers each holder whole, to an active authority that this frame holds itself; and the frame of each leaf of the first one is that of some leaf of the last one, or an ancestor of it. The authority that the current frame holds is apart: the order of the
anchors says nothing of its own leaves. -/
theorem route_ancestry (hk : KInvCA S) {a : Nat} {m : Mode} (hx : (S.view c).ExercisableAt a m) : ∀ {y : Authority} {l : Nat}, S.A[a]? = some y → l ∈ y.footprint →
    ∃ (b : Nat) (z : Authority) (l' g g' : Nat), S.A[b]? = some z ∧ z.active = true ∧ z.holder = .frame (S.view c).top ∧ l' ∈ z.footprint ∧ S.flat.pframe l = some g ∧ S.flat.pframe l' = some g' ∧ (g = g' ∨ S.ancestorC g g') := by
  have hw : WF3 S.flat := hk.1.1.2
  induction hx with
  | @base a m y₀ hy₀ ya _ hh =>
    intro y l hy hl
    cases (show S.A[a]? = some y₀ from hy₀).symm.trans hy
    obtain ⟨hll, hlf⟩ := hw.footprints a _ hy l hl
    obtain ⟨z, hz, hzf⟩ := anchor_leaf hk hy hl
    have hza : z.active = true := by
      rcases effAnchor_mem S.flat a with e | e
      · rw [e] at hz; cases hz.symm.trans hy; exact ya
      · obtain ⟨z', hz', za⟩ := I2.ancs_active hk.1.2.1.1.2.1 ⟨_, hy, ya⟩ _ e
        cases (show S.A[_]? = some z' from hz').symm.trans hz; exact za
    obtain ⟨g, hg, -⟩ := ReparentAux.hframe_of_live (t := S.flat) (F₀ := S.flat.F) (hw.holders _ z hz hza)
    exact ⟨a, _, l, g, g, hy, ya, hh, hl, by rw [← hzf, hg], by rw [← hzf, hg], .inl rfl⟩
  | @held a p b m y₀ hy₀ ya _ hh _ hcov ih =>
    intro y l hy hl
    cases (show S.A[a]? = some y₀ from hy₀).symm.trans hy
    have hu : S.flat.Usable p := by have := hw.holders a _ hy ya; rw [hh] at this; exact this
    obtain ⟨l₁, hl₁⟩ : ∃ l₁, l₁ ∈ footprint S.P p := exists_mem_footprint hw _ p (Nat.lt_succ_self _) hu.lt
    have hin := hcov l₁ hl₁
    cases hef : effective (S.view c) b l₁ with
    | none => rw [hef] at hin; exact hin.elim
    | some e =>
      obtain ⟨z, hz, -, hlz, -⟩ := effective_some hef
      obtain ⟨b', z', l', g₁, g', h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := ih (show S.A[b]? = some z from hz) hlz
      obtain ⟨g, f, hg, hf, hgf⟩ := route_link hk hy ya hh hl
      have : g₁ = f := by
        have := part_frame hw (mem_footprint.1 hl₁).2.2
        rw [h₅, hf] at this; exact Option.some.inj this
      subst this
      refine ⟨b', z', l', g, g', h₁, h₂, h₃, h₄, hg, h₆, .inr ?_⟩
      rcases h₇ with rfl | h₇
      · exact hgf
      · exact ancestorC_trans hk.1.1.1 hgf h₇

/-! ## The frames that are entered later (B7.33, F9.b) -/

/-- The parent of a frame of a stack is the next one in it, or the parent of its context for the initial one (S2 C3). -/
theorem parIn_next {par : Option Nat} {f g : Nat} : ∀ {l : List Nat}, parIn par f l = some g → g ∈ l ∨ l.getLast? = some f ∧ par = some g
  | [], h => by cases h
  | a :: l, h => by
    unfold parIn at h
    split at h
    · rename_i e
      subst e
      cases l with
      | nil => exact .inr ⟨rfl, h⟩
      | cons b l => cases h; exact .inl (.tail _ (.head _))
    · rcases parIn_next h with h | ⟨h₁, h₂⟩
      · exact .inl (.tail _ h)
      · refine .inr ⟨?_, h₂⟩
        cases l with
        | nil => cases h₁
        | cons b l => rw [List.getLast?_cons_cons]; exact h₁

/-- What is above a frame of the stack of `d` is in this stack, or is older than its initial frame (S1 §39; S2 C3). -/
theorem above_initial (hfr : FramesC S) {d f₀ : Nat} (h₀ : (S.stk d).getLast? = some f₀) : ∀ {f : Nat}, f ∈ S.stk d → ∀ g ∈ chain S.parC f, g ∈ S.stk d ∨ g < f₀ := by
  have key : ∀ n f, f < n → f ∈ S.stk d → ∀ g ∈ chain S.parC f, g ∈ S.stk d ∨ g < f₀ := fun n => by
    induction n with
    | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro f hn hf g hg
      obtain ⟨o, ho, hlt, hgo⟩ := mem_chain hg
      have hp := ho
      rw [ReparentAux.parC_of_mem hfr.nodup hf] at hp
      rcases parIn_next hp with h | ⟨h₁, -⟩
      · rcases hgo with rfl | hgo
        · exact .inl h
        · exact ih o (by omega) h g hgo
      · have e : f₀ = f := Option.some.inj (h₀.symm.trans h₁)
        subst e
        rcases hgo with rfl | hgo
        · exact .inr hlt
        · exact .inr (Nat.lt_trans (chain_lt hgo) hlt)
  exact fun {f} => key _ f (Nat.lt_succ_self _)

/-- **A frame that is younger than the initial frame of a context, and is not of its stack, is no ancestor of its frames** (B7.33, F9.b; S2 C3): the parent of a frame precedes it, the ends and the reparentings included. -/
theorem later_apart (hfr : FramesC S) {d f₀ f g : Nat} (h₀ : (S.stk d).getLast? = some f₀) (hf : f ∈ S.stk d) (hg : f₀ < g) (hgd : g ∉ S.stk d) : ¬ S.ancestorC g f := fun h => by
  rcases h.2 with rfl | hm
  · exact hgd hf
  · rcases above_initial hfr h₀ hf g hm with h | h
    · exact hgd h
    · omega

/-! ## The link of the current frame (B7.33, F9.c) -/

/-- **`H-HeadLink`** (B7.33, F9.c), with its auxiliary part on the suspended frames: each active derivative that a frame of the stack of `c` holds, the current one or a suspended one, covers only leaves of places of the current frame of `c`, or of one of its ancestors. -/
def HeadLink (S : SC) : Prop := ∀ (c a : Nat) (y : Authority) (f l : Nat), S.A[a]? = some y → y.active = true → y.origin ≠ none → y.holder = .frame f → f ∈ S.stk c → l ∈ y.footprint → Beneath S (S.view c).top l

/-- A leaf that an active authority covers is of a live frame (S1 §49.6–8). -/
theorem covered_live (hk : KInvCA S) {a l : Nat} {y : Authority} (hy : S.A[a]? = some y) (ya : y.active = true) (hl : l ∈ y.footprint) : ∃ g ∈ S.frames, S.flat.pframe l = some g := by
  obtain ⟨z, hz, hzf⟩ := anchor_leaf hk hy hl
  have hza : z.active = true := by
    rcases effAnchor_mem S.flat a with e | e
    · rw [e] at hz; cases hz.symm.trans hy; exact ya
    · obtain ⟨z', hz', za⟩ := I2.ancs_active hk.1.2.1.1.2.1 ⟨_, hy, ya⟩ _ e
      cases (show S.A[_]? = some z' from hz').symm.trans hz; exact za
  obtain ⟨g, hg, hgf⟩ := ReparentAux.hframe_of_live (t := S.flat) (F₀ := S.flat.F) (hk.1.1.2.holders _ z hz hza)
  exact ⟨g, hgf, by rw [← hzf, hg]⟩

/-- **What the current frame exercises covers only leaves of its ancestry, if the link holds** (B7.33, F9.c, restricted to the exercise): the route leads to an authority that the frame holds, a root of its own locals or a derivative. -/
theorem HeadLink.exercised (hH : HeadLink S) (hk : KInvCA S) {a l : Nat} {m : Mode} {y : Authority} (hx : (S.view c).ExercisableAt a m) (hy : S.A[a]? = some y) (hl : l ∈ y.footprint) : Beneath S (S.view c).top l := by
  obtain ⟨b, z, l', g, g', hz, za, zh, hl', hg, hg', hgg⟩ := route_ancestry hk hx hy hl
  have htop := top_held hk hz za zh
  have hg'' : S.ancestorC g' (S.view c).top := by
    cases ho : z.origin with
    | some o =>
      obtain ⟨g₁, h₁, h₂⟩ := hH c b z _ l' hz za (by rw [ho]; nofun) zh htop hl'
      cases h₁.symm.trans hg'; exact h₂
    | none =>
      obtain ⟨z', hz', hzf⟩ := anchor_leaf hk hz hl'
      have : S.flat.effAnchor b = b := effAnchor_eq _ b (Nat.lt_succ_self _) b (.inl rfl) (by unfold S3.org; rw [show S.flat.A[b]? = some z from hz]; exact ho)
      rw [this] at hz'
      cases hz'.symm.trans hz
      rw [zh, hg'] at hzf
      cases hzf
      exact ancestorC_refl (SC.mem_frames_of htop)
  refine ⟨g, hg, ?_⟩
  rcases hgg with rfl | h
  · exact hg''
  · exact ancestorC_trans hk.1.1.1 h hg''

/-- The place on which the current frame has a right is of its ancestry, with its storage. -/
theorem HeadLink.right (hH : HeadLink S) (hk : KInvCA S) {q : Nat} {m : Mode} (hr : HasRight (S.view c) m q) (hq : q < S.P.length) : Beneath S (S.view c).top q := by
  obtain ⟨g, -, hx, hcov⟩ := hr
  obtain ⟨l, hl⟩ : ∃ l, l ∈ footprint S.P q := exists_mem_footprint (s := S.flat) hk.1.1.2 _ q (Nat.lt_succ_self _) hq
  have := hcov l hl
  cases hef : effective (S.view c) g l with
  | none => rw [hef] at this; exact this.elim
  | some e =>
    obtain ⟨z, hz, -, hlz, -⟩ := effective_some hef
    obtain ⟨f, h₁, h₂⟩ := hH.exercised hk hx (show S.A[g]? = some z from hz) hlz
    exact ⟨f, by rw [← part_frame hk.1.1.2 (mem_footprint.1 hl).2.2]; exact h₁, h₂⟩

end

section
variable {a c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal}

/-- The ancestry is read on the contexts only (S2 C3). -/
theorem beneath_same {S S' : SC} (hC : S'.C = S.C) {f l : Nat} (hP : S'.flat.pframe l = S.flat.pframe l) (h : Beneath S f l) : Beneath S' f l := by
  have hs : S'.stk = S.stk := funext fun d => by unfold SC.stk; rw [hC]
  have hf : S'.frames = S.frames := by unfold SC.frames; rw [hC, hs]
  have hp : S'.parC = S.parC := funext fun d => by unfold SC.parC SC.ctxOf SC.ctxParent; rw [hC, hs]
  obtain ⟨g, h₁, h₂⟩ := h
  exact ⟨g, hP.trans h₁, by unfold SC.ancestorC at h₂ ⊢; rw [hf, hp]; exact h₂⟩

/-- The current frame is read on the contexts too, for a context that has one. -/
theorem top_same {S S' : SC} (hs : S'.stk c = S.stk c) {f : Nat} (hf : f ∈ S.stk c) : (S'.view c).top = (S.view c).top := by
  cases e : S.stk c with
  | nil => rw [e] at hf; cases hf
  | cons g l => rw [SC.view_top e, SC.view_top (hs.trans e)]

/-- **Who holds in a frame after a step held it before** (S1 §60–§75; S2 C4–C7, C16, C17): an existing authority that a frame holds after a step was held by the same frame, or by the current frame of the acting context, which has yielded it to the frame that the step opens. No operation brings an authority from a place to a frame. -/
theorem holder_back (hs : Succ a d st o w st') {b f : Nat} {y z : Authority} (hy : st.S.A[b]? = some y) (hz : st'.S.A[b]? = some z) (za : z.active = true) (zh : z.holder = .frame f) :
    y.holder = .frame f ∨ f = st.S.nF ∧ y.holder = .frame (st.S.view a).top ∧ ((∃ ps ls, d = .bootEnter ps ls ∧ b ∈ ps) ∨ (∃ ps s, d = .enter ps s ∧ b ∈ ps) ∨ ∃ ps s vs, d = .launch ps s vs ∧ b ∈ ps) := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hlt := lt_of_getElem? hy
  have quiet : st'.S.A = st.S.A → y.holder = .frame f := fun e => by rw [e, hy] at hz; cases hz; exact zh
  have grown : ∀ {l : List Authority}, st'.S.A = st.S.A ++ l → y.holder = .frame f := fun e => by rw [e, List.getElem?_append_left hlt, hy] at hz; cases hz; exact zh
  have mapped : ∀ {g : Authority → Authority}, st'.S.A = st.S.A.map g → ((g y).holder = .frame f → y.holder = .frame f) → y.holder = .frame f := fun e hg => by
    rw [e, List.getElem?_map, hy] at hz; cases hz; exact hg zh
  have set : ∀ {x : Nat} {y' : Authority}, st'.S.A = st.S.A.set x y' → (x = b → y'.holder = .frame f → y.holder = .frame f) → y.holder = .frame f := fun {x y'} e hy' => by
    rw [e] at hz
    by_cases h : x = b
    · subst h; rw [List.getElem?_set_self hlt] at hz; cases hz; exact hy' rfl zh
    · rw [List.getElem?_set_ne h, hy] at hz; cases hz; exact zh
  have released : ∀ {x}, st'.S.A = (releaseEff (st.S.view a) x).A → y.holder = .frame f := fun {x} e => by
    cases hx : (st.S.view a).A[x]? with
    | none => exact quiet (e.trans (by unfold releaseEff; rw [hx]; rfl))
    | some y' => exact set (e.trans (by rw [releaseEff_eq hx]; rfl)) fun h hh => by subst h; cases (show st.S.A[x]? = some y' from hx).symm.trans hy; exact hh
  have given : ∀ {ps : List Nat}, (∀ a' ∈ ps, OptP ((st.S.view a).A[a']?) (fun y => y.active = true ∧ y.holder = .frame (st.S.view a).top ∧ y.origin ≠ none) False) → b ∈ ps → y.holder = .frame (st.S.view a).top := fun hp hm => by
    have := hp b hm
    rw [show (st.S.view a).A[b]? = some y from hy] at this; exact this.2.1
  have entered : ∀ {ps : List Nat} {ls₀ : LocalShape}, EnterPreC st.S a ps ls₀ → st'.S = enterEffC st.S a ps ls₀ → y.holder = .frame f ∨ f = st.S.nF ∧ y.holder = .frame (st.S.view a).top ∧ b ∈ ps := fun {ps ls₀} hpre e => by
    have he := enterEffC_effect hpre
    rw [← e] at he
    by_cases hb : b ∈ ps
    · obtain ⟨z₀, hz₀, hz₁⟩ := he.yielded b hb
      rw [hz] at hz₁; cases hz₁; cases zh
      exact .inr ⟨rfl, given hpre.params hb, hb⟩
    · rw [he.others b hlt hb, hy] at hz; cases hz; exact .inl zh
  have left : st'.S.A = (exitEff (st.S.view a)).A → y.holder = .frame f := fun e => by
    rw [e] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := exit_get (s := st.S.view a) hz
    cases (show st.S.A[b]? = some z₀ from hz₀).symm.trans hy
    have hh : (exitG (st.S.view a) (st.S.view a).F.tail b y).holder = y.holder := by unfold exitG; split <;> first | rfl | (split <;> rfl)
    exact hh.symm.trans zh
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin => exact .inl (quiet (by rw [hS]; rfl))
  | cas => exact .inl (quiet (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)))
  | launch ps s vs =>
    rw [hS] at hz
    rcases launch_auth hz with ⟨y', hy', -, ⟨hm, hh⟩ | ⟨-, hr⟩⟩ | ⟨hge, -⟩
    · cases hy'.symm.trans hy
      rw [zh] at hh; cases hh
      have hpre : LaunchPre Θ.ks.toK st.S a ps (s.at st.S.P.length) (boards st.S vs) := hpre
      refine .inr ⟨rfl, ?_, .inr (.inr ⟨ps, s, vs, rfl, hm⟩)⟩
      cases hv : boards st.S vs with
      | nil => rw [hv] at hpre; exact given hpre.params hm
      | cons v vs => rw [hv] at hpre; exact given hpre.params hm
    · cases hy'.symm.trans hy
      rcases hr with h | ⟨_, _, _, h⟩
      · exact .inl (h.symm.trans zh)
      · rw [zh] at h; cases h
    · omega
  | mutex op =>
    cases op with
    | create | recover => exact .inl (quiet (by rw [hS]; rfl))
    | unlock m g => exact .inl (released (x := g.1) (by rw [hS]; rfl))
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact .inl (quiet (by rw [hS]; simp only [effS, hg]))
      | some g => exact .inl (grown (l := [_]) (by rw [hS]; simp only [effS, hg]; rfl))
  | derive | bootDerive | split | alloc => exact .inl (grown (by rw [hS]; rfl))
  | release x => exact .inl (released (x := x) (by rw [hS]; rfl))
  | install x a' p =>
    have hA : st'.S.A = (storeEff (st.S.view a) x p).A := by rw [hS]; rfl
    cases hx : (st.S.view a).A[x]? with
    | none => exact .inl (quiet (hA.trans (by unfold storeEff; rw [hx]; rfl)))
    | some y' => exact .inl (set (hA.trans (by unfold storeEff; rw [hx]; rfl)) fun _ h => by cases h)
  | transfer x src a' dst =>
    refine .inl (mapped (by rw [hS]; rfl) fun h => ?_)
    split at h
    · rename_i hh
      cases hyh : y.holder with
      | frame g => rw [hyh] at hh; exact hh.elim
      | place r => rw [show (_ : Authority).holder = mvTo _ _ _ y.holder from rfl, hyh] at h; cases h
    · exact h
  | endV p => exact .inl (mapped (by rw [hS]; exact List.map_map ..) (by dsimp only [Function.comp_apply]; split <;> split <;> exact id))
  | free p => exact .inl (mapped (by rw [hS]; exact List.map_map ..) (by dsimp only [Function.comp_apply]; split <;> split <;> exact id))
  | bootEnter ps ls₀ => exact (entered hpre hS).imp_right fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inl ⟨ps, ls₀, rfl, h₃⟩⟩
  | enter ps s => exact (entered hpre hS).imp_right fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, .inr (.inl ⟨ps, s, rfl, h₃⟩)⟩
  | finish | bootExit | exit => exact .inl (left (by rw [hS]; rfl))

/-- The exercise from a frame is read on this frame, on the authorities and on the places only (S1 §43). -/
theorem exercisable_top {s s' : S3} (hA : s'.A = s.A) (hP : s'.P = s.P) (ht : s'.top = s.top) {x : Nat} {m : Mode} (h : s.ExercisableAt x m) : s'.ExercisableAt x m := by
  induction h with
  | base h₁ h₂ h₃ h₄ => exact .base (by rw [hA]; exact h₁) h₂ h₃ (by rw [ht]; exact h₄)
  | held h₁ h₂ h₃ h₄ _ h₅ ih => exact .held (by rw [hA]; exact h₁) h₂ h₃ h₄ ih fun l hl => by rw [hP] at hl; rw [effective_of_A hA]; exact h₅ l hl

/-- **What an acquisition gives is of the ancestry of the frame that acquires** (B7.33; S2 C12, C14.3, C15): the access to the controller leads to the value of the mutex, whose slot holds the guarded authority, and the order of the anchors goes on from this slot to the protected storage. -/
theorem HeadLink.guarded (hH : HeadLink st.S) (hk : KInvCA st.S) {m : Nat × Nat} {sh : UnitShape} (hl : Legal a (.mutex (.acquire m sh) : Demand Θ) st) {g l : Nat} (hg : guardOf Θ.L st.S m.2 = some g) {y : Authority} (hy : st.S.A[g]? = some y) (hly : l ∈ y.footprint) : Beneath st.S (st.S.view a).top l := by
  have hpre : OptP (lockAt Θ.L st.S st.L.reg m.2) (fun i => AcquireLegal Θ.L st.S st.L.reg a i) False := hl.1
  cases hi : lockAt Θ.L st.S st.L.reg m.2 with
  | none => rw [hi] at hpre; exact hpre.elim
  | some i =>
    rw [hi] at hpre
    obtain ⟨e, he, -, hct, -⟩ := hpre
    obtain ⟨e', he', hge⟩ := lockAt_some hi
    cases he.symm.trans he'
    have hge : e.guarded = g := Option.some.inj (hge.symm.trans hg)
    unfold CtrlRight at hct
    cases hc : ControlOf Θ.L st.S e with
    | none => rw [hc] at hct; exact hct.elim
    | some ctl =>
      rw [hc] at hct
      obtain ⟨x, -, hx, hef⟩ := hct
      -- the controller is of the ancestry of the frame
      obtain ⟨md, hmd⟩ := Option.ne_none_iff_exists'.1 hef
      obtain ⟨yx, hyx, -, hlx, -⟩ := effective_some hmd
      have hbc : Beneath st.S (st.S.view a).top ctl := hH.exercised hk (exercisable_top (s := st.S.viewAt (st.S.view a).top) (s' := st.S.view a) rfl rfl rfl hx) hyx hlx
      -- the slot has the frame of the controller
      obtain ⟨-, y₀, hy₀, ya, -, -⟩ := guardOf_stored hg
      cases (show st.S.A[g]? = some y₀ from hy₀).symm.trans hy
      unfold ControlOf at hc
      rw [hge, hy] at hc
      cases hh : y.holder with
      | frame f => simp only [Option.map_some, hh] at hc; cases hc
      | place h =>
        simp only [Option.map_some, hh] at hc
        cases hp : parentOf st.S.P h with
        | none => rw [hp] at hc; cases hc
        | some v =>
          rw [hp] at hc
          simp only at hc
          split at hc
          · have hw := hk.1.1.2
            have hpc : parentOf st.S.P ctl = some v := (mem_kids.1 (List.mem_of_getElem? hc)).2
            have par : ∀ {r}, parentOf st.S.P r = some v → st.S.flat.pframe r = st.S.flat.pframe v := fun {r} hr => by
              obtain ⟨pr, hpr, -⟩ := Option.bind_eq_some_iff.1 hr
              obtain ⟨pv, h₁, h₂, h₃, -⟩ := hw.places r pr v hpr (by have := hr; unfold parentOf at this; rw [hpr] at this; exact this)
              exact pframe_eq_of_owner h₁ hpr h₃.symm
            obtain ⟨g₁, f₁, k₁, k₂, k₃⟩ := route_link hk hy ya hh hly
            obtain ⟨g₂, k₄, k₅⟩ := hbc
            rw [par hpc] at k₄
            rw [par hp, k₄] at k₂; cases k₂
            exact ⟨g₁, k₁, ancestorC_trans hk.1.1.1 k₃ k₅⟩
          · cases hc

/-- **The link goes through the steps that keep the frames and the owners of the existing storages** (B7.33, F9.c): O1–O3, O5, O8, O12–O16, the accesses, the operations of a mutex and the observation of a completion. -/
theorem headLink_steady (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hH : HeadLink st.S) (hC : st'.S.C = st.S.C) (hP : ∀ l < st.S.P.length, st'.S.flat.pframe l = st.S.flat.pframe l) : HeadLink st'.S := by
  have hstk : ∀ c, st'.S.stk c = st.S.stk c := fun c => by unfold SC.stk; rw [hC]
  intro c b z f l hz za zo zh hf hl
  rw [hstk] at hf
  rw [top_same (hstk c) hf]
  rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
  · obtain ⟨y, hy, ya⟩ := active_before hs hlt ⟨z, hz, za⟩
    have hsv := succ_auth hs hy hz za
    have hyo : y.origin ≠ none := hsv.origin.elim (fun h => h ▸ zo) fun h => h.2.2.1
    have hyl : l ∈ y.footprint := hsv.footprint ▸ hl
    have hyh : y.holder = .frame f := (holder_back hs hy hz za zh).resolve_right fun h => by
      have := hk.1.1.1.bound f (SC.mem_frames_of hf)
      omega
    exact beneath_same hC (hP l (hk.1.1.2.footprints b y hy l hyl).1) (hH c b y f l hy ya hyo hyh hf hyl)
  · rcases succ_new hs hge hz with h | ⟨s, ho, hsrc, hh, -⟩
    · exact absurd h zo
    · have hx : ∃ ys, st.S.A[s]? = some ys ∧ l ∈ ys.footprint ∧ Beneath st.S (st.S.view a).top l := by
        obtain ⟨x, hx, -, hsub, hact⟩ := hk'.1.2.1.1.2.1 b z s hz ho
        have hsl : s < st.S.A.length := by
          rcases hsrc with ⟨m, h⟩ | ⟨_, _, _, h⟩
          · cases h with
            | base h₁ => exact lt_of_getElem? (show st.S.A[s]? = _ from h₁)
            | held h₁ => exact lt_of_getElem? (show st.S.A[s]? = _ from h₁)
          · obtain ⟨_, y₀, h₁, -⟩ := guardOf_stored h; exact lt_of_getElem? h₁
        obtain ⟨ys, hys, -⟩ := active_before hs hsl ⟨x, hx, hact za⟩
        have hly : l ∈ ys.footprint := (succ_auth hs hys hx (hact za)).footprint ▸ hsub l hl
        refine ⟨ys, hys, hly, ?_⟩
        rcases hsrc with ⟨m, h⟩ | ⟨m, sh, rfl, h⟩
        · exact hH.exercised hk h hys hly
        · exact hH.guarded hk ⟨(kout_ok hs.1 hs.2.2.1).1, hs.2.1⟩ h hys hly
      obtain ⟨ys, hys, hly, hb⟩ := hx
      rw [zh] at hh; cases hh
      have hca : c = a := by
        have : (st.S.view a).top ∈ st.S.stk a := by
          have hlive := SC.live_of_top_mem (SC.mem_frames_of hf)
          cases e : st.S.stk a with
          | nil => exact absurd e (hk.1.1.1.nonempty a hlive)
          | cons g l => rw [SC.view_top e]; exact .head _
        exact ReparentAux.stk_unique hk.1.1.1.nodup hf this
      subst hca
      exact beneath_same hC (hP l (hk.1.1.2.footprints s ys hys l hly).1) hb

/-- **The link goes through the end of a frame and through that of a context** (B7.33, F9.c; S1 §73; S2 C6, C7): the leaves of the dead frame are of no active authority any more, and the reparenting takes nothing else from the chains. The frame that is resumed has the auxiliary fact of the suspended frames. -/
theorem headLink_pop (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hH : HeadLink st.S) {f p : Nat} (hp : ReparentAux.Pop st.S st'.S a f p) (hP : ∀ l < st.S.P.length, st'.S.flat.pframe l = st.S.flat.pframe l) : HeadLink st'.S := by
  have hnd := hk.1.1.1.nodup
  intro c b z g l hz za zo zh hg hl
  have hg₀ : g ∈ st.S.stk c := by
    rw [hp.stk c] at hg; split at hg
    · rename_i e; subst e; exact List.mem_of_mem_tail hg
    · exact hg
  rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
  · obtain ⟨y, hy, ya⟩ := active_before hs hlt ⟨z, hz, za⟩
    have hsv := succ_auth hs hy hz za
    have hyo : y.origin ≠ none := hsv.origin.elim (fun h => h ▸ zo) fun h => h.2.2.1
    have hyl : l ∈ y.footprint := hsv.footprint ▸ hl
    have hyh : y.holder = .frame g := (holder_back hs hy hz za zh).resolve_right fun h => by
      have := hk.1.1.1.bound g (SC.mem_frames_of hg₀)
      omega
    obtain ⟨r, hr, hra⟩ := hH c b y g l hy ya hyo hyh hg₀ hyl
    obtain ⟨r', hr', hrl⟩ := covered_live hk' hz za hl
    have hpl := hP l (hk.1.1.2.footprints b y hy l hyl).1
    obtain rfl : r' = r := Option.some.inj (hrl.symm.trans (hpl.trans hr))
    refine ⟨r', hrl, ?_⟩
    by_cases hca : c = a
    · subst hca
      have hc := hp.stk_c
      have hgt : g ∈ (st.S.stk c).tail := by rw [hp.stk c, ite_eq_left rfl] at hg; exact hg
      obtain ⟨p', rest, ht⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hgt)
      have hpp : p' = p := by
        have := ReparentAux.parC_of_mem hnd (show f ∈ st.S.stk c by rw [hc]; exact .head _)
        rw [hp.pf, hc, ht] at this
        simpa [parIn] using this.symm
      subst hpp
      have htop : (st'.S.view c).top = p' := SC.view_top (rest := rest) (by rw [hp.stk c, ite_eq_left rfl]; exact ht)
      have htop₀ : (st.S.view c).top = f := SC.view_top hc
      rw [htop]; rw [htop₀] at hra
      have hpm : p' ∈ st'.S.frames := SC.mem_frames_of (c := c) (by rw [hp.stk c, ite_eq_left rfl, ht]; exact .head _)
      refine (hp.ancestorC hk.1.1.1 hr' hpm).2 ?_
      have hrf : r' ≠ f := ((hp.mem_frames hnd).1 hr').2
      refine ⟨((hp.mem_frames hnd).1 hpm).1, ?_⟩
      have := hra.2.resolve_left hrf
      rw [chain_cons hp.pf (hk.1.1.1.parent f hp.f_mem p' hp.pf).2] at this
      exact List.mem_cons.1 this
    · have hstk : st'.S.stk c = st.S.stk c := by rw [hp.stk c, ite_eq_right hca]
      rw [top_same hstk hg₀]
      have hm : (st.S.view c).top ∈ st'.S.frames := by
        refine SC.mem_frames_of (c := c) ?_
        rw [hstk]
        cases e : st.S.stk c with
        | nil => rw [e] at hg₀; cases hg₀
        | cons x l => rw [SC.view_top e]; exact .head _
      exact (hp.ancestorC hk.1.1.1 hr' hm).2 hra
  · rcases succ_new hs hge hz with h | ⟨-, -, -, -, hC⟩
    · exact absurd h zo
    · have h₁ := hp.stk a
      have h₂ : st'.S.stk a = st.S.stk a := by unfold SC.stk; rw [hC]
      rw [h₂, ite_eq_left rfl, hp.stk_c] at h₁
      exact absurd (congrArg List.length h₁) (by simp)

end

/-! ## The storage that follows a value (B7.33, R1-M; S1 §63) -/

section
variable {s : S3} {src dst : Nat}

/-- What the value owns is owned by the destination after the transfer (S1 §63). -/
theorem owned_goes (hw : WF3 s) (hd : dst < s.P.length) {q : Nat} (h : OwnedIn s.P src q) : OwnedIn (transferEff s src dst).P dst q := by
  induction h with
  | @direct q o pl hpl ho hp =>
    obtain ⟨r', e, hr'⟩ := mvTo_part (h := .place o) hw hd hp
    exact .direct (pl := { pl with owner := .place r' }) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, hp, e]) rfl ((transfer_partOf s src dst _ _).2 hr')
  | @step q o pl hpl ho _ ih =>
    by_cases hp : partOf s.P o src
    · obtain ⟨r', e, hr'⟩ := mvTo_part (h := .place o) hw hd hp
      exact .direct (pl := { pl with owner := .place r' }) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, hp, e]) rfl ((transfer_partOf s src dst _ _).2 hr')
    · exact .step (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, hp]) ho ih

/-- What another place owns, and the value does not, is still owned by it. -/
theorem owned_stays {r q : Nat} (h : OwnedIn s.P r q) (hn : ¬ OwnedIn s.P src q) : OwnedIn (transferEff s src dst).P r q := by
  induction h with
  | @direct q o pl hpl ho hp =>
    have h₁ : ¬ partOf s.P o src := fun h => hn (.direct hpl ho h)
    exact .direct (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, h₁]) ho ((transfer_partOf s src dst _ _).2 hp)
  | @step q o pl hpl ho _ ih =>
    have h₁ : ¬ partOf s.P o src := fun h => hn (.direct hpl ho h)
    exact .step (pl := pl) (by rw [transfer_P_get, hpl]; simp [ho, heldIn, h₁]) ho (ih fun h => hn (.step hpl ho h))

/-- **The closure of the check is exactly the storage that follows the value** (B7.33, R1-M; S1 §63): what the destination owns after the transfer, and did not own before, is what the parts of the source owned. -/
theorem owned_exact (hw : WF3 s) (hd : dst < s.P.length) {q : Nat} : OwnedIn (transferEff s src dst).P dst q ↔ OwnedIn s.P src q ∨ OwnedIn s.P dst q := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · induction h with
    | @direct q o pl hpl ho hp =>
      rw [transfer_P_get] at hpl
      obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.1 hpl
      by_cases hh : heldIn s.P src p₀.owner
      · cases e : p₀.owner with
        | frame g => rw [e] at hh; exact hh.elim
        | place o' => rw [e] at hh; exact .inl (.direct hp₀ e hh)
      · rw [ite_eq_right hh] at ho; exact .inr (.direct hp₀ ho ((transfer_partOf s src dst _ _).1 hp))
    | @step q o pl hpl ho _ ih =>
      rw [transfer_P_get] at hpl
      obtain ⟨p₀, hp₀, rfl⟩ := Option.map_eq_some_iff.1 hpl
      by_cases hh : heldIn s.P src p₀.owner
      · cases e : p₀.owner with
        | frame g => rw [e] at hh; exact hh.elim
        | place o' => rw [e] at hh; exact .inl (.direct hp₀ e hh)
      · rw [ite_eq_right hh] at ho
        exact ih.imp (.step hp₀ ho) (.step hp₀ ho)
  · by_cases hs : OwnedIn s.P src q
    · exact owned_goes hw hd hs
    · exact owned_stays (h.resolve_left hs) hs

/-- A storage has the frame of the place that owns it. -/
theorem owned_frame (hw : WF3 s) {r q f : Nat} (hf : FrameOf s r f) (h : OwnedIn s.P r q) : FrameOf s q f := by
  induction h with
  | direct hpl ho hp =>
    obtain ⟨pr, ps, h₁, h₂, h₃⟩ := hw.ownerOf hp
    exact .place hpl ho (pframe_iff.1 ((pframe_eq_of_owner h₂ h₁ h₃).trans (pframe_iff.2 hf)))
  | step hpl ho _ ih => exact .place hpl ho ih

end

/-! ### Along the transfers of a creation (S2 C5; B7.5, phase 2) -/

section
variable {a : Nat}

/-- The state at the start of a transfer is that which some of the transfers have left. -/
theorem point_after : ∀ {vs : List (Nat × Nat)} {T : SC}, ∀ x ∈ transferPoints a T vs, ∃ ws, x.1 = transfersEff a T ws
  | [], _, _, h => by cases h
  | v :: vs, T, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨[], rfl⟩
    · obtain ⟨ws, e⟩ := point_after x h
      exact ⟨v :: ws, e⟩

/-- A storage that follows no source keeps its frame. -/
theorem transfers_stay : ∀ {vs : List (Nat × Nat)} {T : SC} {l g : Nat}, FrameOf T.flat l g → (∀ x ∈ transferPoints a T vs, ¬ OwnedIn x.1.P x.2.1 l) → FrameOf (transfersEff a T vs).flat l g
  | [], _, _, _, h, _ => h
  | v :: _, T, _, _, h, hn => transfers_stay (T := transferEffC T a v.1 v.2) (frame_stays (src := v.1) (dst := v.2) h (hn _ (.head _))) fun x hx => hn x (.tail _ hx)

/-- A storage that a destination owns is still owned by a destination after the later transfers: a later source can be this very storage, and what it owns goes to its own destination. -/
theorem transfers_hold {k : K} {fin : S3} {D : List Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin a T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2 ∧ v.2 ∈ D) →
    ∀ {l : Nat}, (∃ d ∈ D, OwnedIn T.P d l) → ∃ d ∈ D, OwnedIn (transfersEff a T vs).P d l
  | [], _, _, _, _, _, h => h
  | v :: vs, T, ⟨hp, hrest⟩, hk, hD, l, ⟨d, hd, ho⟩ => by
    have hv := hD v (.head _)
    refine transfers_hold (T := transferEffC T a v.1 v.2) hrest (valTransfer_base hk hp hv.1) (fun w hw => ⟨TransferPreserveAux.transfer_frameOwned (hD w (.tail _ hw)).1, (hD w (.tail _ hw)).2⟩) ?_
    by_cases hs : OwnedIn T.P v.1 l
    · exact ⟨v.2, hv.2, owned_goes (s := T.flat) hk.2.1 hp.dstUsable.lt hs⟩
    · exact ⟨d, hd, owned_stays (s := T.flat) ho hs⟩

/-- **The storage that follows a source is owned by a destination at the end** (B7.33, R1-M; S2 C5). -/
theorem transfers_go {k : K} {fin : S3} {D : List Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, ValTransfersPre k fin a T vs → TransferPreserveAux.KBase T → (∀ v ∈ vs, TransferPreserveAux.FrameOwned T.P v.2 ∧ v.2 ∈ D) →
    ∀ {l : Nat}, (∃ x ∈ transferPoints a T vs, OwnedIn x.1.P x.2.1 l) → ∃ d ∈ D, OwnedIn (transfersEff a T vs).P d l
  | [], _, _, _, _, _, ⟨_, h, _⟩ => by cases h
  | v :: vs, T, ⟨hp, hrest⟩, hk, hD, l, ⟨x, hx, ho⟩ => by
    have hv := hD v (.head _)
    have hk₁ := valTransfer_base hk hp hv.1
    have hD₁ : ∀ w ∈ vs, TransferPreserveAux.FrameOwned (transferEffC T a v.1 v.2).P w.2 ∧ w.2 ∈ D := fun w hw => ⟨TransferPreserveAux.transfer_frameOwned (hD w (.tail _ hw)).1, (hD w (.tail _ hw)).2⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact transfers_hold (T := transferEffC T a v.1 v.2) hrest hk₁ hD₁ ⟨v.2, hv.2, owned_goes (s := T.flat) hk.2.1 hp.dstUsable.lt ho⟩
    · exact transfers_go (T := transferEffC T a v.1 v.2) hrest hk₁ hD₁ ⟨x, hx, ho⟩

/-- A place that a frame owns itself stays so (S1 §63). -/
theorem transfers_root {n d : Nat} : ∀ {vs : List (Nat × Nat)} {T : SC}, (∃ pl, T.P[d]? = some pl ∧ pl.owner = .frame n) → ∃ pl, (transfersEff a T vs).P[d]? = some pl ∧ pl.owner = .frame n
  | [], _, h => h
  | v :: vs, T, ⟨pl, h, ho⟩ => transfers_root (T := transferEffC T a v.1 v.2) ⟨pl, by
      show (transferEff (T.view a) v.1 v.2).P[d]? = _
      rw [transfer_P_get, show (T.view a).P[d]? = _ from h]; simp [ho, heldIn], ho⟩

/-- A destination of a creation is a root local that the new frame owns (S2 C5, item 2). -/
theorem fresh_root {S : SC} {ls : LocalShape} {d : Nat} (h : FreshRootLocal S ls d) : ∃ pl, (spawnCreate S a ls).P[d]? = some pl ∧ pl.owner = .frame S.nF := by
  obtain ⟨i, hi, rfl⟩ := h
  have hil : i < ls.toShape.length := List.mem_range.1 (List.mem_filter.1 hi).1
  show ∃ pl, (enterP (S.view a) ls)[S.P.length + i]? = some pl ∧ _
  simp only [enterP, shapeP, SC.view, SC.flat]
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hil]
  refine ⟨_, rfl, ?_⟩
  simp only [shapeOwner, LocalShape.toShape, List.getElem?_map]
  cases ls[i]? <;> rfl

/-- **The frames of the existing places after a creation** (S2 C4, C5; B7.33): a place that follows no source keeps its frame; the others have the new one, and a destination owns them. -/
theorem launch_frames {k : K} {S : SC} {ps : List Nat} {ls : LocalShape} {vs : List (Nat × Nat)} (hk : KInvCA S) (hw' : WF3 (launchEff S a ps ls vs).flat) (hc : S.Live a) (hp : LaunchPre k S a ps ls vs) {l g : Nat} (hl : S.flat.pframe l = some g) :
    (launchEff S a ps ls vs).flat.pframe l = some g ∨ (launchEff S a ps ls vs).flat.pframe l = some S.nF ∧ (∃ v ∈ vs, OwnedIn (launchEff S a ps ls vs).P v.2 l) ∧ ∃ x ∈ transferPoints a (spawnCreate S a ls) vs, OwnedIn x.1.P x.2.1 l := by
  have hlt : l < S.P.length := (pframe_iff.1 hl).lt
  have made : ∀ ps, (spawnEff S a ps ls).flat.pframe l = some g := fun ps => (S3.pframe_congr (s := enterEff (S.view a) ps ls) (s' := (spawnEff S a ps ls).flat) rfl l).trans <| (enter_pframe_old (s := S.view a) (ps := ps) (ls := ls) (SC.wf3_view hk.1.1.1 hk.1.1.2 hc) hlt).trans ((S3.pframe_congr (s := S.flat) (s' := S.view a) rfl l).trans hl)
  cases vs with
  | nil => exact .inl (made ps)
  | cons v vs =>
    have hp : SpawnValPre k S a ps ls (v :: vs) := hp
    obtain ⟨hb₁, hb₂⟩ := launch_base hk hp
    have hP : (launchEff S a ps ls (v :: vs)).P = (transfersEff a (spawnCreate S a ls) (v :: vs)).P := rfl
    by_cases hm : ∃ x ∈ transferPoints a (spawnCreate S a ls) (v :: vs), OwnedIn x.1.P x.2.1 l
    · obtain ⟨d, hd, ho⟩ := transfers_go hp.transfers hb₁ (fun w hw => ⟨hb₂ w hw, List.mem_map_of_mem (f := Prod.snd) hw⟩) hm
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hd
      refine .inr ⟨?_, ⟨w, hw, ho⟩, hm⟩
      obtain ⟨pl, hpl, ho'⟩ := transfers_root (a := a) (vs := v :: vs) (fresh_root (a := a) (hp.freshDst w hw))
      exact pframe_iff.2 (owned_frame hw' (.frame (pl := pl) hpl ho') ho)
    · have := transfers_stay (a := a) (vs := v :: vs) (T := spawnCreate S a ls) (pframe_iff.1 (made [])) fun x hx h => hm ⟨x, hx, h⟩
      exact .inl (pframe_iff.2 ((FrameOf.congr (s' := (launchEff S a ps ls (v :: vs)).flat) (s := (transfersEff a (spawnCreate S a ls) (v :: vs)).flat) rfl).2 this))

end

/-! ## The link along a disciplined execution (B7.33, F9.c) -/

section
variable {a c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} {X : Type}

/-- **The link goes through an entry of a frame** (B7.33, F9.c; S1 §72): the new frame receives derivatives of the frame that yields them, which becomes its parent. -/
theorem headLink_enter (hk : KInvCA st.S) (hs : Succ a d st o w st') (hH : HeadLink st.S) {ps : List Nat} {ls : LocalShape} (hpre : EnterPreC st.S a ps ls) (hS : st'.S = enterEffC st.S a ps ls) : HeadLink st'.S := by
  have hpush := PreservationAux.enter_push (ps := ps) (ls := ls) hk.1.1.1 hpre.callerLive
  rw [← hS] at hpush
  have hstk : ∀ i, st'.S.stk i = if i = a then st.S.nF :: st.S.stk a else st.S.stk i := fun i => by rw [hS]; exact PreservationAux.enter_stk hpre.callerLive i
  obtain ⟨t, rest, ha⟩ := List.exists_cons_of_ne_nil hpre.callerLive
  have hta : (st.S.view a).top = t := SC.view_top ha
  have htm : t ∈ st.S.stk a := by rw [ha]; exact .head _
  have hlive : st.S.Live a := SC.live_of_stk hpre.callerLive
  -- the frame of an existing place, and the ancestry of the frame that yields
  have old : ∀ {f l : Nat}, l < st.S.P.length → Beneath st.S f l → Beneath st'.S f l := fun {f l} hl ⟨g, h₁, h₂⟩ => by
    refine ⟨g, ?_, hpush.ancestorC hk.1.1.1 h₂⟩
    rw [hS]
    exact (S3.pframe_congr (s := enterEff (st.S.view a) ps ls) (s' := (enterEffC st.S a ps ls).flat) rfl l).trans <| (enter_pframe_old (s := st.S.view a) (ps := ps) (ls := ls) (SC.wf3_view hk.1.1.1 hk.1.1.2 hlive) hl).trans ((S3.pframe_congr (s := st.S.flat) (s' := st.S.view a) rfl l).trans h₁)
  have up : st'.S.ancestorC t st.S.nF := by
    refine ⟨(hpush.mem _).2 (.inl rfl), .inr ?_⟩
    rw [chain_cons (by rw [hpush.parNew, ha]; rfl) (hk.1.1.1.bound t (SC.mem_frames_of htm))]
    exact .head _
  have hfr' : FramesC st'.S := hpush.framesC hk.1.1.1
  have new : (st'.S.view a).top = st.S.nF := SC.view_top (rest := st.S.stk a) (by rw [hstk, ite_eq_left rfl])
  intro c b z f l hz za zo zh hf hl
  rcases Nat.lt_or_ge b st.S.A.length with hlt | hge
  · obtain ⟨y, hy, ya⟩ := active_before hs hlt ⟨z, hz, za⟩
    have hsv := succ_auth hs hy hz za
    have hyo : y.origin ≠ none := hsv.origin.elim (fun h => h ▸ zo) fun h => h.2.2.1
    have hyl : l ∈ y.footprint := hsv.footprint ▸ hl
    have hll := (hk.1.1.2.footprints b y hy l hyl).1
    -- held by a frame of `a`: of the ancestry of the frame that has yielded
    have mine : ∀ g ∈ st.S.stk a, y.holder = .frame g → Beneath st'.S st.S.nF l := fun g hg hh => by
      obtain ⟨r, h₁, h₂⟩ := old hll (hH a b y g l hy ya hyo hh hg hyl)
      rw [hta] at h₂
      exact ⟨r, h₁, ancestorC_trans hfr' h₂ up⟩
    rw [hstk] at hf
    rcases holder_back hs hy hz za zh with hh | ⟨hfn, hh, -⟩
    · split at hf
      · rename_i e; subst e
        rw [new]
        rcases List.mem_cons.1 hf with rfl | hf
        · have := hk.1.1.2.holders b y hy ya
          rw [hh] at this
          exact absurd (hk.1.1.1.bound _ this) (Nat.lt_irrefl _)
        · exact mine f hf hh
      · rename_i hca
        rw [top_same (by rw [hstk, ite_eq_right hca]) hf]
        exact old hll (hH c b y f l hy ya hyo hh hf hyl)
    · split at hf
      · rename_i e; subst e
        rw [new]
        exact mine t htm (by rw [hh, hta])
      · rename_i hca
        exact absurd (hk.1.1.1.bound f (SC.mem_frames_of hf)) (by omega)
  · have he := enterEffC_effect hpre
    rw [← hS] at he
    exact absurd (he.roots b z hge hz).2.1 zo

/-- **The link goes through a transfer that the discipline admits** (B7.33, F9.c; S1 §63): the storage that follows the value takes the frame of the destination. The executor has a right there, so this frame is of its ancestry; a frame of another context covers nothing of this storage, or the destination is of the ancestry of the source. -/
theorem headLink_transfer (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hH : HeadLink st.S) {src dst : Nat} (hpre : TransferPreC Θ.ks.toK st.S a src dst) (hS : st'.S = transferEffC st.S a src dst) (hd : Homeward st.S src dst ∨ Unlent st.S a src) : HeadLink st'.S := by
  have hw : WF3 st.S.flat := hk.1.1.2
  have hC : st'.S.C = st.S.C := by rw [hS]; rfl
  have hP : st'.S.P = (transferEff st.S.flat src dst).P := by rw [hS]; rfl
  have hstk : ∀ c, st'.S.stk c = st.S.stk c := fun c => by unfold SC.stk; rw [hC]
  have hdl : dst < st.S.P.length := hpre.dstUsable.lt
  intro c b z f l hz za zo zh hf hl
  rw [hstk] at hf
  rw [top_same (hstk c) hf]
  have hlt : b < st.S.A.length := by
    have := lt_of_getElem? hz
    rwa [hS, show (transferEffC st.S a src dst).A.length = st.S.A.length from by simp [transferEffC, SC.set, transferEff, SC.view, SC.flat]] at this
  obtain ⟨y, hy, ya⟩ := active_before hs hlt ⟨z, hz, za⟩
  have hsv := succ_auth hs hy hz za
  have hyo : y.origin ≠ none := hsv.origin.elim (fun h => h ▸ zo) fun h => h.2.2.1
  have hyl : l ∈ y.footprint := hsv.footprint ▸ hl
  have hyh : y.holder = .frame f := (holder_back hs hy hz za zh).resolve_right fun h => by
    have := hk.1.1.1.bound f (SC.mem_frames_of hf)
    omega
  have hb := hH c b y f l hy ya hyo hyh hf hyl
  obtain ⟨g, hg, hga⟩ := hb
  by_cases ho : OwnedIn st.S.P src l
  · -- the frame of the destination, before and after
    obtain ⟨gd, hgd, hgt⟩ := hH.right hk hpre.dstRight hdl
    have hlive : st.S.Live a := SC.live_of_hasRight hpre.dstRight
    have hnd : ¬ OwnedIn st.S.P src dst := fun h => by
      have hu : st'.S.flat.Usable dst := S3.Usable.mono (s' := transferEff (st.S.view a) src dst) (s := st'.S.flat) (by rw [hS]; rfl) (fun f hf => by rw [hS]; exact (SC.mem_view_F hlive).1 hf) (fun q hq => by rw [hS]; exact hq) hpre.dstUsableAfter
      refine EndFree.not_ownedIn_chain hk'.1.1.2 hu (.inl rfl) ?_
      show OwnedIn st'.S.P dst dst
      rw [hP]; exact owned_goes (s := st.S.flat) hw hdl h
    have hfd : FrameOf st'.S.flat dst gd := (FrameOf.congr (s' := st'.S.flat) (s := transferEff st.S.flat src dst) hP).2 (frame_stays (pframe_iff.1 hgd) hnd)
    have hfl : st'.S.flat.pframe l = some gd := pframe_iff.2 (owned_frame hk'.1.1.2 hfd (by show OwnedIn st'.S.P dst l; rw [hP]; exact owned_goes (s := st.S.flat) hw hdl ho))
    -- it is of the ancestry of the current frame
    have hanc : st.S.ancestorC gd (st.S.view c).top := by
      rcases hd with hd | hd
      · obtain ⟨gs, hgs, -⟩ := hH.right hk hpre.srcRight hpre.srcUsable.lt
        cases (pframe_iff.2 (owned_frame hw (pframe_iff.1 hgs) ho)).symm.trans hg
        unfold Homeward at hd
        rw [hgs, hgd] at hd
        exact ancestorC_trans hk.1.1.1 hd hga
      · by_cases hca : c = a
        · subst hca; exact hgt
        · refine absurd (show Trailed st.S src b from .inl ⟨l, ?m, ho⟩) (hd b (List.mem_range.2 hlt) ?w)
          case m => unfold S3.afp; rw [show st.S.flat.A[b]? = some y from hy]; exact hyl
          case w =>
            unfold Withheld
            rw [show st.S.A[b]? = some y from hy]
            exact ⟨ya, hyo, f, List.mem_filter.2 ⟨SC.mem_frames_of hf, decide_eq_true fun h => hca (ReparentAux.stk_unique hk.1.1.1.nodup hf h)⟩, hyh⟩
    exact ⟨gd, hfl, by have hf' : st'.S.frames = st.S.frames := by unfold SC.frames; rw [hC, funext hstk]
                       have hp : st'.S.parC = st.S.parC := funext fun d => by unfold SC.parC SC.ctxOf SC.ctxParent; rw [hC, funext hstk]
                       unfold SC.ancestorC at hanc ⊢; rw [hf', hp]; exact hanc⟩
  · refine beneath_same hC ?_ ⟨g, hg, hga⟩
    rw [hg]
    exact pframe_iff.2 ((FrameOf.congr (s' := st'.S.flat) (s := transferEff st.S.flat src dst) hP).2 (frame_stays (pframe_iff.1 hg) ho))

/-- **The link goes through a creation that the discipline admits** (B7.33, F9.c; S2 C4, C5): the storage that follows a transferred value takes the new frame; the frames of the other contexts cover nothing of it, those of the creator neither, and the new context has it in its own frame. -/
theorem headLink_launch {W : Crew Θ X} (hk : KInvCA st.S) (hk' : KInvCA st'.S) {ps : List Nat} {s : UnitShape} {vs : List (Nat × Nat × Nat)} (hs : Succ a (.launch ps s vs : Demand Θ) st o w st') (hd : W.Lending a ps s vs st) (hH : HeadLink st.S) : HeadLink st'.S := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hS : st'.S = launchEff st.S a ps (s.at st.S.P.length) (boards st.S vs) := hS
  have hpre : LaunchPre Θ.ks.toK st.S a ps (s.at st.S.P.length) (boards st.S vs) := hpre
  have hC : st'.S.C = (spawnEff st.S a ps (s.at st.S.P.length)).C := by
    rw [hS]
    cases boards st.S vs with
    | nil => rfl
    | cons v vs => exact transfersEff_C a (spawnCreate st.S a (s.at st.S.P.length)) (v :: vs)
  have hne : st.S.stk a ≠ [] := by
    cases hv : boards st.S vs with
    | nil => rw [hv] at hpre; exact hpre.creatorLive
    | cons v vs => rw [hv] at hpre; exact hpre.creatorLive
  have hlive : st.S.Live a := SC.live_of_stk hne
  have hstk : ∀ i, st'.S.stk i = if i < st.S.C.length then st.S.stk i else if i = st.S.C.length then [st.S.nF] else [] := fun i => by
    rw [← PreservationAux.spawn_stk (s := st.S) (c := a) (ps := ps) (ls := s.at st.S.P.length) i]; unfold SC.stk; rw [hC]
  -- the ancestry is that of the state where the context is created
  have hfr : st'.S.frames = (spawnEff st.S a ps (s.at st.S.P.length)).frames := by unfold SC.frames; rw [hC, funext (f := st'.S.stk) (g := (spawnEff st.S a ps (s.at st.S.P.length)).stk) fun i => by unfold SC.stk; rw [hC]]
  have hpar : st'.S.parC = (spawnEff st.S a ps (s.at st.S.P.length)).parC := funext fun d => by
    unfold SC.parC SC.ctxOf SC.ctxParent; rw [hC, funext (f := st'.S.stk) (g := (spawnEff st.S a ps (s.at st.S.P.length)).stk) fun i => by unfold SC.stk; rw [hC]]
  have hpush := PreservationAux.spawn_push (ps := ps) (ls := s.at st.S.P.length) hk.1.1.1 hne
  obtain ⟨t, rest, ha⟩ := List.exists_cons_of_ne_nil hne
  have hta : (st.S.view a).top = t := SC.view_top ha
  have htm : t ∈ st.S.stk a := by rw [ha]; exact .head _
  have keep : ∀ {g f : Nat}, st.S.ancestorC g f → st'.S.ancestorC g f := fun {g f} h => by
    have := hpush.ancestorC hk.1.1.1 h
    unfold SC.ancestorC at this ⊢; rwa [hfr, hpar]
  have hnew : st.S.nF ∈ st'.S.frames := by rw [hfr]; exact (hpush.mem _).2 (.inl rfl)
  have up : st'.S.ancestorC t st.S.nF := by
    refine ⟨hnew, .inr ?_⟩
    rw [chain_cons (by rw [hpar, hpush.parNew, ha]; rfl) (hk.1.1.1.bound t (SC.mem_frames_of htm))]
    exact .head _
  intro c b z f l hz za zo zh hf hl
  have hz₀ := hz
  rw [hS] at hz₀
  rcases launch_auth hz₀ with ⟨y, hy, hu, hold⟩ | ⟨-, hr⟩
  · have hlt := lt_of_getElem? hy
    have ya : y.active = true := hu.active ▸ za
    have hyo : y.origin ≠ none := hu.origin ▸ zo
    have hyl : l ∈ y.footprint := hu.footprint ▸ hl
    have hll := (hk.1.1.2.footprints b y hy l hyl).1
    -- the frame of the leaf after the creation
    have moves : ∀ {g : Nat}, st.S.flat.pframe l = some g → st'.S.flat.pframe l = some g ∨ st'.S.flat.pframe l = some st.S.nF ∧ (∃ v ∈ boards st.S vs, OwnedIn st'.S.P v.2 l) ∧ ∃ x ∈ transferPoints a (spawnCreate st.S a (s.at st.S.P.length)) (boards st.S vs), OwnedIn x.1.P x.2.1 l := fun {g} hg => by
      have := launch_frames hk (by rw [← hS]; exact hk'.1.1.2) hlive hpre hg
      rwa [← hS] at this
    rcases hold with ⟨hm, hh⟩ | ⟨hm, hh⟩
    · -- yielded: the new context has it
      rw [zh] at hh; cases hh
      have hc : c = st.S.C.length := by
        rw [hstk] at hf
        split at hf
        · exact absurd (hk.1.1.1.bound _ (SC.mem_frames_of hf)) (Nat.lt_irrefl _)
        · split at hf
          · assumption
          · cases hf
      have htop : (st'.S.view c).top = st.S.nF := SC.view_top (rest := []) (by rw [hstk, hc, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl])
      rw [htop]
      have hyh : y.holder = .frame t := by
        rcases holder_back hs hy hz za zh with hh | ⟨-, hh, -⟩
        · have := hk.1.1.2.holders b y hy ya
          rw [hh] at this
          exact absurd (hk.1.1.1.bound _ this) (Nat.lt_irrefl _)
        · rw [hh, hta]
      obtain ⟨g, hg, hga⟩ := hH a b y t l hy ya hyo hyh htm hyl
      rw [hta] at hga
      rcases moves hg with h | ⟨h, -⟩
      · exact ⟨g, h, ancestorC_trans hk'.1.1.1 (keep hga) up⟩
      · exact ⟨_, h, ancestorC_refl hnew⟩
    · -- kept: no frame that keeps it covers what has moved
      have hyh : y.holder = .frame f := by
        rw [zh] at hh
        rcases hh with h | ⟨_, _, _, h⟩
        · exact h.symm
        · cases h
      have hfn : f ≠ st.S.nF := fun e => by
        have := hk.1.1.2.holders b y hy ya
        rw [hyh, e] at this
        exact absurd (hk.1.1.1.bound _ this) (Nat.lt_irrefl _)
      have hfc : f ∈ st.S.stk c := by
        rw [hstk] at hf
        split at hf
        · exact hf
        · split at hf
          · exact absurd (List.mem_singleton.1 hf) hfn
          · cases hf
      rw [top_same (by rw [hstk, ite_eq_left (ReparentAux.stk_lt hfc)]) hfc]
      obtain ⟨g, hg, hga⟩ := hH c b y f l hy ya hyo hyh hfc hyl
      rcases moves hg with h | ⟨-, ⟨v, hv, hov⟩, x, hx, hox⟩
      · exact ⟨g, h, keep hga⟩
      · by_cases hca : c = a
        · subst hca
          refine absurd ?_ (hd.given v hv b (List.mem_range.2 (by rw [← hS]; exact lt_of_getElem? hz)) ?_)
          · rw [← hS]
            refine .inl ⟨l, ?_, hov⟩
            unfold S3.afp; rw [show st'.S.flat.A[b]? = some z from hz]; exact hl
          · rw [← hS]
            unfold Withheld
            rw [hz]
            exact ⟨za, zo, f, hfc, zh⟩
        · obtain ⟨ws, hw⟩ := point_after x hx
          have hxl : b < x.1.A.length := by
            rw [hw, (transfers_deps a ws _).1]
            show b < (enterEff (st.S.view a) [] (s.at st.S.P.length)).A.length
            simp only [enterEff, List.length_append, length_mapI]
            exact Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)
          obtain ⟨zx, hzx⟩ : ∃ zx, x.1.A[b]? = some zx := ⟨_, List.getElem?_eq_getElem hxl⟩
          have hux : Upheld y zx ∧ zx.holder = .frame f := by
            rw [hw] at hzx
            obtain ⟨y₁, h₁, h₂, h₃⟩ := transfers_auth a ws _ b zx hzx
            obtain ⟨y₂, g₁, g₂, g₃⟩ := launch_auth_old (c := a) (ps := []) (ls := s.at st.S.P.length) (vs := []) hy
            cases (show (spawnEff st.S a [] (s.at st.S.P.length)).A[b]? = some y₁ from h₁).symm.trans g₁
            refine ⟨g₂.trans h₂, ?_⟩
            rcases g₃ with ⟨h, -⟩ | ⟨-, h⟩
            · cases h
            · rw [hyh] at h; rw [h.frame] at h₃; exact h₃.frame
          have hxC : x.1.C = (spawnEff st.S a ps (s.at st.S.P.length)).C := by rw [hw, transfersEff_C]; rfl
          have hxs : ∀ i, x.1.stk i = st'.S.stk i := fun i => by unfold SC.stk; rw [hxC, hC]
          refine absurd ?_ (hd.clear x hx b (List.mem_range.2 hxl) ?_)
          · refine .inl ⟨l, ?_, hox⟩
            unfold S3.afp; rw [show x.1.flat.A[b]? = some zx from hzx]; show l ∈ zx.footprint; rw [hux.1.footprint]; exact hyl
          · unfold Withheld
            rw [hzx]
            refine ⟨hux.1.active ▸ ya, hux.1.origin ▸ hyo, f, List.mem_filter.2 ⟨SC.mem_frames_of (c := c) (by rw [hxs]; exact hf), decide_eq_true fun h => ?_⟩, hux.2⟩
            rw [hxs, hstk] at h
            split at h
            · exact hca (ReparentAux.stk_unique hk.1.1.1.nodup hfc h)
            · split at h
              · exact hfn (List.mem_singleton.1 h)
              · cases h
  · exact absurd hr.origin zo

/-- **The link goes through each disciplined step** (B7.33, F9.c): every family of operations, of whatever context. The discipline counts at the O4 and at the transfers of a C5 only; the acquisition of a mutex goes through its slot; the others give nothing but to the frame that exercises, or change neither holder nor owner. -/
theorem headLink_step {W : Crew Θ X} {p : Past Θ X} (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ a d st o w st') (hd : W.Orderly a p d st) (hH : HeadLink st.S) : HeadLink st'.S := by
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have places : st'.S.P = st.S.P → ∀ l < st.S.P.length, st'.S.flat.pframe l = st.S.flat.pframe l := fun e l _ => S3.pframe_congr e l
  have popped : ∀ {f p : Nat}, ReparentAux.Pop st.S st'.S a f p → st'.S.P = st.S.P → HeadLink st'.S := fun h e => headLink_pop hk hk' hs hH h (places e)
  have released : ∀ x, (releaseEff (st.S.view a) x).P = st.S.P := fun x => by unfold releaseEff; split <;> rfl
  cases d with
  | value | pure | readV | follow | observe | join | write | store | rmw | depend | pin | unpin | derive | bootDerive | split | endV | free => exact headLink_steady hk hk' hs hH (by rw [hS]; rfl) (places (by rw [hS]; rfl))
  | cas => exact headLink_steady hk hk' hs hH (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)) (places (by rw [hS]; cases o <;> first | rfl | (rename_i b; cases b <;> rfl)))
  | alloc x ow s =>
    refine headLink_steady hk hk' hs hH (by rw [hS]; rfl) fun l hl => ?_
    rw [hS]
    exact (S3.pframe_congr (s := allocEff st.S.flat ow (s.at st.S.P.length)) rfl l).trans (Alloc.pframe_old hk.1.1.2 hl)
  | release x => exact headLink_steady hk hk' hs hH (by rw [hS]; rfl) (places (by rw [hS]; exact released x))
  | install x a' p =>
    refine headLink_steady hk hk' hs hH (by rw [hS]; rfl) (places (by rw [hS]; show (storeEff (st.S.view a) x p).P = _; unfold storeEff; split <;> rfl))
  | mutex op =>
    cases op with
    | create | recover => exact headLink_steady hk hk' hs hH (by rw [hS]; rfl) (places (by rw [hS]; rfl))
    | unlock m g => exact headLink_steady hk hk' hs hH (by rw [hS]; rfl) (places (by rw [hS]; exact released g.1))
    | acquire m s =>
      cases hg : guardOf Θ.L st.S m.2 with
      | none => exact headLink_steady hk hk' hs hH (by rw [hS]; simp only [effS, hg]) (places (by rw [hS]; simp only [effS, hg]))
      | some g => exact headLink_steady hk hk' hs hH (by rw [hS]; simp only [effS, hg]; rfl) (places (by rw [hS]; simp only [effS, hg]; rfl))
  | transfer x src a' dst => exact headLink_transfer hk hk' hs hH hpre (by rw [hS]; rfl) hd
  | launch ps s vs => exact headLink_launch hk hk' hs hd hH
  | bootEnter ps ls₀ => exact headLink_enter hk hs hH hpre hS
  | enter ps s => exact headLink_enter hk hs hH hpre hS
  | bootExit =>
    have hpre : ExitPreC Θ.ks.toK st.S a := hpre
    exact popped (by rw [hS]; exact exitEffC_pop hk.1.1.1.nodup hpre.hasCaller) (by rw [hS]; rfl)
  | exit =>
    have hpre : ExitPreC Θ.ks.toK st.S a := hpre
    exact popped (by rw [hS]; exact exitEffC_pop hk.1.1.1.nodup hpre.hasCaller) (by rw [hS]; rfl)
  | finish =>
    have hpre : TermPre Θ.ks.toK st.S a := hpre
    exact popped (by rw [hS]; exact termEffC_pop hk.1.1.1.nodup hpre.initialOnly fun e => by have := hpre.hasParent; rw [e] at this; exact this) (by rw [hS]; rfl)

/-- **The link holds at the initialization** (B7.33, F9.c; S1 §47): there are root authorities only. -/
theorem headLink_init {P : Program Θ X} : HeadLink P.initShared.S := fun _ _ y _ _ hy _ ho => by
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? (show (S3.init P.statics).A[_]? = some y from hy))
  exact absurd rfl ho

end

end Ern.ControlFlow
