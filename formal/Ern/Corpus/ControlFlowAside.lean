import Ern.Corpus.ControlFlowRetained
import Ern.Corpus.ControlFlowRunning
import Ern.ControlFlow.Foreign

/-!
# Control flow corpus: what a context touches, and what its steps leave to a pattern (test module)

`Aside a L Y`: a public relation between two states, on the kernel and the contents only, which says that a step of the context `a` touches what is its own, the leaves `L` and the authorities `Y` that have been yielded to it (B7.1; B7.2). It names no body, no plan and no execution.

* `Ours`, `Taken`: what is the own of a context, and to what it can give an authority or a storage;
* `Fit.aside`: a pattern of another context goes through such a step; if the step ends the context `a`, the roles that this one had received are ended.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Roles

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points

/-- A frame of the context `a`, or a place of one of its frames (S2 C2; S1 §40). -/
def Ours (S : SC) (a : Nat) : Holder → Prop
  | .frame f => f ∈ S.stk a
  | .place q => ∃ f ∈ S.stk a, S.flat.pframe q = some f

/-- The context `a` holds the active authority `x`, itself or by a place of its frames. -/
def OursA (S : SC) (a x : Nat) : Prop := ∃ z, S.A[x]? = some z ∧ z.active = true ∧ Ours S a z.holder

/-- To what a step of the context `a` gives an authority or a storage: one of its frames, a place of its own on which it has `Modify`, or what the step creates. -/
def Taken (s : Shared) (a : Nat) : Holder → Prop
  | .frame f => f ∈ s.S.stk a ∨ s.S.nF ≤ f
  | .place q => (Ours s.S a (.place q) ∧ HasRight (s.S.view a) .modify q) ∨ s.S.P.length ≤ q

/-- The places that are not usable have no anchor. -/
def Clean (S : SC) : Prop := ∀ r < S.P.length, ¬ S.flat.Usable r → S.D r = []

/-- **The step of the context `a` touches its own things only**, with the leaves `L` and the authorities `Y` that it has received (B7.1; B7.2; B7.33):

* `rows`, `made`: the active authorities of the others are the same; a new one, or one that moves, is its own, and derives from its own ones;
* `sites`, `cells`: the storages of the others are the same, with their anchors, and with their contents but on `L`, whose leaves stay initialized; none of them starts to owe its end;
* `anchors`: a new anchor is one of its own authorities; `pins`, `lib`: no pin and no mutex changes;
* `lents`, `yields`: it has `Modify` on the leaves that it has received; and the authorities that it has received stay as they are while it lives, and are ended with it, without any place that depends on them;
* `lives`, `clean`: no other context ends; and a storage that ends keeps no anchor. -/
structure Aside (a : Nat) (L Y : List Nat) (s s' : Shared) : Prop where
  rows : ∀ (b : Nat) (y : Authority), s.S.A[b]? = some y → y.active = true → ¬ Ours s.S a y.holder → s'.S.A[b]? = some y
  made : ∀ (b : Nat) (y : Authority), s'.S.A[b]? = some y → y.active = true → s.S.A[b]? = some y ∨
    (∀ x, y.origin = some x → OursA s.S a x ∨ s.S.A.length ≤ x ∨ ∃ y₀ : Authority, s.S.A[b]? = some y₀ ∧ y₀.active = true ∧ y₀.origin = some x) ∧ Taken s a y.holder
  sites : ∀ (r : Nat) (z : Place), s'.S.P[r]? = some z → s.S.P[r]? = some z ∨ (r < s.S.P.length → Ours s.S a (.place r)) ∧ Taken s a z.owner
  cells : ∀ r < s.S.P.length, ¬ Ours s.S a (.place r) → s'.S.dead r = s.S.dead r ∧ (∀ x, x ∈ s'.S.D r ↔ x ∈ s.S.D r) ∧
    (isLeaf s.S.P r → (s.S.I r = .init → s'.S.I r = .init) ∧ (s.V r ≠ some 49 → s'.V r ≠ some 49) ∧ (r ∉ L → s'.S.I r = s.S.I r ∧ s'.V r = s.V r))
  anchors : ∀ r < s'.S.P.length, ∀ x ∈ s'.S.D r, (r < s.S.P.length ∧ x ∈ s.S.D r) ∨ OursA s.S a x ∨ s.S.A.length ≤ x
  pins : s'.S.pins = s.S.pins
  lib : s'.L = s.L
  lents : ∀ l ∈ L, HasRight (s.S.view a) .modify l
  lives : ∀ b, b ≠ a → lifeOf s.S b ≠ none → lifeOf s'.S b = lifeOf s.S b
  clean : Clean s.S → Clean s'.S
  yields : ∀ e ∈ Y, (lifeOf s'.S a ≠ some .done → ∀ y : Authority, s.S.A[e]? = some y → y.active = true → s'.S.A[e]? = some y) ∧
    (lifeOf s'.S a = some .done → ¬ s'.S.flat.Active e ∧ ∀ r < s'.S.P.length, e ∉ s'.S.D r)

/-- The pattern where the yielded roles of the contexts `E` are ended: the frame `n + 2` of a pattern is one of the `n`-th created context. -/
def Pat.quit (p : Pat) (E : Nat → Bool) : Pat := { p with A := p.A.map fun y => match y.holder with
  | .frame (n + 2) => if E n then { y with active := false } else y
  | _ => y }

/-- The record of an authority where the contexts `E` have ended. -/
def _root_.Ern.MemoryModel.Access.Authority.quit (y : Authority) (E : Nat → Bool) : Authority := match y.holder with
  | .frame (n + 2) => if E n then { y with active := false } else y
  | _ => y

theorem quit_same (y : Authority) (E : Nat → Bool) : (y.quit E).mode = y.mode ∧ (y.quit E).origin = y.origin ∧ (y.quit E).footprint = y.footprint ∧ (y.quit E).holder = y.holder ∧ ((y.quit E).active = true → y.active = true) := by
  unfold Authority.quit; split
  · split
    · exact ⟨rfl, rfl, rfl, rfl, nofun⟩
    · exact ⟨rfl, rfl, rfl, rfl, id⟩
  · exact ⟨rfl, rfl, rfl, rfl, id⟩

theorem Pat.quit_get {p : Pat} {E : Nat → Bool} (i : Nat) : (p.quit E).A[i]? = (p.A[i]?).map fun y => y.quit E := List.getElem?_map ..

theorem Pat.quit_len {p : Pat} {E : Nat → Bool} : (p.quit E).A.length = p.A.length := by simp [Pat.quit]

theorem quit_quit (y : Authority) (E E' : Nat → Bool) : (y.quit E).quit E' = y.quit fun n => E n || E' n := by
  unfold Authority.quit
  obtain ⟨m, o, f, h, a⟩ := y
  rcases h with (_ | _ | n) | q
  · rfl
  · rfl
  · by_cases h₁ : E n = true <;> by_cases h₂ : E' n = true <;> simp [h₁, h₂]
  · rfl

theorem Pat.quit_quit {p : Pat} {E E' : Nat → Bool} : (p.quit E).quit E' = p.quit fun n => E n || E' n := by
  unfold Pat.quit
  dsimp only
  rw [List.map_map]
  congr 1
  exact List.map_congr_left fun y _ => Ern.Corpus.ControlFlow.Roles.quit_quit y E E'

theorem Pat.quit_none {p : Pat} : p.quit (fun _ => false) = p := by
  unfold Pat.quit
  have : (p.A.map fun y => match y.holder with
    | .frame (n + 2) => if false then { y with active := false } else y
    | _ => y) = p.A := (List.map_congr_left fun y _ => by split <;> rfl).trans (List.map_id' _)
  rw [this]

section
variable {Θ : Contracts} {p : Pat} {α π : Nat → Nat} {s s' : Shared} {a b c : Nat} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {L Y : List Nat}

/-- The stack of another context is the same after the step, and so is its current frame. -/
theorem foreign_top (hk : KInvCA s.S) (hs : Succ a d s o w s') (hac : c ≠ a) (hl : (s.S.view c).top ∈ s.S.frames) : s'.S.stk c = s.S.stk c ∧ (s'.S.view c).top = (s.S.view c).top := by
  obtain ⟨B, hB⟩ := running_stack hk hl
  have h := foreign_stack hk hs hac (by rw [hB]; nofun)
  exact ⟨h, by rw [SC.view_top (h.trans hB)]⟩

/-- A frame that existed before the step, and that is in the stack of another context after it, was there before (S2 C2–C7). -/
theorem stack_old (hk : KInvCA s.S) (hs : Succ a d s o w s') {b f : Nat} (hb : f ∈ s'.S.stk b) (hf : f < s.S.nF) (hba : b ≠ a) : f ∈ s.S.stk b := by
  have h := succ_stk hk hs
  cases d <;> first
    | exact (h b).subst (motive := fun l => f ∈ l) hb
    | exact ((h.2 b).trans (ite_eq_right hba)).subst (motive := fun l => f ∈ l) hb
    | exact (h b hba).subst (motive := fun l => f ∈ l) hb
    | skip
  case launch ps s₀ vs =>
    by_cases e : b = s.S.C.length
    · obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
      have hC : ∀ ps, (spawnEff s.S a ps (s₀.at s.S.P.length)).stk b = [s.S.nF] := fun ps => by rw [PreservationAux.spawn_stk, e]; simp
      have : s'.S.stk b = [s.S.nF] := by
        rw [hS]
        show (launchEff s.S a ps (s₀.at s.S.P.length) (boards s.S vs)).stk b = _
        cases boards s.S vs with
        | nil => exact hC ps
        | cons v vs =>
          refine Eq.trans ?_ (hC [])
          unfold SC.stk
          rw [show (launchEff s.S a ps (s₀.at s.S.P.length) (v :: vs)).C = (spawnCreate s.S a (s₀.at s.S.P.length)).C from transfersEff_C a _ _]
          rfl
      rw [this] at hb
      exact absurd (List.mem_singleton.1 hb) (by omega)
    · exact (h b e).subst (motive := fun l => f ∈ l) hb

/-- An authority that has ended does not come back (S1 §41). -/
theorem ended_stays (hs : Succ a d s o w s') {b : Nat} {y : Authority} (hy : s.S.A[b]? = some y) (ya : y.active = false) : ∃ y', s'.S.A[b]? = some y' ∧ y'.active = false := by
  have hlt : b < s'.S.A.length := Nat.lt_of_lt_of_le (lt_of_getElem? hy) (lrun_counted (succ_trace hs).restricted.run).1.auths
  refine ⟨_, List.getElem?_eq_getElem hlt, ?_⟩
  cases h : (s'.S.A[b]).active with
  | false => rfl
  | true => have := (succ_auth hs hy (List.getElem?_eq_getElem hlt) h).active; rw [ya] at this; cases this

/-- What is known of a place of the pattern that is not of the current frame, after the step of another context: nothing of it has changed, and nothing is given to it. -/
structure Kept₁ (s s' : Shared) (a r : Nat) : Prop where
  site : s'.S.P[r]? = s.S.P[r]?
  usable : s'.S.flat.Usable r
  frame : s'.S.flat.pframe r = s.S.flat.pframe r
  dead : s'.S.dead r = s.S.dead r
  anchors : s'.S.D r = s.S.D r
  init : isLeaf s.S.P r → s'.S.I r = s.S.I r ∧ s'.V r = s.V r
  spared : ¬ Taken s a (.place r)

/-- **A pattern goes through the step of another context** (B7.1; B7.2.2) that touches its own things only. The roles that this context had received are ended if the step ends it; all the others are the same. What is known of the places that are not of the current frame, and of the external roles, is a premise
(`Kept₁`): the step can be one of the context that has yielded them. -/
theorem Fit.aside {κ : Nat → Nat} {E : Nat → Bool} (h : Fit p α π s.S c) (hk : KInvCA s.S) (hk' : KInvCA s'.S) (hs : Succ b d s o w s') (hbc : c ≠ b) (hac : c ≠ a) (hl : (s.S.view c).top ∈ s.S.frames) (ha : Aside a L Y s s') (hsolo : p.solo = false)
    (hext : ∀ o < p.ext, s'.S.flat.Active (α o)) (hbase : ∀ o < p.ext, ∀ i, p.Inner i → α i ∉ s'.S.flat.ancs (α o)) (hfar : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → Kept₁ s s' a (π k)) (hL : ∀ k < p.P.length, π k ∈ L → p.s.pframe k = some 1 → p.s.I k = .init)
    (hown : ∀ (i : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → match y.holder with
      | .frame 0 => False
      | .frame 1 => True
      | .frame (n + 2) => ∃ f ∈ s.S.stk (κ n), ∃ z, s.S.A[α i]? = some z ∧ z.holder = .frame f
      | .place k => p.s.pframe k = some 1)
    (hY : ∀ (i : Nat) (y : Authority) (n : Nat), p.ext ≤ i → p.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n = a → α i ∈ Y) (hE : ∀ n, E n = true ↔ κ n = a ∧ lifeOf s'.S a = some .done) :
    Fit (p.quit E) α π s'.S c := by
  have hw : WF3 s.S.flat := hk.1.1.2
  have hw' : WF3 s'.S.flat := hk'.1.1.2
  have hnd := hk.1.1.1.nodup
  obtain ⟨hstk, htop⟩ := foreign_top hk hs hbc hl
  obtain ⟨B, hB⟩ := running_stack hk hl
  have hext' := succ_extends hs
  have htc : (s.S.view c).top ∈ s.S.stk c := by rw [hB]; exact .head _
  have hta : (s.S.view c).top ∉ s.S.stk a := fun h' => hac (ReparentAux.stk_unique hnd htc h')
  have hl' : (s'.S.view c).top ∈ s'.S.frames := by rw [htop]; exact SC.mem_frames.2 ⟨c, by rw [hstk]; exact htc⟩
  have hsl : (p.quit E).solo = false := hsolo
  have home : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 → ¬ Ours s.S a (.place (π k)) := fun hk₀ hp ⟨f, hf, e⟩ => by
    rw [h.frame (pframe_iff.1 hp)] at e; cases e; exact hta hf
  -- the places of the pattern
  have site : ∀ {k}, k < p.P.length → s'.S.P[π k]? = s.S.P[π k]? := fun {k} hk₀ => by
    by_cases hp : p.s.pframe k = some 1
    · obtain ⟨z, hz⟩ : ∃ z, s'.S.P[π k]? = some z := ⟨_, List.getElem?_eq_getElem (Nat.lt_of_lt_of_le (h.lenP k hk₀) hext'.len)⟩
      rcases ha.sites _ z hz with e | ⟨e, -⟩
      · rw [hz, e]
      · exact absurd (e (h.lenP k hk₀)) (home hk₀ hp)
    · exact (hfar k hk₀ hp).site
  have given : ∀ {k}, k < p.P.length → ¬ Taken s a (.place (π k)) := fun {k} hk₀ => by
    by_cases hp : p.s.pframe k = some 1
    · rintro (⟨e, -⟩ | e)
      · exact home hk₀ hp e
      · exact absurd (h.lenP k hk₀) (Nat.not_lt.2 e)
    · exact (hfar k hk₀ hp).spared
  have topfree : ¬ Taken s a (.frame (s.S.view c).top) := fun e => e.elim hta fun e => absurd (hk.1.1.1.bound _ hl) (Nat.not_lt.2 e)
  -- the inner roles
  have hinner : ∀ {i}, (p.quit E).Inner i ↔ p.Inner i := fun {i} => by unfold Pat.Inner; rw [Pat.quit_len]; exact Iff.rfl
  have kept : ∀ (i : Nat) (y z : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → s.S.A[α i]? = some z → (∀ n, y.holder = .frame (n + 2) → E n = false) → s'.S.A[α i]? = some z := by
    intro i y z hi hy ya hz hn
    obtain ⟨z', hz', hza, hr⟩ := h.row i y hi hy
    cases hz.symm.trans hz'
    obtain ⟨-, -, -, h₄, -⟩ := hr ya
    have ho := hown i y hi hy ya
    have za : z.active = true := hza.trans ya
    cases hh : y.holder with
    | place k =>
      rw [hh] at ho h₄
      exact ha.rows _ z hz za (by rw [show z.holder = .place (π k) from h₄]; exact home (h.holders i k y hi hy hh) ho)
    | frame n =>
      match n, hh with
      | 0, hh => rw [hh] at ho; exact ho.elim
      | 1, hh => rw [hh] at h₄; exact ha.rows _ z hz za (by rw [show z.holder = .frame (s.S.view c).top from h₄]; exact hta)
      | n + 2, hh =>
        rw [hh] at ho
        obtain ⟨f, hf, z', hz', hzf⟩ := ho
        cases hz.symm.trans hz'
        by_cases hκ : κ n = a
        · refine (ha.yields _ (hY i y n hi hy ya hh hκ)).1 (fun e => ?_) z hz za
          have := hn n hh
          rw [(hE n).2 ⟨hκ, e⟩] at this; cases this
        · exact ha.rows _ z hz za (by rw [hzf]; exact fun h' => hκ (ReparentAux.stk_unique hnd hf h'))
  have lent : ∀ {i}, p.Inner i → p.Lent i → (p.quit E).Lent i ∨ (¬ s'.S.flat.Active (α i) ∧ ∀ r < s'.S.P.length, α i ∉ s'.S.D r) := fun {i} hi hl₀ => by
    obtain ⟨-, h₂⟩ := hl₀
    cases hy : p.A[i]? with
    | none => rw [hy] at h₂; exact h₂.elim
    | some y =>
      rw [hy] at h₂
      obtain ⟨ya, n, hn, hne⟩ := h₂
      have ho := hown i y hi.1 hy ya
      cases hh : y.holder with
      | place => rw [hh] at hn; cases hn
      | frame m =>
        rw [hh] at hn
        have hne : m ≠ 1 := fun e => hne (by rw [e] at hn; cases hn; rfl)
        match m, hh, hne with
        | 0, hh, _ => rw [hh] at ho; exact ho.elim
        | 1, _, hne => exact absurd rfl hne
        | n + 2, hh, hne =>
          cases hEn : E n with
          | false =>
            refine .inl ⟨hsl, ?_⟩
            rw [Pat.quit_get, hy]
            have : y.quit E = y := by unfold Authority.quit; rw [hh]; simp [hEn]
            show OptP (some (y.quit E)) _ False
            rw [this]; exact ⟨ya, n + 2, by rw [hh]; rfl, by omega⟩
          | true =>
            obtain ⟨hκ, hd⟩ := (hE n).1 hEn
            exact .inr ((ha.yields _ (hY i y n hi.1 hy ya hh hκ)).2 hd)
  exact {
    down := ⟨fun i x hx => h.down.1 i x (by
        unfold S3.org at hx ⊢
        rw [show (p.quit E).s.A[i]? = _ from Pat.quit_get i] at hx
        show (p.A[i]?).bind _ = _
        cases hy : p.A[i]? with
        | none => rw [hy] at hx; cases hx
        | some y => rw [hy] at hx; exact (quit_same y E).2.1.symm.trans hx), h.down.2⟩
    lenA := fun i hi => Nat.lt_of_lt_of_le (h.lenA i (by rw [← Pat.quit_len (E := E)]; exact hi)) (lrun_counted (succ_trace hs).restricted.run).1.auths
    injA := by rw [Pat.quit_len]; exact h.injA
    lenP := fun k hk₀ => Nat.lt_of_lt_of_le (h.lenP k hk₀) hext'.len
    injP := h.injP
    extern := fun i hi => ⟨by rw [Pat.quit_len]; exact (h.extern i hi).1, hext i hi⟩
    base := fun _ o ho i hi => hbase o ho i (hinner.1 hi)
    row := fun i y' hi hy' => by
      rw [Pat.quit_get] at hy'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
      obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := quit_same y E
      obtain ⟨z, hz, hza, hr⟩ := h.row i y hi hy
      by_cases ya : (y.quit E).active = true
      · have ya₀ := q₅ ya
        have hz' := kept i y z hi hy ya₀ hz fun n hh => by
          cases hEn : E n with
          | false => rfl
          | true => unfold Authority.quit at ya; rw [hh] at ya; simp [hEn] at ya
        obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hr ya₀
        refine ⟨z, hz', by rw [ya, hza, ya₀], fun _ => ⟨by rw [q₁]; exact h₁, by rw [q₂]; exact h₂, by rw [q₄]; exact h₃, by rw [q₄, htop]; exact h₄, by rw [q₂, Pat.quit_len]; exact h₅, by rw [q₃]; exact h₆⟩⟩
      · have ya : (y.quit E).active = false := by simpa using ya
        cases hya : y.active with
        | false =>
          obtain ⟨z', h₁, h₂⟩ := ended_stays hs hz (hza.trans hya)
          exact ⟨z', h₁, by rw [h₂, ya], fun e => by rw [ya] at e; cases e⟩
        | true =>
          -- a yielded role whose context has ended
          have hx : ∃ n, y.holder = .frame (n + 2) ∧ E n = true := by
            unfold Authority.quit at ya
            split at ya
            · rename_i n hh
              split at ya
              · exact ⟨n, hh, ‹_›⟩
              · rw [hya] at ya; cases ya
            · rw [hya] at ya; cases ya
          obtain ⟨n, hh, hEn⟩ := hx
          obtain ⟨hκ, hd⟩ := (hE n).1 hEn
          have hne := ((ha.yields _ (hY i y n hi hy hya hh hκ)).2 hd).1
          have hlt : α i < s'.S.A.length := Nat.lt_of_lt_of_le (lt_of_getElem? hz) (lrun_counted (succ_trace hs).restricted.run).1.auths
          refine ⟨_, List.getElem?_eq_getElem hlt, ?_, fun e => by rw [ya] at e; cases e⟩
          rw [ya]
          cases h' : (s'.S.A[α i]).active with
          | false => rfl
          | true => exact absurd ⟨_, List.getElem?_eq_getElem hlt, h'⟩ hne
    spot := fun k r hr => by
      have hk₀ := lt_of_getElem? hr
      obtain ⟨z, h₁, h₂, h₃, h₄, h₅⟩ := h.spot k r hr
      by_cases hp : p.s.pframe k = some 1
      · obtain ⟨m₁, -⟩ := ha.cells _ (h.lenP k hk₀) (home hk₀ hp)
        refine ⟨z, (site hk₀).trans h₁, h₂, by rw [htop]; exact h₃, m₁.trans h₄, fun ⟨n, hn, hne⟩ => ?_⟩
        have : p.s.pframe k = some n := pframe_iff.2 (.frame hr hn)
        rw [this] at hp; cases hp; exact absurd rfl hne
      · have hkp := hfar k hk₀ hp
        refine ⟨z, (site hk₀).trans h₁, h₂, by rw [htop]; exact h₃, hkp.dead.trans h₄, fun hx => ?_⟩
        obtain ⟨m₁, m₂, m₃⟩ := h₅ hx
        refine ⟨hkp.usable, fun e => ?_, m₃⟩
        rw [htop, hkp.frame] at e; exact m₂ e
    owners := h.owners
    holders := fun i k y' hi hy' hh => by
      rw [Pat.quit_get] at hy'
      obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
      exact h.holders i k y hi hy (by rw [← (quit_same y E).2.2.2.1]; exact hh)
    kids := fun r k hk₀ e => by
      rcases Nat.lt_or_ge r s.S.P.length with hr | hr
      · rw [hext'.parent r hr] at e; exact h.kids r k hk₀ e
      · have := hext'.fresh r _ hr e; have := h.lenP k hk₀; omega
    order := h.order
    init := fun k hk₀ hlf => by
      show _ = p.s.I k
      by_cases hp : p.s.pframe k = some 1
      · obtain ⟨-, -, m₀⟩ := ha.cells _ (h.lenP k hk₀) (home hk₀ hp)
        obtain ⟨m₃, -, m₄⟩ := m₀ ((h.leaf hk₀).2 hlf)
        by_cases hm : π k ∈ L
        · rw [m₃ (by rw [h.init k hk₀ hlf]; exact hL k hk₀ hm hp), hL k hk₀ hm hp]
        · rw [(m₄ hm).1]; exact h.init k hk₀ hlf
      · rw [((hfar k hk₀ hp).init ((h.leaf hk₀).2 hlf)).1]; exact h.init k hk₀ hlf
    deps := fun k hk₀ => by
      obtain ⟨d₁, d₂⟩ := h.deps k hk₀
      refine ⟨?_, by rw [Pat.quit_len]; exact d₂⟩
      by_cases hp : p.s.pframe k = some 1
      · exact fun x => ((ha.cells _ (h.lenP k hk₀) (home hk₀ hp)).2.1 x).trans (d₁ x)
      · rw [(hfar k hk₀ hp).anchors]; exact d₁
    pins := fun k hk₀ => by
      have : s'.S.flat.pin (π k) = s.S.flat.pin (π k) := by unfold S3.pin; show s'.S.pins.any _ = s.S.pins.any _; rw [ha.pins]
      rw [this]; exact h.pins k hk₀
    shut := fun b y hy ya hn => by
      have hn : ∀ i, p.Inner i → b ≠ α i := fun i hi => hn i (hinner.2 hi)
      have org : ∀ x, y.origin = some x → ∀ i, p.Inner i → x = α i → (p.Lent i → (p.quit E).Lent i) := fun x hx i hi e hl₀ => by
        rcases lent hi hl₀ with h' | ⟨h', -⟩
        · exact h'
        · refine absurd ?_ h'
          rw [← e]
          exact (hk'.1.2.1.1.2.1 b y x hy hx).elim fun v hv => ⟨v, hv.1, hv.2.2.2 ya⟩
      have old : ∀ {y₀ : Authority}, s.S.A[b]? = some y₀ → y₀.active = true → ∀ x, y₀.origin = some x → y.origin = some x → ∀ i, p.Inner i → x = α i → (p.quit E).Lent i := fun hy₀ ya₀ x hx hx' i hi e => org x hx' i hi e ((h.shut b _ hy₀ ya₀ hn).1 x hx i hi e)
      rw [htop]
      rcases ha.made b y hy ya with hy₀ | ⟨h₁, h₂⟩
      · obtain ⟨-, m₂, m₃⟩ := h.shut b y hy₀ ya hn
        exact ⟨fun x hx i hi e => old hy₀ ya x hx hx i (hinner.1 hi) e, m₂, m₃⟩
      · refine ⟨fun x hx i hi e => ?_, fun e => topfree (e ▸ h₂), fun k hk₀ e => given hk₀ (e ▸ h₂)⟩
        have hi := hinner.1 hi
        rcases h₁ x hx with ⟨v, hv, va, ho⟩ | hge | ⟨y₀, hy₀, ya₀, hx₀⟩
        · refine org x hx i hi e ?_
          subst e
          obtain ⟨y₁, hy₁⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
          obtain ⟨v', hv', hva, hr⟩ := h.row i y₁ hi.1 hy₁
          cases hv.symm.trans hv'
          have ya₁ := hva.symm.trans va
          obtain ⟨-, -, -, n₄, -⟩ := hr ya₁
          have hw₁ := hown i y₁ hi.1 hy₁ ya₁
          refine ⟨hsolo, ?_⟩
          rw [hy₁]
          cases hh : y₁.holder with
          | place k =>
            rw [hh] at hw₁ n₄
            rw [show v.holder = .place (π k) from n₄] at ho
            exact absurd ho (home (h.holders i k y₁ hi.1 hy₁ hh) hw₁)
          | frame n =>
            refine ⟨ya₁, n, by rw [hh]; rfl, fun e => ?_⟩
            subst e
            rw [hh] at n₄
            rw [show v.holder = .frame (s.S.view c).top from n₄] at ho
            exact hta ho
        · subst e; exact absurd (h.lenA i hi.2) (Nat.not_lt.2 hge)
        · exact old hy₀ ya₀ x hx₀ hx i hi e
    apart := fun r z hz hn => by
      have hr := lt_of_getElem? hz
      rw [htop]
      have anc : ∀ x ∈ s'.S.D r, ∀ i, (p.quit E).Inner i → x = α i → (p.quit E).Lent i := fun x hx i hi e => by
        have hi := hinner.1 hi
        have : p.Lent i := by
          rcases ha.anchors r hr x hx with ⟨hr₀, hx₀⟩ | ⟨v, hv, va, ho⟩ | hge
          · exact (h.apart r _ (List.getElem?_eq_getElem hr₀) hn).2.2 x hx₀ i hi e
          · subst e
            obtain ⟨y₁, hy₁⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hi.2⟩
            obtain ⟨v', hv', hva, hr'⟩ := h.row i y₁ hi.1 hy₁
            cases hv.symm.trans hv'
            have ya₁ := hva.symm.trans va
            obtain ⟨-, -, -, n₄, -⟩ := hr' ya₁
            have hw₁ := hown i y₁ hi.1 hy₁ ya₁
            refine ⟨hsolo, ?_⟩
            rw [hy₁]
            cases hh : y₁.holder with
            | place k =>
              rw [hh] at hw₁ n₄
              rw [show v.holder = .place (π k) from n₄] at ho
              exact absurd ho (home (h.holders i k y₁ hi.1 hy₁ hh) hw₁)
            | frame n =>
              refine ⟨ya₁, n, by rw [hh]; rfl, fun e => ?_⟩
              subst e
              rw [hh] at n₄
              rw [show v.holder = .frame (s.S.view c).top from n₄] at ho
              exact hta ho
          · subst e; exact absurd (h.lenA i hi.2) (Nat.not_lt.2 hge)
        rcases lent hi this with h' | ⟨-, h'⟩
        · exact h'
        · exact absurd (e ▸ hx) (h' r hr)
      rcases ha.sites r z hz with hz₀ | ⟨-, h₂⟩
      · obtain ⟨m₁, m₂, -⟩ := h.apart r z hz₀ hn
        exact ⟨m₁, m₂, anc⟩
      · exact ⟨fun e => topfree (e ▸ h₂), fun k hk₀ e => given hk₀ (e ▸ h₂), anc⟩ }

/-- The record of a place that a frame owns is not changed by a step (S1 §40, §63): a transfer moves the storage that a value owns only. -/
theorem succ_framed (hs : Succ a d s o w s') {r f : Nat} {z : Place} (hz : s.S.P[r]? = some z) (ho : z.owner = .frame f) : s'.S.P[r]? = some z := by
  obtain ⟨-, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  have hr := lt_of_getElem? hz
  have entered : ∀ {ps : List Nat} {ls : LocalShape}, s'.S = enterEffC s.S a ps ls → s'.S.P[r]? = some z := fun e => by rw [e]; exact (enterP_lt (s := s.S.view a) hr).trans hz
  cases d with
  | launch ps s₀ vs => rw [hS]; exact (launch_owned hz ho).1
  | transfer b src b' dst =>
    rw [hS]
    refine (transfer_P_get (s.S.view a) src dst r).trans ?_
    rw [show (s.S.view a).P[r]? = some z from hz, Option.map_some, ite_eq_right (by rw [ho]; exact id)]
  | alloc pr ow s₀ =>
    rw [hS]; show (shapeP s.S.P _ _)[r]? = _
    unfold shapeP; rw [List.getElem?_append_left hr]; exact hz
  | bootEnter ps ls₀ => exact entered hS
  | enter ps s₀ => exact entered hS
  | release b => rw [hS]; show (releaseEff (s.S.view a) b).P[r]? = _; unfold releaseEff; split <;> exact hz
  | install x b p => rw [hS]; show (storeEff (s.S.view a) x p).P[r]? = _; unfold storeEff; split <;> exact hz
  | cas b p sc fl q e n => rw [hS]; cases o <;> first | exact hz | (rename_i b'; cases b' <;> exact hz)
  | mutex op =>
    rw [hS]
    cases op with
    | create | recover => exact hz
    | acquire m s₀ => simp only [effS]; split <;> exact hz
    | unlock m g => show (releaseEff (s.S.view a) g.1).P[r]? = _; unfold releaseEff; split <;> exact hz
  | _ => rw [hS]; exact hz

/-- **A place of a frame, on whose leaves a context has a capability, goes through the step of another context** (B7.2.2; S2 C43, C45): it is usable, with its anchors, its initialization and its contents, and nothing is given to it. -/
theorem kept_place (hk : KInvCA s.S) (hk' : KInvCA s'.S) (hs : Succ b d s o w s') (hbc : c ≠ b) (hac : c ≠ a) (hcf : ConfinedOnce Θ.ks s) {r f : Nat} {z : Place} (hz : s.S.P[r]? = some z) (ho : z.owner = .frame f)
    (hcap : ∀ l ∈ region s.S r, cap s.S s.L.reg c l ≠ none ∧ Ordinary Θ l) (hcov : ∀ l ∈ region s.S r, ∃ (e : Nat) (y : Authority), s'.S.A[e]? = some y ∧ y.active = true ∧ l ∈ y.footprint) (hdep : ∀ x ∈ s.S.D r, s'.S.flat.Active x) : Kept₁ s s' a r := by
  have hw : WF3 s.S.flat := hk.1.1.2
  have hw' : WF3 s'.S.flat := hk'.1.1.2
  have hr := lt_of_getElem? hz
  have hext := succ_extends hs
  obtain ⟨l, hl⟩ : ∃ l, l ∈ region s.S r := footprint_ne (parents_before hw) _ r (Nat.le_refl _) hr
  have hz' := succ_framed hs hz ho
  have hreg : ∀ {l}, l ∈ region s.S r → l ∈ region s'.S r := fun {l} hl => (hext.footprint hr l).2 hl
  have usable : ∀ {S : SC}, KInvCA S → S.P[r]? = some z → (∃ (e : Nat) (y : Authority), S.A[e]? = some y ∧ y.active = true ∧ l ∈ y.footprint) → partOf S.P l r → S.flat.Usable r ∧ S.dead r = false := fun {S} hkS hzS ⟨e, y, hy, ya, yl⟩ hp => by
    have hu := (covered_usable hkS hy ya yl).2.2
    obtain ⟨pl, pr, h₁, h₂, h₃⟩ := hkS.1.1.2.ownerOf hp
    cases (show S.P[r]? = some pr from h₂).symm.trans hzS
    have hdead : S.dead r = S.dead l := (hkS.1.1.2.deadOf hp).symm
    cases hu with
    | frame m₁ m₂ m₃ m₄ =>
      cases (show S.P[l]? = _ from m₁).symm.trans h₁
      exact ⟨.frame hzS (hdead.trans m₂) (h₃.symm.trans m₃) m₄, hdead.trans m₂⟩
    | place m₁ _ m₃ => cases (show S.P[l]? = _ from m₁).symm.trans h₁; rw [h₃, ho] at m₃; cases m₃
  have hplr : partOf s.S.P l r := (mem_footprint.1 hl).2.2
  obtain ⟨m, x, -, he⟩ := cap_reached (hcap l hl).1
  obtain ⟨y, hy, ya, yl, -⟩ := eff_present (allows_present he)
  obtain ⟨-, hd⟩ := usable hk hz ⟨x, y, hy, ya, yl⟩ hplr
  obtain ⟨hu', hd'⟩ := usable hk' hz' (hcov l hl) (mem_footprint.1 (hreg hl)).2.2
  refine ⟨hz'.trans hz.symm, hu', (pframe_iff.2 (.frame hz' ho)).trans (pframe_iff.2 (.frame hz ho)).symm, hd'.trans hd.symm, ?_, fun hlf => ?_, ?_⟩
  · have := foreign_anchors hk hs hbc hr hl (hcap l hl).1
    unfold Reanchored at this
    rw [this]
    split
    · refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
      rw [List.find?_cons_of_pos (by simpa using hdep x hx)]; rfl
    · rfl
  · have hm : r ∈ region s.S r := by show r ∈ footprint s.S.P r; rw [footprint_leaf hlf hr]; exact .head _
    exact unaltered hk hs hlf hr (foreign_apart hk hs hcf hbc (hcap r hm).1 (hcap r hm).2) hu'
  · rintro (⟨-, hrt⟩ | hge)
    · have hF := hk.1.1.1
      exact (hcap l hl).1 (right_excludes hF.nodup hk.1.2.1.1.1 hw hac (hF.nonempty a (SC.live_of_hasRight hrt)) hrt hl)
    · omega

end

/-! ## A pattern that the other contexts leave (B7.1; B7.2) -/

/-- The holder is the current frame, a place of it, or one of the first `m` created contexts. -/
def Pat.lodges (p : Pat) (m : Nat) : Holder → Prop
  | .frame 0 => False
  | .frame 1 => True
  | .frame (n + 2) => n < m
  | .place k => p.s.pframe k = some 1

instance decAsideLodges (p : Pat) (m : Nat) (h : Holder) : Decidable (p.lodges m h) := by unfold Pat.lodges; split <;> infer_instance

/-- The current frame covers the leaf by an authority that it exercises. -/
def Pat.guards (p : Pat) (l : Nat) : Prop := ∃ i < p.A.length, p.ext ≤ i ∧ p.s.ExercisableAt i .observe ∧ effective p.s i l ≠ none

instance decAsideGuards (p : Pat) (l : Nat) : Decidable (p.guards l) := by unfold Pat.guards; infer_instance

/-- The role is active, and it is of the current frame or of a place of it. -/
def Pat.near (p : Pat) (j : Nat) : Prop := OptP (p.A[j]?) (fun y => y.active = true ∧ p.lodges 0 y.holder) False

instance decAsideNear (p : Pat) (j : Nat) : Decidable (p.near j) := by unfold Pat.near; infer_instance

theorem Pat.near.row {p : Pat} {j : Nat} (h : p.near j) : ∃ y, p.A[j]? = some y ∧ y.active = true ∧ p.lodges 0 y.holder := by
  unfold Pat.near at h
  cases hy : p.A[j]? with
  | none => rw [hy] at h; exact h.elim
  | some y => rw [hy] at h; exact ⟨y, rfl, h⟩

/-- **The pattern does not depend on what the other contexts do**: each active role is held by the current frame, by a place of it, or by a created context; each place that is not of the current frame is covered by a right of this frame; and each external role is the origin of an active one. -/
def Pat.settled (p : Pat) (m : Nat) : Prop := p.solo = false ∧ (∀ i < p.A.length, p.ext ≤ i → ∀ y ∈ p.A[i]?, y.active = true → p.lodges m y.holder) ∧ (∀ k < p.P.length, p.s.pframe k ≠ some 1 → (∀ l ∈ footprint p.P k, p.guards l) ∧ ∀ j ∈ p.s.D k, j < p.ext ∨ p.near j) ∧ (∀ b < p.A.length, p.s.ExercisableAt b .observe → p.ext ≤ b) ∧
  ∀ o < p.ext, ∃ i < p.A.length, p.ext ≤ i ∧ p.near i ∧ p.s.org i = some o

instance decAsideSettled (p : Pat) (m : Nat) : Decidable (p.settled m) := by unfold Pat.settled; infer_instance

/-- The state contains the pattern for the context `c`, where `κ` gives the identities of the created contexts: each one holds what has been yielded to it; the places that are not of the current frame are of another one; and the external roles are the oldest. -/
structure Among (p : Pat) (α π κ : Nat → Nat) (s : Shared) (c : Nat) : Prop where
  here : Here p α π s c
  yielded : ∀ (i : Nat) (y : Authority) (n : Nat), p.ext ≤ i → p.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → ∃ f ∈ s.S.stk (κ n), ∃ z, s.S.A[α i]? = some z ∧ z.holder = .frame f
  far : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → ∃ (z : Place) (f : Nat), s.S.P[π k]? = some z ∧ z.owner = .frame f
  low : ∀ o < p.ext, ∀ i, p.Inner i → α o < α i
  clean : Clean s.S

section
variable {p : Pat} {α π κ ν : Nat → Nat} {s s' : Shared} {a b c m : Nat} {d : Demand Θf} {o : Obs} {w : Edge × Option LVal} {L Y : List Nat} {E : Nat → Bool} {V : List (Option Nat)}

theorem confinedF (s : Shared) : ConfinedOnce Θf.ks s := fun _ h => nomatch h

/-- What the current frame covers in the pattern, the context has a capability on it (S2 C43). -/
theorem Here.capable (h : Here p α π s c) (hin : ∀ b < p.A.length, p.s.ExercisableAt b .observe → p.ext ≤ b) {l : Nat} (hl : l < p.P.length) (hg : p.guards l) : cap s.S s.L.reg c (π l) ≠ none ∧ ∃ i, p.Inner i ∧ p.s.ExercisableAt i .observe ∧ effective p.s i l ≠ none := by
  obtain ⟨i, hi, he, hx, hm⟩ := hg
  have free : ∀ {x m}, (s.S.view c).ExercisableAt x m → ExerFree s.S s.L.reg c x m := fun {x m} hx => by
    have hn : ∀ x, NotGuarded s.S s.L.reg x := fun x e he => by rw [h.lib] at he; cases he
    induction hx with
    | base h₁ h₂ h₃ h₄ => exact .base (hn _) h₁ h₂ h₃ h₄
    | held h₁ h₂ h₃ h₄ _ h₅ ih => exact .held (hn _) h₁ h₂ h₃ h₄ ih h₅
  refine ⟨allows_present (cap_covers_of h.kernel.1.1.1 (free (h.fit.exercised h.kernel hx he (in_ext hin))) (allows_observe ?_)), i, ⟨he, hi⟩, hx, hm⟩
  rw [h.fit.eff_own h.kernel hx ⟨he, hi⟩ hl]; exact hm

/-- **A settled pattern goes through each step of another context** that touches its own things only (B7.1; B7.2.2): the step can be one of the context that has yielded roles to this one, or of one that has received some. -/
theorem Among.step (h : Among p α π κ s c) (hp : p.settled m) (hs : Succ b d s o w s') (hbc : c ≠ b) (hac : c ≠ a) (hi' : IdsBound s'.S) (ha : Aside a L Y s s') (hL : ∀ k < p.P.length, π k ∈ L → p.s.pframe k = some 1 → p.s.I k = .init)
    (hY : ∀ (i : Nat) (y : Authority) (n : Nat), p.ext ≤ i → p.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → κ n = a → α i ∈ Y) (hE : ∀ n, E n = true ↔ κ n = a ∧ lifeOf s'.S a = some .done) :
    Among (p.quit E) α π κ s' c ∧ (∀ k < p.P.length, isLeaf p.P k → (p.s.pframe k = some 1 ∧ π k ∈ L ∧ (s.V (π k) ≠ some 49 → s'.V (π k) ≠ some 49)) ∨ s'.V (π k) = s.V (π k)) := by
  obtain ⟨hsolo, hlod, hfar, hin, hext⟩ := hp
  have hk := h.here.kernel
  have hf := h.here.fit
  have hw : WF3 s.S.flat := hk.1.1.2
  have hk' : KInvCA s'.S := Quiet.succ_kernel (show DDSound Θf.ks.toK from fun _ _ h => h.elim) hk hs
  have hw' : WF3 s'.S.flat := hk'.1.1.2
  have hnd := hk.1.1.1.nodup
  obtain ⟨hstk, htop⟩ := foreign_top hk hs hbc h.here.live
  obtain ⟨B, hB⟩ := running_stack hk h.here.live
  have htc : (s.S.view c).top ∈ s.S.stk c := by rw [hB]; exact .head _
  have hta : (s.S.view c).top ∉ s.S.stk a := fun h' => hac (ReparentAux.stk_unique hnd htc h')
  have home : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 → ¬ Ours s.S a (.place (π k)) := fun hk₀ hp ⟨f, hf', e⟩ => by
    rw [hf.frame (pframe_iff.1 hp)] at e; cases e; exact hta hf'
  -- an authority of the current frame, or of a place of it, is the same
  have mine : ∀ (i : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → (∀ n, y.holder ≠ .frame (n + 2)) → ∃ z, s.S.A[α i]? = some z ∧ s'.S.A[α i]? = some z ∧ z.active = true := fun i y hi hy ya hn => by
    obtain ⟨z, hz, hza, hr⟩ := hf.row i y hi hy
    obtain ⟨-, -, -, h₄, -⟩ := hr ya
    have hl := hlod i (lt_of_getElem? hy) hi y hy ya
    have za := hza.trans ya
    refine ⟨z, hz, ha.rows _ z hz za ?_, za⟩
    cases hh : y.holder with
    | place k =>
      rw [hh] at hl h₄
      rw [show z.holder = .place (π k) from h₄]; exact home (hf.holders i k y hi hy hh) hl
    | frame n =>
      match n, hh with
      | 0, hh => rw [hh] at hl; exact hl.elim
      | 1, hh => rw [hh] at h₄; rw [show z.holder = .frame (s.S.view c).top from h₄]; exact hta
      | n + 2, hh => exact absurd hh (hn n)
  have own : ∀ {h : Holder}, p.lodges 0 h → ∀ n, h ≠ .frame (n + 2) := fun {h} hl n e => by subst e; exact absurd hl (Nat.not_lt_zero _)
  -- the external roles are active: each is the origin of an active one
  have ext' : ∀ o < p.ext, s'.S.flat.Active (α o) := fun o ho => by
    obtain ⟨i, hi, hie, hnr, hyo⟩ := hext o ho
    obtain ⟨y, hy, ya, hlo⟩ := hnr.row
    have yo : y.origin = some o := (Pat.org_row hy).symm.trans hyo
    obtain ⟨z, hz, hza, hr⟩ := hf.row i y hie hy
    obtain ⟨-, h₂, -⟩ := hr ya
    have hzo : z.origin = some (α o) := by rw [h₂, yo]; rfl
    obtain ⟨z₁, g₁, g₂, g₃⟩ := mine i y hie hy ya (own hlo)
    cases hz.symm.trans g₁
    exact (hk'.1.2.1.1.2.1 _ z _ g₂ hzo).elim fun v hv => ⟨v, hv.1, hv.2.2.2 g₃⟩
  have base : ∀ o < p.ext, ∀ i, p.Inner i → α i ∉ s'.S.flat.ancs (α o) := fun o ho i hi hm => by have := chain_lt hm; have := h.low o ho i hi; omega
  -- the places that are not of the current frame
  have far : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → Kept₁ s s' a (π k) := fun k hk₀ hne => by
    obtain ⟨z, f, hz, hzo⟩ := h.far k hk₀ hne
    obtain ⟨hg, hd⟩ := hfar k hk₀ hne
    obtain ⟨z', hz', -, hi, -, hx⟩ := hf.spot k _ (List.getElem?_eq_getElem hk₀)
    cases hz.symm.trans hz'
    have hus : s.S.flat.Usable (π k) := by
      cases ho : (p.P[k]).owner with
      | place t => rw [ho, hzo] at hi; cases (show Holder.frame _ = .place _ from hi)
      | frame n =>
        refine (hx ⟨n, ho, fun e => hne ?_⟩).1
        exact pframe_iff.2 (.frame (List.getElem?_eq_getElem hk₀) (by rw [ho, e]))
    refine kept_place hk hk' hs hbc hac (confinedF s) hz hzo (fun l hl => ?_) (fun l hl => ?_) fun x hx' => ?_
    · obtain ⟨t, ht, rfl⟩ := (hf.region hk hk₀).1 hl
      exact ⟨(h.here.capable hin (region_lt ht) (hg t ht)).1, ordinaryF _⟩
    · obtain ⟨t, ht, rfl⟩ := (hf.region hk hk₀).1 hl
      obtain ⟨-, i, hi, hxi, he⟩ := h.here.capable hin (region_lt ht) (hg t ht)
      obtain ⟨y, hy, ya, yl, -⟩ := eff_present he
      have hy : p.A[i]? = some y := hy
      obtain ⟨z₁, g₁, g₂, g₃⟩ := mine i y hi.1 hy ya fun n hn => Pat.exercised_own hxi ⟨hsolo, by rw [hy]; exact ⟨ya, n + 2, by rw [hn]; rfl, by omega⟩⟩
      obtain ⟨z₂, q₁, -, hr⟩ := hf.row i y hi.1 hy
      cases g₁.symm.trans q₁
      obtain ⟨-, -, -, -, -, h₆⟩ := hr ya
      exact ⟨_, _, g₂, g₃, (h₆ _).2 ⟨t, yl, region_lt ht, rfl⟩⟩
    · obtain ⟨d₁, d₂⟩ := hf.deps k hk₀
      obtain ⟨j, hj, rfl⟩ := (d₁ x).1 hx'
      rcases hd j hj with h' | hnr
      · exact ext' j h'
      · obtain ⟨y, hy, ya, hlo⟩ := hnr.row
        by_cases hje : j < p.ext
        · exact ext' j hje
        · obtain ⟨z₁, -, g₂, g₃⟩ := mine j y (Nat.le_of_not_lt hje) hy ya (own hlo)
          exact ⟨_, g₂, g₃⟩
  have held : ∀ (i : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → match y.holder with
      | .frame 0 => False
      | .frame 1 => True
      | .frame (n + 2) => ∃ f ∈ s.S.stk (κ n), ∃ z, s.S.A[α i]? = some z ∧ z.holder = .frame f
      | .place k => p.s.pframe k = some 1 := fun i y hi hy ya => by
    have hl := hlod i (lt_of_getElem? hy) hi y hy ya
    have hyd := h.yielded i y
    cases hh : y.holder with
    | place k => rw [hh] at hl; exact hl
    | frame n =>
      match n, hh with
      | 0, hh => rw [hh] at hl; exact hl
      | 1, _ => trivial
      | n + 2, hh => exact hyd n hi hy ya hh
  have hfit := hf.aside hk hk' hs hbc hac h.here.live ha hsolo ext' base far hL held hY hE
  have hlen := (succ_extends hs).len
  have hpf : ∀ k, (p.quit E).s.pframe k = p.s.pframe k := fun k => S3.pframe_congr (s := p.s) (s' := (p.quit E).s) rfl k
  refine ⟨⟨⟨hfit, hk', ha.lib.trans h.here.lib, by rw [htop]; exact SC.mem_frames.2 ⟨c, by rw [hstk]; exact htc⟩, fun e => ?_, storedInv_preserved hk h.here.stored.2 h.here.stored.1 hs, ⟨fun x hx l hl => ?_, fun e => ?_⟩, fun r _ => hi'.deps r⟩, fun i y' n hi hy' ya' hh => ?_, fun k hk₀ hne => ?_, fun o ho i hi => ?_, ha.clean h.clean⟩, fun k hk₀ hlf => ?_⟩
  · rw [show (p.quit E).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [ha.pins] at hx; exact Nat.lt_of_lt_of_le (h.here.pinned.1 x hx l hl) hlen
  · rw [show (p.quit E).solo = p.solo from rfl, hsolo] at e; cases e
  · rw [Pat.quit_get] at hy'
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hy'
    obtain ⟨-, -, -, q₄, q₅⟩ := quit_same y E
    rw [q₄] at hh
    have ya := q₅ ya'
    obtain ⟨f, hf₁, z, hz, hzf⟩ := h.yielded i y n hi hy ya hh
    have hEn : E n = false := by
      cases e : E n with
      | false => rfl
      | true => unfold Authority.quit at ya'; rw [hh] at ya'; simp [e] at ya'
    have za : z.active = true := by
      obtain ⟨z', h₁, h₂, -⟩ := hf.row i y hi hy
      cases hz.symm.trans h₁; exact h₂.trans ya
    have hz' : s'.S.A[α i]? = some z := by
      by_cases hκ : κ n = a
      · exact (ha.yields _ (hY i y n hi hy ya hh hκ)).1 (fun e => by rw [(hE n).2 ⟨hκ, e⟩] at hEn; cases hEn) z hz za
      · exact ha.rows _ z hz za (by rw [hzf]; exact fun h' => hκ (ReparentAux.stk_unique hnd hf₁ h'))
    refine ⟨f, ?_, z, hz', hzf⟩
    by_cases hκb : κ n = b
    · -- the holder is live, and only the stack of `b` changes
      have hlv := hw'.holders _ z hz' za
      rw [hzf] at hlv
      obtain ⟨g, hg⟩ := SC.mem_frames.1 (show f ∈ s'.S.frames from hlv)
      by_cases hgb : g = b
      · rw [hκb]; exact hgb ▸ hg
      · have hf₂ := stack_old hk hs hg (hk.1.1.1.bound _ (SC.mem_frames.2 ⟨_, hf₁⟩)) hgb
        exact absurd ((ReparentAux.stk_unique hnd hf₂ hf₁).trans hκb) hgb
    · rw [foreign_stack hk hs hκb (fun e => by rw [e] at hf₁; cases hf₁)]; exact hf₁
  · obtain ⟨z, f, hz, hzo⟩ := h.far k hk₀ (by rw [← hpf k]; exact hne)
    exact ⟨z, f, succ_framed hs hz hzo, hzo⟩
  · exact h.low o ho i ⟨hi.1, by rw [← Pat.quit_len (E := E)]; exact hi.2⟩
  · by_cases hp₁ : p.s.pframe k = some 1
    · obtain ⟨-, -, m₀⟩ := ha.cells _ (hf.lenP k hk₀) (home hk₀ hp₁)
      obtain ⟨-, m₄, m₅⟩ := m₀ ((hf.leaf hk₀).2 hlf)
      by_cases hm : π k ∈ L
      · exact .inl ⟨hp₁, hm, m₄⟩
      · exact .inr (m₅ hm).2
    · exact .inr ((far k hk₀ hp₁).init ((hf.leaf hk₀).2 hlf)).2

end

/-! ## A step of the current frame touches its own things only -/

/-- To what the current frame can give an authority. -/
def Pat.lodgesIn (p : Pat) : Holder → Prop
  | .frame n => n = 1
  | .place k => k < p.P.length ∧ p.s.pframe k = some 1 ∧ HasRight p.s .modify k

instance decAsideLodgesIn (p : Pat) (h : Holder) : Decidable (p.lodgesIn h) := by unfold Pat.lodgesIn; split <;> infer_instance

/-- The role `y'` that `y` has become is given to nothing but what the frame can give to. -/
def Pat.moves (p : Pat) (y y' : Authority) : Prop := y'.active = true → y'.holder = y.holder ∨ p.lodgesIn y'.holder

instance decAsideMoves (p : Pat) (y y' : Authority) : Decidable (p.moves y y') := by unfold Pat.moves; infer_instance

/-- The new role `y'` derives from a role of the frame. -/
def Pat.brings (p : Pat) (y' : Authority) : Prop := y'.active = true → (∀ t ∈ y'.origin, t < p.A.length ∧ p.ext ≤ t ∧ p.near t) ∧ p.lodgesIn y'.holder

instance decAsideBrings (p : Pat) (y' : Authority) : Decidable (p.brings y') := by unfold Pat.brings; infer_instance

/-- The place `k`, which is not of the frame, is as before, but for its content if it is one of `L`. -/
def Pat.leavesFar (p p' : Pat) (V' : List (Option Nat)) (ch L : List Nat) (k : Nat) : Prop := p'.s.dead k = p.s.dead k ∧ ((∀ x ∈ p'.s.D k, x ∈ p.s.D k) ∧ ∀ x ∈ p.s.D k, x ∈ p'.s.D k) ∧ p'.s.I k = p.s.I k ∧ (k ∈ ch → k ∈ L ∧ V'.getD k none ≠ some 49)

instance decAsideLeavesFar (p p' : Pat) (V' : List (Option Nat)) (ch L : List Nat) (k : Nat) : Decidable (p.leavesFar p' V' ch L k) := by unfold Pat.leavesFar; infer_instance

/-- **The change of the pattern `p` to `p'`, with the contents of `ch`, touches the own things of the frame only**, with the contents of `L`, and keeps the roles `Y`. -/
def Pat.touches (p p' : Pat) (V' : List (Option Nat)) (ch L Y : List Nat) : Prop := (p'.P = p.P ∧ p'.ext = p.ext ∧ p.A.length ≤ p'.A.length) ∧
  (∀ i < p.A.length, p.ext ≤ i → ∀ y ∈ p.A[i]?, ∀ y' ∈ p'.A[i]?, p.moves y y') ∧ (∀ j < p'.A.length, p.A.length ≤ j → ∀ y' ∈ p'.A[j]?, p.brings y') ∧
  (∀ k < p.P.length, p.s.pframe k ≠ some 1 → p.leavesFar p' V' ch L k) ∧ (∀ k < p.P.length, ∀ j ∈ p'.s.D k, j ∈ p.s.D k ∨ p.A.length ≤ j ∨ (p.ext ≤ j ∧ p.near j)) ∧
  (∀ b < p.A.length, p.s.ExercisableAt b .modify → p.ext ≤ b) ∧ (∀ i ∈ Y, p.Inner i ∧ p'.A[i]? = p.A[i]?) ∧ ∀ k ∈ L, k < p.P.length ∧ HasRight p.s .modify k

instance decAsideTouches (p p' : Pat) (V' : List (Option Nat)) (ch L Y : List Nat) : Decidable (p.touches p' V' ch L Y) := by unfold Pat.touches; infer_instance

section
variable {p p' : Pat} {α α' π κ ν : Nat → Nat} {s s' : Shared} {c m : Nat} {d : Demand Θf} {o : Obs} {w : Edge × Option LVal} {V' : List (Option Nat)} {ch L Y : List Nat}

/-- **A step on roles touches the own things of its context only** (B7.1; B7.33), for a request that ends no frame and no storage, and creates no place. -/
theorem Among.touches (h : Among p α π κ s c) (hp : p.settled m) (hκ : ∀ n < m, κ n ≠ c) (hs : Succ c d s o w s') (hd : ¬ d.Pops ∧ (∀ u b, d ≠ .free u b) ∧ s'.S.P.length = s.S.P.length ∧ s'.S.C = s.S.C) (h' : Here p' α' π s' c) (hα : ∀ i < p.A.length, α' i = α i)
    (hnew : ∀ b, s.S.A.length ≤ b → s'.S.flat.Active b → ∃ j, p'.Inner j ∧ p.A.length ≤ j ∧ b = α' j) (hge : ∀ j < p'.A.length, p.A.length ≤ j → s.S.A.length ≤ α' j) (hsp : Spares p α π s s') (hV : Contents p' π ν V' s') (hν : Reads ν) (hcl : Clean s.S → Clean s'.S)
    (hch : ∀ k < p.P.length, k ∉ ch → s'.V (π k) = s.V (π k)) (ht : p.touches p' V' ch L Y) : Aside c (L.map π) (Y.map α) s s' := by
  obtain ⟨⟨t₁, t₂, t₃⟩, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := ht
  obtain ⟨hsolo, hlod, -, -, -⟩ := hp
  obtain ⟨hpop, hfree, hlP, hC⟩ := hd
  have hstk : s'.S.stk c = s.S.stk c := by unfold SC.stk; rw [hC]
  have hk := h.here.kernel
  have hf := h.here.fit
  have hf' := h'.fit
  obtain ⟨B, hB⟩ := running_stack hk h.here.live
  have htc : (s.S.view c).top ∈ s.S.stk c := by rw [hB]; exact .head _
  have hlive : s.S.Live c := live_top h.here.live
  have hnd := hk.1.1.1.nodup
  have htop : (s'.S.view c).top = (s.S.view c).top := by rw [SC.view_top (hstk.trans hB)]
  have home : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 → Ours s.S c (.place (π k)) := fun hk₀ hp => ⟨_, htc, hf.frame (pframe_iff.1 hp)⟩
  have inn : ∀ {i}, p.Inner i → p'.Inner i := fun hi => ⟨t₂ ▸ hi.1, Nat.lt_of_lt_of_le hi.2 t₃⟩
  -- an authority that keeps its holder is the same
  have same : ∀ {b : Nat} {y z : Authority}, s.S.A[b]? = some y → s'.S.A[b]? = some z → z.active = true → z.holder = y.holder → z = y := fun {b y z} hy hz za hh => by
    have hv := succ_auth hs hy hz za
    obtain ⟨m₁, o₁, f₁, h₁, a₁⟩ := y
    obtain ⟨m₂, o₂, f₂, h₂, a₂⟩ := z
    have e₁ := hv.mode; have e₂ := hv.footprint; have e₃ := hv.active; have e₄ := hv.origin.resolve_right fun h => hpop h.1
    simp only at e₁ e₂ e₃ e₄ hh za
    subst e₁; subst e₂; subst e₄; subst hh; subst e₃; subst za; rfl
  -- a role that the frame holds, itself or by a place
  have ours : ∀ {i : Nat} {y z : Authority}, p.ext ≤ i → p.A[i]? = some y → y.active = true → s.S.A[α i]? = some z → (∀ n, y.holder ≠ .frame (n + 2)) → Ours s.S c z.holder := fun {i y z} hi hy ya hz hn => by
    obtain ⟨z', hz', -, hr⟩ := hf.row i y hi hy
    cases hz.symm.trans hz'
    obtain ⟨-, -, -, h₄, -⟩ := hr ya
    have hl := hlod i (lt_of_getElem? hy) hi y hy ya
    cases hh : y.holder with
    | place k => rw [hh] at hl h₄; rw [show z.holder = .place (π k) from h₄]; exact home (hf.holders i k y hi hy hh) hl
    | frame n =>
      match n, hh with
      | 0, hh => rw [hh] at hl; exact hl.elim
      | 1, hh => rw [hh] at h₄; rw [show z.holder = .frame (s.S.view c).top from h₄]; exact htc
      | n + 2, hh => exact absurd hh (hn n)
  have rows : ∀ (b : Nat) (y : Authority), s.S.A[b]? = some y → y.active = true → ¬ Ours s.S c y.holder → s'.S.A[b]? = some y := fun b y hy ya hno => by
    rcases inside_or p α b with ⟨i, hi, rfl⟩ | hout
    · obtain ⟨v, hv⟩ : ∃ v, p.A[i]? = some v := ⟨_, List.getElem?_eq_getElem hi.2⟩
      obtain ⟨z, hz, hza, -⟩ := hf.row i v hi.1 hv
      cases hy.symm.trans hz
      have va := hza.symm.trans ya
      by_cases hn : ∀ n, v.holder ≠ .frame (n + 2)
      · exact absurd (ours hi.1 hv va hy hn) hno
      · obtain ⟨n, hn⟩ := Classical.not_forall.1 hn
        have hn := Classical.not_not.1 hn
        obtain ⟨f, hf₁, z', hz', hzf⟩ := h.yielded i v n hi.1 hv va hn
        cases hy.symm.trans hz'
        have hnm : n < m := by have := hlod i hi.2 hi.1 v hv va; rw [hn] at this; exact this
        rcases foreign_held hk hs (hκ n hnm) hy ya hzf hf₁ with ⟨z', h₁, h₂, h₃⟩ | ⟨-, u, b, -, e, -⟩
        · rw [h₁, same hy h₁ h₂ h₃]
        · exact absurd e (hfree u b)
    · obtain ⟨y', h₁, -, h₂⟩ := hsp.rows b y hy hout
      rw [h₁, h₂ ya]
  -- what the frame gives to
  have given : ∀ {i : Nat} {v z : Authority}, p'.ext ≤ i → p'.A[i]? = some v → v.active = true → s'.S.A[α' i]? = some z → p.lodgesIn v.holder → Taken s c z.holder := fun {i v z} hi hv va hz hg => by
    obtain ⟨z', hz', -, hr⟩ := hf'.row i v hi hv
    cases hz.symm.trans hz'
    obtain ⟨-, -, -, h₄, -⟩ := hr va
    cases hh : v.holder with
    | frame n => rw [hh] at hg h₄; obtain rfl : n = 1 := hg; rw [show z.holder = .frame (s'.S.view c).top from h₄, htop]; exact .inl htc
    | place k =>
      rw [hh] at hg h₄
      obtain ⟨g₁, g₂, g₃⟩ := hg
      rw [show z.holder = .place (π k) from h₄]
      exact .inl ⟨home g₁ g₂, hf.right hk (in_ext t₈) g₁ g₃⟩
  have nearOurs : ∀ {t}, p.ext ≤ t → p.near t → OursA s.S c (α t) := fun {t} ht hn => by
    obtain ⟨v, hv, va, hl⟩ := hn.row
    obtain ⟨z, hz, hza, -⟩ := hf.row t v ht hv
    exact ⟨z, hz, hza.trans va, ours ht hv va hz fun n e => by rw [e] at hl; exact absurd hl (Nat.not_lt_zero _)⟩
  refine ⟨rows, fun b y' hy' ya' => ?_, fun r z hz => .inl ?_, fun r hr hno => ?_, fun r hr x hx => ?_, hsp.pins, h'.lib.trans h.here.lib.symm, fun l hl => ?_, fun b _ _ => by unfold lifeOf; rw [hC], hcl, fun e he => ⟨fun _ y hy ya => ?_, fun hd' => ?_⟩⟩
  · by_cases hb : b < s.S.A.length
    · obtain ⟨y, hy⟩ : ∃ y, s.S.A[b]? = some y := ⟨_, List.getElem?_eq_getElem hb⟩
      have hv := succ_auth hs hy hy' ya'
      by_cases hno : Ours s.S c y.holder
      · rcases inside_or p α b with ⟨i, hi, rfl⟩ | hout
        · obtain ⟨v, hv₁⟩ : ∃ v, p.A[i]? = some v := ⟨_, List.getElem?_eq_getElem hi.2⟩
          obtain ⟨v', hv₂⟩ : ∃ v, p'.A[i]? = some v := ⟨_, List.getElem?_eq_getElem (inn hi).2⟩
          obtain ⟨z, hz, hza, hr⟩ := hf.row i v hi.1 hv₁
          cases hy.symm.trans hz
          obtain ⟨z', hz', hza', hr'⟩ := hf'.row i v' (inn hi).1 hv₂
          rw [hα i hi.2] at hz'
          cases hy'.symm.trans hz'
          have va := hza.symm.trans hv.active
          have va' := hza'.symm.trans ya'
          rcases t₄ i hi.2 hi.1 v hv₁ v' hv₂ va' with e | e
          · refine .inl ?_
            obtain ⟨-, -, -, h₄, -⟩ := hr va
            obtain ⟨-, -, -, h₄', -⟩ := hr' va'
            rw [e, htop] at h₄'
            have : y'.holder = y.holder := by
              cases hh : v.holder with
              | place k => rw [hh] at h₄ h₄'; exact (show y'.holder = .place (π k) from h₄').trans (show y.holder = .place (π k) from h₄).symm
              | frame n =>
                by_cases hn : n = 1
                · subst hn; rw [hh] at h₄ h₄'; exact (show y'.holder = .frame _ from h₄').trans (show y.holder = .frame _ from h₄).symm
                · have hl := hlod i hi.2 hi.1 v hv₁ va
                  rw [hh] at hl
                  match n, hh, hn, hl with
                  | 0, _, _, hl => exact hl.elim
                  | 1, _, hn, _ => exact absurd rfl hn
                  | n + 2, hh, _, hl =>
                    obtain ⟨f, hf₁, z', hz', hzf⟩ := h.yielded i v n hi.1 hv₁ va hh
                    cases hy.symm.trans hz'
                    rw [hzf] at hno
                    exact absurd (ReparentAux.stk_unique hnd hf₁ hno) (hκ n hl)
            rw [hy, same hy hy' ya' this]
          · exact .inr ⟨fun x hx => .inr (.inr ⟨y, hy, hv.active, by rw [← hv.origin.resolve_right fun h => hpop h.1]; exact hx⟩), given (inn hi).1 hv₂ va' (by rw [hα i hi.2]; exact hy') e⟩
        · obtain ⟨y₁, h₁, -, h₂⟩ := hsp.rows b y hy hout
          cases hy'.symm.trans h₁
          exact .inl (by rw [hy, h₂ hv.active])
      · have := rows b y hy hv.active hno
        cases hy'.symm.trans this
        exact .inl hy
    · obtain ⟨j, hj, hjl, rfl⟩ := hnew b (Nat.le_of_not_lt hb) ⟨y', hy', ya'⟩
      obtain ⟨v, hv⟩ : ∃ v, p'.A[j]? = some v := ⟨_, List.getElem?_eq_getElem hj.2⟩
      obtain ⟨z, hz, hza, hr⟩ := hf'.row j v hj.1 hv
      cases hy'.symm.trans hz
      have va := hza.symm.trans ya'
      obtain ⟨-, h₂, -⟩ := hr va
      obtain ⟨g₁, g₂⟩ := t₅ j hj.2 hjl v hv va
      refine .inr ⟨fun x hx => .inl ?_, given hj.1 hv va hy' g₂⟩
      rw [h₂] at hx
      obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.1 hx
      obtain ⟨q₁, q₂, q₃⟩ := g₁ t ht
      rw [hα t q₁]; exact nearOurs q₂ q₃
  · have hr : r < s.S.P.length := by rw [← hlP]; exact lt_of_getElem? hz
    rw [← hsp.spots r hr]; exact hz
  · by_cases hin : ∃ k < p.P.length, r = π k
    · obtain ⟨k, hk₀, rfl⟩ := hin
      have hne : p.s.pframe k ≠ some 1 := fun e => hno (home hk₀ e)
      have hk₁ : k < p'.P.length := by rw [t₁]; exact hk₀
      obtain ⟨g₁, ⟨g₂, g₃⟩, g₄, g₅⟩ := t₆ k hk₀ hne
      obtain ⟨_, _, _, _, e₁, _⟩ := hf.spot k _ (List.getElem?_eq_getElem hk₀)
      obtain ⟨_, _, _, _, e₂, _⟩ := hf'.spot k _ (List.getElem?_eq_getElem hk₁)
      obtain ⟨d₁, d₂⟩ := hf.deps k hk₀
      obtain ⟨d₃, -⟩ := hf'.deps k hk₁
      refine ⟨by rw [e₂, g₁, e₁], fun x => ?_, fun hlf => ?_⟩
      · rw [d₁, d₃]
        exact ⟨fun ⟨j, hj, e⟩ => ⟨j, g₂ j hj, (hα j (d₂ j (g₂ j hj))).symm.trans e⟩, fun ⟨j, hj, e⟩ => ⟨j, g₃ j hj, (hα j (d₂ j hj)).trans e⟩⟩
      · have hlf₀ := (hf.leaf hk₀).1 hlf
        have hlf₁ : isLeaf p'.P k := by rw [t₁]; exact hlf₀
        have hI : s'.S.I (π k) = s.S.I (π k) := by rw [hf'.init k hk₁ hlf₁, g₄, hf.init k hk₀ hlf₀]
        refine ⟨fun e => hI.trans e, fun hv => ?_, fun hL => ⟨hI, hch k hk₀ fun hc => hL (List.mem_map_of_mem (g₅ hc).1)⟩⟩
        by_cases hc : k ∈ ch
        · exact fun e => (g₅ hc).2 ((hV.due hν hk₁ hlf₁).1 e)
        · rw [hch k hk₀ hc]; exact hv
    · obtain ⟨m₁, m₂, m₃, m₄⟩ := hsp.cells r hr fun k hk e => hin ⟨k, hk, e⟩
      exact ⟨m₂, fun x => by rw [m₁], fun _ => ⟨fun e => m₃.trans e, fun e => by rw [m₄]; exact e, fun _ => ⟨m₃, m₄⟩⟩⟩
  · have hr₀ : r < s.S.P.length := hlP ▸ hr
    by_cases hin : ∃ k < p.P.length, r = π k
    · obtain ⟨k, hk₀, rfl⟩ := hin
      obtain ⟨d₁, d₂⟩ := hf.deps k hk₀
      obtain ⟨d₃, d₄⟩ := hf'.deps k (by rw [t₁]; exact hk₀)
      obtain ⟨j, hj, rfl⟩ := (d₃ x).1 hx
      rcases t₇ k hk₀ j hj with h₁ | h₁ | ⟨h₁, h₂⟩
      · exact .inl ⟨hr₀, (d₁ _).2 ⟨j, h₁, (hα j (d₂ j h₁)).symm⟩⟩
      · exact .inr (.inr (hge j (d₄ j hj) h₁))
      · obtain ⟨v, hv, -⟩ := h₂.row
        rw [hα j (lt_of_getElem? hv)]; exact .inr (.inl (nearOurs h₁ h₂))
    · rw [(hsp.cells r hr₀ fun k hk e => hin ⟨k, hk, e⟩).1] at hx; exact .inl ⟨hr₀, hx⟩
  · obtain ⟨k, hk₀, rfl⟩ := List.mem_map.1 hl
    obtain ⟨g₁, g₂⟩ := t₁₀ k hk₀
    exact hf.right hk (in_ext t₈) g₁ g₂
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he
    obtain ⟨hi₁, hi₂⟩ := t₉ i hi
    obtain ⟨v, hv⟩ : ∃ v, p.A[i]? = some v := ⟨_, List.getElem?_eq_getElem hi₁.2⟩
    obtain ⟨z, hz, hza, hr⟩ := hf.row i v hi₁.1 hv
    cases hy.symm.trans hz
    have va := hza.symm.trans ya
    by_cases hno : Ours s.S c y.holder
    · obtain ⟨z', hz', hza', hr'⟩ := hf'.row i v (inn hi₁).1 (hi₂.trans hv)
      rw [hα i hi₁.2] at hz'
      obtain ⟨-, -, -, h₄, -⟩ := hr va
      obtain ⟨-, -, -, h₄', -⟩ := hr' va
      rw [htop] at h₄'
      have za' := hza'.trans va
      have : z'.holder = y.holder := by
        cases hh : v.holder with
        | place k => rw [hh] at h₄ h₄'; exact (show z'.holder = .place (π k) from h₄').trans (show y.holder = .place (π k) from h₄).symm
        | frame n =>
          by_cases hn : n = 1
          · subst hn; rw [hh] at h₄ h₄'; exact (show z'.holder = .frame _ from h₄').trans (show y.holder = .frame _ from h₄).symm
          · have hl := hlod i hi₁.2 hi₁.1 v hv va
            rw [hh] at hl
            match n, hh, hn, hl with
            | 0, _, _, hl => exact hl.elim
            | 1, _, hn, _ => exact absurd rfl hn
            | n + 2, hh, _, hl =>
              obtain ⟨f, hf₁, z₂, hz₂, hzf⟩ := h.yielded i v n hi₁.1 hv va hh
              cases hy.symm.trans hz₂
              rw [hzf] at hno
              exact absurd (ReparentAux.stk_unique hnd hf₁ hno) (hκ n hl)
      rw [hz', same hy hz' za' this]
    · exact rows _ y hy ya hno
  · exact absurd hd' fun hd' => not_live_of_done hd' (live_top h'.live)

/-- The state after a step on roles contains the new pattern, with the same created contexts. -/
theorem Among.next (h : Among p α π κ s c) (hκ : ∀ n < m, κ n ≠ c) (hp : p.settled m) (hs : Succ c d s o w s') (h' : Here p' α' π s' c) (hα : ∀ i < p.A.length, α' i = α i) (hge : ∀ j < p'.A.length, p.A.length ≤ j → s.S.A.length ≤ α' j)
    (ha : Aside c (L.map π) (Y.map α) s s') (ht : p.touches p' V' ch L Y) : Among p' α' π κ s' c := by
  obtain ⟨⟨t₁, t₂, t₃⟩, t₄, t₅, -, -, -, -, -⟩ := ht
  obtain ⟨-, hlod, -, -, -⟩ := hp
  have hk := h.here.kernel
  have hf := h.here.fit
  have hnd := hk.1.1.1.nodup
  refine ⟨h', fun i y' n hi hy' ya' hh => ?_, fun k hk₀ hne => ?_, fun o ho i hi => ?_, ha.clean h.clean⟩
  · have hil : i < p.A.length := Nat.lt_of_not_le fun hge => by
      have := (t₅ i (lt_of_getElem? hy') hge y' hy' ya').2
      rw [hh] at this; exact absurd (show n + 2 = 1 from this) (by omega)
    obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hil⟩
    have hi₀ : p.ext ≤ i := t₂ ▸ hi
    have hh₀ : y.holder = .frame (n + 2) := by
      rcases t₄ i hil hi₀ y hy y' hy' ya' with e | e
      · rw [← e]; exact hh
      · rw [hh] at e; exact absurd (show n + 2 = 1 from e) (by omega)
    obtain ⟨z', hz', hza', -⟩ := h'.fit.row i y' hi hy'
    rw [hα i hil] at hz'
    obtain ⟨z, hz, hza, -⟩ := hf.row i y hi₀ hy
    have za := (succ_auth hs hz hz' (hza'.trans ya')).active
    have ya := hza.symm.trans za
    obtain ⟨f, hf₁, z₁, hz₁, hzf⟩ := h.yielded i y n hi₀ hy ya hh₀
    cases hz.symm.trans hz₁
    have hnm : n < m := by have := hlod i hil hi₀ y hy ya; rw [hh₀] at this; exact this
    refine ⟨f, by rw [foreign_stack hk hs (hκ n hnm) (fun e => by rw [e] at hf₁; cases hf₁)]; exact hf₁, z, ?_, hzf⟩
    rw [hα i hil]
    exact ha.rows _ z hz za (by rw [hzf]; exact fun e => hκ n hnm (ReparentAux.stk_unique hnd hf₁ e))
  · have hpf : p'.s.pframe k = p.s.pframe k := S3.pframe_congr (s := p.s) (s' := p'.s) t₁ k
    obtain ⟨z, f, hz, hzo⟩ := h.far k (t₁ ▸ hk₀) (by rw [← hpf]; exact hne)
    exact ⟨z, f, succ_framed hs hz hzo, hzo⟩
  · have ho' : o < p.ext := t₂ ▸ ho
    have hol := (hf.extern o ho').1
    rw [hα o hol]
    rcases Nat.lt_or_ge i p.A.length with hil | hil
    · rw [hα i hil]; exact h.low o ho' i ⟨t₂ ▸ hi.1, hil⟩
    · exact Nat.lt_of_lt_of_le (hf.lenA o hol) (hge i hi.2 hil)

end

end Ern.Corpus.ControlFlow.Roles
