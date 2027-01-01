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
structure Kept₀ (s s' : Shared) (a r : Nat) : Prop where
  site : s'.S.P[r]? = s.S.P[r]?
  usable : s'.S.flat.Usable r
  frame : s'.S.flat.pframe r = s.S.flat.pframe r
  dead : s'.S.dead r = s.S.dead r
  anchors : ∀ x, x ∈ s'.S.D r ↔ x ∈ s.S.D r
  init : isLeaf s.S.P r → s'.S.I r = s.S.I r
  spared : ¬ Taken s a (.place r)

/-- The same, with its content. -/
structure Kept₁ (s s' : Shared) (a r : Nat) : Prop extends Kept₀ s s' a r where
  cont : isLeaf s.S.P r → s'.V r = s.V r

/-- **A pattern goes through the step of another context** (B7.1; B7.2.2) that touches its own things only. The roles that this context had received are ended if the step ends it; all the others are the same. What is known of the places that are not of the current frame, and of the external roles, is a premise
(`Kept₁`): the step can be one of the context that has yielded them. -/
theorem Fit.aside {κ : Nat → Nat} {E : Nat → Bool} (h : Fit p α π s.S c) (hk : KInvCA s.S) (hk' : KInvCA s'.S) (hs : Succ b d s o w s') (hbc : c ≠ b) (hac : c ≠ a) (hl : (s.S.view c).top ∈ s.S.frames) (ha : Aside a L Y s s') (hsolo : p.solo = false)
    (hext : ∀ o < p.ext, s'.S.flat.Active (α o)) (hbase : ∀ o < p.ext, ∀ i, p.Inner i → α i ∉ s'.S.flat.ancs (α o)) (hfar : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → Kept₀ s s' a (π k)) (hL : ∀ k < p.P.length, π k ∈ L → p.s.pframe k = some 1 → p.s.I k = .init)
    (hown : ∀ (i : Nat) (y : Authority), p.ext ≤ i → p.A[i]? = some y → y.active = true → match y.holder with
      | .frame 0 => False
      | .frame 1 => True
      | .frame (n + 2) => ∃ f ∈ s.S.stk (κ n), ∃ z, s.S.A[α i]? = some z ∧ z.holder = .frame f
      | .place k => p.s.pframe k = some 1 ∨ ¬ Ours s.S a (.place (π k)))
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
  have away : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 ∨ ¬ Ours s.S a (.place (π k)) → ¬ Ours s.S a (.place (π k)) := fun hk₀ h => h.elim (home hk₀) id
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
      exact ha.rows _ z hz za (by rw [show z.holder = .place (π k) from h₄]; exact away (h.holders i k y hi hy hh) ho)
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
      · rw [(hfar k hk₀ hp).init ((h.leaf hk₀).2 hlf)]; exact h.init k hk₀ hlf
    deps := fun k hk₀ => by
      obtain ⟨d₁, d₂⟩ := h.deps k hk₀
      refine ⟨?_, by rw [Pat.quit_len]; exact d₂⟩
      by_cases hp : p.s.pframe k = some 1
      · exact fun x => ((ha.cells _ (h.lenP k hk₀) (home hk₀ hp)).2.1 x).trans (d₁ x)
      · exact fun x => ((hfar k hk₀ hp).anchors x).trans (d₁ x)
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
            exact absurd ho (away (h.holders i k y₁ hi.1 hy₁ hh) hw₁)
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
              exact absurd ho (away (h.holders i k y₁ hi.1 hy₁ hh) hw₁)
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
    (hcap : ∀ l ∈ region s.S r, cap s.S s.L.reg c l ≠ none ∧ (Ordinary Θ l ∨ s.S.I l = .init ∧ s.V l = none ∧ s'.V l = none)) (hcov : ∀ l ∈ region s.S r, ∃ (e : Nat) (y : Authority), s'.S.A[e]? = some y ∧ y.active = true ∧ l ∈ y.footprint) (hdep : ∀ x ∈ s.S.D r, s'.S.flat.Active x) : Kept₁ s s' a r := by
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
  have hcont : isLeaf s.S.P r → s'.S.I r = s.S.I r ∧ s'.V r = s.V r := fun hlf => by
    have hm : r ∈ region s.S r := by show r ∈ footprint s.S.P r; rw [footprint_leaf hlf hr]; exact .head _
    rcases (hcap r hm).2 with ho | ⟨hi, hv, hv'⟩
    · exact unaltered hk hs hlf hr (foreign_apart hk hs hcf hbc (hcap r hm).1 ho) hu'
    · exact ⟨(foreign_init hk hs hbc hlf hr (hcap r hm).1 hi hu').trans hi.symm, hv'.trans hv.symm⟩
  refine ⟨⟨hz'.trans hz.symm, hu', (pframe_iff.2 (.frame hz' ho)).trans (pframe_iff.2 (.frame hz ho)).symm, hd'.trans hd.symm, ?_, fun hlf => (hcont hlf).1, ?_⟩, fun hlf => (hcont hlf).2⟩
  · have := foreign_anchors hk hs hbc hr hl (hcap l hl).1
    unfold Reanchored at this
    have e : s'.S.D r = s.S.D r := ?_
    · exact fun x => by rw [e]
    rw [this]
    split
    · refine (List.map_congr_left fun x hx => ?_).trans (List.map_id' _)
      rw [List.find?_cons_of_pos (by simpa using hdep x hx)]; rfl
    · rfl
  · rintro (⟨-, hrt⟩ | hge)
    · have hF := hk.1.1.1
      exact (hcap l hl).1 (right_excludes hF.nodup hk.1.2.1.1.1 hw hac (hF.nonempty a (SC.live_of_hasRight hrt)) hrt hl)
    · omega

end

/-! ## A pattern that the other contexts leave (B7.1; B7.2) -/

/-- The external roles and the places of the pattern are all what the frame `f` holds and owns: an active authority that it holds is an external role, one that derives from it is a role, a place that it owns is a place of the pattern, and so is each one that depends on it. -/
structure Sealed (p : Pat) (α π : Nat → Nat) (S : SC) (f : Nat) : Prop where
  held : ∀ (b : Nat) (y : Authority), S.A[b]? = some y → y.active = true → y.holder = .frame f → ∃ o < p.ext, b = α o
  born : ∀ (b : Nat) (y : Authority), S.A[b]? = some y → y.active = true → ∀ o < p.ext, y.origin = some (α o) → ∃ i, p.Inner i ∧ b = α i
  owned : ∀ (r : Nat) (z : Place), S.P[r]? = some z → z.owner = .frame f → ∃ k < p.P.length, r = π k
  tied : ∀ r < S.P.length, ∀ o < p.ext, α o ∈ S.D r → ∃ k < p.P.length, r = π k

/-- If the pattern says what the current frame suspends, the places that are not of the current frame are of the frame just below it, the external authorities are the roots that this frame holds, with their modes and their leaves, and this frame has nothing else (S1 §72; B4.4.2). -/
def Nested (p : Pat) (α π : Nat → Nat) (S : SC) (c : Nat) : Prop := p.nest = true → ∃ f rest, S.stk c = (S.view c).top :: f :: rest ∧ (∀ k < p.P.length, p.s.pframe k ≠ some 1 → ∃ z, S.P[π k]? = some z ∧ z.owner = .frame f ∧ z.parent = (parentOf p.P k).map π) ∧
  (∀ o < p.ext, ∃ z, S.A[α o]? = some z ∧ (z.active = true ∧ z.holder = .frame f ∧ z.origin = none) ∧ ∀ y ∈ p.A[o]?, z.mode = y.mode ∧ ∀ l, l ∈ z.footprint ↔ ∃ k ∈ y.footprint, k < p.P.length ∧ π k = l) ∧ Sealed p α π S f

/-- The holder is the current frame, a place of it or of the frame that it suspends, or one of the first `m` created contexts. -/
def Pat.lodges (p : Pat) (m : Nat) : Holder → Prop
  | .frame 0 => False
  | .frame 1 => True
  | .frame (n + 2) => n < m
  | .place k => p.s.pframe k = some 1 ∨ p.nest = true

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

/-- No other context touches the place `k`, which is not of the current frame: it is of the frame that this one suspends, or the current frame covers it and holds its anchors. -/
def Pat.watched (p : Pat) (k : Nat) : Prop := p.nest = true ∨ (∀ l ∈ footprint p.P k, p.guards l) ∧ ∀ j ∈ p.s.D k, j < p.ext ∨ p.near j

instance decAsideWatched (p : Pat) (k : Nat) : Decidable (p.watched k) := by unfold Pat.watched; infer_instance

/-- The external role `o` stays active: the frame that the current one suspends holds it, or it is the origin of an active role of the current frame. -/
def Pat.fed (p : Pat) (o : Nat) : Prop := p.nest = true ∨ ∃ i < p.A.length, p.ext ≤ i ∧ p.near i ∧ p.s.org i = some o

instance decAsideFed (p : Pat) (o : Nat) : Decidable (p.fed o) := by unfold Pat.fed; infer_instance

/-- **The pattern does not depend on what the other contexts do**: each active role is held by the current frame, by a place of it, or by a created context; each place that is not of the current frame is covered by a right of this frame, or is of the frame that it suspends; and each external role is the origin of an active one, or is held by this other frame. -/
def Pat.settled (p : Pat) (m : Nat) : Prop := p.solo = false ∧ (∀ i < p.A.length, p.ext ≤ i → ∀ y ∈ p.A[i]?, y.active = true → p.lodges m y.holder) ∧ (∀ k < p.P.length, p.s.pframe k ≠ some 1 → p.watched k) ∧ (∀ b < p.A.length, p.s.ExercisableAt b .observe → p.ext ≤ b) ∧
  ∀ o < p.ext, p.fed o

instance decAsideSettled (p : Pat) (m : Nat) : Decidable (p.settled m) := by unfold Pat.settled; infer_instance

/-- The state contains the pattern for the context `c`, where `κ` gives the identities of the created contexts: each one holds what has been yielded to it; the places that are not of the current frame are of another one; and the external roles are the oldest. -/
structure Among (p : Pat) (α π κ : Nat → Nat) (s : Shared) (c : Nat) : Prop where
  here : Here p α π s c
  yielded : ∀ (i : Nat) (y : Authority) (n : Nat), p.ext ≤ i → p.A[i]? = some y → y.active = true → y.holder = .frame (n + 2) → ∃ f ∈ s.S.stk (κ n), ∃ z, s.S.A[α i]? = some z ∧ z.holder = .frame f
  far : ∀ k < p.P.length, p.s.pframe k ≠ some 1 → ∃ (z : Place) (f : Nat), s.S.P[π k]? = some z ∧ z.owner = .frame f
  low : ∀ o < p.ext, ∀ i, p.Inner i → α o < α i
  clean : Clean s.S
  nested : Nested p α π s.S c

section
variable {p : Pat} {α π κ ν : Nat → Nat} {s s' : Shared} {a b c m : Nat} {d : Demand Θf} {o : Obs} {w : Edge × Option LVal} {L Y : List Nat} {E : Nat → Bool} {V : List (Option Nat)}

/-- A place of the current frame, or of the frame that it suspends if the pattern says so, is of a frame of the context. -/
theorem Among.homes (h : Among p α π κ s c) {k : Nat} (hk₀ : k < p.P.length) (hp : p.s.pframe k = some 1 ∨ p.nest = true) : Ours s.S c (.place (π k)) := by
  by_cases h₁ : p.s.pframe k = some 1
  · obtain ⟨B, hB⟩ := running_stack h.here.kernel h.here.live
    exact ⟨_, by rw [hB]; exact .head _, h.here.fit.frame (pframe_iff.1 h₁)⟩
  · obtain ⟨f, rest, e, h₂, -⟩ := h.nested (hp.resolve_left h₁)
    obtain ⟨z, hz, hzo, -⟩ := h₂ k hk₀ h₁
    exact ⟨f, by rw [e]; exact .tail _ (.head _), pframe_iff.2 (.frame hz hzo)⟩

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

end

/-! ## A step of the current frame touches its own things only -/

/-- To what the current frame can give an authority. -/
def Pat.lodgesIn (p : Pat) : Holder → Prop
  | .frame n => n = 1
  | .place k => k < p.P.length ∧ (p.s.pframe k = some 1 ∨ p.nest = true) ∧ HasRight p.s .modify k

instance decAsideLodgesIn (p : Pat) (h : Holder) : Decidable (p.lodgesIn h) := by unfold Pat.lodgesIn; split <;> infer_instance

/-- The role `y'` that `y` has become is given to nothing but what the frame can give to. -/
def Pat.moves (p : Pat) (y y' : Authority) : Prop := y'.active = true → y'.holder = y.holder ∨ p.lodgesIn y'.holder

instance decAsideMoves (p : Pat) (y y' : Authority) : Decidable (p.moves y y') := by unfold Pat.moves; infer_instance

/-- The new role `y'` derives from a role of the frame. -/
def Pat.brings (p : Pat) (y' : Authority) : Prop := y'.active = true → (∀ t ∈ y'.origin, t < p.A.length ∧ p.ext ≤ t ∧ p.near t) ∧ p.lodgesIn y'.holder

instance decAsideBrings (p : Pat) (y' : Authority) : Decidable (p.brings y') := by unfold Pat.brings; infer_instance

/-- The place `k`, which is not of the frame, is as before, but for its content if it is one of `L`. -/
def Pat.leavesFar (p p' : Pat) (V' : List (Option Nat)) (ch L : List Nat) (k : Nat) : Prop := p.nest = true ∨ p'.s.dead k = p.s.dead k ∧ ((∀ x ∈ p'.s.D k, x ∈ p.s.D k) ∧ ∀ x ∈ p.s.D k, x ∈ p'.s.D k) ∧ p'.s.I k = p.s.I k ∧ (k ∈ ch → k ∈ L ∧ V'.getD k none ≠ some 49)

instance decAsideLeavesFar (p p' : Pat) (V' : List (Option Nat)) (ch L : List Nat) (k : Nat) : Decidable (p.leavesFar p' V' ch L k) := by unfold Pat.leavesFar; infer_instance

/-- The patterns say the same of the frame that the current one suspends. -/
def Pat.abides (p p' : Pat) : Prop := p'.nest = p.nest ∧ ∀ o < p.ext, p'.A[o]? = p.A[o]?

instance decAsideAbides (p p' : Pat) : Decidable (p.abides p') := by unfold Pat.abides; infer_instance

/-- **The change of the pattern `p` to `p'`, with the contents of `ch`, touches the own things of the frame only**, with the contents of `L`, and keeps the roles `Y`. -/
def Pat.touches (p p' : Pat) (V' : List (Option Nat)) (ch L Y : List Nat) : Prop := (p'.P = p.P ∧ p'.ext = p.ext ∧ p.A.length ≤ p'.A.length ∧ p.abides p') ∧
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
  obtain ⟨⟨t₁, t₂, t₃, -⟩, t₄, t₅, t₆, t₇, t₈, t₉, t₁₀⟩ := ht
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
  have homes : ∀ {k}, k < p.P.length → p.s.pframe k = some 1 ∨ p.nest = true → Ours s.S c (.place (π k)) := fun hk₀ hp => h.homes hk₀ hp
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
    | place k => rw [hh] at hl h₄; rw [show z.holder = .place (π k) from h₄]; exact homes (hf.holders i k y hi hy hh) hl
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
      exact .inl ⟨homes g₁ g₂, hf.right hk (in_ext t₈) g₁ g₃⟩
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
      obtain ⟨g₁, ⟨g₂, g₃⟩, g₄, g₅⟩ := (t₆ k hk₀ hne).resolve_left fun e => hno (homes hk₀ (.inr e))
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
    (ha : Aside c (L.map π) (Y.map α) s s') (ht : p.touches p' V' ch L Y) (hC : s'.S.C = s.S.C) (hsp : Spares p α π s s')
    (hnew : ∀ b, s.S.A.length ≤ b → s'.S.flat.Active b → ∃ j, p'.Inner j ∧ p.A.length ≤ j ∧ b = α' j) (hlP : s'.S.P.length = s.S.P.length) : Among p' α' π κ s' c := by
  obtain ⟨⟨t₁, t₂, t₃, tn, hexA⟩, t₄, t₅, -, -, -, -, -⟩ := ht
  obtain ⟨-, hlod, -, -, -⟩ := hp
  have hk := h.here.kernel
  have hf := h.here.fit
  have hnd := hk.1.1.1.nodup
  refine ⟨h', fun i y' n hi hy' ya' hh => ?_, fun k hk₀ hne => ?_, fun o ho i hi => ?_, ha.clean h.clean, fun hn => ?_⟩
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
  · obtain ⟨f, rest, e, h₁, h₂, hz₀⟩ := h.nested (tn ▸ hn)
    have hstk : s'.S.stk c = s.S.stk c := by unfold SC.stk; rw [hC]
    have hfm : f ∈ s.S.stk c := by rw [e]; exact .tail _ (.head _)
    have htop : (s'.S.view c).top = (s.S.view c).top := SC.view_top (hstk.trans e)
    have hft : f ≠ (s.S.view c).top := fun e' => by
      have := SC.stk_nodup hnd c; rw [e, ← e'] at this; exact (List.nodup_cons.1 this).1 (.head _)
    -- a role that the frame can hold or give to is not held by the suspended frame
    have away : ∀ {i : Nat} {y' z' : Authority}, p'.Inner i → p'.A[i]? = some y' → y'.active = true → s'.S.A[α' i]? = some z' → z'.holder ≠ .frame f := fun {i y' z'} hi hy' ya' hz' hh => by
      obtain ⟨z, hz, hza, hr⟩ := h'.fit.row i y' hi.1 hy'
      cases hz'.symm.trans hz
      obtain ⟨-, -, -, h₄, -⟩ := hr ya'
      rcases Nat.lt_or_ge i p.A.length with hil | hil
      · obtain ⟨y, hy⟩ : ∃ y, p.A[i]? = some y := ⟨_, List.getElem?_eq_getElem hil⟩
        rcases t₄ i hil (t₂ ▸ hi.1) y hy y' hy' ya' with e₁ | e₁
        · rw [hα i hil] at hz'
          obtain ⟨z₀, hz₁, hza₁, -⟩ := hf.row i y (t₂ ▸ hi.1) hy
          have ya := hza₁.symm.trans (succ_auth hs hz₁ hz' (hza.trans ya')).active
          have hl := hlod i hil (t₂ ▸ hi.1) y hy ya
          cases hyh : y.holder with
          | place k => rw [e₁, hyh, hh] at h₄; cases (show Holder.frame _ = .place _ from h₄)
          | frame n =>
            match n, hyh, hl with
            | 0, hyh, hl => rw [hyh] at hl; exact hl
            | 1, hyh, _ => rw [e₁, hyh, hh, htop] at h₄; exact hft (Holder.frame.inj (show Holder.frame f = .frame _ from h₄))
            | n + 2, hyh, hl =>
              rw [hyh] at hl
              obtain ⟨g, hg, z₂, hz₂, hzg⟩ := h.yielded i y n (t₂ ▸ hi.1) hy ya hyh
              cases hz₁.symm.trans hz₂
              have := ha.rows _ z₀ hz₁ (hza₁.trans ya) (by rw [hzg]; exact fun e => hκ n hl (ReparentAux.stk_unique hnd hg e))
              cases hz'.symm.trans this
              rw [hzg] at hh; cases hh
              exact hκ n hl (ReparentAux.stk_unique hnd hg hfm)
        · cases hyh : y'.holder with
          | place k => rw [hyh, hh] at h₄; cases (show Holder.frame _ = .place _ from h₄)
          | frame n => rw [hyh] at e₁ h₄; obtain rfl : n = 1 := e₁; rw [hh, htop] at h₄; exact hft (Holder.frame.inj (show Holder.frame f = .frame _ from h₄))
      · have e₁ := (t₅ i hi.2 hil y' hy' ya').2
        cases hyh : y'.holder with
        | place k => rw [hyh, hh] at h₄; cases (show Holder.frame _ = .place _ from h₄)
        | frame n => rw [hyh] at e₁ h₄; obtain rfl : n = 1 := e₁; rw [hh, htop] at h₄; exact hft (Holder.frame.inj (show Holder.frame f = .frame _ from h₄))
    -- an active authority that is no role was there
    have old : ∀ {b : Nat} {y : Authority}, s'.S.A[b]? = some y → y.active = true → Outside p' α' b → s.S.A[b]? = some y := fun {b y} hy ya ho => by
      have hb : b < s.S.A.length := Nat.lt_of_not_le fun hge => by obtain ⟨j, hj, -, e⟩ := hnew b hge ⟨y, hy, ya⟩; exact ho j hj e
      obtain ⟨y₀, hy₀⟩ : ∃ y, s.S.A[b]? = some y := ⟨_, List.getElem?_eq_getElem hb⟩
      have ho₀ : Outside p α b := fun i hi e => ho i ⟨t₂ ▸ hi.1, Nat.lt_of_lt_of_le hi.2 t₃⟩ (by rw [hα i hi.2]; exact e)
      obtain ⟨y₁, g₁, g₂, g₃⟩ := hsp.rows b y₀ hy₀ ho₀
      cases hy.symm.trans g₁
      rw [g₃ (g₂.symm.trans ya)]; exact hy₀
    refine ⟨f, rest, by rw [hstk, htop]; exact e, fun k hk₀ hne => ?_, fun o ho => ?_, ⟨fun b y hy ya hh => ?_, fun b y hy ya o ho hyo => ?_, fun r z hz hzo => ?_, fun r hr o ho hx => ?_⟩⟩
    rotate_left 2
    · rcases inside_or p' α' b with ⟨i, hi, rfl⟩ | hout
      · exact absurd hh (away hi (List.getElem?_eq_getElem hi.2) (by obtain ⟨z, hz, hza, -⟩ := h'.fit.row i _ hi.1 (List.getElem?_eq_getElem hi.2); cases hy.symm.trans hz; exact hza.symm.trans ya) hy)
      · obtain ⟨o, ho, e⟩ := hz₀.held b y (old hy ya hout) ya hh
        exact ⟨o, t₂ ▸ ho, by rw [e, hα o (hf.extern o ho).1]⟩
    · rcases inside_or p' α' b with ⟨i, hi, rfl⟩ | hout
      · exact ⟨i, hi, rfl⟩
      · have ho' : o < p.ext := t₂ ▸ ho
        rw [hα o (hf.extern o ho').1] at hyo
        obtain ⟨i, hi, rfl⟩ := hz₀.born b y (old hy ya hout) ya o ho' hyo
        exact ⟨i, ⟨t₂ ▸ hi.1, Nat.lt_of_lt_of_le hi.2 t₃⟩, (hα i hi.2).symm⟩
    · obtain ⟨k, hk₀, e⟩ := hz₀.owned r z ((hsp.spots r (hlP ▸ lt_of_getElem? hz)).symm.trans hz) hzo
      exact ⟨k, t₁ ▸ hk₀, e⟩
    · have ho' : o < p.ext := t₂ ▸ ho
      by_cases hin : ∃ k < p.P.length, r = π k
      · obtain ⟨k, hk₀, e⟩ := hin; exact ⟨k, t₁ ▸ hk₀, e⟩
      · rw [(hsp.cells r (hlP ▸ hr) fun k hk₀ e => hin ⟨k, hk₀, e⟩).1, hα o (hf.extern o ho').1] at hx
        exact absurd (hz₀.tied r (hlP ▸ hr) o ho' hx) hin
    · obtain ⟨z, hz, hzo, hzp⟩ := h₁ k (t₁ ▸ hk₀) (by rw [← S3.pframe_congr (s := p.s) (s' := p'.s) t₁ k]; exact hne)
      exact ⟨z, succ_framed hs hz hzo, hzo, by rw [t₁]; exact hzp⟩
    · have ho' : o < p.ext := t₂ ▸ ho
      obtain ⟨z, hz, ⟨za, zh, zo⟩, hzy⟩ := h₂ o ho'
      obtain ⟨z', hz', -, hzz⟩ := hsp.rows _ z hz (hf.outside_ext ho')
      rw [hα o (hf.extern o ho').1]
      exact ⟨z, by rw [hz', hzz za], ⟨za, zh, zo⟩, by rw [hexA o ho', t₁]; exact hzy⟩

end

end Ern.Corpus.ControlFlow.Roles
