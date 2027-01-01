import Ern.Corpus.ControlFlowScenes
import Ern.ConcurrencyModel.Administration

/-!
# Control flow corpus: the operations of the arenas as an extension (test module)

`specs/ERN_Memory_Model_Specification_v0.1.md`, §76–§78, and `specs/ERN_Control_Flow_Specification_v0.1.md`, B1.7, last row, B4.7.3 and B5.6.5. The library of the arenas is no represented form of the plans: an instance of `Ext` provides it.

* `AX`: the three requests O17, O18 and O19; `denotes`: the inherited label of each one, for its operands;
* `Administers`: the inherited relation of this label (`NewArenaStepC`, `IssueStepC`, `ResetStepC`), which this instance does not restate;
* `arenas`: the extension. A success is one inherited transition of the safe abstraction; the unavailability of a region is the only declared failure, and it changes nothing (S1 §77.4); an operation that waits does not exist;
* `arenas_lawful`: the laws that its provider owes (B1.7); `arenas_keepsContent`: the invariant of the contents (B1.1.5);
* `can`, `cannot`: the decidable conditions of a success and of a failure; `demands`: the conditions of S1, each at its place, one of which fails in each refusal.

The value of a handle is the rank of the administration in the registry. It gives no right: the rights are those of the frame on the value of the arena (S1 §36). Its identity, its generation and its rights of administration are left to Specification 8. The acceptance of a program of
this extension is not established here: the represented judgment does not read its conditions.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Arenas

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

/-! ## The requests -/

/-- `newArena(internal)`, `issue(arena, destination, regions…)`, `reset(arena)` (S1 §76–§78). -/
inductive AX where
  | newArena
  | issue
  | reset
deriving DecidableEq, Repr

/-- The leaves of the places that the operands designate. -/
def leavesOf (S : SC) (rs : List LVal) : List Nat := (rs.flatMap LVal.designs).flatMap fun t => footprint S.P t.2

/-- The inherited label of a request of context `c`. O17 names the authority `internal` and the storage by one designation (S1 §76.1–2); a region is a set of leaves, and its designations give no right (S1 §77.2). -/
def denotes (c : Nat) (x : AX) (args : List LVal) (S : SC) : Option Label := match x, args with
  | .newArena, [.desig a p] => some (.newArena c p a)
  | .issue, .data [i] :: .desig _ d :: rs => some (.issue c i (leavesOf S rs) d)
  | .reset, [.data [i]] => some (.reset c i)
  | _, _ => none

/-- The inherited relation of the label (S1 §76–§78; S2 C2, C19). -/
def Administers (st : Shared) : Label → Outcome3 (SC × ArenaReg) → Prop
  | .newArena c p a, o => NewArenaStepC st.S st.L.reg st.L.ar c p a o
  | .issue c i rg d, o => IssueStepC Θk.ks.toK st.S st.L.ar c i rg d o
  | .reset c i, o => ResetStepC st.S st.L.ar c i o
  | _, _ => False

/-- What the safe interface requires besides (B1.4.6–8, B3.9.1): the destination of an issue is an ordinary leaf, whose type admits the new authority; and S1 §78.1 states `MetaRight` for O19, which the inherited steps imply under the invariant of the library
(`reset_metaRight`). -/
def Suits (st : Shared) : Label → Prop
  | .issue _ _ _ d => Ordinary Θk d ∧ Θk.Valid d (Θk.repr st.S.A.length)
  | .reset c i => OptP (st.L.ar[i]?) (fun E => Arena.MetaRight (st.S.view c) E) False
  | _ => True

/-- The contents after a success: the destination of an issue holds the new authority (S1 §77, effect); nothing else is written, and a reset initializes nothing (S1 §78, effect). -/
def contentsAfter (st : Shared) : Label → Content
  | .issue _ _ _ d => setContents Θk st.V [d] [Θk.repr st.S.A.length]
  | _ => st.V

/-- The result of O17 is the rank of the new entry. -/
def handle (st : Shared) : Label → Option LVal
  | .newArena _ _ _ => some (.data [st.L.ar.length])
  | _ => none

/-- What a success gives: one inherited label, no new control. -/
def outOf (st : Shared) (lbl : Label) (r : SC × ArenaReg) : Out Θk AX := ⟨.done .normal (handle st lbl), [lbl], none, false, ⟨r.1, contentsAfter st lbl, ⟨st.L.reg, r.2⟩⟩⟩

/-- A success of the label (B1.1.6): the inherited transition, in the safe abstraction (S2 C22). -/
def Succeeds (st : Shared) (lbl : Label) (r : SC × ArenaReg) : Prop := Administers st lbl (.ok r) ∧ EncapStep Θk.pm Θk.ks Θk.L st.kern lbl (r.1, st.L.reg, r.2)

/-- **The library of the arenas as an extension** (B1.7, last row). -/
def arenas : Ext Θk AX where
  Legal c x args st := ∃ lbl, denotes c x args st.S = some lbl ∧ Suits st lbl ∧ (Administers st lbl .fail ∨ ∃ r, Succeeds st lbl r)
  Enabled _ _ _ _ := True
  Fails c x args st := ∃ lbl, denotes c x args st.S = some lbl ∧ Administers st lbl .fail
  Adm _ _ _ _ _ o := o = .none
  Succ c x args st o out := o = .none ∧ ∃ lbl r, denotes c x args st.S = some lbl ∧ Suits st lbl ∧ Succeeds st lbl r ∧ out = outOf st lbl r
  FailTo c x args st lbls st' := (∃ lbl, denotes c x args st.S = some lbl ∧ Suits st lbl ∧ Administers st lbl .fail) ∧ lbls = [] ∧ st' = st

/-! ## The laws -/

/-- A success and the failure exclude each other: the second one is the unavailability (S1 §77.4). -/
theorem not_both {st : Shared} {lbl : Label} {r : SC × ArenaReg} (h : Administers st lbl (.ok r)) : ¬ Administers st lbl .fail := by
  cases lbl with
  | newArena c p a => intro hf; cases hf
  | issue c i rg d =>
    intro hf
    obtain ⟨E, -, hE, -, hav, -⟩ := issueStepC_ok h
    cases hf with
    | fail hE' _ hn => rw [hE] at hE'; cases hE'; exact hn hav
  | reset c i =>
    rintro ⟨o, hr, ho⟩
    cases hr <;> cases ho
  | _ => exact h.elim

/-- The inherited step of a success. -/
theorem lstep {st : Shared} {lbl : Label} {r : SC × ArenaReg} (h : Administers st lbl (.ok r)) : LStep Θk.ks Θk.L lbl st.kern (r.1, st.L.reg, r.2) := by
  cases lbl with
  | newArena c p a => exact .newArena h
  | issue c i rg d => exact .issue h
  | reset c i => exact .reset h
  | _ => exact h.elim

/-- The label is one of context `c`. -/
theorem denotes_mine {c : Nat} {x : AX} {args : List LVal} {S : SC} {lbl : Label} (h : denotes c x args S = some lbl) :
    (∃ p a, lbl = .newArena c p a) ∨ (∃ i rg d, lbl = .issue c i rg d) ∨ ∃ i, lbl = .reset c i := by
  unfold denotes at h
  split at h <;> cases h
  · exact .inl ⟨_, _, rfl⟩
  · exact .inr (.inl ⟨_, _, _, rfl⟩)
  · exact .inr (.inr ⟨_, rfl⟩)

/-- A success creates and ends no context, and the acting one is live (S2 C2, C19). -/
theorem keeps_lives {c : Nat} {x : AX} {args : List LVal} {st : Shared} {lbl : Label} {r : SC × ArenaReg} (hd : denotes c x args st.S = some lbl) (h : Administers st lbl (.ok r)) :
    (∀ d, r.1.Live d ↔ st.S.Live d) ∧ st.S.Live c := by
  rcases denotes_mine hd with ⟨p, a, rfl⟩ | ⟨i, rg, d, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨hl, -, rfl⟩ := newArenaStepC_ok h
    exact ⟨fun _ => .rfl, hl⟩
  · obtain ⟨E, s₁, -, -, -, h₁, h₂, -⟩ := issueStepC_ok h
    exact ⟨fun d => by rw [live_iff_life, live_iff_life, (opStepC_life h₂).2, (opStepC_life h₁).2], opStepC_live h₁⟩
  · obtain ⟨E, s₁, -, h₁, h₂, -⟩ := resetStepC_ok (k := Θk.ks.toK) h
    exact ⟨fun d => by rw [live_iff_life, live_iff_life, (opStepC_life h₂).2, (opStepC_life h₁).2], opStepC_live h₁⟩

/-- **The instance satisfies the laws of its provider** (B1.1.6; B1.7, last row), on both machines. -/
theorem arenas_lawful (m : Mach) : arenas.Lawful m where
  sound _ _ _ _ _ _ := fun ⟨_, lbl, r, hd, ht, hs, _⟩ => ⟨⟨lbl, hd, ht, .inr ⟨r, hs⟩⟩, trivial, fun ⟨lbl', hd', hf⟩ => by
    rw [hd] at hd'; cases hd'; exact not_both hs.1 hf⟩
  if02 _ _ _ _ _ := fun ⟨lbl, hd, ht, h⟩ _ hn ho => h.elim (fun hf => (hn ⟨lbl, hd, hf⟩).elim) fun ⟨r, hs⟩ => ⟨_, ho, lbl, r, hd, ht, hs, rfl⟩
  if05 _ _ _ _ _ := ⟨.none, rfl⟩
  failSound _ _ _ _ _ _ := fun ⟨⟨lbl, hd, ht, hf⟩, _, _⟩ => ⟨⟨lbl, hd, ht, .inl hf⟩, trivial, lbl, hd, hf⟩
  failTotal _ _ _ st := fun ⟨lbl, hd, ht, _⟩ _ ⟨lbl', hd', hf⟩ => ⟨[], st, ⟨lbl, hd, ht, by rw [hd] at hd'; cases hd'; exact hf⟩, rfl, rfl⟩
  more _ _ _ _ _ _ _ := by rintro ⟨-, lbl, r, -, -, -, rfl⟩ hw; cases hw
  trace _ _ _ _ _ _ := by rintro ⟨-, lbl, r, -, -, hs, rfl⟩; exact .cons hs.2 (lstep hs.1) .nil
  failTrace _ _ _ _ _ _ := by rintro ⟨-, rfl, rfl⟩; exact .nil
  fresh _ _ _ _ _ _ _ _ := by rintro ⟨-, lbl, r, -, -, -, rfl⟩ hf; cases hf
  control c x args st _ _ := by
    rintro ⟨-, lbl, r, hd, -, hs, rfl⟩ d
    obtain ⟨hl, hc⟩ := keeps_lives hd hs.1
    show r.1.Live d ↔ none = some d ∨ if d = c then false = false else st.S.Live d
    rw [hl d]
    by_cases h : d = c
    · subst h; simp [hc]
    · simp [h]
  failControl _ _ _ _ _ _ := by rintro ⟨-, -, rfl⟩ d; exact Iff.rfl

/-! ## The contents (B1.1.5) -/

/-- New authorities that a frame holds, or that are released, are stored in no place: the invariant on the stored authorities goes on, with the same places, initialization and contents. -/
theorem stored_more {st st' : Shared} {l : List Authority} (hA : st'.S.A = st.S.A ++ l) (hl : ∀ y ∈ l, y.active = true → ∀ q, y.holder ≠ .place q) (hd : st'.S.dead = st.S.dead) (hc : st'.S.C = st.S.C)
    (hP : st'.S.P = st.S.P) (hI : st'.S.I = st.S.I) (hV : st'.V = st.V) (hL : HeldAtLeaf st.S) (h : StoredInv Θk st) : StoredInv Θk st' ∧ HeldAtLeaf st'.S := by
  have hH : ∀ a q, HeldBy st'.S a q → HeldBy st.S a q := by
    rintro a q ⟨y, hy, ya, yo, hh⟩
    rw [hA] at hy
    rcases Nat.lt_or_ge a st.S.A.length with ha | ha
    · rw [List.getElem?_append_left ha] at hy; exact ⟨y, hy, ya, yo, hh⟩
    · rw [List.getElem?_append_right ha] at hy
      exact (hl y (List.mem_of_getElem? hy) ya q hh).elim
  have hC : ∀ x, ContentLeaf Θk st'.S x ↔ ContentLeaf Θk st.S x := fun x => by
    have hF : st'.S.flat.F = st.S.flat.F := by
      show (List.range st'.S.C.length).flatMap st'.S.stk = (List.range st.S.C.length).flatMap st.S.stk
      have : st'.S.stk = st.S.stk := by funext c; unfold SC.stk; rw [hc]
      rw [hc, this]
    unfold ContentLeaf
    rw [hP, hI, S3.Usable.congr (s := st.S.flat) (s' := st'.S.flat) hP hF hd]
  exact ⟨storedInv_same hV hC hH (fun a q _ l hl => ⟨by rw [← hP]; exact hl, by rw [hI]; exact id⟩) h, fun a q ha => by rw [hP]; exact hL a q (hH a q ha)⟩

/-- **The transitions of the arenas preserve the content invariant** (B1.1.5; B1.7, last row), which each instance owes: the block goes to its destination with its representation, and a reset stores nothing. -/
theorem arenas_keepsContent : arenas.KeepsContent := by
  refine ⟨fun c x args st o out hi h => ?_, fun _ _ _ _ _ _ hi h => by obtain ⟨-, -, rfl⟩ := h; exact hi⟩
  have hk : KInvCA out.st.S := lrun_kInvCA (Θ := Θk) (wΘ_dd _) ((arenas_lawful .raw).trace _ _ _ _ _ _ h).restricted.run hi.kernel
  obtain ⟨-, lbl, r, hd, -, ⟨hs, -⟩, rfl⟩ := h
  suffices StoredInv Θk (outOf st lbl r).st ∧ HeldAtLeaf (outOf st lbl r).st.S from ⟨hk, this.2, this.1⟩
  obtain ⟨S, V, reg, ar⟩ := st
  rcases denotes_mine hd with ⟨p, a, rfl⟩ | ⟨i, rg, d, rfl⟩ | ⟨i, rfl⟩
  · obtain ⟨-, -, rfl⟩ := newArenaStepC_ok hs
    exact ⟨⟨hi.stored.1, hi.stored.2, hi.stored.3, hi.stored.4⟩, hi.heldAtLeaf⟩
  · obtain ⟨E, s₁, hE, -, -, h₁, h₂, hr⟩ := issueStepC_ok hs
    have hk₁ : KInvCA s₁ := lrun_kInvCA (Θ := Θk) (st := (S, reg, ar)) (st' := (s₁, reg, ar)) (wΘ_dd _) (.cons (.kernel h₁) .nil) hi.kernel
    obtain ⟨hp, hS⟩ := Guarded.ok_iff.1 h₂
    obtain ⟨o, h₁, ho⟩ := h₁
    cases h₁ with
    | reject => cases ho
    | ok h₁ =>
      cases ho
      obtain ⟨m₁, m₂⟩ := stored_more (st := ⟨S, V, ⟨reg, ar⟩⟩) (st' := ⟨S.set (splitEff (S.view c) E.internal [rg]), V, ⟨reg, ar⟩⟩) (l := [⟨.modify, some E.internal, rg, .frame (S.view c).top, true⟩]) rfl
        (fun y hy _ q hh => by rw [List.mem_singleton.1 hy] at hh; cases hh) rfl rfl rfl rfl rfl hi.heldAtLeaf hi.stored
      exact storedInv_install (Θ := Θk) (st := ⟨S.set (splitEff (S.view c) E.internal [rg]), V, ⟨reg, ar⟩⟩) (st' := (outOf ⟨S, V, ⟨reg, ar⟩⟩ (.issue c i rg d) r).st) hk₁ hp hS rfl m₂ m₁
  · obtain ⟨o, h₁, ho⟩ := hs
    cases h₁ with
    | @ok E s₁ s₂ hE h₁ h₂ hn =>
      cases ho
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h₁
      obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h₂
      have e := Arena.resetKEff_eq (S.view c) E
      refine stored_more (st := ⟨S, V, ⟨reg, ar⟩⟩) (l := [⟨.modify, some E.internal, footprint S.P E.storage, .frame (S.view c).top, false⟩]) ?_ (fun y hy ya => by rw [List.mem_singleton.1 hy] at ya; cases ya) ?_ ?_ ?_ ?_ rfl hi.heldAtLeaf hi.stored
      all_goals
        simp only [outOf]
        rw [← e]
        rfl
    | _ => cases ho

/-! ## Without synchronization entries (S2 C22) -/

/-- Without synchronization entries, a success is a transition of the safe abstraction: no authority is `guarded`, and there is no controller. -/
theorem encapsulated {st : Shared} (hL : st.L.reg = []) {lbl : Label} {r : SC × ArenaReg} (h : Administers st lbl (.ok r)) : EncapStep Θk.pm Θk.ks Θk.L st.kern lbl (r.1, st.L.reg, r.2) := by
  have hr := rightsRead_of_step (lstep h)
  obtain ⟨S, V, reg, ar⟩ := st
  simp only at hL; subst hL
  have free : ∀ {T : SC} {c a : Nat} {m : Mode}, (T.view c).ExercisableAt a m → ExerFree T [] c a m := fun h => exerFree_of_exercisable (fun _ he => by cases he) h
  have right : ∀ {T : SC} {c : Nat} {m : Mode} {q : Nat}, HasRight (T.view c) m q → HasRightFree (T, []) c m q := fun ⟨a, ha, hx, hall⟩ => ⟨a, ha, free hx, hall⟩
  have ctl : ControllerRestriction Θk.pm Θk.L (S, [], ar) lbl (r.1, [], r.2) := fun _ hi => by simp at hi
  cases lbl with
  | newArena c p a => exact ⟨trivial, ctl, right hr.1, free hr.2⟩
  | issue c i rg d =>
    obtain ⟨E, s₁, hE, -, -, h₁, -, -⟩ := issueStepC_ok h
    have hl := opStepC_live h₁
    have hE : ar[i]? = some E := hE
    simp only [RightsRead, Shared.kern, hE, OptP] at hr
    refine ⟨?_, ctl, ?_⟩
    · show OptP (ar[i]?) _ True
      rw [hE]; exact fun _ he => by cases he
    · show OptP (ar[i]?) _ False
      rw [hE]
      refine ⟨?_, right hr.2.1, free hr.2.2.1, right hr.2.2.2.1, right ?_⟩
      · have hm := hr.1
        unfold Arena.MetaRight at hm
        show OptP (Arena.arenaValue (S.view c) E) (fun v => HasRightFree (S, []) c .modify v) False
        revert hm
        cases Arena.arenaValue (S.view c) E with
        | none => exact id
        | some v => exact right
      · show HasRight ((storeEffC (issueMid S c E rg) c S.A.length d).view c) .modify d
        rw [view_storeEffC (s := issueMid S c E rg) _ _ (show (issueMid S c E rg).Live c from hl)]
        exact hr.2.2.2.2
  | reset c i =>
    obtain ⟨E, s₁, hE, -⟩ := resetStepC_ok (k := Θk.ks.toK) h
    have hE : ar[i]? = some E := hE
    simp only [RightsRead, Shared.kern, hE, OptP] at hr
    refine ⟨?_, ctl, ?_⟩
    · show OptP (ar[i]?) _ True
      rw [hE]; exact fun _ he => by cases he
    · show OptP (ar[i]?) _ False
      rw [hE]
      refine ⟨free hr.1, ?_⟩
      have hh := hr.2
      revert hh
      show OptP _ _ _ → OptP ((resetMid S c E).A[S.A.length]?) _ _
      cases (resetMid S c E).A[S.A.length]? with
      | none => exact id
      | some y =>
        intro hh
        cases hy : y.holder with
        | frame f => simp only [OptP, hy] at hh ⊢; exact hh
        | place q => simp only [OptP, hy] at hh ⊢; exact right hh
  | _ => exact h.elim

/-! ## The decision -/

/-- The conditions of a success, in a decidable form (S1 §76–§78; Part XIV). -/
def Can (st : Shared) : Label → Prop
  | .newArena c p a => NewArenaPreC st.S st.L.reg st.L.ar c p a
  | .issue c i rg d => OptP (st.L.ar[i]?) (fun E => Arena.IssueStatic (st.S.view c) E rg d ∧ Arena.Avail E rg ∧ SplitPre Θk.ks.toK (st.S.view c) E.internal [rg] ∧ StorePreC (issueMid st.S c E rg) c st.S.A.length d) False
  | .reset c i => OptP (st.L.ar[i]?) (fun E => DerivePre (st.S.view c) E.internal (footprint st.S.P E.storage) .modify ∧
      ReleasePre (deriveEff (st.S.view c) E.internal (footprint st.S.P E.storage) .modify) st.S.A.length ∧ Arena.ResetNoDeps (st.S.view c) E) False
  | _ => False

instance (st : Shared) (lbl : Label) : Decidable (Can st lbl) := by unfold Can; split <;> infer_instance

/-- The conditions of the declared failure (S1 §77.4). -/
def Lacks (st : Shared) : Label → Prop
  | .issue c i rg d => OptP (st.L.ar[i]?) (fun E => Arena.IssueStatic (st.S.view c) E rg d ∧ ¬ Arena.Avail E rg) False
  | _ => False

instance (st : Shared) (lbl : Label) : Decidable (Lacks st lbl) := by unfold Lacks; split <;> infer_instance

instance (st : Shared) (lbl : Label) : Decidable (Suits st lbl) := by unfold Suits; split <;> infer_instance

/-- The state that a success gives. -/
def gives (st : Shared) : Label → SC × ArenaReg
  | .newArena _ p a => (st.S, st.L.ar ++ [⟨p, a, footprint st.S.P p, []⟩])
  | .issue c i rg d => match st.L.ar[i]? with
    | some E => (storeEffC (issueMid st.S c E rg) c st.S.A.length d, st.L.ar.set i (Arena.issueMeta st.S.flat E rg))
    | none => (st.S, st.L.ar)
  | .reset c i => match st.L.ar[i]? with
    | some E => (st.S.set (releaseEff (deriveEff (st.S.view c) E.internal (footprint st.S.P E.storage) .modify) st.S.A.length), st.L.ar.set i (Arena.resetMeta st.S.flat E))
    | none => (st.S, st.L.ar)
  | _ => (st.S, st.L.ar)

theorem administers_can {st : Shared} {lbl : Label} (h : Can st lbl) : Administers st lbl (.ok (gives st lbl)) := by
  cases lbl with
  | newArena c p a => exact .ok h
  | issue c i rg d =>
    have h : OptP (st.L.ar[i]?) _ False := h
    show IssueStepC _ _ _ _ _ _ _ (.ok (match st.L.ar[i]? with | some E => _ | none => _))
    cases hE : st.L.ar[i]? with
    | none => rw [hE] at h; exact h.elim
    | some E =>
      rw [hE] at h
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h
      exact .ok (s₁ := issueMid st.S c E rg) hE h₁ h₂ ⟨.ok _, .ok h₃, rfl⟩ (.ok h₄)
  | reset c i =>
    have h : OptP (st.L.ar[i]?) _ False := h
    show ResetStepC _ _ _ _ (.ok (match st.L.ar[i]? with | some E => _ | none => _))
    cases hE : st.L.ar[i]? with
    | none => rw [hE] at h; exact h.elim
    | some E =>
      rw [hE] at h
      obtain ⟨h₁, h₂, h₃⟩ := h
      exact ⟨.ok _, .ok hE (.ok h₁) (.ok h₂) h₃, rfl⟩
  | _ => exact h.elim

theorem administers_lacks {st : Shared} {lbl : Label} (h : Lacks st lbl) : Administers st lbl .fail := by
  cases lbl with
  | issue c i rg d =>
    have h : OptP (st.L.ar[i]?) _ False := h
    cases hE : st.L.ar[i]? with
    | none => rw [hE] at h; exact h.elim
    | some E => rw [hE] at h; exact .fail hE h.1 h.2
  | _ => exact h.elim

/-! ## The conditions of a request, in the order of Spec 1 -/

/-- The conditions of S1 §76, §77 and §78, each at its place (section, item, rank). Those of §77.5–6 are asked only if the region is available (§77.4), and in the form of the inherited steps O2 and O8 (Part XIV). -/
def demands (st : Shared) : Label → List (Calls.At × Bool)
  | .newArena c p a => let s := st.S.view c
    [((76, 1, 1), s.Usable p), ((76, 1, 2), HasRight s .modify p), ((76, 2, 1), OptP (st.S.A[a]?) (fun y => y.active = true ∧ y.mode = .modify) False), ((76, 2, 2), s.ExercisableAt a .modify),
     ((76, 3, 1), OptP (st.S.A[a]?) (fun y => y.holder.isPlace = true) False), ((76, 3, 2), (∀ l ∈ st.S.flat.afp a, l ∈ footprint st.S.P p) ∧ ∀ l ∈ footprint st.S.P p, l ∈ st.S.flat.afp a),
     ((76, 4, 1), Arena.Guard56 [Arena.liveInternals st.S.flat st.L.ar, liveGuardeds st.S st.L.reg] a), ((76, 5, 1), OptP (st.S.A[a]?) (fun y => Arena.LeavesInit st.S.flat y.holder) True),
     ((76, 6, 1), NewArenaPreC st.S st.L.reg st.L.ar c p a)]
  | .issue c i rg d => let s := st.S.view c
    match st.L.ar[i]? with
    | none => [((77, 1, 1), false)]
    | some E => [((77, 1, 2), s.Active E.internal), ((77, 1, 3), Arena.MetaRight s E), ((77, 2, 1), ∀ l ∈ rg, l ∈ footprint s.P E.storage), ((77, 2, 2), s.Usable d), ((77, 2, 3), isLeaf s.P d),
        ((77, 2, 4), ∀ j ∈ List.range s.A.length, OptP (s.A[j]?) (fun z => z.active = true → z.holder ≠ .place d) True), ((77, 2, 5), HasRight s .modify d), ((77, 2, 6), d ∉ rg),
        ((77, 2, 7), Suits st (.issue c i rg d)), ((77, 5, 1), Arena.Avail E rg → SplitPre Θk.ks.toK s E.internal [rg]), ((77, 6, 1), Arena.Avail E rg → StorePreC (issueMid st.S c E rg) c st.S.A.length d)]
  | .reset c i => let s := st.S.view c
    match st.L.ar[i]? with
    | none => [((78, 1, 1), false)]
    | some E => [((78, 1, 2), s.Active E.internal), ((78, 1, 3), Arena.MetaRight s E),
        ((78, 2, 1), ∀ j ∈ List.range s.A.length, E.internal ∈ s.ancs j → s.Active j → ∀ l ∈ s.afp j, l ∉ footprint s.P E.storage), ((78, 3, 1), Arena.ResetNoDeps s E)]
  | _ => [((0, 0, 0), false)]

/-- **Each of them is necessary**: a legal request, whether it succeeds or fails, satisfies the whole list. -/
theorem legal_demands {c : Nat} {x : AX} {args : List LVal} {st : Shared} {lbl : Label} (hd : denotes c x args st.S = some lbl) (h : arenas.Legal c x args st) : ∀ t ∈ demands st lbl, t.2 = true := by
  obtain ⟨lbl', hd', ht, h⟩ := h
  rw [hd] at hd'; cases hd'
  rcases denotes_mine hd with ⟨p, a, rfl⟩ | ⟨i, rg, d, rfl⟩ | ⟨i, rfl⟩
  · rcases h with h | ⟨r, h, -⟩
    · cases h
    · have hp := (newArenaStepC_ok h).2.1
      simp only [demands, List.forall_mem_cons, decide_eq_true_eq]
      exact ⟨hp.storageUsable, hp.storageRight, hp.internalAuth, hp.exercisable, hp.heldByPlace, ⟨hp.fpSub, hp.fpSup⟩, hp.guard, hp.valueInit, hp, nofun⟩
  · have key : ∃ E, st.L.ar[i]? = some E ∧ Arena.IssueStatic (st.S.view c) E rg d ∧ (Arena.Avail E rg → SplitPre Θk.ks.toK (st.S.view c) E.internal [rg]) ∧ (Arena.Avail E rg → StorePreC (issueMid st.S c E rg) c st.S.A.length d) := by
      rcases h with h | ⟨r, h, -⟩
      · cases h with
        | fail hE hs hn => exact ⟨_, hE, hs, fun h => (hn h).elim, fun h => (hn h).elim⟩
      · obtain ⟨E, s₁, hE, hs, -, h₁, h₂, -⟩ := issueStepC_ok h
        obtain ⟨o, h₁, ho⟩ := h₁
        cases h₁ with
        | reject => cases ho
        | ok hp => cases ho; exact ⟨E, hE, hs, fun _ => hp, fun _ => (Guarded.ok_iff.1 h₂).1⟩
    obtain ⟨E, hE, hs, h₁, h₂⟩ := key
    simp only [demands, hE, List.forall_mem_cons, decide_eq_true_eq]
    exact ⟨hs.live, hs.metaRight, hs.regionIn, hs.dstUsable, hs.dstLeaf, hs.dstFree, hs.dstRight, hs.dstNotIn, ht, h₁, h₂, nofun⟩
  · rcases h with ⟨o, h, ho⟩ | ⟨r, h, -⟩
    · cases h <;> cases ho
    · obtain ⟨E, s₁, hE, h₁, -, hn, -⟩ := resetStepC_ok (k := Θk.ks.toK) h
      obtain ⟨o, h₁, ho⟩ := h₁
      have ht : OptP (st.L.ar[i]?) (fun E => Arena.MetaRight (st.S.view c) E) False := ht
      rw [hE] at ht
      cases h₁ with
      | reject => cases ho
      | ok hp =>
        simp only [demands, hE, List.forall_mem_cons, decide_eq_true_eq]
        exact ⟨hp.active, ht, Arena.noCover_of_derive (s := st.S.view c) hp, hn, nofun⟩

end Ern.Corpus.ControlFlow.Arenas
