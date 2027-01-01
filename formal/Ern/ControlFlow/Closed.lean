import Ern.ConcurrencyModel.RefinementAuthority
import Ern.ControlFlow.Domains
import Ern.ControlFlow.Structured

/-!
# The state of a closed scope, and the frame of a control (B2.8.3, B2.9.1)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B2.8.3, B2.9.1 and B8.1:

* `Landing` is the first effective landing of a closing: the resumption of the control at the target, read on
  the control alone. `landing_or_path`: every prefix after a departure either has none, or has a first one;
* `ClosedAt` is the projection of `ScopeClosed` on the represented fragment, six named components on one
  state, for all the activations that the closing has left or has entered to run the actions
  (`StorageEnded`, `NoInvalidSurvivor`, `ObligationsChecked`, `ActionsResolved`, `NamesRemoved` with the
  retired identities, `PayloadDelivered`). `closed_at_landing` establishes them together at the landing, from
  the entry invariants of the inherited state only. It is a postcondition: nothing filters an execution
  by it, and an illegal O13 keeps the control before the landing (`Exit.pending_trail`);
* what these components do not say is registered in `Obligations`: the discharge or transfer of the typed
  duties, the rights and supports of the result, the captures, the guarantees of the other contexts and
  the temporal order;
* `FrameCoherent` is the part of `ControlFrameCoherence` owed by the scopes: the invocation of a control, its
  nested activations, its due units (`frame_coherent`). `unit_stable`: the root of an internal unit and
  its owner stay alive along the prefixes whose transitions spare them. `labels_spare`, `free_spares` and
  `endV_spares` say which represented operations do.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel

variable {Θ : Contracts} {X : Type}

/-! ## Storage that has ended (S1 §40, §49–§54, §70) -/

/-- The storage of a dead root is not usable (S1 §40, §49): neither its parts nor the storage that it owns,
transitively. -/
theorem freed_unusable {s : S3} (hw : WF3 s) {r p : Nat} (hd : s.dead r = true)
    (h : FreedPlace s.P r p) : ¬ s.Usable p := by
  have part : ∀ {o : Nat}, partOf s.P o r → ¬ s.Usable o := fun ho hu => by
    have := EndFree.dead_false hu
    rw [hw.deadOf ho, hd] at this; cases this
  rcases h with h | h
  · exact part h
  · induction h with
    | direct hpl ho hpart =>
      intro hu
      cases hu with
      | frame h₁ _ h₂ _ => rw [hpl] at h₁; cases h₁; rw [ho] at h₂; cases h₂
      | place h₁ _ h₂ hu => rw [hpl] at h₁; cases h₁; rw [ho] at h₂; cases h₂; exact part hpart hu
    | step hpl ho _ ih =>
      intro hu
      cases hu with
      | frame h₁ _ h₂ _ => rw [hpl] at h₁; cases h₁; rw [ho] at h₂; cases h₂
      | place h₁ _ h₂ hu => rw [hpl] at h₁; cases h₁; rw [ho] at h₂; cases h₂; exact ih hu

/-- No survivor depends on the storage of the root `r` in the state `S` (B2.8.3, `NoInvalidSurvivor`): its
places and the storage that they own are not usable; no active authority covers one of their leaves or is
held in them, the root authority included (S1 §49.7–8, §54). -/
structure Cleared (S : SC) (r : Nat) : Prop where
  places : ∀ p, FreedPlace S.P r p → ¬ S.flat.Usable p
  covers : ∀ (j : Nat) (y : Authority), S.A[j]? = some y → y.active = true →
    ∀ l ∈ y.footprint, ¬ FreedPlace S.P r l
  holders : ∀ (j : Nat) (y : Authority) (p : Nat), S.A[j]? = some y → y.active = true →
    y.holder = .place p → ¬ FreedPlace S.P r p

/-- The inherited invariants give it for every dead root (S1 §49, §54). -/
theorem cleared_of_dead {S : SC} (hk : KInvCA S) {r : Nat} (hd : S.dead r = true) : Cleared S r := by
  have hw := hk.1.1.2
  have hp := fun p => freed_unusable (p := p) hw (show S.flat.dead r = true from hd)
  refine ⟨hp, fun j y hy ha l hl hf => ?_, fun j y p hy ha hh hf => ?_⟩
  · obtain ⟨hlt, hleaf⟩ := hw.footprints j y hy l hl
    exact hk.1.2.1.2.2 j y hy ha l (hp l hf) l (mem_footprint.2 ⟨hlt, hleaf, hlt, .inl rfl⟩) hl
  · have := hw.holders j y hy ha
    rw [hh] at this
    exact hp p hf this

/-- The authority `a` is ended by the O13 of the root `r` in the state `S` of context `c` (S1 §70): it covers
or is held by the released storage, whatever its footprint. -/
def EndedBy (S : SC) (c r a : Nat) : Prop :=
  S.flat.Active a ∧ ¬ (S.set (freeEff (S.view c) r)).flat.Active a

/-! ## The places that a represented operation keeps (S1 §§60–73) -/

/-- The boundary at which a represented request ends values (B2.3.2): O12, O13, O7 and C7. -/
def Demand.boundary? : Demand Θ → Option Boundary
  | .endV p => some (.endV p)
  | .free p _ => some (.free p)
  | .bootExit | .exit | .finish => some .exit
  | _ => none

/-- A represented request without boundary spares every place (S1 §§60–68, §71, §72), an O4 those whose owner is
not a part of its source (S1 §63), and a creation C5 those whose owner is a part of none of its sources. -/
theorem labels_spare {st : Shared} {c : Nat} {d : Demand Θ} {o : Obs} (hd : d.boundary? = none) (q : Nat)
    (ht : ∀ a src a' dst, d = .transfer a src a' dst → ∀ pl, st.S.P[q]? = some pl → ¬ heldIn st.S.P src pl.owner)
    (hv : ∀ ps s vs, d = .launch ps s vs → ∀ v ∈ vs, ∀ pl, st.S.P[q]? = some pl → ¬ heldIn st.S.P v.2.1 pl.owner) :
    ∀ lbl ∈ labels st c d o, Spares st.S.P q lbl := by
  intro lbl hl
  cases d with
  | launch ps s vs =>
    cases List.mem_singleton.1 hl
    have : ∀ v ∈ boards st.S vs, ∀ pl, st.S.P[q]? = some pl → ¬ heldIn st.S.P v.1 pl.owner := fun v h => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h; exact hv ps s vs rfl w hw
    unfold launchLabel
    split
    · trivial
    · rename_i e; rw [e] at this; exact this
  | mutex op =>
    cases op <;> simp only [labels, List.mem_map] at hl <;> obtain ⟨_, -, rfl⟩ := hl <;> trivial
  | finish => cases hd
  | _ =>
    cases o <;> simp only [labels, Demand.boundary?, List.mem_singleton, List.not_mem_nil,
      List.mem_map, reduceCtorEq] at hl hd <;> first
      | exact hl.elim
      | (subst hl; exact ht _ _ _ _ rfl)
      | (subst hl; trivial)
      | (obtain ⟨_, -, rfl⟩ := hl; trivial)

/-- Without O4, and without transfer in a creation, the owner has no part in it (S1 §§60–62, §§64–68, §71, §72; S2 C4). -/
theorem labels_spare_plain {st : Shared} {c : Nat} {d : Demand Θ} {o : Obs} (hd : d.boundary? = none)
    (hn : ∀ a src a' dst, d ≠ .transfer a src a' dst) (hl : ∀ ps s vs, d = .launch ps s vs → vs = []) (q : Nat) : ∀ lbl ∈ labels st c d o, Spares st.S.P q lbl :=
  labels_spare hd q (fun _ _ _ _ e => absurd e (hn _ _ _ _)) fun _ _ _ e v h => by rw [hl _ _ _ e] at h; cases h

/-- A represented request ends the use of a place only at one of its boundaries (B2.3.2; S1 §69, §70, §73). For an
O4, which moves the owned storage, this rests on its preconditions (S1 §63.9), and likewise for a creation (S2 C4, C5). -/
theorem effS_usable {S : SC} {c : Nat} {d : Demand Θ} (o : Obs) (hd : d.boundary? = none) {q : Nat}
    (ht : ∀ a src a' dst, d = .transfer a src a' dst → KInvCA S ∧ TransferPreC Θ.ks.toK S c src dst)
    (hl : ∀ ps s vs, d = .launch ps s vs → KInvCA S ∧ LaunchPre Θ.ks.toK S c ps (s.at S.P.length) (boards S vs))
    (hu : S.flat.Usable q) : (effS S c d o).flat.Usable q := by
  by_cases hx : ∃ a src a' dst, d = .transfer a src a' dst
  · obtain ⟨a, src, a', dst, rfl⟩ := hx
    obtain ⟨hk, hp⟩ := ht _ _ _ _ rfl
    exact ((transfer_facts hk hp).2.2.2.1 q).2 hu
  by_cases hy : ∃ ps s vs, d = .launch ps s vs
  · obtain ⟨ps, s, vs, rfl⟩ := hy
    obtain ⟨hk, hp⟩ := hl _ _ _ rfl
    exact (launch_usable hk hp hu.lt).2 hu
  have hstay : ∀ q < S.P.length, Stays S (effS S c d o) q := by
    intro q hq
    cases d with
    | endV | free | bootExit | exit | finish => cases hd
    | launch ps s vs => exact absurd ⟨_, _, _, rfl⟩ hy
    | mutex op => cases op with
      | acquire => unfold effS; dsimp only; split <;> exact ⟨rfl, rfl⟩
      | unlock => unfold effS prospectiveUnlock releaseEff; dsimp only; split <;> exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    | alloc | bootEnter | enter =>
      exact ⟨(stays_shape (s := S.view c) hq).1, (stays_shape (s := S.view c) (h := .frame 0) (ls := []) hq).2⟩
    | release a => unfold effS releaseEff; dsimp only; split <;> exact ⟨rfl, rfl⟩
    | transfer a src a' dst => exact absurd ⟨_, _, _, _, rfl⟩ hx
    | install x a p => unfold effS storeEffC storeEff; dsimp only; split <;> exact ⟨rfl, rfl⟩
    | cas => cases o with
      | cas _ b => cases b <;> exact ⟨rfl, rfl⟩
      | _ => exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩
  have hfr : ∀ f, f ∈ S.frames → f ∈ (effS S c d o).frames := by
    intro f hf
    cases d with
    | endV | free | bootExit | exit | finish => cases hd
    | launch ps s vs => exact absurd ⟨_, _, _, rfl⟩ hy
    | mutex op => cases op with
      | acquire => unfold effS; dsimp only; split <;> exact hf
      | unlock => unfold effS prospectiveUnlock releaseEff; dsimp only; split <;> exact hf
      | _ => exact hf
    | bootEnter ps ls | enter ps ls =>
      obtain ⟨e, he⟩ := SC.mem_frames.1 hf
      refine SC.mem_frames.2 ⟨e, ?_⟩
      show f ∈ (enterEffC S c ps _).stk e
      unfold SC.stk at he ⊢
      simp only [enterEffC, List.getElem?_modify]
      cases hx : S.C[e]? with
      | none => rw [hx] at he; cases he
      | some x =>
        rw [hx] at he
        by_cases hce : c = e
        · simp only [hce, Option.map_eq_map, Option.map_some, ite_true] at he ⊢
          split at he <;> simp_all
        · simpa [hce] using he
    | release a => unfold effS releaseEff; dsimp only; split <;> exact hf
    | cas => cases o with
      | cas _ b => cases b <;> exact hf
      | _ => exact hf
    | _ => exact hf
  induction hu with
  | @frame q f pl hpl hdq ho hf =>
    have := hstay q (lt_of_getElem? hpl)
    exact .frame (this.place.trans hpl) (this.dead.trans hdq) ho (hfr f hf)
  | @place q r pl hpl hdq ho hr ih =>
    have := hstay q (lt_of_getElem? hpl)
    exact .place (this.place.trans hpl) (this.dead.trans hdq) ho ih

/-! ## The first landing (B2.6.1–2, B2.8.1, step 5) -/

/-- Without O4 nor creation no precondition has a part in it (B2.3.2; S1 §69, §70, §73). -/
theorem effS_usable_plain {S : SC} {c : Nat} {d : Demand Θ} (o : Obs) (hd : d.boundary? = none)
    (hn : ∀ a src a' dst, d ≠ .transfer a src a' dst) (hl : ∀ ps s vs, d ≠ .launch ps s vs) {q : Nat} (hu : S.flat.Usable q) :
    (effS S c d o).flat.Usable q :=
  effS_usable o hd (fun _ _ _ _ e => absurd e (hn _ _ _ _)) (fun _ _ _ e => absurd e (hl _ _ _)) hu

/-- The closing by `w` that a control performs, with the activations `D` that it leaves, the innermost first,
and the continuations `K` that it keeps (B2.8.1, `ExitPath`): a transfer, or the normal end of one
activation. -/
inductive Leaving (q : Ctl Θ X) : Option Way → List Nat → List (Kont Θ X) → Prop where
  | way {w : Way} {J K : List (Kont Θ X)} : q.cur = .leave w → q.kont = J ++ K → Suffix (some w) J K →
      Leaving q (some w) (ids J) K
  | fin {A : Activation Θ X} {t : List (Todo Θ X)} : q.cur = .close none A t → Leaving q none [A.id] q.kont

/-- The control has resumed at the target of the closing (B2.6.1, B2.8.1, step 5): the continuation of the
matching block, or the one that encloses the ended activation. -/
def Resumed (w : Option Way) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  q.cur = .run .skip ∧ match w with
    | none => q.kont = K
    | some w => ∃ x, K = .block w.target x :: q.kont

/-- The first effective landing of a closing of context `c`, from the configuration `σ` in which its control
`q` leaves `D` by `w` (B2.8.1, step 5; B8.1): the control has resumed in `σ₁`, and in none of the
configurations before. Nothing else is said of `σ₁`. -/
structure Landing (P : Program Θ X) (E : Ext Θ X) (m : Mach) (c : Nat) (σ : Config (Ctl Θ X)) (w : Option Way)
    (K : List (Kont Θ X)) (h : List (Config (Ctl Θ X) × Act Θ X)) (σ₁ : Config (Ctl Θ X)) (q₁ : Ctl Θ X) :
    Prop where
  run : Run (Step P E m) (.running σ) h (.running σ₁)
  control : σ₁.Q c = some q₁
  resumed : Resumed w K q₁
  first : ∀ p ∈ h, ∀ q', p.1.Q c = some q' → ¬ Resumed w K q'

/-- A control on an exit path has not resumed (B5.6.3). -/
theorem OnPath.not_resumed {n₀ : Nat} {w : Option Way} {v : Option LVal} {K : List (Kont Θ X)}
    {D : List Nat} {q : Ctl Θ X} (h : OnPath n₀ w v K D q) : ¬ Resumed w K q := by
  rintro ⟨hc, hk⟩
  cases h with
  | leave => cases hc
  | close => cases hc
  | @act ph env pay cur N A a t J n hs _ _ =>
    have : (N ++ .closing w v A a t :: (J ++ K)).length ≤ K.length := by
      cases w with
      | none => simp only at hk; rw [hk]; exact Nat.le_refl _
      | some w => obtain ⟨x, hk⟩ := hk; simp only at hk; rw [congrArg List.length hk]; simp
    simp at this; omega

/-- A landed control has resumed (B2.6.1). -/
theorem Landed.resumed {w : Option Way} {v : Option LVal} {K : List (Kont Θ X)} {q : Ctl Θ X}
    (h : Landed v K q w) : Resumed w K q := by
  cases w with
  | none => obtain ⟨ph, env, n, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | some w => obtain ⟨ph, env, x, R, n, rfl, rfl⟩ := h; exact ⟨rfl, x, rfl⟩

/-- A departure is the beginning of an exit path (B2.8.1). -/
theorem Leaving.onPath {q : Ctl Θ X} {w : Option Way} {D : List Nat} {K : List (Kont Θ X)}
    (h : Leaving q w D K) : OnPath q.next w q.pay K D q ∧ q.live.map (·.1.id) = D ++ ids K := by
  obtain ⟨ph, env, pay, cur, k, n⟩ := q
  cases h with
  | way hc hk hs =>
    simp only at hc hk; subst hc; subst hk
    exact ⟨.leave rfl hs (Nat.le_refl _), by simp [Ctl.live, Cur.live, liveK_append, ids]⟩
  | fin hc =>
    simp only at hc; subst hc
    exact ⟨.close (J := []) rfl (Nat.le_refl _), by simp [Ctl.live, Cur.live, ids]⟩

/-- The landing is the end of the exit path (B2.8.1): the suffix has been removed in order, and the
continuation has received the payload of the departure. -/
theorem Landing.path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₀ h : List (Config (Ctl Θ X) × Act Θ X)} {σ₀ σ σ₁ : Config (Ctl Θ X)} {q₀ q q₁ : Ctl Θ X}
    {w : Option Way} {D : List Nat} {K : List (Kont Θ X)}
    (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀)
    (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q) (hd : Leaving q w D K)
    (hl : Landing P E m c σ w K h σ₁ q₁) :
    Landed q.pay K q₁ w ∧ (removals (trail c h)).filter (· ∈ D) = D ∧
      ∀ e ∈ trail c h, e.OnWay q.next w D := by
  obtain ⟨hp, hlive⟩ := hd.onPath
  have hs : D.Sublist (q.live.map (·.1.id)) := by rw [hlive]; exact List.sublist_append_left _ _
  rcases (path_of hE hr₀ hσ hq₀ h0 hq hl.run hp hs).2 with
    ⟨q', D', hc, hp', -, -⟩ | ⟨h₁, h₂, σ₂, q₂, rfl, -, hr₂, hq₂, hland, -, hrem, hway⟩
  · obtain rfl := hc q₁ hl.control
    exact absurd hl.resumed hp'.not_resumed
  · cases hr₂ with
    | nil =>
      have := hl.control
      rw [hq₂] at this; cases this
      rw [List.append_nil]; exact ⟨hland, hrem, hway⟩
    | @cons _ a s' _ h₃ hs' _ =>
      exact absurd hland.resumed (hl.first (σ₂, a) (by simp) q₂ hq₂)

private theorem move_next {q q' : Ctl Θ X} {e : Option (Ev Θ X)} (h : Move Θ X q e q') : q.next ≤ q'.next := by
  cases h <;> first | exact Nat.le_refl _ | exact Nat.le_succ _

private theorem moves_next {q q' : Ctl Θ X} {es : List (Ev Θ X)} (h : Moves Θ X q es q') :
    q.next ≤ q'.next := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hm ih => exact Nat.le_trans ih (move_next hm)

/-- On every prefix after the departure of a closing, either no configuration of the prefix has landed, or the
prefix has a first landing (B2.8.1). -/
theorem landing_or_path {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h₀ h : List (Config (Ctl Θ X) × Act Θ X)} {σ₀ σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q₀ q : Ctl Θ X} {w : Option Way} {D : List Nat} {K : List (Kont Θ X)}
    (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀)
    (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q) (hd : Leaving q w D K)
    (hr : Run (Step P E m) (.running σ) h s) :
    (∀ q₁, ctlAt c s = some q₁ → ¬ Resumed w K q₁) ∨
      ∃ h₁ h₂ σ₁ q₁, h = h₁ ++ h₂ ∧ Landing P E m c σ w K h₁ σ₁ q₁ ∧ Run (Step P E m) (.running σ₁) h₂ s := by
  obtain ⟨hp, hlive⟩ := hd.onPath
  have hs : D.Sublist (q.live.map (·.1.id)) := by rw [hlive]; exact List.sublist_append_left _ _
  rcases (path_of hE hr₀ hσ hq₀ h0 hq hr hp hs).2 with
    ⟨q', D', hc, hp', -, -⟩ | ⟨h₁, h₂, σ₁, q₁, rfl, hr₁, hr₂, hq₁, hland, hpath, -, -⟩
  · exact .inl fun q₁ hq₁ => by rw [hc q₁ hq₁]; exact hp'.not_resumed
  · refine .inr ⟨h₁, h₂, σ₁, q₁, rfl, ⟨hr₁, hq₁, hland.resumed, fun p hp q' hq' => ?_⟩, hr₂⟩
    obtain ⟨q'', D', hq'', hp''⟩ := hpath p hp
    rw [hq''] at hq'; cases hq'; exact hp''.not_resumed

/-! ## The six components of the closing (B2.8.3, B8.1) -/

/-- The activations of a closing: those that it leaves, and those that it has entered itself to run the
actions (B2.8.1, B5.6.2). -/
def Exited (D : List Nat) (n n' i : Nat) : Prop := i ∈ D ∨ n ≤ i ∧ i < n'

/-- `StorageEnded` on the fragment (B2.8.3): every unit created for the activation `i` has had its own legal
successful O13, and every place of the unit and of the storage that it owned then is dead in `S`. No other
O13 has been performed for `i`. -/
def StorageEnded (c i : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) (S : SC) : Prop :=
  freed i (trail c h) = created i (trail c h) ∧
    ∀ u ∈ created i (trail c h), ∃ ha σa o ls hb,
      h = ha ++ (σa, .op c (.core (.free u.root u.auth)) o ls none) :: hb ∧
        Legal c (.free u.root u.auth : Demand Θ) σa.st ∧
        ∀ p, FreedPlace σa.st.S.P u.root p → S.dead p = true

/-- `NoInvalidSurvivor` on the fragment (B2.8.3; S1 §70), for the units of the activation `i`: nothing in `S`
depends on their storage (`Cleared`); their root authority is not active; no authority ended by their O13 is
active, is in the origin chain of an active one, whatever its footprint, or anchors a usable place; no
leaf that this O13 ended is pinned. -/
def NoInvalidSurvivor (c i : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) (S : SC) : Prop :=
  ∀ u ∈ created i (trail c h), Cleared S u.root ∧ ¬ S.flat.Active u.auth ∧
    ∀ ha σa o ls hb, h = ha ++ (σa, .op c (.core (.free u.root u.auth)) o ls none) :: hb →
      (∀ a, EndedBy σa.st.S c u.root a → ¬ S.flat.Active a ∧ (∀ j, S.flat.Active j → a ∉ S.flat.ancs j) ∧
        ∀ p, S.flat.Usable p → a ∉ S.D p) ∧
      ∀ l, FreedLeaf (σa.st.S.view c) u.root l → S.flat.pin l = false

/-- `TerminationObligationsSatisfied` on the fragment (B2.3.2, B2.8.3): the check of `EndAdmissible` has held
at the point of every value or typed part that a represented operation of the history ends, at the boundary
of this operation. It is the check of the parameter; the discharge or the transfer of the typed duties
is not derived from it. -/
def ObligationsChecked (h : List (Config (Ctl Θ X) × Act Θ X)) : Prop :=
  ∀ σa c d o ls n, (σa, .op c (.core d) o ls n) ∈ h → ∀ q, Ended σa.st.S c d q →
    ∃ k, d.boundary? = some k ∧ Θ.EndAdmissible ⟨c, σa.st⟩ (partAt σa.st q) k

/-- `DeferredActionsResolved` on the fragment (B2.7.2, B2.8.3; B5.6.1–2), for the activation `i`: it has been
closed by one way, and the actions that this way selects are those that have started, and are complete, each
one once and in reverse order of registration; the body of another one has never started. -/
def ActionsResolved (c i : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) (w : Option Way) : Prop :=
  closings i (trail c h) = [w] ∧
    started i (trail c h) = chosen w (enrolled i (trail c h)) ∧
    finished i (trail c h) = chosen w (enrolled i (trail c h)) ∧
    (sitesOf (enrolled i (trail c h))).Nodup ∧
    ∀ a ∈ enrolled i (trail c h), a.decl.selected (reasonOf w) = false → a ∉ started i (trail c h)

/-- The name `x` is bound again by a transition of context `c` in the history `h` (B2.2.2). -/
def Rebinds (P : Program Θ X) (E : Ext Θ X) (m : Mach) (c x : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) :
    Prop :=
  ∃ p ∈ h, ∃ s q q', Step P E m p.1 p.2 s ∧ p.1.Q c = some q ∧ ctlAt c s = some q' ∧
    q.env x = none ∧ q'.env x ≠ none

/-- The removal of the activation `i` in the history `h` (B2.8.1, step 5): it unbinds the names of this
activation, those that it has introduced and those that it declares, and no other one. In the environment
`env` at the end of `h`, each of them is unbound, or a later step has bound it again. -/
def NamesRemoved (P : Program Θ X) (E : Ext Θ X) (m : Mach) (c i : Nat)
    (h : List (Config (Ctl Θ X) × Act Θ X)) (env : Env) : Prop :=
  ∃ ha σa a s hb q w A, h = ha ++ (σa, a) :: hb ∧ σa.Q c = some q ∧ q.cur = .close w A [] ∧ A.id = i ∧
    A.unit = none ∧ Step P E m σa a s ∧
    (∃ q', ctlAt c s = some q' ∧ q'.env = unbind q.env (A.binds ++ A.decl.names)) ∧
    ∀ x ∈ A.binds ++ A.decl.names, env x = none ∨ Rebinds P E m c x hb

/-- `ContinuationReady` on the fragment (B2.6.2, B2.8.3): the control is at the resolved continuation, which
has received the payload prepared by the departure, bound to the result name of the target if it has one. The
rights, supports and roles of this result are not claimed. -/
def PayloadDelivered (v : Option LVal) (w : Option Way) (K : List (Kont Θ X)) (q : Ctl Θ X) : Prop :=
  Resumed w K q ∧ match w with
    | none => q.pay = v
    | some w => ∀ x n u, K = .block w.target x :: q.kont → x = some n → v = some u → q.env n = some u

/-- The projection of `ScopeClosed` on the represented fragment (B2.8.3, B8.1), at the configuration `σ₁`, for
the closing by `w` that leaves `D`: `h₀` is the history before the departure of the control `q`, `h` the one
from the departure. The six components are stated on the same state, after the effective interferences.
The remainder of each one is registered in `Obligations`. -/
structure ClosedAt (P : Program Θ X) (E : Ext Θ X) (m : Mach) (c : Nat) (q q₁ : Ctl Θ X) (w : Option Way)
    (D : List Nat) (K : List (Kont Θ X)) (h₀ h : List (Config (Ctl Θ X) × Act Θ X)) (σ₁ : Config (Ctl Θ X)) :
    Prop where
  storage : ∀ i, Exited D q.next q₁.next i → StorageEnded c i (h₀ ++ h) σ₁.st.S
  invariant : KInvCA σ₁.st.S
  survivors : ∀ i, Exited D q.next q₁.next i → NoInvalidSurvivor c i (h₀ ++ h) σ₁.st.S
  obligations : ObligationsChecked (h₀ ++ h)
  actions : ∀ i, Exited D q.next q₁.next i → ∃ w', ActionsResolved c i (h₀ ++ h) w' ∧ (i ∈ D → w' = w)
  kept : q₁.live = liveK K
  names : ∀ i, Exited D q.next q₁.next i → NamesRemoved P E m c i h q₁.env
  fresh : ∀ i, Exited D q.next q₁.next i → i ∉ ids K ∧
    ∀ h' s, Run (Step P E m) (.running σ₁) h' s → ∀ e ∈ trail c h', e.id ≠ i
  continuation : PayloadDelivered q.pay w K q₁

/-- An event of a history is performed by one of its transitions. -/
theorem trail_split {c : Nat} {e : Ev Θ X} : ∀ {h : List (Config (Ctl Θ X) × Act Θ X)}, e ∈ trail c h →
    ∃ ha σa a hb q, h = ha ++ (σa, a) :: hb ∧ a.ctx = c ∧ σa.Q c = some q ∧ eventOf q σa.st.S a = some e
  | [], he => by cases he
  | (σa, a) :: h, he => by
    rcases List.mem_append.1 (show e ∈ eventAt c (σa, a) ++ trail c h from he) with he | he
    · unfold eventAt at he
      split at he
      · rename_i hc
        rw [Option.mem_toList] at he
        obtain ⟨q, hq, he⟩ := Option.bind_eq_some_iff.1 he
        exact ⟨[], σa, a, h, q, rfl, hc, hq, he⟩
      · cases he
    · obtain ⟨ha, σb, b, hb, q, rfl, h₁, h₂, h₃⟩ := trail_split he
      exact ⟨(σa, a) :: ha, σb, b, hb, q, rfl, h₁, h₂, h₃⟩

/-- The transition of a run at a point of its history. -/
theorem Run.at {κ α : Type} {St : Config κ → α → RunState κ → Prop} {s s' : RunState κ}
    {ha hb : List (Config κ × α)} {σ : Config κ} {a : α} (hr : Run St s (ha ++ (σ, a) :: hb) s') :
    ∃ s₁, Run St s ha (.running σ) ∧ St σ a s₁ ∧ Run St s₁ hb s' := by
  obtain ⟨s₂, h₁, h₂⟩ := hr.split
  cases h₂ with
  | cons hs hr' => exact ⟨_, h₁, hs, hr'⟩

/-- The units created and freed for an activation, read on the events (B2.1.5). -/
theorem created_mem {i : Nat} {u : UnitRef} {es : List (Ev Θ X)} :
    (u ∈ created i es ↔ .create i u ∈ es) ∧ (u ∈ freed i es ↔ .free i u ∈ es) := by
  constructor <;> constructor
  · intro h
    obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 h
    obtain ⟨hm, hid⟩ := List.mem_filter.1 he
    cases e <;> cases he'
    rwa [show i = _ from (of_decide_eq_true hid).symm]
  · intro h; exact List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨h, by simp [Ev.id]⟩, rfl⟩
  · intro h
    obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 h
    obtain ⟨hm, hid⟩ := List.mem_filter.1 he
    cases e <;> cases he'
    rwa [show i = _ from (of_decide_eq_true hid).symm]
  · intro h; exact List.mem_filterMap.2 ⟨_, List.mem_filter.2 ⟨h, by simp [Ev.id]⟩, rfl⟩

/-- A property of the inherited state that every inherited run keeps holds at the end of every prefix where
it held at the beginning (S1 §58; S2 C44). -/
theorem run_keeps {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {Φ : SC → Prop}
    (hΦ : ∀ {st st' : SC × SyncReg × ArenaReg} {ls : List Label}, LRun Θ.ks Θ.L st ls st' → Φ st.1 → Φ st'.1)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) s h s') (hs : Φ (stateAt s)) : Φ (stateAt s') := by
  induction hr with
  | nil => exact hs
  | @cons σ a s₁ s₂ h hst _ ih =>
    refine ih ?_
    cases s₁ with
    | running σ₁ => exact hΦ (step_trace hE hst).restricted.run hs
    | stopped σ₁ => cases hst <;> exact hs

/-- The inherited invariant holds on every prefix (S2 C44). -/
theorem run_kInvCA {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) s h s') (hk : KInvCA (stateAt s)) : KInvCA (stateAt s') :=
  run_keeps hE (Φ := KInvCA) (fun hl => lrun_kInvCA hdd hl) hr hk

private theorem lrun_unpinned (hdd : DDSound Θ.ks.toK) {l : Nat} {st st' : SC × SyncReg × ArenaReg}
    {ls : List Label} (h : LRun Θ.ks Θ.L st ls st')
    (hs : KInvCA st.1 ∧ l < st.1.P.length ∧ st.1.dead l = true ∧ st.1.flat.pin l = false) :
    KInvCA st'.1 ∧ l < st'.1.P.length ∧ st'.1.dead l = true ∧ st'.1.flat.pin l = false := by
  induction h with
  | nil => exact hs
  | cons hst _ ih =>
    obtain ⟨hk, hl, hd, hp⟩ := hs
    have g := lstep_grow hst
    exact ih ⟨lstep_kInvCA hdd hst hk, Nat.lt_of_lt_of_le hl g.len, g.dead l hl hd,
      lstep_unpinned hdd hk hst hl hd hp⟩

/-- The leaves that an O13 releases (S1 §70.3–4) belong to the unit or to the storage that it owns. -/
theorem freedLeaf_place {s : S3} {r l : Nat} (h : FreedLeaf s r l) : FreedPlace s.P r l := by
  rcases h with h | ⟨-, hu, hn⟩
  · exact .inl (mem_footprint.1 h).2.2
  · refine Decidable.byContradiction fun hnf => hn ?_
    have alive : ∀ {q : Nat}, ¬ FreedPlace s.P r q → s.dead q = false → (freeS s r).dead q = false := by
      intro q hq hd; simp [freeS, hq, hd]
    clear hn
    induction hu with
    | frame hpl hd ho hf => exact .frame hpl (alive hnf hd) ho hf
    | place hpl hd ho _ ih =>
      exact .place hpl (alive hnf hd) ho (ih fun hq => hnf (.inr (hq.elim (.direct hpl ho) (.step hpl ho))))

private theorem keep_len {s s' : S3} (h : Arena.AKeep s s') : s.A.length ≤ s'.A.length := by
  refine Decidable.byContradiction fun hn => ?_
  obtain ⟨y', hy', -⟩ := h s'.A.length _ (List.getElem?_eq_getElem (Nat.lt_of_not_le hn))
  exact absurd (lt_of_getElem? hy') (Nat.lt_irrefl _)

private theorem lrun_len {ks : KShared} {L : MutexLayout} {st st' : SC × SyncReg × ArenaReg} {ls : List Label}
    (h : LRun ks L st ls st') : st.1.A.length ≤ st'.1.A.length := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons hs _ ih => exact Nat.le_trans (keep_len (ArenaAux.lstep_keep hs).1) ih

/-- What an O13 ends stays ended (S1 §57, §70), whatever follows: the authorities that it has made inactive
are active in no later state, and the leaves that it has released are pinned in none. -/
theorem free_ended {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    (hdd : DDSound Θ.ks.toK) {c r b : Nat} {o : Obs} {ls : List Label} {x : Option Nat}
    {ha hb : List (Config (Ctl Θ X) × Act Θ X)} {σ σa : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) (.running σ) (ha ++ (σa, .op c (.core (.free r b)) o ls x) :: hb) s)
    (hk : KInvCA σ.st.S) :
    (∀ a, EndedBy σa.st.S c r a → ¬ (stateAt s).flat.Active a) ∧
      ∀ l, FreedLeaf (σa.st.S.view c) r l → (stateAt s).flat.pin l = false := by
  obtain ⟨s₁, h₁, hs, h₂⟩ := hr.at
  have hka : KInvCA σa.st.S := run_kInvCA hE hdd h₁ hk
  have hk₁ : KInvCA (stateAt s₁) := run_kInvCA hE hdd (.cons hs (.nil _)) hka
  cases hs with
  | @op c q₀ r' o' out hq' hr' ho hout =>
    obtain ⟨res, hsucc, -, -, hf, -⟩ := hout
    obtain ⟨hpre, -, -, hS⟩ := kout_ok hsucc.1 hsucc.2.2.1
    have hS : out.st.S = σa.st.S.set (freeEff (σa.st.S.view c) r) := hS
    constructor
    · intro a ⟨⟨y, hy, hya⟩, hn⟩
      have hlen : a < (σa.st.S.set (freeEff (σa.st.S.view c) r)).A.length := by
        have := lt_of_getElem? hy
        simp only [SC.set, freeEff, cleanup, freeS, List.length_map]; exact this
      refine (run_keeps hE (Φ := fun S => a < S.A.length ∧ ¬ S.flat.Active a) ?_ h₂ ?_).2
      · intro st st' ls hl hΦ
        exact ⟨Nat.lt_of_lt_of_le hΦ.1 (lrun_len hl), lrun_inactive hl hΦ.1 hΦ.2⟩
      · show a < out.st.S.A.length ∧ ¬ out.st.S.flat.Active a
        rw [hS]; exact ⟨hlen, hn⟩
    · intro l hl
      have hlt := EndFree.freedLeaf_lt hl
      have hpin := (hpre.notPinned l (List.mem_range.2 hlt) hl).1
      have hdead := (free_unit_dead (Guarded.ok_iff.2 ⟨hpre, rfl⟩) (freedLeaf_place hl)).1
      refine (run_keeps hE (Φ := fun S => KInvCA S ∧ l < S.P.length ∧ S.dead l = true ∧ S.flat.pin l = false)
        (fun hl => lrun_unpinned hdd hl) h₂ ⟨hk₁, ?_⟩).2.2.2
      show l < out.st.S.P.length ∧ out.st.S.dead l = true ∧ out.st.S.flat.pin l = false
      rw [hS]
      exact ⟨by simpa [SC.set, freeEff, cleanup, freeS] using hlt, hdead, hpin⟩

/-- The state after the O14 of a unit is the effect of this O14 (S1 §71), whose preconditions held. -/
theorem create_state {P : Program Θ X} {E : Ext Θ X} {m : Mach} {σ : Config (Ctl Θ X)} {a : Act Θ X}
    {s : RunState (Ctl Θ X)} {q : Ctl Θ X} {i : Nat} {u : UnitRef} (hs : Step P E m σ a s)
    (hq : σ.Q a.ctx = some q) (hb : q.phase.Begun) (he : eventOf q σ.st.S a = some (.create i u)) :
    ∃ pr ls, AllocStatic Θ.ks.toK (σ.st.S.view a.ctx) pr u.owner ls ∧ u.root = σ.st.S.P.length ∧
      u.auth = σ.st.S.A.length ∧ stateAt s = σ.st.S.set (allocEff (σ.st.S.view a.ctx) u.owner ls) := by
  obtain ⟨A, p, d, pr, o, ls, -, -, -, hact, hleg, -, hr, ha, -, -⟩ := create_step hs hq hb he
  refine ⟨pr, d.shape.at σ.st.S.P.length, hleg.1, hr, ha, ?_⟩
  cases hs with
  | op _ _ _ hout =>
    simp only [Act.op.injEq] at hact
    obtain ⟨-, rfl, -⟩ := hact
    obtain ⟨res, hsucc, -⟩ := hout
    exact (kout_ok hsucc.1 hsucc.2.2.1).2.2.2
  | _ => cases hact

/-- The root authority that the O14 of a unit has created still covers exactly the leaves of this unit, in
every later state, active or not (S1 §42, §71). -/
theorem root_auth_kept {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    {σ : Config (Ctl Θ X)} {a : Act Θ X} {s s' : RunState (Ctl Θ X)} {q : Ctl Θ X} {i : Nat} {u : UnitRef}
    {h : List (Config (Ctl Θ X) × Act Θ X)} (hs : Step P E m σ a s) (hq : σ.Q a.ctx = some q)
    (hb : q.phase.Begun) (he : eventOf q σ.st.S a = some (.create i u)) (hr : Run (Step P E m) s h s') :
    u.root < (stateAt s').P.length ∧ ∃ y, (stateAt s').A[u.auth]? = some y ∧
      ∀ l, l ∈ y.footprint ↔ l ∈ footprint (stateAt s').P u.root := by
  refine run_keeps hE (Φ := fun S => u.root < S.P.length ∧ ∃ y, S.A[u.auth]? = some y ∧
    ∀ l, l ∈ y.footprint ↔ l ∈ footprint S.P u.root) (fun {st st' ls} hl => ?_) hr ?_
  · induction hl with
    | nil => exact id
    | cons h₁ _ ih =>
      rintro ⟨hlt, y, hy, hf⟩
      obtain ⟨y', hy', -, hfy, -⟩ := (ArenaAux.lstep_keep h₁).1 _ y hy
      exact ih ⟨Nat.lt_of_lt_of_le hlt (lstep_grow h₁).len, y', hy', fun l => by
        rw [hfy, hf l]; exact ((ArenaAux.lstep_keep h₁).2 _ hlt l).symm⟩
  · obtain ⟨pr, ls, hst, hr, ha, hS⟩ := create_state hs hq hb he
    rw [hS, hr, ha]
    refine ⟨?_, ⟨.modify, none, footprint (allocP (σ.st.S.view a.ctx) u.owner ls) σ.st.S.P.length,
      .place u.owner, true⟩, ?_, fun l => Iff.rfl⟩
    · show σ.st.S.P.length < (allocP (σ.st.S.view a.ctx) u.owner ls).length
      rw [Alloc.allocP_len]; exact Nat.lt_add_of_pos_right (List.length_pos_iff.2 hst.nonempty)
    · show (allocEff (σ.st.S.view a.ctx) u.owner ls).A[σ.st.S.A.length]? = _
      rw [Alloc.allocEff_A hst]; exact List.getElem?_concat_length

/-- `StorageEnded` for a removed activation (B2.8.3). -/
theorem storage_ended {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) {i : Nat} (hi : .retire i ∈ trail c h) :
    StorageEnded c i h (stateAt s) := by
  have he := (run_units hE hr hσ hq h0 i).2.2.1 hi
  refine ⟨he.symm, fun u hu => ?_⟩
  rw [he] at hu
  obtain ⟨ha, σa, a, hb, qa, rfl, hc, hqa, hev⟩ := trail_split (created_mem.2.1 hu)
  obtain ⟨s₁, h₁, hs, h₂⟩ := hr.at
  obtain ⟨-, hbeg, -⟩ := reached hE h₁ hσ hq h0 (show ctlAt c (.running σa) = some qa from hqa)
  subst hc
  obtain ⟨_, _, o, ls, -, -, -, hact, hleg, hdead⟩ := (free_step hs hqa hbeg).1 i u hev
  refine ⟨ha, σa, o, ls, hb, by rw [← hact], hleg, fun p hp => ?_⟩
  have g₁ : GrowS σa.st.S (stateAt s₁) := run_grow hE (.cons hs (.nil _))
  have hlt : p < σa.st.S.P.length := by
    rcases hp with hp | hp
    · exact hp.1
    · exact hp.lt
  exact (run_grow hE h₂).dead p (Nat.lt_of_lt_of_le hlt g₁.len) (hdead p hp)

/-- After a point where the name `x` is unbound in the control of `c`, either it is unbound at the end, or a
step of `c` has bound it again (B2.2.2, B2.8.1). -/
theorem unbound_or_rebinds {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c x : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} {q q₁ : Ctl Θ X}
    (hr : Run (Step P E m) s h s') (hσ : ∀ σ, s = .running σ → ControlLive σ) (hq : ctlAt c s = some q)
    (hb : q.phase.Begun) (hx : q.env x = none) (hq₁ : ctlAt c s' = some q₁) :
    q₁.env x = none ∨ Rebinds P E m c x h := by
  suffices ∀ {s s' : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)},
      Run (Step P E m) s h s' →
      (∀ σ, s = .running σ → ControlLive σ ∧ lifeOf σ.st.S c ≠ none) →
      (∀ q, ctlAt c s = some q → q.phase.Begun ∧ q.env x = none) → ∀ q₁, ctlAt c s' = some q₁ →
      q₁.env x = none ∨ Rebinds P E m c x h by
    refine this hr (fun σ hs => ?_) (fun q' h' => ?_) q₁ hq₁
    · subst hs
      exact ⟨hσ σ rfl, by rw [live_iff_life.1 ((hσ σ rfl c).1 (by rw [show σ.Q c = some q from hq]; simp))]; simp⟩
    · rw [hq] at h'; cases h'; exact ⟨hb, hx⟩
  intro s s' h hr
  induction hr with
  | nil => intro _ hc q₁ hq₁; exact .inl (hc q₁ hq₁).2
  | @cons σ a s₁ s₂ h hs hr' ih =>
    intro hl hc q₁ hq₁
    obtain ⟨hσ, hreg⟩ := hl σ rfl
    have go : (∀ q, ctlAt c s₁ = some q → q.phase.Begun ∧ q.env x = none) →
        q₁.env x = none ∨ Rebinds P E m c x ((σ, a) :: h) := fun hc' => by
      rcases ih (fun σ₁ hs₁ => by
          subst hs₁; exact ⟨controlLive_step hE hσ hs, step_registered hE hs hreg⟩) hc' q₁ hq₁ with h' | h'
      · exact .inl h'
      · obtain ⟨p, hp, hrest⟩ := h'; exact .inr ⟨p, .tail _ hp, hrest⟩
    cases s₁ with
    | stopped σ₁ => cases hs <;> exact go fun q hq => hc q hq
    | running σ₁ =>
      cases hq₀ : σ.Q c with
      | none =>
        refine go fun q hq => ?_
        exfalso
        have hdone : lifeOf σ.st.S c = some .done := by
          cases hl : lifeOf σ.st.S c with
          | none => exact absurd hl hreg
          | some x => cases x with
            | done => rfl
            | live => exact absurd hq₀ ((hσ c).2 (live_iff_life.2 hl))
        have := live_iff_life.1 ((controlLive_step hE hσ hs c).1 (by
          rw [show σ₁.Q c = some q from hq]; simp))
        rw [step_dead hE hs hdone] at this; cases this
      | some q =>
        obtain ⟨hb, hx⟩ := hc q hq₀
        rcases step_move hE hσ hs hq₀ hb with ⟨-, hk⟩ | ⟨-, q₂, hmv, hk⟩
        · exact go fun q' hq' => by
            rw [show σ₁.Q c = some q' from hq'] at hk; cases hk; exact ⟨hb, hx⟩
        · cases hq₂ : σ₁.Q c with
          | none => exact go fun q' hq' => by rw [show σ₁.Q c = some q' from hq'] at hq₂; cases hq₂
          | some q₃ =>
            obtain rfl := hk q₃ hq₂
            by_cases hx' : q₃.env x = none
            · exact go fun q' hq' => by
                rw [show σ₁.Q c = some q' from hq'] at hq₂; cases hq₂; exact ⟨hmv.begun, hx'⟩
            · exact .inr ⟨(σ, a), .head _, .running σ₁, q, q₃, hs, hq₀, hq₂, hx, hx'⟩

/-- `BindingsClosed` for a removed activation (B2.8.1, step 5, B2.8.3). -/
theorem names_removed {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c i : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q q₁ : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (hb : q.phase.Begun) (hi : .retire i ∈ trail c h) (hq₁ : ctlAt c s = some q₁) :
    NamesRemoved P E m c i h q₁.env := by
  obtain ⟨ha, σa, a, hb', qa, rfl, hc, hqa, hev⟩ := trail_split hi
  obtain ⟨s₁, h₁, hs, h₂⟩ := hr.at
  have hσa : ControlLive σa := controlLive_run hE hσ h₁
  have hba : qa.phase.Begun := by
    obtain ⟨q', hm, hc'⟩ := run_moves hE h₁ hσ hq hb
    obtain rfl := hc' qa hqa
    exact hm.begun hb
  subst hc
  cases s₁ with
  | stopped σ₁ => cases hs <;> cases hev
  | running σ₁ =>
    rcases step_move hE hσa hs hqa hba with ⟨h', -⟩ | ⟨-, q₂, hmv, hk⟩
    · exact absurd rfl h'
    · rw [hev] at hmv
      cases hmv with
      | @retire ph env pay w A k n hu hn =>
        have hq₂ := step_control hE hσa hs hqa hu (by simp) (by simp) hk
        refine ⟨ha, σa, a, _, hb', _, w, A, rfl, hqa, rfl, rfl, hn, hs, ⟨_, hq₂, rfl⟩, fun x hx => ?_⟩
        refine unbound_or_rebinds hE h₂ (fun σ' h' => ?_) hq₂ hu.begun ?_ hq₁
        · cases h'; exact controlLive_step hE hσa hs
        · simp [unbind, hx]

/-- `DeferredActionsResolved` for a removed activation (B2.7.2, B5.6.1–2). -/
theorem actions_resolved {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {c i : Nat}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)} {s : RunState (Ctl Θ X)}
    {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hq : σ.Q c = some q) (h0 : q.Starts) (hi : .retire i ∈ trail c h) : ∃ w, ActionsResolved c i h w := by
  rcases run_actions hE hr hσ hq h0 i with ⟨-, -, -, hn⟩ | ⟨w, h₁, h₂, h₃, h₄, h₅⟩
  · exact absurd hi hn
  · have hf := h₅ hi
    have hs : started i (trail c h) = chosen w (enrolled i (trail c h)) := by
      rcases h₄ with h₄ | ⟨a, h₄⟩
      · rw [h₄, hf]
      · have := h₃.length_le
        rw [h₄, hf] at this; simp at this; omega
    refine ⟨w, h₁, hs, hf, sites_once hE hr hσ hq h0 i, fun a _ hsel hst => ?_⟩
    rw [hs] at hst
    have := (List.mem_filter.1 hst).2
    rw [hsel] at this; cases this

/-- Every represented operation of a history has had the check of its boundary (B2.3.2). The premise bears on the
O4 and the creations of the history alone; the inherited invariant gives it. -/
theorem obligations_checked {P : Program Θ X} {E : Ext Θ X} {m : Mach}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) s h s')
    (ht : ∀ σa c a src a' dst o ls n, (σa, .op c (.core (.transfer a src a' dst)) o ls n) ∈ h → KInvCA σa.st.S)
    (hv : ∀ σa c ps s vs o ls n, (σa, .op c (.core (.launch ps s vs)) o ls n) ∈ h → KInvCA σa.st.S) :
    ObligationsChecked h := by
  intro σa c d o ls n hm q he
  obtain ⟨s₁, hs⟩ := hr.step_of hm
  have hleg : Legal c d σa.st := by
    cases hs with
    | op _ _ _ hout =>
      obtain ⟨res, hsucc, -⟩ := hout
      exact ⟨(kout_ok hsucc.1 hsucc.2.2.1).1, hsucc.2.1⟩
  have hlt : q ∈ List.range σa.st.S.P.length := by
    refine List.mem_range.2 ?_
    rcases he with he | he
    · cases d <;> first | exact he.elim | exact he.1
    · exact he.1.lt
  cases hd : d.boundary? with
  | none =>
    exfalso
    rcases he with he | he
    · cases d <;> first | exact he | cases hd
    · refine he.2 (effS_usable .none hd (fun a src a' dst e => ?_) (fun ps s vs e => ?_) he.1)
      · subst e; exact ⟨ht _ _ _ _ _ _ _ _ _ hm, hleg.1⟩
      · subst e; exact ⟨hv _ _ _ _ _ _ _ _ hm, hleg.1⟩
  | some k =>
    refine ⟨k, rfl, ?_⟩
    cases d <;> cases hd <;> exact hleg.2.2 q hlt he

/-- For a history without O4 nor creation the invariant has no part in it (B2.3.2). -/
theorem obligations_checked_plain {P : Program Θ X} {E : Ext Θ X} {m : Mach}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)} (hr : Run (Step P E m) s h s')
    (hn : ∀ σa c a src a' dst o ls n, (σa, .op c (.core (.transfer a src a' dst)) o ls n) ∉ h)
    (hv : ∀ σa c ps s vs o ls n, (σa, .op c (.core (.launch ps s vs)) o ls n) ∉ h) : ObligationsChecked h :=
  obligations_checked hr (fun _ _ _ _ _ _ _ _ _ hm => absurd hm (hn _ _ _ _ _ _ _ _ _)) fun _ _ _ _ _ _ _ _ hm => absurd hm (hv _ _ _ _ _ _ _ _)

/-- B2.8.3, B8.1: at the first landing of a closing, whatever the interleaving, the six components hold on the
landing state. The premises are those of the entry: a well-formed start of the user code, the inherited invariant
of its state, and the premise of the inherited preservation. Neither the legality of a request, nor a
success, nor the coherence of the end is assumed. -/
theorem closed_at_landing {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    (hdd : DDSound Θ.ks.toK) {c : Nat} {h₀ h : List (Config (Ctl Θ X) × Act Θ X)}
    {σ₀ σ σ₁ : Config (Ctl Θ X)} {q₀ q q₁ : Ctl Θ X} {w : Option Way} {D : List Nat} {K : List (Kont Θ X)}
    (hr₀ : Run (Step P E m) (.running σ₀) h₀ (.running σ)) (hσ : ControlLive σ₀) (hk : KInvCA σ₀.st.S)
    (hq₀ : σ₀.Q c = some q₀) (h0 : q₀.Starts) (hq : σ.Q c = some q) (hd : Leaving q w D K)
    (hl : Landing P E m c σ w K h σ₁ q₁) : ClosedAt P E m c q q₁ w D K h₀ h σ₁ := by
  have hrun := hr₀.append hl.run
  have hσ' := controlLive_run hE hσ hr₀
  obtain ⟨hland, hrem, hway⟩ := hl.path hE hr₀ hσ hq₀ h0 hq hd
  obtain ⟨-, hids⟩ := hd.onPath
  obtain ⟨-, hbeg, hL⟩ := reached hE hr₀ hσ hq₀ h0 (show ctlAt c (.running σ) = some q from hq)
  obtain ⟨-, -, hL₁⟩ := reached hE hrun hσ hq₀ h0 (show ctlAt c (.running σ₁) = some q₁ from hl.control)
  have hkept : q₁.live = liveK K := by
    cases w with
    | none => obtain ⟨ph, env, n, rfl⟩ := hland; rfl
    | some w => obtain ⟨ph, env, x, R, n, rfl, rfl⟩ := hland; rfl
  have hnd : (D ++ ids K).Nodup := by
    rw [← hids]; exact hL.sorted.imp fun h => Nat.ne_of_gt h
  have hlt : ∀ i ∈ D ++ ids K, i < q.next := by
    intro i hi; rw [← hids] at hi
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi; exact (hL.bound p hp).2
  have hmono : q.next ≤ q₁.next := by
    obtain ⟨q', hm, hc⟩ := run_moves hE hl.run hσ' hq hbeg
    obtain rfl := hc q₁ hl.control
    exact moves_next hm
  have hnotK : ∀ i, Exited D q.next q₁.next i → i ∉ ids K := by
    rintro i (hi | ⟨hi, -⟩) hK
    · exact (List.nodup_append.1 hnd).2.2 i hi i hK rfl
    · have := hlt i (List.mem_append_right _ hK); omega
  have hret : ∀ i, Exited D q.next q₁.next i → .retire i ∈ trail c h := by
    rintro i (hi | ⟨hi, hi'⟩)
    · have : i ∈ (removals (trail c h)).filter (· ∈ D) := by rw [hrem]; exact hi
      obtain ⟨e, he, he'⟩ := List.mem_filterMap.1 (List.mem_filter.1 this).1
      cases e <;> simp [Ev.retired?] at he'
      subst he'; exact he
    · have hle := hL.le
      have hg := hL₁.gone i (by omega) hi' (by
        rw [hkept]; exact hnotK i (.inr ⟨hi, hi'⟩))
      have hm : .retire i ∈ eventsOf i (trail c (h₀ ++ h)) := by
        generalize eventsOf i (trail c (h₀ ++ h)) = es at hg
        cases hg with | retire => simp
      rw [trail_append, eventsOf_append, hL.other i (.inr hi), List.nil_append] at hm
      exact (List.mem_filter.1 hm).1
  have hret' : ∀ i, Exited D q.next q₁.next i → .retire i ∈ trail c (h₀ ++ h) := fun i hi => by
    rw [trail_append]; exact List.mem_append_right _ (hret i hi)
  have hkI : KInvCA σ₁.st.S := run_kInvCA hE hdd hrun hk
  have hkA : ∀ {σa a}, (σa, a) ∈ h₀ ++ h → KInvCA σa.st.S := fun hm => by
    obtain ⟨ha, hb, he⟩ := List.append_of_mem hm
    obtain ⟨s₁, h₁, -, -⟩ := (he ▸ hrun).at
    exact run_kInvCA hE hdd h₁ hk
  refine ⟨fun i hi => storage_ended hE hrun hσ hq₀ h0 (hret' i hi), hkI, fun i hi u hu => ?_,
    obligations_checked hrun (fun _ _ _ _ _ _ _ _ _ hm => hkA hm) fun _ _ _ _ _ _ _ _ hm => hkA hm, fun i hi => ?_, hkept,
    fun i hi => names_removed hE hl.run hσ' hq hbeg (hret i hi) hl.control,
    fun i hi => ⟨hnotK i hi, fun h' s hr' => ?_⟩, hland.resumed, ?_⟩
  · obtain ⟨-, hdead⟩ := storage_ended hE hrun hσ hq₀ h0 (hret' i hi)
    obtain ⟨ha, σa, o, ls, hb, -, hleg, hdead⟩ := hdead u hu
    refine ⟨cleared_of_dead hkI (hdead _ ?_), ?_, fun ha σa o ls hb he => ?_⟩
    · exact .inl ⟨(EndFree.rootPlace_of_ownedRoot hleg.1.ownedRoot).1, .inl rfl⟩
    · rintro ⟨y, hy, hya⟩
      have hroot : σ₁.st.S.dead u.root = true :=
        hdead _ (.inl ⟨(EndFree.rootPlace_of_ownedRoot hleg.1.ownedRoot).1, .inl rfl⟩)
      obtain ⟨ha, σa, a, hb, qa, he, hc, hqa, hev⟩ := trail_split (created_mem.1.1 hu)
      obtain ⟨s₁, h₁, hs, h₂⟩ := (he ▸ hrun).at
      obtain ⟨-, hbeg', -⟩ := reached hE h₁ hσ hq₀ h0 (show ctlAt c (.running σa) = some qa from hqa)
      subst hc
      obtain ⟨hlt, y', hy', hf⟩ := root_auth_kept hE hs hqa hbeg' hev h₂
      rw [show (stateAt (.running σ₁)).A[u.auth]? = some y from hy] at hy'; cases hy'
      obtain ⟨l, hl⟩ := exists_mem_footprint hkI.1.1.2 _ _ (Nat.lt_succ_self _) hlt
      exact (cleared_of_dead hkI hroot).covers _ y hy hya l ((hf l).2 hl) (.inl (mem_footprint.1 hl).2.2)
    · obtain ⟨hoff, hpin⟩ := free_ended hE hdd (he ▸ hrun) hk
      refine ⟨fun a hea => ⟨hoff a hea, fun j hj hmem => hoff a hea (hkI.1.2.1.1.2.1.ancs_active hj a hmem),
        fun p hp hmem => hoff a hea (hkI.1.2.1.1.2.2.1 p hp a hmem)⟩, hpin⟩
  · obtain ⟨w', hres⟩ := actions_resolved hE hrun hσ hq₀ h0 (hret' i hi)
    refine ⟨w', hres, fun hiD => ?_⟩
    cases hd with
    | @way w J K hc hk hs =>
      have hopen := suffix_open hE hr₀ hσ hq₀ h0 hq hk hs
      have := (exit_actions hE hrun hσ hq₀ h0 (fun i hi => (hopen i hi).1) (fun i hi => (hopen i hi).2)
        hrem hway i hiD).1
      rw [hres.1] at this; exact List.head_eq_of_cons_eq this
    | @fin A t hc =>
      obtain rfl := List.mem_singleton.1 hiD
      have hA := (hL.live (A, .closing none t) (by simp [Ctl.live, hc, Cur.live])).actions
      have hcl : closings A.id (trail c h₀) = [none] := hA.1
      have := (closing_fixed hE hrun hσ hq₀ h0 (i := A.id) (by rw [hcl]; simp)).2
      rw [hres.1, hcl] at this; exact List.head_eq_of_cons_eq this
  · exact ((activations_fresh hE (hrun.append hr') hσ hq₀ h0.user.begun h0.live).2.2 i (hret' i hi)).1
  · cases w with
    | none => obtain ⟨ph, env, n, rfl⟩ := hland; rfl
    | some w =>
      obtain ⟨ph, env, x, R, n, rfl, rfl⟩ := hland
      intro x' n' u hK hx hu
      cases hK; subst hx; simp only [hu, bind, ite_true]

/-! ## The frames of the invocations and their control (B2.9.1, `ControlFrameCoherence`) -/

/-- The obligation of the provider of an extension on the activation stacks (B2.9.1): no form changes the
stack of a registered context, except that of the acting context when its control ends. Every extension satisfies it that
is not a call: a call is no form of an extension, but the O6 and the O7 of the machine (`run_stack`). -/
structure Ext.KeepsFrames (E : Ext Θ X) : Prop where
  stack : ∀ c x args st o out, E.Succ c x args st o out → ∀ d, lifeOf st.S d ≠ none →
    (d = c → out.retire = false) → out.st.S.stk d = st.S.stk d
  failStack : ∀ c x args st lbls st', E.FailTo c x args st lbls st' → ∀ d, lifeOf st.S d ≠ none →
    st'.S.stk d = st.S.stk d

/-- The extension without any form satisfies it (B1.7). -/
theorem Ext.empty_keepsFrames : (Ext.empty Θ).KeepsFrames :=
  ⟨fun _ x => x.elim, fun _ x => x.elim⟩

/-- The activation stack and the open invocations of the user code of a context after one step, its own or that of another
context (B2.9.1; S2 C2, C6; S1 §72, §73): the O6 of a call pushes the new frame and opens its invocation, the O7 of this
invocation pops its frame and closes it, and no other step changes either. -/
theorem step_stack {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hF : E.KeepsFrames) {c : Nat}
    {σ σ' : Config (Ctl Θ X)} {a : Act Θ X} {q q' : Ctl Θ X} (hσ : ControlLive σ) (hk : KInvCA σ.st.S)
    (hs : Step P E m σ a (.running σ')) (hq : σ.Q c = some q) (hu : q.phase.User) (hq' : σ'.Q c = some q')
    (hu' : q'.phase.User) :
    (σ'.st.S.stk c = σ.st.S.stk c ∧ q'.calls = q.calls) ∨
      (σ'.st.S.stk c = σ.st.S.nF :: σ.st.S.stk c ∧ q'.calls = σ.st.S.nF :: q.calls) ∨
      ∃ f, q.calls = f :: q'.calls ∧ σ'.st.S.stk c = (σ.st.S.stk c).tail := by
  have hreg : lifeOf σ.st.S c ≠ none := by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp
  have hs' := hs
  by_cases hc : a.ctx = c
  · subst hc
    cases hs with
    | tau hq₀ ht =>
      simp only [Act.ctx] at hq hq'
      rw [hq] at hq₀; cases hq₀
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      rw [← hq']
      exact .inl ⟨rfl, congrArg (List.map _) (tauStep_frames ht).1⟩
    | complete hq₀ hp =>
      simp only [Act.ctx] at hq
      rw [hq] at hq₀; cases hq₀; rw [hp] at hu; exact hu.elim
    | @failed c q₀ x args lbls st' hq₀ hr hf =>
      simp only [Act.ctx] at hq hq' hreg
      rw [hq] at hq₀; cases hq₀
      simp only [Config.next, CtlChange.apply, setAt_same, Option.some.injEq] at hq'
      have hx : ¬ (q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []) := fun ⟨h₁, h₂, h₃⟩ => by
        obtain ⟨ph, env, pay, cur, k, n⟩ := q
        simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃; cases hr
      rw [← hq']
      exact .inl ⟨hF.failStack _ _ _ _ _ _ hf _ hreg, ((resume_frames hu hr hx).2 _ _ rfl).2⟩
    | @op d q₀ r o out hq₀ hr ho hout =>
      simp only [Act.ctx] at hq hq' hreg ⊢
      rw [hq] at hq₀; cases hq₀
      have h' := (next_self hE hσ hq hr hout (st := out.st)).symm.trans hq'
      have hret : out.retire = false ∧ q' = resume P q out.w := by
        cases hrt : out.retire with
        | false => rw [hrt] at h'; exact ⟨rfl, (Option.some.inj h').symm⟩
        | true => rw [hrt] at h'; cases h'
      obtain ⟨hret, rfl⟩ := hret
      by_cases hx : q.phase = .entry ∧ q.cur = .run .skip ∧ q.kont = []
      · exfalso
        cases r with
        | ext x args =>
          obtain ⟨ph, env, pay, cur, k, n⟩ := q
          obtain ⟨h₁, h₂, h₃⟩ := hx
          simp only at h₁ h₂ h₃; subst h₁; subst h₂; subst h₃
          cases hr
        | core d' =>
          rw [outRel_core hout, resume, resume_epilogue hx] at hu'
          exact epilogue_not_user P hu'
      · have hfr := resume_frames hu hr hx
        cases r with
        | ext x args => exact .inl ⟨hF.stack _ _ _ _ _ _ hout d hreg fun _ => hret, (hfr.2 _ _ rfl).1 _⟩
        | core d' =>
          have hw := outRel_core hout
          obtain ⟨res, hsucc, -, -, -, hrt⟩ := hout
          have hst := succ_stk hk hsucc
          have hfr := hfr.1 d' rfl σ.st.S o
          show (out.st.S.stk d = _ ∧ _) ∨ (out.st.S.stk d = _ ∧ _) ∨ ∃ f, _ ∧ out.st.S.stk d = _
          rw [show resume P q out.w = resumeDone P q (result σ.st.S d' o).1 (result σ.st.S d' o).2 by rw [hw]; rfl]
          have hnb : ¬ (Req.core d' : Req Θ X).IsBoot := user_not_boot hu hr hx
          cases d' with
          | bootDerive | bootEnter | bootExit => exact absurd trivial hnb
          | enter ps s =>
            obtain ⟨c, t, -, -, -, he⟩ := hfr
            rw [he]
            exact .inr (.inl ⟨by simpa using hst.2 d, rfl⟩)
          | exit =>
            obtain ⟨I, k, -, hk', -, he⟩ := hfr
            rw [he]
            refine .inr (.inr ⟨I.frame, ?_, by simpa using hst.2 d⟩)
            show (framesOf q.kont).map (·.frame) = _
            rw [hk']; rfl
          | launch ps s vs => exact .inl ⟨hst d (Nat.ne_of_lt (lifeOf_ne_none.1 hreg)), hfr⟩
          | finish => rw [hrt] at hret; cases hret
          | _ => exact .inl ⟨hst d, hfr⟩
  · rw [step_keeps hE hs hc hreg, hq] at hq'; cases hq'
    refine .inl ⟨?_, rfl⟩
    cases hs with
    | tau => rfl
    | complete => rfl
    | failed _ _ hf => exact hF.failStack _ _ _ _ _ _ hf c hreg
    | @op d q₀ r o out hd hr ho hout =>
      have hcd : c ≠ d := fun h => hc h.symm
      cases r with
      | ext x args => exact hF.stack _ _ _ _ _ _ hout c hreg fun h => absurd h hcd
      | core d' =>
        obtain ⟨res, hsucc, -⟩ := hout
        have hst := succ_stk hk hsucc
        show out.st.S.stk c = _
        cases d' <;> first | exact hst c | exact (hst.2 c).trans (ite_eq_right hcd) | exact hst c hcd | exact hst c (Nat.ne_of_lt (lifeOf_ne_none.1 hreg))

/-- **The stack of a context and its open invocations** (B2.9.1, B4.6.1; S2 C2, C6), on every prefix of every execution, from
any point of the user code of the context, inside a call or not: the activation stack is made of the frames of the open
invocations of its control, the current one first, above the frames `base` that were there below them. So a delimiter
suspends the frame that comes next, that of its caller; the caller resumes when it is the current one again; and as long as
the user code runs no frame of `base` is left. -/
theorem run_stack {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    (hF : E.KeepsFrames) {c : Nat} {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)}
    {s : RunState (Ctl Θ X)} {q : Ctl Θ X} {base : List Nat} (hr : Run (Step P E m) (.running σ) h s)
    (hσ : ControlLive σ) (hk : KInvCA σ.st.S) (hq : σ.Q c = some q) (hb : q.phase.Begun)
    (h0 : σ.st.S.stk c = q.calls ++ base) :
    ∀ q', ctlAt c s = some q' → q'.phase.User → q.phase.User ∧ (stateAt s).stk c = q'.calls ++ base := by
  suffices ∀ {s s' : RunState (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)}, Run (Step P E m) s h s' →
      ∀ U : Prop,
      (∀ σ, s = .running σ → ControlLive σ ∧ KInvCA σ.st.S ∧ lifeOf σ.st.S c ≠ none) →
      (∀ q, ctlAt c s = some q → q.phase.Begun ∧ (q.phase.User → U ∧ (stateAt s).stk c = q.calls ++ base)) →
      ∀ q', ctlAt c s' = some q' → q'.phase.User → U ∧ (stateAt s').stk c = q'.calls ++ base by
    refine this hr _ (fun σ' hs => ?_) (fun q' h' => ?_)
    · cases hs
      exact ⟨hσ, hk, by rw [live_iff_life.1 ((hσ c).1 (by simp [hq]))]; simp⟩
    · rw [show ctlAt c (.running σ) = some q from hq] at h'; cases h'
      exact ⟨hb, fun hu => ⟨hu, h0⟩⟩
  intro s s' h hr U
  induction hr with
  | nil => intro _ hc q' hq' hu; exact (hc q' hq').2 hu
  | @cons σ a s₁ s₂ h hs hr' ih =>
    intro hl hc
    obtain ⟨hσ, hk, hreg⟩ := hl σ rfl
    cases s₁ with
    | stopped σ₁ => cases hs <;> exact ih (fun _ h => by cases h) hc
    | running σ₁ =>
      refine ih (fun σ' h' => by
        cases h'
        exact ⟨controlLive_step hE hσ hs, run_kInvCA hE hdd (.cons hs (.nil _)) hk,
          step_registered hE hs hreg⟩) fun q' hq' => ?_
      cases hq₀ : σ.Q c with
      | none =>
        exfalso
        have hdone : lifeOf σ.st.S c = some .done := by
          cases hl : lifeOf σ.st.S c with
          | none => exact absurd hl hreg
          | some x => cases x with
            | done => rfl
            | live => exact absurd hq₀ ((hσ c).2 (live_iff_life.2 hl))
        have := live_iff_life.1 ((controlLive_step hE hσ hs c).1 (by
          rw [show σ₁.Q c = some q' from hq']; simp))
        rw [step_dead hE hs hdone] at this; cases this
      | some q =>
        obtain ⟨hb, hu⟩ := hc q hq₀
        have hbeg : q'.phase.Begun := by
          rcases step_move hE hσ hs hq₀ hb with ⟨-, hk⟩ | ⟨-, q₂, hmv, hk⟩
          · rw [show σ₁.Q c = some q' from hq'] at hk; cases hk; exact hb
          · rw [hk q' hq']; exact hmv.begun
        have huser : q'.phase.User → q.phase.User := by
          rcases step_move hE hσ hs hq₀ hb with ⟨-, hk⟩ | ⟨-, q₂, hmv, hk⟩
          · rw [show σ₁.Q c = some q' from hq'] at hk; cases hk; exact id
          · rw [hk q' hq']; intro hu
            generalize eventOf q σ.st.S a = e at hmv
            cases hmv <;> first | assumption | exact hu.elim
        refine ⟨hbeg, fun hu' => ?_⟩
        obtain ⟨hU, hst⟩ := hu (huser hu')
        refine ⟨hU, ?_⟩
        show σ₁.st.S.stk c = _
        replace hst : σ.st.S.stk c = q.calls ++ base := hst
        rcases step_stack hE hF hσ hk hs hq₀ (huser hu') hq' hu' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨f, h₁, h₂⟩
        · rw [h₁, h₂, hst]
        · rw [h₁, h₂, hst]; rfl
        · rw [h₂, hst, h₁]; rfl

/-- On every prefix, the activation stack of a context stays that of the start of its user code as long as
this user code runs and has no open call: every local step, operation, wait and resumption of its control is then in the
invocation of the frame that is its current one (B2.9.1; S2 C2, C6). It is `run_stack` where no call is open. -/
theorem run_frame {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    (hF : E.KeepsFrames) {c : Nat} {h : List (Config (Ctl Θ X) × Act Θ X)} {σ : Config (Ctl Θ X)}
    {s : RunState (Ctl Θ X)} {q : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h s) (hσ : ControlLive σ)
    (hk : KInvCA σ.st.S) (hq : σ.Q c = some q) (hb : q.phase.Begun) (h0 : q.calls = []) :
    ∀ q', ctlAt c s = some q' → q'.phase.User → q'.calls = [] →
      q.phase.User ∧ (stateAt s).stk c = σ.st.S.stk c := fun q' hq' hu h => by
  have := run_stack hE hdd hF hr hσ hk hq hb (base := σ.st.S.stk c) (by rw [h0]; rfl) q' hq' hu
  rwa [h] at this

/-- The frame that a delimiter suspends (B2.9.1, B4.6.1): when a control holds the continuations `N` above the invocation `I`
and `k` below it, the stack is that of the calls opened by its callee, then its own frame, then the stack of its caller. -/
theorem frame_suspended {N k : List (Kont Θ X)} {I : Invocation} {q : Ctl Θ X} {base stk : List Nat}
    (hk : q.kont = N ++ .frame I :: k) (h : stk = q.calls ++ base) :
    stk = (framesOf N).map (·.frame) ++ I.frame :: ((framesOf k).map (·.frame) ++ base) := by
  have happ : ∀ N : List (Kont Θ X), framesOf (N ++ .frame I :: k) = framesOf N ++ I :: framesOf k := fun N => by
    induction N with
    | nil => rfl
    | cons κ N ih => cases κ <;> simp only [List.cons_append, framesOf, ih]
  rw [h, Ctl.calls, hk, happ]; simp

/-- The part of `ControlFrameCoherence` owed by the scopes and by the calls (B2.9.1), for the control `q` of context `c` in
`σ`, whose user code started with the next identity `n₀`, above the frames `base`; `h` is the history since. It
relates references of the control: it does not say that the storage of a unit whose O13 is due is alive
(`unit_stable`, and the contrast of the O12 on the owner). -/
structure FrameCoherent (c n₀ : Nat) (base : List Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) (σ : Config (Ctl Θ X))
    (q : Ctl Θ X) : Prop where
  /-- The invocation of the control is that of the current frame of its context, and each open call has its own frame, above
  that of its caller. -/
  frame : q.phase.User → σ.st.S.stk c = q.calls ++ base
  /-- The live activations are nested in the order of their entries, those of a callee inside those of its caller. -/
  nested : (q.live.map (·.1.id)).Pairwise (· > ·)
  entered : ∀ p ∈ q.live, Ev.enter p.1.id p.1.decl ∈ trail c h
  /-- No retired activation is live again. -/
  retired : ∀ i, .retire i ∈ trail c h → ∀ p ∈ q.live, p.1.id ≠ i
  /-- A due unit is the one that the O14 of its own activation has created, with the owner of this O14, and
  its O13 has not been performed; its root is still a structural root. -/
  due : ∀ p ∈ q.live, ∀ u, p.1.unit = some u → .create p.1.id u ∈ trail c h ∧
    .free p.1.id u ∉ trail c h ∧ RootPlace σ.st.S.P u.root
  /-- Two activations never have the same unit. -/
  apart : ∀ p ∈ q.live, ∀ p' ∈ q.live, ∀ u u', p.1.unit = some u → p'.1.unit = some u' → u.root = u'.root →
    p.1.id = p'.1.id

/-- An activation has the declaration of its entry (B2.2.2). -/
theorem Story.entry {i : Nat} {E : List (Ev Θ X)} {x : Option (Activation Θ X × Stage Θ X)}
    (h : Story Θ X i E x) : ∀ A st, x = some (A, st) → .enter i A.decl ∈ E := by
  induction h with
  | enter d => rintro A st ⟨⟩; exact .head _
  | retire => rintro A st ⟨⟩
  | opened _ _ ih | fin _ ih | intro _ _ ih => rintro A st ⟨⟩; have := ih _ _ rfl; exact this
  | create _ _ _ ih | enroll _ _ ih | close _ _ ih | start _ ih | finish _ ih | free _ _ ih =>
    rintro A st ⟨⟩; have := ih _ _ rfl; exact List.mem_append_left _ this

/-- On every prefix, from a well-formed start, the control of a context is coherent with its frame and with
the units that it has created (B2.9.1, B2.2.2). -/
theorem frame_coherent {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m)
    (hdd : DDSound Θ.ks.toK) (hF : E.KeepsFrames) {c : Nat} {h : List (Config (Ctl Θ X) × Act Θ X)}
    {σ σ' : Config (Ctl Θ X)} {q q' : Ctl Θ X} (hr : Run (Step P E m) (.running σ) h (.running σ'))
    (hσ : ControlLive σ) (hk : KInvCA σ.st.S) (hq : σ.Q c = some q) (h0 : q.Starts)
    {base : List Nat} (hbase : σ.st.S.stk c = q.calls ++ base) (hq' : σ'.Q c = some q') :
    FrameCoherent c q.next base h σ' q' := by
  obtain ⟨-, -, hL⟩ := reached hE hr hσ hq h0 (show ctlAt c (.running σ') = some q' from hq')
  have due : ∀ p ∈ q'.live, ∀ u, p.1.unit = some u → .create p.1.id u ∈ trail c h ∧
      .free p.1.id u ∉ trail c h := by
    intro p hp u hu
    have hpu := (run_units hE hr hσ hq h0 p.1.id).2.2.2 q' hq' p hp rfl
    have hone := (run_units hE hr hσ hq h0 p.1.id).1
    rw [hu] at hpu
    refine ⟨created_mem.1.1 (by rw [hpu]; simp), fun hf => ?_⟩
    have hmem := created_mem.2.2 hf
    rw [hpu] at hone
    simp only [Option.toList_some, List.length_append, List.length_singleton] at hone
    rw [List.eq_nil_of_length_eq_zero (by omega : (freed p.1.id (trail c h)).length = 0)] at hmem
    cases hmem
  have made : ∀ p ∈ q'.live, ∀ u, p.1.unit = some u → ∃ ha σa a hb qa s₁, h = ha ++ (σa, a) :: hb ∧
      a.ctx = c ∧ σa.Q c = some qa ∧ qa.phase.Begun ∧ eventOf qa σa.st.S a = some (.create p.1.id u) ∧
      Step P E m σa a s₁ ∧ Run (Step P E m) s₁ hb (.running σ') := by
    intro p hp u hu
    obtain ⟨ha, σa, a, hb, qa, rfl, hc, hqa, hev⟩ := trail_split (due p hp u hu).1
    obtain ⟨s₁, h₁, hs, h₂⟩ := hr.at
    obtain ⟨-, hbeg, -⟩ := reached hE h₁ hσ hq h0 (show ctlAt c (.running σa) = some qa from hqa)
    exact ⟨ha, σa, a, hb, qa, s₁, rfl, hc, hqa, hbeg, hev, hs, h₂⟩
  refine ⟨fun hu => (run_stack hE hdd hF hr hσ hk hq h0.user.begun hbase q' hq' hu).2, hL.sorted, fun p hp => ?_,
    fun i hi p hp => ((activations_fresh hE (h₂ := []) (s := .running σ') (by simpa using hr) hσ hq
      h0.user.begun h0.live).2.2 i hi).2 q' hq' p hp, fun p hp u hu => ⟨(due p hp u hu).1, (due p hp u hu).2, ?_⟩,
    fun p hp p' hp' u u' hu hu' he => ?_⟩
  · exact (List.mem_filter.1 ((hL.live p hp).entry p.1 p.2 rfl)).1
  · obtain ⟨ha, σa, a, hb, qa, s₁, rfl, rfl, hqa, hbeg, hev, hs, h₂⟩ := made p hp u hu
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hroot, -⟩ := create_step hs hqa hbeg hev
    have g := run_grow hE h₂
    exact ⟨Nat.lt_of_lt_of_le hroot.1 g.len, (g.parent _ hroot.1).trans hroot.2⟩
  · obtain ⟨ha, σa, a, hb, qa, s₁, e₁, hc, hqa, hbeg, hev, hs, h₂⟩ := made p hp u hu
    obtain ⟨ha', σa', a', hb', qa', s₁', e₂, hc', hqa', hbeg', hev', hs', h₂'⟩ := made p' hp' u' hu'
    -- of two creations, the later one has the greater root
    have later : ∀ {σa σa' : Config (Ctl Θ X)} {a a' : Act Θ X} {hb hb' mid : List (Config (Ctl Θ X) × Act Θ X)}
        {qa qa' : Ctl Θ X} {s₁ s₁' : RunState (Ctl Θ X)} {i i' : Nat} {u u' : UnitRef},
        hb = mid ++ (σa', a') :: hb' → σa.Q a.ctx = some qa → qa.phase.Begun →
        eventOf qa σa.st.S a = some (.create i u) → Step P E m σa a s₁ →
        Run (Step P E m) s₁ hb (.running σ') → σa'.Q a'.ctx = some qa' → qa'.phase.Begun →
        eventOf qa' σa'.st.S a' = some (.create i' u') → Step P E m σa' a' s₁' → u.root < u'.root := by
      intro σa σa' a a' hb hb' mid qa qa' s₁ s₁' i i' u u' he hqa hb₁ hev hs h₂ hqa' hb₂ hev' hs'
      subst he
      obtain ⟨_, hm, -, -⟩ := h₂.at
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hroot, -⟩ := create_step hs hqa hb₁ hev
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hr', -⟩ := create_step hs' hqa' hb₂ hev'
      rw [hr']; exact Nat.lt_of_lt_of_le hroot.1 (run_grow hE hm).len
    subst hc
    have hqa'' : σa'.Q a'.ctx = some qa' := by rw [hc']; exact hqa'
    rcases List.append_eq_append_iff.1 (e₁.symm.trans e₂) with ⟨mid, h₃, h₄⟩ | ⟨mid, h₃, h₄⟩
    · cases mid with
      | nil =>
        cases h₄
        rw [hqa] at hqa'; cases hqa'
        rw [hev] at hev'; exact (Ev.create.inj (Option.some.inj hev')).1
      | cons x mid =>
        cases h₄
        exact absurd he (Nat.ne_of_lt (later rfl hqa hbeg hev hs h₂ hqa'' hbeg' hev' hs'))
    · cases mid with
      | nil =>
        cases h₄
        rw [hqa] at hqa'; cases hqa'
        rw [hev] at hev'; exact (Ev.create.inj (Option.some.inj hev')).1
      | cons x mid =>
        cases h₄
        exact absurd he.symm (Nat.ne_of_lt (later rfl hqa'' hbeg' hev' hs' h₂' hqa hbeg hev hs))

/-- The transitions of the labels `ls`, performed from the state `st`, spare the place `q`: each one does, read
on the state where it is performed. -/
def SparesRun (ks : KShared) (L : MutexLayout) (st : SC × SyncReg × ArenaReg) (ls : List Label) (q : Nat) :
    Prop :=
  ∀ ls₁ lbl ls₂ mid, ls = ls₁ ++ lbl :: ls₂ → LRun ks L st ls₁ mid → Spares mid.1.P q lbl

/-- Every transition of the history, in every context, spares the place `q`. It is a condition on the effects
actually performed, the O12 and O13 of the other contexts and the transfers included; it says nothing on the
life of `q`. -/
def Isolated (Θ : Contracts) {X : Type} (q : Nat) (h : List (Config (Ctl Θ X) × Act Θ X)) : Prop :=
  ∀ p ∈ h, SparesRun Θ.ks Θ.L p.1.st.kern p.2.labels q

/-- For a transition of the machine with at most one inherited transition, it is read on the configuration
before it. -/
theorem sparesRun_short {ks : KShared} {L : MutexLayout} {st : SC × SyncReg × ArenaReg} {ls : List Label}
    {q : Nat} (hlen : ls.length ≤ 1) (h : ∀ lbl ∈ ls, Spares st.1.P q lbl) : SparesRun ks L st ls q := by
  intro ls₁ lbl ls₂ mid he hr
  subst he
  have : ls₁ = [] := List.eq_nil_of_length_eq_zero (by simp at hlen; omega)
  subst this
  cases hr; exact h lbl (by simp)

/-- An inherited run whose transitions spare a place keeps it (S1 §40; S2 C44). -/
theorem lrun_stays {q : Nat} (hdd : DDSound Θ.ks.toK) {st st' : SC × SyncReg × ArenaReg} {ls : List Label}
    (h : LRun Θ.ks Θ.L st ls st') (hk : KInvCA st.1) (hq : q < st.1.P.length)
    (hs : SparesRun Θ.ks Θ.L st ls q) : Stays st.1 st'.1 q := by
  induction h with
  | nil => exact .refl _ _
  | @cons st st₁ st₂ lbl ls h₁ _ ih =>
    have g := lstep_grow h₁
    refine (lstep_stays hk.1.1.2 h₁ hq (hs [] lbl ls st rfl .nil)).trans
      (ih (lstep_kInvCA hdd h₁ hk) (Nat.lt_of_lt_of_le hq g.len) fun ls₁ l ls₂ mid he hr => ?_)
    exact hs (lbl :: ls₁) l ls₂ mid (by rw [he]; rfl) (.cons h₁ hr)

/-- A place that a history spares keeps its owner, its parent and its death marker (S1 §40). -/
theorem run_stays {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    {q : Nat} {h : List (Config (Ctl Θ X) × Act Θ X)} {s s' : RunState (Ctl Θ X)}
    (hr : Run (Step P E m) s h s') (hk : KInvCA (stateAt s)) (hq : q < (stateAt s).P.length)
    (hi : Isolated Θ q h) : Stays (stateAt s) (stateAt s') q := by
  induction hr with
  | nil => exact .refl _ _
  | @cons σ a s₁ s₂ h hs hr' ih =>
    have hr₁ := Run.cons hs (.nil _)
    refine Stays.trans (S' := stateAt s₁) ?_ (ih (run_kInvCA hE hdd hr₁ hk)
      (Nat.lt_of_lt_of_le hq (run_grow hE hr₁).len) fun p hp => hi p (.tail _ hp))
    cases s₁ with
    | running σ₁ => exact lrun_stays hdd (step_trace hE hs).restricted.run hk hq (hi _ (.head _))
    | stopped σ₁ => cases hs <;> exact .refl _ _

/-- B2.1.3, B2.3.1, B2.9.1: stability of an internal unit. After its O14, whose owner is a place directly owned
by a frame, on every prefix whose transitions spare its root and this owner, and as long as the user
code of the context runs and has not left this frame, the root and its owner stay usable, with the same owners, and so does every place
of the unit. The life of the owner is established from the preconditions of the O14, not assumed. -/
theorem unit_stable {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) (hdd : DDSound Θ.ks.toK)
    (hF : E.KeepsFrames) {σa σ' : Config (Ctl Θ X)} {a : Act Θ X} {s₁ : RunState (Ctl Θ X)}
    {h : List (Config (Ctl Θ X) × Act Θ X)} {q q' : Ctl Θ X} {i f : Nat} {u : UnitRef} {pl : Place} {base : List Nat}
    (hs : Step P E m σa a s₁) (hr : Run (Step P E m) s₁ h (.running σ')) (hσ : ControlLive σa)
    (hk : KInvCA σa.st.S) (hq : σa.Q a.ctx = some q) (hb : q.phase.Begun)
    (he : eventOf q σa.st.S a = some (.create i u)) (ho : σa.st.S.P[u.owner]? = some pl)
    (hof : pl.owner = .frame f) (hbase : σa.st.S.stk a.ctx = q.calls ++ base)
    (hf : f ∈ base ∨ f ∈ q'.calls) (hroot : Isolated Θ u.root h)
    (hown : Isolated Θ u.owner h) (hq' : σ'.Q a.ctx = some q') (hu' : q'.phase.User) :
    (∃ pr, σ'.st.S.P[u.root]? = some pr ∧ pr.owner = .place u.owner) ∧ σ'.st.S.P[u.owner]? = some pl ∧
      σ'.st.S.flat.Usable u.owner ∧ ∀ l, partOf σ'.st.S.P l u.root → σ'.st.S.flat.Usable l := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hrp, -⟩ := create_step hs hq hb he
  obtain ⟨pr, ls, hst, hr₀, -, hS⟩ := create_state hs hq hb he
  have hlt : u.owner < σa.st.S.P.length := lt_of_getElem? ho
  have hr₁ : Run (Step P E m) (.running σa) [(σa, a)] s₁ := .cons hs (.nil _)
  have hk₁ := run_kInvCA hE hdd hr₁ hk
  have g₁ := run_grow hE hr₁
  -- the state after the O14
  have hdo : σa.st.S.dead u.owner = false := EndFree.dead_false hst.ownerUsable
  have ho₁ : (stateAt s₁).P[u.owner]? = some pl ∧ (stateAt s₁).dead u.owner = false := by
    rw [hS]
    exact ⟨(Alloc.allocP_lt (s := σa.st.S.view a.ctx) hlt).trans ho,
      ((stays_shape (s := σa.st.S.view a.ctx) (h := .frame 0) (ls := []) hlt).2).trans hdo⟩
  obtain ⟨pr', hpr, hpo⟩ : ∃ pr, (stateAt s₁).P[u.root]? = some pr ∧ pr.owner = .place u.owner := by
    rw [hS, hr₀]
    have := Alloc.allocP_new (s := σa.st.S.view a.ctx) (ow := u.owner) (i := 0)
      (List.length_pos_iff.2 hst.nonempty)
    exact ⟨_, this, rfl⟩
  have hdr : (stateAt s₁).dead u.root = false := by
    rw [hS, hr₀]; simp [SC.set, allocEff]; exact fun h => absurd (Nat.le_refl _) (Nat.not_le.2 h)
  -- the spared places
  have so := run_stays hE hdd hr hk₁ (Nat.lt_of_lt_of_le hlt g₁.len) hown
  have sr := run_stays hE hdd hr hk₁ hrp.1 hroot
  have hframe := (run_stack hE hdd hF (hr₁.append hr) hσ hk hq hb hbase q' hq' hu').2
  have huo : σ'.st.S.flat.Usable u.owner :=
    .frame (so.place.trans ho₁.1) (so.dead.trans ho₁.2) hof
      (SC.mem_frames.2 ⟨a.ctx, by
        rw [show σ'.st.S.stk a.ctx = _ from hframe]; exact List.mem_append.2 hf.symm⟩)
  have hur : σ'.st.S.flat.Usable u.root := .place (sr.place.trans hpr) (sr.dead.trans hdr) hpo huo
  refine ⟨⟨pr', sr.place.trans hpr, hpo⟩, so.place.trans ho₁.1, huo, fun l hl => ?_⟩
  have hw := (run_kInvCA hE hdd hr hk₁).1.1.2
  obtain ⟨pl, pr, h₁, h₂, h₃⟩ := hw.ownerOf hl
  exact hur.of_same h₂ h₁ h₃ (hw.deadOf hl)

/-- A place directly owned by a frame belongs neither to a unit nor to the storage of another place
(S1 §40, §70). -/
theorem frame_owned_apart {S : SC} {v o f : Nat} {po : Place} (ho : S.P[o]? = some po)
    (hof : po.owner = .frame f) : ¬ OwnedIn S.P v o := by
  intro h
  cases h with
  | direct h₁ h₂ | step h₁ h₂ => rw [ho] at h₁; cases h₁; rw [hof] at h₂; cases h₂

/-- A unit whose owner is a place directly owned by a frame is spared by the O13 of every other unit
(S1 §70; B2.1.3), and so is this owner. -/
theorem free_spares {S : SC} (hw : WF3 S.flat) {v b u o f : Nat} {pv pu po : Place} (hv : S.P[v]? = some pv)
    (hvo : pv.owner.isPlace = true) (hvr : pv.parent = none) (hu : S.P[u]? = some pu)
    (hur : pu.parent = none) (huo : pu.owner = .place o) (ho : S.P[o]? = some po) (hof : po.owner = .frame f)
    (hne : v ≠ u) (c : Nat) :
    Spares S.P u (.kernel c (.free v b)) ∧ Spares S.P o (.kernel c (.free v b)) := by
  have hov : ¬ partOf S.P o v := by
    intro h
    obtain ⟨pl, pr, h₁, h₂, h₃⟩ := hw.ownerOf h
    rw [show S.flat.P[o]? = some po from ho] at h₁; cases h₁
    rw [show S.flat.P[v]? = some pv from hv] at h₂; cases h₂
    rw [← h₃, hof] at hvo; cases hvo
  have hno := frame_owned_apart (v := v) ho hof
  refine ⟨fun h => ?_, fun h => h.elim hov hno⟩
  have hroot : ∀ {x : Nat} {px : Place}, S.P[x]? = some px → px.parent = none → RootPlace S.P x := fun h₁ h₂ =>
    ⟨lt_of_getElem? h₁, by simp [parentOf, h₁, h₂]⟩
  rcases h with h | h
  · exact hne (root_unique (hroot hv hvr) (hroot hu hur) h ⟨lt_of_getElem? hu, .inl rfl⟩)
  · cases h with
    | direct h₁ h₂ h₃ => rw [hu] at h₁; cases h₁; rw [huo] at h₂; cases h₂; exact hov h₃
    | step h₁ h₂ h₃ => rw [hu] at h₁; cases h₁; rw [huo] at h₂; cases h₂; exact hno h₃

/-- The O12 on a place spares a unit exactly when this place does not contain the owner of the unit (S1 §69;
B2.3.1). -/
theorem endV_spares {S : SC} {p u o f : Nat} {pu po : Place} (hu : S.P[u]? = some pu)
    (huo : pu.owner = .place o) (ho : S.P[o]? = some po) (hof : po.owner = .frame f) (c : Nat) :
    (Spares S.P u (.kernel c (.endUse p)) ↔ ¬ partOf S.P o p) ∧ Spares S.P o (.kernel c (.endUse p)) := by
  refine ⟨⟨fun h hp => h (.direct hu huo hp), fun h h' => ?_⟩, frame_owned_apart ho hof⟩
  cases h' with
  | direct h₁ h₂ h₃ => rw [hu] at h₁; cases h₁; rw [huo] at h₂; cases h₂; exact h h₃
  | step h₁ h₂ h₃ =>
    rw [hu] at h₁; cases h₁; rw [huo] at h₂; cases h₂; exact frame_owned_apart ho hof h₃

end Ern.ControlFlow
