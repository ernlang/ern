import Ern.ControlFlow.Founding
import Ern.Corpus.ControlFlowSources
import Ern.Corpus.ControlFlowSynchronized

/-!
# Control flow corpus: the initial content of a `Synchronized` leaf, under its named protocol (test module)

B1.4.6–8; B1.6; B7.22; P35; P36, `VSource`; S2 C35, C43, C46, C48, C52. `static x: Synchronized = 5`, that a lock protects. A first task reads `x` in its section, then writes 7 there; a second one reads `x` in its own section. The history is one of the concurrency model from the start that the statics give, whose first entry has the initial write.

* `Owned`: the named protocol: the grant that the lock records is active, and a frame of the context holds it. `owned_excludes`: it is a law of the declaration that no two contexts have it at once, whatever the state is;
* `start_formed`: the declared content is the only one, and it is valid;
* `initial_read`: the first read has the initial write as an eligible source; its protocol holds at its site, for its context only, and its request is legal there;
* `later_read`: the second read has the write of the first section as an eligible source, by the release that its acquisition reads; the initial write is not eligible any more. No atomic unit is concerned: no `rf` gives these sources.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Fixed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Synchronized Ern.Corpus.ControlFlow.Sources

/-! ## The protocol -/

/-- **The named protocol of `x`**: the first registered lock records an active grant that a frame of the context holds. -/
def Owned (st : Kern) (c : Nat) : Prop := OptP ((st.2.1[0]?).bind (·.grant)) (fun g => OptP (st.1.A[g]?) (fun a => a.active = true ∧ ∃ f ∈ st.1.stk c, a.holder = .frame f) False) False

instance (st : Kern) (c : Nat) : Decidable (Owned st c) := by unfold Owned; infer_instance

/-- **It excludes the other contexts** (B7.22; P37; S2 C20, C35): one frame holds the grant, and a frame is of one context. -/
theorem owned_excludes : Excludes (Θs Owned) := fun st c d _ _ _ hw _ hne _ _ _ ⟨h₁, h₂⟩ => by
  have h₁ : Owned st c := h₁
  have h₂ : Owned st d := h₂
  unfold Owned at h₁ h₂
  cases hg : (st.2.1[0]?).bind (·.grant) with
  | none => rw [hg] at h₁; exact h₁
  | some g =>
    rw [hg] at h₁ h₂
    have h₁ : OptP (st.1.A[g]?) (fun a => a.active = true ∧ ∃ f ∈ st.1.stk c, a.holder = .frame f) False := h₁
    have h₂ : OptP (st.1.A[g]?) (fun a => a.active = true ∧ ∃ f ∈ st.1.stk d, a.holder = .frame f) False := h₂
    cases ha : st.1.A[g]? with
    | none => rw [ha] at h₁; exact h₁
    | some a =>
      rw [ha] at h₁ h₂
      obtain ⟨-, f, hf, e⟩ := h₁
      obtain ⟨-, f', hf', e'⟩ := h₂
      cases e.symm.trans e'
      exact hne (ReparentAux.stk_unique hw.1.nodup hf hf')

/-! ## The start -/

/-- The lock value M with its slot and its controller, `x`, which is initialized, and the protected datum. -/
def layout : Statics := [((none, none, 0), false), ((some 0, none, 0), false), ((some 0, none, 0), false), ((none, none, 0), true), ((none, none, 0), false)]

/-- The declarations: the content of `x` is 5. -/
def start : Program (Θs Owned) Empty where
  statics := layout
  initV := fun _ => none
  initObs := fun l => if l = 3 then some 5 else none
  locals := []
  entryEnv := fun _ => none
  entry := .skip

instance : DecidablePred fun l => ObservedLeaf (Θs Owned) start.initShared.S l := fun _ => inferInstanceAs (Decidable (_ ∧ _))

theorem start_formed : InitContract start where
  disjoint := show DDSound (Θs Owned).ks.toK from fun _ _ h => h.elim
  statics := show StaticsOK layout by decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt fun hl => (by decide : ∀ l < 5, ¬ ContentLeaf (Θs Owned) (SC.ofS3 (S3.init layout)) l) l hl h⟩
  valid l v h := by cases h
  observed l := ⟨fun h => by
    have hl : l = 3 := Decidable.byContradiction fun hn => h (ite_eq_right hn)
    subst hl; exact (by decide : ObservedLeaf (Θs Owned) (SC.ofS3 (S3.init layout)) 3), fun h => by
    have hl : l < 5 := h.2.1.lt
    have key : ∀ l < 5, ObservedLeaf (Θs Owned) (SC.ofS3 (S3.init layout)) l → l = 3 := by decide
    rw [key l hl h]; exact nofun⟩
  typed l v h := by
    have h : (if l = 3 then some 5 else none) = some v := h
    split at h <;> cases h
    exact (by decide : (5 : Nat) < 100)
  holders a q h := absurd h (init_no_holder _ a q)

/-! ## A history with initial writes -/

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ys : List (Nat × Happening Θ)}

/-- The history `H`, one point later, after the entry `x`. -/
def shifted (x : Happening Θ) (H : Nat → Option (Happening Θ)) (i : Nat) : Option (Happening Θ) := if i = 0 then some x else H (i - 1)

/-- The initial writes come before a history on the states that the statics give (B1.6). -/
theorem shifted_unfolding (h : Unfolding H s) {ws : List (Nat × Nat)} {statics : Statics} (hS : (s 0).S = SC.ofS3 (S3.init statics)) (hw : (∀ w ∈ ws, w.1 < (s 0).S.P.length) ∧ ws.Pairwise (·.1 < ·.1)) (hn : ∀ i ws st, H i ≠ some (.initial ws st)) : Unfolding (shifted (.initial ws (s 0)) H) fun i => s (i - 1) := by
  have at_ : ∀ {i x}, shifted (.initial ws (s 0)) H (i + 1) = some x → H i = some x := fun h => h
  refine ⟨h.kernel, h.disjoint, fun i c d o st st' hi => ?_, fun i c d v st hi => ?_, fun i c d o st st' n hi => ?_, fun i hi => ?_, fun i ws' st hi => ?_⟩
  · cases i with
    | zero => cases hi
    | succ i => exact h.done i _ _ _ _ _ (at_ hi)
  · cases i with
    | zero => cases hi
    | succ i => exact h.tried i _ _ _ _ (at_ hi)
  · cases i with
    | zero => cases hi
    | succ i =>
      obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h.begun i _ _ _ _ _ _ (at_ hi)
      refine ⟨h₁, h₂, h₃, h₄, fun j hj => ?_⟩
      cases j with
      | zero => omega
      | succ j => exact h₅ j (by omega)
  · cases i with
    | zero => cases hi
    | succ i => exact h.idle i hi
  · cases i with
    | zero => cases hi; exact ⟨rfl, rfl, rfl, ⟨statics, hS⟩, hw⟩
    | succ i => exact absurd (at_ hi) (hn i _ _)

end

/-! ## The two sections -/

/-- The entry makes M, which protects the datum 4, and shares M and `x` with two tasks. -/
def building : List (Nat × Demand (Θs Owned) × Obs) := [(0, .write 0 0 [0, 0], .none), (0, .write 2 4 [5], .none), (0, .derive 2 4 .modify, .none), (0, .install 3 0 1, .none), (0, .mutex (.create (0, 0)), .none),
  (0, .derive 0 0 .observe, .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 3 .observe, .none), (0, .derive 1 3 .observe, .none), (0, .launch [4, 6] [] [], .none), (0, .launch [5, 7] [] [], .none)]

/-- The first task reads `x` and writes 7 there, in its section; the second one reads `x` in its own section. -/
def reading : List (Nat × Demand (Θs Owned) × Obs) := building ++ [(1, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (1, .readV 6 3, .content [5]), (1, .store 6 3 none [7], .none), (1, .mutex (.unlock (4, 0) (8, 4)), .none),
  (2, .mutex (.acquire (5, 0) [Scripts.cell]), .none), (2, .readV 7 3, .content [7]), (2, .mutex (.unlock (5, 0) (9, 4)), .none)]

/-- What is checked for a read of `x`: the kernel condition (S1 §66), the named protocol at the site, and an observation of the type. -/
def Reads (x : Nat × Demand (Θs Owned) × Obs) (st : Shared) : Prop := match x with
  | (c, .readV a p, .content vs) => (st.S.Live c ∧ vs.length = (region st.S p).length ∧ ∀ v ∈ vs, v < 100) ∧ Fencing (pr := Owned) c (.readV a p) st ∧ Read3Pre (st.S.view c) a (region st.S p) ∧ st.S.flat.Usable p ∧ region st.S p = [3] ∧ Owned st.kern c
  | _ => False

instance (x : Nat × Demand (Θs Owned) × Obs) (st : Shared) : Decidable (Reads x st) := by unfold Reads; split <;> infer_instance

theorem reads_goes {x : Nat × Demand (Θs Owned) × Obs} {st : Shared} (h : Reads x st) : Goes x st (move x st) ∧ Legal x.1 x.2.1 st := by
  unfold Reads at h
  split at h
  · rename_i c a p vs
    obtain ⟨⟨hv, hlen, hvs⟩, hf, hpre, hu, hreg, hown⟩ := h
    have hin : ∀ {l}, l ∈ region st.S p → l = 3 := fun h => by rw [hreg] at h; exact List.mem_singleton.1 h
    have hl : Legal c (.readV a p : Demand (Θs Owned)) st := by
      refine ⟨hpre, fun _ o _ lbl hl => hf lbl hl, hu, fun l _ _ => hown, fun l hl h => ?_, fun l hl h => ?_⟩
      · rw [hin hl] at h; cases (show some 1 = some 0 from h)
      · rw [hin hl] at h; exact absurd rfl h.2
    have he : Enabled (.readV a p : Demand (Θs Owned)) st := trivial
    refine ⟨?_, hl⟩
    unfold move
    rw [ite_eq_left he]
    exact ⟨hv, .inl ⟨he, _, hlen, hl.2, ((kout_agrees (r := (.readV a p : Demand (Θs Owned))) (o := .content vs) hlen he).1 hl.1 id _).2 rfl, rfl, rfl, rfl⟩⟩
  · exact h.elim

/-- What is checked at each point of the script. -/
abbrev Checked (x : Nat × Demand (Θs Owned) × Obs) (st : Shared) : Prop := Ready₃ x st ∨ Reads x st

theorem checked_goes (x : Nat × Demand (Θs Owned) × Obs) (st : Shared) (h : Checked x st) : Goes x st (move x st) := h.elim (ready_goes x st) fun h => (reads_goes h).1

/-! ## What acts on the content of a leaf -/

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)}

/-- The operation leaves the leaf `l` without content (B1.4.5). -/
def Voids (l : Nat) : Happening Θ → Prop
  | .done _ d _ st _ => Empties st.S d l
  | _ => False

instance (l : Nat) (x : Happening Θ) : Decidable (Voids l x) := by
  unfold Voids
  split
  · unfold Empties; split <;> infer_instance
  · infer_instance

/-- The writes of the leaf `l` and the ends of its validity, each with its entry and its position. -/
def acting (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (l : Nat) : List (Nat × Nat) := ys.flatMap fun y => (ρ.events y.2).zipIdx.filterMap fun e => match e.1.2 with
  | .write l' _ | .ends l' => if l' = l then some (y.1, e.2) else none
  | _ => none

theorem acts_at (hl : Lists ys H) {l : Nat} (hv : ∀ y ∈ ys, ¬ Voids l y.2) {x : (ρ.chronicle H).Ev} (hx : Unsettles ρ H l x) : (x.1, x.2.1) ∈ acting ρ ys l := by
  obtain ⟨y, hy, hk, -⟩ := Realization.event x
  have hm := (hl.mem _ _).1 hy
  have at_ : ∀ {t : Trait}, traitAt ρ H x = some t → (t = .ends l ∨ ∃ v, t = .write l v) → (x.1, x.2.1) ∈ acting ρ ys l := fun {t} ht h => by
    rw [traitAt_some hy hk] at ht
    refine List.mem_flatMap.2 ⟨(x.1, y), hm, List.mem_filterMap.2 ⟨((ρ.events y)[x.2.1], x.2.1), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), ?_⟩⟩
    dsimp only
    rw [Option.some.inj ht]
    rcases h with rfl | ⟨v, rfl⟩ <;> exact ite_eq_left rfl
  rcases hx with ⟨v, h⟩ | h | ⟨c, d, o, st, st', h, he, -⟩
  · exact at_ h (.inr ⟨v, rfl⟩)
  · exact at_ h (.inl rfl)
  · cases h.symm.trans hy
    exact absurd he (hv _ hm)

end

/-! ## The sources of the two reads -/

/-- The reference realization of these contracts. -/
abbrev R := reference (Θs Owned)

/-- The states and the history of the two sections, after the initial write of `x`. -/
abbrev states (i : Nat) : Shared := stateAt reading start.initShared (i - 1)
abbrev hist : Nat → Option (Happening (Θs Owned)) := shifted (.initial start.founds start.initShared) (historyAt reading start.initShared)
abbrev G : Graph (R.chronicle hist).Ev Nat Nat Nat Nat := (R.chronicle hist).last R.bytes

/-- The operations, after the initial write. -/
def ops : List (Nat × Happening (Θs Owned)) := (0, .initial start.founds start.initShared) :: listed 1 reading start.initShared

theorem ops_listed : Lists ops hist := by
  obtain ⟨h₁, h₂, h₃⟩ := listed_mem (l := reading) (n := 1) (st := start.initShared)
  refine ⟨fun i x => ?_, List.pairwise_cons.2 ⟨fun y hy => h₃ y hy, h₂⟩⟩
  cases i with
  | zero =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h; exact .head _
    · rcases List.mem_cons.1 h with e | h
      · cases e; rfl
      · exact absurd (h₃ _ h) (Nat.not_succ_le_zero _)
  | succ i =>
    refine Iff.trans (h₁ i x) ⟨fun h => .tail _ (by rw [Nat.add_comm]; exact h), fun h => ?_⟩
    rcases List.mem_cons.1 h with e | h
    · cases e
    · rw [Nat.add_comm]; exact h

/-- What is computed on the operations: each atomic read finds the last value; the leaf 3 is written by the entries 0 and 14, and emptied by none; the events that the two reads are about; and the order between the two sections. -/
def Facts (ys : List (Nat × Happening (Θs Owned))) : Prop := (FedIn R (fun _ => none) ys ∧ (∀ y ∈ ys, ¬ Voids 3 y.2) ∧ acting R ys 3 = [(0, 0), (14, 0)]) ∧ (Bears R ys 0 0 0 (.write 3 5) ∧ Bears R ys 13 0 1 (.read 3 5) ∧ Bears R ys 14 0 1 (.write 3 7) ∧ Bears R ys 17 0 2 (.read 3 7)) ∧
  LinkedIn (makes ys) (finishers ys) (awaits ys) (hands R ys) 1 14 2 17

instance (ys : List (Nat × Happening (Θs Owned))) : Decidable (Facts ys) := by unfold Facts; infer_instance

theorem computed : (∀ i x, reading[i]? = some x → Goes x (stateAt reading start.initShared i) (stateAt reading start.initShared (i + 1))) ∧ Facts ops := by
  have h : passing Checked reading start.initShared 1 [] (fun ys _ => decide (Facts ((0, .initial start.founds start.initShared) :: ys))) = true := by decide +kernel
  obtain ⟨h₁, h₂⟩ := passing_spec checked_goes h
  exact ⟨h₁, of_decide_eq_true h₂⟩

theorem founds_at : start.founds = [(3, 5)] := by decide

theorem hist_unfolding : Unfolding hist states := by
  have hU : Unfolding (historyAt reading start.initShared) (stateAt reading start.initShared) := went_unfolding (Θ := Θs Owned) (statics := layout) (v := fun _ => none) (fun _ _ h => h.elim) (by decide) computed.1
  refine shifted_unfolding hU (statics := layout) rfl ⟨?_, Program.founds_sorted⟩ fun i ws st h => ?_
  · rw [founds_at]
    intro w hw
    cases List.mem_singleton.1 hw
    exact (by decide : 3 < start.initShared.S.P.length)
  · obtain ⟨x, -, e⟩ := Option.map_eq_some_iff.1 h
    unfold happening at e
    split at e <;> cases e

/-- The graph is consistent, with a finite causal past (S2 C34). -/
theorem hist_consistent : G.EventConsistent ∧ G.FiniteCausalPast := (computed.2.1.1.sources ops_listed).consistent hist_unfolding

theorem hb_forward {a b : (R.chronicle hist).Ev} (h : G.HB a b) : (R.chronicle hist).Before a b := Chronicle.trans_forward (fun hp => Chronicle.last_forward ((computed.2.1.1.sources ops_listed).sound hist_unfolding) (.inl (hp.elim .inl fun h => .inr (.inl h)))) h

theorem event {i k c : Nat} {t : Trait} (h : Bears R ops i k c t) : ∃ a : (R.chronicle hist).Ev, (a.1 = i ∧ a.2.1 = k) ∧ traitAt R hist a = some t ∧ G.ctx a = c := h.event ops_listed G.rf G.mo

/-- **The initial content is the source of the first read, under the named protocol** (B1.4.6–8; B1.6; P35; P36, `VSource`; S2 C52). At the site of this read, its request is legal, the protocol holds for the first task and not for the second one, and both have a capability on `x`: the rights alone order nothing. The initial write of 5 is eligible for the read, that observes 5. -/
theorem initial_read : (Legal 1 (.readV 6 3 : Demand (Θs Owned)) (states 13) ∧ (Owned (states 13).kern 1 ∧ ¬ Owned (states 13).kern 2) ∧ ∀ c ∈ [1, 2], cap (states 13).S (states 13).L.reg c 3 = some .observe) ∧
    ∃ a r : (R.chronicle hist).Ev, (Opening R hist a ∧ traitAt R hist a = some (.write 3 5)) ∧ ((r.1, r.2.1) = (13, 0) ∧ traitAt R hist r = some (.read 3 5) ∧ G.ctx r = 1) ∧ Eligible R hist G 3 5 a r := by
  obtain ⟨-, ⟨-, hv, hm⟩, ⟨h₀, h₁, -, -⟩, -⟩ := computed
  obtain ⟨a, ea, ta, -⟩ := event h₀
  obtain ⟨r, er, tr, cr⟩ := event h₁
  have hoa : Opening R hist a := ⟨_, _, by rw [ea.1]; rfl⟩
  have hs : Reads (1, .readV 6 3, .content [5]) (states 13) ∧ ¬ Owned (states 13).kern 2 ∧ ∀ c ∈ [1, 2], cap (states 13).S (states 13).L.reg c 3 = some .observe := by decide +kernel
  refine ⟨⟨(reads_goes hs.1).2, ⟨hs.1.2.2.2.2.2, hs.2.1⟩, hs.2.2⟩, a, r, ⟨hoa, ta⟩, ⟨Prod.ext er.1 er.2, tr, cr⟩, ?_⟩
  have hnr : ¬ Opening R hist r := fun ⟨ws, st, h⟩ => by have := (hist_unfolding.initial _ _ _ h).1; rw [er.1] at this; cases this
  refine (opening_eligible hist_unfolding hist_consistent.1.2.2.2.2.1 hoa ta hnr).2 fun x hx ho hb => ?_
  -- what acts on `x` is the initial write, or comes later
  have := acts_at ops_listed hv hx
  rw [hm] at this
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
  rcases this with ⟨e, -⟩ | ⟨e, -⟩
  · exact ho ⟨_, _, by rw [e]; rfl⟩
  · rcases hb_forward hb with h | ⟨h, -⟩ <;> rw [er.1, e] at h <;> omega

/-- **After the write of the first section the initial content is no source any more** (B1.4.6–8; P36, `VSource`; S2 C46, C48, C49, C52). The second task reads 7: the write of the first task is eligible, by the release that the acquisition of the second section reads. The protocol holds at the site for this task only. The initial write, whatever value it would have, is not eligible: the later write comes between in `hb`. -/
theorem later_read : (Legal 2 (.readV 7 3 : Demand (Θs Owned)) (states 17) ∧ Owned (states 17).kern 2 ∧ ¬ Owned (states 17).kern 1) ∧ ∃ w r : (R.chronicle hist).Ev, (w.1 = 14 ∧ traitAt R hist w = some (.write 3 7) ∧ G.ctx w = 1) ∧ ((r.1, r.2.1) = (17, 0) ∧ traitAt R hist r = some (.read 3 7) ∧ G.ctx r = 2) ∧
    Eligible R hist G 3 7 w r ∧ ∀ a v, Opening R hist a → ¬ Eligible R hist G 3 v a r := by
  obtain ⟨-, ⟨-, hv, hm⟩, ⟨-, -, h₂, h₃⟩, hk⟩ := computed
  obtain ⟨w, ew, tw, cw⟩ := event h₂
  obtain ⟨r, er, tr, cr⟩ := event h₃
  have hs : Reads (2, .readV 7 3, .content [7]) (states 17) ∧ ¬ Owned (states 17).kern 1 := by decide +kernel
  have hwr : G.HB w r := (linked_of ⟨.inl rfl, .inl rfl⟩ ops_listed hist_unfolding hk).hb hist_unfolding (fun _ _ h h' => ⟨h, h'⟩) cw (Nat.le_of_eq ew.1) cr (Nat.le_of_eq er.1.symm)
  have hnw : ¬ Opening R hist w := fun ⟨ws, st, h⟩ => by have := (hist_unfolding.initial _ _ _ h).1; rw [ew.1] at this; cases this
  refine ⟨⟨(reads_goes hs.1).2, hs.1.2.2.2.2.2, hs.2⟩, w, r, ⟨ew.1, tw, cw⟩, ⟨Prod.ext er.1 er.2, tr, cr⟩, ⟨tw, hwr, fun x hx hwx _ => ?_⟩, fun a v ⟨ws, st, ha⟩ he => ?_⟩
  · have := acts_at ops_listed hv hx
    rw [hm] at this
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at this
    rcases this with ⟨e, -⟩ | ⟨e, e'⟩
    · rcases hb_forward hwx with h | ⟨h, -⟩ <;> rw [ew.1, e] at h <;> omega
    · obtain rfl : x = w := ev_ext (e.trans ew.1.symm) (e'.trans ew.2.symm)
      exact hist_consistent.1.2.2.2.2.1 _ hwx
  · exact he.last w (.inl ⟨7, tw⟩) (hist_unfolding.opens_first ha (by rw [ew.1]; decide)) hwr

/-- **The two observations are justified** (P35; P36, `SourceOK`): these are the only reads of a leaf that `V` does not follow and that is no atomic unit. No `rf` is a source there (S2 C31). -/
theorem reads_justified (t : Trace (Θs Owned) Empty) : Justified R t G ⟨hist, states, rfl⟩ := .mk fun r l v hr hn hu => by
  -- the leaf is `x`
  have hl : l = 3 := by
    by_cases h₂ : l = 2
    · subst h₂; exact absurd (by decide) hu
    · by_cases h₃ : l = 3
      · exact h₃
      · have e : (Θs Owned).ks.SharedDiscipline l = none := by show (if l = 2 then _ else if l = 3 then _ else _) = _; rw [ite_eq_right h₂, ite_eq_right h₃]
        refine absurd ⟨fun h => ?_, by rw [e]; nofun⟩ hn
        have h : Option.map Discipline.cls ((Θs Owned).ks.SharedDiscipline l) = some 0 := h
        rw [e] at h; cases h
  subst hl
  obtain ⟨y, hy, hk, -⟩ := Realization.event r
  rw [traitAt_some hy hk] at hr
  have key : ∀ y ∈ ops, ∀ e ∈ (R.events y.2).zipIdx, ∀ v ∈ (match e.1.2 with | .read 3 v => some v | _ => none), ((y.1, e.2), v) = ((13, 0), 5) ∨ ((y.1, e.2), v) = ((17, 0), 7) := by decide +kernel
  have := key (r.1, y) ((ops_listed.mem _ _).1 hy) ((R.events y)[r.2.1], r.2.1) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk)) v (by dsimp only; rw [Option.some.inj hr]; rfl)
  obtain ⟨-, a, r₁, -, ⟨e₁, -, -⟩, h₁⟩ := initial_read
  obtain ⟨-, w, r₂, -, ⟨e₂, -, -⟩, h₂, -⟩ := later_read
  have same : ∀ {x : (R.chronicle hist).Ev}, (r.1, r.2.1) = (x.1, x.2.1) → r = x := fun e => ev_ext (congrArg Prod.fst e) (congrArg Prod.snd e)
  rcases this with e | e
  · obtain rfl := same ((congrArg Prod.fst e).trans e₁.symm)
    obtain rfl : v = 5 := congrArg Prod.snd e
    exact .inl ⟨a, h₁⟩
  · obtain rfl := same ((congrArg Prod.fst e).trans e₂.symm)
    obtain rfl : v = 7 := congrArg Prod.snd e
    exact .inl ⟨w, h₂⟩

end Ern.Corpus.ControlFlow.Fixed
