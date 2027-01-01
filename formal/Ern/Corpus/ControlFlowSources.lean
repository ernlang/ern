import Ern.Corpus.ControlFlowSeeded

/-!
# Control flow corpus: the initial content of an atomic leaf, and what reads it (test module)

B1.6; B1.8; P35; P36; S2 C31, C34, C38, C41.

* `reads_initial`, `reads_published`: in `Signalled.signal`, which is accepted, the task reads 0 in one execution, from the initial write of `flag`, and 1 in another one, from the store of the entry. Each execution is an element of `Exec_val(P)`, with its sources and their orders;
* `reads_unfounded`: the same task observes 7, which is of the type of the leaf, where nothing has written it: the execution is one of the typed domain, its local obligations hold, and no graph on its producing history is consistent, whatever `rf` and `mo` are;
* `compared`: a comparison fails on the initial value, then another one succeeds, without any other modification; `overtaken`: after a store, a comparison reads this store, and not the initial write;
* `declares_exactly`: `InitContract` for each choice of the contents; `missing_refused`, `added_refused`, `invalid_refused`;
* `omitted_refused`: no history without the initial writes is recorded; `omitted_unsourced`: C34.1 refuses it if the read has no other source; `omitted_unseen`: if another write has the same value, C34.1 alone does not see it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Sources

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Premises Ern.Corpus.ControlFlow.Seeded Ern.Corpus.ControlFlow.Combined

/-! ## What a list of operations says of a unit -/

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {i k c : Nat} {t : Trait}

/-- The modifications of the unit `u` in the list, each with its entry, its position and the value that it leaves. -/
def modifies (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (u : Nat) : List ((Nat × Nat) × Nat) := ys.flatMap fun y => (ρ.events y.2).zipIdx.filterMap fun e => (writesUnit Θ e.1.2).bind fun p => if p.1 = u then some ((y.1, e.2), p.2) else none

theorem modified (hl : Lists ys H) {w : (ρ.chronicle H).Ev} {u : Nat} (hm : (ρ.graph H rf mo).ModOn w u) : ∃ v, ((w.1, w.2.1), v) ∈ modifies ρ ys u ∧ (ρ.graph H rf mo).valW w = some v := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event w
  obtain ⟨h₁, h₂, -, -⟩ := mark_units (G := ρ.graph H rf mo) (ρ := ρ) (e := w) (congrArg Event.attrs he)
  obtain ⟨v, hv⟩ := (h₁ u).1 hm
  refine ⟨v, List.mem_flatMap.2 ⟨(w.1, x), (hl.mem _ _).1 hx, List.mem_filterMap.2 ⟨((ρ.events x)[w.2.1], w.2.1), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), ?_⟩⟩, h₂ u v hv⟩
  dsimp only
  rw [hv]
  exact ite_eq_left rfl

/-- The operation of the list at the entry `i` has at its position `k` the event `t` of the context `c`. -/
def Bears (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (i k c : Nat) (t : Trait) : Prop := ∃ y ∈ ys, y.1 = i ∧ (ρ.events y.2)[k]? = some (c, t)

instance (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (i k c : Nat) (t : Trait) : Decidable (Bears ρ ys i k c t) := by unfold Bears; infer_instance

theorem Bears.event (h : Bears ρ ys i k c t) (hl : Lists ys H) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) : ∃ a : (ρ.chronicle H).Ev, (a.1 = i ∧ a.2.1 = k) ∧ traitAt ρ H a = some t ∧ (ρ.graph H rf mo).ctx a = c := by
  obtain ⟨⟨_, x⟩, hy, rfl, he⟩ := h
  have hx := (hl.mem _ _).2 hy
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 he
  exact ⟨produced hx k hk, ⟨rfl, rfl⟩, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) e), (produced_ctx hx hk).trans (congrArg Prod.fst e)⟩

/-- An event that writes a unit modifies it (S2 C31). -/
theorem modOn_of {a : (ρ.chronicle H).Ev} {u v : Nat} (ha : traitAt ρ H a = some t) (hw : writesUnit Θ t = some (u, v)) : (ρ.graph H rf mo).ModOn a u := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event a
  rw [traitAt_some hx hk] at ha
  exact ((mark_units (G := ρ.graph H rf mo) (ρ := ρ) (e := a) (t := t) (by rw [← Option.some.inj ha]; exact congrArg Event.attrs he)).1 u).2 ⟨v, hw⟩

/-- A load modifies no unit (S2 C31). -/
theorem load_keeps {a : (ρ.chronicle H).Ev} {u v : Nat} {o : MemOrder} (ha : traitAt ρ H a = some (.load u o v)) (u' : Nat) : ¬ (ρ.graph H rf mo).ModOn a u' := fun ⟨_, k, hk, hw⟩ => by
  unfold Graph.kind? at hk
  rw [trait_acc ha] at hk; cases hk; exact hw

/-- A load that reads a store, with the orders `release` and `acquire`, synchronizes with it (S2 C32, C33). -/
theorem published {w r : (ρ.chronicle H).Ev} {u v v' : Nat} (hf : rf w r) (hw : traitAt ρ H w = some (.store u .release v)) (hr : traitAt ρ H r = some (.load u .acquire v')) : (ρ.graph H rf mo).HB w r :=
  .single (.inr (.inl ⟨u, w, ⟨_, _, trait_acc hw, trivial, .inl rfl⟩, ⟨_, _, trait_acc hr, trivial, .inl rfl⟩, .inl rfl, hf⟩))

/-- What reads the unit `u` with the value `v`, atomically or not (S2 C31, C42). -/
theorem readOn_of {r : (ρ.chronicle H).Ev} {u v : Nat} (hr : traitAt ρ H r = some t) (ht : readsUnit Θ t = some (u, v)) : (ρ.graph H rf mo).ReadOn r u ∧ (ρ.graph H rf mo).valR r = some v := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event r
  rw [traitAt_some hx hk] at hr
  obtain ⟨-, -, h₃, h₄⟩ := mark_units (G := ρ.graph H rf mo) (ρ := ρ) (e := r) (t := t) (by rw [← Option.some.inj hr]; exact congrArg Event.attrs he)
  exact ⟨(h₃ u).2 ⟨v, ht⟩, h₄ u v ht⟩

/-- **A read of a unit whose value has one modification in the history reads it** (S2 C34.1), and no other event is a source. -/
theorem sourced (hl : Lists ys H) (hc : (ρ.graph H rf mo).EventConsistent) {r w : (ρ.chronicle H).Ev} {u v : Nat} (hr : traitAt ρ H r = some t) (ht : readsUnit Θ t = some (u, v)) (hw : ∀ m ∈ modifies ρ ys u, m.2 = v → m.1 = (w.1, w.2.1)) : rf w r ∧ ∀ w', rf w' r → w' = w := by
  obtain ⟨g₁, g₂⟩ := readOn_of (rf := rf) (mo := mo) hr ht
  obtain ⟨x, h₁, h₂, h₃, h₄⟩ := unit_source hc g₁ g₂
  obtain ⟨v', hm, hv⟩ := modified hl h₂
  cases h₃.symm.trans hv
  have := hw _ hm rfl
  have e : x = w := ev_ext (congrArg Prod.fst this) (congrArg Prod.snd this)
  subst e
  exact ⟨h₁, h₄⟩

/-- **A read of a unit whose value no modification leaves has no consistent graph** (S2 C34.1), whatever `rf` and `mo` are. -/
theorem unsourced (hl : Lists ys H) {r : (ρ.chronicle H).Ev} {u v : Nat} (hr : traitAt ρ H r = some t) (ht : readsUnit Θ t = some (u, v)) (hn : ∀ m ∈ modifies ρ ys u, m.2 ≠ v) : ∀ rf mo, ¬ (ρ.graph H rf mo).EventConsistent := fun rf mo hc => by
  obtain ⟨g₁, g₂⟩ := readOn_of (rf := rf) (mo := mo) hr ht
  obtain ⟨x, -, h₂, h₃, -⟩ := unit_source hc g₁ g₂
  obtain ⟨v', hm, hv⟩ := modified hl h₂
  cases h₃.symm.trans hv
  exact hn _ hm rfl

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop} {P : Program (capΘ at4 sat ends) Empty} {ρ : Realization (capΘ at4 sat ends)} {h : Trail (capΘ at4 sat ends)} {σ : Config (Ctl (capΘ at4 sat ends) Empty)}

/-- The first entry of the history has the initial writes, if there are some. -/
theorem opened_at (hf : P.founds ≠ []) {a : (ρ.chronicle (told P h σ)).Ev} (ha : a.1 = 0) : Opening ρ (told P h σ) a := ⟨_, _, by rw [ha]; exact told_first.trans (Program.opening_some.2 ⟨hf, rfl⟩)⟩

end

/-! ## The task of an accepted program, on the initial value and on a published one -/

open Signalled (signal terms)

theorem signal_grounded : signal.Grounded := series_grounded (names := Signalled.names) (fun _ => rfl) (by decide) (n := 4) (m := 2) ⟨fun _ h => h, fun _ h => h⟩ (by decide) (by decide)

/-- **The premises of the composition hold together on `signal`** (B8.4; B8.7): two contexts, and two initialized `Atomic` statics. -/
theorem signal_fits : Suited ⟨concert (Φ := Signalled.Φ) terms, fun ρ => Woven.weaving (entryWeave (Φ := Signalled.Φ) terms .typed ρ)⟩ { tasks := [21] } signal :=
  ⟨⟨Signalled.signal_accepted .typed, signal_grounded, nofun⟩, caps_fragment (by decide +kernel) nofun (by decide +kernel) (.inl rfl), caps_sized, by decide +kernel⟩

/-- **What the composition says of it** (B8.4, points 1 to 5). -/
theorem signal_whole : Whole ⟨concert (Φ := Signalled.Φ) terms, fun ρ => Woven.weaving (entryWeave (Φ := Signalled.Φ) terms .typed ρ)⟩ signal (reference _) := Suited.whole signal_fits caps_established

/-- The reference realization of these contracts. -/
abbrev R₂ := reference (Θo Signalled.Φ)

/-- The graph of an execution of a program with these contracts, where each atomic read takes the last modification. -/
abbrev graph₂ (P : Program (Θo Signalled.Φ) Empty) (h : Trail (Θo Signalled.Φ)) (σ : Config (Ctl (Θo Signalled.Φ) Empty)) : Graph (R₂.chronicle (told P h σ)).Ev Nat Nat Nat Nat := (R₂.chronicle (told P h σ)).last R₂.bytes

/-- **The task reads the initial value** (B1.6; P35; S2 C31, C34): in an execution of `Exec_val(P)` where the entry has stored nothing yet, the load of `flag` observes 0. Its only source is the initial write of this unit, which is the only modification of the unit, and comes before the load in `hb`, by the order of the entry and by the creation of the task. -/
theorem reads_initial : ∃ h σ, ExecVal signal (Ext.empty _) (side signal R₂) (grown R₂ signal h σ) ∧ ∃ r a : (R₂.chronicle (told signal h σ)).Ev, traitAt R₂ _ r = some (.load 0 .acquire 0) ∧ (graph₂ signal h σ).ctx r = 1 ∧ Opening R₂ _ a ∧ traitAt R₂ _ a = some (.write 0 0) ∧
    ((graph₂ signal h σ).rf a r ∧ ∀ w, (graph₂ signal h σ).rf w r → w = a) ∧ (∀ w, (graph₂ signal h σ).ModOn w 0 → w = a) ∧ (graph₂ signal h σ).HB a r := by
  obtain ⟨h, σ, ys, he, hL, hr, ha, hm⟩ := valued_run (P := signal) (ρ := R₂) Signalled.signal_formed [(0, 21, 0), (1, 8, 0)] (φ := fun ys => Bears R₂ ys 29 0 1 (.load 0 .acquire 0) ∧ Bears R₂ ys 0 0 0 (.write 0 0) ∧ modifies R₂ ys 0 = [((0, 0), 0)]) (by decide +kernel) (by decide +kernel)
  obtain ⟨r, er, tr, cr⟩ := hr.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  obtain ⟨a, ea, ta, -⟩ := ha.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  have hoa := opened_at (P := signal) (h := h) (σ := σ) (by decide) ea.1
  have hc : (graph₂ signal h σ).EventConsistent := he.1.consistent
  have ea' : (a.1, a.2.1) = (0, 0) := Prod.ext ea.1 ea.2
  refine ⟨h, σ, he, r, a, tr, cr, hoa, ta, sourced hL hc tr rfl (by rw [hm, ea']; decide), fun w hw => ?_, ?_⟩
  · obtain ⟨v, hv, -⟩ := modified hL hw
    rw [hm] at hv
    have := congrArg Prod.fst (List.mem_singleton.1 hv)
    exact ev_ext ((congrArg Prod.fst this).trans ea.1.symm) ((congrArg Prod.snd this).trans ea.2.symm)
  · obtain ⟨ws, st, hx⟩ := id hoa
    exact (told_unfolding Signalled.signal_formed he.1.pre).opens_first hx (by rw [er.1]; decide)

/-- **The same task reads the values that the entry has published** (B7.16–18; S2 C31–C34): in another execution of `Exec_val(P)`, the loads observe 1 and 7. The only source of each one is the store of the entry on its unit, which synchronizes with the load; the initial write of the unit comes before this store in `mo`. -/
theorem reads_published : ∃ h σ, ExecVal signal (Ext.empty _) (side signal R₂) (grown R₂ signal h σ) ∧ ∃ r a w r' w' : (R₂.chronicle (told signal h σ)).Ev, (traitAt R₂ _ r = some (.load 0 .acquire 1) ∧ traitAt R₂ _ r' = some (.load 1 .acquire 7)) ∧ ((graph₂ signal h σ).ctx r = 1 ∧ (graph₂ signal h σ).ctx r' = 1) ∧
    (traitAt R₂ _ w = some (.store 0 .release 1) ∧ traitAt R₂ _ w' = some (.store 1 .release 7) ∧ (graph₂ signal h σ).ctx w = 0 ∧ (graph₂ signal h σ).ctx w' = 0) ∧ (Opening R₂ _ a ∧ traitAt R₂ _ a = some (.write 0 0)) ∧
    ((graph₂ signal h σ).rf w r ∧ ∀ x, (graph₂ signal h σ).rf x r → x = w) ∧ ((graph₂ signal h σ).rf w' r' ∧ ∀ x, (graph₂ signal h σ).rf x r' → x = w') ∧ (graph₂ signal h σ).mo a w ∧ (graph₂ signal h σ).HB w r ∧ (graph₂ signal h σ).HB w' r' := by
  obtain ⟨h, σ, ys, he, hL, h₁, h₂, h₃, h₄, h₅, hm, hm'⟩ := valued_run (P := signal) (ρ := R₂) Signalled.signal_formed [(0, 26, 0), (1, 8, 1), (1, 2, 7)]
    (φ := fun ys => Bears R₂ ys 34 0 1 (.load 0 .acquire 1) ∧ Bears R₂ ys 36 0 1 (.load 1 .acquire 7) ∧ Bears R₂ ys 25 0 0 (.store 0 .release 1) ∧ Bears R₂ ys 22 0 0 (.store 1 .release 7) ∧ Bears R₂ ys 0 0 0 (.write 0 0) ∧ modifies R₂ ys 0 = [((0, 0), 0), ((25, 0), 1)] ∧ modifies R₂ ys 1 = [((0, 1), 3), ((22, 0), 7)]) (by decide +kernel) (by decide +kernel)
  obtain ⟨r, -, tr, cr⟩ := h₁.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  obtain ⟨r', -, tr', cr'⟩ := h₂.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  obtain ⟨w, ew, tw, cw⟩ := h₃.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  obtain ⟨w', ew', tw', cw'⟩ := h₄.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  obtain ⟨a, ea, ta, -⟩ := h₅.event hL (graph₂ signal h σ).rf (graph₂ signal h σ).mo
  have hoa := opened_at (P := signal) (h := h) (σ := σ) (by decide) ea.1
  have hc : (graph₂ signal h σ).EventConsistent := he.1.consistent
  have e₁ : (w.1, w.2.1) = (25, 0) := Prod.ext ew.1 ew.2
  have e₂ : (w'.1, w'.2.1) = (22, 0) := Prod.ext ew'.1 ew'.2
  have s₁ := sourced hL hc tr rfl (w := w) (by rw [hm, e₁]; decide)
  have s₂ := sourced hL hc tr' rfl (w := w') (by rw [hm', e₂]; decide)
  refine ⟨h, σ, he, r, a, w, r', w', ⟨tr, tr'⟩, ⟨cr, cr'⟩, ⟨tw, tw', cw, cw'⟩, ⟨hoa, ta⟩, s₁, s₂, ?_, published s₁.1 tw tr, published s₂.1 tw' tr'⟩
  refine (founds_unit (u := 0) (told_unfolding Signalled.signal_formed he.1.pre) hc hoa (modOn_of (v := 0) ta (by decide)) (modOn_of (v := 1) tw (by decide))).resolve_left fun e => ?_
  have := ea.1; rw [← e, ew.1] at this; cases this

/-- **A value that nothing has written has no graph** (B1.8; P35; S2 C34.1). In the execution of `reads_initial`, the load observes 7 instead of 0: the machine admits it, since 7 is of the type of the leaf, and the execution is one of `D(P)`. Its local obligations hold, and no context has a pending rejection. No choice of `rf` and `mo` on its producing history gives a consistent graph. -/
theorem reads_unfounded : ∃ h σ, TypedPre signal (Ext.empty _) (.fin h (.running σ)) ∧ (∃ r : (R₂.chronicle (told signal h σ)).Ev, traitAt R₂ _ r = some (.load 0 .acquire 7)) ∧ (Θo Signalled.Φ).Valid 0 7 ∧
    (LocalObligations ⟨concert (Φ := Signalled.Φ) terms, fun ρ => Woven.weaving (entryWeave (Φ := Signalled.Φ) terms .typed ρ)⟩ signal h σ ∧ ∀ c, ¬ Pending signal (Ext.empty _) σ c .reject) ∧ ∀ rf mo, ¬ (R₂.graph (told signal h σ) rf mo).EventConsistent := by
  obtain ⟨ts, hr, h₁, hm⟩ := scheduled (P := signal) [(0, 21, 0), (1, 8, 7)] (φ := fun ys => Bears R₂ ys 29 0 1 (.load 0 .acquire 7) ∧ modifies R₂ ys 0 = [((0, 0), 0)]) (by decide +kernel) (by decide +kernel)
  have ht : TypedPre signal (Ext.empty _) (.fin (trace signal signal.init ts) (.running (after signal signal.init ts))) := ⟨Signalled.signal_formed, runs_run (hr .typed)⟩
  obtain ⟨r, -, tr, -⟩ := h₁.event listed (fun _ _ => False) (fun _ _ => False)
  exact ⟨_, _, ht, ⟨r, tr⟩, by decide, signal_whole.local_ _ ht _ _ (.inl ⟨rfl, rfl⟩), unsourced listed tr rfl (by rw [hm]; decide)⟩

/-! ## Two comparisons (B7.17–18; S2 C31, C34, C41) -/

/-- One `Atomic` static with the initial content 0, that the entry observes through an authority of the preparation. -/
def flagging (e : Plan (Θo Signalled.Φ) Empty) : Program (Θo Signalled.Φ) Empty where
  statics := [((none, none, 0), true)]
  initV := fun _ => none
  initObs := fun l => if l = 0 then some 0 else none
  prep := [(0, [0], .observe)]
  params := [1]
  locals := []
  entryEnv := Roles.look [(1, .desig 1 0)]
  entry := e

theorem flagging_formed (e : Plan (Θo Signalled.Φ) Empty) : InitContract (flagging e) where
  disjoint := show DDSound (Θo Signalled.Φ).ks.toK from fun _ _ h => h.elim
  statics := show StaticsOK [((none, none, 0), true)] by decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt fun hl => (by decide : ∀ l < 1, ¬ ContentLeaf (Θo Signalled.Φ) (SC.ofS3 (S3.init [((none, none, 0), true)])) l) l hl h⟩
  valid l v h := by cases h
  observed l := ⟨fun h => by
    have hl : l = 0 := Decidable.byContradiction fun hn => h (ite_eq_right hn)
    subst hl; exact (by decide : ObservedLeaf (Θo Signalled.Φ) (SC.ofS3 (S3.init [((none, none, 0), true)])) 0), fun h => by
    have hl : l < 1 := h.2.1.lt
    obtain rfl : l = 0 := by omega
    exact nofun⟩
  typed l v h := by
    have h : (if l = 0 then some 0 else none) = some v := h
    split at h <;> cases h
    exact (by decide : (0 : Nat) < 100)
  holders a q h := absurd h (init_no_holder _ a q)

/-- `cas flag 5 9; cas flag 0 9`. -/
def comparing : Program (Θo Signalled.Φ) Empty := flagging (.seq (once (.cas (.var 1) .acqRel .acquire true (datum 5) (datum 9)) (some 30)) (once (.cas (.var 1) .acqRel .acquire true (datum 0) (datum 9)) (some 31)))

/-- **A comparison that fails on the initial value, then one that succeeds** (S2 C31, C34.1–3, C38, C41): both read the initial write, that is the only source of each one and comes before them in `hb`. The first one modifies no unit. The second one modifies this unit, and the initial write is immediately before it in `mo`. -/
theorem compared : ∃ h σ, ExecVal comparing (Ext.empty _) (side comparing R₂) (grown R₂ comparing h σ) ∧ ∃ a x y : (R₂.chronicle (told comparing h σ)).Ev, (Opening R₂ _ a ∧ traitAt R₂ _ a = some (.write 0 0)) ∧ (traitAt R₂ _ x = some (.load 0 .acquire 0) ∧ traitAt R₂ _ y = some (.update 0 .acqRel 0 9)) ∧
    ((graph₂ comparing h σ).rf a x ∧ ∀ w, (graph₂ comparing h σ).rf w x → w = a) ∧ ((graph₂ comparing h σ).rf a y ∧ ∀ w, (graph₂ comparing h σ).rf w y → w = a) ∧ (∀ u, ¬ (graph₂ comparing h σ).ModOn x u) ∧
    ((graph₂ comparing h σ).mo a y ∧ ∀ z, ¬ ((graph₂ comparing h σ).mo a z ∧ (graph₂ comparing h σ).mo z y)) ∧ (graph₂ comparing h σ).HB a x ∧ (graph₂ comparing h σ).HB x y := by
  let ts : List (Nat × Obs) := [(0, .none), (0, .none), (0, .none), (0, .cas 0 false), (0, .none), (0, .cas 0 true)]
  have hr : Runs comparing .raw comparing.init ts := runs_any .raw (by decide +kernel)
  have hP := flagging_formed (.seq (once (.cas (.var 1) .acqRel .acquire true (datum 5) (datum 9)) (some 30)) (once (.cas (.var 1) .acqRel .acquire true (datum 0) (datum 9)) (some 31)))
  have hf : FedIn R₂ (fun _ => none) (listing comparing ts) ∧ (Bears R₂ (listing comparing ts) 0 0 0 (.write 0 0) ∧ Bears R₂ (listing comparing ts) 4 0 0 (.load 0 .acquire 0) ∧ Bears R₂ (listing comparing ts) 6 0 0 (.update 0 .acqRel 0 9)) ∧ modifies R₂ (listing comparing ts) 0 = [((0, 0), 0), ((6, 0), 9)] := by decide +kernel
  obtain ⟨hf, ⟨h₁, h₂, h₃⟩, hm⟩ := hf
  have he := valued_trace (ρ := R₂) hP (runs_run hr) hf
  obtain ⟨a, ea, ta, -⟩ := h₁.event listed (graph₂ comparing _ _).rf (graph₂ comparing _ _).mo
  obtain ⟨x, ex, tx, cx⟩ := h₂.event listed (graph₂ comparing _ _).rf (graph₂ comparing _ _).mo
  obtain ⟨y, ey, ty, cy⟩ := h₃.event listed (graph₂ comparing _ _).rf (graph₂ comparing _ _).mo
  have hoa := opened_at (P := comparing) (h := trace comparing comparing.init ts) (σ := after comparing comparing.init ts) (by decide) ea.1
  have hU := told_unfolding hP he.1.pre
  have hc : (graph₂ comparing _ _).EventConsistent := he.1.consistent
  have e₀ : (a.1, a.2.1) = (0, 0) := Prod.ext ea.1 ea.2
  obtain ⟨w, g₁, g₂, g₃, g₄, g₅, g₆⟩ := update_source hc ty
  have hwa : w = a := by
    obtain ⟨v, hv, e⟩ := modified listed g₂
    cases g₃.symm.trans e
    rw [hm] at hv
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨⟨h', h''⟩, -⟩ | ⟨-, h'⟩
    · exact ev_ext (h'.trans ea.1.symm) (h''.trans ea.2.symm)
    · cases h'
  subst hwa
  obtain ⟨ws, st, hx₀⟩ := id hoa
  refine ⟨_, _, he, w, x, y, ⟨hoa, ta⟩, ⟨tx, ty⟩, sourced listed hc tx rfl (by rw [hm, e₀]; decide), ⟨g₁, g₆⟩, load_keeps tx, ⟨g₄, g₅⟩, hU.opens_first hx₀ (by rw [ex.1]; decide), .single (.inl ⟨cx.trans cy.symm, .inl (by rw [ex.1, ey.1]; decide)⟩)⟩

/-- `store release flag 1; cas flag 1 9`. -/
def overtaking : Program (Θo Signalled.Φ) Empty := flagging (.seq (once (.store (.var 1) (some .release) (datum 1))) (once (.cas (.var 1) .acqRel .acquire true (datum 1) (datum 9)) (some 31)))

/-- **A comparison after a store reads the store** (S2 C34.3): it is the modification immediately before it in `mo`, and the initial write, which comes before both, is no source. -/
theorem overtaken : ∃ h σ, ExecVal overtaking (Ext.empty _) (side overtaking R₂) (grown R₂ overtaking h σ) ∧ ∃ a w y : (R₂.chronicle (told overtaking h σ)).Ev, (Opening R₂ _ a ∧ traitAt R₂ _ a = some (.write 0 0)) ∧ (traitAt R₂ _ w = some (.store 0 .release 1) ∧ traitAt R₂ _ y = some (.update 0 .acqRel 1 9)) ∧
    ((graph₂ overtaking h σ).mo a w ∧ (graph₂ overtaking h σ).mo w y) ∧ (graph₂ overtaking h σ).rf w y ∧ ¬ (graph₂ overtaking h σ).rf a y := by
  let ts : List (Nat × Obs) := [(0, .none), (0, .none), (0, .none), (0, .none), (0, .none), (0, .cas 1 true)]
  have hr : Runs overtaking .raw overtaking.init ts := runs_any .raw (by decide +kernel)
  have hP := flagging_formed (.seq (once (.store (.var 1) (some .release) (datum 1))) (once (.cas (.var 1) .acqRel .acquire true (datum 1) (datum 9)) (some 31)))
  have hf : FedIn R₂ (fun _ => none) (listing overtaking ts) ∧ (Bears R₂ (listing overtaking ts) 0 0 0 (.write 0 0) ∧ Bears R₂ (listing overtaking ts) 4 0 0 (.store 0 .release 1) ∧ Bears R₂ (listing overtaking ts) 6 0 0 (.update 0 .acqRel 1 9)) ∧ modifies R₂ (listing overtaking ts) 0 = [((0, 0), 0), ((4, 0), 1), ((6, 0), 9)] := by decide +kernel
  obtain ⟨hf, ⟨h₁, h₂, h₃⟩, hm⟩ := hf
  have he := valued_trace (ρ := R₂) hP (runs_run hr) hf
  obtain ⟨a, ea, ta, -⟩ := h₁.event listed (graph₂ overtaking _ _).rf (graph₂ overtaking _ _).mo
  obtain ⟨x, ex, tx, -⟩ := h₂.event listed (graph₂ overtaking _ _).rf (graph₂ overtaking _ _).mo
  obtain ⟨y, ey, ty, -⟩ := h₃.event listed (graph₂ overtaking _ _).rf (graph₂ overtaking _ _).mo
  have hoa := opened_at (P := overtaking) (h := trace overtaking overtaking.init ts) (σ := after overtaking overtaking.init ts) (by decide) ea.1
  have hU := told_unfolding hP he.1.pre
  have hc : (graph₂ overtaking _ _).EventConsistent := he.1.consistent
  obtain ⟨w, g₁, g₂, g₃, g₄, -, g₆⟩ := update_source hc ty
  have hwx : w = x := by
    obtain ⟨v, hv, e⟩ := modified listed g₂
    cases g₃.symm.trans e
    rw [hm] at hv
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hv
    rcases hv with ⟨-, h'⟩ | ⟨⟨h', h''⟩, -⟩ | ⟨-, h'⟩
    · cases h'
    · exact ev_ext (h'.trans ex.1.symm) (h''.trans ex.2.symm)
    · cases h'
  subst hwx
  have hne : w ≠ a := fun e => by have := ex.1; rw [e, ea.1] at this; cases this
  exact ⟨_, _, he, a, w, y, ⟨hoa, ta⟩, ⟨tx, ty⟩, ⟨(founds_unit (u := 0) hU hc hoa (modOn_of (v := 0) ta (by decide)) g₂).resolve_left hne, g₄⟩, g₁, fun h => hne (g₆ a h).symm⟩

/-! ## The declarations of the contents (B1.6) -/

/-- Three statics: an ordinary leaf and an `Atomic` one, initialized, and an `Atomic` one that is not; with the contents `V` for the ordinary leaves, and `O` for the others. -/
def declaring (V O : Content) : Program (Θo [1, 2]) Empty where
  statics := [((none, none, 0), true), ((none, none, 0), true), ((none, none, 0), false)]
  initV := V
  initObs := O
  locals := []
  entryEnv := fun _ => none
  entry := .skip

/-- The content `v` on the leaf `l` only. -/
def only (l v : Nat) : Content := fun x => if x = l then some v else none

theorem only_ne {l v x : Nat} : only l v x ≠ none ↔ x = l := by unfold only; split <;> simp_all

theorem leaves_at {x : Nat} : (ContentLeaf (Θo [1, 2]) (declaring V O).initShared.S x ↔ x = 0) ∧ (ObservedLeaf (Θo [1, 2]) (declaring V O).initShared.S x ↔ x = 1) := by
  have key : ∀ x < 3, (ContentLeaf (Θo [1, 2]) (SC.ofS3 (S3.init [((none, none, 0), true), ((none, none, 0), true), ((none, none, 0), false)])) x ↔ x = 0) ∧ (ObservedLeaf (Θo [1, 2]) (SC.ofS3 (S3.init [((none, none, 0), true), ((none, none, 0), true), ((none, none, 0), false)])) x ↔ x = 1) := by decide
  by_cases h : x < 3
  · exact key x h
  · exact ⟨⟨fun h' => absurd h'.2.1.lt h, fun e => by omega⟩, ⟨fun h' => absurd h'.2.1.lt h, fun e => by omega⟩⟩

/-- **Each initialized leaf has exactly one content, valid for its type, and no other leaf has one** (B1.6): the ordinary one in `V`, the `Atomic` one in the declaration of its source. -/
theorem declares_exactly {V O : Content} : InitContract (declaring V O) ↔ (∃ v < 100, V = only 0 v) ∧ ∃ v < 100, O = only 1 v := by
  have one : ∀ {C : Content} {l : Nat}, (∀ x, C x ≠ none ↔ x = l) → (∀ x v, C x = some v → v < 100) → ∃ v < 100, C = only l v := fun {C l} h₁ h₂ => by
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((h₁ l).2 rfl)
    refine ⟨v, h₂ _ _ hv, funext fun x => ?_⟩
    unfold only
    split
    · rename_i e; rw [e]; exact hv
    · rename_i e; exact Classical.byContradiction fun hn => e ((h₁ x).1 hn)
  constructor
  · exact fun h => ⟨one (fun x => (h.sources x).trans leaves_at.1) h.valid, one (fun x => (h.observed x).trans leaves_at.2) h.typed⟩
  · rintro ⟨⟨v, hv, rfl⟩, w, hw, rfl⟩
    have ok : ∀ {l v x y : Nat}, v < 100 → only l v x = some y → y < 100 := fun {l v x y} hv h => by unfold only at h; split at h <;> cases h; exact hv
    exact ⟨show DDSound (Θo [1, 2]).ks.toK from fun _ _ h => h.elim, by show StaticsOK [((none, none, 0), true), ((none, none, 0), true), ((none, none, 0), false)]; decide, fun x => only_ne.trans leaves_at.1.symm, fun _ _ h => ok hv h, fun x => only_ne.trans leaves_at.2.symm, fun _ _ h => ok hw h, fun a q h => absurd h (init_no_holder _ a q)⟩

/-- The accepted declaration. -/
theorem declared_accepted : InitContract (declaring (only 0 5) (only 1 0)) := declares_exactly.2 ⟨⟨5, by decide, rfl⟩, 0, by decide, rfl⟩

/-- **An initialized leaf without content is refused**, of the two sorts. -/
theorem missing_refused : ¬ InitContract (declaring (only 0 5) fun _ => none) ∧ ¬ InitContract (declaring (fun _ => none) (only 1 0)) :=
  ⟨fun h => (by obtain ⟨-, v, -, e⟩ := declares_exactly.1 h; cases congrFun e 1), fun h => (by obtain ⟨⟨v, -, e⟩, -⟩ := declares_exactly.1 h; cases congrFun e 0)⟩

/-- **One content more is refused**: on a leaf that is not initialized; on an ordinary leaf, in the declarations of the others; and on an `Atomic` leaf, in `V`. -/
theorem added_refused : ¬ InitContract (declaring (only 0 5) fun x => if x = 2 then some 0 else only 1 0 x) ∧ ¬ InitContract (declaring (only 0 5) fun x => if x = 0 then some 5 else only 1 0 x) ∧ ¬ InitContract (declaring (fun x => if x = 1 then some 0 else only 0 5 x) (only 1 0)) :=
  ⟨fun h => (by obtain ⟨-, v, -, e⟩ := declares_exactly.1 h; cases congrFun e 2), fun h => (by obtain ⟨-, v, -, e⟩ := declares_exactly.1 h; cases congrFun e 0), fun h => (by obtain ⟨⟨v, -, e⟩, -⟩ := declares_exactly.1 h; cases congrFun e 1)⟩

/-- **A content that is not of the type of the leaf is refused**, of the two sorts. -/
theorem invalid_refused : ¬ InitContract (declaring (only 0 5) (only 1 200)) ∧ ¬ InitContract (declaring (only 0 200) (only 1 0)) :=
  ⟨fun h => absurd (h.typed 1 200 rfl) (by decide), fun h => absurd (h.valid 0 200 rfl) (by decide)⟩

/-! ## An omission of the initial writes (B1.6; S2 C31, C34.1) -/

/-- **No history of the program is without its initial writes** (B1.6; B1.8), whatever its execution and its time are: neither without all of them, nor with the first one only. -/
theorem omitted_refused (t : Trace (Θo Signalled.Φ) Empty) (cfg : Nat → Config (Ctl (Θo Signalled.Φ) Empty)) (acts : Nat → Option (Act (Θo Signalled.Φ) Empty)) :
    (¬ Records signal t cfg acts fun _ => none) ∧ ¬ Records signal t cfg acts fun i => if i = 0 then some (.initial [(0, 0)] signal.initShared) else none := by
  have hf : signal.founds = [(0, 0), (1, 3)] := by decide
  exact ⟨Records.unfounded (by rw [hf]; nofun) nofun, Records.unfounded (by rw [hf]; nofun) fun h => by
    have h : some (Happening.initial (Θ := Θo Signalled.Φ) [(0, 0)] signal.initShared) = some (.initial signal.founds signal.initShared) := h
    rw [hf] at h; cases h⟩

/-- `load acquire flag`, alone. -/
def loading : Program (Θo Signalled.Φ) Empty := flagging (once (.observe (.var 1) .acquire) (some 30))

/-- `store release flag 0; load acquire flag`. -/
def restoring : Program (Θo Signalled.Φ) Empty := flagging (.seq (once (.store (.var 1) (some .release) (datum 0))) (once (.observe (.var 1) .acquire) (some 30)))

/-- The operations of a finite execution, without the initial writes. -/
abbrev bare (P : Program (Θo Signalled.Φ) Empty) (ts : List (Nat × Obs)) : Nat → Option (Happening (Θo Signalled.Φ)) := historyOf (cfgOf (trace P P.init ts) (after P P.init ts)) (actOf (trace P P.init ts))

theorem bare_listed {P : Program (Θo Signalled.Φ) Empty} {ts : List (Nat × Obs)} : Lists (chart P 0 ts P.init) (bare P ts) := by
  obtain ⟨c₁, c₂, -⟩ := chart_lists (P := P) (ts := ts) (n := 0) (σ := P.init)
  exact ⟨fun i x => by have := c₁ i x; rwa [Nat.zero_add] at this, c₂⟩

/-- **Without another source, the omission violates C34.1**: the load observes the initial value 0, and no choice of `rf` and `mo` on the history without the initial write is consistent. With this write, the execution is one of `Exec_val(P)`. -/
theorem omitted_unsourced : ∃ ts, ExecVal loading (Ext.empty _) (side loading R₂) (grown R₂ loading (trace loading loading.init ts) (after loading loading.init ts)) ∧ (∃ r : (R₂.chronicle (bare loading ts)).Ev, traitAt R₂ _ r = some (.load 0 .acquire 0)) ∧ ∀ rf mo, ¬ (R₂.graph (bare loading ts) rf mo).EventConsistent := by
  refine ⟨[(0, .none), (0, .none), (0, .val 0)], valued_trace (flagging_formed _) (runs_run (runs_any .raw (by decide +kernel))) (by decide +kernel), ?_⟩
  have h : Bears R₂ (chart loading 0 [(0, .none), (0, .none), (0, .val 0)] loading.init) 2 0 0 (.load 0 .acquire 0) ∧ modifies R₂ (chart loading 0 [(0, .none), (0, .none), (0, .val 0)] loading.init) 0 = [] := by decide +kernel
  obtain ⟨r, -, tr, -⟩ := h.1.event bare_listed (fun _ _ => False) (fun _ _ => False)
  exact ⟨⟨r, tr⟩, unsourced bare_listed tr rfl (by rw [h.2]; nofun)⟩

/-- **With another write of the same value, C34.1 alone does not see the omission**: the load can read the store, and a graph on the history without the initial write is consistent, with a finite causal past. The history is still none of the program: `Records` asks for the initial write. -/
theorem omitted_unseen : ∃ ts, (∃ r : (R₂.chronicle (bare restoring ts)).Ev, traitAt R₂ _ r = some (.load 0 .acquire 0)) ∧ (((R₂.chronicle (bare restoring ts)).last R₂.bytes).EventConsistent ∧ ((R₂.chronicle (bare restoring ts)).last R₂.bytes).FiniteCausalPast) ∧ ∀ t cfg acts, ¬ Records restoring t cfg acts fun _ => none := by
  refine ⟨[(0, .none), (0, .none), (0, .none), (0, .none), (0, .none), (0, .val 0)], ?_⟩
  have h : Bears R₂ (chart restoring 0 [(0, .none), (0, .none), (0, .none), (0, .none), (0, .none), (0, .val 0)] restoring.init) 5 0 0 (.load 0 .acquire 0) ∧ FedIn R₂ (fun _ => none) (chart restoring 0 [(0, .none), (0, .none), (0, .none), (0, .none), (0, .none), (0, .val 0)] restoring.init) := by decide +kernel
  obtain ⟨r, -, tr, -⟩ := h.1.event bare_listed (fun _ _ => False) (fun _ _ => False)
  have hr : Runs restoring .raw restoring.init [(0, .none), (0, .none), (0, .none), (0, .none), (0, .none), (0, .val 0)] := runs_any .raw (by decide +kernel)
  exact ⟨⟨r, tr⟩, (h.2.sources bare_listed).consistent (run_unfolding (flagging_formed _) (runs_run hr)), fun t cfg acts => Records.unfounded (by decide) nofun⟩

end Ern.Corpus.ControlFlow.Sources
