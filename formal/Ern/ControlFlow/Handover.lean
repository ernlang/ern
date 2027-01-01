import Ern.ControlFlow.Controlled
import Ern.ControlFlow.Eventful

/-!
# An acquisition reads the last disposal of its lock (B7.19–21; B7.28; P37; S2 C16–C18, C31, C34, C48, C49)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.19–21, B7.28 and P37, and `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C31, C34, C48 and C49. The graph has any `rf` and any `mo`, a source to come included; `mo` follows the protocol on each controller (`Linear`), and nothing is said of the other modifications.

* `Enacted`: a recorded pre-execution of the typed machine, for an accepted program of the fragment, with such a graph, consistent and with a finite causal past;
* `mod_access`: each modification of a unit is a write access of the request of its producer, or an initial write; `controller_event`: an operation of a lock has one access, on its controller;
* `Enacted.between`: a modification between the disposal and the acquisition for `mo` comes from the past or from the future of the two entries, outside the protocol;
* `Enacted.reads`: **the acquisition reads the disposal**, where nothing reads from its own future;
* `Enacted.conveyed`, `Enacted.disposed`: **the order of the history is in `hb`, at its exact ends**. A source to come would give an infinite causal past.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

theorem trait_acc {e : (ρ.chronicle H).Ev} {t : Trait} (ht : traitAt ρ H e = some t) : (ρ.graph H rf mo).acc? e = accOf (ρ.mark t) := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event e
  rw [traitAt_some hx hk] at ht
  exact acc_of (by rw [← Option.some.inj ht]; exact congrArg Event.attrs he)

theorem hb_past {G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat} {a b : (ρ.chronicle H).Ev} (h : G.HB a b) : Relation.TransGen G.PoSwRf a b := by
  induction h with
  | single h => exact .single (h.elim .inl fun h => .inr (.inl h))
  | tail _ h ih => exact ih.tail (h.elim .inl fun h => .inr (.inl h))

theorem acc_mod {e : (ρ.chronicle H).Ev} {u : Nat} {o : MemOrder} {k : UKind Nat} (h : (ρ.graph H rf mo).acc? e = some (.atomic u o k)) (hk : k.kind.Writes) : (ρ.graph H rf mo).ModOn e u :=
  ⟨by unfold Graph.unitOf; rw [h], k.kind, by unfold Graph.kind?; rw [h], hk⟩

/-- An event that designates a unit is an access to this leaf (S2 C31, C38). -/
theorem unit_leaf {e : (ρ.chronicle H).Ev} {u : Nat} (h : (ρ.graph H rf mo).unitOf e = some u) : ∃ t, traitAt ρ H e = some t ∧ t.leaf = some u := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  have ht := traitAt_some (ρ := ρ) hx hk
  have hacc := trait_acc (rf := rf) (mo := mo) ht
  refine ⟨_, ht, ?_⟩
  have hne : accOf (ρ.mark (ρ.events x)[e.2.1].2) ≠ none := fun hn => by
    unfold Graph.unitOf at h; rw [hacc, hn] at h; cases h
  obtain ⟨l, k, ord, hl, hc⟩ := mark_acc hne
  exact (access_attrs (rf := rf) (mo := mo) ht hc).2.2.2 u h

/-- **A modification of a unit is an access that writes, for the request of its producer, or an initial write** (B1.6; S2 C31). -/
theorem mod_access (h : Unfolding H s) (hρ : ρ.Lawful) (hat : ∀ i x, H i = some x → ∀ op, x.source.2.1 = .mutex op → ∀ u, controllerAt Θ.L (s i).S op.value.2 = some u → AtomicLeaf Θ.ks u) {e : (ρ.chronicle H).Ev} {u : Nat} (hm : (ρ.graph H rf mo).ModOn e u) :
    (∃ x, Accessing ρ H s rf mo e u x ∧ x.source.2.1.Writes (s e.1) u) ∨ Opening ρ H e := by
  obtain ⟨t, ht, hl⟩ := unit_leaf hm.1
  exact (h.accesses (rf := rf) (mo := mo) hρ hat ht hl).imp_left fun ⟨x, hx⟩ => ⟨x, hx, hx.writes hm.2⟩

/-- An event is one of the context that acts at its entry, or the first one of the context that this entry creates (S2 C28). -/
theorem event_acts (h : Unfolding H s) {e : (ρ.chronicle H).Ev} {x : Happening Θ} (hx : H e.1 = some x) : (ρ.graph H rf mo).ctx e = x.source.1 ∨ (ρ.graph H rf mo).ctx e = (s e.1).S.C.length := by
  obtain ⟨x', hx', hk, -⟩ := Realization.event e
  cases hx.symm.trans hx'
  rw [graph_ctx (rf := rf) (mo := mo) hx hk]
  have hm := List.getElem_mem hk
  generalize (ρ.events x)[e.2.1] = z at hm
  cases x with
  | initial ws st => obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show z ∈ (ws.filter fun w => decide (ρ.Material w.1)).map fun w => (0, Trait.write w.1 w.2) from hm); exact .inl rfl
  | tried c d v st => obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show z ∈ (ρ.tests st d v).map (c, ·) from hm); exact .inl rfl
  | begun c d o st st' n => obtain ⟨m, -, rfl⟩ := List.mem_map.1 (show z ∈ ((ρ.beat c st st' d o).before.take n).map (c, ·) from hm); exact .inl rfl
  | done c d o st st' =>
    rcases List.mem_append.1 (show z ∈ (ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n)) from hm) with hm | hm
    · obtain ⟨m, -, rfl⟩ := List.mem_map.1 hm; exact .inl rfl
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 hm
      refine .inr ?_
      rw [← (h.done _ _ _ _ _ _ hx).1]
      cases d <;> first | exact (List.mem_singleton.1 hn) | cases hn

/-- An attempt modifies no unit here (B7.23–25; S2 C31). -/
theorem mod_tried {e : (ρ.chronicle H).Ev} {u c v : Nat} {d : Demand Θ} {st : Shared} (hx : H e.1 = some (.tried c d v st)) : ¬ (ρ.graph H rf mo).ModOn e u := fun hm => by
  obtain ⟨x, hx₁, hk, -⟩ := Realization.event e
  cases hx.symm.trans hx₁
  have ht := traitAt_some (ρ := ρ) hx hk
  obtain ⟨m, hm', e₀⟩ := List.mem_map.1 (show _ ∈ (ρ.tests st d v).map (c, ·) from List.getElem_mem hk)
  obtain ⟨l, o, rfl, -⟩ := ρ.loads st d v m hm'
  obtain ⟨k, hk', hw⟩ := hm.2
  have := (access_attrs (rf := rf) (mo := mo) ht (k := .read) (ord := some o) (by rw [← e₀]; rfl)).1
  rw [this] at hk'; cases hk'; exact hw

/-- **An operation of a lock has one access, on its controller** (S2 C48): its main event. An interrupted one has none. -/
theorem controller_event {e e' : (ρ.chronicle H).Ev} {x : Happening Θ} {op : MutexOp (Nat × Nat)} {t t' : Trait} (hx : H e.1 = some x) (hd : ∀ c v st, x ≠ .tried c (.mutex op) v st) (hop : x.source.2.1 = .mutex op) (he : e'.1 = e.1) (ht : traitAt ρ H e = some t) (ht' : traitAt ρ H e' = some t') (hl : t.leaf ≠ none) (hl' : t'.leaf ≠ none) :
    e = e' ∧ ∃ c o st st', x = .done c (.mutex op) o st st' := by
  obtain ⟨x₁, hx₁, hk, -⟩ := Realization.event e
  obtain ⟨x₂, hx₂, hk', -⟩ := Realization.event e'
  cases hx.symm.trans hx₁
  rw [he] at hx₂; cases hx.symm.trans hx₂
  rw [traitAt_some hx hk] at ht
  rw [traitAt_some (e := e') (by rw [he]; exact hx) hk'] at ht'
  cases ht; cases ht'
  -- the only position with a leaf
  have only : ∀ {l : List (Nat × Trait)} {n : Nat}, (∀ k z, l[k]? = some z → z.2.leaf ≠ none → k = n) → ρ.events x = l → e.2.1 = n ∧ e'.2.1 = n := fun hn e₀ =>
    ⟨hn _ _ (by rw [← e₀]; exact List.getElem?_eq_getElem hk) hl, hn _ _ (by rw [← e₀]; exact List.getElem?_eq_getElem hk') hl'⟩
  have pos₀ : ∀ {z₀ : Nat × Trait} {l : List (Nat × Trait)}, (∀ z ∈ l, z.2.leaf = none) → ∀ k z, (z₀ :: l)[k]? = some z → z.2.leaf ≠ none → k = 0 := fun h k z hz hn => by
    cases k with
    | zero => rfl
    | succ k => exact absurd (h z (List.mem_of_getElem? (by simpa using hz))) hn
  have posₙ : ∀ {z₀ z₁ : Nat × Trait}, z₁.2.leaf = none → ∀ k z, [z₀, z₁][k]? = some z → z.2.leaf ≠ none → k = 0 := fun h k z hz hn => by
    match k with
    | 0 => rfl
    | 1 => cases hz; exact absurd h hn
    | k + 2 => cases hz
  have pos₁ : ∀ {z₀ z₁ : Nat × Trait}, z₀.2.leaf = none → ∀ k z, [z₀, z₁][k]? = some z → z.2.leaf ≠ none → k = 1 := fun h k z hz hn => by
    match k with
    | 0 => cases hz; exact absurd h hn
    | 1 => rfl
    | k + 2 => cases hz
  cases x with
  | initial => cases hop
  | tried c d v st => cases hop; exact absurd rfl (hd c v st)
  | begun c d o st st' n =>
    exfalso
    cases hop
    have hm := List.getElem_mem hk
    obtain ⟨m, hm, e₀⟩ := List.mem_map.1 (show _ ∈ ((ρ.beat c st st' (.mutex op) o).before.take n).map (c, ·) from hm)
    rw [← e₀] at hl
    refine hl ?_
    have hm := List.mem_of_mem_take hm
    cases op with
    | create | acquire | recover => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> cases hm
    | unlock => unfold Realization.beat at hm; dsimp only at hm; split at hm <;> first | (cases List.mem_singleton.1 hm; rfl) | cases hm
  | done c d o st st' =>
    cases hop
    refine ⟨?_, c, o, st, st', rfl⟩
    have ev : ∀ {B : Beat}, ρ.beat c st st' (.mutex op) o = B → ρ.events (.done c (.mutex op) o st st') = B.all.map (c, ·) := fun {B} h => by
      subst h; exact List.append_nil _
    obtain ⟨n, h₁, h₂⟩ : ∃ n, e.2.1 = n ∧ e'.2.1 = n := by
      cases hu : controllerAt Θ.L st.S op.value.2 with
      | none =>
        have : ∃ t : Trait, t.leaf = none ∧ ρ.beat c st st' (.mutex op) o = { main := t } := by
          cases op <;> simp only [MutexOp.value] at hu <;> first
            | (refine ⟨.marker, rfl, ?_⟩; unfold Realization.beat; dsimp only; rw [hu]; done)
            | (refine ⟨.loss, rfl, ?_⟩; unfold Realization.beat; dsimp only; rw [hu]; done)
        obtain ⟨t, ht, hb⟩ := this
        exact ⟨0, only (l := [(c, t)]) (pos₀ nofun) ((ev hb).trans rfl)⟩
      | some u =>
        cases op with
        | create m => exact ⟨0, only (l := [(c, .write u ρ.free), (c, .loss)]) (posₙ rfl) ((ev (B := { main := .write u ρ.free, after := [.loss] }) (by simp only [MutexOp.value] at hu; unfold Realization.beat; dsimp only; rw [hu])).trans rfl)⟩
        | acquire m sh => exact ⟨0, only (l := [(c, .update u ρ.orders.acq ρ.free ρ.busy), (c, .marker)]) (pos₀ fun z hz => by cases List.mem_singleton.1 hz; rfl) ((ev (B := { main := .update u ρ.orders.acq ρ.free ρ.busy, after := [.marker] }) (by simp only [MutexOp.value] at hu; unfold Realization.beat; dsimp only; rw [hu])).trans rfl)⟩
        | unlock m g => exact ⟨1, only (l := [(c, .loss), (c, .store u ρ.orders.rel ρ.free)]) (pos₁ rfl) ((ev (B := { before := [.loss], main := .store u ρ.orders.rel ρ.free }) (by simp only [MutexOp.value] at hu; unfold Realization.beat; dsimp only; rw [hu])).trans rfl)⟩
        | recover m => exact ⟨0, only (l := [(c, .store u ρ.orders.reset ρ.free)]) (pos₀ nofun) ((ev (B := { main := .store u ρ.orders.reset ρ.free }) (by simp only [MutexOp.value] at hu; unfold Realization.beat; dsimp only; rw [hu])).trans rfl)⟩
    exact ev_ext he.symm (h₁.trans h₂.symm)

end

/-! ## An execution with its graph -/

section
variable {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {ρ : Realization Θ} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop}

/-- **An execution of an accepted program of the fragment, with a corresponding graph** (B1.8; B8.4, point 4): what an element of `Exec_type(P)` gives, with the contracts of others. Nothing is said of the source of a value. -/
structure Enacted (Γ : Judging Θ) (P : Program Θ Empty) (B : Bounds) (t : Trace Θ Empty) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (ρ : Realization Θ) (rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop) : Prop where
  accepted : Accepted Γ P
  fragment : Fragment B P
  blind : Blind Θ
  excludes : Excludes Θ
  lawful : ρ.Lawful
  run : Progress P (Ext.empty Θ) .typed P.init t
  records : Records P t cfg acts more
  consistent : (ρ.graph (annals cfg acts more) rf mo).EventConsistent
  past : (ρ.graph (annals cfg acts more) rf mo).FiniteCausalPast
  linear : Linear ρ (annals cfg acts more) mo

namespace Enacted

theorem unfolding (E : Enacted Γ P B t cfg acts more ρ rf mo) : Unfolding (annals cfg acts more) fun i => (cfg i).st := E.records.unfolding E.accepted.contract E.run

theorem unrolled (E : Enacted Γ P B t cfg acts more ρ rf mo) : Unrolled P cfg acts more := E.records.unrolled E.accepted.contract E.run

theorem moored (E : Enacted Γ P B t cfg acts more ρ rf mo) (k : Nat) : Moored Θ (cfg k).st := (E.unrolled.arrives k).moored E.accepted E.fragment

theorem sound (E : Enacted Γ P B t cfg acts more ρ rf mo) (k : Nat) : Soundly Γ P B (cfg k) := (E.unrolled.arrives k).soundly E.accepted E.fragment

theorem controls (E : Enacted Γ P B t cfg acts more ρ rf mo) : ∀ i x, annals cfg acts more i = some x → ∀ op, x.source.2.1 = .mutex op → ∀ u, controllerAt Θ.L (cfg i).st.S op.value.2 = some u → AtomicLeaf Θ.ks u := fun _ _ hx op hop u hu => (E.records.controls E.accepted E.fragment E.run hx op hop u hu).1

/-- Each access event, with its producer; or it is an initial write (B1.6). -/
theorem accesses (E : Enacted Γ P B t cfg acts more ρ rf mo) {a : (ρ.chronicle (annals cfg acts more)).Ev} {t : Trait} {l : Nat} (ha : traitAt ρ (annals cfg acts more) a = some t) (hl : t.leaf = some l) : (∃ x, Accessing ρ (annals cfg acts more) (fun i => (cfg i).st) rf mo a l x) ∨ Opening ρ (annals cfg acts more) a :=
  E.unfolding.accesses E.lawful E.controls ha hl

/-- **An event of an entry where the initial context is alone comes before each later event** (B7.26; S2 C4, C32.2): in the same context, or through the creation of the other one, which the initial context makes. -/
theorem alone_first (E : Enacted Γ P B t cfg acts more ρ rf mo) {a b : (ρ.chronicle (annals cfg acts more)).Ev} (hC : (cfg a.1).st.S.C.length = 1) (h₀ : (ρ.graph (annals cfg acts more) rf mo).ctx a = 0) (hab : a.1 < b.1) : (ρ.graph (annals cfg acts more) rf mo).HB a b := by
  have hU := E.unfolding
  by_cases hb : (ρ.graph (annals cfg acts more) rf mo).ctx b = 0
  · exact .single (.inl ⟨h₀.trans hb.symm, .inl hab⟩)
  -- the creation of the other context
  obtain ⟨k, a', ps, sh, vs, o, h₁, h₂, h₃⟩ : ∃ k a' ps sh vs o, a.1 ≤ k ∧ annals cfg acts more k = some (.done a' (.launch ps sh vs) o (cfg k).st (cfg (k + 1)).st) ∧ (cfg k).st.S.C.length = (ρ.graph (annals cfg acts more) rf mo).ctx b := by
    rcases event_context hU b with hl | ⟨h₁, -, c, ps, sh, vs, o, h₂⟩
    · obtain ⟨k, a', ps, sh, vs, o, g₁, -, g₂, g₃⟩ := hU.creation (Nat.le_of_lt hab) (Nat.lt_of_not_le fun h' => not_live_of_ge h' hl) (by show (cfg a.1).st.S.C.length ≤ _; rw [hC]; exact Nat.pos_of_ne_zero hb)
      exact ⟨k, a', ps, sh, vs, o, g₁, g₂, g₃⟩
    · exact ⟨b.1, c, ps, sh, vs, o, Nat.le_of_lt hab, h₂, h₁.symm⟩
  -- it is one of the initial context
  have ha' : a' = 0 := by
    obtain ⟨-, -, q, hq, hr⟩ := E.records.pending E.accepted.contract E.run h₂
    by_cases hk : 2 ≤ (cfg k).st.S.C.length
    · exact ((E.sound k).plain E.fragment hk hq hr).2.2.2.2.1 (.inl trivial)
    · have hl := ((E.sound k).live a').1 (by show (cfg k).Q a' ≠ none; rw [show (cfg k).Q a' = some q from hq]; nofun)
      have := Nat.lt_of_not_le fun h' => not_live_of_ge h' hl
      omega
  subst ha'
  exact hb_launch hU h₂ h₀ h₁ h₃.symm

section
variable {i j e u : Nat}

/-- **The state of a lock between two entries that use it** (B7.19–21; S2 C12, C21): it is live, with the same controller. -/
theorem holds (E : Enacted Γ P B t cfg acts more ρ rf mo) {m m' : Nat} (hi : lockAt Θ.L (cfg i).st.S (cfg i).st.L.reg m = some e) (hu : controllerAt Θ.L (cfg i).st.S m = some u) (hj : lockAt Θ.L (cfg j).st.S (cfg j).st.L.reg m' = some e) {k : Nat} (hik : i ≤ k) (hkj : k ≤ j) :
    ∃ y, (cfg k).st.L.reg[e]? = some y ∧ y.Live (cfg k).st.S ∧ ControlOf Θ.L (cfg k).st.S y = some u ∧ ∃ q, HeldBy (cfg k).st.S y.guarded q := by
  have hun := E.unrolled
  obtain ⟨y, hy, hg⟩ := lockAt_some hi
  obtain ⟨y', hy', hg'⟩ := lockAt_some hj
  obtain ⟨q, -, hq⟩ := guard_slot hg
  obtain ⟨q', -, hq'⟩ := guard_slot hg'
  obtain ⟨y₁, h₁, g₁⟩ := hun.registered hik hy
  obtain ⟨y₂, h₂, g₂⟩ := hun.registered hkj h₁
  cases Option.some.inj (h₂.symm.trans hy')
  have hlt := ((syncState_part.1 (E.sound k).library.1).1.1.1 y₁ (List.mem_of_getElem? h₁)).bound
  have hv : y₁.Live (cfg k).st.S := hun.active_back hkj hlt (by obtain ⟨z, hz, za, -, -⟩ := hq'; exact ⟨z, by rw [← g₂]; exact hz, za⟩)
  obtain ⟨-, g₃, g₄⟩ := hun.control_fixed E.accepted E.fragment hik hy ⟨q, hq⟩ h₁ hv
  exact ⟨y₁, h₁, hv, g₃.trans ((controller_of hg).trans hu), g₄⟩

/-- **Where a modification of the controller comes from, if `mo` puts it between a disposal and the next acquisition** (B7.19–21; B7.28; S2 C22.4, C31, C34, C48): it is outside the protocol, and later in the history. An operation of a lock on this controller is in the order of the protocol, and is one on this lock; no other request writes the controller of a live lock; and before the registration, the initial context is alone. -/
theorem between (E : Enacted Γ P B t cfg acts more ρ rf mo) (hi : Relinquishes (annals cfg acts more) i e u) (hj : Seizes (annals cfg acts more) j e u) (hij : i < j) (hno : ∀ k, i < k → k < j → ∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u')
    {p w q : (ρ.chronicle (annals cfg acts more)).Ev} (hp : p.1 = i) (hpm : (ρ.graph (annals cfg acts more) rf mo).ModOn p u) (hq : q.1 = j) (hqm : (ρ.graph (annals cfg acts more) rf mo).ModOn q u) (h₁ : mo p w) (h₂ : mo w q) :
    ∃ x, annals cfg acts more w.1 = some x ∧ (∀ op, x.source.2.1 ≠ .mutex op) ∧ x.source.2.1.Touches (cfg w.1).st u ∧ x.source.2.1.Writes (cfg w.1).st u ∧ u < (cfg (w.1 + 1)).st.S.P.length ∧ (ρ.graph (annals cfg acts more) rf mo).ctx w = x.source.1 ∧ j < w.1 := by
  have hU := E.unfolding
  have hun := E.unrolled
  obtain ⟨c, op, o, st, st', hHi, hop, hli, hui⟩ := hi
  obtain ⟨-, rfl, -⟩ := hun.logged _ _ _ _ _ _ hHi
  obtain ⟨c', m, sh, o', st₁, st₁', hHj, hlj, huj⟩ := hj
  obtain ⟨-, rfl, -⟩ := hun.logged _ _ _ _ _ _ hHj
  obtain ⟨hmod, htot⟩ := E.consistent.2.1
  obtain ⟨hirr, htr, -⟩ := htot u
  have hwm : (ρ.graph (annals cfg acts more) rf mo).ModOn w u := by
    obtain ⟨u', g₁, g₂⟩ := hmod _ _ h₁
    cases Chronicle.unit_unique hpm.1 g₁.1; exact g₂
  rcases (mod_access hU E.lawful E.controls hwm).symm with ⟨ws, st, hop⟩ | ⟨x, hx, hxw⟩
  · -- an initial write is before the disposal
    exfalso
    have hp₀ : p.1 ≠ 0 := fun h₀ => by rw [← (hU.initial _ _ _ hop).1] at h₀; rw [← h₀, hp, hHi] at hop; cases hop
    exact E.consistent.2.2.2.1 _ _ (hU.opens_first hop hp₀) (.inr (.single (.inr (.inl h₁))))
  have hui' : u < (cfg i).st.S.P.length := (mem_kids.1 (List.mem_of_getElem? hui)).1
  obtain ⟨tp, htp, hlp⟩ := unit_leaf hpm.1
  obtain ⟨tq, htq, hlq⟩ := unit_leaf hqm.1
  obtain ⟨tw, htw, hlw⟩ := unit_leaf hwm.1
  have hopc : ∀ m, op ≠ .create m := by rintro m rfl; rcases hop with ⟨_, _, e⟩ | ⟨_, e⟩ <;> cases e
  have hwp : w ≠ p := fun e => hirr p hpm (e ▸ h₁)
  have hwq : w ≠ q := fun e => hirr q hqm (e ▸ h₂)
  obtain ⟨-, -, qx, hqx, hrx⟩ := E.records.pending E.accepted.contract E.run hx.entry
  have hsk := E.sound w.1
  have hactive : ∀ {k y}, k ≤ i → (cfg k).st.L.reg[e]? = some y → y.Live (cfg k).st.S := fun {k y} hk hy => by
    obtain ⟨y', hy', hg'⟩ := lockAt_some hli
    obtain ⟨q', -, z, hz, za, -, -⟩ := guard_slot hg'
    obtain ⟨y₂, h₂, g₂⟩ := hun.registered hk hy
    cases Option.some.inj (h₂.symm.trans hy')
    exact hun.active_back hk ((syncState_part.1 (E.sound k).library.1).1.1.1 y (List.mem_of_getElem? hy)).bound ⟨z, by rw [← g₂]; exact hz, za⟩
  by_cases hmx : ∃ op', x.source.2.1 = .mutex op'
  · -- the order of the protocol
    exfalso
    obtain ⟨op', hop'⟩ := hmx
    obtain ⟨-, c₁, o₁, s₁, s₁', rfl⟩ := controller_event (e := w) (e' := w) hx.entry (by rintro c v st rfl; exact mod_tried hx.entry hwm) hop' rfl htw htw (by rw [hlw]; nofun) (by rw [hlw]; nofun)
    obtain ⟨-, rfl, -⟩ := hun.logged _ _ _ _ _ _ hx.entry
    have huw : controllerAt Θ.L (cfg w.1).st.S op'.value.2 = some u := hx.touches
    have onP : OnController ρ (annals cfg acts more) p u := ⟨c, op, o, _, _, by rw [hp]; exact hHi, hui, hpm⟩
    have onQ : OnController ρ (annals cfg acts more) q u := ⟨c', _, o', _, _, by rw [hq]; exact hHj, huj, hqm⟩
    have onW : OnController ρ (annals cfg acts more) w u := ⟨c₁, op', o₁, _, _, hx.entry, huw, hwm⟩
    have hpw : (ρ.chronicle (annals cfg acts more)).Before p w := (Chronicle.Before.total (Ne.symm hwp)).resolve_right fun hb => hirr p hpm (htr _ _ _ hpm hwm hpm h₁ (E.linear _ _ _ onW onP hb))
    have hwq' : (ρ.chronicle (annals cfg acts more)).Before w q := (Chronicle.Before.total hwq).resolve_right fun hb => hirr w hwm (htr _ _ _ hwm hqm hwm h₂ (E.linear _ _ _ onQ onW hb))
    have hiw : i < w.1 := by
      rcases hpw with h | ⟨h, -⟩
      · rwa [hp] at h
      · exact absurd (controller_event (e := p) (e' := w) (x := .done c (.mutex op) o _ _) (by rw [hp]; exact hHi) (fun _ _ _ => nofun) rfl h.symm htp htw (by rw [hlp]; nofun) (by rw [hlw]; nofun)).1 (Ne.symm hwp)
    have hwj : w.1 < j := by
      rcases hwq' with h | ⟨h, -⟩
      · rwa [hq] at h
      · exact absurd (controller_event (e := q) (e' := w) (x := .done c' _ o' _ _) (by rw [hq]; exact hHj) (fun _ _ _ => nofun) rfl h htq htw (by rw [hlq]; nofun) (by rw [hlw]; nofun)).1 (Ne.symm hwq)
    obtain ⟨y, hy, hv, hcy, hqy⟩ := E.holds hli hui hlj (Nat.le_of_lt hiw) (Nat.le_of_lt hwj)
    have huniq : ∀ {k e₂ y y₂}, (cfg k).st.L.reg[e]? = some y → (cfg k).st.L.reg[e₂]? = some y₂ → y.Live (cfg k).st.S → y₂.Live (cfg k).st.S → ControlOf Θ.L (cfg k).st.S y = some u → ControlOf Θ.L (cfg k).st.S y₂ = some u → e = e₂ := fun {k e₂ y y₂} h₁ h₂ h₃ h₄ h₅ h₆ =>
      (syncState_part.1 (E.sound k).library.1).1.2.1 e e₂ y y₂ u h₁ h₂ h₃ h₄ h₅ h₆
    by_cases hcr : ∃ m', op' = .create m'
    · -- a second registration would give two locks to one controller
      obtain ⟨m', rfl⟩ := hcr
      obtain ⟨y', hy', hv', hcy', -⟩ := E.holds hli hui hlj (Nat.le_succ_of_le (Nat.le_of_lt hiw)) (show w.1 + 1 ≤ j from hwj)
      obtain ⟨-, e₁, -, w', hs⟩ := hU.done _ _ _ _ _ _ hx.entry
      subst e₁
      have hS : (cfg (w.1 + 1)).st.S = (cfg w.1).st.S := (kout_ok hs.1 hs.2.2.1).2.2.2
      have hL : (cfg (w.1 + 1)).st.L.reg = (match guardOf Θ.L (cfg w.1).st.S m'.2 with | some g => (⟨(cfg w.1).st.L.reg ++ [(⟨g, none⟩ : SyncEntry)], (cfg w.1).st.L.ar⟩ : Admin) | none => (cfg w.1).st.L).reg := congrArg Admin.reg hs.2.2.2.2.1
      have hout := hs.2.2.1
      cases hg : guardOf Θ.L (cfg w.1).st.S m'.2 with
      | none =>
        replace hout : (match guardOf Θ.L (cfg w.1).st.S m'.2 with | some g => fun out => ∃ o, NewMutexOutcome Θ.ks.toK Θ.L (cfg w.1).st.L.ar (cfg w.1).st.S (cfg w.1).st.L.reg c₁ g o ∧ out = omap Prod.fst o | none => fun out => out = .reject : Outcome3 SC → Prop) (.ok (cfg (w.1 + 1)).st.S) := hout
        rw [hg] at hout; cases hout
      | some g =>
        rw [hg] at hL
        replace hL : (cfg (w.1 + 1)).st.L.reg = (cfg w.1).st.L.reg ++ [(⟨g, none⟩ : SyncEntry)] := hL
        obtain ⟨s, -, z, hz, za, -, -⟩ := guard_slot hg
        have := huniq (e₂ := (cfg w.1).st.L.reg.length) (y₂ := ⟨g, none⟩) hy' (by rw [hL, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl) hv' (by rw [hS]; exact ⟨z, hz, za⟩) hcy' (by rw [hS]; exact (controller_of (e := ⟨g, none⟩) hg).trans huw)
        exact absurd (lt_of_getElem? hy) (by omega)
    · obtain ⟨e₂, u₂, y₂, g₁, g₂, g₃, g₄⟩ := lock_controlled hsk hqx hrx fun m' e => hcr ⟨m', e⟩
      obtain ⟨s, -, z, hz, za, -, -⟩ := guard_slot g₄
      have he₂ := huniq hy g₃ hv ⟨z, hz, za⟩ hcy ((controller_of g₄).trans huw)
      subst he₂
      cases op' with
      | create m' => exact hcr ⟨m', rfl⟩
      | acquire m' sh' => exact (hno _ hiw hwj u).2 ⟨_, _, _, _, _, _, hx.entry, g₁, huw⟩
      | unlock m' g' => exact (hno _ hiw hwj u).1 ⟨_, _, _, _, _, hx.entry, .inl ⟨_, _, rfl⟩, g₁, huw⟩
      | recover m' => exact (hno _ hiw hwj u).1 ⟨_, _, _, _, _, hx.entry, .inr ⟨_, rfl⟩, g₁, huw⟩
  · replace hmx : ∀ op, x.source.2.1 ≠ .mutex op := fun op h => hmx (Exists.intro op h)
    -- no other request writes the controller of a live lock
    have kept : ∀ {y}, (cfg w.1).st.L.reg[e]? = some y → y.Live (cfg w.1).st.S → ControlOf Θ.L (cfg w.1).st.S y = some u → u < (cfg w.1).st.S.P.length → False := fun {y} hy hv hc hlt => by
      obtain ⟨hm, hbg⟩ := (hun.arrives w.1).moorings E.accepted E.fragment
      have hb := hbg.resolve_right fun e' => by rw [e'] at hy; cases hy
      have hau := (hm y (List.mem_of_getElem? hy) _ (hun.held E.accepted E.fragment hy hv).choose_spec u hc).1
      refine controller_kept hsk.kernel (hsk.legal _ _ _ hqx hrx).1 hy hv hc hlt hmx (fun a s a' t e' hus => ?_) hx.touches hxw
      rw [e'] at hrx
      obtain ⟨hpre, -, hxf, -⟩ := (hsk.legal _ _ _ hqx hrx).1
      exact (sources_ordinary hsk.kernel.1.1.2 (transferPre_conveys hpre) hxf (fun l l' _ h₁ h₂ => (hsk.fixed E.fragment hb hqx hrx).carried ⟨a, s, a', t, rfl⟩ l l' h₁ h₂) u hus).1 hau
    have hmi : w.1 ≠ i := fun h => by have := hx.entry; rw [h, hHi] at this; cases this; exact hmx _ rfl
    have hmj : w.1 ≠ j := fun h => by have := hx.entry; rw [h, hHj] at this; cases this; exact hmx _ rfl
    rcases Nat.lt_or_ge i w.1 with hiw | hwi
    · have hlt := Nat.lt_of_lt_of_le hui' (hun.widens (Nat.le_of_lt hiw)).len
      rcases Nat.lt_or_ge w.1 j with hwj | hjw
      · obtain ⟨y, hy, hv, hcy, -⟩ := E.holds hli hui hlj (Nat.le_of_lt hiw) (Nat.le_of_lt hwj)
        exact (kept hy hv hcy hlt).elim
      · exact ⟨x, hx.entry, hmx, hx.touches, hxw, Nat.lt_of_lt_of_le hlt (hun.widens (Nat.le_succ _)).len, hx.ctx, by omega⟩
    · exfalso
      replace hwi : w.1 < i := by omega
      cases hy : (cfg w.1).st.L.reg[e]? with
      | some y =>
        have hv := hactive (Nat.le_of_lt hwi) hy
        obtain ⟨y', hy', hg'⟩ := lockAt_some hli
        obtain ⟨q', -, z, hz, za, -, -⟩ := guard_slot hg'
        obtain ⟨-, hc, -⟩ := hun.control_fixed E.accepted E.fragment (Nat.le_of_lt hwi) hy (hun.held E.accepted E.fragment hy hv) hy' ⟨z, hz, za⟩
        have hc : ControlOf Θ.L (cfg w.1).st.S y = some u := hc.symm.trans ((controller_of hg').trans hui)
        have hok := (syncState_part.1 hsk.library.1).1.1.1 y (List.mem_of_getElem? hy)
        have hctl := hok.control hv
        rw [show ControlOf Θ.L (cfg w.1).st.kern.1 y = some u from hc] at hctl
        exact kept hy hv hc hctl.1.lt
      | none =>
        -- the lock is not registered: no other context exists
        have hC : (cfg w.1).st.S.C.length = 1 := by
          have hl := Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hsk.live x.source.1).1 (by rw [hqx]; nofun))
          refine Classical.byContradiction fun hn => ?_
          have := congrArg (fun l : List Nat => l[e]?) (guards_past E.accepted E.fragment hun (j := w.1) (by omega) (Nat.le_of_lt hwi))
          obtain ⟨y', hy', -⟩ := lockAt_some hli
          simp only [List.getElem?_map, hy, hy'] at this; cases this
        have hl := Nat.lt_of_not_le fun h' => not_live_of_ge h' ((hsk.live x.source.1).1 (by rw [hqx]; nofun))
        have hb := E.alone_first (a := w) (b := p) hC (hx.ctx.trans (by omega)) (by omega)
        exact E.consistent.2.2.2.1 _ _ hb (.inr (.single (.inr (.inl h₁))))

end

/-- **What a disposal conveys to the next acquisition** (B7.28, third row; S2 C48, C49): each event of the context that acts at the entry `i`, up to it, comes before each event of the one that acts at `j`, from it on. -/
def Conveys (ρ : Realization Θ) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop) (i j : Nat) : Prop :=
  ∀ a b, a.1 ≤ i → doer acts more i = some ((ρ.graph (annals cfg acts more) rf mo).ctx a) → j ≤ b.1 → doer acts more j = some ((ρ.graph (annals cfg acts more) rf mo).ctx b) → (ρ.graph (annals cfg acts more) rf mo).HB a b

/-- The links of the locks that end at the entry `j` are conveyed. -/
def Served (ρ : Realization Θ) (cfg : Nat → Config (Ctl Θ Empty)) (acts : Nat → Option (Act Θ Empty)) (more : Nat → Option (Happening Θ)) (rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop) (j : Nat) : Prop :=
  ∀ i e u, Relinquishes (annals cfg acts more) i e u → Seizes (annals cfg acts more) j e u → i < j → (∀ k, i < k → k < j → ∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u') → Conveys ρ cfg acts more rf mo i j

/-- The first link of a path of the history. -/
theorem _root_.Ern.ControlFlow.Earlier.parted {who : Nat → Option Nat} {H : Nat → Option (Happening Θ)} {m k : Nat} (h : Earlier who H m k) : Tie who H m k ∨ ∃ m', Tie who H m m' ∧ Earlier who H m' k := by
  induction h with
  | single h => exact .inl h
  | tail h h' ih => exact .inr (ih.elim (fun h => ⟨_, h, .single h'⟩) fun ⟨m', g₁, g₂⟩ => ⟨m', g₁, g₂.tail h'⟩)

/-- **Along the order of the history, up to an event `w`** (B7.26–29; S2 C28, C32), if the links of the locks on the way are conveyed as soon as what they end at comes before `w`. -/
theorem along (E : Enacted Γ P B t cfg acts more ρ rf mo) {j k : Nat} {w : (ρ.chronicle (annals cfg acts more)).Ev} (hw : w.1 = k) (hwd : doer acts more k = some ((ρ.graph (annals cfg acts more) rf mo).ctx w)) (hk : Served ρ cfg acts more rf mo k)
    (hs : ∀ j', j < j' → (∀ q : (ρ.chronicle (annals cfg acts more)).Ev, q.1 = j' → doer acts more j' = some ((ρ.graph (annals cfg acts more) rf mo).ctx q) → (ρ.graph (annals cfg acts more) rf mo).HB q w) → Served ρ cfg acts more rf mo j') {m : Nat}
    (he : Earlier (doer acts more) (annals cfg acts more) m k) (hjm : j ≤ m) : ∀ a : (ρ.chronicle (annals cfg acts more)).Ev, a.1 ≤ m → doer acts more m = some ((ρ.graph (annals cfg acts more) rf mo).ctx a) → (ρ.graph (annals cfg acts more) rf mo).HB a w := by
  have hU := E.unfolding
  have hun := E.unrolled
  have acted : ∀ {i c d o st st'}, annals cfg acts more i = some (.done c d o st st') → doer acts more i = some c ∧ st = (cfg i).st ∧ st' = (cfg (i + 1)).st := fun h => by
    obtain ⟨⟨_, _, h'⟩, h₁, h₂⟩ := hun.logged _ _ _ _ _ _ h; exact ⟨hun.who _ _ h', h₁, h₂⟩
  obtain ⟨n, hn⟩ : ∃ n, k - m ≤ n := ⟨_, Nat.le_refl _⟩
  induction n generalizing m with
  | zero => have := he.lt; omega
  | succ n ih =>
  intro a ha had
  rcases he.parted with ht | ⟨m', ht, hr⟩
  · -- the last link
    cases ht with
    | own h hi hj =>
      rw [hi] at had; rw [hj] at hwd; cases had
      exact .single (.inl ⟨Option.some.inj hwd, .inl (by omega)⟩)
    | created h hi hj =>
      obtain ⟨h₁, rfl, rfl⟩ := acted hi
      rw [h₁] at had; rw [hj] at hwd
      exact hb_launch hU hi (Option.some.inj had).symm ha (Option.some.inj hwd).symm
    | completed h hi hj =>
      obtain ⟨h₁, rfl, rfl⟩ := acted hi
      obtain ⟨h₂, rfl, rfl⟩ := acted hj
      rw [h₁] at had; rw [h₂] at hwd
      exact hb_complete hU hi hj (Option.some.inj had).symm (Option.some.inj hwd).symm (Nat.le_of_eq hw.symm)
    | released h hi hj hn => exact hk _ _ _ hi hj h hn a w ha had (Nat.le_of_eq hw.symm) hwd
  · have hmm' : m < m' := by cases ht <;> assumption
    have ih := ih hr (by omega) (by omega)
    cases ht with
    | own h hi hj => rw [hi] at had; cases had; exact ih a (by omega) hj
    | created h hi hj =>
      obtain ⟨h₁, rfl, rfl⟩ := acted hi
      rw [h₁] at had
      obtain ⟨-, q, -, hq, -, hqc, -⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) hU hi rfl
      exact (hb_launch hU hi (Option.some.inj had).symm ha hqc).trans (ih q (by omega) (by rw [hj, hqc]))
    | completed h hi hj =>
      obtain ⟨h₁, rfl, rfl⟩ := acted hi
      obtain ⟨h₂, rfl, rfl⟩ := acted hj
      rw [h₁] at had
      obtain ⟨-, r, -, hr, -, hrc, -⟩ := restituted (rf := rf) (mo := mo) (ρ := ρ) hU hi hj
      exact (hb_complete hU hi hj (Option.some.inj had).symm hrc (Nat.le_of_eq hr.symm)).trans (ih r (by omega) (by rw [h₂, hrc]))
    | released h hi hj hn =>
      obtain ⟨c', mm, sh, o', st₁, st₁', hHj, hlj, huj⟩ := id hj
      obtain ⟨h₂, rfl, rfl⟩ := acted hHj
      -- the event of the acquisition
      obtain ⟨q, hq, hqc⟩ : ∃ q : (ρ.chronicle (annals cfg acts more)).Ev, q.1 = m' ∧ (ρ.graph (annals cfg acts more) rf mo).ctx q = c' := by
        have hlen : (ρ.beat c' (cfg m').st (cfg (m' + 1)).st (.mutex (.acquire mm sh)) o').before.length < (ρ.events (.done c' (.mutex (.acquire mm sh)) o' (cfg m').st (cfg (m' + 1)).st)).length := by
          show _ < ((Beat.all _).map _ ++ _).length
          unfold Beat.all; simp
        exact ⟨produced hHj _ hlen, rfl, (main_event (e := produced hHj _ hlen) hHj rfl).1⟩
      have hqw := ih q (Nat.le_of_eq hq) (by rw [h₂, hqc])
      exact (hs m' (by omega) (fun q' hq' hd' => ih q' (Nat.le_of_eq hq') hd') _ _ _ hi hj h hn a q ha had (Nat.le_of_eq hq.symm) (by rw [h₂, hqc])).trans hqw

/-- The event of a disposal: a release store of the available state, by the context that acts (S2 C17, C18, C48). -/
theorem disposal_event (E : Enacted Γ P B t cfg acts more ρ rf mo) {i e u : Nat} (hi : Relinquishes (annals cfg acts more) i e u) : ∃ p ord, p.1 = i ∧ ReleaseOrder ord ∧ (ρ.graph (annals cfg acts more) rf mo).acc? p = some (.atomic u ord (.write ρ.free)) ∧
    ∃ c op o, annals cfg acts more i = some (.done c (.mutex op) o (cfg i).st (cfg (i + 1)).st) ∧ doer acts more i = some c ∧ Disposes ρ op.value.2 (.mutex op) ord ∧ controllerAt Θ.L (cfg i).st.S op.value.2 = some u ∧ OnController ρ (annals cfg acts more) p u := by
  have hun := E.unrolled
  obtain ⟨c, op, o, st, st', hHi, hop, -, hui⟩ := hi
  obtain ⟨⟨_, _, hg⟩, rfl, rfl⟩ := hun.logged _ _ _ _ _ _ hHi
  obtain ⟨B, ord, hB, hd, hord⟩ : ∃ B ord, ρ.beat c (cfg i).st (cfg (i + 1)).st (.mutex op) o = { before := B, main := .store u ord ρ.free } ∧ Disposes ρ op.value.2 (.mutex op) ord ∧ ReleaseOrder ord := by
    rcases hop with ⟨m, g, rfl⟩ | ⟨m, rfl⟩ <;> simp only [MutexOp.value] at hui
    · exact ⟨[.loss], _, by unfold Realization.beat; dsimp only; rw [hui], .inl ⟨m.1, g, rfl, rfl⟩, E.lawful.releases⟩
    · exact ⟨[], _, by unfold Realization.beat; dsimp only; rw [hui], .inr ⟨m.1, rfl, rfl⟩, E.lawful.resets⟩
  have hlen : B.length < (ρ.events (.done c (.mutex op) o (cfg i).st (cfg (i + 1)).st)).length := by
    show _ < ((Beat.all _).map _ ++ _).length
    rw [hB]; unfold Beat.all; simp
  have hacc : (ρ.graph (annals cfg acts more) rf mo).acc? (produced hHi _ hlen) = some (.atomic u ord (.write ρ.free)) := by
    rw [trait_acc (main_trait (e := produced hHi _ hlen) hHi (by rw [hB]; rfl)), hB]; rfl
  exact ⟨_, ord, rfl, hord, hacc, c, op, o, hHi, hun.who _ _ hg, hd, hui, c, op, o, _, _, hHi, hui, acc_mod hacc trivial⟩

/-- The event of an acquisition: a read-modify-write from the available state, by the context that acts (S2 C16, C48). -/
theorem acquisition_event (E : Enacted Γ P B t cfg acts more ρ rf mo) {j e u : Nat} (hj : Seizes (annals cfg acts more) j e u) : ∃ q, q.1 = j ∧ (ρ.graph (annals cfg acts more) rf mo).acc? q = some (.atomic u ρ.orders.acq (.rmw ρ.free ρ.busy)) ∧
    ∃ c m sh o, annals cfg acts more j = some (.done c (.mutex (.acquire m sh)) o (cfg j).st (cfg (j + 1)).st) ∧ doer acts more j = some c ∧ controllerAt Θ.L (cfg j).st.S m.2 = some u ∧ OnController ρ (annals cfg acts more) q u := by
  have hun := E.unrolled
  obtain ⟨c, m, sh, o, st, st', hHj, -, huj⟩ := hj
  obtain ⟨⟨_, _, hg⟩, rfl, rfl⟩ := hun.logged _ _ _ _ _ _ hHj
  have hA : ρ.beat c (cfg j).st (cfg (j + 1)).st (.mutex (.acquire m sh)) o = { before := [], main := .update u ρ.orders.acq ρ.free ρ.busy, after := [.marker] } := by unfold Realization.beat; dsimp only; rw [huj]
  have hlen : 0 < (ρ.events (.done c (.mutex (.acquire m sh)) o (cfg j).st (cfg (j + 1)).st)).length := by
    show _ < ((Beat.all _).map _ ++ _).length
    rw [hA]; unfold Beat.all; simp
  have hacc : (ρ.graph (annals cfg acts more) rf mo).acc? (produced hHj _ hlen) = some (.atomic u ρ.orders.acq (.rmw ρ.free ρ.busy)) := by
    rw [trait_acc (main_trait (e := produced hHj _ hlen) hHj (by rw [hA]; rfl)), hA]; rfl
  exact ⟨_, rfl, hacc, c, m, sh, o, hHj, hun.who _ _ hg, huj, c, _, o, _, _, hHj, huj, acc_mod hacc trivial⟩

/-- **An acquisition reads the last disposal** (B7.19–21; B7.28, third row; S2 C16–C18, C31, C34, C48, C49), if each later step on the way to a write of the controller outside the protocol is ordered. -/
theorem reads_disposal (E : Enacted Γ P B t cfg acts more ρ rf mo) {i j e u : Nat} (hi : Relinquishes (annals cfg acts more) i e u) (hj : Seizes (annals cfg acts more) j e u) (hij : i < j) (hno : ∀ k, i < k → k < j → ∀ u', ¬ Relinquishes (annals cfg acts more) k e u' ∧ ¬ Seizes (annals cfg acts more) k e u')
    {p q : (ρ.chronicle (annals cfg acts more)).Ev} (hp : p.1 = i) (hpc : OnController ρ (annals cfg acts more) p u) (hq : q.1 = j) (hqa : (ρ.graph (annals cfg acts more) rf mo).acc? q = some (.atomic u ρ.orders.acq (.rmw ρ.free ρ.busy))) (hqc : OnController ρ (annals cfg acts more) q u)
    (hlate : ∀ w : (ρ.chronicle (annals cfg acts more)).Ev, rf w q → j < w.1 → doer acts more w.1 = some ((ρ.graph (annals cfg acts more) rf mo).ctx w) → (∀ e' u', ¬ Seizes (annals cfg acts more) w.1 e' u') → (doer acts more j = doer acts more w.1 ∨ Earlier (doer acts more) (annals cfg acts more) j w.1) → (ρ.graph (annals cfg acts more) rf mo).HB q w) : rf p q := by
  have hun := E.unrolled
  have hpm : (ρ.graph (annals cfg acts more) rf mo).ModOn p u := hpc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hqm : (ρ.graph (annals cfg acts more) rf mo).ModOn q u := hqc.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2
  have hrmw : (ρ.graph (annals cfg acts more) rf mo).IsRMW q := by unfold Graph.IsRMW Graph.kind?; rw [hqa]; rfl
  have hqr : (ρ.graph (annals cfg acts more) rf mo).ReadOn q u := ⟨hqm.1, .rmw, hrmw, trivial⟩
  obtain ⟨⟨w, hw⟩, -⟩ := E.consistent.1.2.1 q u hqr
  obtain ⟨hwq, him⟩ := E.consistent.2.2.1 w q hrmw ⟨_, _, _, hqa⟩ hw
  by_cases hwp : w = p
  · exact hwp ▸ hw
  exfalso
  have hpq : mo p q := E.linear _ _ _ hpc hqc (.inl (by omega))
  obtain ⟨hmod, htot⟩ := E.consistent.2.1
  have hwm : (ρ.graph (annals cfg acts more) rf mo).ModOn w u := by
    obtain ⟨u', g₁, g₂⟩ := hmod _ _ hwq
    cases Chronicle.unit_unique hqm.1 g₂.1; exact g₁
  have hpw : mo p w := ((htot u).2.2 p w hpm hwm (Ne.symm hwp)).resolve_right fun h => him p ⟨h, hpq⟩
  obtain ⟨x, hx, hmx, ht, hw', hl, hctx, hjw⟩ := E.between hi hj hij hno hp hpm hq hqm hpw hwq
  obtain ⟨-, wd, -⟩ := E.records.pending E.accepted.contract E.run hx
  obtain ⟨c, m, sh, o, st, st', hHj, -, huj⟩ := id hj
  obtain ⟨-, wj, -⟩ := E.records.pending E.accepted.contract E.run hHj
  obtain ⟨-, rfl, -⟩ := hun.logged _ _ _ _ _ _ hHj
  have hb := hlate w hw hjw (by rw [wd, hctx]) (fun e' u' ⟨_, _, _, _, _, _, h, _⟩ => by rw [hx] at h; cases h; exact hmx _ rfl) (by
    by_cases hc : c = x.source.1
    · exact .inl (by rw [wj, wd]; exact congrArg some hc)
    · exact .inr ((E.records.control_earlier E.accepted E.fragment E.blind E.run (x := .done c _ o _ _) hHj hx rfl (fun _ => nofun) huj hmx ht hw' hl hc).1 hjw))
  exact E.consistent.2.2.2.1 _ _ hb (.inr (.single (.inr (.inl hwq))))

/-- A modification has the context that acts at its entry, but for the initial writes. -/
theorem mod_ctx (E : Enacted Γ P B t cfg acts more ρ rf mo) {e : (ρ.chronicle (annals cfg acts more)).Ev} {u : Nat} (h : (ρ.graph (annals cfg acts more) rf mo).ModOn e u) (ho : ¬ Opening ρ (annals cfg acts more) e) : doer acts more e.1 = some ((ρ.graph (annals cfg acts more) rf mo).ctx e) := by
  obtain ⟨x, hx, -⟩ := (mod_access E.unfolding E.lawful E.controls h).resolve_right ho
  rw [hx.ctx]; exact (E.records.pending E.accepted.contract E.run hx.entry).2.1

/-- **Each link of a lock is conveyed by the graph** (B7.19–21; B7.28, third row; P35, P37; S2 C31–C34, C48, C49). A chain of acquisitions that would each read from a step to come would give one of them an infinite causal past. -/
theorem served (E : Enacted Γ P B t cfg acts more ρ rf mo) (j : Nat) : Served ρ cfg acts more rf mo j := by
  -- the claim, for the events before `q₀`, with a bound on their entries
  have claim : ∀ (q₀ : (ρ.chronicle (annals cfg acts more)).Ev) (M : Nat), (∀ q : (ρ.chronicle (annals cfg acts more)).Ev, q = q₀ ∨ Relation.TransGen (ρ.graph (annals cfg acts more) rf mo).PoSwRf q q₀ → q.1 < M) → ∀ n j, M ≤ n + j →
      (∀ (q : (ρ.chronicle (annals cfg acts more)).Ev) (u : Nat), q.1 = j → OnController ρ (annals cfg acts more) q u → q = q₀ ∨ Relation.TransGen (ρ.graph (annals cfg acts more) rf mo).PoSwRf q q₀) → Served ρ cfg acts more rf mo j := by
    intro q₀ M hM n
    induction n with
    | zero =>
      intro j hj hq i e u hi hs _ _
      obtain ⟨q, hq₁, -, -, -, -, -, -, -, -, hqc⟩ := E.acquisition_event hs
      have := hM q (hq q u hq₁ hqc)
      omega
    | succ n ih =>
      intro j hj hq i e u hi hs hij hno
      obtain ⟨p, ord, hp₁, hor, hpa, c, op, o, hHi, wi, hd, hui, hpc⟩ := E.disposal_event hi
      obtain ⟨q, hq₁, hqa, c', m, sh, o', hHj, wj, huj, hqc⟩ := E.acquisition_event hs
      have hqd := E.mod_ctx (acc_mod hqa trivial) hqc.apart
      have hqq := hq q u hq₁ hqc
      have hrf : rf p q := E.reads_disposal hi hs hij hno hp₁ hpc hq₁ hqa hqc fun w hw hjw hwd hns hc => by
        rcases hc with hc | hc
        · rw [← hq₁, hqd, hwd] at hc
          exact .single (.inl ⟨Option.some.inj hc, .inl (by omega)⟩)
        · refine E.along (w := w) rfl hwd (fun _ e' u' _ h => absurd h (hns e' u')) (fun j' hjj hq' => ih j' (by omega) fun q' u' h₁ h₂ => ?_) hc (Nat.le_refl _) q (Nat.le_of_eq hq₁) (hq₁ ▸ hqd)
          have h₂' := E.mod_ctx (rf := rf) (e := q') h₂.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2 h₂.apart
          have h₃ : Relation.TransGen (ρ.graph (annals cfg acts more) rf mo).PoSwRf q' q := (hb_past (hq' q' h₁ (h₁ ▸ h₂'))).tail (.inr (.inr hw))
          exact .inr (hqq.elim (fun h => h ▸ h₃) h₃.trans)
      intro a b ha had hb hbd
      rw [wi] at had; rw [wj] at hbd
      refine hb_disposed (s := fun i => (cfg i).st) hHi hd hor (m' := m.2) (v' := m.1) hHj E.lawful.acquires hui huj (x := p) (fun p' hp' hpa' => Or.inl ?_) (fun q' hq' hqa' => ?_) (Option.some.inj had).symm ha (Option.some.inj hbd).symm hb
      · obtain ⟨t₁, h₁, h₂⟩ := unit_leaf (acc_mod hpa trivial).1
        obtain ⟨t₂, h₃, h₄⟩ := unit_leaf (acc_mod hpa' trivial).1
        exact (controller_event (e := p) (e' := p') (x := .done c (.mutex op) o _ _) (by rw [hp₁]; exact hHi) (fun _ _ _ => nofun) rfl (hp'.trans hp₁.symm) h₁ h₃ (by rw [h₂]; nofun) (by rw [h₄]; nofun)).1
      · obtain ⟨t₁, h₁, h₂⟩ := unit_leaf (acc_mod hqa trivial).1
        obtain ⟨t₂, h₃, h₄⟩ := unit_leaf (acc_mod hqa' trivial).1
        rw [← (controller_event (e := q) (e' := q') (x := .done c' _ o' _ _) (by rw [hq₁]; exact hHj) (fun _ _ _ => nofun) rfl (hq'.trans hq₁.symm) h₁ h₃ (by rw [h₂]; nofun) (by rw [h₄]; nofun)).1]
        exact hrf
  intro i e u hi hs hij hno
  obtain ⟨q₀, hq₁, hqa, c', m, sh, o', hHj, wj, -, hqc⟩ := E.acquisition_event hs
  obtain ⟨l, hl⟩ := E.past q₀
  -- a bound on the entries of the causal past
  obtain ⟨M, hM₀, hM⟩ : ∃ M, q₀.1 < M ∧ ∀ q ∈ l, q.1 < M := by
    clear hl
    induction l with
    | nil => exact ⟨q₀.1 + 1, Nat.lt_succ_self _, nofun⟩
    | cons x l ih =>
      obtain ⟨M, h₁, h₂⟩ := ih
      refine ⟨max M (x.1 + 1), by omega, fun q hq => ?_⟩
      rcases List.mem_cons.1 hq with rfl | hq
      · omega
      · have := h₂ q hq; omega
  refine claim q₀ M (fun q h => h.elim (fun h => h ▸ hM₀) fun h => hM q (hl q h)) M j (Nat.le_add_right _ _) (fun q u' h₁ h₂ => .inl ?_) i e u hi hs hij hno
  obtain ⟨t₁, g₁, g₂⟩ := unit_leaf (acc_mod hqa trivial).1
  obtain ⟨t₂, g₃, g₄⟩ := unit_leaf (rf := rf) (mo := mo) h₂.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  exact (controller_event (e := q) (e' := q₀) (x := .done c' _ o' _ _) (by rw [h₁]; exact hHj) (fun _ _ _ => nofun) rfl (hq₁.trans h₁.symm) g₃ g₁ (by rw [g₄]; nofun) (by rw [g₂]; nofun)).1

/-- **The order of the history is in `hb`, at its exact ends** (B7.26–29; B8.4, point 4; S2 C28, C32, C48). -/
theorem conveyed (E : Enacted Γ P B t cfg acts more ρ rf mo) {i k : Nat} (h : Earlier (doer acts more) (annals cfg acts more) i k) : Conveys ρ cfg acts more rf mo i k := fun a b ha had hb hbd => by
  rcases Nat.lt_or_eq_of_le hb with hlt | heq
  · -- an event of the same context at the entry `k` or before
    have hd : doer acts more b.1 = some ((ρ.graph (annals cfg acts more) rf mo).ctx b) := by
      obtain ⟨x, hx, -⟩ := Realization.event b
      have ho : ¬ x.Opens := fun ho => by have := (E.records.at_start E.accepted.contract E.run hx ho).1; omega
      rcases event_acts (rf := rf) (mo := mo) E.unfolding hx with h' | h'
      · rw [h']; exact (E.records.pending E.accepted.contract E.run hx).2.1
      · obtain ⟨q, hq⟩ := E.records.doer_control E.accepted.contract E.run hbd
        have := Nat.lt_of_not_le fun h => not_live_of_ge h (((E.sound k).live _).1 (by rw [hq]; nofun))
        have h₂ := E.unrolled.contexts (Nat.le_of_lt hlt)
        exact absurd (show (ρ.graph (annals cfg acts more) rf mo).ctx b = (cfg b.1).st.S.C.length from h') (by omega)
    exact E.along (w := b) rfl hd (E.served b.1) (fun j' _ _ => E.served j') (h.tail (.own hlt hbd hd)) (Nat.le_refl i) a ha had
  · exact E.along (w := b) heq.symm hbd (E.served k) (fun j' _ _ => E.served j') h (Nat.le_refl i) a ha had

end Enacted

end

end Ern.ControlFlow
