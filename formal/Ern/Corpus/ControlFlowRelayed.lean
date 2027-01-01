import Ern.ControlFlow.Emptied
import Ern.Corpus.ControlFlowFixed
import Ern.Corpus.ControlFlowUnfounded

/-!
# Control flow corpus: two leaves of one source, moved together (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.4.5–8; B8.3 (the transfers); P35 (`ContentJustified`); P36, `ObservedEffectsCovered`, `VSource`. `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C5, C26, C28, C52.

An O4 or a C5 reads and writes one leaf after the other, so that the copy of the first leaf, and the births of a creation, come before the read of the second one, in the same step. They take nothing from this second leaf (`Unsettles`).

* `Supplied`, `Supplied.justified`: on a list of operations, each read has a write as its source, and nothing that acts on the leaf is between them;
* `moved_pair`: an O4 of two `Synchronized` leaves, that hold 5 and 6: both reads have their source; `moved_places`: the first read takes nothing from the second leaf, and each event after the read of this leaf finds it emptied;
* `unwritten_pair`: the same O4 with a second value that nothing has written: it is as legal, and no graph justifies it;
* `sent_pair`: a C5 that sends such a pair by value: the births come first, and both reads of the creation have their source;
* `rewritten_pair`: after the O4, the source is written again, with the same value 6 on the second leaf, then read: the new write is a source of this read, and the old one is none any more.

The named protocol asks for nothing here, and one context acts: these are histories of the machine with their graphs, and no accepted program. They are outside of the fragment, that moves ordinary leaves only. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Relayed

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Fixed Ern.Corpus.ControlFlow.Sources

/-! ## The sources, on a list of operations -/

section
variable {Θ : Contracts} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- An event of a list: its entry and its position, its context, and what it is. -/
abbrev Laid := (Nat × Nat) × Nat × Trait

/-- The events of the operations of the list. -/
def laid (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) : List Laid := ys.flatMap fun y => (ρ.events y.2).zipIdx.map fun e => ((y.1, e.2), e.1)

/-- The order of the history (S2 C26). -/
def Ahead (a b : Laid) : Prop := a.1.1 < b.1.1 ∨ a.1.1 = b.1.1 ∧ a.1.2 < b.1.2

instance (a b : Laid) : Decidable (Ahead a b) := by unfold Ahead; infer_instance

/-- The event writes the leaf `l`, or ends it. -/
def Laid.hits (a : Laid) (l : Nat) : Bool := match a.2.2 with
  | .write l' _ | .ends l' => decide (l' = l)
  | _ => false

/-- The event reads the leaf `l`. -/
def Laid.looks (a : Laid) (l : Nat) : Bool := match a.2.2 with
  | .read l' _ => decide (l' = l)
  | _ => false

/-- What `Unsettles` says, on the list. -/
def Strikes (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (l : Nat) (a : Laid) : Prop := a.hits l = true ∨ (∃ y ∈ ys, y.1 = a.1.1 ∧ Voids l y.2) ∧ ∀ b ∈ laid ρ ys, b.1.1 = a.1.1 → b.looks l = true → b.1.2 < a.1.2

instance (l : Nat) (a : Laid) : Decidable (Strikes ρ ys l a) := by unfold Strikes; infer_instance

/-- On the list, the event `w` is a source of the read `r` of the value `v` on the leaf `l` (B8.3; P36, `VSource`): it writes this value there, in the same context, before `r`, and nothing that acts on the leaf is between them. -/
def Feeds (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (l v : Nat) (w r : Laid) : Prop := (w.2 = (r.2.1, .write l v) ∧ Ahead w r) ∧ ∀ x ∈ laid ρ ys, Strikes ρ ys l x → Ahead w x → ¬ Ahead x r

instance (l v : Nat) (w r : Laid) : Decidable (Feeds ρ ys l v w r) := by unfold Feeds; infer_instance

/-- **Each read of the list has its source** (B8.3; P35, `ContentJustified`). -/
def Supplied (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) : Prop := ∀ r ∈ laid ρ ys, match r.2.2 with
  | .read l v => ∃ w ∈ laid ρ ys, Feeds ρ ys l v w r
  | _ => True

instance : Decidable (Supplied ρ ys) := by
  unfold Supplied
  exact @List.decidableBAll _ _ (fun r => by split <;> infer_instance) _

theorem laid_mem (hl : Lists ys H) (e : (ρ.chronicle H).Ev) {t : Trait} (ht : traitAt ρ H e = some t) : (((e.1, e.2.1), (ρ.graph H rf mo).ctx e, t) : Laid) ∈ laid ρ ys := by
  obtain ⟨x, hx, hk, -⟩ := Realization.event e
  have hc := graph_ctx (rf := rf) (mo := mo) hx hk
  have ht := (traitAt_some (ρ := ρ) hx hk).symm.trans ht
  exact List.mem_flatMap.2 ⟨(e.1, x), (hl.mem _ _).1 hx, List.mem_map.2 ⟨((ρ.events x)[e.2.1], e.2.1), List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk), by rw [hc, ← Option.some.inj ht]⟩⟩

theorem laid_event (hl : Lists ys H) {a : Laid} (ha : a ∈ laid ρ ys) : ∃ e : (ρ.chronicle H).Ev, (e.1, e.2.1) = a.1 ∧ traitAt ρ H e = some a.2.2 ∧ (ρ.graph H rf mo).ctx e = a.2.1 := by
  obtain ⟨y, hy, ha⟩ := List.mem_flatMap.1 ha
  obtain ⟨⟨g, k⟩, hg, rfl⟩ := List.mem_map.1 ha
  obtain ⟨hk, e⟩ := List.getElem?_eq_some_iff.1 (List.mk_mem_zipIdx_iff_getElem?.1 hg)
  have hx := (hl.mem _ _).2 hy
  exact ⟨produced hx k hk, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) e), (produced_ctx hx hk).trans (congrArg Prod.fst e)⟩

/-- An event that acts on the content of a leaf is found on the list. -/
theorem strikes_of (hl : Lists ys H) {l : Nat} {e : (ρ.chronicle H).Ev} (hu : Unsettles ρ H l e) {c : Nat} {t : Trait} (ht : traitAt ρ H e = some t) : Strikes ρ ys l ((e.1, e.2.1), c, t) := by
  rcases hu with ⟨v, h⟩ | h | ⟨c', d, o, st, st', hx, he, hr⟩
  · cases h.symm.trans ht; exact .inl (decide_eq_true rfl)
  · cases h.symm.trans ht; exact .inl (decide_eq_true rfl)
  · refine .inr ⟨⟨(e.1, _), (hl.mem _ _).1 hx, rfl, he⟩, fun b hb hbe hbl => ?_⟩
    obtain ⟨r, h₁, h₂, -⟩ := laid_event (rf := fun _ _ => False) (mo := fun _ _ => False) hl hb
    obtain ⟨⟨i, k⟩, c₁, t₁⟩ := b
    cases h₁
    cases t₁ <;> first | (cases hbl; done) | skip
    cases of_decide_eq_true hbl
    exact hr r _ hbe h₂

/-- A source of the list is eligible (P36, `VSource`), in each graph on its events whose `hb` has the order of the history. -/
theorem Feeds.eligible (hl : Lists ys H) (hf : ∀ {a b}, (ρ.graph H rf mo).HB a b → (ρ.chronicle H).Before a b) {l v : Nat} {w r : Laid} (h : Feeds ρ ys l v w r) {e e' : (ρ.chronicle H).Ev} (h₁ : (e.1, e.2.1) = w.1) (h₂ : traitAt ρ H e = some w.2.2) (h₃ : (ρ.graph H rf mo).ctx e = w.2.1) (h₄ : (e'.1, e'.2.1) = r.1) (h₅ : (ρ.graph H rf mo).ctx e' = r.2.1) :
    Eligible ρ H (ρ.graph H rf mo) l v e e' := by
  obtain ⟨⟨hwt, hwr⟩, hn⟩ := h
  obtain ⟨⟨i, k⟩, c, t⟩ := w
  obtain ⟨⟨i', k'⟩, c', t'⟩ := r
  cases hwt; cases h₁; cases h₄
  refine ⟨h₂, .single (.inl ⟨h₃.trans h₅.symm, hwr⟩), fun x hx hex hxr => ?_⟩
  obtain ⟨y, hy, hk, -⟩ := Realization.event x
  have ht := traitAt_some (ρ := ρ) hy hk
  exact hn _ (laid_mem (rf := rf) (mo := mo) hl x ht) (strikes_of hl hx ht) (hf hex) (hf hxr)

/-- **The reads of such a list are justified** (B1.4.6–8; B8.3; P35, `ContentJustified`), in each such graph. -/
theorem Supplied.justified (hl : Lists ys H) (h : Supplied ρ ys) (hf : ∀ {a b}, (ρ.graph H rf mo).HB a b → (ρ.chronicle H).Before a b) (t : Trace Θ Empty) : Justified ρ t (ρ.graph H rf mo) ⟨H, s, rfl⟩ := .mk fun r l v hr _ _ => by
  obtain ⟨w, hw, h⟩ := h _ (laid_mem (rf := rf) (mo := mo) hl r hr)
  obtain ⟨e, h₁, h₂, h₃⟩ := laid_event (rf := rf) (mo := mo) hl hw
  exact .inl ⟨e, h.eligible hl hf h₁ h₂ h₃ rfl rfl⟩

end

/-! ## The scripts -/

/-- Every O14 is satisfied. -/
abbrev all : Sat := fun _ _ _ => True

/-- The contracts: every leaf is of the class `Synchronized`, and the named protocol asks for nothing. -/
abbrev T : Contracts :=
  { capΘ [] all dueF with
    ks := { capK [] all with SharedDiscipline := fun _ => some .synchronized }
    Protocol := fun _ _ _ _ => True }

/-- The kernel conditions of a request, which do not depend on the classes of the leaves. -/
abbrev Firm (c : Nat) (d : Demand (capΘ [] all dueF)) (st : Shared) : Prop := Paths.Bound (at4 := []) (sat := all) (ends := dueF) c d st

instance (ls : List Nat) (o : Obs) : Decidable (Relays ls o) := by unfold Relays; split <;> infer_instance

/-- What is checked at each point of a script: the context is live, and its request is legal under the contracts `T`, with its observation. -/
def Sure (x : Nat × Demand T × Obs) (st : Shared) : Prop := st.S.Live x.1 ∧ match x with
  | (c, .bootEnter ps ls, .none) => Firm c (.bootEnter ps ls) st
  | (c, .write a p vs, .none) => Firm c (.write a p vs) st ∧ vs.length = (region st.S p).length ∧ ∀ v ∈ vs, v < 100
  | (c, .transfer a src a' dst, o) => Firm c (.transfer a src a' dst) st ∧ HXfer T st.S.P src dst ∧ Relays ((Demand.transfer a src a' dst : Demand T).relayed st.S) o
  | (c, .launch ps sh vs, o) => Firm c (.launch ps sh vs) st ∧ (∀ v ∈ boards st.S vs, HXfer T (spawnCreate st.S c (sh.at st.S.P.length)).P v.1 v.2) ∧ Relays ((Demand.launch ps sh vs : Demand T).relayed st.S) o
  | (c, .readV a p, .content vs) => (Fenced (at4 := []) (sat := all) (ends := dueF) c (.readV a p) st ∧ Read3Pre (st.S.view c) a (region st.S p) ∧ st.S.flat.Usable p) ∧ vs.length = (region st.S p).length ∧ ∀ v ∈ vs, v < 100
  | _ => False

instance (x : Nat × Demand T × Obs) (st : Shared) : Decidable (Sure x st) := by
  unfold Sure
  refine @instDecidableAnd _ _ inferInstance ?_
  split <;> infer_instance

/-- No leaf has a content in `V`. -/
theorem none_ordinary (l : Nat) : ¬ Ordinary T l := fun h => h.2 rfl

theorem sure_goes (x : Nat × Demand T × Obs) (st : Shared) (h : Sure x st) : Goes x st (move x st) := by
  obtain ⟨hv, h⟩ := h
  have key : ∀ {c : Nat} {d : Demand T} {o : Obs}, st.S.Live c → Enabled d st → ¬ Fails c d st → Adm .typed d st o → Legal c d st → Goes (c, d, o) st (move (c, d, o) st) := fun hv he hn ho hl => by
    unfold move
    rw [ite_eq_left he]
    exact ⟨hv, .inl ⟨he, _, ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hn _).2 rfl, rfl, rfl, rfl⟩⟩
  split at h
  · have hb := legal_bound h
    exact key hv trivial id ⟨rfl, trivial⟩ ⟨hb.1, fun _ _ _ lbl hl => h.1.2 lbl hl, hb.2.2⟩
  · obtain ⟨h, hlen, hvs⟩ := h
    have hb := legal_bound h
    exact key hv trivial id ⟨rfl, trivial⟩ ⟨hb.1, fun _ _ _ lbl hl => h.1.2 lbl hl, hb.2.2.1, fun _ _ _ => trivial, hlen, fun l _ v hv => hvs v (assoc_mem hv), fun l _ hl => absurd hl (none_ordinary l)⟩
  · obtain ⟨h, hx, ho⟩ := h
    exact key hv trivial id ⟨ho, trivial⟩ ⟨(legal_bound h).1, fun _ _ _ lbl hl => h.1.2 lbl hl, hx, fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  · obtain ⟨h, hx, ho⟩ := h
    exact key hv trivial id ⟨ho, trivial⟩ ⟨(legal_bound h).1, fun _ _ _ lbl hl => h.1.2 lbl hl, hx, fun _ _ _ _ _ => trivial⟩
  · obtain ⟨⟨h, hpre, hu⟩, hlen, hvs⟩ := h
    exact key hv trivial id ⟨hlen, fun l _ => ⟨fun hl => absurd hl (none_ordinary l), fun _ v hv => hvs v (assoc_mem hv)⟩⟩ ⟨hpre, fun _ _ _ lbl hl => h lbl hl, hu, fun _ _ _ => trivial, fun _ _ hl => (by cases (show some 1 = some 0 from hl)), fun l _ hl => absurd hl (none_ordinary l)⟩
  · exact h.elim

/-- A pair with its two leaves. -/
abbrev pair : UnitShape := [(none, 0), (some 0, 0), (some 0, 0)]

/-- The entry has two pairs, the places 0 and 3; it writes 5 and 6 in the first one, that is in the leaves 1 and 2. -/
def filled : List (Nat × Demand T × Obs) := [(0, .bootEnter [] (pair ++ [(none, 0), (some 3, 0), (some 3, 0)]), .none), (0, .write 0 0 [5, 6], .none)]

/-- The O4 of the pair, with the values that it conveys. -/
def moved (v : Nat) : List (Nat × Demand T × Obs) := filled ++ [(0, .transfer 0 0 1 3, .content [5, v])]

/-- A C5 that sends the pair to a task. -/
def sent : List (Nat × Demand T × Obs) := filled ++ [(0, .launch [] pair [(0, 0, 0)], .content [5, 6])]

/-- After the O4, the source gets 7 and 6, and is read. -/
def rewritten : List (Nat × Demand T × Obs) := moved 6 ++ [(0, .write 0 0 [7, 6], .none), (0, .readV 0 0, .content [7, 6])]

/-- The reference realization, the states of a script, its history, its operations as a list, and the graph where each read of a unit takes the last write before it. -/
abbrev R := reference T
abbrev states (l : List (Nat × Demand T × Obs)) : Nat → Shared := stateAt l (origin [] blank)
abbrev hist (l : List (Nat × Demand T × Obs)) : Nat → Option (Happening T) := historyAt l (origin [] blank)
abbrev ops (l : List (Nat × Demand T × Obs)) : List (Nat × Happening T) := listed 0 l (origin [] blank)
abbrev G (l : List (Nat × Demand T × Obs)) := (R.chronicle (hist l)).last R.bytes

/-- What the check of a script gives: each request is a legal step, the script is a history of the machine, its graph is consistent with a finite causal past, and `hb` has the order of the history. -/
structure Made (l : List (Nat × Demand T × Obs)) : Prop where
  legal : ∀ i c d o, l[i]? = some (c, d, o) → Legal c d (states l i)
  entries : ∀ i c d o, l[i]? = some (c, d, o) → Enabled d (states l i) → hist l i = some (.done c d o (states l i) (states l (i + 1)))
  unfolding : Unfolding (hist l) (states l)
  consistent : (G l).EventConsistent ∧ (G l).FiniteCausalPast
  forward : ∀ {a b}, (G l).HB a b → (R.chronicle (hist l)).Before a b

/-- The checks of a script in one pass, with a property `φ` of its operations. -/
theorem made {l : List (Nat × Demand T × Obs)} {φ : List (Nat × Happening T) → Prop} [DecidablePred φ] (h : passing Sure l (origin [] blank) 0 [] (fun ys _ => decide (FedIn R (fun _ => none) ys) && decide (φ ys)) = true) : Made l ∧ φ (ops l) := by
  obtain ⟨h₁, h₂⟩ := passing_spec sure_goes h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true] at h₂
  have hU : Unfolding (hist l) (states l) := went_unfolding (Θ := T) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn R _ _).sources pass_lists
  refine ⟨⟨fun i c d o hx => (h₁ i _ hx).2.elim (fun ⟨_, _, hs⟩ => ⟨(kout_ok hs.1 hs.2.2.1).1, hs.2.1⟩) fun h => h.2.1, fun i c d o hx he => ?_, hU, hS.consistent hU, fun h => Chronicle.trans_forward (fun hp => Chronicle.last_forward (hS.sound hU) (.inl (hp.elim .inl fun h => .inr (.inl h)))) h⟩, of_decide_eq_true h₂.2⟩
  have e : states l (i + 1) = effect c d o (states l i) := by unfold states; rw [stateAt_succ hx]; exact ite_eq_left he
  rw [e]
  show (l[i]?).map _ = _
  rw [hx]
  exact congrArg some (ite_eq_left he)

/-! ## The four cases -/

/-- **An O4 of two `Synchronized` leaves** (B1.4.5–8; B8.3; P35; P36, `VSource`; S1 §63), that hold 5 and 6. The machine makes it, each conveyed value is of the type of its two leaves, and the events are the read and the write of the first leaf, then those of the second one, then the loss. The graph is consistent, with a finite causal past, and **each of the two reads has its source**: the read of the first leaf leaves the second one its content. -/
theorem moved_pair (t : Trace T Empty) : Legal 0 (.transfer 0 0 1 3 : Demand T) (states (moved 6) 2) ∧ hist (moved 6) 2 = some (.done 0 (.transfer 0 0 1 3) (.content [5, 6]) (states (moved 6) 2) (states (moved 6) 3)) ∧
    R.events (.done 0 (.transfer 0 0 1 3) (.content [5, 6]) (states (moved 6) 2) (states (moved 6) 3)) = [(0, .read 1 5), (0, .write 4 5), (0, .read 2 6), (0, .write 5 6), (0, .loss)] ∧
    ((T.Valid 1 5 ∧ T.Valid 4 5 ∧ T.Valid 2 6 ∧ T.Valid 5 6) ∧ [1, 2, 4, 5].map (states (moved 6) 3).S.I = [.moved, .moved, .init, .init]) ∧
    Unfolding (hist (moved 6)) (states (moved 6)) ∧ ((G (moved 6)).EventConsistent ∧ (G (moved 6)).FiniteCausalPast) ∧ Justified R t (G (moved 6)) ⟨hist (moved 6), states (moved 6), rfl⟩ := by
  obtain ⟨h, hs⟩ := made (l := moved 6) (φ := Supplied R) (by decide +kernel)
  exact ⟨h.legal 2 _ _ _ rfl, h.entries 2 _ _ _ rfl trivial, by decide +kernel, ⟨by decide, by decide +kernel⟩, h.unfolding, h.consistent, hs.justified pass_lists h.forward t⟩

/-- **Where this O4 empties its two leaves** (B8.3; P36, `ObservedEffectsCovered`): each one strictly after its own read. So the read of the first leaf, and its copy, take nothing from the second one, and each event after the read of the second leaf finds it emptied. -/
theorem moved_places (e : (R.chronicle (hist (moved 6))).Ev) (he : e.1 = 2) : (Unsettles R (hist (moved 6)) 1 e ↔ 0 < e.2.1) ∧ (Unsettles R (hist (moved 6)) 2 e ↔ 2 < e.2.1) := by
  obtain ⟨h, hp⟩ := made (l := moved 6) (φ := fun ys => ∀ a ∈ laid R ys, a.1.1 = 2 → (a.looks 1 = true → a.1.2 = 0) ∧ (a.looks 2 = true → a.1.2 = 2)) (by decide +kernel)
  have key : ∀ l k, l ∈ region (states (moved 6) 2).S 0 → (∀ a ∈ laid R (ops (moved 6)), a.1.1 = 2 → a.looks l = true → a.1.2 = k) → (Unsettles R (hist (moved 6)) l e ↔ k < e.2.1) := fun l k hl hk => by
    obtain ⟨x, -, -, hx, ⟨p, hd, -⟩ | ⟨r, l', v, h₁, -, h₂, -, -, h₃, -⟩⟩ := h.unfolding.emptied_from (ρ := R) (rf := (G (moved 6)).rf) (mo := (G (moved 6)).mo) (h.entries 2 _ _ _ rfl trivial) (l := l) hl
    · cases hd
    · have := hk _ (laid_mem (rf := (G (moved 6)).rf) (mo := (G (moved 6)).mo) pass_lists r h₃) h₁ (decide_eq_true rfl)
      have : r.2.1 = k := this
      rw [hx e he, h₂, this]; exact Iff.rfl
  exact ⟨key 1 0 (by decide +kernel) fun a ha h₁ => (hp a ha h₁).1, key 2 2 (by decide +kernel) fun a ha h₁ => (hp a ha h₁).2⟩

/-- **The same O4 with a second value that nothing has written** (B1.4.6–8; B8.3; P35; P36, `SourceOK`): 9, which is of the type of the leaf. Its request is as legal, the machine makes it, and its graph is consistent with a finite causal past: only the justification of the contents refuses it, for each graph. -/
theorem unwritten_pair : Legal 0 (.transfer 0 0 1 3 : Demand T) (states (moved 9) 2) ∧ hist (moved 9) 2 = some (.done 0 (.transfer 0 0 1 3) (.content [5, 9]) (states (moved 9) 2) (states (moved 9) 3)) ∧ (T.Valid 2 9 ∧ T.Valid 5 9) ∧
    Unfolding (hist (moved 9)) (states (moved 9)) ∧ ((G (moved 9)).EventConsistent ∧ (G (moved 9)).FiniteCausalPast) ∧ ∀ (s : Nat → Shared) (t : Trace T Empty) rf mo, ¬ Justified R t (R.graph (hist (moved 9)) rf mo) ⟨hist (moved 9), s, rfl⟩ := by
  obtain ⟨h, hn⟩ := made (l := moved 9) (φ := fun ys => ∀ a ∈ laid R ys, a.2.2 ≠ .write 2 9) (by decide +kernel)
  have hi := h.entries 2 _ _ _ rfl trivial
  refine ⟨h.legal 2 _ _ _ rfl, hi, by decide, h.unfolding, h.consistent, fun s t rf mo => Unfounded.unfounded_synchronized (l := 2) (l' := 5) (s := s) hi (by decide +kernel) (by decide +kernel) (by decide +kernel) rfl (fun w hw => hn _ (laid_mem (rf := rf) (mo := mo) pass_lists w hw) rfl) (fun ws st h₀ => ?_) t rf mo⟩
  cases (h.entries 0 _ _ _ rfl trivial).symm.trans h₀

/-- **A C5 that sends such a pair by value** (B1.4.5–8; B7.5; B8.3; P35; P36, `VSource`; S2 C5, C28, C47): the births of the two new leaves come first, then the copies, the loss, the publication, and the first event of the created context, which lives. **Each of the two reads of the creation has its source**: neither the births nor the copy of the first leaf take the content of the second one. -/
theorem sent_pair (t : Trace T Empty) : Legal 0 (.launch [] pair [(0, 0, 0)] : Demand T) (states sent 2) ∧ hist sent 2 = some (.done 0 (.launch [] pair [(0, 0, 0)]) (.content [5, 6]) (states sent 2) (states sent 3)) ∧ (states sent 3).S.Live 1 ∧
    R.events (.done 0 (.launch [] pair [(0, 0, 0)]) (.content [5, 6]) (states sent 2) (states sent 3)) = [(0, .begins 7), (0, .begins 8), (0, .read 1 5), (0, .write 7 5), (0, .read 2 6), (0, .write 8 6), (0, .loss), (0, .role (.spawn 1)), (1, .role (.start 1))] ∧
    Unfolding (hist sent) (states sent) ∧ ((G sent).EventConsistent ∧ (G sent).FiniteCausalPast) ∧ Justified R t (G sent) ⟨hist sent, states sent, rfl⟩ := by
  obtain ⟨h, hs⟩ := made (l := sent) (φ := Supplied R) (by decide +kernel)
  exact ⟨h.legal 2 _ _ _ rfl, h.entries 2 _ _ _ rfl trivial, by decide +kernel, by decide +kernel, h.unfolding, h.consistent, hs.justified pass_lists h.forward t⟩

/-- **A new occurrence in the source of the O4** (B1.4.5–8; B8.3; P35; P36, `VSource`; S2 C52): after the move the source is written again, legally, then read. The second leaf gets the same value 6: `w` is its first write, that the O4 has conveyed, `w'` the new one, and `r` the read. The value does not tell them apart, and the occurrence does: `w` is the source of the read of the O4, `w'` is a source of `r`, and `w` is none, by what the O4 has emptied. -/
theorem rewritten_pair (t : Trace T Empty) : (Legal 0 (.write 0 0 [7, 6] : Demand T) (states rewritten 3) ∧ Legal 0 (.readV 0 0 : Demand T) (states rewritten 4)) ∧
    Unfolding (hist rewritten) (states rewritten) ∧ ((G rewritten).EventConsistent ∧ (G rewritten).FiniteCausalPast) ∧ Justified R t (G rewritten) ⟨hist rewritten, states rewritten, rfl⟩ ∧
    ∃ w m w' r : (R.chronicle (hist rewritten)).Ev, ((w.1, w.2.1) = (1, 1) ∧ (m.1, m.2.1) = (2, 2) ∧ (w'.1, w'.2.1) = (3, 1) ∧ (r.1, r.2.1) = (4, 1)) ∧
      (traitAt R (hist rewritten) m = some (.read 2 6) ∧ traitAt R (hist rewritten) r = some (.read 2 6)) ∧ Eligible R (hist rewritten) (G rewritten) 2 6 w m ∧ Eligible R (hist rewritten) (G rewritten) 2 6 w' r ∧ ¬ Eligible R (hist rewritten) (G rewritten) 2 6 w r := by
  obtain ⟨h, hs, ⟨m₁, m₂, m₃, m₄⟩, h₁, h₂, h₃⟩ := made (l := rewritten) (φ := fun ys => Supplied R ys ∧ ((((1, 1), 0, .write 2 6) : Laid) ∈ laid R ys ∧ (((2, 2), 0, .read 2 6) : Laid) ∈ laid R ys ∧ (((3, 1), 0, .write 2 6) : Laid) ∈ laid R ys ∧ (((4, 1), 0, .read 2 6) : Laid) ∈ laid R ys) ∧
    Feeds R ys 2 6 ((1, 1), 0, .write 2 6) ((2, 2), 0, .read 2 6) ∧ Feeds R ys 2 6 ((3, 1), 0, .write 2 6) ((4, 1), 0, .read 2 6) ∧ ∀ a ∈ laid R ys, a.1.1 = 2 → a.looks 2 = true → a.1.2 = 2) (by decide +kernel)
  obtain ⟨w, w₁, w₂, w₃⟩ := laid_event (rf := (G rewritten).rf) (mo := (G rewritten).mo) pass_lists m₁
  obtain ⟨m, g₁, g₂, g₃⟩ := laid_event (rf := (G rewritten).rf) (mo := (G rewritten).mo) pass_lists m₂
  obtain ⟨w', n₁, n₂, n₃⟩ := laid_event (rf := (G rewritten).rf) (mo := (G rewritten).mo) pass_lists m₃
  obtain ⟨r, r₁, r₂, r₃⟩ := laid_event (rf := (G rewritten).rf) (mo := (G rewritten).mo) pass_lists m₄
  have hwm := h₁.eligible pass_lists h.forward w₁ w₂ w₃ g₁ g₃
  refine ⟨⟨h.legal 3 _ _ _ rfl, h.legal 4 _ _ _ rfl⟩, h.unfolding, h.consistent, hs.justified pass_lists h.forward t, w, m, w', r, ⟨w₁, g₁, n₁, r₁⟩, ⟨g₂, r₂⟩, hwm, h₂.eligible pass_lists h.forward n₁ n₂ n₃ r₁ r₃, ?_⟩
  obtain ⟨m', x, v, e₁, e₂, e₃, e₄, hpo, hx⟩ := h.unfolding.emptied_source (ρ := R) (rf := (G rewritten).rf) (mo := (G rewritten).mo) (h.entries 2 _ _ _ rfl trivial) (l := 2) (show 2 ∈ region (states rewritten 2).S 0 from by decide +kernel) nofun
  -- the read of the O4 on this leaf is `m`
  obtain rfl : m' = m := ev_ext (e₁.trans (congrArg Prod.fst g₁).symm) ((h₃ _ (laid_mem (rf := (G rewritten).rf) (mo := (G rewritten).mo) pass_lists m' e₄) e₁ (decide_eq_true rfl)).trans (congrArg Prod.snd g₁).symm)
  exact (hx r (.single (.inl ⟨hpo.1.symm.trans (g₃.trans r₃.symm), .inl (by rw [e₂, show r.1 = 4 from congrArg Prod.fst r₁]; decide)⟩))).1 w 6 hwm.before

end Ern.Corpus.ControlFlow.Relayed
