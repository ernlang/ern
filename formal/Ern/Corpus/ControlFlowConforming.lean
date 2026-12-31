import Ern.ControlFlow.Ordered
import Ern.ControlFlow.Realized
import Ern.ControlFlow.Lifespan
import Ern.Corpus.ControlFlowHeard

/-!
# Control flow corpus: the graph of a computed execution (test module)

What an execution of a corpus program gives to the conditions on its events (B7.23–30; S2 C34, C44–C47, C51.2(f)), decided on the list of its operations.

* `Linked`: the three orders between contexts that a program has by its creations, its awaitings and its locks (B7.26–28): from the creator, up to the creation, to the created context; from a context that has ended to who has observed its end; from a context, up to a release, to the next holder. `Linked.hb`: they are in `hb`, in the graph where each read takes the last store;
* `Losses`, `Lives`, `Contacts`, `Sources`: what is decided on the operations: each loss that a later access of another context needs is linked to it; the birth and the end of a leaf are linked to the accesses of the other contexts; the events in conflict are linked; each atomic load reads the last store before it;
* `conforming`: then the graph where each read takes the last store before it corresponds to the history, is consistent, has a finite causal past, and satisfies `HandoffOrdered`, `SyncOrdered`, `LifetimeOrdered` and `LifecycleOK`.

The interleaving gives no edge: an execution whose accesses are apart in time only is not accepted by these tests. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {N : Nat}

/-! ## The units that the events reach -/

/-- The atomic unit that an event modifies, with the value that it leaves; and the one that it reads, with the value that it finds (S2 C31, C38, C42). -/
def writesUnit (Θ : Contracts) : Trait → Option (Nat × Nat)
  | .store l _ v | .update l _ _ v => some (l, v)
  | .write l v => if OneUnit Θ l then some (l, v) else none
  | _ => none

def readsUnit (Θ : Contracts) : Trait → Option (Nat × Nat)
  | .load l _ v | .update l _ v _ => some (l, v)
  | .read l v => if OneUnit Θ l then some (l, v) else none
  | _ => none

/-- The events of an entry. -/
def eventsAt (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (i : Nat) : List Trait := ((H i).elim [] ρ.events).map (·.2)

/-- What the attributes of an event say of the units (S2 C31, C38, C42). -/
theorem mark_units {E : Type} {G : Graph E Nat Nat Nat Nat} {e : E} {t : Trait} (h : (G.ev e).attrs = ρ.mark t) : (∀ u, G.ModOn e u ↔ ∃ v, writesUnit Θ t = some (u, v)) ∧ (∀ u v, writesUnit Θ t = some (u, v) → G.valW e = some v) ∧
    (∀ u, G.ReadOn e u ↔ ∃ v, readsUnit Θ t = some (u, v)) ∧ ∀ u v, readsUnit Θ t = some (u, v) → G.valR e = some v := by
  unfold Graph.ModOn Graph.ReadOn Graph.valW Graph.valR Graph.Reads Graph.Writes Graph.kind? Graph.unitOf Graph.acc?
  rw [h]
  cases t with
  | read l v | write l v =>
    unfold Realization.mark writesUnit readsUnit
    by_cases ha : OneUnit Θ l <;> simp [ha, Kind.Reads, Kind.Writes, UKind.kind]
  | load | store | update => simp [Realization.mark, writesUnit, readsUnit, Kind.Reads, Kind.Writes, UKind.kind]
  | _ => simp [Realization.mark, writesUnit, readsUnit]

theorem eventsAt_some {i : Nat} {x : Happening Θ} (hx : H i = some x) : eventsAt ρ H i = (ρ.events x).map (·.2) := by unfold eventsAt; rw [hx]; rfl

/-! ## The orders between two contexts -/

/-- **The release of `c` at the entry `t` is the one that the acquisition of `d` at the entry `q` reads** (B7.28; S2 C48, C49): they are on one controller, that nothing modifies between them, with the orders of a publication. -/
def Handed (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (c t d q : Nat) : Prop := (ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) ∧ t < q ∧ ∃ u m m' g sh o o', H t = some (.done c (.mutex (.unlock m g)) o (s t) (s (t + 1))) ∧ H q = some (.done d (.mutex (.acquire m' sh)) o' (s q) (s (q + 1))) ∧
  controllerAt Θ.L (s t).S m.2 = some u ∧ controllerAt Θ.L (s q).S m'.2 = some u ∧ ∀ k, t < k → k < q → ∀ x ∈ eventsAt ρ H k, ∀ v, writesUnit Θ x ≠ some (u, v)

/-- **An order between two contexts that the program gives** (B7.26–28): each event of `c` up to the entry `i` comes before each event of `d` from the entry `j` on. Either `c` has created `d` at the entry `i` or later; or `c` has ended and `d` has observed it at the entry `j` or before; or `c` has released a lock at the entry `i` or later, and `d` has acquired it from this release at the entry `j` or before; or `c` has ended, and a third context has observed it, then created `d`. -/
def Linked (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (c i d j : Nat) : Prop := (∃ i₀ ps sh vs o, i ≤ i₀ ∧ H i₀ = some (.done c (.launch ps sh vs) o (s i₀) (s (i₀ + 1))) ∧ d = (s i₀).S.C.length) ∨
  (∃ t q o o', q ≤ j ∧ H t = some (.done c .finish o (s t) (s (t + 1))) ∧ H q = some (.done d (.join c) o' (s q) (s (q + 1)))) ∨ (∃ t q, i ≤ t ∧ q ≤ j ∧ Handed ρ H s c t d q) ∨
  ∃ e t q i₀ o o' ps sh vs o₀, q ≤ i₀ ∧ H t = some (.done c .finish o (s t) (s (t + 1))) ∧ H q = some (.done e (.join c) o' (s q) (s (q + 1))) ∧ H i₀ = some (.done e (.launch ps sh vs) o₀ (s i₀) (s (i₀ + 1))) ∧ d = (s i₀).S.C.length

/-- Each read of a unit takes the last modification before it (S2 C31). -/
def Late (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (rf : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) : Prop :=
  ∀ w r, (ρ.chronicle H).Before w r → (∃ u, ((ρ.chronicle H).bare ρ.bytes).ModOn w u ∧ ((ρ.chronicle H).bare ρ.bytes).ReadOn r u ∧ ∀ x, (ρ.chronicle H).Before w x → (ρ.chronicle H).Before x r → ¬ ((ρ.chronicle H).bare ρ.bytes).ModOn x u) → rf w r

theorem Handed.hb {c t d q : Nat} (hh : Handed ρ H s c t d q) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} (hrf : Late ρ H rf) {a b : (ρ.chronicle H).Ev} (ha : (ρ.graph H rf mo).ctx a = c) (hi : a.1 ≤ t) (hb : (ρ.graph H rf mo).ctx b = d) (hj : q ≤ b.1) :
    (ρ.graph H rf mo).HB a b := by
  obtain ⟨⟨hrel, hacq⟩, hlt, u, m, m', g, sh, o, o', ht, hq, hu, hu', hno⟩ := hh
  -- the events of the two operations
  have e₁ : ρ.events (.done c (.mutex (.unlock m g)) o (s t) (s (t + 1))) = [(c, .loss), (c, .store u ρ.orders.rel ρ.free)] := by simp [Realization.events, Realization.beat, hu, Beat.all, Demand.fresh]
  have e₂ : ρ.events (.done d (.mutex (.acquire m' sh)) o' (s q) (s (q + 1))) = [(d, .update u ρ.orders.acq ρ.free ρ.busy), (d, .marker)] := by simp [Realization.events, Realization.beat, hu', Beat.all, Demand.fresh]
  -- an event, by its trait
  have at_ : ∀ e : (ρ.chronicle H).Ev, ∃ x, H e.1 = some x ∧ ∃ hk : e.2.1 < (ρ.events x).length, (((ρ.chronicle H).bare ρ.bytes).ev e).attrs = ρ.mark ((ρ.events x)[e.2.1]).2 := fun e => by
    obtain ⟨x, hx, hk, he⟩ := Realization.event e
    exact ⟨x, hx, hk, congrArg Event.attrs he⟩
  have hk₁ : 1 < (ρ.events (.done c (.mutex (.unlock m g)) o (s t) (s (t + 1)))).length := by rw [e₁]; exact Nat.lt_succ_self 1
  let x : (ρ.chronicle H).Ev := produced ht 1 hk₁
  -- in each entry, the access is at one position
  have first : ∀ p : (ρ.chronicle H).Ev, p.1 = t → (∃ a, ((ρ.chronicle H).graph ρ.bytes rf mo).acc? p = some a) → p = x := fun p hp ⟨a, ha⟩ => by
    obtain ⟨y, hy, hk, hm⟩ := at_ p
    rw [hp] at hy; cases ht.symm.trans hy
    refine ev_ext hp ?_
    show p.2.1 = 1
    have hlen : p.2.1 < 2 := by have := hk; rw [e₁] at this; exact this
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlen) with h0 | h1
    · exfalso
      have h0 : p.2.1 = 0 := by omega
      simp only [e₁, h0] at hm
      unfold Graph.acc? at ha
      rw [show (((ρ.chronicle H).graph ρ.bytes rf mo).ev p).attrs = _ from hm] at ha
      cases ha
    · exact h1
  have second : ∀ r : (ρ.chronicle H).Ev, r.1 = q → (∃ a, ((ρ.chronicle H).graph ρ.bytes rf mo).acc? r = some a) → r.2.1 = 0 ∧ (((ρ.chronicle H).bare ρ.bytes).ev r).attrs = ρ.mark (.update u ρ.orders.acq ρ.free ρ.busy) := fun r hr ⟨a, ha⟩ => by
    obtain ⟨y, hy, hk, hm⟩ := at_ r
    rw [hr] at hy; cases hq.symm.trans hy
    have hlen : r.2.1 < 2 := by have := hk; rw [e₂] at this; exact this
    rcases Nat.eq_zero_or_pos r.2.1 with h0 | h1
    · simp only [e₂, h0] at hm; exact ⟨h0, hm⟩
    · exfalso
      have h1 : r.2.1 = 1 := by omega
      simp only [e₂, h1] at hm
      unfold Graph.acc? at ha
      rw [show (((ρ.chronicle H).graph ρ.bytes rf mo).ev r).attrs = _ from hm] at ha
      cases ha
  refine hb_disposed (x := x) (d := .mutex (.unlock m g)) (ord := ρ.orders.rel) (m := m.2) (m' := m'.2) (v' := m'.1) ht (.inl ⟨m.1, g, rfl, rfl⟩) hrel hq hacq hu hu' (fun p hp hacc => .inl (first p hp ⟨_, hacc⟩).symm) (fun r hr hacc => hrf x r (.inl (by rw [hr]; exact hlt)) ⟨u, ?_, ?_, fun y hxy hyr hy => ?_⟩) ha hi hb hj
  · obtain ⟨y, hy, hk, hm⟩ := at_ x
    cases ht.symm.trans hy
    simp only [show x.2.1 = 1 from rfl, e₁] at hm
    exact ((mark_units hm).1 u).2 ⟨_, rfl⟩
  · exact ((mark_units (second r hr ⟨_, hacc⟩).2).2.2.1 u).2 ⟨_, rfl⟩
  · -- nothing modifies the controller in between
    obtain ⟨z, hz, hk, hm⟩ := at_ y
    obtain ⟨v, hv⟩ := ((mark_units hm).1 u).1 hy
    have hr0 := (second r hr ⟨_, hacc⟩).1
    have hty : t ≤ y.1 := hxy.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
    have hyq : y.1 ≤ q := hr ▸ hyr.elim Nat.le_of_lt fun h => Nat.le_of_eq h.1
    rcases Nat.lt_or_eq_of_le hty with h₁ | h₁
    · rcases Nat.lt_or_eq_of_le hyq with h₂ | h₂
      · exact hno y.1 h₁ h₂ _ (by unfold eventsAt; rw [hz]; exact List.mem_map_of_mem (List.getElem_mem hk)) v hv
      · rcases hyr with h' | ⟨-, h'⟩
        · rw [hr] at h'; omega
        · rw [hr0] at h'; exact absurd h' (Nat.not_lt_zero _)
    · rcases hxy with h' | ⟨-, h'⟩
      · exact absurd h' (by rw [show x.1 = t from rfl, h₁]; exact Nat.lt_irrefl _)
      · rw [← h₁] at hz; cases ht.symm.trans hz
        have : y.2.1 < 2 := by have := hk; rw [e₁] at this; exact this
        have h' : 1 < y.2.1 := h'
        omega

theorem Linked.hb (h : Unfolding H s) {c i d j : Nat} (hl : Linked ρ H s c i d j) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} (hrf : Late ρ H rf) {a b : (ρ.chronicle H).Ev} (ha : (ρ.graph H rf mo).ctx a = c) (hi : a.1 ≤ i) (hb : (ρ.graph H rf mo).ctx b = d) (hj : j ≤ b.1) :
    (ρ.graph H rf mo).HB a b := by
  rcases hl with ⟨i₀, ps, sh, vs, o, hle, hx, rfl⟩ | ⟨t, q, o, o', hle, ht, hq⟩ | ⟨t, q, h₁, h₂, hh⟩ | ⟨e, t, q, i₀, o, o', ps, sh, vs, o₀, hle, ht, hq, hx, rfl⟩
  · exact hb_launch h hx ha (Nat.le_trans hi hle) hb
  · exact hb_complete h ht hq ha hb (Nat.le_trans hle hj)
  · exact hh.hb hrf ha (Nat.le_trans hi h₁) hb (Nat.le_trans h₂ hj)
  · obtain ⟨p, -, hp, -, hcp, -⟩ := transmitted (rf := rf) (mo := mo) (ρ := ρ) h hx rfl
    exact (hb_complete h ht hq ha hcp (by omega)).trans (hb_launch h hx hcp (Nat.le_of_eq hp) hb)

/-- The accesses of an operation in the sense of the classification (S2 C30), each with the mode that it uses. -/
def touched (R : CtlOrders) : Happening Θ → List (Nat × Mode)
  | .done c d o st _ => (labels st c d o).flatMap fun lbl => ((classify Θ.ks Θ.L R st.kern lbl).getD []).map fun x => (x.leaf, if UsesModify Θ.ks st.kern lbl x then .modify else x.mode)
  | _ => []

/-- The operation ends a capability of its context on the leaf `l` that was incompatible with the mode `m` (S2 C43, C45). -/
def Losing (l : Nat) (m : Mode) : Happening Θ → Prop
  | .done c _ _ st st' => IncompatModify (cap st.S st.L.reg c l) m ∧ ¬ IncompatModify (cap st'.S st'.L.reg c l) m
  | _ => False

instance (l : Nat) (m : Mode) (x : Happening Θ) : Decidable (Losing l m x) := by unfold Losing; split <;> infer_instance

/-- The context of what happens. -/
def actor : Happening Θ → Nat
  | .done c _ _ _ _ | .tried c _ _ _ | .begun c _ _ _ _ _ => c
  | .initial _ _ => 0

/-- **Each loss that a later access of another context needs is linked to it** (S2 C44–C46). -/
def Losses (ρ : Realization Θ) (R : CtlOrders) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop := ∀ i j x y, H i = some x → H j = some y → i < j → actor x ≠ actor y → ∀ p ∈ touched R y, Losing p.1 p.2 x → Linked ρ H s (actor x) i (actor y) j

/-- **The birth of a leaf is linked to the accesses of the other contexts, and these to its end** (S2 C51). -/
def Lives (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop := ∀ i j x y, H i = some x → H j = some y → i < j → ∀ e ∈ ρ.events x, ∀ e' ∈ ρ.events y, e.1 ≠ e'.1 →
  (∀ l, e.2 = .begins l → e'.2.leaf = some l → Linked ρ H s e.1 i e'.1 j) ∧ ∀ l, e'.2 = .ends l → e.2.leaf = some l → Linked ρ H s e.1 i e'.1 j

/-- The leaf that an event writes, if it does; and if its access is not atomic (S2 C30, C33). -/
def Writing : Trait → Prop
  | .write _ _ | .store _ _ _ | .update _ _ _ _ => True
  | _ => False
def Plain : Trait → Prop
  | .read _ _ | .write _ _ => True
  | _ => False

/-- Two events are in conflict (S2 C30, C33): they reach one leaf, one of them writes, and one of them is not atomic. The copies of a construction are among these events. -/
def Contact (t t' : Trait) : Prop := (∃ l, t.leaf = some l ∧ t'.leaf = some l) ∧ (Writing t ∨ Writing t') ∧ (Plain t ∨ Plain t')

/-- **Each two events of two contexts that are in conflict are linked**, the copies of the constructions included (B7.26, B7.27; S2 C33, C47). -/
def Contacts (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop := ∀ i j x y, H i = some x → H j = some y → i < j → ∀ e ∈ ρ.events x, ∀ e' ∈ ρ.events y, e.1 ≠ e'.1 → Contact e.2 e'.2 → Linked ρ H s e.1 i e'.1 j

/-- **The handoffs of the history are ordered** (S2 C44–C46, C51.2(f)): the loss that a pair in conflict asks for comes before the later access. -/
theorem Losses.handoff {statics : Statics} {R : CtlOrders} (hl : Losses ρ R H s) (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} (hrf : Late ρ H rf) :
    HandoffOrdered Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := by
  refine handoff_ordered h hst h₀ hK R fun i j r x y b d hp hrj hctx hf hb hd => ?_
  -- a public step, its entry and its event
  have at_ : ∀ {k : Nat} {e : (ρ.chronicle H).Ev}, K.ev k = some e → ∃ hk : k < (publics H N).length, e.1 = (publics H N)[k].1 ∧ ∃ c d o w, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) ∧ Succ c d (s e.1) o w (s (e.1 + 1)) ∧ (publics H N)[k].2 ∈ labels (s e.1) c d o ∧ (ρ.graph H rf mo).ctx e = c ∧
      ctxAt ((publics H N).map (·.2)) k = c ∧ publicState H s N k = (s e.1).kern ∧ publicState H s N (k + 1) = (s (e.1 + 1)).kern := fun {k e} he => by
    obtain ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev k e).1 he
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨c', d', o', w, -, hx', hs, hm⟩ := publics_at h hk
    cases hx.symm.trans hx'
    have hst := publicState_at (s := s) hk
    have hst' := publicState_next h hk
    have hc : ctxAt ((publics H N).map (·.2)) k = c := by rw [ctxAt_eq (by simpa using hk), List.getElem_map]; exact (public_label hm).2.1
    rw [← h₁] at hx hs hm h₂ hst hst'
    exact ⟨hk, h₁, c, d, o, w, hx, hs, hm, (main_event hx h₂).1, hc, hst, hst'⟩
  obtain ⟨hkr, e₁, c₁, d₁, o₁, w₁, hx₁, -, -, g₁, k₁, m₁, n₁⟩ := at_ hb
  obtain ⟨hkj, e₂, c₂, d₂, o₂, w₂, hx₂, -, hl₂, g₂, k₂, m₂, -⟩ := at_ hd
  have hlt : b.1 < d.1 := by rw [e₁, e₂]; exact (publics_lt hkr hkj).2 hrj
  have hne : c₁ ≠ c₂ := fun e => hp.ctx (by rw [← hctx, k₁, k₂, e])
  obtain ⟨hj, acc, ha, hy⟩ := hp.right
  have hlab : ((publics H N).map (·.2))[j] = (publics H N)[j].2 := List.getElem_map _
  -- what the later step reads or writes
  have hmem : (x.leaf, usedMode Θ.ks (publicState H s N) ((publics H N).map (·.2)) j y) ∈ touched R (.done c₂ d₂ o₂ (s d.1) (s (d.1 + 1)) : Happening Θ) := by
    refine List.mem_flatMap.2 ⟨_, hl₂, List.mem_map.2 ⟨y, by rw [hlab, m₂] at ha; rw [ha]; exact hy, ?_⟩⟩
    rw [hp.leaf]
    unfold usedMode
    congr 1
    refine ite_congr (propext ⟨fun hu => ⟨hj, by rw [hlab, m₂]; exact hu⟩, fun ⟨_, hu⟩ => by rw [hlab, m₂] at hu; exact hu⟩) (fun _ => rfl) fun _ => rfl
  obtain ⟨hir, hno, hinc⟩ := hf
  have hinc := hinc r hir (Nat.le_refl _)
  rw [← hctx, k₁, m₁] at hinc
  rw [← hctx, k₁, n₁] at hno
  exact (hl _ _ _ _ hx₁ hx₂ hlt hne _ hmem ⟨hinc, hno⟩).hb h hrf g₁ (Nat.le_refl _) g₂ (Nat.le_refl _)

/-- The events of an entry are of its context, but for the first event of a created one. -/
theorem actor_of {z : Happening Θ} {e : Nat × Trait} (he : e ∈ ρ.events z) (h : ∀ n, e.2 ≠ .role (.start n)) : e.1 = actor z := by
  cases z with
  | done c d o st st' =>
    rcases List.mem_append.1 he with he | he
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; rfl
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 he; exact absurd rfl (h n)
  | tried | begun | initial => obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; rfl

/-- **Two events in conflict of two contexts are ordered** (S2 C33). -/
theorem Contacts.ordered (hl : Contacts ρ H s) (h : Unfolding H s) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} (hrf : Late ρ H rf) {a b : (ρ.chronicle H).Ev} {t t' : Trait} (ha : traitAt ρ H a = some t) (hb : traitAt ρ H b = some t') (hc : Contact t t')
    (hne : (ρ.graph H rf mo).ctx a ≠ (ρ.graph H rf mo).ctx b) (hlt : (ρ.chronicle H).Before a b) : (ρ.graph H rf mo).HB a b := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event a
  obtain ⟨y, hy, hk', he'⟩ := Realization.event b
  rw [traitAt_some hx hk] at ha
  rw [traitAt_some hy hk'] at hb
  have hca : (ρ.graph H rf mo).ctx a = ((ρ.events x)[a.2.1]).1 := congrArg Event.ctx he
  have hcb : (ρ.graph H rf mo).ctx b = ((ρ.events y)[b.2.1]).1 := congrArg Event.ctx he'
  have ha : ((ρ.events x)[a.2.1]).2 = t := Option.some.inj ha
  have hb : ((ρ.events y)[b.2.1]).2 = t' := Option.some.inj hb
  obtain ⟨⟨l, hl₁, hl₂⟩, -⟩ := id hc
  rcases hlt with hlt | ⟨heq, -⟩
  · exact (hl _ _ _ _ hx hy hlt _ (List.getElem_mem hk) _ (List.getElem_mem hk') (by rw [← hca, ← hcb]; exact hne) (by rw [ha, hb]; exact hc)).hb h hrf hca (Nat.le_refl _) hcb (Nat.le_refl _)
  · rw [← heq] at hy; cases hx.symm.trans hy
    refine absurd ?_ hne
    have e₁ := actor_of (List.getElem_mem hk) fun n e => (by rw [ha] at e; rw [e] at hl₁; cases hl₁)
    have e₂ := actor_of (List.getElem_mem hk') fun n e => (by rw [hb] at e; rw [e] at hl₂; cases hl₂)
    rw [hca, hcb, e₁, e₂]

/-- The three operations that move values have no access in the classification (S2 C36). -/
theorem moves_unclassified {c : Nat} {d : Demand Θ} {st : Shared} {o : Obs} {R : CtlOrders} (hd : d.Moves) {lbl : Label} (hl : lbl ∈ labels st c d o) {acc : List LeafAccess} (ha : classify Θ.ks Θ.L R st.kern lbl = some acc) : acc = [] := by
  cases d with
  | transfer | install => cases List.mem_singleton.1 hl; exact (Option.some.inj ha).symm
  | launch => cases List.mem_singleton.1 hl; unfold launchLabel at ha; split at ha <;> exact (Option.some.inj ha).symm
  | _ => exact hd.elim

/-- **The accesses to a `Synchronized` leaf are ordered** (S2 C44, C52, C51.2(d)), if the events in conflict are linked: by a creation, an observed completion, or a release of a lock that the next acquisition reads. -/
theorem Contacts.synchronized (hl : Contacts ρ H s) (h : Unfolding H s) {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} (hrf : Late ρ H rf) :
    SyncOrdered Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := by
  refine synchronized_ordered ρ.orders fun i j x y a d hp _ _ ha hd => ⟨a, d, .inl rfl, .inl rfl, ?_⟩
  -- an access of a public step, with its event in the entry
  have at_ : ∀ {k : Nat} {e : (ρ.chronicle H).Ev} {z : LeafAccess}, K.ev k = some e → StepAccess Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) k z → ∃ hk : k < (publics H N).length, e.1 = (publics H N)[k].1 ∧ ∃ c d o, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) ∧
      (ρ.graph H rf mo).ctx e = c ∧ ctxAt ((publics H N).map (·.2)) k = c ∧ ∃ t, (c, t) ∈ ρ.events (.done c d o (s e.1) (s (e.1 + 1))) ∧ t.leaf = some z.leaf ∧ t.class? = some (z.kind, z.order) := fun {k e z} he hz => by
    obtain ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev k e).1 he
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hp
    obtain ⟨c', d', o', w, -, hx', hs, hm⟩ := publics_at h hk
    cases hx.symm.trans hx'
    have hst := publicState_at (s := s) hk
    have hc : ctxAt ((publics H N).map (·.2)) k = c := by rw [ctxAt_eq (by simpa using hk), List.getElem_map]; exact (public_label hm).2.1
    rw [← h₁] at hx hs hm h₂ hst
    refine ⟨hk, h₁, c, d, o, hx, (main_event hx h₂).1, hc, ?_⟩
    obtain ⟨hk', acc, hacc, hmem⟩ := hz
    rw [List.getElem_map, hst] at hacc
    by_cases hd : d.Moves
    · rw [moves_unclassified hd hm hacc] at hmem; cases hmem
    · rcases classed (ρ := ρ) hs hd with ⟨e, -⟩ | ⟨lbl, acc', e, hacc', -, hcl⟩
      · rw [e] at hm; cases hm
      · rw [e] at hm; cases List.mem_singleton.1 hm
        cases hacc.symm.trans hacc'
        obtain ⟨t, ht, h₃, h₄⟩ := hcl z hmem
        exact ⟨t, List.mem_append_left _ (List.mem_map_of_mem ht), h₃, h₄⟩
  obtain ⟨hki, e₁, c₁, d₁, o₁, hx₁, g₁, k₁, t₁, m₁, l₁, n₁⟩ := at_ ha hp.left
  obtain ⟨hkj, e₂, c₂, d₂, o₂, hx₂, g₂, k₂, t₂, m₂, l₂, n₂⟩ := at_ hd hp.right
  have hlt : a.1 < d.1 := by rw [e₁, e₂]; exact (publics_lt hki hkj).2 hp.lt
  have hne : c₁ ≠ c₂ := fun e => hp.ctx (by rw [k₁, k₂, e])
  have writes : ∀ {t : Trait} {z : LeafAccess}, t.class? = some (z.kind, z.order) → z.kind.Writes → Writing t := fun {t z} e hw => by
    cases t <;> simp only [Trait.class?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> rw [← e.1] at hw <;> first | trivial | exact hw.elim
  have plain : ∀ {t : Trait} {z : LeafAccess}, t.class? = some (z.kind, z.order) → z.order = none → Plain t := fun {t z} e hw => by
    cases t <;> simp only [Trait.class?, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;> rw [hw] at e <;> first | trivial | exact absurd e.2 nofun
  exact (hl _ _ _ _ hx₁ hx₂ hlt _ m₁ _ m₂ hne ⟨⟨_, l₁, by rw [l₂, hp.leaf]⟩, hp.writes.imp (writes n₁) (writes n₂), hp.nonatomic.imp (plain n₁) (plain n₂)⟩).hb h hrf g₁ (Nat.le_refl _) g₂ (Nat.le_refl _)

/-- **The storage is ordered with its lives** (S2 C51.2(f); B7.28), if nothing is attempted. -/
theorem Lives.ordered (hl : Lives ρ H s) (h : Unfolding H s) (hn : ∀ i c d v st, H i ≠ some (.tried c d v st)) {lbls : List Label} {K : StepEvents (ρ.chronicle H).Ev} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} (hrf : Late ρ H rf) :
    LifetimeOrdered (ρ.graph H rf mo) (storageOf ρ H lbls (ρ.graph H rf mo) K) := by
  refine lifetime_ordered h (fun i c d v st hx => absurd hx (hn i c d v st)) fun a v l t ha htl hne => ?_
  obtain ⟨x, hx, hk, he⟩ := Realization.event a
  obtain ⟨y, hy, hk', he'⟩ := Realization.event v
  rw [traitAt_some hx hk] at ha
  rw [traitAt_some hy hk']
  have hca : (ρ.graph H rf mo).ctx a = ((ρ.events x)[a.2.1]).1 := congrArg Event.ctx he
  have hcv : (ρ.graph H rf mo).ctx v = ((ρ.events y)[v.2.1]).1 := congrArg Event.ctx he'
  rw [hca, hcv] at hne
  have ha : ((ρ.events x)[a.2.1]).2 = t := Option.some.inj ha
  -- one entry has the leaves of one context
  have one : ∀ {z : Happening Θ} {k k' : Nat} (hk : k < (ρ.events z).length) (hk' : k' < (ρ.events z).length), (∃ l, ((ρ.events z)[k]).2.leaf = some l) → (∃ l, ((ρ.events z)[k']).2 = .begins l ∨ ((ρ.events z)[k']).2 = .ends l) → ((ρ.events z)[k]).1 = ((ρ.events z)[k']).1 := fun {z k k'} hk hk' ⟨l, h₁⟩ ⟨l', h₂⟩ => by
    have e₁ := actor_of (List.getElem_mem hk) fun n e => (by rw [e] at h₁; cases h₁)
    have e₂ := actor_of (List.getElem_mem hk') fun n e => (by rw [e] at h₂; rcases h₂ with h₂ | h₂ <;> cases h₂)
    rw [e₁, e₂]
  constructor
  · intro hv hb
    have hv : ((ρ.events y)[v.2.1]).2 = .begins l := Option.some.inj hv
    rcases hb with hlt | ⟨heq, -⟩
    · exact ((hl _ _ _ _ hy hx hlt _ (List.getElem_mem hk') _ (List.getElem_mem hk) (Ne.symm hne)).1 l hv (by rw [ha]; exact htl)).hb h hrf hcv (Nat.le_refl _) hca (Nat.le_refl _)
    · rw [heq] at hy; cases hx.symm.trans hy
      exact absurd (one hk hk' ⟨l, by rw [ha]; exact htl⟩ ⟨l, .inl hv⟩) hne
  · intro hv hb
    have hv : ((ρ.events y)[v.2.1]).2 = .ends l := Option.some.inj hv
    rcases hb with hlt | ⟨heq, -⟩
    · exact ((hl _ _ _ _ hx hy hlt _ (List.getElem_mem hk) _ (List.getElem_mem hk') hne).2 l hv (by rw [ha]; exact htl)).hb h hrf hca (Nat.le_refl _) hcv (Nat.le_refl _)
    · rw [← heq] at hy; cases hx.symm.trans hy
      exact absurd (one hk hk' ⟨l, by rw [ha]; exact htl⟩ ⟨l, .inr hv⟩) hne

/-! ## The sources of the atomic reads -/

/-- The last value of each unit, after one more event. -/
def leaves (Θ : Contracts) (f : Nat → Option Nat) (t : Trait) : Nat → Option Nat := match writesUnit Θ t with
  | some p => fun u => if u = p.1 then some p.2 else f u
  | none => f

/-- Each read of a unit finds its last value. -/
def Fed (Θ : Contracts) (f : Nat → Option Nat) : List Trait → Prop
  | [] => True
  | t :: ts => (∀ p ∈ readsUnit Θ t, f p.1 = some p.2) ∧ Fed Θ (leaves Θ f t) ts

/-- The last value of each unit before the entry `i`. -/
def heldTo (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) : Nat → Nat → Option Nat
  | 0 => fun _ => none
  | i + 1 => (eventsAt ρ H i).foldl (leaves Θ) (heldTo ρ H i)

/-- **Each atomic load reads the last store before it.** -/
def Sources (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) : Prop := ∀ i, Fed Θ (heldTo ρ H i) (eventsAt ρ H i)

theorem fed_at {f : Nat → Option Nat} : ∀ {ts : List Trait}, Fed Θ f ts → ∀ k (hk : k < ts.length), ∀ p ∈ readsUnit Θ ts[k], ((ts.take k).foldl (leaves Θ) f) p.1 = some p.2
  | [], _, _, hk => by cases hk
  | t :: ts, h, 0, _ => fun p hp => h.1 p hp
  | t :: ts, h, k + 1, hk => fun p hp => by
    rw [List.take_succ_cons, List.foldl_cons]
    exact fed_at h.2 k (Nat.lt_of_succ_lt_succ hk) p hp

/-- The values `f` come from the last events that modify the units before the position `k` of the entry `i`. -/
def Comes (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (i k : Nat) (f : Nat → Option Nat) : Prop := ∀ u v, f u = some v → ∃ i' k', ∃ hk' : k' < (eventsAt ρ H i').length, (i' < i ∨ i' = i ∧ k' < k) ∧ writesUnit Θ (eventsAt ρ H i')[k'] = some (u, v) ∧
  ∀ j l, ∀ hl : l < (eventsAt ρ H j).length, (i' < j ∨ i' = j ∧ k' < l) → (j < i ∨ j = i ∧ l < k) → ∀ v', writesUnit Θ (eventsAt ρ H j)[l] ≠ some (u, v')

theorem Comes.event {i k : Nat} {f : Nat → Option Nat} (h : Comes ρ H i k f) (hk : k < (eventsAt ρ H i).length) : Comes ρ H i (k + 1) (leaves Θ f (eventsAt ρ H i)[k]) := by
  intro u v hv
  unfold leaves at hv
  have old : f u = some v → (∀ v', writesUnit Θ (eventsAt ρ H i)[k] ≠ some (u, v')) → ∃ i' k', ∃ hk' : k' < (eventsAt ρ H i').length, (i' < i ∨ i' = i ∧ k' < k + 1) ∧ writesUnit Θ (eventsAt ρ H i')[k'] = some (u, v) ∧
      ∀ j l, ∀ hl : l < (eventsAt ρ H j).length, (i' < j ∨ i' = j ∧ k' < l) → (j < i ∨ j = i ∧ l < k + 1) → ∀ v', writesUnit Θ (eventsAt ρ H j)[l] ≠ some (u, v') := fun hv hn => by
    obtain ⟨i', k', hk', h₁, h₂, h₃⟩ := h u v hv
    exact ⟨i', k', hk', h₁.imp id fun ⟨e, h⟩ => ⟨e, Nat.lt_succ_of_lt h⟩, h₂, fun j l hl a b v' => by
      rcases b with b | ⟨rfl, b⟩
      · exact h₃ j l hl a (.inl b) v'
      · rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
        · exact h₃ j l hl a (.inr ⟨rfl, b⟩) v'
        · exact hn v'⟩
  cases hw : writesUnit Θ (eventsAt ρ H i)[k] with
  | none => rw [hw] at hv old; exact old hv nofun
  | some p =>
    rw [hw] at hv old
    dsimp only at hv
    split at hv
    · rename_i e
      cases hv; subst e
      exact ⟨i, k, hk, .inr ⟨rfl, Nat.lt_succ_self _⟩, hw, fun j l hl a b => by rcases a with a | ⟨rfl, a⟩ <;> rcases b with b | ⟨e, b⟩ <;> omega⟩
    · rename_i e
      exact old hv fun v' e' => e (by cases e'; rfl)

theorem Comes.entry {i : Nat} {f : Nat → Option Nat} (h : Comes ρ H i (eventsAt ρ H i).length f) : Comes ρ H (i + 1) 0 f := fun u v hv => by
  obtain ⟨i', k', hk', h₁, h₂, h₃⟩ := h u v hv
  refine ⟨i', k', hk', .inl (by rcases h₁ with h | ⟨h, -⟩ <;> omega), h₂, fun j l hl a b => h₃ j l hl a ?_⟩
  rcases b with b | ⟨-, b⟩
  · rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
    · exact .inl b
    · exact .inr ⟨rfl, hl⟩
  · cases b

/-- The value of a unit before an event comes from the last event that modifies it. -/
theorem held_source : ∀ i k, k ≤ (eventsAt ρ H i).length → Comes ρ H i k (((eventsAt ρ H i).take k).foldl (leaves Θ) (heldTo ρ H i)) := by
  have inner : ∀ i, Comes ρ H i 0 (heldTo ρ H i) → ∀ k, k ≤ (eventsAt ρ H i).length → Comes ρ H i k (((eventsAt ρ H i).take k).foldl (leaves Θ) (heldTo ρ H i)) := fun i h₀ k => by
    induction k with
    | zero => exact fun _ => h₀
    | succ k ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem hk, List.foldl_append]
      exact (ih (Nat.le_of_lt hk)).event hk
  intro i
  induction i with
  | zero => exact inner 0 nofun
  | succ i ih =>
    refine inner _ ?_
    have := (ih _ (Nat.le_refl _)).entry
    rwa [List.take_length] at this

/-- The lifecycle edges go forward, and each atomic load has its source. -/
theorem Sources.sound (hs : Sources ρ H) (h : Unfolding H s) : (ρ.chronicle H).Sound ρ.bytes := by
  refine h.sound fun r u hr => ?_
  -- an event and its trait
  have at_ : ∀ e : (ρ.chronicle H).Ev, ∃ x, H e.1 = some x ∧ ∃ hk : e.2.1 < (eventsAt ρ H e.1).length, (((ρ.chronicle H).bare ρ.bytes).ev e).attrs = ρ.mark (eventsAt ρ H e.1)[e.2.1] := fun e => by
    obtain ⟨x, hx, hk, he⟩ := Realization.event e
    refine ⟨x, hx, by rw [eventsAt_some hx, List.length_map]; exact hk, ?_⟩
    rw [show ((ρ.chronicle H).bare ρ.bytes).ev e = _ from he]
    simp only [eventsAt_some hx, List.getElem_map]
  obtain ⟨x, hx, hk, hm⟩ := at_ r
  obtain ⟨v, hv⟩ := ((mark_units hm).2.2.1 u).1 hr
  have hval := (mark_units hm).2.2.2 u v hv
  obtain ⟨i', k', hk', hb, hw, hn⟩ := held_source (ρ := ρ) (H := H) r.1 r.2.1 (Nat.le_of_lt hk) u v (fed_at (hs r.1) r.2.1 hk (u, v) hv)
  obtain ⟨x', hx'⟩ : ∃ x', H i' = some x' := by
    cases hx' : H i' with
    | some x' => exact ⟨x', rfl⟩
    | none => unfold eventsAt at hk'; rw [hx'] at hk'; cases hk'
  let w : (ρ.chronicle H).Ev := produced hx' k' (by rw [eventsAt_some hx', List.length_map] at hk'; exact hk')
  obtain ⟨_, -, _, hmw⟩ := at_ w
  refine ⟨w, hb, ((mark_units hmw).1 u).2 ⟨v, hw⟩, fun y hwy hyr hy => ?_, v, (mark_units hmw).2.1 u v hw, hval⟩
  obtain ⟨_, -, hky, hmy⟩ := at_ y
  obtain ⟨v', hv'⟩ := ((mark_units hmy).1 u).1 hy
  exact hn y.1 y.2.1 hky hwy hyr v' hv'

/-- **Then the graph where each read takes the last store is one of the history**, and it is consistent (B7.23–25; S2 C31, C34). -/
theorem Sources.consistent (hs : Sources ρ H) (h : Unfolding H s) : ((ρ.chronicle H).last ρ.bytes).EventConsistent ∧ ((ρ.chronicle H).last ρ.bytes).FiniteCausalPast := Chronicle.last_consistent (hs.sound h)

/-- **An execution whose events are in order** (B7.23–30; S2 C34, C44–C47, C51.2(f)): there are data of the inherited correspondence for its operations, on the graph where each atomic read takes the last store before it; this graph is consistent, has a finite causal past, and satisfies the conditions of the handoffs, of the `Synchronized` leaves, of the lives and of the lifecycle; and any two of its events that are in conflict, in two contexts, are ordered, the copies of the constructions included. -/
def Conforms (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (N : Nat) : Prop := ∃ K : StepEvents (ρ.chronicle H).Ev, Depicts ρ H N K ∧
  (((ρ.chronicle H).last ρ.bytes).EventConsistent ∧ ((ρ.chronicle H).last ρ.bytes).FiniteCausalPast) ∧
  Corresponds ((ρ.chronicle H).last ρ.bytes) (publicState H s N) ((publics H N).map (·.2)) K ∧
  HandoffOrdered Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) ((ρ.chronicle H).last ρ.bytes) K ∧
  SyncOrdered Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) ((ρ.chronicle H).last ρ.bytes) K ∧
  LifetimeOrdered ((ρ.chronicle H).last ρ.bytes) (storageOf ρ H ((publics H N).map (·.2)) ((ρ.chronicle H).last ρ.bytes) K) ∧
  LifecycleOK ((ρ.chronicle H).last ρ.bytes) (publicState H s N) ((publics H N).map (·.2)) K ∧
  ∀ a b t t', traitAt ρ H a = some t → traitAt ρ H b = some t' → Contact t t' → ((ρ.chronicle H).last ρ.bytes).ctx a ≠ ((ρ.chronicle H).last ρ.bytes).ctx b → (ρ.chronicle H).Before a b → ((ρ.chronicle H).last ρ.bytes).HB a b

/-- **The conditions of the operations give those of the events.** -/
theorem conforming {statics : Statics} (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) (hfin : ∀ i, N ≤ i → H i = none) (hn : ∀ i c d v st, H i ≠ some (.tried c d v st)) (h₁ : Losses ρ ρ.orders H s) (h₂ : Lives ρ H s) (h₄ : Contacts ρ H s) (h₃ : Sources ρ H) : Conforms ρ H s N := by
  obtain ⟨K, hK⟩ := depicted h ρ N
  have hc := corresponds (rf := fun w r => (ρ.chronicle H).Before w r ∧ ∃ u, ((ρ.chronicle H).bare ρ.bytes).ModOn w u ∧ ((ρ.chronicle H).bare ρ.bytes).ReadOn r u ∧ ∀ x, (ρ.chronicle H).Before w x → (ρ.chronicle H).Before x r → ¬ ((ρ.chronicle H).bare ρ.bytes).ModOn x u)
    (mo := fun a b => (ρ.chronicle H).Before a b ∧ ∃ u, ((ρ.chronicle H).bare ρ.bytes).ModOn a u ∧ ((ρ.chronicle H).bare ρ.bytes).ModOn b u) h hfin hK
  have hrf : Late ρ H ((ρ.chronicle H).last ρ.bytes).rf := fun _ _ h₁ h₂ => ⟨h₁, h₂⟩
  exact ⟨K, hK, h₃.consistent h, hc, h₁.handoff h hst h₀ hK hrf, h₄.synchronized h hK hrf, h₂.ordered h hn hrf, hc.lifecycle, fun _ _ _ _ ha hb hc hne hlt => h₄.ordered h hrf ha hb hc hne hlt⟩

end

end Ern.Corpus.ControlFlow.Events
