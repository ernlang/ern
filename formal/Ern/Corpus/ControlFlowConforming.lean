import Ern.ControlFlow.Ordered
import Ern.ControlFlow.Realized
import Ern.ControlFlow.Lifespan
import Ern.Corpus.ControlFlowHeard

/-!
# Control flow corpus: the graph of a computed execution (test module)

What an execution of a corpus program gives to the conditions on its events (B7.23–30; S2 C34, C44–C47, C51.2(f)), decided on the list of its operations.

* `Linked`: the two orders between contexts that a program has by its creations and its awaitings (B7.26, B7.27): from the creator, up to the creation, to the created context; from a context that has ended to who has observed its end. `Linked.hb`: they are in `hb`, in the graph;
* `Losses`, `Lives`, `Contacts`, `Sources`: what is decided on the operations: each loss that a later access of another context needs is linked to it; the birth and the end of a leaf are linked to the accesses of the other contexts; the events in conflict are linked; each atomic load reads the last store before it;
* `conforming`: then the graph where each read takes the last store before it corresponds to the history, is consistent, has a finite causal past, and satisfies `HandoffOrdered`, `LifetimeOrdered` and `LifecycleOK`.

The interleaving gives no edge: an execution whose accesses are apart in time only is not accepted by these tests. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Events

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {N : Nat}

/-- **An order between two contexts that the program gives** (B7.26, B7.27): each event of `c` up to the entry `i` comes before each event of `d` from the entry `j` on. Either `c` has created `d` at the entry `i` or later, or `c` has ended and `d` has observed it at the entry `j` or before. -/
def Linked (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (c i d j : Nat) : Prop := (∃ i₀ ps sh vs o, i ≤ i₀ ∧ H i₀ = some (.done c (.launch ps sh vs) o (s i₀) (s (i₀ + 1))) ∧ d = (s i₀).S.C.length) ∨
  ∃ t q o o', q ≤ j ∧ H t = some (.done c .finish o (s t) (s (t + 1))) ∧ H q = some (.done d (.join c) o' (s q) (s (q + 1)))

theorem Linked.hb (h : Unfolding H s) {c i d j : Nat} (hl : Linked H s c i d j) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {a b : (ρ.chronicle H).Ev} (ha : (ρ.graph H rf mo).ctx a = c) (hi : a.1 ≤ i) (hb : (ρ.graph H rf mo).ctx b = d) (hj : j ≤ b.1) :
    (ρ.graph H rf mo).HB a b := by
  rcases hl with ⟨i₀, ps, sh, vs, o, hle, hx, rfl⟩ | ⟨t, q, o, o', hle, ht, hq⟩
  · exact hb_launch h hx ha (Nat.le_trans hi hle) hb
  · exact hb_complete h ht hq ha hb (Nat.le_trans hle hj)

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

/-- **Each loss that a later access of another context needs is linked to it** (S2 C44–C46). -/
def Losses (R : CtlOrders) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop := ∀ i j x y, H i = some x → H j = some y → i < j → actor x ≠ actor y → ∀ p ∈ touched R y, Losing p.1 p.2 x → Linked H s (actor x) i (actor y) j

/-- **The birth of a leaf is linked to the accesses of the other contexts, and these to its end** (S2 C51). -/
def Lives (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop := ∀ i j x y, H i = some x → H j = some y → i < j → ∀ e ∈ ρ.events x, ∀ e' ∈ ρ.events y, e.1 ≠ e'.1 →
  (∀ l, e.2 = .begins l → e'.2.leaf = some l → Linked H s e.1 i e'.1 j) ∧ ∀ l, e'.2 = .ends l → e.2.leaf = some l → Linked H s e.1 i e'.1 j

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
def Contacts (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) : Prop := ∀ i j x y, H i = some x → H j = some y → i < j → ∀ e ∈ ρ.events x, ∀ e' ∈ ρ.events y, e.1 ≠ e'.1 → Contact e.2 e'.2 → Linked H s e.1 i e'.1 j

/-- **The handoffs of the history are ordered** (S2 C44–C46, C51.2(f)): the loss that a pair in conflict asks for comes before the later access. -/
theorem Losses.handoff {statics : Statics} {R : CtlOrders} (hl : Losses R H s) (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) {K : StepEvents (ρ.chronicle H).Ev} (hK : Depicts ρ H N K) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} :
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
  exact (hl _ _ _ _ hx₁ hx₂ hlt hne _ hmem ⟨hinc, hno⟩).hb h g₁ (Nat.le_refl _) g₂ (Nat.le_refl _)

/-- The events of an entry are of its context, but for the first event of a created one. -/
theorem actor_of {z : Happening Θ} {e : Nat × Trait} (he : e ∈ ρ.events z) (h : ∀ n, e.2 ≠ .role (.start n)) : e.1 = actor z := by
  cases z with
  | done c d o st st' =>
    rcases List.mem_append.1 he with he | he
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; rfl
    · obtain ⟨n, -, rfl⟩ := List.mem_map.1 he; exact absurd rfl (h n)
  | tried | begun => obtain ⟨_, -, rfl⟩ := List.mem_map.1 he; rfl

/-- **Two events in conflict of two contexts are ordered** (S2 C33). -/
theorem Contacts.ordered (hl : Contacts ρ H s) (h : Unfolding H s) {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {a b : (ρ.chronicle H).Ev} {t t' : Trait} (ha : traitAt ρ H a = some t) (hb : traitAt ρ H b = some t') (hc : Contact t t')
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
  · exact (hl _ _ _ _ hx hy hlt _ (List.getElem_mem hk) _ (List.getElem_mem hk') (by rw [← hca, ← hcb]; exact hne) (by rw [ha, hb]; exact hc)).hb h hca (Nat.le_refl _) hcb (Nat.le_refl _)
  · rw [← heq] at hy; cases hx.symm.trans hy
    refine absurd ?_ hne
    have e₁ := actor_of (List.getElem_mem hk) fun n e => (by rw [ha] at e; rw [e] at hl₁; cases hl₁)
    have e₂ := actor_of (List.getElem_mem hk') fun n e => (by rw [hb] at e; rw [e] at hl₂; cases hl₂)
    rw [hca, hcb, e₁, e₂]

/-- **The storage is ordered with its lives** (S2 C51.2(f); B7.28), if nothing is attempted. -/
theorem Lives.ordered (hl : Lives ρ H s) (h : Unfolding H s) (hn : ∀ i c d v st, H i ≠ some (.tried c d v st)) {lbls : List Label} {K : StepEvents (ρ.chronicle H).Ev} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} :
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
    · exact ((hl _ _ _ _ hy hx hlt _ (List.getElem_mem hk') _ (List.getElem_mem hk) (Ne.symm hne)).1 l hv (by rw [ha]; exact htl)).hb h hcv (Nat.le_refl _) hca (Nat.le_refl _)
    · rw [heq] at hy; cases hx.symm.trans hy
      exact absurd (one hk hk' ⟨l, by rw [ha]; exact htl⟩ ⟨l, .inl hv⟩) hne
  · intro hv hb
    have hv : ((ρ.events y)[v.2.1]).2 = .ends l := Option.some.inj hv
    rcases hb with hlt | ⟨heq, -⟩
    · exact ((hl _ _ _ _ hx hy hlt _ (List.getElem_mem hk) _ (List.getElem_mem hk') hne).2 l hv (by rw [ha]; exact htl)).hb h hca (Nat.le_refl _) hcv (Nat.le_refl _)
    · rw [← heq] at hy; cases hx.symm.trans hy
      exact absurd (one hk hk' ⟨l, by rw [ha]; exact htl⟩ ⟨l, .inr hv⟩) hne

/-! ## The sources of the atomic reads -/

/-- The atomic unit that an event modifies, with the value that it leaves; and the one that it reads, with the value that it finds (S2 C31, C38, C42). -/
def writesUnit (Θ : Contracts) : Trait → Option (Nat × Nat)
  | .store l _ v | .update l _ _ v => some (l, v)
  | .write l v => if AtomicLeaf Θ.ks l then some (l, v) else none
  | _ => none

def readsUnit (Θ : Contracts) : Trait → Option (Nat × Nat)
  | .load l _ v | .update l _ v _ => some (l, v)
  | .read l v => if AtomicLeaf Θ.ks l then some (l, v) else none
  | _ => none

/-- The last value of each unit, after one more event. -/
def leaves (Θ : Contracts) (f : Nat → Option Nat) (t : Trait) : Nat → Option Nat := match writesUnit Θ t with
  | some p => fun u => if u = p.1 then some p.2 else f u
  | none => f

/-- Each read of a unit finds its last value. -/
def Fed (Θ : Contracts) (f : Nat → Option Nat) : List Trait → Prop
  | [] => True
  | t :: ts => (∀ p ∈ readsUnit Θ t, f p.1 = some p.2) ∧ Fed Θ (leaves Θ f t) ts

/-- The events of an entry. -/
def eventsAt (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (i : Nat) : List Trait := ((H i).elim [] ρ.events).map (·.2)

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

/-- What the attributes of an event say of the units (S2 C31, C38, C42). -/
theorem mark_units {E : Type} {G : Graph E Nat Nat Nat Nat} {e : E} {t : Trait} (h : (G.ev e).attrs = ρ.mark t) : (∀ u, G.ModOn e u ↔ ∃ v, writesUnit Θ t = some (u, v)) ∧ (∀ u v, writesUnit Θ t = some (u, v) → G.valW e = some v) ∧
    (∀ u, G.ReadOn e u ↔ ∃ v, readsUnit Θ t = some (u, v)) ∧ ∀ u v, readsUnit Θ t = some (u, v) → G.valR e = some v := by
  unfold Graph.ModOn Graph.ReadOn Graph.valW Graph.valR Graph.Reads Graph.Writes Graph.kind? Graph.unitOf Graph.acc?
  rw [h]
  cases t with
  | read l v | write l v =>
    unfold Realization.mark writesUnit readsUnit
    by_cases ha : AtomicLeaf Θ.ks l <;> simp [ha, Kind.Reads, Kind.Writes, UKind.kind]
  | load | store | update => simp [Realization.mark, writesUnit, readsUnit, Kind.Reads, Kind.Writes, UKind.kind]
  | _ => simp [Realization.mark, writesUnit, readsUnit]

theorem eventsAt_some {i : Nat} {x : Happening Θ} (hx : H i = some x) : eventsAt ρ H i = (ρ.events x).map (·.2) := by unfold eventsAt; rw [hx]; rfl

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

/-- **An execution whose events are in order** (B7.23–30; S2 C34, C44–C47, C51.2(f)): there are data of the inherited correspondence for its operations, on the graph where each atomic read takes the last store before it; this graph is consistent, has a finite causal past, and satisfies the conditions of the handoffs, of the lives and of the lifecycle; and any two of its events that are in conflict, in two contexts, are ordered, the copies of the constructions included. -/
def Conforms (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (s : Nat → Shared) (N : Nat) : Prop := ∃ K : StepEvents (ρ.chronicle H).Ev, Depicts ρ H N K ∧
  (((ρ.chronicle H).last ρ.bytes).EventConsistent ∧ ((ρ.chronicle H).last ρ.bytes).FiniteCausalPast) ∧
  Corresponds ((ρ.chronicle H).last ρ.bytes) (publicState H s N) ((publics H N).map (·.2)) K ∧
  HandoffOrdered Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) ((ρ.chronicle H).last ρ.bytes) K ∧
  LifetimeOrdered ((ρ.chronicle H).last ρ.bytes) (storageOf ρ H ((publics H N).map (·.2)) ((ρ.chronicle H).last ρ.bytes) K) ∧
  LifecycleOK ((ρ.chronicle H).last ρ.bytes) (publicState H s N) ((publics H N).map (·.2)) K ∧
  ∀ a b t t', traitAt ρ H a = some t → traitAt ρ H b = some t' → Contact t t' → ((ρ.chronicle H).last ρ.bytes).ctx a ≠ ((ρ.chronicle H).last ρ.bytes).ctx b → (ρ.chronicle H).Before a b → ((ρ.chronicle H).last ρ.bytes).HB a b

/-- **The conditions of the operations give those of the events.** -/
theorem conforming {statics : Statics} (h : Unfolding H s) (hst : StaticsOK statics) (h₀ : (s 0).kern = (SC.ofS3 (S3.init statics), [], [])) (hfin : ∀ i, N ≤ i → H i = none) (hn : ∀ i c d v st, H i ≠ some (.tried c d v st)) (h₁ : Losses ρ.orders H s) (h₂ : Lives ρ H s) (h₄ : Contacts ρ H s) (h₃ : Sources ρ H) : Conforms ρ H s N := by
  obtain ⟨K, hK⟩ := depicted h ρ N
  have hc := corresponds (rf := fun w r => (ρ.chronicle H).Before w r ∧ ∃ u, ((ρ.chronicle H).bare ρ.bytes).ModOn w u ∧ ((ρ.chronicle H).bare ρ.bytes).ReadOn r u ∧ ∀ x, (ρ.chronicle H).Before w x → (ρ.chronicle H).Before x r → ¬ ((ρ.chronicle H).bare ρ.bytes).ModOn x u)
    (mo := fun a b => (ρ.chronicle H).Before a b ∧ ∃ u, ((ρ.chronicle H).bare ρ.bytes).ModOn a u ∧ ((ρ.chronicle H).bare ρ.bytes).ModOn b u) h hfin hK
  exact ⟨K, hK, h₃.consistent h, hc, h₁.handoff h hst h₀ hK, h₂.ordered h hn, hc.lifecycle, fun _ _ _ _ ha hb hc hne hlt => h₄.ordered h ha hb hc hne hlt⟩

end

end Ern.Corpus.ControlFlow.Events
