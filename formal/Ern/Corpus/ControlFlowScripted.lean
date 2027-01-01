import Ern.Corpus.ControlFlowRejoins
import Ern.Corpus.ControlFlowRegistered
import Ern.Corpus.ControlFlowScripts

/-!
# Control flow corpus: scripts of requests with their graphs, where locks can be registered (test module)

As in `ControlFlowScripts`, a script gives the operations of several contexts, in order, without any plan: it shows what the memory and the concurrency models allow, and nothing about the formation of a program or its acceptance. Here a lock can be registered, and the events that the operations generate have their graph (B7.23–29).

* `went`: a script that can be done, with its history;
* `strayed`: two events that nothing orders; `followed`: two events in order by observed delegations; `kept`: a script whose events are all in order.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Scripted

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events

/-! ## A data race -/

section
variable {Θ : Contracts} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {ys : List (Nat × Happening Θ)}

/-- The leaf of an ordinary access, and whether it writes it. -/
def plainAt : Trait → Option (Nat × Bool)
  | .read l _ => some (l, false)
  | .write l _ => some (l, true)
  | _ => none

/-- Two ordinary accesses to a common byte, one of which writes (S2 C30), of one leaf or of two: two identities can occupy the same bytes one after the other (S1 §17, §83). -/
def Overlapping (ρ : Realization Θ) (t t' : Trait) : Prop := OptP (plainAt t) (fun x => OptP (plainAt t') (fun y => (¬ AtomicLeaf Θ.ks x.1 ∧ ¬ AtomicLeaf Θ.ks y.1) ∧ ((ρ.bytes x.1).base = (ρ.bytes y.1).base ∧ 0 < (ρ.bytes x.1).len ∧ 0 < (ρ.bytes y.1).len) ∧ (x.2 = true ∨ y.2 = true)) False) False

instance decOverlapping (ρ : Realization Θ) (t t' : Trait) : Decidable (Overlapping ρ t t') := by
  unfold Overlapping
  cases plainAt t with
  | none => exact .isFalse id
  | some x => cases plainAt t' with
    | none => exact .isFalse id
    | some y => exact inferInstanceAs (Decidable (_ ∧ _))

theorem plain_mark {t : Trait} {x : Nat × Bool} (h : plainAt t = some x) (hx : ¬ AtomicLeaf Θ.ks x.1) : ρ.mark t = .marks (some (.plain (ρ.bytes x.1) (if x.2 then .write else .read))) none := by
  cases t <;> cases h
  · show (if _ then _ else _) = _; rw [ite_eq_right fun h => hx h.1]; rfl
  · show (if _ then _ else _) = _; rw [ite_eq_right fun h => hx h.1]; rfl

theorem traitAt_mark {a : (ρ.chronicle H).Ev} {t : Trait} (h : traitAt ρ H a = some t) : (((ρ.chronicle H).last ρ.bytes).ev a).attrs = ρ.mark t := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event a
  cases (traitAt_some hx hk).symm.trans h
  exact congrArg Ern.ConcurrencyModel.Events.Event.attrs he

/-- Events with these traits conflict (S2 C30). -/
theorem Overlapping.conflict {t t' : Trait} (h : Overlapping ρ t t') {a b : (ρ.chronicle H).Ev} (ha : traitAt ρ H a = some t) (hb : traitAt ρ H b = some t') (hne : ((ρ.chronicle H).last ρ.bytes).ctx a ≠ ((ρ.chronicle H).last ρ.bytes).ctx b) :
    ((ρ.chronicle H).last ρ.bytes).Conflict a b ∧ ¬ ((ρ.chronicle H).last ρ.bytes).Atomic a := by
  unfold Overlapping at h
  cases hx : plainAt t with
  | none => rw [hx] at h; exact h.elim
  | some x =>
    cases hy : plainAt t' with
    | none => rw [hx, hy] at h; exact h.elim
    | some y =>
      rw [hx, hy] at h
      obtain ⟨⟨n₁, n₂⟩, ⟨b₁, b₂, b₃⟩, hw⟩ := h
      have ea : (((ρ.chronicle H).last ρ.bytes).ev a).attrs = _ := (traitAt_mark ha).trans (plain_mark hx n₁)
      have eb : (((ρ.chronicle H).last ρ.bytes).ev b).attrs = _ := (traitAt_mark hb).trans (plain_mark hy n₂)
      have ca : ((ρ.chronicle H).last ρ.bytes).acc? a = some (.plain (ρ.bytes x.1) (if x.2 then .write else .read)) := by unfold Ern.ConcurrencyModel.Events.Graph.acc?; rw [ea]
      have cb : ((ρ.chronicle H).last ρ.bytes).acc? b = some (.plain (ρ.bytes y.1) (if y.2 then .write else .read)) := by unfold Ern.ConcurrencyModel.Events.Graph.acc?; rw [eb]
      refine ⟨⟨ρ.bytes x.1, ρ.bytes y.1, by unfold Ern.ConcurrencyModel.Events.Graph.range?; rw [ca], by unfold Ern.ConcurrencyModel.Events.Graph.range?; rw [cb], hne, ⟨(ρ.bytes x.1).base, ⟨Nat.le_refl _, by omega⟩, by rw [b₁]; exact ⟨Nat.le_refl _, by omega⟩⟩, hw.imp (fun e => ?_) fun e => ?_⟩, fun ⟨_, _, _, e⟩ => by rw [ca] at e; cases e⟩
      · exact ⟨.write, by unfold Ern.ConcurrencyModel.Events.Graph.kind?; rw [ca, e]; rfl, trivial⟩
      · exact ⟨.write, by unfold Ern.ConcurrencyModel.Events.Graph.kind?; rw [cb, e]; rfl, trivial⟩

/-- **Two events at the places `i` and `j` are a data race** (S1 §18; S2 C33), in the graph where each read takes the last write. -/
def Raced (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (i j : Nat) : Prop := ∃ a b : (ρ.chronicle H).Ev, a.1 = i ∧ b.1 = j ∧ ((ρ.chronicle H).last ρ.bytes).Race a b

/-- What is computed for it. -/
def Racing (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (i j : Nat) : Prop := i < j ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e ∈ ρ.events x.2, ∃ e' ∈ ρ.events y.2, e.1 ≠ e'.1 ∧ Overlapping ρ e.2 e'.2 ∧ Unlinked ρ ys e.1 i j

instance (i j : Nat) : Decidable (Racing ρ ys i j) := by unfold Racing; infer_instance

/-- An event of an entry, with its context and its trait. -/
theorem event_at {i : Nat} {x : Happening Θ} (hx : H i = some x) {e : Nat × Trait} (he : e ∈ ρ.events x) : ∃ a : (ρ.chronicle H).Ev, a.1 = i ∧ traitAt ρ H a = some e.2 ∧ ((ρ.chronicle H).last ρ.bytes).ctx a = e.1 := by
  obtain ⟨k, hk, ek⟩ := List.getElem_of_mem he
  exact ⟨produced hx k hk, rfl, (traitAt_some (e := produced hx k hk) hx hk).trans (congrArg (fun z => some z.2) ek), (produced_ctx (rf := ((ρ.chronicle H).last ρ.bytes).rf) (mo := ((ρ.chronicle H).last ρ.bytes).mo) hx hk).trans (by rw [ek])⟩

theorem Racing.raced {i j : Nat} (hl : Lists ys H) (h : Unfolding H s) (hs : Sources ρ H) (ht : Racing ρ ys i j) : Raced ρ H i j := by
  obtain ⟨hlt, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e, he, e', he', hne, ho, hu⟩ := ht
  obtain ⟨a, ha, ta, ca⟩ := event_at ((hl.mem _ _).2 hx) he
  obtain ⟨b, hb, tb, cb⟩ := event_at ((hl.mem _ _).2 hy) he'
  have hc : ((ρ.chronicle H).last ρ.bytes).ctx a ≠ ((ρ.chronicle H).last ρ.bytes).ctx b := by rw [ca, cb]; exact hne
  obtain ⟨h₁, h₂⟩ := ho.conflict ta tb hc
  have hfwd : ∀ {a b}, ((ρ.chronicle H).last ρ.bytes).HB a b → (ρ.chronicle H).Before a b := fun hb => Chronicle.trans_forward (fun hp => Chronicle.last_forward (hs.sound h) (.inl (hp.elim .inl fun h => .inr (.inl h)))) hb
  refine ⟨a, b, ha, hb, hc, h₁, .inl h₂, no_order hl h hs (c := e.1) (by rw [ha, hb]; exact hu) ca (by rw [cb]; exact Ne.symm hne), fun hba => ?_⟩
  rcases hfwd hba with h' | ⟨h', -⟩
  · rw [ha, hb] at h'; exact Nat.lt_asymm h' hlt
  · rw [ha, hb] at h'; exact Nat.ne_of_gt hlt h'

/-- **Two events at the places `i` and `j` conflict, and are in order** (S2 C30, C33). -/
def Cleared (ρ : Realization Θ) (H : Nat → Option (Happening Θ)) (i j : Nat) : Prop := ∃ a b : (ρ.chronicle H).Ev, a.1 = i ∧ b.1 = j ∧ ((ρ.chronicle H).last ρ.bytes).Conflict a b ∧ ((ρ.chronicle H).last ρ.bytes).HB a b

def Clearing (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (n c i j : Nat) : Prop := n ≠ c ∧ ∃ x ∈ ys, x.1 = i ∧ ∃ y ∈ ys, y.1 = j ∧ ∃ e ∈ ρ.events x.2, ∃ e' ∈ ρ.events y.2, (e.1 = n ∧ e'.1 = c) ∧ Overlapping ρ e.2 e'.2

instance (n c i j : Nat) : Decidable (Clearing ρ ys n c i j) := by unfold Clearing; infer_instance

theorem Clearing.cleared {n c q i j : Nat} (hl : Lists ys H) (h : Unfolding H s) (ho : Observed H s n c q) (hle : q ≤ j) (ht : Clearing ρ ys n c i j) : Cleared ρ H i j := by
  obtain ⟨hne, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, e, he, e', he', ⟨rfl, rfl⟩, hv⟩ := ht
  obtain ⟨a, ha, ta, ca⟩ := event_at ((hl.mem _ _).2 hx) he
  obtain ⟨b, hb, tb, cb⟩ := event_at ((hl.mem _ _).2 hy) he'
  exact ⟨a, b, ha, hb, (hv.conflict ta tb (by rw [ca, cb]; exact hne)).1, ho.hb h ca cb (by rw [hb]; exact hle)⟩

/-- What is computed for two events in conflict of the contexts `c` and `e`, at the places `i` and `j`, where one of the orders that the operations give goes from the first to the second (`Linked`). -/
def Linking (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (c i e j : Nat) : Prop := LinkedIn (makes ys) (finishers ys) (awaits ys) (hands ρ ys) c i e j ∧ Clearing ρ ys c e i j

instance (c i e j : Nat) : Decidable (Linking ρ ys c i e j) := by unfold Linking; infer_instance

theorem Linking.cleared {c i e j : Nat} (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (hl : Lists ys H) (h : Unfolding H s) (ht : Linking ρ ys c i e j) : Cleared ρ H i j := by
  obtain ⟨h₁, hne, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, f, hf, f', hf', ⟨rfl, rfl⟩, ho⟩ := ht
  obtain ⟨a, ha, ta, ca⟩ := event_at ((hl.mem _ _).2 hx) hf
  obtain ⟨b, hb, tb, cb⟩ := event_at ((hl.mem _ _).2 hy) hf'
  exact ⟨a, b, ha, hb, (ho.conflict ta tb (by rw [ca, cb]; exact hne)).1, (linked_of hord hl h h₁).hb (mo := ((ρ.chronicle H).last ρ.bytes).mo) h (fun _ _ h₁ h₂ => ⟨h₁, h₂⟩) ca (Nat.le_of_eq ha) cb (Nat.le_of_eq hb.symm)⟩

/-- What is computed for two events in conflict of the contexts `c` and `e`, at the places `i` and `j`, with an event of a third context `d`, at the place `k`, between them: each of the two steps is one of the orders that the operations give (`Linked`). -/
def Relaying (ρ : Realization Θ) (ys : List (Nat × Happening Θ)) (c i d k e j : Nat) : Prop := (LinkedIn (makes ys) (finishers ys) (awaits ys) (hands ρ ys) c i d k ∧ LinkedIn (makes ys) (finishers ys) (awaits ys) (hands ρ ys) d k e j) ∧ (∃ z ∈ ys, z.1 = k ∧ ∃ v ∈ ρ.events z.2, v.1 = d) ∧ Clearing ρ ys c e i j

instance (c i d k e j : Nat) : Decidable (Relaying ρ ys c i d k e j) := by unfold Relaying; infer_instance

theorem Relaying.cleared {c i d k e j : Nat} (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (hl : Lists ys H) (h : Unfolding H s) (ht : Relaying ρ ys c i d k e j) : Cleared ρ H i j := by
  obtain ⟨⟨h₁, h₂⟩, ⟨⟨_, z⟩, hz, rfl, v, hv, rfl⟩, hne, ⟨_, x⟩, hx, rfl, ⟨_, y⟩, hy, rfl, f, hf, f', hf', ⟨rfl, rfl⟩, ho⟩ := ht
  obtain ⟨a, ha, ta, ca⟩ := event_at ((hl.mem _ _).2 hx) hf
  obtain ⟨b, hb, tb, cb⟩ := event_at ((hl.mem _ _).2 hy) hf'
  obtain ⟨m, hm, -, cm⟩ := event_at ((hl.mem _ _).2 hz) hv
  have hrf : Late ρ H ((ρ.chronicle H).last ρ.bytes).rf := fun _ _ h₁ h₂ => ⟨h₁, h₂⟩
  refine ⟨a, b, ha, hb, (ho.conflict ta tb (by rw [ca, cb]; exact hne)).1, .trans (b := m) ?_ ?_⟩
  · exact (linked_of hord hl h h₁).hb (mo := ((ρ.chronicle H).last ρ.bytes).mo) h hrf ca (Nat.le_of_eq ha) cm (Nat.le_of_eq hm.symm)
  · exact (linked_of hord hl h h₂).hb (mo := ((ρ.chronicle H).last ρ.bytes).mo) h hrf cm (Nat.le_of_eq hm) cb (Nat.le_of_eq hb.symm)

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

variable (at4 sat ends) in
/-- A context, its request and the observation. -/
abbrev Deed := Nat × Demand (capΘ at4 sat ends) × Obs

/-- The initialization with these statics, whose leaves have the value `v` (S1 §47; S2 C2). -/
def origin (statics : Statics) (v : Nat → Option Nat) : Shared := ⟨SC.ofS3 (S3.init statics), v, ⟨[], []⟩⟩

instance (L : MutexLayout) (S : SC) (reg : SyncReg) (c i : Nat) : Decidable (ResetLockPre L S reg c i) :=
  decidable_of_iff (OptP (reg[i]?) (fun e => (S.view c).ExercisableAt e.guarded .modify ∧ NoCoveringDesc S e.guarded ∧ OptP (ControlOf L S e) (fun ctl => S.flat.Usable ctl ∧ isLeaf S.P ctl) False ∧ CtrlRight L S e (S.view c).top) False) (by
    unfold ResetLockPre
    cases reg[i]? with
    | none => exact ⟨fun h => h.elim, fun ⟨_, h, _⟩ => by cases h⟩
    | some e => exact ⟨fun h => ⟨e, rfl, h⟩, fun ⟨_, h, h'⟩ => by cases h; exact h'⟩)

/-- What a recovery asks (S2 C18, C22), and nothing about its discipline (B7.21). -/
def Salvages (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Prop := match d with
  | .mutex (.recover m) => OptP (lockAt mutexLayout st.S st.L.reg m.2) (fun i => ResetLockPre mutexLayout st.S st.L.reg c i) False ∧ Fenced (at4 := at4) (sat := sat) (ends := ends) c (.mutex (.recover m)) st
  | _ => False

instance (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Decidable (Salvages c d st) := by unfold Salvages; split <;> infer_instance

/-- What an atomic load asks where locks are registered (S2 C22, C37): the value that it reads has no part in it. -/
def Peeks (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Prop := match d with
  | .observe a p ord => Check (at4 := at4) (sat := sat) (ends := ends) c (.observe a p ord) st.S st.V ∧ ∀ lbl ∈ labels st c (.observe a p ord : Demand (capΘ at4 sat ends)) (.val 0), EncapStep (capΘ at4 sat ends).pm (capΘ at4 sat ends).ks (capΘ at4 sat ends).L st.kern lbl st.kern
  | _ => False

instance (c : Nat) (d : Demand (capΘ at4 sat ends)) (st : Shared) : Decidable (Peeks c d st) := by
  unfold Peeks EncapStep
  split
  · exact @instDecidableAnd _ _ inferInstance (@List.decidableBAll _ _ (fun lbl => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _)
  · exact .isFalse id

theorem Peeks.legal {c : Nat} {d : Demand (capΘ at4 sat ends)} {st : Shared} (h : Peeks c d st) : Legal c d st := by
  unfold Peeks at h
  split at h
  · rename_i a p ord
    obtain ⟨hc, he⟩ := h
    obtain ⟨g₁, -, g₂⟩ := legal_of_checks (c := c) (r := (.observe a p ord : Demand (capΘ at4 sat ends))) (st := { st with L := ⟨[], []⟩ }) rfl hc trivial
    refine ⟨g₁, fun _ o hsh lbl hl => ?_, g₂⟩
    cases o with
    | val v =>
      obtain ⟨l, hl', rfl⟩ := List.mem_map.1 (show lbl ∈ (unitOf (region st.S p)).toList.map fun l => Label.readShared c a l ord v from hl)
      have := he (.readShared c a l ord 0) (List.mem_map_of_mem (f := fun l => Label.readShared c a l ord 0) hl')
      exact this
    | _ => exact hsh.elim
  · exact h.elim

/-- The request is legal, enabled, has the observation and does not fail (B1.2), and its context is live. -/
def Doable (x : Deed at4 sat ends) (st : Shared) : Prop := ((st.L.reg.isEmpty = true ∧ st.L.ar.isEmpty = true ∧ Check x.1 x.2.1 st.S st.V ∧ EndsMet x.1 x.2.1 st) ∨ Bound x.1 x.2.1 st ∨ Salvages x.1 x.2.1 st ∨ Peeks x.1 x.2.1 st) ∧ st.S.Live x.1 ∧ Enabled x.2.1 st ∧ AdmCheck .typed x.2.1 st.S st.V x.2.2 ∧ Provided x.1 x.2.1 st.S

theorem Doable.legal {x : Deed at4 sat ends} {st : Shared} (h : Doable x st) : Legal x.1 x.2.1 st := by
  rcases h.1 with ⟨h₁, h₂, hc, he⟩ | h | h | h
  · refine legal_of_checks ?_ hc he
    rw [show st.L = ⟨st.L.reg, st.L.ar⟩ from rfl, List.isEmpty_iff.1 h₁, List.isEmpty_iff.1 h₂]
  · exact legal_bound h
  · obtain ⟨c, d, o⟩ := x
    unfold Salvages at h
    dsimp only at h ⊢
    split at h
    · exact ⟨h.1, fenced_encap trivial h.2, trivial⟩
    · exact h.elim
  · exact h.legal

theorem Doable.succ {x : Deed at4 sat ends} {st : Shared} (h : Doable x st) : Succ x.1 x.2.1 st x.2.2 (result st.S x.2.1 x.2.2) (effect x.1 x.2.1 x.2.2 st) := by
  have hl := h.legal
  obtain ⟨-, -, he, ho, hp⟩ := h
  have ho := adm_of_check ho
  exact ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hp.not_fails _).2 rfl, rfl, rfl, rfl⟩

/-- The request is legal and waits: an acquisition of an occupied lock, or the observation of a context that has not ended (B7.14; S2 C8, C16). -/
def Awaiting (x : Deed at4 sat ends) (st : Shared) : Prop := st.S.Live x.1 ∧ (match x.2.1 with
  | .mutex (.acquire m s) => Bolted (at4 := at4) (sat := sat) (ends := ends) x.1 (.acquire m s) st
  | .join d => JoinLegal st.S x.1 d
  | _ => False) ∧ ¬ Enabled x.2.1 st

instance (x : Deed at4 sat ends) (st : Shared) : Decidable (Awaiting x st) := by
  unfold Awaiting
  refine @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ ?_ inferInstance)
  split <;> infer_instance

theorem Awaiting.legal {x : Deed at4 sat ends} {st : Shared} (h : Awaiting x st) : Legal x.1 x.2.1 st := by
  obtain ⟨c, d, o⟩ := x
  obtain ⟨-, h, hn⟩ := h
  dsimp only at h hn ⊢
  split at h
  · rename_i m s
    obtain ⟨h₁, h₂⟩ := h
    cases hi : lockAt mutexLayout st.S st.L.reg m.2 with
    | none => rw [hi] at h₁; exact h₁.elim
    | some i =>
      cases hr : st.L.reg[i]? with
      | none => rw [hi, Option.bind_some, hr] at h₁; exact h₁.elim
      | some e =>
        rw [hi, Option.bind_some, hr] at h₁
        obtain ⟨⟨g₁, g₂, g₃, g₄⟩, g₅⟩ := h₁
        refine ⟨?_, fun he => absurd he hn, ?_, h₂⟩
        · show OptP (lockAt mutexLayout st.S st.L.reg m.2) _ False
          rw [hi]; exact ⟨e, hr, g₁, g₂, g₃, g₄⟩
        · show OptP ((lockAt mutexLayout st.S st.L.reg m.2).bind (st.L.reg[·]?)) _ False
          rw [hi, Option.bind_some, hr]; exact g₅
  · exact ⟨h, fun he => absurd he hn, trivial⟩
  · exact h.elim

end

section
variable {Θ : Contracts}

/-! ## The history of a script -/

/-- What an operation of the script makes of the state: its effect, or nothing if its request waits there (B7.14). -/
def move (x : Nat × Demand Θ × Obs) (st : Shared) : Shared := if Enabled x.2.1 st then effect x.1 x.2.1 x.2.2 st else st

/-- What it is in the history: a success, or an attempt that finds the controller occupied, that is the value 1. -/
def happening (x : Nat × Demand Θ × Obs) (st : Shared) : Happening Θ := if Enabled x.2.1 st then .done x.1 x.2.1 x.2.2 st (effect x.1 x.2.1 x.2.2 st) else .tried x.1 x.2.1 1 st

/-- The state before the `i`-th operation; after the last one it stays. -/
def stateAt (l : List (Nat × Demand Θ × Obs)) (st : Shared) (i : Nat) : Shared := (l.take i).foldl (fun st x => move x st) st

theorem stateAt_succ {l : List (Nat × Demand Θ × Obs)} {st : Shared} {i : Nat} {x : Nat × Demand Θ × Obs} (hx : l[i]? = some x) : stateAt l st (i + 1) = move x (stateAt l st i) := by
  unfold stateAt
  rw [List.take_add_one, hx, List.foldl_append]; rfl

theorem stateAt_late {l : List (Nat × Demand Θ × Obs)} {st : Shared} {i : Nat} (hi : l.length ≤ i) : stateAt l st i = stateAt l st l.length := by
  unfold stateAt; rw [List.take_of_length_le hi, List.take_length]

/-- The operations, each with its place and its states. -/
def historyAt (l : List (Nat × Demand Θ × Obs)) (st : Shared) (i : Nat) : Option (Happening Θ) := (l[i]?).map fun x => happening x (stateAt l st i)

/-- The step from `st` to `st'` of an operation of a script: its context is live; its request succeeds, or it is legal and waits, and the state is the same. -/
def Goes (x : Nat × Demand Θ × Obs) (st st' : Shared) : Prop := st.S.Live x.1 ∧ ((Enabled x.2.1 st ∧ ∃ w, Succ x.1 x.2.1 st x.2.2 w st') ∨ ¬ Enabled x.2.1 st ∧ Legal x.1 x.2.1 st ∧ st' = st)

/-- **An execution of the concurrency model** from the initialization with these statics, whose operations are those of the script (B1.1.7): each of its requests is legal; it succeeds with its observation, or it waits; `ψ` is about its states. -/
def Went (statics : Statics) (v : Nat → Option Nat) (l : List (Nat × Demand Θ × Obs)) (ψ : (Nat → Option (Happening Θ)) → (Nat → Shared) → Prop) : Prop :=
  (∀ i x, l[i]? = some x → Goes x (stateAt l (origin statics v) i) (stateAt l (origin statics v) (i + 1))) ∧ ψ (historyAt l (origin statics v)) (stateAt l (origin statics v))

theorem went_unfolding (hdd : DDSound Θ.ks.toK) {statics : Statics} {v : Nat → Option Nat} {l : List (Nat × Demand Θ × Obs)} (hst : StaticsOK statics) (h : ∀ i x, l[i]? = some x → Goes x (stateAt l (origin statics v) i) (stateAt l (origin statics v) (i + 1))) :
    Unfolding (historyAt l (origin statics v)) (stateAt l (origin statics v)) := by
  refine ⟨(init_inv (k := Θ.ks.toK) hdd hst Θ.L).1, hdd, fun i c d o st st' hi => ?_, fun i c d v st hi => ?_, fun i c d o st st' n hi => ?_, fun i hi => ?_, fun i ws st hi => ?_⟩
  · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨hl, hs⟩ := h i x hx
    unfold happening at e
    split at e
    · rename_i he
      have e' : stateAt l (origin statics v) (i + 1) = effect x.1 x.2.1 x.2.2 (stateAt l (origin statics v) i) := by rw [stateAt_succ hx]; unfold move; rw [ite_eq_left he]
      cases e
      refine ⟨rfl, e'.symm, hl, ?_⟩
      rw [← e']; exact (hs.resolve_right fun h => h.1 he).2
    · cases e
  · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hi
    obtain ⟨hl, hs⟩ := h i x hx
    unfold happening at e
    split at e
    · cases e
    · rename_i he; cases e; exact ⟨rfl, (hs.resolve_left fun h => he h.1).2.2, hl⟩
  · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hi
    unfold happening at e
    split at e <;> cases e
  · have : l.length ≤ i := by
      cases hx : l[i]? with
      | none => exact List.getElem?_eq_none_iff.1 hx
      | some x => unfold historyAt at hi; rw [hx] at hi; cases hi
    rw [stateAt_late (Nat.le_succ_of_le this), stateAt_late this]
  · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hi
    unfold happening at e
    split at e <;> cases e

section
variable (Can : Nat × Demand Θ × Obs → Shared → Prop) [∀ x st, Decidable (Can x st)]

/-- One pass over the script: `Can` holds of each request in its state, the operations are gathered, and `k` gets them with the last state. -/
def passing : List (Nat × Demand Θ × Obs) → Shared → Nat → List (Nat × Happening Θ) → (List (Nat × Happening Θ) → Shared → Bool) → Bool
  | [], st, _, acc, k => k acc.reverse st
  | x :: l, st, n, acc, k => decide (Can x st) && force (move x st) fun st' => force (n + 1) fun n' => passing l st' n' ((n, if Enabled x.2.1 st then .done x.1 x.2.1 x.2.2 st st' else .tried x.1 x.2.1 1 st) :: acc) k

end

/-- The operations from the place `n` on. -/
def listed : Nat → List (Nat × Demand Θ × Obs) → Shared → List (Nat × Happening Θ)
  | _, [], _ => []
  | n, x :: l, st => (n, happening x st) :: listed (n + 1) l (move x st)

theorem listed_mem : ∀ {l : List (Nat × Demand Θ × Obs)} {n : Nat} {st : Shared}, (∀ i x, historyAt l st i = some x ↔ (n + i, x) ∈ listed n l st) ∧ (listed n l st).Pairwise (fun a b => a.1 < b.1) ∧ ∀ y ∈ listed n l st, n ≤ y.1
  | [], n, st => ⟨fun i x => by simp [historyAt, listed], .nil, nofun⟩
  | y :: l, n, st => by
    obtain ⟨h₁, h₂, h₃⟩ := listed_mem (l := l) (n := n + 1) (st := move y st)
    refine ⟨fun i x => ?_, List.pairwise_cons.2 ⟨fun z hz => h₃ z hz, h₂⟩, fun z hz => ?_⟩
    · cases i with
      | zero =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h; exact .head _
        · rcases List.mem_cons.1 h with e | h
          · cases e; rfl
          · exact absurd (h₃ _ h) (Nat.not_succ_le_self _)
      | succ i =>
        have : historyAt (y :: l) st (i + 1) = historyAt l (move y st) i := rfl
        rw [this, h₁ i x, show n + 1 + i = n + (i + 1) by omega]
        refine ⟨.tail _, fun h => (List.mem_cons.1 h).resolve_left fun e => ?_⟩
        have := (Prod.mk.inj e).1; omega
    · rcases List.mem_cons.1 hz with rfl | hz
      · exact Nat.le_refl _
      · exact Nat.le_of_succ_le (h₃ z hz)

section
variable {Can : Nat × Demand Θ × Obs → Shared → Prop} [∀ x st, Decidable (Can x st)]

theorem passing_spec (hcan : ∀ x st, Can x st → Goes x st (move x st)) : ∀ {l : List (Nat × Demand Θ × Obs)} {st : Shared} {n : Nat} {acc : List (Nat × Happening Θ)} {k : List (Nat × Happening Θ) → Shared → Bool}, passing Can l st n acc k = true →
    (∀ i x, l[i]? = some x → Goes x (stateAt l st i) (stateAt l st (i + 1))) ∧ k (acc.reverse ++ listed n l st) (stateAt l st l.length) = true
  | [], _, _, _, _, h => ⟨nofun, by rw [show listed _ [] _ = ([] : List (Nat × Happening Θ)) from rfl, List.append_nil]; exact h⟩
  | x :: l, st, n, acc, k, h => by
    unfold passing at h
    rw [Force.eq, Force.eq, Bool.and_eq_true] at h
    obtain ⟨h₁, h₂⟩ := passing_spec hcan h.2
    have h₀ : Goes x st (move x st) := hcan _ _ (of_decide_eq_true h.1)
    refine ⟨fun i y hy => ?_, ?_⟩
    · cases i with
      | zero =>
        cases hy; exact h₀
      | succ i => exact h₁ i y hy
    · have e : (if Enabled x.2.1 st then .done x.1 x.2.1 x.2.2 st (move x st) else .tried x.1 x.2.1 1 st : Happening Θ) = happening x st := by
        unfold happening move
        split <;> rfl
      rw [e, List.reverse_cons, List.append_assoc] at h₂; exact h₂

end

theorem pass_lists {statics : Statics} {v : Nat → Option Nat} {l : List (Nat × Demand Θ × Obs)} : Lists (listed 0 l (origin statics v)) (historyAt l (origin statics v)) := by
  obtain ⟨h₁, h₂, -⟩ := listed_mem (l := l) (n := 0) (st := origin statics v)
  exact ⟨fun i x => by rw [h₁ i x, Nat.zero_add], h₂⟩

section
variable {statics : Statics} {v : Nat → Option Nat} {l : List (Nat × Demand Θ × Obs)}

theorem graphed {ρ : Realization Θ} (hU : Unfolding (historyAt l (origin statics v)) (stateAt l (origin statics v))) (hS : Sources ρ (historyAt l (origin statics v))) : Graphed ρ (historyAt l (origin statics v)) (stateAt l (origin statics v)) l.length := by
  obtain ⟨K, hK⟩ := depicted hU ρ l.length
  have hc := corresponds (rf := ((ρ.chronicle _).last ρ.bytes).rf) (mo := ((ρ.chronicle _).last ρ.bytes).mo) hU (fun i hi => by unfold historyAt; rw [List.getElem?_eq_none hi]; rfl) hK
  exact ⟨K, hK, hS.consistent hU, hc, hc.lifecycle⟩

/-- The entry is a success. -/
def settledAt : Happening Θ → Bool
  | .done _ _ _ _ _ => true
  | _ => false

section
variable {Can : Nat × Demand Θ × Obs → Shared → Prop} [∀ x st, Decidable (Can x st)]

/-- A script that can be done, with its graph, where all the losses, the lives and the pairs in conflict are in order (S2 C44–C47, C51). -/
theorem keeping (hdd : DDSound Θ.ks.toK) (hcan : ∀ x st, Can x st → Goes x st (move x st)) {ρ : Realization Θ} (hst : StaticsOK statics) {φ : Shared → Prop} [DecidablePred φ] (h : passing Can l (origin statics v) 0 [] (fun ys st => okay ρ ys && (ys.all (fun y => settledAt y.2) && decide (φ st))) = true) : Went statics v l fun H s => Conforms ρ H s l.length ∧ φ (s l.length) := by
  obtain ⟨h₁, h₂⟩ := passing_spec hcan h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  obtain ⟨g₁, g₂, hord⟩ := okay_iff.1 h₂.1
  have hU := went_unfolding hdd hst h₁
  obtain ⟨g₃, g₄, g₅⟩ := orderly_of hord pass_lists hU g₁
  refine ⟨h₁, conforming hU hst rfl (fun i hi => ?_) (fun i c d v st hx => ?_) g₃ g₄ g₅ (g₂.sources pass_lists), of_decide_eq_true h₂.2.2⟩
  · unfold historyAt; rw [List.getElem?_eq_none hi]; rfl
  · obtain ⟨x, hx', e⟩ := Option.map_eq_some_iff.1 hx
    have := List.all_eq_true.1 h₂.2.1 _ ((pass_lists.mem i _).1 hx)
    cases this

/-- A script that can be done, with its graph, where two events, at the places `i` and `j`, are a data race. -/
theorem clashing (hdd : DDSound Θ.ks.toK) (hcan : ∀ x st, Can x st → Goes x st (move x st)) {ρ : Realization Θ} (hst : StaticsOK statics) {i j : Nat} (h : passing Can l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Racing ρ ys i j)) = true) :
    Went statics v l fun H s => Graphed ρ H s l.length ∧ Raced ρ H i j := by
  obtain ⟨h₁, h₂⟩ := passing_spec hcan h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true] at h₂
  have hU := went_unfolding hdd hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  exact ⟨h₁, graphed hU hS, (of_decide_eq_true h₂.2 : Racing ρ _ i j).raced pass_lists hU hS⟩

end

end

end

section
variable {at4 : List Nat} {sat : Sat} {ends : EndPoint → EndPart → Boundary → Prop}

/-- What can be done, or waits, is a step of a script. -/
theorem pass_goes (x : Deed at4 sat ends) (st : Shared) (h₀ : Doable x st ∨ Awaiting x st) : Goes x st (move x st) := by
  unfold move
  rcases h₀ with h₀ | h₀
  · rw [ite_eq_left h₀.2.2.1]; exact ⟨h₀.2.1, .inl ⟨h₀.2.2.1, _, h₀.succ⟩⟩
  · rw [ite_eq_right h₀.2.2]; exact ⟨h₀.1, .inr ⟨h₀.2.2, h₀.legal, rfl⟩⟩

variable [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)]

instance (x : Deed at4 sat ends) (st : Shared) : Decidable (Doable x st) := by unfold Doable; infer_instance

/-- One pass over the script: each request is done, or waits. -/
abbrev pass : List (Deed at4 sat ends) → Shared → Nat → List (Nat × Happening (capΘ at4 sat ends)) → (List (Nat × Happening (capΘ at4 sat ends)) → Shared → Bool) → Bool := passing fun x st => Doable x st ∨ Awaiting x st

theorem pass_spec {l : List (Deed at4 sat ends)} {st : Shared} {n : Nat} {acc : List (Nat × Happening (capΘ at4 sat ends))} {k : List (Nat × Happening (capΘ at4 sat ends)) → Shared → Bool} (h : pass l st n acc k = true) :
    (∀ i x, l[i]? = some x → Goes x (stateAt l st i) (stateAt l st (i + 1))) ∧ k (acc.reverse ++ listed n l st) (stateAt l st l.length) = true :=
  passing_spec pass_goes h

section
variable {statics : Statics} {v : Nat → Option Nat} {l : List (Deed at4 sat ends)}

/-- A script that can be done, whose last state satisfies `φ`. -/
theorem went {φ : Shared → Prop} [DecidablePred φ] (h : pass l (origin statics v) 0 [] (fun _ st => decide (φ st)) = true) : Went statics v l fun _ s => φ (s l.length) :=
  let ⟨h₁, h₂⟩ := pass_spec h; ⟨h₁, of_decide_eq_true h₂⟩

/-- The same with its graph, where nothing orders two events, at the places `i` and `j`. -/
theorem strayed {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) {i j : Nat} {clash : Bool} (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Lost ρ ys i j clash)) = true) :
    Went statics v l fun H s => Graphed ρ H s l.length ∧ Astray ρ H i j clash := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  exact ⟨h₁, graphed hU hS, (of_decide_eq_true h₂.2 : Lost ρ _ i j clash).astray pass_lists hU hS⟩

/-- What is computed for an attempt: the operation `i` waits, and it has the event `t` of the context `c`. -/
def Trying (ρ : Realization (capΘ at4 sat ends)) (ys : List (Nat × Happening (capΘ at4 sat ends))) (c i : Nat) (t : Trait) : Prop := ∃ y ∈ ys, y.1 = i ∧ (match y.2 with | .tried _ _ _ _ => True | _ => False) ∧ (c, t) ∈ ρ.events y.2

omit [∀ p ls s, Decidable (sat p ls s)] [∀ e p k, Decidable (ends e p k)] in
instance (ρ : Realization (capΘ at4 sat ends)) (ys : List (Nat × Happening (capΘ at4 sat ends))) (c i : Nat) (t : Trait) : Decidable (Trying ρ ys c i t) := by
  unfold Trying
  refine @List.decidableBEx _ _ (fun y => @instDecidableAnd _ _ _ (@instDecidableAnd _ _ ?_ _)) _
  split <;> infer_instance

/-- **An attempt with its accesses** (B7.14; B7.23–25): the operation `i` waits, and `t` is an event of the context `c` in its entry. -/
def Tried (ρ : Realization (capΘ at4 sat ends)) (H : Nat → Option (Happening (capΘ at4 sat ends))) (c i : Nat) (t : Trait) : Prop := (∃ c' d v st, H i = some (.tried c' d v st)) ∧ ∃ e : (ρ.chronicle H).Ev, e.1 = i ∧ traitAt ρ H e = some t ∧ ((ρ.chronicle H).last ρ.bytes).ctx e = c

theorem trying {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) {c i j : Nat} {t : Trait} (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && (decide (Trying ρ ys c i t) && decide (Trying ρ ys c j t))) = true) :
    Went statics v l fun H s => Graphed ρ H s l.length ∧ Tried ρ H c i t ∧ Tried ρ H c j t := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  have key : ∀ {i : Nat}, Trying ρ (listed 0 l (origin statics v)) c i t → Tried ρ (historyAt l (origin statics v)) c i t := fun {i} ⟨⟨_, y⟩, hy, e, hy', he⟩ => by
    subst e
    have hx := (pass_lists.mem _ _).2 hy
    refine ⟨?_, event_at hx he⟩
    cases y with
    | tried c' d v' st => exact ⟨c', d, v', st, hx⟩
    | _ => exact hy'.elim
  exact ⟨h₁, graphed hU hS, key (of_decide_eq_true h₂.2.1), key (of_decide_eq_true h₂.2.2)⟩

/-- The same with its graph, where two events, at the places `i` and `j`, are a data race. -/
theorem racing {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) {i j : Nat} (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Racing ρ ys i j)) = true) :
    Went statics v l fun H s => Graphed ρ H s l.length ∧ Raced ρ H i j :=
  clashing (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) pass_goes hst h

/-- The same with its graph, where two events of the contexts `n` and `c` conflict, and are in order by an observation of `n` by `c` at the place `q`, through observed delegations. -/
theorem clearing {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) (links : List (Nat × Nat)) {n c q i j : Nat} (hle : q ≤ j)
    (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && (decide (Chained ys n links c q) && decide (Clearing ρ ys n c i j))) = true) :
    Went statics v l fun H s => Graphed ρ H s l.length ∧ Observed H s n c q ∧ Cleared ρ H i j := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  have hO := (of_decide_eq_true h₂.2.1 : Chained _ n links c q).observed pass_lists hU
  exact ⟨h₁, graphed hU hS, hO, (of_decide_eq_true h₂.2.2 : Clearing ρ _ n c i j).cleared pass_lists hU hO hle⟩

/-- The same with its graph, where two events of the contexts `c` and `e` conflict, and are in order through a third context `d`. -/
theorem relaying {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) {c i d k e j : Nat} (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq)
    (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Relaying ρ ys c i d k e j)) = true) : Went statics v l fun H s => Graphed ρ H s l.length ∧ Cleared ρ H i j := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  exact ⟨h₁, graphed hU hS, (of_decide_eq_true h₂.2 : Relaying ρ _ c i d k e j).cleared hord pass_lists hU⟩

/-- The same with its graph, where two events of the contexts `c` and `e` conflict, and are in order by one creation, one observation or one handoff of a lock. -/
theorem linking {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) {c i e j : Nat} (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq)
    (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Linking ρ ys c i e j)) = true) : Went statics v l fun H s => Graphed ρ H s l.length ∧ Cleared ρ H i j := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  exact ⟨h₁, graphed hU hS, (of_decide_eq_true h₂.2 : Linking ρ _ c i e j).cleared hord pass_lists hU⟩

/-- The same with its graph, where the context `c` observes at the place `q` the end of `n`, by observed delegations, and two events of these contexts, at the places `i` and `j`, are in order. -/
theorem followed {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) (links : List (Nat × Nat)) {n c q i j : Nat} (hle : q ≤ j)
    (h : pass l (origin statics v) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && (decide (Chained ys n links c q) && decide (Meeting ρ ys n c i j))) = true) :
    Went statics v l fun H s => Graphed ρ H s l.length ∧ Observed H s n c q ∧ Ordered ρ H n c i j := by
  obtain ⟨h₁, h₂⟩ := pass_spec h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  have hU := went_unfolding (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) hst h₁
  have hS := (of_decide_eq_true h₂.1 : FedIn ρ _ _).sources pass_lists
  have hO := (of_decide_eq_true h₂.2.1 : Chained _ n links c q).observed pass_lists hU
  exact ⟨h₁, graphed hU hS, hO, (of_decide_eq_true h₂.2.2 : Meeting ρ _ n c i j).ordered pass_lists hU hO hle⟩

/-- The same with its graph, where all the losses, the lives and the pairs in conflict are in order (S2 C44–C47, C51). -/
theorem kept {ρ : Realization (capΘ at4 sat ends)} (hst : StaticsOK statics) {φ : Shared → Prop} [DecidablePred φ] (h : pass l (origin statics v) 0 [] (fun ys st => okay ρ ys && (ys.all (fun y => settledAt y.2) && decide (φ st))) = true) : Went statics v l fun H s => Conforms ρ H s l.length ∧ φ (s l.length) :=
  keeping (Θ := capΘ at4 sat ends) (fun _ _ h => h.elim) pass_goes hst h

end

/-! ## Scripts from an empty initialization -/

section
variable {l : List (Deed at4 sat ends)} {ρ : Realization (capΘ at4 sat ends)}

/-- The initial contents where there is no static. -/
abbrev blank : Nat → Option Nat := fun _ => none

/-- The script can be done from the initialization, and its last state satisfies `φ`. -/
def Did (l : List (Deed at4 sat ends)) (φ : Shared → Prop) : Prop := Went [] blank l fun _ s => φ (s l.length)

/-- The script can be done, all its losses, lives and pairs in conflict are in order in its graph (S2 C44–C47, C51), and its last state satisfies `φ`. -/
def Orders (ρ : Realization (capΘ at4 sat ends)) (l : List (Deed at4 sat ends)) (φ : Shared → Prop) : Prop := Went [] blank l fun H s => Conforms ρ H s l.length ∧ φ (s l.length)

/-- The script can be done, it has a consistent graph, and its operations `i` and `j` are there a data race (S2 C33). -/
def Races (ρ : Realization (capΘ at4 sat ends)) (l : List (Deed at4 sat ends)) (i j : Nat) : Prop := Went [] blank l fun H s => Graphed ρ H s l.length ∧ Raced ρ H i j

/-- The script can be done, it has a consistent graph, and its operations `i` and `j` conflict there, in order. -/
def Clears (ρ : Realization (capΘ at4 sat ends)) (l : List (Deed at4 sat ends)) (i j : Nat) : Prop := Went [] blank l fun H s => Graphed ρ H s l.length ∧ Cleared ρ H i j

theorem did {φ : Shared → Prop} [DecidablePred φ] (h : pass l (origin [] blank) 0 [] (fun _ st => decide (φ st)) = true) : Did l φ := went h

theorem orders {φ : Shared → Prop} [DecidablePred φ] (h : pass l (origin [] blank) 0 [] (fun ys st => okay ρ ys && (ys.all (fun y => settledAt y.2) && decide (φ st))) = true) : Orders ρ l φ := kept (by decide) h

theorem races {i j : Nat} (h : pass l (origin [] blank) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Racing ρ ys i j)) = true) : Races ρ l i j := racing (by decide) h

theorem clears (links : List (Nat × Nat)) (n c q : Nat) {i j : Nat} (hle : q ≤ j) (h : pass l (origin [] blank) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && (decide (Chained ys n links c q) && decide (Clearing ρ ys n c i j))) = true) : Clears ρ l i j :=
  let ⟨h₁, h₂, _, h₃⟩ := clearing (by decide) links hle h; ⟨h₁, h₂, h₃⟩

theorem clears_by (c e : Nat) {i j : Nat} (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (h : pass l (origin [] blank) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Linking ρ ys c i e j)) = true) : Clears ρ l i j := linking (by decide) hord h

theorem clears_through (c d k e : Nat) {i j : Nat} (hord : ReleaseOrder ρ.orders.rel ∧ AcquireOrder ρ.orders.acq) (h : pass l (origin [] blank) 0 [] (fun ys _ => decide (FedIn ρ (fun _ => none) ys) && decide (Relaying ρ ys c i d k e j)) = true) : Clears ρ l i j := relaying (by decide) hord h

end

end

end Ern.Corpus.ControlFlow.Scripted
