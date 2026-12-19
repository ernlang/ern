import Ern.ConcurrencyModel.Correspondence
import Ern.ConcurrencyModel.EventDecide
import Ern.ConcurrencyModel.EventFinitePast
import Ern.ConcurrencyModel.EventErasure

/-!
# B7 — the bounded reference realization and its event generator (B7.19–B7.25)

A general module: its input is an execution `(σ, lbls)`, a byte layout `lay` of the leaves and the
failed attempts `att`; it imports neither the runner of B7 nor `SafeTrace`.

* `real`: the bounded reference realization of one labelled step (C27–C29, C47): its physical
  events, in the order C28 requires within the step. The physical accesses of O4 and of the
  transfers of C5 are represented. A failed attempt is a read of a declared byte range, placed after
  the step it follows. Fragment (`InFrag`): the kernel operations except `writeShared`, `spawn`,
  by-value `spawn`, `terminate`, `join`. Outside the fragment a step gets one pure marker: atomic
  units, controllers and their `rf`/`mo` are not realized.
* `evs`, `graph`: the generator, from the execution to a finite list graph; the origin of an event
  is its provenance (step index, position in the step).
* The seven conditions of `EventConsistent` (C34), `OrderLegal` (C40) and `FiniteCausalPast` (C34)
  for every generated graph, each separately, under the trace facts `CreMono` and `JoinAfter`
  where `hb` needs them; both facts hold on every `EncapRun`.
* `proj`: the projection to one representative event per step (`StepEvents`), and `Corresponds`
  (K1–K4) under the trace facts, all derived from `EncapRun`.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7.Gen

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

/-- The attributes of a generated event (C27): contexts, units, values and storages are numbers. -/
abbrev At := Attrs Nat Nat Nat Nat

/-- A generated event (C27). -/
abbrev Ev := Event Nat Nat Nat Nat

/-- A pure authority marker (C27, C29, C45). -/
def mk : At := .marks none none

/-- A non-atomic access of the byte range `r` of kind `k`, designating no unit (C27, C30). -/
def acc (r : Range) (k : Kind) : At := .marks (some (.plain r k)) none

/-- A synchronization event of role `x` (C27, C28). -/
def sy (x : SyncRole Nat) : At := .marks none (some x)

/-- One access of kind `k` per leaf, at the byte range the layout gives it (C27, C29). -/
def accs (lay : Nat → Range) (k : Kind) (ls : List Nat) : List At := ls.map fun l => acc (lay l) k

/-- The begin-validity events of the places a step creates (C27, C28; Spec 1 §40). -/
def begins (s s' : SC) : List At :=
  (List.range' s.P.length (s'.P.length - s.P.length)).map fun p => .validity ⟨true, p⟩

/-- The end-validity events of the places a step kills (C27, C28; Spec 1 §40). -/
def ends (s s' : SC) : List At :=
  ((List.range s.P.length).filter fun p => !s.dead p && s'.dead p).map fun p => .validity ⟨false, p⟩

/-- The events of one step: those before its representative, the representative, those after,
each with its context (C26, C28). -/
structure Blk where
  pre : List (Nat × At)
  rep : Nat × At
  post : List (Nat × At)

/-- The events of a step in their order within the step (C28). -/
def Blk.raw (b : Blk) : List (Nat × At) := b.pre ++ b.rep :: b.post

/-- A step of context `c` whose accesses come first, then the events `rest`; with no access, a
marker represents it (C28, C45 L1: the access precedes the marker that revokes its capacity). -/
def accBlk (c : Nat) (as rest : List At) : Blk :=
  match as with
  | [] => ⟨[], (c, mk), rest.map (c, ·)⟩
  | a :: as => ⟨[], (c, a), (as ++ rest).map (c, ·)⟩

/-- The bounded reference realization of a labelled step from `s` to `s'` (C27–C29, C45, C47;
Spec 1 §60–§75; C4, C5, C7, C8):
* O9, O10: one access per leaf; O4: reads of the source leaves then writes of the destination
  leaves, then the loss marker; O8: writes of the holder leaves, then the loss marker;
* O6, O14: a marker, then the begin-validity events; O7, O13: a marker, then the end-validity
  events;
* `spawn` (C4, C47): begin-validity of the new locals, the yield loss marker, then `spawn(c)`; the
  child emits `start(c)`; by-value `spawn` (C5, C47) puts the construction reads and writes of the
  transfers between the begin-validity events and the loss marker;
* `terminate` (C7, C47): the termination loss marker, the end-validity events, then
  `complete(c)`; `join(d)` (C8): one event of role `join(d)`;
* every other label: one pure marker (outside the fragment `InFrag`). -/
def real (lay : Nat → Range) (s s' : SC) : Label → Blk
  | .kernel c (.read _ ls) => accBlk c (accs lay .read ls) []
  | .kernel c (.write _ ls) => accBlk c (accs lay .write ls) []
  | .kernel c (.transfer src dst) =>
      accBlk c (accs lay .read (footprint s.P src) ++ accs lay .write (footprint s.P dst)) [mk]
  | .kernel c (.store _ p) => accBlk c (accs lay .write (footprint s.P p)) [mk]
  | .kernel c (.enter _ _) => ⟨[], (c, mk), (begins s s').map (c, ·)⟩
  | .kernel c (.alloc _ _ _) => ⟨[], (c, mk), (begins s s').map (c, ·)⟩
  | .kernel c .exit => ⟨[], (c, mk), (ends s s').map (c, ·)⟩
  | .kernel c (.free _ _) => ⟨[], (c, mk), (ends s s').map (c, ·)⟩
  | .spawn c _ _ =>
      ⟨(begins s s' ++ [mk]).map (c, ·), (c, sy (.spawn s.C.length)),
        [(s.C.length, sy (.start s.C.length))]⟩
  | .spawnVal c _ _ vs =>
      ⟨(begins s s' ++ vs.flatMap (fun v => accs lay .read (footprint s.P v.1) ++
          accs lay .write (footprint s'.P v.2)) ++ [mk]).map (c, ·),
        (c, sy (.spawn s.C.length)), [(s.C.length, sy (.start s.C.length))]⟩
  | .terminate c => ⟨[], (c, mk), (ends s s' ++ [sy (.complete c)]).map (c, ·)⟩
  | .join c d => ⟨[], (c, sy (.join d)), []⟩
  | l => ⟨[], (l.requester, mk), []⟩

/-- The fragment of the reference realization (C26 item 3): the labels `real` realizes. -/
def InFrag : Label → Bool
  | .kernel _ (.writeShared _ _) => false
  | .kernel _ _ | .spawn .. | .spawnVal .. | .terminate _ | .join _ _ => true
  | _ => false

/-- Numbering of the events of step `i` from position `p` (C27: the origin of an event). -/
def num (i : Nat) : Nat → List (Nat × At) → List Ev
  | _, [] => []
  | p, x :: l => ⟨x.1, ⟨i, p⟩, x.2⟩ :: num i (p + 1) l

section Gen

variable (lay : Nat → Range) (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label)
  (att : Nat → List (Nat × Range))

/-- The events of step `i`: its realization, then the failed attempts that follow it, each a read
of a declared byte range by a context (C27, C29; `formal/DESIGN.md`, an attempt corresponds to no
successful step). -/
def blk (i : Nat) : Blk :=
  let b : Blk := match lbls[i]? with
    | some l => real lay (σ i).1 (σ (i + 1)).1 l
    | none => ⟨[], (0, mk), []⟩
  { b with post := b.post ++ (att i).map fun x => (x.1, acc x.2 .read) }

/-- The generator (C26 item 3): the events of the steps, in the order of the trace and of each
step. -/
def evs : List Ev := (List.range lbls.length).flatMap fun i => num i 0 (blk lay σ lbls att i).raw

/-- The generated graph (C26, C28, C31): `po` by context and index, no `rf`, no `mo`. -/
def graph : ListGraph (evs lay σ lbls att).length Nat Nat Nat Nat :=
  ⟨fun a => (evs lay σ lbls att)[a.1]'a.2, fun _ => ⟨0, 0⟩, [], []⟩

end Gen

/-! ## Attributes of the generated events -/

/-- The `sync` attribute (C27). -/
def syncOf : At → Option (SyncRole Nat)
  | .marks _ s => s
  | .validity _ => none

/-- The `acc` attribute (C27). -/
def accOf : At → Option (Acc Nat Nat)
  | .marks a _ => a
  | .validity _ => none

/-- No access, or a non-atomic access designating no unit (C27, C30). -/
def Plain (a : At) : Prop := accOf a = none ∨ ∃ r k, accOf a = some (.plain r k)

/-- The step creates a context (C4, C5). -/
def isCre : Label → Bool
  | .spawn .. | .spawnVal .. => true
  | _ => false

/-- An event before the representative: no `sync`, at most a plain access. -/
def PreOK (x : Nat × At) : Prop := syncOf x.2 = none ∧ Plain x.2

/-- The representative of a step from `s` labelled `l`: a plain access at most; its role, if any,
is `spawn` of the context the step creates or `join` of the target of the step (C28). -/
def RepOK (s : SC) (l : Label) (x : Nat × At) : Prop :=
  Plain x.2 ∧ ∀ r, syncOf x.2 = some r →
    (isCre l = true ∧ r = .spawn s.C.length) ∨ (∃ c d, l = .join c d ∧ r = .join d)

/-- An event after the representative: a plain access at most; its role, if any, is `start` of the
context the step creates, in that context, or `complete` of the terminating context, in it
(C28). -/
def PostOK (s : SC) (l : Label) (x : Nat × At) : Prop :=
  Plain x.2 ∧ ∀ r, syncOf x.2 = some r →
    (isCre l = true ∧ r = .start s.C.length ∧ x.1 = s.C.length) ∨
    (∃ c, l = .terminate c ∧ r = .complete c ∧ x.1 = c)

theorem plain_mk : Plain mk := .inl rfl
theorem plain_acc (r : Range) (k : Kind) : Plain (acc r k) := .inr ⟨r, k, rfl⟩
theorem plain_sy (x : SyncRole Nat) : Plain (sy x) := .inl rfl
theorem plain_val (v : Validity Nat) : Plain (.validity v) := .inl rfl

/-- The events of `accBlk` carry no role and at most a plain access. -/
theorem accBlk_ok {c : Nat} {as rest : List At} (h1 : ∀ a ∈ as, syncOf a = none ∧ Plain a)
    (h2 : ∀ a ∈ rest, syncOf a = none ∧ Plain a) :
    (accBlk c as rest).pre = [] ∧ syncOf (accBlk c as rest).rep.2 = none ∧
      Plain (accBlk c as rest).rep.2 ∧
      ∀ x ∈ (accBlk c as rest).post, syncOf x.2 = none ∧ Plain x.2 := by
  cases as with
  | nil =>
    refine ⟨rfl, rfl, plain_mk, fun x hx => ?_⟩
    simp only [accBlk, List.mem_map] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    exact h2 a ha
  | cons a as =>
    refine ⟨rfl, (h1 a (by simp)).1, (h1 a (by simp)).2, fun x hx => ?_⟩
    simp only [accBlk, List.mem_map, List.mem_append] at hx
    obtain ⟨b, hb | hb, rfl⟩ := hx
    · exact h1 b (by simp [hb])
    · exact h2 b hb

theorem accs_ok (lay : Nat → Range) (k : Kind) (ls : List Nat) :
    ∀ a ∈ accs lay k ls, syncOf a = none ∧ Plain a := by
  intro a ha
  simp only [accs, List.mem_map] at ha
  obtain ⟨l, -, rfl⟩ := ha
  exact ⟨rfl, plain_acc _ _⟩

theorem begins_ok (s s' : SC) : ∀ a ∈ begins s s', syncOf a = none ∧ Plain a := by
  intro a ha
  simp only [begins, List.mem_map] at ha
  obtain ⟨p, -, rfl⟩ := ha
  exact ⟨rfl, plain_val _⟩

theorem ends_ok (s s' : SC) : ∀ a ∈ ends s s', syncOf a = none ∧ Plain a := by
  intro a ha
  simp only [ends, List.mem_map] at ha
  obtain ⟨p, -, rfl⟩ := ha
  exact ⟨rfl, plain_val _⟩

/-- A block whose events carry no role and at most plain accesses satisfies the zone conditions. -/
theorem quiet_ok {s : SC} {l : Label} {b : Blk} (h0 : ∀ x ∈ b.pre, PreOK x)
    (h1 : syncOf b.rep.2 = none ∧ Plain b.rep.2)
    (h2 : ∀ x ∈ b.post, syncOf x.2 = none ∧ Plain x.2) :
    (∀ x ∈ b.pre, PreOK x) ∧ RepOK s l b.rep ∧ ∀ x ∈ b.post, PostOK s l x :=
  ⟨h0, ⟨h1.2, fun r hr => by rw [h1.1] at hr; cases hr⟩,
    fun x hx => ⟨(h2 x hx).2, fun r hr => by rw [(h2 x hx).1] at hr; cases hr⟩⟩

theorem mapc_ok {c : Nat} {l : List At} (h : ∀ a ∈ l, syncOf a = none ∧ Plain a) :
    ∀ x ∈ l.map (c, ·), syncOf x.2 = none ∧ Plain x.2 := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  exact h a ha

/-- **The zones of the reference realization** (C28, C47): no role before the representative; the
representative carries `spawn` of the created context or `join` of the target; after it, `start`
of the created context in that context, or `complete` of the terminating context; no atomic
access, no unit. -/
theorem real_ok (lay : Nat → Range) (s s' : SC) (l : Label) :
    (∀ x ∈ (real lay s s' l).pre, PreOK x) ∧ RepOK s l (real lay s s' l).rep ∧
      ∀ x ∈ (real lay s s' l).post, PostOK s l x := by
  have ab : ∀ {c : Nat} {as rest : List At}, (∀ a ∈ as, syncOf a = none ∧ Plain a) →
      (∀ a ∈ rest, syncOf a = none ∧ Plain a) →
      (∀ x ∈ (accBlk c as rest).pre, PreOK x) ∧ RepOK s l (accBlk c as rest).rep ∧
        ∀ x ∈ (accBlk c as rest).post, PostOK s l x := by
    intro c as rest h1 h2
    obtain ⟨e, r1, r2, r3⟩ := accBlk_ok (c := c) h1 h2
    exact quiet_ok (by rw [e]; simp) ⟨r1, r2⟩ r3
  have none_ok : ∀ a ∈ ([] : List At), syncOf a = none ∧ Plain a := by simp
  have mk_ok : ∀ a ∈ [mk], syncOf a = none ∧ Plain a := fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact ⟨rfl, plain_mk⟩
  cases l with
  | kernel c op =>
    cases op with
    | read a ls => exact ab (accs_ok lay _ _) none_ok
    | write a ls => exact ab (accs_ok lay _ _) none_ok
    | transfer src dst =>
      exact ab (fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · exact accs_ok lay _ _ a h
        · exact accs_ok lay _ _ a h) mk_ok
    | store a p => exact ab (accs_ok lay _ _) mk_ok
    | enter ps ls => exact quiet_ok (by simp [real]) ⟨rfl, plain_mk⟩ (mapc_ok (begins_ok s s'))
    | alloc pr ow ls => exact quiet_ok (by simp [real]) ⟨rfl, plain_mk⟩ (mapc_ok (begins_ok s s'))
    | exit => exact quiet_ok (by simp [real]) ⟨rfl, plain_mk⟩ (mapc_ok (ends_ok s s'))
    | free p a => exact quiet_ok (by simp [real]) ⟨rfl, plain_mk⟩ (mapc_ok (ends_ok s s'))
    | _ => exact quiet_ok (by simp [real]) ⟨rfl, plain_mk⟩ (by simp [real])
  | spawn c ps ls =>
    refine ⟨fun x hx => ?_, ⟨plain_sy _, fun r hr => .inl ⟨rfl, by simp [real, sy, syncOf] at hr; exact hr.symm⟩⟩,
      fun x hx => ?_⟩
    · simp only [real] at hx
      have := mapc_ok (c := c) (l := begins s s' ++ [mk]) (fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · exact begins_ok s s' a h
        · exact mk_ok a h) x hx
      exact ⟨this.1, this.2⟩
    · simp only [real, List.mem_singleton] at hx
      subst hx
      exact ⟨plain_sy _, fun r hr => .inl ⟨rfl, by simp [sy, syncOf] at hr; exact hr.symm, rfl⟩⟩
  | spawnVal c ps ls vs =>
    refine ⟨fun x hx => ?_, ⟨plain_sy _, fun r hr => .inl ⟨rfl, by simp [real, sy, syncOf] at hr; exact hr.symm⟩⟩,
      fun x hx => ?_⟩
    · simp only [real] at hx
      have := mapc_ok (c := c) (l := begins s s' ++ vs.flatMap (fun v => accs lay .read
          (footprint s.P v.1) ++ accs lay .write (footprint s'.P v.2)) ++ [mk]) (fun a ha => by
        simp only [List.mem_append, List.mem_flatMap] at ha
        rcases ha with (h | ⟨v, -, h | h⟩) | h
        · exact begins_ok s s' a h
        · exact accs_ok lay _ _ a h
        · exact accs_ok lay _ _ a h
        · exact mk_ok a h) x hx
      exact ⟨this.1, this.2⟩
    · simp only [real, List.mem_singleton] at hx
      subst hx
      exact ⟨plain_sy _, fun r hr => .inl ⟨rfl, by simp [sy, syncOf] at hr; exact hr.symm, rfl⟩⟩
  | terminate c =>
    refine ⟨by simp [real], ⟨plain_mk, fun r hr => by simp [real, mk, syncOf] at hr⟩, fun x hx => ?_⟩
    simp only [real, List.mem_map, List.mem_append, List.mem_singleton] at hx
    obtain ⟨a, ha | rfl, rfl⟩ := hx
    · exact ⟨(ends_ok s s' a ha).2, fun r hr => by rw [(ends_ok s s' a ha).1] at hr; cases hr⟩
    · exact ⟨plain_sy _, fun r hr => .inr ⟨c, rfl, by simp [sy, syncOf] at hr; exact hr.symm, rfl⟩⟩
  | join c d =>
    exact ⟨by simp [real], ⟨plain_sy _, fun r hr => .inr ⟨c, d, rfl, by simp [real, sy, syncOf] at hr; exact hr.symm⟩⟩,
      by simp [real]⟩
  | _ => exact quiet_ok (by simp [real]) ⟨rfl, plain_mk⟩ (by simp [real])

/-! ## Provenance and order of the generated events -/

/-- Strict lexicographic order of origins (C27). -/
def OLt (o o' : Origin) : Prop := o.step < o'.step ∨ (o.step = o'.step ∧ o.pos < o'.pos)

theorem mem_num {i : Nat} : ∀ {p : Nat} {l : List (Nat × At)} {e : Ev}, e ∈ num i p l →
    ∃ q, ∃ h : q < l.length, e = ⟨l[q].1, ⟨i, p + q⟩, l[q].2⟩
  | _, [], _, h => by simp [num] at h
  | p, x :: l, e, h => by
    simp only [num, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨0, by simp, by simp⟩
    · obtain ⟨q, hq, rfl⟩ := mem_num h
      exact ⟨q + 1, by simp; omega, by simp; omega⟩

theorem getElem_mem_num {i : Nat} : ∀ {p : Nat} {l : List (Nat × At)} (q : Nat) (h : q < l.length),
    (⟨l[q].1, ⟨i, p + q⟩, l[q].2⟩ : Ev) ∈ num i p l
  | _, [], _, h => by simp at h
  | p, x :: l, 0, _ => by simp [num]
  | p, x :: l, q + 1, h => by
    simp only [num, List.mem_cons]
    right
    have := getElem_mem_num (i := i) (p := p + 1) (l := l) q (by simp at h; omega)
    simpa [Nat.add_assoc, Nat.add_comm 1 q] using this

theorem num_sorted (i : Nat) : ∀ (p : Nat) (l : List (Nat × At)),
    (num i p l).Pairwise fun a b => OLt a.origin b.origin
  | _, [] => by simp [num]
  | p, x :: l => by
    simp only [num, List.pairwise_cons]
    refine ⟨fun b hb => ?_, num_sorted i (p + 1) l⟩
    obtain ⟨q, _, rfl⟩ := mem_num hb
    exact .inr ⟨rfl, by simp; omega⟩

/-- `List.range` is sorted (a choice-free proof). -/
theorem range_sorted (n : Nat) : (List.range n).Pairwise (· < ·) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij => by simpa using hij

section Order

variable {lay : Nat → Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Range)}

/-- Every generated event is an event of a step of the trace, at a position of that step. -/
theorem mem_evs {e : Ev} (h : e ∈ evs lay σ lbls att) :
    ∃ i, i < lbls.length ∧ ∃ q, ∃ hq : q < (blk lay σ lbls att i).raw.length,
      e = ⟨(blk lay σ lbls att i).raw[q].1, ⟨i, q⟩, (blk lay σ lbls att i).raw[q].2⟩ := by
  simp only [evs, List.mem_flatMap, List.mem_range] at h
  obtain ⟨i, hi, he⟩ := h
  obtain ⟨q, hq, rfl⟩ := mem_num he
  exact ⟨i, hi, q, hq, by simp⟩

/-- The generated events are sorted by origin. -/
theorem evs_sorted : (evs lay σ lbls att).Pairwise fun a b => OLt a.origin b.origin := by
  unfold evs
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => num_sorted i 0 _, (range_sorted _).imp fun {a b} hab x hx y hy => ?_⟩
  obtain ⟨_, _, rfl⟩ := mem_num hx
  obtain ⟨_, _, rfl⟩ := mem_num hy
  exact .inl hab

/-- **The index order is the origin order** of the generated events. -/
theorem idx_lt {a b : Fin (evs lay σ lbls att).length}
    (h : OLt ((evs lay σ lbls att)[a.1]'a.2).origin ((evs lay σ lbls att)[b.1]'b.2).origin) :
    a < b := by
  have hs := List.pairwise_iff_getElem.1 (evs_sorted (lay := lay) (σ := σ) (lbls := lbls)
    (att := att))
  rcases Nat.lt_trichotomy a.1 b.1 with hab | hab | hab
  · exact hab
  · have : a = b := Fin.ext hab
    subst this
    rcases h with h | ⟨_, h⟩ <;> omega
  · have h' := hs b.1 a.1 b.2 a.2 hab
    rcases h with h | ⟨h1, h2⟩ <;> rcases h' with h' | ⟨h1', h2'⟩ <;> omega

/-- Two generated events with the same origin are the same event. -/
theorem origin_inj {a b : Fin (evs lay σ lbls att).length}
    (h : ((evs lay σ lbls att)[a.1]'a.2).origin = ((evs lay σ lbls att)[b.1]'b.2).origin) :
    a = b := by
  have hs := List.pairwise_iff_getElem.1 (evs_sorted (lay := lay) (σ := σ) (lbls := lbls)
    (att := att))
  rcases Nat.lt_trichotomy a.1 b.1 with hab | hab | hab
  · have h' := hs a.1 b.1 a.2 b.2 hab
    rw [h] at h'
    rcases h' with h' | ⟨_, h'⟩ <;> omega
  · exact Fin.ext hab
  · have h' := hs b.1 a.1 b.2 a.2 hab
    rw [h] at h'
    rcases h' with h' | ⟨_, h'⟩ <;> omega

end Order

/-! ## Trace facts -/

/-- Creation identities grow along the trace (C4, C5): a later creating step creates a larger
identity. -/
def CreMono (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) : Prop :=
  ∀ i j (hi : i < lbls.length) (hj : j < lbls.length), i < j → isCre lbls[i] = true →
    isCre lbls[j] = true → (σ i).1.C.length < (σ j).1.C.length

/-- Every `terminate(d)` precedes every `join(d)` (C7, C8). -/
def JoinAfter (lbls : List Label) : Prop :=
  ∀ t q (ht : t < lbls.length) (hq : q < lbls.length) c d, lbls[t] = .terminate d →
    lbls[q] = .join c d → t < q

/-- The steps of a created context follow its creation (C4, C5). -/
def After (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label) : Prop :=
  ∀ s j (hs : s < lbls.length) (hj : j < lbls.length), isCre lbls[s] = true →
    lbls[j].requester = (σ s).1.C.length → s < j

/-- No step of a context follows its termination (C7). -/
def TermLast (lbls : List Label) : Prop :=
  ∀ t j (ht : t < lbls.length) (hj : j < lbls.length) c, lbls[t] = .terminate c →
    lbls[j].requester = c → j ≤ t

/-! ## Zones of the generated steps -/

section Zones

variable {lay : Nat → Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Range)}

theorem blk_ok {i : Nat} (hi : i < lbls.length) :
    (∀ x ∈ (blk lay σ lbls att i).pre, PreOK x) ∧
      RepOK (σ i).1 lbls[i] (blk lay σ lbls att i).rep ∧
      ∀ x ∈ (blk lay σ lbls att i).post, PostOK (σ i).1 lbls[i] x := by
  obtain ⟨h0, h1, h2⟩ := real_ok lay (σ i).1 (σ (i + 1)).1 lbls[i]
  simp only [blk, List.getElem?_eq_getElem hi]
  refine ⟨h0, h1, fun x hx => ?_⟩
  rcases List.mem_append.1 hx with h | h
  · exact h2 x h
  · simp only [List.mem_map] at h
    obtain ⟨y, -, rfl⟩ := h
    exact ⟨plain_acc _ _, fun r hr => by cases hr⟩

theorem raw_zone (b : Blk) (q : Nat) (h : q < b.raw.length) :
    (b.raw[q] ∈ b.pre ∧ q < b.pre.length) ∨ (b.raw[q] = b.rep ∧ q = b.pre.length) ∨
      (b.raw[q] ∈ b.post ∧ b.pre.length < q) := by
  simp only [Blk.raw] at h ⊢
  rcases Nat.lt_trichotomy q b.pre.length with hq | hq | hq
  · left; rw [List.getElem_append_left hq]; exact ⟨List.getElem_mem _, hq⟩
  · right; left; subst hq; rw [List.getElem_append_right (Nat.le_refl _)]; simp
  · right; right
    rw [List.getElem_append_right (by omega)]
    refine ⟨?_, hq⟩
    simp only [List.getElem_cons, show q - b.pre.length ≠ 0 by omega, dite_false]
    exact List.getElem_mem _

/-- The role of a generated event and its position in its step (C28, C47). -/
theorem raw_ok {i : Nat} (hi : i < lbls.length) {q : Nat}
    (hq : q < (blk lay σ lbls att i).raw.length) :
    Plain ((blk lay σ lbls att i).raw[q]).2 ∧
      ∀ r, syncOf ((blk lay σ lbls att i).raw[q]).2 = some r →
        (isCre lbls[i] = true ∧ r = .spawn (σ i).1.C.length ∧
          q = (blk lay σ lbls att i).pre.length) ∨
        (isCre lbls[i] = true ∧ r = .start (σ i).1.C.length ∧
          ((blk lay σ lbls att i).raw[q]).1 = (σ i).1.C.length ∧
          (blk lay σ lbls att i).pre.length < q) ∨
        (∃ c d, lbls[i] = .join c d ∧ r = .join d ∧ q = (blk lay σ lbls att i).pre.length) ∨
        (∃ c, lbls[i] = .terminate c ∧ r = .complete c ∧
          ((blk lay σ lbls att i).raw[q]).1 = c ∧ (blk lay σ lbls att i).pre.length < q) := by
  obtain ⟨h0, h1, h2⟩ := blk_ok (att := att) hi
  rcases raw_zone _ q hq with ⟨hm, -⟩ | ⟨he, hl⟩ | ⟨hm, hl⟩
  · exact ⟨(h0 _ hm).2, fun r hr => by rw [(h0 _ hm).1] at hr; cases hr⟩
  · rw [he]
    refine ⟨h1.1, fun r hr => ?_⟩
    rcases h1.2 r hr with ⟨hc, rfl⟩ | ⟨c, d, hl', rfl⟩
    · exact .inl ⟨hc, rfl, hl⟩
    · exact .inr (.inr (.inl ⟨c, d, hl', rfl, hl⟩))
  · refine ⟨(h2 _ hm).1, fun r hr => ?_⟩
    rcases (h2 _ hm).2 r hr with ⟨hc, rfl, hx⟩ | ⟨c, hl', rfl, hx⟩
    · exact .inr (.inl ⟨hc, rfl, hx, hl⟩)
    · exact .inr (.inr (.inr ⟨c, hl', rfl, hx, hl⟩))

/-- The step and position of a generated event, and its attributes. -/
theorem ev_at (a : Fin (evs lay σ lbls att).length) :
    ∃ i, ∃ (_ : i < lbls.length), ∃ q, ∃ hq : q < (blk lay σ lbls att i).raw.length,
      (evs lay σ lbls att)[a.1]'a.2 =
        ⟨(blk lay σ lbls att i).raw[q].1, ⟨i, q⟩, (blk lay σ lbls att i).raw[q].2⟩ := by
  obtain ⟨i, hi, q, hq, he⟩ := mem_evs (List.getElem_mem a.2)
  exact ⟨i, hi, q, hq, he⟩

end Zones

/-! ## The generated graph -/

section Graph

variable {lay : Nat → Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Range)}

theorem acc?_of {E : Type} (G : Graph E Nat Nat Nat Nat) (e : E) (x : At)
    (h : (G.ev e).attrs = x) : G.acc? e = accOf x := by
  delta Events.Graph.acc?
  rw [h]
  cases x <;> rfl

theorem sync?_of {E : Type} (G : Graph E Nat Nat Nat Nat) (e : E) (x : At)
    (h : (G.ev e).attrs = x) : G.sync? e = syncOf x := by
  delta Events.Graph.sync?
  rw [h]
  cases x <;> rfl

theorem acc?_eq (a : Fin (evs lay σ lbls att).length) :
    (graph lay σ lbls att).toGraph.acc? a = accOf ((evs lay σ lbls att)[a.1]'a.2).attrs :=
  acc?_of _ a _ rfl

theorem sync?_eq (a : Fin (evs lay σ lbls att).length) :
    (graph lay σ lbls att).toGraph.sync? a = syncOf ((evs lay σ lbls att)[a.1]'a.2).attrs :=
  sync?_of _ a _ rfl

/-- Every generated event carries at most a plain access (C27, C30). -/
theorem ev_plain (a : Fin (evs lay σ lbls att).length) :
    Plain ((evs lay σ lbls att)[a.1]'a.2).attrs := by
  obtain ⟨i, hi, q, hq, he⟩ := ev_at a
  rw [he]
  exact (raw_ok hi hq).1

theorem not_atomic (a : Fin (evs lay σ lbls att).length) {u : Nat} {o : MemOrder}
    {k : UKind Nat} : (graph lay σ lbls att).toGraph.acc? a ≠ some (.atomic u o k) := by
  rw [acc?_eq]
  rcases ev_plain a with h | ⟨r, k', h⟩ <;> rw [h] <;> simp

theorem unitOf_none (a : Fin (evs lay σ lbls att).length) :
    (graph lay σ lbls att).toGraph.unitOf a = none := by
  delta Events.Graph.unitOf
  rcases ev_plain a with h | ⟨r, k, h⟩ <;> rw [acc?_eq, h]

theorem rf_false (a b : Fin (evs lay σ lbls att).length) :
    ¬ (graph lay σ lbls att).toGraph.rf a b := fun h => nomatch h

theorem mo_false (a b : Fin (evs lay σ lbls att).length) :
    ¬ (graph lay σ lbls att).toGraph.mo a b := fun h => nomatch h

theorem eco_false (a b : Fin (evs lay σ lbls att).length) :
    ¬ (graph lay σ lbls att).toGraph.ECO a b := by
  have base : ∀ x y, ¬ (graph lay σ lbls att).toGraph.EcoBase x y := fun x y h => by
    rcases h with h | h | ⟨⟨w, h, -⟩, -⟩
    · exact rf_false _ _ h
    · exact mo_false _ _ h
    · exact rf_false _ _ h
  intro h
  change Relation.TransGen _ a b at h
  induction h with
  | single h => exact base _ _ h
  | tail _ h _ => exact base _ _ h

/-- **`sw` goes forward** (C32): under `CreMono` and `JoinAfter`, an `sw` edge of the generated graph
goes from an earlier event to a later one. Its only sources are `spawn(c)` to `start(c)` and
`complete(c)` to `join(c)`: the generated graph has no atomic access. -/
theorem sw_fwd (hc : CreMono σ lbls) (hj : JoinAfter lbls)
    {a b : Fin (evs lay σ lbls att).length} (h : (graph lay σ lbls att).toGraph.SW a b) : a < b := by
  apply idx_lt
  obtain ⟨i, hi, qa, hqa, ea⟩ := ev_at a
  obtain ⟨j, hj', qb, hqb, eb⟩ := ev_at b
  rw [ea, eb]
  rcases h with ⟨u, m, ⟨o, k, hacc, -⟩, -⟩ | ⟨c, hsa, hsb⟩ | ⟨c, hsa, hsb⟩
  · exact absurd hacc (not_atomic a)
  · rw [sync?_eq, ea] at hsa
    rw [sync?_eq, eb] at hsb
    obtain ⟨hci, hca, hqa'⟩ : isCre lbls[i] = true ∧ c = (σ i).1.C.length ∧
        qa = (blk lay σ lbls att i).pre.length := by
      rcases (raw_ok hi hqa).2 _ hsa with ⟨h1, he, h3⟩ | ⟨_, he, _⟩ | ⟨_, _, _, he, _⟩ |
        ⟨_, _, he, _, _⟩
      · exact ⟨h1, SyncRole.spawn.inj he, h3⟩
      all_goals cases he
    obtain ⟨hcj, hcb, hqb'⟩ : isCre lbls[j] = true ∧ c = (σ j).1.C.length ∧
        (blk lay σ lbls att j).pre.length < qb := by
      rcases (raw_ok hj' hqb).2 _ hsb with ⟨_, he, _⟩ | ⟨h1, he, _, h3⟩ | ⟨_, _, _, he, _⟩ |
        ⟨_, _, he, _, _⟩
      · cases he
      · exact ⟨h1, SyncRole.start.inj he, h3⟩
      all_goals cases he
    simp only [OLt]
    rcases Nat.lt_trichotomy i j with hij | rfl | hij
    · exact .inl hij
    · exact .inr ⟨rfl, by omega⟩
    · have := hc j i hj' hi hij hcj hci
      omega
  · rw [sync?_eq, ea] at hsa
    rw [sync?_eq, eb] at hsb
    obtain ⟨d, hd, hcd⟩ : ∃ d, lbls[i] = .terminate d ∧ c = d := by
      rcases (raw_ok hi hqa).2 _ hsa with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨_, _, _, he, _⟩ |
        ⟨d, hd, he, _, _⟩
      all_goals first | exact ⟨d, hd, SyncRole.complete.inj he⟩ | cases he
    obtain ⟨c', d', hd', hcd'⟩ : ∃ c' d', lbls[j] = .join c' d' ∧ c = d' := by
      rcases (raw_ok hj' hqb).2 _ hsb with ⟨_, he, _⟩ | ⟨_, he, _⟩ | ⟨c', d', hd', he, _⟩ |
        ⟨_, _, he, _, _⟩
      all_goals first | exact ⟨c', d', hd', SyncRole.join.inj he⟩ | cases he
    subst hcd hcd'
    exact .inl (hj i j hi hj' c' c hd hd')

theorem posw_lt (hc : CreMono σ lbls) (hj : JoinAfter lbls)
    {a b : Fin (evs lay σ lbls att).length} (h : (graph lay σ lbls att).toGraph.PoSw a b) :
    a < b := by
  rcases h with h | h
  · exact h.2
  · exact sw_fwd hc hj h

/-- **`hb` goes forward** in the generated graph (C33), under `CreMono` and `JoinAfter`. -/
theorem hb_lt (hc : CreMono σ lbls) (hj : JoinAfter lbls)
    {a b : Fin (evs lay σ lbls att).length} (h : (graph lay σ lbls att).toGraph.HB a b) :
    a < b := by
  change Relation.TransGen _ a b at h
  induction h with
  | single h => exact posw_lt hc hj h
  | tail _ h ih => exact Nat.lt_trans ih (posw_lt hc hj h)

/-! ## The conditions of C34 on every generated graph, each separately -/

/-- Conjunct 1 (C34.1) on every generated graph: no atomic unit is accessed and `rf` is empty. -/
theorem gen_rfWF : (graph lay σ lbls att).toGraph.RfWF :=
  ⟨fun w r h => absurd h (rf_false w r),
    fun r u h => absurd h.1 (by rw [unitOf_none]; simp),
    fun w r h => absurd h (rf_false w r)⟩

/-- Conjunct 2 (C34.2) on every generated graph. -/
theorem gen_moTotal : (graph lay σ lbls att).toGraph.MoTotal :=
  ⟨fun a b h => absurd h (mo_false a b),
    fun u => ⟨fun a _ h => mo_false a a h, fun _ _ _ _ _ _ h _ => absurd h (mo_false _ _),
      fun _ _ ha _ _ => absurd ha.1 (by rw [unitOf_none]; simp)⟩⟩

/-- Conjunct 3 (C34.3) on every generated graph. -/
theorem gen_rmwAtomic : (graph lay σ lbls att).toGraph.RmwAtomic :=
  fun w r _ _ h => absurd h (rf_false w r)

/-- Conjunct 4 (C34.4) on every generated graph, under `CreMono` and `JoinAfter`. -/
theorem gen_coherence (hc : CreMono σ lbls) (hj : JoinAfter lbls) :
    (graph lay σ lbls att).toGraph.Coherence := by
  intro a b h hh
  rcases hh with rfl | he
  · exact Nat.lt_irrefl _ (hb_lt hc hj h)
  · exact eco_false _ _ he

/-- Conjunct 5 (C34.5) on every generated graph, under `CreMono` and `JoinAfter`. -/
theorem gen_hbIrrefl (hc : CreMono σ lbls) (hj : JoinAfter lbls) :
    (graph lay σ lbls att).toGraph.HbIrrefl :=
  fun _ h => Nat.lt_irrefl _ (hb_lt hc hj h)

/-- Conjunct 6 (C34.6) on every generated graph, under `CreMono` and `JoinAfter`. -/
theorem gen_noThinAirERN (hc : CreMono σ lbls) (hj : JoinAfter lbls) :
    (graph lay σ lbls att).toGraph.NoThinAirERN := by
  have step : ∀ x y, (graph lay σ lbls att).toGraph.PoSwRf x y → x < y := fun x y h => by
    rcases h with h | h | h
    · exact h.2
    · exact sw_fwd hc hj h
    · exact absurd h (rf_false _ _)
  have key : ∀ x y, Relation.TransGen (graph lay σ lbls att).toGraph.PoSwRf x y → x < y := by
    intro x y h
    induction h with
    | single h => exact step _ _ h
    | tail _ h ih => exact Nat.lt_trans ih (step _ _ h)
  exact fun a h => Nat.lt_irrefl _ (key a a h)

/-- Conjunct 7 (C34.7) on every generated graph: no `seq_cst` atomic access. -/
theorem gen_scConsistent : (graph lay σ lbls att).toGraph.SCConsistent := by
  have nsc : ∀ x, ¬ (graph lay σ lbls att).toGraph.SC x := fun x ⟨u, k, h⟩ => not_atomic x h
  intro a h
  cases h with
  | single h => exact nsc _ h.1
  | tail _ h => exact nsc _ h.1

/-- **`EventConsistent`** (C34) on every generated graph, under `CreMono` and `JoinAfter`. -/
theorem gen_consistent (hc : CreMono σ lbls) (hj : JoinAfter lbls) :
    (graph lay σ lbls att).toGraph.EventConsistent :=
  ⟨gen_rfWF, gen_moTotal, gen_rmwAtomic, gen_coherence hc hj, gen_hbIrrefl hc hj,
    gen_noThinAirERN hc hj, gen_scConsistent⟩

/-- `OrderLegal` (C40; C34, last sentence) on every generated graph: no atomic access. -/
theorem gen_orderLegal : (graph lay σ lbls att).toGraph.OrderLegal :=
  fun e _ _ _ h => absurd h (not_atomic e)

/-- `FiniteCausalPast` (C34) on every generated graph: it is finite. -/
theorem gen_finitePast : (graph lay σ lbls att).toGraph.FiniteCausalPast :=
  (graph lay σ lbls att).toGraph.finiteCausalPast_of_finite
    ⟨List.finRange _, List.mem_finRange⟩

end Graph

/-! ## The trace facts on every encapsulated run -/

section Facts

variable {pm : ProviderMeta} {ks : KShared} {L : MutexLayout} {σ : Nat → SC × SyncReg × ArenaReg}
  {lbls : List Label}

/-- A creating step adds one context (C4, C5). -/
theorem lstep_create {lbl : Label} {st st' : SC × SyncReg × ArenaReg} (h : LStep ks L lbl st st')
    (hc : isCre lbl = true) : st'.1.C.length = st.1.C.length + 1 := by
  cases h with
  | spawn hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    rw [spawn_C, List.length_append]
    rfl
  | @spawnVal s s' reg ar c ps ls vs hs =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 hs
    simp only [spawnValEff, yieldEff]
    rw [transfersEff_C, show (spawnCreate s c ls).C = (spawnEff s c ps ls).C from rfl, spawn_C,
      List.length_append]
    rfl
  | _ => simp [isCre] at hc

/-- After `terminate(c)`, `c` is `done` (C7). -/
theorem lstep_terminate_done {c : Nat} {st st' : SC × SyncReg × ArenaReg}
    (h : LStep ks L (.terminate c) st st') : lifeOf st'.1 c = some .done := by
  have hl : st.1.Live c := lstep_live h
  have hd : c < st.1.C.length := Decidable.byContradiction fun hn => not_live_of_ge (by omega) hl
  cases h with
  | terminate ht =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 ht
    simp only [lifeOf, termEffC_C_get]
    rw [List.getElem?_eq_getElem hd]
    simp only [Option.map_some, ite_true]
    split <;> rfl

/-- `CreMono` on every encapsulated run (C4, C5). -/
theorem creMono_of_run (hr : EncapRun pm ks L σ lbls) : CreMono σ lbls := by
  intro i j hi hj hij hci _
  have h1 := lstep_create (hr i hi).2 hci
  have h2 := encapRun_C_mono hr (show i + 1 ≤ j by omega) (by omega)
  omega

/-- `JoinAfter` on every encapsulated run (C7, C8). -/
theorem joinAfter_of_run (hr : EncapRun pm ks L σ lbls) : JoinAfter lbls := by
  intro t q ht hq c d hlt hlq
  refine Decidable.byContradiction fun hn => ?_
  have hqt : q < t := by
    rcases Nat.lt_or_ge q t with h | h
    · exact h
    · exfalso
      have : q = t := by omega
      subst this
      rw [hlt] at hlq
      cases hlq
  have hdone : lifeOf (σ q).1 d = some .done := by
    have hs := (hr q hq).2
    rw [hlq] at hs
    have hj := lstep_join hs
    generalize (σ (q + 1)).1 = s' at hj
    cases hj with
    | ok _ hd =>
      unfold lifeOf
      revert hd
      cases (σ q).1.C[d]? with
      | none => exact False.elim
      | some x => intro hd; simp only [Option.map_some, OptP] at hd ⊢; rw [hd]
  have h2 := encapRun_done_stays hr hdone t (by omega) (by omega)
  have hl := lstep_live (hr t ht).2
  rw [hlt] at hl
  exact not_live_of_done h2 hl

/-- `After` on every encapsulated run (C4, C5). -/
theorem after_of_run (hr : EncapRun pm ks L σ lbls) : After σ lbls := by
  intro s j hs hj _ hjc
  refine Decidable.byContradiction fun hn => ?_
  have hle : (σ j).1.C.length ≤ (σ s).1.C.length := encapRun_C_mono hr (by omega) (by omega)
  have hl := lstep_live (hr j hj).2
  rw [hjc] at hl
  exact not_live_of_ge hle hl

/-- `TermLast` on every encapsulated run (C7). -/
theorem termLast_of_run (hr : EncapRun pm ks L σ lbls) : TermLast lbls := by
  intro t j ht hj c hlt hjc
  refine Decidable.byContradiction fun hn => ?_
  have h1 : lifeOf (σ (t + 1)).1 c = some .done := by
    have hs := (hr t ht).2
    rw [hlt] at hs
    exact lstep_terminate_done hs
  have h2 := encapRun_done_stays hr h1 j (by omega) (by omega)
  have hl := lstep_live (hr j hj).2
  rw [hjc] at hl
  exact not_live_of_done h2 hl

/-- **The conditions of C34 on the graph of every encapsulated run** (C34; C51.1): the seven
conjuncts of `EventConsistent`, `OrderLegal` and `FiniteCausalPast`, for every layout and every
list of failed attempts. -/
theorem run_consistent (hr : EncapRun pm ks L σ lbls) (lay : Nat → Range)
    (att : Nat → List (Nat × Range)) :
    (graph lay σ lbls att).toGraph.EventConsistent ∧ (graph lay σ lbls att).toGraph.OrderLegal ∧
      (graph lay σ lbls att).toGraph.FiniteCausalPast :=
  ⟨gen_consistent (creMono_of_run hr) (joinAfter_of_run hr), gen_orderLegal, gen_finitePast⟩

end Facts

/-! ## The projection to one representative event per step -/

/-- The events after the representative carry at most one role (C28). -/
def PostShape (post : List (Nat × At)) : Prop :=
  (∀ x ∈ post, syncOf x.2 = none) ∨
    ∃ A y B, post = A ++ y :: B ∧ (∀ x ∈ A, syncOf x.2 = none) ∧ ∀ x ∈ B, syncOf x.2 = none

theorem real_shape (lay : Nat → Range) (s s' : SC) (l : Label) :
    PostShape (real lay s s' l).post := by
  have ab : ∀ {c : Nat} {as rest : List At}, (∀ a ∈ as, syncOf a = none ∧ Plain a) →
      (∀ a ∈ rest, syncOf a = none ∧ Plain a) → PostShape (accBlk c as rest).post :=
    fun h1 h2 => .inl fun x hx => ((accBlk_ok h1 h2).2.2.2 x hx).1
  have none_ok : ∀ a ∈ ([] : List At), syncOf a = none ∧ Plain a := by simp
  have mk_ok : ∀ a ∈ [mk], syncOf a = none ∧ Plain a := fun a ha => by
    simp only [List.mem_singleton] at ha; subst ha; exact ⟨rfl, plain_mk⟩
  cases l with
  | kernel c op =>
    cases op with
    | read a ls => exact ab (accs_ok lay _ _) none_ok
    | write a ls => exact ab (accs_ok lay _ _) none_ok
    | transfer src dst =>
      exact ab (fun a ha => by
        rcases List.mem_append.1 ha with h | h
        · exact accs_ok lay _ _ a h
        · exact accs_ok lay _ _ a h) mk_ok
    | store a p => exact ab (accs_ok lay _ _) mk_ok
    | enter ps ls => exact .inl fun x hx => (mapc_ok (begins_ok s s') x hx).1
    | alloc pr ow ls => exact .inl fun x hx => (mapc_ok (begins_ok s s') x hx).1
    | exit => exact .inl fun x hx => (mapc_ok (ends_ok s s') x hx).1
    | free p a => exact .inl fun x hx => (mapc_ok (ends_ok s s') x hx).1
    | _ => exact .inl (by simp [real])
  | spawn c ps ls => exact .inr ⟨[], _, [], rfl, by simp, by simp⟩
  | spawnVal c ps ls vs => exact .inr ⟨[], _, [], rfl, by simp, by simp⟩
  | terminate c =>
    refine .inr ⟨(ends s s').map (c, ·), (c, sy (.complete c)), [], ?_,
      fun x hx => (mapc_ok (ends_ok s s') x hx).1, by simp⟩
    simp [real]
  | join c d => exact .inl (by simp [real])
  | _ => exact .inl (by simp [real])

/-- A position of `A ++ y :: B` whose element carries a role, when `A` and `B` carry none, is the
position of `y`. -/
theorem role_pos {A B : List (Nat × At)} {y : Nat × At} (hA : ∀ x ∈ A, syncOf x.2 = none)
    (hB : ∀ x ∈ B, syncOf x.2 = none) {q : Nat} (hq : q < (A ++ y :: B).length)
    (h : syncOf (A ++ y :: B)[q].2 ≠ none) : q = A.length := by
  rcases raw_zone ⟨A, y, B⟩ q hq with ⟨hm, -⟩ | ⟨-, e⟩ | ⟨hm, -⟩
  · exact absurd (hA _ hm) h
  · exact e
  · exact absurd (hB _ hm) h

section Proj

variable {lay : Nat → Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Range)}

theorem blk_shape (i : Nat) (hi : i < lbls.length) :
    PostShape (blk lay σ lbls att i).post := by
  have hatt : ∀ x ∈ (att i).map (fun x => (x.1, acc x.2 .read)), syncOf x.2 = none := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨y, -, rfl⟩ := hx
    rfl
  simp only [blk, List.getElem?_eq_getElem hi]
  rcases real_shape lay (σ i).1 (σ (i + 1)).1 lbls[i] with h | ⟨A, y, B, e, hA, hB⟩
  · refine .inl fun x hx => ?_
    rcases List.mem_append.1 hx with h' | h'
    · exact h x h'
    · exact hatt x h'
  · refine .inr ⟨A, y, B ++ (att i).map (fun x => (x.1, acc x.2 .read)), by rw [e]; simp, hA,
      fun x hx => ?_⟩
    rcases List.mem_append.1 hx with h' | h'
    · exact hB x h'
    · exact hatt x h'

theorem raw_rep (b : Blk) (h : b.pre.length < b.raw.length) : b.raw[b.pre.length] = b.rep := by
  simp only [Blk.raw]
  rw [List.getElem_append_right (Nat.le_refl _)]
  simp

theorem raw_post (b : Blk) (q : Nat) (hq : q < b.raw.length) (hp : b.pre.length < q) :
    ∃ h : q - b.pre.length - 1 < b.post.length, b.raw[q] = b.post[q - b.pre.length - 1] := by
  have hl : b.raw.length = b.pre.length + 1 + b.post.length := by simp [Blk.raw]; omega
  refine ⟨by omega, ?_⟩
  simp only [Blk.raw]
  rw [List.getElem_append_right (by omega)]
  simp only [List.getElem_cons, show q - b.pre.length ≠ 0 by omega, dite_false]

/-- Two positions after the representative of one generated step that carry a role are equal
(C28: one `start(c)`, one `complete(c)`). -/
theorem post_role_unique {i : Nat} (hi : i < lbls.length) {q1 q2 : Nat}
    (h1 : q1 < (blk lay σ lbls att i).raw.length) (h2 : q2 < (blk lay σ lbls att i).raw.length)
    (p1 : (blk lay σ lbls att i).pre.length < q1) (p2 : (blk lay σ lbls att i).pre.length < q2)
    (r1 : syncOf ((blk lay σ lbls att i).raw[q1]).2 ≠ none)
    (r2 : syncOf ((blk lay σ lbls att i).raw[q2]).2 ≠ none) : q1 = q2 := by
  obtain ⟨k1, e1⟩ := raw_post _ q1 h1 p1
  obtain ⟨k2, e2⟩ := raw_post _ q2 h2 p2
  rw [e1] at r1
  rw [e2] at r2
  rcases blk_shape (att := att) i hi with h | ⟨A, y, B, e, hA, hB⟩
  · exact absurd (h _ (List.getElem_mem _)) r1
  · have u : ∀ k (hk : k < (blk lay σ lbls att i).post.length),
        syncOf ((blk lay σ lbls att i).post[k]).2 ≠ none → k = A.length := by
      intro k hk hr
      have hk' : k < (A ++ y :: B).length := by rw [← e]; exact hk
      rw [List.getElem_of_eq e hk] at hr
      exact role_pos hA hB hk' hr
    have := u _ k1 r1
    have := u _ k2 r2
    omega

end Proj

theorem accBlk_rep_ctx (c : Nat) (as rest : List At) : (accBlk c as rest).rep.1 = c := by
  cases as <;> rfl

/-- The representative of a step is an event of its requester (C26, C27: K1). -/
theorem real_rep_ctx (lay : Nat → Range) (s s' : SC) (l : Label) :
    (real lay s s' l).rep.1 = l.requester := by
  cases l with
  | kernel c op => cases op <;> first | exact accBlk_rep_ctx _ _ _ | rfl
  | _ => rfl

theorem real_rep_spawn (lay : Nat → Range) (s s' : SC) {l : Label} (h : isCre l = true) :
    (real lay s s' l).rep.2 = sy (.spawn s.C.length) := by
  cases l with
  | spawn => rfl
  | spawnVal => rfl
  | _ => simp [isCre] at h

theorem isCre_of_creates {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {s c : Nat}
    (h : Creates σ lbls s c) :
    ∃ hs : s < lbls.length, isCre lbls[s] = true ∧ c = (σ s).1.C.length := by
  obtain ⟨hs, hk, hc⟩ := h
  refine ⟨hs, ?_, hc⟩
  rcases hk with ⟨c', ps, ls, e⟩ | ⟨c', ps, ls, vs, e⟩ <;> rw [e] <;> rfl

theorem creates_of {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label} {s : Nat}
    (hs : s < lbls.length) (h : isCre lbls[s] = true) : Creates σ lbls s (σ s).1.C.length := by
  refine ⟨hs, ?_, rfl⟩
  generalize lbls[s] = l at h
  cases l with
  | spawn c ps ls => exact .inl ⟨c, ps, ls, rfl⟩
  | spawnVal c ps ls vs => exact .inr ⟨c, ps, ls, vs, rfl⟩
  | _ => simp [isCre] at h

section Proj2

variable (lay : Nat → Range) (σ : Nat → SC × SyncReg × ArenaReg) (lbls : List Label)
  (att : Nat → List (Nat × Range))

/-- **The projection** to one representative event per step (C26, C28; `StepEvents`): the
representative of each step, the marker `start(c)` and the marker `complete(c)`. The other events of
a step (accesses after the first, validity events, loss markers that are not representatives,
attempts) are not images of the projection. -/
def proj : StepEvents (Fin (evs lay σ lbls att).length) where
  ev i := (List.finRange _).find? fun a =>
    decide (((evs lay σ lbls att)[a.1]'a.2).origin = ⟨i, (blk lay σ lbls att i).pre.length⟩)
  start c := (List.finRange _).find? fun a =>
    decide (syncOf ((evs lay σ lbls att)[a.1]'a.2).attrs = some (.start c))
  complete c := (List.finRange _).find? fun a =>
    decide (syncOf ((evs lay σ lbls att)[a.1]'a.2).attrs = some (.complete c))

end Proj2

theorem find_of {n : Nat} {p : Fin n → Bool} {a : Fin n} (ha : p a = true)
    (hu : ∀ b, p b = true → b = a) : (List.finRange n).find? p = some a := by
  cases h : (List.finRange n).find? p with
  | none => exact absurd ha (List.find?_eq_none.1 h a (List.mem_finRange a))
  | some b => rw [hu b (List.find?_some h)]

section Proj3

variable {lay : Nat → Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Range)}

theorem blk_rep {i : Nat} (hi : i < lbls.length) :
    (blk lay σ lbls att i).rep = (real lay (σ i).1 (σ (i + 1)).1 lbls[i]).rep := by
  simp only [blk, List.getElem?_eq_getElem hi]

theorem proj_ev (i : Nat) : (proj lay σ lbls att).ev i =
    (List.finRange (evs lay σ lbls att).length).find? (fun a =>
      decide (((evs lay σ lbls att)[a.1]'a.2).origin = ⟨i, (blk lay σ lbls att i).pre.length⟩)) :=
  rfl

theorem proj_start (c : Nat) : (proj lay σ lbls att).start c =
    (List.finRange (evs lay σ lbls att).length).find? (fun a =>
      decide (syncOf ((evs lay σ lbls att)[a.1]'a.2).attrs = some (.start c))) := rfl

theorem proj_complete (c : Nat) : (proj lay σ lbls att).complete c =
    (List.finRange (evs lay σ lbls att).length).find? (fun a =>
      decide (syncOf ((evs lay σ lbls att)[a.1]'a.2).attrs = some (.complete c))) := rfl

theorem ev_origin {i : Nat} {e : Fin (evs lay σ lbls att).length}
    (h : (proj lay σ lbls att).ev i = some e) :
    ((evs lay σ lbls att)[e.1]'e.2).origin = ⟨i, (blk lay σ lbls att i).pre.length⟩ := by
  rw [proj_ev] at h
  have h' := List.find?_some h
  exact of_decide_eq_true h'

theorem start_sync {c : Nat} {x : Fin (evs lay σ lbls att).length}
    (h : (proj lay σ lbls att).start c = some x) :
    syncOf ((evs lay σ lbls att)[x.1]'x.2).attrs = some (.start c) := by
  rw [proj_start] at h
  have h' := List.find?_some h
  exact of_decide_eq_true h'

theorem complete_sync {c : Nat} {x : Fin (evs lay σ lbls att).length}
    (h : (proj lay σ lbls att).complete c = some x) :
    syncOf ((evs lay σ lbls att)[x.1]'x.2).attrs = some (.complete c) := by
  rw [proj_complete] at h
  have h' := List.find?_some h
  exact of_decide_eq_true h'

theorem ev_rep {i : Nat} {e : Fin (evs lay σ lbls att).length}
    (h : (proj lay σ lbls att).ev i = some e) :
    ∃ (_ : i < lbls.length), (evs lay σ lbls att)[e.1]'e.2 =
      ⟨(blk lay σ lbls att i).rep.1, ⟨i, (blk lay σ lbls att i).pre.length⟩,
        (blk lay σ lbls att i).rep.2⟩ := by
  have ho := ev_origin h
  obtain ⟨j, hj, q, hq, he⟩ := ev_at e
  rw [he] at ho
  simp only [Origin.mk.injEq] at ho
  obtain ⟨rfl, rfl⟩ := ho
  refine ⟨hj, ?_⟩
  rw [he, raw_rep]

theorem ev_of {i : Nat} {e : Fin (evs lay σ lbls att).length}
    (h : ((evs lay σ lbls att)[e.1]'e.2).origin = ⟨i, (blk lay σ lbls att i).pre.length⟩) :
    (proj lay σ lbls att).ev i = some e :=
  (proj_ev ..).trans (find_of (decide_eq_true h) fun _ hb =>
    origin_inj ((of_decide_eq_true hb).trans h.symm))

theorem ev_ctx {i : Nat} (hi : i < lbls.length) {e : Fin (evs lay σ lbls att).length}
    (h : (proj lay σ lbls att).ev i = some e) :
    ((evs lay σ lbls att)[e.1]'e.2).ctx = lbls[i].requester := by
  obtain ⟨_, he⟩ := ev_rep h
  rw [he]
  show (blk lay σ lbls att i).rep.1 = _
  rw [blk_rep hi, real_rep_ctx]

theorem role_spawn {e : Fin (evs lay σ lbls att).length} {c : Nat}
    (h : syncOf ((evs lay σ lbls att)[e.1]'e.2).attrs = some (.spawn c)) :
    ∃ s, ∃ hs : s < lbls.length, isCre lbls[s] = true ∧ c = (σ s).1.C.length ∧
      ((evs lay σ lbls att)[e.1]'e.2).origin = ⟨s, (blk lay σ lbls att s).pre.length⟩ := by
  obtain ⟨s, hs, q, hq, he⟩ := ev_at e
  rw [he] at h ⊢
  rcases (raw_ok hs hq).2 _ h with ⟨h1, he', h3⟩ | ⟨_, he', _⟩ | ⟨_, _, _, he', _⟩ |
    ⟨_, _, he', _, _⟩
  · exact ⟨s, hs, h1, SyncRole.spawn.inj he', congrArg (Origin.mk s) h3⟩
  all_goals cases he'

theorem role_start {e : Fin (evs lay σ lbls att).length} {c : Nat}
    (h : syncOf ((evs lay σ lbls att)[e.1]'e.2).attrs = some (.start c)) :
    ∃ s, ∃ hs : s < lbls.length, ∃ q, ∃ hq : q < (blk lay σ lbls att s).raw.length,
      isCre lbls[s] = true ∧ c = (σ s).1.C.length ∧ ((evs lay σ lbls att)[e.1]'e.2).ctx = c ∧
      ((evs lay σ lbls att)[e.1]'e.2).origin = ⟨s, q⟩ ∧ (blk lay σ lbls att s).pre.length < q ∧
      syncOf ((blk lay σ lbls att s).raw[q]).2 ≠ none := by
  obtain ⟨s, hs, q, hq, he⟩ := ev_at e
  rw [he] at h ⊢
  rcases (raw_ok hs hq).2 _ h with ⟨_, he', _⟩ | ⟨h1, he', hx, hp⟩ | ⟨_, _, _, he', _⟩ |
    ⟨_, _, he', _, _⟩
  · cases he'
  · have hc := SyncRole.start.inj he'
    refine ⟨s, hs, q, hq, h1, hc, by rw [hc]; exact hx, rfl, hp, ?_⟩
    simp only at h
    rw [h]
    simp
  all_goals cases he'

theorem role_complete {e : Fin (evs lay σ lbls att).length} {c : Nat}
    (h : syncOf ((evs lay σ lbls att)[e.1]'e.2).attrs = some (.complete c)) :
    ∃ t, ∃ ht : t < lbls.length, ∃ q, ∃ hq : q < (blk lay σ lbls att t).raw.length,
      lbls[t] = .terminate c ∧ ((evs lay σ lbls att)[e.1]'e.2).ctx = c ∧
      ((evs lay σ lbls att)[e.1]'e.2).origin = ⟨t, q⟩ ∧ (blk lay σ lbls att t).pre.length < q ∧
      syncOf ((blk lay σ lbls att t).raw[q]).2 ≠ none := by
  obtain ⟨t, ht, q, hq, he⟩ := ev_at e
  rw [he] at h ⊢
  rcases (raw_ok ht hq).2 _ h with ⟨_, he', _⟩ | ⟨_, he', _⟩ | ⟨_, _, _, he', _⟩ |
    ⟨d, hd, he', hx, hp⟩
  · cases he'
  · cases he'
  · cases he'
  · have hc := SyncRole.complete.inj he'
    subst hc
    refine ⟨t, ht, q, hq, hd, hx, rfl, hp, ?_⟩
    simp only at h
    rw [h]
    simp

theorem role_join {e : Fin (evs lay σ lbls att).length} {d : Nat}
    (h : syncOf ((evs lay σ lbls att)[e.1]'e.2).attrs = some (.join d)) :
    ∃ q, ∃ hq : q < lbls.length, (∃ c, lbls[q] = .join c d) ∧
      ((evs lay σ lbls att)[e.1]'e.2).origin = ⟨q, (blk lay σ lbls att q).pre.length⟩ := by
  obtain ⟨q, hq, k, hk, he⟩ := ev_at e
  rw [he] at h ⊢
  rcases (raw_ok hq hk).2 _ h with ⟨_, he', _⟩ | ⟨_, he', _⟩ | ⟨c, d', hl, he', hp⟩ |
    ⟨_, _, he', _, _⟩
  · cases he'
  · cases he'
  · have hc := SyncRole.join.inj he'
    subst hc
    exact ⟨q, hq, ⟨c, hl⟩, congrArg (Origin.mk q) hp⟩
  · cases he'

/-- **The generated graph corresponds to the execution** (C26–C28, C32, C47; K1–K4 of
`Corresponds`), under the trace facts; all four hold on every `EncapRun`. -/
theorem gen_corresponds (hc : CreMono σ lbls) (ha : After σ lbls) (ht : TermLast lbls) :
    Corresponds (graph lay σ lbls att).toGraph σ lbls (proj lay σ lbls att) := by
  have po_of : ∀ {a b : Fin (evs lay σ lbls att).length},
      ((evs lay σ lbls att)[a.1]'a.2).ctx = ((evs lay σ lbls att)[b.1]'b.2).ctx →
      OLt ((evs lay σ lbls att)[a.1]'a.2).origin ((evs lay σ lbls att)[b.1]'b.2).origin →
      (graph lay σ lbls att).toGraph.po a b := fun hcx ho => ⟨hcx, idx_lt ho⟩
  refine
    { ctx := fun i hi e h => ev_ctx hi h
      inj := fun i j e h1 h2 => by
        have o := (ev_origin h1).symm.trans (ev_origin h2)
        exact (Origin.mk.inj o).1
      po := fun i j hi hj' a b hij hreq h1 h2 => po_of (by rw [ev_ctx hi h1, ev_ctx hj' h2, hreq])
        (by rw [ev_origin h1, ev_origin h2]; exact .inl hij)
      spawnRole := fun s c hcr e h => by
        obtain ⟨hs, hcs, hcc⟩ := isCre_of_creates hcr
        obtain ⟨_, he⟩ := ev_rep h
        rw [sync?_eq, he]
        show syncOf (blk lay σ lbls att s).rep.2 = _
        rw [blk_rep hs, real_rep_spawn lay _ _ hcs, hcc]
        rfl
      start := fun c x hx => by
        have hsx := start_sync hx
        obtain ⟨s, hs, q, hq, hcs, hcc, hctx, ho, hp, -⟩ := role_start hsx
        refine ⟨hctx, by rw [sync?_eq]; exact hsx, fun j hj' d hjc hd => po_of ?_ ?_⟩
        · rw [hctx, ev_ctx hj' hd, hjc]
        · rw [ho, ev_origin hd]
          exact .inl (ha s j hs hj' hcs (by rw [hjc, hcc]))
      complete := fun c x hx => by
        have hsx := complete_sync hx
        obtain ⟨t, ht', q, hq, hlt, hctx, ho, hp, -⟩ := role_complete hsx
        refine ⟨hctx, by rw [sync?_eq]; exact hsx, fun j hj' d hjc hd => po_of ?_ ?_⟩
        · rw [hctx, ev_ctx hj' hd, hjc]
        · rw [ho, ev_origin hd]
          rcases Nat.lt_or_eq_of_le (ht t j ht' hj' c hlt hjc) with h | rfl
          · exact .inl h
          · exact .inr ⟨rfl, hp⟩
      joinRole := fun q hq c d e hl h => by
        obtain ⟨_, he⟩ := ev_rep h
        rw [sync?_eq, he]
        show syncOf (blk lay σ lbls att q).rep.2 = _
        rw [blk_rep hq, hl]
        rfl
      spawnFrom := fun e c h => by
        rw [sync?_eq] at h
        obtain ⟨s, hs, hcs, hcc, ho⟩ := role_spawn h
        exact ⟨s, hcc ▸ creates_of hs hcs, ev_of ho⟩
      startFrom := fun e c h => by
        rw [sync?_eq] at h
        obtain ⟨s, hs, q, hq, hcs, hcc, -, ho, hp, hr⟩ := role_start h
        refine ⟨(proj_start ..).trans (find_of (decide_eq_true h) fun b hb => ?_), s,
          hcc ▸ creates_of hs hcs⟩
        obtain ⟨s', hs', q', hq', hcs', hcc', -, ho', hp', hr'⟩ := role_start (of_decide_eq_true hb)
        have hss : s' = s := by
          rcases Nat.lt_trichotomy s' s with h' | h' | h'
          · have := hc s' s hs' hs h' hcs' hcs; omega
          · exact h'
          · have := hc s s' hs hs' h' hcs hcs'; omega
        subst hss
        have hqq := post_role_unique hs hq' hq hp' hp hr' hr
        subst hqq
        exact origin_inj (ho'.trans ho.symm)
      completeFrom := fun e c h => by
        rw [sync?_eq] at h
        obtain ⟨t, ht', q, hq, hlt, -, ho, hp, hr⟩ := role_complete h
        refine ⟨(proj_complete ..).trans (find_of (decide_eq_true h) fun b hb => ?_), t, ht', hlt⟩
        obtain ⟨t', ht'', q', hq', hlt', -, ho', hp', hr'⟩ := role_complete (of_decide_eq_true hb)
        have htt : t' = t := by
          have h1 := ht t t' ht' ht'' c hlt (by rw [hlt']; rfl)
          have h2 := ht t' t ht'' ht' c hlt' (by rw [hlt]; rfl)
          omega
        subst htt
        have hqq := post_role_unique ht' hq' hq hp' hp hr' hr
        subst hqq
        exact origin_inj (ho'.trans ho.symm)
      joinFrom := fun e d h => by
        rw [sync?_eq] at h
        obtain ⟨q, hq, ⟨c, hl⟩, ho⟩ := role_join h
        exact ⟨q, hq, c, hl, ev_of ho⟩ }

/-- **Correspondence on every encapsulated run** (C26–C28, C32, C47; C51.1): the generated graph and
its projection satisfy K1–K4, for every layout and every list of failed attempts. -/
theorem run_corresponds {pm : ProviderMeta} {ks : KShared} {L : MutexLayout}
    (hr : EncapRun pm ks L σ lbls) :
    Corresponds (graph lay σ lbls att).toGraph σ lbls (proj lay σ lbls att) :=
  gen_corresponds (creMono_of_run hr) (after_of_run hr) (termLast_of_run hr)

end Proj3

/-! ## Internal order of a creating step, erasure, representative domain -/

section Order2

variable {lay : Nat → Range} {σ : Nat → SC × SyncReg × ArenaReg} {lbls : List Label}
  {att : Nat → List (Nat × Range)}

/-- Each position of each step of the trace is a generated event. -/
theorem mem_evs_at {i q : Nat} (hi : i < lbls.length) (hq : q < (blk lay σ lbls att i).raw.length) :
    ∃ a : Fin (evs lay σ lbls att).length, (evs lay σ lbls att)[a.1]'a.2 =
      ⟨(blk lay σ lbls att i).raw[q].1, ⟨i, q⟩, (blk lay σ lbls att i).raw[q].2⟩ := by
  have hm : (⟨(blk lay σ lbls att i).raw[q].1, ⟨i, q⟩, (blk lay σ lbls att i).raw[q].2⟩ : Ev) ∈
      evs lay σ lbls att := by
    simp only [evs, List.mem_flatMap, List.mem_range]
    exact ⟨i, hi, by simpa using getElem_mem_num (i := i) (p := 0) q hq⟩
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hm
  exact ⟨⟨k, hk⟩, e⟩

/-- **Every step has a representative** (the presence part of Q4, C26). -/
theorem proj_total {i : Nat} (hi : i < lbls.length) : ∃ e, (proj lay σ lbls att).ev i = some e := by
  have hq : (blk lay σ lbls att i).pre.length < (blk lay σ lbls att i).raw.length := by
    simp [Blk.raw]
  obtain ⟨a, ha⟩ := mem_evs_at (att := att) hi hq
  exact ⟨a, ev_of (by rw [ha])⟩

/-- The events before the representative belong to the requester (C28: the loss marker and the
construction accesses of a creation are events of the creator). -/
theorem real_pre_ctx (lay : Nat → Range) (s s' : SC) (l : Label) :
    ∀ x ∈ (real lay s s' l).pre, x.1 = l.requester := by
  have ab : ∀ {c : Nat} {as rest : List At}, ∀ x ∈ (accBlk c as rest).pre, x.1 = l.requester :=
    fun {c as rest} x hx => by cases as <;> simp [accBlk] at hx
  cases l with
  | kernel c op =>
    cases op <;> first | exact ab | (intro x hx; simp [real] at hx)
  | spawn c ps ls =>
    intro x hx
    simp only [real, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  | spawnVal c ps ls vs =>
    intro x hx
    simp only [real, List.mem_map] at hx
    obtain ⟨_, _, rfl⟩ := hx
    rfl
  | _ => intro x hx; simp [real] at hx

theorem real_cre_post (lay : Nat → Range) (s s' : SC) {l : Label} (h : isCre l = true) :
    (real lay s s' l).post = [(s.C.length, sy (.start s.C.length))] := by
  cases l with
  | spawn => rfl
  | spawnVal => rfl
  | _ => simp [isCre] at h

/-- **Publication after the loss and the constructions** (C28, C47, C5; C32.2): every event of a
creating step that precedes its `spawn` event (begin-validity events, construction reads and writes
of the transfers, yield loss marker) is `hb`-before the event of every step of the created context:
`po` to `spawn(c)`, `sw` to `start(c)`, `po` to the step. Under the trace facts. -/
theorem pre_hb_child (hc : CreMono σ lbls) (ha : After σ lbls) (ht : TermLast lbls)
    {s : Nat} (hs : s < lbls.length) (hcs : isCre lbls[s] = true)
    {a : Fin (evs lay σ lbls att).length} {q : Nat}
    (hq : ((evs lay σ lbls att)[a.1]'a.2).origin = ⟨s, q⟩)
    (hqp : q < (blk lay σ lbls att s).pre.length)
    {j : Nat} (hj : j < lbls.length) (hjc : lbls[j].requester = (σ s).1.C.length)
    {d : Fin (evs lay σ lbls att).length} (hd : (proj lay σ lbls att).ev j = some d) :
    (graph lay σ lbls att).toGraph.HB a d := by
  have hK := gen_corresponds (att := att) (lay := lay) hc ha ht
  -- the `spawn` event
  have hrl : (blk lay σ lbls att s).pre.length < (blk lay σ lbls att s).raw.length := by
    simp [Blk.raw]
  obtain ⟨sp, hsp⟩ := mem_evs_at (att := att) hs hrl
  have hsps : (proj lay σ lbls att).ev s = some sp := ev_of (by rw [hsp])
  have hsw1 := hK.spawnRole s _ (creates_of hs hcs) sp hsps
  -- the `start` event
  have hpost : (blk lay σ lbls att s).post =
      ((σ s).1.C.length, sy (.start (σ s).1.C.length)) ::
        (att s).map (fun x => (x.1, acc x.2 .read)) := by
    simp only [blk, List.getElem?_eq_getElem hs, real_cre_post lay _ _ hcs, List.singleton_append]
  have hrl2 : (blk lay σ lbls att s).pre.length + 1 < (blk lay σ lbls att s).raw.length := by
    simp [Blk.raw, hpost]
  obtain ⟨st, hst⟩ := mem_evs_at (att := att) hs hrl2
  have hsts : syncOf ((evs lay σ lbls att)[st.1]'st.2).attrs = some (.start (σ s).1.C.length) := by
    rw [hst]
    obtain ⟨_, e⟩ := raw_post _ _ hrl2 (by omega)
    simp only [e, Nat.add_sub_cancel_left, Nat.sub_self, List.getElem_of_eq hpost]
    rfl
  have hstart := hK.startFrom st _ (by rw [sync?_eq]; exact hsts)
  have hpo2 := (hK.start _ st hstart.1).2.2 j hj d hjc hd
  -- `po` from the event to `spawn(c)`
  obtain ⟨s', hs', q', hq', ea⟩ := ev_at a
  have ho : s' = s ∧ q' = q := by
    have := ea ▸ hq
    simp only [Origin.mk.injEq] at this
    exact this
  obtain ⟨rfl, rfl⟩ := ho
  have hpo1 : (graph lay σ lbls att).toGraph.po a sp := by
    refine ⟨?_, idx_lt ?_⟩
    · show ((evs lay σ lbls att)[a.1]'a.2).ctx = ((evs lay σ lbls att)[sp.1]'sp.2).ctx
      rw [ea, hsp]
      show (blk lay σ lbls att s').raw[q'].1 =
        ((blk lay σ lbls att s').raw[(blk lay σ lbls att s').pre.length]'hrl).1
      rw [raw_rep]
      rcases raw_zone _ q' hq' with ⟨hm, -⟩ | ⟨-, e⟩ | ⟨-, e⟩
      · have hm' : (blk lay σ lbls att s').raw[q'] ∈ (real lay (σ s').1 (σ (s' + 1)).1 lbls[s']).pre := by
          simpa only [blk, List.getElem?_eq_getElem hs] using hm
        rw [real_pre_ctx lay _ _ _ _ hm', blk_rep hs, real_rep_ctx]
      · omega
      · omega
    · rw [ea, hsp]
      exact .inr ⟨rfl, hqp⟩
  exact Relation.TransGen.trans (.single (.inl hpo1))
    (Relation.TransGen.trans (.single (.inr (.inr (.inl ⟨_, hsw1, by rw [sync?_eq]; exact hsts⟩))))
      (.single (.inl hpo2)))

/-- **Representatives cover the accesses exactly when every access is a representative** (the domain
of Q1 with no initial event, C26, C29): an access event is the representative of a step iff it
stands at the position of the representative of its step. -/
theorem acc_rep_iff (a : Fin (evs lay σ lbls att).length) :
    (∃ i, (proj lay σ lbls att).ev i = some a) ↔
      ((evs lay σ lbls att)[a.1]'a.2).origin.pos =
        (blk lay σ lbls att ((evs lay σ lbls att)[a.1]'a.2).origin.step).pre.length := by
  constructor
  · rintro ⟨i, h⟩
    rw [ev_origin h]
  · intro h
    exact ⟨_, ev_of (by rw [← h])⟩

/-- **Erasure of the pure markers** (C34, erasure paragraph): the erased generated graph satisfies
`EventConsistent` and `FiniteCausalPast`, and `hb` between non-pure events is unchanged. The loss
markers are pure and disappear: `hb(r, e2)` of C46 is stated on the graph before erasure. -/
theorem gen_erase (hc : CreMono σ lbls) (hj : JoinAfter lbls) :
    (graph lay σ lbls att).toGraph.erasePure.EventConsistent ∧
      (graph lay σ lbls att).toGraph.erasePure.FiniteCausalPast ∧
      ∀ a b, (graph lay σ lbls att).toGraph.erasePure.HB a b ↔
        (graph lay σ lbls att).toGraph.HB a.1 b.1 :=
  ⟨(Events.Graph.erasePure_consistent_iff (fun x y h => absurd h (rf_false x y))
      (fun x y h => absurd h (mo_false x y))).2 (gen_consistent hc hj),
    Events.Graph.erasePure_finiteCausalPast _ gen_finitePast,
    fun a b => Events.Graph.erasePure_hb_iff _ a b⟩

end Order2

end Ern.ControlFlow.B7.Gen
