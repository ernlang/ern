import Ern.ConcurrencyModel.FrameAncestry
import Ern.ConcurrencyModel.SequentialConservativity

/-!
# B7 — `H-FrameHistory`: a frame entered later does not become an ancestor (B7.33)

A frame of another context, entered after the creation of a context `W`, does not become an
ancestor (C3, extended `ancestor_C`) of any frame of `W`.

* `parIn_mem`: the parent of a frame within a stack is the next frame of the stack, or, for the
  initial frame, the parent of the context (C3).
* `chain_from_stack`: along the extended parent chain of a frame of `W`, every frame is a frame of
  `W` or has an identity below the initial frame of `W` (C3; S1 §49, last paragraph: links go to
  smaller identities).
* `frame_history_state`: on every state with globally unique frame identities (C3), a frame outside
  the stack of `W` with an identity above the initial frame of `W` is no ancestor of a frame of `W`.
* `lstep_initial`: a labelled step keeps the initial frame of every context live before and after it
  (C3, C6, C7).
* `frame_history_run`: the statement on every state reached from the initial state of S1 §47.

Identity order: the initial frame of `W` gets the identity `nF` of the state of its creation (C4,
C5), and every frame entered later gets a larger one (S1 §49.1, freshness). That link between the
history of the run and the identities is not proved here; the statements read « entered after the
creation of `W` » through the identities.
-/

set_option autoImplicit false

namespace Ern.ControlFlow.B7

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.ReparentAux
  Ern.ConcurrencyModel.PreservationAux

/-- The parent of `f` within the stack `S` whose initial frame has parent `par` is the next frame of
`S`, or `par` when `f` is the initial frame, the last of `S` (C3). -/
theorem parIn_mem {par : Option Nat} {f o : Nat} :
    ∀ {S : List Nat}, parIn par f S = some o → o ∈ S ∨ (S.getLast? = some f ∧ par = some o)
  | [], h => by simp [parIn] at h
  | a :: rest, h => by
    by_cases e : a = f
    · subst e
      simp only [parIn, ↓reduceIte] at h
      cases rest with
      | nil => exact .inr ⟨rfl, by simpa using h⟩
      | cons b t =>
        simp only [List.head?_cons] at h
        cases h
        exact .inl (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    · simp only [parIn, e, ↓reduceIte] at h
      rcases parIn_mem h with h' | ⟨hl, hp⟩
      · exact .inl (List.mem_cons_of_mem _ h')
      · refine .inr ⟨?_, hp⟩
        cases rest with
        | nil => simp at hl
        | cons b t => rw [List.getLast?_cons_cons]; exact hl

/-- **The chain from a frame of `W`** (C3; S1 §49): with globally unique frame identities, every
frame on the extended parent chain of a frame of `W` is a frame of `W` or has an identity below the
initial frame `w0` of `W`. -/
theorem chain_from_stack {s : SC} (hnd : s.frames.Nodup) {W w0 : Nat}
    (hw : (s.stk W).getLast? = some w0) :
    ∀ f, f ∈ s.stk W → ∀ x ∈ chain s.parC f, x ∈ s.stk W ∨ x < w0 := by
  intro f
  induction f using Nat.strongRecOn with
  | _ f ih =>
    intro hf x hx
    obtain ⟨o, ho, hlt, hxo⟩ := mem_chain hx
    rw [parC_of_mem hnd hf] at ho
    rcases parIn_mem ho with hoS | ⟨hl, -⟩
    · rcases hxo with rfl | hxo
      · exact .inl hoS
      · exact ih o hlt hoS x hxo
    · rw [hw] at hl
      cases hl
      rcases hxo with rfl | hxo
      · exact .inr hlt
      · exact .inr (Nat.lt_trans (chain_lt hxo) hlt)

/-- **`H-FrameHistory` on a state** (B7.33; C3): when frame identities are globally unique, a frame
`g` outside the stack of `W` whose identity is above the initial frame `w0` of `W` is no ancestor of
a frame of `W`. -/
theorem frame_history_state {s : SC} (hnd : s.frames.Nodup) {W w0 g f : Nat}
    (hw : (s.stk W).getLast? = some w0) (hg : g ∉ s.stk W) (hgt : w0 < g) (hf : f ∈ s.stk W) :
    ¬ s.ancestorC g f := by
  rintro ⟨-, rfl | hc⟩
  · exact hg hf
  · rcases chain_from_stack hnd hw f hf g hc with h | h
    · exact hg h
    · omega

/-- **`H-FrameHistory` on every reached state** (B7.33; C3, C20): on every state reached from the
initial state of S1 §47 with empty registries, under `DDSound` (S1 §80) and well-formed statics
(S1 §47), a frame outside the stack of a context `W` with an identity above the initial frame of `W`
is no ancestor of a frame of `W`. -/
theorem frame_history_run {ks : KShared} {L : MutexLayout} {statics : Statics} {lbls : List Label}
    {st' : SC × SyncReg × ArenaReg} (hdd : DDSound ks.toK) (hst : StaticsOK statics)
    (h : LRun ks L (SC.ofS3 (S3.init statics), [], []) lbls st') {W w0 g f : Nat}
    (hw : (st'.1.stk W).getLast? = some w0) (hg : g ∉ st'.1.stk W) (hgt : w0 < g)
    (hf : f ∈ st'.1.stk W) : ¬ st'.1.ancestorC g f :=
  frame_history_state (lrun_kInvCA hdd h (init_inv hdd hst L).1).1.1.1.nodup hw hg hgt hf

/-- A live context has an index below the number of contexts (C2). -/
theorem lt_of_live {s : SC} {d : Nat} (h : s.Live d) : d < s.C.length := by
  unfold SC.Live OptP at h; split at h
  · exact lt_of_getElem? ‹_›
  · exact h.elim

/-- A kernel operation keeps the initial frame, the last of the stack, of every context (C2, C3;
C6: `exitFrameC` pops a frame that has a caller in the same stack). -/
theorem opStepC_initial {k : K} {op : KernelOp} {c : Nat} {s s' : SC} (hfr : FramesC s)
    (h : opStepC k op c s (.ok s')) (d : Nat) : (s'.stk d).getLast? = (s.stk d).getLast? := by
  cases op
  case transfer src dst => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  case depend q x => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  case store a p => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  case enter ps ls =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    rw [enter_stk hpre.callerLive]
    by_cases e : d = c
    · subst e
      simp only [↓reduceIte]
      obtain ⟨f, t, ht⟩ := List.exists_cons_of_ne_nil hpre.callerLive
      rw [ht, List.getLast?_cons_cons]
    · simp [e]
  case exit =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    rw [(exitEffC_pop hfr.nodup hpre.hasCaller).stk d]
    by_cases e : d = c
    · subst e; simp only [↓reduceIte]; exact getLast?_tail hpre.hasCaller
    · simp [e]
  all_goals
    obtain ⟨o₃, -, ho⟩ := h
    cases o₃ with
    | ok t => cases ho; rfl
    | reject => cases ho
    | fail => cases ho

/-- **A labelled step keeps the initial frame of every context live before and after it** (C3; C4,
C5: a new context gets a new index; C6: `exitFrameC` needs a caller in the same stack; C7: the
terminated context is no longer live). -/
theorem lstep_initial {ks : KShared} {L : MutexLayout} {lbl : Label}
    {st st' : SC × SyncReg × ArenaReg} (hfr : FramesC st.1) (h : LStep ks L lbl st st') {d : Nat}
    (hd : st.1.Live d) (hd' : st'.1.Live d) :
    (st'.1.stk d).getLast? = (st.1.stk d).getLast? := by
  have h0 := lt_of_live hd
  cases h with
  | kernel h => exact opStepC_initial hfr h d
  | spawn h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    rw [spawn_stk]; simp [h0]
  | @terminate s s' reg ar c h =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have hpar : s.ctxParent c ≠ none := by
      intro e; have := hpre.hasParent; rw [e] at this; exact this
    by_cases e : d = c
    · subst e; exact absurd hd' termEffC_not_live
    · rw [(termEffC_pop hfr.nodup hpre.initialOnly hpar).stk d]; simp [e]
  | join h => cases h; rfl
  | deriveSync h => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | newMutex h => obtain ⟨-, -, rfl⟩ := h; rfl
  | acquire h => obtain ⟨-, _, -, -, -, rfl⟩ := h; rfl
  | unlock h => obtain ⟨-, _, _, -, -, -, -, -, -, rfl⟩ := h; rfl
  | resetLock h => obtain ⟨-, _, -, -, -, -, -, rfl⟩ := h; rfl
  | @spawnVal s s' reg ar c ps ls vs h =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have hC : (spawnValEff s c ps ls vs).C = (spawnCreate s c ls).C :=
      transfersEff_C c (spawnCreate s c ls) vs
    have e : (spawnValEff s c ps ls vs).stk d = (spawnCreate s c ls).stk d := by
      unfold SC.stk; rw [hC]
    rw [e, spawnCreate, spawn_stk]; simp [h0]
  | newArena h => obtain ⟨-, -, rfl⟩ := newArenaStepC_ok h; rfl
  | issue h =>
    obtain ⟨E, s₁, -, -, -, hsp, hsto, -⟩ := issueStepC_ok h
    rw [opStepC_stk (fun _ _ e => by cases e) (fun e => by cases e) hsto,
      opStepC_stk (fun _ _ e => by cases e) (fun e => by cases e) hsp]
  | reset h =>
    obtain ⟨E, s₁, -, hd, hrl, -, -⟩ := resetStepC_ok (k := ks.toK) h
    rw [opStepC_stk (fun _ _ e => by cases e) (fun e => by cases e) hrl,
      opStepC_stk (fun _ _ e => by cases e) (fun e => by cases e) hd]
  | readShared h => rfl
  | writeShared h => exact opStepC_initial hfr (writeSharedC_ok_kernel h) d
  | cas h =>
    rcases cas_ok_cases h with hk | e
    · exact opStepC_initial hfr hk d
    · rw [e]

end Ern.ControlFlow.B7
