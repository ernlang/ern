import Ern.MemoryModel.RefinementArena

/-!
# Independence of translated executions from the placement (§9, §12, §13, §16, §20, §82)

Two translations of the same kernel trace into the elementary memory machine (§82 preamble,
`Refinement.opsOf`, `RefinementArena.ktrace`), with parameters that differ only by the placement
`pl` of new allocations (§9 ¶11, §82.4), both satisfying `ParamsOK`:

* `AddrEquiv` (G1): the relation between the two memory states; the bases are free, every byte is
  equal or is the byte of the same rank of the encoding of the same reference (allocation `j`,
  offset `d`), read with the base of `j` in each state (§9 ¶1, §10 ¶4, §82.2, §82.3);
* `TwoPlacementsFree` (G2), proved by `twoPlacementsFree`: under the obligations of the steps that
  do not depend on the base only (`KObl` under `trueR`, `trueW`: `NewLayout` and `FreeCompatInst`),
  the two final memory states are related by `AddrEquiv`, and the two raw operation lists have the
  same length and, at each rank, the raw step is `ok` in one execution iff it is in the other,
  under trivial obligations (§20.1, §20.3);
* `AnchoredRefs` (G3), proved by `anchoredRefs`: the address of the reference to the region of every
  authority of the final kernel state is the base of the allocation of its effective anchor plus
  an offset common to both executions (§82.2, §82.3).

The parametric obligations of reads and writes (§15.4, §15.6, §15.7, §16.4–§16.6, §20.3) are not
assumed: they may read the address and may separate the verdicts of the two executions
(`Ern.Corpus.DN001Placement`, W2).

The proofs go through `ARel`, `AddrEquiv` strengthened by the registration of the allocation of
every encoded reference (`j < next`), kept by every raw operation of a translation (§13: an
allocation is never removed and keeps its base; a creation uses the fresh identity `next`).
-/

namespace Ern.MemoryModel.PlacementIndep

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Refinement
  Ern.MemoryModel.RefinementArena

/-! ## Statements (G1, G2, G3) -/

/-- G1. Relation between two memory states of translations that differ only by the placement
(§9 ¶1, §10 ¶4, §13, §82.2, §82.3): the same counter; the same space, size, alignment, liveness
and deallocation token for every identity, the bases being free; every byte equal, or the byte of
the same rank `n` of the encoding of the same reference (allocation `j`, offset `d`), read with
the base of `j` in each state. -/
structure AddrEquiv (pe : PtrEnc) (s2 s2' : Machine.State) : Prop where
  next : s2'.next = s2.next
  allocs : ∀ i, ((s2.allocs i).map fun a => (a.space, a.size, a.align, a.live, a.freeAuth)) =
                ((s2'.allocs i).map fun a => (a.space, a.size, a.align, a.live, a.freeAuth))
  bytes : ∀ i a a', s2.allocs i = some a → s2'.allocs i = some a' → ∀ o,
    a.bytes o = a'.bytes o ∨
    ∃ j d n, a.bytes o = .init (pe.enc (baseOf s2 j + d) (some j) n).1
                               (pe.enc (baseOf s2 j + d) (some j) n).2 ∧
             a'.bytes o = .init (pe.enc (baseOf s2' j + d) (some j) n).1
                                (pe.enc (baseOf s2' j + d) (some j) n).2

/-- Read obligations with both parts `True` (§20.3 ¶1): the explicit context that keeps none of
the parametric conditions §15.4, §15.6, §15.7. -/
abbrev trueR (Ty : Type) : Machine.ReadOblSpec Ty := ⟨fun _ _ _ => True, fun _ _ _ => True⟩

/-- Write obligations with both parts `True` (§20.3 ¶1): the explicit context that keeps none of
the parametric conditions §16.4–§16.6. -/
abbrev trueW (Ty : Type) : Machine.WriteOblSpec Ty := ⟨fun _ _ _ _ => True, fun _ _ _ _ => True⟩

/-- The memory state after the raw operations of a kernel trace from the initial state (§47, §82
preamble, `minit`, `ktrace`). -/
def mfin {Ty : Type} (π : Params Ty) (statics : Statics) (t : List (KOp × S3)) : Machine.State :=
  run (minit π statics) (ktrace π t (minit π statics))

/-- `p` holds at each rank of two raw operation lists of the same length, each operation in the
state reached by its own list (§20.3 ¶3). -/
def Along2 {Ty : Type} (p : Machine.State → Machine.Op Ty → Machine.State → Machine.Op Ty → Prop) :
    Machine.State → List (Machine.Op Ty) → Machine.State → List (Machine.Op Ty) → Prop
  | _, [], _, [] => True
  | s, o :: os, s', o' :: os' => p s o s' o' ∧ Along2 p (opEff o s) os (opEff o' s') os'
  | _, _, _, _ => False

/-- G2. Two placements (§9 ¶11, §20.1, §20.3, §82 preamble, §82.4): for a kernel trace from the
initial state and two parameters that differ only by the placement, both `ParamsOK`, under the
obligations of the first execution that do not depend on the base (`KObl` under `trueR`,
`trueW`), the two final memory states are related by `AddrEquiv`, and the two raw operation lists
have the same length and, at each rank, the raw step is `ok` in one execution iff it is in the
other, under trivial obligations. -/
def TwoPlacementsFree {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : Prop :=
  ∀ (t : List (KOp × S3)) (s3 : S3),
    DDSound k → StaticsOK statics → ParamsOK C π → ParamsOK C { π with pl := pl' } →
    NewLayout π.L (S3.init statics).P 0 0 π.geom (rootIdx (statics.map (·.1))) →
    KPath k (S3.init statics) t s3 →
    KObl k C (trueR Ty) (trueW Ty) π t (minit π statics) →
    AddrEquiv π.pe (mfin π statics t) (mfin { π with pl := pl' } statics t) ∧
    Along2 (fun s o s' o' => OkAt C (trueR Ty) (trueW Ty) s o ↔ OkAt C (trueR Ty) (trueW Ty) s' o')
      (minit π statics) (ktrace π t (minit π statics))
      (minit { π with pl := pl' } statics)
      (ktrace { π with pl := pl' } t (minit { π with pl := pl' } statics))

/-- G3. References related by provenance and offset (§82.2, §82.3, §44): under the hypotheses of
G2, for every authority `a` of the final kernel state, with `j` the allocation of its effective
anchor, the address of the reference to its region is the base of `j` plus an offset `d` common
to the two final memory states. -/
def AnchoredRefs {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : Prop :=
  ∀ (t : List (KOp × S3)) (s3 : S3),
    DDSound k → StaticsOK statics → ParamsOK C π → ParamsOK C { π with pl := pl' } →
    NewLayout π.L (S3.init statics).P 0 0 π.geom (rootIdx (statics.map (·.1))) →
    KPath k (S3.init statics) t s3 →
    KObl k C (trueR Ty) (trueW Ty) π t (minit π statics) →
    ∀ a, ∃ d,
      ptrAddr (mfin π statics t) π.L s3 a =
        baseOf (mfin π statics t) (anchorAlloc π.L s3 a) + d ∧
      ptrAddr (mfin { π with pl := pl' } statics t) π.L s3 a =
        baseOf (mfin { π with pl := pl' } statics t) (anchorAlloc π.L s3 a) + d

/-! ## Related values, bytes and states -/

/-- The allocation of an identity without its base and bytes (§9 ¶1). -/
abbrev proj (o : Option Machine.Alloc) : Option (Nat × Nat × Nat × Bool × Option Nat) :=
  o.map fun a => (a.space, a.size, a.align, a.live, a.freeAuth)

/-- Two written representations of one byte: equal, or the byte of rank `n` of the encoding of
the same reference to a registered allocation `j` at offset `d` (§10 ¶4, §82.3). -/
def VRel (pe : PtrEnc) (s s' : Machine.State) (v v' : UInt8 × Option Nat) : Prop :=
  v = v' ∨ ∃ j d n, j < s.next ∧ v = pe.enc (baseOf s j + d) (some j) n ∧
    v' = pe.enc (baseOf s' j + d) (some j) n

/-- Two abstract bytes: equal, or initialized with the byte of rank `n` of the encoding of the
same reference to a registered allocation `j` at offset `d` (§10, §82.3). -/
def BRel (pe : PtrEnc) (s s' : Machine.State) (b b' : Machine.AByte) : Prop :=
  b = b' ∨ ∃ j d n, j < s.next ∧
    b = .init (pe.enc (baseOf s j + d) (some j) n).1 (pe.enc (baseOf s j + d) (some j) n).2 ∧
    b' = .init (pe.enc (baseOf s' j + d) (some j) n).1 (pe.enc (baseOf s' j + d) (some j) n).2

/-- `AddrEquiv` with the encoded references restricted to registered allocations (§13 ¶1). -/
structure ARel (pe : PtrEnc) (s s' : Machine.State) : Prop where
  next : s'.next = s.next
  allocs : ∀ i, proj (s.allocs i) = proj (s'.allocs i)
  bytes : ∀ i a a', s.allocs i = some a → s'.allocs i = some a' → ∀ o,
    BRel pe s s' (a.bytes o) (a'.bytes o)

/-- `ARel` gives G1 (§82). -/
theorem ARel.addrEquiv {pe : PtrEnc} {s s' : Machine.State} (h : ARel pe s s') :
    AddrEquiv pe s s' :=
  ⟨h.next, h.allocs, fun i a a' ha ha' o =>
    (h.bytes i a a' ha ha' o).imp id fun ⟨j, d, n, _, h1, h2⟩ => ⟨j, d, n, h1, h2⟩⟩

/-- `t` keeps the counter of `s` or increases it, and the base of every identity below it
(§9 ¶7, §13 ¶1, §13 ¶3). -/
def Keeps (s t : Machine.State) : Prop := s.next ≤ t.next ∧ ∀ j < s.next, baseOf t j = baseOf s j

theorem keeps_trans {s t u : Machine.State} (h : Keeps s t) (h' : Keeps t u) : Keeps s u :=
  ⟨Nat.le_trans h.1 h'.1, fun j hj => by rw [h'.2 j (Nat.lt_of_lt_of_le hj h.1), h.2 j hj]⟩

/-- A write keeps the counter and every base (§16 ¶3). -/
theorem keeps_write (s : Machine.State) (ac : Machine.Access) (w : Nat → UInt8 × Option Nat) :
    Keeps s (s.write ac w) :=
  ⟨Nat.le_refl _, fun j _ => baseOf_write s ac w j⟩

/-- A deallocation keeps the counter and every base (§17 ¶3, §13 ¶1). -/
theorem keeps_dealloc (s : Machine.State) (id : Nat) : Keeps s (s.dealloc id) := by
  refine ⟨Nat.le_refl _, fun j _ => ?_⟩
  simp only [baseOf, Machine.State.dealloc]
  split <;> cases s.allocs j <;> rfl

/-- A creation keeps every base below the counter (§13 ¶3). -/
theorem keeps_alloc (s : Machine.State) (sp b sz al : Nat) (fa : Option Nat) :
    Keeps s (s.alloc sp b sz al fa) := by
  refine ⟨Nat.le_succ _, fun j hj => ?_⟩
  simp only [baseOf, Machine.State.alloc, ite_eq_right (Nat.ne_of_lt hj)]

theorem VRel.mono {pe : PtrEnc} {s s' t t' : Machine.State} {v v' : UInt8 × Option Nat}
    (h : VRel pe s s' v v') (ht : Keeps s t) (ht' : Keeps s' t') (hn : s'.next = s.next) :
    VRel pe t t' v v' := by
  rcases h with h | ⟨j, d, n, hj, h1, h2⟩
  · exact .inl h
  · refine .inr ⟨j, d, n, Nat.lt_of_lt_of_le hj ht.1, ?_, ?_⟩
    · rw [ht.2 j hj]; exact h1
    · rw [ht'.2 j (hn ▸ hj)]; exact h2

theorem BRel.mono {pe : PtrEnc} {s s' t t' : Machine.State} {b b' : Machine.AByte}
    (h : BRel pe s s' b b') (ht : Keeps s t) (ht' : Keeps s' t') (hn : s'.next = s.next) :
    BRel pe t t' b b' := by
  rcases h with h | ⟨j, d, n, hj, h1, h2⟩
  · exact .inl h
  · refine .inr ⟨j, d, n, Nat.lt_of_lt_of_le hj ht.1, ?_, ?_⟩
    · rw [ht.2 j hj]; exact h1
    · rw [ht'.2 j (hn ▸ hj)]; exact h2

/-- Two related representations written into one byte give related bytes (§16 ¶2). -/
theorem brel_of_vrel {pe : PtrEnc} {s s' : Machine.State} {v v' : UInt8 × Option Nat}
    (h : VRel pe s s' v v') : BRel pe s s' (.init v.1 v.2) (.init v'.1 v'.2) := by
  rcases h with rfl | ⟨j, d, n, hj, rfl, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨j, d, n, hj, rfl, rfl⟩

/-- The empty states are related (§9 ¶9). -/
theorem arel_empty (pe : PtrEnc) : ARel pe Machine.State.empty Machine.State.empty :=
  ⟨rfl, fun _ => rfl, fun _ _ _ ha => by cases ha⟩

/-! ## Raw operations on related states (§16, §17, §9 ¶11) -/

/-- Two writes of related representations at the same offset of the same allocation keep `ARel`
(§16 ¶2, §16 ¶3). -/
theorem arel_write {pe : PtrEnc} {s s' : Machine.State} {ac ac' : Machine.Access}
    {w w' : Nat → UInt8 × Option Nat} {off : Nat} (h : ARel pe s s')
    (hp : ac'.prov = ac.prov) (hl : ac'.len = ac.len)
    (ho : ∀ a, s.allocs ac.prov = some a → ac.addr - a.base = off)
    (ho' : ∀ a, s'.allocs ac.prov = some a → ac'.addr - a.base = off)
    (hv : ∀ n, VRel pe s s' (w n) (w' n)) :
    ARel pe (s.write ac w) (s'.write ac' w') := by
  have hk := keeps_write s ac w
  have hk' := keeps_write s' ac' w'
  refine ⟨h.next, fun i => ?_, fun i a a' ha ha' o => ?_⟩
  · simp only [Machine.State.write, hp]
    split
    · have hi := h.allocs i
      cases e : s.allocs i <;> cases e' : s'.allocs i <;>
        simp_all [proj, Machine.Alloc.write]
    · exact h.allocs i
  · simp only [Machine.State.write, hp] at ha ha'
    by_cases hi : i = ac.prov
    · rw [ite_eq_left hi] at ha ha'
      subst hi
      cases e : s.allocs ac.prov with
      | none => rw [e] at ha; cases ha
      | some a0 =>
        cases e' : s'.allocs ac.prov with
        | none => rw [e'] at ha'; cases ha'
        | some a0' =>
          rw [e] at ha; rw [e'] at ha'
          cases ha; cases ha'
          simp only [Machine.Alloc.write]
          rw [ho a0 e, ho' a0' e', hl]
          split
          · exact (brel_of_vrel (hv (o - off))).mono hk hk' h.next
          · exact (h.bytes _ a0 a0' e e' o).mono hk hk' h.next
    · rw [ite_eq_right hi] at ha ha'
      exact (h.bytes i a a' ha ha' o).mono hk hk' h.next

/-- The same deallocation keeps `ARel` (§17 ¶3). -/
theorem arel_dealloc {pe : PtrEnc} {s s' : Machine.State} (h : ARel pe s s') (id : Nat) :
    ARel pe (s.dealloc id) (s'.dealloc id) := by
  have hk := keeps_dealloc s id
  have hk' := keeps_dealloc s' id
  refine ⟨h.next, fun i => ?_, fun i a a' ha ha' o => ?_⟩
  · simp only [Machine.State.dealloc]
    split
    · have hi := h.allocs i
      cases e : s.allocs i <;> cases e' : s'.allocs i <;> simp_all [proj]
    · exact h.allocs i
  · simp only [Machine.State.dealloc] at ha ha'
    split at ha
    · rename_i hi
      rw [ite_eq_left hi] at ha'
      cases e : s.allocs i with
      | none => rw [e] at ha; cases ha
      | some a0 =>
        cases e' : s'.allocs i with
        | none => rw [e'] at ha'; cases ha'
        | some a0' =>
          rw [e] at ha; rw [e'] at ha'
          cases ha; cases ha'
          exact (h.bytes i a0 a0' e e' o).mono hk hk' h.next
    · rename_i hi
      rw [ite_eq_right hi] at ha'
      exact (h.bytes i a a' ha ha' o).mono hk hk' h.next

/-- Two creations that differ only by their base keep `ARel` (§9 ¶11, §10 ¶5, §13 ¶1). -/
theorem arel_alloc {pe : PtrEnc} {s s' : Machine.State} (h : ARel pe s s') (sp b b' sz al : Nat)
    (fa : Option Nat) : ARel pe (s.alloc sp b sz al fa) (s'.alloc sp b' sz al fa) := by
  have hk := keeps_alloc s sp b sz al fa
  have hk' := keeps_alloc s' sp b' sz al fa
  have hn : (s'.alloc sp b' sz al fa).next = (s.alloc sp b sz al fa).next := by
    simp only [Machine.State.alloc, h.next]
  refine ⟨hn, fun i => ?_, fun i a a' ha ha' o => ?_⟩
  · simp only [Machine.State.alloc, h.next]
    split
    · rfl
    · exact h.allocs i
  · simp only [Machine.State.alloc, h.next] at ha ha'
    split at ha
    · rename_i hi
      rw [ite_eq_left hi] at ha'
      cases ha; cases ha'
      exact .inl rfl
    · rename_i hi
      rw [ite_eq_right hi] at ha'
      exact (h.bytes i a a' ha ha' o).mono hk hk' h.next

/-- The bytes of the range of a leaf in related states are related representations (§82.3). -/
theorem vrel_bytesOf {pe : PtrEnc} {s s' : Machine.State} (h : ARel pe s s') (L : Layout)
    (l n : Nat) : VRel pe s s' (bytesOf s L l n) (bytesOf s' L l n) := by
  have hp := h.allocs (L l).alloc
  simp only [bytesOf]
  cases e : s.allocs (L l).alloc with
  | none =>
    cases e' : s'.allocs (L l).alloc with
    | none => exact .inl rfl
    | some _ => rw [e, e'] at hp; cases hp
  | some a =>
    cases e' : s'.allocs (L l).alloc with
    | none => rw [e, e'] at hp; cases hp
    | some a' =>
      dsimp only
      rcases h.bytes _ a a' e e' ((L l).off + n) with hb | ⟨j, d, m, hj, h1, h2⟩
      · exact .inl (by rw [hb])
      · rw [h1, h2]; exact .inr ⟨j, d, m, hj, rfl, rfl⟩

/-! ## Raw operations of a kernel step (§82 preamble, `opsOf`) -/

/-- `writeOps` depends on the memory state only through the bases (§82.2, `leafAcc`). -/
theorem writeOps_bases {Ty : Type} {s t : Machine.State} (h : ∀ i, baseOf t i = baseOf s i)
    (L : Layout) (ty : Nat → Ty) (w : Nat → Nat → UInt8 × Option Nat) (ls : List Nat) :
    writeOps t L ty w ls = writeOps s L ty w ls := by
  simp only [writeOps, leafAcc, leafAddr, h]

/-- The access to a leaf is at the offset of the leaf in its allocation (§12 ¶1, §82.1). -/
theorem leafAcc_off {s : Machine.State} {L : Layout} {au : Machine.Auth} {l : Nat} :
    ∀ a, s.allocs (leafAcc s L au l).prov = some a →
      (leafAcc s L au l).addr - a.base = (L l).off := by
  intro a ha
  change s.allocs (L l).alloc = some a at ha
  simp [leafAcc_of ha]

/-- The writes of the ranges of leaves with related representations keep `ARel` (§16, §82.2). -/
theorem arel_writeOps {Ty : Type} {pe : PtrEnc} (L : Layout) (ty : Nat → Ty)
    (w w' : Nat → Nat → UInt8 × Option Nat) :
    ∀ (ls : List Nat) (s s' : Machine.State), ARel pe s s' →
      (∀ l n, VRel pe s s' (w l n) (w' l n)) →
      ARel pe (run s (writeOps s L ty w ls)) (run s' (writeOps s' L ty w' ls))
  | [], _, _, h, _ => h
  | l :: ls, s, s', h, hv => by
    have h1 : ARel pe (s.write (leafAcc s L .write l) (w l))
        (s'.write (leafAcc s' L .write l) (w' l)) :=
      arel_write h rfl rfl leafAcc_off leafAcc_off (hv l)
    have hk := keeps_write s (leafAcc s L .write l) (w l)
    have hk' := keeps_write s' (leafAcc s' L .write l) (w' l)
    have ih := arel_writeOps L ty w w' ls _ _ h1 fun l n => (hv l n).mono hk hk' h.next
    have e : writeOps (s.write (leafAcc s L .write l) (w l)) L ty w ls = writeOps s L ty w ls :=
      writeOps_bases (fun i => baseOf_write s _ _ i) L ty w ls
    have e' : writeOps (s'.write (leafAcc s' L .write l) (w' l)) L ty w' ls =
        writeOps s' L ty w' ls :=
      writeOps_bases (fun i => baseOf_write s' _ _ i) L ty w' ls
    rw [e, e'] at ih
    exact ih

/-- The copies of a transfer keep `ARel` (§63 effect, §82.3, `copyOps`). -/
theorem arel_copyOps {Ty : Type} {pe : PtrEnc} (L : Layout) (ty : Nat → Ty) :
    ∀ (ps : List (Nat × Nat)) (s s' : Machine.State), ARel pe s s' →
      ARel pe (run s (copyOps L ty s ps)) (run s' (copyOps L ty s' ps))
  | [], _, _, h => h
  | (l, _) :: ps, _, _, h =>
    arel_copyOps L ty ps _ _ (arel_write h rfl rfl leafAcc_off leafAcc_off (vrel_bytesOf h L l))

/-- The creations of new roots under two placements keep `ARel` (§9 ¶11, §82.4, `allocOps`). -/
theorem arel_allocOps {Ty : Type} {pe : PtrEnc} (pl pl' : Placement) (g : Nat → Geom)
    (rtok : Nat → Nat) (n : Nat) :
    ∀ (is : List Nat) (s s' : Machine.State), ARel pe s s' →
      ARel pe (run s (allocOps (Ty := Ty) pl g rtok n s is))
        (run s' (allocOps (Ty := Ty) pl' g rtok n s' is))
  | [], _, _, h => h
  | _ :: is, _, _, h => arel_allocOps pl pl' g rtok n is _ _ (arel_alloc h _ _ _ _ _ _)

/-- The same deallocations keep `ARel` (§17 ¶3, `deallocOps`). -/
theorem arel_deallocOps {Ty : Type} {pe : PtrEnc} (L : Layout) (rtok : Nat → Nat) :
    ∀ (rs : List Nat) (s s' : Machine.State), ARel pe s s' →
      ARel pe (run s (deallocOps (Ty := Ty) L rtok rs)) (run s' (deallocOps (Ty := Ty) L rtok rs))
  | [], _, _, h => h
  | _ :: rs, _, _, h => arel_deallocOps L rtok rs _ _ (arel_dealloc h _)

/-- The offset of the reference to the region of `a` from the base of the allocation of its
effective anchor (§82.2; the lowest-address rule of `ptrAddr` for a region with a leaf of nonzero
size, a reference realization). -/
def ptrOff (L : Layout) (s3 : S3) (a : Nat) : Nat :=
  match (s3.afp a).filter (fun l => decide (0 < (L l).len)) with
  | l :: ls => minOver (fun l => (L l).off) (L l).off ls
  | [] => 0

/-- `minOver` commutes with a common translation (lowest-address rule). -/
theorem minOver_add (f g : Nat → Nat) (b : Nat) :
    ∀ (ls : List Nat) (m : Nat), (∀ l ∈ ls, f l = b + g l) →
      minOver f (b + m) ls = b + minOver g m ls
  | [], _, _ => rfl
  | l :: ls, m, h => by
    simp only [minOver]
    rw [h l (List.mem_cons_self ..), Nat.add_min_add_left]
    exact minOver_add f g b ls _ fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- Every leaf of the region of `a` lies in the allocation of its effective anchor (§44, §82.1,
§82.2). -/
def AnchorLeaves (L : Layout) (s3 : S3) (a : Nat) : Prop :=
  ∀ l ∈ s3.afp a, (L l).alloc = anchorAlloc L s3 a

/-- `AnchorLeaves` under the layout interface and `WF3` (§82.1, `anchorAlloc_eq`). -/
theorem anchorLeaves_of {L : Layout} {s3 : S3} {s2 : Machine.State} (hlw : LayoutWF L s3 s2)
    (hw : WF3 s3) (a : Nat) : AnchorLeaves L s3 a := by
  intro l hl
  unfold S3.afp at hl
  cases hy : s3.A[a]? with
  | none => rw [hy] at hl; cases hl
  | some y => rw [hy] at hl; exact (anchorAlloc_eq hlw hw hy hl).symm

/-- The address of a reference is the base of the allocation of the effective anchor plus
`ptrOff`, in every memory state (§82.2). -/
theorem ptrAddr_eq {L : Layout} {s3 : S3} {a : Nat} (hA : AnchorLeaves L s3 a)
    (s2 : Machine.State) :
    ptrAddr s2 L s3 a = baseOf s2 (anchorAlloc L s3 a) + ptrOff L s3 a := by
  unfold ptrAddr ptrOff
  cases hf : (s3.afp a).filter (fun l => decide (0 < (L l).len)) with
  | nil => rfl
  | cons l ls =>
    have hm : ∀ x ∈ l :: ls, (L x).alloc = anchorAlloc L s3 a := fun x hx => by
      rw [← hf] at hx
      exact hA x (List.mem_filter.1 hx).1
    have hl : leafAddr s2 L l = baseOf s2 (anchorAlloc L s3 a) + (L l).off := by
      simp only [leafAddr, hm l (List.mem_cons_self ..)]
    dsimp only
    rw [hl]
    exact minOver_add _ _ _ ls _ fun l' hl' => by
      simp only [leafAddr, hm l' (List.mem_cons_of_mem _ hl')]

/-- The representations written by `store` in related states are related (§82.2, §82.3). -/
theorem vrel_ptr {pe : PtrEnc} {L : Layout} {s3 : S3} {a : Nat} {s s' : Machine.State}
    (hA : AnchorLeaves L s3 a) (hwf : Machine.WF s) (h : ARel pe s s') (n : Nat) :
    VRel pe s s' (pe.enc (ptrAddr s L s3 a) (some (anchorAlloc L s3 a)) n)
      (pe.enc (ptrAddr s' L s3 a) (some (anchorAlloc L s3 a)) n) := by
  rw [ptrAddr_eq hA, ptrAddr_eq hA]
  by_cases hj : anchorAlloc L s3 a < s.next
  · exact .inr ⟨_, _, n, hj, rfl, rfl⟩
  · have e : s.allocs (anchorAlloc L s3 a) = none := hwf _ (Nat.le_of_not_lt hj)
    have hp := h.allocs (anchorAlloc L s3 a)
    have e' : s'.allocs (anchorAlloc L s3 a) = none := by
      cases e'' : s'.allocs (anchorAlloc L s3 a) with
      | none => rfl
      | some _ => rw [e, e''] at hp; cases hp
    left
    simp [baseOf, e, e']

/-- The raw operations of one kernel step under two placements keep `ARel` (§82 preamble,
§82.2–§82.5). -/
theorem arel_opsOf {Ty : Type} {π : Params Ty} {pl' : Placement} {op : KOp} {s3 : S3}
    {s s' : Machine.State} (hlw : LayoutWF π.L s3 s) (hwf : Machine.WF s) (hw : WF3 s3)
    (h : ARel π.pe s s') :
    ARel π.pe (run s (opsOf π op s3 s)) (run s' (opsOf { π with pl := pl' } op s3 s')) := by
  cases op with
  | transfer => exact arel_copyOps π.L π.ty _ s s' h
  | enter => exact arel_allocOps π.pl pl' π.geom π.rtok _ _ s s' h
  | alloc => exact arel_allocOps π.pl pl' π.geom π.rtok _ _ s s' h
  | exit => exact arel_deallocOps π.L π.rtok _ s s' h
  | free => exact arel_dealloc h _
  | read =>
    show ARel π.pe (run s (readOps s π.L π.ty _)) (run s' (readOps s' π.L π.ty _))
    rw [run_readOps, run_readOps]
    exact h
  | write => exact arel_writeOps π.L π.ty _ _ _ s s' h fun _ _ => .inl rfl
  | writeShared => exact arel_writeOps π.L π.ty _ _ _ s s' h fun _ _ => .inl rfl
  | store a p =>
    exact arel_writeOps π.L π.ty _ _ [p] s s' h fun _ n =>
      vrel_ptr (anchorLeaves_of hlw hw a) hwf h n
  | derive => exact h
  | split => exact h
  | release => exact h
  | depend => exact h
  | pin => exact h
  | unpin => exact h
  | endUse => exact h

/-- Length of the copies of a transfer (`copyOps`). -/
theorem copyOps_length {Ty : Type} (L : Layout) (ty : Nat → Ty) :
    ∀ (ps : List (Nat × Nat)) (s : Machine.State), (copyOps L ty s ps).length = 2 * ps.length
  | [], _ => rfl
  | _ :: ps, _ => by
    simp only [copyOps, List.length_cons, copyOps_length L ty ps]
    omega

/-- The raw operations of one kernel step under two placements have the same length (§82
preamble). -/
theorem opsOf_length {Ty : Type} (π : Params Ty) (pl' : Placement) (op : KOp) (s3 : S3)
    (s s' : Machine.State) :
    (opsOf π op s3 s).length = (opsOf { π with pl := pl' } op s3 s').length := by
  cases op <;> simp only [opsOf, transferOps, copyOps_length, allocOps_length, readOps, writeOps,
    storeOps, List.length_map]

/-! ## Executions (§20.1, §20.3) -/

/-- An `ok` raw step goes to the effect of its operation (§20.2). -/
theorem step_eff {Ty : Type} {C : Nat → Nat → Prop} {R : Machine.ReadOblSpec Ty}
    {W : Machine.WriteOblSpec Ty} {op : Machine.Op Ty} {s s' : Machine.State}
    (h : Machine.Step C R W op s s') : s' = opEff op s := by
  cases h with
  | read _ => rfl
  | write h => cases h; rfl
  | dealloc h => cases h; rfl
  | alloc h => cases h; rfl

/-- Every step of an execution is `ok` where it runs (§20.3 ¶3). -/
theorem along_of_exec {Ty : Type} {C : Nat → Nat → Prop} {R : Machine.ReadOblSpec Ty}
    {W : Machine.WriteOblSpec Ty} {ops : List (Machine.Op Ty)} {s s'' : Machine.State}
    (h : Machine.Exec C R W ops s s'') : Along (OkAt C R W) s ops := by
  induction h with
  | nil => trivial
  | cons hs _ ih =>
    have e := step_eff hs
    subst e
    exact ⟨hs, ih⟩

/-- Two lists of `ok` raw steps of the same length are `ok` at the same ranks (§20.3 ¶3). -/
theorem along2_of_along {Ty : Type} {q : Machine.State → Machine.Op Ty → Prop} :
    ∀ (os os' : List (Machine.Op Ty)) (s s' : Machine.State), Along q s os → Along q s' os' →
      os.length = os'.length → Along2 (fun s o s' o' => q s o ↔ q s' o') s os s' os'
  | [], [], _, _, _, _, _ => trivial
  | _ :: os, _ :: os', _, _, ⟨h1, h2⟩, ⟨h1', h2'⟩, hl =>
    ⟨iff_of_true h1 h1', along2_of_along os os' _ _ h2 h2' (Nat.succ.inj hl)⟩
  | [], _ :: _, _, _, _, _, hl => absurd hl (by simp)
  | _ :: _, [], _, _, _, _, hl => absurd hl (by simp)

/-- The trivial obligations hold along every sequence (§20.3 ¶1). -/
theorem oblAlong_true {Ty : Type} : ∀ (s : Machine.State) (os : List (Machine.Op Ty)),
    OblAlong (trueR Ty) (trueW Ty) s os
  | _, [] => trivial
  | _, o :: os => ⟨by cases o <;> simp [Obl], oblAlong_true _ os⟩

/-- The obligations of a step that do not depend on the base carry over to the second placement
when the counters agree (§82.1 `NewLayout`, §70.2 `FreeCompatInst`). -/
theorem stepObl_pl {Ty : Type} {k : K} {C : Nat → Nat → Prop} {π : Params Ty} {pl' : Placement}
    {op : KOp} {s3 : S3} {s s' : Machine.State} (hn : s'.next = s.next)
    (h : StepObl k C (trueR Ty) (trueW Ty) π op s3 s) :
    StepObl k C (trueR Ty) (trueW Ty) { π with pl := pl' } op s3 s' := by
  refine ⟨oblAlong_true _ _, ?_⟩
  have h2 := h.2
  cases op <;> simp only [hn] at h2 ⊢ <;> exact h2

/-- The initial memory states under two placements are related (§47, `minit`). -/
theorem arel_minit {Ty : Type} (π : Params Ty) (pl' : Placement) (statics : Statics) :
    ARel π.pe (minit π statics) (minit { π with pl := pl' } statics) := by
  simp only [minit, initOps]
  rw [run_append, run_append]
  exact arel_writeOps π.L π.ty π.ival π.ival _ _ _
    (arel_allocOps π.pl pl' π.geom π.rtok 0 _ _ _ (arel_empty π.pe)) fun _ _ => .inl rfl

/-- Induction along a kernel trace (§82 preamble): two translated runs of the same kernel states
under two placements, with related memory states and the obligations of the first that do not
depend on the base, reach related memory states, with raw operation lists of the same length
whose steps are all `ok` under trivial obligations. -/
theorem path_rel {Ty : Type} {k : K} {C : Nat → Nat → Prop} {statics : Statics}
    {π : Params Ty} {pl' : Placement} (hdd : DDSound k) (hst : StaticsOK statics)
    (hπ : ParamsOK C π) (hπ' : ParamsOK C { π with pl := pl' }) {s3 s3f : S3}
    {t : List (KOp × S3)} (hp : KPath k s3 t s3f) :
    ∀ {s2 s2' : Machine.State},
      SimRun k C (trueR Ty) (trueW Ty) statics π s3 s2 →
      SimRun k C (trueR Ty) (trueW Ty) statics { π with pl := pl' } s3 s2' →
      ARel π.pe s2 s2' → KObl k C (trueR Ty) (trueW Ty) π t s2 →
      ARel π.pe (run s2 (ktrace π t s2)) (run s2' (ktrace { π with pl := pl' } t s2')) ∧
      Along (OkAt C (trueR Ty) (trueW Ty)) s2 (ktrace π t s2) ∧
      Along (OkAt C (trueR Ty) (trueW Ty)) s2' (ktrace { π with pl := pl' } t s2') ∧
      (ktrace π t s2).length = (ktrace { π with pl := pl' } t s2').length := by
  induction hp with
  | nil => intro _ _ _ _ h _; exact ⟨h, trivial, trivial, rfl⟩
  | @cons op s₀ s₁ _ t h _ ih =>
    intro s2 s2' hs hs' hA hob
    obtain ⟨hob₁, hob₂⟩ := hob
    obtain ⟨-, hR, hr⟩ := simulation hdd hπ hs
    obtain ⟨-, hR', -⟩ := simulation hdd hπ' hs'
    have hk := reachable_kinv hdd hst hr
    have hob₁' : StepObl k C (trueR Ty) (trueW Ty) { π with pl := pl' } op s₀ s2' :=
      stepObl_pl hA.next hob₁
    have hx := (r6 hπ hR hk.1 hk.2.1.2.2 h hob₁).1
    have hx' := (r6 hπ' hR' hk.1 hk.2.1.2.2 h hob₁').1
    have hA₁ := arel_opsOf (pl' := pl') (op := op) hR.layout hR.adm.wf hk.1 hA
    obtain ⟨hA₂, hal, hal', hlen⟩ := ih (hs.step h hob₁) (hs'.step h hob₁') hA₁ hob₂
    simp only [ktrace]
    rw [run_append, run_append]
    refine ⟨hA₂, along_append.2 ⟨along_of_exec hx, hal⟩, along_append.2 ⟨along_of_exec hx', hal'⟩,
      ?_⟩
    rw [List.length_append, List.length_append, hlen, opsOf_length π pl' op s₀ s2 s2']

/-- **G2** (§9 ¶11, §20.1, §20.3, §82 preamble, §82.4): `TwoPlacementsFree` holds. -/
theorem twoPlacementsFree {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : TwoPlacementsFree k C statics π pl' := by
  intro t s3 hdd hst hπ hπ' hlay hp hob
  have hs : SimRun k C (trueR Ty) (trueW Ty) statics π (S3.init statics) (minit π statics) :=
    .init hst hlay (oblAlong_true _ _)
  have hs' : SimRun k C (trueR Ty) (trueW Ty) statics { π with pl := pl' } (S3.init statics)
      (minit { π with pl := pl' } statics) :=
    .init hst hlay (oblAlong_true _ _)
  obtain ⟨hA, hal, hal', hlen⟩ := path_rel hdd hst hπ hπ' hp hs hs' (arel_minit π pl' statics) hob
  exact ⟨hA.addrEquiv, along2_of_along _ _ _ _ hal hal' hlen⟩

/-- **G3** (§82.2, §82.3, §44): `AnchoredRefs` holds, for every index `a` (an index that names no
authority has the empty region). -/
theorem anchoredRefs {Ty : Type} (k : K) (C : Nat → Nat → Prop) (statics : Statics)
    (π : Params Ty) (pl' : Placement) : AnchoredRefs k C statics π pl' := by
  intro t s3 hdd hst hπ _ hlay hp hob a
  have hs : SimRun k C (trueR Ty) (trueW Ty) statics π (S3.init statics) (minit π statics) :=
    .init hst hlay (oblAlong_true _ _)
  obtain ⟨-, hR, hr⟩ := simulation hdd hπ (simRun_path hp hs hob)
  have hA := anchorLeaves_of hR.layout (reachable_kinv hdd hst hr).1 a
  exact ⟨ptrOff π.L s3 a, ptrAddr_eq hA _, ptrAddr_eq hA _⟩

end Ern.MemoryModel.PlacementIndep
