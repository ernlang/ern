import Ern.MemoryModel.RefinementArena

/-!
# Stability under observation (spec v0.1, §21)

Source: `specs/ERN_Memory_Model_Specification_v0.1.md`, §21, with the clauses it depends on:
§42, §43 (effective modes), §50 (`I1`), §51 (`I2`), §54 (`NoDangling`), §57 (`KInv`), §60–§75
(operations), §82 (refinement into the memory machine).

* `Observation`: an active authority whose own mode is `Observe` (§21, §42).
* S1 `observation_excludes_modify`: no authority has effective `Modify` on a leaf covered by an
  observation.
* S2 `observation_init_stable`: a kernel step keeps the initialization state of every ordinary
  leaf covered by an observation.
* S3 `observation_bytes_stable`: a realized kernel step keeps the allocation of such a leaf live
  and every abstract byte of its range.
* S4 `observation_bytes_stable_path`: a realized sequence of kernel steps keeps every abstract
  byte of the range of such a leaf.
* `_reachable` corollaries of S1 and S2 without invariant hypothesis (§57).

A leaf is ordinary when it is not `K.SharedMutable` (§21, §68.1): the theorems take
`¬ k.SharedMutable l`. External modification has no predicate in `K`; it is outside these
theorems. The sequential fragment only (§18, §29).
-/

namespace Ern.MemoryModel.Stability

open Ern.MemoryModel.Access Ern.MemoryModel.Refinement Ern.MemoryModel.RefinementArena
  Ern.MemoryModel.Arena

/-! ## Observations (§21, §42) -/

/-- An observation of state `s` (§21, §42): an active authority of `s` whose own mode is
`Observe`. -/
def Observation (s : S3) (o : Nat) : Prop :=
  ∃ y, s.A[o]? = some y ∧ y.active = true ∧ y.mode = .observe

/-- Decidability of `Observation` (§21, §42). -/
instance (s : S3) (o : Nat) : Decidable (Observation s o) :=
  match h : s.A[o]? with
  | some y => if hy : y.active = true ∧ y.mode = .observe then isTrue ⟨y, h, hy.1, hy.2⟩
    else isFalse fun ⟨y', h', ha, hm⟩ => by rw [h] at h'; cases h'; exact hy ⟨ha, hm⟩
  | none => isFalse fun ⟨_, h', _⟩ => by rw [h] at h'; cases h'

/-- The footprint of an existing authority (§42). -/
theorem afp_of {s : S3} {a : Nat} {y : Authority} (h : s.A[a]? = some y) :
    s.afp a = y.footprint := by
  simp [S3.afp, h]

/-- A kernel step keeps the footprint of every existing authority (§42, §58; `kstep_akeep`). -/
theorem afp_kstep {k : K} {s s' : S3} (h : KStep k s s') {o l : Nat} (hl : l ∈ s.afp o) :
    l ∈ s'.afp o := by
  cases hy : s.A[o]? with
  | none => simp [S3.afp, hy] at hl
  | some y =>
    obtain ⟨y', hy', -, hfp, -⟩ := kstep_akeep h o y hy
    rw [afp_of hy', hfp, ← afp_of hy]; exact hl

/-! ## S1: no effective `Modify` on an observed leaf (§21, §43, §50, §51) -/

/-- Under `I2` (§51), the own mode of an authority does not exceed the own mode of any authority
of its origin chain (§42, §43). -/
theorem mode_le_ancs {s : S3} (h2 : I2 s) :
    ∀ n j, j < n → ∀ y : Authority, s.A[j]? = some y → ∀ x ∈ s.ancs j,
      ∃ z : Authority, s.A[x]? = some z ∧ y.mode.le z.mode
  | 0, _, h, _, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, j, hj, y, hy, x, hx => by
    obtain ⟨o, ho, hlt, hx⟩ := mem_chain hx
    obtain ⟨z, hz, hle, -, -⟩ := h2 j y o hy (by simpa [S3.org, hy] using ho)
    rcases hx with rfl | hx
    · exact ⟨z, hz, hle⟩
    · obtain ⟨z', hz', hle'⟩ := mode_le_ancs h2 n o (by omega) z hz x hx
      exact ⟨z', hz', Mode.le_trans hle hle'⟩

/-- **S1** (§21; §43, §50, §51): in a state satisfying `I1` and `I2`, while an observation `o`
covers leaf `l`, no authority has effective mode `Modify` on `l`. -/
theorem observation_excludes_modify {s : S3} (h1 : I1 s) (h2 : I2 s) {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) (a : Nat) : effective s a l ≠ some .modify := by
  intro he
  obtain ⟨y, hy, ya, ym⟩ := ho
  have hly : l ∈ y.footprint := by rwa [afp_of hy] at hl
  obtain ⟨x, hx, xa, xl, ex⟩ := effective_some he
  rcases effOf_cases ex with ⟨h0, hxm⟩ | ⟨-, -, h⟩
  · by_cases hao : a = o
    · subst hao
      rw [hx] at hy; cases hy
      rw [ym] at hxm; cases hxm
    by_cases hanc : a ∈ s.ancs o
    · have hm : y.mode ∈ descModes s a l := mem_descModes.2 ⟨o, y, hy, ya, hly, hanc, rfl⟩
      rw [h0] at hm; cases hm
    by_cases hoa : o ∈ s.ancs a
    · obtain ⟨z, hz, hle⟩ := mode_le_ancs h2 (a + 1) a (Nat.lt_succ_self a) x hx o hoa
      rw [hy] at hz; cases hz
      rw [← hxm, ym] at hle
      simp [Mode.le] at hle
    · rw [(h1 a o x y l hao hx hy xa ya xl hly hanc hoa).1] at hxm; cases hxm
  · cases h

/-- **S1** on reachable states (§21, §57): under `DDSound` (§80) and `StaticsOK` (§47), in every
state reachable from `S3.init statics`, no authority has effective `Modify` on a leaf covered by
an observation. -/
theorem observation_excludes_modify_reachable {k : K} {statics : Statics} {s : S3}
    (hdd : DDSound k) (hst : StaticsOK statics) (hr : Reachable k statics s) {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) (a : Nat) : effective s a l ≠ some .modify :=
  have hk := reachable_kinv hdd hst hr
  observation_excludes_modify hk.2.1.1.1 hk.2.1.1.2.1 ho hl a

/-- An exercisable `Modify` right over place `q` (§43, `HasRight`) gives an authority with
effective `Modify` on each leaf of `q`. -/
theorem hasRight_modify_leaf {s : S3} {q l : Nat} (h : HasRight s .modify q)
    (hl : l ∈ footprint s.P q) : ∃ a, effective s a l = some .modify := by
  obtain ⟨a, -, -, ha⟩ := h
  have hal := ha l hl
  unfold Allows OptP at hal
  split at hal
  · rename_i e he
    refine ⟨a, ?_⟩
    rw [he]
    rcases hal with h | h
    · cases h
    · rw [h]
  · exact hal.elim

/-- Under `I1` and `I2`, no place over which a `Modify` right is exercisable contains a leaf
covered by an observation (§21; §43, §50, §51). -/
theorem observation_no_modify_right {s : S3} (h1 : I1 s) (h2 : I2 s) {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) {q : Nat} (h : HasRight s .modify q) :
    l ∉ footprint s.P q := fun hlq =>
  let ⟨a, ha⟩ := hasRight_modify_leaf h hlq
  observation_excludes_modify h1 h2 ho hl a ha

/-! ## S2: initialization states (§21, §41, §60–§75) -/

/-- The operation form of S2 (§21; §41, §60–§75 `ok` effects): from a state satisfying `KInv`
(§57), every `ok` outcome of an operation keeps the initialization state of an ordinary leaf
covered by an observation. -/
theorem op_observation_init_stable {k : K} {op : KernelOp} {s s' : S3} (hk : KInv s)
    (h : op.Step k s (.ok s')) {o l : Nat} (ho : Observation s o) (hl : l ∈ s.afp o)
    (hord : ¬ k.SharedMutable l) : s'.I l = s.I l := by
  have hnr : ∀ {q}, HasRight s .modify q → l ∉ footprint s.P q :=
    observation_no_modify_right hk.2.1.1.1 hk.2.1.1.2.1 ho hl
  have hnm := observation_excludes_modify hk.2.1.1.1 hk.2.1.1.2.1 ho hl
  have hlt : l < s.P.length := by
    obtain ⟨y, hy, -, -⟩ := ho
    exact (hk.1.footprints o y hy l (by rwa [afp_of hy] at hl)).1
  cases op with
  | derive => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | split => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | release a =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    unfold releaseEff; split <;> rfl
  | transfer src dst =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have e : (transferEff s src dst).I l = if l ∈ footprint s.P dst then .init
        else if l ∈ footprint s.P src then .moved else s.I l := rfl
    rw [e, ite_eq_right (hnr hpre.dstRight), ite_eq_right (hnr hpre.srcRight)]
  | depend => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | enter ps ls =>
    obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h
    have e : (enterEff s ps ls).I l = if s.P.length ≤ l then .uninit else s.I l := rfl
    rw [e, ite_eq_right (by omega)]
  | exit => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | read => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | write a ls =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have e : (write3Eff s ls).I l = if l ∈ ls then .init else s.I l := rfl
    rw [e, ite_eq_right fun hm => hnm a (hpre.effectiveModify l hm)]
  | writeShared a ls =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have e : (write3Eff s ls).I l = if l ∈ ls then .init else s.I l := rfl
    rw [e, ite_eq_right fun hm => hord (hpre.shared l hm)]
  | pin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | unpin => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | endUse p =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have e : (endUseEff s p).I l = if l ∈ footprint s.P p then .uninit else s.I l := rfl
    rw [e, ite_eq_right (hnr hpre.right)]
  | free => obtain ⟨-, rfl⟩ := Guarded.ok_iff.1 h; rfl
  | alloc pr ow ls =>
    cases h with
    | ok _ _ =>
      have e : (allocEff s ow ls).I l = if s.P.length ≤ l then .uninit else s.I l := rfl
      rw [e, ite_eq_right (by omega)]
  | store a p =>
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    have hpf : p ∈ footprint s.P p :=
      mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩
    have hp : l ≠ p := fun e => hnr hpre.right (by rw [e]; exact hpf)
    unfold storeEff
    split
    · show (if l = p then InitSt.init else s.I l) = s.I l
      exact ite_eq_right hp
    · rfl

/-- **S2** (§21; §41, §50, §51, §57, §60–§75): for every kernel step `s → s'` from a state
satisfying `KInv`, every ordinary leaf (not `K.SharedMutable`, §68.1) of the footprint of an
observation of `s` has the same initialization state in `s'` and in `s`. All sixteen operations
are covered, the changes of holder of the observation included (`store`, `transfer`,
`enterFrame`). -/
theorem observation_init_stable {k : K} {s s' : S3} (hk : KInv s) (h : KStep k s s') {o l : Nat}
    (ho : Observation s o) (hl : l ∈ s.afp o) (hord : ¬ k.SharedMutable l) : s'.I l = s.I l :=
  let ⟨_, hop⟩ := kstep_iff.1 h
  op_observation_init_stable hk hop ho hl hord

/-- **S2** on reachable states (§21, §57): under `DDSound` (§80) and `StaticsOK` (§47), a kernel
step from a reachable state keeps the initialization state of every ordinary leaf of the
footprint of an observation. -/
theorem observation_init_stable_reachable {k : K} {statics : Statics} {s s' : S3}
    (hdd : DDSound k) (hst : StaticsOK statics) (hr : Reachable k statics s) (h : KStep k s s')
    {o l : Nat} (ho : Observation s o) (hl : l ∈ s.afp o) (hord : ¬ k.SharedMutable l) :
    s'.I l = s.I l :=
  observation_init_stable (reachable_kinv hdd hst hr) h ho hl hord

/-! ## Bytes kept by raw operations (§13, §16, §17) -/

section Bytes

variable {Ty : Type}

/-- Raw operation `op` leaves byte `j` of allocation `i` of base `b` unchanged by construction
(§16 ¶2): it is not a write, or it writes another allocation, or a range not containing `j`. -/
def Avoids (i j b : Nat) : Machine.Op Ty → Prop
  | .write ac _ _ => ac.prov ≠ i ∨ ¬ (ac.addr - b ≤ j ∧ j < ac.addr - b + ac.len)
  | _ => True

/-- An `ok` effect that avoids byte `j` of a registered allocation `i` of base `b` keeps the
allocation registered, with base `b` and byte `j` (§13 ¶3, §16 ¶2, §16 ¶3, §17 ¶3). -/
theorem opEff_bytes {s : Machine.State} (hwf : Machine.WF s) {i j b : Nat} {a : Machine.Alloc}
    (ha : s.allocs i = some a) (hb : a.base = b) {o : Machine.Op Ty} (ho : Avoids i j b o) :
    ∃ a', (opEff o s).allocs i = some a' ∧ a'.base = b ∧ a'.bytes j = a.bytes j := by
  cases o with
  | read => exact ⟨a, ha, hb, rfl⟩
  | write ac t w =>
    show ∃ a', (s.write ac w).allocs i = some a' ∧ _
    rw [write_allocs]
    split
    · rename_i hi
      rcases ho with ho | ho
      · exact absurd hi.symm ho
      · refine ⟨a.write (ac.addr - a.base) ac.len w, by rw [ha]; simp, hb, ?_⟩
        exact Machine.Alloc.write_bytes_out a w (by rw [hb]; exact ho)
    · exact ⟨a, ha, hb, rfl⟩
  | dealloc id au =>
    show ∃ a', (s.dealloc id).allocs i = some a' ∧ _
    rw [dealloc_allocs]
    split
    · exact ⟨{ a with live := false }, by rw [ha]; simp, hb, rfl⟩
    · exact ⟨a, ha, hb, rfl⟩
  | alloc sp b' sz al fa =>
    have hi : i ≠ s.next := fun e => by rw [e, hwf s.next (Nat.le_refl _)] at ha; cases ha
    show ∃ a', (s.alloc sp b' sz al fa).allocs i = some a' ∧ _
    rw [alloc_allocs, ite_eq_right hi]
    exact ⟨a, ha, hb, rfl⟩

/-- A sequence of `ok` effects each avoiding byte `j` of a registered allocation `i` of base `b`
keeps that byte (§13 ¶3, §16 ¶2, §16 ¶3, §17 ¶3). -/
theorem run_bytes {i j b : Nat} :
    ∀ (os : List (Machine.Op Ty)) (s : Machine.State) (a : Machine.Alloc), Machine.WF s →
      s.allocs i = some a → a.base = b → (∀ o ∈ os, Avoids i j b o) →
      ((run s os).allocs i).map (·.bytes j) = some (a.bytes j)
  | [], _, a, _, ha, _, _ => by simp [run, ha]
  | o :: os, _, a, hwf, ha, hb, hav => by
    obtain ⟨a', ha', hb', hj⟩ := opEff_bytes hwf ha hb (hav o (List.mem_cons_self ..))
    rw [← hj]
    exact run_bytes os _ a' (wf_opEff hwf o) ha' hb' fun o' h => hav o' (List.mem_cons_of_mem _ h)

/-- The write of the range of leaf `l'` through its access in a state where allocation `i` has
base `b` avoids byte `j` of `i` when that range does not contain `j` (§16 ¶2, §82.2). -/
theorem avoids_leafAcc {s : Machine.State} {L : Layout} {i j b l' : Nat} (hb : baseOf s i = b)
    (h : (L l').alloc = i → ¬ ((L l').off ≤ j ∧ j < (L l').off + (L l').len)) (t : Ty)
    (w : Nat → UInt8 × Option Nat) : Avoids i j b (.write (leafAcc s L .write l') t w) := by
  show (L l').alloc ≠ i ∨ ¬ (leafAddr s L l' - b ≤ j ∧ j < leafAddr s L l' - b + (L l').len)
  by_cases hi : (L l').alloc = i
  · refine .inr ?_
    simp only [leafAddr]
    rw [hi, hb, Nat.add_sub_cancel_left]
    exact h hi
  · exact .inl hi

/-- The writes of `writeOps` (§82.2, §67, §68, §65) avoid byte `j` of allocation `i` when no
written range contains it. -/
theorem writeOps_avoids {s : Machine.State} {L : Layout} {ty : Nat → Ty}
    {w : Nat → Nat → UInt8 × Option Nat} {ls : List Nat} {i j b : Nat} (hb : baseOf s i = b)
    (h : ∀ l' ∈ ls, (L l').alloc = i → ¬ ((L l').off ≤ j ∧ j < (L l').off + (L l').len)) :
    ∀ o ∈ writeOps s L ty w ls, Avoids i j b o := by
  intro o ho
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 ho
  exact avoids_leafAcc hb (h l' hl') _ _

/-- The copies of `copyOps` (§82.3, §63) avoid byte `j` of allocation `i` when no destination
range contains it. -/
theorem copyOps_avoids {L : Layout} {ty : Nat → Ty} {i j b : Nat} :
    ∀ (s : Machine.State) (ps : List (Nat × Nat)), baseOf s i = b →
      (∀ p ∈ ps, (L p.2).alloc = i → ¬ ((L p.2).off ≤ j ∧ j < (L p.2).off + (L p.2).len)) →
      ∀ o ∈ copyOps L ty s ps, Avoids i j b o
  | _, [], _, _, _, h => nomatch h
  | s, (l, l') :: ps, hb, hd, o, ho => by
    rcases List.mem_cons.1 ho with rfl | ho
    · trivial
    rcases List.mem_cons.1 ho with rfl | ho
    · exact avoids_leafAcc hb (hd _ (List.mem_cons_self ..)) _ _
    · exact copyOps_avoids _ ps (by rw [baseOf_write]; exact hb)
        (fun p hp => hd p (List.mem_cons_of_mem _ hp)) o ho

/-- The creations of `allocOps` (§82.4, §72, §71) write nothing. -/
theorem allocOps_avoids {pl : Placement} {g : Nat → Geom} {rtok : Nat → Nat} {n i j b : Nat} :
    ∀ (s : Machine.State) (is : List Nat), ∀ o ∈ allocOps (Ty := Ty) pl g rtok n s is,
      Avoids i j b o
  | _, [], _, h => nomatch h
  | _, _ :: is, o, h => by
    rcases List.mem_cons.1 h with rfl | h
    · trivial
    · exact allocOps_avoids _ is o h

end Bytes

/-! ## S3: a realized kernel step (§21, §82) -/

/-- **S3** (§21; §43, §50, §51, §54, §57, §60–§75, §82.2–§82.5; form of
`pinned_address_stable`): for every kernel step realized by `opsOf`, under `Repr` and `KInv`
before the step, if `o` is an observation before and after the step, then for every ordinary leaf
`l` (not `K.SharedMutable`, §68.1) of the footprint of `o`:
1. the allocation of `l` is live after the raw operations of the step;
2. every abstract byte of the range of `l` is the same before and after.
A region declared susceptible to external modification (§21) has no predicate in `K`: external
modification is outside the sequential kernel, and this theorem says nothing about it. -/
theorem observation_bytes_stable {Ty : Type} {k : K} {π : Params Ty} {op : KOp} {s3 s3' : S3}
    {s2 : Machine.State} (hR : Repr π.L π.rtok s3 s2) (hk : KInv s3) (h : OpStep k op s3 s3')
    {o l : Nat} (ho : Observation s3 o) (ho' : Observation s3' o) (hl : l ∈ s3.afp o)
    (hord : ¬ k.SharedMutable l) :
    LiveAlloc (run s2 (opsOf π op s3 s2)) (π.L l).alloc ∧
      ∀ n, n < (π.L l).len →
        ((run s2 (opsOf π op s3 s2)).allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n)) =
          (s2.allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n)) := by
  have hw := hk.1
  have hnd := hk.2.1.2.2
  have hnm := observation_excludes_modify hk.2.1.1.1 hk.2.1.1.2.1 ho hl
  have hnr : ∀ {q}, HasRight s3 .modify q → l ∉ footprint s3.P q :=
    observation_no_modify_right hk.2.1.1.1 hk.2.1.1.2.1 ho hl
  obtain ⟨y, hy, ya, -⟩ := ho
  have hly : l ∈ y.footprint := by rwa [afp_of hy] at hl
  obtain ⟨hlt, hlf⟩ := hw.footprints o y hy l hly
  have hu : s3.Usable l := Decidable.byContradiction fun hu =>
    hnd o y hy ya l hu l (mem_footprint.2 ⟨hlt, hlf, hlt, .inl rfl⟩) hly
  obtain ⟨a0, ha0, hla0, -⟩ := hR.leaf_live hw hlt hlf hu
  have hwf := hR.adm.wf
  have hbase : baseOf s2 (π.L l).alloc = a0.base := baseOf_of ha0
  have hdisj : ∀ n, n < (π.L l).len → ∀ l', l' < s3.P.length → isLeaf s3.P l' → l' ≠ l →
      (π.L l').alloc = (π.L l).alloc →
        ¬ ((π.L l').off ≤ (π.L l).off + n ∧ (π.L l).off + n < (π.L l').off + (π.L l').len) :=
    fun n hn l' hl' hlf' hne he ⟨h1, h2⟩ =>
      hR.layout.disjoint l' l hl' hlt hlf' hlf hne he _ h1 h2 (Nat.le_add_right _ _) (by omega)
  have hnod : (∀ o' ∈ opsOf π op s3 s2, NoDealloc o') →
      LiveAlloc (run s2 (opsOf π op s3 s2)) (π.L l).alloc :=
    fun hn => live_run _ _ hwf hn ⟨a0, ha0, hla0⟩
  suffices H : LiveAlloc (run s2 (opsOf π op s3 s2)) (π.L l).alloc ∧
      ∀ n, n < (π.L l).len → ∀ o' ∈ opsOf π op s3 s2,
        Avoids (π.L l).alloc ((π.L l).off + n) a0.base o' by
    refine ⟨H.1, fun n hn => ?_⟩
    rw [run_bytes _ _ a0 hwf ha0 rfl (H.2 n hn), ha0]
    rfl
  cases op with
  | transfer src dst =>
    obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 h
    refine ⟨hnod (copyOps_noDealloc _ _ _ _), fun n hn => copyOps_avoids _ _ hbase ?_⟩
    rintro ⟨l₀, l'⟩ hp
    obtain ⟨hl₀, hc⟩ := mem_transferPairs.1 hp
    have hl' := corr_leaf hw hpre.dstUsable.lt hpre.sameShape hl₀ hc
    obtain ⟨hl'P, hl'f, -⟩ := mem_footprint.1 hl'
    exact hdisj n hn l' hl'P hl'f fun e => hnr hpre.dstRight (e ▸ hl')
  | enter =>
    exact ⟨hnod (allocOps_noDealloc _ _ _ _ _ _), fun _ _ => allocOps_avoids _ _⟩
  | exit =>
    have hk' := exit_preserves hk h
    obtain ⟨hpre, rfl⟩ := Guarded.ok_iff.1 h
    obtain ⟨y', hy', ya', -⟩ := ho'
    obtain ⟨y'', hy'', -, hfp, -⟩ := kstep_akeep (OpStep.kstep (op := .exit) h) o y hy
    rw [hy'] at hy''; cases hy''
    have hF : s3.F ≠ [] := fun e => hpre.hasCaller (by rw [e]; rfl)
    have hpw : (exitRoots s3).Pairwise (fun r r' => (π.L r).alloc ≠ (π.L r').alloc) :=
      ((range_pairwise _).filter _).imp_of_mem fun {r r'} hr hr' hlt =>
        hR.inj r r' (mem_exitRoots.1 hr).1 (mem_exitRoots.1 hr').1 (Nat.ne_of_lt hlt)
    have hlv : ∀ r ∈ exitRoots s3, AllocP s2 (π.L r).alloc
        fun a => a.live = true ∧ a.freeAuth = some (π.rtok r) := fun r hr =>
      (hR.live r (mem_exitRoots.1 hr).1 (exitRoots_dies hw hF hr).1).and
        (hR.tokens r (mem_exitRoots.1 hr).1)
    obtain ⟨-, hkeep, -⟩ := deallocOps_run (Ty := Ty) (C := fun _ _ => True)
      (ObR := ⟨fun _ _ _ => True, fun _ _ _ => True⟩)
      (ObW := ⟨fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (fun _ => trivial) _ s2 hpw hlv
    refine ⟨⟨a0, ?_, hla0⟩, fun _ _ o' ho' => ?_⟩
    · change (run s2 (deallocOps (Ty := Ty) π.L π.rtok (exitRoots s3))).allocs _ = _
      rw [hkeep _ fun r hr e => ?_, ha0]
      have hfp' := hR.leaf_of_alloc hw hlt hlf (mem_exitRoots.1 hr).1 e.symm
      have hdn : ¬ (exitEff s3).Usable r :=
        fun hu' => (exitRoots_dies hw hF hr).2
          ((S3.Usable.congr (s := { s3 with F := s3.F.tail }) (s' := exitEff s3) rfl rfl rfl).1 hu')
      exact hk'.2.1.2.2 o y' hy' ya' r hdn l hfp' (hfp ▸ hly)
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 ho'
      trivial
  | read =>
    refine ⟨hnod fun o' ho' => ?_, fun _ _ o' ho' => ?_⟩ <;>
      · obtain ⟨_, -, rfl⟩ := List.mem_map.1 ho'
        trivial
  | write a ls w =>
    obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 h
    refine ⟨hnod (writeOps_noDealloc _ _ _ _ _), fun n hn => writeOps_avoids hbase ?_⟩
    intro l' hl'
    obtain ⟨hl'P, hl'f, -⟩ := leaf_of_leafOfUsable hw (hpre.usable l' hl')
    exact hdisj n hn l' hl'P hl'f fun e => hnm a (e ▸ hpre.effectiveModify l' hl')
  | writeShared a ls w =>
    obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 h
    refine ⟨hnod (writeOps_noDealloc _ _ _ _ _), fun n hn => writeOps_avoids hbase ?_⟩
    intro l' hl'
    obtain ⟨hl'P, hl'f, -⟩ := leaf_of_leafOfUsable hw (hpre.usable l' hl')
    exact hdisj n hn l' hl'P hl'f fun e => hord (e ▸ hpre.shared l' hl')
  | free p auth =>
    obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 h
    have hrt := (free_usable hw hnd hpre).1
    refine ⟨⟨a0, ?_, hla0⟩, fun _ _ o' ho' => ?_⟩
    · show (s2.dealloc (π.L p).alloc).allocs _ = _
      rw [dealloc_allocs, ite_eq_right fun e => hnr hpre.right (hR.leaf_of_alloc hw hlt hlf hrt e),
        ha0]
    · rcases List.mem_singleton.1 ho' with rfl
      trivial
  | alloc =>
    exact ⟨hnod (allocOps_noDealloc _ _ _ _ _ _), fun _ _ => allocOps_avoids _ _⟩
  | store a p =>
    obtain ⟨hpre, -⟩ := Guarded.ok_iff.1 h
    refine ⟨hnod (writeOps_noDealloc _ _ _ _ _), fun n hn => writeOps_avoids hbase ?_⟩
    intro l' hl'
    rcases List.mem_singleton.1 hl' with rfl
    have hpf : l' ∈ footprint s3.P l' :=
      mem_footprint.2 ⟨hpre.usable.lt, hpre.leaf, hpre.usable.lt, .inl rfl⟩
    exact hdisj n hn l' hpre.usable.lt hpre.leaf fun e => hnr hpre.right (e ▸ hpf)
  | derive => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | split => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | release => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | depend => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | pin => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | unpin => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩
  | endUse => exact ⟨hnod (fun _ h => nomatch h), fun _ _ _ h => nomatch h⟩

/-! ## S4: a realized sequence of kernel steps (§21, §82) -/

/-- The first state of a kernel sequence (§57, §58; `KPath`) is its first listed state, or its last
state when the sequence is empty. -/
theorem kpath_first {k : K} {s s' : S3} {t : List (KOp × S3)} (hp : KPath k s t s')
    {P : S3 → Prop} (ht : ∀ q ∈ t, P q.2) (h' : P s') : P s := by
  cases hp with
  | nil => exact h'
  | cons _ _ => exact ht _ (List.mem_cons_self ..)

/-- **S4** (§21; §57, §82 preamble, §82.2–§82.5): for a sequence of kernel steps realized in the
memory machine (`ktrace`) under `ParamsOK` and the obligations of its steps (`KObl`), from a state
in `Repr`, with `KInv` in every state a step starts from: if `o` is an observation in every state
of the sequence, then every abstract byte of the range of every ordinary leaf `l` (not
`K.SharedMutable`, §68.1) of the footprint of `o` is the same at the start and at the end. -/
theorem observation_bytes_stable_path {Ty : Type} {k : K} {C : Nat → Nat → Prop}
    {ObR : Machine.ReadOblSpec Ty} {ObW : Machine.WriteOblSpec Ty} {π : Params Ty}
    (hπ : ParamsOK C π) {s3 s3' : S3} {t : List (KOp × S3)} (hp : KPath k s3 t s3') {o l : Nat}
    (hord : ¬ k.SharedMutable l) :
    ∀ {s2 : Machine.State}, Repr π.L π.rtok s3 s2 → KObl k C ObR ObW π t s2 →
      (∀ q ∈ t, KInv q.2) → (∀ q ∈ t, Observation q.2 o) → Observation s3' o →
      l ∈ s3.afp o → ∀ n, n < (π.L l).len →
        ((run s2 (ktrace π t s2)).allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n)) =
          (s2.allocs (π.L l).alloc).map (·.bytes ((π.L l).off + n)) := by
  induction hp with
  | nil => intro _ _ _ _ _ _ _ _ _; rfl
  | cons h hp' ih =>
    intro s2 hR hob hinv hobs hobs' hl n hn
    have hk := hinv _ (List.mem_cons_self ..)
    obtain ⟨hob₁, hob₂⟩ := hob
    obtain ⟨-, hR₁⟩ := r6 hπ hR hk.1 hk.2.1.2.2 h hob₁
    have ho₁ := kpath_first (P := fun q => Observation q o) hp'
      (fun q hq => hobs q (List.mem_cons_of_mem _ hq)) hobs'
    obtain ⟨-, hst⟩ :=
      observation_bytes_stable hR hk h (hobs _ (List.mem_cons_self ..)) ho₁ hl hord
    have ih' := ih hR₁ hob₂ (fun q hq => hinv q (List.mem_cons_of_mem _ hq))
      (fun q hq => hobs q (List.mem_cons_of_mem _ hq)) hobs' (afp_kstep h.kstep hl) n hn
    simp only [ktrace]
    rw [run_append]
    exact ih'.trans (hst n hn)

end Ern.MemoryModel.Stability
