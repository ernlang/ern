import Ern.ControlFlow.Lineage
import Ern.ControlFlow.Delivery
import Ern.ControlFlow.Safe

/-!
# Control flow corpus: a frame on a quiet state (test module)

What the verified functions of the witnesses say of a state, without a name of the machine of their callers (B4.3):

* `Calm`: the invariants of the kernel, an empty library, and a state that stores no authority, owns no storage by a place, and has neither dependency nor pin;
* `Grip`: an authority that a frame holds on a leaf, without active derivative. It gives the legality of the operations of the fragment on this leaf;
* `calm_step`: these operations keep a state calm.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Quiet

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts}

/-! ## Quiet states -/

/-- No authority is stored, no storage is owned by a place, and there is neither dependency nor pin. -/
structure Quiet (S : SC) : Prop where
  held : ∀ (j : Nat) (y : Authority), S.A[j]? = some y → ∃ g, y.holder = .frame g
  owned : ∀ (q : Nat) (pl : Place), S.P[q]? = some pl → ∃ g, pl.owner = .frame g
  deps : ∀ q, S.D q = []
  pins : S.pins = []

theorem Quiet.plain {S : SC} (h : Quiet S) (x : Nat) : Plain S x where
  holds j y hy _ q hq := by obtain ⟨g, hg⟩ := h.held j y hy; rw [hg] at hq; cases hq
  owns q _ pl r hpl ho := by obtain ⟨g, hg⟩ := h.owned q pl hpl; rw [hg] at ho; cases ho
  deps r _ := h.deps r

theorem Quiet.pin {S : SC} (h : Quiet S) (l : Nat) : S.flat.pin l = false := by
  unfold S3.pin; rw [show S.flat.pins = [] from h.pins]; rfl

/-- The invariants of the kernel, an empty library, and a quiet state. -/
structure Calm (st : Shared) : Prop where
  kernel : KInvCA st.S
  lib : st.L = ⟨[], []⟩
  quiet : Quiet st.S

/-- The operations of the fragment. -/
def Tame : Demand Θ → Prop
  | .value _ _ | .pure _ _ | .readV _ _ | .write _ _ _ | .observe _ _ _ | .derive _ _ _ | .release _ | .transfer _ _ _ _ | .enter _ _ | .bootEnter _ _ | .bootDerive _ _ _ | .exit | .bootExit => True
  | _ => False

theorem succ_kernel (hdd : DDSound Θ.ks.toK) {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hk : KInvCA st.S) (hs : Succ c d st o w st') :
    KInvCA st'.S := ControlFlow.lrun_kInvCA hdd (succ_trace hs).restricted.run hk

theorem calm_step (hdd : DDSound Θ.ks.toK) {c : Nat} {d : Demand Θ} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (h : Calm st) (hs : Succ c d st o w st') (ht : Tame d) :
    Calm st' := by
  refine ⟨succ_kernel hdd h.kernel hs, ?_, ?_⟩
  · obtain ⟨-, -, -, rfl⟩ := succ_effect hs; cases d <;> first | exact h.lib | exact ht.elim
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h.quiet
  have enter : ∀ (ps : List Nat) (ls : LocalShape), Quiet (enterEffC st.S c ps ls) := by
    intro ps ls
    refine ⟨fun j y hy => ?_, fun q pl hq => ?_, fun q => ?_, h₄⟩
    · replace hy : (mapI (fun j y => if j ∈ ps then { y with holder := .frame st.S.nF } else y) 0 st.S.A ++ _)[j]? = some y := hy
      rcases Nat.lt_or_ge j st.S.A.length with hj | hj
      · rw [List.getElem?_append_left (by rw [length_mapI]; exact hj), getElem?_mapI] at hy
        obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
        split
        · exact ⟨_, rfl⟩
        · exact h₁ j z hz
      · rw [List.getElem?_append_right (by rw [length_mapI]; exact hj)] at hy
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hy)
        refine ⟨st.S.nF, ?_⟩
        unfold shapeOwner LocalShape.toShape
        cases hi : ls[i]? <;> simp [List.getElem?_map, hi] <;> rfl
    · replace hq : (st.S.P ++ _)[q]? = some pl := hq
      rcases Nat.lt_or_ge q st.S.P.length with hj | hj
      · rw [List.getElem?_append_left hj] at hq; exact h₂ q pl hq
      · rw [List.getElem?_append_right hj] at hq
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hq)
        refine ⟨st.S.nF, ?_⟩
        show shapeOwner _ _ i = _
        unfold shapeOwner LocalShape.toShape
        cases hi : ls[i]? <;> simp [List.getElem?_map, hi] <;> rfl
    · show (if st.S.P.length ≤ q then [] else st.S.D q) = []
      split
      · rfl
      · exact h₃ q
  have exit : Quiet (exitEffC st.S c) := by
    refine ⟨fun j y hy => ?_, h₂, fun q => ?_, h₄⟩
    · replace hy : (mapI (exitG (st.S.view c) (st.S.view c).F.tail) 0 st.S.A)[j]? = some y := hy
      rw [getElem?_mapI] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨g, hg⟩ := h₁ j z hz
      refine ⟨g, ?_⟩
      unfold exitG; split
      · split <;> exact hg
      · exact hg
    · show (st.S.D q).map _ = []
      rw [h₃ q]; rfl
  have derive : ∀ (a : Nat) (r : List Nat) (m : Mode), Quiet (st.S.set (deriveEff (st.S.view c) a r m)) := by
    intro a r m
    refine ⟨fun j y hy => ?_, h₂, h₃, h₄⟩
    replace hy : (st.S.A ++ [⟨m, some a, r, .frame (st.S.view c).top, true⟩])[j]? = some y := hy
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hy; exact h₁ j y hy
    · rw [List.getElem?_append_right hj] at hy
      rw [List.mem_singleton.1 (List.mem_of_getElem? hy)]; exact ⟨_, rfl⟩
  cases d with
  | enter ps s => exact enter _ _
  | bootEnter ps ls => exact enter _ _
  | exit | bootExit => exact exit
  | derive a p m => exact derive _ _ _
  | bootDerive a r m => exact derive _ _ _
  | value | pure | readV | observe => exact ⟨h₁, h₂, h₃, h₄⟩
  | write a p vs => exact ⟨h₁, h₂, h₃, h₄⟩
  | release a =>
    show Quiet (st.S.set (releaseEff (st.S.view c) a))
    unfold releaseEff
    split
    · rename_i x hx
      refine ⟨fun j y hy => ?_, h₂, fun q => ?_, h₄⟩
      · replace hy : (st.S.A.set a { x with active := false })[j]? = some y := hy
        rw [List.getElem?_set] at hy
        split at hy
        · split at hy
          · cases hy; exact h₁ a x hx
          · cases hy
        · exact h₁ j y hy
      · show (if x.holder = .place q then _ else st.S.D q) = []
        obtain ⟨g, hg⟩ := h₁ a x hx
        rw [hg, ite_eq_right (by nofun)]; exact h₃ q
    · exact ⟨h₁, h₂, h₃, h₄⟩
  | transfer a src a' dst =>
    refine ⟨fun j y hy => ?_, fun q pl hq => ?_, fun q => ?_, h₄⟩
    · replace hy : (st.S.A.map fun y => if heldIn st.S.P src y.holder then { y with holder := mvTo st.S.P src dst y.holder } else y)[j]? = some y := hy
      rw [List.getElem?_map] at hy
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
      obtain ⟨g, hg⟩ := h₁ j z hz
      exact ⟨g, by split <;> simp [hg, mvTo]⟩
    · replace hq : (st.S.P.map fun pl => if heldIn st.S.P src pl.owner then { pl with owner := mvTo st.S.P src dst pl.owner } else pl)[q]? = some pl := hq
      rw [List.getElem?_map] at hq
      obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hq
      obtain ⟨g, hg⟩ := h₂ q z hz
      exact ⟨g, by split <;> simp [hg, mvTo]⟩
    · show (if partOf st.S.P q src then [] else st.S.D q ++ movedTo (st.S.view c) src dst q) = []
      split
      · rfl
      · rw [h₃ q, List.nil_append]
        unfold movedTo
        exact List.eq_nil_iff_forall_not_mem.2 fun x hx => by
          obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 hx
          rw [show (st.S.view c).D r = [] from h₃ r] at hr; cases hr
  | _ => exact ht.elim

/-! ## The authority of a frame on a leaf -/

/-- The place `p` has one leaf, itself. -/
def Cell (S : SC) (p : Nat) : Prop := region S p = [p]

/-- The frame `f` holds the active authority `a`, of own mode `m`, on the leaf `p`, and no active authority derives from it directly. -/
structure Grip (S : SC) (f a : Nat) (m : Mode) (p : Nat) : Prop where
  get : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = m ∧ y.holder = .frame f ∧ p ∈ y.footprint
  idle : ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.active = true → z.origin ≠ some a

section
variable {S : SC} {st : Shared} {c f a p : Nat} {m : Mode}

theorem Cell.lt (h : Cell S p) : p < S.P.length := (mem_footprint.1 (by rw [show footprint S.P p = [p] from h]; exact .head _ : p ∈ footprint S.P p)).1

theorem Cell.leaf (h : Cell S p) : isLeaf S.P p := (mem_footprint.1 (by rw [show footprint S.P p = [p] from h]; exact .head _ : p ∈ footprint S.P p)).2.1

theorem cell_of_leaf (hl : isLeaf S.P p) (hlt : p < S.P.length) : Cell S p := footprint_leaf hl hlt

theorem Cell.mem (h : Cell S p) {l : Nat} : l ∈ region S p ↔ l = p := by rw [show region S p = [p] from h]; simp

/-- An active authority has no active descendant if it has no active child: the origin of an active authority is active (S1 §51). -/
theorem Grip.clear (h : Grip S f a m p) (hk : KInvCA S) : ∀ (n j : Nat) (z : Authority), j < n → S.A[j]? = some z → z.active = true → a ∉ S.flat.ancs j
  | 0, _, _, hj, _, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, z, hj, hz, za => fun hm => by
    obtain ⟨o, ho, hlt, hx⟩ := mem_chain hm
    have hzo : z.origin = some o := by simpa [S3.org, show S.flat.A[j]? = some z from hz] using ho
    rcases hx with rfl | hx
    · exact h.idle j z hz za hzo
    · obtain ⟨x, hx', -, -, hxa⟩ := hk.1.2.1.1.2.1 j z o hz hzo
      exact h.clear hk n o x (by omega) hx' (hxa za) hx

theorem Grip.eff (h : Grip S f a m p) (hk : KInvCA S) : effective S.flat a p = some m := by
  obtain ⟨y, hy, ya, ym, -, yp⟩ := h.get
  have : descModes S.flat a p = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
    obtain ⟨j, z, hz, za, -, hj, -⟩ := mem_descModes.1 hx
    exact h.clear hk (j + 1) j z (Nat.lt_succ_self _) hz za hj
  rw [effective_eq (show S.flat.A[a]? = some y from hy) ya yp, this, ym]; rfl

theorem Grip.exercised (h : Grip S f a m p) (ht : (S.view c).top = f) {m' : Mode} (hm : m'.le m) : (S.view c).ExercisableAt a m' := by
  obtain ⟨y, hy, ya, ym, yh, -⟩ := h.get
  exact .base hy ya (by rw [ym]; exact hm) (by rw [yh, ht])

theorem Grip.usable (h : Grip S f a m p) (hk : KInvCA S) (hc : Cell S p) : S.flat.Usable p := by
  obtain ⟨y, hy, ya, -, -, yp⟩ := h.get
  exact Decidable.byContradiction fun hn => hk.1.2.1.2.2 a y hy ya p hn p (by rw [show footprint S.flat.P p = [p] from hc]; exact .head _) yp

theorem Grip.right (h : Grip S f a m p) (hk : KInvCA S) (ht : (S.view c).top = f) (hc : Cell S p) {m' : Mode} (hm : m'.le m) : HasRight (S.view c) m' p := by
  obtain ⟨y, hy, -⟩ := h.get
  refine ⟨a, List.mem_range.2 (lt_of_getElem? hy), h.exercised ht hm, fun l hl => ?_⟩
  rw [hc.mem.1 hl, show effective (S.view c) a p = _ from h.eff hk]; exact hm

/-- An exclusive authority is alone on its leaf. -/
theorem Grip.alone (h : Grip S f a .modify p) (hk : KInvCA S) {b : Nat} (hb : b ≠ a) : effective S.flat b p = none :=
  effective_exclusive hk.1.2.1.1.1 (Ne.symm hb) (h.eff hk)

theorem live_of_top (ht : (S.view c).top = f) (hf : f ∈ S.frames) : S.Live c := Decidable.byContradiction fun hn => by
  rw [SC.view_top_dead hn] at ht; exact SC.noFrame_not_mem (ht ▸ hf)

theorem usable_view (ht : (S.view c).top = f) (hf : f ∈ S.frames) {q : Nat} (h : S.flat.Usable q) : (S.view c).Usable q :=
  (usable_mem_congr (t := S.flat) (F' := (S.view c).F) fun _ => SC.mem_view_F (live_of_top ht hf)).2 h

/-- The frame can read the leaf (S1 §66; B1.4.2–5). -/
theorem read_legal (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a m p) (hi : st.S.I p = .init)
    (ho : Ordinary Θ p) (hv : OptP (st.V p) (fun v => Θ.Valid p v) False) : Legal c (.readV a p : Demand Θ) st := by
  have hu := h.usable hs.kernel hc
  have hpre : KPre c (.readV a p : Demand Θ) st := by
    refine ⟨fun l hl => ⟨p, List.mem_range.2 hc.lt, usable_view ht hf hu, hl⟩, fun l hl => by rw [hc.mem.1 hl]; exact hi, h.exercised ht (by cases m <;> decide), fun l hl => ?_,
      fun l _ q _ _ x hx => ?_⟩
    · rw [hc.mem.1 hl, show effective (st.S.view c) a p = _ from h.eff hs.kernel]; nofun
    · rw [show (st.S.view c).D q = [] from hs.quiet.deps q] at hx; cases hx
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hu, fun l hl hsy => absurd hsy (by rw [hc.mem.1 hl]; exact ho.2), fun l hl hat => absurd hat (by rw [hc.mem.1 hl]; exact ho.1),
    fun l hl _ => by rw [hc.mem.1 hl]; exact hv⟩

/-- The frame can write the leaf that it holds exclusively (S1 §67; B1.4.2–5). -/
theorem write_legal (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a .modify p) {v : Nat} (hv : Θ.Valid p v)
    (hsy : Θ.ks.SharedDiscipline p ≠ some .synchronized) : Legal c (.write a p [v] : Demand Θ) st := by
  have hu := h.usable hs.kernel hc
  have hpre : KPre c (.write a p [v] : Demand Θ) st := by
    refine ⟨fun l hl => ⟨p, List.mem_range.2 hc.lt, usable_view ht hf hu, hl⟩, h.exercised ht (by decide), fun l hl => ?_, fun l hl b _ hb => ?_, fun l _ q _ _ x hx => ?_⟩
    · rw [hc.mem.1 hl]; exact h.eff hs.kernel
    · rw [hc.mem.1 hl]; exact h.alone hs.kernel hb
    · rw [show (st.S.view c).D q = [] from hs.quiet.deps q] at hx; cases hx
  refine ⟨hpre, encap_of_no_entry hs.lib hpre, hu, fun l hl hs' => absurd hs' (by rw [hc.mem.1 hl]; exact hsy), by rw [show region st.S p = [p] from hc]; rfl, fun l hl v' h' => ?_, ?_⟩
  · rw [show region st.S p = [p] from hc] at h'
    rw [hc.mem.1 hl] at h' ⊢
    simp [assoc] at h'; exact h' ▸ hv
  · intro l _ _ b _ hb
    obtain ⟨y, hy, -, -, yh⟩ := hb
    obtain ⟨g, hg⟩ := hs.quiet.held b y hy
    rw [hg] at yh; cases yh

/-- The frame can observe the Atomic leaf (S2 C37; B1.4.6–8). -/
theorem observe_legal (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a m p) (hi : st.S.I p = .init)
    (hsh : Θ.ks.SharedMutable p) (hat : ∃ sz al, Θ.ks.SharedDiscipline p = some (.atomic sz al)) (hz : ¬ ZeroAtomic Θ.ks p) {ord : MemOrder} (hord : LoadOrderOK ord) :
    Legal c (.observe a p ord : Demand Θ) st := by
  have hu := h.usable hs.kernel hc
  have hpre : KPre c (.observe a p ord : Demand Θ) st := by
    show OptP (unitOf (region st.S p)) _ False
    rw [show region st.S p = [p] from hc]
    refine ⟨⟨fun l hl => ⟨p, List.mem_range.2 hc.lt, usable_view ht hf hu, ?_⟩, fun l hl => by rw [List.mem_singleton.1 hl]; exact hi, h.exercised ht (by cases m <;> decide), fun l hl => ?_,
      fun l _ q _ _ x hx => ?_⟩, hsh, hat, hz, hord⟩
    · rw [List.mem_singleton.1 hl]; exact hc.mem.2 rfl
    · rw [List.mem_singleton.1 hl, show effective (st.S.view c) a p = _ from h.eff hs.kernel]; nofun
    · rw [show (st.S.view c).D q = [] from hs.quiet.deps q] at hx; cases hx
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hu⟩

/-- The frame can derive from its authority (S1 §60). -/
theorem derive_legal (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) (hc : Cell st.S p) (h : Grip st.S f a m p) {m' : Mode} (hm : m'.le m) :
    Legal c (.derive a p m' : Demand Θ) st := by
  have hk := hs.kernel
  have hu := h.usable hk hc
  obtain ⟨y, hy, ya, ym, yh, yp⟩ := h.get
  have hact : st.S.flat.Active a := ⟨y, hy, ya⟩
  have hpre : KPre c (.derive a p m' : Demand Θ) st := by
    refine ⟨hact, h.exercised ht hm, I2.ancs_active hk.1.2.1.1.2.1 hact, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_, fun b hb => ?_, ?_⟩
    · rw [hc.mem.1 hl]; exact ⟨hc.lt, hc.leaf⟩
    · rw [hc.mem.1 hl]; unfold S3.afp; rw [show (st.S.view c).A[a]? = some y from hy]; exact yp
    · rw [hc.mem.1 hl, show effective (st.S.view c) a p = _ from h.eff hk]; exact hm
    · show OptP (st.S.A[b]?) _ True
      cases hz : st.S.A[b]? with
      | none => trivial
      | some z =>
        intro za hna ⟨l, hl, zl⟩
        rw [hc.mem.1 hl] at zl
        have hne : b ≠ a := fun e => hna (e ▸ .head _)
        obtain ⟨h₁, h₂⟩ := hk.1.2.1.1.1 b a z y p hne hz hy za ya zl yp (fun h' => hna (.tail _ h')) (h.clear hk (b + 1) b z (Nat.lt_succ_self _) hz za)
        rw [ym] at h₂; subst h₂
        exact ⟨h₁, by cases m' <;> simp_all [Mode.le]⟩
    · rw [ht]; exact (SC.mem_view_F (live_of_top ht hf)).2 hf
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hu⟩

end

/-! ## The public effect of an activation -/

/-- What a state has in common with the state `st₀` before the O6 of the current activation of `c`, which has yielded `ps` (B4.3, "Prefix effects"; B4.6.3): the callers are
suspended with their stacks; the old places are the same; the authorities that are not yielded are the same, with their holders and their origins; the yielded ones have changed
their holder only; what is new belongs to the current frame, and derives from what it has; and the leaves outside `T` keep their initialization and their content. -/
structure Since (Θ : Contracts) (st₀ : Shared) (c : Nat) (ps : List Nat) (T : Nat → Prop) (st : Shared) : Prop where
  calm : Calm st
  stack : st.S.stk c = st₀.S.nF :: st₀.S.stk c
  others : ∀ d, d ≠ c → st.S.stk d = st₀.S.stk d
  next : st₀.S.nF < st.S.nF
  grown : Extends st₀.S.P st.S.P
  places : ∀ q < st₀.S.P.length, st.S.P[q]? = st₀.S.P[q]?
  fresh : ∀ (q : Nat) (pl : Place), st₀.S.P.length ≤ q → st.S.P[q]? = some pl → ∃ g, pl.owner = .frame g ∧ st₀.S.nF ≤ g
  dead : ∀ q < st₀.S.P.length, st.S.dead q = st₀.S.dead q
  auths : st₀.S.A.length ≤ st.S.A.length
  old : ∀ j < st₀.S.A.length, j ∉ ps → st.S.A[j]? = st₀.S.A[j]?
  ceded : ∀ j ∈ ps, ∃ y, st₀.S.A[j]? = some y ∧ st.S.A[j]? = some { y with holder := .frame st₀.S.nF }
  news : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st.S.A[j]? = some y → (∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o) ∧
    (y.active = true → y.holder = .frame st₀.S.nF)
  cells : ∀ l < st₀.S.P.length, isLeaf st₀.S.P l → st₀.S.flat.Usable l → ¬ T l → st.S.I l = st₀.S.I l ∧ (Ordinary Θ l → st.V l = st₀.V l)

/-- The public effect of a completed call (B4.3, "Outcome relations"; B4.5.4): the stacks are those of before; the old places and the authorities that were not yielded are the
same; the yielded ones are extinguished; nothing new is active nor usable; and the leaves outside `T` keep their initialization and their content. It names no private place. -/
structure Settled (Θ : Contracts) (st₀ : Shared) (c : Nat) (ps : List Nat) (T : Nat → Prop) (st : Shared) : Prop where
  calm : Calm st
  stack : ∀ d, st.S.stk d = st₀.S.stk d
  next : st₀.S.nF ≤ st.S.nF
  grown : Extends st₀.S.P st.S.P
  places : ∀ q < st₀.S.P.length, st.S.P[q]? = st₀.S.P[q]?
  fresh : ∀ (q : Nat) (pl : Place), st₀.S.P.length ≤ q → st.S.P[q]? = some pl → ∃ g, pl.owner = .frame g ∧ st₀.S.nF ≤ g
  dead : ∀ q < st₀.S.P.length, st.S.dead q = st₀.S.dead q
  auths : st₀.S.A.length ≤ st.S.A.length
  old : ∀ j < st₀.S.A.length, j ∉ ps → st.S.A[j]? = st₀.S.A[j]?
  ceded : ∀ j ∈ ps, ∃ y y', st₀.S.A[j]? = some y ∧ st.S.A[j]? = some y' ∧ y'.active = false ∧ y'.origin = y.origin
  news : ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st.S.A[j]? = some y → (∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o) ∧ y.active = false
  cells : ∀ l < st₀.S.P.length, isLeaf st₀.S.P l → st₀.S.flat.Usable l → ¬ T l → st.S.I l = st₀.S.I l ∧ (Ordinary Θ l → st.V l = st₀.V l)

/-- In a quiet state a place is usable when its owner is a live frame. -/
theorem Quiet.usable {S : SC} (h : Quiet S) {q : Nat} : S.flat.Usable q ↔ ∃ pl g, S.P[q]? = some pl ∧ S.dead q = false ∧ pl.owner = .frame g ∧ g ∈ S.frames := by
  constructor
  · intro hu
    cases hu with
    | frame h₁ h₂ h₃ h₄ => exact ⟨_, _, h₁, h₂, h₃, h₄⟩
    | place h₁ _ h₃ _ => obtain ⟨g, hg⟩ := h.owned _ _ h₁; rw [hg] at h₃; cases h₃
  · rintro ⟨pl, g, h₁, h₂, h₃, h₄⟩; exact .frame h₁ h₂ h₃ h₄

section
variable {st₀ st st' : Shared} {c : Nat} {ps : List Nat} {T : Nat → Prop}

theorem Since.frames (h : Since Θ st₀ c ps T st) {g : Nat} : g ∈ st.S.frames ↔ g = st₀.S.nF ∨ g ∈ st₀.S.frames := by
  rw [SC.mem_frames, SC.mem_frames]
  constructor
  · rintro ⟨d, hd⟩
    by_cases hc : d = c
    · subst hc; rw [h.stack] at hd
      rcases List.mem_cons.1 hd with h | h
      · exact .inl h
      · exact .inr ⟨_, h⟩
    · rw [h.others d hc] at hd; exact .inr ⟨d, hd⟩
  · rintro (rfl | ⟨d, hd⟩)
    · exact ⟨c, by rw [h.stack]; exact .head _⟩
    · by_cases hc : d = c
      · subst hc; exact ⟨d, by rw [h.stack]; exact .tail _ hd⟩
      · exact ⟨d, by rw [h.others d hc]; exact hd⟩

theorem Since.top (h : Since Θ st₀ c ps T st) : (st.S.view c).top = st₀.S.nF := SC.view_top h.stack

theorem Settled.frames (h : Settled Θ st₀ c ps T st) {g : Nat} : g ∈ st.S.frames ↔ g ∈ st₀.S.frames := by
  rw [SC.mem_frames, SC.mem_frames]
  exact ⟨fun ⟨d, hd⟩ => ⟨d, by rw [← h.stack]; exact hd⟩, fun ⟨d, hd⟩ => ⟨d, by rw [h.stack]; exact hd⟩⟩

theorem Since.usable (h : Since Θ st₀ c ps T st) (h₀ : Quiet st₀.S) {q : Nat} (hu : st₀.S.flat.Usable q) : st.S.flat.Usable q := by
  obtain ⟨pl, g, h₁, h₂, h₃, h₄⟩ := h₀.usable.1 hu
  have hq := lt_of_getElem? h₁
  exact h.calm.quiet.usable.2 ⟨pl, g, by rw [h.places q hq]; exact h₁, by rw [h.dead q hq]; exact h₂, h₃, h.frames.2 (.inr h₄)⟩

theorem Settled.usable (h : Settled Θ st₀ c ps T st) (h₀ : Quiet st₀.S) {q : Nat} (hu : st₀.S.flat.Usable q) : st.S.flat.Usable q := by
  obtain ⟨pl, g, h₁, h₂, h₃, h₄⟩ := h₀.usable.1 hu
  have hq := lt_of_getElem? h₁
  exact h.calm.quiet.usable.2 ⟨pl, g, by rw [h.places q hq]; exact h₁, by rw [h.dead q hq]; exact h₂, h₃, h.frames.2 h₄⟩

/-- The operations of a plan of the fragment, without the frames. -/
def Local? : Demand Θ → Prop
  | .value _ _ | .pure _ _ | .readV _ _ | .write _ _ _ | .observe _ _ _ | .derive _ _ _ | .release _ | .transfer _ _ _ _ => True
  | _ => False

/-- What such an operation leaves, on a quiet state: the frames, the places and their deaths; the authorities, but the one that it derives or releases. -/
theorem local_effect {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hq : Quiet st.S) (hs : Succ c d st o w st') (hd : Local? d) :
    st'.S.nF = st.S.nF ∧ st'.S.P = st.S.P ∧ st'.S.dead = st.S.dead ∧ (∀ d, st'.S.stk d = st.S.stk d) ∧
      ((∀ a p m, d ≠ .derive a p m) → (∀ a, d ≠ .release a) → st'.S.A = st.S.A) := by
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  cases d with
  | value | pure | readV | observe => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | write a p vs => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  | derive a p m => exact ⟨rfl, rfl, rfl, fun _ => rfl, fun h => absurd rfl (h a p m)⟩
  | release a =>
    have : ∀ s : S3, (releaseEff s a).nF = s.nF ∧ (releaseEff s a).P = s.P ∧ (releaseEff s a).dead = s.dead := fun s => by unfold releaseEff; split <;> exact ⟨rfl, rfl, rfl⟩
    obtain ⟨h₁, h₂, h₃⟩ := this (st.S.view c)
    exact ⟨h₁, h₂, h₃, fun _ => rfl, fun _ h => absurd rfl (h a)⟩
  | transfer a src a' dst =>
    refine ⟨rfl, ?_, rfl, fun _ => rfl, fun _ _ => ?_⟩
    · show st.S.P.map _ = st.S.P
      conv => rhs; rw [← List.map_id st.S.P]
      refine List.map_congr_left fun pl hpl => ?_
      obtain ⟨q, hq'⟩ := List.getElem?_of_mem hpl
      obtain ⟨g, hg⟩ := hq.owned q pl hq'
      simp [hg, heldIn]
    · show st.S.A.map _ = st.S.A
      conv => rhs; rw [← List.map_id st.S.A]
      refine List.map_congr_left fun y hy => ?_
      obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
      obtain ⟨g, hg⟩ := hq.held j y hj
      simp [hg, heldIn]
  | _ => exact hd.elim

/-- An operation of the activation keeps the relation, if it acts on no old leaf outside `T`, and derives from and releases only what the activation has (B4.3). -/
theorem since_step (hdd : DDSound Θ.ks.toK) (h₀ : Quiet st₀.S) (h : Since Θ st₀ c ps T st) {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} (hs : Succ c d st o w st') (hd : Local? d)
    (hact : ∀ l < st₀.S.P.length, ActsOn st.S d l → T l) (hder : ∀ a p m, d = .derive a p m → a ∈ ps ∨ st₀.S.A.length ≤ a) (hrel : ∀ a, d = .release a → st₀.S.A.length ≤ a) :
    Since Θ st₀ c ps T st' := by
  have ht : Tame d := by cases d <;> first | trivial | exact hd.elim
  have hc := calm_step hdd h.calm hs ht
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := local_effect h.calm.quiet hs hd
  have hA : st.S.A.length ≤ st'.S.A.length ∧ (∀ j < st₀.S.A.length, st'.S.A[j]? = st.S.A[j]?) ∧ ∀ (j : Nat) (y : Authority), st₀.S.A.length ≤ j → st'.S.A[j]? = some y →
      (∀ o, y.origin = some o → o ∈ ps ∨ st₀.S.A.length ≤ o) ∧ (y.active = true → y.holder = .frame st₀.S.nF) := by
    by_cases h₁ : ∃ a p m, d = .derive a p m
    · obtain ⟨a, p, m, rfl⟩ := h₁
      obtain ⟨-, -, -, rfl⟩ := succ_effect hs
      have e : ∀ j : Nat, (effect c (.derive a p m : Demand Θ) o st).S.A[j]? = (st.S.A ++ [⟨m, some a, region st.S p, .frame (st.S.view c).top, true⟩])[j]? := fun _ => rfl
      refine ⟨by show _ ≤ (st.S.A ++ _).length; simp, fun j hj => by rw [e, List.getElem?_append_left (Nat.lt_of_lt_of_le hj h.auths)], fun j y hj hy => ?_⟩
      rw [e] at hy
      rcases Nat.lt_or_ge j st.S.A.length with hlt | hge
      · rw [List.getElem?_append_left hlt] at hy; exact h.news j y hj hy
      · rw [List.getElem?_append_right hge] at hy
        rw [List.mem_singleton.1 (List.mem_of_getElem? hy)]
        exact ⟨fun o ho => by cases ho; exact hder a p m rfl, fun _ => congrArg _ h.top⟩
    · by_cases h₂ : ∃ a, d = .release a
      · obtain ⟨a, rfl⟩ := h₂
        have ha := hrel a rfl
        obtain ⟨-, -, -, rfl⟩ := succ_effect hs
        have e : (effect c (.release a : Demand Θ) o st).S.A = match st.S.A[a]? with | some x => st.S.A.set a { x with active := false } | none => st.S.A := by
          show (releaseEff (st.S.view c) a).A = _
          unfold releaseEff
          show S3.A (match st.S.A[a]? with | some x => _ | none => _) = _
          cases st.S.A[a]? <;> rfl
        cases hx : st.S.A[a]? with
        | none => rw [hx] at e; rw [e]; exact ⟨Nat.le_refl _, fun _ _ => rfl, h.news⟩
        | some x =>
          rw [hx] at e
          rw [e]
          refine ⟨by simp, fun j hj => by rw [List.getElem?_set_ne (by omega)], fun j y hj hy => ?_⟩
          rw [List.getElem?_set] at hy
          split at hy
          · subst a
            split at hy
            · cases hy; exact ⟨(h.news j x hj hx).1, nofun⟩
            · cases hy
          · exact h.news j y hj hy
      · rw [e₅ (fun a p m e => h₁ ⟨a, p, m, e⟩) fun a e => h₂ ⟨a, e⟩]; exact ⟨Nat.le_refl _, fun _ _ => rfl, h.news⟩
  refine ⟨hc, (e₄ c).trans h.stack, fun d hd => (e₄ d).trans (h.others d hd), by rw [e₁]; exact h.next, by rw [e₂]; exact h.grown, by rw [e₂]; exact h.places, by rw [e₂]; exact h.fresh,
    by rw [e₃]; exact h.dead, Nat.le_trans h.auths hA.1, fun j hj hp => (hA.2.1 j hj).trans (h.old j hj hp), fun j hj => ?_, hA.2.2, fun l hl hlf hu hT => ?_⟩
  · obtain ⟨y, hy, hy'⟩ := h.ceded j hj
    exact ⟨y, hy, (hA.2.1 j (lt_of_getElem? hy)).trans hy'⟩
  · obtain ⟨g₁, g₂⟩ := h.cells l hl hlf hu hT
    have hu' : st'.S.flat.Usable l := by
      have := (h.usable h₀ hu)
      obtain ⟨pl, g, k₁, k₂, k₃, k₄⟩ := h.calm.quiet.usable.1 this
      refine hc.quiet.usable.2 ⟨pl, g, by rw [e₂]; exact k₁, by rw [e₃]; exact k₂, k₃, ?_⟩
      obtain ⟨d, hd⟩ := SC.mem_frames.1 k₄
      exact SC.mem_frames.2 ⟨d, by rw [e₄]; exact hd⟩
    obtain ⟨i₁, i₂, -⟩ := untouched_step h.calm.kernel hs (Nat.lt_of_lt_of_le hl h.grown.len) ((h.grown.leaf hl).2 hlf) hu' fun ha => hT (hact l hl ha)
    exact ⟨i₁.trans g₁, fun ho => (i₂ ho).trans (g₂ ho)⟩

/-- A nested call keeps the relation (B4.3; B4.6.2), by its public effect alone, if it has yielded only what the activation has made and touches no old leaf outside `T`. -/
theorem since_call (h₀ : Quiet st₀.S) (h : Since Θ st₀ c ps T st) {ps' : List Nat} {T' : Nat → Prop} (h' : Settled Θ st c ps' T' st') (hp : ∀ j ∈ ps', st₀.S.A.length ≤ j)
    (hT : ∀ l < st₀.S.P.length, T' l → T l) : Since Θ st₀ c ps T st' := by
  have hlt : ∀ {j}, j < st₀.S.A.length → j ∉ ps' := fun hj hm => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hj (hp _ hm))
  refine ⟨h'.calm, (h'.stack c).trans h.stack, fun d hd => (h'.stack d).trans (h.others d hd), Nat.lt_of_lt_of_le h.next h'.next, h.grown.trans h'.grown,
    fun q hq => (h'.places q (Nat.lt_of_lt_of_le hq h.grown.len)).trans (h.places q hq), fun q pl hq hpl => ?_,
    fun q hq => (h'.dead q (Nat.lt_of_lt_of_le hq h.grown.len)).trans (h.dead q hq), Nat.le_trans h.auths h'.auths,
    fun j hj hn => (h'.old j (Nat.lt_of_lt_of_le hj h.auths) (hlt hj)).trans (h.old j hj hn), fun j hj => ?_, fun j y hj hy => ?_, fun l hl hlf hu hn => ?_⟩
  · rcases Nat.lt_or_ge q st.S.P.length with hq' | hq'
    · rw [h'.places q hq'] at hpl; exact h.fresh q pl hq hpl
    · obtain ⟨g, h₁, h₂⟩ := h'.fresh q pl hq' hpl
      exact ⟨g, h₁, Nat.le_trans (Nat.le_of_lt h.next) h₂⟩
  · obtain ⟨y, hy, hy'⟩ := h.ceded j hj
    exact ⟨y, hy, (h'.old j (lt_of_getElem? hy') (hlt (lt_of_getElem? hy))).trans hy'⟩
  · rcases Nat.lt_or_ge j st.S.A.length with hj' | hj'
    · by_cases hm : j ∈ ps'
      · obtain ⟨z, z', hz, hz', za, zo⟩ := h'.ceded j hm
        cases hy.symm.trans hz'
        exact ⟨fun o ho => (h.news j z hj hz).1 o (zo ▸ ho), fun h => by rw [za] at h; cases h⟩
      · rw [h'.old j hj' hm] at hy; exact h.news j y hj hy
    · obtain ⟨h₁, h₂⟩ := h'.news j y hj' hy
      refine ⟨fun o ho => ?_, fun h => by rw [h₂] at h; cases h⟩
      rcases h₁ o ho with h' | h'
      · exact .inr (hp o h')
      · exact .inr (Nat.le_trans h.auths h')
  · obtain ⟨g₁, g₂⟩ := h.cells l hl hlf hu hn
    obtain ⟨i₁, i₂⟩ := h'.cells l (Nat.lt_of_lt_of_le hl h.grown.len) ((h.grown.leaf hl).2 hlf) (h.usable h₀ hu) fun ht => hn (hT l hl ht)
    exact ⟨i₁.trans g₁, fun ho => (i₂ ho).trans (g₂ ho)⟩

/-- The entry of a frame starts the relation (S1 §72; B4.5.1). -/
theorem since_entered {ls : LocalShape} (hc : Calm st) (hpre : EnterPreC st₀.S c ps ls) (hg : Extends st₀.S.P st.S.P)
    (hstk' : ∀ d, st.S.stk d = if d = c then st₀.S.nF :: st₀.S.stk c else st₀.S.stk d) (hS : st.S = enterEffC st₀.S c ps ls) (hV : st.V = st₀.V) :
    Since Θ st₀ c ps (fun _ => False) st := by
  have he := enterEffC_effect hpre
  rw [← hS] at he
  have hP : st.S.P = st₀.S.P ++ (List.range ls.toShape.length).map fun i =>
      ⟨(ls.toShape[i]?).bind (·.1), shapeOwner ls.toShape (.frame st₀.S.nF) i, ((ls.toShape[i]?).map (·.2.2)).getD 0⟩ := by rw [hS]; rfl
  refine ⟨hc, by rw [hstk']; simp, fun d hd => by rw [hstk']; simp [hd], ?_, hg, fun q hq => by rw [hP, List.getElem?_append_left hq], fun q pl hq hpl => ?_, fun q hq => ?_, ?_, he.others,
    he.yielded, fun j y hj hy => ?_, fun l hl _ _ _ => ⟨?_, fun _ => by rw [hV]⟩⟩
  · rw [he.frame]; omega
  · rw [hP, List.getElem?_append_right hq] at hpl
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hpl)
    refine ⟨st₀.S.nF, ?_, Nat.le_refl _⟩
    show shapeOwner _ _ i = _
    unfold shapeOwner LocalShape.toShape
    cases hi : ls[i]? <;> simp [List.getElem?_map, hi]
  · rw [hS]; show (if st₀.S.P.length ≤ q then false else st₀.S.dead q) = _
    exact ite_eq_right (by omega)
  · rw [he.auths]; omega
  · obtain ⟨-, h₂, h₃, -⟩ := he.roots j y hj hy
    exact ⟨fun o ho => (by rw [h₂] at ho; cases ho), fun _ => h₃⟩
  · rw [hS]; show (if st₀.S.P.length ≤ l then .uninit else st₀.S.I l) = _
    exact ite_eq_right (by omega)

/-- The O6 of a call starts the relation (S1 §72; B4.5.1). -/
theorem since_enter (hdd : DDSound Θ.ks.toK) (h₀ : Calm st₀) {s : UnitShape} {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.enter ps s : Demand Θ) st₀ o w st) :
    Since Θ st₀ c ps (fun _ => False) st :=
  since_entered (calm_step hdd h₀ hs trivial) (kout_ok hs.1 hs.2.2.1).1 (succ_extends hs) (succ_stk h₀.kernel hs).2 (by rw [(succ_effect hs).2.2.2]; rfl) (by rw [(succ_effect hs).2.2.2]; rfl)

/-- The yielded authorities are the origin of no active one. -/
def Idle (S : SC) (ps : List Nat) : Prop := ∀ p ∈ ps, ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.active = true → z.origin ≠ some p

/-- The O7 of an activation is legal (S1 §73; B4.6.1, step 4), whatever it has done in the fragment. -/
theorem since_exit_legal (h₀ : Calm st₀) (h : Since Θ st₀ c ps T st) (hi : Idle st₀.S ps) (hc : st₀.S.stk c ≠ []) (hpin : ∀ l, ¬ Θ.ks.toK.Pinned l)
    (hend : ∀ q, Θ.EndAdmissible ⟨c, st⟩ (partAt st q) .exit) : Legal c (.exit : Demand Θ) st := by
  obtain ⟨g, rest, hgr⟩ : ∃ g rest, st₀.S.stk c = g :: rest := by
    cases hs : st₀.S.stk c with
    | nil => exact absurd hs hc
    | cons g r => exact ⟨g, r, rfl⟩
  have hk := h.calm.kernel
  have hstk : st.S.stk c = st₀.S.nF :: g :: rest := by rw [h.stack, hgr]
  have hlive : st.S.Live c := SC.live_of_stk (by rw [hstk]; nofun)
  have hpop := exitEffC_pop hk.1.1.1.nodup (c := c) (s := st.S) (by rw [hstk]; nofun)
  rw [hstk] at hpop
  have htail : ∀ {h}, h ∈ (st.S.view c).F.tail ↔ h ∈ st.S.frames ∧ h ≠ st₀.S.nF := fun {h} =>
    (ReparentAux.Pop.view_tail hk.1.1.1.nodup hpop).trans (ReparentAux.Pop.mem_frames hk.1.1.1.nodup hpop)
  refine exit_legal hk h.calm.lib hstk (last_of_greatest fun g hg => ?_) (fun j z e hz za zo zh hne => ?_) (fun q _ _ l _ => ⟨h.calm.quiet.pin l, hpin l⟩) fun q _ _ => hend q
  · rcases h.frames.1 hg with rfl | hg
    · exact Nat.le_refl _
    · exact Nat.le_of_lt (h₀.kernel.1.1.1.bound g hg)
  · -- the origin of an authority of a caller survives
    have hj : j < st₀.S.A.length ∧ j ∉ ps := by
      refine ⟨Nat.lt_of_not_le fun hge => ?_, fun hm => ?_⟩
      · have := (h.news j z hge hz).2 za; rw [zh] at this; exact hne (Holder.frame.inj this)
      · obtain ⟨y, -, hy'⟩ := h.ceded j hm
        rw [hz] at hy'; cases hy'; exact hne (Holder.frame.inj zh).symm
    have hz₀ : st₀.S.A[j]? = some z := (h.old j hj.1 hj.2).symm.trans hz
    cases ho : z.origin with
    | none => exact absurd ho zo
    | some o =>
      have hlt : o < j := h₀.kernel.1.1.2.origins j z o hz₀ ho
      obtain ⟨x, hx, -, -, hxa⟩ := h₀.kernel.1.2.1.1.2.1 j z o hz₀ ho
      have hop : o ∉ ps := fun hm => hi o hm j z hz₀ za ho
      have hx' : st.S.A[o]? = some x := (h.old o (Nat.lt_trans hlt hj.1) hop).trans hx
      refine ⟨o, ?_, ?_⟩
      · show o ∈ chain st.S.flat.org j
        rw [chain_cons (show st.S.flat.org j = some o by simp [S3.org, show st.S.flat.A[j]? = some z from hz, ho]) hlt]; exact .head _
      · unfold Survives
        rw [show (st.S.view c).A[o]? = some x from hx']
        refine ⟨hxa za, ?_⟩
        obtain ⟨g', hg'⟩ := h₀.quiet.held o x hx
        have hlive' := h₀.kernel.1.1.2.holders o x hx (hxa za)
        rw [hg'] at hlive' ⊢
        exact htail.2 ⟨h.frames.2 (.inr hlive'), fun e => Nat.lt_irrefl _ (e ▸ h₀.kernel.1.1.1.bound g' hlive')⟩

/-- **The public effect of the O7** (S1 §73; B4.5.4; B4.6.1, step 5): what the activation has made is extinguished, and the rest is as it was. -/
theorem settled_exit (hdd : DDSound Θ.ks.toK) (h₀ : Calm st₀) (h : Since Θ st₀ c ps T st) (hi : Idle st₀.S ps) {o : Obs} {w : Edge × Option LVal}
    (hs : Succ c (.exit : Demand Θ) st o w st') : Settled Θ st₀ c ps T st' := by
  have hc := calm_step hdd h.calm hs trivial
  obtain ⟨hne, hstk⟩ : (st.S.stk c).tail ≠ [] ∧ ∀ d, st'.S.stk d = if d = c then (st.S.stk c).tail else st.S.stk d := succ_stk h.calm.kernel hs
  have hk := h.calm.kernel
  have hstk₀ : ∀ d, st'.S.stk d = st₀.S.stk d := fun d => by
    rw [hstk]; split
    · rename_i hd; subst hd; rw [h.stack]; rfl
    · rename_i hd; exact h.others d hd
  have hframes : ∀ {g}, g ∈ st'.S.frames ↔ g ∈ st₀.S.frames := fun {g} => by
    rw [SC.mem_frames, SC.mem_frames]; exact ⟨fun ⟨d, hd⟩ => ⟨d, by rw [← hstk₀]; exact hd⟩, fun ⟨d, hd⟩ => ⟨d, by rw [hstk₀]; exact hd⟩⟩
  have hpop := exitEffC_pop hk.1.1.1.nodup hne
  have htail : ∀ {h'}, h' ∈ (st.S.view c).F.tail ↔ h' ∈ st.S.frames ∧ h' ≠ st₀.S.nF := fun {h'} => by
    have h₁ := ReparentAux.Pop.view_tail (y := h') hk.1.1.1.nodup hpop
    have h₂ := ReparentAux.Pop.mem_frames (y := h') hk.1.1.1.nodup hpop
    rw [h.stack] at h₂
    exact h₁.trans h₂
  have hg := succ_extends hs
  have hs' := hs
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have hA : ∀ j, (effect c (.exit : Demand Θ) o st).S.A[j]? = (st.S.A[j]?).map (exitG (st.S.view c) (st.S.view c).F.tail j) := fun j => by
    show (mapI _ 0 st.S.A)[j]? = _
    rw [getElem?_mapI, Nat.zero_add]
  -- what the ended frame holds is extinguished
  have ended : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → (y.active = true → y.holder = .frame st₀.S.nF) →
      (exitG (st.S.view c) (st.S.view c).F.tail j y).active = false ∧ (exitG (st.S.view c) (st.S.view c).F.tail j y).origin = y.origin := by
    intro j y hy hh
    have : ¬ Survives (st.S.view c) (st.S.view c).F.tail j := fun hsv => by
      unfold Survives at hsv
      rw [show (st.S.view c).A[j]? = some y from hy] at hsv
      obtain ⟨ya, hl⟩ := hsv
      rw [hh ya] at hl
      exact (htail.1 hl).2 rfl
    unfold exitG; rw [ite_eq_right this]; exact ⟨rfl, rfl⟩
  refine ⟨hc, hstk₀, ?_, h.grown.trans hg, h.places, h.fresh, h.dead, ?_, fun j hj hp => ?_, fun j hj => ?_, fun j y hj hy => ?_, fun l hl hlf hu hT => ?_⟩
  · show st₀.S.nF ≤ st.S.nF; exact Nat.le_of_lt h.next
  · show _ ≤ (mapI _ 0 st.S.A).length; rw [length_mapI]; exact h.auths
  · rw [hA, h.old j hj hp]
    cases hz : st₀.S.A[j]? with
    | none => rfl
    | some z =>
      have hz' : st.S.A[j]? = some z := (h.old j hj hp).trans hz
      obtain ⟨g', hg'⟩ := h₀.quiet.held j z hz
      show some (exitG _ _ j z) = some z
      congr 1
      by_cases za : z.active = true
      · have hl := h₀.kernel.1.1.2.holders j z hz za
        rw [hg'] at hl
        have surv : ∀ {i : Nat} {x : Authority} {g : Nat}, st.S.A[i]? = some x → x.active = true → x.holder = .frame g → g ∈ st₀.S.frames →
            Survives (st.S.view c) (st.S.view c).F.tail i := fun {i x g} hx xa xh hg => by
          unfold Survives
          rw [show (st.S.view c).A[i]? = some x from hx]
          refine ⟨xa, ?_⟩
          rw [xh]
          exact htail.2 ⟨h.frames.2 (.inr hg), fun e => Nat.lt_irrefl _ (e ▸ h₀.kernel.1.1.1.bound g hg)⟩
        unfold exitG
        rw [ite_eq_left (surv hz' za hg' hl)]
        cases ho : z.origin with
        | none => rfl
        | some o₁ =>
          have hlt : o₁ < j := h₀.kernel.1.1.2.origins j z o₁ hz ho
          obtain ⟨x, hx, -, -, hxa⟩ := h₀.kernel.1.2.1.1.2.1 j z o₁ hz ho
          have hop : o₁ ∉ ps := fun hm => hi o₁ hm j z hz za ho
          have hx' : st.S.A[o₁]? = some x := (h.old o₁ (Nat.lt_trans hlt hj) hop).trans hx
          obtain ⟨g₁, hg₁⟩ := h₀.quiet.held o₁ x hx
          have hl₁ := h₀.kernel.1.1.2.holders o₁ x hx (hxa za)
          rw [hg₁] at hl₁
          have hanc : (st.S.view c).ancs j = o₁ :: (st.S.view c).ancs o₁ :=
            chain_cons (show (st.S.view c).org j = some o₁ by simp [S3.org, show (st.S.view c).A[j]? = some z from hz', ho]) hlt
          have hf : firstSurv (st.S.view c) (st.S.view c).F.tail ((st.S.view c).ancs j) = some o₁ := by
            unfold firstSurv; rw [hanc, List.find?_cons, decide_eq_true (surv hx' (hxa za) hg₁ hl₁)]
          simp only [hf]
          rw [← ho]
      · have : ¬ Survives (st.S.view c) (st.S.view c).F.tail j := fun hsv => by
          unfold Survives at hsv
          rw [show (st.S.view c).A[j]? = some z from hz'] at hsv
          exact za hsv.1
        unfold exitG; rw [ite_eq_right this]
        cases z; simp_all
  · obtain ⟨y, hy, hy'⟩ := h.ceded j hj
    obtain ⟨e₁, e₂⟩ := ended j _ hy' fun _ => rfl
    exact ⟨y, _, hy, by rw [hA, hy']; rfl, e₁, e₂⟩
  · rw [hA] at hy
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 hy
    obtain ⟨n₁, n₂⟩ := h.news j z hj hz
    obtain ⟨e₁, e₂⟩ := ended j z hz n₂
    exact ⟨fun o ho => n₁ o (e₂ ▸ ho), e₁⟩
  · obtain ⟨g₁, g₂⟩ := h.cells l hl hlf hu hT
    have hu' : (effect c (.exit : Demand Θ) o st).S.flat.Usable l := by
      obtain ⟨pl, g, k₁, k₂, k₃, k₄⟩ := h₀.quiet.usable.1 hu
      exact hc.quiet.usable.2 ⟨pl, g, (h.places l hl).trans k₁, (h.dead l hl).trans k₂, k₃, hframes.2 k₄⟩
    obtain ⟨i₁, i₂, -⟩ := untouched_step hk hs' (Nat.lt_of_lt_of_le hl h.grown.len) ((h.grown.leaf hl).2 hlf) hu' id
    exact ⟨i₁.trans g₁, fun ho => (i₂ ho).trans (g₂ ho)⟩

/-! ## What a frame keeps of its authorities -/

/-- The frame `f` holds the active authority `a`, of own mode `m`, on the leaf `p`, and its active direct derivatives are among `L`. -/
structure Lent (S : SC) (f a : Nat) (m : Mode) (p : Nat) (L : List Nat) : Prop where
  get : ∃ y, S.A[a]? = some y ∧ y.active = true ∧ y.mode = m ∧ y.holder = .frame f ∧ p ∈ y.footprint
  lent : ∀ (j : Nat) (z : Authority), S.A[j]? = some z → z.active = true → z.origin = some a → j ∈ L

variable {S S' : SC} {f a p r D : Nat} {m : Mode} {L : List Nat}

theorem Lent.grip (h : Lent S f a m p []) : Grip S f a m p := ⟨h.get, fun j z hz za ho => nomatch h.lent j z hz za ho⟩

theorem Grip.lent (h : Grip S f a m p) : Lent S f a m p [] := ⟨h.get, fun j z hz za ho => absurd ho (h.idle j z hz za)⟩

theorem Grip.same (h : Grip S f a m p) (e : S'.A = S.A) : Grip S' f a m p := ⟨by rw [e]; exact h.get, by rw [e]; exact h.idle⟩

/-- A derivation adds the authority `S.A.length`, held by the current frame, from `a` on the leaf `p` (S1 §60). -/
theorem grip_derive (hk : KInvCA st.S) {o : Obs} {w : Edge × Option LVal} {m' : Mode} (hs : Succ c (.derive a p m' : Demand Θ) st o w st') (hc : Cell st.S p) (hf : (st.S.view c).top = f) :
    w = (.normal, some (.desig st.S.A.length p)) ∧ Grip st'.S f st.S.A.length m' p := by
  have hlt : a < st.S.A.length := by obtain ⟨y, hy, -⟩ := (kout_ok hs.1 hs.2.2.1).1.active; exact lt_of_getElem? hy
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  have e : ∀ j : Nat, (effect c (.derive a p m' : Demand Θ) o st).S.A[j]? = (st.S.A ++ [⟨m', some a, region st.S p, .frame (st.S.view c).top, true⟩])[j]? := fun _ => rfl
  refine ⟨rfl, ⟨⟨m', some a, region st.S p, .frame (st.S.view c).top, true⟩, by rw [e]; simp, rfl, rfl, congrArg _ hf, hc.mem.2 rfl⟩, fun j z hz za ho => ?_⟩
  rw [e] at hz
  rcases Nat.lt_or_ge j st.S.A.length with hj | hj
  · rw [List.getElem?_append_left hj] at hz
    have := hk.1.1.2.origins j z _ hz ho; omega
  · rw [List.getElem?_append_right hj] at hz
    rw [List.mem_singleton.1 (List.mem_of_getElem? hz)] at ho
    cases ho; omega

/-- The other authorities of the frame are as they were, and the source has one more derivative. -/
theorem lent_derive {b q x : Nat} {o : Obs} {w : Edge × Option LVal} {m' : Mode} (hs : Succ c (.derive b q m' : Demand Θ) st o w st') (h : Lent st.S f a m x L) :
    Lent st'.S f a m x (st.S.A.length :: L) ∧ (a ≠ b → Lent st'.S f a m x L) := by
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  have e : ∀ j : Nat, (effect c (.derive b q m' : Demand Θ) o st).S.A[j]? = (st.S.A ++ [⟨m', some b, region st.S q, .frame (st.S.view c).top, true⟩])[j]? := fun _ => rfl
  obtain ⟨y, hy, hy'⟩ := h.get
  have hget : ∃ y, (effect c (.derive b q m' : Demand Θ) o st).S.A[a]? = some y ∧ y.active = true ∧ y.mode = m ∧ y.holder = .frame f ∧ x ∈ y.footprint :=
    ⟨y, by rw [e, List.getElem?_append_left (lt_of_getElem? hy)]; exact hy, hy'⟩
  have old : ∀ (j : Nat) (z : Authority), (effect c (.derive b q m' : Demand Θ) o st).S.A[j]? = some z → z.active = true → z.origin = some a → j ∈ L ∨ (j = st.S.A.length ∧ a = b) := by
    intro j z hz za ho
    rw [e] at hz
    rcases Nat.lt_or_ge j st.S.A.length with hj | hj
    · rw [List.getElem?_append_left hj] at hz; exact .inl (h.lent j z hz za ho)
    · have hj' : j = st.S.A.length := by have := lt_of_getElem? hz; simp at this; omega
      rw [List.getElem?_append_right hj] at hz
      rw [List.mem_singleton.1 (List.mem_of_getElem? hz)] at ho
      cases ho; exact .inr ⟨hj', rfl⟩
  refine ⟨⟨hget, fun j z hz za ho => ?_⟩, fun hne => ⟨hget, fun j z hz za ho => ?_⟩⟩
  · rcases old j z hz za ho with h | ⟨h, -⟩
    · exact .tail _ h
    · exact h ▸ .head _
  · rcases old j z hz za ho with h | ⟨-, h⟩
    · exact h
    · exact absurd h hne

/-- After a call the frame has its authorities again, without the derivatives that it has yielded (S1 §73; B4.5.4). -/
theorem lent_settled {ps' : List Nat} {T' : Nat → Prop} (h : Lent st.S f a m p L) (hs : Settled Θ st c ps' T' st') (ha : a ∉ ps') : Lent st'.S f a m p (L.filter (· ∉ ps')) := by
  obtain ⟨y, hy, hy'⟩ := h.get
  have hlt := lt_of_getElem? hy
  refine ⟨⟨y, (hs.old a hlt ha).trans hy, hy'⟩, fun j z hz za ho => ?_⟩
  rcases Nat.lt_or_ge j st.S.A.length with hj | hj
  · by_cases hm : j ∈ ps'
    · obtain ⟨_, z', -, hz', hza, -⟩ := hs.ceded j hm
      rw [hz] at hz'; cases hz'; rw [za] at hza; cases hza
    · rw [hs.old j hj hm] at hz
      exact List.mem_filter.2 ⟨h.lent j z hz za ho, by simpa using hm⟩
  · have := (hs.news j z hj hz).2; rw [za] at this; cases this

/-- The result authority of the frame is untouched by a nested call that has not yielded it (B4.6.2–3), by the public effect of this call. -/
theorem destined_settled {ps' : List Nat} {T' : Nat → Prop} (h : Destined st.S r f D) (hs : Settled Θ st c ps' T' st') (hr : r ∉ ps') : Destined st'.S r f D := by
  obtain ⟨ls, ⟨y, hy, hy'⟩, hls⟩ := h.auth
  have hlt := lt_of_getElem? hy
  have hreg : region st'.S D = region st.S D := hs.grown.region_eq h.place
  refine ⟨⟨ls, ⟨y, (hs.old r hlt hr).trans hy, hy'⟩, fun l => by rw [hreg]; exact hls l⟩, fun j z hz ho => ?_, Nat.lt_of_lt_of_le h.place hs.grown.len⟩
  rcases Nat.lt_or_ge j st.S.A.length with hj | hj
  · by_cases hm : j ∈ ps'
    · obtain ⟨x, z', hx, hz', -, hzo⟩ := hs.ceded j hm
      rw [hz] at hz'; cases hz'; exact h.childless j x hx (hzo ▸ ho)
    · rw [hs.old j hj hm] at hz; exact h.childless j z hz ho
  · rcases (hs.news j z hj hz).1 r ho with h | h
    · exact hr h
    · omega

/-- The places of the frame are untouched too. -/
theorem lodged_settled {ps' : List Nat} {T' : Nat → Prop} (h : Lodged st.S f a p) (hs : Settled Θ st c ps' T' st') (ha : a ∉ ps') : Lodged st'.S f a p := by
  obtain ⟨⟨pl, hpl, h₁, h₂⟩, hal, ⟨y, hy, h₃⟩⟩ := h
  have hp := lt_of_getElem? hpl
  refine ⟨⟨pl, (hs.places p hp).trans hpl, h₁, h₂⟩, (hs.dead p hp).trans hal, ⟨y, (hs.old a (lt_of_getElem? hy) ha).trans hy, ?_⟩⟩
  rw [show region st'.S p = region st.S p from hs.grown.region_eq hp]; exact h₃

theorem Cell.grown {S S' : SC} (h : Cell S p) (hg : Extends S.P S'.P) : Cell S' p := (hg.region_eq h.lt).trans h

/-- The disciplined use of an authority that the frame holds itself (B4.6.2): its route is empty, and it is not the result authority. -/
theorem disciplined_one {X : Type} {k : Ask Θ X} {env : Env} (hk : KInvCA S) (hc : Cell S p) (h : Grip S f a m p) (ht : (S.view c).top = f) {m' : Mode} (hm : m'.le m)
    (hn : k.needs env = some [.access a [p] m']) (hr : a ≠ r) (hcite : ∀ d, k.request env = some (.core d) → ¬ d.Cites r) : Disciplined r (S.view c) env k [[]] := by
  refine ⟨[⟨.access a [p] m', []⟩], by unfold Ask.uses; rw [hn]; rfl, fun d hd => ⟨fun u hu => ?_, fun u hu => ?_, hcite d hd⟩⟩
  · rw [List.mem_singleton.1 hu]
    obtain ⟨y, hy, ya, ym, yh, -⟩ := h.get
    refine ⟨.base hy ya (by rw [ym]; exact hm) (by rw [yh, ht]), fun q hq l hl => ?_⟩
    rw [List.mem_singleton.1 hq] at hl
    rw [hc.mem.1 hl, show effective (S.view c) a p = _ from h.eff hk]; exact hm
  · rw [List.mem_singleton.1 hu]
    intro hm'; exact hr (List.mem_singleton.1 hm').symm

/-! ## The leaves of a frame -/

theorem local_grip (h : Local S f a p) (hc : Cell S p) : Grip S f a .modify p := by
  obtain ⟨y, hy, ya, -, ym, yh, yl⟩ := h.root
  exact ⟨⟨y, hy, ya, ym, yh, (yl p).2 (hc.mem.2 rfl)⟩, fun j z hz _ ho => h.childless j z hz ho⟩

/-- A root authority without derivative is alone on its leaf (S1 §50). -/
theorem root_alone (hk : KInvCA S) (hl : Lodged S f a p) (h : Grip S f a .modify p) (hc : Cell S p) (j : Nat) (z : Authority) (hz : S.A[j]? = some z) (za : z.active = true)
    (hj : ∃ l ∈ region S p, l ∈ z.footprint) : j = a := by
  obtain ⟨l, hl', hzl⟩ := hj
  rw [hc.mem.1 hl'] at hzl
  obtain ⟨y, hy, ya, yo, ym, -⟩ := hl.root
  obtain ⟨y', hy', -, -, -, yp⟩ := h.get
  cases hy.symm.trans hy'
  refine Decidable.byContradiction fun hne => ?_
  have hna : j ∉ S.flat.ancs a := by
    have : S.flat.ancs a = [] := chain_none (by simp [S3.org, show S.flat.A[a]? = some y from hy, yo])
    rw [this]; exact nofun
  have := (hk.1.2.1.1.1 j a z y p hne hz hy za ya hzl yp hna (h.clear hk (j + 1) j z (Nat.lt_succ_self _) hz za)).2
  rw [ym] at this; cases this

/-- Two leaves have one shape (S1 §63.2). -/
theorem same_leaf {P : List Place} {src dst : Nat} (h₁ : isLeaf P src) (h₂ : isLeaf P dst) (hs : src < P.length) : SameShape P src dst := by
  have k₁ := (kids_nil_iff ..).2 h₁
  have k₂ := (kids_nil_iff ..).2 h₂
  have hc : corr P src dst src = some dst := corr_src ..
  refine ⟨fun r _ hr => ?_, fun z _ hz => ⟨src, List.mem_range.2 hs, ⟨hs, .inl rfl⟩, ?_⟩⟩
  · rw [partOf_leaf h₁ hr, hc]; show (kids P dst).length = _; rw [k₁, k₂]
  · rw [partOf_leaf h₂ hz]; exact hc

theorem hxfer_leaf (hk : KInvCA S) {src dst : Nat} (h₁ : Cell S src) (h₂ : Cell S dst) (o₁ : Ordinary Θ src) (o₂ : Ordinary Θ dst) (ht : Θ.ty src = Θ.ty dst) : HXfer Θ S.P src dst := by
  intro l hl
  have hl : l ∈ region S src := hl
  cases hcr : corr S.P src dst l with
  | none => trivial
  | some l' =>
    have := corr_region hk h₂.lt (same_leaf h₁.leaf h₂.leaf h₁.lt) hl hcr
    rw [h₁.mem.1 hl, h₂.mem.1 this]
    exact ⟨⟨fun h => absurd o₁ h, fun h => absurd o₂ h⟩, ht⟩

/-- A yielded authority goes to the new frame, and the roots of this frame derive from nothing (S1 §72). -/
theorem grip_enter {ls : LocalShape} (hpre : EnterPreC st₀.S c ps ls) (hS : st.S = enterEffC st₀.S c ps ls) {g b : Nat} (h : Grip st₀.S g b m p) (hb : b ∈ ps) :
    Grip st.S st₀.S.nF b m p := by
  have he := enterEffC_effect hpre
  rw [← hS] at he
  obtain ⟨y, hy, ya, ym, -, yp⟩ := h.get
  obtain ⟨y', hy', hy''⟩ := he.yielded b hb
  cases hy.symm.trans hy'
  refine ⟨⟨_, hy'', ya, ym, rfl, yp⟩, fun j z hz za ho => ?_⟩
  rcases Nat.lt_or_ge j st₀.S.A.length with hj | hj
  · by_cases hm : j ∈ ps
    · obtain ⟨x, hx, hx'⟩ := he.yielded j hm
      rw [hz] at hx'; cases hx'; exact h.idle j x hx za ho
    · rw [he.others j hj hm] at hz; exact h.idle j z hz za ho
  · rw [(he.roots j z hj hz).2.1] at ho; cases ho

/-- The places of a frame of leaves are leaves (S1 §72). -/
theorem cell_enter {ls : LocalShape} (hk : KInvCA st₀.S) (hls : ∀ e ∈ ls, e.1 = none) (hS : st.S = enterEffC st₀.S c ps ls) {i : Nat} (hi : i < ls.length) :
    Cell st.S (st₀.S.P.length + i) := by
  have hP : st.S.P = st₀.S.P ++ (List.range ls.toShape.length).map fun i =>
      ⟨(ls.toShape[i]?).bind (·.1), shapeOwner ls.toShape (.frame st₀.S.nF) i, ((ls.toShape[i]?).map (·.2.2)).getD 0⟩ := by rw [hS]; rfl
  have hlen : ls.toShape.length = ls.length := by simp [LocalShape.toShape]
  refine cell_of_leaf (fun q _ hq => ?_) (by rw [hP]; simp [hlen]; exact hi)
  unfold parentOf at hq
  rw [hP] at hq
  rcases Nat.lt_or_ge q st₀.S.P.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hq
    obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨_, -, hr, -⟩ := hk.1.1.2.places q pl _ hpl hpp
    omega
  · rw [List.getElem?_append_right hge] at hq
    obtain ⟨pl, hpl, hpp⟩ := Option.bind_eq_some_iff.1 hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? hpl)
    replace hpp : (ls.toShape[j]?).bind (·.1) = _ := hpp
    obtain ⟨t, ht, ht'⟩ := Option.bind_eq_some_iff.1 hpp
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? ht)
    rw [show (_ : Option Nat) = u.1 from rfl, hls u hu] at ht'; cases ht'

/-- **The public check of an O6** on a quiet state (S1 §72; B4.5.4): each yielded authority is active, derived and held by the current frame, and the direct origin of an exclusive one, which a
frame holds, is not yielded with it. -/
theorem enter_check (hs : Calm st) (hc : st.S.stk c ≠ []) (ht : (st.S.view c).top = f)
    (h : ∀ a ∈ ps, ∃ y o, st.S.A[a]? = some y ∧ y.active = true ∧ y.holder = .frame f ∧ y.origin = some o ∧ (y.mode = .modify → o ∉ ps)) : EnterCheck st.S c ps := by
  have hpar : ∀ a ∈ ps, OptP ((st.S.view c).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (st.S.view c).top ∧ y.origin ≠ none) False := fun a ha => by
    obtain ⟨y, o, hy, ya, yh, yo, -⟩ := h a ha
    rw [show (st.S.view c).A[a]? = some y from hy]
    exact ⟨ya, by rw [ht]; exact yh, by rw [yo]; nofun⟩
  refine ⟨hc, hpar, (by intro i hi; cases hi), fun a ha => origin_hidden hs.kernel hc ha ?_ ?_, enter_anchored hs.kernel hc hpar⟩
  · obtain ⟨y, o, hy, -, -, yo, hm⟩ := h a ha
    unfold Shielded
    rw [hy]
    intro ym
    rw [yo]
    refine ⟨hm ym, ?_⟩
    cases hz : st.S.A[o]? with
    | none => trivial
    | some z =>
      obtain ⟨g, hg⟩ := hs.quiet.held o z hz
      show match z.holder with | .frame _ => True | .place q => _
      rw [hg]; trivial
  · obtain ⟨y, o, hy, ya, -, yo, -⟩ := h a ha
    rw [hy]; exact ⟨ya, by rw [yo]; nofun⟩

/-- The record that a derivation adds (S1 §60). -/
theorem record_derive {o : Obs} {w : Edge × Option LVal} {m' : Mode} (hs : Succ c (.derive a p m' : Demand Θ) st o w st') (hc : Cell st.S p) (hf : (st.S.view c).top = f) :
    st'.S.A = st.S.A ++ [⟨m', some a, [p], .frame f, true⟩] := by
  obtain ⟨-, -, -, rfl⟩ := succ_effect hs
  show st.S.A ++ [_] = _
  rw [show region st.S p = [p] from hc, hf]

end

/-! ## What a completed call leaves (B4.7.2) -/

/-- When no active authority is stored, no storage is owned by a place and there is neither dependency, pin nor duty, no place bears a dependence. -/
theorem unburdened {st : Shared} (held : ∀ (j : Nat) (y : Authority), st.S.A[j]? = some y → y.active = true → ∃ g, y.holder = .frame g)
    (owned : ∀ (q : Nat) (pl : Place), st.S.P[q]? = some pl → ∃ g, pl.owner = .frame g) (deps : ∀ q, st.S.D q = []) (pins : st.S.pins = []) (hdue : ∀ r, ¬ Owing Θ st r) {r : Nat} {x : Dependence} : ¬ OwnDep Θ st r x := by
  have held : ∀ {a : Nat} {y : Authority}, st.S.A[a]? = some y → y.active = true → y.holder ≠ .place r := fun ha hy hr => by obtain ⟨g, hg⟩ := held _ _ ha hy; rw [hg] at hr; cases hr
  cases x with
  | holds a => rintro ⟨y, h₁, h, h₂⟩; exact held h₁ h h₂
  | origin x => rintro ⟨a, y, h₁, h, h₂, -⟩; exact held h₁ h h₂
  | direct l => rintro ⟨a, y, h₁, h, h₂, -⟩; exact held h₁ h h₂
  | owns u => rintro ⟨⟨pl, h₁, h₂⟩, -⟩; obtain ⟨g, hg⟩ := owned _ _ h₁; rw [hg] at h₂; cases h₂
  | anchor x => intro hx; have hx : x ∈ st.S.D r := hx; rw [deps r] at hx; cases hx
  | duty u => rintro ⟨-, hb⟩; exact hdue r hb.1
  | pin o => rintro ⟨ob, h₁, -⟩; rw [pins] at h₁; cases h₁
  | indirect | parent => exact id

/-- **A call that leaves such a state, and the stacks of the contexts, is covered by every bound**, the empty one included (B4.7.2; B6.9.4). -/
theorem covers_unburdened {B : Allowance} {st st' : Shared} (hk : KInvCA st'.S) (h : ∀ r x, ¬ OwnDep Θ st' r x) (hstk : ∀ d, st'.S.stk d = st.S.stk d) : Covers Θ B st st' :=
  ⟨fun _ _ _ _ _ hx => (h _ _ hx).elim, fun d _ hs _ => absurd (SC.live_of_stk (hstk d ▸ hk.1.1.1.nonempty d hs.1)) hs.2⟩

theorem Quiet.covers {B : Allowance} {st st' : Shared} (h : Quiet st'.S) (hk : KInvCA st'.S) (hdue : ∀ r, ¬ Owing Θ st' r) (hstk : ∀ d, st'.S.stk d = st.S.stk d) : Covers Θ B st st' :=
  covers_unburdened hk (fun _ _ => unburdened (fun j y hy _ => h.held j y hy) h.owned h.deps h.pins hdue) hstk

/-- **What a contract without `end self` owes at such an outcome holds, whatever its bound is** (B4.7.2; B6.9.4), against a table without contract of task: the state has no dependence. -/
theorem Quiet.settles {W : Crew Θ Empty} {K : Pact Θ Empty} {lam : K.Param} {c : Nat} {t : Entering} {i : Reply} {l : Past Θ Empty} {st st' : Shared} (hW : ∀ f, W.tasks f = none) (he : K.sig.endSelf = false) (hp : Paced (fun s s' => s' = s) st l st')
    (hk : KInvCA st'.S) (h : ∀ r x, ¬ OwnDep Θ st' r x) (hstk : ∀ d, st'.S.stk d = st.S.stk d) : K.Settles W lam c t st i l st' :=
  settles_alone hW hp (covers_unburdened hk h hstk) (fun d hd => SC.live_of_stk (hstk d ▸ hk.1.1.1.nonempty d hd)) (fun r _ a _ _ ha => (h r (.anchor a) ha).elim) fun h => by rw [he] at h; cases h

theorem Settled.settles {W : Crew Θ Empty} {K : Pact Θ Empty} {lam : K.Param} {c c' : Nat} {t : Entering} {i : Reply} {l : Past Θ Empty} {st₀ st : Shared} {ps : List Nat} {T : Nat → Prop} (h : Settled Θ st₀ c ps T st) (hdue : ∀ r, ¬ Owing Θ st r) (hp : Paced (fun s s' => s' = s) st₀ l st)
    (he : K.sig.endSelf = false := by rfl) (hW : ∀ f, W.tasks f = none := by exact fun _ => rfl) : K.Settles W lam c' t st₀ i l st :=
  Quiet.settles hW he hp h.calm.kernel (fun _ _ => unburdened (fun j y hy _ => h.calm.quiet.held j y hy) h.calm.quiet.owned h.calm.quiet.deps h.calm.quiet.pins hdue) h.stack

theorem Settled.covers {B : Allowance} {st₀ st : Shared} {c : Nat} {ps : List Nat} {T : Nat → Prop} (h : Settled Θ st₀ c ps T st) (hdue : ∀ r, ¬ Owing Θ st r) : Covers Θ B st₀ st := h.calm.quiet.covers h.calm.kernel hdue h.stack

end Ern.Corpus.ControlFlow.Quiet
