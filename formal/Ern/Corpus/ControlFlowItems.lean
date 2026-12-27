import Ern.Corpus.ControlFlowFacts
import Ern.Corpus.ControlFlowBase

/-!
# Control flow corpus: the holdings of a frame (test module)

With the contracts `wΘ []`, whose leaves are all ordinary:

* `Item`: an authority that the current frame holds on a leaf, with the derivatives that it has lent, and what the leaf contains;
* the legality of each operation of the fragment on the items of the frame, and what it does to them: a write, a read, a derivation, an O3, an O4 between two leaves, and a
  nested call by its public effect.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Items

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Quiet Facts

abbrev Θc : Contracts := wΘ []
abbrev leaf1 : UnitShape := [(none, 0)]
abbrev num (n : Nat) : Opd := .lit (.data [n])
abbrev op1 (h : Head Θc Empty) (x : Option Nat := none) : Plan Θc Empty := .op h x .skip .skip

theorem ordinary (l : Nat) : Ordinary Θc l := by
  have h : Θc.ks.SharedDiscipline l = none := rfl
  constructor
  · unfold AtomicLeaf; rw [h]; exact nofun
  · rw [h]; nofun
theorem unsynced (l : Nat) : Θc.ks.SharedDiscipline l ≠ some .synchronized := (ordinary l).2

/-- What a leaf contains: `none` if it is not initialized. -/
def Leaf (st : Shared) (p : Nat) : Option Nat → Prop
  | none => st.S.I p ≠ .init
  | some v => st.S.I p = .init ∧ st.V p = some v

/-- An authority that a frame holds: itself, its leaf, its mode, the derivatives that it has lent, and the content of the leaf. -/
structure It where
  a : Nat
  p : Nat
  m : Mode := .modify
  L : List Nat := []
  u : Option Nat := none

/-- The frame `f` has the item. -/
structure Item (st : Shared) (f : Nat) (i : It) : Prop where
  lent : Lent st.S f i.a i.m i.p i.L
  cell : Cell st.S i.p
  leaf : Leaf st i.p i.u

section
variable {st st' : Shared} {c f : Nat} {i : It} {d : Demand Θc} {o : Obs} {w : Edge × Option LVal}

theorem Lent.usable {S : SC} {f a p : Nat} {m : Mode} {L : List Nat} (h : Lent S f a m p L) (hk : KInvCA S) (hc : Cell S p) : S.flat.Usable p := by
  obtain ⟨y, hy, ya, -, -, yp⟩ := h.get
  exact Decidable.byContradiction fun hn => hk.1.2.1.2.2 a y hy ya p hn p (by rw [show footprint S.flat.P p = [p] from hc]; exact .head _) yp

theorem Leaf.keep (hk : KInvCA st.S) (hs : Succ c d st o w st') {p : Nat} {u : Option Nat} (h : Leaf st p u) (hc : Cell st.S p) (hu : st'.S.flat.Usable p) (ha : ¬ ActsOn st.S d p) :
    Leaf st' p u := by
  obtain ⟨h₁, h₂, -⟩ := untouched_step hk hs hc.lt hc.leaf hu ha
  cases u with
  | none => exact fun e => h (h₁ ▸ e)
  | some v => exact ⟨h₁.trans h.1, (h₂ (ordinary p)).trans h.2⟩

/-- An operation that neither derives from the authority nor releases it, and does not act on the leaf, keeps the item. -/
theorem Item.keep (hs' : Calm st) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hd : Local? d) (h : Item st f i) (hn : ∀ p m, d ≠ .derive i.a p m) (hr : d ≠ .release i.a)
    (ha : ¬ ActsOn st.S d i.p) : Item st' f i := by
  have hl : Lent st'.S f i.a i.m i.p i.L := by
    by_cases h₁ : ∃ a p m, d = .derive a p m
    · obtain ⟨a, p, m, rfl⟩ := h₁
      exact (lent_derive hs h.lent).2 fun e => hn p m (e ▸ rfl)
    · by_cases h₂ : ∃ a, d = .release a
      · obtain ⟨a, rfl⟩ := h₂
        obtain ⟨-, -, -, rfl⟩ := succ_effect hs
        have e : (effect c (.release a : Demand Θc) o st).S.A = match st.S.A[a]? with | some x => st.S.A.set a { x with active := false } | none => st.S.A := by
          show (releaseEff (st.S.view c) a).A = _
          unfold releaseEff
          show S3.A (match st.S.A[a]? with | some x => _ | none => _) = _
          cases st.S.A[a]? <;> rfl
        have hne : a ≠ i.a := fun e => hr (e ▸ rfl)
        cases hx : st.S.A[a]? with
        | none => rw [hx] at e; exact ⟨by rw [e]; exact h.lent.get, by rw [e]; exact h.lent.lent⟩
        | some x =>
          rw [hx] at e
          refine ⟨?_, fun j z hz za ho => ?_⟩
          · rw [e, List.getElem?_set_ne hne]; exact h.lent.get
          · rw [e, List.getElem?_set] at hz
            split at hz
            · split at hz
              · cases hz; cases za
              · cases hz
            · exact h.lent.lent j z hz za ho
      · have hA := (local_effect hs'.quiet hs hd).2.2.2.2 (fun a p m e => h₁ ⟨a, p, m, e⟩) fun a e => h₂ ⟨a, e⟩
        exact ⟨by rw [hA]; exact h.lent.get, by rw [hA]; exact h.lent.lent⟩
  have hc := h.cell.grown (succ_extends hs)
  exact ⟨hl, hc, h.leaf.keep hs'.kernel hs h.cell (Lent.usable hl hk' hc) ha⟩

/-- A derivation from the item lends one more authority, which is a new item. -/
theorem Item.derived {m' : Mode} (hs' : Calm st) (hk' : KInvCA st'.S) (hf : (st.S.view c).top = f) (h : Item st f i) (hs : Succ c (.derive i.a i.p m' : Demand Θc) st o w st') :
    w = (.normal, some (.desig st.S.A.length i.p)) ∧ Item st' f { i with L := st.S.A.length :: i.L } ∧ Item st' f ⟨st.S.A.length, i.p, m', [], i.u⟩ ∧
      st'.S.A[st.S.A.length]? = some ⟨m', some i.a, [i.p], .frame f, true⟩ := by
  obtain ⟨hw, hg⟩ := grip_derive hs'.kernel hs h.cell hf
  have hc := h.cell.grown (succ_extends hs)
  have hl := (lent_derive hs h.lent).1
  have hlf := h.leaf.keep hs'.kernel hs h.cell (Lent.usable hl hk' hc) id
  exact ⟨hw, ⟨hl, hc, hlf⟩, ⟨hg.lent, hc, hlf⟩, by rw [record_derive hs h.cell hf]; simp⟩

/-- A write in the leaf of an exclusive item. -/
theorem Item.written {v : Nat} (hs' : Calm st) (h : Item st f i) (hs : Succ c (.write i.a i.p [v] : Demand Θc) st o w st') : w = (.normal, none) ∧ Item st' f { i with u := some v } := by
  have hA := (local_effect hs'.quiet hs trivial).2.2.2.2 nofun nofun
  have hc := h.cell.grown (succ_extends hs)
  have hcell := h.cell
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  refine ⟨rfl, ⟨by rw [hA]; exact h.lent.get, by rw [hA]; exact h.lent.lent⟩, hc, ?_, ?_⟩
  · show (if i.p ∈ region st.S i.p then InitSt.init else _) = _
    exact ite_eq_left (hcell.mem.2 rfl)
  · show setContents Θc st.V (region st.S i.p) [v] i.p = some v
    unfold setContents
    rw [ite_eq_left (ordinary _), show region st.S i.p = [i.p] from hcell]
    simp [assoc]

/-- An O3 of a lent authority gives it back to its source. -/
theorem Item.back {j : Nat} (hs' : Calm st) (hk' : KInvCA st'.S) (h : Item st f i) (hne : j ≠ i.a) (hs : Succ c (.release j : Demand Θc) st o w st') :
    w = (.normal, none) ∧ Item st' f { i with L := i.L.filter (· ≠ j) } := by
  obtain ⟨h₁, h₂, h₃⟩ := h.keep hs' hk' hs trivial nofun (fun e => hne (by cases e; rfl)) id
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  refine ⟨rfl, ⟨h₁.get, fun k z hz za ho => List.mem_filter.2 ⟨h₁.lent k z hz za ho, ?_⟩⟩, h₂, h₃⟩
  have : k ≠ j := by
    rintro rfl
    have e : (effect c (.release k : Demand Θc) o st).S.A = match st.S.A[k]? with | some x => st.S.A.set k { x with active := false } | none => st.S.A := by
      show (releaseEff (st.S.view c) k).A = _
      unfold releaseEff
      show S3.A (match st.S.A[k]? with | some x => _ | none => _) = _
      cases st.S.A[k]? <;> rfl
    rw [e] at hz
    cases hx : st.S.A[k]? with
    | none => rw [hx] at hz; simp only at hz; rw [hx] at hz; cases hz
    | some x =>
      rw [hx] at hz
      simp only at hz
      rw [List.getElem?_set_self (lt_of_getElem? hx)] at hz
      cases hz; cases za
  simpa using this

/-- What a nested call that has not yielded the authority leaves of the item. -/
theorem Item.settled {ps : List Nat} {T : Nat → Prop} (h : Item st f i) (hk : KInvCA st.S) (hs : Settled Θc st c ps T st') (ha : i.a ∉ ps) {u : Option Nat}
    (hu : (¬ T i.p ∧ u = i.u) ∨ Leaf st' i.p u) : Item st' f { i with L := i.L.filter (· ∉ ps), u := u } := by
  refine ⟨lent_settled h.lent hs ha, h.cell.grown hs.grown, ?_⟩
  rcases hu with ⟨hT, rfl⟩ | hu
  · obtain ⟨h₁, h₂⟩ := hs.cells i.p h.cell.lt h.cell.leaf (Lent.usable h.lent hk h.cell) hT
    have hl := h.leaf
    show Leaf st' i.p i.u
    cases hi : i.u with
    | none => rw [hi] at hl; exact fun e => hl (h₁ ▸ e)
    | some v => rw [hi] at hl; exact ⟨h₁.trans hl.1, (h₂ (ordinary _)).trans hl.2⟩
  · exact hu

end

/-! ## The legality -/

section
variable {st st' : Shared} {c f : Nat} {i j : It} {o : Obs} {w : Edge × Option LVal}

theorem Item.grip (h : Item st f i) (hL : i.L = []) : Grip st.S f i.a i.m i.p := by have := h.lent; rw [hL] at this; exact this.grip

theorem Item.read (h : Item st f i) (hL : i.L = []) (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) {v : Nat} (hu : i.u = some v) (hv : v < 100) :
    Legal c (.readV i.a i.p : Demand Θc) st := by
  have hl := h.leaf
  rw [hu] at hl
  exact read_legal hs ht hf h.cell (h.grip hL) hl.1 (ordinary _) (by rw [hl.2]; exact hv)

theorem Item.write (h : Item st f i) (hL : i.L = []) (hm : i.m = .modify) (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) {v : Nat} (hv : v < 100) :
    Legal c (.write i.a i.p [v] : Demand Θc) st := write_legal hs ht hf h.cell (hm ▸ h.grip hL) hv (unsynced _)

theorem Item.derive (h : Item st f i) (hL : i.L = []) (hs : Calm st) (ht : (st.S.view c).top = f) (hf : f ∈ st.S.frames) {m' : Mode} (hm : m'.le i.m) :
    Legal c (.derive i.a i.p m' : Demand Θc) st := derive_legal hs ht hf h.cell (h.grip hL) hm

/-- A read observes the content of the leaf, on both machines, and changes nothing (S1 §66; B1.4.2–5). -/
theorem Item.seen (h : Item st f i) {v : Nat} (hu : i.u = some v) {m : Mach} (ho : Adm m (.readV i.a i.p : Demand Θc) st o) (hs : Succ c (.readV i.a i.p : Demand Θc) st o w st') :
    w = (.normal, some (.data [v])) ∧ st' = st := by
  have hl := h.leaf; rw [hu] at hl
  have hcell := h.cell
  obtain ⟨hsh, hadm⟩ := ho
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  cases o with
  | content vs =>
    have hlen : vs.length = 1 := by
      have : vs.length = (region st.S i.p).length := hsh
      rw [show region st.S i.p = [i.p] from hcell] at this; exact this
    have hv := (hadm i.p (hcell.mem.2 rfl)).1 (ordinary _)
    rw [show region st.S i.p = [i.p] from hcell, hl.2] at hv
    match vs, hlen with
    | [x], _ =>
      have : x = v := by simpa [assoc] using hv
      subst this; exact ⟨rfl, rfl⟩
  | _ => exact hsh.elim

/-- The O3 of a derived authority of the frame, without derivative (S1 §62). -/
theorem Item.release (h : Item st f i) (hL : i.L = []) (hs : Calm st) (ht : (st.S.view c).top = f) (ho : OptP (st.S.A[i.a]?) (fun y => y.origin ≠ none) False) :
    Legal c (.release i.a : Demand Θc) st := by
  have hg := h.grip hL
  obtain ⟨y, hy, ya, -, yh, -⟩ := hg.get
  have hpre : KPre c (.release i.a : Demand Θc) st := by
    refine ⟨⟨y, hy, ya⟩, ho, ?_, fun j _ hm ⟨z, hz, za⟩ => hg.clear hs.kernel (j + 1) j z (Nat.lt_succ_self _) hz za hm, fun q _ _ hq => ?_⟩
    · rw [show (st.S.view c).A[i.a]? = some y from hy]; show HolderRight _ y.holder; rw [yh]; exact ht.symm
    · rw [show (st.S.view c).D q = [] from hs.quiet.deps q] at hq; cases hq
  have hend : ∀ (e : EndPoint) (p : EndPart), endByPlace (fun _ => True) e p (.release i.a) := fun _ p => by cases p <;> trivial
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hend ⟨c, st⟩ (carrier st i.a)⟩

/-- The O4 between two leaves that the frame holds exclusively (S1 §63; B4.5.2). -/
theorem Item.move (h : Item st f i) (h' : Item st f j) (hL : i.L = []) (hL' : j.L = []) (hm : i.m = .modify) (hm' : j.m = .modify) (hs : Calm st) (ht : (st.S.view c).top = f)
    (hf : f ∈ st.S.frames) {v : Nat} (hu : i.u = some v) (hu' : j.u = none) : Legal c (.transfer i.a i.p j.a j.p : Demand Θc) st := by
  have hk := hs.kernel
  have hg : Grip st.S f i.a .modify i.p := hm ▸ h.grip hL
  have hg' : Grip st.S f j.a .modify j.p := hm' ▸ h'.grip hL'
  have hl := h.leaf; rw [hu] at hl
  have hl' := h'.leaf; rw [hu'] at hl'
  obtain ⟨y, hy, -⟩ := hg.get
  have hpre : KPre c (.transfer i.a i.p j.a j.p : Demand Θc) st :=
    plain_transfer hk (live_of_top ht hf) ⟨List.mem_range.2 (lt_of_getElem? hy), hg.exercised ht (by decide), fun l hl => by
        rw [h.cell.mem.1 hl, show effective (st.S.view c) i.a i.p = _ from hg.eff hk]; decide⟩ (hg.usable hk h.cell) (hg'.right hk ht h'.cell (by decide)) (hg'.usable hk h'.cell)
      (same_leaf h.cell.leaf h'.cell.leaf h.cell.lt) (fun l hl₁ => by rw [h.cell.mem.1 hl₁]; exact hl.1) (fun l hl₁ => by rw [h'.cell.mem.1 hl₁]; exact hl')
      (fun l _ => ⟨fun h : False => h, hs.quiet.pin l⟩) (hs.quiet.plain _)
  exact ⟨hpre, encap_of_no_entry hs.lib hpre, hxfer_leaf hk h.cell h'.cell (ordinary _) (ordinary _) rfl, fun l _ h => absurd h (unsynced l), fun l _ h => absurd h (unsynced l)⟩

/-- Its effect: the source is consumed, and the destination has its content. -/
theorem Item.moved (h : Item st f i) (h' : Item st f j) (hs' : Calm st) {v : Nat} (hu : i.u = some v) (hne : i.p ≠ j.p) (hs : Succ c (.transfer i.a i.p j.a j.p : Demand Θc) st o w st') :
    w = (.normal, none) ∧ Item st' f { i with u := none } ∧ Item st' f { j with u := some v } := by
  have hk := hs'.kernel
  have hl := h.leaf; rw [hu] at hl
  have hA := (local_effect hs'.quiet hs trivial).2.2.2.2 nofun nofun
  have hc := h.cell.grown (succ_extends hs)
  have hc' := h'.cell.grown (succ_extends hs)
  have hV := (succ_transfer hk hs).1.1 i.p (h.cell.mem.2 rfl) j.p (corr_src ..)
  have hcell := h.cell; have hcell' := h'.cell
  obtain ⟨-, -, rfl, rfl⟩ := succ_effect hs
  have hI : ∀ l, (effect c (.transfer i.a i.p j.a j.p : Demand Θc) o st).S.I l = if l ∈ region st.S j.p then .init else if l ∈ region st.S i.p then .moved else st.S.I l := fun _ => rfl
  refine ⟨rfl, ⟨⟨by rw [hA]; exact h.lent.get, by rw [hA]; exact h.lent.lent⟩, hc, ?_⟩, ⟨by rw [hA]; exact h'.lent.get, by rw [hA]; exact h'.lent.lent⟩, hc', ?_, hV.trans hl.2⟩
  · show (effect c (.transfer i.a i.p j.a j.p : Demand Θc) o st).S.I i.p ≠ .init
    rw [hI, ite_eq_right (fun h => hne (hcell'.mem.1 h)), ite_eq_left (hcell.mem.2 rfl)]; nofun
  · rw [hI, ite_eq_left (hcell'.mem.2 rfl)]

end

end Ern.Corpus.ControlFlow.Items
