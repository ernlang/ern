import Ern.ControlFlow.Twins
import Ern.ControlFlow.Fragment

/-!
# The results of the same request in two states (B1.5; B1.4.1; B6.3.5; B7.21; S2 C12, C16)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.5 and B1.4.1. What a context receives from its operation is, renamed, the same in the two states of a `Twin`, for the same observation.

* `pointee_over`, `Twin.guard`, `Twin.lock`, `Twin.reads`: the place that a stored authority designates, the authority that a lock protects, its entry, and the read of a pointer field;
* `Twin.result`: the result of each request but those of the calls and of the units, whose control is that of `called_over` and `opened_over`.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.MemoryModel.Access.Frames Ern.ConcurrencyModel

variable {Θ : Contracts}

section
variable {φ : Relabel} {R C H U : Nat → Prop} {st st' : Shared}

/-- **The place that an authority designates at a declared shape** (B6.3.4–5; S1 §40), in two states where it covers corresponding leaves. -/
theorem pointee_over {S S' : SC} (h : Trees φ.place R S.P S'.P) (hw : WF3 S.flat) (hw' : WF3 S'.flat) (hd : Descends S.P) {x x' : Nat} {y y' : Authority} (hy : S.A[x]? = some y) (hy' : S'.A[x']? = some y') (hfp : y'.footprint = y.footprint.map φ.place) (hR : ∀ l ∈ y.footprint, R l) (u : UnitShape) :
    pointee S' u x' = (pointee S u x).map φ.place ∧ ∀ q, pointee S u x = some q → R q := by
  have into : ∀ q, pointee S u x = some q → R q ∧ pointee S' u x' = some (φ.place q) := fun q hq => by
    obtain ⟨h₁, h₂, h₃⟩ := (pointee_iff hw hy).1 hq
    obtain ⟨l, hl⟩ := exists_mem_footprint hw _ q (Nat.lt_succ_self _) h₁
    have hq' : R q := h.above _ l (Nat.lt_succ_self l) (hR l ((h₂ l).2 hl)) (mem_footprint.1 hl).2.2
    refine ⟨hq', (pointee_iff hw' hy').2 ⟨h.into q hq', fun l' => ?_, (h.shape hd hq').2 h₃⟩⟩
    rw [hfp, show ControlFlow.region S' (φ.place q) = (ControlFlow.region S q).map φ.place from h.region hd hq', List.mem_map, List.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => ⟨a, (h₂ a).1 ha, e⟩, fun ⟨a, ha, e⟩ => ⟨a, (h₂ a).2 ha, e⟩⟩
  refine ⟨?_, fun q hq => (into q hq).1⟩
  cases hp : pointee S u x with
  | some q => exact (into q hp).2
  | none =>
    cases hp' : pointee S' u x' with
    | none => rfl
    | some q' =>
      obtain ⟨h₁, h₂, h₃⟩ := (pointee_iff hw' hy').1 hp'
      obtain ⟨q, hq, rfl⟩ := h.onto q' h₁
      have : pointee S u x = some q := (pointee_iff hw hy).2 ⟨h.dom q hq, fun l => ?_, (h.shape hd hq).1 h₃⟩
      · rw [hp] at this; cases this
      · have hreg : ControlFlow.region S' (φ.place q) = (ControlFlow.region S q).map φ.place := h.region hd hq
        constructor
        · intro hl
          have := (h₂ (φ.place l)).1 (by rw [hfp]; exact List.mem_map_of_mem hl)
          rw [hreg] at this
          obtain ⟨a, ha, e⟩ := List.mem_map.1 this
          rw [← h.inj a l (h.region_mem hq ha) (hR l hl) e]; exact ha
        · intro hl
          have := (h₂ (φ.place l)).2 (by rw [hreg]; exact List.mem_map_of_mem hl)
          rw [hfp] at this
          obtain ⟨a, ha, e⟩ := List.mem_map.1 this
          rw [← h.inj a l (hR a ha) (h.region_mem hq hl) e]; exact ha

/-- The slot and the controller of a mutex value (S2 C12). -/
theorem Trees.field {S S' : SC} (h : Trees φ.place R S.P S'.P) (hd : Descends S.P) {m : Nat} (hm : R m) (n : Nat) : (Access.kids S'.P (φ.place m))[n]? = ((Access.kids S.P m)[n]?).map φ.place ∧ ∀ q, (Access.kids S.P m)[n]? = some q → R q := by
  rw [Trees.kids h hd hm, List.getElem?_map]
  exact ⟨rfl, fun q hq => h.down m q hm (mem_kids.1 (List.mem_of_getElem? hq)).2⟩

/-- **The authority that a lock protects** (S2 C12), where nothing else has been brought to its slot. -/
theorem Twin.guard (h : Twin φ R C H U st st') (hi : StoredInv Θ st) (hi' : StoredInv Θ st') (hd : Descends st.S.P) {m g g' : Nat} (hm : R m) (hs : ∀ q, slotAt Θ.L st.S m = some q → H q) (hg : guardOf Θ.L st.S m = some g) (hg' : guardOf Θ.L st'.S (φ.place m) = some g') : g' = φ.auth g := by
  obtain ⟨q, hq, hx⟩ := Option.bind_eq_some_iff.1 hg
  obtain ⟨q', hq', hx'⟩ := Option.bind_eq_some_iff.1 hg'
  obtain ⟨e, hR⟩ := h.trees.field hd hm Θ.L.guardedField
  have : q' = φ.place q := by
    have := hq'.symm.trans e
    rw [show (kids st.S.P m)[Θ.L.guardedField]? = some q from hq] at this
    exact Option.some.inj this
  subst this
  exact h.arrived q (hR q hq) (hs q hq) g g' ((stored_iff hi.storedUnique).1 hx) ((stored_iff hi'.storedUnique).1 hx')

/-- The entry of a lock is found by the authority that it protects (S2 C12). -/
theorem lockAt_same {L : MutexLayout} {S S' : SC} {reg reg' : SyncReg} {m m' : Nat} (hr : reg'.map (·.guarded) = reg.map (·.guarded)) (hg : guardOf L S' m' = guardOf L S m) : lockAt L S' reg' m' = lockAt L S reg m := by
  unfold lockAt
  rw [hg]
  have hl : reg'.length = reg.length := by simpa using congrArg List.length hr
  cases guardOf L S m with
  | none => rfl
  | some g =>
    simp only [Option.bind_some]
    rw [hl]
    refine find_congr fun i _ => decide_eq_decide.2 ?_
    have := congrArg (·[i]?) hr
    simp only [List.getElem?_map] at this
    cases h₁ : reg'[i]? <;> cases h₂ : reg[i]? <;> rw [h₁, h₂] at this <;> simp_all [OptP]

/-- What two states know alike of the stored authorities: the leaves that they cover are corresponding ones (S1 §60–§75: no step changes them). -/
def Spread (φ : Relabel) (R : Nat → Prop) (S S' : SC) : Prop := ∀ x l, HeldBy S x l → ∀ y y', S.A[x]? = some y → S'.A[φ.auth x]? = some y' → y'.footprint = y.footprint.map φ.place ∧ ∀ l ∈ y.footprint, R l

/-- **The read of a pointer field** (B6.3.5), where nothing else has disturbed it. -/
theorem Twin.reads (h : Twin φ R C H U st st') (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hi : StoredInv Θ st) (hi' : StoredInv Θ st') (hc : Spread φ R st.S st'.S) {p : Nat} (hp : R p) (hu : ∀ l ∈ region st.S p, U l ∧ st.S.flat.Usable l ∧ st'.S.flat.Usable (φ.place l)) (u : UnitShape) (vs : List Nat) :
    followed st'.S (φ.place p) u vs = φ.val (followed st.S p u vs) := by
  have hd := descends_of hk
  have hreg : region st'.S (φ.place p) = (region st.S p).map φ.place := h.trees.region hd hp
  have e₁ : unitOf (region st'.S (φ.place p)) = (unitOf (region st.S p)).map φ.place := by
    rw [hreg]; match region st.S p with
    | [] | [_] | _ :: _ :: _ => rfl
  unfold followed
  rw [e₁]
  cases hr : unitOf (region st.S p) with
  | none => rfl
  | some l =>
    have hl : l ∈ region st.S p := by rw [unitOf_eq hr]; exact .head _
    have hR := h.trees.region_mem hp hl
    obtain ⟨g₁, g₂, g₃⟩ := hu l hl
    have e₂ : ControlFlow.stored st'.S (φ.place l) = (ControlFlow.stored st.S l).map φ.auth := by
      cases hx : ControlFlow.stored st.S l with
      | some x => exact (stored_iff hi'.storedUnique).2 (h.stored l hR g₁ g₃ x ((stored_iff hi.storedUnique).1 hx))
      | none =>
        cases hx' : ControlFlow.stored st'.S (φ.place l) with
        | none => rfl
        | some y =>
          obtain ⟨x, hx₁, -⟩ := h.storing l hR g₁ g₂ y ((stored_iff hi'.storedUnique).1 hx')
          rw [(stored_iff hi.storedUnique).2 hx₁] at hx; cases hx
    simp only [Option.map_some, Option.bind_some, e₂]
    cases hx : ControlFlow.stored st.S l with
    | none => rfl
    | some x =>
      have hb := (stored_iff hi.storedUnique).1 hx
      have hb' := h.stored l hR g₁ g₃ x hb
      obtain ⟨y, hy, -⟩ := id hb
      obtain ⟨y', hy', -⟩ := id hb'
      obtain ⟨f₁, f₂⟩ := hc x l hb y y' hy hy'
      simp only [Option.map_some, Option.bind_some, (pointee_over h.trees hk.1.1.2 hk'.1.1.2 hd hy hy' f₁ f₂ u).1]
      cases pointee st.S u x <;> rfl

/-- The renaming moves the places of one tree together (S1 §40, §49). -/
theorem Trees.carries {P P' : List Place} (h : Trees φ.place R P P') {vs : List LVal} {v : LVal} (hin : ∀ w ∈ vs, w.Inside ⟨fun _ => True, R⟩) (hp : Projects P vs v) : φ.Carries vs v := fun t ht => by
  obtain ⟨u, hu, h₁, h₂⟩ := hp t ht
  obtain ⟨w, hw, hu'⟩ := List.mem_flatMap.1 hu
  have hR : R u.2 := (LVal.inside_iff.1 (hin w hw) u hu').2
  obtain ⟨-, h₃, h₄⟩ := h.parts hR _ t.2 (Nat.lt_succ_self _) h₂
  exact ⟨u, hu, h₁, h₃, h₄⟩

/-- **The result of the same request, for the same observation** (B1.4.1; B1.5), but for the O6 of a call and the O14 of a unit. The identity of a new context and that of an obligation of O15 are data: the two states must have the same number of them. -/
theorem Twin.result (hbl : Blind Θ) (h : Twin φ R C H U st st') (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hi : StoredInv Θ st) (hi' : StoredInv Θ st') (hc : Spread φ R st.S st'.S) {c : Nat} {d : Demand Θ} {o : Obs} (hin : d.Inside ⟨fun _ => True, R⟩)
    (hl : Legal c d st) (hl' : Legal c (d.over φ) st') (hen : ∀ ps u, d ≠ .enter ps u) (hal : ∀ pr ow u, d ≠ .alloc pr ow u) (hnew : ∀ i < d.mints, φ.auth (st.S.A.length + i) = st'.S.A.length + i)
    (hctx : d.Launches → st'.S.C.length = st.S.C.length) (hpin : (∃ a p, d = .pin a p) → st'.S.pins.length = st.S.pins.length)
    (hfol : ∀ a p u, d = .follow a p u → ∀ l ∈ region st.S p, U l ∧ st.S.flat.Usable l ∧ st'.S.flat.Usable (φ.place l)) (hmut : ∀ op, d = .mutex op → ∀ q, slotAt Θ.L st.S op.value.2 = some q → H q) :
    ControlFlow.result st'.S (d.over φ) o = ((ControlFlow.result st.S d o).1, (ControlFlow.result st.S d o).2.map φ.val) := by
  have hd := descends_of hk
  cases d with
  | value | bootDerive | bootEnter | bootExit | exit | finish | join | write | endV | store | release | transfer | depend | install | unpin | free => cases o <;> rfl
  | pure f args =>
    show (Edge.normal, some (Θ.pureFn f (args.map φ.val))) = (Edge.normal, some (φ.val (Θ.pureFn f args)))
    rw [hbl.pureFn φ f args hl.2.2.1 (h.trees.carries hin hl.2.2.2.2)]
  | readV => cases o <;> rfl
  | observe => cases o <;> rfl
  | follow a p u =>
    cases o with
    | content vs =>
      show (Edge.normal, some (followed st'.S (φ.place p) u vs)) = (Edge.normal, some (φ.val (followed st.S p u vs)))
      rw [h.reads hk hk' hi hi' hc hin.2 (hfol a p u rfl)]
    | _ => rfl
  | rmw a p ord f args =>
    cases o with
    | val v =>
      show (Edge.normal, some (Θ.modRes f (args.map φ.val) v (Θ.modFn f (args.map φ.val) v))) = (Edge.normal, some (φ.val (Θ.modRes f args v (Θ.modFn f args v))))
      rw [hbl.modFn φ f args v hl.2.2.2.1, hbl.modRes φ f args _ _ hl.2.2.2.1]
    | _ => rfl
  | cas => cases o <;> rfl
  | derive a p m =>
    show (Edge.normal, some (LVal.desig st'.S.A.length (φ.place p))) = (Edge.normal, some (.desig (φ.auth st.S.A.length) (φ.place p)))
    rw [show φ.auth st.S.A.length = st'.S.A.length from hnew 0 Nat.one_pos]
  | split a p rs =>
    show (Edge.normal, some (LVal.desigs (splitDesigs st'.S.A.length (φ.place p) (rs.map fun r => r.map φ.place)))) = (Edge.normal, some (.desigs ((splitDesigs st.S.A.length p rs).map φ.desig)))
    congr 3
    unfold splitDesigs
    rw [List.zipIdx_map, List.map_map, List.map_map]
    refine List.map_congr_left fun r hr => ?_
    have hlt : r.2 < rs.length := by have := List.mem_zipIdx hr; omega
    simp only [Function.comp, Prod.map, Relabel.desig, id, hnew r.2 hlt]
    congr 1
    match r.1 with
    | [] | [_] | _ :: _ :: _ => rfl
  | pin a p => show (Edge.normal, some (LVal.data [st'.S.pins.length])) = _; rw [hpin ⟨a, p, rfl⟩]; rfl
  | alloc pr ow u => exact absurd rfl (hal pr ow u)
  | enter ps u => exact absurd rfl (hen ps u)
  | launch ps u vs => show (Edge.normal, some (LVal.data [st'.S.C.length])) = _; rw [hctx trivial]; rfl
  | mutex op =>
    cases op with
    | create | unlock | recover => rfl
    | acquire m u =>
      show (Edge.normal, ((guardOf Θ.L st'.S (φ.place m.2)).bind (pointee st'.S u)).map (LVal.desig st'.S.A.length ·)) = (Edge.normal, (((guardOf Θ.L st.S m.2).bind (pointee st.S u)).map (LVal.desig st.S.A.length ·)).map φ.val)
      have some_of : ∀ {T : Shared} {m : Nat × Nat}, KPre c (.mutex (.acquire m u) : Demand Θ) T → ∃ g, guardOf Θ.L T.S m.2 = some g := fun {T m} hp => by
        cases hlk : lockAt Θ.L T.S T.L.reg m.2 with
        | none => simp only [KPre, hlk] at hp; exact hp.elim
        | some i => obtain ⟨e, -, hg⟩ := lockAt_some hlk; exact ⟨_, hg⟩
      obtain ⟨g, hg⟩ := some_of hl.1
      obtain ⟨g', hg'⟩ := some_of (m := φ.desig m) hl'.1
      have hR : R m.2 := (hin m (.head _)).2
      have := h.guard hi hi' hd hR (hmut _ rfl) hg hg'
      subst this
      rw [show guardOf Θ.L st'.S (φ.place m.2) = some (φ.auth g) from hg', hg]
      obtain ⟨q, -, hx⟩ := Option.bind_eq_some_iff.1 hg
      obtain ⟨q', -, hx'⟩ := Option.bind_eq_some_iff.1 hg'
      have hb := (stored_iff hi.storedUnique).1 hx
      obtain ⟨y, hy, -⟩ := id hb
      obtain ⟨y', hy', -⟩ := (stored_iff hi'.storedUnique).1 hx'
      obtain ⟨f₁, f₂⟩ := hc g q hb y y' hy hy'
      simp only [Option.bind_some, (pointee_over h.trees hk.1.1.2 hk'.1.1.2 hd hy hy' f₁ f₂ u).1]
      cases pointee st.S u g with
      | none => rfl
      | some q => simp only [Option.map_some, Relabel.val]; rw [show φ.auth st.S.A.length = st'.S.A.length from hnew 0 Nat.one_pos]

end

end Ern.ControlFlow
