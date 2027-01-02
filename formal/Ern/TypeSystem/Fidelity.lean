import Ern.ControlFlow.Invocations
import Ern.ControlFlow.Residue
import Ern.TypeSystem.Points
import Ern.TypeSystem.Roles

/-!
# The fidelity of the three declarations (TS-033, TS-037, TS-038, TS-055)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-030, TS-033, TS-037, TS-038 and TS-055. The judgment of the control flow reference trusts three declarations: `Rules.settles`, `Decls.residual` and `Decls.valued`. None of them is its own evidence. The guarantees below are asked beside `Declares`, for any designated plan.

* `Realizes`, `Overwritten`, `SettlesFaithful`: each discharge that is declared at a position of the designated plan is one by the contract of the resource, at each represented state of this position with its bindings, each successful realization and each carrier whose due content is overwritten;
* `Residue`, `ResidualFaithful`: each residual that is declared has the exact permission of the contracts that its path crosses, and after each successful O3 the passive representation decodes, the other projections give the same data, no designation is left, and each declared invariant of these contracts still holds;
* `ValuedFaithful`: each value that is declared independently endable is designated exactly by a contract that its path crosses, and its actual end kills no owned storage, abandons no duty, that of a neighbor included, and keeps each declared invariant that this contract does not name as ceasing.

The represented states are those of the judgment (`PointAt`, `StateOf`), which contain every reached configuration: no guarantee takes them as a parameter. What the contracts publish comes from the declarations and the forms of the frame (`Published`): a role, a place, an invariant or a neighboring carrier is computed, and cannot be left out.
`never_again`: an authority that has ended never comes back, whatever runs.
-/

namespace Ern.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

variable {Θ : Contracts} {X : Type}

/-! ## The discharges (TS-033) -/

/-- The record `x` is a successful realization of the operation at the position `i` of the plan `d` with the bindings `env` of the names: its head has asked for this request, and the request has succeeded between the two states of the record. -/
def Realizes (d : Plan Θ X) (i : Nat) (env : Env) (x : Rec Θ X) : Prop :=
  ∃ (h : Head Θ X) (c : Nat) (r : Demand Θ) (o : Obs) (w : Edge × Option LVal), d.headAt i = some h ∧ h.request env = some (.core r) ∧ x = Rec.of c r o x.pre x.post ∧ Succ c r x.pre o w x.post

/-- The operation overwrites content of the carrier `r` while its duty is due there: `r` bears the duty itself (`Bearer`, the least part that does), and the operation has written one of its leaves (TS-033). An exit that writes nothing overwrites no carrier. -/
def Overwritten (x : Rec Θ X) (r : Nat) : Prop := Bearer Θ x.pre r ∧ ∃ l ∈ region x.pre.S r, l ∈ x.performed.written.map (·.1)

/-- **The first guarantee of TS-055** (TS-033): for each position of the designated plan `d` whose reindexed entry declares a discharge, each state represented at this position with the bindings of the names there, each successful realization with these bindings and each carrier that it overwrites while due, the operation discharges it:
the resource has declared this operation as one of its discharges, the operation does not move it, and nothing is due there afterwards (`Rec.Discharges`). -/
def SettlesFaithful (Γ : Decls) (G : Rules) (d : Plan Θ Empty) : Prop :=
  ∀ i, (G.on Γ d).settles i = some true → ∀ (env : Env) (x : Rec Θ Empty), PointAt Γ (G.on Γ d) d i env x.pre → Realizes d i env x → ∀ r, Overwritten x r → x.Discharges r

/-! ## The residuals (TS-036, TS-038) -/

/-- **What an O3 of the authority `a` stored in `l` leaves** (TS-038): the authority is inactive; its own anchor on its holder is removed and every other dependency stays; neither the contents nor the initialization of any leaf change, so each independent projection gives the same data; the unchanged code of the pointer is its passive
representation, which its type admits; and no authority is stored there, so a read of the pointer gives data and no designation. -/
structure Residue (Θ : Contracts) (st st' : Shared) (a l : Nat) : Prop where
  ended : ¬ st'.S.flat.Active a
  anchors : ∀ q x, x ∈ st'.S.D q ↔ x ∈ st.S.D q ∧ ¬ (q = l ∧ x = a)
  contents : st'.V = st.V
  kept : st'.S.I = st.S.I
  decodes : st'.S.I l = .init ∧ st'.V l = some (Θ.repr a) ∧ Θ.Valid l (Θ.repr a)
  passive : ∀ s vs, unitOf (region st'.S l) = some l → followed st'.S l s vs = .data vs

/-- **The second guarantee of TS-055** (TS-036, TS-038): each holder role that the declarations allow as a passive residual is the place of a part of a carrier of the frame, and for each resolution of it: the path has the exact permission that the crossed contracts publish; each of their invariants has its justification, since the permission
rests on what it covers; and for each represented state and each successful O3 of the authority stored there, the residue is passive and decodes, and each of these invariants still holds. -/
def ResidualFaithful {Γ : Decls} (B : Published Γ) (G : Rules) (d : Plan Θ Empty) : Prop := ∀ h, Γ.residual h = true → (h.site = 0 ∧ ∃ b t p, B.Role b t p h.ix) ∧
  ∀ b t p, B.Role b t p h.ix → Residual B.ctx t p ∧ (∀ J v c n D rest, B.Binds b t p J v c n D rest → J.Justified B.ctx B.inv v) ∧
    ∀ (c a : Nat) (st st' : Shared) (o : Obs) (w : Edge × Option LVal), StateOf Γ (G.on Γ d) d st → HeldBy st.S a h.ix → Succ c (.release a : Demand Θ) st o w st' →
      Residue Θ st st' a h.ix ∧ ∀ J v c n D rest, B.Binds b t p J v c n D rest → J.holds (spots B.ctx B.inv v c) st → J.holds (spots B.ctx B.inv v c) st'

/-- No authority is stored in the leaf exactly when the search finds none. -/
theorem stored_none {S : SC} {l : Nat} : stored S l = none ↔ ∀ x, ¬ HeldBy S x l := by
  unfold stored
  rw [List.find?_eq_none]
  refine ⟨fun h x hx => ?_, fun h x _ hx => h x (of_decide_eq_true hx)⟩
  obtain ⟨y, hy, hx'⟩ := id hx
  exact h x (List.mem_range.2 (lt_of_getElem? hy)) (decide_eq_true hx)

/-- **After an O3 through the holder, no authority is stored in the leaf** (TS-038; S1 §62): the one that was there is over, and it was the only one. -/
theorem released_empty {a l c : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hi : StoredInv Θ st) (hh : HeldBy st.S a l) (hs : Succ c (.release a : Demand Θ) st o w st') : ∀ x, ¬ HeldBy st'.S x l := by
  rintro x ⟨z, hz, za, zo, zh⟩
  obtain ⟨y, hy, ya, yo, yh⟩ := hh
  have hS : st'.S = st.S.set (releaseEff (st.S.view c) a) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hne : x ≠ a := fun e => (succ_release hs).2.2.2.1 l (e ▸ ⟨z, hz, za, zo, zh⟩)
  rw [releaseEff_eq (show (st.S.view c).A[a]? = some y from hy)] at hS
  rw [hS] at hz
  have hz : ((st.S.view c).A.set a { y with active := false })[x]? = some z := hz
  rw [List.getElem?_set_ne (Ne.symm hne)] at hz
  exact hne (hi.storedUnique x a l ⟨z, hz, za, zo, zh⟩ ⟨y, hy, ya, yo, yh⟩)

/-- The state part of the second guarantee comes from the effect of the O3 (S1 §62; `succ_release`), if the content invariant holds in the represented states and the designated leaf is ordinary, with a type that admits each passive representation. -/
theorem residue_of {l c a : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hi : StoredInv Θ st) (hl : ContentLeaf Θ st.S l) (hv : ∀ a, Θ.Valid l (Θ.repr a)) (hh : HeldBy st.S a l) (hs : Succ c (.release a : Demand Θ) st o w st') : Residue Θ st st' a l := by
  obtain ⟨h₁, h₂, -, h₄, h₅⟩ := succ_release hs
  obtain ⟨y, hy, ya, yo, yh⟩ := hh
  have hS : st'.S = st.S.set (releaseEff (st.S.view c) a) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hD : st'.S.D = fun q => if y.holder = .place q then (st.S.D q).filter (· != a) else st.S.D q := by
    rw [releaseEff_eq (show (st.S.view c).A[a]? = some y from hy)] at hS; rw [hS]; rfl
  refine ⟨h₅ 0, fun q x => ?_, h₁, h₂, ⟨?_, ?_, hv a⟩, fun s vs hu => ?_⟩
  · rw [hD, yh]
    by_cases hq : q = l
    · subst hq; simp [List.mem_filter]
    · have : (Holder.place l = Holder.place q) ↔ False := ⟨fun e => hq (Holder.place.inj e).symm, False.elim⟩
      simp [this, hq]
  · rw [h₂]; exact hl.2.2.1
  · rw [h₁]; exact hi.storedRepr a l ⟨y, hy, ya, yo, yh⟩ hl
  · -- nothing else is stored in the leaf
    unfold followed
    rw [hu, Option.bind_some]
    rw [stored_none.2 (released_empty hi ⟨y, hy, ya, yo, yh⟩ hs)]; rfl

/-- **An authority that has ended never comes back** (TS-038: "Conversion of bits, copying, O4 and address reuse cannot reactivate the right"): whatever the program runs from a state where it exists and is inactive, it stays inactive. A new installation has another identity. -/
theorem never_again {P : Program Θ X} {E : Ext Θ X} {m : Mach} (hE : E.Lawful m) {σ σ' : Config (Ctl Θ X)} {h : List (Config (Ctl Θ X) × Act Θ X)} (hr : Run (Step P E m) (.running σ) h (.running σ')) {a : Nat} (hlt : a < σ.st.S.A.length) (hn : ¬ σ.st.S.flat.Active a) : ¬ σ'.st.S.flat.Active a :=
  fun h => hn ((run_counted hE hr).2.active_back h hlt)

/-! ## The independent values (TS-037) -/

/-- **The third guarantee of TS-055** (TS-037): each value that the declarations hold as independently endable is the place of a part of a carrier of the frame, and for each resolution of it: a crossed contract designates exactly this part as endable; each invariant of the crossed contracts has its justification; and for each represented
state and each successful O12 of this place, no usable place stops being usable, so no owned storage dies; no carrier of a protocol that the part belongs to was due, its own parts included; and each invariant that the designating contract does not name as ceasing with this end still holds. -/
def ValuedFaithful {Γ : Decls} (B : Published Γ) (G : Rules) (d : Plan Θ Empty) : Prop := ∀ h, Γ.valued h = true → (h.site = 0 ∧ ∃ b t p, B.Role b t p h.ix) ∧
  ∀ b t p, B.Role b t p h.ix → EndsAt B.ctx t p ∧ (∀ J v c n D rest, B.Binds b t p J v c n D rest → J.Justified B.ctx B.inv v) ∧
    ∀ (c : Nat) (st st' : Shared) (o : Obs) (w : Edge × Option LVal), StateOf Γ (G.on Γ d) d st → Succ c (.endV h.ix : Demand Θ) st o w st' →
      (∀ q, st.S.flat.Usable q → st'.S.flat.Usable q) ∧ (∀ r, B.Coupled b t p r ∨ partOf st.S.P r h.ix → ¬ Owing Θ st r) ∧ ∀ J v c, B.Requires b t p J v c → J.holds (spots B.ctx B.inv v c) st → J.holds (spots B.ctx B.inv v c) st'

/-- **The three guarantees of TS-055 together**, for a designated plan. Each one is asked apart; their conjunction alone says nothing of the losses on all the exits of a program. -/
structure Faithful {Γ : Decls} (B : Published Γ) (G : Rules) (d : Plan Θ Empty) : Prop where
  settles : SettlesFaithful Γ G d
  residual : ResidualFaithful B G d
  valued : ValuedFaithful B G d

/-- The O12 of a value that owns no storage kills no place (S1 §69, effect). -/
theorem end_spares {l c : Nat} {st st' : Shared} {o : Obs} {w : Edge × Option LVal} (hs : Succ c (.endV l : Demand Θ) st o w st') (hn : ∀ q, st.S.flat.Usable q → ¬ OwnedIn st.S.P l q) : ∀ q, st.S.flat.Usable q → st'.S.flat.Usable q := fun q hq => by
  have hS : st'.S = st.S.set (endUseEff (st.S.view c) l) := (kout_ok hs.1 hs.2.2.1).2.2.2
  have hu : (endUseEff st.S.flat l).Usable q := Classical.byContradiction fun h => hn q hq (EndFree.owned_of_endUseS hq fun h' => h ((EndFree.cleanup_usable _ q).2 h'))
  rw [hS]
  exact (S3.Usable.congr (s := endUseEff st.S.flat l) (s' := (st.S.set (endUseEff (st.S.view c) l)).flat) rfl rfl rfl).2 hu

end Ern.TypeSystem
