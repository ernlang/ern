import Ern.Corpus.TypeSystemChoosing
import Ern.Corpus.TypeSystemCounting
import Ern.Corpus.TypeSystemHanding
import Ern.Corpus.TypeSystemLending

/-!
# Type system corpus: the two instances of the contract laws (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-031 and TS-050 to TS-056. One contract for each flavor, `stage.Θ m`, and the four designated plans of `Ern.Corpus.TypeSystemPlans`.

* `inserted_entries`, `inserted_default`: an end that the designation inserts has no position in the source, and the default entries (TS-051);
* `inherited_laws`: **the six inherited laws on the inherited flavor** (TS-051 to TS-054), jointly, for the four designated plans;
* `mixed_laws`: **the five others, the typed condition and the precise bound on the mixed flavor** (TS-031, TS-056), which does not have the inherited condition (`mixed_not_byContents`, `typed_not_inherited`). The three guarantees of TS-055 are in `Ern.Corpus.TypeSystemFidelity`;
* the neighbors: for each law, a contract or data close to these that violate it;
* `tags_apart`: at one state, a valid and an invalid code of a discriminant (TS-008).

**Domain**: one type for each leaf index, one provider for units of one leaf, and a designation stored by one place (TS-050). They are limits of this evidence, and no rule of the language. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Stage

/-- **An inserted end has the default entries** (TS-051: "An inserted end has no original position"), for any contracts, plans and data: a false domain, no discharge, and empty lists of arguments and results. -/
theorem inserted_entries {Θ : Contracts} {X : Type} (Γ : Decls) (G : Rules) {d : Plan Θ X} {i : Nat} (h : (d.trace 0)[i]? = some none) :
    (G.on Γ d).domain i = false ∧ (G.on Γ d).settles i = none ∧ (G.on Γ d).args i = [] ∧ (G.on Γ d).out i = [] ∧ (G.on Γ d).route i = [] := by
  simp [Rules.on, h]

/-- **The ends that the designation inserts** (TS-051: "An inserted end has no original position"): the O3 of the residual in `lent`, and the O12 of the view in `counted`. Their entries are the defaults: a false domain, no discharge, and empty lists of arguments and results. -/
theorem inserted_default : ∀ m, ((lent m).headAt 21).map Head.skel = some (.fin (.release (.var 20))) ∧ ((counted m).headAt 17).map Head.skel = some (.fin (.endV (.var 7))) ∧
    ((lent m).trace 0)[21]? = some none ∧ ((counted m).trace 0)[17]? = some none ∧
    (let G := (Gs m (lending m)).on (Γs m (lending m)) (lent m); G.domain 21 = false ∧ G.settles 21 = none ∧ G.args 21 = [] ∧ G.out 21 = []) ∧
    (let G := (Gs m (counting m)).on (Γs m (counting m)) (counted m); G.domain 17 = false ∧ G.settles 17 = none ∧ G.args 17 = [] ∧ G.out 17 = []) := by
  intro m; cases m <;> decide +kernel

/-! ## The six inherited laws (TS-051 to TS-054) -/

/-- **The six inherited laws, together, on the inherited flavor**, for the four designated plans, two of which have an inserted end: `Declares` on `G₀.on Γ d` (TS-051, TS-052), `ty_law` (TS-053), `EvenEnds`, `ByContents` and `ReservationsEnd` (TS-054), and `ObsInhabited` for both machines (TS-053). The quantifiers are the inherited ones. -/
theorem inherited_laws : (((Gs false (lending false)).on (Γs false (lending false)) (lent false)).Declares (stage.Θ false) (lent false) ∧ ((Gs false (handing false)).on (Γs false (handing false)) (handed false)).Declares (stage.Θ false) (handed false) ∧
      ((Gs false (counting false)).on (Γs false (counting false)) (counted false)).Declares (stage.Θ false) (counted false) ∧
      ((Gs false (choosing false)).on (Γs false (choosing false)) (chosen false)).Declares (stage.Θ false) (chosen false)) ∧
    (∀ l l', (stage.Θ false).ty l = (stage.Θ false).ty l' → ∀ v, ((stage.Θ false).Valid l v ↔ (stage.Θ false).Valid l' v) ∧ ((stage.Θ false).RawOK l v ↔ (stage.Θ false).RawOK l' v)) ∧
    EvenEnds (stage.Θ false) ∧ ByContents (stage.Θ false) ∧ ReservationsEnd (stage.Θ false) ∧ ObsInhabited (stage.Θ false) .raw ∧ ObsInhabited (stage.Θ false) .typed :=
  ⟨⟨(lending_verdict false).declares, (handing_verdict false).declares, (counting_verdict false).declares, (choosing_verdict false).declares⟩, fun _ _ h => valid_law h, evenEnds, byContents, reservationsEnd, observed stage_sane.counterLeaves .raw, observed stage_sane.counterLeaves .typed⟩

/-- **The laws of the mixed flavor, together** (TS-031, TS-056): the five other inherited ones, the typed condition in place of the inherited one, and the precise bound on the types that may owe. -/
theorem mixed_laws : (((Gs true (lending true)).on (Γs true (lending true)) (lent true)).Declares (stage.Θ true) (lent true) ∧ ((Gs true (handing true)).on (Γs true (handing true)) (handed true)).Declares (stage.Θ true) (handed true) ∧
      ((Gs true (counting true)).on (Γs true (counting true)) (counted true)).Declares (stage.Θ true) (counted true) ∧
      ((Gs true (choosing true)).on (Γs true (choosing true)) (chosen true)).Declares (stage.Θ true) (chosen true)) ∧
    (∀ l l', (stage.Θ true).ty l = (stage.Θ true).ty l' → ∀ v, ((stage.Θ true).Valid l v ↔ (stage.Θ true).Valid l' v) ∧ ((stage.Θ true).RawOK l v ↔ (stage.Θ true).RawOK l' v)) ∧
    EvenEnds (stage.Θ true) ∧ ByTypedContents (stage.Θ true) ∧ ReservationsEnd (stage.Θ true) ∧ ObsInhabited (stage.Θ true) .raw ∧ ObsInhabited (stage.Θ true) .typed ∧
    ∀ t, (rulesBy true).mayOwe t = true ↔ ∃ v, (rulesBy true).owes t v = true :=
  ⟨⟨(lending_verdict true).declares, (handing_verdict true).declares, (counting_verdict true).declares, (choosing_verdict true).declares⟩, fun _ _ h => valid_law h, evenEnds, byTyped, reservationsEnd, observed stage_sane.counterLeaves .raw, observed stage_sane.counterLeaves .typed, mayOwe_precise⟩

/-- The laws are about leaves that exist: the scalars 0 and 2 are two positions of one type, as the phases 10 and 12, the leaf 13 is not ordinary, and one code is due at the phase 10 and neutral at the scalar 2. -/
theorem laws_inhabited (m : Bool) : (stage.Θ m).ty 0 = (stage.Θ m).ty 2 ∧ (stage.Θ m).ty 10 = (stage.Θ m).ty 12 ∧ ¬ Ordinary (stage.Θ m) 13 ∧ (stage.Θ true).Valid 2 1 ∧ (stage.Θ true).Valid 10 1 ∧
    dueAtType true ((stage.Θ true).ty 10) 1 = true ∧ dueAtType true ((stage.Θ true).ty 2) 1 = false := by
  refine ⟨rfl, rfl, ?_, by decide, by decide, by decide, by decide⟩
  cases m <;> decide

/-! ## The scope of the inherited condition (TS-056) -/

/-- The mixed flavor refuses the end of an open phase. -/
theorem mixed_refuses (e : EndPoint) (k : Boundary) : ¬ (stage.Θ true).EndAdmissible e (.place 10 [(10, some 1)]) k := fun h => by
  have := h (10, some 1) (List.mem_singleton_self _); revert this; decide

/-- **The mixed flavor does not satisfy the inherited condition** (TS-056), by the general dichotomy: it refuses an end, and the scalar type may not owe. -/
theorem mixed_not_byContents : ¬ ByContents (stage.Θ true) := not_byContents (lending_verdict true).declares (mixed_refuses ⟨0, ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩⟩ .exit) (l := 2) (by decide)

/-- **The converse of `ByContents.typed` fails** (TS-056: "The converse fails for a common numeric code due at one type and neutral at another"). -/
theorem typed_not_inherited : ∃ Θ : Contracts, ByTypedContents Θ ∧ ¬ ByContents Θ := ⟨_, byTyped, mixed_not_byContents⟩

/-! ## A neighbor of each law that violates it -/

/-- **`Declares`**: the same rules with a false declaration by type. A bound that forgets the phase violates `mayOwe`; a scalar 1 that the rules hold due while the contract refuses nothing is harmless, but a phase 1 that they hold neutral violates `ends`. -/
theorem declares_neighbors : ¬ ({ (Gs true (lending true)).on (Γs true (lending true)) (lent true) with mayOwe := fun _ => false } : Rules).Declares (stage.Θ true) (lent true) ∧
    ¬ ({ (Gs true (lending true)).on (Γs true (lending true)) (lent true) with owes := fun _ _ => false } : Rules).Declares (stage.Θ true) (lent true) :=
  ⟨fun h => Bool.false_ne_true (h.mayOwe 3 1 (by decide)), fun h => mixed_refuses ⟨0, ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩⟩ .exit (h.ends _ _ _ _ fun _ _ _ _ => rfl)⟩

/-- The increment of TS-052 without a tag: it gives 2 for the boolean code 1. -/
abbrev untagged : Contracts := { stage.Θ true with modFn := fun _ _ v => v + 1 }

/-- **`Declares`, the modification** (TS-052: "An untagged increment mapping boolean code 1 to 2 fails for a two-code boolean domain"): whatever the plan declares, its obligation ranges over the discriminant 3 too. The positive twin is `bump`, in `mixed_laws`. -/
theorem untagged_breaks : ¬ ∀ l v, untagged.Valid l v → untagged.Valid l (untagged.modFn () [.data [1]] v) := fun h => by have := h 3 1 (by decide); revert this; decide

/-- The law `ty_law` on its data (TS-053): it is a field of `Contracts`, so a neighbor that violates it is no contract, and is given by its types and its codes alone. -/
def TyLaw (ty : Nat → Nat) (V R : Nat → Nat → Prop) : Prop := ∀ l l', ty l = ty l' → ∀ v, (V l v ↔ V l' v) ∧ (R l v ↔ R l' v)

/-- **`ty_law`**: the data of these contracts have it, and not their neighbor where the discriminant 3 is given the type of the scalars, with its two codes. -/
theorem tyLaw_neighbor : TyLaw (stage.Θ true).ty (stage.Θ true).Valid (stage.Θ true).RawOK ∧ ¬ TyLaw (fun l => if l = 3 then 0 else (stage.Θ true).ty l) (stage.Θ true).Valid (stage.Θ true).RawOK :=
  ⟨(stage.Θ true).ty_law, fun h => by have := (h 3 2 rfl 5).1.2 (by decide); revert this; decide⟩

/-- **`EvenEnds`**: a contract that admits the end of an open phase at an exit, and refuses it at a release, violates it. -/
theorem evenEnds_neighbor : ¬ EvenEnds { stage.Θ true with EndAdmissible := fun e p k => match k with | .exit => True | _ => noneDue true (stage.Θ true).ty e p k } := fun h => by
  have := h 0 0 ⟨{ C := [⟨[0], .live, none⟩], nF := 1, P := List.replicate 11 ⟨none, .frame 0, 0⟩, I := fun _ => .init, A := [], D := fun _ => [], dead := fun _ => false, pins := [] }, fun _ => some 1, ⟨[], []⟩⟩ 10 .exit (.release 0) trivial trivial
  have := this (10, some 1) (by decide +kernel); revert this; decide

/-- **`ByContents`**: the mixed flavor is the neighbor (`mixed_not_byContents`). **`ByTypedContents`**: a contract that reads the index of the leaf violates it. -/
theorem byTyped_neighbor : ¬ ByTypedContents { stage.Θ true with EndAdmissible := fun _ p _ => match p with | .place _ ls => ∀ x ∈ ls, x.1 ≠ 2 | _ => True } := fun h => by
  have := (h ⟨0, ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩⟩ ⟨0, ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩⟩ 0 0 [(0, none)] [(2, none)] .exit (.refl _)).1 (by simp)
  exact this (2, none) (List.mem_singleton_self _) rfl

/-- **`ReservationsEnd`**: a contract that gives a duty to a bare authority violates it (TS-030: "A bare frame-held authority alone creates no resource duty"). -/
theorem reservationsEnd_neighbor : ¬ ReservationsEnd { stage.Θ true with EndAdmissible := fun _ p _ => match p with | .authority _ => False | _ => True } := fun h => h ⟨0, ⟨SC.ofS3 (S3.init []), fun _ => none, ⟨[], []⟩⟩⟩ 0

/-- **`ObsInhabited`**: an Atomic leaf whose type has no valid code violates it on the typed machine, and not on the raw one (TS-053: "A nonordinary leaf with empty required domain refutes this condition without requiring an execution"). No leaf has to exist in a state. -/
theorem observed_neighbor : ¬ ObsInhabited { stage.Θ true with Valid := fun _ _ => False, ty_law := fun l l' h v => ⟨Iff.rfl, ((stage.Θ true).ty_law l l' h v).2⟩ } .typed ∧
    ObsInhabited { stage.Θ true with Valid := fun _ _ => False, ty_law := fun l l' h v => ⟨Iff.rfl, ((stage.Θ true).ty_law l l' h v).2⟩ } .raw ∧
    ¬ ObsInhabited { stage.Θ true with RawOK := fun _ _ => False, ty_law := fun l l' h v => ⟨((stage.Θ true).ty_law l l' h v).1, Iff.rfl⟩ } .raw :=
  ⟨fun h => (h 13 (by decide)).elim fun _ h => h, fun _ _ => ⟨0, show 0 < 256 by decide⟩, fun h => (h 13 (by decide)).elim fun _ h => h⟩

/-! ## A valid and an invalid code (TS-008) -/

/-- A state with one place, the discriminant 3 of the frame, which is `Init` with the code `v`; its root authority is held by the current frame. -/
def tagged (v : Nat) : Shared := ⟨{ C := [⟨[0], .live, none⟩], nF := 1, P := List.replicate 4 ⟨none, .frame 0, 1⟩, I := fun _ => .init, A := (List.range 4).map fun l => ⟨.modify, none, [l], .frame 0, true⟩, D := fun _ => [], dead := fun _ => false, pins := [] }, fun _ => some v, ⟨[], []⟩⟩

/-- **With equal initialization and permissions, a valid code of the discriminant decodes, and an invalid one fails the typed formation** (TS-008, TS-006): under both flavors, the two states differ by the datum only, each condition of the O9 holds in both, and the raw decoding admits both codes. The typed read is legal for the code 1. For the code 7, the kernel
conditions hold, and the typed contract is the condition that fails. -/
theorem tags_apart (m : Bool) : (tagged 1).S = (tagged 7).S ∧ (stage.Θ m).RawOK 3 7 ∧ Legal 0 (.readV 3 3 : Demand (stage.Θ m)) (tagged 1) ∧ KPre 0 (.readV 3 3 : Demand (stage.Θ m)) (tagged 7) ∧ ¬ Legal 0 (.readV 3 3 : Demand (stage.Θ m)) (tagged 7) := by
  have hk : ∀ v, KPre 0 (.readV 3 3 : Demand (stage.Θ m)) (tagged v) := fun v => by show Read3Pre ((tagged 0).S.view 0) 3 (region (tagged 0).S 3); decide +kernel
  have hr : ∀ v, region (tagged v).S 3 = [3] := fun v => by show region (tagged 0).S 3 = [3]; decide +kernel
  refine ⟨rfl, by cases m <;> decide, ⟨hk 1, encap_empty rfl (hk 1), by decide +kernel, fun l _ h => ?_, fun l hl ha => ?_, fun l hl _ => ?_⟩, hk 7, fun h => ?_⟩
  · simp only [testKS] at h; split at h <;> cases h
  · rw [hr, List.mem_singleton] at hl; subst hl; exact absurd ha (by cases m <;> decide)
  · rw [hr, List.mem_singleton] at hl; subst hl; show validAt m 1 1 = true; cases m <;> decide
  · have := h.2.2.2.2.2 3 (by rw [hr]; exact List.mem_singleton_self _) (by cases m <;> decide)
    revert this; show ¬ validAt m 1 7 = true; cases m <;> decide

end Ern.Corpus.TypeSystem
