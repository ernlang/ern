import Ern.ControlFlow.Accept
import Ern.Corpus.ControlFlowScenes
import Ern.TypeSystem.Fidelity
import Ern.TypeSystem.Laws

/-!
# Type system corpus: two contracts with several leaf types (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-031 and TS-050 to TS-056. One family of contracts, `Θt`, with two flavors that are kept distinct (TS-056):

* the **inherited** one (`false`): the code 99, outside of the ordinary and passive codes, is due on every leaf type, invalid combinations included, and every type may owe. It satisfies the inherited condition `ByContents`;
* the **mixed** one (`true`): the code 1 is due at the phase types and neutral at the others, so a scalar 1 owes nothing. It satisfies the typed condition of TS-056. It does not satisfy `ByContents` on a frame that has a phase, by the dichotomy of TS-056.

The leaf types, by their codes: 0 a scalar, with the codes below 30; 1 the discriminant of a sum with two alternatives; 2 a pointer, with the passive codes 50 to 98; 3 the phase of a protocol that an O10 of its neutral code 0 closes; 4 an Atomic counter, with the codes 30 to 39; 5 the phase of a protocol that
no O10 closes. They are test contracts, and not those of the language.

**Domain** (TS-050): one type for each leaf index, given by a list `ts`, and the scalar type beyond it; one provider, whose units can all be released; a designation stored by one place.

* `coded`, `nonneg`: two declared invariants, one confined to a field and one that goes through a pointer; `coded_justified`, `nonneg_justified`: each one reads what its scope says, and nothing else;
* `valid_law`, `evenEnds`, `reservationsEnd`, `observed`, `observed_not_passive`: the laws that hold for both flavors;
* `byContents` for the inherited flavor, `byTyped` for both;
* `declares_of`: the inherited declaration law `Declares` for each designated plan whose local operations are in their contract;
* the neighbors: for each law, a contract close to these that violates it.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow

/-! ## Two declared invariants (TS-036) -/

/-- A declared invariant on the field of rank `i`, which reads this field only: its content, if there is one, is a boolean code. -/
def coded (i : Nat) : Inv := { scope := .paths [[.part i]], holds := fun at_ st => ∀ l, at_ [i] l → ∀ v, st.V l = some v → v < 2 }

/-- A declared invariant that goes through the pointer field of rank `i`, as `self.target.x >= 0.0` (TS-036): an access is stored there, and what it designates has a content of the codes that stand here for the nonnegative data, those below 15. -/
def nonneg (i : Nat) : Inv := { scope := .paths [[.part i, .deref]], holds := fun at_ st => ∀ l, at_ [i] l → ∃ a r v, HeldBy st.S a l ∧ region st.S r = st.S.flat.afp a ∧ st.V r = some v ∧ v < 15 }

/-- The invariant confined to a field reads this field only. -/
theorem coded_justified {Γ : TypeCtx} {I : Invariants} {t u : Ty} {i : Nat} {f : Form} (hc : Component Γ t i u) (hf : FormOf Γ I u f) : (coded i).Justified Γ I t := fun _ _ _ ha hj l hl v hv =>
  hj l hl v (by rw [← (ha l ⟨_, List.mem_singleton_self _, spots_read hc hf hl⟩).content]; exact hv)

/-- The invariant that goes through a pointer field reads the access stored there and what it designates, as its scope says. -/
theorem nonneg_justified {Γ : TypeCtx} {I : Invariants} {t u : Ty} {k : Mode} {i : Nat} {f : Form} (hc : Component Γ t i (.ptr k u)) (hf : FormOf Γ I u f) : (nonneg i).Justified Γ I t := fun _ _ _ ha hj l hl => by
  obtain ⟨a, r, v, h₁, h₂, h₃, h₄⟩ := hj l hl
  have s₁ := ha l ⟨_, List.mem_singleton_self _, spots_held hc hl⟩
  have s₂ := ha r ⟨_, List.mem_singleton_self _, spots_target hc hf hl h₁ h₂⟩
  exact ⟨a, r, v, (s₁.held a).2 h₁, by rw [s₂.parts, s₁.extent a h₁]; exact h₂, by rw [s₂.content]; exact h₃, h₄⟩

/-! ## The codes -/

/-- The due code of a flavor: 1 at the phase types for the mixed one, 99 for the inherited one. -/
def δ (m : Bool) : Nat := if m then 1 else 99

/-- The valid codes of each leaf type (TS-003, TS-031). A type without a constructor of these witnesses has the code 0 only. -/
def validAt (m : Bool) (t v : Nat) : Bool := match t with
  | 0 => decide (v < 30)
  | 1 => decide (v < 2)
  | 2 => decide (50 ≤ v ∧ v < 99)
  | 3 | 5 => decide (v = 0 ∨ v = δ m)
  | 4 => decide (30 ≤ v ∧ v < 40)
  | _ => decide (v = 0)

/-- The passive code of an authority (S3 B1.1.5): a code of the pointer type. -/
def passive (a : Nat) : Nat := 50 + a % 49

theorem passive_range (a : Nat) : 50 ≤ passive a ∧ passive a < 99 := by unfold passive; omega

/-- The codes that owe (TS-031, TS-056): the code 1 at a phase type, or the code 99 at every type. -/
def dueAtType (m : Bool) (t v : Nat) : Bool := if m then decide ((t = 3 ∨ t = 5) ∧ v = 1) else decide (v = 99)

/-- The bound on the types that may owe: exactly those with a due code for the mixed flavor (TS-031), and every type for the inherited one (TS-056). -/
def mayOweType (m : Bool) (t : Nat) : Bool := if m then decide (t = 3 ∨ t = 5) else true

/-- **The bound of the mixed flavor is precise** (TS-031: "The precise leaf bound is `∃ v, Due(t,v)`"). -/
theorem mayOwe_precise (t : Nat) : mayOweType true t = true ↔ ∃ v, dueAtType true t v = true := by simp [mayOweType, dueAtType]

/-! ## The operations -/

/-- The pure operations: the half of a scalar, and the test of a scalar for zero. -/
inductive TOp where
  | half
  | isZero
deriving DecidableEq, Repr

/-- The domain of the pure operations: one scalar of the type 0. -/
def tDom : TOp → List LVal → Prop
  | _, [.data [v]] => v < 30
  | _, _ => False

instance (f : TOp) (vs : List LVal) : Decidable (tDom f vs) := by unfold tDom; split <;> infer_instance

def tFn : TOp → List LVal → LVal
  | .half, [.data [v]] => .data [v / 2]
  | .isZero, [.data [v]] => .data [if v = 0 then 1 else 0]
  | _, _ => .data []

/-- The result type of each pure operation, as a local type: one code of a leaf type. -/
def tTy : TOp → Nat
  | .half => 0
  | .isZero => 1

/-- A local value of the local type `t`: one valid code of the leaf type `t` (TS-011). -/
def tLocal (m : Bool) (t : Nat) (v : LVal) : Prop := ∃ n, v = .data [n] ∧ validAt m t n = true

/-- The modification of the counter: it stays in the codes 30 to 39, and changes no other code (TS-052: "an operation confined to disjoint tagged integer codes, preserving other domains"). -/
def bump (n v : Nat) : Nat := if 30 ≤ v ∧ v < 40 then 30 + (v - 30 + n) % 10 else v

/-- The protocol of the resources (TS-030, TS-033): the value at `q` is one leaf, and the operation has written the neutral code there. A phase of the type 5 belongs to a protocol that no O10 closes. -/
def closes (ts : List Nat) (x : Performed) (st _ : Shared) (q : Nat) : Prop := ∃ l ∈ List.range st.S.P.length, region st.S q = [l] ∧ ts.getD l 0 ≠ 5 ∧ (l, 0) ∈ x.written

instance (ts : List Nat) (x : Performed) (st st' : Shared) (q : Nat) : Decidable (closes ts x st st' q) := by unfold closes; infer_instance

/-- No present content of the part is due at its type (TS-031: "exactly when no present content of its listed leaves is due at its type"). A content that is missing is no duty. It is the same at each boundary and for each endpoint. -/
def noneDue (m : Bool) (ty : Nat → Nat) : EndPoint → EndPart → Boundary → Prop
  | _, .place _ ls, _ => ∀ x ∈ ls, OptP x.2 (fun v => dueAtType m (ty x.1) v = false) True
  | _, .authority _, _ => True

instance (m : Bool) (ty : Nat → Nat) (e : EndPoint) (p : EndPart) (k : Boundary) : Decidable (noneDue m ty e p k) := by unfold noneDue; split <;> infer_instance

/-- **The contracts of the flavor `m`**: the leaf `l` has the type `ts[l]`, the leaves of the type 4 in `at4` are Atomic, and `sat` is the availability of the provider. -/
abbrev Θt (m : Bool) (ts : List Nat) (at4 : List Nat) (sat : Sat) : Contracts where
  ks := capK at4 sat
  L := mutexLayout
  pm := fun _ _ _ _ _ _ => false
  LTy := Nat
  LocalOK := tLocal m
  PureOp := TOp
  pureDom := tDom
  pureFn := tFn
  pureTy := tTy
  Valid l v := validAt m (ts.getD l 0) v = true
  RawOK _ v := v < 256
  ModOp := Unit
  modDom _ vs := ∃ n, vs = [.data [n]]
  modFn _ vs v := match vs with
    | [.data [n]] => bump n v
    | _ => v
  modRes _ _ v _ := .data [if 30 ≤ v ∧ v < 40 then v else 30]
  CmpOp := Bool
  cmpDom _ _ := True
  Match _ _ e v := e = v
  Strong q := q = true
  Protocol _ _ _ _ := False
  EndAdmissible := noneDue m fun l => ts.getD l 0
  Discharges := closes ts
  repr := passive
  ty l := ts.getD l 0
  ty_law l l' h v := ⟨by simp only [show ts.getD l 0 = ts.getD l' 0 from h], Iff.rfl⟩
  Depends _ _ _ _ := False

section
variable {m : Bool} {ts at4 : List Nat} {sat : Sat}

/-! ## The laws that hold for both flavors (TS-053, TS-054) -/

/-- **`ty_law`** (TS-053): two leaves of one type have the same valid codes and the same raw codes. It is the field of the contracts; two distinct positions of one type exist as soon as `ts` repeats one. -/
theorem valid_law {l l' : Nat} (h : (Θt m ts at4 sat).ty l = (Θt m ts at4 sat).ty l') (v : Nat) : ((Θt m ts at4 sat).Valid l v ↔ (Θt m ts at4 sat).Valid l' v) ∧ ((Θt m ts at4 sat).RawOK l v ↔ (Θt m ts at4 sat).RawOK l' v) := (Θt m ts at4 sat).ty_law l l' h v

/-- **`EvenEnds`** (TS-054): the admissibility of the end of a part is the same at each boundary, the release included, and in each context. -/
theorem evenEnds : EvenEnds (Θt m ts at4 sat) := fun _ _ _ _ _ _ _ h => h

/-- **`ReservationsEnd`** (TS-054): an authority that a frame holds has no duty of its own. -/
theorem reservationsEnd : ReservationsEnd (Θt m ts at4 sat) := fun _ _ => trivial

/-- The Atomic leaves have the type 4. -/
def CounterLeaves (ts at4 : List Nat) : Prop := ∀ l ∈ at4, ts.getD l 0 = 4

instance : Decidable (CounterLeaves ts at4) := by unfold CounterLeaves; infer_instance

/-- **`ObsInhabited`** (TS-053), for both machines and every index: a leaf that is not ordinary is Atomic, and has the code 30. The raw codes are more than the valid ones. -/
theorem observed (h : CounterLeaves ts at4) (k : Mach) : ObsInhabited (Θt m ts at4 sat) k := fun l hl => by
  have hm : l ∈ at4 := by
    by_cases hm : l ∈ at4
    · exact hm
    · exact absurd ⟨by simp [AtomicLeaf, testKS, hm], by simp [testKS, hm]⟩ hl
  refine ⟨30, ?_⟩
  cases k with
  | raw => show 30 < 256; decide
  | typed => show validAt m (ts.getD l 0) 30 = true; rw [h l hm]; rfl

/-- The separate condition of TS-053 on the passive codes does not hold: an observed leaf of these contracts has no passive code. Nothing below uses it. -/
theorem observed_not_passive {l : Nat} (hm : l ∈ at4) (h : CounterLeaves ts at4) (a : Nat) : ¬ (Θt m ts at4 sat).Valid l ((Θt m ts at4 sat).repr a) := fun hv => by
  have hv : validAt m (ts.getD l 0) (passive a) = true := hv
  rw [h l hm] at hv
  have := passive_range a
  simp only [validAt, decide_eq_true_eq] at hv; omega

theorem disjoint_sound : DDSound (Θt m ts at4 sat).ks.toK := fun _ _ h => h.elim

/-! ## The two conditions on the contents (TS-054, TS-056) -/

/-- **The typed condition of TS-056** for both flavors: the admissibility reads the types and the contents only. -/
theorem byTyped : ByTypedContents (Θt m ts at4 sat) := fun _ _ _ _ ls ls' _ hp => by
  have key : ∀ l : List (Nat × Option Nat), (∀ x ∈ l, OptP x.2 (fun v => dueAtType m (ts.getD x.1 0) v = false) True) ↔ ∀ y ∈ l.map (typedContent (Θt m ts at4 sat)), OptP y.2 (fun v => dueAtType m y.1 v = false) True := fun l => ⟨fun h y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx, fun h x hx => h _ (List.mem_map_of_mem hx)⟩
  show (∀ x ∈ ls, _) ↔ ∀ x ∈ ls', _
  rw [key, key]
  exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩

/-- **The inherited `ByContents`** for the inherited flavor (TS-054, TS-056): its due code does not depend on the type. -/
theorem byContents : ByContents (Θt false ts at4 sat) := fun _ _ _ _ ls ls' _ hp => by
  have key : ∀ l : List (Nat × Option Nat), (∀ x ∈ l, OptP x.2 (fun v => dueAtType false (ts.getD x.1 0) v = false) True) ↔ ∀ y ∈ l.map (·.2), OptP y (fun v => decide (v = 99) = false) True := fun l => ⟨fun h y hy => by obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact h x hx, fun h x hx => h _ (List.mem_map_of_mem hx)⟩
  show (∀ x ∈ ls, _) ↔ ∀ x ∈ ls', _
  rw [key, key]
  exact ⟨fun h y hy => h y (hp.mem_iff.2 hy), fun h y hy => h y (hp.mem_iff.1 hy)⟩

/-! ## `Declares` (TS-051, TS-052) -/

/-- What the judgment reads of these contracts by type (TS-051): the codes of a kind are its type. The data by position belong to each plan. -/
def rulesBy (m : Bool) : Rules where
  ty := id
  atomic := (· == 4)
  shared := (· == 4)
  sized := (· == 4)
  fixed _ := false
  valid := validAt m
  owes := dueAtType m
  mayOwe := mayOweType m
  stores := (· == 2)
  quiet := (· == 2)
  outer _ := false
  freeable := true

/-- The heads whose contract TS-052 quantifies over the operands: each position of `d` with one of them has the argument and result types of the operation. -/
def Fitted (G : Rules) {m : Bool} {ts at4 : List Nat} {sat : Sat} (d : Plan (Θt m ts at4 sat) Empty) : Prop := ∀ i, i < d.skel.size → G.domain i = true → match d.headAt i with
  | some (.value t v) => ∃ n, v = .data [n] ∧ validAt m t n = true
  | some (.pure f _) => G.args i = [0] ∧ G.out i = [tTy f]
  | some (.rmw _ _ _ _) => G.args i = [0] ∧ G.out i = [4]
  | _ => True

theorem headAt_lt {Θ : Contracts} {X : Type} {d : Plan Θ X} {i : Nat} {h : Head Θ X} (hi : d.headAt i = some h) : i < d.skel.size := by
  unfold Plan.headAt at hi
  split at hi
  · rename_i e; have := Plan.sub_size e; simp only [Plan.skel, Skel.size] at this; omega
  · cases hi

/-- A value that belongs to the type `t` is one of its codes: a valid leaf of the type and the declaration say the same. -/
theorem belongs_valid {G : Rules} (hG : G.valid = validAt m) {t v : Nat} (h : G.Belongs (Θt m ts at4 sat) t v) : validAt m t v = true := by
  rcases h with h | ⟨l, rfl, h⟩
  · rw [hG] at h; exact h
  · exact h

/-- **The modification keeps each valid code of each leaf type** (TS-052: "an operation confined to disjoint tagged integer codes, preserving other domains"). -/
theorem bump_valid {t n v : Nat} (hv : validAt m t v = true) : validAt m t (bump n v) = true := by
  unfold bump
  split
  · -- a code of the counter is valid at the types 4 and 0 only, and the second one is below 30
    unfold validAt at hv ⊢
    split at hv <;> simp only [decide_eq_true_eq] at hv ⊢ <;> first | omega | (cases m <;> simp [δ] at hv <;> omega)
  · exact hv

/-- **The declaration law on a designated plan** (TS-051, TS-052): `Declares` for the rules by type of the flavor `m`, whatever their data by position are, if the local operations of the plan have the types of their contract (`Fitted`). The seven fields by type hold for every argument; the operations of the plan are `value`,
`pure`, `rmw` and `cas`, each one for all the operands of its declared types, and the rmw for every valid leaf of every type. -/
theorem declares_of {G : Rules} (h₁ : G.valid = validAt m) (h₂ : G.owes = dueAtType m) (h₃ : G.mayOwe = mayOweType m) (h₄ : G.stores = (· == 2)) (h₅ : G.quiet = (· == 2)) {d : Plan (Θt m ts at4 sat) Empty} (hf : Fitted G d) : G.Declares (Θt m ts at4 sat) d where
  valid l v h := by rw [h₁] at h; exact h
  ends pt q ls k h := fun x hx => by
    cases hv : x.2 with
    | none => trivial
    | some v => have := h x hx v hv; rw [h₂] at this; exact this
  releases _ _ _ := trivial
  mayOwe t v h := by
    rw [h₂] at h; rw [h₃]
    cases m with
    | true => exact (mayOwe_precise t).2 ⟨v, h⟩
    | false => rfl
  stores l a h := by
    rw [h₄] at h
    have h : ts.getD l 0 = 2 := by simpa using h
    show validAt m (ts.getD l 0) (passive a) = true
    rw [h]; simp only [validAt, decide_eq_true_eq]; exact passive_range a
  quiet l a h := by
    rw [h₅] at h; rw [h₂]
    have h : ts.getD l 0 = 2 := by simpa using h
    show dueAtType m (ts.getD l 0) (passive a) = false
    have := passive_range a
    rw [h]; cases m
    · exact decide_eq_false (show ¬ passive a = 99 by omega)
    · rfl
  freeable _ _ _ := ⟨trivial, trivial⟩
  value i τ v hi hd := by have := hf i (headAt_lt hi) hd; rw [hi] at this; exact this
  pure i f args vs hi hd ha := by
    have := hf i (headAt_lt hi) hd; rw [hi] at this
    obtain ⟨ha', ho⟩ := this
    rw [ha'] at ha
    match vs, ha with
    | [v], ⟨hv, _⟩ =>
      have hv : v < 30 := by simpa [validAt] using belongs_valid h₁ hv
      refine ⟨hv, ?_, ?_⟩
      · cases f
        · exact ⟨v / 2, rfl, by simp [validAt, tTy]; omega⟩
        · exact ⟨if v = 0 then 1 else 0, rfl, by simp only [validAt, tTy]; split <;> decide⟩
      · cases f
        · exact ⟨[v / 2], rfl, by rw [ho]; exact ⟨.inl (by rw [h₁]; simp [validAt, tTy]; omega), trivial⟩⟩
        · exact ⟨[if v = 0 then 1 else 0], rfl, by rw [ho]; exact ⟨.inl (by rw [h₁]; simp only [validAt, tTy]; split <;> decide), trivial⟩⟩
  rmw i a o f args vs hi hd ha := by
    have := hf i (headAt_lt hi) hd; rw [hi] at this
    obtain ⟨ha', ho⟩ := this
    rw [ha'] at ha
    match vs, ha with
    | [n], _ =>
      refine ⟨⟨n, rfl⟩, fun l v hv => ⟨?_, ?_⟩⟩
      · exact bump_valid hv
      · refine ⟨[if 30 ≤ v ∧ v < 40 then v else 30], rfl, ?_⟩
        rw [ho]
        refine ⟨.inl ?_, trivial⟩
        rw [h₁]; simp only [validAt, decide_eq_true_eq]; split <;> omega
  cas _ _ _ _ _ _ _ _ _ _ _ := trivial

/-! ## The bearers of a duty (TS-030, TS-031, TS-033) -/

/-- A value owes exactly when a present content of one of its leaves is due at its type (TS-031, TS-054). -/
theorem owing_iff {st : Shared} {r : Nat} : Owing (Θt m ts at4 sat) st r ↔ st.S.flat.Usable r ∧ ∃ l ∈ region st.S r, ∃ v, st.V l = some v ∧ dueAtType m (ts.getD l 0) v = true := by
  unfold Owing
  refine and_congr Iff.rfl ?_
  constructor
  · rintro ⟨c, k, h⟩
    refine Classical.byContradiction fun hn => h fun x hx => ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    cases hv : st.V l with
    | none => trivial
    | some v => exact Bool.eq_false_iff.2 fun hd => hn ⟨l, hl, v, hv, hd⟩
  · rintro ⟨l, hl, v, hv, hd⟩
    refine ⟨0, .exit, fun h => ?_⟩
    have := h (l, st.V l) (List.mem_map_of_mem hl)
    rw [hv] at this
    have this : dueAtType m (ts.getD l 0) v = false := this
    rw [hd] at this; cases this

/-- **The bearer of a duty is one phase leaf** (TS-030: "a real part"): the least part that owes is the leaf of the due content. The duty is not counted again at its parent. -/
theorem bearer_leaf {st : Shared} (hw : WF3 st.S.flat) {r : Nat} (h : Bearer (Θt m ts at4 sat) st r) : region st.S r = [r] ∧ ∃ v, st.V r = some v ∧ dueAtType m (ts.getD r 0) v = true := by
  obtain ⟨ho, hm⟩ := h
  obtain ⟨hu, l, hl, v, hv, hd⟩ := owing_iff.1 ho
  obtain ⟨h₁, h₂, h₃⟩ := mem_footprint.1 hl
  have hr : region st.S l = [l] := footprint_leaf h₂ h₁
  have : l = r := Classical.byContradiction fun hne => hm l h₃ hne (owing_iff.2 ⟨usable_of_partOf hw _ _ _ (Nat.lt_succ_self _) h₃ hu, l, by rw [hr]; exact List.mem_singleton_self _, v, hv, hd⟩)
  subst this; exact ⟨hr, v, hv, hd⟩

/-- **The O10 of the neutral code discharges the carrier that it overwrites** (TS-033), for every context, every place and every state with the content invariant, if no leaf of this place has the type 5: the resource has declared this operation, the operation moves nothing, and nothing is due there after it. -/
theorem closing_discharges {X : Type} {c a p : Nat} {o : Obs} {w : Edge × Option LVal} {st st' : Shared} (h5 : ∀ l ∈ region st.S p, ts.getD l 0 ≠ 5) (hi : ContentInv (Θt m ts at4 sat) st) (hs : Succ c (.write a p [0] : Demand (Θt m ts at4 sat)) st o w st') {r : Nat}
    (hr : Overwritten (Rec.of c (.write a p [0]) o st st' : Rec (Θt m ts at4 sat) X) r) : (Rec.of c (.write a p [0]) o st st' : Rec (Θt m ts at4 sat) X).Discharges r := by
  obtain ⟨hb, l, hl, hw⟩ := hr
  obtain ⟨hreg, v, hv, hd⟩ := bearer_leaf hi.kernel.1.1.2 hb
  have hreg : region st.S r = [r] := hreg
  have hl : l ∈ region st.S r := hl
  rw [hreg, List.mem_singleton] at hl; subst hl
  have hw : l ∈ ((region st.S p).zip [0]).map (·.1) := hw
  have hlen : [0].length = (region st.S p).length := hs.2.1.2.2.2.1
  have hp : region st.S p = [l] := by
    cases hp : region st.S p with
    | nil => rw [hp] at hlen; cases hlen
    | cons x xs =>
      rw [hp] at hlen hw
      have : xs = [] := List.length_eq_zero_iff.1 (by simpa using hlen.symm)
      subst this; simp at hw; rw [hw]
  have hP : st'.S.P = st.S.P := by rw [(kout_ok hs.1 hs.2.2.1).2.2.2]; rfl
  have hlt : l < st.S.P.length := hb.1.1.lt
  refine ⟨id, ⟨l, List.mem_range.2 hlt, hreg, h5 l (by rw [hp]; exact List.mem_singleton_self _), ?_⟩, fun ho => ?_⟩
  · show (l, 0) ∈ (region st.S p).zip [0]; rw [hp]; exact List.mem_singleton_self _
  · obtain ⟨-, l', hl', v', hv', hd'⟩ := owing_iff.1 ho
    have hl' : l' ∈ footprint st'.S.P l := hl'
    rw [hP] at hl'
    have hl' : l' ∈ region st.S l := hl'
    rw [hreg, List.mem_singleton] at hl'; subst hl'
    have hV : st'.V l' = some 0 := by
      have ho : Ordinary (Θt m ts at4 sat) l' := ((hi.stored.vInvO l').1 (by rw [show st.V l' = some v from hv]; nofun)).2.2.2
      rw [hs.2.2.2.1]; show setContents _ st.V (region st.S p) [0] l' = _
      rw [hp]; simp [setContents, ho, assoc]
    have hv' : st'.V l' = some v' := hv'
    rw [hV] at hv'; cases hv'
    revert hd'; cases m <;> simp [dueAtType]

end

end Ern.Corpus.TypeSystem
