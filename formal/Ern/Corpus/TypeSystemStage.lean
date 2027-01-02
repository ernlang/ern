import Ern.ControlFlow.Verdict
import Ern.Corpus.ControlFlowBranching
import Ern.Corpus.TypeSystemContracts

/-!
# Type system corpus: accepted plans under the typed contracts (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-050 and TS-051. A harness for the plans of the two flavors.

* `Stage`: the frame of an entry, whose kinds are the leaf types (TS-050, "a type `ty(l)` for each leaf index"), and its end declarations; the provider is the place 0, and the owner slot of the units the place 1;
* `Stage.decls`, `Stage.rules`: the declarations and the base rules of a plan: the data by type of the flavor, and for each position those of its head;
* `Stage.Verdict`, with `contracted` and `accepted`: a plan that the computed verdict accepts is accepted as a program, under the contracts of its stage. Nothing here assumes the legality of a request;
* `Stage.Verdict.point`, `Stage.Verdict.state`: every configuration that the program of an accepted plan reaches is represented, with the bindings of its names (TS-033); `Stage.unowned`: in a represented state, only the slot owns storage;
* `Stage.reaches`, `Stage.performs`, `Stage.performs_at`: the executions of an accepted program, from its verdict: each request is legal by `verdict_run`, so only the observation has to be admissible.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow

/-- The frame of an entry: the shape of its places, whose kind is a leaf type, with its end declarations, the places that hold a stored access with the name of their holder, and its Atomic leaves. -/
structure Stage where
  frame : UnitShape
  residual : List Nat := []
  valued : List Nat := []
  /-- A name whose operations go through the holder that another name designates (S3 B3.2.2). -/
  via : List (Nat × Nat) := []
  /-- The names of the parts of the units: their operations go through the owner slot. -/
  units : List Nat := []
  counters : List Nat := []

namespace Stage
variable (E : Stage) (m : Bool)

/-- The types of the leaf indices of the frame (TS-050). -/
def types : List Nat := E.frame.map (·.2)

/-- The provider 0 and the owner slot 1 (S3 B2.1.4). -/
abbrev reserve : Reserve := ⟨0, [1]⟩

/-- The provider has room for one place. -/
abbrev room (at4 : List Nat) : Sat := (limited (wK at4) reserve 1).toK.Satisfiable

instance (at4 : List Nat) (p : Nat) (ls : LocalShape) (s : S3) : Decidable (room at4 p ls s) :=
  inferInstanceAs (Decidable (if p = reserve.prov then load reserve s + ls.length ≤ 1 else True))

/-- The contracts of the stage. -/
abbrev Θ : Contracts := Θt m E.types E.counters (room E.counters)

abbrev Body := Plan (E.Θ m) Empty

/-- The root authority of the value that contains the place `x`: the roots have their authorities in their order. -/
def authOf (x : Nat) : Nat := (Decls.rootsOf E.frame).idxOf ((List.range E.frame.length).foldl (fun y _ => ((E.frame[y]?).bind (·.1)).getD y) x)

/-- The names of the entry: each place from 2 on has its number, and the two reserved places their internal names. -/
def names : List (NKey × Nat × Nat) := (List.range' 2 (E.frame.length - 2)).map (fun x => (nVar x, E.authOf x, x)) ++ [(nLit 0 0, 0, 0), (nLit 1 1, 1, 1)]

def env : Env := fun n => if 2 ≤ n ∧ n < E.frame.length then some (.desig (E.authOf n) n) else none

/-- The datum of a position that is read on its head. -/
def byHead {E : Stage} {m : Bool} {α : Type} (b : E.Body m) (f : Head (E.Θ m) Empty → α) (z : α) (i : Nat) : α := ((b.heads[i]?).bind id).elim z f

/-- The declarations that the designation reads. -/
def decls (b : E.Body m) : Decls where
  places := E.frame
  entry := { names := E.names.map fun x => (x.1, .desig (root x.2.1) (root x.2.2))
             rights := (Decls.rootsOf E.frame).zipIdx.map fun x => (root x.2, { foot := [root x.1] }) }
  residual r := decide (r.site = 0 ∧ r.ix ∈ E.residual)
  valued r := decide (r.site = 0 ∧ r.ix ∈ E.valued)
  route := byHead b (fun h => match namesOf h.skel with
    | [x] => if x ∈ E.units then [inner₀ 1] else match pick E.via x with | some y => [.var y] | none => []
    | _ => []) []

/-- The types of the operands and of the result of a local operation, from its head (TS-052). -/
def argsOf : Head (E.Θ m) Empty → List Nat
  | .pure _ _ | .rmw _ _ _ _ => [0]
  | .cas _ _ _ _ _ _ => [4]
  | _ => []
def outOf : Head (E.Θ m) Empty → List Nat
  | .pure f _ => [tTy f]
  | .rmw _ _ _ _ => [4]
  | _ => []
def localOp : Head (E.Θ m) Empty → Bool
  | .value _ _ | .pure _ _ | .rmw _ _ _ _ | .cas _ _ _ _ _ _ => true
  | _ => false

/-- The base rules: the data by type of the flavor (`rulesBy`), the facts of the entry, and for each position the data of its head, with the declared discharges `settles`. -/
def rules (b : E.Body m) (settles : Head (E.Θ m) Empty → Bool) : Rules :=
  { rulesBy m with
    rights := (Decls.rootsOf E.frame).length
    cap := 1
    entry := frameFacts (E.decls m b) .skip 0 E.names
    domain := byHead b (localOp E m) false
    args := byHead b (argsOf E m) []
    out := byHead b (outOf E m) []
    truth := fun _ => 1
    settles := byHead b (fun h => if settles h then some true else none) none }

/-- The program of a designated plan: the fixed prefix initializes the provider. -/
abbrev prog {E : Stage} {m : Bool} (d : E.Body m) : Program (E.Θ m) Empty := framed E.frame E.env 0 reserve.prov 1 d

/-- What the harness asks of a stage, decided once: a well-formed frame whose places 0 and 1 are isolated scalar leaves, and Atomic leaves of the type 4 exactly. -/
structure Sane (E : Stage) : Prop where
  wf : ShapeOK 0 (LocalShape.toShape E.frame)
  names : ∀ n ∈ E.names, n.2.1 < (Decls.rootsOf E.frame).length ∧ n.2.2 < E.frame.length ∧ frameVals E.env n.1 = some (.desig n.2.1 n.2.2)
  reserved : ∀ x ∈ [0, 1], x ∈ Decls.rootsOf E.frame
  provider : (Decls.rootsOf E.frame)[0]? = some 0
  scalar : E.types.getD 0 0 = 0
  counters : ∀ l ∈ List.range E.frame.length, E.types.getD l 0 = 4 ↔ l ∈ E.counters
  within : ∀ l ∈ E.counters, l < E.frame.length

instance : Decidable E.Sane := decidable_of_iff (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _) ⟨fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩, fun ⟨a, b, c, d, e, f, g⟩ => ⟨a, b, c, d, e, f, g⟩⟩

variable {E m}

theorem Sane.counterLeaves (h : E.Sane) : CounterLeaves E.types E.counters := fun l hl => (h.counters l (List.mem_range.2 (h.within l hl))).2 hl

/-- A place whose kind is its type is in the class of this kind. -/
theorem kinded (h : E.Sane) {G : Rules} (hG : G.ty = id ∧ G.atomic = (· == 4) ∧ G.shared = (· == 4) ∧ G.sized = (· == 4)) {k i : Nat} (hk : k = E.types.getD i 0) : Kinded (E.Θ m) G k i := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hG
  have hi : k = 4 ↔ i ∈ E.counters := by
    rw [hk]
    by_cases hl : i < E.frame.length
    · exact h.counters i (List.mem_range.2 hl)
    · have : E.types.getD i 0 = 0 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [types, List.length_map]; omega)]; rfl
      rw [this]; exact ⟨nofun, fun hm => absurd (h.within i hm) hl⟩
  constructor
  · rw [h₁]; exact hk
  · rw [h₂]; simp only [beq_iff_eq, hi]; simp [AtomicLeaf, testKS]; exact fun _ => rfl
  · simp only [testKS]; split <;> nofun
  · exact fun _ => id
  · rw [h₃]; simp only [beq_iff_eq, hi]; exact id
  · rw [h₄]; simp only [beq_iff_eq, hi, ZeroAtomic, testKS]; intro hm; simp [hm]

theorem rulesBy_ok {d : E.Body m} {b : E.Body m} {s : Head (E.Θ m) Empty → Bool} : let G := (E.rules m b s).on (E.decls m b) d
    G.ty = id ∧ G.atomic = (· == 4) ∧ G.shared = (· == 4) ∧ G.sized = (· == 4) := ⟨rfl, rfl, rfl, rfl⟩

/-- The units of the plan are one scalar leaf: their indices are beyond the frame. -/
def ScalarUnits (b d : E.Body m) : Prop := ∀ i < d.skel.size, ∀ j < ((E.decls m b).shape d.skel (i + 1)).length, kindOf (E.decls m b) d.skel ⟨i + 1, j, false⟩ = 0

instance (b d : E.Body m) : Decidable (ScalarUnits b d) := by unfold ScalarUnits; infer_instance

/-- What is decided once for a plan `b` and its designated plan `d`: the facts of the entry do not read the plan, the reserved places are leaves, and each unit is one scalar leaf. -/
structure Checked (b d : E.Body m) : Prop where
  facts : frameFacts (E.decls m b) d.skel 0 E.names = frameFacts (E.decls m b) .skip 0 E.names
  leaves : ∀ x ∈ [0, 1], ((E.decls m b).kids d.skel ⟨0, x, false⟩).isEmpty = true
  units : ScalarUnits b d

instance (b d : E.Body m) : Decidable (Checked b d) := decidable_of_iff (_ ∧ _ ∧ _) ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- The declared entry of the program (S3 B3.6.5). -/
theorem declared (h : E.Sane) {b d : E.Body m} (hc : Checked b d) {s : Head (E.Θ m) Empty → Bool} : Declared (E.decls m b) ((E.rules m b s).on (E.decls m b) d) d reserve E.frame E.env 0 1 E.names where
  shape := rfl
  wf := h.wf
  rights := rfl
  own _ _ := rfl
  kinds j hj := kinded h rulesBy_ok (by
    show (((E.frame)[j]?).map (·.2)).getD 0 = _
    rw [List.getD_eq_getElem?_getD]; simp [types])
  facts f := by rw [show frameFacts (E.decls m b) d.skel reserve.prov E.names = _ from hc.facts]; exact Iff.rfl
  names := h.names
  scalars x vs := by unfold env; split <;> nofun
  env x v h := by
    unfold env at h; split at h
    · rename_i hx; cases h; simp only [LVal.Tidy, Reserve.Has, List.mem_singleton]; omega
    · cases h
  reserved x hx := by
    have hx : x ∈ [0, 1] := by simpa [Reserve.Has] using hx
    exact ⟨h.reserved x hx, hc.leaves x hx⟩
  provider := h.provider
  valid := by show validAt m (E.types.getD 0 0) 1 = true; rw [h.scalar]; rfl
  settled := by show dueAtType m (E.types.getD 0 0) 1 = false; rw [h.scalar]; cases m <;> rfl

theorem init (d : E.Body m) : InitContract (prog d) where
  disjoint := disjoint_sound
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt_zero _)⟩
  valid l v h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-- The operation that a part of a plan is, if it is one. -/
def operation {Θ : Contracts} {X : Type} : Plan Θ X → Option (Head Θ X)
  | .op h _ _ _ => some h
  | _ => none

theorem sub_heads {Θ : Contracts} {X : Type} : ∀ (p : Plan Θ X) (i : Nat) (q : Plan Θ X), p.sub i = some q → p.heads[i]? = some (operation q)
  | p, 0, q, h => by
    have : p = q := by cases p <;> simpa [Plan.sub] using h
    subst this; cases p <;> rfl
  | .op _ _ p q, i + 1, r, h | .seq p q, i + 1, r, h | .cond _ p q, i + 1, r, h | .edge _ p q, i + 1, r, h => by
    simp only [Plan.sub] at h
    simp only [Plan.heads, List.getElem?_cons_succ]
    split at h
    · rename_i hi
      rw [List.getElem?_append_left (by rw [Plan.length_heads]; exact hi)]; exact sub_heads p i r h
    · rename_i hi
      rw [List.getElem?_append_right (by rw [Plan.length_heads]; omega), Plan.length_heads]; exact sub_heads q _ r h
  | .loop p, i + 1, r, h | .block _ _ p, i + 1, r, h | .scope _ p, i + 1, r, h | .register _ p, i + 1, r, h => by
    simp only [Plan.sub] at h
    simp only [Plan.heads, List.getElem?_cons_succ]; exact sub_heads p i r h
  | .skip, _ + 1, _, h | .exit _ _, _ + 1, _, h | .trap, _ + 1, _, h | .intro _ _, _ + 1, _, h | .call _, _ + 1, _, h | .launch _ _, _ + 1, _, h => by simp [Plan.sub] at h

theorem headAt_heads {Θ : Contracts} {X : Type} {p : Plan Θ X} {i : Nat} {h : Head Θ X} (hi : p.headAt i = some h) : p.heads[i]? = some (some h) := by
  unfold Plan.headAt at hi
  split at hi
  · rename_i e; cases hi; exact sub_heads p i _ e
  · cases hi

/-- The constant of a value head is one code of its type. -/
def valueOK : Option (Head (E.Θ m) Empty) → Bool
  | some (.value t (.data [n])) => validAt m t n
  | some (.value _ _) => false
  | _ => true

theorem value_ok {t : Nat} {v : LVal} (h : valueOK (some (.value t v : Head (E.Θ m) Empty)) = true) : ∃ n, v = .data [n] ∧ validAt m t n = true := by
  match v, h with
  | .data [n], h => exact ⟨n, rfl, h⟩

/-- The local operations of a designated plan are in their contract: their data are those of their heads. -/
theorem fitted {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hd : Designated (E.decls m b) b d) (hv : ∀ h ∈ b.heads, valueOK h = true) : Fitted ((E.rules m b s).on (E.decls m b) d) d := fun i _ hdom => by
  cases hi : d.headAt i with
  | none => trivial
  | some o =>
    have ho := headAt_heads hi
    -- the position comes from one of the base plan
    cases ht : (d.trace 0)[i]? with
    | none => simp [Rules.on, ht] at hdom
    | some t => cases t with
      | none => simp [Rules.on, ht] at hdom
      | some j =>
        obtain ⟨hj, -, -, h₁, h₂, -⟩ := Rules.on_kept (G := E.rules m b s) hd ht ho
        have e : ∀ {α : Type} (f : Head (E.Θ m) Empty → α) (z : α), byHead b f z j = f o := fun f z => by unfold byHead; rw [hj]; rfl
        cases o with
        | value t v => exact value_ok (hv _ (List.mem_of_getElem? hj))
        | pure f args => exact ⟨h₂.trans (e _ _), h₁.trans (e _ _)⟩
        | rmw => exact ⟨h₂.trans (e _ _), h₁.trans (e _ _)⟩
        | _ => trivial

/-! ## The acceptance -/

/-- No operand of the plan is the literal designation of a reserved place, its units use the provider 0 and the slot 1, and it has no call. -/
def opdTidy : Opd → Bool
  | .lit (.desig _ _) | .lit (.desigs _) => false
  | _ => true
def headTidy : Head (E.Θ m) Empty → Bool
  | .value _ v => match v with | .data _ => true | _ => false
  | .pure _ args => args.all opdTidy
  | .readV d | .write d _ | .endV d | .observe d _ | .cas d _ _ _ _ _ | .derive d _ | .release d | .rmw d _ _ _ | .install _ d => opdTidy d
  | .transfer s d => opdTidy s && opdTidy d
  | _ => false
def unitTidy (u : UnitDecl) : Bool := match u.prov, u.owner with
  | .lit (.desig a 0), .lit (.desig b 1) => decide (a = 0 ∧ b = 1) && !u.shape.isEmpty && decide (u.shape.OneRoot)
  | _, _ => false
def planTidy : E.Body m → Bool
  | .skip | .trap => true
  | .op h _ p q => headTidy h && planTidy p && planTidy q
  | .seq p q | .cond _ p q => planTidy p && planTidy q
  | .loop p | .block _ _ p => planTidy p
  | .exit _ o => o.elim true opdTidy
  | .scope d p => (d.unit.elim true unitTidy) && d.ends.isEmpty && planTidy p
  | _ => false

theorem tidy_opd {o : Opd} (h : opdTidy o = true) : o.Tidy reserve := by
  cases o with
  | lit v => cases v <;> first | trivial | cases h
  | _ => trivial

theorem tidy_of : ∀ {p : E.Body m}, planTidy p = true → p.Tidy reserve
  | .skip, _ | .trap, _ => trivial
  | .op h _ p q, hh => by
    simp only [planTidy, Bool.and_eq_true] at hh
    refine ⟨?_, tidy_of hh.1.2, tidy_of hh.2⟩
    have hh := hh.1.1
    cases h <;> simp only [headTidy, Bool.and_eq_true] at hh <;> first
      | exact tidy_opd hh
      | exact ⟨tidy_opd hh.1, tidy_opd hh.2⟩
      | exact ⟨tidy_opd hh, fun _ _ _ => trivial⟩
      | (refine ⟨fun o ho => tidy_opd (List.all_eq_true.1 hh o ho), fun vs _ => ?_⟩
         show LVal.Tidy reserve (tFn _ vs)
         unfold tFn; split <;> trivial)
      | (split at hh <;> first | trivial | cases hh)
      | cases hh
  | .seq p q, h | .cond _ p q, h => by simp only [planTidy, Bool.and_eq_true] at h; exact ⟨tidy_of h.1, tidy_of h.2⟩
  | .loop p, h | .block _ _ p, h => tidy_of (p := p) h
  | .exit _ o, h => fun e he => by subst he; exact tidy_opd h
  | .scope d p, h => by
    simp only [planTidy, Bool.and_eq_true] at h
    refine ⟨⟨fun u hu => ?_, by rw [List.isEmpty_iff.1 h.1.2]; exact fun _ h => by cases h⟩, tidy_of h.2⟩
    have hu' := h.1.1; rw [hu] at hu'
    obtain ⟨pr, ow, sh, parts⟩ := u
    simp only [Option.elim, unitTidy] at hu'
    split at hu'
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hu'
      exact ⟨⟨_, rfl⟩, ⟨_, 1, List.mem_singleton_self _, rfl⟩, hu'.2⟩
    · cases hu'
  | .intro _ _, h | .register _ _, h | .edge _ _ _, h | .call _, h | .launch _ _, h => by cases h

/-- What is decided for a plan with its designated plan: the verdict is an acceptance, and the source is formed, tidy, with one unit at a time. -/
structure Verdict (b d : E.Body m) (s : Head (E.Θ m) Empty → Bool) : Prop where
  designated : designate (E.decls m b) 3000 b = some (.ok d)
  judged : judge (E.decls m b) (E.rules m b s) 3000 b = some (.ok [])
  checked : Checked b d
  formed : b.Formed [] false
  tidy : planTidy b = true
  peak : b.peak ≤ 1
  values : ∀ h ∈ b.heads, valueOK h = true

section
variable (h : E.Sane) {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hv : Verdict b d s)
include hv

theorem Verdict.plan : Designated (E.decls m b) b d := ((designate_iff hv.designated).1 d).1 rfl

/-- **The declaration law of the designated plan** (TS-051, TS-052): `(G₀.on Γ d).Declares Θ d`. -/
theorem Verdict.declares : ((E.rules m b s).on (E.decls m b) d).Declares (E.Θ m) d := declares_of rfl rfl rfl rfl rfl (fitted hv.plan hv.values)

include h in
/-- **The contracts of the program of the designated plan**, each one established from the declarations (S3 `Contracted`). -/
theorem Verdict.contracted : Contracted (E.decls m b) (E.rules m b s) d reserve E.frame E.env 0 1 E.names 1 where
  init := init d
  declared := declared h hv.checked
  declares := hv.declares
  capacity := (limited_capacity (wK E.counters) reserve 1).1
  grants := (declared h hv.checked).grants (init d) (fun i j p hj hp => kinded h rulesBy_ok (by
      have hi : i < d.skel.size := List.mem_range.1 (List.mem_filter.1 (shape_unit (Γ := E.decls m b) (K := d.skel) (i := i) hj)).1
      rw [hv.checked.units i hi j hj, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [types, List.length_map]; exact hp)]; rfl))
    (fun i _ _ _ hr => absurd hr (by show ¬ (((d.trace 0)[i]?).join).elim false (fun _ => false) = true; cases ((d.trace 0)[i]?).join <;> exact nofun))
    fun i _ hr => absurd hr (by show ¬ (((d.trace 0)[i]?).join).elim false (fun _ => false) = true; cases ((d.trace 0)[i]?).join <;> exact nofun)

include h in
/-- **The program of the designated plan is accepted**, from its verdict (S3 B1.7, B3.6.6). -/
theorem Verdict.accepted : SafeAccepted (Dom.all (fun _ s s' => s' = s) fun _ _ _ _ _ => True) (.empty (E.Θ m)) .typed (prog d) :=
  verdict_accepted hv.judged hv.designated hv.formed (tidy_of hv.tidy) hv.peak (hv.contracted h) _

end

/-! ## The executions, from the verdict -/

/-- A decidable condition for the admissibility of an observation under the contracts of a stage, on regions of ordinary leaves for the reads. -/
def Observes (r : Demand (E.Θ m)) (st : Shared) (o : Obs) : Prop := match r, o with
  | .readV _ p, .content vs | .follow _ p _, .content vs => vs.length = (region st.S p).length ∧ ∀ l ∈ region st.S p, Ordinary (E.Θ m) l ∧ assoc (region st.S p) vs l = st.V l
  | .cas _ p _ _ q e _, .cas v b => (∀ l ∈ region st.S p, validAt m (E.types.getD l 0) v = true) ∧ (b = true → e = v) ∧ (q = true → e = v → b = true)
  | .observe _ p _, .val v | .rmw _ p _ _ _, .val v => ∀ l ∈ region st.S p, validAt m (E.types.getD l 0) v = true
  | .readV _ _, _ | .follow _ _ _, _ | .cas _ _ _ _ _ _ _, _ | .observe _ _ _, _ | .rmw _ _ _ _ _, _ => False
  | .transfer a x b y, o => Relays (Demand.relayed st.S (.transfer a x b y : Demand (E.Θ m))) o
  | .launch _ _ _, _ => False
  | _, o => o = .none

instance (r : Demand (E.Θ m)) (st : Shared) (o : Obs) : Decidable (Observes r st o) := by unfold Observes; split <;> infer_instance

theorem observes_adm {r : Demand (E.Θ m)} {st : Shared} {o : Obs} (h : Observes r st o) : Adm .typed r st o := by
  cases r with
  | readV a p | follow a p s => cases o with
    | content vs => exact ⟨h.1, fun l hl => ⟨fun _ => (h.2 l hl).2, fun hn => absurd (h.2 l hl).1 hn⟩⟩
    | _ => exact h.elim
  | cas a p sc fl q e n => cases o with
    | cas v b => exact ⟨trivial, h.1, h.2⟩
    | _ => exact h.elim
  | observe | rmw => cases o with
    | val v => exact ⟨trivial, h⟩
    | _ => exact h.elim
  | transfer => exact ⟨h, trivial⟩
  | launch => exact h.elim
  | _ => cases h; exact ⟨rfl, trivial⟩

/-- One transition of the context 0 for the observation `o`, if the observation is admissible and the request is enabled. Its legality is not tested: it comes from the verdict. -/
def proceed (d : E.Body m) (o : Obs) (σ : Config (Ctl (E.Θ m) Empty)) : Option (Config (Ctl (E.Θ m) Empty)) := match σ.Q 0 with
  | none => none
  | some q => match tauStep q with
    | some q' => some (σ.next 0 ⟨some q', none⟩ σ.st)
    | none => match request (prog d) q with
      | some (.core r) => if Observes r σ.st o ∧ Enabled r σ.st then
          some (σ.next 0 ⟨if r.retires then none else some (resumeDone (prog d) q (result σ.st.S r o).1 (result σ.st.S r o).2), (prog d).born q σ.st.S⟩ (effect 0 r o σ.st)) else none
      | some (.ext x _) => x.elim
      | none => if q.phase = .returned then some (σ.next 0 ⟨some { q with phase := .completed }, none⟩ σ.st) else none

/-- The observation of the next request: the contents of its leaves, the value 30 of a counter, and the success of a comparison with 30. -/
def sight (d : E.Body m) (σ : Config (Ctl (E.Θ m) Empty)) : Obs := match σ.Q 0 with
  | none => .none
  | some q => match tauStep q, request (prog d) q with
    | none, some (.core (.readV _ p)) => .content ((region σ.st.S p).map fun l => (σ.st.V l).getD 0)
    | none, some (.core (.cas _ _ _ _ _ _ _)) => .cas 30 true
    | none, some (.core (.rmw _ _ _ _ _)) => .val 30
    | _, _ => .none

/-- `n` transitions in one pass. -/
def perform (d : E.Body m) : Nat → Config (Ctl (E.Θ m) Empty) → Option (Config (Ctl (E.Θ m) Empty))
  | 0, σ => some σ
  | n + 1, σ => (proceed d (sight d σ) σ).bind fun σ' => force σ'.st fun st => perform d n ⟨σ'.Q, st⟩

/-- The configuration `σ` is reached by the machine with typed observations, from the start of the program of `d`. -/
def Reached (d : E.Body m) (σ : Config (Ctl (E.Θ m) Empty)) : Prop := ∃ h, Run (Step (prog d) (.empty (E.Θ m)) .typed) (.running (prog d).init) h (.running σ)

section
variable (h : E.Sane) {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hv : Verdict b d s)
include h hv

/-- Each request of a reached configuration is legal, and no O14 fails (S3 `verdict_run`). -/
theorem Reached.legal {σ : Config (Ctl (E.Θ m) Empty)} (hr : Reached d σ) {q : Ctl (E.Θ m) Empty} {r : Demand (E.Θ m)} (hq : σ.Q 0 = some q) (hq' : request (prog d) q = some (.core r)) : Legal 0 r σ.st ∧ ¬ Fails 0 r σ.st :=
  hr.elim fun _ hr => (verdict_run hv.judged hv.designated hv.formed (tidy_of hv.tidy) hv.peak (hv.contracted h) hr).2 q r hq hq'

theorem Reached.proceed {σ σ' : Config (Ctl (E.Θ m) Empty)} {o : Obs} (hr : Reached d σ) (hp : proceed d o σ = some σ') : Reached d σ' := by
  have key : ∃ a, Step (prog d) (.empty (E.Θ m)) .typed σ a (.running σ') := by
    unfold Stage.proceed at hp
    split at hp
    · cases hp
    · rename_i q hq
      split at hp
      · rename_i q' ht; cases hp; exact ⟨_, .tau hq ht⟩
      · split at hp
        · rename_i r hr'
          split at hp
          · rename_i hc; cases hp
            obtain ⟨hl, hf⟩ := Reached.legal h hv hr hq hr'
            exact ⟨_, step_native hq hr' hl hc.2 hf (observes_adm hc.1)⟩
          · cases hp
        · rename_i x _ _; exact x.elim
        · split at hp
          · rename_i hph; cases hp; exact ⟨_, .complete hq hph⟩
          · cases hp
  obtain ⟨a, ha⟩ := key
  obtain ⟨l, hl⟩ := hr
  exact ⟨_, hl.append (.cons ha (.nil _))⟩

theorem performed {n : Nat} {σ σ' : Config (Ctl (E.Θ m) Empty)} (hr : Reached d σ) (hp : perform d n σ = some σ') : Reached d σ' := by
  induction n generalizing σ with
  | zero => cases hp; exact hr
  | succ n ih =>
    unfold perform at hp
    obtain ⟨σ₁, h₁, hp⟩ := Option.bind_eq_some_iff.1 hp
    rw [Force.eq] at hp
    exact ih (Reached.proceed h hv hr h₁) hp

/-- **An execution of an accepted program**: `n` transitions from its start reach a configuration that satisfies `φ`. -/
theorem reaches (n : Nat) {φ : Config (Ctl (E.Θ m) Empty) → Prop} [DecidablePred φ] (hp : (perform d n (prog d).init).any (fun σ => decide (φ σ)) = true) : ∃ σ, Reached d σ ∧ φ σ := by
  cases hc : perform d n (prog d).init with
  | none => rw [hc] at hp; cases hp
  | some σ => rw [hc] at hp; exact ⟨σ, performed h hv ⟨_, .nil _⟩ hc, of_decide_eq_true hp⟩

/-- A request of a reached configuration succeeds, for an admissible observation, if it is enabled. -/
theorem Reached.succ {σ : Config (Ctl (E.Θ m) Empty)} (hr : Reached d σ) {q : Ctl (E.Θ m) Empty} {r : Demand (E.Θ m)} (hq : σ.Q 0 = some q) (hq' : request (prog d) q = some (.core r)) {o : Obs} (ho : Observes r σ.st o) (he : Enabled r σ.st) :
    Succ 0 r σ.st o (result σ.st.S r o) (effect 0 r o σ.st) := by
  obtain ⟨hl, hf⟩ := Reached.legal h hv hr hq hq'
  have ho := observes_adm ho
  exact ⟨ho.1, hl.2, ((kout_agrees ho.1 he).1 hl.1 hf _).2 rfl, rfl, rfl, rfl⟩

end

/-- The content invariant holds in each reached configuration (S3 B3.9.1). -/
theorem Reached.content {d : E.Body m} {σ : Config (Ctl (E.Θ m) Empty)} (hr : Reached d σ) : ContentInv (E.Θ m) σ.st :=
  hr.elim fun _ hr => (contentInv_run disjoint_sound Ext.empty_keepsContent hr (init_contentInv (init d)).1).2 σ (.inl rfl)

/-! ## The represented states of an accepted plan (TS-033, TS-055) -/

section
variable (h : E.Sane) {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hv : Verdict b d s)
include h hv

/-- **Each configuration of an accepted plan at the position `i` is represented there, with its bindings.** The control is in the code of the plan. -/
theorem Verdict.point {σ : Config (Ctl (E.Θ m) Empty)} (hr : Reached d σ) {q : Ctl (E.Θ m) Empty} (hq : σ.Q 0 = some q) (hu : q.phase.User) {n : Node} {i : Nat} (hn : At d n q) (hi : n.cur = .run i) :
    PointAt (E.decls m b) ((E.rules m b s).on (E.decls m b) d) d i q.env σ.st :=
  hr.elim fun _ hr => point_reached hv.judged hv.designated hv.formed (tidy_of hv.tidy) hv.peak (hv.contracted h) hr hq hu hn hi

/-- **Each state of an accepted plan where an O3 or an O12 is asked is represented.** -/
theorem Verdict.state {σ : Config (Ctl (E.Θ m) Empty)} (hr : Reached d σ) {q : Ctl (E.Θ m) Empty} (hq : σ.Q 0 = some q) {r : Demand (E.Θ m)} (hreq : request (prog d) q = some (.core r)) (hk : (∃ x, r = .release x) ∨ ∃ p, r = .endV p) :
    StateOf (E.decls m b) ((E.rules m b s).on (E.decls m b) d) d σ.st :=
  hr.elim fun _ hr => state_reached hv.judged hv.designated hv.formed (tidy_of hv.tidy) hv.peak (hv.contracted h) hr hq hreq hk

end

/-- The entry frame is at the first places (S1 §47, §72): its last leaf has a type that no place beyond it has. -/
theorem base_zero {K : Skel} {G : Rules} (hG : G.ty = id) {b : E.Body m} {ρ : Naming} {s : S3} (hn : Names (E.decls m b) K (E.Θ m) G ρ s) (hl : E.types.getD (E.frame.length - 1) 0 ≠ 0) {c : Nat} (hc : ρ.base 0 = some c) : c = 0 := by
  have hlen : 0 < E.frame.length := by
    refine Nat.pos_of_ne_zero fun h => hl ?_
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [types, List.length_map]; omega)]; rfl
  have hk := (hn.kinds ⟨0, E.frame.length - 1, false⟩ (c + (E.frame.length - 1)) (Naming.plc_some.2 ⟨rfl, by show E.frame.length - 1 < E.frame.length; omega, c, hc, rfl⟩)).ty
  rw [hG] at hk
  have hk : E.types.getD (E.frame.length - 1) 0 = E.types.getD (c + (E.frame.length - 1)) 0 := by
    rw [← show (Θ E m).ty (c + (E.frame.length - 1)) = E.types.getD (c + (E.frame.length - 1)) 0 from rfl, ← hk]
    show E.types.getD (E.frame.length - 1) 0 = (((E.frame)[E.frame.length - 1]?).map (·.2)).getD 0
    rw [List.getD_eq_getElem?_getD]; simp [types]
  rw [hk] at hl
  refine Classical.byContradiction fun hne => hl ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp only [types, List.length_map]; omega)]; rfl

/-- What an operand designates in a represented state, if the solution says at each node that it is the leaf `x` of the frame: this leaf (TS-033: the bindings belong to the represented state). -/
theorem named_leaf {b d : E.Body m} {G : Rules} (hG : G.ty = id) (hl : E.types.getD (E.frame.length - 1) 0 ≠ 0) {o : Opd} {x : Nat} (hx : x < E.frame.length) (hk : ((E.decls m b).kids d.skel ⟨0, x, false⟩).isEmpty = true)
    (ho : ∀ n t, (d.flow (E.decls m b) G).Reached n → ((d.flow (E.decls m b) G).Flows n).Has t → (onPlace o ⟨0, x, false⟩).True t) {i : Nat} {env : Env} {st : Shared} (hst : PointAt (E.decls m b) G d i env st) :
    (∃ a, (o.eval env).bind LVal.desig? = some (a, x)) ∧ region st.S x = [x] := by
  obtain ⟨q, _, hc, -, -, rfl⟩ := hst
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hc.here
  have hN := hT.rep.names
  obtain ⟨a, j, h₁, h₂⟩ := hT.rep.keys.onPlace hT.env.2 (ho n t hn hf)
  rw [hT.env.eval] at h₁
  obtain ⟨-, -, c, hc, rfl⟩ := Naming.plc_some.1 h₂
  obtain rfl := base_zero hG hN hl hc
  rw [Nat.zero_add] at h₁
  refine ⟨⟨a, h₁⟩, ?_⟩
  have hleaf := ((hN.laid 0 0 hc).leaf_iff (p := ⟨0, x, false⟩) rfl hx).2 hk
  rw [Nat.zero_add] at hleaf
  exact footprint_leaf hleaf (Nat.lt_of_lt_of_le (by show x < 0 + ((E.decls m b).shape d.skel 0).length; exact (Nat.zero_add _).symm ▸ hx) (hN.laid 0 0 hc).le)

/-- **Only the slot owns storage** (TS-015): in a state that the plan represents, a usable place is owned by no other place of the frame, if the solution gives the slot 1 to each unit. -/
theorem unowned (h : E.Sane) {b d : E.Body m} {G : Rules} (hG : G.ty = id) (hl : E.types.getD (E.frame.length - 1) 0 ≠ 0)
    (hu : ∀ n t, (d.flow (E.decls m b) G).Reached n → ((d.flow (E.decls m b) G).Flows n).Has t → ∀ i ∈ unitSites d.skel, ∀ r ∈ store (E.decls m b) d.skel, t (.own i r) = true → r = ⟨0, 1, false⟩)
    {st : Shared} (hst : StateOf (E.decls m b) G d st) {x : Nat} (hx : x ≠ 1) {q : Nat} (hq : st.S.flat.Usable q) : ¬ OwnedIn st.S.P x q := by
  obtain ⟨_, hc⟩ := hst
  obtain ⟨n, ρ, val, t, hn, hf, hT⟩ := hc.here
  have hN := hT.rep.names
  -- a usable place of the entry belongs to a frame
  have entry : ∀ {c j y : Nat}, ρ.base 0 = some c → j < E.frame.length → st.S.flat.Usable (c + j) → ¬ OwnedIn st.S.P y (c + j) := fun hc hj hu => by
    obtain ⟨pl, f, h₁, h₂, -⟩ := hN.entry _ hc _ hj hu
    exact frame_owned_apart h₁ h₂
  intro ho
  obtain ⟨p, hp⟩ := hN.plcs q hq
  obtain ⟨-, hlt, c, hc, rfl⟩ := Naming.plc_some.1 hp
  cases hs : p.site with
  | zero => rw [hs] at hc hlt; exact entry hc hlt hq ho
  | succ i =>
    rw [hs] at hc hlt
    obtain ⟨hpos, hparts, o, hown⟩ := hN.unit i c hc
    have hw : WF3 st.S.flat := hT.rep.wf
    obtain ⟨pr, hpr, hor⟩ := hown 0 hpos
    have hur : st.S.flat.Usable c := usable_of_part hw (hparts _ hlt) hq
    obtain ⟨pq, hpq, hoq⟩ := hown _ hlt
    have huo : st.S.flat.Usable o := by
      cases hq with
      | frame h₁ _ h₂ => rw [show st.S.flat.P[c + p.ix]? = some pq from hpq] at h₁; cases h₁; rw [hoq] at h₂; cases h₂
      | place h₁ _ h₂ hu => rw [show st.S.flat.P[c + p.ix]? = some pq from hpq] at h₁; cases h₁; rw [hoq] at h₂; cases h₂; exact hu
    obtain ⟨r, hr⟩ := hN.plcs o huo
    have hrs := Naming.plc_store hr
    have hsite : i ∈ unitSites d.skel := shape_unit hlt
    have := hu n t hn hf i hsite r hrs ((hT.rep.roles (.own i r) ⟨hsite, hrs⟩).2 ⟨c, pr, o, hc, hur, by simpa using hpr, hr, hor⟩)
    subst this
    obtain ⟨-, h1, c₀, hc₀, rfl⟩ := Naming.plc_some.1 hr
    have h1 : 1 < E.frame.length := h1
    obtain rfl := base_zero hG hN hl hc₀
    have root : partOf st.S.P (0 + 1) x → False := fun h' => by
      refine hx (EndFree.eq_of_partOf_root ⟨h'.1, ?_⟩ h').symm
      have := (hN.laid 0 0 hc₀).parent 1 h1
      have hroot := List.mem_filter.1 (h.reserved 1 (by decide))
      have e : ((E.frame[1]?).bind (·.1)) = none := Option.isNone_iff_eq_none.1 hroot.2
      exact this.trans (show Option.map _ ((E.frame[1]?).bind (·.1)) = none by rw [e]; rfl)
    cases ho with
    | direct g₁ g₂ g₃ => rw [show st.S.P[c + p.ix]? = some pq from hpq] at g₁; cases g₁; rw [hoq] at g₂; cases g₂; exact root g₃
    | step g₁ g₂ g₃ => rw [show st.S.P[c + p.ix]? = some pq from hpq] at g₁; cases g₁; rw [hoq] at g₂; cases g₂; exact entry (j := 1) hc₀ h1 huo g₃

/-- The three requests that the declarations of TS-055 are about, in a decidable form. -/
inductive Ask where
  | write (a p : Nat) (vs : List Nat)
  | release (a : Nat)
  | endV (p : Nat)
deriving DecidableEq, Repr

def Ask.demand : Ask → Demand (E.Θ m)
  | .write a p vs => .write a p vs
  | .release a => .release a
  | .endV p => .endV p

/-- The pending request of the context 0. -/
def asked (d : E.Body m) (σ : Config (Ctl (E.Θ m) Empty)) : Option Ask := match (σ.Q 0).bind (request (prog d)) with
  | some (.core (.write a p vs)) => some (.write a p vs)
  | some (.core (.release a)) => some (.release a)
  | some (.core (.endV p)) => some (.endV p)
  | _ => none

/-- **A request of an accepted program, at the configuration that `n` transitions reach, with its success**: `φ` holds of the state before it, and `ψ` of the state after it. The control that asks for it is given. -/
theorem performing (h : E.Sane) {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hv : Verdict b d s) (n : Nat) (k : Ask) {φ ψ : Shared → Prop} [DecidablePred φ] [DecidablePred ψ]
    (hp : (perform d n (prog d).init).any (fun σ => decide (asked d σ = some k ∧ φ σ.st ∧ ψ (effect 0 (k.demand : Demand (E.Θ m)) .none σ.st))) = true) :
    ∃ (σ : Config (Ctl (E.Θ m) Empty)) (q : Ctl (E.Θ m) Empty) (st' : Shared) (w : Edge × Option LVal), Reached d σ ∧ σ.Q 0 = some q ∧ request (prog d) q = some (.core (k.demand : Demand (E.Θ m))) ∧ Succ 0 (k.demand : Demand (E.Θ m)) σ.st .none w st' ∧ φ σ.st ∧ ψ st' := by
  obtain ⟨σ, hr, hk, h₁, h₂⟩ := reaches h hv n hp
  have key : ∃ q, σ.Q 0 = some q ∧ request (prog d) q = some (.core (k.demand : Demand (E.Θ m))) := by
    unfold asked at hk
    cases hq : σ.Q 0 with
    | none => rw [hq] at hk; cases hk
    | some q =>
      rw [hq, Option.bind_some] at hk
      refine ⟨q, rfl, ?_⟩
      split at hk <;> cases hk <;> assumption
  obtain ⟨q, hq, hq'⟩ := key
  exact ⟨σ, q, _, _, hr, hq, hq', Reached.succ h hv hr hq hq' (by cases k <;> rfl) (by cases k <;> trivial), h₁, h₂⟩

/-- The same for an O3 or an O12: the state before it is represented by the plan (TS-037, TS-038). -/
theorem performs (h : E.Sane) {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hv : Verdict b d s) (n : Nat) (k : Ask) {φ ψ : Shared → Prop} [DecidablePred φ] [DecidablePred ψ] (hk : (∃ x, k = .release x) ∨ ∃ p, k = .endV p)
    (hp : (perform d n (prog d).init).any (fun σ => decide (asked d σ = some k ∧ φ σ.st ∧ ψ (effect 0 (k.demand : Demand (E.Θ m)) .none σ.st))) = true) :
    ∃ st st' w, Succ 0 (k.demand : Demand (E.Θ m)) st .none w st' ∧ StateOf (E.decls m b) ((E.rules m b s).on (E.decls m b) d) d st ∧ φ st ∧ ψ st' := by
  obtain ⟨σ, q, st', w, hr, hq, hq', hs, h₁, h₂⟩ := performing h hv n k hp
  exact ⟨σ.st, st', w, hs, hv.state h hr hq hq' (by rcases hk with ⟨x, rfl⟩ | ⟨p, rfl⟩; exact .inl ⟨x, rfl⟩; exact .inr ⟨p, rfl⟩), h₁, h₂⟩

/-- **The same for an O10 that is not that of the prefix: it is the operation of a position of the plan, realized there with the bindings that the control has** (TS-033). -/
theorem performs_at (h : E.Sane) {b d : E.Body m} {s : Head (E.Θ m) Empty → Bool} (hv : Verdict b d s) (n : Nat) {a p : Nat} {vs : List Nat} {φ ψ : Shared → Prop} [DecidablePred φ] [DecidablePred ψ] (hk : (a, p, vs) ≠ (0, 0, [1]))
    (hp : (perform d n (prog d).init).any (fun σ => decide (asked d σ = some (.write a p vs) ∧ φ σ.st ∧ ψ (effect 0 ((Ask.write a p vs).demand : Demand (E.Θ m)) .none σ.st))) = true) :
    ∃ i env st st', PointAt (E.decls m b) ((E.rules m b s).on (E.decls m b) d) d i env st ∧ Realizes d i env (Rec.of 0 (.write a p vs) .none st st' : Rec (E.Θ m) Empty) ∧ (∃ o, d.headAt i = some o ∧ o.request env = some (.core (.write a p vs))) ∧ φ st ∧ ψ st' := by
  obtain ⟨σ, q, st', w, hr, hq, hq', hs, h₁, h₂⟩ := performing h hv n (.write a p vs) hp
  have hne : ∀ {r : Demand (E.Θ m)}, (.write a p vs : Demand (E.Θ m)) = r → (∀ a p vs, r ≠ .write a p vs) → False := fun h h' => h' _ _ _ h.symm
  have hq' : request (prog d) q = some (.core (.write a p vs)) := hq'
  have hop : q.phase.User ∧ ∃ o x c c', q.cur = .run (.op o x c c') ∧ o.request q.env = some (.core (.write a p vs)) := by
    by_cases hu : q.phase.User
    · refine ⟨hu, ?_⟩
      rcases request_user hu hq' with ⟨o, x, c, c', h₁, h₂⟩ | ⟨-, -, -, e⟩ | ⟨_, _, u, _, -, -, hr, e⟩ | ⟨_, _, e', _, _, -, hr, e⟩ | ⟨_, _, _, -, -, e⟩ | ⟨_, _, -, -, e⟩ | ⟨I, _, -, -, e⟩ | ⟨_, _, t, -, -, e⟩ | ⟨-, -, -, e⟩
      · exact ⟨o, x, c, c', h₁, h₂⟩
      · exact (hne (Req.core.inj e) nofun).elim
      · cases e; unfold UnitDecl.request at hr; simp only [Option.bind_eq_some_iff] at hr; obtain ⟨_, -, hr⟩ := hr; obtain ⟨_, -, e⟩ := Option.map_eq_some_iff.1 hr; cases e
      · cases e; cases e' <;> (simp only [EndOp.request, Option.map_eq_some_iff] at hr; obtain ⟨_, -, e⟩ := hr; cases e)
      · cases e
      · cases e
      · unfold Invocation.request at e; split at e <;> cases e
      · cases e
      · cases e
    · exfalso
      rcases request_position hq' with ⟨n, -, ⟨-, _, _, _, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, -, h⟩ | ⟨-, -, -, h⟩ | ⟨hu', -⟩
      · cases h
      · cases h
      · cases h
      · cases h
      · exact hu hu'
  obtain ⟨hu, o, x, c, c', hcur, ho⟩ := hop
  obtain ⟨i, hpt, hi⟩ := hr.elim fun _ hr => operation_reached hv.judged hv.designated hv.formed (tidy_of hv.tidy) hv.peak (hv.contracted h) hr hq hu hcur (by rw [hq']; intro e; cases e; exact hk rfl)
  exact ⟨i, q.env, σ.st, st', hpt, ⟨o, 0, _, .none, w, hi, ho, rfl, hs⟩, ⟨o, hi, ho⟩, h₁, h₂⟩

end Stage

end Ern.Corpus.TypeSystem
