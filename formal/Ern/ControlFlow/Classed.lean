import Ern.ControlFlow.Depicted

/-!
# The accesses of the phases and the inherited classification (B7.23–25; B8.3; S2 C36–C39, C48, C52)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B7.23–25 and B8.3; `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C36–C39, C48, C52. The inherited classification gives accesses to the labels of O9–O11, of the compare-and-exchange and of the mutex operations. The transfers O4 and C5 and the store O8 have accesses in the graph and none in the classification.

* `classed`: each access of an operation, other than an O4, an O8 or a C5, is one that the classification gives to its label, with its leaf, its kind and its order; `covered`: each access of the classification has its event in the operation;
* `depicts_present`, `depicts_orders`, `depicts_typed`: what these give to the projection, that is Q4, the orders of C37–C40, and Q2 outside O4, O8 and C5;
* `projected`: the access events that the projection has, exactly: Q1 fails with each of the others, in an operation with more than one access, in a transfer and in an attempt; `no_reuse`: Q3 where distinct leaves have bytes that do not meet.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts}

/-- The kind and the order of an access (S2 C30, C38). -/
def Trait.class? : Trait → Option (Events.Kind × Option MemOrder)
  | .read _ _ => some (.read, none)
  | .write _ _ => some (.write, none)
  | .load _ o _ => some (.read, some o)
  | .store _ o _ => some (.write, some o)
  | .update _ o _ _ => some (.rmw, some o)
  | _ => none

/-- The operations whose accesses the inherited classification does not give: O4, O8 and C5 (S2 C36). -/
def Demand.Moves : Demand Θ → Prop
  | .transfer _ _ _ _ | .install _ _ _ | .launch _ _ _ => True
  | _ => False

section
variable {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal} {ρ : Realization Θ}

/-- The accesses of an operation and those of its label, one to one (S2 C36–C39, C48). -/
def Classes (ρ : Realization Θ) (st : Shared) (c : Nat) (d : Demand Θ) (o : Obs) (st' : Shared) (acc : List LeafAccess) : Prop :=
  (∀ m ∈ (ρ.beat c st st' d o).all, ∀ l, m.leaf = some l → ∃ x ∈ acc, x.leaf = l ∧ m.class? = some (x.kind, x.order)) ∧
    ∀ x ∈ acc, ∃ m ∈ (ρ.beat c st st' d o).all, m.leaf = some x.leaf ∧ m.class? = some (x.kind, x.order)

theorem Beat.mem_of {ls : List Trait} {m : Trait} (h : m ∈ ls) : m ∈ (Beat.of ls).all := by
  unfold Beat.of Beat.all
  split
  · rename_i e; rw [List.reverse_eq_nil_iff.1 e] at h; cases h
  · rename_i x r e
    have : ls = r.reverse ++ [x] := by rw [← List.reverse_reverse ls, e]; simp
    rw [this] at h; exact h

/-- **The accesses of the phases are those of the classification** (B7.23–25; S2 C36–C39, C48, C52) for each operation of O9–O11, each compare-and-exchange and each mutex operation; the other operations but O4, O8 and C5 have no access on either side. -/
theorem classed (hs : Succ c d st o w st') (hd : ¬ d.Moves) : (labels st c d o = [] ∧ ∀ m ∈ (ρ.beat c st st' d o).all, m.leaf = none) ∨ ∃ lbl acc, labels st c d o = [lbl] ∧ classify Θ.ks Θ.L ρ.orders st.kern lbl = some acc ∧ Classes ρ st c d o st' acc := by
  have hpre : KPre c d st := (kout_ok hs.1 hs.2.2.1).1
  have hsh : Shape st.S d o := hs.1
  -- an operation without access on either side
  have plain : ∀ {lbl}, labels st c d o = [lbl] → classify Θ.ks Θ.L ρ.orders st.kern lbl = some [] → (∀ m ∈ (ρ.beat c st st' d o).all, m.leaf = none) → (labels st c d o = [] ∧ ∀ m ∈ (ρ.beat c st st' d o).all, m.leaf = none) ∨ ∃ lbl acc, labels st c d o = [lbl] ∧ classify Θ.ks Θ.L ρ.orders st.kern lbl = some acc ∧ Classes ρ st c d o st' acc := fun h₁ h₂ h₃ =>
    .inr ⟨_, _, h₁, h₂, fun m hm l hl => (by rw [h₃ m hm] at hl; cases hl), nofun⟩
  have alone : ∀ m ∈ ([] ++ [Trait.marker] : List Trait), m.leaf = none := fun m hm => by cases List.mem_singleton.1 hm; rfl
  have lost : ∀ m ∈ ([] ++ [Trait.loss] : List Trait), m.leaf = none := fun m hm => by cases List.mem_singleton.1 hm; rfl
  have ends : ∀ m ∈ shuts st st' ++ [Trait.loss], m.leaf = none := fun m hm => by
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl
    · cases List.mem_singleton.1 h; rfl
  have begs : ∀ m ∈ opens st st' ++ [Trait.loss], m.leaf = none := fun m hm => by
    rcases List.mem_append.1 hm with h | h
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl
    · cases List.mem_singleton.1 h; rfl
  -- the accesses of an O9 or of an O10
  have run : ∀ {ls : List Nat} {f : Nat → Trait} {g : Nat → LeafAccess}, (∀ l, (f l).leaf = some l ∧ (g l).leaf = l ∧ (f l).class? = some ((g l).kind, (g l).order)) → ρ.beat c st st' d o = .on (Trait.onUnit Θ) (ls.map f) → Classes ρ st c d o st' (ls.map g) := fun {ls f g} h hb => by
    refine ⟨fun m hm l hl => ?_, fun x hx => ?_⟩
    · rw [hb] at hm
      rcases Beat.of_mem (Beat.mem_on.1 hm) with hm | rfl
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
        rw [(h y).1] at hl; cases hl
        exact ⟨g l, List.mem_map_of_mem hy, (h l).2.1, (h l).2.2⟩
      · cases hl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact ⟨f y, by rw [hb]; exact Beat.mem_on.2 (Beat.mem_of (List.mem_map_of_mem hy)), by rw [(h y).1, (h y).2.1], (h y).2.2⟩
  -- one access, on the leaf `u`
  have single : ∀ {b a : List Trait} {m₀ : Trait} {x₀ : LeafAccess}, ρ.beat c st st' d o = ⟨b, m₀, a⟩ → (∀ m ∈ b, m.leaf = none) → (∀ m ∈ a, m.leaf = none) → m₀.leaf = some x₀.leaf → m₀.class? = some (x₀.kind, x₀.order) → Classes ρ st c d o st' [x₀] := fun {b a m₀ x₀} hb h₁ h₂ h₃ h₄ => by
    have hall : (ρ.beat c st st' d o).all = b ++ m₀ :: a := by rw [hb]; rfl
    refine ⟨fun m hm l hl => ?_, fun x hx => ?_⟩
    · rw [hall] at hm
      rcases List.mem_append.1 hm with hm | hm
      · rw [h₁ m hm] at hl; cases hl
      · rcases List.mem_cons.1 hm with rfl | hm
        · rw [h₃] at hl; cases hl; exact ⟨x₀, .head _, rfl, h₄⟩
        · rw [h₂ m hm] at hl; cases hl
    · cases List.mem_singleton.1 hx
      exact ⟨m₀, by rw [hall]; simp, h₃, h₄⟩
  have none_ : ρ.beat c st st' d o = {} ∨ ρ.beat c st st' d o = { main := .loss } → Classes ρ st c d o st' [] := fun h => ⟨fun m hm l hl => (by rcases h with h | h <;> rw [h] at hm <;> first | (rw [alone m hm] at hl; cases hl; done) | (rw [lost m hm] at hl; cases hl)), nofun⟩
  cases d with
  | value | pure => exact .inl ⟨rfl, alone⟩
  | transfer | install | launch => exact absurd trivial hd
  | readV a p | follow a p _ =>
    cases o with
    | content vs => exact .inr ⟨_, _, rfl, rfl, run (f := fun l => .read l ((assoc (region st.S p) vs l).getD 0)) (g := fun l => ⟨l, .read, none, .observe⟩) (fun _ => ⟨rfl, rfl, rfl⟩) rfl⟩
    | _ => exact hsh.elim
  | write a p vs => exact .inr ⟨_, _, rfl, rfl, run (f := fun l => .write l ((assoc (region st.S p) vs l).getD 0)) (g := fun l => ⟨l, .write, none, .modify⟩) (fun _ => ⟨rfl, rfl, rfl⟩) rfl⟩
  | store a p ord vs =>
    obtain ⟨-, -, -, hann, -⟩ := (hpre : WriteSharedCPre Θ.ks st.S c a (region st.S p) ord .store).discipline
    let g : Nat → LeafAccess := fun l => if AtomicLeaf Θ.ks l then ⟨l, .write, ord, .observe⟩ else ⟨l, .write, none, .observe⟩
    have one : ∀ l ∈ region st.S p, ∀ v, (stores Θ ord l v).leaf = some l ∧ (g l).leaf = l ∧ (stores Θ ord l v).class? = some ((g l).kind, (g l).order) := fun l hl v => by
      by_cases ha : AtomicLeaf Θ.ks l
      · cases ho : ord with
        | none => have := hann ⟨l, hl, ha⟩; rw [ho] at this; exact this.elim
        | some x => simp [stores, g, ha, ho, Trait.leaf, Trait.class?]
      · simp [stores, g, ha, Trait.leaf, Trait.class?]
    refine .inr ⟨_, _, rfl, rfl, fun m hm l hl => ?_, fun x hx => ?_⟩
    · rcases Beat.of_mem hm with hm | rfl
      · have : ∃ y ∈ region st.S p, ∃ v, m = stores Θ ord y v := by
          rcases List.mem_append.1 hm with hx | hx <;> · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact ⟨y, (List.mem_filter.1 hy).1, _, rfl⟩
        obtain ⟨y, hy, v, rfl⟩ := this
        obtain ⟨h₁, h₂, h₃⟩ := one y hy v
        rw [h₁] at hl; cases hl
        exact ⟨g l, List.mem_map_of_mem (f := g) hy, h₂, h₃⟩
      · cases hl
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (show x ∈ (region st.S p).map g from hx)
      have hv := one y hy ((assoc (region st.S p) vs y).getD 0)
      refine ⟨_, Beat.mem_of ?_, hv.1.trans (congrArg some hv.2.1.symm), hv.2.2⟩
      by_cases ha : AtomicLeaf Θ.ks y
      · exact List.mem_append_right _ (List.mem_map_of_mem (f := fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)) (List.mem_filter.2 ⟨hy, decide_eq_true ha⟩))
      · exact List.mem_append_left _ (List.mem_map_of_mem (f := fun l => stores Θ ord l ((assoc (region st.S p) vs l).getD 0)) (List.mem_filter.2 ⟨hy, decide_eq_true ha⟩))
  | observe a p ord =>
    have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord) False := hpre
    cases o with
    | val v =>
      cases hu : unitOf (region st.S p) with
      | none => rw [hu] at h₀; exact h₀.elim
      | some l => exact .inr ⟨.readShared c a l ord v, _, by simp [labels, hu], rfl, single (m₀ := .load l ord v) (b := []) (a := []) (by simp [Realization.beat, hu]) nofun nofun rfl rfl⟩
    | _ => exact hsh.elim
  | rmw a p ord f args =>
    cases o with
    | val v =>
      obtain ⟨l, sz, al, hreg, hat, -, -⟩ := ((hpre : ∀ v, WriteSharedCPre Θ.ks st.S c a (region st.S p) (some ord) (.rmw v)) v).discipline
      have hal : AtomicLeaf Θ.ks l := by simp [AtomicLeaf, hat, Discipline.cls]
      refine .inr ⟨_, _, rfl, rfl, ?_⟩
      rw [hreg]
      have : sharedWrites Θ.ks [l] (some ord) (.rmw v) = [⟨l, .rmw, some ord, .observe⟩] := by simp [sharedWrites, hal, WriteKind.evKind]
      rw [this]
      exact single (m₀ := .update l ord v (Θ.modFn f args v)) (b := []) (a := []) (by simp [Realization.beat, hreg, unitOf]) nofun nofun rfl rfl
    | _ => exact hsh.elim
  | cas a p sc fl q e n =>
    have h₀ : OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l fl) False := (hpre : CasOrdersOK sc fl ∧ _).2
    cases o with
    | cas v b =>
      cases hu : unitOf (region st.S p) with
      | none => rw [hu] at h₀; exact h₀.elim
      | some l =>
        cases b with
        | true => exact .inr ⟨.cas c a l sc fl (.success v), _, by simp [labels, hu], rfl, single (m₀ := .update l sc v n) (b := []) (a := []) (by simp [Realization.beat, hu]) nofun nofun rfl rfl⟩
        | false => exact .inr ⟨.cas c a l sc fl (.failure v), _, by simp [labels, hu], rfl, single (m₀ := .load l fl v) (b := []) (a := []) (by simp [Realization.beat, hu]) nofun nofun rfl rfl⟩
    | _ => exact hsh.elim
  | endV | free | exit | bootExit => exact plain rfl rfl ends
  | alloc | enter | bootEnter => exact plain rfl rfl begs
  | finish =>
    refine plain rfl rfl fun m hm => ?_
    rcases List.mem_append.1 (show m ∈ shuts st st' ++ [.loss, .role (.complete c)] from hm) with h | h
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 h; rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
  | join e => exact plain rfl rfl fun m hm => by cases List.mem_singleton.1 (show m ∈ [Trait.role (.join e)] from hm); rfl
  | mutex op =>
    have mark : ∀ m ∈ [Trait.marker], m.leaf = none := alone
    -- the controller of the entry that a request designates
    have ctl : ∀ {m' i k ord}, lockAt Θ.L st.S st.L.reg m' = some i → ctlAccess Θ.L st.kern i k ord = (controllerAt Θ.L st.S m').toList.map fun u => ⟨u, k, some ord, .observe⟩ := fun {m' i k ord} hi => by
      obtain ⟨e, he, hg⟩ := lockAt_some hi
      unfold ctlAccess
      rw [show st.kern.2.1[i]? = some e from he, Option.bind_some, show ControlOf Θ.L st.kern.1 e = controllerAt Θ.L st.S m' from controller_of hg]
    cases op with
    | create m' =>
      have h₀ : OptP (guardOf Θ.L st.S m'.2) (fun g => NewMutexPre Θ.ks.toK Θ.L st.L.ar st.S st.L.reg c g) False := hpre
      cases hg : guardOf Θ.L st.S m'.2 with
      | none => rw [hg] at h₀; exact h₀.elim
      | some g =>
        refine .inr ⟨.newMutex c g, ((ControlOf Θ.L st.S ⟨g, none⟩).toList.map fun u => ⟨u, .write, none, .modify⟩), by simp [labels, hg], rfl, ?_⟩
        rw [controller_of (e := ⟨g, none⟩) hg]
        cases hu : controllerAt Θ.L st.S m'.2 with
        | none => exact none_ (by simp [Realization.beat, hu])
        | some u => exact single (m₀ := .write u ρ.free) (b := []) (a := [.loss]) (by simp [Realization.beat, hu]) nofun lost rfl rfl
    | acquire m' s' =>
      have h₀ : OptP (lockAt Θ.L st.S st.L.reg m'.2) (fun i => AcquireLegal Θ.L st.S st.L.reg c i) False := hpre
      cases hi : lockAt Θ.L st.S st.L.reg m'.2 with
      | none => rw [hi] at h₀; exact h₀.elim
      | some i =>
        refine .inr ⟨.acquire c i, ctlAccess Θ.L st.kern i .rmw ρ.orders.acq, by simp [labels, hi], rfl, ?_⟩
        rw [ctl hi]
        cases hu : controllerAt Θ.L st.S m'.2 with
        | none => exact none_ (by simp [Realization.beat, hu])
        | some u => exact single (m₀ := .update u ρ.orders.acq ρ.free ρ.busy) (b := []) (a := [.marker]) (by simp [Realization.beat, hu]) nofun mark rfl rfl
    | unlock m' g =>
      have h₀ : OptP (lockAt Θ.L st.S st.L.reg m'.2) (fun i => UnlockPre Θ.L st.S st.L.reg c i ∧ (st.L.reg[i]?).bind (·.grant) = some g.1) False := hpre
      cases hi : lockAt Θ.L st.S st.L.reg m'.2 with
      | none => rw [hi] at h₀; exact h₀.elim
      | some i =>
        refine .inr ⟨.unlock c i, ctlAccess Θ.L st.kern i .write ρ.orders.rel, by simp [labels, hi], rfl, ?_⟩
        rw [ctl hi]
        cases hu : controllerAt Θ.L st.S m'.2 with
        | none => exact none_ (by simp [Realization.beat, hu])
        | some u => exact single (m₀ := .store u ρ.orders.rel ρ.free) (b := [.loss]) (a := []) (by simp [Realization.beat, hu]) lost nofun rfl rfl
    | recover m' =>
      have h₀ : OptP (lockAt Θ.L st.S st.L.reg m'.2) (fun i => ResetLockPre Θ.L st.S st.L.reg c i) False := hpre
      cases hi : lockAt Θ.L st.S st.L.reg m'.2 with
      | none => rw [hi] at h₀; exact h₀.elim
      | some i =>
        refine .inr ⟨.resetLock c i, ctlAccess Θ.L st.kern i .write ρ.orders.reset, by simp [labels, hi], rfl, ?_⟩
        rw [ctl hi]
        cases hu : controllerAt Θ.L st.S m'.2 with
        | none => exact none_ (by simp [Realization.beat, hu])
        | some u => exact single (m₀ := .store u ρ.orders.reset ρ.free) (b := []) (a := []) (by simp [Realization.beat, hu]) nofun nofun rfl rfl
  | derive | bootDerive | release | split => exact plain rfl rfl lost
  | _ => exact plain rfl rfl alone

end

/-! ## What the projection has (S2 C52) -/

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {ρ : Realization Θ} {N : Nat} {K : StepEvents (ρ.chronicle H).Ev} {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop}

/-- The access that a mark carries (S2 C27). -/
def accOf : Mark → Option (Acc Nat Nat)
  | .marks a _ => a
  | .validity _ => none

theorem acc_of {G : Graph (ρ.chronicle H).Ev Nat Nat Nat Nat} {e : (ρ.chronicle H).Ev} {t : Trait} (h : (G.ev e).attrs = ρ.mark t) : G.acc? e = accOf (ρ.mark t) := by
  unfold Graph.acc? accOf; rw [h]; cases ρ.mark t <;> rfl

/-- An access has a leaf, a kind and, if it is atomic, an order (S2 C30, C38). -/
theorem mark_acc {t : Trait} : accOf (ρ.mark t) ≠ none → ∃ l k ord, t.leaf = some l ∧ t.class? = some (k, ord) := by
  cases t with
  | begins | ends | role | loss | marker => exact fun h => absurd rfl h
  | _ => exact fun _ => ⟨_, _, _, rfl, rfl⟩

/-- The attributes of an access event: its kind, whether it is atomic, and its unit, which is its leaf (S2 C30, C31, C38). -/
theorem access_attrs {e : (ρ.chronicle H).Ev} {t : Trait} (ht : traitAt ρ H e = some t) {k : Events.Kind} {ord : Option MemOrder} (hc : t.class? = some (k, ord)) :
    (ρ.graph H rf mo).kind? e = some k ∧ ((ρ.graph H rf mo).Atomic e ↔ ord.isSome = true) ∧ (∀ u o a, (ρ.graph H rf mo).acc? e = some (.atomic u o a) → t.leaf = some u ∧ ord = some o ∧ a.kind = k) ∧ ∀ u, (ρ.graph H rf mo).unitOf e = some u → t.leaf = some u := by
  obtain ⟨x, hx, hk, he⟩ := Realization.event e
  have hm : ((ρ.graph H rf mo).ev e).attrs = ρ.mark t := by
    rw [traitAt_some hx hk] at ht; cases ht; exact congrArg Event.attrs he
  have hacc := acc_of hm
  cases t with
  | read l v | write l v =>
    cases hc
    by_cases h : OneUnit Θ l <;> simp [Realization.mark, h, accOf] at hacc <;> simp [Graph.kind?, Graph.Atomic, Graph.unitOf, hacc, UKind.kind, Trait.leaf]
  | load l o v | store l o v | update l o v v' =>
    cases hc
    simp [Realization.mark, accOf] at hacc
    simp [Graph.kind?, Graph.Atomic, Graph.unitOf, hacc, UKind.kind, Trait.leaf]
  | _ => cases hc

/-- **Q4 holds of the projection** (S2 C27, C52): each step with an access has its event. -/
theorem depicts_present (h : Unfolding H s) (hK : Depicts ρ H N K) (R : CtlOrders) : CorrQ4 Θ.ks Θ.L R (publicState H s N) ((publics H N).map (·.2)) K := fun _ _ ⟨hk, _⟩ => hK.present h (by simpa using hk)

/-- The trait of the main event of an operation. -/
theorem main_trait {e : (ρ.chronicle H).Ev} {c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hx : H e.1 = some (.done c d o st st')) (hp : e.2.1 = (ρ.beat c st st' d o).before.length) : traitAt ρ H e = some (ρ.beat c st st' d o).main := by
  obtain ⟨x, hx₁, hk₁, -⟩ := Realization.event e
  cases hx.symm.trans hx₁
  rw [traitAt_some hx hk₁]
  have : ∀ j (hj : j < ((ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n))).length), j = (ρ.beat c st st' d o).before.length → ((ρ.beat c st st' d o).all.map (c, ·) ++ (d.fresh st.S).toList.map fun n => (n, Trait.role (.start n)))[j].2 = (ρ.beat c st st' d o).main := fun j hj e => by
    subst e
    rw [List.getElem_append_left (by rw [List.length_map]; unfold Beat.all; simp), List.getElem_map]
    unfold Beat.all; simp
  exact congrArg some (this _ hk₁ hp)

/-- **The event of a public step is typed by the classification** (B8.3; S2 C36–C39, C52) for each step other than an O4, an O8 and a C5: if it has an access, that is one of the step, with its leaf, its kind and its order. -/
theorem depicts_typed (h : Unfolding H s) (hK : Depicts ρ H N K) {k : Nat} {e : (ρ.chronicle H).Ev} (he : K.ev k = some e) (ha : (ρ.graph H rf mo).IsAcc e) (hmv : ∀ c d o st st', H e.1 = some (.done c d o st st') → ¬ d.Moves) :
    ∃ x t, StepAccess Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) k x ∧ traitAt ρ H e = some t ∧ t.leaf = some x.leaf ∧ t.class? = some (x.kind, x.order) ∧ AccTyped (ρ.graph H rf mo) e x := by
  obtain ⟨p, hp, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev k e).1 he
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hp
  obtain ⟨c', d', o', w, -, hx', hs, hl⟩ := publics_at h hk
  cases hx.symm.trans hx'
  have hst := publicState_at (s := s) hk
  rw [← h₁] at hx hs hl h₂ hst
  have ht := main_trait hx h₂
  -- it has a leaf
  obtain ⟨x, hx₁, hk₁, he₁⟩ := Realization.event e
  have hm : ((ρ.graph H rf mo).ev e).attrs = ρ.mark (ρ.beat c (s e.1) (s (e.1 + 1)) d o).main := by
    rw [traitAt_some hx₁ hk₁] at ht; rw [← Option.some.inj ht]; exact congrArg Event.attrs he₁
  obtain ⟨l, kd, ord, hleaf, hclass⟩ := mark_acc (ρ := ρ) (t := (ρ.beat c (s e.1) (s (e.1 + 1)) d o).main) (by unfold Graph.IsAcc at ha; rwa [acc_of hm] at ha)
  have hall : (ρ.beat c (s e.1) (s (e.1 + 1)) d o).main ∈ (ρ.beat c (s e.1) (s (e.1 + 1)) d o).all := by unfold Beat.all; simp
  rcases classed (ρ := ρ) hs (hmv _ _ _ _ _ hx) with ⟨h₃, -⟩ | ⟨lbl, acc, h₃, h₄, hin, -⟩
  · rw [h₃] at hl; cases hl
  · obtain ⟨y, hy, hyl, hyc⟩ := hin _ hall l hleaf
    rw [h₃] at hl
    have hlbl := List.mem_singleton.1 hl
    have hat := access_attrs (rf := rf) (mo := mo) ht hyc
    refine ⟨y, _, ⟨by simpa using hk, acc, ?_, hy⟩, ht, hleaf.trans (congrArg some hyl.symm), hyc, hat.1, hat.2.1⟩
    rw [hst, List.getElem_map, hlbl]; exact h₄

/-- An atomic event is one of an atomic operation: O4, O8 and C5 have ordinary accesses only (S2 C38). -/
theorem moves_ordinary (hK : Depicts ρ H N K) {k : Nat} {e : (ρ.chronicle H).Ev} (he : K.ev k = some e) {u : Nat} {o : MemOrder} {a : UKind Nat} (ha : (ρ.graph H rf mo).acc? e = some (.atomic u o a)) : ∀ c d o st st', H e.1 = some (.done c d o st st') → ¬ d.Moves := fun c d o' st st' hx hmv => by
  obtain ⟨p, hp, h₁, c', d', o₁, st₁, st₁', hx', h₂⟩ := (hK.ev k e).1 he
  rw [← h₁] at hx'
  cases hx.symm.trans hx'
  have ht := main_trait hx h₂
  have ordinary : ∀ t : Trait, (∃ l v, t = .read l v ∨ t = .write l v) ∨ t.class? = none → traitAt ρ H e = some t → False := fun t h ht => by
    obtain ⟨x, hx₁, hk₁, he₁⟩ := Realization.event e
    have hm : ((ρ.graph H rf mo).ev e).attrs = ρ.mark t := by rw [traitAt_some hx₁ hk₁] at ht; rw [← Option.some.inj ht]; exact congrArg Event.attrs he₁
    rw [acc_of hm] at ha
    rcases h with ⟨l, v, rfl | rfl⟩ | h
    · by_cases h : OneUnit Θ l <;> simp [Realization.mark, h, accOf] at ha
    · by_cases h : OneUnit Θ l <;> simp [Realization.mark, h, accOf] at ha
    · cases t <;> first | (cases ha; done) | (cases h; done)
  refine ordinary _ ?_ ht
  cases d with
  | transfer a src a' dst =>
    rcases Beat.of_mem (l := copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o') src dst) (m := (ρ.beat c st st' (.transfer a src a' dst) o').main) (by show (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o') src dst)).main ∈ (Beat.of (copies st.S.P ((Demand.transfer a src a' dst : Demand Θ).conveyed st o') src dst)).all; unfold Beat.all; simp) with hm | hm
    · obtain ⟨l, -, hm⟩ := List.mem_flatMap.1 hm
      split at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        exact .inl (hm.elim (fun e => ⟨_, _, .inl e⟩) fun e => ⟨_, _, .inr e⟩)
      · cases hm
    · right; rw [hm]; rfl
  | install x a p =>
    by_cases hp : AtomicLeaf Θ.ks p
    · exact .inr (by show (if AtomicLeaf Θ.ks p then ({ before := [.write p (Θ.repr x)], main := .loss } : Beat) else { main := .write p (Θ.repr x), after := [.loss] }).main.class? = none; rw [ite_eq_left hp]; rfl)
    · exact .inl ⟨p, Θ.repr x, .inr (by show (if AtomicLeaf Θ.ks p then ({ before := [.write p (Θ.repr x)], main := .loss } : Beat) else { main := .write p (Θ.repr x), after := [.loss] }).main = _; rw [ite_eq_right hp])⟩
  | launch ps sh vs => exact .inr rfl
  | _ => exact hmv.elim

/-- **The orders of the atomic events of the projection are those of their steps** (S2 C37, C39, C40, C48). -/
theorem depicts_orders (h : Unfolding H s) (hK : Depicts ρ H N K) : StepOrders Θ.ks Θ.L ρ.orders (publicState H s N) ((publics H N).map (·.2)) (ρ.graph H rf mo) K := fun k e he u o a ha => by
  obtain ⟨x, t, hx, ht, -, hc, -⟩ := depicts_typed (rf := rf) (mo := mo) h hK he (by unfold Graph.IsAcc; rw [ha]; nofun) (moves_ordinary hK he ha)
  obtain ⟨-, h₂, h₃⟩ := (access_attrs (rf := rf) (mo := mo) ht hc).2.2.1 u o a ha
  exact ⟨x, hx, h₂, h₃.symm⟩

/-- **The access events that the projection leaves to the graph** (B8.3; S2 C27, C52, Q1): an event is one of a public step exactly when it is the main one of its operation. The other accesses of an operation, those of an O4 or of a C5 before the last one, and those of an attempt are events of no step: Q1 fails with any of them, and none is an initial write by convention. -/
theorem projected (h : Unfolding H s) (hK : Depicts ρ H N K) {e : (ρ.chronicle H).Ev} (ha : (ρ.graph H rf mo).IsAcc e) (hN : e.1 < N) :
    (∃ k, K.ev k = some e) ↔ ∃ c d o, H e.1 = some (.done c d o (s e.1) (s (e.1 + 1))) ∧ e.2.1 = (ρ.beat c (s e.1) (s (e.1 + 1)) d o).before.length := by
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨p, -, h₁, c, d, o, st, st', hx, h₂⟩ := (hK.ev k e).1 hk
    rw [← h₁] at hx
    obtain ⟨rfl, rfl, -⟩ := h.done _ _ _ _ _ _ hx
    exact ⟨c, d, o, hx, h₂⟩
  · rintro ⟨c, d, o, hx, hp⟩
    obtain ⟨-, -, -, w, hs⟩ := h.done _ _ _ _ _ _ hx
    -- an operation with an access has a public step
    have hl : ∃ l, l ∈ labels (s e.1) c d o := by
      have ht := main_trait hx hp
      by_cases hmv : d.Moves
      · cases d <;> first | exact ⟨_, .head _⟩ | exact hmv.elim
      · rcases classed (ρ := ρ) hs hmv with ⟨-, hno⟩ | ⟨lbl, -, h₃, -⟩
        · exfalso
          obtain ⟨x, hx₁, hk₁, he₁⟩ := Realization.event e
          have hm : ((ρ.graph H rf mo).ev e).attrs = ρ.mark (ρ.beat c (s e.1) (s (e.1 + 1)) d o).main := by rw [traitAt_some hx₁ hk₁] at ht; rw [← Option.some.inj ht]; exact congrArg Event.attrs he₁
          unfold Graph.IsAcc at ha; rw [acc_of hm] at ha
          obtain ⟨l, -, -, hl, -⟩ := mark_acc ha
          rw [hno _ (by unfold Beat.all; simp)] at hl; cases hl
        · exact ⟨lbl, by rw [h₃]; exact .head _⟩
    obtain ⟨l, hl⟩ := hl
    obtain ⟨k, hk, e'⟩ := publics_index hN hx hl
    exact ⟨k, (hK.ev k e).2 ⟨_, List.getElem?_eq_getElem hk, by rw [e'], c, d, o, _, _, by rw [e']; exact hx, hp⟩⟩

/-- **Q3, with bytes of distinct leaves that do not meet** (S2 C25, C52): two events in conflict access the same leaf, so there is no reuse of bytes to order. -/
theorem no_reuse {lbls : List Label} (hb : ∀ l l', l ≠ l' → ¬ (ρ.bytes l).Inter (ρ.bytes l')) : CorrQ3 (storageOf ρ H lbls (ρ.graph H rf mo) K) := fun a b hc hne => by
  exfalso
  obtain ⟨ra, rb, ha, hb', -, hi, -⟩ := hc
  have leaf : ∀ {e : (ρ.chronicle H).Ev} {r : Range}, (ρ.graph H rf mo).range? e = some r → ρ.bytes ((storageOf ρ H lbls (ρ.graph H rf mo) K).sid e) = r := fun {e r} he => by
    obtain ⟨x, hx, hk, he'⟩ := Realization.event e
    have hm : ((ρ.graph H rf mo).ev e).attrs = ρ.mark ((ρ.events x)[e.2.1]).2 := congrArg Event.attrs he'
    have hacc := acc_of hm
    show ρ.bytes (((traitAt ρ H e).bind Trait.leaf).getD 0) = r
    rw [traitAt_some hx hk]
    generalize ((ρ.events x)[e.2.1]).2 = t at hacc
    unfold Graph.range? at he
    rw [hacc] at he
    cases t with
    | read l v | write l v => by_cases h : OneUnit Θ l <;> simp [Realization.mark, h, accOf] at he <;> exact he
    | load l o v | store l o v | update l o v v' => exact Option.some.inj he
    | _ => cases he
  rw [← leaf ha, ← leaf hb'] at hi
  exact hb _ _ hne hi

theorem reference_bytes {l l' : Nat} (h : l ≠ l') : ¬ ((reference Θ).bytes l).Inter ((reference Θ).bytes l') := fun ⟨n, h₁, h₂⟩ => by
  obtain ⟨h₁, h₁'⟩ := h₁
  obtain ⟨h₂, h₂'⟩ := h₂
  have e₁ : (reference Θ).bytes l = ⟨l, 1⟩ := rfl
  have e₂ : (reference Θ).bytes l' = ⟨l', 1⟩ := rfl
  rw [e₁] at h₁ h₁'; rw [e₂] at h₂ h₂'
  simp only at h₁ h₁' h₂ h₂'
  omega

end

end Ern.ControlFlow
