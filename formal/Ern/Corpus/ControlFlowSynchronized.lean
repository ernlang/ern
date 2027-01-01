import Ern.Corpus.ControlFlowSalvaged

/-!
# Control flow corpus: a leaf of the class `Synchronized` under its named protocol (test module)

Two tasks have an observation of the lock value M and one of the leaf `x`, which is `Synchronized`: both can store in `x`, and no right orders the two stores (S2 C35, C38, C44, C52, C51.2(d); B1.4.6–8; B7.22; B7.28).

* `Held`: the named protocol of `x`: a store happens under the grant that the entry of the lock records;
* `sections_ordered`: with the protocol, each pair in conflict is in order, by the release that the next acquisition reads;
* `sections_apart`: without the lock, the kernel admits the same stores, the named protocol refuses them, and they are a data race.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Synchronized

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted

/-- The state of the kernel and of the registries. -/
abbrev Kern := SC × SyncReg × ArenaReg

/-- **The named protocol** (B1.4.6–8; S2 C35, C52): the first registered lock records an active grant that a frame of the context holds. While no lock is registered, the protocol asks for nothing: the construction of the lock and of `x` happens then. -/
def Held (st : Kern) (c : Nat) : Prop := st.2.1 = [] ∨ OptP ((st.2.1[0]?).bind (·.grant)) (fun g => OptP (st.1.A[g]?) (fun a => a.active = true ∧ ∃ f ∈ st.1.stk c, a.holder = .frame f) False) False

instance (st : Kern) (c : Nat) : Decidable (Held st c) := by unfold Held; infer_instance

/-- Every O14 is satisfied. -/
abbrev all : Sat := fun _ _ _ => True

/-- The contracts: the place 2 is the controller, `Atomic`, and the place 3 is `x`, `Synchronized`; the protocol is `pr`. -/
abbrev Θs (pr : Kern → Nat → Prop) : Contracts :=
  { capΘ [2, 3] all dueF with
    ks := { capK [2, 3] all with SharedDiscipline := fun l => if l = 2 then some (.atomic 4 4) else if l = 3 then some .synchronized else none }
    Protocol := fun st c _ _ => pr st c }

/-- The same requests under the contracts where `x` would be `Atomic`: the kernel conditions are the same ones. -/
abbrev Θa : Contracts := capΘ [2, 3] all dueF

/-- What a request needs under them. -/
abbrev Firm (c : Nat) (d : Demand Θa) (st : Shared) : Prop := Paths.Bound (at4 := [2, 3]) (sat := all) (ends := dueF) c d st

section
variable {pr : Kern → Nat → Prop}

/-- The requirements of S2 C22 on the only step of the request. -/
def Fencing (c : Nat) (d : Demand (Θs pr)) (st : Shared) : Prop := ∀ lbl ∈ labels st c d .none, EncapStep (Θs pr).pm (Θs pr).ks (Θs pr).L st.kern lbl (effS st.S c d .none, (effL st d).reg, (effL st d).ar)

instance (c : Nat) (d : Demand (Θs pr)) (st : Shared) : Decidable (Fencing c d st) := by
  unfold Fencing EncapStep
  exact @List.decidableBAll _ _ (fun lbl => @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance inferInstance)) _

theorem fencing_encap {c : Nat} {d : Demand (Θs pr)} {st : Shared} (hb : Blunt d) (h : Fencing c d st) : Encap c d st := fun _ o _ lbl hl => by
  have h₁ : labels st c d o = labels st c d .none := by cases d <;> first | exact hb.elim | rfl | (rename_i op; cases op <;> rfl)
  have h₂ : effS st.S c d o = effS st.S c d .none := by cases d <;> first | exact hb.elim | rfl | (rename_i op; cases op <;> rfl)
  rw [h₂]; exact h lbl (h₁ ▸ hl)

/-- What is checked for the requests of the scripts. -/
def Sure (c : Nat) (d : Demand (Θs pr)) (st : Shared) : Prop := (Blunt d ∧ Fencing c d st) ∧ match d with
  | .bootEnter ps ls => Firm c (.bootEnter ps ls) st
  | .derive a p md => Firm c (.derive a p md) st
  | .finish => Firm c .finish st
  | .join d => Firm c (.join d) st
  | .launch ps s [] => Firm c (.launch ps s []) st
  | .mutex (.create m) => Firm c (.mutex (.create m)) st ∧ controllerAt mutexLayout st.S m.2 = some 2
  | .mutex (.acquire m s) => Firm c (.mutex (.acquire m s)) st
  | .mutex (.unlock m g) => Firm c (.mutex (.unlock m g)) st
  | .install x a p => Firm c (.install x a p) st ∧ 3 ∉ region st.S p
  | .write a p vs => Firm c (.write a p vs) st ∧ ProtocolOK (Θ := Θs pr) st c a (region st.S p) ∧ HeldCompat (Θs pr) st.S (region st.S p) vs
  | .store a p ord vs => (WriteSharedPre (Θs pr).ks.toK (st.S.view c) a (region st.S p) ∧ WriteDisciplineOK (Θs pr).ks (region st.S p) ord .store) ∧ st.S.flat.Usable p ∧ ProtocolOK (Θ := Θs pr) st c a (region st.S p) ∧ (vs.length = (region st.S p).length ∧ (∀ v ∈ vs, v < 100) ∧ HeldCompat (Θs pr) st.S (region st.S p) vs)
  | _ => False

instance : DecidablePred (Θs pr).ks.toK.SharedMutable := fun l => inferInstanceAs (Decidable (l ∈ [2, 3]))

instance (S : SC) (ls vs : List Nat) : Decidable (HeldCompat (Θs pr) S ls vs) := by unfold HeldCompat; infer_instance

instance [∀ st c, Decidable (pr st c)] (st : Shared) (c a : Nat) (ls : List Nat) : Decidable (ProtocolOK (Θ := Θs pr) st c a ls) :=
  decidable_of_iff (∀ l ∈ ls, (Θs pr).ks.SharedDiscipline l = some .synchronized → pr st.kern c) Iff.rfl

instance [∀ st c, Decidable (pr st c)] (c : Nat) (d : Demand (Θs pr)) (st : Shared) : Decidable (Sure c d st) := by
  unfold Sure
  refine @instDecidableAnd _ _ inferInstance ?_
  split <;> infer_instance

theorem Sure.legal {c : Nat} {d : Demand (Θs pr)} {st : Shared} (h : Sure c d st) : Legal c d st := by
  obtain ⟨⟨hb, hf⟩, h⟩ := h
  have he := fencing_encap hb hf
  cases d with
  | bootEnter | derive | finish | join => have := legal_bound h; exact ⟨this.1, he, this.2.2⟩
  | launch ps s vs =>
    cases vs with
    | nil => exact ⟨(legal_bound h).1, he, nofun, nofun⟩
    | cons => exact h.elim
  | mutex op =>
    cases op with
    | create m =>
      refine ⟨(legal_bound h.1).1, he, ?_⟩
      show OptP (controllerAt mutexLayout st.S m.2) _ False
      rw [h.2]
      exact ⟨rfl, fun ⟨_, h'⟩ => by cases h'⟩
    | acquire | unlock => have := legal_bound h; exact ⟨this.1, he, this.2.2⟩
    | recover => exact h.elim
  | install x a p =>
    refine ⟨(legal_bound h.1).1, he, fun l hl hs => absurd ?_ h.2, fun _ => show 50 + x % 50 < 100 by omega⟩
    have : (if l = 2 then some (Discipline.atomic 4 4) else if l = 3 then some .synchronized else none) = some .synchronized := hs
    split at this
    · cases this
    · split at this
      · rename_i e; exact e ▸ hl
      · cases this
  | write a p vs => exact ⟨(legal_bound h.1).1, he, (legal_bound h.1).2.2.1, h.2.1, (legal_bound h.1).2.2.2.2.1, (legal_bound h.1).2.2.2.2.2.1, h.2.2⟩
  | store a p ord vs => exact ⟨⟨h.1.1, h.1.2, fun hn => absurd rfl hn⟩, he, h.2.1, h.2.2.1, h.2.2.2.1, fun l _ v hv => h.2.2.2.2.1 v (assoc_mem hv), h.2.2.2.2.2⟩
  | _ => exact h.elim

/-- What is checked at each point of a script: the context is live, and its request is legal, enabled, and does not observe. -/
def Ready₃ (x : Nat × Demand (Θs pr) × Obs) (st : Shared) : Prop := (st.S.Live x.1 ∧ Enabled x.2.1 st ∧ x.2.2 = .none) ∧ Sure x.1 x.2.1 st

instance [∀ st c, Decidable (pr st c)] (x : Nat × Demand (Θs pr) × Obs) (st : Shared) : Decidable (Ready₃ x st) := by unfold Ready₃; infer_instance

theorem ready_goes (x : Nat × Demand (Θs pr) × Obs) (st : Shared) (h : Ready₃ x st) : Goes x st (move x st) := by
  obtain ⟨c, d, o⟩ := x
  obtain ⟨⟨hv, he, ho⟩, h⟩ := h
  cases ho
  have hl := h.legal
  have hsh : Shape st.S d .none := by
    obtain ⟨⟨hb, -⟩, h⟩ := h
    cases d with
    | launch ps s vs => cases vs with
      | nil => exact show Relays [] .none from rfl
      | cons => exact h.elim
    | _ => first | exact hb.elim | exact h.elim | rfl
  have hn : ¬ Fails c d st := by
    obtain ⟨-, h⟩ := h
    cases d <;> first | exact h.elim | exact id
  unfold move
  rw [ite_eq_left he]
  exact ⟨hv, .inl ⟨he, _, hsh, hl.2, ((kout_agrees hsh he).1 hl.1 hn _).2 rfl, rfl, rfl, rfl⟩⟩

end

section
variable (pr : Kern → Nat → Prop)

/-- The entry makes M, which protects the place 4, and `x`, the place 3; it shares both with two tasks: the contexts 1 and 2 observe M by the authorities 4 and 5, and `x` by 6 and 7. -/
def parting : List (Nat × Demand (Θs pr) × Obs) := [(0, .bootEnter [] [Scripts.cell, (some 0, 0), (some 0, 0), Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [0, 0], .none), (0, .write 1 3 [6], .none), (0, .write 2 4 [5], .none), (0, .derive 2 4 .modify, .none), (0, .install 3 0 1, .none), (0, .mutex (.create (0, 0)), .none),
  (0, .derive 0 0 .observe, .none), (0, .derive 0 0 .observe, .none), (0, .derive 1 3 .observe, .none), (0, .derive 1 3 .observe, .none), (0, .launch [4, 6] [] [], .none), (0, .launch [5, 7] [] [], .none)]

/-- Each task acquires the lock, stores in `x` by its shared right, and releases the lock. -/
def sections : List (Nat × Demand (Θs pr) × Obs) := parting pr ++ [(1, .mutex (.acquire (4, 0) [Scripts.cell]), .none), (1, .store 6 3 none [7], .none), (1, .mutex (.unlock (4, 0) (8, 4)), .none), (2, .mutex (.acquire (5, 0) [Scripts.cell]), .none), (2, .store 7 3 none [8], .none), (2, .mutex (.unlock (5, 0) (9, 4)), .none)]

/-- The same stores, without the lock. -/
def loose : List (Nat × Demand (Θs pr) × Obs) := parting pr ++ [(1, .store 6 3 none [7], .none), (2, .store 7 3 none [8], .none)]

end

/-- The state before the operation `i` of a script. -/
abbrev before {pr : Kern → Nat → Prop} (l : List (Nat × Demand (Θs pr) × Obs)) (i : Nat) : Shared := stateAt l (origin [] blank) i

/-- **Two stores in a `Synchronized` leaf, each one in its section** (B7.22; B7.28; S2 C44, C48, C52, C51.2(d)). Each task has an observation of `x` when it stores, and the other one too: the pair is not exclusive, and no loss of a right can order it. The named protocol does: the second section acquires the lock from the release of the first one, so the first store comes before the
second one. All the conditions of `Conforms` hold, `SyncOrdered` among them. -/
theorem sections_ordered : Went [] blank (sections Held) (fun H s => Conforms (reference (Θs Held)) H s (sections Held).length ∧ Cleared (reference (Θs Held)) H 14 17) ∧
    (∀ c ∈ [1, 2], ∀ i ∈ [14, 17], cap (before (sections Held) i).S (before (sections Held) i).L.reg c 3 = some .observe) ∧ SyncLeaf (Θs Held).ks 3 := by
  have h : passing Ready₃ (sections Held) (origin [] blank) 0 [] (fun ys _ => okay (reference (Θs Held)) ys && (ys.all (fun y => settledAt y.2) && decide (Linking (reference (Θs Held)) ys 1 14 2 17))) = true := by decide +kernel
  obtain ⟨h₁, h₂⟩ := passing_spec ready_goes h
  rw [List.reverse_nil, List.nil_append, Bool.and_eq_true, Bool.and_eq_true] at h₂
  obtain ⟨g₁, g₂, hord⟩ := okay_iff.1 h₂.1
  have hU := went_unfolding (Θ := Θs Held) (fun _ _ h => h.elim) (show StaticsOK [] by decide) h₁
  obtain ⟨g₃, g₄, g₅⟩ := orderly_of hord pass_lists hU g₁
  refine ⟨⟨h₁, conforming hU (by decide) rfl (fun i hi => ?_) (fun i c d v st hx => ?_) g₃ g₄ g₅ (g₂.sources pass_lists), (of_decide_eq_true h₂.2.2 : Linking _ _ 1 14 2 17).cleared hord pass_lists hU⟩, by decide +kernel, rfl⟩
  · unfold historyAt; rw [List.getElem?_eq_none hi]; rfl
  · obtain ⟨x, hx', e⟩ := Option.map_eq_some_iff.1 hx
    have := List.all_eq_true.1 h₂.2.1 _ ((pass_lists.mem i _).1 hx)
    cases this

/-- **The same stores without the lock** (B7.22; S2 C33, C35, C52). The rights allow them: the first condition that fails is the named protocol, at the first store, since the lock records no grant. If no protocol is asked for, both are done, and they are a data race: `SyncOrdered` is an obligation of its own. -/
theorem sections_apart : ((¬ Held (before (loose Held) 13).kern 1 ∧ WriteSharedPre (Θs Held).ks.toK ((before (loose Held) 13).S.view 1) 6 (region (before (loose Held) 13).S 3)) ∧ ¬ Legal 1 (.store 6 3 none [7] : Demand (Θs Held)) (before (loose Held) 13)) ∧
    Went [] blank (loose fun _ _ => True) fun H s => Graphed (reference (Θs fun _ _ => True)) H s (loose fun _ _ => True).length ∧ Raced (reference (Θs fun _ _ => True)) H 13 14 := by
  have h : ¬ Held (before (loose Held) 13).kern 1 ∧ WriteSharedPre (Θs Held).ks.toK ((before (loose Held) 13).S.view 1) 6 (region (before (loose Held) 13).S 3) ∧ 3 ∈ region (before (loose Held) 13).S 3 := by decide +kernel
  exact ⟨⟨⟨h.1, h.2.1⟩, fun hl => h.1 (hl.2.2.2.1 3 h.2.2 rfl)⟩, clashing (Can := Ready₃) (Θ := Θs fun _ _ => True) (fun _ _ h => h.elim) ready_goes (by decide) (by decide +kernel)⟩

end Ern.Corpus.ControlFlow.Synchronized
