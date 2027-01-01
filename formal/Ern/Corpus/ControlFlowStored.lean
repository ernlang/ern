import Ern.ControlFlow.Sequential
import Ern.Corpus.ControlFlowDug
import Ern.Corpus.ControlFlowEndings
import Ern.ControlFlow.Safe

/-!
# Control flow corpus: an accepted function under a real capacity (test module)

With the contracts `Θd cap`, where a provider serves `cap` places (B2.1.4), and so where an O14 can fail:

* `cellar`: a function whose body opens a scope with an automatic unit, writes in it and closes it;
* `cellar_verified`, `store_accepted`: with a capacity of one place, it is verified, and the program that calls it is accepted. So no O14 fails on its executions (`store_safe`);
* `store_short`: with no place, the same O14 is legal and has the class `fail`, and the program is accepted in no domain of facts.

The contract is that of one use: its precondition fixes the state of the caller. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-! ## The program -/

section
variable (cap : Nat)

def cellScope : ScopeDecl := { id := 1, unit := some { prov := .lit (.desig 0 0), owner := .lit (.desig 1 1), shape := leaf1, parts := [(30, 0)] }, names := [30] }

/-- One unit, in the owner slot of the function. -/
def cellar : Func (Θd cap) Empty where
  name := 1
  sig := {}
  schema := { slots := 1 }
  body := .scope cellScope (o1 cap (.write (.var 30) (.lit (.data [5]))))

def cellSite : Site (Θd cap) Empty := { fn := 1 }

def store : Program (Θd cap) Empty where
  statics := []
  initV := fun _ => none
  entryEnv := fun _ => none
  entry := (cellSite cap).plan {}
  funs := [cellar cap]

end

theorem store_init (cap : Nat) : InitContract (store cap) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (Nat.zero_le l))⟩
  valid _ _ h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

/-! ## The states of the call -/

/-- The operations of the call, in order: the O6, the O10 of the provider, the O14, the write in the unit, its O13 and the O7. -/
def callOps : List (Demand (Θd 1)) := [.enter [] (cellar 1).frame, .write 0 0 [0], .alloc 0 1 leaf1, .write 2 2 [5], .free 2 2, .exit]

/-- The state after the first `n` operations of the call, from the state of the entry. -/
def cellAt (n : Nat) : Shared := (callOps.take n).foldl (fun st d => effect 0 d .none st) (effect 0 (.bootEnter [] [] : Demand (Θd 1)) .none (store 1).initShared)

/-- A step of this list is legal, does not fail, and leads to the next state, with its result. -/
theorem op_step {n : Nat} {d : Demand (Θd 1)} (hd : callOps[n]? = some d) (hc : Check 0 d (cellAt n).S (cellAt n).V) (hp : Provided 0 d (cellAt n).S) (hL : (cellAt n).L = ⟨[], []⟩) :
    Legal 0 d (cellAt n) ∧ ¬ Fails 0 d (cellAt n) ∧ ∀ o w st', Succ 0 d (cellAt n) o w st' → o = .none → w = result (cellAt n).S d .none ∧ st' = cellAt (n + 1) := by
  refine ⟨legal_of_check hL hc, hp.not_fails, fun o w st' hs ho => ?_⟩
  subst ho
  obtain ⟨-, -, hw, rfl⟩ := succ_effect hs
  refine ⟨hw, ?_⟩
  unfold cellAt
  rw [List.take_add_one, hd]; simp

/-! ## The contract of this use, and the verification -/

/-- The contract: before the O6 the state is that of the entry; after the O7 it is the one that the six operations give. It permits no stop, and it says nothing of the prefixes. -/
def once : Pact (Θd 1) Empty where
  sig := {}
  Param := Unit
  pre _ c t st := c = 0 ∧ t = ⟨[], [], none⟩ ∧ st = cellAt 0
  during _ _ _ _ _ := True
  halts _ _ _ _ _ _ := False
  post _ _ _ _ _ _ st' := st' = cellAt 6

def pacts₆ (f : Nat) : Option (Pact (Θd 1) Empty) := if f = 1 then some once else none

/-- The facts on the layers and the points, without interference; no stop is permitted. -/
abbrev spot : Dom (Θd 1) Empty where
  Fact := List (Layer (Θd 1) Empty) → Point → Prop
  γ A _ L pt := A L pt
  rely _ s s' := s' = s
  Ob := Unit
  Holds _ := True
  Duty _ _ _ _ _ := True
  pacts := pacts₆
  stops _ _ := False

abbrev only (B : spot.Fact) : Outs spot := fun w => match w with
  | none => some B
  | some _ => none

theorem still (A : spot.Fact) : Kept spot 0 A := fun _ _ st' h hr => by
  have hr : st' = _ := hr
  subst hr; exact h

/-- In the activation, outside its scope, after `n` operations. -/
def Out_ (n : Nat) : spot.Fact := fun L pt => (∃ h, L = [.entered h]) ∧ pt.st = cellAt n
/-- In the scope. -/
def In_ (n : Nat) : spot.Fact := fun L pt => (∃ h i, L = [.opened ⟨i, cellScope, some ⟨2, 2, 1⟩, [], []⟩, .entered h]) ∧ pt.env 30 = some (.desig 2 2) ∧ pt.st = cellAt n
/-- At the end of its closing, with the unit `u`. -/
def Shut_ (u : Option UnitRef) (n : Nat) : spot.Fact := fun L pt => (∃ h i, L = [.shut none ⟨i, cellScope, u, [], []⟩ [], .entered h]) ∧ pt.st = cellAt n

section
variable {m : Mach}

theorem s_write {A B : spot.Fact} {n a p v : Nat} {d x : Opd} (hd : callOps[n]? = some (.write a p [v])) (hc : Check 0 (.write a p [v] : Demand (Θd 1)) (cellAt n).S (cellAt n).V)
    (hL : (cellAt n).L = ⟨[], []⟩) (hA : ∀ L pt, A L pt → pt.st = cellAt n ∧ d.eval pt.env = some (.desig a p) ∧ x.eval pt.env = some (.data [v]) ∧ ∀ r, B (extend [r] L) ⟨pt.env, pt.pay, cellAt (n + 1)⟩) :
    Derives spot (Ext.empty (Θd 1)) m 0 A (.run (o1 1 (.write d x))) (only B) [] := by
  obtain ⟨h₁, -, h₃⟩ := op_step hd hc trivial hL
  refine .core (O := []) (O' := []) (post := fun e => match e with | .normal => some B | .casFailure => none) (still A) (fun _ => ⟨?_, ?_, [], fun _ _ _ => trivial⟩)
    (fun B' hB => by cases hB; exact ⟨still B, rfl⟩) fun B' hB => by cases hB
  · intro L pt hp
    obtain ⟨hs, he, hv, hB⟩ := hA L pt hp
    refine ⟨.write a p [v], by simp [Head.request, he, hv, LVal.desig?, LVal.data?], by rw [hs]; exact h₁, fun o w st' _ hsu => ?_⟩
    obtain ⟨hw, rfl⟩ := h₃ o w st' (by rw [← hs]; exact hsu) hsu.1
    subst hw
    exact ⟨B, rfl, hB _⟩
  · rintro env st - r hr o w st' - -
    simp only [Head.request] at hr
    obtain ⟨_, -, hr⟩ := Option.bind_eq_some_iff.1 hr
    obtain ⟨_, -, hr⟩ := Option.map_eq_some_iff.1 hr
    cases hr; trivial

theorem cellar_body : Derives spot (Ext.empty (Θd 1)) m 0 (Out_ 2) (.run (.block 0 none ((cellar 1).body.rebase 0 0))) (only (Out_ 5)) [] := by
  refine .block (O₁ := only (Out_ 5)) (still _) ?_ (fun B' hB => ⟨_, rfl, still _, by cases hB; exact .refl _⟩) (fun w B' _ hB => by cases hB) fun w B' _ hB => by cases hB
  refine .scope (d := cellScope) (O := []) (o₁ := []) (o₂ := []) (B := In_ 3) (O₁ := only (In_ 4)) (G := fun _ _ => Shut_ (some ⟨2, 2, 1⟩) 4) (still _) (fun _ => ⟨fun _ _ => ⟨[], fun _ _ _ => trivial⟩, ?_⟩)
    (s_write (n := 3) (a := 2) (p := 2) (v := 5) rfl (by decide +kernel) rfl ?_) (fun w F hF => ?_) (fun w F T hF hT => ?_)
  · -- the O14
    rintro L pt ⟨⟨h, rfl⟩, hs⟩
    obtain ⟨h₁, h₂, h₃⟩ := op_step (n := 2) (d := .alloc 0 1 leaf1) rfl (by decide +kernel) (by decide +kernel) rfl
    refine ⟨.alloc 0 1 leaf1, rfl, by rw [hs]; exact h₁, by rw [hs]; exact h₂, fun o w st' _ hsu i env a hc => ?_⟩
    obtain ⟨hw, rfl⟩ := h₃ o w st' (by rw [← hs]; exact hsu) hsu.1
    subst hw
    cases hc
    exact ⟨⟨_, i, rfl⟩, rfl, rfl⟩
  · rintro L pt ⟨⟨h, i, rfl⟩, he, hs⟩; exact ⟨hs, he, rfl, fun r => ⟨⟨_, i, rfl⟩, he, rfl⟩⟩
  · -- the start of the closing
    cases w with
    | some w => cases hF
    | none =>
      cases hF
      rintro L A pt - ⟨⟨h, i, hL⟩, -, hs⟩
      cases hL
      exact ⟨⟨h, i, rfl⟩, hs⟩
  · -- the O13, then the end of the activation
    cases w with
    | some w => cases hF
    | none =>
      cases hF
      obtain ⟨L, A, pt, -, ⟨⟨h, i, hL⟩, -, -⟩, rfl⟩ := hT
      cases hL
      refine .done (M := Shut_ none 5) (B := Out_ 5) (still _) (still _) (still _) rfl (fun _ => ⟨⟨[], fun _ _ _ _ _ _ _ => trivial⟩, ?_⟩) ?_ ?_
      · rintro L A' pt u - hu ⟨⟨h, i, hL⟩, hs⟩
        cases hL; cases hu
        obtain ⟨h₁, -, h₃⟩ := op_step (n := 4) (d := .free 2 2) rfl (by decide +kernel) trivial rfl
        refine ⟨by rw [hs]; exact h₁, fun o w st' hsu => ?_⟩
        obtain ⟨-, rfl⟩ := h₃ o w st' (by rw [← hs]; exact hsu) hsu.1
        exact ⟨⟨_, i, rfl⟩, rfl⟩
      · rintro L A' pt - hu ⟨⟨h, i, hL⟩, hs⟩
        cases hL; cases hu
      · rintro L A' pt - - ⟨⟨h, i, hL⟩, hs⟩
        cases hL
        exact ⟨⟨h, rfl⟩, hs⟩

theorem cellar_codes : Derives spot (Ext.empty (Θd 1)) m 0 (Out_ 1) (.run ((cellar 1).code 0 0 ⟨[], [], none⟩)) (only (Out_ 5)) [] := by
  refine .seq (o₁ := []) (o₂ := []) (O₁ := only (Out_ 2)) (still _) (.seq (o₁ := []) (o₂ := []) (O₁ := only (Out_ 2)) (still _)
      (s_write (n := 1) (a := 0) (p := 0) (v := 0) rfl (by decide +kernel) rfl ?_) (fun B hB => by cases hB; exact .skip (still _) rfl) fun w B hB => by cases hB)
    (fun B hB => by cases hB; exact cellar_body) fun w B hB => by cases hB
  rintro L pt ⟨⟨h, rfl⟩, hs⟩; exact ⟨hs, rfl, rfl, fun r => ⟨⟨_, rfl⟩, rfl⟩⟩

/-- **`cellar` is verified, with a capacity of one place** (B4.3, B4.5.3): the O14 of its scope satisfies the provider. -/
theorem cellar_verified : Verified spot.table (Ext.empty (Θd 1)) m once (cellar 1) := by
  refine ⟨rfl, by decide, .scope (.op .skip .skip), nofun, fun c lam t st had hpre _ hk => ?_⟩
  obtain ⟨rfl, rfl, rfl⟩ := hpre
  refine ⟨spot, Out_ 1, only (Out_ 5), [], ⟨rfl, rfl, rfl, rfl⟩, fun _ _ h => h, cellar_codes, (fun _ h => nomatch h), fun _ => rfl, fun o w st' _ hs => ?_, fun _ _ _ _ => trivial, fun _ _ _ _ => trivial, (fun _ _ _ h => h.elim), (fun _ _ _ _ ht => absurd ht (Crew.mayTrap_bare fun _ => rfl)), nofun, fun B hB h pt hp hpc => ?_⟩
  · obtain ⟨-, -, h₃⟩ := op_step (n := 0) (d := .enter [] (cellar 1).frame) rfl (by decide +kernel) trivial rfl
    exact ⟨⟨_, rfl⟩, (h₃ o w st' hs hs.1).2⟩
  · cases hB
    obtain ⟨-, hs⟩ := hp
    obtain ⟨h₁, -, h₃⟩ := op_step (n := 5) (d := .exit) rfl (by decide +kernel) trivial rfl
    show Engaged.Leaves _ _ h pt.st
    rw [hs] at hpc ⊢
    refine ⟨h₁, fun o w st' hsu => ?_⟩
    have hst := (h₃ o w st' hsu hsu.1).2
    exact ⟨.returned, rfl, hst, by rw [hst]; exact Points.covering_own (Θ := Θd 1) (st := cellAt 0) (st' := cellAt 6) (fun _ _ => false) (fun _ _ => false) (fun st r => ⟨fun h => absurd h (undue r), nofun⟩) nofun (by decide +kernel), nofun, Crew.declares_bare fun _ => rfl⟩

end

/-! ## The program -/

/-- In the entry, after `n` operations of the call. -/
def Top_ (n : Nat) : spot.Fact := fun L pt => L = [] ∧ pt.st = cellAt n

/-- **The program is accepted, with a capacity of one place** (B1.7, B4.3, B4.5.3). -/
theorem store_accepted (m : Mach) : SafeAccepted spot (Ext.empty (Θd 1)) m (store 1) := by
  have r₁ : (store 1).resolve 1 = some (cellar 1) := by
    unfold Program.resolve
    rw [show ((store 1).funs.filter fun g => decide (g.name = 1)) = [cellar 1] by simp [store, cellar]]
    exact ite_eq_left (by decide)
  have s₁ : (store 1).sigs 1 = some {} := by show Option.map _ ((store 1).resolve 1) = _; rw [r₁]; rfl
  have enter : Legal 0 (.bootEnter [] [] : Demand (Θd 1)) (store 1).initShared := legal_of_check rfl (by decide +kernel)
  refine ⟨store_init 1, ⟨.site (s := cellSite 1) (g := {}) s₁ (by decide) (by decide) nofun, fun G hG => ?_⟩, fun f K hK => ?_, nofun, ⟨fun _ _ pt => pt = ⟨fun _ => none, none, (store 1).initShared⟩, Top_ 0, Top_ 6, only (Top_ 6), [],
    ⟨rfl, fun n pt st' h hr => ?_, fun n _ _ _ h => ?_, ?_, ?_⟩, ?_, fun _ h => by cases h; rfl, fun _ => rfl, fun _ h => (nomatch h)⟩, nofun, nofun⟩
  · rw [List.mem_singleton.1 hG]; exact .scope (.op .skip .skip)
  · unfold spot pacts₆ at hK
    simp only at hK
    split at hK
    · cases hK; subst f; exact ⟨cellar 1, r₁, cellar_verified⟩
    · cases hK
  · have hr : st' = pt.st := hr
    subst hr; exact h
  · cases n <;> cases h
  · rintro pt rfl
    refine ⟨enter, fun o w st' hs => ⟨rfl, ?_⟩⟩
    have ho : o = .none := hs.1
    subst ho
    exact (succ_effect hs).2.2.2
  · rintro pt ⟨-, hs⟩
    rw [hs]; exact legal_of_check rfl (by decide +kernel)
  · have hcall : CallOK spot 0 (Top_ 0) ((cellSite 1).call {}) once (Top_ 6) := by
      rintro L pt ⟨rfl, hs⟩
      rw [hs]
      have hl : (cellAt 0).L = ⟨[], []⟩ := rfl
      exact ⟨⟨[], [], none⟩, rfl, ⟨_, rfl, rfl, trivial⟩, ⟨⟨.refl _, nofun, rfl, rfl⟩, nofun, nofun, by unfold EnterCheck; decide +kernel, fun s hp => encap_of_no_entry hl hp⟩, (), ⟨rfl, rfl, rfl⟩, fun _ _ _ _ => trivial, fun _ h => h.elim,
        fun i h st' _ hp _ _ => ⟨rfl, hp⟩⟩
    exact .seq (o₁ := []) (o₂ := []) (O₁ := only (Top_ 0)) (still _) (.skip (still _) rfl)
      (fun B hB => by cases hB; exact .call (K := once) (B := Top_ 6) (still _) (still _) rfl rfl fun _ => ⟨hcall, fun s => ⟨[], fun _ _ _ => trivial⟩⟩) fun w B hB => by cases hB

/-- The pending request of context 0 is the O14 of the unit from the provider 0. -/
def Asks14 (cap : Nat) (σ : Config (Ctl (Θd cap) Empty)) : Prop := OptP (σ.Q 0) (fun q => match request (store cap) q with
  | some (.core (.alloc pr _ s)) => pr = 0 ∧ s = leaf1
  | _ => False) False

instance (cap : Nat) (σ : Config (Ctl (Θd cap) Empty)) : Decidable (Asks14 cap σ) := by
  unfold Asks14
  cases σ.Q 0 with
  | none => exact isFalse id
  | some q => exact (by unfold OptP; dsimp only; split <;> infer_instance)

/-- The configuration after `n` transitions of context 0. -/
abbrev stored (cap n : Nat) : Config (Ctl (Θd cap) Empty) := after (store cap) (store cap).init (List.replicate n (0, .none))

theorem asks_alloc {cap : Nat} {σ : Config (Ctl (Θd cap) Empty)} (h : Asks14 cap σ) : ∃ q ow, σ.Q 0 = some q ∧ request (store cap) q = some (.core (.alloc 0 ow leaf1)) := by
  unfold Asks14 at h
  cases hq : σ.Q 0 with
  | none => rw [hq] at h; exact h.elim
  | some q =>
    rw [hq] at h
    unfold OptP at h
    dsimp only at h
    split at h
    · rename_i pr ow s hr
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨q, ow, rfl, hr⟩
    · exact h.elim

/-- **No O14 fails in the accepted program** (B1.2, B2.1.4; B4-O08, B4-O19): its O14 is reached inside the call, under a contract that can refuse it, and the acceptance alone gives that it is legal and does
not fail. -/
theorem store_safe (m : Mach) : ∃ h q ow, Run (Step (store 1) (Ext.empty (Θd 1)) m) (.running (store 1).init) h (.running (stored 1 11)) ∧ (stored 1 11).Q 0 = some q ∧ q.depth = 1 ∧
    request (store 1) q = some (.core (.alloc 0 ow leaf1)) ∧ Legal 0 (.alloc 0 ow leaf1 : Demand (Θd 1)) (stored 1 11).st ∧ ¬ Fails 0 (.alloc 0 ow leaf1 : Demand (Θd 1)) (stored 1 11).st := by
  have hr : Run (Step (store 1) (Ext.empty _) m) (.running (store 1).init) _ (.running (stored 1 11)) := runs_run (show Runs (store 1) m _ (List.replicate 11 (0, .none)) by cases m <;> decide +kernel)
  obtain ⟨q, ow, hq, hreq⟩ := asks_alloc (show Asks14 1 (stored 1 11) by decide +kernel)
  have hd : ((stored 1 11).Q 0).map (·.depth) = some 1 := by decide +kernel
  rw [hq] at hd
  exact ⟨_, q, ow, hr, hq, Option.some.inj hd, hreq, (accepted_run (store_accepted m) hr (accepted_unlaunched (store_accepted m) (fun _ => rfl) hr)).2 q _ hq hreq⟩

/-- **Without capacity the same program is accepted in no domain of facts** (B2.1.4, B4.5.3): its O14 is reached and has the class `fail`. -/
theorem store_short (m : Mach) (D : Dom (Θd 0) Empty) : ¬ SafeAccepted D (Ext.empty (Θd 0)) m (store 0) := fun hS => by
  have hr : Run (Step (store 0) (Ext.empty _) m) (.running (store 0).init) _ (.running (stored 0 11)) := runs_run (show Runs (store 0) m _ (List.replicate 11 (0, .none)) by cases m <;> decide +kernel)
  obtain ⟨q, ow, hq, hreq⟩ := asks_alloc (show Asks14 0 (stored 0 11) by decide +kernel)
  refine ((accepted_run hS hr ((show (store 0).Bars false true by decide).unlaunched hr)).2 q _ hq hreq).2 ?_
  show ¬ each 0 _ _ _
  decide +kernel

end Ern.Corpus.ControlFlow.Calls
