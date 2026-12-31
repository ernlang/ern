import Ern.Corpus.ControlFlowInstalled

/-!
# Control flow corpus: one capacity for each activation (test module)

The capacity of B4.5.3 on a function that calls itself inside a scope with a unit, on both machines:

* `each_capacity`: one contract gives to every provider the capacity `cap` for the units of its own slot, so the premises of `site_never_fails` are
  realizable for all the activations at once;
* `dig_fits`: with one place for each provider, two units are due at the same time, one for each activation: the bound is that of the body, and the depth is not
  in it;
* `dig_never_fails`: on every execution that goes on from the O6 of the outer activation, no O14 of this activation fails up to the end of its body;
* `dig_short`: with no place, the first O14 is legal and has the class `fail`.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The internal places of an activation with one owner slot, from its provider (B4.5.1). -/
def oneSlot (p : Nat) : Reserve := ⟨p, [p + 1]⟩

/-- Every provider has the capacity `cap` for the units of its own slot (B2.1.4). -/
abbrev each (cap : Nat) : Sat := fun p ls s => load (oneSlot p) s + ls.length ≤ cap

/-- The contracts with these providers. -/
abbrev Θd (cap : Nat) : Contracts := capΘ [] (each cap)

section
variable (cap : Nat)

/-- An operation followed by nothing else. -/
abbrev o1 (h : Head (Θd cap) Empty) (x : Option Nat := none) : Plan (Θd cap) Empty := .op h x .skip .skip

/-- `dig(k)`, for the copied scalar `k`. -/
def digs (id : Nat) (k : Opd) : Site (Θd cap) Empty := { site := id, fn := 30, args := [{ param := 0, opd := k, held := 50, taken := 51 }] }

/-- One copied parameter. -/
def digSig : Sig := { params := [⟨.copy, leaf1⟩] }

/-- Opens a unit, and calls itself inside once if its parameter is not null. -/
def dig : Func (Θd cap) Empty where
  name := 30
  sig := digSig
  schema := { slots := 1, params := [10] }
  body := .scope { id := 1, unit := some { prov := .lit (.desig 0 0), owner := .lit (.desig 1 1), shape := leaf1, parts := [(30, 0)] }, names := [30] } <|
    .seq (o1 cap (.readV (.var 10)) (some 20)) (.cond (.var 20) ((digs cap 1 (.lit (.data [0]))).plan digSig) .skip)

/-- `dig(1)`. -/
def digging : Program (Θd cap) Empty where
  statics := []
  initV := fun _ => none
  entryEnv := fun _ => none
  entry := (digs cap 0 (.lit (.data [1]))).plan digSig
  funs := [dig cap]

end

theorem each_capacity (cap p : Nat) : Capacity (Θd cap).ks.toK ((dig cap).reserve p) cap := fun _ _ => Iff.rfl

/-- The hygiene of the function, its bound and its formation (B2.1.4, B4.5.3), by computation on its declaration. -/
theorem dig_static : (dig 1).Tidy ∧ (dig 1).body.peak = 1 ∧ (dig 1).Formed ∧ (digs 1 0 (.lit (.data [1]))).Formed digSig := by decide

/-- The schedule of `digging`, of at most `n` transitions: the outer activation reads 1, and the inner one 0. -/
def digTo (cap n : Nat) : List (Nat × Obs) := solo (digging cap) 0 n (digging cap).init
  [.none, .none, .none, .none, .none, .content [1], .none, .none, .none, .none, .content [0], .none, .none, .none, .none, .none, .none]

/-- The configuration after it. -/
abbrev dug (cap n : Nat) : Config (Ctl (Θd cap) Empty) := after (digging cap) (digging cap).init (digTo cap n)

/-- B4.5.3: at the capacity of one place for each provider, the program runs to its completion. At the deepest point the two activations have a unit each, the places
3 and 7, supplied by the providers 0 and 4: two places are due, and each load is 1. The two loads are 0 at the end. -/
theorem dig_fits (m : Mach) : Runs (digging 1) m (digging 1).init (digTo 1 60) ∧
    (((dug 1 38).Q 0).map (·.depth) = some 2 ∧ load (oneSlot 0) (dug 1 38).st.S.flat = 1 ∧ load (oneSlot 4) (dug 1 38).st.S.flat = 1) ∧
    ((dug 1 60).Q 0).map (·.phase) = some .completed ∧ load (oneSlot 0) (dug 1 60).st.S.flat = 0 ∧ load (oneSlot 4) (dug 1 60).st.S.flat = 0 := by
  refine ⟨?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  cases m <;> decide +kernel

theorem digging_init (cap : Nat) : InitContract (digging cap) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt.2 (Nat.zero_le l))⟩
  valid _ _ h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

theorem digging_grounded : (digging 1).Grounded :=
  ⟨fun g hg => by rw [List.mem_singleton.1 hg]; show (dig 1).body.Inside (upTo _ _) .none; decide, by show Plan.Inside (upTo 0 0) .none (digging 1).entry; decide, fun _ _ h => (nomatch h)⟩

/-- The site of the entry is at its O6 after 5 transitions. -/
theorem dig_called (m : Mach) : ∃ q K au v, (dug 1 5).Q 0 = some q ∧ q.cur = .run (.call ((digs 1 0 (.lit (.data [1]))).call digSig)) ∧
    SiteInv digSig (digs 1 0 (.lit (.data [1]))) 0 K 1 [1, 0] 0 0 ((digs 1 0 (.lit (.data [1]))).stages digSig) [] au v (dug 1 5) := by
  have hr₀ : Run (Step (digging 1) (Ext.empty _) m) (.running (digging 1).init) _ (.running (dug 1 1)) := runs_run (show Runs (digging 1) m _ (digTo 1 1) by cases m <;> decide +kernel)
  have hr₁ : Run (Step (digging 1) (Ext.empty _) m) (.running (dug 1 1)) _ (.running (dug 1 5)) :=
    runs_run (show Runs (digging 1) m (dug 1 1) (List.replicate 4 (0, .none)) by cases m <;> decide +kernel)
  have hi := init_contentInv (digging_init 1)
  obtain ⟨hn, hs⟩ := site_start (g := digSig) (s := digs 1 0 (.lit (.data [1]))) (c := 0) (f := 1) (B := [1, 0]) (B' := [0]) (σ := dug 1 1) dig_static.2.2.2 (controlLive_run (Ext.empty_lawful m) hi.2 hr₀)
    (run_kInvCA (Ext.empty_lawful m) (wΘ_dd _) hr₀ hi.1.kernel) (names_run digging_grounded hr₀ fun q hq => by cases hq; nofun) rfl trivial rfl rfl rfl
  have hcalm : ∀ x ∈ trace (digging 1) (dug 1 1) (List.replicate 4 (0, .none)), ∀ q, x.1.Q 0 = some q →
      q.cur ≠ .run (.call ((digs 1 0 (.lit (.data [1]))).call digSig)) ∧ ∀ w, q.cur ≠ .leave w := fun x hx q hq => by
    simp only [List.replicate, trace, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> cases hq <;> exact ⟨nofun, nofun⟩
  obtain ⟨au, v, h⟩ := site_called digging_grounded.funs (wΘ_dd _) dig_static.2.2.2 hn hs hr₁ hcalm (q := _) rfl rfl rfl
  exact ⟨_, _, au, v, rfl, rfl, h⟩

/-- **The capacity theorem, on a real entry** (B4.5.3; B4-O08, B4-O09): on every execution that goes on from the O6 of the outer activation, whatever is read, no O14
from its provider, the place 0, fails before its body is complete. -/
theorem dig_never_fails (m : Mach) {r : RunState (Ctl (Θd 1) Empty)} {h : List (Config (Ctl (Θd 1) Empty) × Act (Θd 1) Empty)}
    (hr : Run (Step (digging 1) (Ext.empty _) m) (.running (dug 1 6)) h r) : ∃ h₁ h₂, h = h₁ ++ h₂ ∧
      (∀ x ∈ h₁, ∀ q ow sh, x.1.Q 0 = some q → request (digging 1) q = some (.core (.alloc 0 ow sh)) → ¬ Fails 0 (.alloc 0 ow sh : Demand (Θd 1)) x.1.st) ∧
      (h₂ ≠ [] → ∃ σ₁ q₁, Run (Step (digging 1) (Ext.empty _) m) (.running (dug 1 6)) h₁ (.running σ₁) ∧ σ₁.Q 0 = some q₁ ∧ q₁.cur = .run .skip ∧ q₁.kont.length = 1) := by
  obtain ⟨q, K, au, v, hq, hcur, hi⟩ := dig_called m
  have hready : Ready (digging 1) m 0 .none (dug 1 5) := by cases m <;> decide +kernel
  have hent : (digging 1).entering q.env ((digs 1 0 (.lit (.data [1]))).call digSig) = some (dig 1, ⟨[(0, .data [1])], [], none⟩) := by
    cases hq; exact entering_some.2 ⟨rfl, rfl, by decide⟩
  have hk : q.kont.length = 0 := by cases hq; rfl
  have hop : OperandsReady (Θd 1) (dug 1 5).st.S digSig ⟨[(0, .data [1])], [], none⟩ := fun v hv q hq hm => by
    rw [List.mem_singleton.1 hv] at hq; cases hq; cases hm
  have hrep : Represented (advance (digging 1) 0 .none (dug 1 5)).2.st 0 0 (dig 1) ⟨[(0, .data [1])], [], none⟩ := by
    have hu : ∀ x, Unsynced (Θd 1) (advance (digging 1) 0 .none (dug 1 5)).2.st.S x := fun x l _ h => (nomatch h)
    intro i hi
    have hi : i ∈ [Inst.fill 0 0 [0], Inst.fill 2 2 [1]] := hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl
    · exact ⟨by decide +kernel, fun l _ v hv => by have := assoc_mem hv; simp only [List.mem_singleton] at this; subst this; show 0 < 100; decide, hu _⟩
    · exact ⟨by decide +kernel, fun l _ v hv => by have := assoc_mem hv; simp only [List.mem_singleton] at this; subst this; show 1 < 100; decide, hu _⟩
  have hap : UnitsApart (dug 1 5) := unitsApart_run (m := m) (runs_run (show Runs (digging 1) m _ (digTo 1 5) by cases m <;> decide +kernel))
  have := site_never_fails digging_grounded.funs (wΘ_dd _) dig_static.2.2.2 hi hq hcur hent rfl (advance_step hready) (by rfl) hop hrep dig_static.1 hap (each_capacity 1 0)
    (Nat.le_of_eq dig_static.2.1) hr
  rw [hk] at this
  exact this

/-- B4.5.3, S1 §71: with no place for its units, the provider of the outer activation does not satisfy the first O14. The request is the same and is legal; its class is
`fail`, and it has no transition. -/
theorem dig_short (m : Mach) : Runs (digging 0) m (digging 0).init (digTo 0 16) ∧
    ∃ d, ((dug 0 16).Q 0).bind (request (digging 0)) = some (.core d) ∧ Legal 0 d (dug 0 16).st ∧ Fails 0 d (dug 0 16).st := by
  refine ⟨by cases m <;> decide +kernel, .alloc 0 1 leaf1, rfl, legal_of_check rfl (by decide +kernel), ?_⟩
  show ¬ each 0 _ _ _
  decide +kernel

end Ern.Corpus.ControlFlow.Calls
