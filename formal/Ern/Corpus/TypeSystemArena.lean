import Ern.Corpus.ControlFlowBlocks
import Ern.TypeSystem.Arena

/-!
# Type system corpus: an arena of fresh typed storage (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-044 to TS-049, on both machines. The storage is the pair 3 over the leaves 4 and 5; its value is the place 6, which holds `internal`; the blocks go to the places 7 to 9, and 10 is an ordinary place. These are executions of the machine, and no verdict of acceptance: the computed judgment covers neither the reads of stored accesses nor the administrations.

* `prepared`: the O12 of the whole pair through `internal`, before the O17, from a storage that the caller has written: the old values are lost, the invariant `Fresh` holds, and nothing has been issued;
* `reissued`, `reissued_read`, `other_read`: the same O12 after both restitutions and before the O19: the reissued leaf cannot be read before a new O10, and then gives the new value;
* `stale_read`, `never_written`: the trace of TS-044 without this O12: the former content is read, and the other leaf was never written. They are `Ern.Corpus.ControlFlow.Arenas.cleared_runs` and `cleared_uninit`, with the invariant that fails;
* `live_block`, `survivor_refused`, `engine_refused`, `pin_refused`, `static_pin`: the variations of TS-048, one at a time, with their twins;
* `loan_survives`, `inner_refused`: the external loan and the internal access of TS-049;
* `byte_domain`: a fresh storage of bytes does not become one of another type;
* `client_refused`, `issued_pin`: what the contract excludes of the client though the kernel admits it, and a pin that it admits;
* `library_serves`, `library_bound`, `library_breaks`, `library_ready`: one history with every rule of the protocol, which the general theorems of `Ern.TypeSystem.Arena` apply to, and the same without the O12;
* `inside_breaks`: a destination in the storage, outside the region: the O18 is legal and the invariant is lost, which is why the library excludes it (TS-045).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.Arenas

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.TypeSystem Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Arenas
open Ern.ControlFlow hiding freed
open Ern.Corpus.ControlFlow hiding Finished

/-- The O12 of the whole storage, through the designation `51` that `internal` gives. -/
abbrev emptied : PlanX := one (.endV (.var 51))

/-- The caller has written both leaves; the library installs `internal`, ends the storage, and registers it. -/
def fresh (rest : List PlanX) : Program Θk AX := field [pair, leaf, leaf, leaf, leaf, leaf] []
  (line ([one (.write (.var 4) (datum 8)), one (.write (.var 5) (datum 8))] ++ owning 3 ++ [emptied, one (.ext .newArena [.var 51]) (some 52)] ++ rest))

/-- The invariant of TS-047 on the first entry of the registry. -/
def FreshAt (σ : Config (Ctl Θk AX)) : Prop := OptP (σ.st.L.ar[0]?) (fun E => Fresh σ.st.S.flat E) False

instance (σ : Config (Ctl Θk AX)) : Decidable (FreshAt σ) := by unfold FreshAt; infer_instance

/-- The storage is usable and its leaves are `Uninit`, without content; `internal` is active in 6, and modifies both leaves. -/
def Emptied (σ : Config (Ctl Θk AX)) : Prop := σ.st.S.flat.Usable 3 ∧ (∀ l ∈ [4, 5], σ.st.S.I l = .uninit ∧ σ.st.V l = none) ∧ stored σ.st.S 6 = some 9 ∧ ∀ l ∈ [4, 5], effective σ.st.S.flat 9 l = some .modify

instance (σ : Config (Ctl Θk AX)) : Decidable (Emptied σ) := by unfold Emptied; infer_instance

/-! ## The witness (TS-046, TS-048) -/

/-- **The O12 before the O17**: the values of the caller are lost, in the leaves that are never issued too; both leaves are available, and the invariant holds. -/
theorem prepared (m : Mach) : Administered (fresh []) m [.created 3 9] (fun σ => Emptied σ ∧ FreshAt σ ∧ entryAt σ 0 = some ([4, 5], [])) := administered 26 (by decide +kernel)

/-- A first issue gives no readable content: the O9 of the block fails at S1 §66.1, on a leaf that the caller had written. -/
theorem first_read (m : Mach) : Administered (fresh [issuing 7 4, held 7 53, one (.readV (.var 53)) (some 56)]) m [.created 3 9, .issued 0 [4] 7] (Declines (fresh [issuing 7 4, held 7 53, one (.readV (.var 53)) (some 56)]) (.inl (.read 10 4)) (66, 1, 2)) := administered 34 (by decide +kernel)

/-- Two blocks, the first one written; both are given back; then the O12 of the storage, the O19, and the issue of the leaf `q` to 9. -/
def again (q : Nat) (rest : List PlanX) : Program Θk AX := fresh ([issuing 7 4, issuing 8 5, held 7 53, one (.write (.var 53) (datum 9)), freed 53, held 8 54, freed 54, emptied, clearing] ++ (if q = 0 then [] else [issuing 9 q, held 9 55]) ++ rest)

/-- **The O12 before the O19**: the storage is usable and empty, `internal` is still active in 6, and the invariant holds again, with both leaves available and no issuance. -/
theorem reissued (m : Mach) : Administered (again 0 []) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0] (fun σ => Emptied σ ∧ FreshAt σ ∧ entryAt σ 0 = some ([4, 5], [])) := administered 53 (by decide +kernel)

/-- **The reissued leaf 4 cannot be read immediately** (S1 §66.1); after a legal O10 of 12, the O9 yields 12. The invariant holds after the issue, for the leaf that stays available. -/
theorem reissued_read (m : Mach) : Administered (again 4 [one (.readV (.var 55)) (some 56)]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [4] 9] (fun σ => (Declines (again 4 [one (.readV (.var 55)) (some 56)]) (.inl (.read 13 4)) (66, 1, 2)) σ ∧ FreshAt σ) ∧ Administered (again 4 [one (.write (.var 55) (datum 12)), one (.readV (.var 55)) (some 56)]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [4] 9] (fun σ => Finished σ ∧ valueOf σ 56 = some (.data [12])) := ⟨administered 61 (by decide +kernel), administered 67 (by decide +kernel)⟩

/-- **The same contrast on the leaf 5**, which no block had written. -/
theorem other_read (m : Mach) : Administered (again 5 [one (.readV (.var 55)) (some 56)]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [5] 9] (Declines (again 5 [one (.readV (.var 55)) (some 56)]) (.inl (.read 13 5)) (66, 1, 2)) ∧ Administered (again 5 [one (.write (.var 55) (datum 12)), one (.readV (.var 55)) (some 56)]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [5] 9] (fun σ => Finished σ ∧ valueOf σ 56 = some (.data [12])) := ⟨administered 61 (by decide +kernel), administered 67 (by decide +kernel)⟩

/-! ## The contrast without the O12 (TS-044) -/

/-- **Without the O12, the reissued leaf gives the old 9**: after the O19 the leaf 4 is available and `Init`, so the invariant fails. -/
theorem stale_read (m : Mach) : Administered (cleared 4) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [4] 9] (fun σ => Finished σ ∧ valueOf σ 56 = some (.data [9])) ∧ Administered (blocks [freed 53, held 8 54, freed 54, clearing]) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0] (fun σ => ¬ FreshAt σ ∧ σ.st.S.I 4 = .init ∧ entryAt σ 0 = some ([4, 5], [])) := ⟨administered 52 (by decide +kernel), administered 41 (by decide +kernel)⟩

/-- The leaf 5, never initialized, fails at S1 §66.1 all the same: the number of the holder and the stored datum are independent. -/
theorem never_written (m : Mach) : Administered (cleared 5) m [.created 3 9, .issued 0 [4] 7, .issued 0 [5] 8, .cleared 0, .issued 0 [5] 9] (Declines (cleared 5) (.inl (.read 13 5)) (66, 1, 2)) := administered 49 (by decide +kernel)

/-! ## The variations (TS-048) -/

/-- **A covering block still active on 4**: the O12 fails at S1 §69.1, and without this O12 the O19 fails at S1 §78.2. -/
theorem live_block (m : Mach) : Administered (fresh [issuing 7 4, emptied, clearing]) m [.created 3 9, .issued 0 [4] 7] (Declines (fresh [issuing 7 4, emptied, clearing]) (.inl (.endV 3)) (69, 1, 2)) ∧ Administered (fresh [issuing 7 4, clearing]) m [.created 3 9, .issued 0 [4] 7] (Declines (fresh [issuing 7 4, clearing]) (.inr (.cleared 0)) (78, 2, 1)) ∧ Administered (fresh [issuing 7 4, held 7 53, freed 53, emptied, clearing]) m [.created 3 9, .issued 0 [4] 7, .cleared 0] Finished := ⟨administered 32 (by decide +kernel), administered 31 (by decide +kernel), administered 43 (by decide +kernel)⟩

/-- The place 10 depends on the originless root of the pair, by an O5 from before the library takes the control. It ends before the O12 or not. -/
def surviving (ended : Bool) : Program Θk AX := field [pair, leaf, leaf, leaf, leaf, leaf] []
  (line ([one (.write (.var 10) (datum 1)), one (.depend (.var 10) (.var 3))] ++ owning 3 ++ (if ended then [one (.endV (.var 10))] else []) ++ [emptied, one (.ext .newArena [.var 51]) (some 52)]))

/-- **An external survivor on the common root** leaves the effective `Modify` of `internal` intact, and the O12 fails at S1 §69.3. Once the survivor has ended, the O12 and the O17 are legal. -/
theorem survivor_refused (m : Mach) : Administered (surviving false) m [] (fun σ => (Declines (surviving false) (.inl (.endV 3)) (69, 3, 1)) σ ∧ ∀ l ∈ [4, 5], effective σ.st.S.flat 9 l = some .modify) ∧ Administered (surviving true) m [.created 3 9] (fun σ => Emptied σ ∧ FreshAt σ) := ⟨administered 23 (by decide +kernel), administered 29 (by decide +kernel)⟩

/-- `Engine { title, scratch }` is the place 3, with `title` in 4 and the two elements 6 and 7 of `scratch` in 5; `title` depends on the root that covers both, or on nothing. -/
def engine (rooted : Bool) : Program Θk AX := field [[(none, 0), (some 0, 0), (some 0, 0), (some 2, 0), (some 2, 0)]] []
  (line ([one (.write (.var 4) (datum 1))] ++ (if rooted then [one (.depend (.var 4) (.var 3))] else []) ++ [one (.write (.var 6) (datum 2)), one (.endV (.var 5))]))

/-- **A dependency that `title` really keeps at the common root** blocks the end of `scratch` at S1 §69.3; no field has it by its position alone. -/
theorem engine_refused (m : Mach) : Administered (engine true) m [] (Declines (engine true) (.inl (.endV 5)) (69, 3, 1)) ∧ Administered (engine false) m [] Finished := ⟨administered 16 (by decide +kernel), administered 16 (by decide +kernel)⟩

/-- The leaf 4 is pinned through its block, which is then given back; an O16 comes before the O12 or not. -/
def pinning (ended : Bool) : Program Θk AX := fresh ([issuing 7 4, held 7 53, one (.pin (.var 53)) (some 60)] ++ (if ended then [one (.unpin (.var 53) (.var 60))] else []) ++ [freed 53, emptied, clearing])

/-- **A dynamic pin that is still there after the restitution** blocks the O12 at S1 §69.4, though the O19 alone does not read it (S1 §78). After a legal O16, whose external use is done, both are legal. -/
theorem pin_refused (m : Mach) : Administered (pinning false) m [.created 3 9, .issued 0 [4] 7] (Declines (pinning false) (.inl (.endV 3)) (69, 4, 1)) ∧ Administered (pinning true) m [.created 3 9, .issued 0 [4] 7, .cleared 0] (fun σ => Emptied σ ∧ FreshAt σ) := ⟨administered 41 (by decide +kernel), administered 47 (by decide +kernel)⟩

/-- The external use of this pin is over by the contracts of these witnesses (S1 §75): no transition of the arena establishes it. -/
theorem external_done : Θk.ks.toK.ExternalDone 0 := trivial

/-- **A static pin, apart from every dynamic one** (TS-048; S1 §69.4, §80): a leaf that the contract of the kernel designates as pinned never ends by an O12. The static storage of the place decides nothing by itself. -/
theorem static_pin {k : K} {s : S3} {p l : Nat} (hl : l ∈ footprint s.P p) (hp : k.Pinned l) : ¬ EndUsePre k s p := fun h => (h.notPinned l (List.mem_range.2 (mem_footprint.1 hl).1) (.inl hl)).2 hp

/-! ## The loans that the blocks store (TS-049) -/

/-- The text is the place 10, which the caller observes by the name 57. This loan is stored in the block 4, which is then given back; the O12 of the storage comes before the O19 or not; then the text is written at its origin. -/
def lending (ended : Bool) : Program Θk AX := fresh ([one (.write (.var 10) (datum 1)), one (.derive (.var 10) .observe) (some 57), issuing 7 4, held 7 53, one (.install (.var 57) (.var 53)), freed 53] ++ (if ended then [emptied] else []) ++ [clearing, one (.write (.var 10) (datum 2))])

/-- **An external loan stays active across an O19 alone**: it does not come from `internal`, so the O19 is legal, and the write of the text at its origin fails at S1 §67.1. **The O12 of the storage before the O19 ends it**, and the same write is legal right afterwards. -/
theorem loan_survives (m : Mach) : Administered (lending false) m [.created 3 9, .issued 0 [4] 7, .cleared 0] (fun σ => (Declines (lending false) (.inl (.write 8 10 [2])) (67, 1, 3)) σ ∧ stored σ.st.S 4 ≠ none ∧ ¬ FreshAt σ) ∧ Administered (lending true) m [.created 3 9, .issued 0 [4] 7, .cleared 0] (fun σ => stored σ.st.S 4 = none ∧ σ.st.V 10 = some 2 ∧ FreshAt σ) := ⟨administered 49 (by decide +kernel), administered 53 (by decide +kernel)⟩

/-- An access to the leaf 4, derived from `internal`, is stored in the leaf 5 through the block 8, which is then given back. The access ends before this restitution or not. -/
def inner (restored : Bool) (rest : List PlanX) : Program Θk AX := fresh ([one (.pure (.field 1) [.var 51]) (some 61), one (.write (.var 61) (datum 3)), one (.derive (.var 61) .observe) (some 62), issuing 8 5, held 8 54, one (.install (.var 62) (.var 54))] ++
  (if restored then [one (.follow (.var 54) leaf) (some 63), freed 63] else []) ++ [freed 54] ++ rest)

/-- **An access of `internal` to the inside of the arena, held in another leaf**, keeps `internal` from modifying the whole storage, even after the external restitutions: the O12 fails at S1 §69.1, and the O19 alone at S1 §78.2. With its end first, both are legal. -/
theorem inner_refused (m : Mach) : Administered (inner false [emptied, clearing]) m [.created 3 9, .issued 0 [5] 8] (Declines (inner false [emptied, clearing]) (.inl (.endV 3)) (69, 1, 2)) ∧ Administered (inner false [clearing]) m [.created 3 9, .issued 0 [5] 8] (Declines (inner false [clearing]) (.inr (.cleared 0)) (78, 2, 1)) ∧ Administered (inner true [emptied, clearing]) m [.created 3 9, .issued 0 [5] 8, .cleared 0] (fun σ => Emptied σ ∧ FreshAt σ) := ⟨administered 50 (by decide +kernel), administered 49 (by decide +kernel), administered 59 (by decide +kernel)⟩

/-- **No change of the type of a leaf** (TS-049): a byte leaf accepts its own codes only, and four of them need four data. In these contracts the codes are the numbers below 100: the code 200 is outside the domain of one leaf, and one datum for four leaves fails by the length, though it is in the domain of each. -/
theorem byte_domain (S : SC) : ¬ WriteOK (Θ := Θk) S [4] [200] ∧ (¬ WriteOK (Θ := Θk) S [4, 5, 6, 7] [5] ∧ ∀ l ∈ [4, 5, 6, 7], Θk.Valid l 5) :=
  ⟨fun h => absurd (h.2.1 4 (by decide) 200 (by decide)) (by decide), fun h => absurd h.1 (by decide), by decide⟩

/-! ## The exclusions of the library (TS-045) -/

/-- **A destination in the storage, outside the region**: S1 §77.2 admits it, and the leaf 5 is then available, `Init`, and holds an active authority. The invariant is lost: a premise of the library contract excludes this destination (`issue_fresh`). -/
theorem inside_breaks (m : Mach) : Administered (fresh [issuing 5 4]) m [.created 3 9, .issued 0 [4] 5] (fun σ => entryAt σ 0 = some ([5], [[4]]) ∧ σ.st.S.I 5 = .init ∧ ¬ FreshAt σ) ∧ Administered (fresh [issuing 7 4]) m [.created 3 9, .issued 0 [4] 7] (fun σ => entryAt σ 0 = some ([5], [[4]]) ∧ FreshAt σ) := ⟨administered 29 (by decide +kernel), administered 29 (by decide +kernel)⟩

/-! ## The premises of the library contract, together (TS-045 to TS-047) -/

section
open Ern.MemoryModel.Arena Ern.MemoryModel.Arena.Witness Ern.MemoryModel.Access.Examples

/-- The state of `Ern.MemoryModel.Arena.Witness` where the value 0 holds `internal`, the authority 3, over the storage 1; the caller has written the storage. -/
def old : LState := ⟨write3Eff w2.kern [1], []⟩
/-- The O12 of the storage, then the O17. -/
def ended₀ : LState := ⟨endUseEff old.kern 1, []⟩
def started : LState := newArenaEff ended₀ 1 3
/-- The issue of the leaf 1 to the place 2; a write of the client through the block; and the end of the holder, which gives the block back. -/
def given : LState := ⟨storeEff (splitEff started.kern 3 [[1]]) started.kern.A.length 2, started.arenas.set 0 (issueMeta started.kern wE [1])⟩
def used : LState := ⟨write3Eff given.kern [1], given.arenas⟩
def returned : LState := ⟨endUseEff used.kern 2, used.arenas⟩
/-- The O12 of the storage, then the O19; and the next issue. -/
def ended₁ : LState := ⟨endUseEff returned.kern 1, returned.arenas⟩
def again₁ : LState := ⟨releaseEff (deriveEff ended₁.kern 3 (footprint ended₁.kern.P 1) .modify) ended₁.kern.A.length, ended₁.arenas.set 0 (resetMeta ended₁.kern rE)⟩
def given₁ : LState := ⟨storeEff (splitEff again₁.kern 3 [[1]]) again₁.kern.A.length 2, again₁.arenas.set 0 (issueMeta again₁.kern rE' [1])⟩

/-- The caller's state is one that the kernel reaches (S1 §47, §57). -/
theorem old_reached : Reachable K0 st old.kern :=
  .step (.step (.step .init (.derive (show DeriveStep 1 [1] .modify w0.kern (.ok w1.kern) from .ok (by decide)))) (.store (show StoreStep 3 0 w1.kern (.ok w2.kern) from .ok (by decide)))) (.write (show Write3Step 3 [1] w2.kern (.ok old.kern) from .ok (by decide)))

theorem served_start : Serves K0 st 0 started := .start (s := old.kern) (L := ended₀) (others := []) old_reached (.ok (by decide)) rfl (.ok (by decide))

theorem served_issue : Serves K0 st 0 given := .issue (E := wE) (region := [1]) (dst := 2) served_start (by decide) (.ok (E := wE) (by decide) (by decide) (by decide) (.ok (by decide)) (.ok (by decide))) (by decide)

/-- **What the contract excludes of the client** (TS-045): from the start, a pin of the available leaf 1 and an O3 of `internal` are legal for the kernel, and the contract admits neither. -/
theorem client_refused : ((KernelOp.pin 1).Step K0 started.kern (.ok (pinEff started.kern 1)) ∧ ¬ Admits started.kern wE (.pin 1)) ∧ ((KernelOp.release 3).Step K0 started.kern (.ok (releaseEff started.kern 3)) ∧ ¬ Admits started.kern wE (.release 3)) ∧ started.arenas[0]? = some wE :=
  ⟨⟨.ok (by decide), fun h => h.pins 1 (by decide) (by decide)⟩, ⟨.ok (by decide), fun h => h.keeps 0 (by decide) rfl⟩, by decide⟩

/-- **A pin of an issued leaf is a step of the client** (TS-045: the exclusion is about the available positions). The O12 of the storage is then refused until its end (S1 §69.4; TS-048). -/
theorem issued_pin : Serves K0 st 0 ⟨pinEff given.kern 1, given.arenas⟩ ∧ (pinEff given.kern 1).pin 1 = true ∧ ¬ EndUsePre K0 (pinEff given.kern 1) 1 :=
  ⟨.client (E := rE) (op := .pin 1) served_issue (by decide) (.ok (by decide)) ⟨fun _ _ => id, fun _ _ => id, fun _ h => (nomatch (show _ ∈ ([] : List Nat) from h)), fun _ _ => id⟩, by decide, by decide⟩

/-- A write of the client through its block, then the end of the holder, which gives the block back. -/
theorem served_return : Serves K0 st 0 returned := by
  have h₂ : Serves K0 st 0 used := .client (E := rE) (op := .write 4 [1]) served_issue (by decide) (.ok (by decide)) ⟨fun _ h => (nomatch (show _ ∈ ([] : List Nat) from h)), fun _ _ => id, fun _ _ => id, fun _ _ => id⟩
  exact .client (E := rE) (op := .endUse 2) h₂ (by decide) (.ok (by decide)) ⟨fun _ _ => id, fun _ _ => id, fun _ _ => id, fun v hv => by
    obtain rfl : 0 = v := Option.some.inj ((show arenaValue used.kern rE = some 0 by decide).symm.trans hv)
    decide⟩

theorem served_reset : Serves K0 st 0 again₁ :=
  .reset (E := rE) (s₁ := ended₁.kern) served_return (by decide) (.ok (by decide)) (.ok (E := rE) (by decide) (.ok (by decide)) (.ok (by decide)) (by decide))

/-- **Every rule of the protocol, in one history** (TS-046, TS-047): the O12 of a storage that the caller had written, the O17, an issue, two operations of the client, the O12, the O19 and the next issue. The block had been written (`Init`), the invariant holds after the reset by the general theorem, and the place that the last issue emits is fresh. -/
theorem library_serves : (old.kern.I 1 = .init ∧ returned.kern.I 1 = .init) ∧ Serves K0 st 0 again₁ ∧ (∃ E, again₁.arenas[0]? = some E ∧ E.available = [1] ∧ Fresh again₁.kern E) ∧
    Serves K0 st 0 given₁ ∧ given₁.kern.I 1 ≠ .init ∧ ∀ (j : Nat) (y : Authority), given₁.kern.A[j]? = some y → y.active = true → y.holder ≠ .place 1 := by
  obtain ⟨E, hE, -, hin, hF⟩ := serves_fresh served_reset
  have he : again₁.arenas[0]? = some rE' := by decide
  rw [he] at hE; cases hE
  have hI : IssueD K0 0 [1] 2 again₁ (.ok given₁) := .ok (E := rE') (by decide) (by decide) (by decide) (.ok (by decide)) (.ok (by decide))
  obtain ⟨-, -, h₁, h₂⟩ := issue_fresh he hF hin hI (by decide)
  exact ⟨⟨by decide, by decide⟩, served_reset, ⟨rE', he, rfl, hF⟩, .issue served_reset he hI (by decide), h₁ 1 (by decide), h₂ 1 ⟨by decide, by decide⟩⟩

/-- **The same history without the O12 before the O19** is that of `Ern.MemoryModel.Arena.Witness`: the O19 is legal, and the invariant fails after it. -/
theorem library_breaks : ResetD 0 r6 (.ok r7) ∧ ¬ Fresh r7.kern (resetMeta r6.kern rE) := by
  have h : ResetD 0 r6 (.ok r7) := .ok (E := rE) (by decide) (.ok (by decide)) (.ok (by decide)) (by decide)
  exact ⟨h, reset_keeps_content (L := r6) (by decide) h (l := 1) (by decide) (by decide)⟩

/-- The kernel of these witnesses declares no separation. -/
theorem K0_separated : DDSound K0 := fun _ _ h => h.elim

/-- **The library keeps its access at each boundary of this history** (TS-045): by the general theorem, `internal` is active on the whole storage, its holder is outside it, and no available leaf is pinned. -/
theorem library_bound : ∃ E, again₁.arenas[0]? = some E ∧ Fresh again₁.kern E ∧ Ern.TypeSystem.Access again₁.kern E ∧ ∀ l ∈ E.available, again₁.kern.pin l = false := (serves_bound K0_separated (by decide) served_reset).2

/-- The conditions of the O19 hold in the result of this O12, by `reset_ready`: `internal` is still active by the contract, and the frame still modifies the arena value. -/
theorem library_ready : ResetPre ended₁.kern rE := reset_ready K0_separated (by decide) served_return (by decide) (by decide) (by decide) (.ok (by decide)) (by decide)

end

end Ern.Corpus.TypeSystem.Arenas
