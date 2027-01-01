import Ern.ControlFlow.Identity
import Ern.Corpus.ControlFlowBase

/-!
# Control flow corpus: contents, observed leaves and storage identities (test module)

Witnesses of B3.9.1 and B3.9.2 (`specs/ERN_Control_Flow_Specification_v0.1.md`) on executions from the initial
configuration of programs without extension head, under contracts where the leaves `at4` are Atomic:

* the regime of the leaves of an O4 or an O8: `HXfer` is a condition of the represented transfer, not of the
  kernel one (`regime_lost`), and the coverage of the observed leaves is a separate obligation
  (`observed_transfer`, `observed_install`);
* a value with several leaves that moves with its contents and its stored authority (`pair_moves`), and the
  content that remains after an O3 (`content_after_release`);
* two storage identities that one O13 ends, each once (`both_end_once`), and two content occurrences on one
  identity (`two_occurrences`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Contents

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

section
variable (at4 : List Nat)

/-- An operation with neither failure nor alternative. -/
abbrev act (h : Head (wΘ at4) Empty) (x : Option Nat := none) : Plan (wΘ at4) Empty := .op h x .skip .skip

/-- A sequence of plans. -/
abbrev line : List (Plan (wΘ at4) Empty) → Plan (wΘ at4) Empty
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (line ps)

/-- A program without static, extension or boot derivation: its entry has the locals `ls`, and the name `n`
designates the place `q` through its root authority `a` for each `(n, a, q)` of `ds`. -/
def bare (ls : LocalShape) (ds : List (Nat × Nat × Nat)) (p : Plan (wΘ at4) Empty) : Program (wΘ at4) Empty where
  statics := []
  initV := fun _ => none
  locals := ls
  entryEnv := fun n => (ds.find? (·.1 = n)).map fun d => .desig d.2.1 d.2.2
  entry := p

/-- Premises: the contracts of B1.6 hold for `bare`. -/
theorem bare_init (ls : LocalShape) (ds : List (Nat × Nat × Nat)) (p : Plan (wΘ at4) Empty) :
    InitContract (bare at4 ls ds p) where
  disjoint := wΘ_dd _
  statics := by show StaticsOK []; decide
  sources l := ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt_zero _)⟩
  valid l v h := by cases h
  observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
  holders a q h := absurd h (init_no_holder _ a q)

end

section
variable {at4 : List Nat} (P : Program (wΘ at4) Empty)

/-- The schedule of the program alone, with the observation of the entry O6 and then `os`. -/
def plays (os : List Obs) : List (Nat × Obs) := solo P 0 200 P.init (.none :: os)

/-- The history of this schedule. -/
abbrev past (os : List Obs) : List (Config (Ctl (wΘ at4) Empty) × Act (wΘ at4) Empty) :=
  trace P P.init (plays P os)

/-- The configuration at the first request that is not performed with the observations `os`. -/
abbrev halt (os : List Obs) : Config (Ctl (wΘ at4) Empty) := after P P.init (plays P os)

/-- The records of the history. -/
abbrev recs (os : List Obs) : List (Rec (wΘ at4) Empty) := records (past P os) (halt P os).st

/-- Both machines take this schedule. -/
def Plays (os : List Obs) : Prop := ∀ m ∈ [Mach.typed, .raw], Runs P m P.init (plays P os)

instance (os : List Obs) : Decidable (Plays P os) := by unfold Plays; infer_instance

theorem Plays.run {os : List Obs} (h : Plays P os) (m : Mach) :
    Run (Step P (Ext.empty _) m) (.running P.init) (past P os) (.running (halt P os)) :=
  runs_run (h m (by cases m <;> decide))

/-- The pending request of context 0 is `d`. -/
def Asks (σ : Config (Ctl (wΘ at4) Empty)) (d : Demand (wΘ at4)) : Prop :=
  (σ.Q 0).bind (request P) = some (.core d)

end

abbrev obs (at4 : List Nat) (d x : Nat) : Plan (wΘ at4) Empty := act at4 (.derive (.var d) .observe) (some x)
abbrev put (at4 : List Nat) (d : Nat) (vs : List Nat) : Plan (wΘ at4) Empty :=
  act at4 (.write (.var d) (.lit (.data vs)))
abbrev look (at4 : List Nat) (d : Nat) : Plan (wΘ at4) Empty := act at4 (.readV (.var d))
abbrev keep (at4 : List Nat) (x d : Nat) : Plan (wΘ at4) Empty := act at4 (.install (.var x) (.var d))
abbrev mv (at4 : List Nat) (s d : Nat) : Plan (wΘ at4) Empty := act at4 (.transfer (.var s) (.var d))
abbrev rel (at4 : List Nat) (x : Nat) : Plan (wΘ at4) Empty := act at4 (.release (.var x))
abbrev endAt (at4 : List Nat) (d : Nat) : Plan (wΘ at4) Empty := act at4 (.endV (.var d))

/-! ## The regime of the leaves (B3.9.1) -/

/-- Three one-leaf locals: an observation of the leaf 0 is stored in the leaf 1, which moves to the leaf 2. -/
def carry (at4 : List Nat) : Program (wΘ at4) Empty :=
  bare at4 [(none, 0), (none, 0), (none, 0)] [(0, 0, 0), (1, 1, 1), (2, 2, 2)]
    (line at4 [put at4 0 [7], obs at4 0 20, keep at4 20 1, mv at4 1 2])

/-- With an Atomic holder and an ordinary destination, every clause of the kernel O4 holds, and its outcome is
`ok`; `HXfer` fails, so the represented request is rejected. The state that the kernel gives has a stored
authority in an ordinary `Init` leaf without content: `StoredInv` would be lost. -/
theorem regime_lost :
    let P := carry [1]
    let st := (halt P [.none, .none, .none]).st
    let d : Demand (wΘ [1]) := .transfer 1 1 2 2
    Plays P [.none, .none, .none] ∧ Asks P (halt P [.none, .none, .none]) d ∧
    (KPre 0 d st ∧ opStepC (wΘ [1]).ks.toK (.transfer 1 2) 0 st.S (.ok (transferEffC st.S 0 1 2))) ∧
    ¬ HXfer (wΘ [1]) st.S.P 1 2 ∧ (wΘ [1]).ty 1 = (wΘ [1]).ty 2 ∧
    Pending P (Ext.empty _) (halt P [.none, .none, .none]) 0 .reject ∧
    HeldBy (effect 0 d .none st).S 3 2 ∧ ContentLeaf (wΘ [1]) (effect 0 d .none st).S 2 ∧
      (effect 0 d .none st).V 2 = none ∧ ¬ StoredInv (wΘ [1]) (effect 0 d .none st) := by
  intro P st d
  have hk : TransferPreC (wΘ [1]).ks.toK st.S 0 1 2 := by decide
  have hn : ¬ HXfer (wΘ [1]) st.S.P 1 2 := by decide
  have hc : ContentLeaf (wΘ [1]) (effect 0 d .none st).S 2 := by decide
  have hv : (effect 0 d .none st).V 2 = none := by decide
  exact ⟨by decide, rfl, ⟨hk, .ok hk⟩, hn, rfl, ⟨_, .core d, rfl, rfl, fun h => hn h.2.2.1⟩, by decide, hc, hv,
    fun h => (h.vInvO 2).2 hc hv⟩

/-- The twin changes the regime of the holder only: same program, shapes and types. The O4 is performed, and the
destination has the passive representation of the authority that it holds. -/
theorem regime_kept :
    let P := carry []
    let st := (halt P (List.replicate 4 .none)).st
    Plays P (List.replicate 4 .none) ∧ HXfer (wΘ []) st.S.P 1 2 ∧ HeldBy st.S 3 2 ∧ st.V 2 = some 53 ∧
      st.V 1 = none ∧ StoredInv (wΘ []) st := by
  intro P st
  have h : Plays P (List.replicate 4 .none) := by decide
  exact ⟨h, by decide, by decide, by decide, by decide,
    ((contentInv_run (wΘ_dd _) Ext.empty_keepsContent (h.run P .typed)
      (init_contentInv (bare_init _ _ _ _)).1).2 _ (.inl rfl)).stored⟩

/-- An O4 between two Atomic leaves of the same type. -/
def shift (at4 : List Nat) : Program (wΘ at4) Empty :=
  bare at4 [(none, 0), (none, 0), (none, 0)] [(0, 0, 0), (1, 1, 1), (2, 2, 2)]
    (line at4 [put at4 1 [7], mv at4 1 2])

/-- The point of the pending request of context 0: its environment and state alone. -/
abbrev at₀ {at4 : List Nat} (σ : Config (Ctl (wΘ at4) Empty)) (env : Env) (st : Shared) : Prop :=
  ∃ q, σ.Q 0 = some q ∧ env = q.env ∧ st = σ.st

/-- `HXfer` holds and the machine performs the O4: it is legal, and it conveys the value 7 of the source (B8.3). The destination becomes `Init`, but no write
observation gives it a content and `V` has no entry for it, so `NoUncoveredAt` fails at this point. This is no
rejection. The twin on ordinary leaves satisfies it, and `V` follows the content. -/
theorem observed_transfer :
    (let P := shift [1, 2]
     let st := (halt P [.none]).st
     let st' := (halt P [.none, .content [7]]).st
     Plays P [.none, .content [7]] ∧ HXfer (wΘ [1, 2]) st.S.P 1 2 ∧ st.S.I 2 = .uninit ∧ st'.S.I 2 = .init ∧
      st'.V 2 = none ∧
      ∀ m, ¬ NoUncoveredAt m 0 (at₀ (halt P [.none])) (.transfer (.var 1) (.var 2) : Head (wΘ [1, 2]) Empty)) ∧
    (let P := shift []
     Plays P [.none, .none] ∧ (halt P [.none, .none]).st.V 2 = some 7 ∧
      ∀ m, NoUncoveredAt m 0 (at₀ (halt P [.none])) (.transfer (.var 1) (.var 2) : Head (wΘ []) Empty)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, by decide, fun m h => ?_⟩, by decide, by decide,
    fun m env st ⟨q, hq, he, hs⟩ r hr o w st' _ _ => ?_⟩
  · have hl : Legal 0 (.transfer 1 1 2 2 : Demand (wΘ [1, 2])) (halt (shift [1, 2]) [.none]).st :=
      legal_of_check rfl (by decide)
    have hsh : Shape (halt (shift [1, 2]) [.none]).st.S (.transfer 1 1 2 2 : Demand (wΘ [1, 2])) (.content [7]) := by unfold Shape; decide
    have hs : Succ 0 (.transfer 1 1 2 2 : Demand (wΘ [1, 2])) (halt (shift [1, 2]) [.none]).st (.content [7])
        (.normal, none) (effect 0 (.transfer 1 1 2 2 : Demand (wΘ [1, 2])) (.content [7]) (halt (shift [1, 2]) [.none]).st) :=
      ⟨hsh, hl.2, ((kout_agrees (r := (.transfer 1 1 2 2 : Demand (wΘ [1, 2]))) (o := .content [7]) hsh trivial).1
        hl.1 id _).2 rfl, rfl, rfl, rfl⟩
    exact absurd (h _ _ ⟨_, rfl, rfl, rfl⟩ _ rfl _ _ _ ⟨hsh, trivial⟩ hs) (by decide)
  · subst hs; cases hq; subst he; cases hr; decide

/-- The O8 of an observation of the leaf 0 in the leaf 1. -/
def stow (at4 : List Nat) : Program (wΘ at4) Empty :=
  bare at4 [(none, 0), (none, 0)] [(0, 0, 0), (1, 1, 1)] (line at4 [put at4 0 [7], obs at4 0 20, keep at4 20 1])

/-- An O8 in an Atomic leaf is legal and performed, and the authority is stored there; `V` has no entry for the
leaf, and `NoUncoveredAt` fails at this point. In an ordinary leaf the same O8 satisfies it and establishes the
passive representation. -/
theorem observed_install :
    (let P := stow [1]
     let st := (halt P [.none, .none, .none]).st
     Plays P [.none, .none, .none] ∧ HeldBy st.S 2 1 ∧ st.S.I 1 = .init ∧ st.V 1 = none ∧
      ∀ m, ¬ NoUncoveredAt m 0 (at₀ (halt P [.none, .none]))
        (.install (.var 20) (.var 1) : Head (wΘ [1]) Empty)) ∧
    (let P := stow []
     let st := (halt P [.none, .none, .none]).st
     Plays P [.none, .none, .none] ∧ HeldBy st.S 2 1 ∧ st.V 1 = some 52 ∧
      ∀ m, NoUncoveredAt m 0 (at₀ (halt P [.none, .none]))
        (.install (.var 20) (.var 1) : Head (wΘ []) Empty)) := by
  refine ⟨⟨by decide, by decide, by decide, by decide, fun m h => ?_⟩, by decide, by decide, by decide,
    fun m env st ⟨q, hq, he, hs⟩ r hr o w st' _ _ => ?_⟩
  · have hl : Legal 0 (.install 2 1 1 : Demand (wΘ [1])) (halt (stow [1]) [.none, .none]).st :=
      legal_of_check rfl (by decide)
    have hs : Succ 0 (.install 2 1 1 : Demand (wΘ [1])) (halt (stow [1]) [.none, .none]).st .none
        (.normal, none) (effect 0 (.install 2 1 1 : Demand (wΘ [1])) .none (halt (stow [1]) [.none, .none]).st) :=
      ⟨rfl, hl.2, ((kout_agrees (r := (.install 2 1 1 : Demand (wΘ [1]))) (o := .none) rfl trivial).1
        hl.1 id _).2 rfl, rfl, rfl, rfl⟩
    exact absurd (h _ _ ⟨_, rfl, rfl, rfl⟩ _ rfl _ _ _ ⟨rfl, trivial⟩ hs) (by decide)
  · subst hs; cases hq; subst he; cases hr; decide

/-! ## Contents that move and that remain (B1.1.5, B3.9.1) -/

/-- The leaf 0, and two values of two leaves each, the places 1 and 4. -/
abbrev pairs : LocalShape := [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (none, 0), (some 4, 0), (some 4, 0)]

/-- The value of the place 1 has a scalar in its first leaf and a stored observation of the leaf 0 in the second
one; it moves to the place 4, whose leaves are read; then the authority ends and its leaf is read again. -/
def pair : Program (wΘ []) Empty :=
  bare [] pairs [(0, 0, 0), (1, 1, 1), (2, 1, 2), (3, 1, 3), (4, 2, 4), (5, 2, 5), (6, 2, 6)]
    (line [] [put [] 0 [9], put [] 2 [7], obs [] 0 20, keep [] 20 3, mv [] 1 4, look [] 4, look [] 20,
      rel [] 20, look [] 6, look [] 20])

/-- The observations of `pair` up to its last read. -/
abbrev pairObs : List Obs :=
  [.none, .none, .none, .none, .none, .content [7, 53], .content [9], .none, .content [53]]

/-- The O4 of a value with several leaves, one of which stores an authority (B3.9.1). At the arrival the read gives
the contents established in the source: the scalar and the passive representation. The authority is stored in
the corresponding leaf and still exercised; the source leaves have no content and no holder. -/
theorem pair_moves :
    Plays pair pairObs ∧
    (let st := (halt pair (pairObs.take 4)).st
     let st' := (halt pair (pairObs.take 5)).st
     (st.V 2 = some 7 ∧ st.V 3 = some 53 ∧ HeldBy st.S 3 3 ∧ st.S.D 3 = [3]) ∧
     (st'.V 5 = some 7 ∧ st'.V 6 = some 53 ∧ HeldBy st'.S 3 6 ∧ st'.S.D 6 = [3]) ∧
     (∀ l ∈ [2, 3], st'.V l = none ∧ st'.S.I l = .moved ∧ st'.S.D l = [] ∧ st'.S.flat.Usable l)) := by
  decide

/-- After the O3 of the stored authority its leaf keeps its content, which a read of the leaf still observes; the
exercise of the authority itself is then a rejection, whose first failing clause is its activity (S1 §66.2;
B3.9.1). The same exercise before the O3 is performed. -/
theorem content_after_release :
    Plays pair pairObs ∧ Asks pair (halt pair pairObs) (.readV 3 0) ∧
    (let st := (halt pair pairObs).st
     st.V 6 = some 53 ∧ st.S.I 6 = .init ∧ ¬ HeldBy st.S 3 6 ∧
      (∀ l ∈ region st.S 0, LeafOfUsable (st.S.view 0) l) ∧ ¬ (st.S.view 0).Active 3) ∧
    Pending pair (Ext.empty _) (halt pair pairObs) 0 .reject := by
  have hn : ¬ ((halt pair pairObs).st.S.view 0).ExercisableAt 3 .observe := by decide
  exact ⟨by decide, rfl, by decide, ⟨_, .core (.readV 3 0), rfl, rfl, fun h => hn h.1.exercisable⟩⟩

/-! ## Identities and occurrences (B3.9.2) -/

/-- Two units of one scope, of roots 3 and 4, owned by the places 1 and 2. The value of the place 1 moves to the
second unit, which then owns the first one. -/
def crossed : Program (wΘ []) Empty :=
  bare [] [(none, 0), (none, 0), (none, 0)] [(0, 0, 0), (1, 1, 1), (2, 2, 2)] <|
    line [] [put [] 0 [1], .scope { id := 0, unit := some ⟨.var 0, .var 1, [(none, 0)], [(5, 0)]⟩, names := [5] } <|
      line [] [put [] 5 [8], put [] 1 [6],
        .scope { id := 1, unit := some ⟨.var 0, .var 2, [(none, 0)], [(6, 0)]⟩, names := [6] } (mv [] 1 6)]]

/-- The observations of `crossed` up to its second O13. -/
abbrev crossObs : List Obs := List.replicate 7 .none

/-- One O13 ends the freed unit and the storage that its leaf owns, both alive just before it and never again. The
O13 of the first unit, requested next, designates a dead place: it is rejected, and it ends nothing. The step
ends the validity of both contents, and no later record touches them. -/
theorem both_end_once :
    Plays crossed crossObs ∧ Asks crossed (halt crossed crossObs) (.free 3 3) ∧
    Pending crossed (Ext.empty _) (halt crossed crossObs) 0 .reject ∧
    ¬ (halt crossed crossObs).st.S.flat.Usable 3 ∧
    (∀ q ∈ [3, 4], ((recs crossed crossObs).filter fun r =>
      r.pre.S.flat.Usable q ∧ ¬ r.post.S.flat.Usable q).length = 1) ∧
    (∃ r ∈ recs crossed crossObs, r.demand = some (.free 4 4, .none) ∧ OwnedIn r.pre.S.P 4 3 ∧
      EndsValidityV (wΘ []) r 3 ∧ EndsValidityV (wΘ []) r 4) ∧
    ValidityOnce (wΘ []) (recs crossed crossObs) := by
  have hp : Plays crossed crossObs := by decide
  have hu : ¬ HasRight ((halt crossed crossObs).st.S.view 0) .modify 3 := by decide
  refine ⟨hp, rfl, ⟨_, .core (.free 3 3), rfl, rfl, fun h => hu h.1.right⟩, by decide, by decide, ?_,
    run_validityOnce (bare_init _ _ _ _) (hp.run crossed .typed)⟩
  refine ⟨(recs crossed crossObs)[16]'(by decide),
    List.getElem_mem _, rfl, ?_⟩
  unfold EndsValidityV
  decide

/-- The place 1 is written, ended by an O12 and written again. -/
def again : Program (wΘ []) Empty :=
  bare [] [(none, 0), (none, 0)] [(0, 0, 0), (1, 1, 1)] (line [] [put [] 1 [7], endAt [] 1, put [] 1 [8]])

/-- One identity with two occurrences of a content (B3.9.2): the token of the first write, none after the O12,
then the token of the second write, which differs. The place is alive in every record, and no step ends its
validity, although the O12 invalidates the content (`InvalidatesV`). -/
theorem two_occurrences :
    Plays again [.none, .none, .none] ∧
    (let occ := fun n => occAt (wΘ []) again.initShared (recs again (List.replicate n .none)) 1
     occ 1 = some (some 2, 1) ∧ occ 2 = none ∧ occ 3 = some (some 7, 1)) ∧
    (halt again [.none]).st.V 1 = some 7 ∧ (halt again [.none, .none, .none]).st.V 1 = some 8 ∧
    (∀ r ∈ (recs again [.none, .none, .none]).drop 1, r.pre.S.flat.Usable 1 ∧ r.post.S.flat.Usable 1) ∧
    (∀ r ∈ recs again [.none, .none, .none], ¬ EndsValidityV (wΘ []) r 1) ∧
    ∃ r ∈ recs again [.none, .none, .none], InvalidatesV (wΘ []) r 1 := by
  unfold EndsValidityV InvalidatesV
  decide

end Ern.Corpus.ControlFlow.Contents
