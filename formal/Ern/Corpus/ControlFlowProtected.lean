import Ern.Corpus.ControlFlowSites
import Ern.ControlFlow.Protection

/-!
# Control flow corpus: reservations and protection (test module)

The witnesses of B4.4.4 and B4.5.4 on the machine, with the programs of `ControlFlowSites`:

* `reservation_ends`: the O7 of the frame that holds a reservation ends it, and the leaf is modified afterwards (B4-T25);
* `reservation_leaves`: a nested call leaves another observer in a place of the caller; the end of the outer reservation is legal, and the
  fresh `Modify` that comes after it is refused;
* `shared_write`: an O11 changes the content of a leaf of the `Confined` discipline under an active reservation, so the exception of
  `reservation_keeps` is necessary;
* `holders_apart`: the premise of `site_enters` on the origins that places hold, true and false on the two sites below;
* `original`, `without`, `corrected` (CF-T47): with the authority `t`, the origin `o` is exercisable by the callee through `q'`, and the O6 is
  refused by S1 §72.3; without `t`, the O6 of the same site is legal; in the corrected case the callee holds `q` on the two leaves of the holder
  and `q'` covers one of them, the O6 is legal, `o` is not exercisable before the end of `q'`, and it is after it, for the
  disjoint leaf and not for the one that `p` covers.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Calls

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The pending request of context 0. -/
def asked (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Option (Demand Θc) := match (σ.Q 0).bind (request P) with
  | some (.core d) => some d
  | _ => none

/-- The authority `a` is active. -/
abbrev Alive (σ : Config (Ctl Θc Empty)) (a : Nat) : Prop := OptP (σ.st.S.A[a]?) (fun y => y.active = true) False

/-! ## The end of a reservation (B4.4.4, B4-T25) -/

/-- Reserves the place that it is given to modify, and returns: its O7 ends the reservation. -/
def hold : FuncC where
  name := 6
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := op1 (.derive (.var 10) .observe) (some 20)

def holdSite : SiteC where
  fn := 6
  args := [{ param := 0, opd := .var 0, held := 50, taken := 51 }]

def holding : Program Θc Empty := calling 1 [hold] <| seqs
  [op1 (.write (.var 0) (num 3)), holdSite.plan hold.sig, op1 (.write (.var 0) (num 4))]

/-- B4-T25, B4.4.4: the reservation 4 is active when the callee returns, on the leaf 0 which holds 3; the O7 of its frame ends it, without an
O3; then the leaf is written. The statement on reservations says nothing beyond this O7. -/
theorem reservation_ends (m : Mach) :
    Shown holding m 28 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 1, .write 3 1 [0], .derive 2 0 .observe]
      (fun σ => Alive σ 4 ∧ σ.st.V 0 = some 3) ∧
    Shown holding m 32 [.enter [] 1, .write 0 0 [3], .derive 0 0 .observe, .release 1, .derive 0 0 .modify, .enter [2] 1, .write 3 1 [0], .derive 2 0 .observe,
        .exit, .write 0 0 [4]]
      fun σ => ¬ Alive σ 4 ∧ σ.st.V 0 = some 4 := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-! ## An observer left by a nested call (B4.4.4) -/

/-- Stores in the place that it is given to modify the authority through which it observes. -/
def keep : FuncC where
  name := 7
  sig := { params := [⟨.observe, leaf1⟩, ⟨.modify, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.install (.var 10) (.var 11))

/-- Writes in the place that it is given to modify. -/
def bump : FuncC where
  name := 8
  sig := { params := [⟨.modify, leaf1⟩, ⟨.copy, leaf1⟩] }
  schema := { params := [10, 11] }
  body := op1 (.write (.var 10) (num 9))

def keepSite : SiteC where
  site := 1
  fn := 7
  args := [{ param := 0, opd := .var 0, held := 50, taken := 51 }, { param := 1, opd := .var 1, held := 52, taken := 53 }]

/-- `bump(mut p0, { keep(p0, mut p1); 1 })`. -/
def bumpSite : SiteC where
  fn := 8
  args := [{ param := 0, opd := .var 0, held := 60, taken := 61 }, { param := 1, eval := keepSite.plan keep.sig, opd := num 1, held := 62, taken := 63 }]

def leaving : Program Θc Empty := calling 2 [keep, bump] <| seqs [op1 (.write (.var 0) (num 3)), bumpSite.plan bump.sig]

/-- The pending request is an O1 that satisfies S1 §60.1 and §60.2 but for the mode, which exceeds the effective right of its source: the first
condition that fails is the second part of §60.2. -/
def ModeRefused (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Prop := match asked P σ with
  | some (.derive a p m) => let s := σ.st.S.view 0
      s.Active a ∧ s.ExercisableAt a m ∧ (∀ x ∈ s.ancs a, s.Active x) ∧ (∀ l ∈ region σ.st.S p, l < s.P.length ∧ isLeaf s.P l) ∧
        (∀ l ∈ region σ.st.S p, l ∈ s.afp a) ∧ ¬ ∀ l ∈ region σ.st.S p, Access.Allows (effective s a l) m
  | _ => False

instance (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) : Decidable (ModeRefused P σ) := by unfold ModeRefused; split <;> infer_instance

/-- B4.4.4: the nested call stores in the place 1 the authority 3, through which it observes the leaf 0. The O3 of the outer reservation 2 is legal,
and the fresh `Modify` on the leaf 0 is refused: ending a reservation does not ensure the acquisition that follows it. -/
theorem reservation_leaves (m : Mach) :
    Shown leaving m 49 [.enter [] 2, .write 0 0 [3], .derive 0 0 .observe, .derive 0 0 .observe, .derive 1 1 .observe, .release 4, .derive 1 1 .modify,
        .enter [3, 5] 1, .write 6 2 [0], .other, .exit, .release 2]
      fun σ => ¬ Alive σ 2 ∧ Alive σ 3 ∧ HeldBy σ.st.S 3 1 ∧ ModeRefused leaving σ := by
  cases m <;> exact shown (by decide +kernel)

/-! ## A shared write under a reservation (B4.4.4) -/

/-- The contracts of the witnesses with one leaf of the `Confined` discipline (S2 C35). -/
abbrev Θs : Contracts := { wΘ [] with
  ks := { wK [] with SharedMutable := fun l => l = 0, SharedDiscipline := fun l => if l = 0 then some .confined else none } }

/-- One static leaf, and the reservation 1 on it, held by the base frame. -/
def reservedState : Shared :=
  ⟨(SC.ofS3 (S3.init [((none, none, 0), true)])).set (deriveEff ((SC.ofS3 (S3.init [((none, none, 0), true)])).view 0) 0 [0] .observe),
    fun l => if l = 0 then some 3 else none, ⟨[], []⟩⟩

theorem reservedState_inv : KInvCA reservedState.S := by
  have hdd : DDSound Θs.ks.toK := fun _ _ h => h.elim
  have h0 : KInvCA (SC.ofS3 (S3.init [((none, none, 0), true)])) := (init_inv hdd (by decide) Θs.L).1
  exact opStepC_preservesC hdd h0 (op := .derive 0 [0] .observe) (c := 0) (by nofun) ⟨.ok _, .ok (by decide), rfl⟩

/-- B4.4.4, S2 C35: an O11 needs `Observe` only, and a leaf of the `Confined` discipline is ordinary: its content is in `V`. Through the reservation
itself, a store changes this content from 3 to 7 while the reservation stays active. So the content of an ordinary leaf is kept under the
same exception as its initialization, and without exception where the leaf has no shared discipline (`reservation_content`). -/
theorem shared_write : ∃ st' o w, Succ (Θ := Θs) 0 (.store 1 0 none [7]) reservedState o w st' ∧ KInvCA reservedState.S ∧
    Reserves reservedState.S 1 0 ∧ Reserves st'.S 1 0 ∧ Ordinary Θs 0 ∧ SharedWrite reservedState.S (.store 1 0 none [7] : Demand Θs) o 0 ∧
    reservedState.V 0 = some 3 ∧ st'.V 0 = some 7 := by
  have hr : region reservedState.S 0 = [0] := by decide
  have hpre : KPre 0 (.store 1 0 none [7] : Demand Θs) reservedState := ⟨by decide, by decide, nofun⟩
  have hl : Legal 0 (.store 1 0 none [7] : Demand Θs) reservedState := by
    refine ⟨hpre, encap_of_no_entry rfl hpre, by decide, fun l hl h => ?_, by decide, fun l hl v hv => ?_, fun l hl _ a ha hh => ?_⟩
    · rw [hr, List.mem_singleton] at hl; subst hl; exact absurd h (by decide)
    · rw [hr, List.mem_singleton] at hl; subst hl
      rw [hr] at hv; cases hv; show 7 < 100; decide
    · exfalso
      rw [hr, List.mem_singleton] at hl; subst hl
      have : ∀ a ∈ List.range reservedState.S.A.length, ¬ HeldBy reservedState.S a 0 := by decide
      exact this a ha hh
  refine ⟨effect 0 (.store 1 0 none [7]) .none reservedState, .none, _, ⟨rfl, hl.2, ((kout_agrees (r := .store 1 0 none [7]) (o := .none) rfl trivial).1 hl.1 id _).2 rfl, rfl, rfl, rfl⟩,
    reservedState_inv, ?_, ?_, by decide, ?_, rfl, ?_⟩
  · exact ⟨_, rfl, rfl, rfl, by decide⟩
  · exact ⟨_, rfl, rfl, rfl, by decide⟩
  · show 0 ∈ region reservedState.S 0; decide
  · decide

/-! ## The two configurations of CF-T47 (B4.5.4, S1 §43, §72.3) -/

/-- Two parameters to modify, or one, and an empty body. -/
def give2 : FuncC where
  name := 9
  sig := { params := [⟨.modify, leaf1⟩, ⟨.modify, leaf1⟩] }
  schema := { params := [10, 11] }
  body := .skip

def give1 : FuncC where
  name := 10
  sig := { params := [⟨.modify, leaf1⟩] }
  schema := { params := [10] }
  body := .skip

/-- `give2(mut o, mut p2)`, where `o` is a designation of the leaf 0 through the authority named `20`, which the place 1 holds. -/
def withSite : SiteC where
  fn := 9
  args := [{ param := 0, opd := .var 20, held := 60, taken := 61 }, { param := 1, opd := .var 2, held := 62, taken := 63 }]

def withoutSite : SiteC where
  fn := 10
  args := [{ param := 0, opd := .var 20, held := 60, taken := 61 }]

/-- The place 1 holds `o`, the authority 3 on the leaf 0; the place 2 holds `q'`, the authority 4 on the place 1. -/
def before47 : List PlanC :=
  [op1 (.write (.var 0) (num 3)), op1 (.derive (.var 0) .modify) (some 20), op1 (.install (.var 20) (.var 1)),
   op1 (.derive (.var 1) .modify) (some 21), op1 (.install (.var 21) (.var 2))]

def original : Program Θc Empty := calling 3 [give2, give1] <| seqs (before47 ++ [withSite.plan give2.sig])
def without : Program Θc Empty := calling 3 [give2, give1] <| seqs (before47 ++ [withoutSite.plan give1.sig])

/-- The pending request is the O6 of a call that satisfies S1 §72.1 and §72.2, and that §72.3 refuses for the parameter `p`. -/
def OriginRefused (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) (p : Nat) : Prop := match asked P σ with
  | some (.enter ps s) => let S := σ.st.S
      S.stk 0 ≠ [] ∧ (∀ a ∈ ps, OptP ((S.view 0).A[a]?) (fun y => y.active = true ∧ y.holder = .frame (S.view 0).top ∧ y.origin ≠ none) False) ∧
        ShapeOK S.P.length (s.at S.P.length).toShape ∧ p ∈ ps ∧ ¬ ParamOriginHidden ((enterEffC S 0 ps (s.at S.P.length)).view 0) p
  | _ => False

instance (P : Program Θc Empty) (σ : Config (Ctl Θc Empty)) (p : Nat) : Decidable (OriginRefused P σ p) := by
  unfold OriginRefused; split <;> infer_instance

/-- CF-T47, the original configuration (B4.5.4): the site yields `p`, the authority 7, derived from `o`, and `t`, the authority 8 on the place that holds
`q'`. The callee would exercise `q'` through `t`, and `o` through `q'`, which suffices on the whole holder of `o`: the O6 of the complete set is
refused by S1 §72.3. -/
theorem original_refused (m : Mach) :
    Shown original m 40 [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 1 1 .modify, .other, .derive 3 0 .observe,
        .derive 2 2 .observe, .release 5, .release 6, .derive 3 0 .modify, .derive 2 2 .modify]
      fun σ => (asked original σ).map markOf = some (.enter [7, 8] 1) ∧ OriginRefused original σ 7 ∧
        ((enterEffC σ.st.S 0 [7, 8] []).view 0).ExercisableAt 3 .modify ∧ ¬ ((enterEffC σ.st.S 0 [7] []).view 0).ExercisableAt 3 .observe := by
  cases m <;> exact shown (by decide +kernel)

/-- CF-T47, the comparison (B4-T02): the same call without `t` enters, and returns. The verdict is that of the whole yielded set, and not of its
parameters one by one. -/
theorem without_enters (m : Mach) :
    Shown without m 40 [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 1 1 .modify, .other, .derive 3 0 .observe,
        .release 5, .derive 3 0 .modify, .enter [6] 1, .write 7 3 [0], .exit]
      fun σ => place0 σ = some (.entry, [1, 0], 0) := by
  cases m <;> exact shown (by decide +kernel)

instance (S : SC) (c : Nat) (ps : List Nat) : Decidable (HoldersApart S c ps) := by
  unfold HoldersApart
  have : ∀ z : Authority, Decidable (match z.holder with
      | .frame _ => True
      | .place q => ∀ b ∈ List.range S.A.length, (entered S c ps []).ExercisableAt b .observe → ¬ ∀ l ∈ region S q, Access.Allows (effective S.flat b l) .observe) := fun z => by
    split <;> infer_instance
  infer_instance

/-- The premise `HoldersApart` of `site_enters` (B4.5.1, B4.5.4), on the two sites of CF-T47 before their O6: the origin 3 of the yielded `Modify` is held by the place 1 in both. It holds for the site
without `t`, whose O6 is legal, and not for the original one. -/
theorem holders_apart (m : Mach) :
    Shown without m 29 [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 1 1 .modify, .other, .derive 3 0 .observe, .release 5, .derive 3 0 .modify]
      (fun σ => (asked without σ).map markOf = some (.enter [6] 1) ∧ HeldBy σ.st.S 3 1 ∧ HoldersApart σ.st.S 0 [6]) ∧
    Shown original m 40 [.enter [] 3, .write 0 0 [3], .derive 0 0 .modify, .other, .derive 1 1 .modify, .other, .derive 3 0 .observe,
        .derive 2 2 .observe, .release 5, .release 6, .derive 3 0 .modify, .derive 2 2 .modify]
      fun σ => HeldBy σ.st.S 3 1 ∧ ¬ HoldersApart σ.st.S 0 [7, 8] := by
  constructor <;> cases m <;> exact shown (by decide +kernel)

/-- Three parameters to modify, the first one on an aggregate of two leaves. -/
def give3 : FuncC where
  name := 11
  sig := { params := [⟨.modify, [(none, 0), (some 0, 0), (some 0, 0)]⟩, ⟨.modify, leaf1⟩, ⟨.modify, leaf1⟩] }
  schema := { params := [10, 11, 12] }
  body := .skip

/-- The place 1 is an aggregate of the leaves 2 and 3, and it owns a unit of two leaves, 6 and 7, whose root authority is `o`. The call yields `q`
on the two leaves of the holder, `t` on the place 4, which holds `q'`, derived from `q` on the leaf 2 only, and `p`, derived from `o` on the leaf 6. -/
def corrected : Program Θc Empty where
  statics := []
  initV := fun _ => none
  locals := [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (none, 0)]
  entryEnv := fun n => match n with
    | 0 => some (.desig 0 0) | 1 => some (.desig 1 1) | 4 => some (.desig 2 4) | _ => none
  funs := [give3]
  entry := .seq (op1 (.write (.var 0) (num 0))) (.scope
    { id := 1, unit := some { prov := .var 0, owner := .var 1, shape := [(none, 0), (some 0, 0), (some 0, 0)], parts := [(30, 1), (31, 2)] } } <| seqs
    [op1 (.derive (.var 30) .modify) (some 40), op1 (.derive (.var 1) .modify) (some 41), op1 (.pure (.field 1) [.var 41]) (some 42),
     op1 (.derive (.var 42) .modify) (some 43), op1 (.install (.var 43) (.var 4)), op1 (.derive (.var 4) .modify) (some 44),
     .call { fn := 11, args := [(0, .var 41), (1, .var 44), (2, .var 40)] }])

/-- CF-T47, the corrected configuration (B4.5.4; S1 §43), after the accepted entry. `q` is the authority 5, `q'` the authority 6, `o` the authority 3 and `p`
the authority 4.

* `q'` takes the effective mode of `q` on the leaf 2 and not on the leaf 3; neither suffices on the whole holder of `o`, which the callee exercises in no
  mode;
* the O3 of `q'` is legal, through the place that holds it; after it `q` has its own mode on the two leaves, and the callee exercises `o` in
  `Modify`;
* a write through `o` is then legal on the leaf 7, and refused on the leaf 6, where `p` has taken the effective mode of `o`: the exercise of an
  authority is not its effective mode on a leaf. -/
theorem corrected_steps (m : Mach) :
    Shown corrected m 25 [.enter [] 5, .write 0 0 [0], .other, .derive 3 6 .modify, .derive 1 1 .modify, .other, .derive 5 2 .modify, .other,
        .derive 2 4 .modify, .enter [5, 7, 4] 1]
      fun σ => let S := σ.st.S; let S' := S.set (releaseEff (S.view 0) 6)
        (effective S.flat 5 2 = none ∧ effective S.flat 5 3 = some .modify ∧ effective S.flat 6 2 = some .modify ∧
          ¬ (S.view 0).ExercisableAt 3 .observe) ∧
        ReleasePre (S.view 0) 6 ∧ (effective S'.flat 5 2 = some .modify ∧ effective S'.flat 5 3 = some .modify ∧ (S'.view 0).ExercisableAt 3 .modify) ∧
        Write3Pre (S'.view 0) 3 (region S' 7) ∧ effective S'.flat 3 6 = none ∧ ¬ Write3Pre (S'.view 0) 3 (region S' 6) := by
  cases m <;> exact shown (by decide +kernel)

end Ern.Corpus.ControlFlow.Calls
