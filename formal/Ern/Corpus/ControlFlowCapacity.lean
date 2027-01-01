import Ern.ControlFlow.Capacity
import Ern.Corpus.ControlFlowDefer

/-!
# Control flow corpus: the capacity of the local provider (test module)

Witnesses of B2.1.4 (`specs/ERN_Control_Flow_Specification_v0.1.md`) on one plan, `nest`, under two capacities of
its provider. The plan repeats twice a body with a unit of three places, then opens a scope with such a unit,
which registers an action whose body opens a scope with a unit, which registers an action whose body opens a
scope with a unit.

* its static bound is 5, and it satisfies the hygiene of the fragment (`nest_bound`);
* the premises on the entry of the fragment hold at its start, reached from the initial configuration of the
  program, for every capacity used here (`nest_entry`);
* at capacity 5, every O14 succeeds, and the load reaches 5 (`nest_fits`), as the theorem on the fragment
  states for every prefix (`nest_never_fails`);
* at capacity 4, the same path reaches the same last O14 in the same state, with the same static
  preconditions, and this O14 has the class `fail` (`nest_short`).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow

/-- The provider is the place 0 of the frame, and the slots are its places 1 to 4 (B2.1.4). -/
def kept : Reserve := ⟨0, [1, 2, 3, 4]⟩

/-- The availability of a provider of `cap` places: the field of the contract `limited` (B2.1.4). -/
abbrev roomFor (cap : Nat) : Sat := (limited (wK []) kept cap).toK.Satisfiable

instance (cap p : Nat) (ls : LocalShape) (s : S3) : Decidable (roomFor cap p ls s) :=
  inferInstanceAs (Decidable (if p = kept.prov then load kept s + ls.length ≤ cap else True))

/-- The contracts with this provider. -/
abbrev Θr (cap : Nat) : Contracts := capΘ [] (roomFor cap)

/-- The provider satisfies the capacity contract of B2.1.4, and every other field of the kernel contract is the
one of the other witnesses. -/
theorem room_capacity (cap : Nat) : Capacity (Θr cap).ks.toK kept cap ∧
    { (Θr cap).ks with Satisfiable := (wK []).toK.Satisfiable } = wK [] :=
  ⟨(limited_capacity (wK []) kept cap).1, (limited_capacity (wK []) kept cap).2.1⟩

/-! ## The plan -/

/-- The designation of a place of the frame, which the elaboration keeps for itself (B2.1.4). -/
def inner₀ (p : Nat) : Opd := .lit (.desig p p)

/-- One leaf. -/
def oneCell : UnitShape := [(none, 0)]

/-- A root with two leaves: three structural places. -/
def threeCells : UnitShape := [(none, 0), (some 0, 0), (some 0, 4)]

/-- The declaration of a scope with a unit of shape `s` owned by the slot `o`, whose root is named `x`. -/
def unitIn (id o x : Nat) (s : UnitShape) : ScopeDecl :=
  { id := id, unit := some ⟨inner₀ 0, inner₀ o, s, [(x, 0)]⟩, names := [x] }

section
variable {Θ : Contracts} {X : Type}

/-- The registration of the site `s` with the body `p`, without unit in its own region. -/
def onExit (s : Nat) (p : Plan Θ X) : Plan Θ X := .register { site := s, region := { id := 100 + s } } p

/-- The write of a literal. -/
def set₀ (d : Opd) (vs : List Nat) : Plan Θ X := .op (.write d (.lit (.data vs))) none .skip .skip
end

/-- The scalar `v` bound to `x`. -/
def num (cap v x : Nat) : Plan (Θr cap) Empty := .op (.value (some 1) (.data [v])) (some x) .skip .skip

/-- Two turns of a body with a unit of three places. -/
def twice (cap : Nat) : Plan (Θr cap) Empty :=
  .seq (num cap 0 20) <| .block 9 none <| .loop <| .seq (.scope (unitIn 0 4 10 threeCells) (set₀ (.var 10) [1, 1])) <|
    .seq (.cond (.var 20) (.exit 9 none) .skip) (num cap 1 20)

/-- The nested units: the action of the outer scope opens a scope with a unit, which registers an action that
opens a scope with a unit. -/
def nested₀ (cap : Nat) : Plan (Θr cap) Empty :=
  .scope (unitIn 1 1 11 threeCells) <| onExit 0 <| .scope (unitIn 2 2 12 oneCell) <| onExit 1 <|
    .scope (unitIn 3 3 13 oneCell) <| set₀ (.var 13) [7]

/-- The plan of the witness. -/
def nest (cap : Nat) : Plan (Θr cap) Empty := .seq (twice cap) (nested₀ cap)

/-- The program: its frame has the provider, initialized before `nest`, and the four slots; none of them has a
source name (B2.1.4). -/
def roomy (cap : Nat) : Program (Θr cap) Empty where
  statics := []
  initV := fun _ => none
  locals := List.replicate 5 (none, 0)
  entryEnv := fun _ => none
  entry := .seq (set₀ (inner₀ 0) [1]) (nest cap)

/-- The start of `nest`. -/
def begun (cap : Nat) : Config (Ctl (Θr cap) Empty) := after (roomy cap) (roomy cap).init opening

/-- The control at the start of `nest`. -/
def begunCtl (cap : Nat) : Ctl (Θr cap) Empty := ⟨.entry, fun _ => none, none, .run (nest cap), [], 0⟩

/-- The static bound is 5: the units of the outer scope and of the two nested actions add up, the repetition
counts one turn. The plan is formed and satisfies the hygiene of the fragment (B2.1.4). -/
theorem nest_bound (cap : Nat) : (nest cap).peak = 5 ∧ (twice cap).peak = 3 ∧ (nest cap).Tidy kept ∧
    ∀ cap ∈ [4, 5], (nest cap).Formed [] false := by
  have u : ∀ id o x s, o ∈ kept.slots → UnitShape.OneRoot s → (unitIn id o x s).Tidy kept := by
    intro id o x s ho hs
    refine ⟨fun u hu => ?_, by simp [unitIn]⟩
    cases hu
    exact ⟨⟨0, rfl⟩, ⟨o, o, ho, rfl⟩, hs⟩
  have h₁ : oneCell.OneRoot := ⟨by decide, by decide⟩
  have h₃ : threeCells.OneRoot := ⟨by decide, by decide⟩
  have e : ∀ s, ScopeDecl.Tidy kept { id := 100 + s } := fun s => ⟨by simp, by simp⟩
  refine ⟨rfl, rfl, ?_, by decide⟩
  refine ⟨⟨⟨trivial, trivial, trivial⟩, ⟨u _ _ _ _ (by decide) h₃, trivial, trivial, trivial⟩, ⟨?_, trivial⟩,
    trivial, trivial, trivial⟩, u _ _ _ _ (by decide) h₃, by simp, e 0, u _ _ _ _ (by decide) h₁, by simp, e 1,
    u _ _ _ _ (by decide) h₁, trivial, trivial, trivial⟩
  simp [Plan.Tidy]

/-- The premises on the entry of the fragment (B2.1.4) hold at the start of `nest`, which both machines reach from
the initial configuration of the program. -/
theorem nest_entry (cap : Nat) (hc : cap ∈ [4, 5]) (m : Mach) :
    Run (Step (roomy cap) (Ext.empty _) m) (.running (roomy cap).init) (trace (roomy cap) (roomy cap).init opening)
      (.running (begun cap)) ∧
    FragmentEntry kept 0 1 (begun cap) (begunCtl cap) (nest cap) := by
  have hr : Runs (roomy cap) m (roomy cap).init opening := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases m <;> decide
  have hP : InitContract (roomy cap) := {
    disjoint := wΘ_dd _
    statics := by show StaticsOK []; decide
    sources := fun l => ⟨fun h => absurd rfl h, fun h => absurd h.2.1.lt (Nat.not_lt_zero _)⟩
    valid := fun l v h => by cases h
    observed := And.left (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
    typed := And.right (plain_start (fun _ => rfl) fun l hl => absurd hl (Nat.not_lt_zero l))
    holders := fun a q h => absurd h (init_no_holder _ a q) }
  have hb := run_bootInv hP (Ext.empty_lawful m) Ext.empty_keepsBoot (runs_run hr) _ (.inl rfl)
  have hres : ∀ x, kept.Has x → Reserved (begun cap).st.S 1 x := by
    intro x hx
    have hx : x ∈ [0, 1, 2, 3, 4] := by simpa [Reserve.Has, kept] using hx
    have hA : ∀ (j : Nat) (y : Authority), (begun cap).st.S.A[j]? = some y → y.origin = none := by
      intro j y hy
      have : ∀ y ∈ (begun cap).st.S.A, y.origin = none := by
        show ∀ y ∈ (List.range 5).map (fun i => (⟨.modify, none, [i], .frame 1, true⟩ : Authority)), y.origin = none
        decide
      exact this y (List.mem_of_getElem? hy)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨⟨_, rfl, rfl, rfl⟩, fun r (hr : r < 5) =>
        (by decide : ∀ r < 5, parentOf (List.replicate 5 (⟨none, .frame 1, 0⟩ : Place)) r ≠ _) r hr,
        rfl, fun j y h _ _ => hA j y h⟩
  refine ⟨runs_run hr, ⟨hb.live, hb.kernel, fun d hd => ?_, rfl, trivial, rfl, rfl, (nest_bound cap).2.2.1,
    fun _ _ h => (by cases h), fun _ h => (by cases h), ⟨[0], rfl⟩, hres, rfl, fun x hx => ?_⟩⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rfl
  · obtain ⟨-, pl, o, h₁, -, h₂⟩ := supplied_iff.1 hx
    have hlt : x < 5 := lt_of_getElem? h₁
    have : ∀ pl ∈ (begun cap).st.S.P, pl.owner = .frame 1 := by
      show ∀ pl ∈ List.replicate 5 (⟨none, .frame 1, 0⟩ : Place), pl.owner = .frame 1
      decide
    rw [this pl (List.mem_of_getElem? h₁)] at h₂
    cases h₂

/-! ## Two capacities (B2.1.4) -/

/-- An automatic O14 of the plan: its slot, the load before it, and its number of places. -/
structure Demanded where
  slot : Nat
  load : Nat
  size : Nat
deriving DecidableEq, Repr

/-- The automatic O14 performed along a history, in order. -/
def demanded {cap : Nat} (h : List (Config (Ctl (Θr cap) Empty) × Act (Θr cap) Empty)) : List Demanded :=
  h.flatMap fun p => match p.2 with
    | .op _ (.core (.alloc _ ow s)) _ _ _ => [⟨ow, load kept (p.1.st.S.view 0), s.length⟩]
    | _ => []

/-- The schedule of `nest`, of at most `n` transitions. -/
def nestTo (cap n : Nat) : List (Nat × Obs) := solo (roomy cap) 0 n (begun cap) (List.replicate 40 .none)

/-- At the capacity of the bound, on both machines, `nest` runs to the completion of the program: every automatic
O14 succeeds. The load returns to 0 before the second turn and before the outer scope, so one turn counts,
and the last O14 brings it to 5, the bound (B2.1.4). -/
theorem nest_fits :
    (∀ m, Runs (roomy 5) m (begun 5) (nestTo 5 66)) ∧
    ((after (roomy 5) (begun 5) (nestTo 5 66)).Q 0).map (·.phase) = some .completed ∧
    demanded (trace (roomy 5) (begun 5) (nestTo 5 66)) =
      [⟨4, 0, 3⟩, ⟨4, 0, 3⟩, ⟨1, 0, 3⟩, ⟨2, 3, 1⟩, ⟨3, 4, 1⟩] ∧
    load kept (after (roomy 5) (begun 5) (nestTo 5 50)).st.S.flat = (nest 5).peak ∧
    load kept (after (roomy 5) (begun 5) (nestTo 5 66)).st.S.flat = 0 := by
  refine ⟨fun m => ?_, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
  cases m <;> decide +kernel

/-- The guarantee of the fragment on this witness (B2.1.4): at the capacity of the bound, on every prefix, and
not only on the one of `nest_fits`, no automatic O14 of `nest` has the class `fail`. -/
theorem nest_never_fails {m : Mach} {σ : Config (Ctl (Θr 5) Empty)} {q : Ctl (Θr 5) Empty}
    {h : List (Config (Ctl (Θr 5) Empty) × Act (Θr 5) Empty)}
    (hr : Run (Step (roomy 5) (Ext.empty _) m) (.running (begun 5)) h (.running σ)) (hq : σ.Q 0 = some q)
    {pr ow : Nat} {s : UnitShape} (hreq : request (roomy 5) q = some (.core (.alloc pr ow s))) :
    ¬ Fails 0 (.alloc pr ow s : Demand (Θr 5)) σ.st :=
  (capacity_suffices (Ext.empty_lawful m) (wΘ_dd _) (room_capacity 5).1 (nest_entry 5 (by decide) m).2
    (Nat.le_of_eq (nest_bound 5).1) hr hq hreq).2.2.2.2

/-- The last automatic O14 of `nest`: one place for the slot 3. -/
abbrev lastUnit (cap : Nat) : Demand (Θr cap) := .alloc 0 3 oneCell

/-- The configuration before it. -/
def before (cap : Nat) : Config (Ctl (Θr cap) Empty) := after (roomy cap) (begun cap) (nestTo cap 49)

/-- Two shared states agree: same contexts, places, authorities, obligations and registries, and same
initialization, anchors, life and content of each place. -/
def Agree (st st' : Shared) : Prop :=
  (st.S.C = st'.S.C ∧ st.S.nF = st'.S.nF ∧ st.S.P = st'.S.P ∧ st.S.A = st'.S.A ∧ st.S.pins = st'.S.pins ∧
    ∀ x ∈ List.range st.S.P.length, st.S.I x = st'.S.I x ∧ st.S.D x = st'.S.D x ∧
      st.S.dead x = st'.S.dead x ∧ st.V x = st'.V x) ∧ st.L = st'.L

/-- One place less (B2.1.4, Failure boundary). At both capacities, on both machines, the same schedule reaches
the same O14, after the same O14, in the same state; its static preconditions hold, it is legal and
enabled, and it admits its observation. At capacity 5 it has the class `ok` and succeeds. At capacity 4 it
has the class `fail`: the state is kept, no success exists, and the context has no transition. -/
theorem nest_short :
    (∀ cap ∈ [4, 5], ∀ m, Runs (roomy cap) m (begun cap) (nestTo cap 49)) ∧
    nestTo 4 49 = nestTo 5 49 ∧ Agree (before 4).st (before 5).st ∧
    (∀ cap ∈ [4, 5], demanded (trace (roomy cap) (begun cap) (nestTo cap 49)) =
        [⟨4, 0, 3⟩, ⟨4, 0, 3⟩, ⟨1, 0, 3⟩, ⟨2, 3, 1⟩] ∧
      ((before cap).Q 0).bind (request (roomy cap)) = some (.core (lastUnit cap)) ∧
      Legal 0 (lastUnit cap) (before cap).st ∧ Enabled (lastUnit cap) (before cap).st ∧
      (∀ m, Adm m (lastUnit cap) (before cap).st .none) ∧
      load kept ((before cap).st.S.view 0) + oneCell.length = 5) ∧
    ((coreIface (Θr 5)).HasClass 0 (lastUnit 5) (before 5).st .ok ∧
      ∃ w st', (coreIface (Θr 5)).Succ 0 (lastUnit 5) (before 5).st .none w st') ∧
    ((coreIface (Θr 4)).HasClass 0 (lastUnit 4) (before 4).st .fail ∧
      (∀ st', (coreIface (Θr 4)).FailTo 0 (lastUnit 4) (before 4).st st' → st' = (before 4).st) ∧
      ∀ m a s, Step (roomy 4) (Ext.empty _) m (before 4) a s → a.ctx ≠ 0) := by
  have hl : ∀ cap ∈ [4, 5], Legal 0 (lastUnit cap) (before cap).st := by
    intro cap hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> exact legal_of_check rfl (by decide +kernel)
  have hq : ((before 4).Q 0).bind (request (roomy 4)) = some (.core (lastUnit 4)) := by rfl
  have hf : Fails 0 (lastUnit 4) (before 4).st := by
    show ¬ roomFor 4 _ _ _
    decide +kernel
  have hok : ¬ Fails 0 (lastUnit 5) (before 5).st := by
    show ¬ ¬ roomFor 5 _ _ _
    decide +kernel
  have ha : ∀ cap m, Adm m (lastUnit cap) (before cap).st .none := fun _ _ => ⟨rfl, trivial⟩
  have hL : ∀ cap ∈ [4, 5], (before cap).st.L = ⟨[], []⟩ := by
    intro cap hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  refine ⟨?_, by decide +kernel, ⟨by decide +kernel, (hL 4 (by decide)).trans (hL 5 (by decide)).symm⟩, fun cap hc => ⟨?_, ?_, hl cap hc, trivial, ha cap, ?_⟩,
    ⟨⟨hl 5 (by decide), trivial, hok⟩,
      (coreIface_laws .typed).2.2.1 0 (lastUnit 5) _ .none (hl 5 (by decide)) trivial hok (ha 5 .typed)⟩,
    ⟨hl 4 (by decide), trivial, hf⟩, fun st' h => h.2.2, fun m a s hs => ?_⟩
  · intro cap hc m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> cases m <;> decide +kernel
  · revert cap; decide +kernel
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rfl
  · revert cap; decide +kernel
  · obtain ⟨q, h₁, h₂⟩ := Option.bind_eq_some_iff.1 hq
    exact fail_no_step h₁ h₂ hf hs

end Ern.Corpus.ControlFlow
