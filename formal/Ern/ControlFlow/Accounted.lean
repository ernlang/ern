import Ern.ControlFlow.Births
import Ern.ControlFlow.Handover
import Ern.ControlFlow.Sourcing

/-!
# Each access and each event of validity has its producer and its obligation (B7.28; B8.3; Appendix A, P36)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B1.4.6–8, B7.28, B8.3 and P36, `PC` and `ValidityCorr`.

* `protocol_due`: an event that accesses a leaf of the class `Synchronized` is one of a request whose contract has the obligation of the named protocol on this very leaf: the obligations that `Contract` generates cover the accesses, those of an O4, of an O8 and of the sources of a C5 included, which the inherited classification leaves out;
* `Unfolding.protocol_covered`: the same on a history, for an operation that the program stops in its phases too; `Enacted.protocol_covered`: for an accepted program of the fragment;
* `Unfolding.validity_producer`, `Unfolding.validity_events`: the events of validity of a history and the leaves that its steps make or end, in both directions.
-/

namespace Ern.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events

variable {Θ : Contracts} {ρ : Realization Θ}

section
variable {c : Nat} {st st' : Shared} {d : Demand Θ} {o : Obs} {w : Edge × Option LVal}

/-- **The obligation of the protocol is there for each access** (B1.4.6–8; P36, `PC`): an event of an operation that accesses a `Synchronized` leaf that existed before it relies on the named protocol, which the contract of the request has established on this leaf, in the state of the site. A leaf that the step makes is private until the publication (B7.5): it has no such obligation. -/
theorem protocol_due (hk : KInvCA st.S) (hk' : KInvCA st'.S) (hs : Succ c d st o w st') (hat : ∀ op, d = .mutex op → ∀ u, controllerAt Θ.L st.S op.value.2 = some u → AtomicLeaf Θ.ks u) {m : Trait} (hm : m ∈ (ρ.beat c st st' d o).all) {l : Nat} (hl : m.leaf = some l) (hd : Θ.ks.SharedDiscipline l = some .synchronized) (ho : l < st.S.P.length) :
    ∃ a, Θ.Protocol st.kern c a l := by
  have ht := (beat_touches hk hk' hs hat hm hl).1
  have hna : ¬ AtomicLeaf Θ.ks l := fun h => by unfold AtomicLeaf at h; rw [hd] at h; cases h
  -- an atomic operation is on a leaf of the class `Atomic`
  have unit : ∀ {p a : Nat} {ord : MemOrder}, OptP (unitOf (region st.S p)) (fun l => ReadSharedPre Θ.ks st.S c a l ord) False → l ∈ region st.S p → False := fun {p a ord} hu hl' => by
    cases hr : unitOf (region st.S p) with
    | none => rw [hr] at hu; exact hu
    | some l' =>
      rw [hr] at hu; rw [unitOf_eq hr] at hl'; cases List.mem_singleton.1 hl'
      obtain ⟨_, _, e⟩ := (show ReadSharedPre Θ.ks st.S c a l ord from hu).atomic
      rw [hd] at e; cases e
  have hc := hs.2.1.2
  obtain ⟨hpre, -, -, hS⟩ := kout_ok hs.1 hs.2.2.1
  cases d with
  | readV a p | follow a p _ | write a p _ | store a p _ _ => exact ⟨a, hc.2.1 l ht hd⟩
  | transfer a src a' dst => exact ht.elim (fun h => ⟨a, hc.2.1 l h hd⟩) fun h => ⟨a', hc.2.2 l h hd⟩
  | install x a p =>
    cases ht
    have hp : StorePreC st.S c x l := hpre
    exact ⟨a, hc.1 l (mem_footprint.2 ⟨ho, hp.leaf, ho, .inl rfl⟩) hd⟩
  | launch ps s vs =>
    rcases ht with ⟨v, hv, h⟩ | ⟨h, -⟩
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
      have hx' : x.2.1 < st.S.P.length := Nat.lt_of_le_of_lt (Frames.partOf_le (mem_footprint.1 h).2.2) ho
      refine ⟨x.1, hc.2 x hx l ?_ hd⟩
      obtain ⟨hp₁, hp₂⟩ := launch_parents st.S c ps (s.at st.S.P.length) (boards st.S vs)
      have h' : l ∈ footprint (launchEff st.S c ps (s.at st.S.P.length) (boards st.S vs)).P x.2.1 := by rw [footprint_congr hp₁ hp₂]; exact h
      exact ((succ_extends hs).footprint hx' l).1 (by rw [hS]; exact h')
    · omega
  | observe a p ord => exact (unit hpre ht).elim
  | cas a p sc fl _ _ _ => exact (unit hpre.2 ht).elim
  | rmw a p ord _ _ =>
    obtain ⟨l', sz, al, hreg, hdis, -⟩ := (hpre 0).discipline
    have ht : l ∈ region st.S p := ht
    rw [show region st.S p = [l'] from hreg] at ht; cases List.mem_singleton.1 ht
    rw [hd] at hdis; cases hdis
  | mutex op => exact absurd (hat op rfl l ht) hna
  | _ => exact ht.elim

end

section
variable {H : Nat → Option (Happening Θ)} {s : Nat → Shared}

/-- **Each access of a history to a `Synchronized` leaf has its obligation, discharged at its site** (P36, `PC`; B7.28), if the controllers of the locks are of the class `Atomic`: the event is an initial write, or it is one of an operation, finished or stopped in its phases, whose context has established the named protocol on this leaf, in the state of the site; or the operation makes the leaf. The loads of an attempt are atomic, and are not concerned. -/
theorem Unfolding.protocol_covered (h : Unfolding H s) (hat : ∀ i c op o st', Operates H s i c (.mutex op) o st' → ∀ u, controllerAt Θ.L (s i).S op.value.2 = some u → AtomicLeaf Θ.ks u)
    {a : (ρ.chronicle H).Ev} {t : Trait} {l : Nat} (ha : traitAt ρ H a = some t) (hn : ∀ o v, t ≠ .load l o v) (hl : t.leaf = some l) (hd : Θ.ks.SharedDiscipline l = some .synchronized) :
    Opening ρ H a ∨ ∃ c d o st', Operates H s a.1 c d o st' ∧ ((∃ x, Θ.Protocol (s a.1).kern c x l) ∨ (s a.1).S.P.length ≤ l) := by
  rcases (trait_cases h ha).2 with ⟨c, d, v, hx, ht⟩ | ⟨c, d, o, st', w, hx, hs, ht⟩ | ⟨n, rfl⟩ | ⟨ws, _, _, hx, -⟩
  · obtain ⟨u, o, rfl, -⟩ := ρ.loads _ _ _ _ ht
    cases hl; exact absurd rfl (hn o v)
  · refine .inr ⟨c, d, o, st', hx, ?_⟩
    rcases Nat.lt_or_ge l (s a.1).S.P.length with ho | ho
    · have hk := h.kernels a.1
      exact .inl (protocol_due hk (lrun_kInvCA h.disjoint (succ_trace hs).restricted.run hk) hs (fun op e u hu => hat _ _ op _ _ (e ▸ hx) u hu) (List.mem_of_getElem? ht) hl hd ho)
    · exact .inr ho
  · cases hl
  · exact .inl ⟨ws, _, hx⟩

/-- **Each event of validity has its producer** (P36, `ValidityCorr`; S2 C27, C51): a birth is one of a leaf that the operation of its entry makes, an end one of a leaf that it ends, for an operation that the program stops in its phases too. The initial writes, the attempts and the lifecycle roles are none. -/
theorem Unfolding.validity_producer (h : Unfolding H s) {a : (ρ.chronicle H).Ev} {l : Nat} :
    (traitAt ρ H a = some (.begins l) → ∃ c d o st', Operates H s a.1 c d o st' ∧ l ∈ born (s a.1) st') ∧ (traitAt ρ H a = some (.ends l) → ∃ c d o st', Operates H s a.1 c d o st' ∧ l ∈ dying (s a.1) st') := by
  constructor <;> intro ha <;> rcases (trait_cases h ha).2 with ⟨c, d, v, hx, ht⟩ | ⟨c, d, o, st', w, hx, -, ht⟩ | ⟨n, e⟩ | ⟨_, _, _, -, -, -, e⟩ <;> first
    | (cases e; done)
    | (obtain ⟨_, _, e, -⟩ := ρ.loads _ _ _ _ ht; cases e; done)
    | exact ⟨c, d, o, st', hx, (trait_validity (List.mem_of_getElem? ht)).1 rfl⟩
    | exact ⟨c, d, o, st', hx, ((trait_validity (List.mem_of_getElem? ht)).2 rfl).1⟩

/-- **Each leaf that a finished operation makes or ends has its event of validity, in the entry of this operation** (P36, `ValidityCorr`; S2 C27, C51). An operation that the program stops in its phases has the events of those that it has done, and no other (`Realization.events`). -/
theorem Unfolding.validity_events (h : Unfolding H s) {i c : Nat} {d : Demand Θ} {o : Obs} {st st' : Shared} (hi : H i = some (.done c d o st st')) {l : Nat} :
    (l ∈ born st st' → ∃ a : (ρ.chronicle H).Ev, a.1 = i ∧ traitAt ρ H a = some (.begins l)) ∧ (l ∈ dying st st' → ∃ a : (ρ.chronicle H).Ev, a.1 = i ∧ traitAt ρ H a = some (.ends l)) := by
  obtain ⟨rfl, -, -, w, hs⟩ := h.done _ _ _ _ _ _ hi
  have hv := validity_shown (ρ := ρ) (h.kernels i) hs (l := l)
  exact ⟨fun hl => event_of hi (hv.1 hl), fun hl => event_of hi (hv.2 hl)⟩

end

/-- **For an accepted program of the fragment** (P36, `PC`), on each element of `Exec_type(P)`, the interrupted phases included: each access to a `Synchronized` leaf that is no initial write, and no construction in a new place, relies on the named protocol, established at its site. -/
theorem Enacted.protocol_covered {Γ : Judging Θ} {P : Program Θ Empty} {B : Bounds} {t : Trace Θ Empty} {cfg : Nat → Config (Ctl Θ Empty)} {acts : Nat → Option (Act Θ Empty)} {more : Nat → Option (Happening Θ)} {rf mo : (ρ.chronicle (annals cfg acts more)).Ev → (ρ.chronicle (annals cfg acts more)).Ev → Prop} (E : Enacted Γ P B t cfg acts more ρ rf mo)
    {a : (ρ.chronicle (annals cfg acts more)).Ev} {m : Trait} {l : Nat} (ha : traitAt ρ (annals cfg acts more) a = some m) (hn : ∀ o v, m ≠ .load l o v) (hl : m.leaf = some l) (hd : Θ.ks.SharedDiscipline l = some .synchronized) :
    Opening ρ (annals cfg acts more) a ∨ ∃ c d o st', Operates (annals cfg acts more) (fun i => (cfg i).st) a.1 c d o st' ∧ ((∃ x, Θ.Protocol (cfg a.1).st.kern c x l) ∨ (cfg a.1).st.S.P.length ≤ l) :=
  E.unfolding.protocol_covered (fun i c op o st' hx u hu => by
    rcases hx with ⟨hx, -⟩ | ⟨n, hx, -⟩ <;> exact E.controls i _ hx op rfl u hu) ha hn hl hd

end Ern.ControlFlow
