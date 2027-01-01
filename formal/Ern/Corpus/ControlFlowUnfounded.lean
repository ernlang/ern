import Ern.Corpus.ControlFlowScripted
import Ern.Corpus.ControlFlowSources

/-!
# Control flow corpus: the move of a leaf that the contents do not have (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B8.3 (the transfers); B1.4.6–8; P35 (`ContentJustified`). `specs/ERN_Concurrency_Model_Specification_v0.1.md`, C34.1.

The contents `V` are those of the ordinary leaves. A move of a leaf of the class `Synchronized` or `Atomic` observes the value that it conveys, and its two events have this value (`Demand.conveyed`). The correspondence of types accepts such a move (`HXfer`).

* `unfounded_read`: the events of such a move;
* `unfounded_synchronized`: the justification of the contents (P35; P36, `SourceOK`) refuses a value that neither a write nor a declaration has put there, for each graph; `unfounded_atomic`: the clause C34.1 does, on an atomic unit;
* `moved_synchronized`, `moved_atomic`: two real moves, of a leaf that was written with 5. The machine makes them, and the value 0 has no justified execution;
* `carried_synchronized`, `carried_atomic`: the same moves with the value 5. It has an eligible source on the first leaf, and a consistent graph on the second one, where the write is its source for `rf` and where the write of the destination is a modification of the unit;
* `unobserved_move`: a move that does not say the value that it conveys is no observation of the request.

These moves are outside of the fragment, that moves ordinary leaves only. This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Unfounded

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted Ern.Corpus.ControlFlow.Sources

section
variable {Θ : Contracts} {ρ : Realization Θ} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {i c a src a' dst l l' v : Nat} {o : Obs} {st st' : Shared}

/-- **The events of the move of a leaf** (B8.3; S1 §63): a read of the value that it conveys, and the write of this value at the destination. -/
theorem unfounded_read (hi : H i = some (.done c (.transfer a src a' dst) o st st')) (hl : l ∈ region st.S src) (hc : corr st.S.P src dst l = some l') (hv : (Demand.transfer a src a' dst : Demand Θ).conveyed st o l = some v) :
    (∃ r : (ρ.chronicle H).Ev, r.1 = i ∧ traitAt ρ H r = some (.read l v)) ∧ ∃ w : (ρ.chronicle H).Ev, w.1 = i ∧ traitAt ρ H w = some (.write l' v) := by
  have h : ∀ m, m = .read l v ∨ m = .write l' v → m ∈ (ρ.beat c st st' (.transfer a src a' dst) o).all := fun m hm => Realization.transfer_in (Beat.mem_of (List.mem_flatMap.2 ⟨l, hl, by rw [hc, hv]; rcases hm with rfl | rfl <;> simp⟩))
  exact ⟨event_of hi (h _ (.inl rfl)), event_of hi (h _ (.inr rfl))⟩

/-- **`ContentJustified` does not accept a value without source on a `Synchronized` leaf** (B8.3; P35; P36, `SourceOK`; S2 C52), whatever the graph: an eligible source writes the value that is read, and the start gives its declared value only. -/
theorem unfounded_synchronized (hi : H i = some (.done c (.transfer a src a' dst) o st st')) (hl : l ∈ region st.S src) (hc : corr st.S.P src dst l = some l') (hv : (Demand.transfer a src a' dst : Demand Θ).conveyed st o l = some v) (hs : Θ.ks.SharedDiscipline l = some .synchronized) (hn : ∀ w, traitAt ρ H w ≠ some (.write l v)) (ho : ∀ ws st, H 0 = some (.initial ws st) → (l, v) ∉ ws) (t : Trace Θ Empty) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) :
    ¬ Justified ρ t (ρ.graph H rf mo) ⟨H, s, rfl⟩ := fun h => by
  obtain ⟨r, -, hr⟩ := (unfounded_read (ρ := ρ) hi hl hc hv).1
  rcases h.sources r l v hr (fun h => h.2 hs) (fun h => by have h := h.1; unfold AtomicLeaf at h; rw [hs] at h; cases h) with ⟨w, hw, -⟩ | ⟨ws, st₀, h₀, hm⟩
  · exact hn w hw
  · exact ho ws st₀ h₀ hm

/-- In a consistent graph a value that is read on an atomic unit has its source for `rf`, which writes this very value (S2 C34.1). -/
theorem atomic_source {rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop} {r : (ρ.chronicle H).Ev} (hr : traitAt ρ H r = some (.read l v)) (ha : OneUnit Θ l) (h : (ρ.graph H rf mo).EventConsistent) : ∃ w m, rf w r ∧ traitAt ρ H w = some m ∧ m.puts = some (l, v) := by
  have hacc := trait_acc (rf := rf) (mo := mo) hr
  have hro : (ρ.graph H rf mo).ReadOn r l ∧ (ρ.graph H rf mo).valR r = some v := by
    unfold Graph.ReadOn Graph.unitOf Graph.Reads Graph.kind? Graph.valR
    rw [hacc]
    simp [Realization.mark, ha, accOf, UKind.kind, Kind.Reads]
  obtain ⟨⟨w, hw⟩, -⟩ := h.1.2.1 r l hro.1
  obtain ⟨u, hwm, hru⟩ := h.1.1 w r hw
  cases Chronicle.unit_unique hro.1.1 hru.1
  obtain ⟨v', hv₁, hv₂⟩ := h.1.2.2 w r hw
  cases hro.2.symm.trans hv₂
  obtain ⟨tw, htw, hlw⟩ := unit_leaf hwm.1
  refine ⟨w, tw, hw, htw, ?_⟩
  unfold Graph.valW at hv₁
  rw [trait_acc htw] at hv₁
  cases tw <;> cases hlw <;> simp [Realization.mark, ha, accOf] at hv₁ <;> subst hv₁ <;> rfl

/-- **The consistency of the graph does not accept it on an atomic unit** (B8.3; S2 C34.1), whatever `rf` and `mo`: the source of the read writes the value that is read. -/
theorem unfounded_atomic (hi : H i = some (.done c (.transfer a src a' dst) o st st')) (hl : l ∈ region st.S src) (hc : corr st.S.P src dst l = some l') (hv : (Demand.transfer a src a' dst : Demand Θ).conveyed st o l = some v) (ha : OneUnit Θ l) (hn : ∀ w m, traitAt ρ H w = some m → m.puts ≠ some (l, v)) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) :
    ¬ (ρ.graph H rf mo).EventConsistent := fun h => by
  obtain ⟨r, -, hr⟩ := (unfounded_read (ρ := ρ) hi hl hc hv).1
  obtain ⟨w, m, -, hm, e⟩ := atomic_source hr ha h
  exact hn w m hm e

end

/-! ## Two real moves -/

/-- The contracts where the places 0 and 1 are of the class `d`, with one type. -/
abbrev Θz (d : Discipline) : Contracts :=
  { capΘ [] (fun _ _ _ => True) dueF with
    ks := { capK [] (fun _ _ _ => True) with SharedDiscipline := fun l => if l < 2 then some d else none }
    Protocol := fun _ _ _ _ => True }

/-- Two places, and a write of 5 in the first one. -/
def writing : List (Deed [] (fun _ _ _ => True) dueF) := [(0, .bootEnter [] [Scripts.cell, Scripts.cell], .none), (0, .write 0 0 [5], .none)]

/-- The state after the operation `i`, where the contents have no leaf of these classes. -/
def after (i : Nat) : Shared := { stateAt writing (origin [] blank) i with V := fun _ => none }

def request₀ (d : Discipline) : Demand (Θz d) := .write 0 0 [5]
def request₁ (d : Discipline) : Demand (Θz d) := .transfer 0 0 1 1

/-- The state after the move, with the value `v`. -/
def last (d : Discipline) (v : Nat) : Shared := effect 0 (request₁ d) (.content [v]) (after 2)

/-- The write of 5, then the move of the value `v`. -/
def moving (d : Discipline) (v : Nat) (i : Nat) : Option (Happening (Θz d)) := match i with
  | 0 => some (.done 0 (request₀ d) .none (after 1) (after 2))
  | 1 => some (.done 0 (request₁ d) (.content [v]) (after 2) (last d v))
  | _ => none

theorem kernel_steps : Doable (at4 := []) (sat := fun _ _ _ => True) (ends := dueF) (0, .write 0 0 [5], .none) (stateAt writing (origin [] blank) 1) ∧ Doable (at4 := []) (sat := fun _ _ _ => True) (ends := dueF) (0, .transfer 0 0 1 1, .none) (stateAt writing (origin [] blank) 2) := by decide +kernel

/-- The leaf that the move conveys is the only one that it observes. -/
theorem relayed_one {d : Discipline} (hd : d = .synchronized ∨ d = .atomic 4 4) : (request₁ d).relayed (after 2).S = [0] := by
  rcases hd with rfl | rfl <;> decide +kernel

/-- The move is a success of the machine (S1 §63; B1.4.2–8), for both classes and for each value: the machine does not know which one is the right one. -/
theorem move_succeeds (d : Discipline) (v : Nat) (hd : d = .synchronized ∨ d = .atomic 4 4) : ∃ w, Succ 0 (request₁ d) (after 2) (.content [v]) w (last d v) := by
  refine ⟨_, show Relays (Demand.relayed (after 2).S (request₁ d)) (.content [v]) from by rw [relayed_one hd]; exact ⟨nofun, rfl⟩, ⟨fun he _ _ lbl hm => kernel_steps.2.legal.2.1 he .none (show Relays _ .none from by decide +kernel) lbl hm, ?_, fun _ _ _ => trivial, fun _ _ _ => trivial⟩, kernel_steps.2.succ.2.2.1, rfl, rfl, rfl⟩
  · rcases hd with rfl | rfl <;> decide +kernel

/-- **A move does not leave out the value that it conveys** (B8.3): without it, no machine admits the observation. -/
theorem unobserved_move (d : Discipline) (hd : d = .synchronized ∨ d = .atomic 4 4) (m : Mach) : ¬ Adm m (request₁ d) (after 2) .none := fun h => by
  have h : Demand.relayed (after 2).S (request₁ d) = [] := h.1
  rw [relayed_one hd] at h; cases h


/-- The write is a success of the machine (B1.4.2–8). -/
theorem write_succeeds (d : Discipline) (hd : d = .synchronized ∨ d = .atomic 4 4) : ∃ w, Succ 0 (request₀ d) (after 1) .none w (after 2) := by
  have hr : region (after 1).S 0 = [0] := by decide +kernel
  have ho : ¬ Ordinary (Θz d) 0 := by rcases hd with rfl | rfl <;> decide +kernel
  refine ⟨_, rfl, ⟨kernel_steps.1.legal.2.1, kernel_steps.1.legal.2.2.1, fun _ _ _ => trivial, ?_⟩, kernel_steps.1.succ.2.2.1, ?_, rfl, rfl⟩
  · show WriteOK (Θ := Θz d) (after 1).S (region (after 1).S 0) [5]
    rw [hr]
    refine ⟨rfl, fun l hl v hv => ?_, fun l hl h => ?_⟩
    · cases List.mem_singleton.1 hl; cases hv; show 5 < 100; decide
    · cases List.mem_singleton.1 hl; exact absurd h ho
  · show (fun _ => none) = setContents (Θz d) (fun _ => none) (region (after 1).S 0) [5]
    rw [hr]
    funext l
    refine ((setContents_eq (Θ := Θz d) (V := fun _ => none) (ls := [0]) (vs := [5]) rfl l).2 ?_).symm
    by_cases h : l = 0
    · exact .inr (h ▸ ho)
    · exact .inl fun h' => h (List.mem_singleton.1 h')

/-- The states of the two steps. -/
def states (d : Discipline) (v : Nat) : Nat → Shared
  | 0 => after 1
  | 1 => after 2
  | _ => last d v

/-- The two steps are a history of the machine. -/
theorem moving_unfolding (d : Discipline) (v : Nat) (hd : d = .synchronized ∨ d = .atomic 4 4) : Unfolding (moving d v) (states d v) := by
  have hlive : (after 1).S.Live 0 ∧ (after 2).S.Live 0 := by decide +kernel
  have hk : KInvCA (after 1).S := by
    have h : pass writing (origin [] blank) 0 [] (fun _ _ => true) = true := by decide +kernel
    exact (went_unfolding (Θ := capΘ [] (fun _ _ _ => True) dueF) (fun _ _ h => h.elim) (show StaticsOK [] by decide) (pass_spec h).1).kernels 1
  refine ⟨hk, fun _ _ h => h.elim, fun i c e o st st' h => ?_, fun i c e v st h => ?_, fun i c e o st st' n h => ?_, fun i h => ?_, fun i ws st h => ?_⟩
  · match i with
    | 0 => cases h; exact ⟨rfl, rfl, hlive.1, write_succeeds d hd⟩
    | 1 => cases h; exact ⟨rfl, rfl, hlive.2, move_succeeds d v hd⟩
    | _ + 2 => cases h
  · match i with
    | 0 | 1 | _ + 2 => cases h
  · match i with
    | 0 | 1 | _ + 2 => cases h
  · match i with
    | 0 | 1 => cases h
    | _ + 2 => rfl
  · match i with
    | 0 | 1 | _ + 2 => cases h

theorem events_write {d : Discipline} : (reference (Θz d)).events (.done 0 (request₀ d) .none (after 1) (after 2)) = [(0, .write 0 5)] := by
  have h : region (after 1).S 0 = [0] := by decide +kernel
  show (((reference (Θz d)).beat 0 (after 1) (after 2) (.write 0 0 [5]) .none).all.map (0, ·)) ++ ([] : List (Nat × Trait)) = _
  unfold Realization.beat; dsimp only; rw [h, Beat.on_all]; rfl

theorem events_move {d : Discipline} {v : Nat} (hd : d = .synchronized ∨ d = .atomic 4 4) : (reference (Θz d)).events (.done 0 (request₁ d) (.content [v]) (after 2) (last d v)) = [(0, .read 0 v), (0, .write 1 v), (0, .loss)] := by
  have h : region (after 2).S 0 = [0] ∧ corr (after 2).S.P 0 1 0 = some 1 := by decide +kernel
  have hc : (request₁ d).conveyed (after 2) (.content [v]) 0 = some v := by
    show Option.or none (assoc ((request₁ d).relayed (after 2).S) [v] 0) = _
    rw [relayed_one hd]; rfl
  have hl : copies (after 2).S.P ((request₁ d).conveyed (after 2) (.content [v])) 0 1 = [.read 0 v, .write 1 v] := by
    unfold copies
    rw [show footprint (after 2).S.P 0 = [0] from h.1]
    simp only [List.flatMap_cons, List.flatMap_nil, h.2, hc]; rfl
  show (((reference (Θz d)).beat 0 (after 2) (last d v) (.transfer 0 0 1 1) (.content [v])).all.map (0, ·)) ++ ([] : List (Nat × Trait)) = _
  rw [Realization.transfer_all, show copies (after 2).S.P ((Demand.transfer 0 0 1 1 : Demand (Θz d)).conveyed (after 2) (.content [v])) 0 1 = [.read 0 v, .write 1 v] from hl]; rfl

/-- The history, as a list. -/
def moves (d : Discipline) (v : Nat) : List (Nat × Happening (Θz d)) := [(0, .done 0 (request₀ d) .none (after 1) (after 2)), (1, .done 0 (request₁ d) (.content [v]) (after 2) (last d v))]

theorem moves_listed (d : Discipline) (v : Nat) : Lists (moves d v) (moving d v) := by
  have key : ∀ {x₀ x₁ : Happening (Θz d)} {H : Nat → Option (Happening (Θz d))}, H 0 = some x₀ → H 1 = some x₁ → (∀ i, H (i + 2) = none) → Lists [(0, x₀), (1, x₁)] H := fun {x₀ x₁ H} h₀ h₁ h₂ => by
    refine ⟨fun i x => ?_, .cons (fun y hy => by cases List.mem_singleton.1 hy; exact Nat.zero_lt_one) (List.pairwise_singleton _ _)⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    match i with
    | 0 => rw [h₀]; exact ⟨fun e => .inl ⟨rfl, (Option.some.inj e).symm⟩, fun e => e.elim (fun e => e.2 ▸ rfl) fun e => absurd e.1 (by decide)⟩
    | 1 => rw [h₁]; exact ⟨fun e => .inr ⟨rfl, (Option.some.inj e).symm⟩, fun e => e.elim (fun e => absurd e.1 (by decide)) fun e => e.2 ▸ rfl⟩
    | n + 2 => rw [h₂]; exact ⟨nofun, fun e => e.elim (fun e => absurd e.1 (by omega)) fun e => absurd e.1 (by omega)⟩
  exact key rfl rfl fun _ => rfl

/-- **No event writes another value than 5 on the first place.** -/
theorem written_five {d : Discipline} {v v' : Nat} (hd : d = .synchronized ∨ d = .atomic 4 4) (hv : v' ≠ 5) (w : ((reference (Θz d)).chronicle (moving d v)).Ev) (m : Trait) (h : traitAt (reference (Θz d)) (moving d v) w = some m) : m.puts ≠ some (0, v') := by
  have key : ∀ i x, moving d v i = some x → ∀ e ∈ (reference (Θz d)).events x, e.2.puts ≠ some (0, v') := fun i x hx e he => by
    match i with
    | 0 => cases hx; rw [events_write] at he; cases List.mem_singleton.1 he; exact fun h => hv (by cases h; rfl)
    | 1 =>
      cases hx; rw [events_move hd] at he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl | rfl <;> nofun
    | _ + 2 => cases hx
  obtain ⟨x, hx, hk, -⟩ := Realization.event w
  rw [traitAt_some hx hk] at h
  cases h
  exact key _ x hx _ (List.getElem_mem hk)

/-- What the move conveys has the value `v`. -/
theorem conveyed_value {d : Discipline} {v : Nat} (hd : d = .synchronized ∨ d = .atomic 4 4) : (request₁ d).conveyed (after 2) (.content [v]) 0 = some v := by
  show Option.or none (assoc ((request₁ d).relayed (after 2).S) [v] 0) = _
  rw [relayed_one hd]; rfl

/-- **The move of a `Synchronized` leaf with another value than the written one has no justified execution** (B1.4.6–8; B8.3; P35; P36): the machine makes it, and its two events have the value 0, where the last write has put 5. -/
theorem moved_synchronized : (∃ w, Succ 0 (request₁ .synchronized) (after 2) (.content [0]) w (last .synchronized 0)) ∧ ∀ (s : Nat → Shared) (t : Trace (Θz .synchronized) Empty) rf mo, ¬ Justified (reference _) t ((reference _).graph (moving .synchronized 0) rf mo) ⟨moving .synchronized 0, s, rfl⟩ :=
  ⟨move_succeeds _ 0 (.inl rfl), fun s t rf mo => unfounded_synchronized (i := 1) (l := 0) (l' := 1) (s := s) rfl (by decide +kernel) (by decide +kernel) (conveyed_value (.inl rfl)) rfl (fun w hw => written_five (.inl rfl) (by decide) w _ hw rfl) (fun _ _ h => by cases h) t rf mo⟩

/-- **The move of an `Atomic` leaf with another value than the written one has no consistent graph** (B8.3; S2 C34.1). -/
theorem moved_atomic : (∃ w, Succ 0 (request₁ (.atomic 4 4)) (after 2) (.content [0]) w (last (.atomic 4 4) 0)) ∧ ∀ rf mo, ¬ ((reference _).graph (moving (.atomic 4 4) 0) rf mo).EventConsistent :=
  ⟨move_succeeds _ 0 (.inr rfl), fun rf mo => unfounded_atomic (i := 1) (l := 0) (l' := 1) rfl (by decide +kernel) (by decide +kernel) (conveyed_value (.inr rfl)) (by decide) (written_five (.inr rfl) (by decide)) rf mo⟩

/-! ## The same moves with the written value -/

section
variable {d : Discipline}

/-- One choice of the data: each read of a unit takes the last write before it (S2 C31). -/
abbrev G (d : Discipline) := ((reference (Θz d)).chronicle (moving d 5)).last (reference (Θz d)).bytes

theorem moved_sources (hd : d = .synchronized ∨ d = .atomic 4 4) : Sources (reference (Θz d)) (moving d 5) := by
  refine FedIn.sources (moves_listed d 5) ?_
  unfold moves
  simp only [FedIn, events_write, events_move hd]
  rcases hd with rfl | rfl <;> decide

theorem moved_consistent (hd : d = .synchronized ∨ d = .atomic 4 4) : (G d).EventConsistent ∧ (G d).FiniteCausalPast := (moved_sources hd).consistent (moving_unfolding d 5 hd)

/-- The events of the two steps, by their places. -/
theorem move_events (hd : d = .synchronized ∨ d = .atomic 4 4) : ∃ w r x : ((reference (Θz d)).chronicle (moving d 5)).Ev, ((w.1 = 0 ∧ w.2.1 = 0) ∧ traitAt (reference (Θz d)) (moving d 5) w = some (.write 0 5) ∧ (G d).ctx w = 0) ∧
    ((r.1 = 1 ∧ r.2.1 = 0) ∧ traitAt (reference (Θz d)) (moving d 5) r = some (.read 0 5) ∧ (G d).ctx r = 0) ∧ (x.1 = 1 ∧ x.2.1 = 1) ∧ traitAt (reference (Θz d)) (moving d 5) x = some (.write 1 5) := by
  have h₀ : Bears (reference (Θz d)) (moves d 5) 0 0 0 (.write 0 5) := ⟨_, .head _, rfl, by rw [events_write]; rfl⟩
  have h₁ : Bears (reference (Θz d)) (moves d 5) 1 0 0 (.read 0 5) := ⟨_, .tail _ (.head _), rfl, by rw [events_move hd]; rfl⟩
  have h₂ : Bears (reference (Θz d)) (moves d 5) 1 1 0 (.write 1 5) := ⟨_, .tail _ (.head _), rfl, by rw [events_move hd]; rfl⟩
  obtain ⟨w, hw⟩ := h₀.event (moves_listed d 5) (G d).rf (G d).mo
  obtain ⟨r, hr⟩ := h₁.event (moves_listed d 5) (G d).rf (G d).mo
  obtain ⟨x, h₃, h₄, -⟩ := h₂.event (moves_listed d 5) (G d).rf (G d).mo
  exact ⟨w, r, x, hw, hr, h₃, h₄⟩

/-- **The twin on the `Atomic` leaf** (B8.3; S2 C31, C34.1): the machine makes the same move with the value 5. Its graph is consistent, with a finite causal past; the read of the unit has a source for `rf`, which writes 5; and the write of the destination is a modification of its unit. -/
theorem carried_atomic : (∃ w, Succ 0 (request₁ (.atomic 4 4)) (after 2) (.content [5]) w (last (.atomic 4 4) 5)) ∧ ((G (.atomic 4 4)).EventConsistent ∧ (G (.atomic 4 4)).FiniteCausalPast) ∧
    (∃ r, traitAt (reference _) (moving (.atomic 4 4) 5) r = some (.read 0 5) ∧ ∃ w m, (G (.atomic 4 4)).rf w r ∧ traitAt (reference _) (moving (.atomic 4 4) 5) w = some m ∧ m.puts = some (0, 5)) ∧ ∃ x, x.1 = 1 ∧ traitAt (reference _) (moving (.atomic 4 4) 5) x = some (.write 1 5) ∧ (G (.atomic 4 4)).ModOn x 1 := by
  obtain ⟨-, r, x, -, ⟨-, hr, -⟩, ⟨hx, -⟩, hw⟩ := move_events (d := .atomic 4 4) (.inr rfl)
  exact ⟨move_succeeds _ 5 (.inr rfl), moved_consistent (.inr rfl), ⟨r, hr, atomic_source hr (by decide) (moved_consistent (.inr rfl)).1⟩, x, hx, hw, modOn_of (v := 5) hw (by decide)⟩

/-- **The twin on the `Synchronized` leaf** (B1.4.6–8; B8.3; P35; P36, `VSource`): the machine makes the same move with the value 5, and its only observation is justified. The write is an eligible source: it comes before for `hb`, and nothing acts on the leaf in between. -/
theorem carried_synchronized (t : Trace (Θz .synchronized) Empty) : (∃ w, Succ 0 (request₁ .synchronized) (after 2) (.content [5]) w (last .synchronized 5)) ∧ ((G .synchronized).EventConsistent ∧ (G .synchronized).FiniteCausalPast) ∧ Justified (reference _) t (G .synchronized) ⟨moving .synchronized 5, states .synchronized 5, rfl⟩ := by
  have hd : (Discipline.synchronized) = .synchronized ∨ Discipline.synchronized = .atomic 4 4 := .inl rfl
  refine ⟨move_succeeds _ 5 hd, moved_consistent hd, .mk fun r l v hr _ _ => .inl ?_⟩
  obtain ⟨w, r₀, -, ⟨ew, tw, cw⟩, ⟨er, tr, cr⟩, -⟩ := move_events hd
  have hU := moving_unfolding .synchronized 5 hd
  have before : ∀ {a b}, (G .synchronized).HB a b → ((reference (Θz .synchronized)).chronicle (moving .synchronized 5)).Before a b := fun h => Chronicle.trans_forward (fun hp => Chronicle.last_forward ((moved_sources hd).sound hU) (.inl (hp.elim .inl fun h => .inr (.inl h)))) h
  -- the only read
  obtain ⟨rfl, rfl, rfl⟩ : r = r₀ ∧ l = 0 ∧ v = 5 := by
    obtain ⟨x, hx, hk, -⟩ := Realization.event r
    rw [traitAt_some hx hk] at hr
    match hi : r.1, hx with
    | 0, hx =>
      cases hx
      have : ∀ k (hk : k < ((reference (Θz .synchronized)).events (.done 0 (request₀ .synchronized) .none (after 1) (after 2))).length), (((reference (Θz .synchronized)).events (.done 0 (request₀ .synchronized) .none (after 1) (after 2)))[k]).2 ≠ .read l v := by
        rw [events_write]
        intro k hk h
        match k with
        | 0 => cases h
      exact absurd (Option.some.inj hr) (this _ hk)
    | 1, hx =>
      cases hx
      have : ∀ k (hk : k < ((reference (Θz .synchronized)).events (.done 0 (request₁ .synchronized) (.content [5]) (after 2) (last .synchronized 5))).length), (((reference (Θz .synchronized)).events (.done 0 (request₁ .synchronized) (.content [5]) (after 2) (last .synchronized 5)))[k]).2 = .read l v → k = 0 ∧ l = 0 ∧ v = 5 := by
        rw [events_move hd]
        intro k hk h
        match k with
        | 0 => cases h; exact ⟨rfl, rfl, rfl⟩
        | 1 | 2 => cases h
      obtain ⟨h₁, h₂, h₃⟩ := this _ hk (Option.some.inj hr)
      exact ⟨ev_ext (hi.trans er.1.symm) (h₁.trans er.2.symm), h₂, h₃⟩
    | _ + 2, hx => cases hx
  refine ⟨w, tw, .single (.inl ?_), fun x hx hwx hxr => ?_⟩
  · exact ⟨cw.trans cr.symm, .inl (by rw [ew.1, er.1]; decide)⟩
  · -- between the two events there is none
    rcases before hwx with h | ⟨h, h'⟩ <;> rcases before hxr with g | ⟨g, g'⟩ <;> rw [ew.1] at h <;> rw [er.1] at g <;> try omega
    · obtain ⟨y, hy, hk, -⟩ := Realization.event x
      rw [← h] at hy; cases hy
      rw [events_write] at hk
      have : x.2.1 < 1 := hk
      omega

end

end Ern.Corpus.ControlFlow.Unfounded
