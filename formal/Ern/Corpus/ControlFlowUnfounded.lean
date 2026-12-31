import Ern.ControlFlow.Coherent
import Ern.Corpus.ControlFlowScripted

/-!
# Control flow corpus: the move of a leaf that the contents do not have (test module)

The contents `V` are those of the ordinary leaves. A move of a leaf of the class `Synchronized` or `Atomic` has events with the value 0 in their place (`copies`), and the correspondence of types accepts such a move (`HXfer`). The value has no source.

* `unfounded_read`: the events of such a move;
* `unfounded_synchronized`: the justification of the contents (P35; P36, `SourceOK`) refuses it, for each graph, if neither a write nor a declaration has put 0 there; `unfounded_atomic`: the clause C34.1 does, on an atomic unit;
* `moved_synchronized`, `moved_atomic`: two real moves, of a leaf that was written with 5. They succeed on the machine, and have no justified execution. They are outside of the fragment, that moves ordinary leaves only; the observation that a transport of such a leaf needs is not represented.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Unfounded

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ConcurrencyModel.Events Ern.ControlFlow Ern.Corpus.ControlFlow.Roles Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Events Ern.Corpus.ControlFlow.Scripted

section
variable {Θ : Contracts} {ρ : Realization Θ} {H : Nat → Option (Happening Θ)} {s : Nat → Shared} {i c a src a' dst l l' : Nat} {o : Obs} {st st' : Shared}

/-- **The events of the move of a leaf without content in `V`**: a read of the value 0, and its write at the destination (B3.9.1; S1 §63). -/
theorem unfounded_read (hi : H i = some (.done c (.transfer a src a' dst) o st st')) (hl : l ∈ region st.S src) (hc : corr st.S.P src dst l = some l') (hv : st.V l = none) :
    (∃ r : (ρ.chronicle H).Ev, r.1 = i ∧ traitAt ρ H r = some (.read l 0)) ∧ ∃ w : (ρ.chronicle H).Ev, w.1 = i ∧ traitAt ρ H w = some (.write l' 0) := by
  have h : ∀ m, m = .read l 0 ∨ m = .write l' 0 → m ∈ (ρ.beat c st st' (.transfer a src a' dst) o).all := fun m hm => Realization.transfer_in (Beat.mem_of (List.mem_flatMap.2 ⟨l, hl, by rw [hc, hv]; rcases hm with rfl | rfl <;> simp⟩))
  exact ⟨event_of hi (h _ (.inl rfl)), event_of hi (h _ (.inr rfl))⟩

/-- **`ContentJustified` does not accept it on a `Synchronized` leaf** (P35; P36, `SourceOK`; S2 C52), whatever the graph: an eligible source writes the value that is read, and the start gives its declared value only. -/
theorem unfounded_synchronized (hi : H i = some (.done c (.transfer a src a' dst) o st st')) (hl : l ∈ region st.S src) (hc : corr st.S.P src dst l = some l') (hv : st.V l = none) (hs : Θ.ks.SharedDiscipline l = some .synchronized) (hn : ∀ w, traitAt ρ H w ≠ some (.write l 0)) (ho : ∀ ws st, H 0 = some (.initial ws st) → (l, 0) ∉ ws) (t : Trace Θ Empty) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) :
    ¬ Justified ρ t (ρ.graph H rf mo) ⟨H, s, rfl⟩ := fun h => by
  obtain ⟨r, -, hr⟩ := (unfounded_read (ρ := ρ) hi hl hc hv).1
  rcases h.sources r l 0 hr (fun h => h.2 hs) (fun h => by have h := h.1; unfold AtomicLeaf at h; rw [hs] at h; cases h) with ⟨w, hw, -⟩ | ⟨ws, st₀, h₀, hm⟩
  · exact hn w hw
  · exact ho ws st₀ h₀ hm

/-- **The consistency of the graph does not accept it on an atomic unit** (S2 C34.1), whatever `rf` and `mo`: the source of the read writes the value that is read. -/
theorem unfounded_atomic (hi : H i = some (.done c (.transfer a src a' dst) o st st')) (hl : l ∈ region st.S src) (hc : corr st.S.P src dst l = some l') (hv : st.V l = none) (ha : OneUnit Θ l) (hn : ∀ w m, traitAt ρ H w = some m → m.puts ≠ some (l, 0)) (rf mo : (ρ.chronicle H).Ev → (ρ.chronicle H).Ev → Prop) :
    ¬ (ρ.graph H rf mo).EventConsistent := fun h => by
  obtain ⟨r, -, hr⟩ := (unfounded_read (ρ := ρ) hi hl hc hv).1
  have hacc := trait_acc (rf := rf) (mo := mo) hr
  have hro : (ρ.graph H rf mo).ReadOn r l ∧ (ρ.graph H rf mo).valR r = some 0 := by
    unfold Graph.ReadOn Graph.unitOf Graph.Reads Graph.kind? Graph.valR
    rw [hacc]
    simp [Realization.mark, ha, accOf, UKind.kind, Kind.Reads]
  obtain ⟨⟨w, hw⟩, -⟩ := h.1.2.1 r l hro.1
  obtain ⟨u, hwm, hru⟩ := h.1.1 w r hw
  cases Chronicle.unit_unique hro.1.1 hru.1
  obtain ⟨v', hv₁, hv₂⟩ := h.1.2.2 w r hw
  cases hro.2.symm.trans hv₂
  obtain ⟨tw, htw, hlw⟩ := unit_leaf hwm.1
  refine hn w tw htw ?_
  unfold Graph.valW at hv₁
  rw [trait_acc htw] at hv₁
  cases tw <;> cases hlw <;> simp [Realization.mark, ha, accOf] at hv₁ <;> subst hv₁ <;> rfl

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

/-- The state after the move. -/
def last (d : Discipline) : Shared := effect 0 (request₁ d) .none (after 2)

/-- The write, then the move. -/
def moving (d : Discipline) (i : Nat) : Option (Happening (Θz d)) := match i with
  | 0 => some (.done 0 (request₀ d) .none (after 1) (after 2))
  | 1 => some (.done 0 (request₁ d) .none (after 2) (last d))
  | _ => none

theorem kernel_steps : Doable (at4 := []) (sat := fun _ _ _ => True) (ends := dueF) (0, .write 0 0 [5], .none) (stateAt writing (origin [] blank) 1) ∧ Doable (at4 := []) (sat := fun _ _ _ => True) (ends := dueF) (0, .transfer 0 0 1 1, .none) (stateAt writing (origin [] blank) 2) := by decide +kernel

/-- The move is a success of the machine (S1 §63; B1.4.2–8), for both classes. -/
theorem move_succeeds (d : Discipline) (hd : d = .synchronized ∨ d = .atomic 4 4) : ∃ w, Succ 0 (request₁ d) (after 2) .none w (last d) := by
  refine ⟨_, rfl, ⟨kernel_steps.2.legal.2.1, ?_, fun _ _ _ => trivial, fun _ _ _ => trivial⟩, kernel_steps.2.succ.2.2.1, rfl, rfl, rfl⟩
  rcases hd with rfl | rfl <;> decide +kernel

/-- No event writes 0 on the first place. -/
theorem written_five {d : Discipline} (hd : d = .synchronized ∨ d = .atomic 4 4) (w : ((reference (Θz d)).chronicle (moving d)).Ev) (m : Trait) (h : traitAt (reference (Θz d)) (moving d) w = some m) : m.puts ≠ some (0, 0) := by
  have key : ∀ i x, moving d i = some x → ∀ e ∈ (reference (Θz d)).events x, e.2.puts ≠ some (0, 0) := fun i x hx => by
    match i with
    | 0 => cases hx; rcases hd with rfl | rfl <;> decide +kernel
    | 1 => cases hx; rcases hd with rfl | rfl <;> decide +kernel
    | _ + 2 => cases hx
  obtain ⟨x, hx, hk, -⟩ := Realization.event w
  rw [traitAt_some hx hk] at h
  cases h
  exact key _ x hx _ (List.getElem_mem hk)

/-- **The move of a `Synchronized` leaf has no justified execution** (B1.4.6–8; P35; P36): the machine makes it, and its two events have the value 0, where the last write has put 5. -/
theorem moved_synchronized : (∃ w, Succ 0 (request₁ .synchronized) (after 2) .none w (last .synchronized)) ∧ ∀ (s : Nat → Shared) (t : Trace (Θz .synchronized) Empty) rf mo, ¬ Justified (reference _) t ((reference _).graph (moving .synchronized) rf mo) ⟨moving .synchronized, s, rfl⟩ :=
  ⟨move_succeeds _ (.inl rfl), fun s t rf mo => unfounded_synchronized (i := 1) (l := 0) (l' := 1) (s := s) rfl (by decide +kernel) (by decide +kernel) rfl rfl (fun w hw => written_five (.inl rfl) w _ hw rfl) (fun _ _ h => by cases h) t rf mo⟩

/-- **The move of an `Atomic` leaf has no consistent graph** (S2 C34.1). -/
theorem moved_atomic : (∃ w, Succ 0 (request₁ (.atomic 4 4)) (after 2) .none w (last (.atomic 4 4))) ∧ ∀ rf mo, ¬ ((reference _).graph (moving (.atomic 4 4)) rf mo).EventConsistent :=
  ⟨move_succeeds _ (.inr rfl), fun rf mo => unfounded_atomic (i := 1) (l := 0) (l' := 1) rfl (by decide +kernel) (by decide +kernel) rfl (by decide) (written_five (.inr rfl)) rf mo⟩

end Ern.Corpus.ControlFlow.Unfounded
