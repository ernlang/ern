import Ern.Corpus.ControlFlowContrasts
import Ern.Corpus.ControlFlowDerive

/-!
# Verdicts of the static judgment: classes of leaves, types and termination duties (B1.4.6–8, B3.3.2, B3.6.3, B3.7.3)

Each refusal is a source whose execution, or whose request in every state, is illegal. A variation is accepted.

* `atomic_read_through_observed_route`: an ordinary read of an Atomic leaf needs `Modify`, exercisable by its route (S2 C42);
* `atomic_unit`: an operation on an Atomic leaf needs a `SharedMutable` leaf with a physical size (S1 §68.1; S2 C37.3, C38);
* `transfer_across_types`: the leaves of an O4 correspond by their positions (S1 §63.2; B3.9.1);
* `observed_duty`: the duty of an observed value is not that of the contents written before (B1.4.6–8, B3.7.3);
* `duty_overwritten`: a write says what becomes of the duty of the content that it overwrites (B3.3.2, B3.7.3).

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Tag

/-- Four places of one leaf; the place 1 is of the class Atomic. -/
abbrev four₁ : UnitShape := [(none, 0), (none, 1), (none, 0), (none, 0)]
def rules₁ : Rules := { entryRules four₁ with
  ty := fun _ => 0, atomic := (· == 1), shared := (· == 1), sized := (· == 1) }

section
variable {Θ : Contracts}

abbrev op₁ (h : Head Θ Empty) (x : Option Nat := none) : Plan Θ Empty := .op h x .skip .skip
abbrev set₁ (d v : Nat) : Plan Θ Empty := op₁ (.write (.var d) (.lit (.data [v])))
abbrev get₁ (d : Nat) : Plan Θ Empty := op₁ (.readV (.var d))
abbrev der₁ (d x : Nat) (m : Mode) : Plan Θ Empty := op₁ (.derive (.var d) m) (some x)
abbrev rel₁ (x : Nat) : Plan Θ Empty := op₁ (.release (.var x))
abbrev seq₁ : List (Plan Θ Empty) → Plan Θ Empty
  | [] => .skip
  | [p] => p
  | p :: ps => .seq p (seq₁ ps)

/-- A frame of four places with the names of their indices. The provider is initialized before the plan. -/
def prog₁ (p : Plan Θ Empty) : Program Θ Empty where
  statics := []
  initV := fun _ => none
  locals := List.replicate 4 (none, 0)
  entryEnv := fun n => if n < 4 then some (.desig n n) else none
  entry := .seq (set₁ 0 1) p

end

/-! ## The regime of an ordinary access -/

/-- The exclusive alias 20 of the Atomic leaf 1 is stored in 2. `mid` observes the place 2 or not, and the read goes through 2. -/
def stored₁ (mid fin : List (Plan (wΘ [1]) Empty)) : Plan (wΘ [1]) Empty :=
  seq₁ ([set₁ 1 1, der₁ 1 20 .modify, op₁ (.install (.var 20) (.var 2))] ++ mid ++ [get₁ 20] ++ fin ++ [rel₁ 20])
abbrev watched₁ : Plan (wΘ [1]) Empty := stored₁ [der₁ 2 21 .observe] [get₁ 21, rel₁ 21]
abbrev unwatched₁ : Plan (wΘ [1]) Empty := stored₁ [] []

def viaTwo (p : Plan (wΘ [1]) Empty) : Decls := entryDecl four₁ [] [] (p.heads.zipIdx.filterMap fun h => match h.1 with
  | some (.readV (.var 20)) | some (.release (.var 20)) => some (h.2, [2])
  | _ => none)

def sched₁ (p : Plan (wΘ [1]) Empty) (n : Nat) : List (Nat × Obs) :=
  solo (prog₁ p) 0 60 (prog₁ p).init (List.replicate n .none)
def at₁ (p : Plan (wΘ [1]) Empty) (n : Nat) : Config (Ctl (wΘ [1]) Empty) := after (prog₁ p) (prog₁ p).init (sched₁ p n)

/-- The unmet obligations of the source `p`. -/
def left₁ {Θ : Contracts} (Γ : Decls) (G : Rules) (p : Plan Θ Empty) : Option (Except Cause (List (SCur × Clause))) :=
  (judge Γ G 3000 p).map fun r => r.map fun l => l.map fun x => (x.1.cur, x.2)

/-- The observation 21 of the place 2 is active at the read: the route is exercisable in `Observe` only. The execution reaches the
read, whose kernel conditions hold, and it is illegal (S2 C42). Without this observation the read is legal. -/
theorem atomic_read_through_observed_route :
    left₁ (viaTwo watched₁) rules₁ watched₁ = some (.ok [(.run 17, .regime)]) ∧
    Runs (prog₁ watched₁) .typed (prog₁ watched₁).init (sched₁ watched₁ 6) ∧
    (((at₁ watched₁ 6).Q 0).bind (request (prog₁ watched₁)) = some (.core (.readV 4 1))) ∧
    Read3Pre ((at₁ watched₁ 6).st.S.view 0) 4 (region (at₁ watched₁ 6).st.S 1) ∧
    ¬ Legal 0 (.readV 4 1 : Demand (wΘ [1])) (at₁ watched₁ 6).st ∧
    left₁ (viaTwo unwatched₁) rules₁ unwatched₁ = some (.ok []) ∧
    (((at₁ unwatched₁ 5).Q 0).bind (request (prog₁ unwatched₁)) = some (.core (.readV 4 1))) ∧
    Legal 0 (.readV 4 1 : Demand (wΘ [1])) (at₁ unwatched₁ 5).st := by
  have hn : ¬ ExclusiveOK (Θ := wΘ [1]) (at₁ watched₁ 6).st.S 0 4 (region (at₁ watched₁ 6).st.S 1) := by decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, rfl, ?_, fun h => hn h.2.2.2.2.1, by decide +kernel,
    rfl, legal_of_checks rfl (by decide +kernel) (by decide +kernel)⟩
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ## Atomic units -/

/-- The test contracts, where the leaf 1 has the discipline `Atomic(0, 4)`. -/
def Θz : Contracts :=
  { wΘ [1] with ks := { (wΘ [1]).ks with SharedDiscipline := fun l => if l = 1 then some (.atomic 0 4) else none } }

/-- The place 1 is written, then observed. -/
def glance₁ {Θ : Contracts} : Plan Θ Empty := .seq (set₁ 1 1) (op₁ (.observe (.var 1) .seqCst) (some 30))

/-- An Atomic leaf without a physical size admits no atomic operation in any state (S2 C38). The judgment refuses it when no size
is declared, and when the leaf is not declared `SharedMutable`. -/
theorem atomic_unit :
    left₁ (entryDecl four₁) { rules₁ with sized := fun _ => false } (glance₁ (Θ := Θz)) = some (.ok [(.run 4, .regime)]) ∧
    left₁ (entryDecl four₁) { rules₁ with shared := fun _ => false } (glance₁ (Θ := Θz)) = some (.ok [(.run 4, .regime)]) ∧
    (∀ (c a : Nat) (o : MemOrder) (st : Shared), region st.S 1 = [1] → ¬ Legal c (.observe a 1 o : Demand Θz) st) ∧
    left₁ (entryDecl four₁) rules₁ (glance₁ (Θ := wΘ [1])) = some (.ok []) := by
  refine ⟨by decide +kernel, by decide +kernel, fun c a o st hr h => ?_, by decide +kernel⟩
  have h₁ := h.1
  simp only [KPre, hr, unitOf, OptP] at h₁
  exact h₁.nonzero ⟨4, rfl⟩

/-! ## The types of an O4 -/

/-- Two trees of one shape: 1 → (2 → 4, 3 → 5) and 6 → (7 → 10, 8 → 9). The leaves 5 and 10 are of the kind 1. -/
def crossed₂ : UnitShape := [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (some 2, 0), (some 3, 1),
  (none, 0), (some 6, 0), (some 6, 0), (some 8, 0), (some 7, 1)]
/-- The same trees, where the leaves 5 and 9 correspond. -/
def straight₂ : UnitShape := [(none, 0), (none, 0), (some 1, 0), (some 1, 0), (some 2, 0), (some 3, 1),
  (none, 0), (some 6, 0), (some 6, 0), (some 7, 0), (some 8, 1)]

def placesOf₂ (s : UnitShape) : List Place := s.map fun x => { parent := x.1, owner := .frame 0, kind := x.2 }
def tyOf (s : UnitShape) (l : Nat) : Nat := ((s[l]?).map (·.2)).getD 0

/-- A leaf of the type 1 admits only the numbers below 10. -/
def Θt (s : UnitShape) : Contracts :=
  { wΘ [] with
    Valid := fun l v => v < if tyOf s l = 1 then 10 else 100
    ty := tyOf s
    ty_law := fun l l' h _ => ⟨by simp only [show tyOf s l = tyOf s l' from h], Iff.rfl⟩ }
def rulesT (s : UnitShape) : Rules :=
  { entryRules s with valid := fun t v => decide (v < if t = 1 then 10 else 100), stores := fun t => decide (t ≠ 1) }

/-- The leaf 4 receives 50, then the place 1 goes to the place 6. -/
def shift₂ {Θ : Contracts} : Plan Θ Empty :=
  .seq (set₁ 4 50) (.seq (set₁ 5 1) (op₁ (.transfer (.var 1) (.var 6))))

/-- Two shapes whose lists of types are the same and whose corresponding leaves have two types: the leaf 10 would receive 50,
which is not valid for its type, and `HXfer` is false (B3.9.1). -/
theorem transfer_across_types :
    left₁ (entryDecl crossed₂) (rulesT crossed₂) (shift₂ (Θ := Θt crossed₂)) = some (.ok [(.run 8, .type)]) ∧
    corr (placesOf₂ crossed₂) 1 6 4 = some 10 ∧ (Θt crossed₂).Valid 4 50 ∧ ¬ (Θt crossed₂).Valid 10 50 ∧
    ¬ HXfer (Θt crossed₂) (placesOf₂ crossed₂) 1 6 ∧
    left₁ (entryDecl straight₂) (rulesT straight₂) (shift₂ (Θ := Θt straight₂)) = some (.ok []) ∧
    HXfer (Θt straight₂) (placesOf₂ straight₂) 1 6 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, ?_, ?_, by decide +kernel, ?_⟩
  · show 50 < _; decide
  · show ¬ 50 < _; decide
  · intro h; have := h 4 (by decide +kernel); revert this; show ¬ _; decide +kernel
  · decide +kernel

/-! ## Termination duties -/

/-- No place ends while one of its leaves contains 40. -/
def due40 : EndPoint → EndPart → Boundary → Prop
  | _, .place _ ls, _ => ∀ l ∈ ls, l.2 ≠ some 40
  | _, .authority _, _ => True

instance (e : EndPoint) (p : EndPart) (k : Boundary) : Decidable (due40 e p k) := by unfold due40; split <;> infer_instance

abbrev Θo : Contracts := capΘ [1] (fun _ _ _ => True) due40
def rules₄₀ : Rules := { rules₁ with owes := fun _ v => decide (v = 40), mayOwe := fun _ => true }

/-- After an observation of the Atomic leaf 1, `e` is written in the place 2, which ends. -/
def copyOf (e : Opd) : Plan Θo Empty :=
  .seq (set₁ 1 1) (.seq (op₁ (.observe (.var 1) .seqCst) (some 20)) (.seq (op₁ (.write (.var 2) e)) (op₁ (.endV (.var 2)))))

/-- The O6, two writes, the observation of `v`, then the write in the place 2. -/
def seen₁ (e : Opd) (v : Nat) : List (Nat × Obs) :=
  solo (prog₁ (copyOf e)) 0 60 (prog₁ (copyOf e)).init [.none, .none, .none, .val v, .none]
def atO (e : Opd) (v : Nat) : Config (Ctl Θo Empty) := after (prog₁ (copyOf e)) (prog₁ (copyOf e)).init (seen₁ e v)

/-- The observation may give 40, although 1 was written: the end of the copy is then illegal (B3.7.3). A constant without duty is
accepted. -/
theorem observed_duty :
    left₁ (entryDecl four₁) rules₄₀ (copyOf (.var 20)) = some (.ok [(.run 12, .duty)]) ∧
    (∀ v ∈ [40, 1], Runs (prog₁ (copyOf (.var 20))) .typed (prog₁ (copyOf (.var 20))).init (seen₁ (.var 20) v) ∧
      ((atO (.var 20) v).Q 0).bind (request (prog₁ (copyOf (.var 20)))) = some (.core (.endV 2))) ∧
    EndUsePre Θo.ks.toK ((atO (.var 20) 40).st.S.view 0) 2 ∧
    ¬ Legal 0 (.endV 2 : Demand Θo) (atO (.var 20) 40).st ∧ Legal 0 (.endV 2 : Demand Θo) (atO (.var 20) 1).st ∧
    left₁ (entryDecl four₁) rules₄₀ (copyOf (.lit (.data [1]))) = some (.ok []) ∧
    Legal 0 (.endV 2 : Demand Θo) (atO (.lit (.data [1])) 40).st := by
  refine ⟨by decide +kernel, ?_, by decide +kernel, fun h => ?_, legal_of_checks rfl (by decide +kernel) (by decide +kernel),
    by decide +kernel, legal_of_checks rfl (by decide +kernel) (by decide +kernel)⟩
  · intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl <;> exact ⟨by decide +kernel, rfl⟩
  · have h₂ := h.2.2 2 (by decide +kernel) (.inl (by decide +kernel))
    revert h₂; decide +kernel

/-- The content 40, whose duty is due, is overwritten by 5, then the place ends. The second write is at the position 5. -/
def overwritten : Plan Θo Empty := .seq (set₁ 2 40) (.seq (set₁ 2 5) (op₁ (.endV (.var 2))))

/-- Without a declaration the write is refused: it would drop the duty without a discharge (B3.7.3). Declared as a discharge it is
accepted, and so is the end. Declared as a write that keeps the duty, it is accepted and the end is refused. -/
theorem duty_overwritten :
    left₁ (entryDecl four₁) rules₄₀ overwritten = some (.ok [(.run 5, .duty)]) ∧
    left₁ (entryDecl four₁) { rules₄₀ with settles := fun i => if i = 5 then some true else none } overwritten = some (.ok []) ∧
    left₁ (entryDecl four₁) { rules₄₀ with settles := fun i => if i = 5 then some false else none } overwritten =
      some (.ok [(.run 8, .duty)]) := by decide +kernel

end Ern.Corpus.ControlFlow
