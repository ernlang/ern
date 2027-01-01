import Ern.Corpus.ControlFlowEnvironments

/-!
# Control flow corpus: the resolution of the captures (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.2.1–3. The names are resolved: `x` is the declaration 7, which two activations have introduced, `y` the declaration 5, `items` the declaration 9, and `g` a designation of code.

* `twice_*`: the two instances of `x` are two captures, one repeated reference is one capture, and a renaming that reverses the order of the identifiers keeps the order of the captures;
* `repeated_*`: a catalogue with two entries for one instance is refused; its schema would acquire the instance twice;
* `refusal_*`: each refusal alone;
* `lent_later`: a resolved site whose first request is illegal, which is no refusal of the resolution.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Captures

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.ControlFlow.Scenes

abbrev x₁ : Binding := ⟨7, 1⟩
abbrev x₂ : Binding := ⟨7, 2⟩
abbrev y : Binding := ⟨5, 2⟩
abbrev items : Binding := ⟨9, 2⟩
abbrev g : Binding := ⟨2, 0⟩

/-- The whole binding, which the name `n` designates. -/
def whole (n : Nat) (copies : Bool := true) : Projection := ⟨[], .var n, copies⟩

/-- The catalogue, in the order of the declarations of the resolved program. `y` has two parts, and no copy. -/
def known : List Outer := [⟨x₁, .data, [whole 3]⟩, ⟨x₂, .data, [whole 4]⟩, ⟨y, .data, [whole 6 false, ⟨[0], .var 7, false⟩, ⟨[1], .var 8, false⟩]⟩, ⟨g, .code, []⟩]

abbrev See (b : Binding) (p : List Nat := []) : Occurrence := ⟨b, p, .observe⟩
abbrev InitK := Initializer Θk Empty

/-! ## The order, the repetitions and the names -/

/-- **Two activations of one declaration are two captures** (B6.2.1): by default the body observes both, in the order of the catalogue, whatever the order of the references. -/
theorem twice_captured : resolve (Θ := Θk) (X := Empty) known [] [See x₂, See x₁] = some [.implied x₁, .implied x₂] := rfl

/-- **A repetition of the body duplicates no capture** (B6.2.3). -/
theorem twice_repeated : resolve (Θ := Θk) (X := Empty) known [] [See x₂, See x₁, See x₂, See x₂, See x₁] = some [.implied x₁, .implied x₂] := rfl

/-- The explicit initializers come first, in the written order; the reference to `x₁` that one of them satisfies gives no other capture. -/
theorem twice_written : resolve known [.named .move y [1], .named .lend x₁ []] [See x₂, ⟨x₁, [], .modify⟩, See x₁, ⟨y, [1], .own⟩] = some [.written (.named .move y [1] : InitK), .written (.named .lend x₁ []), .implied x₂] := rfl

/-- The exchange of the declarations 7 and 5, and of the activations 1 and 2: it reverses the numeric order of the three data bindings. -/
def exchanged (b : Binding) : Binding := ⟨if b.decl = 7 then 5 else if b.decl = 5 then 7 else b.decl, if b.act = 1 then 2 else if b.act = 2 then 1 else b.act⟩

theorem exchanged_injective : ∀ a b, exchanged a = exchanged b → a = b := by
  rintro ⟨d, a⟩ ⟨d', a'⟩ h
  simp only [exchanged, Binding.mk.injEq] at h ⊢
  obtain ⟨h₁, h₂⟩ := h
  constructor
  · split at h₁ <;> split at h₁ <;> (try split at h₁) <;> (try split at h₁) <;> omega
  · split at h₂ <;> split at h₂ <;> (try split at h₂) <;> (try split at h₂) <;> omega

/-- **The order is that of the catalogue, not that of the identifiers** (B6.2.2): after this renaming, the captures are the renamed ones, in the same order. Sorted by identifier, the first capture would not be the same one. -/
theorem twice_renamed : captures (known.map (·.rename exchanged)) ([] : List InitK) ([See x₂, See x₁, See y].map (·.rename exchanged)) = [.implied ⟨5, 2⟩, .implied ⟨5, 1⟩, .implied ⟨7, 1⟩] := by
  rw [show ([] : List InitK) = ([] : List InitK).map (·.rename exchanged) from rfl, captures_rename exchanged_injective]; rfl

/-! ## A catalogue that is not formed -/

/-- **Two entries for one instance** (B6.2.1): refused. -/
theorem repeated_refused : resolve (Θ := Θk) (X := Empty) (known ++ [⟨x₁, .data, [whole 3]⟩]) [] [See x₁] = none := rfl

/-- What a traversal of this catalogue would do: two captures of `x₁`, hence two acquisitions of one instance. -/
theorem repeated_twice : captures (Θ := Θk) (X := Empty) (known ++ [⟨x₁, .data, [whole 3]⟩]) [] [See x₁] = [.implied x₁, .implied x₁] := rfl

/-! ## The refusals (B6.2.1–3) -/

/-- The body modifies `x₁`, with no explicit access; with a `&x₁` only, which does not satisfy this use; with a `&mut x₁`. -/
theorem refusal_unmodified : refusals known ([] : List InitK) [⟨x₁, [], .modify⟩] = [.unmodified x₁] ∧ refusals known [(.named .share x₁ [] : InitK)] [⟨x₁, [], .modify⟩] = [.unmodified x₁] ∧
    refusals known [(.named .lend x₁ [] : InitK)] [⟨x₁, [], .modify⟩] = [] := ⟨rfl, rfl, rfl⟩

/-- The body consumes `x₁`, with a `&mut x₁` only; with a transfer. -/
theorem refusal_unowned : refusals known [(.named .lend x₁ [] : InitK)] [⟨x₁, [], .own⟩] = [.unowned x₁] ∧ refusals known [(.named .move x₁ [] : InitK)] [⟨x₁, [], .own⟩] = [] := ⟨rfl, rfl⟩

/-- A copy that the contract of the binding does not allow. -/
theorem refusal_uncopied : refusals known [(.named .copy y [] : InitK)] [] = [.uncopied y []] ∧ refusals known [(.named .copy x₁ [] : InitK)] [] = [] := ⟨rfl, rfl⟩

/-- **Three different ones** (B6.2.1): a data binding that the catalogue does not have, a name of another sort, and a projection out of the domain. None gives a field: there is no designation to take by default. -/
theorem refusal_unresolved : refusals known ([] : List InitK) [See items] = [.absent items] ∧ refusals known ([] : List InitK) [See g] = [.missorted g] ∧ refusals known [(.named .share y [2] : InitK)] [] = [.outside y [2]] ∧
    designation known items [] = none ∧ designation known g [] = none ∧ designation known y [2] = none := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A capture of one part does not satisfy a reference to the other one, which has the default capture (B6.2.3). -/
theorem refusal_apart : resolve known [(.named .share y [0] : InitK)] [See y [0], See y [1]] = some [.written (.named .share y [0]), .implied y] := rfl

/-! ## The expressions of the body and those of the initializers (B6.2.3) -/

/-- `items[next()]` in the body refers to `items` only: its capture evaluates nothing when the function value is created. -/
theorem items_implied {cell : Cell} {x : Field Θk Empty} (h : (Capture.implied items : Capture Θk Empty).field [⟨items, .data, [whole 9]⟩] cell = some x) : x.eval = .skip ∧ x.takes = .share (.var 9) cell.held := by
  cases h; exact ⟨rfl, rfl⟩

/-- `&items[next()]`, as an explicit initializer, evaluates `next()` there, at the position of its field. -/
theorem items_computed {next : PlanK} {cell : Cell} {x : Field Θk Empty} (h : (Capture.written (.computed .share next (.var 30)) : Capture Θk Empty).field [] cell = some x) : x.eval = next ∧ x.takes = .share (.var 30) cell.held := by
  cases h; exact ⟨rfl, rfl⟩

/-! ## The literal of a schema, on an execution -/

/-- The environment of a body that observes both instances of `x`, on the places 3 and 4. The observed instances are read through it. -/
def pairing : Literal Θk Empty where
  id := 3
  shape := pair
  fields := [{ takes := .share (.var 3) 60, part := 1, into := .var 6 }, { takes := .share (.var 4) 61, part := 2, into := .var 7 }]

theorem pairing_captured : Captured known [] [See x₂, See x₁, See x₁] pairing := ⟨rfl, .cons (cell := ⟨1, .var 6, 60, 0⟩) rfl (.cons (cell := ⟨2, .var 7, 61, 0⟩) rfl .nil)⟩

/-- The two instances, on two places. -/
theorem pairing_instances {env : Env} (h : ∀ x ∈ [(3, 3), (4, 4), (6, 5), (7, 6), (8, 7)], env x.1 = some (.desig 9 x.2)) :
    Instances (known.take 2) env fun b _ => if b = x₁ then 3 else 4 := by
  refine ⟨fun e he hd p t ht => ?_, fun e he e' he' _ _ h => ?_⟩
  · simp only [known, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> (have hm := List.mem_of_find?_eq_some ht; rw [List.mem_singleton.1 hm])
    · exact ⟨9, h (3, 3) (by decide)⟩
    · exact ⟨9, h (4, 4) (by decide)⟩
  · simp only [known, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false] at he he'
    rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> first | rfl | exact absurd h (by decide)

/-- The entry builds it, with a `Modify` on the place 3 still held as `50`, or not. -/
def paired (held : Bool) : Program Θk Empty := scene [leaf, leaf, pair] [] (steps [once (.write (.var 3) (datum 5)), once (.write (.var 4) (datum 7)), if held then once (.derive (.var 3) .modify) (some 50) else .skip, pairing.plan,
  once (.follow (.var 6) leaf) (some 45), once (.readV (.var 45)) (some 46), once (.follow (.var 7) leaf) (some 47), once (.readV (.var 47)) (some 48)])

/-- One acquisition for each instance, in the order of the captures; then the reads through the stored authorities. -/
theorem paired_reads (m : Mach) : Walked (paired false) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 3 3 .observe, .derive 4 4 .observe, .install 6 6, .install 7 7, .read 5 6, .read 6 3, .read 5 7, .read 7 4, .exit]
    fun σ => standing σ = some (.completed, [0], 0) ∧ [46, 48].map (seenAt σ) = [some (.data [5]), some (.data [7])] := by
  refine walked 51 [] ?_
  decide +kernel

/-- **A resolved site can still ask for an illegal request** (B6.2.2): the first O1 is refused by S1 §60.2, because of the authority 50. The resolution has refused nothing. -/
theorem lent_later (m : Mach) : Walked (paired true) m [.enter [] 8, .write 0 0 [0], .write 2 2 [0], .write 3 3 [5], .write 4 4 [7], .derive 3 3 .modify] (Refuses (paired true) (.derive 3 3 .observe) (60, 2, 3)) := by
  refine walked 22 [] ?_
  decide +kernel

end Ern.Corpus.ControlFlow.Captures
