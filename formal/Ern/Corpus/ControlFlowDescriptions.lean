import Ern.Corpus.ControlFlowScenes
import Ern.ControlFlow.Description

/-!
# Control flow corpus: the comparison of public descriptions (test module)

`specs/ERN_Control_Flow_Specification_v0.1.md`, B6.12.1–2 and B6.13.1:

* `renamed_alike`: the description of a function whose roles have other names, with a private layout and a code that the description does not mention;
* `each_group_counts`: one variant for each group, which differs from the first description by this group only, and is not alike;
* `external_fixed`: an external identity is not renamed;
* `absent_same_position`: two malformed descriptions whose absent roles have the same position. Their canonical forms are equal, and no renaming relates them: the formation has to come first;
* `wrong_kind_refused`, `unknown_code_refused`: a reference with another kind, and a code that is not declared.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.ControlFlow.Descriptions

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Scenes

/-- The codes of the witnesses: 0 is a relation on two places, 1 and 2 are on one place, 3 is on an authority and a place, and 4 on a place and a context. The external identity 7 is a place, 8 is an authority. -/
def lexicon : Lexicon where
  arity
    | 0 => some [.place, .place]
    | 1 | 2 => some [.place]
    | 3 => some [.authority, .place]
    | 4 => some [.place, .context]
    | _ => none
  external
    | 7 => some .place
    | 8 => some .authority
    | 9 => some .place
    | _ => none

/-- A description whose roles are `a` (the environment), `b` (an argument), `d` (the destination) and `x` (the authority that the environment holds): one relation in each group. -/
def named (a b d x : Nat) : Description where
  sig := { params := [⟨.modify, pair⟩, ⟨.observe, leaf⟩], result := some leaf }
  roles := [(a, .place), (b, .place), (d, .place), (x, .authority)]
  prepares := [⟨1, [.role b]⟩]
  relations := [⟨0, [.role a, .role b]⟩]
  requires := [⟨3, [.role x, .fixed 7]⟩]
  depends := [⟨3, [.role x, .role a]⟩]
  effects := [⟨1, [.role a]⟩, ⟨2, [.role d]⟩]
  owes := [⟨1, [.role a]⟩]
  stops := [⟨2, [.role b]⟩]
  returns := [{ reply := .returned, relates := [⟨0, [.role d, .role b]⟩], duties := [⟨1, [.role a]⟩], leaves := [⟨3, [.role x, .role d]⟩] }]
  waits := [⟨2, [.role a]⟩]
  eligible := { transferable := [true, false], shareable := [false, false] }

/-- **Two descriptions that differ by the names of their roles only** (B6.13.1). -/
theorem renamed_alike : (named 1 2 3 4).Alike lexicon (named 30 5 9 2) := by decide +kernel

/-- The renaming that `alike_iff` gives is a bijection of the declared roles, on every occurrence. -/
theorem renamed_bijection : ∃ f g : Nat → Nat, (named 1 2 3 4).rename f = named 30 5 9 2 ∧ (named 30 5 9 2).rename g = named 1 2 3 4 ∧ (∀ n ∈ [1, 2, 3, 4], f n ∈ [30, 5, 9, 2] ∧ g (f n) = n) ∧ ∀ n ∈ [30, 5, 9, 2], g n ∈ [1, 2, 3, 4] ∧ f (g n) = n :=
  (Description.alike_iff renamed_alike.1 renamed_alike.2.1).1 renamed_alike

abbrev base : Description := named 1 2 3 4

/-- One variant for each group (B4.3; B6.12.1): the types and the shapes, the mode of the receiver, the preparation, the relations of the parameters with their order, the provider of a requirement, a dependence, an effect, what a prefix owes, a stop, a returning alternative, its duty, its bound, a wait, the
completion, Transferability and Shareability. -/
def variants : List Description :=
  [{ base with sig := { base.sig with result := some pair } }, { base with sig := { base.sig with params := [⟨.observe, pair⟩, ⟨.observe, leaf⟩] } }, { base with prepares := [] }, { base with relations := [⟨0, [.role 2, .role 1]⟩] }, { base with requires := [⟨3, [.role 4, .fixed 9]⟩] },
    { base with depends := [⟨3, [.role 4, .role 2]⟩] }, { base with effects := [⟨1, [.role 1]⟩] }, { base with owes := [⟨2, [.role 1]⟩] }, { base with stops := [] }, { base with returns := [{ reply := .returned, relates := [⟨0, [.role 3, .role 1]⟩], duties := [⟨1, [.role 1]⟩], leaves := [⟨3, [.role 4, .role 3]⟩] }] },
    { base with returns := [{ reply := .returned, relates := [⟨0, [.role 3, .role 2]⟩], leaves := [⟨3, [.role 4, .role 3]⟩] }] }, { base with returns := [{ reply := .returned, relates := [⟨0, [.role 3, .role 2]⟩], duties := [⟨1, [.role 1]⟩] }] }, { base with waits := [] },
    { base with eligible := { base.eligible with completes := true } }, { base with eligible := { base.eligible with transferable := [true, true] } }, { base with eligible := { base.eligible with shareable := [true, false] } }]

/-- **Each group counts**: every variant is formed, and none is alike. -/
theorem each_group_counts : ∀ d ∈ variants, d.Formed lexicon ∧ ¬ base.Alike lexicon d := by decide +kernel

/-- An external identity is the same on both sides: two providers of the same kind are not exchanged (B6.13.1). -/
theorem external_fixed : ¬ ∃ f : Nat → Nat, base.rename f = { base with requires := [⟨3, [.role 4, .fixed 9]⟩] } := by
  rintro ⟨f, h⟩
  have := congrArg (fun d => d.requires.map (·.refs)) h
  simp [Description.rename, named, Relation.rename, Mention.rename] at this

/-! ## The formation comes first (B6.13.1) -/

/-- Two roles that are not declared, named twice or not. -/
def absent (x y : Nat) : Description := { sig := {}, relations := [⟨0, [.role x, .role y]⟩] }

/-- **Two absent roles have the same position** in both descriptions, so the canonical forms are equal. Both are malformed, no comparison is done, and no renaming that keeps the roles distinct relates them. -/
theorem absent_same_position : (absent 5 6).canon = (absent 5 5).canon ∧ ¬ (absent 5 6).Formed lexicon ∧ ¬ (absent 5 5).Formed lexicon ∧ ¬ (absent 5 6).Alike lexicon (absent 5 5) ∧
    ¬ ∃ f : Nat → Nat, (f 5 = f 6 → (5 : Nat) = 6) ∧ (absent 5 6).rename f = absent 5 5 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨f, hf, h⟩
  simp only [Description.rename, absent, Relation.rename, Mention.rename, List.map_cons, List.map_nil, Description.mk.injEq, List.cons.injEq, Relation.mk.injEq, Mention.role.injEq, and_true, true_and] at h
  exact absurd (hf (h.1.trans h.2.symm)) (by decide)

/-- A reference whose role has another kind than the one that the code asks. -/
theorem wrong_kind_refused : ¬ ({ base with requires := [⟨3, [.role 1, .fixed 7]⟩] } : Description).Formed lexicon := by decide +kernel

theorem unknown_code_refused : ¬ ({ base with waits := [⟨12, [.role 1]⟩] } : Description).Formed lexicon := by decide +kernel

/-- An external identity that is not in the vocabulary, or that has another kind. -/
theorem unknown_external_refused : ¬ ({ base with requires := [⟨3, [.role 4, .fixed 6]⟩] } : Description).Formed lexicon ∧ ¬ ({ base with requires := [⟨3, [.role 4, .fixed 8]⟩] } : Description).Formed lexicon := by decide +kernel

end Ern.Corpus.ControlFlow.Descriptions
