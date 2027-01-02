import Ern.Corpus.TypeSystemContracts
import Ern.Corpus.TypeSystemScenes
import Ern.Corpus.TypeSystemSummaries
import Ern.TypeSystem.Uses

/-!
# Type system corpus: the end class of a stored access (test module)

`specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, TS-036 to TS-038 and TS-041.

* `class_of_field`: the class of a pointer field of a structure, from the contract of this structure;
* `selection_class`, `tool_class`, `tagged_class`, `probe_class`: the cases of TS-036. The class of `Tagged[B]` is stated for every `B`, so for a file;
* `priority`: a type that permits the residual and that also declares the part endable has the residual (TS-037; S3 B3.5.1);
* `guard_class`: a pointer that a protocol covers, or whose coverage is unknown or not declared, has no ordinary residual (TS-041);
* `invariants_justified`: the declared invariants of these cases read what their scopes say;
* `tool_released`: on both machines, the O3 of `sel.target` in a `Tool` leaves the duty of `log` where it is; `whole_ends`: the same O3 takes the whole use away, and the O4 of the kernel stays legal.

This is a test module: no model module imports it.
-/

namespace Ern.Corpus.TypeSystem.EndClasses

open Ern.MemoryModel Ern.MemoryModel.Access Ern.ConcurrencyModel Ern.ControlFlow Ern.TypeSystem Ern.Corpus.ControlFlow Ern.Corpus.ControlFlow.Scenes Ern.Corpus.ControlFlow.Points Ern.Corpus.ControlFlow.Paths Ern.Corpus.TypeSystem.Scenes

abbrev transform : Ty := .app 0 .nil
abbrev pointer : Ty := .ptr .modify transform

/-- `self.target.x >= 0.0` (TS-036): an access is stored in the pointer field of rank 0, and the field `x` of what it designates has one of the codes that stand for the nonnegative data. -/
def nonnegX : Inv := { scope := .paths [[.part 0, .deref, .part 0]], holds := fun at_ st => ∀ l, at_ [0] l → ∃ a r v, HeldBy st.S a l ∧ region st.S r = st.S.flat.afp a ∧ st.V (r + 1) = some v ∧ v < 15 }

/-- An invariant that receives the whole value: the two fields are initialized together. -/
def together : Inv := { scope := .whole, holds := fun at_ st => ∀ l l', at_ [0] l → at_ [1] l' → (st.S.I l = .init ↔ st.S.I l' = .init) }

/-- The declarations of the cases, by their positions. -/
def decls : List Decl :=
  [ { body := .struct [("x", .prim .f32), ("y", .prim .f32)] },                                                                        -- 0 `Transform`
    { body := .struct [("target", pointer), ("locked", .prim .bool)] },                                                                -- 1 `Selection`
    { body := .struct [("fd", .prim .i32)], duty := true, proto := some .whole },                                                      -- 2 `File`
    { body := .struct [("sel", .app 1 .nil), ("log", .app 2 .nil)] },                                                                  -- 3 `Tool`
    { kinds := [.type], body := .struct [("view", pointer), ("extra", .param 0)] },                                                    -- 4 `Tagged[B]`
    { kinds := [.type], body := .struct [("view", pointer), ("extra", .param 0)], invs := [coded 1] },                                 -- 5 with an invariant on `extra` alone
    { kinds := [.type], body := .struct [("view", pointer), ("extra", .param 0)], invs := [together] },                                -- 6 with an invariant on the whole value
    { body := .struct [("target", pointer), ("locked", .prim .bool)], invs := [nonnegX] },                                             -- 7 `Probe`, whose invariant reads `self.target.x`
    { body := .struct [("target", pointer), ("locked", .prim .bool)], invs := [coded 1] },                                             -- 8 `Probe`, with an invariant on `locked`
    { body := .struct [("target", pointer), ("locked", .prim .bool)], invs := [nonnegX], endable := [{ path := [0], ceases := [0] }] }, -- 9 as 7, with a part that is declared endable
    { body := .struct [("target", pointer), ("locked", .prim .bool)], endable := [{ path := [0] }] },                                  -- 10 as 1, with the same part
    { body := .struct [("ptr", pointer), ("lock", .prim .u32)], duty := true, proto := some (.paths [[.part 0]]) },                    -- 11 a guard, whose protocol covers its pointer
    { body := .struct [("target", pointer), ("locked", .prim .bool)], invs := [{ scope := .unknown, holds := nonnegX.holds }] },       -- 12 a coverage that is not known
    { body := .struct [("ptr", pointer), ("lock", .prim .u32)], duty := true } ]                                                       -- 13 a guard that does not say what its protocol covers

abbrev Δ : TypeCtx := { decls := decls, target := target }

/-- **The class of a pointer field of a structure** comes from the contract of this structure alone (TS-036, TS-037): the residual if no scope covers the field; otherwise the independent end if the declaration designates it; otherwise none. -/
theorem class_of_field {d i : Nat} {as : Args} {D : Decl} {fs : List (String × Ty)} {n : String} {m : Mode} {t : Ty} (hD : Δ.decls[d]? = some D) (hb : D.body = .struct fs) (hf : fs[i]? = some (n, .ptr m t)) :
    endClass Δ (.app d as) [i] = if ∀ s ∈ D.covers, ¬ s.Blocks [i] then .storedAlias else if ∃ e ∈ D.endable, e.path <+: [i] then .independent else .structural := by
  have hcov : coversOf Δ (.app d as) = D.covers := by simp only [coversOf]; rw [hD]; rfl
  have h₁ : Residual Δ (.app d as) [i] ↔ ∀ s ∈ D.covers, ¬ s.Blocks [i] := by
    constructor
    · intro h
      cases h with
      | part hn _ _ => rw [hcov] at hn; exact hn
      | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
    · exact fun h => .part (by rw [hcov]; exact h) (.field hD hb hf) .here
  have h₂ : Endable Δ (.app d as) [i] ↔ ∃ e ∈ D.endable, e.path <+: [i] := by
    constructor
    · intro h
      cases h with
      | here hD' hq hp => rw [hD] at hD'; cases hD'; exact ⟨_, hq, hp⟩
      | part hc h => cases hc with
        | field hD' hb' hf' =>
          rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'; rw [hf] at hf'; cases hf'
          simp only [Ty.subst] at h; cases h
        | payload hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
      | alias hD' hb' _ => rw [hD] at hD'; cases hD'; rw [hb] at hb'; cases hb'
    · rintro ⟨q, hq, hp⟩; exact .here hD hq hp
  by_cases h : Residual Δ (.app d as) [i]
  · rw [endClass_residual h, ite_eq_left (h₁.1 h)]
  · rw [ite_eq_right (mt h₁.2 h)]
    by_cases h' : Endable Δ (.app d as) [i]
    · rw [endClass_independent h h', ite_eq_left (h₂.1 h')]
    · rw [endClass_structural h h', ite_eq_right (mt h₂.2 h')]

/-- `Selection` has no protocol and no declared invariant: a test of `locked` in a body is none (TS-040). -/
theorem selection_class : endClass Δ (.app 1 .nil) [0] = .storedAlias := (class_of_field rfl rfl rfl).trans (by decide)

/-- **`Tool { sel, log }`**: the duty of `log` does not change the class of `sel.target` (TS-036: "An unrelated sibling's possible duty does not itself block this permission"). The whole `Tool` may owe. -/
theorem tool_class : endClass Δ (.app 3 .nil) [0, 0] = .storedAlias ∧ ∀ X : Ern.TypeSystem.Edges, Asks Δ X (.app 3 .nil) .duty .bad :=
  ⟨endClass_residual (.part (fun s hs => nomatch (show s ∈ ([] : List Scope) from hs)) (.field (D := decls[3]) rfl rfl rfl) (.part (fun s hs => nomatch (show s ∈ ([] : List Scope) from hs)) (.field (D := decls[1]) rfl rfl rfl) .here)),
    fun _ => .own (.part (D := decls[3]) (Q := .duty) (t := .app 2 .nil) rfl (List.mem_singleton_self _) (by decide) (.own (.own (D := decls[2]) rfl rfl)))⟩

/-- **`Tagged[B]`, once for every `B`** (TS-036): without an invariant, or with one on `extra` alone, the class of `view` is the ordinary residual; with an invariant on the whole value it is not. So the class for `File` is that of the definition. -/
theorem tagged_class : ∀ B : Ty, endClass Δ (.app 4 (.ty B .nil)) [0] = .storedAlias ∧ endClass Δ (.app 5 (.ty B .nil)) [0] = .storedAlias ∧ endClass Δ (.app 6 (.ty B .nil)) [0] = .structural :=
  fun _ => ⟨(class_of_field rfl rfl rfl).trans (by decide), (class_of_field rfl rfl rfl).trans (by decide), (class_of_field rfl rfl rfl).trans (by decide)⟩

/-- **The two invariants of `Probe`** (TS-036, TS-037): `self.target.x >= 0.0` goes through `target` and leaves no automatic individual end; an invariant that is confined to `locked` leaves the ordinary residual. A declaration of an independent end selects it only where the residual is precluded. -/
theorem probe_class : endClass Δ (.app 7 .nil) [0] = .structural ∧ endClass Δ (.app 8 .nil) [0] = .storedAlias ∧ endClass Δ (.app 9 .nil) [0] = .independent :=
  ⟨(class_of_field rfl rfl rfl).trans (by decide), (class_of_field rfl rfl rfl).trans (by decide), (class_of_field rfl rfl rfl).trans (by decide)⟩

/-- **The priority of S3 B3.5.1** (TS-037): a type that permits the residual and declares the same part endable has the residual first. -/
theorem priority : endClass Δ (.app 10 .nil) [0] = .storedAlias ∧ Endable Δ (.app 10 .nil) [0] :=
  ⟨(class_of_field rfl rfl rfl).trans (by decide), .here (D := decls[10]) (e := { path := [0] }) rfl (List.mem_singleton_self _) (List.prefix_refl _)⟩

/-- **The pointer of a guard has no ordinary automatic residual** (TS-041), even if the phase of its protocol is another leaf; an unknown coverage is not enough for a permission (TS-036), and the coverage of a protocol that the declaration does not give is unknown. -/
theorem guard_class : endClass Δ (.app 11 .nil) [0] = .structural ∧ endClass Δ (.app 12 .nil) [0] = .structural ∧ endClass Δ (.app 13 .nil) [0] = .structural :=
  ⟨(class_of_field rfl rfl rfl).trans (by decide), (class_of_field rfl rfl rfl).trans (by decide), (class_of_field rfl rfl rfl).trans (by decide)⟩

/-- **Each declared invariant of these cases is justified by its scope** (TS-036): the one on `extra` for each argument that has a form, the one on the whole value, the one on `self.target.x`, and the one on `locked`. -/
theorem invariants_justified {I : Invariants} : (∀ B f, FormOf Δ I B f → (coded 1).Justified Δ I (.app 5 (.ty B .nil))) ∧ (∀ B, together.Justified Δ I (.app 6 (.ty B .nil))) ∧ nonnegX.Justified Δ I (.app 7 .nil) ∧ (coded 1).Justified Δ I (.app 8 .nil) := by
  have hx : FormOf Δ I transform (.node [.leaf (.scalar .f32), .leaf (.scalar .f32)]) := .struct (as := .nil) (D := decls[0]) rfl rfl trivial (.cons (.scalar (by decide) (by decide)) (.cons (.scalar (by decide) (by decide)) .nil))
  have hc : Component Δ (.app 7 .nil) 0 pointer := .field (D := decls[7]) (i := 0) rfl rfl rfl
  refine ⟨fun B f hf => coded_justified (.field (D := decls[5]) (i := 1) rfl rfl rfl) hf, fun B b st st' ha hj l l' hl hl' => ?_, fun b st st' ha hj l hl => ?_, coded_justified (.field (D := decls[8]) (i := 1) rfl rfl rfl) (.scalar (p := .bool) (by decide) (by decide))⟩
  · rw [(ha l (spots_inside hl)).init, (ha l' (spots_inside hl')).init]; exact hj l l' hl hl'
  · obtain ⟨a, r, v, h₁, h₂, h₃, h₄⟩ := hj l hl
    have s₁ := ha l ⟨_, List.mem_singleton_self _, by obtain ⟨k, hk, rfl⟩ := hl; exact .part hc hk .held⟩
    have s₂ := ha r ⟨_, List.mem_singleton_self _, by obtain ⟨k, hk, rfl⟩ := hl; exact .part hc hk (.aim h₁ h₂)⟩
    have s₃ := ha (r + 1) ⟨_, List.mem_singleton_self _, by
      obtain ⟨k, hk, rfl⟩ := hl
      exact .part hc hk (.target h₁ h₂ (.part (.field (D := decls[0]) (i := 0) rfl rfl rfl) ((spot_field (D := decls[0]) (i := 0) rfl rfl rfl hx).2 rfl) (.sub (k := 0) (.scalar (by decide) (by decide)) (Form.size_pos _))))⟩
    exact ⟨a, r, v, (s₁.held a).2 h₁, by rw [s₂.parts, s₁.extent a h₁]; exact h₂, by rw [s₃.content]; exact h₃, h₄⟩

/-! ## The release on the machines (TS-036, TS-038) -/

/-- A `Tool` is the place 3: `sel` is the place 4, with `target` in 5 and `locked` in 6, and `log` is the place 7, which is due. The target is the place 8. -/
def tool (l : List PlanK) : Program Θk Empty := scene [[(none, 0), (some 0, 0), (some 1, 0), (some 1, 0), (some 0, 0)], leaf] []
  (steps ([sets 8 1, sets 6 0, sets 7 99, takes 8 .modify 20, stores 20 5, follows 5 leaf 21, drops 21, sets 8 2] ++ l))

/-- **The duty of `log` survives the release of `sel.target`**: after the O3, the origin writes the target again, `log` is still due, and the value 3 does not end before its discharge. -/
theorem tool_released (m : Mach) : Walked (tool [ends 3]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 8 [1], .write 3 6 [0], .write 3 7 [99], .derive 4 8 .modify, .install 5 5, .read 3 5, .release 5, .write 4 8 [2]] (fun σ => (Owes (tool [ends 3]) (.endV 3)) σ ∧ (σ.st.V 7 = some 99 ∧ ¬ σ.st.S.flat.Active 5)) ∧ Walked (tool [sets 7 0, ends 3]) m [.enter [] 9, .write 0 0 [0], .write 2 2 [0], .write 4 8 [1], .write 3 6 [0], .write 3 7 [99], .derive 4 8 .modify, .install 5 5, .read 3 5, .release 5, .write 4 8 [2], .write 3 7 [0], .endV 3, .exit] Done := ⟨walked 31 [] (by decide +kernel), walked 37 [] (by decide +kernel)⟩

/-- The value 3 is a `Selection` with its access in 4. -/
def chosen (l : List PlanK) : Program Θk Empty := scene [pair, leaf, pair] [] (steps ([sets 6 1, sets 5 0, takes 6 .modify 20, stores 20 4] ++ l))

/-- **An O3 takes the whole use away, and not the O4 of the kernel** (TS-038): before the O3 the value is complete, and it is complete again in the destination of an O4. After the O3 every leaf is `Init` and the O4 of the kernel is legal and done, but the value is not complete. The leaf that the whole use needs with an access is that of `target`. -/
theorem whole_ends (m : Mach) : Walked (chosen [moves 3 7]) m [.enter [] 10, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [0], .derive 4 6 .modify, .install 6 4] (fun σ => Whole σ.st.S 3 (· = 4)) ∧ Walked (chosen [moves 3 7]) m [.enter [] 10, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [0], .derive 4 6 .modify, .install 6 4, .move 3 3 5 7] (fun σ => Whole σ.st.S 7 (· = 8)) ∧
    Walked (chosen [follows 4 leaf 21, drops 21, moves 3 7]) m [.enter [] 10, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [0], .derive 4 6 .modify, .install 6 4, .read 3 4, .release 6] (fun σ => (∀ l ∈ region σ.st.S 3, σ.st.S.I l = .init) ∧ ¬ Whole σ.st.S 3 (· = 4) ∧ TransferPreC Θk.ks.toK σ.st.S 0 3 7) ∧ Walked (chosen [follows 4 leaf 21, drops 21, moves 3 7]) m [.enter [] 10, .write 0 0 [0], .write 2 2 [0], .write 4 6 [1], .write 3 5 [0], .derive 4 6 .modify, .install 6 4, .read 3 4, .release 6, .move 3 3 5 7, .exit] Done := ⟨walked 19 [] (by decide +kernel), walked 20 [] (by decide +kernel), walked 25 [] (by decide +kernel), walked 28 [] (by decide +kernel)⟩

end Ern.Corpus.TypeSystem.EndClasses
