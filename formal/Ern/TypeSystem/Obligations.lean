/-!
# Obligations of the type system, block 1 (`formal/DESIGN.md`, "Type System", "Traceability and change control")

Source: `specs/ERN_Type_System_Block_1_Candidate_v0.1.2.md`, SHA-256 `0a24384975aefbd3bce5f59e4a069b7f56d5fed9a65c842070bc33ff3f4e901f`, a working candidate that is neither validated nor frozen.
Its 57 clauses are designated as stabilized for this work. Base revision of the repository: `9a063c99ea3f7ae711a563c9a4aa53f9beccbf32`. A digest is that of the bytes of the clause in this file, from its title to the next one.

History of the source: `ERN_Type_System_Block_1_Candidate_v0.1.1.md`, introduced by `c4513a74838114be26c9fb823c1ca6a6a88d1583`, SHA-256 `c493dd4bac617b0b81643d3c51ada187163ee2962913207ee413797ba6cde567`; the present version, which changes one sentence of TS-051.

One entry for each clause. Each conclusion has its domain and its premises, and two separate statuses:

* **representation** of its contract, with the three statuses of milestone 4: **stated** (a Lean predicate or hypothesis expresses it), **documented** (the object is represented, and nothing states the part as a contract), **out of scope** (the object that the part needs is not represented; it is named);
* **proof**: general proof, conditional proof on a stated fragment, counterexample, test or open.

An entry adds no permission and removes no requirement. A limit of the model or of a proof is no refusal of a program.

**Names.** `T.x` is `Ern.TypeSystem.x` and `C.x` is `Ern.Corpus.TypeSystem.x`; the other names of the evidence are complete after the prefix `Ern`. "General" is a theorem on the domain that the entry gives; "on the instance" has the domain of TS-050; "on both machines" is an execution of a named program up to the request that it shows; "inherited" is a result of the references of Specifications 1 to 3, unchanged.

**Names.** `T.x` is `Ern.TypeSystem.x` and `C.x` is `Ern.Corpus.TypeSystem.x`; the other names of the evidence are complete after the prefix `Ern`. "General" is a theorem on the domain that the entry gives; "on the instance" has the domain of TS-050; "on both machines" is an execution of a named program up to the request that it shows; "inherited" is a result of the references of Specifications 1 to 3, unchanged.

**Names.** `T.x` is `Ern.TypeSystem.x` and `C.x` is `Ern.Corpus.TypeSystem.x`; the other names of the evidence are complete after the prefix `Ern`. "General" is a theorem on the domain that the entry gives; "on the instance" has the domain of TS-050; "on both machines" is an execution of a named program up to the request that it shows; "inherited" is a result of the references of Specifications 1 to 3, unchanged.

This module contains no declaration.

## Clauses

### TS-001 · Scope and force of a judgment

Digest `53cda01853e9b180c7d5b6e3830e44d76fd337cb973146f2200302622278b18e`.

* **No check discharges another one** (formation, shape, intrinsic validity, initialization, representation, right). Representation: **documented**: each one has its own object, and no predicate states the separation: `T.Formed`, `T.Form.shape`, `T.HasVal`, the initialization and the rights of S1, `T.Filled`. Proof: tests where one fails and the others hold: `C.meters_struct` (identity, equal forms), `C.loop_form` (shape, no value), `C.tags_apart` (validity, equal initialization), `C.hole_stops` (initialization), `C.EndClasses.whole_ends` (representation, no access).
* **Four outcomes apart**: a negative defined test, a recoverable failure, an illegal request, an unavailable proof. Representation: **documented**. Proof: tests: `C.Separating.cut_same` (test), `Corpus.ControlFlow.Arenas.exceeding_fails` (failure), each `Refuses`, `Owes` and `Declines` (illegal request), `C.coarse_half` (an unmet obligation of a calculation, which refuses no program).
* **Each contrast has its prefix and its positive case.** Representation: **documented**. Proof: each refusal on the machines gives its operations up to the request, with the first condition that fails, and a twin.
* Rest: a whole call, a path or a concurrent execution is concluded nowhere from a local result (interface and concurrent parts of Specification 4).

### TS-002 · Formation and identity

Digest `33ccc582358f8d0cb81ac7549fb0bb2ebc5ea7e64ef2b3d9bdd8c74e46b5f8bd`.

* **Resolution**: constructor, kinds, order and arity of the arguments, domains of the constants. Domain: every list of declarations. Premises: none. Representation: **stated**: `T.Resolves`, `T.Args.Fit`, `T.Const.Ok`, `T.Formed`. Proof: general: `T.Resolves.det`, `T.Resolves.idem`; tests: `C.arity_checked`, `C.lengths_checked`.
* **Identity**: nominal applications by declaration and resolved arguments, the others by constructor and arguments; synonyms are transparent. Representation: **stated**: `T.Same`. Proof: general: `T.nominal_same`, `T.alias_same`, `T.expands_resolves`, `T.expands_same`, `T.same_refl`, `T.Same.symm`, `T.Same.trans`, `T.same_iff`; the computation `T.resolve_sound`, `T.resolve_complete`. Tests: `C.meters_alias`, `C.meters_struct`, `C.modes_apart`.
* **A cycle of synonyms without a constructor determines no type.** Representation: **stated**. Proof: general: `T.cycle_unformed`; test with its twin: `C.cycle_none`.
* **A representation that permutes unequal subtrees fails the shape check.** Representation: **stated** (S1 §63.2). Proof: test on the kernel: `C.Transfers.shape_refused`.
* Rest: the applicable constraints of a parameter are represented by the guarantees of TS-018 to TS-025 only; the computation of the constants (Specification 5).

### TS-003 · Scalar domains

Digest `a9ae98cb604bed1c41fb63f702425a1e21fb0e414f8b5c55d3fceded00a4a013`.

* **The boolean and integer domains.** Domain: every target. Premises: the widths of `usize` and `isize` come from the target. Representation: **stated**: `T.Prim.Dom`, `T.Target`. Proof: general: `T.bool_dom`, `T.u8_last`, `T.i8_bounds`, `T.usize_target`, `T.same_width_apart`, `T.sorts_apart`.
* **The floating domains.** Representation: **stated** as parameters of the target. Proof: `T.f32_target`: the domain is the supplied one.
* **Scalar values have copy and implicit end and no duty.** Representation: **stated**. Proof: by definition, `T.Asks` has no rule for a scalar; test: `C.Summaries.modes`.
* Rest: the numerical rules, special values, rounding, conversion (Specification 7); the target constraints (Specifications 7 and 8).

### TS-004 · Values, impossible results and type parameters

Digest `24be9614a39f57279e30650c907182b7f26c17745d7a0f4510a544a813cf0477`.

* **`void` has one value and `never` has none.** Representation: **stated**: `T.HasVal`, `T.Uninhabited`. Proof: general: `T.void_unit`, `T.never_empty`, `T.never_formless`, `T.no_scalar`.
* **An abstract parameter gives no guarantee.** Representation: **stated**: a need `of P i` of the parameter is met by a stated guarantee only. Proof: general: `T.passing_abstract`, `T.asks_subst`; test: `C.Summaries.modes`.
* **A missing result or a divergence constructs no `never`.** Representation: **documented**: `HasVal` reads no execution.
* Rest: the check of a generic body at its definition needs a body language and its judgment (interface part of Specification 4); compile-time values of the type `type` (Specification 5).

### TS-005 · Arrays, views and pointer types

Digest `38a0f2391d937eaeeded71e07ae96a8c0e27cffa1fb9c905b9d366317a09eab9`.

* **`[N]T`**: the length belongs to the identity; a length is an admissible nonnegative constant; length zero has no element. Representation: **stated**: `T.Resolves`, `T.HasVal`, `T.FormOf`. Proof: general: `T.empty_array`; tests: `C.lengths_apart`, `C.lengths_checked`.
* **`[]T` has no value and no form by itself.** Representation: **stated**. Proof: general: `T.seq_formless`.
* **`*T` and `*mut T` are two types; a code is no designation.** Representation: **stated** for the identity (`C.modes_apart`); the access is an authority of S1. Proof: test: `C.Selecting.residue_moves`, with `T.release_not_whole`.
* Rest: the length and the correspondence carried by an access to a sequence have no object beside the footprint of the authority (Specifications 5 and 8); the bulk copy between equal lengths (interface part).

### TS-006 · Products and alternatives

Digest `87e167079878df1f409e6d0e90f751c8d633633dbf02f907f2ebfa133fa8671c`.

* **Products and sums**: each ordered field; exactly one alternative with its payload; an invalid discriminant gives no value, whatever the declared invariant says. Representation: **stated**: `T.Body`, `T.HasVal`, `T.Invariants`. Proof: general: `T.invalid_tag`.
* **`?T` and `E!T`.** Representation: **stated**: `T.optionDecl`, `T.resultDecl`. Proof: general: `T.option_vals`, `T.none_ne_some`, `T.option_never`, `T.none_formed`.
* Rest: the contracts of `Cell`, `Atomic`, `Box`, containers and handles are represented by what the summaries ask of them (`T.Edges`), and by nothing else (Specifications 8 and 10); the contextual injections and guards (interface part); unions (Specification 11) and vectors (Specification 7) have no object.

### TS-007 · Ordered parts and materialization

Digest `a9fb5b58e78cd5adfbcca63aee795b23760ade6011b2e1ee250919d3cc01e08a`.

* **A finite ordered tree of in-place parts**, with the position of each path. Domain: every declaration and every supplied invariant. Premises: none. Representation: **stated**: `T.Form`, `T.FormOf`, `T.Form.pos`, `T.Form.shape`. Proof: general: `T.form_det`, `T.Form.pos_surj`, `T.Form.pos_inj`, `T.Form.pos_mono`, `T.Form.shape_kids`, `T.Form.shape_oneRoot`, `T.alias_form`.
* **The expansion terminates; a box stops it.** Representation: **stated**. Proof: general: `T.recursion_formless`, `T.direct_cycle`; tests: `C.node_form`, `C.loop_form`, `C.bad_formless`.
* **The consumption of a field renumbers nothing.** Domain: each successful O4. Representation: **stated**. Proof: general: `T.consumed_keeps`; test: `C.consumed_z`.
* **A part without bytes keeps a position.** Representation: **stated** (`T.LeafTy`, class `mark`, and the phase leaves). Proof: tests: `C.unit_positions`, `C.Units.duty_stays`.
* Rest: an opaque description that gives its client correspondences only has no object; the offsets and the padding (Specification 8).

### TS-008 · Raw inspection and typed validity

Digest `ff1cdda56e8055391d86e5fd47fa6e4a77dc72b69db0f8165f17d948807a7c64`.

* **Typed validity at equal initialization and permissions**: a valid code of a discriminant decodes, an invalid one fails the typed formation. Domain: the instance (TS-050), both flavors. Representation: **stated**: `Contracts.Valid` in the contract of the O9. Proof: test: `C.tags_apart`; general for the values: `T.invalid_tag`.
* **An `Uninit` leaf fails the ordinary read at S1 §66.1.** Representation: **stated**. Proof: tests: `C.Calls.consumed`, `C.Arenas.first_read`.
* **Reuse of an address restores no provenance.** Representation: **stated** as the persistence of an ended authority. Proof: general: `T.never_again`.
* Rest: the raw inspection of bytes, with bounds, alignment, provenance and concurrent access, is the abstract machine of S1, and no raw-to-typed correspondence is stated here (Specification 8); the validation of a tag as a defined test has no operation here (Specification 10).

### TS-009 · Alternative representation and partial values

Digest `13174a2a8bf75f53e48ac7cb3f82d4f36dec95f7ee61b18a0966758622025978`.

* **Positions fixed by the resolved form**, not by the tag; a payload without value is left out. Representation: **stated**: `T.PayloadsOf`. Proof: general: `T.form_det`; test: `C.option_forms`.
* **Every source leaf of a whole O4 is `Init`, an inactive one included.** Domain: each contract. Representation: **stated**. Proof: general: `T.whole_init`, `T.hole_refused`; on both machines: `C.sum_moves`, `C.hole_stops`.
* **Fillers in the existing domains.** Representation: **stated**: `T.Codes`, `T.Filled`. Proof: general: `T.filled_iff`, `T.no_filler`, `T.sum_filled`; tests: `C.same_filler`, `C.uncovered_owner`.
* **`::None` is formed for every `T`.** Proof: general: `T.none_formed`.
* **A change of alternative accounts for the old carrier first.** Representation: **stated** as the kind of a write (TS-029). Proof: general: `T.overwrites`; test: `C.Transfers.hidden_payload`.
* Rest: a guard that cannot consume a payload (interface part).

### TS-010 · Physical realization of alternatives

Digest `4793db5db765d3be108caa851660d7c09a52dcc62d54107a7036a53283d09e7e`.

* **Separate positions.** Representation: **documented**: `T.Form` has one leaf for each position, and no physical size. Proof: none needed: no conclusion on sizes is claimed.
* **A compact representation.** Representation: **out of scope**: the missing object is a correspondence between the leaves of a form and shared physical ranges. The layout of S1 separates the ranges of distinct leaves of one allocation, dead ones included, so no compact layout of alternatives is claimed from it. Proof: open.
* Rest: that correspondence, the unobservability of the fillers, the varying shape of a transfer (Specification 8); the elimination of filler writes (Specifications 8 and 13).

### TS-011 · Local evaluation and access

Digest `d3265e878db37b5412b45a217eae93ff85912e5442d3844c07584c08166308de`.

* **Each local operation has its domain, its result and its effects**; an ordinary read is an O9. Representation: **stated** by the inherited contracts (`ControlFlow.Contract`, `ControlFlow.Contracts`) and by `Declares` (TS-052). Proof: on the instance: `C.declares_of`.
* **The defined checks come before the request that they protect.** Domain: the split of a view. Representation: **stated**: `T.verdict`. Proof: general: `T.checked_split`; tests: `C.Separating.cut_same`.
* **The destination, arity and domain of a write.** Representation: **stated** (`ControlFlow.WriteOK`). Proof: test: `C.Arenas.byte_domain`.
* **The route through each projection is exercised at each use.** Representation: **stated** (S1 §43). Proof: test: `C.Selecting.inside`.
* Rest: `EvalLocal` and `EvalInto` as two judgments on source expressions need the elaboration (interface part).

### TS-012 · Outcomes and opaque identities

Digest `de546498a886e5fac374dbc2c298012e69a85475a508d155a80aee612a06d0a1`.

* **A successor for each admissible observation; a nonempty domain of observations.** Representation: **stated** by the inherited reference (S3 B1.1, B1.4) and by `ObsInhabited`. Proof: on the instance, both machines: `C.observed`.
* **The sorts of the identities of C4, C5 and O15.** Representation: **out of scope**: an identity is a number in the state; the missing object is an opaque type for each sort, with its equality and nothing else. Proof: open.
* Rest: these types, and the refusal of synthesis, conversion and comparison across sorts (interface and concurrent parts, with the catalogue of operations).

### TS-013 · Local operator key

Digest `6e7eac96abaa7300421ca4b6bebabe46de160b8e6e5c34d9a5ad31602a858e09`.

* **At most one entry for the operator and the ordered pair of resolved types.** Domain: each finite table of entries. Representation: **stated**: `T.Key`, `T.Coherent`. Proof: general: `T.coherent_unique`, `T.key_conflict`, `T.reversed_key`, `T.coherent_of_keys`; tests: `C.vec_table`, `C.vec_duplicate`.
* Rest: the uniqueness across modules, and the absence of overloading for named functions (interface part, Specification 9).

### TS-014 · Unit boundaries and names

Digest `f51dddb5645e4c5932aaea83a8a7052789f15e031eeb1c3994b1840180148622`.

* **The unit of a layout realizes a form**: root at index zero, earlier parents, declared order of the siblings, one valid position for each internal name. Domain: each form, each list of names with one path each. Representation: **stated**: `T.LaidOut`. Proof: general: `T.LaidOut.valid`, `T.LaidOut.apart`, `T.LaidOut.decl` (identity, unit and ends of the scope of the plan), `T.Form.shape_oneRoot`; test: `C.Units.numbered`.
* **The bijection of positions and paths**, along the children and along the correspondence of a transfer. Premises: both shapes are placed in the state. Proof: general: `T.grafted_kids`, `T.unit_corr`, `T.corr_leaves`; inhabited: `C.Units.path_kept`.
* **The duty of `x.z` stays at `b + 3`.** Proof: on both machines: `C.Units.duty_stays`, `C.Units.duty_settled`.
* **One unit for each materialized scope or region; fresh bases.** Representation: **stated** by the inherited reference (S3 B2.1.3–5). Proof: inherited.
* Rest: the typing of the names and the placement of the ends are not concluded from the number of roots.

### TS-015 · Provider and owner

Digest `4f9ec8e88d10fe591cc0fb430bab3ac248e40b4be248b19179adec562adea28a`.

* **Each storage that dies is accounted for, whatever the initialization of its owner is.** Domain: each contract, each legal O12 or O13. Premises: none on the owner. Representation: **stated**. Proof: general: `T.end_accounts`, `T.free_accounts`; on both machines: `C.Units.duty_stays` (the owner is `Uninit`, another part is `Moved`), with its twin `C.Units.part_accounted`.
* **An O14 with an initialized provider and a usable owner.** Representation: **stated** (S1 §71). Proof: inherited; the plan `choosing` opens a unit under both flavors.
* **Universal obligation of the provider for the initial allocation.** Representation: **stated**: the field `freeable` of `Declares`. Proof: on the instance, for the one provider of the stage.
* Rest: the capacity and the physical effects of a provider (Specifications 8 and 10); two providers that exclude the roots of each other give no such entry (TS-050).

### TS-016 · Common root and surviving dependencies

Digest `d3d4d916961b32876c5270f260076f835b96df5e314b6176c5d604013f8aad12`.

* **A dependency of a sibling on the common root blocks the O12 of a part at S1 §69.3, and not a joint O13.** Proof: tests: `Corpus.ControlFlow.common_root`, `C.Units.joint_survivor`.
* **With an external survivor**: a dependency limited to an authority over the other part lets the O12 pass; the same dependency on the root refuses it; the joint end does not erase the survivor (S1 §70.3). Proof: on both machines: `C.Units.part_survivor`, `C.Units.root_survivor`, `C.Units.joint_survivor`; also `Corpus.ControlFlow.part_only`, `C.Arenas.engine_refused`.
* Representation: **stated**: the anchors of S1. Rest: none in this block; the cycle condition of B2-T39 is separate, and inherited.

### TS-017 · Declaration summaries

Digest `f27d4f1e7327bf0832048c711b85601a34490ec00715d064e3518a574b731259`.

* **One summary for each declaration, private parts included**, for copy, implicit end, possible duty, transfer and sharing. Domain: every list of declarations. Representation: **stated**: `T.Needs`, `T.Asks`, `T.Guaranteed`, `T.MayOwe`. Proof: general: `T.published_sound`, `T.guarantee_reaches`, `T.has_iff`; test: `C.Summaries.counter_copy` (a private access in `Meters`).
* **A structural guarantee certifies no request.** Representation: **documented**: the summaries speak of types, and the legality of a request reads none of them.
* **A missing guarantee, an incompatibility and a requirement still to be supplied.** Representation: **stated**: the need `bad`, and the needs of a parameter. Proof: general: `T.asks_subst`.
* **Reverification after a change.** Representation: **documented**: a summary is a function of the declarations, so a changed declaration has another one; the dependent uses are not an object. Proof: open.
* Rest: the conformance of an implementation to its contract (interface part); the realization of separate verification (Specifications 5, 9 and 13).

### TS-018 · Ordinary copy

Digest `850eb0bec89c74a7068c3bbbdfb0ff26d4063a8e750cbf321082a414b09bb3ef`.

* **The copy is excluded by an access, a shared cell of any discipline, an ownership, a producer of duty or the own contract**, in each alternative. Domain: every declaration, every choice of the edges with `T.Edges.Lawful`. Representation: **stated**. Proof: general: `T.guaranteed_fixed`, `T.guarantee_reaches`; tests: `C.Summaries.counter_copy`, `C.Summaries.buffer_copy`.
* **The copy reads a complete value, and reserves nothing.** Representation: **stated** (S1 §66; S3 B4.4). Proof: test: `C.Calls.copy_passes`.
* Rest: the reads of `Cell` and `Atomic` by their own operations, C42 and C37 (concurrent part, Specification 10); a separate duplication operation (Specification 10).

### TS-019 · Implicit end and possible duty

Digest `05956dd89be3403b0732a221fa5ba3edc716613658293344f07517b6da345d6a`.

* **The possible duty**: an own producer, or a component that can bear it, owned contents included; a borrow transfers none. Representation: **stated**: `T.MayOwe`, `T.dutyStep`. Proof: general: `T.mayOwe_fixed`, `T.mayOwe_least`, `T.no_producer_lost`; test: `C.Summaries.exact_duty`.
* **Where an implicit end is guaranteed no duty is possible.** Premise: the same for the arguments. Proof: general: `T.ends_no_duty`.
* **A possible duty is no actual one.** Representation: **stated**: `ControlFlow.Owing` is a predicate of a state. Proof: tests: `C.Summaries.exact_duty`, `C.mayOwe_precise`.
* Rest: none in this block.

### TS-020 · Transfer and sharing

Digest `af217aeef60f0da9bf226bcc5d295fe7b9fdcdf6d7ee3a2a341b84e6443031c7`.

* **The transfer and the sharing follow the edges of their own property.** Domain: every choice of the edges of an access, a cell and a box. Representation: **stated**, where these edges are a parameter (`T.Edges`): what each one asks belongs to the concurrent part. Proof: general for the summaries: `T.guaranteed_greatest`, `T.published_sound`.
* **Three cases apart**: a provider bound to its context; a confined leaf without and with the ordered handoff; the exposure to two contexts. Proof: test for the edges `C.Summaries.edges`: `C.Summaries.three_cases`.
* **The criterion on the actual possessions.** Domain: each state with the invariants of S1. Representation: **stated**: `T.Moves`. Proof: general: `T.Moves.owned`, `T.blocked_moves`.
* Rest: the derivation of the edges and the ordering arguments (concurrent part: C9, C35–42, C51–53, OB-C07, 08, 24, 28). No launch is concluded.

### TS-021 · Finite recursive calculation

Digest `db60846a87ceb89bc3a8b7aad22f79742bda2e5df74201fc9fd98625c88b30bf`.

* **A finite vocabulary**: pairs of a property and a formal parameter, `bad`, and the absence of a producer. Representation: **stated**: `T.Need`, `T.atomsOf`, `T.table`.
* **The least solution for the possible duties, the greatest one for the guarantees.** Domain: every list of declarations; for the duties, `T.Edges.Lawful`. Proof: general: `T.mayOwe_fixed`, `T.mayOwe_least`, `T.guaranteed_fixed`, `T.guaranteed_greatest`, `T.ends_no_duty`.
* **The calculation ends and is exact.** Domain: closed declarations (`T.Closed`). Proof: general: `T.closure_stable`, `T.summary_iff`, `T.certified_iff`, `T.has_iff`.
* **`Nest[T]` is conditional on the transfer of `T`; a closed cycle without a producer has no duty.** Proof: tests: `C.Summaries.nest_transfer`, `C.Summaries.closed_cycle`, `C.Summaries.certified`.
* Rest: nonmonotone, circular opaque or unrepresentable conditions have no object: no guarantee is concluded for them.

### TS-022 · Array summaries

Digest `e8e65cb592eaa4de084a8ab938656c94f09fa42b930127c4d63f48abcf8b8282`.

* **A positive or formal length keeps the condition of the element; a length resolved to zero in the declaration asks nothing.** Representation: **stated**: `T.Const.isZero` in `T.Asks`. Proof: general: `T.asks_subst`; tests: `C.Summaries.buffer_copy` (`Buf[f32, 8]`, `Buf[File, 0]`, `[0]File`).
* **A conservative summary creates no duty on an absent element.** Representation: **stated**: the actual duty is that of the contents. Proof: general: `T.empty_array`.
* Rest: none in this block.

### TS-023 · Inhabitation and owned recursion

Digest `93cfcb237da0eb5faad53f1b621cdd30af07c70a494ebf252b93237d232afbee`.

* **A finite form is no evidence of a value**: `Loop` is formed, and has no finite complete value. Domain: each declaration whose only component owns itself. Proof: general: `T.owned_cycle_empty`; tests: `C.loop_form`, `C.node_inhabited`.
* **The transfer of a recursive value, by induction on its possessions.** Domain: each state with `WF3` (S1 §49), each usable place. Premises, on one value at a time: the local conditions of each value of the family, and that it owns values of the family only. Neither the copy of `Box` nor the conclusion is one. Representation: **stated**: `T.Owns`, `T.Moves`. Proof: general: `T.possession_induction`, `T.recursive_moves`; inhabited: `C.Summaries.chain_moves`, `C.Summaries.chain_blocked`.
* **`Node`, with a field of mandatory affinity, and with the ordered handoff.** Proof: test on the summaries: `C.Summaries.node_transfer`.
* Rest: no induction over cycles of aliases is given; the local conditions of a provider (concurrent part, Specification 10).

### TS-024 · Bindings and consumption

Digest `678929c880493f42bde0bdb14ce9b7862b16576e222b5825e998bfb9c6df412a`.

* **A binding to an access gives what the access permits, and upgrades no `Observe`.** Proof: on both machines: `C.Calls.modify_binding`, `C.Calls.observe_binding`. Representation: **stated** (S1 §43, §60, §67).
* **Consumption**: the source of an O4 is `Moved`, and an access that is kept can forbid it. Proof: `C.Calls.consumed`. No illegal O4 is replaced by a copy: a plan has one request at each position.
* **One deferred first initialization of a fixed binding.** Representation: **documented**: a fixed binding is no object of the plans.
* Rest: the check of fixed bindings, the intent of a consumption in the source, the deferred uses, `return` (interface part, Specification 12).

### TS-025 · Unmarked value parameters

Digest `1710213723f1d510177f6559ff5ffa9f3f773b2d3046e2ee6b2768fa63685f28`.

* **`CopyValue` exactly when the declaration and its constraints guarantee the copy.** Domain: every type and every set of stated guarantees. Representation: **stated**: `T.passing`. Proof: general: `T.passing_copy`, `T.passing_abstract`, `T.passing_constrained`.
* **Resolved once, before the instantiation.** Premise: each instance meets the stated guarantees. Proof: general: `T.passing_sound`; tests: `C.Summaries.modes` (`f32`, `Meters`, `Buf[f32, 8]`, a large array, `Counter`, `Buf[File, 0]`, an abstract `T`).
* Rest: an explicit mode, and the check of a constraint at a use (interface part); the capture rules are those of S3 B6.2–3.

### TS-026 · Overlap at call preparation

Digest `2e9a8a938e9725965e4ba6bab604ce01ab87e2bbe590aed1068848f0fc1ac498`.

* **The three rows of the table for `f(mut x, x.part)`**, each to its first conflict. Domain: the sites of S3 B4.4 on the contracts of the scenes, both machines. Proof: tests: `C.Calls.copy_passes`, `C.Calls.observe_conflicts`, `C.Calls.move_conflicts`.
* **The disjoint case, and the moved source.** Proof: tests: `C.Calls.disjoint_passes`, `C.Calls.moved_source`.
* Representation: **stated**: the protocol of a site (S3 B4.4.1–4). Rest: the composition of the call and its delivery (interface part).

### TS-027 · Consuming transfer

Digest `bcf33ac138adb06696dafc8e4f93b4f57aab1cc1ec0a10096b671bfabc4dbd77`.

* **The conditions of S1 §63.1–9, `HXfer`, and the effect.** Representation: **stated** by the inherited contract. Proof: inherited; on both machines, an O4 with a stored derivative and a second field: `C.Transfers.carried`.
* **One cause of refusal changed at a time.** Proof: tests: `C.Transfers.hole_refused`, `C.Transfers.full_refused`, `C.Transfers.observed_refused`, `C.Transfers.shape_refused`, `C.Transfers.pin_refused`, each with its first condition and a twin. The obstacle of an external derivative is met at S1 §63.1, before §63.4, since it takes the effective `Modify` away.
* **Another observation class, another type.** Proof: tests: `C.Transfers.class_apart`, `C.Transfers.type_apart`.
* **The transport of the responsibilities and of the positions.** Proof: general: `T.moved_duty_typed`, `T.unit_corr`, `T.consumed_keeps`.
* Rest: S1 §63.6–9 have no separate refusal here; the kernel checks them.

### TS-028 · Derivatives of owned storage

Digest `ef15df1ef28aaaf31535173b69630ec2467e1e91da50f2adcd3e562617dd08bf`.

* **The discipline of S3 B7.33 at an O4**: no frame of another context, suspended ones included, keeps a derivative that covers the storage that follows, or whose chain reaches its root. Representation: **stated**: `ControlFlow.Unlent`, `ControlFlow.Homeward`. Proof: tests on scripts of requests, where the kernel admits the O4: `C.Transfers.called_lent`, `C.Transfers.suspended_lent`, `C.Transfers.empty_lent`.
* **The actual restitution removes the obstacle.** Proof: `C.Transfers.suspended_lent`, second part.
* **The C5, with the check of the frame that creates.** Representation: **stated** (`ControlFlow.Crew.Lending`). Proof: inherited.
* Rest: the associated execution proofs (concurrent part).

### TS-029 · Initialization, preserving writes and replacement

Digest `ed8fe5f41081fba3285cd5dd65ffcd294ed7a0b49e93950aef238ec0c0b98577`.

* **The kind of a write, from the states before and after it.** Domain: every map of the resources that the leaves bear. Representation: **stated**: `T.writeKind`. Proof: general: `T.kept_resources`, `T.overwrites`, `T.preserved`, `T.established`; tests where the O10 is legal: `C.Transfers.second_file`, `C.Transfers.closed_first`, `C.Transfers.hidden_payload`, `C.Transfers.counted`.
* **A replacement whose preparation stops keeps the old content; one that is interrupted after the end keeps its remainder.** Proof: on both machines: `C.Transfers.replaced`, `C.Transfers.interrupted`.
* Rest: the map `ρ` of an actual type comes from its resource contract (Specification 10); the replacement as a source construction, with its destination evaluated first and revalidated (interface part).

### TS-030 · Resource contract and carriers

Digest `2c3975a75da22dbd28143caec1bec5b381757b69d5cb9a773fe8fd3266e2af24`.

* **Phases, carriers, transfers and discharges of a resource.** Domain: the instance, with two protocols of two phases. Representation: **stated**: the phase leaf of a form, `Contracts.Discharges`, `ControlFlow.Bearer`. Proof: tests: `C.closing_discharges`, `C.closing_reached`, `C.Units.contained`.
* **No double count at the parent.** Representation: **stated**: a bearer is the least part that is due. Proof: test: `C.bearer_leaf`.
* **A bare authority creates no duty; a name or a neutral code is no evidence.** Proof: `C.reservationsEnd`, `C.reservationsEnd_neighbor`, `C.sealed_refused`.
* Rest: an invariant for coupled parts that separate and join again has a parameter (`T.Published`, field `coupled`) and no protocol here (Specification 10).

### TS-031 · Typed phases and precision

Digest `d568290033f69c9ed6c4585dadea3cd2aa39d945a4c5e533b77d6e5057a0ded8`.

* **Each protocol has its own phase type, and the bound is exact.** Domain: the mixed flavor of the instance, for every list of leaf types. Representation: **stated**: `T.LeafTy` (class `phase`), `C.mayOweType`. Proof: on the instance: `C.mayOwe_precise`, `C.mixed_laws`.
* **The computed `f32` owes nothing.** Domain: the plan of `half` on the mixed contracts of the stage, both machines. Proof: an acceptance: `C.precise_half`, `C.half_completes`; contrast: `C.coarse_half`.
* **Initially and through every transition.** Representation: **stated** for three transitions, with the typed condition. Proof: general for an O4, for each transfer of a C5 and for an O3: `T.moved_duty_typed`, `T.launch_duty_typed`, `T.release_keeps_duty`.
* Rest: the initial state, and the typed account of the other operations: the writes (O10, O11), the O8, the ends (O7, O12, O13), the openings (O6, O14) and the operations of a mutex. No theorem here states it for them; on the plans of the instance it is checked by the verdicts, and the inherited results that take `ByContents` do not apply to the mixed flavor (this part, or the interface part).

### TS-032 · Path accounting and partial effects

Digest `d028c540805e5336ae5a9c121baff17a8cb4d90bc142efb8d35764f2cb32e4b1`.

* **Every end accounts for all that dies**: partial structures, byte-free carriers, storages of an `Uninit` owner. Domain: each legal O12 and O13. Representation: **stated** (S3 B2.3.2). Proof: general: `T.end_accounts`, `T.free_accounts`, the second one applied in `C.Units.part_accounted`; on both machines: `C.Units.partial_end`, `C.Units.duty_stays`.
* **A container receives a resource and cannot drop it.** Proof: `C.Units.contained`.
* **The first end succeeds and the second one fails**: the remainder stays due, and an error that transports it is enough. Proof: `C.Units.half_closed`.
* **The facts of each path, with the refinement by a discriminant.** Representation: **stated** by the inherited judgment (S3 B3.6). Proof: inherited; the plan `choosing` tests a discriminant.
* Rest: guards, patterns, the outcome of a terminator and the contracts of a body (interface part): **out of scope**, the missing object is the public contract of a body; the obligations of a container library (Specification 10).

### TS-033 · Discharge declarations

Digest `d551c7dfe472d844a0f1a1f644103974512c081a4562299fe959544c0e0cc11f`.

* **Each positive discharge entry is one by the contract of the resource**, at each position of the designated plan, each represented state, each successful realization and each overwritten carrier. Representation: **stated**: `T.SettlesFaithful`, `T.Overwritten`, with the whole conclusion `Rec.Discharges`. Proof: on the instance, four designated plans, both flavors, each state with the content invariant: `C.settles_faithful`; inhabited: `C.closing_reached`.
* **A positive entry that the resource denies fails its justification**, though the calculation accepts the plan. Proof: `C.sealed_trusted`, `C.sealed_refused`, `C.sealed_twin`.
* **An absent entry and a retaining one.** Representation: **stated** by the inherited calculation (S3 B3.6). Proof: inherited.
* Rest: none in this block.

### TS-034 · Scope of loan duties

Digest `165cc9e47f5cb2cd350b41dfd88dbf326d129a5d0084b9898f9aa6a83ee81779`.

* **Four regimes of a loan duty apart**: a structured scope, a surviving loan, a specialized protocol, an autonomous task. Representation: **documented**: the scope and the surviving loan are objects of S3 B7; nothing here relates them to a type.
* **The presence of a handle creates no duty.** Representation: **stated**: a duty is one of contents. Proof: `C.reservationsEnd`.
* Rest: the public expression of a specialized protocol (interface part): **out of scope**, the missing object is its contract; H1 to H5 of S3 B7.39 and the demonstrations under EX-22 (concurrent part): open.

### TS-035 · Stored access and installation

Digest `1bbf4e8fac693cc56b1c0e3ce64cd833de185b44368a01ddba5c3f142aa6d2a6`.

* **What an O8 establishes**: the access is stored in the leaf, with its passive representation, and it was a derivative of the current frame; no other authority was there; no other content changes. Domain: each contract, each state with the stored invariant. Representation: **stated**. Proof: general: `T.installed`.
* **A code establishes no designation.** Proof: general: `T.stored_none`, `T.released_empty`; test: `C.Selecting.residue_moves`.
* **The installed access is unique, with its anchor and its code.** Representation: **stated** by the inherited invariant (`ControlFlow.StoredInv`). Proof: inherited; tests: `C.Transfers.carried`, `C.Borrows.reborrowed`.
* Rest: none in this block.

### TS-036 · Published residual permission

Digest `91b0076c1bb19edcefbbbacf1a1ff1c51b419b527ddfa326bb6badfcab41a593`.

* **The residual permission is derived from the contracts of the path.** Domain: every list of declarations, every path. Representation: **stated**: `T.Residual`, `T.Scope.Blocks`. Proof: general: `T.residual_instance` (one answer for every instance), `T.Residual.leads`.
* **`Tool`, `Tagged[B]`, the two invariants of `Probe`.** Proof: tests: `C.EndClasses.tool_class`, `C.EndClasses.tagged_class`, `C.EndClasses.probe_class`; on both machines, the duty of `log` stays: `C.EndClasses.tool_released`.
* **An unknown coverage is no permission.** Proof: `C.EndClasses.guard_class`.
* **The permission that a plan declares is the published one.** Representation: **stated**: `T.ResidualFaithful`. Proof: on the instance: `C.residual_faithful`, `C.complete`.
* Rest: a special permission with a proof of compatibility at each level has no object, so none is published; the invalidation of the affected plans after a change (Specifications 5 and 9).

### TS-037 · End selection and independent ends

Digest `e5c27a72a10a27f816dbb4bcb3a6a0b0d3eeba9bb209d534db90f6f62a50121b`.

* **The class is chosen before the legality, by the priority of S3 B3.5.1.** Domain: every type and path. Representation: **stated**: `T.endClass`. Proof: general: `T.endClass_residual`, `T.endClass_independent`, `T.endClass_structural`, `T.endClass_instance`, `T.classOf_published` (the class of the designation is the published one, if its two entries are those of the contracts); test: `C.EndClasses.priority`.
* **Each value declared independent is one**: its end kills no storage, abandons no duty of a neighbor, and keeps the invariants still required. Representation: **stated**: `T.ValuedFaithful`. Proof: on the instance: `C.valued_faithful`; inhabited: `C.end_reached`; general part: `T.end_spares`.
* **An entry that is forced to true fails its justification.** Proof: `C.forced_trusted`, `C.forced_refused`, `C.forced_twin`, with the broken invariant `C.end_breaks`.
* Rest: the occurrences of S3 B3.5.5 are inherited.

### TS-038 · Release, decoding and whole uses

Digest `2689876046363c16cf78024c64cd7cb84be6bcd99642d5913aca8a3235f56495`.

* **Each residual declared has the exact permission, and the state after the O3 decodes.** Representation: **stated**: `T.ResidualFaithful`, `T.Residue`. Proof: general part: `T.residue_of`; on the instance: `C.residual_faithful`; inhabited: `C.release_reached`; false declaration: `C.probe_trusted`, `C.probe_refused`, `C.probe_twin`, `C.release_breaks`.
* **Every published permission is declared.** Proof: on the instance: `C.complete`.
* **Nothing reactivates an ended right.** Domain: each program and lawful extension, both machines. Proof: general: `T.never_again`.
* **A whole use demands the active accesses that it needs.** Representation: **stated** beside the inherited contract of the O4, which does not ask it: `T.Whole`. Proof: general: `T.release_not_whole`; tests: `C.EndClasses.whole_ends`, `C.Selecting.whole_lost`.
* Rest: the leaves that the active alternative and phase require are a parameter of `T.Whole`; the demands in `Flow0` are those of S3 B3.5.2–3, inherited, and no theorem here relates them to `T.Whole` (interface part, with the elaboration).

### TS-039 · Reborrow and extraction

Digest `706e5e584b4e8e03a1ee07c2ee84bf0d52bffe4b2babee612a87bae3664fd775`.

* **A reborrow from the stored field**, with its own O1 and O8, the origin and the anchors kept. Proof: on both machines: `C.Borrows.reborrowed`.
* **The O3 of the origin fails at S1 §62.3, and the O12 of the value at S1 §69.2, while the descendant is alive.** Proof: `C.Borrows.origin_first`, `C.Borrows.whole_first`, with twins.
* **The extraction by an O4**; an observation is enough for the reborrow, and fails at S1 §63.1 for the extraction. Proof: `C.Borrows.extracted`, `C.Borrows.observation_enough`.
* Representation: **stated**. Rest: the new anchor at a legal return (interface part).

### TS-040 · Selection at the last use

Digest `a997b8f9e048d7217928ba7c182c5e3e29b469a6195f2917e35d2ef1c049adca`.

* **The five points, with their first refusals.** Domain: one program for each point, on the contracts of the scenes, both machines. Proof: points 1 and 2: `C.Selecting.inside`; 1 to 3: `C.Selecting.last_use`; 4: `C.Selecting.early_write` (S1 §67.1); 5: `C.Selecting.archived`, `C.Selecting.archive_blocks`, `C.Selecting.whole_lost`, `C.Selecting.residue_moves`.
* **A test of `locked` in a body is no invariant.** Proof: `C.EndClasses.selection_class`.
* **With an invariant that requires the target and no independent end, no early release.** Proof: by the class: `C.EndClasses.probe_class`.
* Representation: **stated**. These are traces, and no verdict of acceptance of a whole program with calls. Rest: the contracts of `nudge` and `archive` as public contracts (interface part).

### TS-041 · Guards and protected access

Digest `61c112e4bfb8784a3f88ce9dd34c82be3bd2d17386551aa693b81a68ac662407`.

* **The pointer of a guard has no ordinary residual, even if another leaf carries the phase.** Proof: `C.EndClasses.guard_class`.
* **An O3 settles no duty.** Domain: each contract with the typed condition, each successful O3, each value. Representation: **stated**. Proof: general: `T.release_keeps_duty`.
* **Attempted abandonment by O3 or O12, with an empty footprint too, and the restitution.** Proof: on both machines: `C.Borrows.guard_abandoned`, `C.Borrows.guard_restored`.
* **Only a performed unlock returns the lock.** Domain: scripts of requests with the library of S2. Representation: **stated**: `C.Borrows.Returned`. Proof: tests: `C.Borrows.restitution`, `C.Borrows.hollow_grant`; also `Corpus.ControlFlow.Scripted.ended_grant`.
* Rest: the contract that ties the phase write of a guard type to C17, and its encapsulation (Specification 10 with the concurrent part): **documented** here, no theorem relates the phase of a typed guard to the registry; the physical elimination of a phase write (Specifications 8 and 13).

### TS-042 · Separation before a split

Digest `82d01f924f653c3950582ba230ae6b04b34785e4f558064461cfdd7a93ff069c`.

* **Bounds, then separation, then the O2.** Domain: every map from the indices to the leaves of the elements. Premises: the source is active, exercised in `Modify`, and modifies each leaf of the regions. Representation: **stated**: `T.verdict`. Proof: general: `T.checked_split`, whose conclusion is on the leaves; inhabited: `C.Separating.checked_legal`.
* **Separation by structural composition.** Domain: each form placed in a state of S1 §49. Proof: general: `T.elements_apart`; inhabited: `C.Separating.structure_apart`.
* **A false declaration of separation fails the soundness obligation.** Proof: general: `T.false_declaration`; also `MemoryModel.Access.split_unsound_without_DD`.
* **The effect: the source stays active, and loses the modification of the distributed leaves only.** Proof: inherited, general: `MemoryModel.Access.split_keeps_undistributed`; on both machines: `C.Separating.cut_apart`, `C.Separating.cut_restored`.
* Rest: the stability of the facts between the checks and the O2, where other contexts run (concurrent part); the arithmetic of the indices (Specification 7); a place for a right on several places (TS-050).

### TS-043 · Required separation cases

Digest `1ab59af7b179d5ddeaf7bb7d1541646aa0017fb233ecf29f8a3c26a47a688cf2`.

* **The indices 1 and 3, 1 and 1, and 4.** Proof: on both machines: `C.Separating.cut_apart`, `C.Separating.cut_same`, with `C.Separating.checks`.
* **The bits 3 and 5, 3 and 35**, one leaf for each word; the direct request is refused by S1 §61.3 alone. Proof: `C.Separating.words_checked`, `C.Separating.direct_word`, `C.Separating.direct_same`; general: `T.overlap_rejects`.
* **Intervals, columns, empty regions.** Proof: `C.Separating.intervals`, `C.Separating.columns_checked`.
* Representation: **stated**. Rest: none in this block.

### TS-044 · Administration and content

Digest `2d16f786122a93869490b3eab73e174cc6ba616d86afc709e159c144e0a8d381`.

* **O17 and O19 end nothing, and O18 initializes nothing that it emits.** Domain: each state and library state. Representation: **stated** (S1 §76–§78). Proof: general: `T.register_keeps_content`, `T.reset_keeps_content`; inherited: `MemoryModel.Arena.issue_keeps_init`.
* **The control trace**: the old 9 is read in the reissued leaf, and the other leaf fails at S1 §66.1. Proof: on both machines: `C.Arenas.stale_read`, `C.Arenas.never_written`; also `Corpus.ControlFlow.Arenas.cleared_runs`, `Corpus.ControlFlow.Arenas.cleared_uninit`.
* **An O3 ends the access, and no designated element.** Proof: general: `T.release_not_whole` (contents and initialization unchanged).
* Rest: none in this block.

### TS-045 · Contract of a fresh typed arena

Digest `15afaa7afc3e077c6fdbe6961868969181d7dc1a2ce5b21b9727994d9d91fd3c`.

* **The exclusions of the library contract.** Representation: **stated**, as the premises of the rules of `T.Serves`, on the request and the state before it: a destination outside the storage, no write of an available position, no installation at a node of a promised place (`T.Installs`). Proof: general: `T.installs_only` (no other operation installs an authority), `T.serves_fresh`; the destination cannot be left out: `C.Arenas.inside_breaks`.
* **Exclusive control, no blocking dependency, no pin, at `init` and at each `reset`.** Representation: **stated** as the conditions of the O12 and of the O19 (S1 §69, §78). Proof: inherited; tests: TS-048.
* **The domain of the protocol**: a stable place, copyable elements of the requested type, partition, alignment. Representation: **documented**: the elements are leaves of one kind; the copy of the element type (TS-018) is no premise of `T.Serves`.
* Rest: the public bound of the producer of dependencies and the external callers (interface part); a library that keeps these premises (Specification 10); the alignment (Specification 8).

### TS-046 · Establishment and collective reset

Digest `a2e7002ec0019fe50c65b9173c0b27702093acf96f2a41d98ae396c652ba013a`.

* **One O12 of the whole storage, then the O17, or the O19, establishes the invariant.** Domain: each state of S1, each contract of the kernel, any initialization before. Premises: the two operations succeed, one directly after the other. Representation: **stated**: `T.Drained`. Proof: general: `T.endUse_drained`, `T.init_fresh`, `T.reset_fresh`; inhabited: `C.Arenas.library_serves`; on both machines: `C.Arenas.prepared`, `C.Arenas.reissued`.
* **The conditions of the O19 in the result of the O12.** Premises: `internal` is still active, and the frame still modifies the arena value, both in the result. Proof: conditional: `T.reset_ready`; inhabited: `C.Arenas.library_ready`.
* **The preparation of `internal`.** Representation: **stated** (S1 §76). Proof: inherited; the traces install it by an O8.
* Rest: the resource contract of the elements that die has no object in the relations of S1: it is the check of S3 B2.3.2 (`T.end_accounts`).

### TS-047 · Issue, freshness and exposure

Digest `469b2942b45e05802e3509681d06e64a51b4a6672b148b67f89ede010d9eb36c`.

* **The invariant at every boundary.** Domain: each library state that the rules of `T.Serves` reach: start, operations of the client, issues, resets, for one administration. Premises: the exclusions of TS-045 and TS-047, in the rules. Representation: **stated**: `T.Fresh`. Proof: general: `T.serves_fresh`; every rule together in one history: `C.Arenas.library_serves`.
* **A successful O18 keeps it, and gives it for the emitted places.** Premises: the invariant before, available leaves in the storage, a destination outside the storage. Proof: general: `T.issue_fresh`; on both machines: `C.Arenas.reissued_read`, `C.Arenas.inside_breaks`.
* **O17 and O19 alone do not prove it.** Proof: general: `T.register_keeps_content`, `T.reset_keeps_content`; tests: `C.Arenas.stale_read`, `C.Arenas.library_breaks`.
* **The order of the checks of an issue.** Representation: **stated** (S1 §77). Proof: inherited: `MemoryModel.Arena.issue_as_kernel`; tests: `Corpus.ControlFlow.Arenas.destination_refused`, `Corpus.ControlFlow.Arenas.exceeding_fails`, `Corpus.ControlFlow.Arenas.inside_refused`.
* Rest: `alloc_filled`, and the transport of a block after its construction (Specification 10).

### TS-048 · Discriminating arena cases

Digest `8d3fd0ab9dbe21530b51ce9fafb30c7a104630fa7e2d1589ddec386b0db8d579`.

* **The witness, with the O12 before the O17 and before the O19**, on the leaves 4 and 5, and the loss of the content of the caller. Proof: on both machines: `C.Arenas.prepared`, `C.Arenas.first_read`, `C.Arenas.reissued`, `C.Arenas.reissued_read`, `C.Arenas.other_read`.
* **A live covering block**: S1 §69.1, and §78.2 without the O12. Proof: `C.Arenas.live_block`.
* **An external survivor on the common root**: S1 §69.3, and its end first. Proof: `C.Arenas.survivor_refused`, `C.Arenas.engine_refused`.
* **A dynamic pin**: S1 §69.4, and a legal O16 first. Proof: `C.Arenas.pin_refused`, with `C.Arenas.external_done`. **A static pin**: general: `C.Arenas.static_pin`.
* Representation: **stated**. These are executions, and no verdict: the computed judgment covers neither the read of a stored access nor an extension head. Rest: none in this block.

### TS-049 · Specialized carriers and representation limits

Digest `919a760ec26af0252d9e4ad34931e4a789653f58e119a89aee2db9d35305ccaa`.

* **An external loan stored in a block**: active across an O19 alone, ended by the O12 before it. Proof: on both machines: `C.Arenas.loan_survives`.
* **An access of `internal` to the inside, held in another leaf**: S1 §69.1 and §78.2, and the prior restitution. Proof: `C.Arenas.inner_refused`.
* **No change of the type of a leaf.** Proof: test: `C.Arenas.byte_domain`. Representation: **stated** (S3 B1.4.2–5; TS-050).
* **Noncopyable contents, with their inventory.** Representation: **out of scope**: the missing object is the contract of the specialized carrier. Proof: open (Specification 10).
* Rest: the two uses that the clause excludes: storage formed as bytes with the reread of a view of several elements (Specifications 8 and 11), and the access of a block to another one before a reset (interface part).

### TS-050 · Domain of the contract obligations

Digest `9b1ab1ca28831c04d32a66d1c205b31a5d9ae17471f6cfa972d28c0ba563b076`.

* **The domain of the obligations.** Domain of every result "on the instance" below and above: one type for each leaf index, one provider for units of one leaf, a designation stored by one place. Representation: **stated**: `C.Stage`, `C.Θt`. Proof: the coverage that the clause asks is that of `C.frame_forms`, `C.laws_inhabited` and the four plans: ordinary data, a tag, a stored derivative with its residual, a resource of two phases, two positions of one type, an explicit provider, an observed leaf.
* **Each claim has one interpretation, and a use has its own checks.** Representation: **documented**. Proof: the verdicts of the plans are acceptances, and assume no legality: `C.lending_verdict`, `C.handing_verdict`, `C.counting_verdict`, `C.choosing_verdict`.
* **For a typed arena, the promised places.** Representation: **stated**: `T.Promised`. Proof: `C.Arenas.prepared`.
* These boundaries restrict the evidence, and no law: the quantifiers of TS-051 to TS-056 are the inherited ones. Rest: two alternative openings at one base with incompatible types, two providers, and a right on several places have no instance (Specifications 8 and 10).

### TS-051 · Rules.Declares on the designated plan

Digest `bac2e021ef4e8033922595f8cb7f8318cf7c9b26fc2cf0c45fbe7f9d5346bf48`.

* **`(G₀.on Γ d).Declares Θ d`**, with every field. Domain: on the instance, both flavors, the four designated plans, two of them with an inserted end. Premises: none beside the local operations of the plan. Representation: **stated** (`ControlFlow.Rules.Declares`, `ControlFlow.Rules.on`). Proof: on the instance: `C.declares_of`, in `C.inherited_laws` and `C.mixed_laws`.
* **The positions**: a kept position has the entries of the base plan, an inserted one the defaults. Proof: general: `ControlFlow.Rules.on_kept`, `C.inserted_entries`; test: `C.inserted_default`.
* **The route of a kept position is that of `Γ`, and every other entry that of `G₀`.** This is the sentence that the present version corrects. `ControlFlow.Rules.on` takes `route` from `Γ.route` and the other entries from `G₀`, and `ControlFlow.Rules.on_kept` says both: no definition and no proof changes for it.
* **Neighbors that violate it.** Proof: `C.declares_neighbors`, `C.untagged_breaks`.
* Rest: none in this block.

### TS-052 · Declared operation domains

Digest `02cd67879a334894c20a3c8529d8883013060438fcd61f1d112a2a7e186ae48c`.

* **The domains of `value`, `pure`, `rmw` and `cas`**, with both branches of the membership. Domain: the plan `counting` of the instance, both flavors. Representation: **stated**: the operation clauses of `Declares`. Proof: on the instance: `C.declares_of`, `C.belongs_valid`.
* **An untagged increment fails for a two-code domain; a confined one passes.** Proof: `C.untagged_breaks`, `C.valid_law`.
* Rest: the admitted operations of the language (Specification 7).

### TS-053 · Type uniformity and observation

Digest `f7636ddaa4513674635ee55f32015e546e126200c5e9042059c239a161e35ea1`.

* **`ty_law`.** Domain: the instance. Representation: **stated**: a field of the inherited contracts, so a contract that violates it does not exist: its neighbor is on the data, `C.TyLaw`. Proof: `C.inherited_laws`, `C.tyLaw_neighbor`.
* **`ObsInhabited`, for both machines.** Proof: on the instance: `C.observed`; neighbor: `C.observed_neighbor`.
* **The passive codes of an observed leaf are another condition**, that a two-code domain does not meet. Proof: `C.observed_not_passive`.
* Rest: this last condition (concurrent part, Specification 8).

### TS-054 · End contracts and the inherited permutation

Digest `4daf10adf51f28932339649068ca5b45b6e10e85be1a5dd5474f10086c16c74a`.

* **`EvenEnds`, `ByContents`, `ReservationsEnd`**, with the inherited quantifiers. Domain: the inherited flavor of the instance for the three, the mixed one for the first and the third. Representation: **stated**. Proof: on the instance: `C.evenEnds`, `C.byContents`, `C.reservationsEnd`, together in `C.inherited_laws`.
* **Neighbors.** Proof: `C.evenEnds_neighbor`, `C.mixed_not_byContents`, `C.reservationsEnd_neighbor`.
* **The actual ends, transitive losses included.** Representation: **stated** (`ControlFlow.EndsOK`, `ControlFlow.Owing`). Proof: general: `T.end_accounts`, `T.free_accounts`.
* Rest: none in this block.

### TS-055 · Three independent declaration guarantees

Digest `afcd2012c377623ae5fcf0c12c36acc5b2327004e1e43297a4343108663ee944`.

* **The three guarantees together.** Domain: on the instance, the four designated plans, both flavors; the represented states are those with the content invariant where the view owns no storage, which are more than the reached ones. Representation: **stated**: `T.Faithful`. Proof: on the instance: `C.faithful`; inhabited by accepted executions: `C.closing_reached`, `C.release_reached`, `C.end_reached`.
* **The three false declarations**, that the calculation accepts and the guarantees refuse, each with its twin. Proof: `C.sealed_refused`, `C.probe_refused`, `C.forced_refused`, with `C.sealed_twin`, `C.probe_twin`, `C.forced_twin`.
* Rest: the conjunction proves no global absence of loss; the guarantees for the plans of a whole program with calls (interface part).

### TS-056 · Typed transport and limits of the inherited law

Digest `ed5432ab5a77ec42e68cac046f0da9d36f91194e969d9b972f9d5b11c8604ba6`.

* **The scope of `ByContents`**: with `ends` and `mayOwe`, no end is refused or every type may owe. Domain: each contract and rules. Proof: general: `T.byContents_dichotomy`, `T.Declares.dichotomy`, `T.not_byContents`.
* **The typed condition**: implied by the inherited one, not conversely. Representation: **stated**: `T.ByTypedContents`. Proof: general: `T.ByContents.typed`; counterexample to the converse: `C.typed_not_inherited`.
* **The typed transports of `Owing`**, for an O4 and for each transfer of a C5. Domain: each contract with the typed condition. Premises: those of the inherited transports, with `T.ByTypedContents` in place of `ByContents`; the permutation is derived. Proof: general: `T.moved_duty_typed`, `T.launch_duty_typed`, with `T.corr_leaves`, `T.hxfer_ty`, `T.typed_perm`.
* **The two instances apart**: the mixed one has the five other laws, the typed condition, the exact bound and the three guarantees, and not `ByContents`. Proof: `C.mixed_instance`, `C.mixed_laws`, `C.mixed_not_byContents`, `C.coarse_half`.
* Rest: the inherited results that take `ByContents` keep this premise, and apply to no contract of the mixed flavor; the execution proof of the C5 (concurrent part).

### TS-057 · Coverage and responsibility

Digest `bbd7d469612c3e831b2959216d7143f6093a0124d50f8a490e8189d8585769d5`.

* **Four kinds of results apart**: the result of a declaration, the verdict on a request, the correspondence of a representation, the physical realization. Representation: **documented**. Each entry above says which one it gives; no trace is announced as an acceptance.
* **The coverage of the contents for an O8 and an O4, in the ordinary fragment.** Representation: **stated** by the inherited contracts. Proof: tests: `C.Transfers.class_apart`; inherited: `ControlFlow.succ_install`.
* **The route of a stored follow and of the library extensions.** Representation: **out of scope** for the computed judgment, which covers neither: the missing object is their rule in the calculation. Proof: open (interface part).
* **The assignment of the responsibilities.** Representation: **documented**, in the list by receiver below.


## The targets of the brief, in order

Identity `TS-002`; forms `TS-007`, `TS-014`; domains `TS-003` to `TS-006`, `TS-008`; variants `TS-009`; operators `TS-013`; the six inherited laws `TS-051` to `TS-054`; the mixed instance `TS-031`, `TS-056`; the scope of `ByContents` and the typed transports `TS-056`; the fidelity `TS-033`, `TS-037`, `TS-038`, `TS-055`; `half` `TS-031`, `TS-056`; the calculation `TS-021`; its correctness `TS-018` to `TS-022`; `Node` and `Loop` `TS-020`, `TS-023`; the mode `TS-025`; units and ends `TS-014` to `TS-016`, `TS-032`; the call `TS-024`, `TS-026`; evaluation and transfers `TS-011`, `TS-027` to `TS-029`; the end class `TS-035` to `TS-038`; the selection `TS-040`; the reborrow and the guard `TS-039`, `TS-041`; the separation `TS-042`, `TS-043`; the arena `TS-045` to `TS-047`; its traces `TS-044`, `TS-048`, `TS-049`.

## Choices of representation proposed here

`formal/DESIGN.md` does not settle them. They change no accepted program, and the owner can revise them.

* `T.writeKind` (TS-029) is read on the states before and after the write; `establishes` covers an initialized destination that bears nothing and receives a resource, after the protocol of the old one.
* `T.Whole` (TS-038) takes the leaves that the active alternative and phase require as a parameter.
* `T.Edges` (TS-020) takes what an access, a cell and a box ask for the transfer and the sharing as a parameter.
* `T.Promised` (TS-047) reads "a place promised as fresh" as a part of the storage whose leaves are all available.
* `C.Borrows.Returned` (TS-041) reads "a performed unlock" as the absence of the grant in the entry of the lock.

## Limits of this evidence

* The results "on the instance" have the domain of TS-050. Other contracts have the general theorems only.
* The results "on both machines" are executions of named programs on the contracts `Corpus.ControlFlow.Scenes.Θk` of the scenes, whose leaves have one type: they show a request with its first refused condition, and no acceptance. The scripts of requests are weaker: they have no program.
* The edges of the transfer and of the sharing are a parameter. The choice of `C.Summaries.edges` is one of a test.
* The inherited flavor leaves the possible duty of `half` unmet. It is a limit of that calculation, and no refusal of the program.
* A special residual permission, a compact layout and an opaque sort of identities have no object.

## What remains, by receiver

* **Interface part of Specification 4.** The elaboration of a source, generic bodies, the public contracts of functions and of bodies, guards and patterns, `return`, the fixed bindings, the constraints at a use, the composition of calls and their delivery, the relation of the demands of a whole use (`T.Whole`) to `Flow0`, the judgment of a stored follow and of an extension, the accesses between the blocks of an arena.
* **Concurrent part of Specification 4.** The edges of the transfer and of the sharing, the eligibility and the order arguments (C9, C35–42, C51–53, OB-C07, 08, 24, 28), the local conditions of a provider for `Node`, the stability of the facts of a separation, H1 to H5 of S3 B7.39, EX-22, the passive codes of an observed leaf.
* **Specification 5**: the constants, and the values of the type `type`. **Specification 7**: the numerical domains, the admitted operations, the arithmetic of the indices. **Specification 8**: the physical layout, a compact representation of alternatives, the raw-to-typed correspondence, alignment. **Specification 9**: the uniqueness of the operators across modules, and the reverification after a change. **Specification 10**: the contracts of `Cell`, `Atomic`, `Box`, guards, containers and arenas, with their inventories. **Specification 11**: unions, and the storage that is formed as bytes. **Specification 12**: the notation. **Specification 13**: the elimination of writes, and the correctness of a compiler.
-/
