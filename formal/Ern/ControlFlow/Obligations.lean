/-!
# Obligations of the control flow model (`formal/DESIGN.md`, "Control flow milestone", "Obligations")

Scope of this register: Parts I (B1), II (B2), III (B3), IV (B4), V (B5) and VI (B6) of `specs/ERN_Control_Flow_Specification_v0.md`.
It has one entry per duty `B1-R01` to `B1-R10` and `B2-R01` to `B2-R09` (Part IX), one per line of the table
of B3.12.1, one per duty `B4-O01` to `B4-O20` (B4.9) with the lines of B4.12 attached to them, one per row `A1` to `F2` of the
table of B5.11 with the rows of B5.12.3–4 attached to them, one per task `A1` to `F3` of B6.18 with the questions `B6-O01` to `B6-O28`,
the conclusions of B6.17.5 and the rows of B6.17.1–4 attached to them, then the other
parts that B1 to B6 leave open, the parameters, the named premises, and the clauses without a representation.

Two judgments are kept apart below. The **computed verdict** (`judge`) is that of a plan without call: it reports a call as
outside its fragment (`Cause.calls`). The **modular judgment** (`Derives`, `SafeAccepted`) takes a plan that is given with its ends,
and judges its calls, recursion included, against public contracts, for each outcome of a call. B5 extends the second one only: a plan with a call
keeps the cause `Cause.calls`, and a plan whose ends are given the cause `Cause.prepared`. B6 extends the second one again: a call selects its function
by a name or by a value, and a literal can store the accesses that it takes.

Each entry is split by conclusion and by receiver. The status of a part concerns the representation of
its contract only, with the criteria of `formal/DESIGN.md`:

* **stated**: a Lean predicate or hypothesis expresses the part, the theorems that rely on it carry it
  as a hypothesis, and its documentation cites the clause and the identifier;
* **documented**: the object is represented, no predicate or hypothesis states the part as a contract;
* **out of scope**: the object needed to state the part is not represented; it is named.

"Results" are theorems on an identified abstract part, with their domain and premises. A result closes
no duty: **every entry of this module remains open**, and its responsibility is that of the
specification. The statuses are provisional: "taken up in Bn" names the chapter whose formalization
revises the entry. "Owed by" is this specification unless an entry says otherwise.

This module contains no declaration.

## `B1-R01` (receiver B2): scopes and control structure

* Scopes, regions, continuations, edges, automatic storage, temporaries and `defer`, with their entry and
  their exit. **Documented**: the machine represents them for one invocation (`ScopeDecl`, `Activation`,
  `Ctl.live`, `Way`, `Kont`, `Action`), and their elaboration from the source constructions (`Stmt.elab`).
  No predicate states them as a contract for B3.
* The frame of a control: its invocation, the owners and roots of its due units. **Stated**:
  `FrameCoherent`, concluded by `frame_coherent`. The callers that are suspended, and the return of an invocation:
  `run_stack`, `frame_suspended`, `serves_step`, `call_suspended`, `entry_stack` and `entry_left`.
* Validity contracts for B3. **Stated**, as postconditions: `ClosedAt`, concluded by `closed_at_landing`. See
  `B2-R01` and `B2-R09` for the parts that it leaves.
* No implicit cleanup, no new trap policy. **Documented**: a closing requests each of its operations, and
  the stop runs none (`trap_ends`, `stopped_trail`). An O13 or O12 that is illegal at a closing is a rejected
  request, exposed on the prefix.

Target: every plan of the represented forms, direct calls at every depth included, both machines, every prefix; `structured_order` and
`loop_order` are for the constructions of a source, which have no call. Results:
`exit_path`, `end_path`, `nested_first`, `run_units`, `run_actions`, `structured_order`, `loop_order`,
`closed_at_landing`, `frame_coherent`, `run_stack`. Taken up with `B2-R01`.

## `B1-R02` (receiver B3, then B7, B8 and Specification 4): transfer acceptance, stored rights and contents

* `StoredInv` and the ordinary contents along the represented edges (B1.1.5, B1.4.2–5). **Stated**:
  `StoredInv` and `ContentInv`, carried by `storedInv_preserved`, `contentInv_step`, `contentInv_run`,
  `init_contentInv` as conclusion. The authorities counted are the stored ones (`HeldBy`): active,
  derived and held by a place (S1 §65.1; B3.9.1, rows O8 and O3). The roots of dynamic storage that a
  place owns are not.
* The same along the edges of a compound form. **Stated**: `Ext.KeepsContent`, carried by
  `contentInv_step` and `contentInv_run`. One instance is established, in the test modules, for O17 to O19 (`arenas_keepsContent`).
* A read that gives a designation (B1.1.4–6, B1.4). **Stated**: `Demand.follow`, whose result is the designation of the authority stored in its leaf, or the contents. Results:
  `follow_reads`, `follow_binds`, `follow_residue`, `HasShape.unique`, `pointee_step`. Contents alone give no authority.
* A designation that a pure operation gives (B1.4.2–5, row Designate). **Stated**: `Projects`, a conjunct of `Contract`: a structural part of the place that an operand designates,
  through the same authority.
* Transfer acceptance and `HXfer`, at the request or by a richer representation (B1.4.5, B3.9.1). **Stated** for
  O4: `HXfer` is a conjunct of `Contract`, on the corresponding leaves, and `Legal` checks it. The static judgment
  establishes it from the types of the corresponding leaves (`ready_transfer`). The transfer phases of C5 are missing.
* Distinction of consumption, invalidation and validity end. **Stated**: `EndsValidityV`, `InvalidatesV` and
  `FixesV`, read on the actual step. The invalidation by the phases of C5 is missing.
* Ordinary `NoUncoveredAt`. **Stated**: a premise of the rule of the operations in `Derives` and a field of
  `SafeRel`, on the points of a fact. It removes no transition. For O3, O4 and O8 of an accepted plan it is a result, on
  every prefix (`attains_covered`, `prefix_covered`). The coverage of the phases of creation and of C5 is missing.

Target: preservation, on every program, plan, observation and prefix of the represented operations.
Premises: `KInvCA`, `HeldAtLeaf`, `DDSound`, `Ext.KeepsContent`. Excluded: C5, `issue` but for the instance of the test modules, effects without a
classified write, Atomic and Synchronized contents. `prefix_covered` has the premises of the line L5 of B3.12.1 instead. Results:
`prefix_covered`, `storedInv_preserved`, `succ_transfer`,
`succ_install`, `succ_release`, `succ_quiet`, `covered_effect`, `readV_binds`, `endV_contents`,
`contentInv_step`, `contentInv_run`. Remaining: the parts named missing above. Taken up in B7 for C5 and O11,
in B8 for the composition, and in Specification 4 for the types.

## `B1-R03` (receiver B3, then B7 and B8): end of validity and eligibility

* Effects of initialization and of the validity end on the state and the contents (B1.4.5).
  **Documented**: `effS`, `effV`, `ContentLeaf`; no predicate states them as a contract on histories.
* The state lemma `ValidityOnce.ends`, from formation, freshness and preconditions. **Stated**: `ValidityOnce`,
  on the records of a history (`Rec`), concluded by `run_validityOnce`. After an effective end, no later record
  fixes, reads or invalidates the storage.
* Eligibility after `Init`, `Moved`, `Uninit` and transfer. **Documented**: `succ_eligible` and `succ_loses` give
  the effect of a step, and `run_occurrences` the content occurrence of a leaf along a history (`occAt`). The
  history of eligible sources of B8.3 is missing. `Init` is not read as eligibility.
* No normative birth restriction. No such restriction is stated by the model.
* Local identity and dependency invariants for `IdsBound`. **Stated**: `IdsBound`, concluded by `run_idsBound`. On an accepted plan,
  `Corresponds` relates the live roles of the plan to the identities of a prefix (`prefix_names`), and each inserted end ends what it
  designates (`inserted_end`).

Target: every history from an initial configuration, on both machines, without termination nor completion of a
request. Premises: `InitContract`, `Ext.Lawful`, `Ext.KeepsIds`, `DDSound`. The records are read on the enriched
history, local steps included, and the own accesses of a compound form are not in `Touches`. Results:
`succ_usable`, `endV_keeps`, `dead_stays`, `ends_once`, `run_validityOnce`, `run_idsBound`, `run_occurrences`, and on the premises of
the line L5 of B3.12.1 `prefix_names` and `inserted_end`. Remaining: C5 and C7 (B7), `EndedCoherent` and the global traces (B8).

## `B1-R04` (receivers B4 and B6; Specification 4 for the interface of types)

* Modular calls, destinations, transfer, yield, reborrow and effects; the order §45/O4 before O7. **Stated** for direct calls:
  `Site` and `SiteOrder` for the preparation, `Pact` for the public contract, `Verified` and `SafeAccepted` for the judgment. The invocation runs on
  the machine (`Demand.enter`, `Demand.exit`, `Kont.frame`): it is not a head of `Ext`. See the duties `B4-O01` to `B4-O20`.
* The dependencies of a result. **Stated**: `Actual`, `Outlives`, `Covers`, `Pact.bound`. A contract without a bound permits none. No bound is inferred.
* Captures, indirect calls. **Stated**: `captures`, `resolve`, `Literal` with the fields `Feeding.lend`, `Callee.held`, `Callable`, `Environment`. See `B2-R06` and the tasks of B6.18.
* The eligibility of a declared interface, with `OB-C07` of the concurrency model. **Stated**: `Eligibility`, `Eligibility.Checked` on the signature
  alone. Result: `eligibility_public`; for a callable with an environment, `Callable.eligible` is declared and is not computed from its captures. The rule of the types is a parameter. Owed by Specification 4.
* Interface of types and effects. **Out of scope**: no source type is represented; `Contracts.LTy` is the type of a control-local value.

Target: programs with direct and indirect calls, recursion included, without extension head; one followed context, under the interference of the table.
Results: those of `B4-O13`, `B4-O19` and the tasks `B1` to `E5` of B6.18. The outcomes of a call are those of `B1-R05`. Taken up in B7 for the transmission to another context, and in Specification 4.

## `B1-R05` (receiver B5): outcomes, deferred actions, failures

* Reasons of exit. **Stated** for the return of a function with a channel: `Channel`, `Alternative`, `Returning`, `Rends`, `Func.Channeled`. The reason is that of
  the alternative that the prepared result holds. Results: `return_selected`, `renders_run`, `Chosen.error_iff`, `delivered_reason`, `closing_fixed`. The outcome
  of a call is `Reply`: `returned` without a channel, `success` or `failure` with one; the stops are apart (`Halt`: `trap`, `exhausted`).
* Deferred actions, legal cleanup under `B1-D01`. **Stated**: `ClosingCursor`. Results: `return_closed`, `call_closed`, `action_complete`, `skipped_body`. A failure
  that an action treats changes neither the reason nor the prepared result; a propagation that would leave it is an error of formation (`try_in_action`).
* Realization failures, with their attempts and effects (B1.3). **Stated** for the exhaustion of the stack, a global stop at a legal O6: `exhaustion_keeps`,
  `exhaustion_legal`, `exhaustion_twin`, `stop_adds_nothing`. The recoverable failure of a preparation is the error of a call that the plan of the site
  makes and handles (`Site.admission`); no primitive operation of the user code has a recoverable failure, and `Ext.FailTo` has no instance. The O14 of an
  automatic unit has the class `fail`, no continuation (`fail_no_step`, B2.1.4) and no exhaustion (`creation_never_exhausts`).

Target: direct calls, at every depth, both machines, every prefix; a discriminant on an ordinary leaf. Rest: a discriminant on another leaf (B7), the physical
guard and the diagnostic of an exhaustion (realization). The captures of an action: the task `D5` of B6.18. See the rows `A1` to `F2` of B5.11.

## `B1-R06` (receiver B7): interference on contents and registers

* The contents subject to interference. **Documented**: `V` is a shared component, and the transitions of
  every context change it by `effV`; no predicate states which changes are permitted.
* Rely and guarantee for `V` and the registers, `issue` included, and the guarantees by family. **Out of
  scope**: the families of guarantees and the register of `issue` are missing. `FactDom.rely` is a
  parameter; `Respects` is the premise that the others respect it.
* Availability, validity and exact value kept apart; O11 under `Observe` and Confined exclusivity;
  stability relative to independent invariants. **Out of scope**: the reference facts of B3 and the
  invariants they are relative to are missing.

Target: none. Results: none for this duty. `judge_run` and `judge_diverges` have `Respects` as a
premise and do not justify it. Taken up in B7, on the facts of B3.

## `B1-R07` (receiver B7): lifecycle, transfer and publication

* The observation C8 and the end C7 at the kernel (B1.3). **Documented**: `joinIface`, the request
  `Demand.join`, the inherited step of C7; no predicate states the protocol that B7 owes.
* The protocol of creation, by value included, and `StoredInv` under it. **Out of scope**: the phases of
  C5 (preparation, transfer, commitment, publication, installation) are missing. The identity installed
  by a phase is a field of `Out`, and its freshness a law of `Ext.Lawful`.
* Publication, ordered handoff and return, construction–publication–use, cancellation. **Out of scope**:
  the publications and their edges, the handles and the cancellation requests are missing.
* `EndedCoherent` (B1.6) and the closure of the lifecycle. **Out of scope**: the relation between the
  recorded end of a context and the resources, dependencies and duties it leaves is missing. It is
  neither assumed nor concluded: `NormalTerminal` is defined without it.
* Accepted movement and reads of `V` under all relevant schedules. **Out of scope**: see `B1-R02`.

Targets: the classes of C8 and the laws at the kernel, on every inherited state; the boot control and the
normal end, on every reachable prefix. Premises of the latter: `InitContract`, `Ext.Lawful`,
`Ext.KeepsBoot`. Results: `join_class`, `joinIface_laws`, `join_repeat`, `if03_kernel`,
`if04_kernel`, `run_bootInv`, `user_not_in_base`, `base_never_exits`, `bootCompleted_iff`,
`normalTerminal_iff`. Remaining: every part above. Taken up in B7, then in B8 for the closure.

## `B1-R08` (receiver B7): producers, sources and order

* Effects and labels of the represented operations. **Documented**: `Act.labels`, `effS`, `effV`,
  `publicHistory`; no predicate relates them to events.
* `EffectHandoff` from checked contracts, and the connection of `PC` to the obligations. **Out of
  scope**: both predicates are missing.
* `SyncOrdered` from checked contracts. **Documented**: the inherited predicate
  `Ern.ConcurrencyModel.SyncOrdered` is represented; nothing here derives it.
* Producers of O8, `issue`, constructions and unclassified logical effects. **Out of scope**: these
  effects have no represented request.
* The fixing history of a Synchronized content and eligibility after a return to `Init`. **Out of
  scope**: that history is missing. An observation of a Synchronized leaf is constrained by the domain
  of the machine and by the named protocol only (`Contracts.Protocol`).
* No `rf` on a non-Atomic content. **Documented**: inherited (`Events.Graph.RfWF`, S2 C34); nothing is
  added to it.
* Concurrent and creation `NoUncoveredAt`, `ObservedEffectsCovered`. **Out of scope**: missing.

Target: none. Results: none for this duty. Taken up in B7.

## `B1-R09` (receiver B8): composition

* `InitOK`: initial state and sources. **Documented**: `Program.init`, `InitContract`. The initial
  sources of an event graph are not related to them.
* `ElabOK`: **documented** for the constructions `Src` and `Stmt` only (`Src.elab`, `Stmt.elab`).
* `LocalPres` on `D(P)`. **Stated** for one context and a program without extension, with direct calls: `accepted_typed` gives the consequences of
  `SafeAccepted` on every element of `D(P)`, without a computed verdict. For a plan without call, `verdict_accepted` gives
  `SafeAccepted` from the computed verdict, and `verdict_typed` its consequences. No statement goes from the
  acceptance of a program to several contexts. `SafeAccepted` judges the entry and each function of the table:
  the body of each context that the program creates remains to be judged
  (B1.7, third judgment, row "Calls, actions and creation"). Taken up in B7 with the creation, then in
  B8 with the composition. `Judge` is a part of `Derives`, by `JudgeFor.derives`: it has no rule for scopes,
  regions, the introduction of a name, the registration of an action, nor the other requests. `Derives` has a
  rule for each represented form, the calls included, and `SafeAccepted` is stated with it (`SafeAccepted.of_judge` for the
  plans of the first one; `safeAccepted_iff` for a program without function). The results on the absence of a rule bear on `Judge` only.
* `ContentPres`: see `B1-R02`.
* `H3-Cover`, `GraphCover`, `EventSafe`, `VCoherent`. **Out of scope**: the transport from executions to
  `D(P)`, the correspondence of B8.3, and the coherence of contents with their history are missing.
  `SafeConcurrentTrace` is inherited and is concluded nowhere here.
* Generic `NoUncoveredAt`, `IdsBound`: see `B1-R02` and `B1-R03`.
* The renaming duties of P26. **Stated** for the designation and the verdict, on the names, the registration sites and the scopes of a
  source: `Alpha`. Results: `designate_ren`, `judge_ren`. The renaming of an execution, `EndedCoherent` and the refinement duties. **Out of
  scope**: see the duties above and the lines of B3.12.1.
* Inhabitation on one common witness. **Out of scope**: the transfer C5 of that witness is missing.

Targets: the local correctness of the judgments on any fact domain, extension and machine, for one
context under a rely; the domains on every represented program; the contents as above. Results:
`judge_sound`, `judge_no_reject`, `judge_wait`, `judge_run`, `judge_diverges`, `not_derivable`,
`derive_sound`, `derive_no_reject`, `derive_wait`, `derive_run`, `derive_diverges`, `not_derives`, `derive_complete`,
`init_contentInv`, `execType_exec₀`, `execVal_exec₀`, `exec₀_preExec₀`, `verdict_accepted`, `verdict_typed`, `verdict_raw`,
`designate_ren`, `judge_ren`, `modular_run`, `accepted_run`, `accepted_typed`, `substitution`. Remaining: the composition, and every part above. Taken up in B8.

## `B1-R10` (receivers B8, and the realization in Specifications 4, 8, 10, 11 and 13 by contract)

* Correspondence of the producing history with an event graph, at the grain of phases (B1.8, B8.3).
  **Documented**: `EventSide.Corresponds` is a parameter without a law, so nothing is stated on access,
  content, identity, storage history, graph-only events or phases within a step.
* Justification of contents, initial values and observations. **Documented**:
  `EventSide.ContentJustified`, likewise.
* Event graphs, their consistency and their finite causal past. **Documented**: the inherited objects
  `Events.Graph`, `EventConsistent`, `FiniteCausalPast` are used unchanged. The inherited
  correspondence of fragment F is at the grain of one event per step; only the test modules
  instantiate `EventSide` with it.
* `ValidityCorr`, `EffectHandoff`, coverage, `CtlAtomic`, Q1–Q4. **Out of scope** at the grain of phases.
* `Realize`, the prefixes before a danger included. **Out of scope**: the concrete behavior of a program,
  its physical accesses and the danger itself are missing.

Target: the domains. Results: `execType_exec₀`, `execVal_exec₀`, `exec₀_preExec₀`. The duties
`OB-C19`, `OB-C20`, `OB-C22` and `OB-C27` stay with the owners that the specifications give them.
Taken up in B8; the realization stays owed by the later specifications.

## `B2-R01` (receivers B3, then B4, B5, B6 and B8): regions, targets, exits and closing

* Rules of regions, targets and exits, coherence of activations. **Documented**: the plan
  and its formation (`Plan.Formed`), the elaboration (`Stmt.elab`), the closing (`Activation.agenda`).
  `FrameCoherent` states the coherence of a control with its invocation, on the whole stack. No target of a transfer is outside of
  its invocation (`Func.Formed`, `move_invocation`).
* Creation of storage and witness of the final closing, entries that are not complete and fresh turns
  included. **Stated**: `ClosedAt`, `Landing`, as conclusions.
* The omitted domains: creation and other
  contexts (B7). **Out of scope**: their forms are parameters (`Ext`). The direct calls, the failures inside an action and the regions of the protocols that an
  error abandons are represented.
* The roles of these forms in the plan (B3.2). **Documented**: `Decls`, `Ref`, `Decls.link`. The designation and
  the static judgment read the same positions, on the skeleton of the plan (`Skel`).

Target: every prefix, at every depth of call, both machines, every interleaving. No premise supposes the
legality of a later O13, the progress, or the completion of a closing. Premises: `Ext.Lawful`,
`DDSound`, `KInvCA` and `ControlLive` at the start. Excluded: the forms of `Ext`. Results:
`activations_fresh`, `units_distinct`, `exit_path`, `end_path`, `run_units`, `epilogue_units`,
`structured_order`, `loop_order`, `closed_at_landing`, `frame_coherent`, `unit_stable`, `body_closed`, `run_order_in`. On an accepted plan, with the premises of the
line L5 of B3.12.1: the control stays at a node of the plan whose roles have the identities of the state (`carried_run`, `prefix_names`), and
no closing requests an illegal operation (`judged_run`); on an accepted program with calls, the same without a name for each node (`accepted_run`).
Remaining: the omitted domains, and `structured_order` for a source with calls. Taken up in B7 and B8.

## `B2-R02` (receivers B3, B4, B8 and the realization): provider and capacity

* The formation, the bound and the hygiene of a plan with its inserted ends (B3.1.1). **Stated**: `Plan.Formed`,
  `Plan.peak`, `Plan.Tidy`, as conclusions of `designated_formed`, `designated_peak` and `designated_tidy`. An
  inserted end names a role by a name of the source, never by an internal place.
* The bound in places of a finite plan, and the absence of `fail`. **Stated**: `Capacity` and `FragmentEntry`,
  carried by `capacity_suffices` and `if02_on_fragment`.
* Installation and initialization of the provider and of the owner places in the frame of a body. **Stated**: `Supplier`, concluded from the actual
  O6 and O10 of a call by `supplier_start` and `site_supplies`, and kept to the end of the body, nested calls included (`supplier_run`,
  `supplier_right`). For the entry of a program, `FragmentEntry` still has them as premises.
* The capacity of a function, by activation. **Stated**: `Func.Tidy`, `Func.reserve`. Results: `supplier_alloc`, `site_never_fails`. The bound is that of
  the body, and the depth is not in it.
* Adequacy of shapes and parts: root and parts of a unit, elements of zero size, partial aggregates.
  **Documented**: `UnitShape`, `Layout`; no predicate relates them to the types.
* `K.Deallocable` and `K.FreeCompat` on the identities allocated. **Documented**: conditions of the O13 of a
  unit (`FreePre`), never supposed at the allocation. Owed by the provider contract.
* The actual allocation and release, metadata, physical capacity, alignment and fragmentation. **Out of
  scope**: the concrete provider is missing. Owed by B8 and the realization.

Target: a finite plan without extension head, with static shapes, on every prefix of both machines: the entry of the only live context, with its
calls (`supplier_if02`, `supplier_load`), and each activation of a function, whatever the contexts. Premises: `FragmentEntry`, `Capacity`, `DDSound`,
the bound within the capacity. Excluded: bytes, alignment, fragmentation, dynamic sizes, the physical stack that a recursion uses. Results: `fragment_load`, `load_step`, `capacity_suffices`, `designated_peak`, `designated_tidy`. The
bound is on an abstract count of places and says nothing of the use of a physical stack. For an accepted plan whose bound is within the
capacity, no automatic O14 fails on any prefix (`judged_run`, `verdict_run`). Its premise `Capacity` is the contract of the provider, and
the installation of the provider is that of the entry `Declared`: a place of the frame of O6, initialized by the prefix of the program. The
clause `Clause.capacity` of the static judgment compares the units due at a node with the declared capacity; it is a check of its own, and
the result reads the bound of the plan. Taken up in B8, then in the realization.

## `B2-R03` (receiver B3, then B5, B7 and B8): legality of the ends along a path

* The plan of ends of rights, O3, O12, O13 and O7, reset for reuse and earlier placement included. **Stated**:
  `Designated`, a relation between the declarations, a base plan and its only designated plan, without a legality
  verdict. It is computed by `designate`. The structural ends stay those of B2.
* `EndAdmissible` along the paths. **Stated** as a check of each represented end (`EndsOK`), and by the clause
  `Clause.duty` of the static judgment, on the finite facts of the due contents. An operation that overwrites a content declares what
  becomes of its duty (`Rules.settles`), and it is refused without this declaration (`overwriting`). Results: `inserted_end`, `verdict_typed`.
* The acceptance criterion on paths. **Stated**: `Judged`, the static judgment of the designated plan, as the
  least solution of its equations (`Flows`) with the obligations of each node (`Static`).
* That an accepted source is safe on its executions. **Stated**: `SafeAccepted`, concluded from the verdict by `verdict_accepted` under
  the premises `Contracted`. See the line L5 of B3.12.1 for its domain.

Target: every declaration, contract and base plan of the represented forms. No acyclicity and no local rule is
supposed, and no other plan is searched after a refusal. Results: `designate_iff`, `designated_unique`,
`designate_total`, `erase_designated`, `Decls.Ends.unused`, `Decls.Ends.first`, `Decls.Ends.once`, `judged_iff`,
`judge_iff`, `judge_total`, `verdict_accepted`, `verdict_typed`, `inserted_end`. The coverage of the demands is on the paths of the flow;
`carried_run` takes it to every prefix. The converse is not claimed: a safe source may be refused.

B5 adds, for a plan given with its ends: the withdrawals of an abandoned protocol, exact, in their order, each legal when it is due
(`protocol_withdrawn`, `nested_withdrawal`, `withdrawal_legal`); the closing of a selected return, up to its landing (`return_closed`); the O13 of the storage that
a match consumes. Rest: the designation of the ends around an interrupted protocol (the ends of its region are data of `Site.sealed` and `Literal.plan`), the
interference (B7), the composition (B8).

## `B2-R04` (receiver B4): invocation and result

* Evaluation of the arguments and preparation. **Stated**: `Site`, `SiteOrder`. Results: `site_order`, `ends_before_takes`, `Operands.inventory`.
* Transfer of the operands. **Stated**: `Inst.Ready`, `PrologueInv`. Results: `prologue_enters`, `prologue_legal`, `prologue_requests`, for the sources that hold no
  authority, own no storage and have no dependency (`Plain`).
* Protection under O6 and O7. Results: `entry_holds`, `entry_hides`, `site_enters`, `reservation_guards`, `suppresses`, `release_modes`.
* Implicit accesses. **Stated**: `Sig.implicit`, `Site.implicit`, yielded in the declared order.
* Preparation, delivery and dependencies of a result. **Stated**: `Delivery`, `Destined`, `Disciplined`, `Covers`. Results: `delivers_once`, `delivery_legal`, `delivered`,
  `exit_keeps`, `exit_reanchors`, `modular_awaited`, `modular_covered`.
* The payload of a transfer inside an invocation is a value of the control (`Ctl.pay`), kept during a closing (`ClosedAt`).

Target: direct calls, on both machines, every prefix and depth. The failures of a preparation: `B4-O15`. Captures and callable values: `B2-R06`. Remaining: the interference
between the final O4 and the O7 (B7). See the duties `B4-O02` to `B4-O16`.

## `B2-R05` (receiver B5): reasons, failures and error actions

* Classification of an outcome as a reason. **Stated**: `Returning.Selects`, `Rends`, `Func.Channeled`. Results: `return_selected`, `Chosen.error_iff`,
  `delivered_reason`.
* `try` and the consuming match. **Stated**: `Scrutinee`, `Matching`, `Trying`, and the order `Handled`. Results: `try_match`, `handled_order`.
* Composition of errors. **Stated** for one direct injection: `inject`, on resolved domains. Results: `inject_same`, `inject_some`, `inject_undeclared`. The
  attribute of the source that declares a variant is not chosen by the specification. Owed by Specification 4.
* `errdefer`. **Stated**: the filter of a registration (`ActDecl.errOnly`, `ActDecl.selected`) reads the reason of the transfer. Results: `chosen_error`,
  `skipped_body`.
* Failures in an action. **Stated**: `ClosingCursor`; the cursor stays on the action until its body and its closings are complete (`action_complete`). An
  action has no target outside of itself (`Action.Formed`, `try_in_action`).
* Exhaustion before an entry. **Stated**: `Halt.exhausted`; see `B1-R05`.
* Partial captures. **Stated**: the withdrawals of an interrupted literal (`Guarded`, `Literal.guarded`) and what a nested production has already moved. Results: `literal_withdrawn`,
  `withdrawal_keeps`, `Literal.moves_plain`. In the test modules: `building_fails`, `unregistered_owed`, `covered_runs`, `source_refused`, `moved_runs`.
* A classification that changes during cleanup. The clause is a duty addressed to B5, and B5 answers it: the
  reason is fixed at the start of the closing (B5.6.1–2), and it stays stable for a failure inside an action
  (B6.11.4). The two texts do not conflict. Results: `closing_fixed`, `renders_run`.
* Prepared values of an action that the reason does not select (B5.6.1). They end by the lists `ScopeDecl.ends` of this way out, before the first action of the
  closing (`skipped_body`). The designation fills these lists for a plan without call; the static judgment refuses
  a prepared observation in conflict with a later modification on the edge that keeps both.

Target: that of `B1-R05`. Rest: interference (B7).

## `B2-R06` (receiver B6): callable values and captures

* The schema of the captures (B6.2). **Stated**: `captures`, `refusals`, `resolve`, on resolved occurrences and a catalogue of the outer bindings.
* The construction of an environment (B6.3). **Stated**: `Captured`, `Literal`, `LiteralOrder`. The environment is a value of an ordinary place.
* The contract of a callable value (B6.6–B6.8). **Stated**: `Environment.Whole`, `Callable.ContractUse`, `Callable.contract`, `CanInvoke`, `Terminable`.
* The selection of a function by a value (B6.6.2, B6.14). **Stated**: `Callee.held`, `Program.select`, `Dom.assoc`: the private association of a code and of its data is a part of the domain
  of facts of the acceptance, and the public contract does not name it.
* The escape of a resource (B6.9). **Stated**: `Covers`, `Outlives`, `Renewed`; the paths through what the operands designate are read on the actual state after the O7.
* The transfer of obligations (B6.8, B6.11). **Stated**: `Relinquished`, `Rec.Discharges`, `Owing`; an action keeps its captures as contents and authorities of places, and its registration names them.

Target: programs with direct and indirect calls, recursion included, without extension head; both machines; every prefix; one followed context. Results: those of the tasks of
B6.18. Rest: the elaboration from a source, the types of the captures, the inclusion of interfaces and the other contexts. Owed by Specifications 4 and 6 and by B7.

## `B2-R07` (receiver B7): concurrent guarantee of a closing

* The guarantee on `depend`, its rely, and the stability of a unit under every operation of the other
  contexts. **Out of scope**: O5 is a request of the user code, and the guarantee is missing. `unit_stable`
  has the isolation of the unit on its prefix as a premise (`Isolated`), and does not justify it.
* `hb` between a closing and the uses of other contexts, concurrent effects of the provider, cancellation,
  completion of C6 and C7. **Out of scope**: missing.
* A context that ends inside of a scope with due units. **Out of scope**: the end C7 of a user context is a
  phase of an `Ext`, which may request it anywhere. The closing of its units before this end (B2.8.2) is owed
  by the protocol of B7.

Target: none. Results: none for this duty. Taken up in B7.

## `B2-R08` (Specification 4, and Specifications 5, 9 and 10 where needed): type contracts

* Content of `EndAdmissible`: permission of an implicit end, partial values, zero sizes, generic constraints,
  verified terminators. **Stated** as a parameter: `Contracts.EndAdmissible`, checked at each represented end
  on the parts that end there. No content is given to it.
* Values that end by transitive death. **Documented**: the ending part of an O12, an O13 and an O7 includes
  the storage that dies with it (`EndsOK`). The duty of a content is a content of `Contracts.EndAdmissible`: the
  test modules inhabit it with a duty that O4 moves, that an operation discharges, and that no end abandons.
* What the static judgment reads of this contract. **Stated** as a premise: `Rules.Declares.ends` and `Rules.Declares.releases`, for the
  contents without a duty (`Rules.owes`). The result of an observation of an Atomic leaf has an unknown duty.
  `Rules.Declares.releases` requires the end of every authority taken as its own carrier to be admissible: a contract where an authority that a
  frame holds carries a duty of its own satisfies no such premise, so the results of an accepted verdict say nothing under it (line L5).
* The duty of a value at the exit of a call: a result carries it to its destination with its content, and an O7 that abandons it is illegal. In the
  test modules, with and without bytes: `duty_abandoned`, `duty_delivered`, `duty_remains`.
* Verified terminators (B5.6.4). **Stated**: `Sig.endSelf`, `Contracts.Discharges`, `Pact.Settles` with the bound of each outcome, `Relinquished`. Results:
  `modular_relinquished`, `accepted_relinquished`, `residue_refused`, `loss_refused`. The discharge is a parameter of the contracts of the resources, fixed for the whole program: which operation ends a duty is
  the protocol of the resource, and neither a function nor a table chooses it. The duties and the discharges of the test modules are declared data; `forgetting_refused`: a caller of a function that discharges nothing is accepted for no table.
* The duty of an environment (B6.8.2–4). **Stated**: `Environment.Burdened`, `Terminator`, `Terminable`; no duty is deduced from a captured access. Results: `terminated`, `unterminated`,
  `accepted_ends_nothing_due`. The copy of a capture is a read whose contents the contracts of the types allow: which types can be copied is a rule of Specification 4.
* The local use of a recoverable result (B5.1.4). **Stated**: `LocallyUsed`, decidable, on resolved outer types and contexts. Results: `alone_refused`, `received_used`,
  `within_used`. It says nothing of a duty.
* Contracts of pattern binding, copy and move; recycling of containers. **Out of scope**: patterns are given as
  resolved tests and binding declarations (`Test`, `Arms`).

Target: the ends of an accepted program for the check, the calls of `end self` functions for the terminators. Results: `closed_at_landing`, for the checks along a
closing (`ObligationsChecked`), `verdict_typed`, where each end of an accepted plan is admissible under this premise, and `accepted_ends` for a program with calls. Owed by Specification 4; the uses are taken up from B3 on.

## `B2-R09` (receiver B8, and the realization in Specifications 8, 10, 11 and 13): composition and realization

* The postconditions of `ScopeClosed` beyond `ClosedAt`. The rights and the supports of a result at the first landing. **Stated** for one
  invocation: `Supported`, `Attributed`, concluded for an accepted plan by `landing_result`, separately from `ClosedAt`. The roles of the
  result of a call (B4), concurrent guarantees and `LifetimeOrdered` (B7), composition (B8). **Out of scope**: their
  objects are missing.
* Correspondence of a closing with events, `hb` and validity events (B2.8.5). **Out of scope**: an O13 is an
  operation with labels (`Act.labels`), and no event is related to it.
* Provider and stack at the realization, reuse of bytes and physical identities. **Out of scope**: the
  realization is missing.

Target: none beyond `closed_at_landing` and `landing_result`. No closure of this duty. Taken up in B8, then in the realization.

## Lines of B3.12.1

Each entry gives the parts of its line by conclusion, then the checks that await another chapter. "The flow"
is the set of the nodes and symbolic states that `Decls.Reached` gives for the declarations and the skeleton of a
plan; a result on the flow bears on no execution, except `located_flow`, which gives the node of a control and says nothing
of its symbolic state.

### Line L1, P26, `B1-R01`, `B2-R01`: roles, routes and frames

* Fresh activations and injectivity of the live roles (B3.2.1). **Stated**: a name `Ref` for the instance of a
  site, with its age, and the causes `multiple` and `collision` of a formation error (`Decls.Doubled`,
  `Decls.Collides`), for a right and for a value. Target: every reached edge. Results: `carry_injective`, `Decls.corr_inj`, `flow_finite`. On
  executions: `Corresponds`, a partial map from the names to the identities, injective on each kind, that covers what is live. Result:
  `prefix_names`, on every prefix of an accepted plan.
* Explicit absence. **Stated**: an absent role has no entry in `Sym`, no identity in a `Naming`, and each fact on it is false
  (`Corresponds.absent`).
* Ownership after an O4. **Stated**: `Decls.transport` on the flow, `transferring` on the facts, `succ_transfer` on the kernel. Results:
  `follows_transfer`, `prefix_transfer`: the same names designate the same identities after the operation, with the holders, the owners and
  the dependencies at the corresponding places. The description of the flow (`Sym`) and the facts are related through the nodes only.
* Substitutions of an edge and routes (B3.2.1–2). **Documented**: `Decls.common`, `Decls.route`; an operation searches no
  other provider.
* Commutation with a renaming (P26). **Stated**: `Alpha`, an injective renaming of the names, the registration sites and the scopes, with
  its action on `Decls`, on `Rules` and on the plans. Results: `designated_ren_iff`, `Decls.faulty_ren` and `judged_ren` for the relations,
  `designate_ren` and `judge_ren` for the computed results, errors and unmet obligations included. The
  designation receives no identity of the kernel (`designated_skel`). A renaming of the labels of the blocks and that of an execution are missing.
* Coherence of the frame of a control. **Stated**: `FrameCoherent`, and `run_stack` for its callers. The roles of a call are fresh at every depth
  (`entries_apart`, `site_given`).
* The protocols that an error abandons (B5.5.1). **Stated**: a reservation is indexed by its protocol, its occurrence and the fresh identity that the O1 binds
  (`reservedOf`, `EarlyInv`). Results: `outstanding_fresh`, `protocol_start`, `protocol_withdrawn`, on actual histories, recursion included. The internal names of a
  site, of a literal and of a return are private to them (`Guarded.Formed`).
* Checks that await: the roles of a call in `Flow0` and their renaming (`Alpha` is for a plan without call);
  B8 for the composition.

### Lines L2 and L3, F3: demands, frontiers and order of the ends

* The flow and its demands (B3.5.1–4). **Stated**: `Decls.Reached`, `Decls.uses`, `Decls.persist`, `Decls.sups`,
  `Decls.bars`, and `Least`, the least solution. Results: `solve_iff`, `solve_total`, `Decls.Ends.unused`.
* Occurrences of a content, transfer and reuse (B3.5.5, step 1). **Documented**: `Decls.opened`, `Decls.establish`,
  `Decls.moved`; the causes of a collision. On a history: `occAt`, `run_occurrences`. No theorem relates the
  occurrences of the flow to those of a history.
* The inserted ends on the executions. **Stated**: `EndsAt`, `Over`. Result: `inserted_end`, on every prefix of an accepted plan: the demand of
  the end is legal and admissible at its boundary, what it designates is live before it, and over after each of its successes.
* The operand of an inserted end. **Documented**: among the names of its role, the first that the source mentions (`Decls.mentions`). The
  choice is not observable; this order commutes with a renaming.
* Unique ends on every path (B3.5.5). **Stated**: `Decls.Ends`, `Decls.Places`. Results: `Decls.Ends.first`,
  `Decls.Ends.once`, `Decls.Places.unique`, `designated_unique`.
* Rank and precedences (B3.5.6). **Stated**: `Queue`, `Cyclic`, `Decls.Precedes`. Results: `Queue.unique`,
  `Queue.exists_iff`.
* The ends of the members of a joint end (S1 §69, §70). **Documented**: `Decls.raze` and `Decls.bury` on the flow,
  `Dies` on the kernel.
* The calls. **Out of scope** of the computation: the flow has no edge for a call (`placement_form`, `designate_error`). The reservations, the supports and
  the ends of the protocol are those of the site, given with it (`Site.stages`), and the modular judgment checks their maintenance.
* The occurrences of a preparation, their persistence and their ends on arbitrary ways out (B5.4.1, B5.5). **Stated** for a site, a literal and a match: `SiteOrder`,
  `LiteralOrder`, `Handled`, `Traversed`. Results: `literal_order`, `handled_order`, `outstanding_keeps`, `protocol_withdrawn`. They are on executions, and the flow
  has none of these forms.
* Checks that await: the computation of the calls, of the ends around an interrupted protocol and of the substitutions of an outcome; B8 and the realization for the
  refinement of a placement.

### Line L4, F2: finite facts and queries

* The finite vocabulary of a plan (B3.6.1). **Stated**: `Vocab`: its names, its internal literals, its roles with the common positions, its
  types and its sites. Results: `vocab_bounded`, `vocab_decides`: two valuations that agree on it give the same truth to every obligation and to
  every announced effect. The facts of an entry are exact on it only.
* The finite domain and its three-valued queries (B3.6.1–2). **Stated**: `Atom`, `AState`, `Query.may`, `Query.Must`.
  Results: `Query.may_of` and `Query.must_holds`, for a valuation of the atoms; `Query.may_exact`, on a state
  that gives one truth to each atom, for a query without the unknown constant; `Query.may_mono` and `Query.must_anti`.
* Paths of the actual graph, no edge being absent by default (B3.6.4). **Documented**: `Plan.flow`, on `Skel.succ`, whose
  edges contain every declared issue whatever the obligations are. Results: `At.tau`, `At.done`, `located`,
  `designated_located`, on every prefix of a formed plan without extension, or of the designated plan of a formed one, on both
  machines: each step of the control follows an edge, that of the actual
  alternative and issue. `flow_covers` gives the same nodes to the flow of the designation.
* Least solution, joins and loops (B3.6.5). **Stated**: `Flows`. Results: `flows_least`, `flows_closed`, `flows_iff`,
  `flows_total`, `Plan.check_iff`, `Plan.check_mono`, `Plan.check_total`.
* Queries on the frozen state, and on the state after O4 and O8 (B3.6.3). **Documented**: `oblsAt`, `Eff.post`,
  `Query.may_subst`. Each obligation has the clause of S1 that it transcribes (`Clause`).
* The common positions of a join (B3.2.1, B3.5.6). **Documented**: `merging` renames the facts on each edge that arrives there, by the
  correspondence of the designation, and creates no authority. Result: `follows_merging`.
* No undocumented exclusion. The queries have two frames, that of the entry and that of its caller; O7 is judged at
  the end of the entry only. **With three frames, `anchorOK` does not compare the calling frames with each other**: an O5 from a place of the
  oldest frame to a root authority of an intermediate frame would pass the judgment, and S1 §64.3 refuses it. This comparison remains owed by a
  computation of the calls. The derivations check the order of the anchors on the actual state, whatever the number of frames; in the test modules,
  `middle_refused` and `middle_twin` have three frames.
* Independent outcomes and refinements. **Documented**: the issues of a CAS are two edges. No fact of a test is kept:
  two tests of one value are not correlated.
* Checks that await: the finite facts of a call and the verdict `B4-T20`, with the computation of the calls; B7 for the classes Atomic and Synchronized
  under interference.

### Line L5, F1: from the facts to the executions

* An interpretation of the atoms on the configurations of the machine. **Stated**: `Naming`, a partial map from the names `Ref` and the pinning
  sites to the identities; `Means` and `Roles` for the facts on the roles, `Keys` for those on the names; `Rep` for a state, and `Track` for a
  control at a node. The recorded provider of a holder (`via`) and the announced duty of an Atomic leaf, for which a state has no component, are
  read from the facts themselves.
* Its preservation. Results: `Track.arrive` and `Track.tau` for the edges without demand, the joins included; `Track.request` for each edge with
  a demand, from the `advance_` results of each operation; `Declared.entered` at the start of the plan. `flows_tick` and `static_true` take them
  to the least solution.
* The legality of each demand from the obligations of its node. Results: one `ready_` theorem for each operation on places and authorities, and for
  O13 and O7. The contracts of `value` and `pure` are in `Rules.Declares`. The precondition and the absence of `fail` of an automatic O14 come from the
  bound of the plan and the capacity of its provider (`Served.room`, `capacity_suffices`), not from its obligations (`creation`).
* An accepted source is safe on its executions. **Stated**: `SafeAccepted`, and the conclusions on `TypedPre`. Results: `judged_run`,
  `static_accepted`, `verdict_accepted`, `verdict_run`, `verdict_typed`, and `verdict_raw` for a program without an Atomic leaf.
* Target: a plan that the verdict accepts and that satisfies the premises below, on every prefix, cut and infinite element of the typed machine; one
  context and one invocation, without extension head. No success of a demand and no progress is assumed.
* Accepted plans outside of this target. By the hygiene (`Plan.Tidy`), each unit has the reserved provider and a reserved owner slot, which no name of
  the source designates (B2.1.4): a plan whose unit is owned by a place that the source names is judged, and no result is given on its executions. By
  `Kinded` and `Declared`: no place of the frame nor of a unit is Synchronized, and no binding of the entry is a scalar. By
  `Rules.Declares.releases`: no authority that a frame holds carries a duty of its own (`EndPart.authority`; B3.7.3).
* Premises. Of the source: its formation, its hygiene and its bound. `Contracted`: the contracts of the start, the declared entry (`Declared`), what
  the contracts guarantee of the data of the judgment (`Rules.Declares`), the capacity of the provider, and the contracts of identity
  (`Grants`). For an entry with statics or parameters, `judged_run` takes the represented entry `Entered` as a premise: `Declared.entered`
  concludes it for a frame that O6 creates without either.
* Preservation from facts given by points, with independent premises. **Stated**: `Derives`, `SafeRel`. Results:
  `derive_sound`, `derive_run`, `derive_complete`, `SafeAccepted.of_rel`, `safeRel_of_static`.
* The calls. **Stated**: `Derives.call`, against the table; `Implements`, for each function; `Stands`, the relation on the stack of the open invocations.
  Results: `modular_run`, `modular_safe`, `accepted_run`, `accepted_typed`. `derive_sound`, `derive_run` and the other results on `Accepts` are for a table without
  contract; `derive_complete` and `SafeRel` are for a plan without call.
* Checks that await: the completeness for the calls; the forms of `Ext`; B7 for the stability and the concurrent invariants.

### Line `B2-R03`, H20: closing of an accepted plan

* The suffix of a closing, the selected actions in their order, the partial preparations and the distinct O13 and
  O7. **Documented**: the machine of B2 executes the designated plan without another rule. Results: those of
  `B2-R01`, `Plan.atEdge_uniform` for the bodies whose ends depend on the closing edge, and `judged_run` for the legality of each of their
  demands.
* `ScopeClosed` as a postcondition only. **Stated**: `ClosedAt`, concluded by `closed_at_landing`; it is a premise of no
  rule of `Derives` nor of `Static`. The rights and the supports of the result at the landing: `landing_result`.
* For the return of a function with a channel: `return_closed`, `return_delivered` and `call_closed`, without a verdict.
* Checks that await: B7 and B8 for the composition.

### Line `B2-H16`: common roots

* Dependency on a common root: O12 of a part blocked, O13 of the unit possible; O5 on one part only.
  **Documented**, by the requests of the kernel. Results in the test modules: `common_root`, `part_only`.
* Checks that await: none is named by the line.

### Line `B2-H17`, A150, A160: reuse

* `Quiescent` after O12, `QuiescentStrong` of a new place, and no strong quiescence after O12. **Documented**.
  Results: `endUse_quiescent` (premises `WF3`, I1, a right founded on a root), `quiescent_of_new`, `alloc_quiescent`,
  `enter_quiescent` (premises `WF3`, I3, `PinsExisting`, no static pin at a new index); in the test modules, the negative
  case `descendant_survives`.
* A repeated O12. Results: `endUseEff_idem` for the effect, `endUse_repeat` for the legality.
* Checks that await: B7 for the stability.

### Line `B2-R08`, EX-22: termination duties

* An inhabited `EndAdmissible`, with a duty that is kept by O4, discharged, and never abandoned. **Stated** as the
  parameter `Contracts.EndAdmissible`, inhabited in the test modules on a partial value, a value of zero size, an
  owner that is not initialized, and a replacement.
* The duty of the storage of an owner moved by O4 (`moved_owner_duty`), and an ordinary write over a due content (`duty_overwritten`), in the
  test modules.
* Checks that await: Specification 4 for the contracts; B4 and B7 for a completion handle.

### Line `B2-R02`: provider

* Isolated slots, budget and restitution. **Stated**: `Reserve`, `FragmentEntry`, `Capacity`. Results:
  `capacity_suffices`, `designated_peak`, `designated_tidy`. In the test modules, `entire` has its provider in the
  prefix of its entry.
* The installation in the frame of a call: `Supplier`, `supplier_start`, `supplier_run`, `site_never_fails`; in the test modules, `bare_refused`, `host_supplies`,
  `dig_fits`, `dig_never_fails` and `dig_short`.
* Checks that await: B8 and the realization for the physical capacity and the release. A
  number of places is no bound in bytes.

### Line L6, `B1-R02`: stored rights and contents

* The components of `StoredInv`, `HXfer`, the transfer of contents, `NoUncoveredAt`: see `B1-R02`.
* Preservation by O3, O4, O8, O9, O10, O12, O13 and O7: `storedInv_preserved`. The coverage that O3, O4 and O8 need comes from the verdict
  (`prefix_covered`), and `Rep` keeps both invariants on every prefix of an accepted plan.
* At a call: the O4 of the prologue and of the delivery carry the contents leaf by leaf (`ready_done`, `delivered`), and `HXfer` is a condition of both. In the test
  modules: `delivered_pair`, and `types_differ` for two leaves of different types.
* Checks that await: Specification 4 for the types; B7 for O11 and C5; B8.

### Line L7, `B1-R03`: end of validity

* `ValidityOnce`, `IdsBound`, transitive deaths, freshness: see `B1-R03`. No end of validity is given to a `Moved` leaf
  nor to the main place of an O12 (`endV_keeps`).
* At the O7 of a call: the frame, the storage that it owns transitively and the authorities that it holds end once, and nothing is active again
  (`call_exit_ends`, `never_again`, `run_validityOnce`, `run_idsBound`). An O4 ends no validity (`moved_keeps`).
* At the O13 of a unit that an error leaves (B5-T20): in the test modules, `freed_untouched` (on every execution, this O13 is an
  `EndsValidityV` of each content of the unit, and no later step is a `Touches` of it), `ending` (its premises, on an execution), `late_contact`
  (a read after it is a refused request) and `late_apart` (the same read of another leaf). The general statement stays `run_validityOnce`, on its domain.
* Checks that await: B7 for C7, B8 for `EndedCoherent` and the global traces.

### Line `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: interfaces of the next chapters

* The calls, their results, their reborrows and the updates of their routes: see `B1-R04`, `B2-R04` and the duties of B4.9.
* The outcomes and the failures of a preparation: `B1-R05`, `B2-R05`, `B4-O15`.
* The captures and the escapes: `B2-R06` and the tasks `A1` to `E5` of B6.18.
* Checks that await: B7 for the cancellation.

### Line L8, `B1-R06` to `B1-R08`, `B2-R07`, H19: interference

* An explicit rely. **Stated**: `Dom.rely`, with the stability of each fact in `Derives`. Results: `derive_wait`, and in the
  test modules `resumed_refused` and `resumed_derived`, where the interference is the end of a child.
* The static judgment has no interference: it is for one context.
* Checks that await: B7 for O5 by another context, C5, C43, the handoffs, the pins and the guarantees.

### Line F3, `B1-R09`, `B1-R10`, `B2-R09`: correspondence

* No other part is represented than in the entries of these duties above. No synchronization is given to an O3.
* Checks that await: B8 and the realization.

### Line L9, P31, P35 to P37: local preservation

* No rejected request at a point of a derivation, on every prefix. **Stated**: `Assured`. Results: `derive_sound`,
  `derive_no_reject`, `derive_run`. No execution is removed: the domain is that of `Step`.
* The same from the verdict of the static judgment. **Stated**: the conclusions on `TypedPre` of `verdict_typed`: no rejected demand, each
  demand at a cut legal, no failed O14, each end admissible. `verdict_raw` gives them on `PreExec₀` when every leaf is ordinary; with an Atomic
  leaf, a raw observation outside of its type is not in this domain. One context: see the line L5.
* The same for a program with functions, from the modular judgment. **Stated**: the conclusions on `TypedPre` of `accepted_typed`, on every depth, prefix and
  divergence; `accepted_run` on both machines.
* The same for each outcome of a call, for the stops, for the withdrawals of an interrupted protocol and for the end of an entry with a status: `modular_resumes`,
  `accepted_stops`, `accepted_withdrawal`, `accepted_status`. In the test modules, four accepted programs whose contracts distinguish the success and the error: `file_accepted`,
  `borrowed_accepted`, `twice_accepted`, `reserved_accepted`, on both machines.
* Checks that await: B8 for the interfaces, `GraphCover`, `EventSafe` and `VCoherent`.

## Duties of B4.9

Domain of the results, unless an entry says otherwise: programs with direct calls, recursion included, without extension head; both machines; every
prefix, depth and interleaving. The followed context is judged; what the other contexts must keep is `Table.rely`, or a named premise.

### `B4-O01` (B4, B3 reference; P23, P26, L1): association, occurrences and renaming

* The association of the operands and the textual order. **Stated**: `Written.param`, `SiteOrder`. Results: `site_order` (an association by name permutes no
  evaluation), `entries_apart` and `site_given` for the fresh occurrences.
* The reassociation of full plans, and the renaming of the roles of a site. **Out of scope**: no relation between plans is represented, and `Alpha` is for plans without
  call. Owed by the reconstruction of B3, then B8.

### `B4-O02` (B4; §45, O6, `B1-R04`): fresh reborrows, roles and exclusive yield

* **Stated**: `Site.plan`, `Site.Formed`, `Sited`, `ReborrowBinding`, `Admits`. Results: `site_run` and `site_given` (each yielded authority is a derivative that the protocol has taken,
  held by the caller, with the mode of its parameter; they are pairwise without a link of derivation), `entry_holds` (after the O6 the new frame is their only holder).
* Premise on the declarations: `Program.Grounded`, no literal names an identity that does not exist yet.
* Rest: the guards and the anonymous places of a source. Owed by the elaboration (Specifications 4 and 7).

### `B4-O03` (B4; O6.1–4, L4): protection of the entry, private schema

* **Stated**: `EnterCheck`. Results: `site_enters`, `origin_hidden`, `enter_anchored` and `entry_hides` for O6.3 and G4 on the complete yielded set; `enter_checks` and `enters_alike` for the equality of the
  verdicts under two private frames; `enter_projects` and `installs_alike` for the entry and the installation, up to the renaming of the private locals.
* Premise: `HoldersApart`, for an origin that a place holds. It is read on the candidate state of the complete set, and the site alone does not decide it (CF-T47; `holders_apart` in the test modules).
* Rest: the computation of this verdict. Owed by the computation of the calls.

### `B4-O04` (B4, B1, Specification 4; O4.1–9, `B2-R04`, L5): successive transfers

* The transfers of the prologue and of the delivery, for a source that holds no authority, owns no storage and has no dependency (`Plain`). Results: `move_legal`, `prologue_enters`,
  `prologue_legal`, `prologue_requests`, `delivery_legal`. Premises: `OperandsReady`, `Represented`, inhabited together at a reached entry (`siteCall_installs`).
* A source that holds authorities, owns storage or has dependences. **Stated**: `Movement`, local conditions on the state before, with two exercised rights. Results: `Movement.legal` (the nine
  points of S1 §63), `moved_whole`, `moved_apart`, `moved_duty`, `moved_exercise`, `moved_usable`. In the test modules: `laden_moves`, `cycling_loses`. At the
  kernel: `pinned_storage` (owner), `caller_anchor` and `own_local` (holder, anchor), `behind_refused`, `itself_refused`, `deep_refused` (conditions on the resulting state).
* `seven_follows`, in the test modules: under the invariants of the kernel, S1 §63.7 follows from §63.6.
* Rest: the conditions of `Movement` from a static analysis of the caller. Owed by the computation of the calls and Specification 4.

### `B4-O05` (B4, B3 reference; P08, L2–L3, F3, `B2-R03`): persistence, supports and acquisitions

* The persistence of a reservation. Results: `reservation_active`, `reservation_guards`, `reservation_keeps`, `reservation_content`, whatever the contexts that act. The exception of an O11 holds for the
  content too.
* The order of the preparation: `site_order`, `ends_before_takes`. The revalidation of a designation at its use: a condition of each request (`Contract`).
* The acquisitions: legal by the derivation of the caller (`HeadOK`), not by the protocol alone (`reservation_leaves` in the test modules).
* Rest: the demands of a site in `Flow0`, and the placement of its supports. Owed by the computation of the calls.

### `B4-O06` (B4; CF-T47, F4): the two configurations

* In the test modules, with the verdict at the step that the clause names: `original_refused`, `without_enters`, `corrected_steps`. No other claim.

### `B4-O07` (B4; §§43–45, `B2-H17`, A150, A160): leaf protection and chains

* Results: `suppresses`, `release_modes`, `release_restores` for the effective modes after an O3; `exit_reanchors` for the chain after an O7. In the test modules: `early_return`,
  `early_abandons`, `anchor_kept`, `lent_blocks`, `lineage_exits`, `nested_blocks`.
* Rest: a general statement on the later use of a chain that has survived several exits; the concurrent part, for an O5 of another context. Owed by B7 for the latter.

### `B4-O08` (B4, B8, realization; `B2-R02`, H14, A165, A180): provider and capacity

* **Stated**: `Supplier`, `Func.Tidy`, `Capacity`. Results: `supplier_start`, `site_supplies`, `supplier_alloc`, `site_never_fails`.
* In the test modules, `store_accepted` and `store_short`: a function with an automatic unit, in a program that is accepted with a capacity of one place, and with none in no domain.
* Rest: the physical capacity, the metadata, the deallocation. A bound counts places. Owed by B8 and the realization.

### `B4-O09` (B4; `B2-R02`, H19, L8): the provider through nested invocations

* Results: `supplier_run` (installation, units and load, through nested calls, deferred actions and the other contexts), `supplier_right` (exercise when the frame is current, so again after each return),
  `unitsApart_run`.
* Rest: the interference on the provider itself. Owed by B7.

### `B4-O10` (B4, B2, B5; `B2-H08`, H20, F5): witnesses, isolation, closing, delivery and O7

* The witnesses. **Stated**: `Ask.needs`, `Ask.uses`, `Disciplined`. Results: `needs_cover`, `acts_rights` (completeness), `Use.Agrees.right` (adequacy), `disciplined_spares`.
* The isolation. Results: `destined_run`, `foreign_spares`, `destined_own`; `modular_awaited` takes them to every open invocation of an accepted program, without a premise of non-use.
* The delivery and the exit: `delivers_once`, `body_closed`, `delivered`, `exit_legal`, `exit_keeps`, `exit_reanchors`.
* The isolation of the prepared result, for a function with a channel. **Stated**: `Isolated`, decidable. Results: `renders_run`, `return_delivered`, `delivered_reason`: from the
  selection to the final O4 the leaves of `P` stay `Init` with their ordinary contents, and the alternative that is delivered is the one that has fixed the reason.
* `exit_legal` keeps three premises that the invariants do not decide: no live frame below the one that ends, a surviving origin for each derived authority held elsewhere, no pinned dying
  leaf with admissible ends. The modular judgment establishes the legality of each O7 (`Implements.ends`).
* **The interference between the final O4 and the O7 stays open**: B7.

### `B4-O11` (B4, B3 reference, Specification 4; `B2-R08`, EX-22): duties

* **Stated** as the parameter `Contracts.EndAdmissible`, checked at the O7 of a call on each place that ends with the frame. In the test modules: `duty_abandoned`, `duty_delivered`,
  `duty_remains`, with and without bytes.
* The duty of an `end self` receiver through a call: see `B2-R08`. Results: `modular_relinquished`, `accepted_ends`.
* The partial, zero-size and uninitialized values: `accepted_ends_nothing_due`, for each part that a passive end reaches, a storage that an `Uninit` owner holds included.
* Rest: the content of the contract. Owed by Specification 4.

### `B4-O12` (B4; §64, `B2-H16`, A152, T21): bounds of an outcome

* **Stated**: `Dependence`, `Survivor`, `Actual`, `OwnDep`, `Outlives`, `Allowance`, `Covers`, `Pact.bound`. Results: `modular_covered`, `accepted_covered` (at every resumption of a verified call, the bound covers the new
  dependences of each surviving place and of each new context, whatever names it), `modular_exposed` (what this says of the places that the operands designate), `CallOK` (the caller relies on the same bound),
  `verified_larger` (a larger bound asks for nothing more). A due duty is a dependence (`Dependence.duty`). In the test modules: `attach_unverified`, `loose_accepted`, `either_loose`, `one_source`,
  `duty_transferred`, `low_anchor`, `five_eight`.
* What a call leaves in the places that its operands reach, at any distance: `accepted_exposed`, `accepted_retains_nothing`. In the test modules, `path_undeclared` refuses six paths that no bound
  declares and `path_accepted` accepts each of them with its bound; `linked_undeclared` and `linked_accepted` are the pair for a place that a stored authority designates.
* The bound of each outcome is required of every contract (`Pact.Settles`), empty if nothing is declared. In the test modules, `borrowed_accepted` has a success with
  a dependence and an error without any, `returned_accepted` an error that declares its duty, and `create_undeclared` refuses a table that omits one.
* Rest: the inference of a bound, its notation for each outcome, and its composition through several calls. Owed by B4 and Specifications 4 to 6.

### `B4-O13` (B4, B6, Specification 4; OB-C07, `B2-R06`): recursion, eligibility and global requirements

* Results: `accepted_run`, `accepted_calls`, `substitution`, `eligibility_public`. In the test modules: `probe_accepted` and `depth_unbounded` for a recursion of any depth, `global_accepted` for a right that two calls
  transmit, `requirement_hidden`, `sly_unverified` and `spill_unverified` for what a contract does not declare.
* The indirect calls and the compatibility of their targets. **Stated**: `Description`, `Alike`, `Meaning.pact`. Results: `accepted_selects`, `alike_iff`, `verified_alike`, `selected_conforms`. In the test modules:
  `captured_silent`, `hanging_silent`, `selected_silent` for CF-T44 and `B4-T17`, `table_accepted` for two functions behind one interface.
* The administrative rights, for the instance of `Ext` of the test modules: `calling_live` (`B4-T16`), `observing_refused` (CF-T45).
* Rest: the rule of eligibility, Specification 4; the inclusion of interfaces, Specification 6.

### `B4-O14` (B4, B3 reference; L1–L5, B3.2.3, B3.5): substitutions, routes and suspended supports

* The substitution of an outcome. **Stated**: `Pact.post`, for the logical parameters that the site has chosen (`Pact.Param`). Result: `modular_resumes`: at each resumption the bindings, the payload and
  the suspended layers are those of the caller, with the relation of the outcome. The outcome is that of the content delivered in the state after the O7, and the
  client reads the discriminant by its own O9; the control does not read the destination.
* The current routes. **Stated**: `ExercisedVia`, `HeldVia`, by the declared chain of holders. No rule of the judgment creates a right (`ReborrowBinding.Holds` reads the state).
* A moved provider: the origin of a due reservation is in no chain that a later O4 or O7 selects (`outstanding_step`, `outstanding_independent`).
* Rest: the computed substitutions of an edge and of an outcome, and moved providers in `Flow0`. Owed by the computation of the calls.

### `B4-O15` (B4, B5; `B1-R05`, `B2-R03`, `B2-R05`, H20): edges, boundary and prefix effects

* The boundary of the preparation. **Stated**: `SiteOrder`, `Site.beyond`. A cut selects no edge (`site_run`), and a stop cleans up nothing (`stop_direct`, `stop_nested` in the test modules).
* The effects of a prefix: `Pact.during`, `modular_run`. The closing before the delivery: `closing_refused` in the test modules.
* The recoverable edge of a failed preparation. **Stated**: `Guarded`, `Traversed`, `Site.sealed`. Results: `protocol_run`, `protocol_withdrawn`, `no_replacement`,
  `withdrawal_legal`. In the test modules: `consumed_first`, `reserved_first`, `settled_locally` (CF-T15), `looked_abandoned`, `looked_entered` (`B4-T22`), `first_edge` to
  `both_units` (`B4-T23`), `cut_before`, `cut_after`, `cut_never` (`B4-T26`).
* Rest: the interference on the preparation (B7).

### `B4-O16` (B4, B3 reference, Specification 4, B8; L6, `B1-R02`): contents and `HXfer`

* Results: `ready_done` and `delivered` carry the contents; `contentInv_run` keeps the invariants through the calls. The coverage of each request is a premise of its rule (`HeadOK`).
* The residual representations. Results: `follow_residue` (contents without a stored authority give no designation) and `accepted_retains_nothing` (what remains after the end of an access is no
  dependence). In the test modules: `ended_accepted`.
* Rest: the enrichment that would replace `HXfer`. Owed by Specification 4 and B8.

### `B4-O17` (B3 reference, B7, B8; L7, `B1-R03`, P26): ends of validity

* Results: `run_validityOnce`, `run_idsBound`, `call_exit_ends`, `never_again`, `entries_apart`, `activations_fresh`.
* Rest: C7, `EndedCoherent`, the global traces and the history of the eligible sources. Owed by B7 and B8.

### `B4-O18` (B7; L8, `B1-R06` to `B1-R08`, `B2-R07`, H19): concurrent part

* **Open.** What is established for every context is structural: `reservation_guards`, `foreign_spares`, `supplier_run`. The rely of a table (`Table.rely`) is a parameter, and `Respects` a premise.
* Rest: the stability through and after the O7, a remote O5, C5, C6, the publication and the completion. Owed by B7.

### `B4-O19` (B4, B8; L9, P31, P35 to P37, F1 to F5): modular correction

* **Stated**: `Verified`, `SafeAccepted`, `Modular`. Results, for one followed context: `modular_run`, `modular_safe`, `modular_stop`, `modular_resumes`, `modular_diverges`; for a program and the only
  context: `accepted_run`, `accepted_stop`, `accepted_typed`. No progress is concluded, and no filter is put on the executions. In the test modules, `quit_stops` has a stop
  inside a call, which its contract permits, and `quit_refused` the same function against a contract that permits none.
* Each outcome of a call has its postcondition (`Reply`), and the exhaustion of the stack is a stop that every contract permits (`exhaustion_permitted`, `accepted_stops`). For the entry with
  a status: `status_order`, `accepted_status`.
* A program with contracts and a nonempty `Ext`: **no result**. The results on a table without contract keep any `Ext`. The executions with arenas of the test modules are not accepted programs.
* **The complete frame property stays open**: the discipline and `foreign_spares` bear on the destination of a result, and the contracts of the test modules state their own frames. So does the
  composition of several contexts. Owed by B8.

### `B4-O20` (B8, realization; F3, `B1-R09`, `B1-R10`, `B2-R09`): correspondence

* **Out of scope**: the events of a call, their erasure and the physical reuse are missing, as is the realization of a code and of its environment (B6.1.2). Owed by B8 and the realization.

### Lines of B4.12

Each line of B3.12.1 stays in force, with its premises and receivers. Its entry above has the part of the calls; the duties of B4.9 that take it up are:

* L1, P26, `B1-R01`, `B2-R01`: `B4-O01`, `B4-O02`, `B4-O14`. L2–L3, F3: `B4-O05`, `B4-O14`. L4, F2: `B4-O03`. L5, F1: `B4-O04`, `B4-O19`.
* `B2-R03`, H20: `B4-O10`, `B4-O15`. `B2-H16`: `B4-O12`; no other result than those of its line. `B2-H17`, A150, A160: `B4-O07`; unchanged for the reuse of a place.
* `B2-R08`, EX-22: `B4-O11`. `B2-R02`: `B4-O08`, `B4-O09`. L6, `B1-R02`: `B4-O16`. L7, `B1-R03`: `B4-O17`.
* `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: `B4-O02`, `B4-O04`, `B4-O13`, `B4-O15`; the captures in the tasks of B6.18; the cancellation unchanged.
* L8, `B1-R06` to `B1-R08`, `B2-R07`, H19: `B4-O09`, `B4-O18`; unchanged. F3, `B1-R09`, `B1-R10`, `B2-R09`: `B4-O20`; unchanged. L9, P31, P35 to P37: `B4-O19`.

## Rows of B5.11

Domain of the results, unless an entry says otherwise: that of the duties of B4.9, for plans that are formed with their constructs. `SafeAccepted` is a premise only of
the results named `accepted_` or `modular_`. A result closes no duty. `A1` to `F2` are the names of the rows of this table, not of chapters.

### Row `A1` (B5.5.4): two releases

* **Stated**: `ReleasePre` for both at one state, and holders that are frames. Result: `releases_commute`: each end keeps the kernel conditions of the other, and both orders give one state.
* Rest: the contracts, the events and the interference: B7 and B8.

### Row `A2` (B5.5.3–4): a list of releases

* **Stated**: `Releasable`. Results: `releases_legal`, `releases_perm`, `outstanding_releasable`, for a list without repetition whose elements are each releasable at the first state.
  The reverse order stays the designated one (`withdrawals`). They are results on the kernel conditions and the state only.
* Rest: the contracts of the ends (row `A3`), the events and the interference: B7 and B8.

### Row `A3` (S1 §62.5): contract of the abstractions

* **Stated** as a premise on the contracts, `ReservationsEnd`, inhabited in the test modules (`reservations_end`). `outstanding_legal` concludes the three layers of the legality under it.
* Rest: its preservation by the abstractions, owed by their contracts (Specification 4); the interference and the observable order: B7 and B8.

### Row `B1` (B5.5.2, B5.11.4): designations

* **Stated**: `Demand.Designates`, `Demand.Engages`, `Guarded.Formed`, on the operands, the anchors, the yields and what a nested call receives. The authorities and the places are apart, and the
  token of an O13 is no authority. Results: `early_request`, `outstanding_independent`. The roles come from the elaboration, not from an annotation.
* The pointer fields: `Feeding.Establishes`, `Faithful`, `fields_matched`.
* Rest: the resolution of names (Specifications 4 and 12).

### Row `B2` (B5.5.5): routes through a reservation

* In the test modules: `leaning_reservation`, `leaning_ended`, `leaning_source` (both edges and the route, O5, a use inside a nested call), `provider_first`, `provider_last` (O8), `no_reservation_read` (the
  formation refuses the designation), `outer_broken`, `taking_broken` (omission, refused by the formation), `looked_entered` (own yield), `cites_authorities`, `action_anchors`, `action_renumbered` (identity collision).
* Rest: these are executions of given plans; the general exclusion is `early_request` with `outstanding_step`. The interference: B7.

### Row `B3` (B5.5.1–2): persistence

* **Stated**: `Outstanding`. Results: `outstanding_fresh`, `outstanding_step`, `outstanding_keeps`, whatever the contexts that act. The exception of an O11 on a covered leaf stays in the conclusion.
* Rest: which O11 the other contexts can do: B7.

### Row `B4` (B5.5.3): withdrawals

* **Stated**: `Guarded`, `EarlyInv`, `Traversed`. Results: `protocol_run`, `protocol_withdrawn`, `nested_withdrawal`, `withdrawal_legal`, `literal_withdrawn`, and `accepted_withdrawal` in an accepted
  program. Premises: the formation, `Program.Grounded`, `InitContract`, `ReservationsEnd`.
* Rest: the placement of these ends by the designation: the computation of the calls.

### Row `C1` (B5.3): the error edge

* **Stated**: `Handled`, `Renders`, `ClosingCursor`. Results: `handled_order`, `departed_prepared`, `withdrawn_prepared`, `return_closed`, `return_delivered`, `call_closed`. In the test modules,
  `recovers_failure` and `recovers_success` on a program with two nested protocols, a unit, a `defer` and an `errdefer`.
* Rest: the interference on the suffix: B7.

### Row `C2` (B5.2, B5.3.1): `try` and match

* **Stated**: `Trying.elaborate`, `Matching.elaborate`, `inject`. Results: `try_match`, failures of resolution included, `inject_same`, `inject_some`, `inject_undeclared`. In the test modules,
  `injections_refused`, `injections_accepted`, `shapes_apart`.
* Rest: the typing of the source and the attribute of an injection: Specification 4.

### Row `C3` (B5.4): literals

* **Stated**: `Literal`, `LiteralOrder`, `Movable`, `Receives`. Results: `literal_order`, `own_requests`, `no_early_commitment`, `engaging_legal`, `engaged_run`, `literal_engagement`,
  `literal_withdrawn`, `literal_unengaged`. The names of the reservations are bound by the actual O1, whatever an expression creates in between.
* Fragment: simple sources (`Movable`), a destination that is a root place of the frame, one context.
* The fields that take a reference of either mode, and those whose source owns or holds resources: the tasks `A2` and `A3` of B6.18.
* Rest: a literal in an unsafe destination, Specification 4.

### Row `D1` (B5.6.1–2): actions

* **Stated**: `ClosingCursor`. Results: `return_closed`, `action_complete`, `skipped_body`, `chosen_error`, with those of B2 (`run_actions`, `closing_fixed`).
* The captures of an action: the task `D5` of B6.18.
* Rest: the waits and the interference (B7). No progress is concluded.

### Row `D2` (B5.1.4, B5.6.3–4): use and termination

* T2. **Stated**: `LocallyUsed`. Results: see `B2-R08`.
* T1. **Stated**: `Pact.Settles`, `Relinquished`. Results: `modular_relinquished`, `accepted_relinquished`, `residue_refused`, `loss_refused`. In the test modules: `returned_accepted`, `file_accepted`,
  `handed_accepted`, `forget_abandons`, `forgetting_refused`, `spill_misplaces`.
* Rest: the content of the contracts of termination, Specification 4; a completion handle, B7 and Specification 4.

### Row `D3` (B5.3.3, B5.6): delivery and cleanup

* **Stated**: `Isolated`, `Destined`. Results: `renders_run`, `return_delivered`, `destined_run`. In the test modules: `action_anchors`, `delivered_after`, `corrupted`, `respected`, `isolation`, `pinned_edge`, `anchored_edge`, `outer_unit`.
* Rest: the effects of another context on the destination between the final O4 and the O7 (B7).

### Row `E1` (B5.7): exhaustion

* **Stated**: `Halt.exhausted`. Results: `exhaustion_keeps`, `exhaustion_twin`, `exhaustion_legal`, `creation_never_exhausts`, `stop_adds_nothing`, `accepted_stops`. The stop is possible at each
  legal O6: the model states no physical shortage.
* Rest: the guard, its budget and the diagnostic path: the realization.

### Row `E2` (B5.8): cancellation

* **No contribution.** A result of a check is an ordinary outcome of a call, and no request of cancellation is represented. `boundary_silent`, in the test modules: no request of the user code comes between
  the boundary of a site and its O6.
* Rest: OB-C09, C4 and C5, the publication, the races and the order of events: B7.

### Row `E3` (B5.9): end of the program

* **Stated**: `Program.status`, `Autonomous`. Results: `status_order`, `accepted_status`, `run_contexts`. In the test modules: `hosted_accepted`, `hosted_terminal`, `status_error`, `owing_never`,
  `attached_never`, `holding_never`, `base_pinned`.
* Rest: the live children and `EndedCoherent` (B7, B8, Specification 9), the hosting contract (Specifications 9 and 11).

### Row `F1` (B5.11, which cites B5.10.1): conditional composition

* **No contribution**, but the withdrawals of the row `B4`. B5.10.1 is not in the present text of the specification: the formulation of the requested composition is not available, and none is given here.
* Rest: B8, with the interfaces of B7.

### Row `F2` (B5.11, which cites B5.10.2–3): inherited rows

* B5.10.2–3 is not in the present text either. The rows that B5.12.3–4 reproduce are attached below; no other target is taken from this reference.

### Rows of B5.12.3 and B5.12.4

Each row keeps its duty and its receivers. The rows above that have the part of B5:

* L1, P26, `B1-R01`, `B2-R01`: `B3`, `B4`, `C3`. L2–L3, F3: `B3`, `B4`, `C3`. L5, F1: `B1`. `B2-R03`, H20: `B4`, `D1`, `C1`. `B2-H16`: `D3`. `B2-R08`, EX-22: `D2`. L7, `B1-R03`: the line L7, and `ending`.
  `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: `C1`, `D1`, `E1`; the cancellation is unchanged. L9, P31, P35 to P37: `B4`, `F1`.
* Without a contribution of B5: L4, F2; `B2-H17`, A150, A160; `B2-R02`; L6, `B1-R02`; L8, `B1-R06` to `B1-R08`, `B2-R07`, H19; F3, `B1-R09`, `B1-R10`, `B2-R09`.
* `B4-O10`: `C1`, `D3`. `B4-O11`: `D2`. `B4-O12`: `D2`. `B4-O14`: the outcomes of a call. `B4-O15`: `B4`, `C1`, `D1`. `B4-O17`: the line L7. `B4-O19`: `accepted_withdrawal`, `accepted_stops`, `accepted_status`.
  `B4-O04`: `C3`, for the fields of a literal. `B4-O05`: `B3`.
* Without a contribution of B5: `B4-O01`, `B4-O02`, `B4-O03`, `B4-O06` to `B4-O09`, `B4-O13`, `B4-O16`, `B4-O18`, `B4-O20`. The adaptation of their results to an outcome changes no conclusion.

### What B5 leaves open

* The conditional composition of B8, and the interference of the other contexts on the judgment (B7).
* `Program.Grounded` and `Program.StatusIn` are conditions of formation apart from `SafeAccepted`. Their entry in the acceptance is owed by the composition of the judgments (B8).
* **Restriction of the fragment**: the discriminant of a channel is on an ordinary leaf (`Channel.Formed`, B1.4.6). A discriminant on an Atomic or Synchronized leaf is owed by B7.
* A content that carries none of the two codes has no alternative, and it is no success (`Carries`). The judgment establishes the alternative of each result that an accepted program delivers.
* The attribute of an injection and the notation of the bounds of an outcome: Specification 4.
* The computation: the designation of the ends around an interrupted protocol, and the substitution of an outcome in the flow.

## Tasks of B6.18

Domain of the results, unless an entry says otherwise: programs with direct and indirect calls, recursion included, without extension head; both machines; every prefix, depth and interleaving; one
followed context, under the interference of the table. No progress nor success is assumed. A result closes no duty. `A1` to `F3` are here the names of the tasks of B6.18, not those of the rows
of B5.11. The questions `B6-O01` to `B6-O28` (B6.18.6) are attached to the tasks that the specification gives them.

### Task `A1` (B6.2.1–3; `B6-O01`, `B6-O03`, `B6-O04`; B6, P26): the schema of the captures

* **Stated**: `captures`, `refusals`, `resolve`, on a finite list of resolved occurrences and the catalogue of the outer bindings. Results: `captures_occurrences`, `resolve_occurrences` (the order and the repetition of the
  occurrences do not count), `captures_rename`, `refusals_rename`, `resolve_rename`, `mem_refusals_iff`, `field_of`, `implied_once`, `capture_order`. In the test modules: `twice_captured`, `twice_renamed`, `repeated_refused`,
  `repeated_twice`, `refusal_unmodified` to `refusal_apart`, `items_implied`, `items_computed`.
* Premise: the catalogue is sorted, without a repeated instance (`Sorted`). A malformed catalogue is refused.
* Rest: the elaboration of the occurrences and of the catalogue from a body, and the commutation of plans; Specifications 4 and 12, and P26 for B8.

### Task `A2` (B6.3.1–4; `B6-O06`, `B6-O08`; B6, B3, B5): sources, roles and correspondence through the O8

* **Stated**: `Stowable`, `Literal.Room`, `Faithful`, `Constructing`. Results: `Stowable.legal` (S1 §65.1–5, §65.5 on the simulated successor), `engaging_stows`, `matched_run`, `literal_constructed`, `fields_matched`, `reservation_stored`,
  `replacement_stored`, `stored_step`. For a `&x` the authority of the acquisition is the one that is stored; for a `&mut` the chain has two identities and one source.
* Premises: those of the preparation of a literal, and `Literal.Room` at its boundary. In the test modules: `building_prepared` (inhabited together), `misplaced_legal` and `misplaced_refused`, `mistaken_refused`, `supplied_created`,
  `supplied_reservation`, `stowing_held`, `stowing_vacant`, `circular_refused`, `circular_apart`.
* Rest: `Literal.Room` from a static analysis; the computation of the calls.

### Task `A3` (B6.3.2; B8.2.1; `B6-O04`, `B6-O05`, `B6-O06`; B6): the order of the construction and the end of the temporary

* **Stated**: `LiteralOrder`, a relation that does not mention the elaboration: the ends, the replacements, then the fields, and one O3 for the temporary of a direct move only. Results: `literal_order`, `engaged_legal`, `engaged_run`,
  `owned_moves`, `owned_stores`. In the test modules: `five_runs` (the five kinds of fields, two replacements interleaved), `moved_refused`, `captured_refused`, `housed_built`.
* Rest: a destination that is no root place of the frame nor a unit that it owns.

### Task `A4` (B6.4; B5.4; `B6-O09`; B6, B5): the interruption

* **Stated**: `Literal.guarded`. Results: `literal_withdrawn`, `withdrawal_legal`, `withdrawal_keeps`, `Literal.moves_plain`: before the engagement no direct transfer of the literal has occurred, each reservation that is due is
  withdrawn once in the reverse order, and what a nested production has done stays. In the test modules: `building_fails`, `building_reports`, `unregistered_owed`, `covered_runs`, `source_refused`, `moved_runs`, `prepared_refused`.
* Premise: `ReservationsEnd` for the legality. Rest: the interference on the preparation; B7.

### Task `A5` (B6.2.1, B6.3.4; `B6-O08`, `B6-O25`; B6, P26): identities without a default

* Results: `entry_some`, `entry_none`: a search has no default. `field_of` gives no field without an entry of its binding, and a missing one is a refusal (`mem_refusals_iff`). `HasShape.unique` and `follow_binds` for the identities that a read
  gives. The verdicts are kept by a renaming (`refusals_rename`).
* Rest: the renaming of whole plans with calls: `B4-O01`.

### Task `B1` (B6.6.1–3; `B6-O12`, `B6-O13`; B6, B4): modes, routes and exercise

* Results: `exercise_stored`, `exercise_framed`, `exercise_route`, `route_links` for a route of any length; `table_read`, `table_write` and the five lines `line_observe_observe` to `line_modify_observe`; `table_shared` for the O11; `no_holder`.
  In the test modules: `line_reads`, `line_observed_write`, `line_modified_write`, `line_through_observation`, `line_installed`, `chained_write`, `chained_refused`, `signalled_runs`, `plain_refused`.
* The lines suppose a route of two links without another obstacle (`Borrowed`). Rest: the shared discipline of an O11 among contexts; B7.

### Task `B2` (B6.6.2, B6.8.1; `B6-O11`, `B6-O12`, `B6-O16`; B6, B4): the entry and the consumption

* Results: `call_enters`, `consumed`, `Movement.legal`. In the test modules: `twice_refused` (a second consumption, whose local receiver is a fresh place and whose source is `Moved`), `twice_renewed`, `kept_runs`, `taken_again`, `taken_fresh`.
* Rest: the elaborated access to a global by its name: Specification 12.

### Task `B3` (B6.7.3; `B6-O15`; B6): the invocability

* **Stated**: `CanInvoke`, on the successive states of a preparation. Results: `CanInvoke.enters`, `blocked`, `accepted_invokes`. Neither implication between the integrity and the invocability holds at a fixed interface: `argued_refused` with
  `argued_whole`, `viewed_twice`, in the test modules.
* Rest: **no sufficient characterization of the invocability is given**, as in the specification.

### Task `B4` (B6.6.4; `B6-O12`, `B6-O14`; B6, B4): the condition O6.3

* Results: `entry_reveals`, `entry_observes`, `entry_conceals`, on the simulated successor of the entry with its complete yielded set. In the test modules: `both_refused` (the entry alone), `both_earlier` (the O1 of a preparation, before it),
  `both_alone`, `both_apart`, `both_observed`.
* Rest: the parts of an environment that a caller lends together, in general: the judgment of each site.

### Task `B5` (B6.6.4, B6.12.3; `B6-O13`, `B6-O21`; B6, B4): the globals

* In the test modules: `ambient_refused`, `captured_runs`, `counter_accepted` for a route that a capture gives, `global_accepted` for a declared implicit access.
* Rest: an execution is no theorem on every interface: the general exclusion is `prefix_refused` on the silent ones.

### Task `C1` (B6.9.4; `B6-O18`; B6): the escape through locals, parts and nested calls

* **Stated**: `Covers`, `Outlives`, `Dependence.Seen`, on the actual state after the O7. Results: `accepted_exposed`, `accepted_retains_nothing`, `covers_exposed`. In the test modules: `attached_runs` to `inner_runs` for the paths, `path_undeclared`,
  `path_accepted`, `ended_accepted`, `linked_undeclared`, `linked_accepted`.
* Rest: the inference of a bound, its minimality and its notation; `B4-O12`.

### Task `C2` (B6.9.3; `B6-O18`; B6, B2): the O13 under a capture

* In the test modules: `enclosed_refused`, `enclosed_ended`, `turning_runs`, `building_counts`. The conditions on the end of a unit are those of the machine at each O13, and `accepted_ends_nothing_due` for the duties.
* Rest: nothing general is concluded on the captures of an iteration, beyond `activations_fresh`.

### Task `C3` (B6.9.2, B6.10; B6, Specification 4): the residue

* Results: `follow_residue`, `accepted_retains_nothing`. In the test modules: `ended_accepted`, `viewed_twice` (one mode of the receiver, two destinations).
* Rest: what a type admits as a residual representation; Specification 4.

### Task `C4` (B6.5.1–3; `B6-O05`, `B6-O11`; B6): the O4 of an environment

* **Stated**: `Movement`, `GoesWith`, `Bearing`. Results: `Movement.legal`, `moved_whole`, `moved_apart`, `moved_exercise`, `moved_usable`, `route_moved`. In the test modules: `carried_runs`, `carriedPart_runs`, `laden_moves`, `viewed_refused`,
  `viewing_refused`, `viewing_ended`, `serving_runs`, `selfish_refused`, `pinned_refused`, `locking_refused`, `cycling_loses`, `internal_observed`, `anchored_moves`.
* Rest: no guarantee that the exercise survives a legal O4; the sufficient conditions are those of `moved_exercise`.

### Task `C5` (B6.10.1–3; CF-T57; `B6-O17`; B6, B4): the dependent results

* Results: `views_reanchored`, `anchors_reanchored`, `exit_active`, with `delivered` and `exit_legal` for the two steps apart. In the test modules: `retained_before` and `retained_after`, `leaf_before` and `leaf_after`, `spent_before` and
  `spent_after`, `through_before` and `through_after` for the four cases, `through_refused` for the intermediate that is not skipped, `hasty_refused`, `occupying_refused`, `views_held`, `viewing_accepted`.
* Rest: the interference between the final O4 and the O7; B7.

### Task `C6` (B6.9.5; `B6-O05`, `B6-O07`; B6): the joint path

* In the test modules: `joint_state`, `joint_refused`, `joint_kept`, `joint_lifted`, on one trajectory. The general conclusions are those of `C1` and `C4`.
* Rest: an execution, and no theorem on the combination.

### Task `D1` (B6.7.1–2; `B6-O15`; B6, B3, Specification 4): the integrity at the exits

* **Stated**: `Environment.Whole`, `Callable.ContractUse`, `Callable.contract`. Results: `modular_restores`, `accepted_restores` for each actual return, an error included; `released_breaks`, `reinstalled`, `unfilled_breaks`. In the test modules:
  `counter_restores`, `viewing_restores`, `table_restores`, `recursion_restores` (B-01).
* Nothing is concluded on a prefix without a return but its relation (`modular_run`). Rest: the invariants of the types of the fields; Specification 4.

### Task `D2` (B6.7.2; B6, B5): an extraction and its repair

* In the test modules: `emptied_refused`, `emptied_success`, `ahead_error`, `ahead_success`, `mended_error`, `lost_silent`, `restored_runs`, `restored_blocked`, on the kernel, and `unfilled_breaks` for the rule.
* Rest: a program accepted with an extraction that a later error repairs is not exhibited.

### Task `D3` (B6.8.1–3; `B6-O16`, `B6-O23`; B6, Specification 4): the transport and the discharge

* **Stated**: `Rec.Discharges`, `Relinquished`, `Course`. Results: `moved_duty`, `Relinquished.field`, `Course.unique`, `Rec.Discharges.apart`, `terminated`, `residue_refused`, `loss_refused`. In the test modules: `closing_settles`, `making_settles`.
* Rest: which operation discharges a duty; the contracts of the resources, Specification 4.

### Task `D4` (B6.8.4; `B6-O23`; B6, Specification 4): the passive ends

* **Stated**: `Boundary.Passive`, `EvenEnds`. Result: `accepted_ends_nothing_due`, for each part of what a passive end reaches, of physical size zero and in a storage of an `Uninit` owner included. In the test modules: `named_owes`, `skipped_owed`,
  `partial_owes`, `stored_owes`, `duty_abandoned` (a type without bytes included), `file_unterminated`, `outside_runs`.
* A path that never reaches the end of a value gives no conclusion on it. Rest: the content of `EndAdmissible`; Specification 4.

### Task `D5` (B6.11; `B6-O24`; B6, B5): the deferred actions

* Results: `return_closed`, `action_complete`, `skipped_body`, `try_in_action`, on the actual occurrences. In the test modules: `built_error`, `built_success`, `skipped_owed`, `consumed_refused`, `late_error`, `covered_runs`, `ended_refused`,
  `ended_after`, `younger_refused`, `older_runs`, `recovered_skips`, `stopped_owes`, `laws_together`.
* Rest: the interference on a closing; B7.

### Task `D6` (B6.8.3; B6, B5): the charge of an error

* Results: `Relinquished.field`, `Course.unique`: a duty is discharged, or it is due at one place that the bound of the outcome names. In the test modules: `finish_conforms`, `closing_settles`, `closing_runs`: the same file, with its rights and its duty; `reported_owes`: a diagnostic alone.
* Rest: the notation of these bounds.

### Task `E1` (B6.12.2; CF-T20; `B6-O19`; Specification 4): the eligibility

* **Stated**: `Eligibility`, `Callable.eligible`. Results: `eligibility_public`, `verified_eligible` (the judgment does not decide it). In the test modules: `claim_checked`, `claim_refused`, `body_ignored`, `completion_undecided`.
* Rest: the rule of the types and its derivation for a capture. Owed by Specification 4.

### Task `E2` (B6.13.1–2; `B6-O20`; Specification 6): the comparison of interfaces

* **Stated**: `Description`, `Description.Formed`, `Alike`, `Meaning`. Results: `alike_iff` (the equality of the canonical forms is the existence of a renaming, on the formed descriptions), `Alike.public`, `pact_rename`, `verified_alike`,
  `selected_conforms`. In the test modules: `renamed_alike`, `each_group_counts`, `external_fixed`, `absent_same_position`, `adapted` in `table_accepted`, `relayed_silent` for an adapter that does not conform.
* No decision is given on two arbitrary contracts. Rest: the semantic inclusion; Specification 6.

### Task `E3` (B6.13.3; `B6-O20`; B6): the effects without a return

* Results: `modular_run` for the relation on each prefix. In the test modules: `hanging_silent` against an interface that does not permit the write, `hanging_accepted` against one that does, without a promise of completion.
* Rest: a finite prefix proves no divergence, and the completeness of the effects is not concluded.

### Task `E4` (B6.14.1–2; B4.7.3; `B6-O02`, `B6-O22`; B6, Specification 8): the selection

* **Stated**: `Callee.held`, `Program.select`, `Dom.assoc`. Results: `selection_kept`, `call_enters`, `modular_selects`, `accepted_selects`, `unselected_refused`. In the test modules: `table_accepted`, `twin_accepted` (one code, two instances),
  `swapped_unbound`, `replaced_kept`, `stale_refused`, `early_refused`, `mismatched_refused`, `observed_state`, `modified_state`.
* The arenas, for the instance `arenas` of `Ext` in the test modules (S1 §76–§78): `arenas_lawful`, `arenas_keepsContent`, `doubled_refused`, `destination_refused`, `exceeding_fails`, `calling_live`, `observing_refused`, `diagnosed_refused`,
  `resolved_runs`, `pinned_clears`, `pinned_refused`. These executions are not accepted programs, and no result on the calls bears on them. `external_hypothesis`: each O16 relies on `K.ExternalDone`.
* Rest: the identity, the generation, the administration and `MetaRight` of a handle; Specification 8.

### Task `E5` (B6.12.3; CF-T44; `B6-O21`; B6, B4): the hidden requirements

* Result: `requirement_hidden`. In the test modules, the four lines at a fixed interface: `ambient_refused`, `captured_silent` with `captured_runs`, and `counter_accepted`, `global_accepted` for the two declared ones; `selected_silent` for an
  indirect target.
* Rest: the binding of a global to its declaration: Specification 12.

### Task `F1` (B6.18.4, B8; `B6-O10`, `B6-O28`; B6, B8): the composition

* The absence of a rejected request is the conclusion of `accepted_run` and `accepted_typed`, with the calls through a value; the landings are those of `modular_resumes`. None of them has a successful run for premise.
* Rest: **the composition of several contexts is not formulated**; B8, with the interfaces of B7.

### Task `F2` (B6.17, B6.18.4; `B6-O10`, `B6-O25`; B6, B8): the registers

* The present register. The limits of B6.18.4 bear on the evidence of the campaign that the specification cites; no result of this model relies on it, and none of its counts is taken here.
* Rest: the audit of the whole specification: B8.

### Task `F3` (B6.15; `B6-O26`, `B6-O27`; B6, B7, B8): the interface to the concurrent part

* **Stated**: `Exported`, `Callable.exported`: the declared eligibility, the actual dependences of the instance, its footprint, what the current frame exercises and what the held authorities permit, apart from each other.
* Rest: every guarantee of a transmission (B6.15.1–2), B7; the suspended computations (B6.15.3), a future protocol; the refinement, B8.

### Conclusions of B6.17.5

* `StorageEnded`: `ends_once`, `dead_stays`, `call_exit_ends`, for each unit and each frame. The progress and the events are apart.
* `NoInvalidSurvivor`: `never_again` and `accepted_exposed` for the followed context. The remote effects: B7.
* `TerminationObligationsSatisfied`: `accepted_ends_nothing_due`, `terminated`. The content of the contracts: Specification 4.
* `DeferredActionsResolved`: `run_actions`, `return_closed`, `skipped_body`.
* `BindingsClosed`: `entry_stack`, `run_stack`, `activations_fresh`. The correspondence with a source: P26.
* `ContinuationReady`: `modular_resumes`, `accepted_restores`, `closed_at_landing`. In the presence of other contexts: B7.

### Rows of B6.17.1 to B6.17.4

Each row keeps its duty and its receivers.

* B6.17.1: the entries `B1-R01` to `B2-R09` above. The requested next step stays apart from the behavior: no list of successful transitions delimits a domain here.
* B6.17.2: L1, P26, `B1-R01`, `B2-R01`: `A1`, `A5`. L2–L3, F3: `A3`, `A4`. L5, F1: `D1`. `B2-R03`, H20: `A4`, `D5`. `B2-H16`: `C2`, `C6`. `B2-H17`, A150, A160: `C4`. `B2-R08`, EX-22: `D3`, `D4`, `D6`. `B2-R02`: `B2`. L7, `B1-R03`: `E4`.
  `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: `C1` to `C6`, `D6`. L9, P31, P35 to P37: `F1`. L6, `B1-R02`, for which the specification has no contribution of B6: `follow_binds` and `Stowable.legal` bear on the stored rights. Without a
  contribution of B6: L4, F2; L8, `B1-R06` to `B1-R08`, `B2-R07`, H19; F3, `B1-R09`, `B1-R10`, `B2-R09`.
* B6.17.3: `B4-O01`: `A1`. `B4-O02`: `B1`. `B4-O03`: `B4`. `B4-O04`: `B2`, `C4`. `B4-O05`: `A2`. `B4-O07`: `B1`. `B4-O09`: `B3`; the restitution of a provider is `supplier_run`. `B4-O10`: `C5`. `B4-O11`: `D3`, `D4`. `B4-O12`: `C1`, `C6`.
  `B4-O13`: `E1` to `E5`. `B4-O14`: `A5`, `C4`. `B4-O15`: `A4`. `B4-O17`: `E4`. `B4-O19`: `F1`. Without a contribution of B6: `B4-O06`, `B4-O08`, `B4-O16`, `B4-O18`, `B4-O20`. The corrections of B4.10–11 stay in force; an invocation of B6 changes
  none of them.
* B6.17.4: the eight witnesses of B5.11.4 keep their premises and their limits: each one concerns the prefix, the depth, the position and the numbering that it states. The rows `A1` to `F2` of B5.11 have the results of this model on the same
  points, and the tasks above extend none of these witnesses.

### What stays open after B6

* The interference of the other contexts (B7), and the conditional composition of B8.
* `Program.Grounded`, a condition of formation apart from `SafeAccepted`: its entry in the acceptance is owed by the composition of the judgments (B8).
* The minimality of a footprint and of a bound, and the notation of the bounds and of the captures. Nothing is inferred: a contract that declares more is accepted (`verified_larger`).
* **Restriction of the fragment**: a program with an extension head has no acceptance, so the contracts of an arena are not those of a call.
* The appendix D, to which several parts of the specification refer, is not in its text. No target is taken from these references.

## Other open parts of B2

* Event correspondence of B2.8.5, line by line. **Out of scope**: see `B2-R09`. Taken up in B7 and B8.
* `Quiescent` (B2.8.3, B3.3.3), a predicate for the reuse of a usable place. **Documented**: `Quiescent`,
  `QuiescentStrong` and `LogicalFreshness`, concluded by `endUse_quiescent`, `alloc_quiescent` and `enter_quiescent`.
  None is a precondition of an operation. The note that B3.3.3 cites for `LogicalFreshness` is not among the
  specifications: the definition follows B2.8.3 and B3.3.3 only.
* No general guarantee `NoLock` (B2.1.5, B2.8.1). A closing may have no legal continuation: the rejected
  O13 is then exposed on the prefix, and no landing follows (`never_lands` in the test modules). The static
  judgment refuses such a plan at the node of the closing (`freeing`), and an accepted plan has no such prefix (`verdict_run`). A demand
  that waits is not excluded.
* Replacement of a live value (B2.3.2, B3.3.2). **Documented**: `Case` gives the declared case of an assignment, and
  `Assign.stmt` its construction, with the O12 of the old value when the case prescribes one (`assign_order`,
  `Case.replaces`). An ordinary write over a content whose duty is due is not refused by `EndAdmissible`, which is
  read at ends only, nor by the machine: it is an obligation of the static judgment (`overwriting`). The case and its
  termination contract are owed by Specification 4.
* Grouping of the places of one scope in one unit (B2.1.3). **Documented**: `UnitDecl.parts` maps names to parts
  of one root. That a grouping keeps the rights and dependencies of its parts is not concluded: an operation
  on a common root may meet the parts together (`common_root` in the test modules). Taken up in the realization.
* Region of a temporary whose content moves to a surviving destination (B2.4.3, B2.3.1). **Documented**: O4 is a
  request of the plan (`Head.transfer`), and the test modules move the unit of a turn out of it. The elaboration
  of the constructions still retains the region.
* `EvalInto` with a legal destination in place of a unit (B2.1.3, B2.3.1). **Stated** for the result of a direct call: `Site.dest`, `Destined`, with the delivery of
  B4.6.1. For the result of a block and the prepared values that need storage (B2.6.2, B2.7.1), **out of scope**: they are values of the
  control. Owed by the elaboration.
* The value that decides a condition (B2.4.2, B1.4.6–8). **Out of scope** of the order relations: they state
  which evaluations follow which, not the link between the value produced and the alternative taken. `Tests`
  admits the same evaluations for a true and for a false outcome, up to the closing of a retained region, and
  what uses it (`Either`, `Selects`, `Turn`, `structured_order`) inherits this; `Evals` does the same for the
  two alternatives of a `select` and for the two branches of a `cas`, which only their positions distinguish.
  The branch of an execution is that of the machine (`testOf`, `Edge`). `cond_follows` and `cas_follows` complete
  these relations: the branch followed is that of the value of the control, and of the actual issue.
* Exhaustiveness and disjointness of patterns, legality of guards (B2.4.3). **Out of scope**: `Arms` runs in
  its order and has a declared last alternative. Owed by Specification 4.
* Iterator loops (B2.5.1). **Out of scope**: they need library contracts and the elaboration of their calls.
* The loop interface of B3 (B2.5.2): invariants, eligibility after a reset, placement. **Documented**: the least
  solution on the back edges, for the demands (`Least`) and for the facts (`Flows`), with the instances of one site
  told apart by age (`Ref.old`).
* Static graph and judgments of B2.9.1. **Documented**: `Skel.succ` gives the edges of a plan, with every declared
  issue; the judgment on exits and obligations is `Static`.
* Invocation boundary (B2.8.2). **Documented** for the entry of a program: the units are closed before its O7
  (`epilogue_units`). For a nested invocation: `body_closed`, `delivers_once`.

## Other open parts of B1

* `IF-02` for a request in its declared failure class (B1.1.6, B1.2). **Stated** with the premise `¬
  Fails` (`Iface.IF02`). The O14 of an automatic unit makes this premise effective: `failed_alloc` in the
  test modules gives a legal and enabled O14, with an admissible observation and no success. The wording of
  the clause, without the premise, holds on the domain of `if02_on_fragment`, where the absence of `fail`
  is proved, and for the automatic O14 of each activation of a function on that of `site_never_fails`. Elsewhere it is open: neither `Enabled`, nor the admissible observations, nor the clause are
  changed to obtain it. See `alloc_class` for O14 at the kernel.
* `IF-03` at the realization boundary (B1.1.6, B1.3). **Out of scope**: the boundary is missing.
  Established: `if03_kernel`, on the inherited relations of O7 and C7. Owed to B7 and the
  realization.
* `IF-04` for the complete protocols (B1.1.6). **Stated**: the field `fresh` of `Ext.Lawful`, carried by
  `op_step_frame`, `step_keeps`, `localRun_good`, `bootInv_step` and `step_path` through `Ext.Lawful`.
  Established: `if04_kernel`, on the inherited
  labels of C4 and C5 along inherited runs. Owed by the creation of B7.
* Row "Designate" of B1.4.2–5: the base, indices and projections of a designation, and the bounds check
  before the memory use. **Documented**: `Desig` and `Bound`, a place being revalidated at its use (`Contract`).
* The rule "base before indices" of B1.5. **Documented**: `desig_order` and `assign_order`, on the constructions
  `Desig` and `Assign`.
* Any concrete transformation of the evaluation order, dependencies, commutation of steps (B1.5,
  second and third paragraphs; P24–P26). **Out of scope**: dependencies and a refinement relation
  between plans are missing. `run_order` and `elab_run_order` state the source order and permit no
  exchange. Taken up in B8 with `B1-R09`.
* Transport of fresh names (B1.5, third paragraph). **Out of scope**: a renaming by sort, with its action
  on states, histories and controls, is missing. `step_determined` fixes the correspondence:
  it takes the same installed identity on both sides. Taken up in B8 with `B1-R09`.
* `HXfer`, contents under relocation and transfer (B1.4.5): see `B1-R02`. Taken up in B7 for C5.
* O8: a request of the plan (`Head.install`), with the coverage check of its representation (`Covered`). `issue`,
  effects without a separately classified write (B1.4.5): see `B1-R08`. Taken up in B7.
* Sources of the Atomic and Synchronized observations (B1.4.6–8, last paragraph), and agreement of the
  ordinary contents with their history (B8.4). **Out of scope**: the correspondence of B8.3 and the
  sources of Synchronized contents are missing. The machine admits every observation of its domain on
  these leaves. Taken up in B7 and B8.
* Prefix of a partially realized phase (B1.8). **Out of scope**: a phase is one transition of the machine,
  so its internal prefixes are missing; the phases of a compound form are distinct transitions
  (`Yield.more`). Taken up in B7 and B8.
* `Exec_val(P) ⊆ Exec_type(P)`, transport of `Exec_type(P)` to `D(P)` (P36, `H3-Cover`).
  **Documented**: the domains are represented, neither inclusion is stated as a contract.
  `Progress.typedObs` is the converse direction only: a typed execution makes typed observations.
  `PreExec₀.typed` takes a raw pre-execution to `D(P)` when it observes stored contents only: no Atomic observation, no
  ordinary read of an Atomic leaf, no extension. The values that the actual sources justify are not covered. Taken up in B8.
* Undefined behavior in its inherited domain (B1.2). **Out of scope**: the concrete execution is missing.
  `reject` is not undefined behavior.
* An element of `Exec_val(P)` (B1.8). **Out of scope**: a justification of contents from actual sources is
  missing. The instances of `EventSide` in the test modules justify no content, so `execVal_exec₀` has
  no witness. Taken up in B7 and B8.
* Safety of an accepted program (B8.4). **Stated** for one context: `SafeAccepted`, concluded from the computed verdict by
  `verdict_accepted`. In the test modules, `entire_accepted` and `branching_accepted` come from their verdicts, the second for a program with
  several executions; `tested_safe` comes from an execution. The composition of contexts is missing.

## Parameters

A parameter is a hypothesis on a contract. It exempts no use from its required check.

* `Contracts.ks`, `Contracts.L`, `Contracts.pm`: the inherited kernel contract, mutex layout and provider
  metadata. Instantiated by the declarations of a program and its library contracts; their enforcement
  is `OB-C08`.
* `Contracts.LTy`, `LocalOK`, `PureOp`, `pureDom`, `pureFn`, `pureTy`, `ModOp`, `modDom`, `modFn`,
  `modRes`: the local types, pure operations and modifications. Their rules are owed by
  Specification 4. Whatever they are, a designation in a result is a part of one of the operands (`Projects`).
* `Contracts.Valid`, `Contracts.RawOK`: the typed domain and the raw decoding relation of a leaf. Their
  relation is owed by the type and representation contracts, with `B1-R10`; none is assumed.
* `Contracts.CmpOp`, `cmpDom`, `Match`, `Strong`: the comparison family (B1.4.6–8). Its public equality
  convention and its availability are not decided here. The clause leaves the actual family to its
  owner; the raw machine has its own interpretation of `Match`.
* `Contracts.Protocol`: the protocol of a Synchronized leaf. Instantiated in B7.
* `Contracts.EndAdmissible`: the termination contract of what ends at a boundary (B2.3.2), checked at each
  represented end (O3, O12, O13, O7). Its content is owed by Specification 4.
* `Contracts.Discharges`: which operations discharge the duty of a resource (B2.3.2, B5.6.4), read on the actual operation in a vocabulary without contracts (`Performed`, `Rec.performed`), its two states and its position. A transport is none
  (`Rec.Discharges.apart`). Its content is owed by Specification 4.
* `Contracts.ty`, `Contracts.Depends`: the type of a leaf, with its law (`ty_law`), and the real dependency of an O5
  (S1 §64.2). The first is owed by Specification 4, the second by the interface that attaches the dependency.
* `ScopeDecl.ends`: the ends of rights that a scope performs, for each way out and each position of its
  closing. A datum of the plan, executed as given. In a designated plan, the designation gives it.
* `Decls`: what the designation reads: the roles of the entry, the classes of end, the routes, the common positions
  and the declared orders (B3.1.1, B3.2). A datum without a legality. Its elaboration from a source is owed by
  Specification 4, and its part for the calls by their computation.
* `Rules`: what the static judgment reads of the contracts (B3.6.1), and the facts of the entry. A datum: that it
  agrees with `Contracts` and with the entry is a premise of any use on executions. **Stated** for the types, the
  duties, the provider and the local operations: `Rules.Declares`. For the class and the pinning of the places that an O14 creates, the
  dependencies declared real and the ended pinning obligations: `Grants`, on the demands that the executions emit; `Grants.of` gives it from
  guarantees that mention no execution. For the facts of the entry: `Declared`. The three are inhabited for the plans `entire` and `branching` of
  the test modules. A datum without a declaration refuses.
* `UnitDecl.prov`, `UnitDecl.owner`: the provider and the owner place of a unit. Data of the plan. Their
  installation at the entry of the body of a function is that of its schema (`Schema`, `supplier_start`).
* `Schema`: the private frame of a function: its provider, its slots, the names of its parameters, its place of result and its locals. A datum of the function; its choice
  is owed by the elaboration, and no contract reads it.
* `Site`: a call with its operands resolved and its internal names. A datum of the plan, formed by `Site.Formed`. The resolution of names, implicit operands and
  guards is owed by the elaboration.
* `Table`, `Pact`: the public contracts, and the interference that they allow. Data: that a function satisfies its contract is `Verified`. A contract is given with its bound, its
  prefixes and its stops; nothing is inferred.
* `Way.reason`: the reason of a transfer. A component of the plan: the constructs of B2 and B5 give it (`reasonOf`, `Returning.way`), and `Func.Channeled` requires them for the returns of a function
  with a channel (`return_selected`). A raw plan keeps the reason that it gives.
* `Channel`, `Func.decode`: the discriminant of a result, its two codes, the parts of each alternative, and the pure operation that separates the codes. Data of the signature, formed by `Channel.Formed`; the
  layout is owed by Specification 4.
* `Domain`, `Variant`: the resolved domains of errors and the declared injections (B5.2.1). Data, resolved by `inject`. Owed by Specification 4.
* `Pact.bound`: what each outcome can leave to the survivors (B4.7.2; B6.9.4). A datum of the contract, none by default: `Pact.Settles` requires the coverage, and `Verified` checks it. Its notation is open.
* `Program.status`: the prepared place, the destination in the base and the channel of the status of an entry (B5.9.1). Absent by default. Its host representation is owed by Specifications 9 and 11.
* `Layout`: the static layout that the elaboration reads. Its choice is owed by Specification 4 and by the
  realization (B2.1.3).
* `Contracts.repr`: the passive representation, written by O8 (`B1-R02`).
* `Ext`: the prefix and outcome relations of the compound forms. A direct call is not an instance: B4.3 asks for relations on the individual operations and excludes an atomic
  transition of a call, and the callee runs on the machine. B5 gives no instance: its failures are outcomes of direct calls. The indirect calls are none either (`Callee`). The test modules instantiate it for
  the creation C4 and the termination C7 (`wExt`), and for O17 to O19 (`arenas`). Instantiated in B7 (creation, compound observations).
* `FactDom`, `Dom`: the facts, their interpretation, the obligations. `Dom.all` interprets a fact by the set of its
  points. The finite facts of the static judgment (`Atom`, `AState`) have the interpretation of the line L5 of B3.12.1. The `rely` is
  instantiated in B7. `Dom.pacts`, `Dom.due`, `Dom.stops`, `Dom.guard` and `Dom.assoc` are the parts that a call reads; they are empty or neutral by default.
* `Callee`, `Dom.assoc`: the operand that names a function, by a code or by a value, and the relation between a code and the private data of its environment (B6.12.4, B6.14.1). A public contract
  names neither. That a table of functions keeps the association is checked at each call (`accepted_selects`).
* `Occurrence`, `Outer`, `Usage`: the resolved references of a function value and the catalogue of the outer bindings (B6.2). Data; their elaboration is owed by Specifications 4 and 12.
* `Environment`, `Callable`: the schema of an environment, its invariants and the public contract of its uses (B6.7.1). Data: that an instance satisfies them is `Whole` and `ContractUse`.
* `Lexicon`, `Meaning`: the codes of the public relations and their interpretation, fixed once for a program (B6.13.1). Owed by Specification 6 for their inclusion.
* `EventSide`: the graph values, the correspondence and the justification of contents. Instantiated in B7
  (B7.23–B7.29) and B8 (B8.3).

## Named premises

* `HeldAtLeaf` (`B1-R02`): a stored authority is held by a leaf. Preserved by every represented
  operation.
* `InitContract`: the static, library and host contracts at the start (B1.6). Owed by the program and by
  Specifications 9 and 11 for their parts.
* `ObsInhabited`: an Atomic or Synchronized leaf has an admissible value (`IF-05`). Owed by the type and
  representation contracts, for each machine.
* `KInvCA`, `DDSound`: inherited invariant and condition on the declarations. `KInvCA` is established at
  the start by `init_contentInv`.
* `Ext.Lawful`, `Ext.Functional`, `Ext.KeepsContent`, `Ext.KeepsBoot`: the laws owed by the provider of a
  compound form. In the test modules, `arenas_lawful` and `arenas_keepsContent` establish the first and the third for the arenas. `Ext.empty` satisfies the first, the third and the fourth for lack of a request.
  `Ext.KeepsBoot` restricts the extension to the common fragment. The direct calls are apart from `Ext`, and `entry_stack` gives the
  correspondence of their stacks.
* `Ext.KeepsFrames` (B2.9.1): a compound form keeps the frame stack of every registered context, except that of
  its own context when its control ends. `Ext.empty` satisfies it for lack of a request. For the direct calls, see `run_stack`.
* `Ext.KeepsIds` (B3.9.2, `B1-R03`): a compound form revives no dead identity and keeps the bounds of `IdsBound`.
  `Ext.empty` satisfies it for lack of a request. It is owed by each provider: B7 for creation.
* `Isolated` and `SparesRun` (B2.9.1): the transitions of a prefix spare a unit and its owner. For the other
  contexts, this is a guarantee owed by B7.
* `FragmentEntry`, `Capacity` (B2.1.4): the entry of the capacity fragment, and the exact capacity contract of
  the local provider. The first is owed by the elaboration, for its hygiene and for the provider of the entry of a program (that of a
  function is installed by its prologue); the second by the realization of the provider.
* `OperandsReady`, `Represented` (B4.5.2): the public facts on the operands before an O6, and the representation contract of their installation. Owed by the caller, whose judgment
  checks the first (`Pact.pre`), and by the contracts of the types.
* `HoldersApart` (B4.5.1): no origin of a yielded `Modify` is exercisable through a place in the candidate state. Owed by the judgment of the caller (`Admits.check`).
* `Program.Grounded` (B4.5.1): the literals of a program name identities that exist, or those of their own frame. Owed by the elaboration.
* `Program.StatusIn` (B5.9.1): the status of an entry names identities that exist when the user code starts. Owed by the elaboration.
* `ReservationsEnd` (B2.3.2; S1 §62.5): the termination contract lets a reservation that a frame holds end. Owed by the contracts of the types.
* `EvenEnds`, `ByContents` (B2.3.2; B6.8.4): the termination contracts do not distinguish the passive boundaries, and read a value by its contents. Used by the parts of `accepted_ends_nothing_due` and
  `moved_duty` that speak of a duty. Inhabited together, with a duty that exists, by `laws_together` in the test modules. Owed by the contracts of the types.
* `Literal.Room` (B6.3.2–3): the conditions of the destination and of the replacements of a literal at its boundary. A local condition: no legality of a store is one of its parts. Owed by the caller,
  and discharged at each construction of the test modules.
* `Contracted` (B1.6, B2.1.4, B3.6.1): the premises of the results from a verdict, listed at the line L5 of B3.12.1. `Declared` is owed by the
  elaboration of the entry, `Rules.Declares` and `Grants` by the contracts of the types, of the provider and of the interfaces.
* `Entered`: the represented entry of a plan. Concluded by `Declared.entered` for an entry without statics nor parameters; a premise otherwise,
  owed by the computation of the calls for the parameters and by the initialization of the module for the statics.
* `Respects` (`B1-R06`): the other contexts respect the rely.
* In `judge_no_reject`, the fact of the normal exit makes the epilogue of the entry legal (B1.6). In
  `SafeAccepted` it is a check (`BootOK.exit`).
* The physical correspondence of the common fragment has no premise here: nothing is concluded on it.

## Clauses of B1 without a representation

* B1.1.1–3: correspondence of the controls with the actual frame and activation stacks beyond the boot
  control (`BootInv`) and the direct calls (`entry_stack`, `run_stack`); the library administration beyond the inherited registries.
* B1.1.4, B1.6: evidence of representation, provenance and transmission of a host value.
* B1.1.6: reservations, interference contract and publication duties of an operation; validation of an
  implementation contract at its providing boundary.
* B1.2: survival of a payload in storage, but for the result of a call. A transfer crosses no boundary of an invocation (`Func.Formed`).
* B1.3: accesses of an unsuccessful poll, interruptible waits, total attempts. The O14 requested by a user
  program is missing: only the control requests one, for an automatic unit.
* B1.4.2–5: the row `EvalInto`, but for the result of a call; contents of a zero-byte value; copy and move as constructions of a source, their
  requests O2, O4, O5 and O8 being heads of a plan.
* B1.4.6–8: conversions, operators that become calls, mixed observation of a region that has both
  Atomic and ordinary leaves.
* B1.5: resolution of implicit operands and guards; the internal order of C5. A callable value is evaluated before its arguments (`selection_kept`). The order of a
  direct call is `site_order`.
* B1.6: evaluated module initializers, the adaptation of a status for its host, external activities, callbacks and drains. The delivery of the status to the base
  is `status_order`.
* B1.7: elaboration of the constructions of B4 to B7 from a source, that of a function value included, and of the parts of B2 listed above.

## Cases of Appendix C left for later chapters

* CF-T37, `B5-T15`: the physical budget, the guard and the diagnostic, the realization. HC-05 and HC-08: B7. HC-14: B8. None is exercised here.
* CF-T28 to CF-T30: a future protocol of the suspended computations (B6.15.3). None is exercised here.
* B6.15.1–2, and the concurrent parts of B-05 and A-3: B7. `Callable.exported` gives the declared data and those of the instance; no rule of transmission reads them here.
* The identity, the generation and the rights of administration of a handle (B-11, CF-T45): Specification 8. The test modules give a handle its rank in the registry only.
* CF-T18, CF-T22, CF-T31 to CF-T36, CF-T38, CF-T40, CF-T46, CF-T49, CF-T60, the composite creation of B5.8.2, and the concurrent parts of CF-T15, `B5-T10`, `B5-T14`, `B5-T18` and `B5-T19`: B7.
* CF-T40, CF-T49, `B4-T24`: B7. The verdict `B4-T20`: the computation of the calls.
* CF-T46, lock contention and the events of attempts; HC-03 and S3-REF-02 (site B1.3), completion edge
  of each success, absence of a mutual order, consumed handle or library receiver: B7. Their kernel
  part is in the test modules.
* CF-T61, the live children at the return of the entry: B7 and Specification 9. Its status and its pin are in the test modules.
* B-07: the verdicts before a divergence and before a stop are in the test modules, with the local judgment of its wait
  under the interference of the child. The resumption after the end of another context, in an accepted program: B7.
* CF-T50, the refinement of a placement: B8.
* A-1, the partial container moved to the operand of a call (B3.5.1–6, B4.5.2): the computation of the calls.
* CF-T49 and CF-T53, physical identities: B7 and B8. HC-09 and B-14: B7. None is exercised here.

## Common fragment of target 13

One fragment is fixed for the safety of accepted programs (B8.4) and its common witness (`B1-R09`): the
boot, entry and return of B1.6; finitely many contexts; source bodies that are finite sequences without
branching on `value`, `local`, `readV`, `write` of ordinary leaves, launch by value C5, observation C8,
and the end by the role of the context. Excluded: conditionals and repetitions of the source body,
calls other than the entry, closures, explicit recoverable errors, deferred actions, Atomic and
Synchronized leaves, mutexes, scoped parallel loops, handles. The checks, phases, cuts, waits,
interruptions, failures and other outcomes that the kept constructions impose are covered.

* Represented: the boot, the four forms and their sequence, their classes, the observation C8 of the
  kernel, the domains.
* Missing: the launch C5 and its transfer, the end of a non-initial context as a step of the program
  (both are phases of an `Ext`), the events and their correspondence, the composition. Taken up in B7 and B8.

The forms of B2 are outside this fragment and add no source form to it. The rules of the forms that it keeps
are unchanged in the extended machine, and the executions of the test modules on these forms are the same,
with the same schedules, on both machines and with their interleavings. The creation C5, the composition and
the common witness of `B1-R09` stay open.

A finite sequence bounds no wait. The common witness of B8.4 controls non-vacuity and replaces no
quantification on the fragment.
-/
