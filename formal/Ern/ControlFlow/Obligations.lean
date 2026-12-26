/-!
# Obligations of the control flow model (`formal/DESIGN.md`, "Control flow milestone", "Obligations")

Scope of this register: Parts I (B1), II (B2) and III (B3) of `specs/ERN_Control_Flow_Specification_v0.md`.
It has one entry per duty `B1-R01` to `B1-R10` and `B2-R01` to `B2-R09` (Part IX), one per line of the table
of B3.12.1, then the other parts that B1, B2 and B3 leave open, the parameters, the named premises, and the
clauses without a representation.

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
  `FrameCoherent`, concluded by `frame_coherent`. The callers that are suspended and the return of an
  invocation are missing.
* Validity contracts for B3. **Stated**, as postconditions: `ClosedAt`, concluded by `closed_at_landing`. See
  `B2-R01` and `B2-R09` for the parts that it leaves.
* No implicit cleanup, no new trap policy. **Documented**: a closing requests each of its operations, and
  the stop runs none (`trap_ends`, `stopped_trail`). An O13 or O12 that is illegal at a closing is a rejected
  request, exposed on the prefix.

Target: one invocation, every plan of the represented forms, both machines, every prefix. Results:
`exit_path`, `end_path`, `nested_first`, `run_units`, `run_actions`, `structured_order`, `loop_order`,
`closed_at_landing`, `frame_coherent`. Taken up with `B2-R01`.

## `B1-R02` (receiver B3, then B7, B8 and Specification 4): transfer acceptance, stored rights and contents

* `StoredInv` and the ordinary contents along the represented edges (B1.1.5, B1.4.2–5). **Stated**:
  `StoredInv` and `ContentInv`, carried by `storedInv_preserved`, `contentInv_step`, `contentInv_run`,
  `init_contentInv` as conclusion. The authorities counted are the stored ones (`HeldBy`): active,
  derived and held by a place (S1 §65.1; B3.9.1, rows O8 and O3). The roots of dynamic storage that a
  place owns are not.
* The same along the edges of a compound form. **Stated**: `Ext.KeepsContent`, carried by
  `contentInv_step` and `contentInv_run`. No instance is established.
* Transfer acceptance and `HXfer`, at the request or by a richer representation (B1.4.5, B3.9.1). **Stated** for
  O4: `HXfer` is a conjunct of `Contract`, on the corresponding leaves, and `Legal` checks it. The transfer
  phases of C5 are missing.
* Distinction of consumption, invalidation and validity end. **Stated**: `EndsValidityV`, `InvalidatesV` and
  `FixesV`, read on the actual step. The invalidation by the phases of C5 is missing.
* Ordinary `NoUncoveredAt`. **Stated**: a premise of the rule of the operations in `Derives` and a field of
  `SafeRel`, on the points of a fact. It removes no transition. The coverage of the phases of creation and of
  C5 is missing.

Target: preservation, on every program, plan, observation and prefix of the represented operations.
Premises: `KInvCA`, `HeldAtLeaf`, `DDSound`, `Ext.KeepsContent`. Excluded: C5, `issue`, effects without a
classified write, Atomic and Synchronized contents. Results: `storedInv_preserved`, `succ_transfer`,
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
* Local identity and dependency invariants for `IdsBound`. **Stated**: `IdsBound`, concluded by `run_idsBound`.

Target: every history from an initial configuration, on both machines, without termination nor completion of a
request. Premises: `InitContract`, `Ext.Lawful`, `Ext.KeepsIds`, `DDSound`. The records are read on the enriched
history, local steps included, and the own accesses of a compound form are not in `Touches`. Results:
`succ_usable`, `endV_keeps`, `dead_stays`, `ends_once`, `run_validityOnce`, `run_idsBound`, `run_occurrences`.
Remaining: C5 and C7 (B7), `EndedCoherent` and the global traces (B8).

## `B1-R04` (receivers B4 and B6; Specification 4 for the interface of types)

* Modular calls, captures, destinations, transfer, yield, reborrow, effects and dependencies; the order
  §45/O4 before O7. **Out of scope**: the invocation protocol is missing (activation of a callee,
  arguments, captures, result delivery, return). A compound form is a parameter (`Ext`).
* Interface of types and effects, with `OB-C07` of the concurrency model. **Out of scope**: no source
  type nor signature is represented; `Contracts.LTy` is the type of a control-local value. Owed by
  Specification 4 for its rules, by B4 and B6 for the interface.

Target: none. Results: none. Taken up in B4 and B6.

## `B1-R05` (receiver B5): outcomes, deferred actions, failures

* Reasons of exit. **Documented**: the reason is a datum of the transfer (`Way.reason`), given by the plan,
  and it stays fixed during the closing (`closing_fixed`). Its classification from an outcome is missing.
* Deferred actions, legal cleanup under `B1-D01`. **Documented**: registration, filter, order and cursor
  are represented (`Action`, `Activation.agenda`). The escape of an action and its failures are missing.
* Realization failures, with their attempts and effects (B1.3). **Out of scope**: no recoverable
  boundary is represented. `Ext.FailTo` declares the relation of a failure and `Plan.op` gives it a
  continuation; no represented operation of the user code has one. The O14 of an automatic unit has the class
  `fail` and no continuation (`fail_no_step`, B2.1.4).

Target: the execution of the actions of a plan with given reasons, on every prefix. Results: `run_actions`,
`closing_fixed`, `exit_actions`, `enroll_step`, `sites_once`. Taken up in B5.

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
* `LocalPres` on `D(P)`. **Documented**: `Judge`, `SafeAccepted` and `TypedPre` are represented; no
  statement goes from the acceptance of a program to all its contexts and prefixes. `SafeAccepted` judges
  the body of the entry only: the body of each context that the program creates remains to be judged
  (B1.7, third judgment, row "Calls, actions and creation"). Taken up in B7 with the creation, then in
  B8 with the composition. `Judge` is a part of `Derives`, by `JudgeFor.derives`: it has no rule for scopes,
  regions, the introduction of a name, the registration of an action, nor the other requests. `Derives` has a
  rule for each represented form, and `SafeAccepted` is stated with it (`SafeAccepted.of_judge` for the
  plans of the first one). The results on the absence of a rule bear on `Judge` only.
* `ContentPres`: see `B1-R02`.
* `H3-Cover`, `GraphCover`, `EventSafe`, `VCoherent`. **Out of scope**: the transport from executions to
  `D(P)`, the correspondence of B8.3, and the coherence of contents with their history are missing.
  `SafeConcurrentTrace` is inherited and is concluded nowhere here.
* Generic `NoUncoveredAt`, `IdsBound`: see `B1-R02` and `B1-R03`. `EndedCoherent`, the refinement and renaming
  duties of P26. **Out of scope**: see the duties above and the lines of B3.12.1.
* Inhabitation on one common witness. **Out of scope**: the transfer C5 of that witness is missing.

Targets: the local correctness of the judgments on any fact domain, extension and machine, for one
context under a rely; the domains on every represented program; the contents as above. Results:
`judge_sound`, `judge_no_reject`, `judge_wait`, `judge_run`, `judge_diverges`, `not_derivable`,
`derive_sound`, `derive_no_reject`, `derive_wait`, `derive_run`, `derive_diverges`, `not_derives`, `derive_complete`,
`init_contentInv`, `execType_exec₀`, `execVal_exec₀`, `exec₀_preExec₀`. Remaining: the composition,
and every part above. Taken up in B8.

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

* Rules of regions, targets and exits, coherence of activations. **Documented** for one invocation: the plan
  and its formation (`Plan.Formed`), the elaboration (`Stmt.elab`), the closing (`Activation.agenda`).
  `FrameCoherent` states the coherence of a control with its invocation.
* Creation of storage and witness of the final closing, entries that are not complete and fresh turns
  included. **Stated**: `ClosedAt`, `Landing`, as conclusions.
* The omitted domains: calls (B4), escapes and failures of actions (B5), captures (B6), creation and other
  contexts (B7). **Out of scope**: their forms are parameters (`Ext`).
* The roles of these forms in the plan (B3.2). **Documented**: `Decls`, `Ref`, `Decls.link`. The designation and
  the static judgment read the same positions, on the skeleton of the plan (`Skel`).

Target: every prefix of one invocation, both machines, every interleaving. No premise supposes the
legality of a later O13, the progress, or the completion of a closing. Premises: `Ext.Lawful`,
`DDSound`, `KInvCA` and `ControlLive` at the start. Excluded: the forms of `Ext`. Results:
`activations_fresh`, `units_distinct`, `exit_path`, `end_path`, `run_units`, `epilogue_units`,
`structured_order`, `loop_order`, `closed_at_landing`, `frame_coherent`, `unit_stable`. Remaining: the link
between the static roles and the identities of an execution (line L5 of B3.12.1), and the omitted domains. Taken
up in B4 to B6 and in B8.

## `B2-R02` (receivers B3, B4, B8 and the realization): provider and capacity

* The formation, the bound and the hygiene of a plan with its inserted ends (B3.1.1). **Stated**: `Plan.Formed`,
  `Plan.peak`, `Plan.Tidy`, as conclusions of `designated_formed`, `designated_peak` and `designated_tidy`. An
  inserted end names a role by a name of the source, never by an internal place.
* The bound in places of a finite plan, and the absence of `fail`. **Stated**: `Capacity` and `FragmentEntry`,
  carried by `capacity_suffices` and `if02_on_fragment`.
* Installation and initialization of the provider and of the owner places in the frame of a body. **Out of
  scope**: the entry protocol of a body is missing. `FragmentEntry` has them as premises. Owed by B4.
* Adequacy of shapes and parts: root and parts of a unit, elements of zero size, partial aggregates.
  **Documented**: `UnitShape`, `Layout`; no predicate relates them to the types.
* `K.Deallocable` and `K.FreeCompat` on the identities allocated. **Documented**: conditions of the O13 of a
  unit (`FreePre`), never supposed at the allocation. Owed by the provider contract.
* The actual allocation and release, metadata, physical capacity, alignment and fragmentation. **Out of
  scope**: the concrete provider is missing. Owed by B8 and the realization.

Target: a finite plan without extension head, with static shapes, in one invocation of the only live context,
on every prefix of both machines. Premises: `FragmentEntry`, `Capacity`, `DDSound`, the bound within the
capacity. Excluded: bytes, alignment, fragmentation, dynamic sizes, recursion, interference on the
provider. Results: `fragment_load`, `load_step`, `capacity_suffices`, `designated_peak`, `designated_tidy`. The
bound is on an abstract count of places and says nothing of the use of a physical stack. The clause
`Clause.capacity` of the static judgment compares the units due at a node with the declared capacity; that this
comparison gives the premises of `capacity_suffices` is not concluded. Taken up in B4 and B8, then in the
realization.

## `B2-R03` (receiver B3, then B5, B7 and B8): legality of the ends along a path

* The plan of ends of rights, O3, O12, O13 and O7, reset for reuse and earlier placement included. **Stated**:
  `Designated`, a relation between the declarations, a base plan and its only designated plan, without a legality
  verdict. It is computed by `designate`. The structural ends stay those of B2.
* `EndAdmissible` along the paths. **Stated** as a check of each represented end (`EndsOK`), and by the clause
  `Clause.duty` of the static judgment, on the finite facts of the due contents.
* The acceptance criterion on paths. **Stated**: `Judged`, the static judgment of the designated plan, as the
  least solution of its equations (`Flows`) with the obligations of each node (`Static`).
* That an accepted source is safe on its executions. **Out of scope** of what is proved: see the line L5 of
  B3.12.1.

Target: every declaration, contract and base plan of the represented forms. No acyclicity and no local rule is
supposed, and no other plan is searched after a refusal. Results: `designate_iff`, `designated_unique`,
`designate_total`, `erase_designated`, `Decls.Ends.unused`, `Decls.Ends.first`, `Decls.Ends.once`, `judged_iff`,
`judge_iff`, `judge_total`. The coverage of the demands is on the paths of the flow, not on executions. Taken up in B5 for the
reasons, in B7 and in B8.

## `B2-R04` (receiver B4): invocation and result

* Preparation and transfer of a result, evaluation of the arguments, protection under O6 and O7, implicit
  parameters, dependencies of the result. **Out of scope**: the invocation protocol and the destination of
  the caller are missing. The payload of a transfer inside an invocation is a value of the control
  (`Ctl.pay`), kept during a closing (`ClosedAt`).

Target: none. Results: none for this duty. Taken up in B4.

## `B2-R05` (receiver B5): reasons, failures and error actions

* Classification of an outcome as a reason, `try`, composition of errors. **Out of scope**: missing;
  `Way.reason` is an input.
* `errdefer`. **Documented**: the filter of a registration (`ActDecl.errOnly`) reads the reason of the
  transfer.
* Failures and escapes in an action, partial captures and results, abnormal exits, exhaustion before an
  entry. **Out of scope**: missing. An action has no target outside of itself (`Action.Formed`).
* A classification that changes during cleanup. The clause is a duty addressed to B5, and B5 answers it: the
  reason is fixed at the start of the closing (B5.6.1–2), and it stays stable for a failure inside an action
  (B6.11.4). The two texts do not conflict. **Documented**: the model fixes the reason
  (`closing_fixed`).
* Prepared values of an action that the reason does not select (B5.6.1). **Documented**: they end by the lists
  `ScopeDecl.ends` of this way out, which the designation fills. The static judgment checks each edge: it refuses
  a prepared observation in conflict with a later modification on the edge that keeps both. Classification
  of the reasons: B5.

Target: the execution of actions with given reasons. Results: `run_actions`, `closing_fixed`, `exit_actions`,
`sites_once`. Taken up in B5.

## `B2-R06` (receiver B6): callable values and captures

* Contracts of callable values and captures, escape of a resource, transfer of obligations. **Out of scope**:
  callable values and closures are missing. A deferred body reads the bindings of its site, except the
  values prepared at the registration (`Action.vals`): this interface decides no type of closure.

Target: none. Results: none. Taken up in B6.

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
* Contracts of pattern binding, copy and move; recycling of containers. **Out of scope**: patterns are given as
  resolved tests and binding declarations (`Test`, `Arms`).

Target: none. Results: `closed_at_landing`, for the checks along a closing (`ObligationsChecked`). Owed by
Specification 4; the uses are taken up from B3 on.

## `B2-R09` (receiver B8, and the realization in Specifications 8, 10, 11 and 13): composition and realization

* The postconditions of `ScopeClosed` beyond `ClosedAt`: rights, supports and roles of a result (B3, B4),
  captures (B5, B6), concurrent guarantees and `LifetimeOrdered` (B7), composition (B8). **Out of scope**: their
  objects are missing.
* Correspondence of a closing with events, `hb` and validity events (B2.8.5). **Out of scope**: an O13 is an
  operation with labels (`Act.labels`), and no event is related to it.
* Provider and stack at the realization, reuse of bytes and physical identities. **Out of scope**: the
  realization is missing.

Target: none beyond `closed_at_landing`. No closure of this duty. Taken up in B8, then in the realization.

## Lines of B3.12.1

Each entry gives the parts of its line by conclusion, then the checks that await another chapter. "The flow"
is the set of the nodes and symbolic states that `Decls.Reached` gives for the declarations and the skeleton of a
plan; a result on the flow bears on no execution, except `located_flow`, which gives the node of a control and says nothing
of its symbolic state.

### Line L1, P26, `B1-R01`, `B2-R01`: roles, routes and frames

* Fresh activations and injectivity of the live roles (B3.2.1). **Stated**: a name `Ref` for the instance of a
  site, with its age, and the causes `multiple` and `collision` of a formation error (`Decls.Doubled`,
  `Decls.Collides`). Target: every reached edge. Results: `carry_injective`, `Decls.corr_inj`, `flow_finite`.
* Explicit absence. **Documented**: an absent role has no entry in `Sym`, and each fact on it is false (`Atom`).
* Ownership after an O4. **Documented**: `Decls.transport` on the flow, `transferring` on the facts, `succ_transfer` on
  the kernel. No theorem relates the three.
* Substitutions of an edge and routes (B3.2.1–2). **Documented**: `Decls.common`, `Decls.route`; an operation searches no
  other provider.
* Commutation with a renaming (P26). **Documented**: the designation receives no identity of the kernel
  (`designated_skel`). A renaming of names and sites, with its action on `Decls`, is missing.
* Coherence of the frame of a control. **Stated**: `FrameCoherent`, for one invocation. The coherence with a caller is
  missing.
* Checks that await: B4, B5 and B6 for the roles of their interfaces; B8 for the composition.

### Lines L2 and L3, F3: demands, frontiers and order of the ends

* The flow and its demands (B3.5.1–4). **Stated**: `Decls.Reached`, `Decls.uses`, `Decls.persist`, `Decls.sups`,
  `Decls.bars`, and `Least`, the least solution. Results: `solve_iff`, `solve_total`, `Decls.Ends.unused`.
* Occurrences of a content, transfer and reuse (B3.5.5, step 1). **Documented**: `Sym.opened`, `Decls.establish`,
  `Decls.moved`; the causes of a collision. On a history: `occAt`, `run_occurrences`. No theorem relates the
  occurrences of the flow to those of a history.
* Unique ends on every path (B3.5.5). **Stated**: `Decls.Ends`, `Decls.Places`. Results: `Decls.Ends.first`,
  `Decls.Ends.once`, `Decls.Places.unique`, `designated_unique`.
* Rank and precedences (B3.5.6). **Stated**: `Queue`, `Cyclic`, `Decls.Precedes`. Results: `Queue.unique`,
  `Queue.exists_iff`.
* The ends of the members of a joint end (S1 §69, §70). **Documented**: `Decls.raze` and `Decls.bury` on the flow,
  `Dies` on the kernel.
* Checks that await: B8 and the realization for the refinement of a placement.

### Line L4, F2: finite facts and queries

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
* No undocumented exclusion. The queries have two frames, that of the entry and that of its caller; O7 is judged at
  the end of the entry only; the common positions of a join rename no fact, and a source that needs it is refused.
* Independent outcomes and refinements. **Documented**: the issues of a CAS are two edges. No fact of a test is kept:
  two tests of one value are not correlated.
* Checks that await: B4 for the frames of a call; B7 for the classes Atomic and Synchronized under interference.

### Line L5, F1: from the facts to the executions

* An interpretation of the atoms on the configurations of the machine, and its preservation by each operation, by each
  local step, and at the entry. **Out of scope** of what is defined: the map from the names `Ref` to the identities
  of an execution is missing. The control part is established (`located`): the node of a control is a reached one. Until the
  map is given, a verdict of `judge` bears on the plan and concludes nothing on the requests of its executions.
* Preservation from facts given by points, with independent premises. **Stated**: `Derives`, `SafeRel`. Results:
  `derive_sound`, `derive_run`, `derive_complete`, `SafeAccepted.of_rel`.
* Checks that await: B7 for the stability and the concurrent invariants.

### Line `B2-R03`, H20: closing of an accepted plan

* The suffix of a closing, the selected actions in their order, the partial preparations and the distinct O13 and
  O7. **Documented**: the machine of B2 executes the designated plan without another rule. Results: those of
  `B2-R01`, and `Plan.atEdge_uniform` for the bodies whose ends depend on the closing edge.
* `ScopeClosed` as a postcondition only. **Stated**: `ClosedAt`, concluded by `closed_at_landing`; it is a premise of no
  rule of `Derives` nor of `Static`.
* Checks that await: B5 for the issues, B7 and B8 for the composition.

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
* The duty of the storage of an owner moved by O4, and an ordinary write over a due content: not exercised.
* Checks that await: Specification 4 for the contracts; B4 and B7 for a completion handle.

### Line `B2-R02`: provider

* Isolated slots, budget and restitution. **Stated**: `Reserve`, `FragmentEntry`, `Capacity`. Results:
  `capacity_suffices`, `designated_peak`, `designated_tidy`. In the test modules, `entire` has its provider in the
  prefix of its entry.
* Checks that await: B4 for the installation, B8 and the realization for the physical capacity and the release. A
  number of places is no bound in bytes.

### Line L6, `B1-R02`: stored rights and contents

* The components of `StoredInv`, `HXfer`, the transfer of contents, `NoUncoveredAt`: see `B1-R02`.
* Preservation by O3, O4, O8, O9, O10, O12, O13 and O7: `storedInv_preserved`.
* Checks that await: Specification 4 for the types; B7 for O11 and C5; B8.

### Line L7, `B1-R03`: end of validity

* `ValidityOnce`, `IdsBound`, transitive deaths, freshness: see `B1-R03`. No end of validity is given to a `Moved` leaf
  nor to the main place of an O12 (`endV_keeps`).
* Checks that await: B7 for C7, B8 for `EndedCoherent` and the global traces.

### Line `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: interfaces of the next chapters

* No other part is represented than in the entries of these duties above.
* Checks that await: B4 for calls, results, reborrows and updates of routes; B5 for the issues and the failures of a
  preparation; B6 for captures and escapes; B7 for the cancellation.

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
* The same from the verdict of the static judgment on `TypedPre`: open, with the line L5.
* Checks that await: B8 for the interfaces, `GraphCover`, `EventSafe` and `VCoherent`.

## Other open parts of B2

* Event correspondence of B2.8.5, line by line. **Out of scope**: see `B2-R09`. Taken up in B7 and B8.
* `Quiescent` (B2.8.3, B3.3.3), a predicate for the reuse of a usable place. **Documented**: `Quiescent`,
  `QuiescentStrong` and `LogicalFreshness`, concluded by `endUse_quiescent`, `alloc_quiescent` and `enter_quiescent`.
  None is a precondition of an operation. The note that B3.3.3 cites for `LogicalFreshness` is not among the
  specifications: the definition follows B2.8.3 and B3.3.3 only.
* No general guarantee `NoLock` (B2.1.5, B2.8.1). A closing may have no legal continuation: the rejected
  O13 is then exposed on the prefix, and no landing follows (`never_lands` in the test modules). The static
  judgment refuses such a plan at the node of the closing (`freeing`). See the line
  L5 of B3.12.1 for what this verdict does not give yet.
* Replacement of a live value (B2.3.2, B3.3.2). **Documented**: `Case` gives the declared case of an assignment, and
  `Assign.stmt` its construction, with the O12 of the old value when the case prescribes one (`assign_order`,
  `Case.replaces`). An ordinary write over a content whose duty is due is not refused by `EndAdmissible`, which is
  read at ends only. The case and its termination contract are owed by Specification 4.
* Grouping of the places of one scope in one unit (B2.1.3). **Documented**: `UnitDecl.parts` maps names to parts
  of one root. That a grouping keeps the rights and dependencies of its parts is not concluded: an operation
  on a common root may meet the parts together (`common_root` in the test modules). Taken up in the realization.
* Region of a temporary whose content moves to a surviving destination (B2.4.3, B2.3.1). **Documented**: O4 is a
  request of the plan (`Head.transfer`), and the test modules move the unit of a turn out of it. The elaboration
  of the constructions still retains the region.
* `EvalInto` with a legal destination in place of a unit (B2.1.3, B2.3.1), and with it the results and the
  prepared values that need storage (B2.6.2, B2.7.1). **Out of scope**: missing. The result of a block and a
  prepared value are values of the control. Taken up in B4.
* The value that decides a condition (B2.4.2, B1.4.6–8). **Out of scope** of the order relations: they state
  which evaluations follow which, not the link between the value produced and the alternative taken. `Tests`
  admits the same evaluations for a true and for a false outcome, up to the closing of a retained region, and
  what uses it (`Either`, `Selects`, `Turn`, `structured_order`) inherits this; `Evals` does the same for the
  two alternatives of a `select` and for the two branches of a `cas`, which only their positions distinguish.
  The branch of an execution is that of the machine (`testOf`, `Edge`). `cond_follows` and `cas_follows` complete
  these relations: the branch followed is that of the value of the control, and of the actual issue.
* Exhaustiveness and disjointness of patterns, legality of guards (B2.4.3). **Out of scope**: `Arms` runs in
  its order and has a declared last alternative. Owed by Specification 4.
* Iterator loops (B2.5.1). **Out of scope**: they need the calls of B4 and library contracts.
* The loop interface of B3 (B2.5.2): invariants, eligibility after a reset, placement. **Documented**: the least
  solution on the back edges, for the demands (`Least`) and for the facts (`Flows`), with the instances of one site
  told apart by age (`Ref.old`).
* Static graph and judgments of B2.9.1. **Documented**: `Skel.succ` gives the edges of a plan, with every declared
  issue; the judgment on exits and obligations is `Static`.
* Invocation boundary (B2.8.2). **Documented** for the entry of a program: the units are closed before its O7
  (`epilogue_units`). Nested invocations are missing. Taken up in B4.

## Other open parts of B1

* `IF-02` for a request in its declared failure class (B1.1.6, B1.2). **Stated** with the premise `¬
  Fails` (`Iface.IF02`). The O14 of an automatic unit makes this premise effective: `failed_alloc` in the
  test modules gives a legal and enabled O14, with an admissible observation and no success. The wording of
  the clause, without the premise, holds on the domain of `if02_on_fragment`, where the absence of `fail`
  is proved. Elsewhere it is open: neither `Enabled`, nor the admissible observations, nor the clause are
  changed to obtain it. See `alloc_class` for O14 at the kernel.
* `IF-03` at the realization boundary (B1.1.6, B1.3). **Out of scope**: the boundary is missing.
  Established: `if03_kernel`, on the inherited relations of O7 and C7. Owed to B5, B7 and the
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
* Safety of an accepted program (B8.4). **Documented**: `SafeAccepted` is defined and inhabited in
  the test modules (`full_accepted`, `tested_safe`, `entire_accepted`), the last two from an execution and not from the
  static verdict; no theorem concludes from it.

## Parameters

A parameter is a hypothesis on a contract. It exempts no use from its required check.

* `Contracts.ks`, `Contracts.L`, `Contracts.pm`: the inherited kernel contract, mutex layout and provider
  metadata. Instantiated by the declarations of a program and its library contracts; their enforcement
  is `OB-C08`.
* `Contracts.LTy`, `LocalOK`, `PureOp`, `pureDom`, `pureFn`, `pureTy`, `ModOp`, `modDom`, `modFn`,
  `modRes`: the local types, pure operations and modifications. Interface in B4 and B6; rules in
  Specification 4.
* `Contracts.Valid`, `Contracts.RawOK`: the typed domain and the raw decoding relation of a leaf. Their
  relation is owed by the type and representation contracts, with `B1-R10`; none is assumed.
* `Contracts.CmpOp`, `cmpDom`, `Match`, `Strong`: the comparison family (B1.4.6–8). Its public equality
  convention and its availability are not decided here. The clause leaves the actual family to its
  owner; the raw machine has its own interpretation of `Match`.
* `Contracts.Protocol`: the protocol of a Synchronized leaf. Instantiated in B7.
* `Contracts.EndAdmissible`: the termination contract of what ends at a boundary (B2.3.2), checked at each
  represented end (O3, O12, O13, O7). Its content is owed by Specification 4.
* `Contracts.ty`, `Contracts.Depends`: the type of a leaf, with its law (`ty_law`), and the real dependency of an O5
  (S1 §64.2). The first is owed by Specification 4, the second by the interface that attaches the dependency.
* `ScopeDecl.ends`: the ends of rights that a scope performs, for each way out and each position of its
  closing. A datum of the plan, executed as given. In a designated plan, the designation gives it.
* `Decls`: what the designation reads: the roles of the entry, the classes of end, the routes, the common positions
  and the declared orders (B3.1.1, B3.2). A datum without a legality. Its elaboration from a source is owed by
  Specification 4 and by B4 for the interfaces.
* `Rules`: what the static judgment reads of the contracts (B3.6.1), and the facts of the entry. A datum: that it
  agrees with `Contracts` and with the entry is a premise of any use on executions. **Stated** for the types, the
  duties, the provider and the local operations: `Rules.Declares`, inhabited for the plan `entire` of the test
  modules. The class and the pinning of the leaf that a role designates, the real dependencies, the ended pinning
  obligations and the facts of the entry await the identities of an execution (line L5).
* `UnitDecl.prov`, `UnitDecl.owner`: the provider and the owner place of a unit. Data of the plan. Their
  installation at the entry of a body is owed by B4.
* `Way.reason`: the reason of a transfer. A datum of the plan. Its classification is owed by B5.
* `Layout`: the static layout that the elaboration reads. Its choice is owed by Specification 4 and by the
  realization (B2.1.3).
* `Contracts.repr`: the passive representation, written by O8 (`B1-R02`).
* `Ext`: the prefix and outcome relations of calls, actions and creation. Instantiated in B4 (calls), B5
  (actions, failures), B6 (callable values) and B7 (creation, compound observations).
* `FactDom`, `Dom`: the facts, their interpretation, the obligations. `Dom.all` interprets a fact by the set of its
  points. The finite facts of the static judgment (`Atom`, `AState`) have no interpretation on configurations: see
  the line L5 of B3.12.1. The `rely` is instantiated in B7, the `Duty` in B4 to B7.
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
  compound form. `Ext.empty` satisfies the first, the third and the fourth for lack of a request.
  `Ext.KeepsBoot` restricts the extension to the common fragment: an ordinary call of the initial
  context does not satisfy it, and B4 owes the correspondence of stacks that replaces it.
* `Ext.KeepsFrames` (B2.9.1): a compound form keeps the frame stack of every registered context, except that of
  its own context when its control ends. `Ext.empty` satisfies it for lack of a request. An ordinary call
  does not, and B4 owes the correspondence of stacks that replaces it.
* `Ext.KeepsIds` (B3.9.2, `B1-R03`): a compound form revives no dead identity and keeps the bounds of `IdsBound`.
  `Ext.empty` satisfies it for lack of a request. It is owed by each provider: B4 for calls, B5 for failures, B6
  for callable values, B7 for creation.
* `Isolated` and `SparesRun` (B2.9.1): the transitions of a prefix spare a unit and its owner. For the other
  contexts, this is a guarantee owed by B7.
* `FragmentEntry`, `Capacity` (B2.1.4): the entry of the capacity fragment, and the exact capacity contract of
  the local provider. The first is owed by the elaboration, for its hygiene, and by B4, for the installation
  of the provider; the second by the realization of the provider.
* `Respects` (`B1-R06`): the other contexts respect the rely.
* In `judge_no_reject`, the fact of the normal exit makes the epilogue of the entry legal (B1.6). In
  `SafeAccepted` it is a check (`BootOK.exit`).
* The physical correspondence of the common fragment has no premise here: nothing is concluded on it.

## Clauses of B1 without a representation

* B1.1.1–3: correspondence of the controls with the actual frame and activation stacks beyond the boot
  control (`BootInv`); suspended callers; the library administration beyond the inherited registries.
* B1.1.4, B1.6: evidence of representation, provenance and transmission of a host value.
* B1.1.6: reservations, interference contract and publication duties of an operation; validation of an
  implementation contract at its providing boundary.
* B1.2: boundaries of an invocation crossed by a transfer; survival of a payload in storage.
* B1.3: accesses of an unsuccessful poll, interruptible waits, total attempts. The O14 requested by a user
  program is missing: only the control requests one, for an automatic unit.
* B1.4.2–5: the row `EvalInto`, contents of a zero-byte value; copy and move as constructions of a source, their
  requests O2, O4, O5 and O8 being heads of a plan.
* B1.4.6–8: conversions, operators that become calls, mixed observation of a region that has both
  Atomic and ordinary leaves.
* B1.5: resolution of implicit operands, guards and reborrows; callable and receiver before arguments;
  internal order of B4 and C5.
* B1.6: evaluated module initializers, delivery of the entry result to the base, status of an
  application, external activities, callbacks and drains.
* B1.7: elaboration of the constructions of B4 to B7, and of the parts of B2 listed below; verification of
  recursive bodies.

## Cases of Appendix C left for later chapters

* CF-T37: B5. CF-T45: B4. HC-05 and HC-08: B7. HC-14: B8. None is exercised here.
* CF-T46, lock contention and the events of attempts; HC-03 and S3-REF-02 (site B1.3), completion edge
  of each success, absence of a mutual order, consumed handle or library receiver: B7. Their kernel
  part is in the test modules.
* CF-T61, duties at the return of the entry: B5 and B7.
* B-07: the verdicts before a divergence and before a stop are in the test modules, with the local judgment of its wait
  under the interference of the child. The resumption after the end of another context, in an accepted program: B7.
* CF-T06, the classification of its reasons: B5; its placement is in the test modules. CF-T16, its failures: B5.
  CF-T39, its error part: B5. CF-T50, the refinement of a placement: B8.
* A-1, the template of the destination of a call (B4.5.2): B4. B-08, the computation of the reason: B5.
* CF-T49 and CF-T53, physical identities: B7 and B8. HC-09, B-03 and B-14: B7. None is exercised here.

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
  (both are phases of an `Ext`), the events and their correspondence, the composition. Taken up in B4,
  B7 and B8.

The forms of B2 are outside this fragment and add no source form to it. The rules of the forms that it keeps
are unchanged in the extended machine, and the executions of the test modules on these forms are the same,
with the same schedules, on both machines and with their interleavings. The creation C5, the composition and
the common witness of `B1-R09` stay open.

A finite sequence bounds no wait. The common witness of B8.4 controls non-vacuity and replaces no
quantification on the fragment.
-/
