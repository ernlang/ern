/-!
# Obligations of the control flow model (`formal/DESIGN.md`, "Control flow milestone", "Obligations")

Scope of this register: Part I (B1) of `specs/ERN_Control_Flow_Specification_v0.md`. It has one entry
per duty `B1-R01` to `B1-R10` (Part IX), then the other parts that B1 leaves open, the parameters, the
named premises, and the clauses of B1 without a representation.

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

* Scopes, continuations, edges, frames, temporaries and `defer`; entry, exit and validity contracts for
  B3. **Out of scope**: the machine of scopes is missing (lexical scopes with their closing sequence,
  automatic storage, temporaries, deferred actions). `Request.Cur.leave` unwinds the control to its
  target and closes nothing.
* No implicit cleanup, no new trap policy. **Out of scope** as a contract on scopes, for the same
  reason.

Target: none. Results: none for this duty. `trap_ends` and `trap_licenses_nothing` (`B1-D01`)
concern the stop of the represented machine. Taken up in B2.

## `B1-R02` (receiver B3): transfer acceptance, stored rights and contents

* `StoredInv` and the ordinary contents along the represented edges (B1.1.5, B1.4.2–5). **Stated**:
  `StoredInv` and `ContentInv`, carried by `storedInv_preserved`, `contentInv_step`, `contentInv_run`,
  `init_contentInv` as conclusion. The authorities counted are the stored ones (`HeldBy`): active,
  derived and held by a place (S1 §65.1; B3.9.1, rows O8 and O3). The roots of dynamic storage that a
  place owns are not.
* The same along the edges of a compound form. **Stated**: `Ext.KeepsContent`, carried by
  `contentInv_step` and `contentInv_run`. No instance is established.
* Transfer acceptance and `HXfer`, at the request or by a richer representation (B1.4.5). **Out of
  scope**: the relocation of contents by O4 and by the transfer phases of C5 is missing, with its
  positional correspondence between source and destination leaves.
* Distinction of consumption, invalidation and validity end. **Out of scope**: consumption (O4) and
  invalidation have no represented request; only the validity end O12 is one (`Demand.endV`).
* Ordinary `NoUncoveredAt`. **Out of scope**: the predicate and the coverage of effects by events are
  missing.

Target: preservation, on every program, plan, observation and prefix of the represented operations.
Premises: `KInvCA`, `HeldAtLeaf`, `DDSound`, `Ext.KeepsContent`. Excluded: O4, C5, O8, `issue`,
effects without a classified write, Atomic and Synchronized contents. Results:
`storedInv_preserved`, `readV_binds`, `endV_contents`, `contentInv_step`, `contentInv_run`.
Remaining: every part above except the first on the represented edges. Taken up in B3, then in B7
for C5.

## `B1-R03` (receiver B3): end of validity and eligibility

* Effects of initialization and of the validity end on the state and the contents (B1.4.5).
  **Documented**: `effS`, `effV`, `ContentLeaf`; no predicate states them as a contract on histories.
* The state lemma `ValidityOnce.ends`, from formation, freshness and preconditions. **Out of scope**:
  the record of the validity ends of a storage along a history is missing.
* Eligibility after `Init`, `Moved`, `Uninit` and transfer. **Out of scope**: the history of eligible
  sources is missing. `Init` is not read as eligibility.
* No normative birth restriction. No such restriction is stated by the model.
* Local identity and dependency invariants for `IdsBound`. **Out of scope**: the predicate is missing.

Target: the effects. Results: `endV_contents`, `readV_binds`. They say nothing of a later
access to an ended storage, nor of freshness. Taken up in B3.

## `B1-R04` (receivers B4 and B6; Specification 4 for the interface of types)

* Modular calls, captures, destinations, transfer, yield, reborrow, effects and dependencies; the order
  §45/O4 before O7. **Out of scope**: the invocation protocol is missing (activation of a callee,
  arguments, captures, result delivery, return). A compound form is a parameter (`Ext`).
* Interface of types and effects, with `OB-C07` of the concurrency model. **Out of scope**: no source
  type nor signature is represented; `Contracts.LTy` is the type of a control-local value. Owed by
  Specification 4 for its rules, by B4 and B6 for the interface.

Target: none. Results: none. Taken up in B4 and B6.

## `B1-R05` (receiver B5): outcomes, deferred actions, failures

* Reasons of exit, deferred actions, legal cleanup under `B1-D01`. **Out of scope**: the reasons of exit
  and the deferred actions are missing.
* Realization failures, with their attempts and effects (B1.3). **Out of scope**: no recoverable
  boundary is represented. `Ext.FailTo` declares the relation of a failure and `Plan.op` gives it a
  continuation; no represented operation has one (`coreIface_laws`).

Target: none. Results: none for this duty. Taken up in B5.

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
* `ElabOK`: **documented** for the constructions `Src` only (`Src.elab`).
* `LocalPres` on `D(P)`. **Documented**: `Judge`, `SafeAccepted` and `TypedPre` are represented; no
  statement goes from the acceptance of a program to all its contexts and prefixes. `SafeAccepted` judges
  the body of the entry only: the body of each context that the program creates remains to be judged
  (B1.7, third judgment, row "Calls, actions and creation"). Taken up in B7 with the creation, then in
  B8 with the composition.
* `ContentPres`: see `B1-R02`.
* `H3-Cover`, `GraphCover`, `EventSafe`, `VCoherent`. **Out of scope**: the transport from executions to
  `D(P)`, the correspondence of B8.3, and the coherence of contents with their history are missing.
  `SafeConcurrentTrace` is inherited and is concluded nowhere here.
* Generic `NoUncoveredAt`, `IdsBound`, `EndedCoherent`, the refinement and renaming duties of P26. **Out
  of scope**: see the duties above and the next section.
* Inhabitation on one common witness. **Out of scope**: the transfer C5 of that witness is missing.

Targets: the local correctness of the judgments on any fact domain, extension and machine, for one
context under a rely; the domains on every represented program; the contents as above. Results:
`judge_sound`, `judge_no_reject`, `judge_wait`, `judge_run`, `judge_diverges`, `not_derivable`,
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

## Other open parts of B1

* `IF-02` for a request in its declared failure class (B1.1.6, B1.2). **Stated** with the premise `¬
  Fails` (`Iface.IF02`), which no represented operation of the machine makes effective. See
  `alloc_class` for O14 at the kernel.
* `IF-03` at the realization boundary (B1.1.6, B1.3). **Out of scope**: the boundary is missing.
  Established: `if03_kernel`, on the inherited relations of O7 and C7. Owed to B5, B7 and the
  realization.
* `IF-04` for the complete protocols (B1.1.6). **Stated**: the field `fresh` of `Ext.Lawful`, carried by
  `op_step_frame`, `step_keeps`, `localRun_good`, `bootInv_step` and `step_path` through `Ext.Lawful`.
  Established: `if04_kernel`, on the inherited
  labels of C4 and C5 along inherited runs. Owed by the creation of B7.
* Row "Designate" of B1.4.2–5: the base, indices and projections of a designation, and the bounds check
  before the memory use. **Documented**: names and passive designations are represented
  (`LVal.desig`, `Src.name`), a place is revalidated at its use (`Contract`), and the destination is
  designated before the content is evaluated (`Form`, `Src.elab_order`). The indexed construction is
  missing.
* The rule "base before indices" of B1.5. **Out of scope**: for the same reason. The part of the order
  statement on designations (`Evals`, `Src.elab_order`) that concerns it stays open. Both are taken up in
  B3.
* Any concrete transformation of the evaluation order, dependencies, commutation of steps (B1.5,
  second and third paragraphs; P24–P26). **Out of scope**: dependencies and a refinement relation
  between plans are missing. `run_order` and `elab_run_order` state the source order and permit no
  exchange. Taken up in B8 with `B1-R09`.
* Transport of fresh names (B1.5, third paragraph). **Out of scope**: a renaming by sort, with its action
  on states, histories and controls, is missing. `step_determined` fixes the correspondence:
  it takes the same installed identity on both sides. Taken up in B8 with `B1-R09`.
* `HXfer`, contents under relocation and transfer (B1.4.5): see `B1-R02`. Taken up in B3 and B7.
* O8, `issue`, effects without a separately classified write (B1.4.5): see `B1-R08`. Taken up in B7.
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
  Taken up in B8.
* Undefined behavior in its inherited domain (B1.2). **Out of scope**: the concrete execution is missing.
  `reject` is not undefined behavior.
* An element of `Exec_val(P)` (B1.8). **Out of scope**: a justification of contents from actual sources is
  missing. The instances of `EventSide` in the test modules justify no content, so `execVal_exec₀` has
  no witness. Taken up in B7 and B8.
* Safety of an accepted program (B8.4). **Documented**: `SafeAccepted` is defined and inhabited in
  the test modules; no theorem concludes from it.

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
* `Contracts.EndOK`: the termination contract of a place (O12). Instantiated in B3.
* `Contracts.repr`: the passive representation. Instantiated in B3 with `B1-R02`.
* `Ext`: the prefix and outcome relations of calls, actions and creation. Instantiated in B4 (calls), B5
  (actions, failures), B6 (callable values) and B7 (creation, compound observations).
* `FactDom`: the facts, their interpretation, the obligations. Instantiated in B3; its `rely` in B7; its
  `Duty` in B4 to B7.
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
* B1.2: regions and boundaries crossed by a transfer, survival of its payload in storage.
* B1.3: accesses of an unsuccessful poll, interruptible waits, total attempts. O14 is represented at the
  kernel only (`allocIface`): no plan requests it.
* B1.4.2–5: the indexed designation (see above); the rows `EvalInto`, copy, move, attach and store
  (O4, O5, O8), derivation O2 in user code, intermediates with storage, contents of a zero-byte
  value.
* B1.4.6–8: conversions, operators that become calls, mixed observation of a region that has both
  Atomic and ordinary leaves.
* B1.5: resolution of implicit operands, guards and reborrows; callable and receiver before arguments;
  payload prepared before a closed suffix; internal order of B4 and C5.
* B1.6: evaluated module initializers, delivery of the entry result to the base, status of an
  application, external activities, callbacks and drains.
* B1.7: elaboration of the constructions of B2 to B7; verification of recursive bodies.

## Cases of Appendix C left for later chapters

* CF-T37: B5. CF-T45: B4. HC-05 and HC-08: B7. HC-14: B8. None is exercised here.
* CF-T46, lock contention and the events of attempts; HC-03 and S3-REF-02 (site B1.3), completion edge
  of each success, absence of a mutual order, consumed handle or library receiver: B7. Their kernel
  part is in the test modules.
* CF-T61, duties at the return of the entry: B5 and B7.
* B-07, verdict of acceptance: B2 and B3. The read before an infinite loop, and the genuine divergence and
  the defined trap before the join point, stay with the chapters of these constructions.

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

A finite sequence bounds no wait. The common witness of B8.4 controls non-vacuity and replaces no
quantification on the fragment.
-/
