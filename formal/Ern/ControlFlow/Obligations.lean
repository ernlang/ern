/-!
# Obligations of the control flow model (`formal/DESIGN.md`, "Control flow milestone", "Obligations")

Scope of this register: `control-flow-v0:specs/ERN_Control_Flow_Specification_v0.md`, whole. Parts I to VII (B1 to B7) and Part VIII (B8) have their obligations in Part IX, whose 393 rows are in the index at the end; Part X and Appendix C are in the module `Ledger` of the corpus.
It has one entry per duty `B1-R01` to `B1-R10` and `B2-R01` to `B2-R09` (Part IX), one per line of the table
of B3.12.1, one per duty `B4-O01` to `B4-O20` (B4.9) with the lines of B4.12 attached to them, one per row `A1` to `F2` of the
table of B5.11 with the rows of B5.12.3–4 attached to them, one per task `A1` to `F3` of B6.18 with the questions `B6-O01` to `B6-O28`,
the conclusions of B6.17.5 and the rows of B6.17.1–4 attached to them, one per task `F8.1` to `F11.5` of B7.47 with the rows of B7.41,
the conclusions of F11.3, B6.15.1–2 and the four sites of D.8.4 attached to them, then the other
open parts of B1 and B2, the parameters, the named premises, and the clauses without a representation. The thirteen targets, the conditions of completion and the rests by receiver come first.

Two judgments are kept apart below. The **computed verdict** (`judge`) is that of a plan without call: it reports a call as
outside its fragment (`Cause.calls`). The **modular judgment** (`Derives`, `SafeAccepted`) takes a plan that is given with its ends,
and judges its calls, recursion included, against public contracts, for each outcome of a call. B5 extends the second one only: a plan with a call
keeps the cause `Cause.calls`, and a plan whose ends are given the cause `Cause.prepared`. B6 extends the second one again: a call selects its function
by a name or by a value, and a literal can store the accesses that it takes. B7 takes the second one to several contexts: each function is judged
for every family of the created contexts (`Dom.cast`), and the public terms of the program (`Concert`: contracts of task, common invariant, what the
entry guarantees and tolerates) relate what a context does to what the others tolerate. `SafeConcurrent` is this acceptance.

**The other contexts.** The results named `concurrent_` have `SafeConcurrent` as their only premise on a program, and no premise on the behavior of another
context. They hold for each context, on every prefix and every interleaving, finite or infinite, on both machines; `concurrent_typed` is on `D(P)`. None
mentions an event graph. An entry that refers to one of them says so. The results named `accepted_` are for one context: their premise `Unlaunched` says that
the history creates none (`Program.Bars.unlaunched`).

Each entry is split by conclusion and by receiver. The status of a part concerns the representation of
its contract only, with the criteria of `formal/DESIGN.md`:

* **stated**: a Lean predicate or hypothesis expresses the part, the theorems that rely on it carry it
  as a hypothesis, and its documentation cites the clause and the identifier;
* **documented**: the object is represented, no predicate or hypothesis states the part as a contract;
* **out of scope**: the object needed to state the part is not represented; it is named.

"Results" are theorems on an identified abstract part, with their domain and premises. A result closes
no duty beyond its own statement: what an entry does not conclude stays open, with the receiver that its "Rest" names. The receivers in a heading are those of the
specification, kept as it gives them. No entry refers to a later part of this specification: a rest without another receiver is owed by this specification, and names the object that is missing.

**Two objects that several rests name.** *The elaboration* is the passage from a source to its resolved plan: names, types, implicit operands, guards and the catalogue of the captures. Only the constructions `Src` and `Stmt` have one here. Its receivers are Specifications 4, 7 and 12.
*The computation of the calls* is a verdict computed for a plan with calls, creations or interrupted protocols: the demands and the finite facts of a call, the placement of the ends around it and the substitution of its outcome in the flow. It has no representation here, the
acceptance of such a plan being a derivation. It is owed by this specification (B3, B4, B5), and no result below supposes it.

This module contains no declaration.

## The thirteen targets of `formal/DESIGN.md`

For each one: its theorems, its declared fragment, its premises, and the test modules that show the premises inhabited together. No target is claimed outside of its fragment.

1. **Sequential conservativity** (B8.5; S2 C24, C35). Theorems: `lone_kernel` (both directions, each outcome), `lone_succ`, `lone_state`, `other_requests`, `control_silent`; `shared_lone` for an O11 that succeeds, `shared_agrees` where the two agree. The compound actions: `frame_renames`, `call_exit_effect` (call);
   `launch_ferries`, `phases_pre` (creation); `literal_order`, `engaged_run` (literal); `closed_at_landing` (end of a scope). O17 to O19: `arenas_lawful`, in the test modules.
   Fragment: the requests that are O1 to O10 or O12 to O16, in any state where the initial context is the only live one, others having ended or not. Premises: `FramesC`, which each reached state has. No acceptance. Witnesses: `ended_lone`, `unclassed_separates`, `classed_agrees`.
2. **Preservation and next demand** (B8.4, point 1). Theorems: `Accepted.local`, `concurrent_safe`, `concurrent_typed`, `ended_run`, `Accepted.landed`. Fragment: every accepted program without extension head, each cut of each element of `D(P)`. Premise: `Accepted`. Witnesses: `crossed_whole` and the other `_whole`.
3. **Path judgment** (B3.6). Theorems: `judge_iff`, `judged_iff`, `judge_total`, `flows_iff`, `Query.must_holds`, `judged_run`, `verdict_accepted`, `verdict_run`, `verdict_typed`, `verdict_raw`; `derive_sound` for the derivations. Fragment: a plan without call, one context, joins, loops and checked annotations included. Premises: `Contracted`.
   Witnesses: `entire_accepted`, `branching_accepted`.
4. **Placement of ends** (B3.1.1, B3.5). Theorems: `designate_iff`, `designated_unique`, `designate_total`, `designated_skel`, `Decls.Ends.once`, `Queue.unique`, `designated_formed`, `designated_tidy`, `designated_peak`; on the executions, `inserted_end`, `prefix_names`. Fragment: that of target 3. Premises: none for the designation; `Contracted` on executions.
   Witnesses: those of target 3; the two corrections of B3.5.5: `occurrences_collide` with `both_orders_accepted`, `transfer_within`.
5. **Invocation entry** (B4.4, B4.5). Theorems: `site_order`, `ends_before_takes`, `site_run`, `site_given`, `site_enters`, `origin_hidden`, `entry_holds`, `entry_hides`, `suppresses`, `release_modes`. Fragment: direct and indirect calls at every depth, both machines. Premises: `Site.Formed`, `Admits`, `HoldersApart`, `Program.Grounded`.
   Witnesses: `siteCall_installs`; the two configurations: `original_refused`, `without_enters`, `corrected_steps`; the early ends: `early_return`.
6. **Result delivery** (B4.6, B4.7). Theorems: `delivers_once`, `delivered`, `body_closed`, `exit_legal`, `exit_reanchors` (delivery and exit); `needs_cover`, `acts_rights`, `Use.Agrees.right` (witnesses); `destined_run`, `foreign_spares`, `renders_run`, `return_delivered` (isolation); `modular_covered`, `accepted_exposed` (public effects);
   `eligibility_public` (OB-C07); beside other contexts, `concurrent_results`, `concurrent_returns`. Fragment: that of target 5. Premises: `SafeAccepted` or `SafeConcurrent`. Witnesses: `delivered_pair`, `file_accepted`, `five_eight`.
7. **Interruption and cleanup** (B5.5, B5.6, B5.9). Theorems: `protocol_withdrawn`, `withdrawal_legal`, `withdrawal_keeps`, `run_actions`, `action_complete`, `skipped_body`, `closing_fixed`, `return_closed`, `stop_adds_nothing`, `exhaustion_keeps`, `concurrent_withdrawal`. Fragment: calls, literals, matches, creations and actions. Premises: the
   formation, `Program.Grounded`, `InitContract`, `ReservationsEnd`. Witnesses: `recovers_failure`, `recovers_success`, `reservations_end`, `cancelled_accepted`.
8. **Callable values** (B6.3–B6.15). Theorems, apart: construction `engaged_run`, `literal_constructed`; interruption `literal_withdrawn`; movement `Movement.legal`, `route_moved`; repetition `CanInvoke.enters`, `accepted_restores`; consumption `consumed`, `terminated`; escape `accepted_retains_nothing`; substitution `alike_iff`, `selected_conforms`;
   transmission `spawned_view`, `spawned_exercises`. Fragment: programs with calls by a name or by a value. Premises: `SafeAccepted`, and for a construction `Literal.Room`. Witnesses: `table_accepted`, `counter_accepted`, `building_prepared`, `shared_environment`.
9. **By-value launch** (B7.3–B7.8, B8.3). Theorems: `phases_pre`, `firstFailure_spec`, `launch_ferries`, `boarding_legal`, `suite_legal`, `launch_once` (one public success), `launch_withdrawn` (before the commitment), `raising_kept`, `raising_public`, `raising_publishes` (a prefix that is cut after it). Fragment: the sites `Launch`; for `boarding_legal` and
   `suite_legal`, values in the frame that creates. Premises: `Launch.Formed`, `Attained`, `Forbears`; in an accepted program, none (`concurrent_safe`). Witnesses: `launch_accepted`, `batch_accepted`, `cut_construction`.
10. **Ancestry and movement** (B7.30–B7.33). F9.a: the counterexamples `movedOwner`, `movedByCall`, `posted`, `retained`, `carried`, `storedC5`, in the test modules. F9.b: `succ_restack`, `later_never_above`. F9.c: `disciplined_headLink`, `concurrent_headLink`, premise of no acceptance. F9.d: `batch_accepted`, `detached_accepted`.
    The two filters: `Unlent` at an O4, `Lending` at a C5. Fragment: each reachable prefix for F9.b; accepted programs for F9.c.
11. **Events** (B7.23–B7.29, B8.3). Theorems: `covered`, `proceeds_unfolding`, `attended_unfolding`, `projected`, `raising_publishes`, `loss_shown`, `loss_strict`, `founds_unit`, `unit_source`, `meets`, `translated`, `safe_events`, `race_free`. Fragment: every recorded pre-execution for the coverage, attempts and interrupted phases included; `Fragment` for the order. Premises: `Accepted`, `Fragment`, `Aim.Established`.
    Witnesses: `launch_whole`, `cut_unfolding`; the initial sources, `reads_initial`, `initial_read`; a loss in the step of its access, `lost_at_once`; the values that a transfer conveys, `carried_atomic`, `carried_synchronized`.
12. **Waiting and cancellation** (B7.14–B7.18). Theorems: `waits_still`, `waits_kept`, `attempt_keeps`, `launch_withdrawn`, `concurrent_forbears`, `signal_effect`, `observed_any`, `poll_path`, `concurrent_withdrawal`, `concurrent_resumes`, `concurrent_ends_nothing_due`. Fragment: accepted programs. Witnesses: `cancelled_accepted` with its executions, `cancelled_misses`,
    `batch_stops`.
13. **Conditional composition** (B8.4). Theorem: `composes`: for an accepted program of the fragment, `LocalObligations` and no rejection at each cut of `D(P)`, the prefixes without a graph included, and `EventSafe` on the whole of `Exec_type(P)`. `EventSafe` states C51.1 and C51.2(a) to (f) on the events of the producing history, several for one step where the step has several (B8.4; S2 C26).
    No premise is `Single`, `Exec_val(P)` or a safety. Premises: `Accepted`, `Fragment`, `Aim.Established`. Then `composes_contents`, `composes_values`. **The projection to one event for each step** is a separate result with its own domain (B8.4): `composes_projected` gives the inherited `SafeConcurrentTrace` on `Fragment` and `Single`, for a history that ends, and `SafePrefix`, its conditions with the complete graph, for each finite part of the others.
    Outside of `Single` this projection does not hold, and no choice of one event helps: `units_confused`, with its instance `paired_confused`. This is a limit of the projection, not of the composition. Witnesses: `crossed_whole` with `crossed_first`, `crossed_between`, `crossed_last`; negative control: `published_first`. Outside of `Single`: `paired_composed`, with `paired_reads_both`. The six steps and the premises: `B1-R09`.

The compatibility boundary (B8.6) has no target: `asleep_keeps`, `asleep_pin`, `resumed_elsewhere`.

## The five conditions of completion

1. *Each target is proven on its declared fragment, with its premises inhabited*: met for the thirteen targets. For the target 13 the event conclusion is C51 on the events of the producing history (`EventSafe`), on `Fragment`; the inherited predicate on the projection has the domain `Single` in addition.
2. *Each row of Part IX is recorded*: met, by the index at the end; a row whose object is missing is recorded as such.
3. *The three duties of Part X are carried out*: met, with the limits that `Ledger` writes beside each case.
4. *The cases of Appendix C and the pairs of C.1 are replayed*: met, with the same limits; CF-T28 to CF-T30 are at the level of compatibility, and what a realization owes is not exercised.
5. *Each limit is listed*: the list below, and the "Rest" of each entry.

## What stays open, by receiver

* **This specification.** The computation of the calls. The programs outside of `Fragment`, which no rule refuses: in a created context, a creation, an O15, an O8, the registration of a lock and the read of a pointer field; after the first creation, an O8 and the registration of a lock; a transfer of an `Atomic` or `Synchronized` leaf, or such a leaf in a fresh place. Families of contexts without a static bound: no accepted program here has one (EX-14). The acceptance of a program with an extension head (`Ext`), with the contracts of Specifications 8 and 10. A general frame property of the calls.
  Two operations that one global stop interrupts at once. OB-C09 for the by-value protocol of B7.3–8: the clauses are proved for one construction and one publication (`F8.7`), and the duty of Specification 2 stays open; another passing convention, or an interruptible wait, is owed by the specification or the realization that introduces it.
* **Specification 4**, with 5 to 7, 9 and 10 where an entry says so. The opaque type of the identities of C4, C5 and O15 (`B1-R09`). The types, the content of `EndAdmissible` and of `Discharges`, the eligibility (OB-C07), the elaboration. EX-03, EX-04, EX-22.
* **Specifications 4 and 10.** The libraries: `issue`, with its obligations under `PC` and `ObservedEffectsCovered`; the proof that a named protocol keeps its contract; EX-16 and EX-23; a protocol of a `Synchronized` leaf without exclusion; the enforcement of the interface of a mutex (OB-C08).
* **Specification 6.** The inclusion of interfaces; the suspended computations (B8.6).
* **Specifications 9 and 11.** The hosting contract, the initialization of a module, and the mechanism that produces the initial contents.
* **Specification 13 and the realization.** The refinement of a placement, of an evaluation order and of a plan.
* **The realization, with Specifications 8, 10, 11 and 13.** `Realize`, the prefixes before a danger included; the physical capacity, the guard and the diagnostic; OB-C05, OB-C12, OB-C19, OB-C20, OB-C22, OB-C27 and the physical part of OB-C28. C52 (S2) is used for the leaves that its premises have, and for no other one.

EX-03, EX-04, EX-14, EX-16, EX-22 and EX-23 stay open, and nothing here decides one of them. OB-C09, OB-C14, OB-C19, OB-C20 and OB-C24 are five duties: of OB-C24, the part of this specification is `safe_events`, on `Fragment`, with `projects` on `Single` for the inherited predicate; under OB-C20, the part of `CorrQ1` that is stated is `covered`.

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
`closed_at_landing`, `frame_coherent`, `run_stack`. See `B2-R01`; with several contexts, `Accepted.landed`.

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
  establishes it from the types of the corresponding leaves (`ready_transfer`). The transfer phases of C5: `launch_ferries`, and `Launch.Ruled` for the condition at the request.
* Distinction of consumption, invalidation and validity end. **Stated**: `EndsValidityV`, `InvalidatesV` and
  `FixesV`, read on the actual step. For the phases of C5, `launch_ferries` gives the contents, the holders, the owners and the dependences of each part.
* Ordinary `NoUncoveredAt`. **Stated**: a premise of the rule of the operations in `Derives` and a field of
  `SafeRel`, on the points of a fact. It removes no transition. For O3, O4 and O8 of an accepted plan it is a result, on
  every prefix (`attains_covered`, `prefix_covered`). For a creation, `boarding_legal` gives the coverage that each phase needs.

Target: preservation, on every program, plan, observation and prefix of the represented operations.
Premises: `KInvCA`, `HeldAtLeaf`, `DDSound`, `Ext.KeepsContent`. Excluded: `issue` but for the instance of the test modules, effects without a
classified write, Atomic and Synchronized contents. `prefix_covered` has the premises of the line L5 of B3.12.1 instead. Results:
`prefix_covered`, `storedInv_preserved`, `succ_transfer`,
`succ_install`, `succ_release`, `succ_quiet`, `covered_effect`, `readV_binds`, `endV_contents`,
`contentInv_step`, `contentInv_run`; for C5, `storedInv_transfers`, `launch_ferries` and `launch_duty` (F8.7). Remaining: the contents of the Atomic leaves, which
belong to the graph of an execution (F10.3). Composed: `Accepted.local` keeps `ContentInv` at each cut of `D(P)`, and `adequate` relates the ordinary contents to the graph on `Exec_type(P)`. Rest: the types, in Specification 4.

## `B1-R03` (receiver B3, then B7 and B8): end of validity and eligibility

* Effects of initialization and of the validity end on the state and the contents (B1.4.5).
  **Documented**: `effS`, `effV`, `ContentLeaf`; no predicate states them as a contract on histories.
* The state lemma `ValidityOnce.ends`, from formation, freshness and preconditions. **Stated**: `ValidityOnce`,
  on the records of a history (`Rec`), concluded by `run_validityOnce`. After an effective end, no later record
  fixes, reads or invalidates the storage.
* Eligibility after `Init`, `Moved`, `Uninit` and transfer. **Documented**: `succ_eligible` and `succ_loses` give
  the effect of a step, and `run_occurrences` the content occurrence of a leaf along a history (`occAt`). The
  history of eligible sources of B8.3. **Stated**: `Eligible`, `Justified`, on the events of the producing history (P35, `VSource`), and `LastFixed` for the ordinary contents.
  `Init` is not read as eligibility.
* No normative birth restriction. No such restriction is stated by the model.
* Local identity and dependency invariants for `IdsBound`. **Stated**: `IdsBound`, concluded by `run_idsBound`. On an accepted plan,
  `Corresponds` relates the live roles of the plan to the identities of a prefix (`prefix_names`), and each inserted end ends what it
  designates (`inserted_end`).

Target: every history from an initial configuration, on both machines, without termination nor completion of a
request. Premises: `InitContract`, `Ext.Lawful`, `Ext.KeepsIds`, `DDSound`. The records are read on the enriched
history, local steps included, and the own accesses of a compound form are not in `Touches`. Results:
`succ_usable`, `endV_keeps`, `dead_stays`, `ends_once`, `run_validityOnce`, `run_idsBound`, `run_occurrences`, and on the premises of
the line L5 of B3.12.1 `prefix_names` and `inserted_end`. C5, C7 and the lock operations are among the represented operations of `run_validityOnce` and `run_idsBound`;
`finish_effect` and `within_life` say what a C7 ends and when. `EndedCoherent`: `ended_run`, on every execution, and a field of `LocalObligations`; see `B1-R07`. The global traces: `Enacted.lives`, in `safe_events`, for each execution of an accepted program of the fragment.

## `B1-R04` (receivers B4 and B6; Specification 4 for the interface of types)

* Modular calls, destinations, transfer, yield, reborrow and effects; the order §45/O4 before O7. **Stated** for direct calls:
  `Site` and `SiteOrder` for the preparation, `Pact` for the public contract, `Verified` and `SafeAccepted` for the judgment. The invocation runs on
  the machine (`Demand.enter`, `Demand.exit`, `Kont.frame`): it is not a head of `Ext`. See the duties `B4-O01` to `B4-O20`.
* The dependencies of a result. **Stated**: `Actual`, `Outlives`, `Covers`, `Pact.bound`. A contract without a bound permits none. No bound is inferred.
* Captures, indirect calls. **Stated**: `captures`, `resolve`, `Literal` with the fields `Feeding.lend`, `Callee.held`, `Callable`, `Environment`. See `B2-R06` and the tasks of B6.18.
* The transmission to another context. **Stated**: `Launch` for the site, `Task` for the public contract of the created context, `Crew.Lending` for the conditions R1-M and R1-A. See the tasks `F8.1` to `F8.8`.
* The eligibility of a declared interface, with `OB-C07` of the concurrency model. **Stated**: `Eligibility`, `Eligibility.Checked` on the signature
  alone. Result: `eligibility_public`; for a callable with an environment, `Callable.eligible` is declared and is not computed from its captures. The rule of the types is a parameter. Owed by Specification 4.
* Interface of types and effects. **Out of scope**: no source type is represented; `Contracts.LTy` is the type of a control-local value.

Target: programs with direct and indirect calls and creations, recursion included, without extension head.
Results: those of `B4-O13`, `B4-O19`, the tasks `B1` to `E5` of B6.18 and the tasks of B7.47. The outcomes of a call are those of `B1-R05`. Remaining: the types, in Specification 4.

## `B1-R05` (receiver B5): outcomes, deferred actions, failures

* Reasons of exit. **Stated** for the return of a function with a channel: `Channel`, `Alternative`, `Returning`, `Rends`, `Func.Channeled`. The reason is that of
  the alternative that the prepared result holds. Results: `return_selected`, `renders_run`, `Chosen.error_iff`, `delivered_reason`, `closing_fixed`. The outcome
  of a call is `Reply`: `returned` without a channel, `success` or `failure` with one; the stops are apart (`Halt`: `trap`, `exhausted`).
* Deferred actions, legal cleanup under `B1-D01`. **Stated**: `ClosingCursor`. Results: `return_closed`, `call_closed`, `action_complete`, `skipped_body`. A failure
  that an action treats changes neither the reason nor the prepared result; a propagation that would leave it is an error of formation (`try_in_action`).
* Realization failures, with their attempts and effects (B1.3). **Stated** for the exhaustion of the stack, a global stop at a legal O6: `exhaustion_keeps`,
  `exhaustion_legal`, `exhaustion_twin`, `stop_adds_nothing`. The recoverable failure of a preparation is the error of a call that the plan of the site
  makes and handles (`Site.admission`); no primitive operation of the user code has a recoverable failure, and `Ext.FailTo` has no instance. The O14 of an
  automatic unit has the class `fail`, no continuation (`fail_no_step`, B2.1.4) and no exhaustion (`creation_never_exhausts`). An interrupted construction of a creation stops the
  program (`Raising`, `cut_construction` in the test modules); a refusal before the boundary is the declared shortage of the site.
* The same in each context: `concurrent_resumes`, `concurrent_exhausted`, and `concurrent_stop` for a `trap`, which stops every context and which each invocation and each creator that answers for it has permitted.

Target: direct calls, at every depth, both machines, every prefix; a discriminant on an ordinary leaf. **Restriction kept**: a discriminant on an Atomic or Synchronized leaf has no representation. Rest: the physical
guard and the diagnostic of an exhaustion (realization). The captures of an action: the task `D5` of B6.18. See the rows `A1` to `F2` of B5.11.

## `B1-R06` (receiver B7): interference on contents and registers

* The contents subject to interference, with the registries. **Stated**: `Concert.gives` and `Task.gives` for what a context does at each step, `Concert.takes` and `Task.takes` for what it
  tolerates, on the whole shared state, `V` and the registries included. The rely of a judgment is computed from them (`Concert.rely`): nothing else is supposed of the others.
* That the others respect it. **Stated** as a check of the acceptance (`SafeConcurrent.accords`), and concluded by `concurrent_tolerated`. `Respects`, the premise of the results on one judgment, is discharged by
  the joint induction (`concerted_step`, `concerted_run`).
* What no other context changes, whatever the terms are. Results: `foreign_leaf`, `foreign_anchors`, `foreign_auth`, `foreign_stack`, `foreign_depends`, `foreign_rank`, `protected_parts`. They rest on the
  exclusion of the capabilities of two contexts, and on no discipline.
* Availability, validity and exact value kept apart. **Stated**: `Available` for the first, `ValidityOnce` for the second, the common invariant for the third. An atomic observation gives no fact of the state
  (`observed_any`); at most one context has a capability on a `Confined` leaf (`concurrent_confined`).
* The guarantees by family of `issue`. **Out of scope**: `issue` has no request here.

Target: accepted programs, finitely many contexts at each prefix, both machines. Results: those above. In the test modules, `false_invariant` and `narrow_tolerance` refuse terms that do not agree, whatever the derivations.
Composed: `composes`. Rest: the guarantees of `issue`, which has no request; the library that would give one, Specification 10.

## `B1-R07` (receiver B7): lifecycle, transfer and publication

* The observation C8 and the end C7. **Stated**: the requests `Demand.join` and `Demand.finish`, the second one emitted by the control of a created context alone (B7.11), once its nested calls have returned.
  Results: `finish_effect`, `life_by_finish`, `concurrent_finish`, `concurrent_ended`, `terminal_iff_done`, `joined_created`, `launched_count`.
* The protocol of creation, by value included. **Stated**: `Launch`, `LaunchOrder`, and the request `Demand.launch`, which is C4 without value and C5 with some. Results: `launch_order`, `launch_once`, `boarding_legal`,
  `suite_legal`, `phases_pre`. `StoredInv` under it: `storedInv_transfers`.
* The phases, below the grain of the requests. **Stated**: `Raising`, a private construction from which the public state is unchanged until the publication. Results: `raising_kept`, `raising_public`, `raising_publishes`.
* Restitution. **Stated**: `OutstandingUse`, `Loaned`. Results: `loan_start`, `loan_step`, `loan_returned`, `effective_iff`. Neither the completion nor the parenthood gives a right back.
* Cancellation. **Stated** as an ordinary store on an `Atomic` leaf and an ordinary observation; no request of its own. Results: `signal_effect`, `observed_any`, `poll_path`.
* `EndedCoherent` (B1.6; Appendix A, P36) and the closure of the lifecycle. **Stated** as P36 formulates it: `EndedCoherent`: each live context has its control and a frame; a context whose life is over has neither control, nor request, nor frame, and one that has existed keeps its identity with the record of its completion; the initial context lives, with the base at the bottom of its stack. Concluded by `ended_run`, on each configuration that an execution of a program with `InitContract` reaches, on both machines, accepted or not:
  it is no check of the acceptance. `Accepted.local` has it at each cut. Nothing stays due for the closed fragment; the extension heads and a hosted entry are outside (Specifications 8, 9 and 11).
  `terminal_still` and `waiting_not_terminal` say what a terminal configuration is. `NormalTerminal` is defined without it. What is known at the end of a context is in `concurrent_finish` and `concurrent_ends_nothing_due`.

Targets: the classes of C8 and the laws at the kernel, on every inherited state; the boot control and the normal end, on every reachable prefix; the creations, the ends and the observations, on every prefix of an accepted program.
Results at the kernel: `join_class`, `joinIface_laws`, `join_repeat`, `if03_kernel`, `if04_kernel`, `run_bootInv`, `user_not_in_base`, `base_never_exits`, `bootCompleted_iff`, `normalTerminal_iff`. The closure of the lifecycle
on a program: `Accepted.next`, `Accepted.landed`. Rest: `OB-C09`, see `F8.7`, and its physical part, the realization; `OB-C14`, the preservation of the four phases, is another duty, internal to the concurrency model.

## `B1-R08` (receiver B7): producers, sources and order

* The events of the represented operations, phase by phase. **Stated**: `Realization.beat`, `Unfolding`, `Realization.chronicle`. They are determined by the operation, its states and a realization; no graph is read.
  Results: `proceeds_unfolding`, `attended_unfolding`, `classed`, `fix_event`.
* The producers of O8, of the constructions and of the transfers. **Stated**: their accesses are events of the chronicle, and the inherited classification gives them none (`projected`): they are in the graph only. An O4 and a C5 relate each value to its source (B8.3): `Demand.conveyed` is the content of `V`, or the value that the transfer observes on a leaf of the class `Atomic` or `Synchronized` (`Demand.relayed`, `Relays`), and its read and its write have this value. The machine constrains no such value, the typed one included: the control does not receive it, `rf` justifies it on an atomic unit, and an eligible source on a `Synchronized` leaf. This makes `Exec_type(P)` larger, and no result here supposes the contrary.
  In the test modules: `carried_atomic`, `carried_synchronized`, and the refusals `moved_atomic`, `moved_synchronized`, `unobserved_move`.
* The loss of a capability. **Stated**: `Trait.loss`, one event for each step that loses one, after each access of the step that it has to follow; the unlock of a mutex loses its grant before the publication of the controller (S2 C48). Results: `loss_shown`, `loss_once`, `loss_position`, `loss_strict`, and `HandsOver` in `safe_events`: the loss of the very capability that conflicts, strictly after the access for `po`, and before the other access for `hb` (S2 C45, C46). In the test modules: `lost_at_once`, with `unmarked_fails`.
* The initial contents (B1.6). **Stated**: `Program.initObs`, `Program.founds`, `Happening.initial`, `Opening`. Results: `founds_unit` (the initial write of a unit is the first one in `mo`), `unit_source`, `failed_reads`, `update_source`, `opening_eligible` (the start is a source of a `Synchronized` leaf until something acts on it), `Records.founded`. A content without byte has no event, and its declaration is its source (`Original`).
* The conditions on the order. **Stated**: `HandoffOrdered`, `SyncOrdered`, `LifetimeOrdered` are the inherited ones. Results: `handoff_ordered`, `confined_ordered`, `synchronized_ordered`, `lifetime_ordered`, `effect_handoff`. **Each one reduces its condition to one edge for each pair of distinct contexts**: this edge is what a protocol gives, by `transmitted`, `restituted`,
  `locked` and `Observed.hb`. **From the acceptance of a program to these conditions**: `safe_events`, for each graph and each source of `Exec_type(P)`, on the fragment.
* `EffectHandoff` (P36). For the effects that fix or empty a content and the accesses of any context to the same leaf, `hb` has the order of their positions in the history, in both directions: `ContentCoherent.ordained`, with `Resets` for the effects, those of an O4, a C5 and an O12 that have no classified write included. `ContentCoherent.handoff` is the part that a read needs, with its last source (`EffectHandoff`). The loss, within a step too: `EventSafe.handoff` and `EventSafe.confinedHandoff`. The construction and its publication: `transmitted`, `EventSafe.spawned`.
  Domain: `Exec_type(P)` for an accepted program of the fragment (`agrees`, `composes_contents`). Rest: `issue`, Specifications 4 and 10.
* `PC` (P36). No predicate has this name; its clauses are covered by the results that follow. The obligations of a named protocol are the conditions `ProtocolOK` that `Contract` puts on a request, for the `Synchronized` leaves that it accesses. Beside them: `ExclusiveOK` and `HeldCompat`, for an ordinary access (S2 C42; B1.4.2–8), and `Encap` with the inherited relations, for a lock. Each one is discharged at its site: `concurrent_safe` and `Accepted.local`, for every accepted program without extension head.
  **The generation covers the accesses**: `protocol_due`, for each success of the machine; `Unfolding.protocol_covered`, for each history; `Enacted.protocol_covered`, for each element of `Exec_type(P)` of an accepted program of the fragment. Each event that accesses a `Synchronized` leaf has the obligation on this leaf, at its site: those of an O4, of an O8, of the sources of a C5 and of an operation that is stopped in its phases included, which the inherited classification leaves out. A leaf that a creation makes has none: it is private until the publication (`raising_public`, `transmitted`). An O12 makes no access: it asks for an exercisable `Modify` on what it ends (`EndUsePre`).
  The position of the losses and the orders under C44 to C46: `HandsOver`, `loss_strict`, in `safe_events`; the order under C51.2(d): `EventSafe.synchronized`, from `Excludes`. Domain of these two: the fragment. No check supposes `SyncOrdered` or a safety. Rest: that a named protocol keeps its contract, and `Excludes` for it, is a premise that its owner discharges (`Aim.Established`; Specifications 4 and 10); a protocol without exclusion; `issue`.
* The fixing history of a Synchronized content, and eligibility after a return to `Init`. **Stated**: `Eligible`: a write that is the last one for `hb` among those that act on the leaf, after its birth. The machine itself constrains an observation of a Synchronized leaf
  by the domain and by the named protocol only (`Contracts.Protocol`); `Justified` is a condition of `Exec_val(P)`, and no premise of a safety.
* No `rf` on a non-Atomic content. **Documented**: inherited (`Events.Graph.RfWF`, S2 C34); nothing is added to it. The source of an ordinary content is `LastFixed`, and it is no `rf`. `VSource`, the source of a Synchronized observation (Appendix A, P35, P36): `Eligible`, or `Original` for the declared content of a leaf without byte.
* Creation `NoUncoveredAt`: `boarding_legal`.
* `ObservedEffectsCovered` (P36). No predicate has this name; its clauses are covered by the results that follow. For the ordinary contents: `ContentCoherent.covered`, each change of a content has its event, in the step that makes it, on the same leaf, and a written content has a write of this value (`effect_event`; `fix_event` for each step of the machine); `ContentCoherent.sourced`, each read has its source, or the start; `ContentCoherent.ends`, the loss of a usable content at an end. For the `Atomic` leaves: `covered`, with `unit_source` (S2 C34.1). For the `Synchronized` ones: `Eligible`, whose clause on what acts on the leaf (`Unsettles`) counts a write, an end, and each event of an O4, of a C5 or of an O12 from the point where the leaf is emptied on: several events, and one loss of content, whose position is the first of them. The loss of a right, the publication and the first event of a created context empty nothing more; the loss of a right has its own event and its own results (`Trait.loss`, `HandsOver`).
  **The positions**, for each history of the machine (`Unfolding`), without acceptance: up to the read of a leaf, nothing of the same step takes its content, neither a birth nor the copy of another leaf (`Unfolding.read_unobstructed`; for the clauses `last` of `Eligible` and `Original`: `Unfolding.read_within`, `Unfolding.eligible_outside`, `Unfolding.original_outside`). An O4 and a C5 have emptied the leaf at the write that follows its read at once, before the loss and the publication; an O12, that reads nothing, from its first event on, which can be the only one (`Unfolding.emptied_from`, `Unfolding.ended_alone`); in each case, at the latest at the last event of the producer (`Unfolding.emptied_last`). After such a position for `hb`, an earlier source is none any more (`Unsettles.excludes`, `Unfolding.emptied_source`). In an operation that is stopped in its phases, the writes and the ends of the prefix count, and nothing else (`unsettles_begun`).
  In the test modules: `moved_pair`, `moved_places`, `sent_pair`, `rewritten_pair`, and the refusal `unwritten_pair`. Not in these results: that a source exists, which `Justified` asks for (`Exec_val(P)`); the edges of `hb` between two contexts, which the protocols give (`EventSafe`); the validity of the values, `valued`. The moves of these leaves are outside of the fragment. The initial origins are apart: `Opening`, `Original`, and the case `initial` of `Sourced`. The accesses and their events: `covered`, for every recorded pre-execution.
  Domain of the results on the ordinary contents: `Exec_type(P)` for an accepted program of the fragment. Rest: `issue`, Specifications 4 and 10; that a physical write is made or left out, the realization.
* `issue`. **Out of scope**: no represented request.

Target: every history of the machine, finite or infinite, for any realization; the correspondence, for the finite prefixes. Results: those above. In the test modules, the executions that are `Realized` satisfy the conditions in the graph
where each read takes the last store. For a `Synchronized` leaf, where no right orders the accesses: `sections_ordered` and
`sections_apart`, with a named protocol. For every graph and every choice of `rf` and `mo`: `safe_events`, where a protocol of a Synchronized leaf excludes two accesses at once (`Excludes`). Rest: a protocol without exclusion and `issue`, Specifications 4 and 10. See `F10.1` to `F10.5`.

## `B1-R09` (receiver B8): composition

The six steps of B8.4 are statements of their own (`Aim`), fixed with their premises before their proofs. Their premises are the acceptance (`Accepted`), the fragment (`Fragment`) and the contracts of others (`Aim.Established`). None is a legality of a reached request, an absence of
rejection, a safety of events, an independence of two steps, or the justification of a value, for the program or for a part of it.

* The domain and the terms (B1.8; B8.3). **Stated**: `side`, `ExecType (side P ρ)`, `ExecVal (side P ρ)`, `Mirrors`, for any `rf` and `mo`. No condition of S2 C51 and no acceptance is in them.
* `InitOK`: initial state and sources. Result: `Accepted.init`. The initial content of an ordinary leaf is a source of `ContentCoherent`. The observed content of an `Atomic` or `Synchronized` leaf is declared (`Program.initObs`, checked by `InitContract`): each such leaf that starts initialized has one, valid for its type. Its write is an event of the start, before every other event for `hb` (`EventSafe.opened`), and the first modification of its unit (`EventSafe.founded`); so an observation before any other write has its source, and the execution is in `Exec_type(P)` (`reads_initial`). An execution whose record leaves this event out is not one of the program (`Records.unfounded`; `omitted_refused`, `reads_unfounded`).
  In the test modules, the declaration that is missing, added or invalid is refused: `missing_refused`, `added_refused`, `invalid_refused`, beside `declared_accepted`. Rest: the initialization of a module and the mechanism that produces these contents, Specifications 9 and 11.
* `ElabOK`. **Stated** for each plan that an acceptance judges: `Elaborated`, concluded by `Accepted.elaborated`; for the constructions `Src` and `Stmt`, `Src.elab` and `Stmt.elab`. The elaboration of a whole source: Specifications 4 and 12.
* `LocalPres` on `D(P)`. **Stated**: `LocalObligations`. Result: `Accepted.local`: at each cut of each element of `D(P)`, finite or infinite, ended, waiting, stopped or cut, with or without a graph, the obligations hold and no pending request is a rejection. It uses the acceptance alone.
  For one context, `accepted_typed`; for a plan without call, `verdict_accepted` and `verdict_typed`. `Judge` is a part of `Derives` (`JudgeFor.derives`), and has no rule for the scopes, the regions, the introduction of a name, the registration of an action, nor the other requests. `Derives` has a
  rule for each represented form (`SafeAccepted.of_judge`, `safeAccepted_iff`).
* `ContentPres`: the fields `content` and `kernel` of `LocalObligations`; see `B1-R02`.
* `H3-Cover`: `typed_covered`, for the whole of `Exec_type(P)`, by `stepped`, which holds from any configuration. The inclusion of `Exec_val(P)`: `valued`, a statement of its own that no other step uses.
* `GraphCover`: `covered`, for the raw machine, without any value.
* `EventSafe`: `safe_events`, on the whole of `Exec_type(P)`, for the producing history and for each source, by the lemmas under `meets` and `translated` (`Records.meeting`, `Enacted.conveyed`) and the links of the history. No execution is removed by a property to prove, and `VCoherent` is not used. A step with several events keeps them all, with the unit of each access (`EventSafe.units`); `paired_composed` is an accepted program outside of `Single`, whose last read has two units, each with its own source (`paired_reads_both`). The inherited `SafeConcurrentTrace`: `projects`, on the domain `Single`, where each step has one representative.
* `VCoherent`: `adequate`, for the ordinary contents, with `ContentCoherent`. It rests on the same links as `safe_events` (`Enacted.conveyed`, `Enacted.lives`), and not on its conclusion.
* The composition: `composes`; with the projection, `composes_projected`; with the contents, `composes_contents` and `composes_values`.
* Generic `NoUncoveredAt`, `IdsBound`: see `B1-R02` and `B1-R03`; `Accepted.local` has the second one.
* The renaming duties of P26. **Stated**: `Alpha` for the names, the registration sites and the scopes of a source (`designate_ren`, `judge_ren`); `Renamed` for the identities of two executions, with `Renamed.step`, `Renamed.stops` and `Renamed.run`, from the configurations where a second context has existed. The part of A117 that is used: `displaces`,
  the omission of the steps on which nothing kept depends.
* The identities that a creation or a dynamic pin gives to the program are opaque within their sort (B1.1.4–6): it can keep one, pass it, compare it with one of its sort, and read no number, no order. The type that enforces it is owed by Specification 4. The machine still gives them as data, so a term can test their number: `numbers_unordered` and `created_unordered`, in the test modules, do it, and the safe language does not expose what they read. This is why `Fragment` keeps its condition `discreet`.
* **Out of scope**: a refinement relation between two plans, so no transformation of the evaluation order is justified here: Specification 13 and the realization.
* Inhabitation on one common witness. In the test modules, `crossed_whole`: one accepted program with a creation by value, a second task and a reduction. Its variants: the independent write before the creation, between the creation and the read, and after the read (`crossed_first`, `crossed_between`, `crossed_last`). Its
  negative control: `published_first`, where the construction comes after the publication. The same conclusions for the other accepted programs, `doubled_whole` and `kept_whole` among them, and outside of `Single` for `paired_composed`.

Targets: the local conclusion on any accepted program; the others on the fragment, for any realization, scheduler and observation. Results: those above, with
`judge_sound`, `judge_no_reject`, `judge_wait`, `judge_run`, `judge_diverges`, `not_derivable`,
`derive_sound`, `derive_no_reject`, `derive_wait`, `derive_run`, `derive_diverges`, `not_derives`, `derive_complete`,
`init_contentInv`, `execType_exec₀`, `execVal_exec₀`, `exec₀_preExec₀`, `verdict_raw`, `modular_run`, `accepted_run`, `substitution`.
Rest, each outside of the fragment and none a refusal of a program: a creation, an O15, an O8, the registration of a lock and the read of a pointer field in a created context; an O8 and a registration of a lock after the first creation; a transfer of an `Atomic` or `Synchronized` leaf; the forms of `Ext`. Outside of the contracts of others: a protocol of a `Synchronized` leaf without exclusion. Outside of the projection only: a place with several `Atomic` leaves. No completeness,
no progress, no freedom of deadlock and no statement on a target follows.

## `B1-R10` (receivers B8, and the realization in Specifications 4, 8, 10, 11 and 13 by contract)

* Correspondence of the producing history with an event graph (B1.8, B8.3). Two parts are kept apart.
  **The inherited one**, at the grain of one event per step: `corresponds` and `depicted` conclude K1 to K4 of the inherited `Corresponds`, in both directions, for the projection of a finite history and for any `rf` and `mo`; `publics_grow` relates the
  projections of the prefixes. **The one at the grain of the phases**: `Unfolding` and `Realization.chronicle` give the events of a finite or infinite history, and `projected` says exactly which access events no step of the projection has. For
  them Q1 does not hold of the inherited classification. The coverage at this grain, in both directions, for each recorded pre-execution: `covered`. That the graph of a target satisfies it is **not concluded**: it is owed by the realization. A result on the projection is one on the projection (`projects`).
* `EventSide.Corresponds` stays a parameter of the domains `Exec_type`, `Exec_val` and `Exec₀`, whose definitions are unchanged. `side P ρ` instantiates it for a program and a realization, by `Mirrors`.
* Justification of contents, initial values and observations. **Stated**:
  `Justified`, the instance of `EventSide.ContentJustified` in `side`. For the ordinary contents, `content_source`, `read_content` and `adequate`. The initial values: the events of the start (`Happening.initial`), whose bytes a realization gives (`Material`); see `InitOK` in `B1-R09`.
* Event graphs, their consistency and their finite causal past. **Documented**: the inherited objects
  `Events.Graph`, `EventConsistent`, `FiniteCausalPast` are used unchanged. Results: `last_consistent`, `atomless_consistent`: a consistent graph exists. For all the graphs of an accepted program of the fragment: `safe_events`, `race_free`.
* `ValidityCorr` (P36). No predicate has this name; its clauses are covered by the results that follow. The events and their producers, in both directions: `Unfolding.validity_producer` (each birth and each end is one of a leaf that the operation of its entry makes or ends, an operation that is stopped in its phases included) and `Unfolding.validity_events` (each leaf that a finished operation makes or ends has its event in this entry); at the grain of a step, `trait_validity` and `validity_shown`. An operation that is stopped in its phases has the events of those that it has done, the first ones of its list (`Realization.events`).
  The accesses: `within_life`, each one is after the birth of its leaf and before its end, in the order of the history, for every recorded pre-execution. The initial storage is there from the start: it has an end when a step ends it, and no event of birth, and `Timeline.opened` with `within_life` puts its accesses in its life. An identity is not used again (`Unfolding.gone`, `never_again`); `Moved` and `Uninit` are no end.
  The uniqueness is apart, `ValidityOnce` (`run_validityOnce`, `ContentCoherent.ends`), and so is the order for `hb`, `LifetimeOrdered` (`EventSafe.born`, `EventSafe.ended`), on the fragment. Rest: the correspondence with the bytes and their reuse, the realization.
* `CtlAtomic`, Q1 to Q3: `projected`, `depicts_typed` outside O4, O8 and C5, and
  `no_reuse` where the bytes of distinct leaves do not meet. Q4: `depicts_present`.
* `Realize`, the prefixes before a danger included. **Out of scope**: the concrete behavior of a program,
  its physical accesses and the danger itself are missing. What a realization owes is an interface on `Exec_val(P)` and on the prefixes before a danger; it is stated in words only, in `Composition`. Owed by Specifications 8, 10, 11 and 13.

Target: the domains, and every history of the machine. Results: `execType_exec₀`, `execVal_exec₀`, `exec₀_preExec₀`, and those above. The duties
`OB-C19`, `OB-C20`, `OB-C22` and `OB-C27` stay with the owners that the specifications give them. The part of `CorrQ1` that is stated here, under `OB-C20`: each access event has a producer whose request accesses the same leaf (`covered`, `Unfolding.accesses`).
Rest: the realization, Specifications 4, 8, 10, 11 and 13.

## `B2-R01` (receivers B3, then B4, B5, B6 and B8): regions, targets, exits and closing

* Rules of regions, targets and exits, coherence of activations. **Documented**: the plan
  and its formation (`Plan.Formed`), the elaboration (`Stmt.elab`), the closing (`Activation.agenda`).
  `FrameCoherent` states the coherence of a control with its invocation, on the whole stack. No target of a transfer is outside of
  its invocation (`Func.Formed`, `move_invocation`).
* Creation of storage and witness of the final closing, entries that are not complete and fresh turns
  included. **Stated**: `ClosedAt`, `Landing`, as conclusions.
* The omitted domains: **out of scope**, the compound forms that are parameters (`Ext`). The creations, the other contexts, the direct calls, the failures inside an action and the regions of the protocols that an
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
With several contexts: `Accepted.landed`, the six conclusions at the first landing of each closing. Rest: the forms of `Ext`, this specification, with the contracts of Specifications 8 and 10; `structured_order` for a source with calls, whose elaboration is owed by Specifications 4 and 12.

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
  scope**: the concrete provider is missing. Owed by the realization, with Specifications 8 and 10.

Target: a finite plan without extension head, with static shapes, on every prefix of both machines: the entry of the only live context, with its
calls (`supplier_if02`, `supplier_load`), and each activation of a function, whatever the contexts. Premises: `FragmentEntry`, `Capacity`, `DDSound`,
the bound within the capacity. Excluded: bytes, alignment, fragmentation, dynamic sizes, the physical stack that a recursion uses. Results: `fragment_load`, `load_step`, `capacity_suffices`, `designated_peak`, `designated_tidy`. The
bound is on an abstract count of places and says nothing of the use of a physical stack. For an accepted plan whose bound is within the
capacity, no automatic O14 fails on any prefix (`judged_run`, `verdict_run`). Its premise `Capacity` is the contract of the provider, and
the installation of the provider is that of the entry `Declared`: a place of the frame of O6, initialized by the prefix of the program. The
clause `Clause.capacity` of the static judgment compares the units due at a node with the declared capacity; it is a check of its own, and
the result reads the bound of the plan. Rest: the physical capacity, the realization with Specifications 8 and 10.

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
a match consumes. Rest: the designation of the ends around an interrupted protocol (the ends of its region are data of `Site.sealed` and `Literal.plan`): the elaboration, Specifications 4 and 12. Composed: the field `closing` of `LocalObligations`. The
withdrawals beside other contexts: `concurrent_withdrawal`.

## `B2-R04` (receiver B4): invocation and result

* Evaluation of the arguments and preparation. **Stated**: `Site`, `SiteOrder`. Results: `site_order`, `ends_before_takes`, `Operands.inventory`.
* Transfer of the operands. **Stated**: `Inst.Ready`, `PrologueInv`. Results: `prologue_enters`, `prologue_legal`, `prologue_requests`, for the sources that hold no
  authority, own no storage and have no dependency (`Plain`).
* Protection under O6 and O7. Results: `entry_holds`, `entry_hides`, `site_enters`, `reservation_guards`, `suppresses`, `release_modes`.
* Implicit accesses. **Stated**: `Sig.implicit`, `Site.implicit`, yielded in the declared order.
* Preparation, delivery and dependencies of a result. **Stated**: `Delivery`, `Destined`, `Disciplined`, `Covers`. Results: `delivers_once`, `delivery_legal`, `delivered`,
  `exit_keeps`, `exit_reanchors`, `modular_awaited`, `modular_covered`.
* The payload of a transfer inside an invocation is a value of the control (`Ctl.pay`), kept during a closing (`ClosedAt`).

Target: direct calls, on both machines, every prefix and depth. The failures of a preparation: `B4-O15`. Captures and callable values: `B2-R06`. Beside other contexts, from the reservation of
the destination to the O7: `concurrent_results`, `concurrent_spares`, `concurrent_returns`. See the duties `B4-O02` to `B4-O16`.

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
* Exhaustion before an entry (OB-C09, for its effects). **Stated**: `Halt.exhausted`; see `B1-R05`.
* Partial captures. **Stated**: the withdrawals of an interrupted literal (`Guarded`, `Literal.guarded`) and what a nested production has already moved. Results: `literal_withdrawn`,
  `withdrawal_keeps`, `Literal.moves_plain`. In the test modules: `building_fails`, `unregistered_owed`, `covered_runs`, `source_refused`, `moved_runs`.
* A classification that changes during cleanup. The clause is a duty addressed to B5, and B5 answers it: the
  reason is fixed at the start of the closing (B5.6.1–2), and it stays stable for a failure inside an action
  (B6.11.4). The two texts do not conflict. Results: `closing_fixed`, `renders_run`.
* Prepared values of an action that the reason does not select (B5.6.1). They end by the lists `ScopeDecl.ends` of this way out, before the first action of the
  closing (`skipped_body`). The designation fills these lists for a plan without call; the static judgment refuses
  a prepared observation in conflict with a later modification on the edge that keeps both.

Target: that of `B1-R05`. Beside other contexts: `concurrent_calls` and `concurrent_resumes`.

## `B2-R06` (receiver B6): callable values and captures

* The schema of the captures (B6.2). **Stated**: `captures`, `refusals`, `resolve`, on resolved occurrences and a catalogue of the outer bindings.
* The construction of an environment (B6.3). **Stated**: `Captured`, `Literal`, `LiteralOrder`. The environment is a value of an ordinary place.
* The contract of a callable value (B6.6–B6.8). **Stated**: `Environment.Whole`, `Callable.ContractUse`, `Callable.contract`, `CanInvoke`, `Terminable`.
* The selection of a function by a value (B6.6.2, B6.14). **Stated**: `Callee.held`, `Program.select`, `Dom.assoc`: the private association of a code and of its data is a part of the domain
  of facts of the acceptance, and the public contract does not name it.
* The escape of a resource (B6.9). **Stated**: `Covers`, `Outlives`, `Renewed`; the paths through what the operands designate are read on the actual state after the O7.
* The eligibility of a callable (OB-C07): `eligibility_public`, in `B1-R04`.
* The transfer of obligations (B6.8, B6.11). **Stated**: `Relinquished`, `Rec.Discharges`, `Owing`; an action keeps its captures as contents and authorities of places, and its registration names them.

Target: programs with direct and indirect calls, recursion included, without extension head; both machines; every prefix; one followed context. Results: those of the tasks of
B6.18. Beside other contexts: `concurrent_selects`, `concurrent_restores`. Rest: the elaboration from a source, the types of the captures and the inclusion of interfaces. Owed by Specifications 4 and 6.

## `B2-R07` (receiver B7): concurrent guarantee of a closing

* The guarantee on `depend`. **Stated**: the rule P4, `Available`, checked at each O5, O8 and yield of an accepted program, whatever the context. Results: `available_of_cap` (a present capability gives it), `secluded_unavailable`,
  `secluded_untaken`, `secluded_unattached`, `concurrent_unattached`. It is on the history of the operations and it is decidable (`Available.dec`).
* Its rely, and the stability of a unit under every operation of the others. Results: `foreign_leaf`, `foreign_anchors`, `foreign_depends`, `right_excludes`, from the right that the current frame has. `unit_stable` keeps the isolation of the unit as a
  premise (`Isolated`); in an accepted program the legality of the closing is that of `concurrent_safe`.
* The frame of a result in `depend`: `remitted_at`, `concurrent_results`: the anchors of the destination are those that the final O4 has left, up to the frames that have ended since.
* `hb` between a closing and the uses of other contexts. **Stated**: `LifetimeOrdered`. Result: `lifetime_ordered`, one edge for each pair of distinct contexts.
* The provider: `supplier_run`, whatever the contexts that act, and `site_never_fails`.
* C6 and C7: `call_exit_effect`, `finish_effect`, `end_needs_origin`. A context that ends inside of a scope with due units: the C7 is emitted once the body of the function has returned (`concurrent_finish`).

Target: accepted programs. The order of the ends for every graph: `safe_events`, on the fragment. Rest: the expression of the dependencies in the interfaces, EX-03, Specification 4.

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
closing (`ObligationsChecked`), `verdict_typed`, where each end of an accepted plan is admissible under this premise, and `accepted_ends` for a program with calls. Owed by Specification 4; its use is checked at each represented end.

## `B2-R09` (receiver B8, and the realization in Specifications 8, 10, 11 and 13): composition and realization

* The postconditions of `ScopeClosed` beyond `ClosedAt`. The rights and the supports of a result at the first landing. **Stated** for one
  invocation: `Supported`, `Attributed`, concluded for an accepted plan by `landing_result`, separately from `ClosedAt`. The roles of the
  result of a call (B4); the concurrent guarantees (`B2-R07`). The composition: `Accepted.landed`, for a context that the entry or a creation has started: the six conclusions of `ClosedAt` with the local obligations of all the contexts at the landing.
* Correspondence of a closing with events, `hb` and validity events (B2.8.5). **Out of scope**: the ends of an O13 have their events (`trait_validity`, `lifetime_ordered`); that an
  event is one of a given closing is not stated. On the fragment, `safe_events` orders the end of each leaf after its accesses, whatever closing asks for it.
* Provider and stack at the realization, reuse of bytes and physical identities (EX-17, EX-19; S2 C27–C29, C50). **Out of scope**: the
  realization is missing. The conditions of S2 C51 on the history: `safe_events`.

Target: `closed_at_landing`, `landing_result` and `Accepted.landed`. No closure of this duty. Rest: the realization, Specifications 8, 10, 11 and 13.

## Lines of B3.12.1

Each entry gives the parts of its line by conclusion, then its rest. "The flow"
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
  designation receives no identity of the kernel (`designated_skel`). The renaming of an execution: `Renamed.run`. A renaming of the labels of the blocks is missing.
* Coherence of the frame of a control. **Stated**: `FrameCoherent`, and `run_stack` for its callers. The roles of a call are fresh at every depth
  (`entries_apart`, `site_given`).
* The protocols that an error abandons (B5.5.1). **Stated**: a reservation is indexed by its protocol, its occurrence and the fresh identity that the O1 binds
  (`reservedOf`, `EarlyInv`). Results: `outstanding_fresh`, `protocol_start`, `protocol_withdrawn`, on actual histories, recursion included. The internal names of a
  site, of a literal and of a return are private to them (`Guarded.Formed`).
* Rest: the roles of a call in `Flow0` and their renaming (`Alpha` is for a plan without call), this specification; no result of the composition uses them.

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
* Rest: the computation of the calls, of the ends around an interrupted protocol and of the substitutions of an outcome, this specification; the
  refinement of a placement, the realization and Specification 13.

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
* Rest: the finite facts of a call and the verdict `B4-T20`: the computation of the calls. The static verdict is for one context: the classes Atomic and Synchronized
  under interference are in the derivations only (`load_class`, `observed_any`).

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
* Several contexts: `concurrent_safe`, `concurrent_orderly`, `concurrent_typed`; the stability is a premise of the rules of `Derives`, against the rely that the terms give.
* Rest: the completeness for the calls and the creations, which no target asks for; the forms of `Ext`, this specification.

### Line `B2-R03`, H20: closing of an accepted plan

* The suffix of a closing, the selected actions in their order, the partial preparations and the distinct O13 and
  O7. **Documented**: the machine of B2 executes the designated plan without another rule. Results: those of
  `B2-R01`, `Plan.atEdge_uniform` for the bodies whose ends depend on the closing edge, and `judged_run` for the legality of each of their
  demands.
* `ScopeClosed` as a postcondition only. **Stated**: `ClosedAt`, concluded by `closed_at_landing`; it is a premise of no
  rule of `Derives` nor of `Static`. The rights and the supports of the result at the landing: `landing_result`.
* For the return of a function with a channel: `return_closed`, `return_delivered` and `call_closed`, without a verdict.
* Beside other contexts: `concurrent_safe` for each demand of a closing, and `Accepted.landed` for its landing.

### Line `B2-H16`: common roots

* Dependency on a common root: O12 of a part blocked, O13 of the unit possible; O5 on one part only.
  **Documented**, by the requests of the kernel. Results in the test modules: `common_root`, `part_only`.
* Rest: none is named by the line.

### Line `B2-H17`, A150, A160: reuse

* `Quiescent` after O12, `QuiescentStrong` of a new place, and no strong quiescence after O12. **Documented**.
  Results: `endUse_quiescent` (premises `WF3`, I1, a right founded on a root), `quiescent_of_new`, `alloc_quiescent`,
  `enter_quiescent` (premises `WF3`, I3, `PinsExisting`, no static pin at a new index); in the test modules, the negative
  case `descendant_survives`.
* A repeated O12. Results: `endUseEff_idem` for the effect, `endUse_repeat` for the legality.
* The stability under the others: `foreign_leaf`, for the leaves on which the frame has a right. Two bytes that are used again need an order of their own: `no_reuse`, and `reused_bytes` in the test modules.

### Line `B2-R08`, EX-22: termination duties

* An inhabited `EndAdmissible`, with a duty that is kept by O4, discharged, and never abandoned. **Stated** as the
  parameter `Contracts.EndAdmissible`, inhabited in the test modules on a partial value, a value of zero size, an
  owner that is not initialized, and a replacement.
* The duty of the storage of an owner moved by O4 (`moved_owner_duty`), and an ordinary write over a due content (`duty_overwritten`), in the
  test modules.
* A completion handle: in the test modules, one library contract with its duty, `handled_accepted` (`F9.6`).
* Rest: the contracts, Specification 4; EX-22, whose decision is pending.

### Line `B2-R02`: provider

* Isolated slots, budget and restitution. **Stated**: `Reserve`, `FragmentEntry`, `Capacity`. Results:
  `capacity_suffices`, `designated_peak`, `designated_tidy`. In the test modules, `entire` has its provider in the
  prefix of its entry.
* The installation in the frame of a call: `Supplier`, `supplier_start`, `supplier_run`, `site_never_fails`; in the test modules, `bare_refused`, `host_supplies`,
  `dig_fits`, `dig_never_fails` and `dig_short`.
* Rest: the physical capacity and the release, the realization with Specifications 8 and 10. A
  number of places is no bound in bytes.

### Line L6, `B1-R02`: stored rights and contents

* The components of `StoredInv`, `HXfer`, the transfer of contents, `NoUncoveredAt`: see `B1-R02`.
* Preservation by O3, O4, O8, O9, O10, O12, O13 and O7: `storedInv_preserved`. The coverage that O3, O4 and O8 need comes from the verdict
  (`prefix_covered`), and `Rep` keeps both invariants on every prefix of an accepted plan.
* At a call: the O4 of the prologue and of the delivery carry the contents leaf by leaf (`ready_done`, `delivered`), and `HXfer` is a condition of both. In the test
  modules: `delivered_pair`, and `types_differ` for two leaves of different types.
* At a creation: `launch_ferries`, `storedInv_transfers`. An O11 stores no ordinary content and no right (`signal_effect`).
* Composed: `adequate`: on `Exec_type(P)`, the content that an ordinary read gives is that of its only source in the graph. Rest: the types, Specification 4.

### Line L7, `B1-R03`: end of validity

* `ValidityOnce`, `IdsBound`, transitive deaths, freshness: see `B1-R03`. No end of validity is given to a `Moved` leaf
  nor to the main place of an O12 (`endV_keeps`).
* At the O7 of a call: the frame, the storage that it owns transitively and the authorities that it holds end once, and nothing is active again
  (`call_exit_ends`, `never_again`, `run_validityOnce`, `run_idsBound`). An O4 ends no validity (`moved_keeps`).
* At the O13 of a unit that an error leaves (B5-T20): in the test modules, `freed_untouched` (on every execution, this O13 is an
  `EndsValidityV` of each content of the unit, and no later step is a `Touches` of it), `ending` (its premises, on an execution), `late_contact`
  (a read after it is a refused request) and `late_apart` (the same read of another leaf). The general statement stays `run_validityOnce`, on its domain.
* At a C7: `finish_effect` for the state, `within_life` and `lifetime_ordered` for the events.
* `EndedCoherent`: `ended_run`. The global traces: `Enacted.lives`, in `safe_events`.

### Line `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: interfaces of B4 to B7

* The calls, their results, their reborrows and the updates of their routes: see `B1-R04`, `B2-R04` and the duties of B4.9.
* The outcomes and the failures of a preparation: `B1-R05`, `B2-R05`, `B4-O15`.
* The captures and the escapes: `B2-R06` and the tasks `A1` to `E5` of B6.18.
* The cancellation: `F11.2`.

### Line L8, `B1-R06` to `B1-R08`, `B2-R07`, H19: interference

* An explicit rely. **Stated**: `Dom.rely`, with the stability of each fact in `Derives`; for a program, it is `Concert.rely`, computed from the public terms. Results: `derive_wait`, `concurrent_tolerated`, `waits_kept`, and in the
  test modules `resumed_refused` and `resumed_derived`, where the interference is the end of a child.
* O5 by another context: `Available`, `foreign_anchors`. C5: `F8.1` to `F8.8`. C43: `concurrent_confined`, `foreign_leaf`. The handoffs: `handoff_ordered`. The pins: `pinned_local` and `pinned_source` in the test modules. The guarantees: `Task.gives`.
* The static judgment has no interference: it is for one context.
* The lines together: `Accepted.local` for the states, `safe_events` for the events.

### Line F3, `B1-R09`, `B1-R10`, `B2-R09`: correspondence

* No other part is represented than in the entries of these duties above. No synchronization is given to an O3 (`loss_order`, `early_unordered` in the test modules).
* The coverage: `covered`. The orders: `safe_events`. Rest: the realization, Specifications 8, 10, 11 and 13.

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
* The same for each context of a program that creates some: `concurrent_safe`, `concurrent_resumes`, `concurrent_stop`, `concurrent_typed`.
* The interfaces: `Aim.Established`. `GraphCover`: `covered`. `EventSafe`: `safe_events`. `VCoherent`: `adequate`. See `B1-R09`.

## Duties of B4.9

Domain of the results, unless an entry says otherwise: programs with direct calls, recursion included, without extension head; both machines; every
prefix, depth and interleaving. The followed context is judged; what the other contexts must keep is `Table.rely`, or a named premise.

### `B4-O01` (B4, B3 reference; P23, P26, L1): association, occurrences and renaming

* The association of the operands and the textual order. **Stated**: `Written.param`, `SiteOrder`. Results: `site_order` (an association by name permutes no
  evaluation), `entries_apart` and `site_given` for the fresh occurrences.
* The reassociation of full plans, and the renaming of the roles of a site. **Out of scope**: no relation between plans is represented, and `Alpha` is for plans without
  call. Owed by the elaboration, Specifications 4 and 12. The identities of an execution are renamed by `Renamed.run`, calls included.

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
* Beside other contexts: `foreign_rank_trace` and `foreign_anchors`, an O5 of another context included.
* Rest: a general statement on the later use of a chain that has survived several exits, this specification; in an accepted program each later use is a legal request (`Accepted.local`).

### `B4-O08` (B4, B8, realization; `B2-R02`, H14, A165, A180): provider and capacity

* **Stated**: `Supplier`, `Func.Tidy`, `Capacity`. Results: `supplier_start`, `site_supplies`, `supplier_alloc`, `site_never_fails`.
* In the test modules, `store_accepted` and `store_short`: a function with an automatic unit, in a program that is accepted with a capacity of one place, and with none in no domain.
* Rest: the physical capacity, the metadata, the deallocation. A bound counts places. Owed by the realization, with Specifications 8 and 10.

### `B4-O09` (B4; `B2-R02`, H19, L8): the provider through nested invocations

* Results: `supplier_run` (installation, units and load, through nested calls, deferred actions and the other contexts), `supplier_right` (exercise when the frame is current, so again after each return),
  `unitsApart_run`.
* The interference on the provider: a created context has its own one, installed by the start of its function (`Func.launched`), and `supplier_run` holds whatever the contexts that act.
* Rest: that a created context takes the provider of its creator. No form of this fragment does; this specification.

### `B4-O10` (B4, B2, B5; `B2-H08`, H20, F5): witnesses, isolation, closing, delivery and O7

* The witnesses. **Stated**: `Ask.needs`, `Ask.uses`, `Disciplined`. Results: `needs_cover`, `acts_rights` (completeness), `Use.Agrees.right` (adequacy), `disciplined_spares`.
* The isolation. Results: `destined_run`, `foreign_spares`, `destined_own`; `modular_awaited` takes them to every open invocation of an accepted program, without a premise of non-use.
* The delivery and the exit: `delivers_once`, `body_closed`, `delivered`, `exit_legal`, `exit_keeps`, `exit_reanchors`.
* The isolation of the prepared result, for a function with a channel. **Stated**: `Isolated`, decidable. Results: `renders_run`, `return_delivered`, `delivered_reason`: from the
  selection to the final O4 the leaves of `P` stay `Init` with their ordinary contents, and the alternative that is delivered is the one that has fixed the reason.
* `exit_legal` keeps three premises that the invariants do not decide: no live frame below the one that ends, a surviving origin for each derived authority held elsewhere, no pinned dying
  leaf with admissible ends. The modular judgment establishes the legality of each O7 (`Implements.ends`).
* The interference between the reservation of the destination and the O7: `concurrent_results`, `concurrent_spares`, `concurrent_returns`. No isolation is supposed.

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
* Rest: the inference of a bound, its notation for each outcome, and its composition through several calls. Owed by the computation of the calls and Specifications 4 to 6.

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
* The interference on the preparation: `outstanding_admitted`, `concurrent_withdrawal`; for a creation, `launch_withdrawn` and `suite_legal`.

### `B4-O16` (B4, B3 reference, Specification 4, B8; L6, `B1-R02`): contents and `HXfer`

* Results: `ready_done` and `delivered` carry the contents; `contentInv_run` keeps the invariants through the calls. The coverage of each request is a premise of its rule (`HeadOK`).
* The residual representations. Results: `follow_residue` (contents without a stored authority give no designation) and `accepted_retains_nothing` (what remains after the end of an access is no
  dependence). In the test modules: `ended_accepted`.
* Rest: the enrichment that would replace `HXfer`. Owed by Specification 4. The composition does not need it: `HXfer` is a condition of the request, and `Accepted.local` has the legality of each one.

### `B4-O17` (B3 reference, B7, B8; L7, `B1-R03`, P26): ends of validity

* Results: `run_validityOnce`, `run_idsBound`, `call_exit_ends`, `never_again`, `entries_apart`, `activations_fresh`, on the histories with creations, C7 and lock operations too. For the events: `trait_validity`, `within_life`.
* `EndedCoherent`: `ended_run`. The global traces: `Enacted.lives`. The history of the eligible sources: `content_source` for the ordinary contents, `Eligible` for the Synchronized ones.

### `B4-O18` (B7; L8, `B1-R06` to `B1-R08`, `B2-R07`, H19): concurrent part

* **Stated**: `SafeConcurrent`. The rely of a table is no free parameter in it: `SafeConcurrent.judged` fixes it by the terms. Results: `concurrent_safe`; after an O7, `concurrent_resumes` and `concurrent_returns`; a remote O5, `concurrent_unattached`,
  `foreign_anchors`; C5, `suite_legal`, `launch_ferries`, `raising_publishes`; C6 and C7, `call_exit_effect`, `concurrent_finish`; the completion, `concurrent_ended`. What holds without acceptance: `reservation_guards`, `foreign_spares`,
  `supplier_run`, `foreign_leaf`.
* The order of the events of every accepted program of the fragment: `safe_events`. The composition: `composes`.

### `B4-O19` (B4, B8; L9, P31, P35 to P37, F1 to F5): modular correction

* **Stated**: `Verified`, `SafeAccepted`, `Modular`. Results, for one followed context: `modular_run`, `modular_safe`, `modular_stop`, `modular_resumes`, `modular_diverges`; for a program and the only
  context: `accepted_run`, `accepted_stop`, `accepted_typed`. No progress is concluded, and no filter is put on the executions. In the test modules, `quit_stops` has a stop
  inside a call, which its contract permits, and `quit_refused` the same function against a contract that permits none.
* Each outcome of a call has its postcondition (`Reply`), and the exhaustion of the stack is a stop that every contract permits (`exhaustion_permitted`, `accepted_stops`). For the entry with
  a status: `status_order`, `accepted_status`.
* A program with contracts and a nonempty `Ext`: **no result**. The results on a table without contract keep any `Ext`. The executions with arenas of the test modules are not accepted programs.
* **The complete frame property stays open**, owed by this specification: the discipline and `foreign_spares` bear on the destination of a result, and the contracts of the test modules state their own frames. Several contexts: `F11.4`; the composition:
  `composes`, whose local part has no other premise than the acceptance.

### `B4-O20` (B8, realization; F3, `B1-R09`, `B1-R10`, `B2-R09`): correspondence

* The events of a call: those of its requests, with a producer for each one (`covered`); its O6 and its O7 have births and ends, and no edge between two contexts. **Out of scope**: their erasure, the physical reuse, and the realization of a code and of its environment (B6.1.2). Owed by the realization.

### Lines of B4.12

Each line of B3.12.1 stays in force, with its premises and receivers. Its entry above has the part of the calls; the duties of B4.9 that take it up are:

* L1, P26, `B1-R01`, `B2-R01`: `B4-O01`, `B4-O02`, `B4-O14`. L2–L3, F3: `B4-O05`, `B4-O14`. L4, F2: `B4-O03`. L5, F1: `B4-O04`, `B4-O19`.
* `B2-R03`, H20: `B4-O10`, `B4-O15`. `B2-H16`: `B4-O12`; no other result than those of its line. `B2-H17`, A150, A160: `B4-O07`; unchanged for the reuse of a place.
* `B2-R08`, EX-22: `B4-O11`. `B2-R02`: `B4-O08`, `B4-O09`. L6, `B1-R02`: `B4-O16`. L7, `B1-R03`: `B4-O17`.
* `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: `B4-O02`, `B4-O04`, `B4-O13`, `B4-O15`; the captures in the tasks of B6.18; the cancellation in `F11.2`.
* L8, `B1-R06` to `B1-R08`, `B2-R07`, H19: `B4-O09`, `B4-O18`. F3, `B1-R09`, `B1-R10`, `B2-R09`: `B4-O20`; unchanged. L9, P31, P35 to P37: `B4-O19`.

## Rows of B5.11

Domain of the results, unless an entry says otherwise: that of the duties of B4.9, for plans that are formed with their constructs. `SafeAccepted` is a premise only of
the results named `accepted_` or `modular_`. A result closes no duty. `A1` to `F2` are the names of the rows of this table, not of chapters.

### Row `A1` (B5.5.4): two releases

* **Stated**: `ReleasePre` for both at one state, and holders that are frames. Result: `releases_commute`: each end keeps the kernel conditions of the other, and both orders give one state.
* Beside other contexts: `concurrent_withdrawal`. Rest: the contracts. The two orders give two chronicles; no equivalence of them is stated, and none is needed: `safe_events` holds for each one.

### Row `A2` (B5.5.3–4): a list of releases

* **Stated**: `Releasable`. Results: `releases_legal`, `releases_perm`, `outstanding_releasable`, for a list without repetition whose elements are each releasable at the first state.
  The reverse order stays the designated one (`withdrawals`). They are results on the kernel conditions and the state only.
* Beside other contexts: `outstanding_admitted`, `withdrawal_admitted`. Rest: the contracts of the ends (row `A3`); the order of the events of a list, as for the row `A1`.

### Row `A3` (S1 §62.5): contract of the abstractions

* **Stated** as a premise on the contracts, `ReservationsEnd`, inhabited in the test modules (`reservations_end`). `outstanding_legal` concludes the three layers of the legality under it.
* Rest: its preservation by the abstractions, owed by their contracts (Specification 4). Its use beside other contexts: `concurrent_withdrawal`. The observable order: that of the history, in each graph (`safe_events`).

### Row `B1` (B5.5.2, B5.11.4): designations

* **Stated**: `Demand.Designates`, `Demand.Engages`, `Guarded.Formed`, on the operands, the anchors, the yields and what a nested call receives. The authorities and the places are apart, and the
  token of an O13 is no authority. Results: `early_request`, `outstanding_independent`. The roles come from the elaboration, not from an annotation.
* The pointer fields: `Feeding.Establishes`, `Faithful`, `fields_matched`.
* Rest: the resolution of names (Specifications 4 and 12).

### Row `B2` (B5.5.5): routes through a reservation

* In the test modules: `leaning_reservation`, `leaning_ended`, `leaning_source` (both edges and the route, O5, a use inside a nested call), `provider_first`, `provider_last` (O8), `no_reservation_read` (the
  formation refuses the designation), `outer_broken`, `taking_broken` (omission, refused by the formation), `looked_entered` (own yield), `cites_authorities`, `action_anchors`, `action_renumbered` (identity collision).
* Rest: these are executions of given plans; the general exclusion is `early_request` with `outstanding_step`; for the other contexts, `secluded_step` and `concurrent_unattached`.

### Row `B3` (B5.5.1–2): persistence

* **Stated**: `Outstanding`. Results: `outstanding_fresh`, `outstanding_step`, `outstanding_keeps`, whatever the contexts that act. The exception of an O11 on a covered leaf stays in the conclusion.
* Which O11 the other contexts can do is in their guarantees (`Task.gives`): the model excludes none beyond `Legal`.

### Row `B4` (B5.5.3): withdrawals

* **Stated**: `Guarded`, `EarlyInv`, `Traversed`. Results: `protocol_run`, `protocol_withdrawn`, `nested_withdrawal`, `withdrawal_legal`, `literal_withdrawn`, and `accepted_withdrawal` in an accepted
  program. Premises: the formation, `Program.Grounded`, `InitContract`, `ReservationsEnd`.
* Rest: the placement of these ends by the designation: the computation of the calls.

### Row `C1` (B5.3): the error edge

* **Stated**: `Handled`, `Renders`, `ClosingCursor`. Results: `handled_order`, `departed_prepared`, `withdrawn_prepared`, `return_closed`, `return_delivered`, `call_closed`. In the test modules,
  `recovers_failure` and `recovers_success` on a program with two nested protocols, a unit, a `defer` and an `errdefer`.
* The interference on the suffix: `concurrent_resumes`; the premise `Respects` of the modular results is what the terms give.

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
* The waits and the interference: `concurrent_safe`, `waits_kept`. No progress is concluded.

### Row `D2` (B5.1.4, B5.6.3–4): use and termination

* T2. **Stated**: `LocallyUsed`. Results: see `B2-R08`.
* T1. **Stated**: `Pact.Settles`, `Relinquished`. Results: `modular_relinquished`, `accepted_relinquished`, `residue_refused`, `loss_refused`. In the test modules: `returned_accepted`, `file_accepted`,
  `handed_accepted`, `forget_abandons`, `forgetting_refused`, `spill_misplaces`.
* Rest: the content of the contracts of termination, Specification 4; a completion handle, `F9.6` and Specification 4.

### Row `D3` (B5.3.3, B5.6): delivery and cleanup

* **Stated**: `Isolated`, `Destined`. Results: `renders_run`, `return_delivered`, `destined_run`. In the test modules: `action_anchors`, `delivered_after`, `corrupted`, `respected`, `isolation`, `pinned_edge`, `anchored_edge`, `outer_unit`.
* The effects of another context on the destination until the O7: `concurrent_results`.

### Row `E1` (B5.7): exhaustion

* **Stated**: `Halt.exhausted`. Results: `exhaustion_keeps`, `exhaustion_twin`, `exhaustion_legal`, `creation_never_exhausts`, `stop_adds_nothing`, `accepted_stops`. The stop is possible at each
  legal O6: the model states no physical shortage.
* Rest: the guard, its budget and the diagnostic path: the realization.

### Row `E2` (B5.8): cancellation

* An observed cancellation is an ordinary outcome of a call, and the failure before a commitment is an error edge of the site (B5.8.1–2): no request of its own. `boundary_silent`, in the test modules: no request of the user code comes between
  the boundary of a site and its O6; for a creation, `launch_order`. The signal and its observation: `signal_effect`, `observed_any`, `poll_path`. In the test modules: `cancelled_accepted`, with `cancelled_aborts`, `cancelled_forwards`,
  `cancelled_late`, `cancelled_completes`, and `cancelled_misses`, where a request is published and not seen.
* Rest: an interruptible wait, whose protocol is owed by the specification or the realization that introduces it (B8.3). See `F11.2`.

### Row `E3` (B5.9): end of the program

* **Stated**: `Program.status`, `Autonomous`. Results: `status_order`, `accepted_status`, `run_contexts`. In the test modules: `hosted_accepted`, `hosted_terminal`, `status_error`, `owing_never`,
  `attached_never`, `holding_never`, `base_pinned`.
* The live children: `terminal_iff_done`, `call_exit_effect`; in the test modules, `detached_waits`, `detached_survives`, `detached_quits`, `detached_ends`.
* `EndedCoherent`: `ended_run`. Rest: the hosting contract, Specifications 9 and 11.

### Row `F1` (B5.11): the closing, conditional composition

* The absence of a rejected request at each prefix of `D(P)`, the requests of a closing included: `Accepted.local`, in `composes`, for every accepted program, on the typed machine. `accepted_run` for one context, on both machines.
* The six conclusions, at the first landing that is reached: `closed_at_landing` for each context, each interleaving and both machines, from the premises of the entry only, with a lawful `Ext`; `Accepted.landed` gives them with `LocalObligations` for an accepted program. By the fields of `ClosedAt`:
  - `StorageEnded`: `ClosedAt.storage`. Each unit of the closing has its O13, one time, and its places are dead. The frames: `call_exit_ends`, `finish_effect`.
  - `NoInvalidSurvivor`: `ClosedAt.survivors`, with the inherited invariant (`ClosedAt.invariant`). For the effects of the other contexts: `concurrent_covered`, `concurrent_results`, in an accepted program.
  - `TerminationObligationsSatisfied`: `ClosedAt.obligations`: each end satisfies the contract of what it ends, under `Contracts.EndAdmissible`. What is due at the end of a context: `concurrent_ends_nothing_due`. Rest: the content of these contracts, Specification 4.
  - `DeferredActionsResolved`: `ClosedAt.actions`; `run_actions`, `return_closed`, for each context.
  - `BindingsClosed`: `ClosedAt.kept`, `ClosedAt.names`, `ClosedAt.fresh`.
  - `ContinuationReady`: `ClosedAt.continuation`: the reason, the payload and the target. The rights and the contents that the continuation needs: `concurrent_resumes`, `concurrent_restores`, for a call; for each other request, its legality at its own prefix (`Accepted.local`).
* Their conjunction is `ScopeClosed` on the represented fragment. No landing is promised, and no event order: the last one is `safe_events`, and the O7 and the C7 are in `exit_legal` and `concurrent_finish`. Rest: the forms of `Ext`, with Specifications 8 and 10.

### Row `F2` (B5.11; B5.12.3–4): inherited rows

* The rows of B3.12.1 and of B4.9 keep their premises and their receivers: they have their own entries in this register, and those that B5.12.3–4 reproduce are attached below. The verdicts of the kernel, of the formation, of the protocol, of the contract and of the realization stay apart: `KPre`, `Plan.Formed`, `ProtocolOK`, `Contract`, `Realization`.
* The witnesses: `Ledger` names, for each case, the refusals and their accepted contrasts, and writes the limit of what they say.

### Rows of B5.12.3 and B5.12.4

Each row keeps its duty and its receivers. The rows above that have the part of B5:

* L1, P26, `B1-R01`, `B2-R01`: `B3`, `B4`, `C3`. L2–L3, F3: `B3`, `B4`, `C3`. L5, F1: `B1`. `B2-R03`, H20: `B4`, `D1`, `C1`. `B2-H16`: `D3`. `B2-R08`, EX-22: `D2`. L7, `B1-R03`: the line L7, and `ending`.
  `B1-R04`, `B1-R05`, `B2-R04` to `B2-R06`: `C1`, `D1`, `E1`; the cancellation in `F11.2`. L9, P31, P35 to P37: `B4`, `F1`.
* Without a contribution of B5: L4, F2; `B2-H17`, A150, A160; `B2-R02`; L6, `B1-R02`; L8, `B1-R06` to `B1-R08`, `B2-R07`, H19; F3, `B1-R09`, `B1-R10`, `B2-R09`.
* `B4-O10`: `C1`, `D3`. `B4-O11`: `D2`. `B4-O12`: `D2`. `B4-O14`: the outcomes of a call. `B4-O15`: `B4`, `C1`, `D1`. `B4-O17`: the line L7. `B4-O19`: `accepted_withdrawal`, `accepted_stops`, `accepted_status`.
  `B4-O04`: `C3`, for the fields of a literal. `B4-O05`: `B3`.
* Without a contribution of B5: `B4-O01`, `B4-O02`, `B4-O03`, `B4-O06` to `B4-O09`, `B4-O13`, `B4-O16`, `B4-O18`, `B4-O20`. The adaptation of their results to an outcome changes no conclusion.

### What B5 leaves open

* `Program.Grounded` and `Program.StatusIn` are conditions of formation apart from `SafeAccepted`. They are fields of the acceptance of a program, `Accepted`, which the composition takes.
* **Restriction of the fragment**: the discriminant of a channel is on an ordinary leaf (`Channel.Formed`, B1.4.6). A discriminant on an Atomic or Synchronized leaf has no representation, and B7 adds none: the restriction stays.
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
* Rest: the elaboration of the occurrences and of the catalogue from a body, Specifications 4 and 12; a commutation of plans, Specification 13: none is stated.

### Task `A2` (B6.3.1–4; `B6-O06`, `B6-O08`; B6, B3, B5): sources, roles and correspondence through the O8

* **Stated**: `Stowable`, `Literal.Room`, `Faithful`, `Constructing`. Results: `Stowable.legal` (S1 §65.1–5, §65.5 on the simulated successor), `engaging_stows`, `matched_run`, `literal_constructed`, `fields_matched`, `reservation_stored`,
  `replacement_stored`, `stored_step`. For a `&x` the authority of the acquisition is the one that is stored; for a `&mut` the chain has two identities and one source.
* Premises: those of the preparation of a literal, and `Literal.Room` at its boundary. In the test modules: `building_prepared` (inhabited together), `misplaced_legal` and `misplaced_refused`, `mistaken_refused`, `supplied_created`,
  `supplied_reservation`, `stowing_held`, `stowing_vacant`, `circular_refused`, `circular_apart`.
* Rest: `Literal.Room` from a static analysis; the computation of the calls.

### Task `A3` (B6.3.2; B8.2.1; `B6-O04`, `B6-O05`, `B6-O06`; B6): the order of the construction and the end of the temporary

* **Stated**: `LiteralOrder`, a relation that does not mention the elaboration: the ends, the replacements, then the fields, and one O3 for the temporary of a direct move only. Results: `literal_order`, `engaged_legal`, `engaged_run`,
  `owned_moves`, `owned_stores`. In the test modules: `five_runs` (the five kinds of fields, two replacements interleaved), `moved_refused`, `captured_refused`, `housed_built`.
* Rest: a destination that is no root place of the frame nor a unit that it owns, this specification.

### Task `A4` (B6.4; B5.4; `B6-O09`; B6, B5): the interruption

* **Stated**: `Literal.guarded`. Results: `literal_withdrawn`, `withdrawal_legal`, `withdrawal_keeps`, `Literal.moves_plain`: before the engagement no direct transfer of the literal has occurred, each reservation that is due is
  withdrawn once in the reverse order, and what a nested production has done stays. In the test modules: `building_fails`, `building_reports`, `unregistered_owed`, `covered_runs`, `source_refused`, `moved_runs`, `prepared_refused`.
* Premise: `ReservationsEnd` for the legality. The interference on the preparation: `concurrent_withdrawal`.

### Task `A5` (B6.2.1, B6.3.4; `B6-O08`, `B6-O25`; B6, P26): identities without a default

* Results: `entry_some`, `entry_none`: a search has no default. `field_of` gives no field without an entry of its binding, and a missing one is a refusal (`mem_refusals_iff`). `HasShape.unique` and `follow_binds` for the identities that a read
  gives. The verdicts are kept by a renaming (`refusals_rename`).
* Rest: the renaming of whole plans with calls: `B4-O01`.

### Task `B1` (B6.6.1–3; `B6-O12`, `B6-O13`; B6, B4): modes, routes and exercise

* Results: `exercise_stored`, `exercise_framed`, `exercise_route`, `route_links` for a route of any length; `table_read`, `table_write` and the five lines `line_observe_observe` to `line_modify_observe`; `table_shared` for the O11; `no_holder`.
  In the test modules: `line_reads`, `line_observed_write`, `line_modified_write`, `line_through_observation`, `line_installed`, `chained_write`, `chained_refused`, `signalled_runs`, `plain_refused`.
* The lines suppose a route of two links without another obstacle (`Borrowed`). The O11 of several contexts on one leaf: `load_class`, `concurrent_confined`, and `write_classes` in the test modules.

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
* The interference between the final O4 and the O7: `concurrent_results`, `concurrent_returns`.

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
* The interference on a closing: `concurrent_safe`, `concurrent_resumes`.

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
* Rest: a finite prefix proves no divergence, and the completeness of the effects is not concluded, this specification.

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
* Several contexts: `SafeConcurrent`, `concurrent_safe`. The composition: `composes`, with the calls through a value and the literals; in the test modules, `handled_whole`.

### Task `F2` (B6.17, B6.18.4; `B6-O10`, `B6-O25`; B6, B8): the registers

* The present register. The limits of B6.18.4 bear on the evidence of the campaign that the specification cites; no result of this model relies on it, and none of its counts is taken here.
* The audit of the whole specification: the index at the end of this register for Part IX, and the module `Ledger` of the corpus for Part X and Appendix C.

### Task `F3` (B6.15; `B6-O26`, `B6-O27`; B6, B7, B8): the interface to the concurrent part

* **Stated**: `Exported`, `Callable.exported`: the declared eligibility, the actual dependences of the instance, its footprint, what the current frame exercises and what the held authorities permit, apart from each other.
* The transmission (B6.15.1–2): the entry "B6.15.1 and B6.15.2" after the tasks of B7.47. Rest: the suspended computations (B6.15.3), a future protocol of Specification 6; the refinement, the realization.

### Conclusions of B6.17.5

* `StorageEnded`: `ends_once`, `dead_stays`, `call_exit_ends`, for each unit and each frame. The progress and the events are apart.
* `NoInvalidSurvivor`: `never_again` and `accepted_exposed` for the followed context. The remote effects: `F11.3`.
* `TerminationObligationsSatisfied`: `accepted_ends_nothing_due`, `terminated`. The content of the contracts: Specification 4.
* `DeferredActionsResolved`: `run_actions`, `return_closed`, `skipped_body`.
* `BindingsClosed`: `entry_stack`, `run_stack`, `activations_fresh`. The correspondence with a source: P26.
* `ContinuationReady`: `modular_resumes`, `accepted_restores`, `closed_at_landing`. In the presence of other contexts: `F11.3`.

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

* The minimality of a footprint and of a bound, and the notation of the bounds and of the captures. Nothing is inferred: a contract that declares more is accepted (`verified_larger`).
* **Restriction of the fragment**: a program with an extension head has no acceptance, so the contracts of an arena are not those of a call.

## Tasks of B7.47

Domain of the results, unless an entry says otherwise: programs without extension head, finitely many contexts at each prefix, both machines, every prefix and every interleaving, the divergent ones included. `SafeConcurrent` is a premise only
of the results named `concurrent_`. The creations are those of the sites `Launch`; the contracts of task name no function body, no plan, no control and no graph. A result closes no task.

### Task `F8.1` (B4.9–11, OB-C07, EX-01, EX-21): the resolution of the positions

* **Stated**: `Launch`, `Launch.Formed`, `Launch.plan`, `LaunchOrder`, `Site.modeOf`, `Launch.yielded`. Results: `launch_order`, `launch_once`, `launch_positions`: on every prefix, an operand after the other, each evaluated by its own plan and followed by
  its reservation, implicit ones included; one creation at most, in its place. In the test modules: `launch_alone` (the request has no other place in a formed plan), `missing_operand`.
* The four forms of operand: `Entering.Boards` and `Func.moves`. An operand by copy is prepared in a place by its own evaluation, and the creation moves this place: `copy_formed`, `copy_runs` in the test modules, an execution; the accepted programs pass their values by direct moves.
* The nested producers are the plans of the operands. A receiver is an operand like another one.
* Rest: the resolution of the names, the implicit operands and the receivers of a source (Specifications 4 and 12); the eligibility of the types (OB-C07, EX-01); the complete summary of an interface (EX-21).

### Task `F8.2` (R7-03, B4.9–11, OB-C09): the environments of a creation

* **Stated**: `Casting`, `Renames`, `Cargo`, `AtHome`. Results: `frame_renames`, `frame_position` (fresh and injective names), `launch_frames`, `launch_ferries` (each part arrives at its position), `spawned_view`, `spawned_exercises`.
* Empty holders. In the test modules: `empty_kept`, `empty_lent`. O6.3 at a creation: the coverage by the yields only (`covering_yield`).
* **Restriction of the fragment** for `boarding_legal` and `suite_legal`: a transferred value is in the storage of the frame that creates, and moves by itself. No upper approximation of an environment is defined: the projection is exact.
* Rest: the values that own a storage of their own, in this criterion, this specification; `launch_ferries` and `concurrent_safe` have them.

### Task `F8.3` (B7.2.2, R7-06, EX-21): the check of a plan of creation

* **Stated**: `Attained`, `Projected`, decidable, on the state before the creation and the operands only. Results: `attained_iff` (the computation is the rule, in both directions), `reached_projected` (no old leaf that the created context reaches is missing),
  `witness_apart`, `casting_witness`.
* **Stated**: `Boarding`, phase by phase on the state before. Result: `boarding_legal`. **One direction only**: a legal creation can be outside of this criterion.
* The providers, the later resources and the order: `Casting.providers`, `Itinerary`, `launch_order`.
* Rest: the converse of `boarding_legal`, this specification; the computation of a verdict from a source, the computation of the calls.

### Task `F8.4` (B2-R07, B3.12.1, EX-03): dependencies and ends

* **Stated**: `Available` (P4), `Secluded`, `Outstanding`. Results: `available_of_cap`, `secluded_step`, `secluded_untaken`, `concurrent_unattached`, `outstanding_admitted`, `withdrawal_admitted`, `late_unattached` (the time of an O5), `foreign_anchors` (the
  transitive anchors), `remitted_at` (the reanchoring by each O7 in between), `root_not_freed` (O13).
* All the checks of S1 §62 at the actual end: `concurrent_safe`. In the test modules: `freed_loan`, `promise_blocked`, `recorded_early`, `attached_late`, `guessed_anchor`, `former_route`.
* **The history is needed**: the state alone does not decide P4 (`former_route`). A function of the operations decides it (`Available.dec`).
* Rest: EX-03, the expression of a dependency in an interface, Specification 4.

### Task `F8.5` (B7.2.4, B7.33, OB-C09): the owned storage

* **Stated**: `Trailed`, `Unlent`, `Homeward`, `Lending`. Results: `owned_exact` (the storage that follows the transferred parts), `owned_goes`, `owned_stays`, `homeward_orderly`; `Lending.given`, `Lending.unmasked` and `Consigned.lending` for a C5. The clauses 6 and 7 of S1 §63 are
  two conditions of `Embarks`, each with its own premise.
* The O4 and the C5 are apart: the first is checked where it is requested, the second at the start of each transfer and after the actual yields. See the site B7.33 below.
* Rest: OB-C09, as in `F8.7`; the physical copies, the realization.

### Task `F8.6` (B5.11, B4.9–11, OB-C09): preparation, commitment and abandonment

* **Stated**: `Site.Admits`, `Warranted`, `Itinerary.Holds`, `Forbears`. Results: `suite_legal` (from the boundary to the creation, whatever the others do that `Forbears` permits), `concurrent_forbears` (in an accepted program they do no other thing),
  `launch_withdrawn`, `concurrent_withdrawal`.
* The suffix has no edge of return: `LaunchOrder.committed`. In the test modules: `boundary_warranted`, `suffix_runs`, `batch_short`, `recovery_refused`.
* Rest: OB-C09, as in `F8.7`.

### Task `F8.7` (B1-R06–08, OB-C14, OB-C09): the phases of a creation by value

* Results: `phases_pre` (the conditions phase by phase are those of the inherited request), `firstFailure_spec` (the first phase that fails, and why), `launch_ferries` (contents, holders, owners, dependences), `launch_duty`, `storedInv_transfers`.
* OB-C14, the preservation by the four phases, is internal to the concurrency model and inherited; OB-C09, the refinement of the by-value creation protocol of B7.3–8 to C5, is another duty, of this specification (B8.3). What is proved of it, clause by clause, for one private construction and one publication (`Raising`), whatever the interleaving:
  - success: `raising_publishes`, one legal C5 with the contents that the private side has made; `raising_kept` and `raising_public` before it;
  - refusal before the commitment: `firstFailure_spec`, `launch_withdrawn`; in the test modules `recovery_refused`, `batch_short`;
  - cancellation: `cancelled_aborts`, `cancelled_misses`, in the test modules: the request is seen before the commitment, or it does not stop it;
  - cleanup: `launch_withdrawn`, `concurrent_withdrawal`, for the reservations and the prepared values;
  - an interrupted prefix: `raising_public`, `forgotten_reservation`, `private_states`; its events: `cut_unfolding`, `EventSafe.cut`;
  - abnormal termination: `trap_declared`, `concurrent_stop`: a stop after the commitment is a global one, and `cut_construction` is a history that it cuts.
* Rest: the refinement for each realization of this protocol, whose copies can be made in several stages or by registers: OB-C09 stays open in Specification 2, and its physical part is owed by Specifications 8 and 11 for the layout and by the realization for the accesses. Another passing convention declares its own protocol, with its justification, in the specification or the realization that introduces it (B8.3).

### Task `F8.8` (B7.7–8, OB-C09): the prefixes of a failure

* **Stated**: `Raising`, `Raised`. Results: `launch_withdrawn` (before the boundary: the due withdrawals, and no creation), `raising_kept`, `raising_public` (after it: nothing public has changed but by the others), `raising_publishes` (one legal C5, with the
  contents that the private side has made). In the test modules: `cancelled_aborts`, `cut_unfolding`, `cut_construction`, `forgotten_reservation`, `private_states`.
* A stop after the boundary is a global one: no recoverable failure is given to it.
* Rest: OB-C09, as in `F8.7`; the attempts and the memory of a realization, the realization.

### Task `F9.1` (F9.a): the negative objective

* In the test modules, `movedOwner`, `movedByCall`, `posted`, `retained`, `carried`, `storedC5`: internally reachable states where a present exercise is possible outside of the ancestry of the place, each with its verdict under the discipline. No conclusion on the order nor on
  the safety is taken from them.

### Task `F9.2` (F9.b, OB-C13): the order of the frames

* **Stated**: `Restack`, `Aged`. Results: `succ_restack`, `later_never_above`: on every prefix, without discipline nor acceptance, a frame of another context that is entered after the creation of a context is never above its initial frame. The numeric order of the
  identities is that of their creation.
* OB-C13, the preservation of the ancestry under C6 and C7, is inherited.

### Task `F9.3` (B7.33): the route lemma

* Results: `route_link`, `route_ancestry`, `anchor_leaf`, for a present exercise by the route of S1 §43 and the anchors of §44. The history of the derivations is no route. The roots are apart.
* This lemma does not use F9.c.

### Task `F9.4` (R7-02, B7.33, F9.c): the discipline of the heads

* **Stated**: `HeadLink`, for the current and the suspended frames. Results: `headLink_init`, `headLink_step` for each represented operation, `disciplined_headLink`, `concurrent_headLink`, and the consequence on the exercise, apart: `concurrent_exercise`, `HeadLink.right`.
* It is **no premise of an acceptance, and no other result relies on it**.
* Outside of its domain: the arenas (`Ext`), the static storage (S2 C10). The instance of a mutex: `lock_kept`, `lock_follows` in the test modules.
* Rest: the forms of `Ext`, this specification.

### Task `F9.5` (F9.d, EX-04, EX-14): the three configurations

* In the test modules, `batch_accepted`: three sites of creation, a partial success, an error of a task and a cancellation, with an O7 that ends what the tasks used and storage that is used again; `launched_count` gives the number of the actual creations, so that no result
  counts a task that was not created. `batched`, `direct_refused`, `descended`, `mailed`: the two routes of a right, under the discipline. `detached_accepted`: a task that outlives the call. The families in `D.8.3`: the entry `F11.5`.
* The number of the sites is fixed by the plan. **Out of scope**: a family whose number of instances has no static bound, several physical workers, their queue, and the affectation of a task to one of them.
* Rest: EX-04 for the typed interface, EX-14 for the protocol of a scoped parallel loop. Specifications 4 and 10.

### Task `F9.6` (B7.38–40, EX-22, OB-C25): a completion handle

* In the test modules, `handled_accepted`: one library contract, whose functions start a task, return a handle with a duty, and end it. H1: `loan_step`, `Observed.hb`, with `handled_uses`. H2 to H5: `held_releases`, on the actual terminator, its conditions being those of S1 §62 for
  its actual holder. The two lemmas of B7.40: `loan_returned` for the right, `Observed.hb` for the order. The abandonment of the handle, or an end before the observation, is refused with any terms: `abandoned_refused`, `skipping_refused`.
* The duty is a contract of the test modules (`Contracts.EndAdmissible`). **EX-22 is not decided here**: no linear type, no default check, no implicit end is given to a handle.
* Rest: EX-22; the type and the representation of a handle, Specifications 4 and 10. The delegate that hands the duty over again is a realized execution (`relayed_ordered`), and not an accepted program.

### Task `F10.1` (OB-C19, OB-C20, OB-C26, EX-19): the physical grain

* **Stated**: `Realization`, `Beat`, `Happening`. A realization is a datum: the bytes of a leaf, the values and the orders of the controllers, the accesses of an attempt. Results: `classed`, `projected`, `corresponds`, `within_life`, `no_reuse`.
* OB-C19: the markers of the rights are events without access here; that a realization may erase them is owed by it. OB-C20: the coverage, the bytes and the order of the actual physical accesses, attempts included, are owed by it. OB-C26 is inherited.
* **The accesses of an O4, of an O8 and of a C5, and those of an attempt, are in the graph only** (`projected`). An ordinary read of an aggregate can have several units: each access keeps its own one (`EventSafe.units`), and the inherited projection, with one event for a step, can fail (`units_confused`, `paired_confused`).
* Rest: OB-C19, OB-C20 and EX-19, the realization.

### Task `F10.2` (B1-R07–08, OB-C25, OB-C20): the graphs of the plans

* Results, for every execution: `proceeds_unfolding`, `attended_unfolding`, `atomless_consistent`, `transmitted`, `restituted`, `hb_launch`, `hb_complete`. For computed executions of accepted programs: `Realized`, by `charted` and `conforming`, in the test modules.
* `B7-T97`: `relay_order`, in the test modules. The missing orders: `no_order`, `early_unordered`, `nested_unordered`, `flag_unordered`, `observers_unordered`.
* Each accepted program of the fragment has ordered graphs only: `safe_events`, `race_free`. The missing orders above are those of scripts, or of programs that no terms accept.

### Task `F10.3` (B1-R06–08, OB-C11, OB-C25, OB-C04–05): sources and synchronization

* **Stated**: `LastFixed`, for the ordinary contents, and `EffectHandoff`. `VSource`, for the Synchronized observations: `Eligible`, `Original`. Results: `content_source`, `read_content`, `effect_handoff`, `handoff_ordered`, `locked`, `hb_disposed` (the release sequence included).
* `Rec7` and `ObsRec` name no object here: the observations are read on the happenings of a history. `PC`, `ObservedEffectsCovered`, `EffectHandoff`: see `B1-R08`.
* OB-C04, OB-C05: the order of the sections of a real mutex, its accesses and its attempts stay with their owners.
* `SyncOrdered`: `synchronized_ordered` asks the named protocol for one edge for each pair, and `Contacts.synchronized` gives it for each `Realized` execution. In the test modules: `sections_ordered`, two stores under shared rights, in the sections of one lock, and `sections_apart`,
  the same ones without the lock, which the named protocol refuses.
* For every graph of an accepted program of the fragment: `safe_events`. Rest: a protocol without exclusion, Specifications 4 and 10.

### Task `F10.4` (OB-C04–05, OB-C08, EX-16): the mutex

* Results: `acquire_ready`, `acquire_waits`, `acquire_gain`, `unlock_effect`, `release_occupies`, `available_isolated`, `available_still`, `Protects` with `protects_gain`, `protects_release` and `protects_step`, `mounted_legal`, `recover_effect`, `concurrent_recovery`,
  `concurrent_locks`. In the test modules: `counter_accepted` with four executions, `ended_grant`, `recovery_refused`, `recovery_unordered`, `recovery_ordered`, `controller_closed`.
* A recovery under the discipline ends no grant that is still active: see the site B7.21 below. No store on a controller is interposed in a release sequence, since the abstraction has the only right on it (`controller_closed`); the case of a read-modify-write is general
  only (`hb_disposed`).
* Rest: OB-C08 and EX-16, the interface of the library and its enforcement, Specifications 4 and 10; OB-C05, the realization. OB-C04, the order of successive sections, is internal to the concurrency model and inherited.

### Task `F10.5` (OB-C23, OB-C28, EX-23): the atomic operations

* Results: `load_class`, `ordinary_atomic`, `cas_orders` (each annotation, on both branches), `cas_failure`, `cas_success`, `confined_ordered`. In the test modules: `comparison_orders`, `comparison_branches`, `write_classes`, `confined_leaf`.
* A graph can take another source than the last store: `observed_any` for the state, and any `rf` for `corresponds`. The finite causality: `last_consistent`, for one graph.
* The empty stores and the leaves without any byte: `write_classes`, on the conditions of the request. **Out of scope**: an event for a unit of zero size.
* Rest: OB-C23 for the atomic model, OB-C28 for the authority and its exposure, EX-23 for a safe interface of a CAS.

### Task `F11.1` (OB-C09, OB-C05, OB-C08, EX-16): requests that wait

* Results: `waits_still`, `waits_kept` (the request, its operands and its continuation), `attempt_keeps`, `concurrent_safe` (the request is legal at each prefix, so when it resumes), `joined_created`, `concurrent_ended`, `acquire_waits`. In the test modules: `attempts`, `waits_legal`.
* The request of an observation is that of S2 C8 (`joinIface_laws`). No progress and no fairness is concluded: a wait can last for ever.
* Rest: an interruptible wait, whose protocol is owed by the specification or the realization that introduces it (B8.3); OB-C05, the realization; OB-C08 and EX-16, Specifications 4 and 10.

### Task `F11.2` (B5.11, B6.15, B6.17–18, OB-C09): cancellation

* Results: `signal_effect`, `observed_any`, `poll_path`, `concurrent_withdrawal`, `concurrent_resumes`. A request changes no control of its target: neither its reason, nor its cursor, nor its pins (`waits_kept`).
* In the test modules: the four executions of `cancelled_accepted`, `cancelled_misses`, `signal_and_wait`, `batch_stops`.
* Rest: an interruptible wait, as in `F11.1`; the observation points that a source declares (Specification 4).

### Task `F11.3` (B5.11, B6.17.5): the ends, with their six conclusions

None of the six follows from another one, nor from the end of an execution.

* `StorageEnded`: at each unit, frame and context, `ends_once`, `call_exit_ends`, `finish_effect`. The scope is that of these results; that every storage has ended at the end of a program is not concluded.
* `NoInvalidSurvivor`: `concurrent_ended`, `concurrent_covered`, `end_needs_origin`, `foreign_depends`; for the effects of the other contexts, `concurrent_results`.
* `TerminationObligationsSatisfied`: `concurrent_ends_nothing_due`, `concurrent_relinquished`. The content of the contracts: Specification 4.
* `DeferredActionsResolved`: `run_actions`, `return_closed`, for each context.
* `BindingsClosed`: `run_stack`, `concurrent_finish` (the C7 is asked for the initial frame alone).
* `ContinuationReady`: `concurrent_resumes`, `concurrent_restores`; the landing state is the one that the others have left.
* The end of a program: `terminal_iff_done`. `EndedCoherent`: `ended_run`. The six together at a landing: `Accepted.landed`.

### Task `F11.4` (B1-R06–08, B8, F12, OB-C24): the independent domain

* **Stated**: `Concert`, `Task`, `SafeConcurrent`. The rely is computed from the public terms, before any execution. Results: `concerted_run`, `concurrent_safe`, `concurrent_orderly`, `concurrent_tolerated`, `concurrent_common`, `concurrent_typed`.
* In the test modules, the accepted programs: `launch_accepted`, `loan_accepted`, `crossed_accepted`, `batch_accepted`, `counter_accepted`, `handled_accepted`, `cancelled_accepted`, `asking_accepted`, `detached_accepted`. None has a rule for its own name, and none declares a
  `trap` beside other contexts.
* **The acceptance is given by derivations, and no verdict is computed for it.** `Program.Grounded` is a field of `Accepted`, and it is proved for each of these programs.
* The composition: `composes`. **OB-C24**: the part of this specification is `safe_events`, on the fragment, with `projects` on `Single` for the inherited predicate: nothing else of it is claimed. Rest: the libraries and the realizations, Specifications 4 and 10.

### Task `F11.5` (B7.41, B8): the limits of the evidence

* The present register. An execution of a script (`Played`, `Told`) is one of the kernel, and no accepted program; a refusal of terms (`refused`) is one for all the terms and derivations; an acceptance is by one derivation; a `Realized` execution has one graph.
* The composite controls of D.8.3: the parts that this fragment has are `batch_accepted` and `batch_short`. The batch that doubles, `doubled_typed` and `doubled_raw`, and the batch on the rows of a world, `kept_typed` and `kept_raw`, with their shortages, their failures, a request to stop at each side of an engagement and during the closing, a wait, and a global stop. The programs with a request to stop (`asked_before`, `rows_asked_before` and the others) are executions with their events, and not accepted ones. **Out of scope**: a dynamic number of tasks (EX-14), the workers and the physical reuse.
* The consistency audit: the index at the end of this register, and `Ledger`.

### Rows of B7.41

Each row keeps its duty and its receivers.

* B1-R06–08: `F8.7`, `F10.2`, `F10.3`, `F11.3`, `F11.4`. B2-R07: `F8.2` to `F8.4`. B3.12.1: `F8.4` to `F8.6`, `F9.2` to `F9.4`, `F11.1` to `F11.4`. B4.9–11: `F8.1` to `F8.4`, `F8.6` to `F8.8`, `F10.3`. B5.11: `F8.6`, `F8.8`, `F11.1` to `F11.3`.
  B6.15, B6.17–18: `F8.1`, `F9.5`, `F9.6`, `F11.2` to `F11.4`.
* The end of the temporary of a replacement (B6.3.2 against B3.5 and B5.4.1): B8.2.1 has the rule of the first eligible frontier; `held_back`, `early_anchor` and `last_turn` in the test modules.
* The evidence that this table cites is external: no result of this model relies on it.

### B6.15.1 and B6.15.2

* B6.15.1: the instances of one code are apart, and the sharing of the code says nothing of the environments. In the test modules: `shared_environment`, `confined_leaf`, `write_classes`. The structural eligibility: `Eligibility`, declared; the rights: `Lending`; the transmission of each one:
  `Launch`. A creation selects its function by a name or by a value, as a call does (`Program.launching`, `Tasked`); each accepted program of the test modules creates by a name, and a value that is moved to a task and invoked there is in `shared_environment` only.
* B6.15.2, the eight families, each with its carrier: the actual captures (`Callable.exported`), the footprints (`Projected`), the held and the exercisable rights (`spawned_view`, `spawned_exercises`), the owners and the holders (`Trailed`, `launch_ferries`), the anchors and the dependencies
  (`Available`, `spawn_anchored`), the duties (`launch_duty`), the effects of a prefix (`Task.gives`), the transmission and the restitution (`Loaned`).
* C6 has no implicit synchronization and no wait: `call_exit_effect`. Rest: the scopes of EX-04, EX-14, EX-16, EX-22 and EX-23.

### Sites of D.8.4

* **B7.21** (HC-01). The historical abstract trace is admitted at its own layer: `hollow_recovery`, in the test modules, has a recovery with a still active empty grant, where nothing is refused by the kernel, and the discipline refuses it. In an accepted program: `concurrent_recovery`. A lawful recovery with an
  inactive record: `recovery_unordered`, `recovery_ordered` for the order, `controller_closed` for the encapsulation, `recover_effect` for the rights. The acquisition that gives this empty grant is a step of the kernel only: no request of a plan designates its place.
* **B7.33** (A-3, B-05). At an O4: `Unlent`, with the suspended frames. At the start of each C5 transfer: `Lending`, and the frames of the creator after the actual yields (`Lending.unmasked`). In the test modules: `empty_kept`, `empty_lent`, `owner_stays`, `suspended_holder`, `retained`, `kept_or_yielded`, and
  the pairs of `F9.1`. The storage is that which the transferred parts own, transitively (`owned_exact`): a container that stays keeps its own.
* **B1.3** (HC-03). A successful C8 relies on the completion and does not use it up: `joinIface_laws` and `join_repeat` at the kernel; in the test modules, `observations` (a live and an unknown target, two observers, repeated successes, each with its edge) and `observers_unordered` (no order between the
  observers). The consumption of a library receiver is at its own layer: `twice_refused`, and the terminator of `handled_accepted`.
* **B3.5.5** (HC-04, A-1, with A-2 and B-08–09): the lines L2 and L3. In the test modules: `occurrences_collide` with `both_orders_accepted`, `transfer_within`.

### What stays open after B7

* The order of the events is established for every accepted program of the fragment (`safe_events`). Outside of the fragment, the conditions are reduced to one edge for each pair, and established for computed executions.
* OB-C09, OB-C14, OB-C19, OB-C20 and OB-C24 are five duties: the refinement of the by-value creation protocol, the preservation of the four phases, the purity of the markers, the physical accesses, the traces of the safe code. No result above is one of another.
* EX-03, EX-04, EX-14, EX-16, EX-22 and EX-23.
* The rights that a split would give without a place: no form of this model has them, and none is chosen.
* The families of contexts without a static bound; the affectation of the contexts to physical workers.
* No accepted program of the test modules creates a context by a callable value (`Tasked` has the rule), nor declares a `trap` beside other contexts. For the second one, `concurrent_stop` is general, and `trap_declared`, in the test modules, refuses the terms that are silent.
* **Restriction of the fragment**: `boarding_legal` and `suite_legal` are for values in the frame that creates, of ordinary leaves, without a registered lock; the acceptance has no such restriction.

## Other open parts of B2

* Event correspondence of B2.8.5, line by line. The events of each operation are those of `F10.1`; the coverage is `covered`, and the order of the lines is `safe_events`. Rest: see `B2-R09`.
* `Quiescent` (B2.8.3, B3.3.3), a predicate for the reuse of a usable place. **Documented**: `Quiescent`,
  `QuiescentStrong` and `LogicalFreshness`, concluded by `endUse_quiescent`, `alloc_quiescent` and `enter_quiescent`.
  None is a precondition of an operation. `LogicalFreshness` is what B2.8.3 states.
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
  on a common root may meet the parts together (`common_root` in the test modules). Rest: the realization.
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

* `IF-02` (B1.1.4–6): **Stated** as the clause does, for the class `ok`: each structurally admissible observation of an enabled legal request in this class has a successor (`Iface.IF02`, with the premise `¬ Fails`; `coreIface_laws`). The class `fail` has its own contract, `FailTo` (B1.2): `failed_alloc`, in the
  test modules, is a legal and enabled O14 of this class, without success. The exclusion of this class is a result apart, on the domains of `if02_on_fragment`, `supplier_if02` and, for the automatic O14 of each activation of a function, `site_never_fails`. See `alloc_class` for O14 at the kernel.
* `IF-03` at the realization boundary (B1.1.6, B1.3). **Out of scope**: the boundary is missing.
  Established: `if03_kernel`, on the inherited relations of O7 and C7. Owed by the
  realization.
* `IF-04` for the complete protocols (B1.1.6). **Stated**: the field `fresh` of `Ext.Lawful`, carried by
  `op_step_frame`, `step_keeps`, `localRun_good`, `bootInv_step` and `step_path` through `Ext.Lawful`.
  Established: `if04_kernel`, on the inherited
  labels of C4 and C5 along inherited runs. The creations of a program are native requests: `succ_created`, `launched_count`.
* Row "Designate" of B1.4.2–5: the base, indices and projections of a designation, and the bounds check
  before the memory use. **Documented**: `Desig` and `Bound`, a place being revalidated at its use (`Contract`).
* The rule "base before indices" of B1.5. **Documented**: `desig_order` and `assign_order`, on the constructions
  `Desig` and `Assign`.
* Any concrete transformation of the evaluation order, dependencies, commutation of steps (B1.5,
  second and third paragraphs; P24–P26). **Out of scope**: dependencies and a refinement relation
  between plans are missing. `run_order` and `elab_run_order` state the source order and permit no
  exchange. `displaces` and `translated` concern the steps of one execution, and justify no other plan. Rest: Specification 13, with the realization.
* Transport of fresh names (B1.5, third paragraph). **Stated**: `Renamed`, with its action on the states, the controls and the libraries. Results: `Renamed.step`, `Renamed.stops`, `Renamed.run`, and `entries_swap` in the test modules. Domain: the configurations where a second context has
  existed; before, the numbers are those of the operations of the only context. `step_determined` fixes the correspondence when the installed identity is the same on both sides.
* `HXfer`, contents under relocation and transfer (B1.4.5): see `B1-R02`, and `F8.7` for C5.
* O8: a request of the plan (`Head.install`), with the coverage check of its representation (`Covered`). `issue`,
  effects without a separately classified write (B1.4.5): see `B1-R08`. `issue` stays without a request.
* Sources of the Atomic and Synchronized observations (B1.4.6–8, last paragraph), and agreement of the
  ordinary contents with their history (B8.4). For an ordinary leaf, `content_source` and `adequate`; for an Atomic one, the source is in the graph (`corresponds`, any `rf`; `unit_source`); for a Synchronized one, `Eligible` or `Original`. The initial contents have their events (`B1-R09`, `InitOK`). The values that an O4 or a C5 conveys are observations of the same kind (`Demand.conveyed`). The machine admits every observation of its domain on
  these leaves, and any value for a transfer, which its control does not receive; that a justified one is typed: `valued`.
* Prefix of a partially realized phase (B1.8). **Out of scope**: a phase is one transition of the machine,
  so its internal prefixes are missing from the machine; the phases of a compound form are distinct transitions
  (`Yield.more`). For a creation by value, `Raising` has these prefixes, and `cut_construction`, in the test modules, one in a history; `Unfolding.begun` puts one interrupted operation at the end of a history, and its events are safe (`safe_events`). Rest: two operations that are interrupted at once, by the same global stop, in two contexts: this specification.
* `Exec_val(P) ⊆ Exec_type(P)`, transport of `Exec_type(P)` to `D(P)` (P36, `H3-Cover`).
  **Stated**: `Aim.Valued` and `Aim.Typed`. Results: `valued`, `typed_covered`.
  `Progress.typedObs` is the converse direction only: a typed execution makes typed observations.
  `PreExec₀.typed` takes a raw pre-execution to `D(P)` when it observes stored contents only: no Atomic observation, no
  ordinary read of an Atomic leaf, no extension. The values that the actual sources justify: `valued`.
* Undefined behavior in its inherited domain (B1.2). **Out of scope**: the concrete execution is missing.
  `reject` is not undefined behavior.
* An element of `Exec_val(P)` (B1.8). In the test modules, `valued_run` and `transits`: executions of accepted programs with a source for each atomic read.
* Safety of an accepted program (B8.4). **Stated** for one context: `SafeAccepted`, concluded from the computed verdict by
  `verdict_accepted`. In the test modules, `entire_accepted` and `branching_accepted` come from their verdicts, the second for a program with
  several executions; `tested_safe` comes from an execution. For several contexts: `SafeConcurrent`, by derivations (`F11.4`), and `Accepted` with the conditions of formation. What follows: `B1-R09`.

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
* `Contracts.Protocol`: the protocol of a Synchronized leaf, on the kernel and the registries. One instance in the test modules, `Held`: the access happens under the grant that the entry of a lock records. No accepted program of the test modules has a Synchronized leaf: this instance is on scripts.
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
  the creation C4 and the termination C7 (`wExt`), as in B1, and for O17 to O19 (`arenas`). The creations, the ends and the lock operations of a program are no instance: they are native requests (`Demand.launch`, `Demand.finish`, `Demand.mutex`).
* `FactDom`, `Dom`: the facts, their interpretation, the obligations. `Dom.all` interprets a fact by the set of its
  points. The finite facts of the static judgment (`Atom`, `AState`) have the interpretation of the line L5 of B3.12.1. The `rely` is
  fixed by the terms of a program (`Concert.rely`, `SafeConcurrent.judged`). `Dom.tasks` has the contracts of the created contexts, and `Dom.cast` the family of their uses: the judgments hold for each family, and on an execution it is read on the actual creations (`Enrolled`). `Dom.pacts`, `Dom.due`, `Dom.stops`, `Dom.guard` and `Dom.assoc` are the parts that a call reads; they are empty or neutral by default.
* `Callee`, `Dom.assoc`: the operand that names a function, by a code or by a value, and the relation between a code and the private data of its environment (B6.12.4, B6.14.1). A public contract
  names neither. That a table of functions keeps the association is checked at each call (`accepted_selects`).
* `Occurrence`, `Outer`, `Usage`: the resolved references of a function value and the catalogue of the outer bindings (B6.2). Data; their elaboration is owed by Specifications 4 and 12.
* `Environment`, `Callable`: the schema of an environment, its invariants and the public contract of its uses (B6.7.1). Data: that an instance satisfies them is `Whole` and `ContractUse`.
* `Lexicon`, `Meaning`: the codes of the public relations and their interpretation, fixed once for a program (B6.13.1). Owed by Specification 6 for their inclusion.
* `Concert`, `Task`: the public terms of a program: for each created context the contract of its use, what it guarantees at each step, what it tolerates, what it needs and what it gives back, and the common invariant. Data: that they agree is
  `SafeConcurrent`, and nothing is inferred.
* `Launch.kept`, `Launch.direct`: which operands of a creation keep a witness, and which rights are yielded without a reborrow (B7.3, R2). Data of the plan, formed by `Launch.Formed`.
* `Realization`: the bytes, the controllers and the accesses of the attempts, for the events of a history. A datum; `reference` is one, and it is no claim on a machine.
* `EventSide`: the graph values, the correspondence and the justification of contents. A parameter of the domains, whose instance for a program and a realization is `side`: see `B1-R10`.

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
  `Ext.empty` satisfies it for lack of a request. It is owed by each provider. The native requests of B7 have it: `run_idsBound`.
* `Isolated` and `SparesRun` (B2.9.1): the transitions of a prefix spare a unit and its owner. For the other
  contexts, `foreign_leaf` and `foreign_anchors` give it from the right that the frame has; no premise of isolation is in the results named `concurrent_`.
* `FragmentEntry`, `Capacity` (B2.1.4): the entry of the capacity fragment, and the exact capacity contract of
  the local provider. The first is owed by the elaboration, for its hygiene and for the provider of the entry of a program (that of a
  function is installed by its prologue); the second by the realization of the provider.
* `OperandsReady`, `Represented` (B4.5.2): the public facts on the operands before an O6, and the representation contract of their installation. Owed by the caller, whose judgment
  checks the first (`Pact.pre`), and by the contracts of the types.
* `HoldersApart` (B4.5.1): no origin of a yielded `Modify` is exercisable through a place in the candidate state. Owed by the judgment of the caller (`Admits.check`).
* `Program.Grounded` (B4.5.1): the literals of a program name identities that exist, or those of their own frame. Owed by the elaboration.
* `Program.StatusIn` (B5.9.1): the status of an entry names identities that exist when the user code starts. Owed by the elaboration.
* `ReservationsEnd` (B2.3.2; S1 §62.5): the termination contract lets a reservation that a frame holds end. Owed by the contracts of the types.
* `EvenEnds`, `ByContents` (B2.3.2; B6.8.4): the termination contracts do not distinguish the passive boundaries, and read a value by its contents. Used by the parts of `accepted_ends_nothing_due`,
  `moved_duty` and `launch_duty` that speak of a duty. Inhabited together, with a duty that exists, by `laws_together` in the test modules. Owed by the contracts of the types.
* `Literal.Room` (B6.3.2–3): the conditions of the destination and of the replacements of a literal at its boundary. A local condition: no legality of a store is one of its parts. Owed by the caller,
  and discharged at each construction of the test modules.
* `Contracted` (B1.6, B2.1.4, B3.6.1): the premises of the results from a verdict, listed at the line L5 of B3.12.1. `Declared` is owed by the
  elaboration of the entry, `Rules.Declares` and `Grants` by the contracts of the types, of the provider and of the interfaces.
* `Entered`: the represented entry of a plan. Concluded by `Declared.entered` for an entry without statics nor parameters; a premise otherwise,
  owed by the computation of the calls for the parameters and by the initialization of the module for the statics.
* `Respects` (`B1-R06`): the other contexts respect the rely. Discharged in an accepted program (`concurrent_tolerated`).
* `Unlaunched` (B7.11), and the absence of lock operations: a history of one context, for the results named `accepted_`. Concluded by `Program.Bars.unlaunched` and `Program.Bars.unlocked` from the text of a program.
* `Forbears` (B7.5–8): what the others do not do during the suffix of a creation. Concluded by `concurrent_forbears` in an accepted program.
* In `judge_no_reject`, the fact of the normal exit makes the epilogue of the entry legal (B1.6). In
  `SafeAccepted` it is a check (`BootOK.exit`).
* `Aim.Established` (B8.7): the contracts of others that the composition takes. `Blind`: a declared operation does not read the numbers of the identities; Specifications 4, 5 and 7. `Represents`: on a leaf of the class `Atomic` or `Synchronized`, the passive content of a stored authority is a valid value, and a comparison of a valid value has one answer on both machines; Specifications 4 and 8. `Excludes`: a named protocol of a
  `Synchronized` leaf is never established for two contexts at once; Specifications 4 and 10. `Realization.Lawful`: the orders of the controllers, a publication in one access, and valid values; Specification 10 and the realization, with OB-C04, OB-C05, OB-C19 and OB-C20. Each one is a law on its own interface, and mentions no program and no execution.
  They are inhabited together by the test modules (`caps_established`).
* The physical correspondence of the common fragment has no premise here: nothing is concluded on it.

## Clauses of B1 without a representation

* B1.1.1–3: correspondence of the controls with the actual frame and activation stacks beyond the boot
  control (`BootInv`) and the direct calls (`entry_stack`, `run_stack`); the library administration beyond the inherited registries.
* B1.1.4, B1.6: evidence of representation, provenance and transmission of a host value.
* B1.1.6: reservations, interference contract and publication duties of an operation; validation of an
  implementation contract at its providing boundary.
* B1.2: survival of a payload in storage, but for the result of a call. A transfer crosses no boundary of an invocation (`Func.Formed`).
* B1.3: accesses of an unsuccessful poll, but as a datum of a realization (`F10.1`). The O14 requested by a user
  program is missing: only the control requests one, for an automatic unit.
* B1.4.2–5: the row `EvalInto`, but for the result of a call; contents of a zero-byte value; copy and move as constructions of a source, their
  requests O2, O4, O5 and O8 being heads of a plan.
* B1.4.6–8: conversions, operators that become calls, mixed observation of a region that has both
  Atomic and ordinary leaves.
* B1.5: resolution of implicit operands and guards. The internal order of C5: `Raising`. A callable value is evaluated before its arguments (`selection_kept`). The order of a
  direct call is `site_order`.
* B1.6: evaluated module initializers, the adaptation of a status for its host, external activities, callbacks and drains. The delivery of the status to the base
  is `status_order`.
* B1.7: elaboration of the constructions of B4 to B7 from a source, that of a function value included, and of the parts of B2 listed above.

## Cases of Appendix C and rows of Part X

The module `Ledger` of the corpus has, for each of the 61 cases CF-T, of the 33 rows of C.1, of the four sites of D.8.4, of the fifteen declarations of D.8.5 and of the seventeen adverse cases S3-HC, the statements that treat it and their limit; a name that does not exist is an error there. What stays with others:

* CF-T37, `B5-T15`: the physical budget, the guard and the diagnostic, the realization. CF-T50, the refinement of a placement: Specification 13 and the realization; `other_placement` is one placement and another one.
* CF-T28 to CF-T30: the level of compatibility only (B8.6; Q14, EX-15): `asleep_keeps`, `asleep_pin`, `resumed_elsewhere`. A protocol of suspended computations: Specification 6, with Specification 4, then 10 and 13. No target of the composition bears on them.
* The composite creation of B5.8.2, cut by cut: `direct_runs` (arguments), `batch_short` and `cancelled_aborts` (admission and selected cancellation), `private_states` (destinations, sources, publication), `launch_runs` (success before the first step of the created context), `cut_construction` (`trap`).
* The concurrent parts of the rows of B5: `B5-T10`, an action that waits for a task (`task_rest`, `cancelled_completes`); `B5-T14`, `task_trap`; `B5-T18`, a request that races with a creation (`cancelled_late`, `cancelled_forwards`) or with a pin (`pinned_local`); `B5-T19`, an O5 of another context on what a closing ends
  (`attached_late`, `anchor_height`) and a pin (`pinned_local`). An accepted program with such an O5 is not exercised.
* The identity, the generation and the rights of administration of a handle (B-11, CF-T45): Specification 8. The test modules give a handle its rank in the registry only.
* CF-T36, CF-T46: the events of the attempts and of the lock are those of `reference`; the controllers of a real mutex: OB-C05.
* CF-T40, `B4-T24`: the notation of the bound that a task needs to survive a call: EX-03, EX-21. The verdict `B4-T20`: the computation of the calls.
* CF-T49: an abandoned duty is refused with any terms (`abandoned_refused`). That a type imposes it: EX-22.
* CF-T53, B-14: the physical identities of a target: the realization. CF-T61: the status that a host takes: Specification 9.
* The composite controls of D.8.3 with a dynamic number of tasks, workers and queues: EX-04 for the typed interface, EX-14 for the protocol of a family; Specifications 4 and 10. See `F9.5`.
* A-1, the partial container moved to the operand of a call (B3.5.1–6, B4.5.2): the computation of the calls, this specification.
* S3-HC-15 stays partial: its three projections are not joined (`waits_in_cleaning`, `resumes_in_cleaning`, `stopped_in_cleaning`).
* Two programs that read a number that the kernel gives, an O15 or a creation in a task (`numbers_unordered`, `created_unordered`): one execution of each has a race. The safe language exposes no such number (B1.1.4–6); the type that forbids it is owed by Specification 4, and here `Fragment` leaves these programs out.

## Common fragment of target 13

One fragment is fixed for the safety of accepted programs (B8.4) and its common witness (`B1-R09`): the
boot, entry and return of B1.6; finitely many contexts; source bodies that are finite sequences without
branching on `value`, `local`, `readV`, `write` of ordinary leaves, launch by value C5, observation C8,
and the end by the role of the context. Excluded: conditionals and repetitions of the source body,
calls other than the entry, closures, explicit recoverable errors, deferred actions, Atomic and
Synchronized leaves, mutexes, scoped parallel loops, handles. The checks, phases, cuts, waits,
interruptions, failures and other outcomes that the kept constructions impose are covered.

* **Represented**: the boot, the four forms and their sequence, their classes, the launch C5 and its transfer, the end of a non-initial context and the observation C8 as native requests, the events of the
  phases and their projection, the domains. The common witness, in the test modules: `launch_accepted`, with `launch_runs` and `launch_overtaken`; its handoffs are in order in the graphs of these executions.
* The composition, for each graph and each source: `composes`, on a larger fragment (`Fragment`): the forms of B2 to B7 that this register has, the calls, the closures, the errors, the deferred actions, the locks and the `Atomic` and `Synchronized` leaves are in it. `launch_whole` and `crossed_whole` are its instances on the common witness.

The forms of B2 are outside this fragment and add no source form to it. The rules of the forms that it keeps
are unchanged in the extended machine, and the executions of the test modules on these forms are the same,
with the same schedules, on both machines and with their interleavings.

A finite sequence bounds no wait. The common witness of B8.4 controls non-vacuity and replaces no
quantification on the fragment.

## Names of the specification without a predicate of the same name

The rows of Part IX use names of the campaign that they cite. Where the model has the object under another name:

* `LocalPres`: `LocalObligations` with `Accepted.local`. `PendingReject`: `Pending` in the class `reject`. `H3-Cover`: `Aim.Typed`. `GraphCover`: `Aim.Covers`. `EventSafe`: the same name. `VCoherent`: `Adequate`.
* `VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`: the four fields of `StoredInv`. `Avail`: `Available`. `ControlFrameCoherence`: `FrameCoherent`. `Flow0`: `Decls.Reached`.
* `ProviderOK`: `Supplier`, or `FragmentEntry` for the entry of a program. `Hyg`: `Plan.Tidy`. `H-dealloc`: a condition of each O13 (`FreePre`), never supposed at an allocation.
* `TermContract`: `Contracts.Discharges` and `Contracts.EndAdmissible`. `EndOK`: `EndsOK`. `dueOK`: `Outstanding` and `Guarded`. `elabTry`, `elabMatch`: `Trying.elaborate`, `Matching.elaborate`, with `try_match`. `wf`: `Description.Formed`.
* `PhaseFail`: the phases of `firstFailure`. `SpawnValPre`: the inherited one. `FreshAfter`: `later_never_above`. `RouteOneLink`: a false target, which `route_link` replaces.
* `desigDisc`, `witMatch`, `witMatchAll`, `edgeOrder`, `prepStable`, `destReserved`, `resultDisc`: checks of the campaign. No result here uses one: the designations come from the elaboration (`Demand.Designates`), and the witnesses from the requests (`needs_cover`, `Use.Agrees.right`).
* `PC`, `ObservedEffectsCovered`, `EffectHandoff`, `ValidityCorr`, `EndedCoherent`: P36 formulates them; see `B1-R07`, `B1-R08` and `B1-R10`. `Rec7`, `ObsRec`, `ObsBeh`: names of the campaign, and no predicate here.

The identifiers `A…`, `É-…` and `H…` name statements of that campaign. No result of this model relies on one of them. What a row asks to keep of them:

* A111, at the typed instance: `Enacted.prefixes`, on `Single`. A117: `displaces`, for the steps of one window and nothing more. A120 to A124: `storedInv_preserved`, `contentInv_step`, with `KInvCA`, `HeldAtLeaf`, `DDSound` and `HXfer` for premises. A145 to A147: no composition is taken from them; the loss of the contents alone, on which A147 rests, is no step (`erased_excluded`).
* A162, A163: no local rule is supposed sufficient, and a closing can be stuck (`never_lands`). A165: the slots are isolated by a premise (`Reserve`). A168 to A179, A193: `structured_order`, `closed_at_landing`, on their own domains. A180: `capacity_suffices`, a count of places.
* A189: replaced by `foreign_leaf`, `foreign_anchors`, `foreign_depends`, from the right that the frame has. É-1: `remitted_at`, `concurrent_results`. É-3: `FreePre`.

## Part IX cross-reference for v0.1

The register and the index below use the historical keys of
`control-flow-v0:specs/ERN_Control_Flow_Specification_v0.md`.
For `specs/ERN_Control_Flow_Specification_v0.1.md`, Part IX, use the
following cross-reference for the seven consolidated series.
Within each series, match rows by rank and identifier.

| v0 section | v0 table | Ranks | v0.1 destination | v0.1 table |
|---|---:|---|---|---:|
| B4.12 | 1 | 1–15 | B3.12.1 | 1 |
| B5.12.3 | 1 | 1–15 | B3.12.1 | 1 |
| B5.12.4 | 1 | 1–20 | B4.9 | 1 |
| B6.17.1 | 1 | 1–10 | B1-R01–10 | 1 |
| B6.17.1 | 2 | 1–9 | B2-R01–09 | 1 |
| B6.17.2 | 1 | 1–15 | B3.12.1 | 1 |
| B6.17.3 | 1 | 1–20 | B4.9 | 1 |

## Index of Part IX

The 24 tables, in the order of the specification, with their 393 rows. The key of a row is its section, its table, its rank and its identifier. "Own" means that the row has the entry of its identifier in this register. "Repeated" means that the requirement is that of another table, and the index says whether the text is the same; such a row
adds no duty, and a contribution that it adds is in the entry that is named. The receivers are in the heading of each entry, and the rest at its end.

* **B1-R01–10**, table 1, 10 rows. Own. 1 `B1-R01`; 2 `B1-R02`; 3 `B1-R03`; 4 `B1-R04`; 5 `B1-R05`; 6 `B1-R06`; 7 `B1-R07`; 8 `B1-R08`; 9 `B1-R09`; 10 `B1-R10`.
* **B2-R01–09**, table 1, 9 rows. Own. 1 `B2-R01`; 2 `B2-R02`; 3 `B2-R03`; 4 `B2-R04`; 5 `B2-R05`; 6 `B2-R06`; 7 `B2-R07`; 8 `B2-R08`; 9 `B2-R09`.
* **B3.12.1**, table 1, 15 rows. Own, under the title "Line". 1 `L1 / P26 / B1-R01 / B2-R01`; 2 `L2–L3 / F3`; 3 `L4 / F2`; 4 `L5 / F1`; 5 `B2-R03/H20`; 6 `B2-H16`; 7 `B2-H17 / A150/A160`; 8 `B2-R08 / EX-22`; 9 `B2-R02`; 10 `L6 / B1-R02`; 11 `L7 / B1-R03`; 12 `B1-R04/R05 / B2-R04/R05/R06`; 13 `L8 /
  B1-R06–08 / B2-R07/H19`; 14 `F3 / B1-R09/R10 / B2-R09`; 15 `L9 / P31/P35–37`.
* **B4.9**, table 1, 20 rows. Own. 1 `B4-O01`; 2 `B4-O02`; 3 `B4-O03`; 4 `B4-O04`; 5 `B4-O05`; 6 `B4-O06`; 7 `B4-O07`; 8 `B4-O08`; 9 `B4-O09`; 10 `B4-O10`; 11 `B4-O11`; 12 `B4-O12`; 13 `B4-O13`; 14 `B4-O14`; 15 `B4-O15`; 16 `B4-O16`; 17 `B4-O17`; 18 `B4-O18`; 19 `B4-O19`; 20 `B4-O20`.
* **B4.10.1**, table 1, 21 rows. Cases: the table `families` of `Ledger`. 1 `CF-T07`; 2 `CF-T08`; 3 `CF-T09`; 4 `CF-T10`; 5 `CF-T11`; 6 `CF-T12`; 7 `CF-T13`; 8 `CF-T14`; 9 `CF-T15`; 10 `CF-T40`; 11 `CF-T43`; 12 `CF-T44`; 13 `CF-T45`; 14 `CF-T47`; 15 `CF-T49`; 16 `CF-T52`; 17 `CF-T55`; 18 `CF-T56`;
  19 `CF-T57`; 20 `CF-T58`; 21 `CF-T59`.
* **B4.10.2**, table 1, 29 rows. Cases: the table `invocations` of `Ledger`. 1 `B4-T01`; 2 `B4-T02`; 3 `B4-T03`; 4 `B4-T04`; 5 `B4-T05`; 6 `B4-T06`; 7 `B4-T07`; 8 `B4-T08`; 9 `B4-T09`; 10 `B4-T10`; 11 `B4-T11`; 12 `B4-T12`; 13 `B4-T13`; 14 `B4-T14`; 15 `B4-T15`; 16 `B4-T16`; 17 `B4-T17`; 18
  `B4-T18`; 19 `B4-T19`; 20 `B4-T20`; 21 `B4-T21`; 22 `B4-T22`; 23 `B4-T23`; 24 `B4-T24`; 25 `B4-T25`; 26 `B4-T26`; 27 `B4-T27`; 28 `B4-T28`; 29 `B4-T29`.
* **B4.11**, table 1, 35 rows. Limits of the evidence for the duties of B4.9: each row has the entry of the duty that is named; "index" is this section. The names `A1` to `F7` are those of this table only. 1 `A1`: `B4-O05`; 2 `A2`: `B4-O03`, `B4-O06`; 3 `A3`: `B4-O06`; 4 `A4`: `B4-O10`; 5 `B1`:
  `B4-O01`, `B4-O02`, `B4-O14`; 6 `B2`: `B4-O01`; 7 `B3a`: `B4-O05`; 8 `B3b`: `B4-O05`; 9 `B4`: `B4-O05`; 10 `B5`: `B4-O02`, `B4-O03`; 11 `B6`: `B4-O03`; 12 `B7`: `B4-O15`; 13 `B8`: `B4-O05`, `B4-O16`; 14 `C1`: `B4-O04`; 15 `C2`: `B4-O04`, `B4-O16`; 16 `C3`: `B4-O07`; 17 `C4`: `B4-O08`, `B4-O09`; 18
  `D1`: `B4-O10`, `B4-O15`; 19 `D2`: `B4-O10`; 20 `D3`: `B4-O10`, `B4-O18`; 21 `D4`: `B4-O10`, `B4-O15`; 22 `D5`: `B4-O04`, `B4-O12`; 23 `D6`: `B4-O11`; 24 `E1`: `B4-O14`; 25 `E2`: `B4-O07`, `B4-O14`; 26 `E3`: `B4-O07`, `B4-O12`, `B4-O14`; 27 `E4`: `B4-O12`; 28 `E5`: `B4-O13`; 29 `F1`: `B4-O19`; 30
  `F2`: `B4-O19`, `B4-O20`; 31 `F3`: `B4-O19`; 32 `F4`: `B4-O13`; 33 `F5`: `B4-O13`; 34 `F6`: `B4-O13`; 35 `F7`: index.
* **B4.12**, table 1, 15 rows. Repeated: the rows of B3.12.1 with the same ranks, in other words. The entries are the lines, then "Lines of B4.12". 1 `L1 / P26 / B1-R01 / B2-R01`; 2 `L2–L3 / F3`; 3 `L4 / F2`; 4 `L5 / F1`; 5 `B2-R03/H20`; 6 `B2-H16`; 7 `B2-H17 / A150/A160`; 8 `B2-R08 / EX-22`; 9
  `B2-R02`; 10 `L6 / B1-R02`; 11 `L7 / B1-R03`; 12 `B1-R04/R05 / B2-R04/R05/R06`; 13 `L8 / B1-R06–08 / B2-R07/H19`; 14 `F3 / B1-R09/R10 / B2-R09`; 15 `L9 / P31/P35–37`.
* **B5.11**, table 1, 18 rows. Own, under the title "Row". 1 `A1`; 2 `A2`; 3 `A3`; 4 `B1`; 5 `B2`; 6 `B3`; 7 `B4`; 8 `C1`; 9 `C2`; 10 `C3`; 11 `D1`; 12 `D2`; 13 `D3`; 14 `E1`; 15 `E2`; 16 `E3`; 17 `F1`; 18 `F2`.
* **B5.11.4**, table 1, 3 rows. Limits of the evidence, for the rows of B5.11 that are named. 1 `elaborated_edge_fails_the_witness_correspondence`: `B1`; 2 `discipline_without_roles_admits_the_rejected_edge`: `B1`, `B2`; 3 `literal_plan_misnumbers_a_reservation_after_a_nested_production`: `C3`.
* **B5.11.4**, table 2, 5 rows. The same. 1 `witness_check_ignores_transfers_modes_and_footprints`: `B1`; 2 `delivery_label_does_not_establish_the_transfer`: `C1`, `D3`; 3 `preparation_ahead_of_the_read_passes_the_order_check`: `C1`; 4 `destination_check_depends_on_the_numbering_of_authorities`:
  `D3`; 5 `deallocation_authority_is_read_as_a_designation`: `B1`.
* **B5.12.1**, table 1, 10 rows. Cases: `families` of `Ledger`. 1 `CF-T06`; 2 `CF-T15`; 3 `CF-T16`; 4 `CF-T17`; 5 `CF-T18`; 6 `CF-T37`; 7 `CF-T38`; 8 `CF-T39`; 9 `CF-T60`; 10 `CF-T61`.
* **B5.12.2**, table 1, 20 rows. Cases: the table `cleanups` of `Ledger`. 1 `B5-T01`; 2 `B5-T02`; 3 `B5-T03`; 4 `B5-T04`; 5 `B5-T05`; 6 `B5-T06`; 7 `B5-T07`; 8 `B5-T08`; 9 `B5-T09`; 10 `B5-T10`; 11 `B5-T11`; 12 `B5-T12`; 13 `B5-T13`; 14 `B5-T14`; 15 `B5-T15`; 16 `B5-T16`; 17 `B5-T17`; 18 `B5-T18`;
  19 `B5-T19`; 20 `B5-T20`.
* **B5.12.3**, table 1, 15 rows. Repeated: the text of B4.12, word for word, with the contribution of B5: "Rows of B5.12.3 and B5.12.4". 1 `L1 / P26 / B1-R01 / B2-R01`; 2 `L2–L3 / F3`; 3 `L4 / F2`; 4 `L5 / F1`; 5 `B2-R03/H20`; 6 `B2-H16`; 7 `B2-H17 / A150/A160`; 8 `B2-R08 / EX-22`; 9 `B2-R02`; 10
  `L6 / B1-R02`; 11 `L7 / B1-R03`; 12 `B1-R04/R05 / B2-R04/R05/R06`; 13 `L8 / B1-R06–08 / B2-R07/H19`; 14 `F3 / B1-R09/R10 / B2-R09`; 15 `L9 / P31/P35–37`.
* **B5.12.4**, table 1, 20 rows. Repeated: the text of B4.9, word for word, with the contribution of B5: "Rows of B5.12.3 and B5.12.4". 1 `B4-O01`; 2 `B4-O02`; 3 `B4-O03`; 4 `B4-O04`; 5 `B4-O05`; 6 `B4-O06`; 7 `B4-O07`; 8 `B4-O08`; 9 `B4-O09`; 10 `B4-O10`; 11 `B4-O11`; 12 `B4-O12`; 13 `B4-O13`; 14
  `B4-O14`; 15 `B4-O15`; 16 `B4-O16`; 17 `B4-O17`; 18 `B4-O18`; 19 `B4-O19`; 20 `B4-O20`.
* **B6.17.1**, table 1, 10 rows. Repeated: the rows of B1-R01–10, in other words. 1 `B1-R01`; 2 `B1-R02`; 3 `B1-R03`; 4 `B1-R04`; 5 `B1-R05`; 6 `B1-R06`; 7 `B1-R07`; 8 `B1-R08`; 9 `B1-R09`; 10 `B1-R10`.
* **B6.17.1**, table 2, 9 rows. Repeated: the rows of B2-R01–09, word for word. 1 `B2-R01`; 2 `B2-R02`; 3 `B2-R03`; 4 `B2-R04`; 5 `B2-R05`; 6 `B2-R06`; 7 `B2-R07`; 8 `B2-R08`; 9 `B2-R09`.
* **B6.17.2**, table 1, 15 rows. Repeated: the text of B4.12 and the contribution of B5.12.3, word for word, with the contribution of B6: "Rows of B6.17.1 to B6.17.4". 1 `L1 / P26 / B1-R01 / B2-R01`; 2 `L2–L3 / F3`; 3 `L4 / F2`; 4 `L5 / F1`; 5 `B2-R03/H20`; 6 `B2-H16`; 7 `B2-H17 / A150/A160`; 8
  `B2-R08 / EX-22`; 9 `B2-R02`; 10 `L6 / B1-R02`; 11 `L7 / B1-R03`; 12 `B1-R04/R05 / B2-R04/R05/R06`; 13 `L8 / B1-R06–08 / B2-R07/H19`; 14 `F3 / B1-R09/R10 / B2-R09`; 15 `L9 / P31/P35–37`.
* **B6.17.3**, table 1, 20 rows. Repeated: the text of B4.9 and the contribution of B5.12.4, word for word, with the contribution of B6: "Rows of B6.17.1 to B6.17.4". 1 `B4-O01`; 2 `B4-O02`; 3 `B4-O03`; 4 `B4-O04`; 5 `B4-O05`; 6 `B4-O06`; 7 `B4-O07`; 8 `B4-O08`; 9 `B4-O09`; 10 `B4-O10`; 11 `B4-O11`;
  12 `B4-O12`; 13 `B4-O13`; 14 `B4-O14`; 15 `B4-O15`; 16 `B4-O16`; 17 `B4-O17`; 18 `B4-O18`; 19 `B4-O19`; 20 `B4-O20`.
* **B6.17.5**, table 1, 6 rows. The entry "Conclusions of B6.17.5"; with several contexts, `F11.3`. 1 `StorageEnded`; 2 `NoInvalidSurvivor`; 3 `TerminationObligationsSatisfied`; 4 `DeferredActionsResolved`; 5 `BindingsClosed`; 6 `ContinuationReady`.
* **B6.18**, table 1, 30 rows. Own, under the title "Task" of B6.18. 1 `A1`; 2 `A2`; 3 `A3`; 4 `A4`; 5 `A5`; 6 `B1`; 7 `B2`; 8 `B3`; 9 `B4`; 10 `B5`; 11 `C1`; 12 `C2`; 13 `C3`; 14 `C4`; 15 `C5`; 16 `C6`; 17 `D1`; 18 `D2`; 19 `D3`; 20 `D4`; 21 `D5`; 22 `D6`; 23 `E1`; 24 `E2`; 25 `E3`; 26 `E4`; 27
  `E5`; 28 `F1`; 29 `F2`; 30 `F3`.
* **B6.18.6**, table 1, 28 rows. Each question has the entries of the tasks that the specification gives it. 1 `B6-O01`: `A1`; 2 `B6-O02`: `E4`; 3 `B6-O03`: `A1`; 4 `B6-O04`: `A1`, `A3`; 5 `B6-O05`: `A3`, `C4`, `C6`; 6 `B6-O06`: `A2`, `A3`; 7 `B6-O07`: `C6`; 8 `B6-O08`: `A2`, `A5`; 9 `B6-O09`: `A4`;
  10 `B6-O10`: `F1`, `F2`; 11 `B6-O11`: `B2`, `C4`; 12 `B6-O12`: `B1`, `B2`, `B4`; 13 `B6-O13`: `B1`, `B5`; 14 `B6-O14`: `B4`; 15 `B6-O15`: `B3`, `D1`; 16 `B6-O16`: `B2`, `D3`; 17 `B6-O17`: `C5`; 18 `B6-O18`: `C1`, `C2`; 19 `B6-O19`: `E1`; 20 `B6-O20`: `E2`, `E3`; 21 `B6-O21`: `B5`, `E5`; 22
  `B6-O22`: `E4`; 23 `B6-O23`: `D3`, `D4`; 24 `B6-O24`: `D5`; 25 `B6-O25`: `A5`, `F2`; 26 `B6-O26`: `F3`; 27 `B6-O27`: `F3`; 28 `B6-O28`: `F1`.
* **B7.41**, table 1, 6 rows. The entry "Rows of B7.41", then the tasks that it names. 1 `B1-R06–08`; 2 `B2-R07`; 3 `B3.12.1`; 4 `B4.9–11`; 5 `B5.11`; 6 `B6.15, B6.17–18`.
* **B7.47**, table 1, 24 rows. Own, under the title "Task" of B7.47. 1 `F8.1`; 2 `F8.2`; 3 `F8.3`; 4 `F8.4`; 5 `F8.5`; 6 `F8.6`; 7 `F8.7`; 8 `F8.8`; 9 `F9.1`; 10 `F9.2`; 11 `F9.3`; 12 `F9.4`; 13 `F9.5`; 14 `F9.6`; 15 `F10.1`; 16 `F10.2`; 17 `F10.3`; 18 `F10.4`; 19 `F10.5`; 20 `F11.1`; 21 `F11.2`; 22
  `F11.3`; 23 `F11.4`; 24 `F11.5`.
-/
