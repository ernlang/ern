# Formalization design

Decisions for the Lean formalization. They govern how to formalize, never what ERN means: semantics comes only from `specs/`. Agents follow them. A design question not settled here is proposed in the report, never decided silently.

## Goal

Check that the spec's rules deliver what ERN promises. A rule that cannot be formalized or proven as written is a result: report it with the failing goal, never work around it.

Three results stay distinct: the formal model of the rules, the theorems proven about that model, and later the correctness of the compiler against it. This formalization covers the first two.

## Architecture

The formalization uses two permanent, complementary models linked
by a refinement theorem.

This is an architectural decision about formalization, not a
normative decision about ERN semantics. Both models must faithfully
represent the validated specifications.

If a specification cannot be represented faithfully, the mismatch
must be reported. Any necessary change to the formalization
architecture requires an explicit revision of this document.

1. **Abstract model.** Memory is a set of places: variables and field paths (`p.right`). Gives the semantics of safe code. States what safe code may assume about memory.
2. **Concrete model.** Memory is byte-addressed allocations. Gives the semantics of safe and unsafe code. Parameterized by a layout interface, never by a fixed layout.
3. **Refinement theorem.** Links the two models. It is the formal statement of ERN's safety promise.

## Concrete memory

- Bytes are abstract: each byte carries its initialization state and, when it belongs to a pointer, its provenance. Address and provenance are distinct.
- The concrete model represents every distinction the spec's rules rely on, including storage shared by several places.

## Layout interface

- Size, alignment and position of each component of a type are abstract functions.
- Their guarantees (in bounds, non-overlapping where the spec requires it, aligned) are hypotheses carried as structure fields or typeclass assumptions, never Lean `axiom`s.
- The interface contains only guarantees that some spec rule needs. Each hypothesis cites the rule that requires it.
- Non-vacuity: whenever the interface changes, a layout satisfying it is exhibited and proven. An unsatisfiable interface would make every refinement result empty.
- Realizability for every admissible target and instance is an obligation of the charter's ABI and layout step. It stays recorded as open until that step discharges it.

## Main theorems

- **Observable behaviors** are defined explicitly: termination with its observable result, trap, undefined behavior, divergence. Refinement compares concrete behaviors projected onto abstract observations.
- **Abstract safety.** A program accepted by the static rules has no undefined behavior in the abstract model.
- **Refinement.** For every layout satisfying the interface: if each unsafe region satisfies its contract, every observable behavior of an accepted program in the concrete model projects to a behavior of the abstract model. Concrete safety follows from abstract safety.
- **Unsafe contracts.** A contract is an entry condition and an exit condition relating the two models. From any state satisfying the entry condition, no execution of the region reaches undefined behavior, and every non-trap exit satisfies the exit condition. A trap is terminal: it runs no cleanup and is compared as an observable behavior. The relation between the models implies the entry condition of any region reachable from safe code; a stronger entry condition must be established by the unsafe code that enters the region. Intermediate states may break the relation, since in sequential execution no other code observes them. Under concurrency, other contexts observe shared state during the region, and the form above is not enough. A concurrent contract has five parts:

  - Entry condition. As above, including the authorities the region needs.
  - Rely. The interference the region tolerates from other contexts. It never
    assumes that another context stops running.
  - Guarantee. At every intermediate state, the invariants and the relation
    between the models on which other contexts may rely remain valid for
    every part of the state they can observe. A temporary departure from the
    relation is permitted only for storage for which the region establishes
    exclusive authority and physical non-observability by other contexts
    throughout the departure, under its rely and event conditions. The
    relation and the invariants are restored before that storage is
    published, transferred, made externally accessible, or ceases to be
    exclusively controlled. No temporary departure invalidates a global
    invariant on which another context relies.
  - Event condition. The accesses, memory orders, synchronizations and
    storage-validity events of the region satisfy the event rules of the
    concurrency spec.
  - Exit condition. As above, on every exit the contract announces, defined
    failures included.

  Non-observability is a property of events, not of one state. The departure
  and the restoration are represented by events, or by explicitly mapped cuts
  of the event graph, before their order is stated: every access of another
  context to that storage is ordered by `hb` before the departure or after the
  restoration. An abstract state transition or an exclusive authority alone is
  not evidence of that order.

  A safe abstraction establishes these parts itself, for every interference its
  environment may produce. It never passes them on to its safe callers. The
  contract is a proof method: it adds no rule to any spec. What a trap in one
  context means for the other contexts belongs to the control flow spec; no
  theorem of milestone 4 depends on it.
- **Scope.** Every theorem states the language fragment it covers. A theorem on a fragment supports no claim about the whole language; sequential safety implies nothing about concurrent safety.

## Construction order

1. Control flow infrastructure: abstract syntax and operational semantics of control constructs. No safety theorem yet: the control flow spec's preservation rule depends on the memory and concurrency models.
2. Memory model, safe part, on the abstract model. Abstract safety for the sequential fragment.
3. Concrete model, layout interface and refinement for the sequential fragment. The memory model counts as verified for that fragment only once refinement is proven.
4. Concurrency model: extends both models and the refinement.
5. IR dialect, once its dependencies are formalized.

The control flow model is built after milestone 4, as the control flow
milestone: resolved constructs, plans, judgments, and their relation to the
memory and concurrency models. It has no number. The list above is unchanged
and milestone 5 remains the IR dialect.

The semantic style and target theorems of milestone 4 and of the control flow
milestone are set out below. The style and target theorems of milestone 5 must
be decided through an explicit revision of this document before milestone 5
begins.

## Milestone 4: concurrency model

Source: the concurrency model specification in `specs/`. Clause numbers and
obligation labels below are its own.

### Semantic style

- **Three objects stay distinct**: the abstract step relation, the execution
  events with their relations, and the correspondence between the two. None is
  obtained from another by convention.
- **Place in the architecture.** The step relation extends the abstract model.
  Its realization extends the concrete model. The event graph is a third,
  declarative object, added to the architecture by this section.
- **Abstract steps.** A labelled step relation over the concurrent state and
  the library states, interleaved nondeterministically. Library states stay
  outside the concurrent kernel state (C2, C12). Outcomes are those of the
  memory model (§58), unchanged. A legal request that is not enabled has no
  outcome (C8, C16): enabledness is a separate predicate, never an added
  outcome.
- **Events.** An axiomatic graph: events with `po`, `rf`, `mo` and `sw`, and
  `hb` derived from them (C26–C33). The consistency predicate is the
  conjunction defined by C34. Definitions hold for any number of contexts and
  of atomic units.
- **Correspondence.** A successful step corresponds to one or more events. An
  event may correspond to no successful step: an attempt that is rejected or
  not enabled may still perform physical accesses (C8, C16, C26, C39). The
  absence of an `ok` step never implies the absence of events.
- **One event per step** is a proof fragment, never the semantics of C26–C29.
  Every theorem that relies on it carries it as a hypothesis.

### Scope of proofs

- Scope (Main theorems) applies in full. A property proven for one atomic
  unit, for one event per step or for runs from the initial state keeps that
  restriction in its statement.
- Witness traces and witness graphs establish non-vacuity. They never replace
  a general proof.
- Results of external bounded tools are evidence kept in reports, outside the
  formalization.
- The memory model formalization is extended, not modified. It does not
  represent the discipline condition of the shared write (memory model
  §68.3). A theorem relative to that formalization alone does not discharge
  directional conservativity against §68.3. The missing correspondence
  between the two shared-discipline contracts is recorded as an outstanding
  obligation; a statement that needs it carries it as an explicit premise.
  No change to the frozen specification or to its formalization is
  authorized by this milestone.

### Target theorems

Each is proven on its declared fragment.

1. Sequential conservativity (C24).
2. Preservation of concurrent well-formedness and of the synchronization
   invariants by every transition, by-value `spawn` included (C5, C20–C23).
3. Frame ancestry under reparenting (C3, C6, C7).
4. Soundness of the synchronization contract and exclusivity of grants
   (C14, C21, C25).
5. Synchronized administration and the uniqueness guard on administration
   identities (C13, C19).
6. Coverage of the rights read under encapsulation (C22).
7. Outcomes: rejection and enabledness of `join` and `acquire`; rejection of
   `unlock` and of recovery (C8, C16–C18).
8. Atomic operations as step cases, with preservation extended to them
   (C37, C39).
9. Refinement at the grain of abstract steps: the memory model refinement
   extended to the concurrent machine (C50). The correspondence of physical
   events is not part of it.
10. General lemmas of the event model; the pure-authority-marker `po`/`hb`
    erasure property under its explicit premises (C29); non-vacuity of each
    conjunct of the consistency predicate (C30–C34). On the explicitly
    stated common fence-free atomic-event fragment, the inclusion of
    RC11-consistent executions in ERN-admissible executions is proven or
    refuted (C34, `OB-C23`, `OB-C26`). The statement gives the event mapping
    and the alignment of `rf`, `mo`, initial writes, RMW and failed-CAS
    events, and memory orders. No inclusion or equivalence is assumed as an
    axiom.
11. Legality of shared-discipline operations and of memory orders;
    directional conservativity of shared writes (C35–C42).
12. Handoff: L1 and L2 as stated by C45, the position of the loss marker in
    the abstract trace, and exclusion of a race by an ordered handoff
    (C43–C46).
13. Reference protocols: ordering by `spawn`, completion and `join`; lock
    order, with its conditions on intervening acquisitions, on recovery and
    on the stability of the controller leaf stated in the theorem;
    correspondence with the reference controller graph (C47–C49).
14. Lifetime ordering and the conditional composition theorem, proven by
    cases on the conflicting pair: ordinary storage; two atomic accesses;
    atomic storage with an ordinary access; confined storage; synchronized
    storage with an exclusive writer; synchronized storage under shared
    observation, where the order is a premise of the safe trace; distinct
    storage identities reusing bytes (C51, C52).

### Exported obligations

The exported obligations are not discharged by this milestone. Each obligation
remains recorded as open in the formalization, with its clause, label, and
applicable parts, as follows:

- **Stated:** The applicable part is expressed by an identifiable Lean
  predicate or hypothesis. The theorems relying on it carry it as a
  hypothesis, and the corresponding documentation cites the obligation's
  clause and label.
- **Documented:** The relevant object is represented in the model, but no Lean
  predicate or hypothesis states the applicable part as a contract.
- **Out of scope:** The object required to state the applicable part is not
  represented in this milestone.

An obligation may have multiple parts with different statuses. Each part must
be identified by the requirement it covers. A proof of an explicitly
identified abstract property may be recorded as a result, but it does not
discharge the exported obligation or establish its unrepresented
implementation requirements.

All exported obligations remain open regardless of the status or proofs of
their individual parts. Documentation alone is not a formal contract.

- physical realization of the reference mutex: controller accesses, failed
  attempts, recovery publication (`OB-C05`);
- typing of transferable and shareable values, enforcement of the safe
  interfaces, by-value passing conventions, external contexts (`OB-C07` to
  `OB-C10`);
- concrete realization under the memory model's representation obligations,
  beyond the grain of abstract steps (`OB-C12`);
- physical classification of pure-authority markers, projection of
  storage-validity events, and complete physical-access/event
  correspondence; the abstract erasure property itself is an internal proof
  target (C29, `OB-C19`, `OB-C20`);
- target compilation, the no-thin-air requirement included (`OB-C22`,
  `OB-C27`);
- soundness of safe programs (`OB-C24`);
- enforcement by the safe interfaces of the authority premises inventoried
  by theorem 6, and physical coverage of recovery (`OB-C28`);
- layout and ABI.

### Obligation labels

| Theorem | Labels |
|---|---|
| 2 | `OB-C14` |
| 3 | `OB-C13` |
| 4 | `OB-C15` |
| 5 | `OB-C16` |
| 6 | `OB-C28`, abstract part |
| 8 | `OB-C03` |
| 9 | `OB-C12`, abstract part |
| 10 | `OB-C01`, `OB-C02`, `OB-C19` abstract part, `OB-C23`, `OB-C26` |
| 11 | `OB-C03`, `OB-C21` |
| 12 | `OB-C17`, `OB-C18`, `OB-C25` |
| 13 | `OB-C04`, `OB-C05` abstract part, `OB-C11` |
| 14 | `OB-C06` |
| exported | `OB-C05`, `OB-C07` to `OB-C10`, `OB-C12`, `OB-C19`, `OB-C20`, `OB-C22`, `OB-C24`, `OB-C27`, `OB-C28` |

Theorems 1 and 7 carry no label: their statements are clauses of the spec.
Theorem 11 discharges `OB-C21` only relative to the present memory model
formalization; its bridge to §68.3 stays outstanding (Scope of proofs).

### Completion

Milestone 4 is complete when:

- every target theorem is proven on its declared fragment;
- Every exported obligation remains recorded as open in the formalization,
  with its clause, label, and the status of each applicable part. A part is
  classified as stated only when an identifiable Lean predicate or hypothesis
  expresses its contract, the theorems relying on that contract carry it as a
  hypothesis, and its documentation cites the clause and label. Documented and
  out-of-scope parts remain explicitly identified as not formally stated.
  Proofs of abstract properties do not discharge their exported implementation
  obligations.
- every limit is listed in the report;
- the adversarial corpus is replayed against the reconstructed modules.

A rule that cannot be formalized or proven as written stops the work and is
reported (Goal). It is never worked around.

## Control flow milestone

Source: the control flow specification in `specs/`. Clause identifiers and
obligation labels below are its own.

### Semantic style

- **The kernel is extended, never modified.** A request of a plan is checked
  by the step relations of the memory and concurrency models. No inherited
  outcome is redefined.
- **Three judgments stay distinct** (B1.7): elaboration of a construction
  into its designated plan; the judgment of a plan, giving its exits and
  outstanding obligations; acceptance of the whole program. A legal kernel
  script, a successful elaboration or a locally admitted launch is not
  acceptance. The judgment is distinct from any decision procedure (B3.1.2).
- **Five execution domains stay distinct** (B1.8): raw pre-executions,
  consistent executions, typed pre-executions, typed executions and
  value-justified executions. The local progress domains contain waits, cuts
  and pending rejections. An illegal demand is visible without a successful
  transition.
- **Four grains of execution stay distinct** (B8.3): the kernel step, the
  encapsulated step, the private prefix of a protocol, and its public
  projection, including when no public success exists. A disabled request is
  not a rejection. A legal wait or a failed attempt may perform accesses.
- **History, graph and values stay distinct** (B8.3): the producing history,
  the event graph, the correspondence in both directions, the justification
  of values and the physical realization. A producing phase yields zero, one
  or several events. The one-event-per-step correspondence of milestone 4 is
  reused only by a statement that restricts itself to it.
- **External contracts are parameters** (B8.4, B8.7): type, host, library
  and realization contracts are explicit hypotheses. None restates the
  safety of the program or the success of its requests. A check that the
  specification requires at each use is owed by this milestone and is never
  a hypothesis.

### Scope of proofs

- Scope (Main theorems) and the scope rules of milestone 4 apply.
- Each target states its fragment. Before proof work, specify its domain,
  premises, exclusions and proposed witnesses. Establish non-vacuity at
  the level of the claim. Exhibit an accepted program for a claim about
  accepted programs, a reachable instance for a claim about executions,
  and the corresponding valid argument for a proof-condition contrast.
  For each rejection, check the positive twin and all earlier premises
  on both branches. A witness never replaces a quantified proof.
- A result on a fragment does not close the general obligation. A status
  reported by an exploratory campaign is not a result of this milestone.
- A target fixed here is not weakened afterwards. A target that resists
  proof stops the work on it and its exact goal is reported.
- Three situations are kept apart: a counterexample sought against a
  conjecture the specification already refutes, which succeeds as a test; a
  failed proof; and a contradiction between rules, which returns to design.

### Target theorems

Each is proven on its declared fragment.

1. Sequential conservativity (B8.5): both directions of C24 for O1–O16 on
   corresponding single-context states, including histories that had other
   contexts; a pure control step projects without a kernel request; a
   compound action has its own simulation; O17–O19 stay under their library
   invariants. For the shared write under the additional concurrent
   contract, the directional projection with its separating witness. The
   premises of theorem 1 of milestone 4 are reused as stated.
2. Preservation and next demand (B8.4, point 1). Under the acceptance
   and contract premises of B8.4, prove preservation of the applicable
   invariants and legality of each actual next demand on all of D(P),
   including partial prefixes, waits and interference.
3. Path judgment (B3.6). Prove soundness for the exact kernel queries of
   the fragment, including joins, loops and checked annotations. Derive
   absence of PendingReject under the applicable entry conditions and
   discharge of the plan's obligations, and connect this result to
   SafeAccepted. Finite fact domains do not bound path length.
4. Placement of ends (B3.1.1, B3.5). For fixed Γ and G0 prove designation
   independent of forward legality, with formation failure or a unique
   plan up to the permitted equivalences. On verified paths establish
   coverage of inserted demands, actual joint effects, uniqueness,
   legality and validity of the placed ends. Exercise both corrections
   of B3.5.5. No general observational equivalence is claimed.
5. Invocation entry (B4.4, B4.5): textual-order evaluation with
   reservations; protection at entry; effective mode against actual
   exercise; both Q7 configurations; early ends.
6. Result delivery (B4.6, B4.7): preparation, closure, delivery, exit and
   re-anchoring to the first surviving active origin. Completeness of
   witnesses, isolation, public effects and `OB-C07` eligibility are
   separate statements. Exclusions of use follow from an independently
   justified correspondence of witnesses, never from the success of the
   kernel steps (B4.6.2).
7. Interruption and cleanup (B5.5, B5.6, B5.9): withdrawal of abandoned
   reservations; selection and progression of deferred actions in reverse
   registration order; terminal cut without fictitious cleanup; effects
   already acquired are kept (B8.2.1).
8. Callable values (B6.3–B6.15): interrupted construction, movement,
   repeated invocation, consumption, escape, substitution and transmission,
   as separate statements.
9. By-value launch (B7.3–B7.8, B8.3): a relational refinement with a single
   public success, failure before commitment, withdrawal, and a cut prefix
   after commitment.
10. Ancestry and movement (B7.30–B7.33): the counterexamples on the
    internal domain, and the two filters of B7.33 connected to the judgment.
    F9.a, F9.b, F9.c and F9.d stay separate. F9.c is never assumed at
    admission.
11. Events (B7.23–B7.29, B8.3): coverage and order over producers actually
    reached, including an attempt or a phase without public success, and
    the publication of a construction.
12. Waiting and cancellation (B7.14–B7.18): interruption before commitment,
    a request during the committed zone, continuations, losses and residual
    obligations.
13. Conditional composition (B8.4). Prove the composition on a named,
    inhabited fragment, with the quantifiers of B8.4 restricted to that
    fragment. From SafeAccepted and independently established contracts,
    under the explicitly stated intermediate premises, derive both the
    local conclusion on all of D(P), including prefixes without a graph
    extension, and SafeConcurrentTrace on all of Exec_type(P). Neither
    conclusion may be assumed. No premise asserts LocalObligations, the
    absence of PendingReject, event safety or SafeConcurrentTrace, for
    the fragment or for a part of it. No generator filters executions by
    a property to be proved.

    Identify the six B8.4 stages and their dependencies. Prove the links
    used in the composition. Record each unproved intermediate obligation
    used as a premise with its exact statement, domain and receiver.
    A premise cannot replace a required use-site check or another target
    on its declared fragment. Establish event safety independently of
    VCoherent and without restricting to Exec_val. Keep actual coverage,
    realization through first danger and the C52 premises explicit.
    No unconditional realization or DRF claim follows.

    Separately exhibit the common B1-R09 instance of the composition,
    with its interference variants and negative control (B8.4).

The compatibility boundary (B8.6) has no target theorem. Its three cases
are exercised at their compatibility level and the boundary is documented.

### Obligations

Part IX of the specification assigns obligations by identifier. Each row is
split by conclusion and by receiver. For each part the formalization
records:

- the clause, the part, and who owes it: this specification, the kernel, a
  later specification or the realization;
- the representation of its applicable contract, with the three statuses
  defined for milestone 4. An out-of-scope part names the missing object;
- the target, if any, its fragment, quantifiers, independent premises
  and exclusions;
- the result (general proof, conditional proof on a fragment,
  counterexample, test or open work), the remaining obligation, its
  receiver and where each internal dependency is taken up.

Use the milestone 4 statuses for contract representation only. Track
internal proof targets separately. A proof of an abstract part does
not discharge the remaining exported contract.

A part owed by this specification whose object is not represented remains
owed by this specification. A responsibility of another specification may
be stated in the model. An inherited obligation keeps its original domain.
The labels `OB-C09`, `OB-C14`, `OB-C19`, `OB-C20` and `OB-C24` stay separate
(B8.3). Every part that is not proven remains recorded as open.

### Reference validation

Part X of the specification imposes three duties (D.8.1). For each, the
report gives the path from the case or declaration to its clause, the
reference definitions, the test or theorem, and the result. For the
external declarations, the comparison record keeps the external name and
signature, the adaptations, the commands, the toolchain, the dependencies,
the trust assumptions and the axiom check. A historical predicate and a
corrected rule are kept distinct. A check that cannot be run stays
outstanding.

### Completion

The control flow milestone is complete when:

- every target theorem is proven on the fragment declared in its statement,
  with non-vacuity established as Scope of proofs requires;
- every row of Part IX is recorded with the fields above;
- the three duties of Part X are carried out with their traces;
- the permanent cases of Appendix C and the pairs of C.1 are replayed
  against the reconstructed modules;
- every limit is listed in the report.

A rule that cannot be formalized or proven as written stops the work and is
reported (Goal). It is never worked around.

## Type System

### Working source and scope

Use one progressive reference for Specification 4. Keep the existing construction order and the requirements of the control flow milestone in force for their respective domains.

Use the stabilized English candidate in `specs/` on the designated Specification 4 reference branch and the exact specifications it cites. The candidate header must identify the working version, its restricted use as the source for authorized reference work, and its status as a candidate awaiting owner validation. Placement in `specs/` on that branch does not confer validation, freeze or permission to merge. Record the source commit, clause digests and clauses stabilized for the assigned work. A brief identifies clauses and targets. It cannot supply missing semantics. Report a discrepancy with the source before encoding the affected rule. Keep the candidate off `main` until owner validation. Validation, freeze and merge remain separate owner decisions.

Only work within the authorized block and brief. Before stabilization, a separately authorized probe may exercise a precise question against existing definitions. Record the source version, question, inputs, command and result. Keep probes separate from reference proofs. They introduce no replacement semantics or exploratory development line.

### Semantic style

Represent resolved declarations, their properties and the typing judgment independently of concrete syntax and physical layout. Use a relation for typing. If a checking procedure is provided, state and prove its connection to the relation for the claimed domain. Separate soundness from any completeness or decision claim. Keep a failure of the proof procedure distinct from a language verdict.

Preserve the abstract and concrete memory models, their refinement, the operations of the concurrent model, the event graph and the control flow reference. Identify each interface used, the data it receives, the laws required of those data and the checks that remain at each use. Prove satisfaction from independently justified definitions and supplier contracts. Keep the quantifiers and exclusions of each inherited result. An inherited assumption cannot authorize a program.

For each required extension of a layout or representation interface, identify the missing guarantee, its source clause and receiver. Give a proved instance and show how the extension relates to the old projection wherever it is used. Record target-wide realizability under Specifications 8 and 11 for their parts. Keep the correctness of a future compiler separate from the correctness of the reference.

### Targets and proof domains

Before attempting a proof, fix the exact conclusion, domain, quantifiers, independent premises, exclusions, dependencies and non-vacuity witnesses. Identify the suppliers and the representation for which the result is claimed. Exhibit compatible instances of the premises together. Where a claim concerns a program, exhibit a program that reaches the relevant operation under those premises. For a law on arbitrary arguments, supply arguments in that domain. Do not silently restrict the law to reachable arguments.

For the first block, record each inherited satisfaction target separately. For a base plan, declarations `Γ`, base rules `G` and designated plan `d`, the declaration target is `(G.on Γ d).Declares Θ d`. Account for the correspondence of positions, including inserted ends. Keep the original quantifiers of `Contracts.ty_law`, `EvenEnds`, `ByContents`, `ReservationsEnd` and `ObsInhabited` for each machine in scope. Identify the uses of each field and the additional representation and use-site obligations. Report any mismatch before claiming the affected result.

Require three additional declaration checks as proof targets. For every position whose reindexed `settles` entry is `some true`, justify the resource contract's `Θ.Discharges` on every represented successful operation for each outstanding responsibility whose overwrite relies on that declaration. Relate the claim to the actual operation, its pre-state, post-state and carrier. Establish the additional conditions of `Rec.Discharges` wherever that result is used. For each positive `Decls.residual` entry, prove that the resolved holder path has the published residual permission in its enclosing contracts. Establish the required representation and post-release properties at the corresponding uses. For each positive `Decls.valued` entry, prove that the enclosing type contract declares this place independently endable, that its end kills no owned storage and abandons no obligation, and that it preserves every declared invariant still required. No flag is its own justification.

Cite the applicable Specification 4 clauses and the declarations used in the control flow reference. Record the scope for leaf indices, providers, stored designations and the chosen judgment. Keep examples of individual operation traces separate from accepted programs. Fix later blocks’ targets under their own authorized briefs.

Do not assume the judgment to be established, the legality of all uses to be checked, a favorable execution, or a supplier guarantee whose derivation is itself the target. No execution generator may discard cases by the conclusion being proved. Record the precise dependency when a composition uses a conditional result. Keep an extension of the model distinct from a change of language semantics.

### Traceability and change control

Keep the English specification self-contained. Record evidence in `formal/Ern/TypeSystem/Obligations.lean`, in the build. Keep the single English EX register in `docs/` separate from the proof record. Preserve historical identifiers, owners, contributions and domains. Verify the source of the register before any authorized migration. A historical snapshot alone cannot establish current status.

For each conclusion and receiver, record the source and clause digest, representation, definitions, target, fragment, assumptions, dependencies, witnesses, result and remaining work. Use the milestone 4 representation labels only for representation. Track proof results independently as general proof, conditional proof on a stated fragment, counterexample, test or open work. Name the missing object for an unrepresented part. Record its owner even when it remains internal. No evidence record may add a permission or remove a requirement.

Preserve the exact bytes used for each encoded clause. Assemble from those bytes. Account for every difference, including editorial changes, moves, headings and cross-references. Review the encoding of every changed clause again. Re-encode affected content or give an explicit correspondence argument for an unchanged model. Mark dependent results for review, including indirect consumers of assumptions, interfaces and domain changes. Retain the former expected results and replay affected witnesses.

If the source is ambiguous, contradictory or silent on a required verdict, cite the passage and a discriminating case and suspend that point. If a proof is stuck, preserve its statement and dependencies and report the exact goal. Distinguish a counterexample from an unfinished proof. Obtain the required decision before changing the source, target or representation in a way that changes behavior or acceptance.

### Revision of an inherited premise

A mismatch between an inherited proof premise and an independently required result must be recorded before any proposed revision. State the old and proposed formulas with their original domains and quantifiers, give a discriminating example and establish the implication directions or their failure. Identify every direct consumer and the dependent results. Obtain a specific mandate before changing or replacing a declaration. Prefer a separate result over the required interface when it leaves the inherited reference intact. No change to a frozen specification or an existing theorem follows from this procedure.

Under an authorized revision, reconstruct each affected argument with the original conclusion, domain and independent assumptions other than the identified premise change. Establish every new intermediate fact from the available hypotheses. Check the original witnesses and the distinguishing cases. Retain the former results with their scopes. Report separately the satisfaction of the original premise and that of any proposed replacement. Never use a weaker premise as evidence that the stronger one was met. Never change a statement or dependency to clear a failing proof.

### Validation and completion

For each rejection, exhibit the successful prefix, the first discriminating check and a positive counterpart reaching the same check. A test of a proof condition needs a valid counterpart at that level. Record separately the source judgment, execution, contract law, representation and realization results that actually apply. Test runs, finite bounds and exhaustion of interpreter fuel do not establish an unbounded claim.

For every authorized implementation increment, include all Lean files under `formal/` in the build target. From `formal/` run `lake build` and the forbidden-declarations check in `AGENTS.md`. Require a successful build and no output from the check. For every completed theorem inspect `#print axioms` and allow only `propext`, `Classical.choice` and `Quot.sound`. Retain the commands, toolchain, revision, assumptions, results and limits.

Review each delivered block and every pull request independently in read-only mode. Compare the full diff and the announced scope against the source. List each applicable rule lacking a definition or theorem. Require the targets on their declared domains, non-vacuity, discriminating cases and explicit assignment of all remaining obligations. A missing proof within a claimed result prevents completion of that result.

For the complete candidate, reconcile the validated English bytes with the reference and the synchronized French reading version. Rebuild affected modules and perform a clean build and full checks. In a fresh independent review, reconstruct the obligations from the validated English text and repository before reading proof statuses or prior review conclusions. Check both directions of correspondence for the entire specification. Report unresolved findings and scoped limits to the owner before any freeze or merge.

## Representation

- **Abstract syntax** is built incrementally: only the constructs required by the rules being formalized. No concrete syntax.
- **Semantics** is a step function where the spec is deterministic, a step relation where it is not. Interpreters for tests iterate steps with fuel. Running out of fuel is not an outcome, neither termination nor trap. Each interpreter is proven to agree with the unbounded semantics on every result it returns.
- **No Mathlib** unless a milestone requires it. Adding it is a design decision recorded here.
