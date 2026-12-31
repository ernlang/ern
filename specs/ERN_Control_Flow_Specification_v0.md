# ERN — Control Flow Specification v0

**Edition v0 — December 31, 2026. Status: validated and frozen.**

**Higher normative authority:** *ERN — Language Charter v0* (frozen).

**Frozen dependencies:** *ERN — Memory Model Specification v0.1* (S1) and *ERN — Concurrency Model Specification v0.1* (S2).

S1 and S2 govern their respective domains. S2 governs C34, C41, C53 and both of its obligation registers. This specification amends neither S1 nor S2.

The English text is authoritative. The French edition is informative.

## Validation and Revision Procedure

Validation of the complete English specification and the freeze of an exact edition require separate decisions by the language owner. Validation alone establishes no proof and imposes no implementation mandate.

The reference reconstruction, read-only review of the reference pull requests and independent conformity audit precede the freeze. The French edition must be synchronized with the English text at validation and at freeze. Exploratory branches are never merged.

A substantive revision requires an explicit amendment in English to each affected clause, following discussion and approval by the language owner. Changes to a frozen specification require the language owner’s express authorization.

## Scope

This specification defines the requests a program makes of each execution context, the conditions on each request, and the state and obligations passed to the next construct. A successful request alone establishes neither acceptance of its enclosing plan nor the safety of a physical execution.

This specification governs resolved operations, their evaluation and their composition within the scope defined by the framing approved on December 1, 2026. Design Notes are informative. Example notation is provisional.

## Interpretation

**Normative force.** Parts I–VIII (B1–B8) specify the rules, their conditions of application and the separate validation requirements. Rule identifiers retain their original numbering. The word “must” and imperative forms prescribe requirements within the stated domain. A declared choice binds all clients of that contract. A choice of representation requires correspondence. No choice of favorable execution, observation, provider or implementation can discharge a universal obligation.

The identifiers B1–B8 remain stable throughout Parts I–VIII. Inherited conditions retain their original scope. Adopted decisions marked [D] and rules marked [P] in the validated source, `ERN_Spec_3_Control_Flow_Specification_Candidate_v0.5.2.md` (SHA-256 `94ab19b94d4a4492e194f384f0dfca08ce10a244fc17fa36c7c16c2e55b357d9`), have equal normative force. Explicit alternatives, proposed extensions, tests and open designs grant no permissions. Labels distinguish modeling assumptions, outstanding obligations and evidence. A combined label qualifies the corresponding parts of the passage. These conventions apply throughout this edition.

**Status labels.** The table lists all status labels used in this edition and the corresponding marks in the validated source.

| Source marks | Label in this edition |
|---|---|
| [D], [P], [D/P] | No label or **Requirement** |
| [I] | Inherited |
| [I/D], [I/P], [D/I] | Inherited conditions and requirements |
| [D/H], [P/H], [D/P/H] | Requirements and modeling assumptions |
| [D/O], [P/O], [I/P/O], [I/D/O] except the general test in B7.2.5 | Requirements and open points |
| [D/R], [R/D], [R/P] | Requirements and evidence |
| [H] | Modeling assumptions |
| [H/O] | Assumptions and outstanding obligations |
| [P/H/O] | Requirements, assumptions and obligations |
| [I/H/O] | Assumptions and obligations |
| [O] | Open obligations and questions |
| [I/O] | Inherited obligations |
| [R] | Evidence |
| [R/O], [I/R/O] | Evidence and outstanding obligations |
| [R/H] | Evidence and model |
| [I/R] | Inherited evidence |
| [P/O] in B7.2.5 (general test) | Open proposal |
| [PC/H] | Proof formulation and model |

A passage without its own label inherits the label of its subsection heading if that heading has one. Otherwise, it inherits the nearest preceding label in the same subsection. A passage with no preceding label is a rule. The label **Requirement.** marks a rule following a qualified passage in the same subsection.

This convention applies to the rules and obligations within the scope defined here. Labels can qualify headings, paragraphs, table entries or individual segments. The informative status of examples, evidence and appendix material outside the expressly incorporated scope is unchanged.

Establish the premises of a modeling assumption or proof formulation before relying on it. A required check remains mandatory while its general proof is open. An unresolved language extension cannot justify acceptance. Evidence applies only to its stated model and scope, including for a refutation.

Descriptions of proof artifacts, alternatives, development history and examples are informative. A rule that refers to an internal obligation by identifier incorporates the stated requirement and its assigned responsibility, subject to the corrections and scope of that rule. The relevant records are B1-R01–10, B2-R01–09, B3.12.1, B4-O01–20, the obligations in B5.11–12 and B6.15, B6.17 and B6.18, and the F8–F11 tasks in B7.47.

Where Part IX carries an identifier in several tables, use the statement and receiver in the introducing table. In particular use the B1-R01–10 and B2-R01–09 tables, B3.12.1 for its fifteen rows and B4.9 for B4-O01–20. Read the contributions and limits of later tables with the original obligations, subject to the express corrections in this edition. Only the applicable obligations and assignments are incorporated.

Historical formulations, status counts, results, witnesses and suggested extensions remain informative. A refuted conjecture does not become a requirement. An obligation grants no permission and establishes no proof.

**Open obligations and questions.** **Reference validation.** For global step 6, Part X incorporates the three validation duties and their assignment in [D.8.1](#spec3-D8). The case pairs in [C.1](#spec3-C1), the checks in D.8.2–4 and the declaration list in D.8.5 identify the scope of that work. The rules in B1–B8 govern all verdicts. The examples, reports and evidence classifications remain informative. This requirement concerns reconstruction after validation and changes no program acceptance condition.

The material in Appendices A–C outside the scope incorporated above is informative. In particular, Appendix B is a view, as of this edition, of the single non-normative export register EX-01–EX-24 under A4, A6 and framing §6. The register kept outside `specs/` under A6 holds the current statuses. A reference to an EX identifier tracks a requirement, design question or verification criterion. Its force comes from the applicable source clause or decision. A reference neither adopts a proposal nor transfers away a responsibility of this specification. Any external guarantee relied upon by a rule must be stated and justified under that rule’s actual premises, independently of the register.

A proof target in a rule states a conformance burden, never a premise that the proof has succeeded. Historical statuses in the evidence tables do not select semantics. An explicit research alternative, in particular the general proposal in B7.2.5, is not a new acceptance axiom. Where a needed guarantee cannot be derived under the stated discipline, the plan cannot be accepted on the strength of the proposal.

**Reading a verdict.** Identify the earliest failing condition and its level. Distinguish invalid formation, failure to establish a static obligation, a kernel rejection, a safe-interface violation despite kernel success, a legal unavailable request, a declared recoverable outcome, a defined terminal stop and an invalid physical realization. For each contrast, vary the specified condition while preserving all other applicable preconditions. If an earlier condition already fails, the later contrast is unexercised. A program accepted by some other possible placement is not thereby accepted by this discipline.

## Contents

- [I. Execution, Evaluation and Acceptance](#spec3-B1)
- [II. Scopes, Storage and Structured Control Flow](#spec3-B2)
- [III. Path-Sensitive Validity and End of Use](#spec3-B3)
- [IV. Invocation and Interface Contracts](#spec3-B4)
- [V. Errors, Cleanup and Abnormal Termination](#spec3-B5)
- [VI. Callable Values and Captures](#spec3-B6)
- [VII. Concurrent Control Flow and Cancellation](#spec3-B7)
- [VIII. Composition and Whole-Program Requirements](#spec3-B8)
- [IX. Conformance Obligations](#spec3-D)
- [X. Reference Validation](#spec3-D8)
- [Appendix A. Interfaces and Proof Families](#spec3-A)
- [Appendix B. Exported Requirements](#spec3-B)
- [Appendix C. Examples and Counterexamples](#spec3-C)

Part IX lists conformance obligations and assigns responsibility for them. Part X (D.8) specifies reference validation, including the corrected rule sites and the replay ledger. Evidence identifiers refer only to the cited results. The requirements are those of this specification and the governing specifications.

---

<a id="spec3-B1"></a>

# I. Execution, Evaluation and Acceptance

**Inherited conditions and requirements.** S1 §§1–7, 15–20, 25, 28, 39–48, 58–82, C1–10, C22–53, B1-D01. **Requirement.** P01–P38 as corrected by B1 and B8. **Open obligations and questions.** B1-R01–10, type, host, library and realization contracts. The resolved constructs below are semantic forms. No spelling, ABI, scheduler or representation is fixed by an example.

## B1.1. State, interfaces and dependencies

### B1.1.1–3. State of a program

Fix the declarations, resolved contracts and parameters Θ of program P. Keep three levels distinct.

1. Abstract control determines the requested operation, its context, outcomes, continuations and resource obligations.

2. Protocol realization represents each producing phase of a compound action, including private partial work, attempts and recovery. Relate its public effects to the reference action.

3. Concrete correspondence accounts for real storage, representations, events and observable behavior. Projecting control steps alone cannot establish this correspondence.

Write a running configuration as the corresponding components `(Q,S_C,V,L)`. `S_C` carries the inherited state including context stacks, authorities, places and the applicable concurrency structure. `L` records the associated library administration and commitments, consistently with the inherited registries. A relation between components does not create two independent copies of one resource. `V` is the logical content component below. `Q(c)=q_c` is the private control of context c. It records the active evaluation, continuations, intermediate results, dynamic activations, selected targets, destinations, pending requests, registration status, phase and outstanding duties relevant to that context.

A local control step changes only the acting control. An operation step may change the shared components as its contract permits. Preserve every other pre-existing control. A successful creation installs fresh control for the new identity. Completion removes live control as the lifecycle protocol requires and retains the required record of identity and completion. Control records must correspond to the actual frame and activation stacks. A suspended caller may retain an authority it cannot currently exercise. A pointer to a record in another control confers no right to alter that control.

### B1.1.4–6. Results and operation interfaces

A control-local value must be admissible under its type contract and carry no hidden resource. It need not be copyable. A passive designation records identity, projection and any evidence needed for its later use. The actual authority remains in `S_C` with the actual holder. Keep resource-bearing contents in an authorized place. Completion without a value creates no result binding. Distinguish logical contents, usability, intrinsic validity of a value of type τ, initialization of its leaves, and contextual validity of each use.

**Requirement.** When a program receives a designation of a fresh context (C4 or C5) or dynamic pinning obligation (O15), the identity is opaque within its sort. Subject to the applicable type, resource and operation contracts, a program may retain or pass the designation, use it where that identity is required and test equality within the same sort. It may not inspect the allocation number or order, convert the identity to a number or synthesize an identity from its representation. The designation alone confers no authority, copying permission or synchronization. The type and its duties belong to Specification 4.

The reference content representation assigns `V` to usable, initialized ordinary leaves outside the Atomic and Synchronized observation classes. Represent passive data even where the place holds an active authority. The corresponding active resource is governed by the machine. No encoding, read or residual bit pattern reactivates an authority. In the B1 fragment `StoredInv` requires `VInvO`, `StoredRepr`, `StoredUnique` and `HolderInit`. For every active authority held by a place as a stored value, establish its representation, uniqueness and initialization relation. Removing an authority may leave passive contents. Neither O3 nor a subsequent matching bit pattern authorizes exercise of the former right. A representation outside this fragment must account for the same resources and observations. No general type-level exclusion of authority-bearing leaves follows from the fragment.

Distinguish kernel preconditions, safe-interface requirements and realization obligations. Apply the full safe interface including C22, C35–42, controller restrictions and the applicable `ProviderMeta` contract. Kernel success does not waive an interface condition. A safe client may rely on a separately established implementation contract, including that of an unsafe abstraction, within its actual domain. Validate that contract at the providing boundary. Unchecked code does not add a safe inference rule.

**Requirements and modeling assumptions.** For each operation specify the resolved region and mode, type and content predicates, permissible observation shape, legal outcomes, effect on each component, exact result, reservations, interference contract, and obligations for accessing, representing, publishing and ending its resources. For a fixed request, state, resolution and relevant availability parameters apply all five interface laws.

| Law | Requirement |
|---|---|
| IF-01 | Classification of a formed request is independent of its observation. A conditional result may depend on the observation. |
| IF-02 | For every structurally admissible observation of an enabled legal request in class `ok`, the declared success relation has a successor. Class `fail` has its own outcome contract under B1.2. |
| IF-03 | Neither frame exit nor context termination has class `fail`, even at the realization boundary. |
| IF-04 | A new context identity is globally fresh. |
| IF-05 | The observation domain required for success is inhabited. Use a singleton for a nonobserving operation when appropriate. |

### B1.1.7–9. Determination, traces and soundness

Given the same private head, resolved declarations and already bound operands, `Request(q_c)` produces the same demand. Resolution against current state, checking and observation occur at the operation. If resolution affects observation shape, define the indexing explicitly. Never choose a resolution by looking for a successful successor. Given a functional transition contract and fixed inputs, actual observation, branch and fresh-name correspondence, the resulting local bindings and continuation are determined. This conditional statement imposes no global schedule, reads-from choice, resource availability or progress.

The public authority history projects to the inherited transitions. A richer history retains producing phases, local-only steps and unresolved requests. Its event graph must cover real effects in the required contexts and order. The abstract interleaving is not `hb`. B1.8 and B8.3–5 define the independent domains for local preservation, event safety and concrete correspondence. No validity, race-freedom or safety conclusion filters the domain on which it is to be established.

## B1.2. Outcomes and composition

Classify each operation request exhaustively and disjointly under the applicable contract. Check independent illegality before treating a demand as waiting or unavailable. At the operator level a defined guard may select another path **before** an illegal request is issued.

| Class | Transition or observation | Continuation |
|---|---|---|
| `ok` | Perform the authorized effect with the actual observation and bind the actual result. | Follow the designated result edge, including the failure branch of a legal conditional CAS. |
| `fail` | Use only a declared recoverable failure with its own unchanged-state or other explicit outcome contract. | Enter its failure continuation. Bind no normal result. Preserve earlier effects. |
| `reject` | An illegal demand is identifiable as `PendingReject` even if ordinary execution has no successor. | No successful edge. Never relabel it as a trap, failure, branch or indefinite wait. |
| Legal but not enabled | No successful operation, result, acquisition, completion or handoff. | Retain operands and continuation. Reclassify on a later attempt. |

At the construct level `normal(result)` supplies the local continuation. `transfer(target,payload)` follows the resolved structural exit, passing only through the regions and boundaries specified by that construct. This control transfer does not itself perform the consuming operation O4. A payload must survive the required suffix. Handle a transfer only at its matching target. No ordinary structured transfer jumps through an unrelated invocation. An error alternative is data until a specified construct acts on it.

Keep distinct normal program termination, defined global stop, undefined behavior in its inherited domain, blocking, divergence, and a finite cut of an execution. A finite cut discharges no future duty. Quantify over all relevant prefixes of an infinite run. The absence of an observed successor proves neither termination nor permanent non-enablement. A resource limit of a verifier is not a language outcome.

**B1-D01.** A defined `trap` ends the whole program at that point. There is no subsequent public execution, ordinary completion, implicit action, rollback, release, unlock, join or cleanup. This holds during cleanup and private construction too. Preserve preceding effects and account for the physical prefix. A trap cannot license an earlier illegal access. Preserve the distinctions and guarantees of S1 §§1–7 and 20, including their unsafe boundary.

## B1.3. Waiting, attempts and realization failure

**Inherited conditions and requirements.** In C8 an unknown target fails the legality test. A known live target on an otherwise lawful demand can prevent enablement. A later successful observation relies on the recorded completion. It leaves that record unchanged and can be repeated. Apply the operation-specific distinction also to lock acquisition. An unsuccessful physical poll can produce access events even when the abstract operation has no transition. A wakeup is not a grant. Re-evaluating the original operands on every retry is not implied. A separate total attempt or an interruptible wait requires its own interface under B7.

Retain O14 and other inherited failure conditions exactly. For example, an illegal provider use rejects before a possible unsatisfied allocation. A legal O14 allocation failure leaves the inherited state unchanged. A recoverable realization failure requires a declared boundary and its specified effect, with no manufactured output, consumed source, yielded parameter or public child from the unsuccessful operation. Preserve preceding evaluations, nested effects, independent interference and all real attempt events. A private implementation must justify restoration where required. No restoration of a previous global snapshot is implied.

**Requirement.** Apply B5.7 to ordinary exhaustion and B7.4–8 to launch admission. Earlier experimental use of realization failure at O6, C4 or C5 introduces no such inherited outcome. O7 and C7 cannot fail recoverably. A failed operation does not itself select an enclosing return. Only its specified local continuation can do so.

## B1.4. Evaluation and observations

### B1.4.1. Locality (P01)

`Request` cannot silently inspect current place contents, another control or the completed event graph. Represent each necessary read, including a discriminant or a check used to select the next operation. Internal accesses of a compound operation stay within its contract and have real producers. The result function binds the values of the very transition taken. No free choice of a second result or hidden reread. Pure local control preserves `S_C,V,L` and every other control. This is semantic privacy. It does not erase the correspondence obligations of any implementation accesses.

### B1.4.2–5. Modes, storage and use (P02–P15)

Elaborate a subevaluation with its mode, ordered operands, normal result contract, possible other outcomes and continuations. A statement that discards its result still has the effects and end obligations of its evaluation. Preserve the expression-use check in B5.1. On a normal edge bind only the completed result. On a transfer carry its actual payload and outstanding requirements. A failed, stopped or pending subevaluation supplies no implicit normal input to its parent.

| Operation | Prior information | Required effect or check |
|---|---|---|
| Designate | Resolved binding or passive value, base, index and projection | Record the intended target. A name alone grants no permission, lifetime extension, read or reservation. |
| Use a designation | Identity, path, bounds, live storage, current role, validity and contract | Revalidate at use, including interference after calculation. Establish any guard before forming an otherwise illegal demand. |
| `EvalLocal` | Admissibility in control, type and content evidence | Bind only a self-contained value, a lawful designation or completion. Keep all required supports. |
| `EvalInto(d)` | Resolved destination and initialization or establishment contract | Establish the result in d by the specified operations. Preserve effects at every partial prefix. Construction in place does not bypass a required O4. |
| Read or copy | Required O9 or shared read, admissible observation, type-level copy permission for a copy | Return the authorized content. Establish copied contents and their obligations at the destination. Never duplicate an exclusive authority. |
| Ordinary or shared write | Established content, designated exercise and relevant legality and representation contracts | Apply O10 or O11 with actual effects. A legal shared mutation may invalidate an earlier exact-value fact even when observation remains possible. |
| Move | Both operand witnesses and the actual O4 correspondence | Transport positional contents, holders, duties and dependencies. Keep the source place distinct from the moved content and its destination. |
| Attach or store | O5 or O8, with the respective result-side access and the relevant dependency or authority | Preserve the actual surviving effect. An attachment supplies no access. A stored right must be exercisable through its real holder route when used. |

Every storage-bearing intermediate uses a real destination, with a creation boundary, a live interval, an end plan for every reached prefix and an applicable continuation. Preserve temporary storage through dependent bindings and delayed uses. Reusing an address does not revive an expired identity. A place can remain usable after its value has ended. A zero-byte value can carry a duty or have a logical observation. Its representation must justify that observation.

**Requirements and modeling assumptions.** Maintain contents at all establishments, moves, logical ends and deaths. Remove unusable or no-longer-initialized leaves from the ordinary content domain. At O4 and the C5 transfer phases, relate each source position to its actual destination, including each part and surviving owned root. In the B1 representation discharge `HXfer`, including positional type compatibility and preservation of `Observed` classification as required by that representation, or justify the richer representation and its projection. A kernel transfer between observation classes does not prove representability. Synchronize holder changes with the passive representation. Establish coverage of O8, `issue` and all effects without a separately classified physical write. Do not equate `Init` with the existence of an eligible current content source.

### B1.4.6–8. Operators and shared observations (P16–P22)

Each resolved operator determines evaluation modes, conversions, tests, normal computation, observation shape, result use, exceptional outcomes and effects. Apply B4 when it is a call. A partial computation requires a proved domain or a defined control decision before the dangerous operation. For conditional evaluation, only the selected alternative makes requests. This includes short-circuit evaluation. A syntactically required check is not waived by a runtime branch choice.

For a request r let `Obs_K(r)` describe its structural observations. Keep the raw decoding relation separate from the intrinsic validity predicate of the observed type. The typed analysis considers every allowed typed observation. An ordinary content read must still meet O9.3. On an Atomic leaf, distinguish the exclusive ordinary read of C36/C42 from C37. On Synchronized leaves name and establish the protocol relied upon by each observation or mutation. Use the actual observation for a mixed read and the actual ordinary content for its other components. Do not treat data obtained by a read as sufficient proof of a right.

| Request | Written value and result |
|---|---|
| Store with no read | `Written(r,q_c,unit)` is determined by already evaluated inputs. |
| Unconditional RMW | On the one admissible unit observe o and write `Modify_r(o)` as a single RMW. Require a total modification function satisfying the write contract on the admissible domain. The result uses this o and computed value. |
| CAS | Fix expected and replacement values, comparison contract and both order annotations before observing. On success write the replacement in one modifying RMW. On a permitted failure observe by C37 only, without a modification or grant from the CAS itself. Bind the actual branch. |

**Modeling assumptions.** For the comparison family parameterized by `Match_K` and `Strong_K` the typed structural domain consists of pairs `(v,b)` where v belongs to `ValidValues_K(τ_r)` and b is success or failure. Success implies a match. A match under the strong contract requires success. The weak contract can permit spurious failure. A more restrictive weak contract must establish coverage and the interface laws for its actual domain. The raw domain retains the branch relation with its declared raw interpretation. These parameters decide neither the public equality convention nor the availability of a public form. An unsupported annotation is illegal independently of the actual branch. S2 C37–42 constrain regions, orders and branches. The graph must justify the actual read component and RMW atomicity. A checked operation that writes before trapping differs from one that checks before publication.

**Requirements and modeling assumptions.** For each actual Atomic read component use the unique matching `rf` source on the same unit, including its value. Include all required modifications in `mo`, including initial and ordinary exclusive modifications. For Synchronized content require an eligible `hb`-maximal fixing source in the pertinent history or an admissible initial source, with the actual raw representation and effect relation. Do not invent non-Atomic `rf`. Do not require uniqueness before the ordering proof. A change back to `Init` does not requalify a source from an expired history. For ordinary V reads, justify the operational content first and its agreement with the history under B8.4. A declared computation contract must expose every input, access, effect, result dependency and control alternative to the enclosing plan.

## B1.5. Local order and refinement (P23–P26)

Evaluate the required explicit operands, initializers and arguments in presentation order. Named association and field layout do not permute evaluation. Resolve a projection base before required indices. Evaluate the callable and applicable receiver before its explicit arguments. Evaluate the destination designation before the content of an assignment. A construction needing a right before its parts must acquire it at the declared point. Revalidate the destination after effects of evaluating the new value. For a transfer of control prepare the payload before closing the exited suffix. Apply the specified internal order for each compound operation, including B4 preparation, RMW and C5. Resolve implicit operands, conversions, guards and reborrows in their declared positions. No implicit unconditional evaluation of skipped work.

Record dependencies on values, rights, control, resources, observations, ordering and lifetimes. Distinct addresses alone do not justify exchange. The local order sets neither global interleaving nor `mo` nor the SC constraints. A concrete transformation must justify every resulting behavior by an allowed source behavior and preserve the applicable observations and progress requirements under S1 §4 and C50. For equivalence prove both required directions. Compare decoded results and provenance, surviving resources, interactions, stops, divergence, synchronization, validity and order. A lost acquire can invalidate a transformation even with an unused value.

Fresh-name transport must be bijective on corresponding identities by sort with consistent extension, respecting existing identities, occurrences, histories, holders, origins, references, effects and observations. Equal numeric identifiers of different sorts do not force the same renaming. Establish opacity where relied upon. To commute steps, justify independence, compatible outcomes, the continuation under transported identities and every required ordering. No assumption of commutation enters the safety theorem.

## B1.6. Boot and program completion (P27–P30)

**Inherited conditions and requirements.** Start with S1 §47 and C1–3. Frame 0 is the sole base in the initial live context. Construct the declared acyclic statics, their actual root holders, modes and initialization states. Do not add a frame right to a root held by a place. No dynamic allocation, undeclared authority, implicit anchor or preconstructed reference arena or mutex. Establish the initial invariants and sources under the actual static, library and host contracts. Only the initial context has boot control. A host value or designation needs its declared representation, validity, transmission and provenance evidence.

The boot control prepares inputs, derives and yields lawful rights, enters declared user code in a child frame by O6, receives its result under B4 and records completion. User code, including evaluated module initializers, does not execute in frame 0. No user entry name is prescribed. Every static leaf that is `Init` at the start has a declared initial content valid for its type and an explicit source. The initial ordinary contents supply `V`. On an Atomic unit, represent the initial modification in `mo` and account for its value under C31 and C34. A non-atomic initialization remains non-atomic. For Synchronized content, account for the admissible initial origin under B1.4.6–8 without introducing non-Atomic `rf`. Distinguish the source at the start from every subsequent fixing effect. Later initialization is a real evaluation and requires publication before use. An initial graph field is not a later construction write. No implicit global constructor or static cleanup. Module ordering and external activities require the contracts of Specs 9 and 11.

**Modeling assumption.** In a closed reference representation the initial context can produce a finite ordered sequence of non-atomic initial writes before subsequent program events, outside the public steps. A Synchronized initial content can instead have a covered logical origin. Establish the provenance and the required order for the representation used. A logical value alone implies no physical access.

**Requirements and modeling assumptions.** After the ordinary entry epilogue the base resumes. It never exits. In the closed fragment establish `EndedCoherent` (Appendix A, P36) on reachable configurations and use

~~~text
NormalTerminal(σ) ⇔ BootCompleted(σ) ∧ ∀ c ≠ c_init, ¬Live(σ,c).
~~~

The final administrative status carries no hidden resource, dependency or duty. An application error can be a normal terminal status. An independent child can survive entry return and delay completion indefinitely. Neither `NoActiveDynamicPins` nor `ExternallyQuiescent` follows from this test. Any required drain belongs to the actual boot and host contract. Keep callbacks, device access and reuse obligations until their real discharge.

## B1.7. Elaboration and acceptance (P31–P34)

Resolve Γ before forward verification. Use the following three judgments.

~~~text
Γ ⊢ construction ⇝ plan : mode/result, contract
Γ ; A ⊢ plan ⇒ exits, obligations
Γ ⊢ program : SafeAccepted
~~~

Elaboration fixes the semantic graph, operands, outcomes, end slots and witnesses under B2–B7. It selects neither observed values nor availability. Reject an unresolved ambiguity affecting meaning or rights. The second judgment assigns facts and outstanding obligations to each represented exit, including partial prefixes. The third requires correct formation and discharge of the applicable obligations under independently established contracts, including checking each implementation against the interface on which its clients rely. Verify recursive bodies against the same declared interfaces. An annotation is a claim requiring verification. Acceptance is determined independently of a favorable schedule, resource supply or event graph.

**Modeling assumptions.** Let `γ(A)` contain all configurations consistent with the facts and interpretations at a point, including those with an illegal next demand. An acceptable introduction rule establishes readiness for all represented configurations and covers every admitted successor. Its transfer condition is

~~~text
∀ σ ∈ γ(A), ∀ o ∈ Obs_K(r), ∀ k,σ′,
    Step(σ,r,o,k,σ′) ⇒ k ∈ dom(Out) ∧ σ′ ∈ γ(Out[k]).
~~~

Coverage by this implication alone would be vacuous on rejection. Require admissible inputs, IF-01–05, the independently established legal request class and the corresponding obligations as well. A legal wait maintains the request and its rely under intervening steps. A trap has no normal successor.

| Form | Required derivation |
|---|---|
| `value`, `local` | Prove local admissibility and type, pure operation domain and all defined guard outcomes. |
| `readV`, `observe` | Establish readiness and decoding or cover every typed observation. Discard superseded facts. Record the named protocol where required. |
| `write`, `sharedStore` | Establish exercise, type, content, classification, order and legality. Update the actual effect and invalidate unsupported facts. |
| `rmw`, `cas` | Check every admitted observation and the write contract on every modifying branch. Keep branch and result correlated. |
| Sequence | Analyze the successor on each normal edge that activates it. Carry all other exits and the union of obligations. |
| Conditional | Refine by the actual test, analyze both possible successors and justify each claimed impossible edge. |
| Repetition | Include entry and every backedge. Check the inductive facts and every exit. The proof applies inside a divergent loop. |
| Calls, actions and creation | Apply the declared prefix and outcome relations at the actual positions. Verify every required installation, end, withdrawal and surviving obligation. |

B3 fixes the reference facts, finite proof queries, transfer rules and placement. A required unknown fact prevents acceptance in that discipline. Establish stability or weaken facts after every permitted interference. Preserve separately availability, validity, exact content, end legality and order. A finite iteration limit, a successful run or an analyzer's extra private reasoning does not define the language.

## B1.8. Independent execution domains (P35–P38)

**Requirements and modeling assumptions.** For fixed Θ take t at the granularity of **producing phases**, including the actual prefix of a partially realized phase. B8.3 specifies the projections. Retain the enriched control and the public inherited projection. Write G for a candidate event graph and ρ for its correspondence data.

~~~text
PreExec_0(P)     raw progress, structural observations and all relevant prefixes
Exec_0(P)        { (t,G,ρ) | t ∈ PreExec_0(P) ∧ Corresponds(t,G,ρ)
                            ∧ EventConsistent(G) ∧ PrefixFinite((po ∪ sw ∪ rf)⁺) }
D(P)             all typed pre-executions under formation and admissible entry contracts
Exec_type(P)     { (t,G,ρ) ∈ Exec_0(P) | TypedObs(t) }
Exec_val(P)      { (t,G,ρ) ∈ Exec_0(P) | ContentJustified(t,G,ρ) }
~~~

Both local progress domains include waiting configurations, cuts and `PendingReject`. An illegal demand needs no successful transition to be visible. A local prefix without a graph extension still generates its local obligations. A control prefix need not be causally closed. In particular a source can occur later in a C26 enumeration. No earlier-write enumeration filter is authorized.

`TypedObs` requires membership in the structural typed domains. `ContentJustified` relates actual raw sources, initial contents, effects and observations with their representations, without assuming the intrinsic validity to be proved. The typed simulation is a target. Do not build `VInv`, `R`, future readiness, `ScopeClosed`, absence of rejection, `VCoherent` or C51 into these generators. Use the P36 obligations and P37 composition in B8.4. P38 tracking remains in Appendices C–E.

---

<a id="spec3-B2"></a>

# II. Scopes, Storage and Structured Control Flow

DS-B2-1 selects direct frame storage plus fresh owned automatic units. DS-B2-2 requires explicit accounting for mandatory termination. **Open obligations and questions.** B2-R01–09, especially provider capacity, R03/H20, closure under interference and correspondence of physical lifetimes. Apply B3 to every edge and B5 to every exit reason.

| Decision | Adopted design | Limits |
|---|---|---|
| DS-B2-1 | **Requirement.** Refined hybrid model C: ordinary scopes do not create semantic frames; direct frame storage plus owned automatic storage for nested scopes and elaborated storage-bearing evaluation regions; fresh storage roots via O14; O13 is the terminal reference operation for these units; local frame provider with capacity theorem. | Provider contracts, capacity, representation, root-granularity adequacy and concurrent guarantee remain obligations. No new failure outcome of O6/C4/C5. |
| DS-B2-2 | **Requirement.** Include an abstract mandatory-termination contract in B2; B3 verifies it across paths. | Spec 4 defines and instantiates the type-level property, its propagation and the verification of terminators. No automatic destructors or blanket leak-freedom requirement. |

## B2.1. Lexical scopes, frames and automatic storage

### B2.1.1. Distinct semantic objects (Inherited conditions and requirements)

- `LexicalScope`: a static region introducing a binding environment and a structural exit boundary.

- `ScopeActivation`: one dynamic occurrence of that scope, including a loop iteration; its identity is distinct from a storage, place, authority or provenance identity.

- `SemanticFrame`: the execution and authority unit of S1 §§39–45, O6/O7 and S2 C2–C7; the context's current frame determines exercise of rights. A lexical block does not change it.

- `StorageUnit`: a legal root and its parts in `S_C`, with ownership, footprint, authority state, initialization and validity governed by the inherited operations.

- `PhysicalStorage`: the elementary allocation/byte/provenance realization under S1 §§9–14, §82 and C27–C29/C50. This is not a synonym for a binding, frame or abstract footprint.

Binding visibility, binding availability in `q_c`, logical end of use, activity of an authority, end of storage validity and physical deallocation are distinct. A last use may precede the lexical deadline (S1 §25); a scope's syntactic end is not a kernel operation. An owned resource can survive a transfer while its former binding and containing place cease to live. Scope lifetime is a deadline for its own storage, not a universal lifetime for everything accessed in it.

### B2.1.2. Storage policy

An ordinary block retains the current semantic frame. Create a fresh automatic unit for a storage-bearing nested scope or evaluation region. Do not model ordinary lexical entry by O6 or lexical exit by O7. A value end by O12 leaves its main place usable. It cannot alone justify ending that place’s validity or reusing its bytes. The local provider and O13 below give the reference lifetime boundaries. Establish any optimized reuse separately.

### B2.1.3. Three storage categories

| Category | Reference creation | Reference end | Typical contents |
|---|---|---|---|
| `FrameStorage` | O6/C4/C5 (or inherited initial-storage protocol) | O7/C6/C7 as applicable | Parameters' legal destinations, direct function-body locals, internal owner slots and local provider |
| `ScopeStorage` | O14 for each storage-bearing nested scope activation | O13 | Locals and capture destinations whose lexical deadline is that activation |
| `EvaluationStorage` | O14 for each elaborated evaluation region requiring a storage unit | O13 | Storage temporaries, condition/discriminant storage and intermediate destinations with that region's lifetime |

“Storage-bearing” or “materialized” is a **semantic elaboration classification**, following B1-P10/P11/P23. It is not a decision made after optimization. `EvalLocal` can produce an admissible local intermediate without a storage unit. `EvalInto(d)` uses a legal destination; a new unit is not required if the already existing destination is sufficient. No O14 is inserted for a pure control scope or for each individual temporary. Multiple temporaries of one region may share a reference unit with legal parts. A zero-byte value can still require a nonempty logical shape (O14.1). Unit selection is fixed by the elaborated plan and type contracts, before execution, and preserved up to justified refinement (P25/P26). Removing a unit in the backend is not permission to change source validity events.

The reference organization is one unit per storage-bearing nested scope and one per storage-bearing evaluation region. Its parts represent that region's declared storage needs. This describes the chosen design, not proof that grouping any collection of locals into a common root preserves all authority and dependency behavior. O5 on a common root can interact across disjoint parts. The exact shape/part mapping, including zero-footprint and partial aggregate cases, remains a design/realization obligation. A152 confirms the common-root example (B2-T21), not neutrality of arbitrary grouping; A162/A163 also demonstrate possible blocking cycles within a grouped unit. If a common-root obstacle is demonstrated, distinguish a local change of representation with proof from a genuine change to the approved architecture. Multiple owned roots are available in O14; a different semantic granularity is not silently selected.

### B2.1.4. Owner, root and provider (Requirements, assumptions and obligations)

For each storage unit `u` introduced by the elaboration, the frame schema supplies an internal usable owner place (one slot per required static unit role is the reference candidate). With exercisable `Modify` over that owner, O14 creates a fresh `OwnedRoot(u)` with root authority held by the owner. Scope activations carry passive identifiers for their current units; `q_c` does not itself own the allocation or hold its authority. A scope-local owner or other owner scheme is admissible only if its creation, terminal owner, exercise and validity are justified by the same inherited rules; no new kind of ownership by a control object is introduced. The reference frame-owned owner slot is stable while the unit is live. Internal owner/provider names are not source bindings exposed for arbitrary mutation, transfer, publication or premature ending. This is an elaboration/interface condition to verify, not a kernel restriction. A provider and owner may be distinct places. O14 does not require the owner to be `Init`; O14.2 does require all provider leaves `Init`.

**Evidence and model.** The explored reference contract `ProviderOK` requires the provider and all slots to be distinct usable leaves with no structural parent, directly owned by the current frame, with exercisable `Modify`, and no active derived authority covering them; the provider is `Init`. `HygOp` excludes ordinary requests naming them (place/leaf/region arguments) and ordinary `alloc`, `free`, `enter`, `exit`. `Hyg` checks all environments and includes scope allocation forms, deferred bodies and failure continuations. These are explicit assumptions of the fragment, not new kernel restrictions. A165(a,c) proves accounting and preservation under the exact premises (including `WF3`; `ProviderOK`/`HygOp` for ordinary operations), including indirect effects. A165(b) is false for arbitrary `IsUnit` and slots: O13 may kill more owned storage than the selected unit's structural parts; the corrected `free_load` requires slots without structural parent or place owner, as supplied by `ProviderOK`. The aggregate-owner witness shows why name hygiene alone is insufficient. A166 confirms that O12 on a slot can reduce abstract load without O13. A178 establishes the O13-only disappearance property under the instance assumptions, not for arbitrary kernel traces. No proof of the installation of the provider by O6 in a structured invocation was delivered; B4 owns that protocol.

The local provider is a place created by O6 (or the corresponding child-entry mechanism) and legally initialized before the first O14 request. Its authority comes from the current frame and ordinary authority rules; no implicit parameter, global allocator or ambient right is added. A fresh scope root is created only by successful O14. Its leaves initially are `Uninit`, its root `Modify` has no origin, and `WF3`, `RootHeld` and all relevant liveness restrictions apply. New identities are fresh across activations and repetitions (P26); the old address, if reused physically, does not identify the new place.

**Reference capacity contract.** The provider's `K.Satisfiable(provider, shape, s)` is instantiated by a justified capacity relation over the provider's state and the elaborated units it supplies. `K.Deallocable` and `K.FreeCompat` justify O13 for those roots; provider metadata updates and physical effects are covered by inherited operations and the relevant representation contract. The initial budget must account for its own bookkeeping, shape/size/alignment, concurrent interference where permitted, and all outstanding physical allocations for which it remains responsible. An abstract dead place whose elementary allocation was not deallocated cannot silently release physical capacity. User-owned allocations and resources legally transferred outside the region are not automatically reclaimed or counted as reusable automatic bytes. The local provider's supported units and their ownership discipline must be explicit.

**Evidence.** In E41/A164/A167, `capK base slots cap` replaces only `Satisfiable` by `load s slots + shape.length ≤ cap`; `capKS` is the corresponding shared contract. `load` sums the number of structural places of each usable owned root whose owner is a slot; it is not a byte count and does not distinguish an O12/O7 death from an O13 deallocation. `K.Deallocable r` and `K.FreeCompat r auth` are predicates of identities in the reference, not of the current state (É-3). `H-dealloc` is a hypothesis on the identities actually allocated. These predicates do not encode a dynamic stack discipline, and A193 does not assume `H-dealloc` or absence of O13 rejection. Provider metadata and physical correspondence are not established by this abstract capacity relation.

The following proof outline is provisional. It supplies neither an implementation nor a completed theorem.

```
WellFormedPlan(plan, contracts)
∧ CapacityEstablished(provider, plan, entryState)
∧ ReachablePrefix(plan, entryState, s)
∧ AtAutomaticAlloc(plan, s, provider, owner, shape)
∧ StaticPreconditionsO14(s, provider, owner, shape)
    ⇒ K.Satisfiable(provider, shape, s)
```

`ReachablePrefix` must be generated by independent operational rules and allowed interferences, not filtered by allocation success, `Ready`, `ScopeClosed` or the desired conclusion. `CapacityEstablished` must be constructible from legal entry initialization and a capacity derivation, not an axiom that all future requests succeed. A structural peak recurrence was explored for fixed-size, properly nested units: add simultaneously live units; take maxima of mutually exclusive paths; iterations contribute the peak of one iteration only if previous iteration units have actually been released; include nested evaluations, pending captures and storage of closing actions. Frame storage and local provider cost are additional. Dynamic sizes, alignment/fragmentation, partial constructions, repeated evaluations, calls during cleanup, retained allocations and all feasible exit paths must be covered or made explicit as remaining domain constraints. Separate recursive invocation frames do not by themselves prove bounded physical stack usage. No full language rejection or dynamic-size restriction is adopted here merely to make the theorem easy.

**Evidence.** A180 proves satisfiability at each reached scope-allocation head in the finite, one-invocation reference fragment under `H-solo`, `DDSound`, initial `KInvCA`, `ProviderOK`, no initial units, `Hyg`, `deferTop`, `capKS` and `apeak p ≤ cap`. The plan uses static shapes and the measure in places. The bound is derived by a control/continuation and load invariant (`FCap`, `load_usum`), not assumed per request. `peak(defer …)=0`; `apeak` includes the maximum of the recursively computed `apeak` of top registered action bodies, not merely their `peak`. Nested deferred actions therefore count their own storage. `deferTop` restricts top-level registrations in branches and failure continuations in the fragment; the handler `peak` equals `apeak` there. This is not a new source-language formation restriction. The nested-action witness succeeds at capacity 2 and fails at 1. No progress, physical availability, absence of rejection, recursion-wide bound or general shape/alignment theorem follows. A193 composes the fragment results without supplying those guarantees.

**Requirement.** **Failure boundary.** O6/C4/C5 do not gain `fail`. Physical stack reservation/exhaustion is a realization issue at frame entry, with B5's existing responsibility for pre-entry failure and earlier evaluation effects (OB-C09); no new kernel operation or in-frame error policy is introduced. Under the intended provider contract automatic O14 `fail` is unreachable by theorem. O14 itself retains its actual `reject`/`fail`/`ok` outcomes. Outside the proved A180 fragment, a failed automatic request remains a contract/design obligation, not silently mapped to trap, ignored, or erased from the model. The intended full provider guarantee remains unproved. Explicit failure witnesses must use the actual O14 semantics. The provider alternative passed as an implicit `Modify` parameter is not selected.

### B2.1.5. Terminal reference operation (Inherited conditions and requirements)

O13 is mandatory as the terminal reference operation of each allocated automatic unit. It requires `OwnedRoot`, the deallocation contracts, exercisable `Modify`, no invalid surviving derivative or dependency, the full restrictions on descendants including empty footprints, and no pin, according to S1 §70. It has no `fail` result. Every realization satisfies the elementary deallocation relation. O12 on the owner is not an alternative: it can mark owned storage dead without physically deallocating the allocation, which does not justify reuse of its bytes. O7 also does not imply physical deallocation of every owned allocation that dies. These facts are not changed by the automatic-storage design.

No O12 per local is inserted mechanically before O13. O13 can legally close a whole unit where an O12 on one part would be rejected due to another part depending on the common root (A152/T21). Conversely, O13 requires exercisable `Modify` on the entire unit (S1 §70.3); an internal derived `Observe` on another part may prevent it, even when held inside the unit (É-2/A151). O3 release or O12 of its holder may restore rights in particular cases, but cannot be assumed possible. A162/A163 and `cy_stuck` show an internal cycle with no legal immediate O3, O12 (root included) or O13, even with no external anchors and the closing hypotheses satisfied. S1 §§27, 65 and 88 do not adopt a general `NoLock` guarantee. This does not invalidate the common-root success case or prove global irrecoverability. O7 succeeds in the tested analogous frame cycle (`fc_frame`), not as a substitute for O13. See B2.8.1/8.3, T39 and H20.

O12 remains available for a value's independently justified end of use, restitution of rights, or termination, including on the still-usable root if the exact conditions hold. Neither `Uninit` nor `Moved` proves O12 ready or effect-free: an uninitialized owner can own storage. A150 proves effect idempotence (`endUseEff_idem`) and a conditional repeat lemma requiring the post-state `Modify` right, not general repeat legality even on the reachable domain. Do not insert or eliminate a second O12 on that basis. A pin cannot be cleared by a control rule. Scope close is not O7 and performs no O7 reanchoring.

## B2.2. Declarations, bindings and activation state

### B2.2.1. Elaboration and declaration

The static `LocalPlaceSchema` identifies frame places, internal owner/provider roles, scope-unit parts, temporary-region parts, explicit deferred preparation destinations and legal result destinations, with their shape/type and region relation. Frame places are created by the entry operation, scope places by O14 at scope entry, temporary places by O14 at their region entry or by selection of an already valid destination. Reaching a declaration does not itself create a place. Storage created before a declaration is not a source binding and has no initialized content by virtue of declaration alone.

At a declaration site:

1. Establish the designated existing place or local binding mode from elaboration.

2. Evaluate the initializer, if present, with B1's result and destination contracts, using the prior lexical environment.

3. On normal completion, introduce the new binding according to its declared form and the content actually established. A declaration without an initializer introduces an admissible uninitialized place/binding under the relevant type contract.

4. On an escaping issue, do not introduce a normally completed binding. Preserve all earlier effects, including partially constructed content and authorities, in the actual closing plan.

Binding qualification (`let`/`var` in the provisional notation) is distinct from authority mode; Spec 4/12 settle the exact reassignment and name-resolution rules. Shadowed declarations have distinct binding identities; a new binding is not in scope in its own initializer solely by virtue of its declaration. No new recursive-name feature is adopted. A declaration with a skipped initializer is not magically `Init`. A local intermediate in `q_c` is not a substitute for a storage-bearing or obligation-bearing value.

### B2.2.2. Dynamic activation and control environment (Requirements and modeling assumptions)

Provisional data shape, refining B1's private per-context `q_c` without adding a component to `S_C`:

```
ScopeActivation = {
  lexicalScopeId, activationId, currentOwningFrame,
  activeBindings, storageUnitRefs, liveRegionRefs,
  registeredActions, continuation, closingPhase
}
BindingInstance = (DeclarationId, ActivationId)
```

A `BindingInstance` names a lexical binding occurrence; a `PlaceId` identifies legal storage. The former does not grant exercise of the latter. In C, each allocated unit has fresh identities for the root and parts; a passive name from an expired activation does not designate a newly allocated unit simply because its address or static declaration is reused. Direct frame places are not recreated by lexical entry or rebinding. All contextually constrained uses must still establish valid designation, initialization, rights, dependencies and type contract at the point of use (B1-P07–P09/P18/P31–P34). No runtime generation counter, universal lifetime parameter or hidden ownership in `q_c` is required or permitted by this bookkeeping alone.

**Evidence.** E43 tracks activation identities by a ghost counter unique within the context; the identity persists from `act` to `closing`. A171–A173 follow identities, not stack ranks (nested deferred actions may reuse ranks of already removed items). The explored proof also records activation bodies for registration. This is evidence for a control representation, not an obligation to materialize either datum at runtime.

Closure removes binding availability only after the required plan reaches its structural boundary; names may cease to be usable earlier according to the analysis. B3 tracks still-live content even when no source binding was introduced or remains. Other contexts' control states are not rewritten when a local scope changes. Frame/context exits respect B1's entry/exit model and C6/C7; the base frame is not an ordinary exiting invocation.

## B2.3. Temporaries, regions and value duration

### B2.3.1. Regions and destinations

An `EvaluationRegion` covers the uses and legal cleanup of storage intermediates required by an elaborated evaluation. It is not a semantic frame and does not by itself create storage. Normal examples include an initializer, an assignment, an expression statement, a condition, an entire invocation (including its argument/result preparation protocol), a transfer payload preparation, and an immediate deferred preparation. B1-P10 distinguishes local intermediates from storage temporaries, and P12 preserves partial construction and earlier effects. A legal final destination is preferred when the contract permits avoiding an intermediate transfer; that preference is not a new return or argument convention.

The region starts before the first required storage creation or use, and its normal close follows the last use required by that evaluation and its selected dependent continuation. All escaping paths close the regions they actually leave, subject to the issue contract (B2.8/B5). A nested subexpression does not automatically end its parent's storage. The region organization is well-nested with scopes and other regions after elaboration; a condition whose result is a binding may enclose the selected body, as in B2.4.3. On an escaping transfer, close exactly the active suffix; do not close a region that its continuation still requires. A temporary may be live across a call; creation and lifetime do not confer access on the callee without the invocation protocol.

`EvalLocal` may carry only values permitted by B1-P10 and their type contracts. `EvalInto(d)` requires an existing legal destination and its actual initialized portions are the result. A move, a returned place name and a transferred ownership are not interchangeable. No resource is kept alive merely by placing its identifier in a continuation. A `StorageTemporary` can end before the enclosing scope if all relevant uses, obligations, pin and dependencies permit that end. There is no general implicit lifetime extension: choose a sufficiently long region or legal destination during elaboration, perform a legal transfer, or reject a dependent use that cannot be justified. Earlier effects are not rolled back if a later evaluation or closure fails.

### B2.3.2. Termination and replacement boundaries (Requirements and modeling assumptions)

The language-level contract of DS-B2-2 applies at every value-ending boundary, not just lexical fallthrough. Use the provisional judgment

```
EndAdmissible_T(Γ, p, k)
```

where `T` is the declared type/obligation contract, `Γ` denotes established facts at the point (consistent with the abstract state of B1-P31–P33), `p` identifies the value/place or relevant typed part, and `k` specifies the ending boundary and operation. It is not a kernel operation, a runtime bit, or permission to bypass O12/O13/O7. A convenient first-level property is `ImplicitEndAllowed_T(type)`, but the complete judgment must account for actual content, partial construction, aggregates, zero-sized values, ownership and transfers. In particular, “no leaf is `Init`” is not a complete discharge criterion. An `Uninit` owner can retain a root or a live allocation.

B2 identifies at least: implicit end of use (including early O12), scope/evaluation exit and O13 (all value-ending parts and transitive owned contents affected), invocation/context exit via O7/C6/C7, replacement of live content, and iteration re-entry/reuse. A failed operation does not discharge an obligation merely by failing. On ordinary paths a live mandatory-termination obligation must follow a legal transfer or be discharged by a verified termination contract, rather than disappear by implicit lifetime ending. A `move self` call can hand responsibility onward; consuming a binding is not by itself discharging the obligation. A verified `end self` may discharge it as its contract establishes; no inferred automatic call to a terminator. A returned/owned value may survive its original activation through a legal transfer; its obligation survives with it.

The kernel may accept implicit release of an authority whose external use continues. The safe-language acceptance layer must exclude such abandonment under the eventual type contract. The earlier examples F06 and F11 are informative. Ordinary writes, replacement and structural transfers must distinguish changing content without abandonment from ending/replacing an obligated value; Spec 4 defines that distinction, composition/encapsulation and the admissible generic constraints. B3 must check all affected paths, including partially initialized values. B4/B6 verify contracts for transfer through calls and captured values. B5/B7 govern recoverable and abnormal exits; B1-D01's global trap does not run cleanup or manufacture successful obligation discharge. No new leak-freedom, universal join or deadlock-freedom guarantee is introduced. C18's legal abandoned grant and C8's repeatable completion observation remain inherited semantics, not silently converted into type-level consuming operations.

**Evidence.** E46/A182–A186 model an independent `TermContract` (`obl`, `ends`) and `EndOK`. `termInterface` reclassifies a successful underlying request that violates `EndOK` as `reject`; A183 holds by construction, not by a type or path-analysis proof. The carrier witness treats active held carrier authorities as obligations. `carrierEnds` uses actual ending effects for O12/O13; for O7 it includes every previously usable place that loses usability with `F.tail`, including transitively owned storage, not merely directly named locals. The witness is not the final `EndAdmissible` or an instantiation of Spec 4. The already stated broader replacement/partial-value boundaries remain required.

## B2.4. Sequential, conditional and matching control

### B2.4.1. Sequencing (Inherited conditions and requirements)

Execute the required subevaluations in B1-P23's determined local order (textual order for explicit lists). Normal completion supplies its contracted result and proceeds; a structured transfer changes to its target exit plan; an operation's `fail` follows its declared failure continuation (which need not escape); nonactivation waits without a successful step or normal continuation; `reject` is a violation of legality, not a recoverable error value. B1-D01 trap is global, terminal and without cleanup. UB remains distinct. Neither waiting nor divergence constitutes scope closure. Earlier successful effects are not rolled back. No alternate evaluation order is introduced for a conditional binding or deferred action.

### B2.4.2. Conditions and short-circuit

A decision-only condition evaluates its required operands, produces an admissible decision result, and closes any evaluation units that are no longer required before starting the selected alternative. The closure must be legal; a false/true result alone does not establish that fact. Only the selected branch executes: untaken branches do not create storage, run actions, perform accesses, or fabricate values. An absent else is a normal no-body path where the construction permits it; it does not fabricate a value for a value-producing conditional. All paths that reach a value continuation must provide its result contract. Static analysis does not exempt a branch just because a particular run does not take it.

`&&` evaluates the right operand only after a successful true left decision; `||` only after a successful false left decision. The result uses the declared contract. If a left operand produces bindings, their visibility and validity on the right and on the selected continuation follow the path's established facts. No binding is available after a disjunction merely because one successful alternative produced it. A common binding contract must be established on every path reaching that use, or no such binding is exposed. Skipped operands have no runtime effects. Static formation and analysis of potentially executed operands remain required. B1-P16–P18/P23–P25 apply.

### B2.4.3. Binding conditions and matching (Requirements and open points)

The elaboration supports a condition with both a selection decision and legal binding results. `PredicateCondition` and `BindingCondition` are working names only. A binding can designate a part of the tested value or receive a legally transferred/copyable result according to its type and access contract. The selected path establishes the binding; an unmatched path does not. The tested value's storage can be a temporary. Its required region is established **during elaboration**, not extended at the optimizer's discretion:

- retain the tested region across all dependent uses in the selected branch/body (including deferred uses), or

- legally transfer the necessary content into an appropriate surviving destination; close the original region only when remaining content and rights allow.

This supports `if x is ::Some(v)`, `while it.next() is ::Some(v)`, their `&&` composition, and the provisional `match`, `match mut`, `match move` forms. In a while binding condition, the tested region belongs to the current condition/iteration cycle, spans the body if needed, and is closed before the next test or progression that requires its end. On a failed match/false test or an escaping guard, close actual initialized content and regions according to the applicable outcome; do not manufacture a binding or roll back earlier effects. A mandatory-termination payload cannot be discarded simply because matching or a guard did not select its branch.

For `match`, evaluate the discriminant once, then evaluate the required pattern tests and guards in the order of the elaborated selection plan, with each selected body executed at most once per match evaluation. A failed test or guard proceeds according to the plan without rollback. Pattern access/binding modes express observation, modification or consumption, not arbitrary new rights. B2 provides the structural control and lifetime interface. Spec 4 owns pattern formation, exhaustiveness, disjointness, payload/decomposition validity, exact binding/copy/transfer modes and guard legality; Spec 12 owns syntax. No silent choice of destructive matching/backtracking semantics is made: the contract must not consume content in a failed alternative and then pretend it still exists. B3 must check actual effects on all continuing alternatives. Value-producing `if` and `match` use local result or destination modes from B1; a branch transferring away has no obligation to produce an unreachable normal result.

## B2.5. Loops and iteration boundaries

### B2.5.1. Structure

Provide unconditional, pre-test and progression-bearing loop plans. Iterator loops are elaborated through declared iterator/library contracts; no new scheduler, authority, iteration-by-move or collection protocol is assumed. The structural model distinguishes:

- `LoopScope`: the enclosing activation, persisting across cycles; stores loop-wide state, where required.

- `IterationScope`: the activation of one selected body, with fresh storage units where elaborated and its own deferred registrations.

- condition/progression evaluation regions: created and closed as actually required, including condition bindings whose lifetime spans the body.

A normal body completion and a `continue` to that loop close the current iteration and the regions that do not survive, then execute progression if the loop has one, then the next condition or next iteration. `break` bypasses progression and closes the targeted loop activation after inner closures. A false condition closes its own evaluation and the loop, without a body activation. A condition binding region retained across the body must close after its dependent uses and before the next cycle. An early transfer or recoverable failure follows its actual exit suffix, not an assumed complete iteration. Deferred actions declared in the body belong to that iteration; loop-wide actions belong to their actual enclosing scope. Nonactivation of a `join`/`acquire` or divergence does not initiate another iteration or silently close existing storage.

```
enter LoopScope
  → condition/test (if present)
    → false: close test regions, close LoopScope, successor
    → true: enter IterationScope, execute body
      → fallthrough / continue(target): close iteration suffix
          → progression (if present) → next test/cycle
      → break(target): close iteration and LoopScope suffix → successor
      → outer transfer: close all exited scopes/regions → target
```

These are control edges, not atomic memory transitions; O14/O13 and other requests along them remain individually observable under their contracts.

### B2.5.2. B3 loop interface (Requirements and open points)

B3 receives loop entry, test, body entry, normal-body, continue, progression, backedge, false and break exits. The invariant is an inductive abstract-state obligation, not equality of concrete states across iterations. Every path to a repeated use must establish initialization, usable identities, rights and dependencies; `continue` may skip a reinitialization. A loop-wide place can keep legal values/authorities across iterations; a closed iteration's allocated place cannot be revived by reusing bytes. Fresh identifiers (including those of temporaries) extend the alpha correspondence rather than recycling logical identities. Earlier end-use and loop-carried rights are valid only under the B3 analysis. Re-entry and replacement respect `EndAdmissible`. No loop termination guarantee is inferred from well-formedness or finite capacity of its live storage.

The obligation includes O12 of a frame place when a reuse path requires its reset: `fc_frame` demonstrates that O12 can be blocked even though O7 from that state succeeds. The exact placement discipline belongs to B3 (R03). A175 gives fresh empty iteration items by combining the iteration result with `loop_step`, `loop_entry` and the identity bounds; the disjunction in `iterations` alone does not force the fresh branch or establish another iteration. The `carried` witness (historical reference §10.3) does not establish the full CF-T05 case of a backedge with reuse.

## B2.6. Structured control transfers and result preservation

### B2.6.1. Targets and exit paths

A transfer is represented by a statically resolved target and a dynamic activation of that target. The target must still be active and must be reachable by the structural rules of the current invocation. No first-class continuation, arbitrary entry into a region, cross-invocation goto, or general `goto` is provided. Internal compiler CFG edges are not source-level transfers and do not weaken structural requirements.

```
TransferTarget = {
  kind, lexicalTargetId, targetActivationId,
  continuation, resultContract
}
```

A label, if provided, may resolve to an enclosing loop for `break`/`continue`; its syntax and exact naming rules remain for Spec 12. The structural domain is a loop body lexically enclosing the transfer site; a transfer in a loop's own condition or progression cannot target that loop. Transfers within such evaluations may target an outer enclosing body when legal. This rule avoids ambiguous restart of an incomplete loop protocol. The ordinary transfer forms are:

| Form | Target | Structural exit | Resume |
|---|---|---|---|
| `break` | Enclosing loop | Close nested regions/scopes, targeted iteration and `LoopScope` | Loop successor |
| `continue` | Enclosing loop | Close nested regions/scopes through targeted iteration, preserving targeted `LoopScope` | Progression/test/next cycle |
| `return` | Current invocation | Close all exited evaluation and lexical regions, then invocation boundary | Caller continuation via B4 |
| Normal block result | That block's continuation | Close the block's exited regions/scopes | Dependent continuation |

A return inside a called function belongs to that function. It is not a return from an enclosing deferred action's registration site. An invocation cannot be skipped by an ordinary `break` or `continue`. Propagation and cancellation targets are represented through the same structural interface only as defined by B5/B7; no new semantics for them are settled here.

### B2.6.2. Payloads and destinations (Requirements and open points)

For a result-producing transfer, evaluate and prepare the contracted result before the exited scopes' ordinary deferred actions run. This preserves B1-P23 and the common proposal P-B2-07. Preparation includes the actual effects of any required move/transfer; a deferred action may not use a consumed source simply because it was in scope when registered. Preparing a result is not a promise that underlying data or permissions are immutable during cleanup. The prepared representation and all dependencies necessary for the result must survive each intervening operation under the destination contract.

A local payload in `q_c` is limited by B1-P10. A storage-bearing result is kept in a valid destination; an escaping passive designation cannot prolong the storage it designates. For block/conditional/loop expressions, each normally completing path must establish the same declared result contract; `break` can supply a result to a value-producing loop, `continue` cannot supply a loop result. If a loop can end on a false test, that path also needs a legal result where one is required. No fabricated result for a path transferring elsewhere. The exact syntax of block/loop result expressions is provisional, including examples of value-producing `if` and `match`.

**Requirement.** For an invocation, prepare P in frame storage before closure and use B4.6 for transfer to D and exit. B5.1–6 govern errors, partial preparations and action outcomes. The caller destination must survive the exit plan. Neither elision nor construction in D removes the abstract transfer required by S1 §45. Prove any physical elision by correspondence. Explicit move notation for named noncopyable returns or assignments remains open.

## B2.7. Deferred actions (`defer` and `errdefer`)

### B2.7.1. Structural contract

Deferred actions are explicitly registered source actions, not automatically selected type destructors, implicit `free`, `unlock` or `join`, and not a new kernel operation. They attach to the immediate enclosing ordinary lexical activation designated by elaboration, not merely to the current temporary evaluation region. In an iteration the registration belongs to that iteration unless the actual containing scope is loop-wide. Registration occurs when the statement is reached and its required immediate preparation, if any, completes normally. An unexecuted site or a preparation that escapes does not register the action. Its earlier effects still exist and are accounted for by the appropriate temporary/scope exit plan.

```
DeferredAction = {
  owningScopeId, activationId, registrationSiteId,
  delayedBody, bindingReferences, preparedDestinations,
  exitFilter, registrationState
}
```

Under the default interpretation the delayed body is evaluated when selected for execution; it takes its access rights at that point. It refers to the lexically resolved bindings, not a new name lookup at exit. Registration does not by itself read, copy, move, derive or freeze a value. Example: with a reassignable `x`, `x = 1; defer print(x); x = 2` observes the later value if the eventual read is legal. A delayed reference does not itself hold a right; B3 must keep the actual values/rights valid or prove the relevant later derivation legal at the action's use.

The design also retains the initial proposal's explicit immediate preparation as an abstract capability: an explicitly evaluated argument/capture is evaluated at registration, in P23 order, and its result is held in an admissible local representation or legal destination with sufficient duration. It is not the default behavior of `defer`, does not select capture syntax, and does not settle general closure capture (B6). No authority or owned resource may live unaccounted for in Q. If preparation fails partway, there is no registration for that action but partial content and previous effects still need legal treatment. The prepared destinations normally belong to the owning activation (or a legal longer-lived destination); their lifetimes are not the short registration expression alone. They require legal treatment even on exit paths that do not execute the delayed body.

### B2.7.2. Filters and order (Requirements and open points)

A single registration order is used for both `defer` and `errdefer`. For an ordinary scope close, select the actions applicable to its exit classification, and execute in reverse registration order (LIFO). Inner activated scopes close before outer scopes. There is no independent error-cleanup stack, topological reordering of incompatible actions, execution of unregistered actions, or silent retry of an already executed action.

| Action | Structural selection |
|---|---|
| `defer` | Selected for both `Ordinary` and `Error`, including applicable fallthrough, break, continue, return and propagation edges. |
| `errdefer` | Selected only for `Error` under B5. A prior error value or a primitive failure alone does not select it. |

**Requirement.** The applicable reason is stable once selected under B5. Preserve every completed, skipped, pending and running status. B1-D01 preempts the remaining ordinary continuation and actions, including during a deferred body. Waiting preserves the cursor. Divergence supplies no completion. Selection removes demands of skipped bodies under B5.6.1 independently of the cursor.

Example (conditional on the eventual error and type contracts)

```text
let logo = try Texture::load(mut gpu, "logo.ktx");
errdefer logo.unload(mut gpu);
let background = try Texture::load(mut gpu, "background.ktx");
return Splash { logo: move logo, background: move background };
```

On an error closing the scope after the registration, the registered error action is eligible, in LIFO order with other selected actions. On normal successful return, it is not selected; ownership/termination obligations of the textures follow the legal result transfers. With unconditional `defer logo.unload`, the same successful transfer followed by that use would violate the source availability contract. B3 checks these as separate paths. Any immediate preparations of a skipped action still have to be disposed of or transferred legally; their obligations cannot be discarded along with the registration descriptor.

### B2.7.3. Action execution and use graph

A deferred body executes in a nested structural region, in the current semantic frame except for ordinary calls. Its own scopes and actions follow the same rules. A new action inside that body belongs to its own nested activation; it is not appended to the closing scope's registration list. An action is not permitted to execute a structured transfer escaping its body into the original surrounding loop or invocation. Internal structured control and normal returns from called functions are permitted. Handle recoverable failure locally under B5.6.3. No guarantee that the action terminates is introduced.

The CFG exposes the delayed body's uses on every applicable closing edge. A last ordinary use is not a last use if a registered deferred action still needs the value. Non-selected bodies produce no uses, but their prepared content may have obligations. B3 must reason about the state after each action and before the next, including rights taken and returned, partial effects and result sources consumed earlier. LIFO does not make incompatible actions legal; if their order is illegal the program is rejected at acceptance rather than reordered implicitly. Registration and action completion state in `q_c` is a semantic convenience, not a runtime list requirement.

**Position determinacy (B2-H13).** In a structured plan without `goto`, each registration site in one activation is reached at most once, provided each repeated body has its own activation. For an exit edge, the applicable registered sites and their reverse order are determined by the actual control path and successful preparations. The proof target is edge/path-sensitive; raw textual precedence alone is insufficient if preparation has an escaping outcome. A fixed CFG can encode registration through control edges, potentially eliminating dynamic bookkeeping, but that is a refinement/analysis property to establish. Nested loops and actions, early failures, and non-selected filters are explicit witnesses.

A173 counts occurrences of selected actions, not distinct structural body terms; selected bodies can be equal as syntax. A174 establishes a prefix of registrations under `deferTop` and no mutation of a closing item. It does not cover immediate preparation, captures or every general-language form. A170 confirms the global trap guard stops all contexts, without clearing other contexts' control records or running more actions. These distinctions also apply to partial closure prefixes.

## B2.8. Scope exit, continuations and event correspondence

### B2.8.1. Exit plan (Requirements and modeling assumptions)

Represent the active sequence of ordinary scopes and evaluation regions as a properly nested stack within the current invocation. For an ordinary transfer, its target retains an active prefix. `ExitPath(A_s, A_t)` is the reversed suffix to leave, where `A_t` is the retained prefix of `A_s`; an invocation boundary is a separate protocol, not an ordinary allocated unit. A return or propagation from a partially entered region only closes what has actually been created/activated. A structured plan may contain nested action executions during the closing of an activation; these are not transfers back into already closed source regions.

A reference closing sequence, after preparing the applicable result, is:

1. Determine the exit target, applicable exit classification and exited suffix. Account for all still-live evaluation regions and partial preparations. Close inner regions before the enclosing boundary, while preserving regions explicitly retained for delayed or dependent uses.

2. For each exited lexical activation, resolve its registered actions in reverse registration order with the applicable filter. Execute each selected action and its own nested closures. Account for unselected prepared destinations as well. If a selected action does not complete normally, use the relevant B1/B5 rule rather than assume the remaining steps happen.

3. Perform the legally justified local release/end-use plan. In particular, O3 may be needed on derived authorities held by the current frame over storage that is about to be freed. It is not a blanket release of frame-held rights: its exact set, order and legality are B3 obligations. No auto-repair of a surviving dependent, no automatic unpin, no arbitrary release of a result/outer authority. Descendants with empty footprints and anchors require the exact inherited checks, following origin chains and holder relationships, not just a nonempty-overlap test. O12 may be needed on any applicable still-usable place, including the unit root itself; its readiness and effects remain those of S1 §69. Independently required O3/O12 operations may occur earlier in the scope, precede, occur within or follow actions according to their verified placement; a frame-held handle may need to be retained until its last required closing use. Do not treat O12 on every part as a mandatory epilogue. No arbitrary ending of a surviving exterior place is authorized by the fact that it would unblock closing.

4. Check the `EndAdmissible` obligations for the values actually ending, including all affected transitive contents. Issue one O13 for each allocated unit ending at that boundary, in the order dictated by the region nesting and legal plan. O13 is emitted regardless of `Init`/`Moved`/`Uninit`, even if no user declaration was completed; no O13 is emitted for a unit never created. The terminal request remains subject to every inherited precondition and deallocation contract.

5. After successful closure of the relevant units and completion of the required action protocol, remove the activation/region and bindings administratively. Resume the contracted continuation only if its prerequisites are established.

Step 3 and the checks in step 4 describe the obligations on a plan, not a universally valid compiler algorithm for finding legal release placement. Structural deadlines and the required terminal operation are fixed here. B3 must justify legal operations at the points required by the semantic discipline chosen in B3 and justify execution against that discipline. Neither an existential acceptance criterion nor acceptance solely of a designated plan is settled here; correctness is not left to arbitrary optimizer choices (R03, §9.2). A deferred action may itself perform explicit termination, release, transfer or deallocation under its contract. It cannot directly free the hidden automatic unit it relies on; user operations may free separately owned resources, subject to their own contracts. Effects cannot be counted twice, and no new fallback from O13 to O12 is provided. A partial region entry that has created storage but not introduced all bindings still needs that unit's closing plan on recoverable edges.

This sequence is not an atomic transition: other contexts may interleave between legal requests. A pure control step cannot mutate `S_C`, V or L, fabricate access, synchronization or validity events, or modify other `q_c`. Any required operation must appear as an actual request with its own outcome, effects and correspondence. A closure violation in an accepted safe program would be a soundness defect, not a recoverable error invented at exit.

**Evidence.** The A172 reading is prefix-based: at every intermediate step, removals projected onto the identities of the original exit suffix form an ordered prefix, each removed at most once, and the kept suffix is preserved. Nested action activations are removed before their carrier item; their frees do not count as original units' frees. Only at the first successful landing is the original removal sequence complete. Normal completion treats the current item. Waiting, rejection, trap or divergence can leave a strict prefix. `exit_path` is not alone an equivalence with landing; use the forms, removal and `NoneBefore` facts and actual `SStep.op` labels, not merely projected `TRun`. A171 requires the actual successful terminal request for removal of a unit; the converse uses `ret` and an empty closing action list. No progress theorem follows.

**Open obligations and questions.** `Closable` (E40) is an inductive state predicate: immediate `FreePre` or a finite sequence of legal closing operations leading to it. A163's H1–H4 are insufficient, including after permitting O12 on the root and accounting for origin chains in H3. `ceB` admits `endUse` of the root, `release`, then `free`; `ceA` has an exterior anchor to an empty-footprint descendant. The exhibited kernel repair is `endUse 2`, `release 4`, `free 3 7`; it ends the use of an exterior place, which step 3 does not authorize merely to unblock closing of the unit. `cy` refutes the sufficiency claim even after both repairs; it has no first legal closing operation. `cy_handle_kept` shows a legal plan with an earlier handle retained. The impossibility of recovery via *all* legal kernel-operation sequences remains unproved. B3 must justify the plan along the paths that lead to the boundary, rather than infer it from H1–H4 or assume a repair exists at the epilogue. No universal acyclicity condition or prohibition of cycles is adopted by B2.

### B2.8.2. Invocation and context boundaries (Requirements and open points)

An invocation body's direct frame locals are not O13-owned roots just because their source scope ends. Close nested automatic/evaluation units before the invocation terminal operation (including those owned by frame slots), resolve invocation-body deferred actions while needed places remain valid, satisfy termination obligations, and perform the B4 result protocol as required by §45/O4/O7.2. Apply O7/C6 for a nested invocation or the relevant C7 protocol for a terminating context initial frame; B7 governs context completion. No direct-frame `free`, no artificial O12 of every frame local before O7, and no new exit of the base frame. O7's legal reanchoring is preserved: it reaches the first surviving active origin even if held by a place, does not alter footprint or own mode, and is not assumed to be possible at an ordinary lexical close.

The absence of O7 reanchoring in O12/O13 is a real semantic asymmetry: a descendant of a derivative held in an inner local may legally survive a function exit under O7 but fail a lexical unit's O13. Extracting a block into a function is not universally semantics-preserving. Neither a blanket reanchor nor a blanket ban on surviving authorities created in a scope is introduced.

The frame-cycle witness `fc_frame` additionally exhibits O7 success while O12 on either local and the tested write on local 0 reject, with all four requests tested independently from the same state. This comparison does not imply all cyclic frame exits are legal or all writes reject. The different effects of O7 and O13 remain inherited.

If a scope creates a derivative of outer storage and legally transfers it to a surviving destination with valid holder/anchor/origin relationships, it may survive. The rejected case is an invalid dependency/descendant of storage or a holder that dies, not the mere lexical site of authority creation.

C6/C7 have no implicit wait. Outstanding uses in other contexts must satisfy the inherited legality and `LifetimeOrdered` conditions; structural scope exit is not synchronization. The disposition of automatic units on abnormal recoverable exits or cancellation is a B5/B7 obligation. On global trap there is no semantic cleanup, even if a unit remains live in the terminal configuration; no synthetic O13/O7 or `complete` is inserted. For successful ordinary C7 termination, the planned applicable automatic-unit closes must be completed before the terminal transition, subject to B7's complete protocol. Physical teardown by a platform after terminal behavior is outside the ordinary semantic continuation and needs its own realization contract. No claim is made that arbitrary C7 kernel traces follow B2's safe-interface plan.

### B2.8.3. Closure and readiness predicates (Modeling assumptions)

`ScopeClosed` is a **postcondition of a successfully completed structural closing plan** under the contracts. It is not an additional kernel invariant, a precondition added to O13/O12, or a filter defining the execution domain. A candidate decomposition is:

```
ScopeClosed(α, before, after, plan) :=
    StorageEnded(α, before, after, plan)
  ∧ NoInvalidSurvivor(α, before, after)
  ∧ TerminationObligationsSatisfied(α, plan)
  ∧ DeferredActionsResolved(α, plan)
  ∧ BindingsClosed(α, after)
  ∧ ContinuationReady(α, plan, after)
```

- `StorageEnded`: every automatic unit actually owned by the exited activation and required to end has legally executed O13; the corresponding identities are dead. Direct frame storage is governed separately by O7/C6/C7. No physical reclamation of a separately leaked user allocation is implied.

- `NoInvalidSurvivor`: inherited preservation and exact checks on surviving holders, roots, derivatives (including empty footprint), anchors, pins, and owned storage that is invalidated. Surviving transferred resources are accounted for, not forbidden. B3/B7 must establish readiness under allowed interference, including the `depend` guarantee below.

- `TerminationObligationsSatisfied`: discharge/transfer established by `EndAdmissible` and type contracts along all actual value-ending effects, not by testing initialization alone.

- `DeferredActionsResolved`: selection, execution or legal nonselection and capture disposition according to the actual closing protocol; trap is not successful closure.

- `BindingsClosed`: retired activation names cannot become live via a subsequent allocation. The removal is administrative and does not destroy memory by itself.

- `ContinuationReady`: the contracted result and surviving facts needed by the continuation are established. This is an outcome of the plan, not an assumption that all subsequent operations succeed.

`LifetimeOrdered` remains a separate event/trace obligation. Do not equate state closure with temporal order or use `ScopeClosed` to prove C51 by definition. For successful O13, derive memory postconditions from the inherited operation and its actual preconditions; for earlier O12, use its exact effects and exemptions. The structural postconditions require separate control/acceptance lemmas. Legal `reject` witnesses and failed contracts must remain expressible in the pre-acceptance and execution domains used to test the soundness argument.

**Evidence.** A179 establishes only the projection on the fragment: dead/unusable unit places, inactivation of affected authorities, absence of pertinent survivor anchors and invariant preservation under the actual premises. `free_preserves` requires `KInv`, including `AnchorOrderHeld` and `NoOrphan` beyond `WF3 ∧ Inv3`; the concurrent preservation uses `DDSound` and `KInvCA`. A179(e) proves immediate rejection for `transfer` in both directions, `store` and `endUse`; immediate `read`, `write`, `free`, and all six request families at later states remain open in this analysis. The reported obstacle for later states does not account for the missing immediate cases. A171/A173 establish exhaustion of selected actions at removal. A193 yields `ClosePost`, not full `ScopeClosed`; it shows zero abstract load if `finished`, not that `finished` is reached. Bindings, result preservation, value obligations and continuation guarantees are not supplied by that projection. `LifetimeOrdered` remains separate.

**Open obligations and questions.** A162 refutes general acyclicity of holding relations; A163 refutes the sufficiency of H1–H4 for a legal closing sequence. `ScopeClosed` is still the desired success postcondition, not a false claim that every kernel-reachable state admits closing. H20 remains an open composition obligation, without the refuted lemma. R03 exports path legality to B3; no hidden `Ready`/`ScopeClosed` filter removes rejected executions.

`Quiescent(p)` is a candidate predicate for a reusable **usable** place: all leaves `Uninit`, no active authority over its leaves outside its root, no blocking dependency on its root or retained authorities, no pin, no live owned storage or retained active authority inconsistent with reuse. The explored `Quiescent` E39 additionally specifies usability; all leaves `Uninit`; no active derived authority covering a leaf; no usable place anchored in `D` to an authority satisfying `IsRootOf` for the place or held within it; no dynamic/static pin on leaves; no usable transitively owned storage; no active authority held within it. `QuiescentStrong` additionally excludes active descendants of its roots irrespective of footprint. These are candidate predicates with exact explored signatures, not adopted language judgments. A160(a) establishes `QuiescentStrong` for each new place under `WF3`, `I3`, `PinsExisting` and `hstat`: **no static `K.Pinned` on any newly created index** (`s.P.length ≤ l < s.P.length + ls.length`), not just new leaves. F3 confirms that the stronger premise excludes a case with only a composite root statically pinned in which all tested predicates still hold. Its necessity on non-leaves is not proved; the weaker leaf-only generalization remains open. A160(b) gives `Quiescent` after successful O12 under `WF3`, `I1` and a root (origin-free) grounding of `Modify`; A160(c) refutes restoration of `QuiescentStrong` by O12 with an empty descendant. General preservation/restoration and relation to `LogicalFreshness` remain obligations. It is not a predicate of an already dead O13 root. An initialized provider need not be `Quiescent`. O12 through an exercisable derivative has its exact origin-chain exception and need not establish this stronger predicate. Even O12 through a root need not rule out every empty-footprint descendant if its actual preconditions do not do so. State facts and proper release of authorities must be proved; no global idempotence claim. `LogicalFreshness(p)` means that no leaf in the footprint of `p` is `Init` and no active authority is held in `p` or its parts. A `Moved` leaf can qualify for arena issuance. An implication on a common domain would leave the two predicates distinct. Quiescence does not establish physical deallocation.

### B2.8.4. Concurrent guarantee: `depend` (Requirements, assumptions and obligations)

**Evidence.** É-1 corrects the earlier `SC.view`/`ancestor` reading. For concurrent O5, `DependPreC` uses `EffAnchorOKC` and `ancestorC` along `parC` (S1 §64.3 as reindexed by C2/C3). The frame holding the effective anchor must be an extended ancestor of the frame of the **result** (`pframe q`), not automatically of the requesting context's current frame. The anchor must be active, not exercisable; the result requires the inherited `Modify` check. A188 demonstrates a descendant context lacking rights on the unit can take an anchor and block O13; the unrelated-context twin rejects, the authorized transmitted twin succeeds after legal cleanup. No general right to take dependencies across unrelated contexts follows. Merely owning the root in the current frame does not establish stability of closure or `Quiescent`.

**Requirement.** A context must never introduce a dependency on another context’s authority solely by knowing its identity. Apply B7.2.1 to locally created, derived, yielded, received and stored authorities, including justified substitutions. Check the dependency and its interface independently. This is a safe-interface discipline. It neither adds an O5 kernel precondition nor requires exercise of the anchor itself.

The guarantee is to be established for accepted operations and composed rely/guarantee under an independent invariant, with a negative witness (kernel-admissible unauthorized remote anchor that blocks closure) and a positive witness (legal transmitted dependency, ended/ordered before closure, or a legal surviving dependency on longer-lived storage). Its sufficiency for `NoInvalidSurvivor` and stability is not assumed: other operations, existing authorized remote dependencies, rights transfers, pins and all applicable contracts must be covered. No new proof of A147 or work on B1 is requested; the analogy concerns the need to establish an actual guarantee rather than infer one from holder structure. B7 has responsibility for the general guarantee and B3 for local path readiness. E47 `Avail` is only a candidate, using holder/origin chain in the context's own stack; it is narrower than exercisability through a visible place of another frame. A189's `FreeStableOp` quantifies over arbitrary `SC`, without an invariant, and its `Touches` predicate uses `FreedPlace` on footprint entries, unlike the bounded leaf-filtered `unitLeaves`; it also includes transitively owned places of the slot. The G1/G2 predicates are therefore not literal equivalents on arbitrary states. The positive results do not depend on these hypotheses. `DepGuar` has a nonvacuous witness but is not a proved general guarantee. B7 should examine a reference invariant (e.g. `KInvCA`) and exercise-based conditions, without adopting either as sufficient now. C51's `LifetimeOrdered` also needs independent `hb` evidence for cross-context access, not just absence of an active derivative at exit.

**Evidence and outstanding obligations.** A189 proves stability for four `opStepC` operations (`read`, `write`, `writeShared`, `unpin`) and seven other cases (`join`, `newMutex`, `resetLock`, `newArena`, `readShared`, concurrent `writeShared`, `cas`); the proof uses their effects, not a claim that `read` reads no authority. The twelve remaining kernel operations (`derive`, `split`, `release`, `transfer`, `depend`, `store`, `pin`, `endUse`, `free`, `alloc`, `enter`, `exit`) are open. Outside the kernel, `spawn`, `spawnVal`, `terminate`, `deriveSync`, `acquire`, `unlock`, `issue`, `reset` have an inventory only, not a general verdict. In particular `IssueStepC.ok` composes split and **store**, not transfer; `ResetD` uses derivation and release with `ResetNoDeps` and has no complete conjunct analysis. These inventory and proof obligations go to B7, not a new B2 pass. A190 confirms a local `free` may succeed while the other context is still alive after releasing its derivative; success does not supply `hb`.

### B2.8.5. Event correspondence and realization (Requirements and open points)

| Semantic step | Validity consequence (C27) | Other event obligations |
|---|---|---|
| O6/C4/C5 success | Begin for created frame places | Entry/protocol effects and actual accesses, C5 phases/publication |
| O14 success | Begin for fresh owned root and its storage | Actual allocation/provider effects; no fabricated synchronization |
| O14 fail | No fresh storage/begin, no prescribed state change | Cover actual attempts and earlier evaluation effects |
| Pure scope/declaration/binding administration | None solely from control | Pure-control preservation, no hidden memory effect |
| Construction / read / write / transfer | No birth/end solely from `Init`/`Moved` | Actual accesses, effects and publications; B1-R02/R10 |
| O3 | No automatic end of place validity | Actual physical effects if any |
| O12 success | End where transitively owned storage ceases to live, not the main usable place | No automatic physical deallocation; release/dependency effects |
| O13 success | End for deallocated/invalidated storage as specified | Elementary deallocation relation and provider/metadata correspondence |
| O7/C6/C7 | End for storage actually dying with frame(s) | Reanchoring and lifecycle events under actual contract |
| Trap / nonactivation | No artificial ordinary close/end/complete | Terminal or pending semantics, physical prefix coverage |

Accesses must be ordered after begin-validity and before end-validity when those events exist. Within a context use `po` or declared within-step order; across contexts use justified `hb`. A fresh destination's construction must precede cross-context use under C47; begin-validity is not publication. Reused bytes require the previous identity's accesses and end-validity ordered before new accesses under C51 and C50, with allocator/provenance correspondence. All actual accesses (including provider metadata, failed attempts, physical copies and target effects) need coverage. Neither abstract `free` nor lexical end alone proves physical byte reuse safe. No `sw` is inferred from trace sequence, authority release, or slot reuse. The actual storage identity must not be confused with numerical addresses or a binding instance. P25/P26, EX-17/EX-19 and B1-R10 remain applicable to register allocation, stack coloring, elision, spill, and reuse; no promise of general GAI or freedom from address observations is introduced.

## B2.9. Semantic control interface

### B2.9.1. Semantic CFG and judgments (Requirements and modeling assumptions)

The control graph is finite at the static elaboration level (modulo the declared callable interfaces), with dynamic activation and identity creation at execution. It does not enumerate every dynamic allocation, loop count or interleaving. The following is an interface shape, not an imposed data structure for Lean or the compiler:

```
ControlFlowGraph = {
  entry, nodes, edges, lexicalScopes, evaluationRegions,
  loopBoundaries, transferTargets, localPlaceSchema,
  deferredActionSites, exitObligations, declaredContracts
}
Edge = {
  source, targetContinuation, guardOrSelection, outcomeClass,
  activationChanges, storageUnitRoles, resultContract,
  operationsAndOrder, registeredActionConditions, obligations
}
ControlState =
  Evaluating | Executing | ResolvingTransfer(target, payload, exitPath, phase)
  | ClosingScope(activation, continuation, phase)
  | WaitingOperation(request, continuation)
```

No new outcome type is introduced. A trap is B1's global terminal behavior, not an ordinary CFG successor. Waiting retains the outstanding request and continuation; it is not a successful step or a new suspension feature. `payload` is subject to B1-P10. These descriptors must support evaluation of partial results and phases without storing authority-bearing values outside legal places.

Use B1-P31's separation: `Γ ⊢ construction ⇝ plan : mode/result, contract`; `Γ ; A ⊢ plan ⇒ exits, obligations`; `Γ ⊢ program : SafeAccepted`. B2 supplies elaboration/control structure and local obligation interfaces. B3 supplies the path-sensitive analysis (including join and loop convergence, release/endUse placement and stability). `SafeAccepted` is not defined as the desired semantic safety theorem. Operations must be proved ready from independently established facts for each applicable represented state and allowed observation; reject outcomes are not excluded by a filter on `Exec_type`. The proof must remain nonvacuous in the independent B1 domains (`PreExec_0`, `Exec_0`, `Exec_type`, `Exec_val`, `D(P)`) with their exact contracts; no new provenance or readiness filter on `Exec_type`, no redefinition of C51's conclusion. Preserve P35–P37's separation of semantic soundness, event coverage and concrete realization. No universal progress, completeness or target correctness inferred from a local proof.

Proposed `ControlFrameCoherence`: active `q_c` frames correspond to live context/current-frame relations, lexical scopes and evaluation regions attach to their actual frame, legal units have the owner and identity required by elaboration, and control cannot re-enter retired activations or refer to a dead unit as fresh. Waiting and caller continuations are linked to the correct invocation. `BindingInstance` and storage identity relations must be preserved through renaming and re-entry. This predicate needs establishment and preservation, not an extra S1/S2 invariant. In particular, the fresh O14 identities support binding separation but do not alone prove arbitrary passive values valid.

---

<a id="spec3-B3"></a>

# III. Path-Sensitive Validity and End of Use

DS-B3-1/2 determine a single plan. **Open obligations and questions.** The complete realization of the static judgment and its soundness remain obligations, including all fifteen lines of B3.12.1 (Part IX). Preserve the legality of each prefix independently of the existence of another legal schedule.

**Requirement.** **DS-B3-1 — Designated plan and explicit control.**

A program is accepted if its semantically designated plan satisfies the normative static judgment on every applicable path.

The designated plan is determined by the elaborated construction, the declared contracts and the placement rules, before the verification of its legality and independently of the result of that verification.

Ordinary ends of use are implicit. The programmer retains explicit control over ends of use and restoration of rights through the admissible operations and constructions of the language.

No search for an alternative plan, no repair of the plan after a verification failure, and no automatic type destructor are introduced by this discipline.

Acceptance is reproducible and independent of the compiler's own analysis and optimization strategies.

Corollary: a program that admits a legal plan may be rejected when its designated plan does not satisfy the normative judgment.

**DS-B3-2 — Semantic last use.**

Adopt an implicit placement discipline based on path-sensitive semantic last use, rather than lexical duration alone or repair of verification failures.

Uses are determined by the elaborated plan, the designated exercise authorities, dependencies, contracts and applicable control actions.

An implicit end is a `release` (O3), or an `endUse` (O12) that causes no owned storage to die and abandons no termination obligation. For an authority stored in a place, the choice between the two is fixed by the discipline. Any other end takes place at a structural boundary or through an operation of the program.

Simultaneous ends follow a semantically determined order, accounting for origin, dependency and exercise constraints.

The legality of every operation of the resulting plan remains subject to verification according to the inherited rules and applicable contracts.

Any displacement or erasure in the realization remains subject to refinement obligations.

## B3.1. Judgments and separation of concerns

### B3.1.1. Base plan and designated plan

For resolved declarations and contracts Γ, use the three P31 judgments with a factorization of elaboration:

```
Base(Γ, construction) = G0
Designate(Γ, G0) = G | FormationError
Γ ⊢ construction ⇝ G : mode/result, contract
Γ ; A ⊢ G ⇒ exits, obligations
Γ ⊢ program : SafeAccepted
```

`G0` is the semantic control graph of B1/B2: operand evaluation, control tests, explicit requests and their declared outcomes, entry, result preparation, transfer, deferred registrations/actions and structural closing operations. It contains termination slots determined by the rules below, not guessed successful cleanup. `Designate` constructs a graph containing the implicit requests as well as the original requests. A formation error (e.g. ambiguous exercise route or an unschedulable individual-end cohort) is not an execution outcome.

The functions are independent of the forward proof of legality, of observed runtime values, scheduler, allocation availability, `rf`/`mo`, inferred precision beyond the normative rules, and optimization. Designation may compute static structural facts and fixed points. It does not call `Ready`, test `FreePre` to select an alternative, run the kernel on candidate sequences to repair a plan, or vary an operation's witness until it passes. No loop from failed verification to designation. A source rewrite by the programmer is a new program and is not a repair of the original plan by its compiler.

The designated plan is unique up to the equivalences already allowed by B1 (including alpha-renaming of fresh identities). A graph representation may share nodes, duplicate an edge block with equivalent meaning, or use another representation if correspondence is established. This logical decomposition is not a mandated compiler pipeline or intermediate representation.

### B3.1.2. Normative judgment versus decision procedure

The accepted set is the set admitted by the rules of this design, not by arbitrary semantic proof search. The domain, structural role rules, placement rules, joins, refinements, loop equations, request and contract obligations belong to the judgment. The compiler's worklist, graph representation, incremental caches, proof representation and equivalent optimizations are realization choices. A conforming implementation must decide the same judgment for the same resolved declarations/contracts. A more precise private analysis may prove an optimization correct; it may not grant a program acceptance that this judgment rejects or silently select a different plan.

This is completeness relative to the language's chosen judgment, not completeness relative to all semantically safe programs. An unknown normative obligation is a static rejection; a `reject` from an accepted execution is a soundness defect, not a recoverable execution error. Resource exhaustion of the compiler itself is not a normative negative verdict. Determinability for all future contracts and abstract regions is still a design/realization obligation, not established by naming this separation.

**Inherited.** B1-P35–P37: preserve `PreExec_0`, `Exec_0`, `Exec_type`, `Exec_val` and `D(P)` exactly in their independent roles. No `ScopeClosed`, no `PendingReject` exclusion, no C51 or graph/provenance condition is used to narrow them to prove soundness. A local judgment at a request must establish its legal formation and effects before invoking global event properties. C51 is required on the independent typed domain, not used as a filter. The coverage and local preservation arguments precede event safety and `VCoherent` as prescribed by B1.

### B3.1.3. Outcomes

**Inherited conditions and requirements.** Every applicable normal, escaping, recoverable failure and nonactivated continuation of the base graph is represented. A permitted kernel `fail` has its specified unchanged-state effect and no fictitious successful binding. Other abstraction failures follow their declared contracts. Nonactivation is not an execution of the request and is not cleanup; account for intervening steps under P33. B1-D01 trap is terminal globally, with no semantic cleanup, invented release, completion or rollback. Divergence need not reach a closure. No additional error kind for a failed verification is introduced into S1/S2.

## B3.2. Static roles, identities and declared exercise witnesses

### B3.2.1. Structural names are not runtime identities

A finite local control plan uses structural names for frame and region activations, declaration instances, place/leaf projections, authority production sites and result positions, holder slots, owner paths, and content/eligibility occurrences. These are analysis roles, not kernel identities. `BindingInstance = (DeclarationId, ActivationId)` and B2 `LocalPlaceSchema`/`ControlFrameCoherence` remain the binding semantics. A role is interpreted relative to its live activation or a declared interface slot. Fresh kernel places and authorities remain fresh under P26; reusing a static role in an iteration does not revive its former identity.

For the initial local judgment, an individually tracked role denotes at most one current instance in any configuration. A live instance that would coexist with another instance of the same role across a backedge must be represented by different structural slots or by a declared family/summary contract. No unbounded creation-site conflation into one exercisable authority is allowed. At a join, distinct roles may be kept as separate may-facts; a single usable role for distinct incoming identities requires an explicit common interface position with edge-specific correspondence and compatible contracts. Such a correspondence is not authority duplication. If no uniform role or contract exists, the operation needing it cannot be designated/justified. Dynamic allocation families, recursion and captures use the declared summaries of the receiving blocks, not an arbitrary unrolling limit. §B3.6 specifies the finite local fragment and the extension boundary.

### B3.2.2. `AuthorityWitness`

Each access-requiring request carries the authority expression and its exercise route (one per independent operand when required):

```
AuthorityWitness = (authorityRole, route, requiredMode, footprint)
route = a declared structural chain of holder-access steps ending at an admitted frame-held authority
```

A route may be expressed by an interface-relative projection, provided the projection's meaning is determined and its legality is checked at the point of use. A root authority is named by its structural place/root role, not inferred merely from a visible variable name. A route is an assertion of how the designated operation exercises its right; it is not a certificate that the right is available. The kernel's existential checks are discharged using this witness, with the exact exercise-origin-chain exceptions in S1; other unrelated authorities are not exempted. Where the kernel also takes a direct access argument, the witness agrees with it.

| Operation | Required designation / principal obligation |
|---|---|
| O1, O2 | Source authority and its designated exercise route, mode, footprint, justified splitting/disjointness; fresh result roles. |
| O3 | Derived authority to be released; if place-held, `Modify` exercise witness for the holder, with exact exemption in §62.4. No witness for releasing a root. |
| O4 | Source and destination `Modify` witnesses, ordered shape correspondence; exercise chains for §63.4. |
| O5 | Result place `Modify` witness and designated active anchor; genuine dependency, result-frame order. Anchor need not itself be exercisable. |
| O8 | Frame-held derived authority and target `Modify` witness; resulting reachability under §65.5 is verified, not assumed by the witness. |
| O9/O10/O11 | Exact exercised access and required effective mode on each actual leaf; each access operand carries its own declared exercise route, including O9/O10; declared shared-mutation discipline for O11. |
| O12 | Place and its `Modify` witness; exact exception in §69.2. |
| O13 | Owned root and `Modify` witness; `auth` is separately the opaque deallocation parameter with `K.FreeCompat`. |
| O6/O7, O14–O16, abstractions | Declared operands and all their operation-specific rights/anchors; do not replace their own preconditions by a generic `Modify` check. |

A route does not authorize metadata reads of actual storage without a covered request. The route and its holder projections are revalidated at the request (P07/P08); resolution of a stale designation to a fresh allocation of the same bytes is prohibited unless a distinct legal resolution contract is explicitly invoked. `effective` and `ExercisableAt` are distinct obligations. `cap` from S2 C43 is not a substitute for current-frame exercise.

### B3.2.3. Designating the release of a stored authority

The selected initial discipline is **holder-entry route**, not a search for a witness in the final state. A structural holder entry records the declared `Modify` route by which the holder was designated when the authority was installed there. The rule applies to the installation event, not to the integer identity of an authority or to every potential route to that place.

The recorded route names its provider roles. Access to a provider is resolved through that provider's own current holder entry: a provider stored or transferred after the installation remains the designated route as long as its role has not ended. Recursive route resolution must have a well-defined finite designation under B3.2 and B3.6; this is not permission to search for another provider or to assume exercisability.

- O8 records the target witness for the installed derived authority. It is not assumed to remain exercisable merely because O8.5 held at installation.

- O4 transports the authority to `corr(holder)` and substitutes the declared destination route and its part projection, rather than retaining the obsolete source route. For owned storage whose holders do not move, keep their identity and substitute the declared owner-access route only when that route follows the ownership transfer according to the contract. The representation and legality of these substitutions are obligations; they do not move owned bytes. An invocation, spawn, issue or other abstraction installing/transmitting a holder must supply the corresponding structural relation under its contract.

- A holder moved to the current frame no longer requires a place-holder route for O3. A different context's holder is not a candidate for implicit local O3. Returning, yielding or transmitting an authority is an interface transition, not an automatic release.

- An explicit operation may designate a different route according to normal elaboration. An explicit release/termination of the recorded provider is never postponed by placement. If a later implicit release still requires that provider and no legal holder-entry update has occurred, the plan must be rejected (at the unsatisfied requirement or an already invalid structural flow). No substitution of an available root at that later point.

- At convergence use a common declared route if equal modulo role correspondence. A contract may supply a common interface route with justified incoming substitutions. Otherwise release on an earlier frontier where the routes are uniquely designated, if that is the frontier computed by the same placement rules, or reject an unresolved common designation. Do not select among routes according to legality; do not add a dynamic dispatch on hidden holder state.

Each request requiring an access has its own declared witness. The holder-entry route fixes the implicit O3 template, not the route of every explicit request on that stored authority. Equality of the rendered kernel operation does not establish equality or legality of its designated witness; existence of another kernel witness does not discharge the declared one.

**Evidence.** Under reading 15 of the exploratory report, the exploratory encoding has no per-request route for O1, O9 or O10. It exercises each through the holder-entry route at the requested mode. Under this reading, the exploratory judgment rejects the Modify variant of the alias-of-the-holder case (B3-T07, A419) although its designated plan executes on the kernel. This restriction applies only to the exploratory fragment. B3 requires one declared route per request (B3.2.2).

**Requirements and evidence.** This route choice is intentionally conservative. In `k5`, a later root route would permit a legal sequence not selected by the holder-entry rule. This is a cost of the selected rule, not evidence that the kernel state is inherently unclosable. Its comparison with alternatives is a concrete review item. No compiler discretion or new syntax is implied.

## B3.3. Facts about values, places and state changes

### B3.3.1. Initialization, consumption and validity

**Inherited conditions and requirements.** For each represented leaf keep the set of possible initialization states `I# ⊆ {Uninit, Init, Moved}`. At a reachable point, singleton `{Init}` is required for a read requiring initialization. All relevant leaves must satisfy the exact O4 source requirement; destination leaves must exclude `Init`. Leaf state alone establishes neither usability, resource ownership, content validity nor access rights. Unknown or possibly dead is not usable. Uninit and Moved remain distinct even if either is an admissible destination in a particular transfer. Zero-size resources may still carry authority, anchors or termination duties; empty footprints do not make those duties vacuous.

| Operation / boundary | Effect to propagate (subject to exact inherited preconditions) |
|---|---|
| O1/O2 | Fresh derived authorities; own mode, origin, footprint and holder; no leaf initialization. |
| O3 | Inactivate the named derived authority, remove its applicable holder anchor, restore effective rights as derived from actual state; no byte or leaf initialization change. |
| O4 | Source leaves Moved, corresponding destination leaves Init; relocate holders, owners and dependencies positionally; surviving owned storage remains the same storage. |
| O5 | Attach the actual declared dependency; no new authority or initialization. |
| O8 | Install holder and anchor, initialize target leaf only; no overwrite of another active holder. |
| O9 | No resource change; bind result under valid read/content contract, not from stale cached value. |
| O10/O11 | Actually written leaves Init; preserve authorities/anchors according to S1; require content-resource coherence and applicable S2 discipline. |
| O12 | End designated content, Uninit of ended value leaves; main place remains usable, held authorities/dependencies ended, transitively owned storage may die only where operation permits. |
| O13 | Owned storage unit and storage dying with it dead; authority/dependency effects per S1; actual deallocation obligation. |
| O6/O7, C4–C7, O14 | Creation/exit/transfer effects, with exact identity, lifecycle and storage-validity boundaries. O7 not O12 applied mechanically to each local. |
| O15/O16 | Actual dynamic pin change under the operation's contract; no implicit unpin. Static pinning is not removed by O16. |

O4 transfers an aggregate only if the entire operation is admissible. A field transfer does not move storage owned by its container. O12 can end a partially initialized or already Uninit place if its exact preconditions and termination contract permit it, including any owned resources. It is not merely a clearing of initialization bits. O3 does not make the containing value Uninit; the contract may describe a residual (B1-P09). An `Init` residual representation is not necessarily a value admissible for a typed read or move. Projection of an independent ordinary field requires its own valid projection/contents contract; no automatic whole-aggregate validity.

### B3.3.2. Replacement and writes

Elaborate assignment by the resolved operation/type contract, not by testing whether a later O4 would be rejected. Three cases: initialization in a destination declared admissible for the construction; a resource-preserving write (O10/O11); and replacement of old content. For replacement the reference order is:

1. Evaluate the destination designation as required by P23 and the resolved operand contract. Do not acquire a new exclusive authority merely by predesignating the destination; any required acquisition is an actual operation in its prescribed order.

2. Evaluate/prepare the new content, using a B2 evaluation region or legal intermediate if the protocol requires one. Preserve all effects and obligations of preparation. In `x = f(x)`, the old content is not ended before an evaluation that uses it merely to make a destination available.

3. At the replacement point resolve and check the same intended destination under P08, with the declared exercise witness and the old content's admissibility. A separately specified legal re-resolution is not a silent substitution of identity.

4. Perform the designated structural end of the old content (O12 or an explicit admissible terminating protocol) if replacement requires it. This is not a speculative last-use end. Respect `EndAdmissible`, pins, all surviving dependencies and actual owned-storage effects. There is no implicit invocation of a user terminator.

5. Establish the new content through the designated O4/O8/write/construction. O4 still requires non-Init destination leaves and the exact source/destination rights. The preparation's temporary has its own structural closing plan.

An assignment whose declaration denotes an ordinary preserving write does not acquire a new O12. For a replacement whose incoming state may be Init or Uninit, use a single declared reset+establish protocol if it is valid in every represented state, or an explicitly elaborated control test permitted by its contract; do not silently condition O12 on a hidden runtime initialization flag. A declared pure initialization must establish its preconditions. Self-transfer, partial replacement, overlap, ownership at the aggregate root and direct construction into a destination retain their actual conditions. Repeated O12 is not automatically legal. An issue before the old content is ended does not invent an end; it may have changed state through actual earlier effects. Issues during replacement, direct-result protocols and failure cleanup are completed by B4/B5 and type contracts by Spec 4. No rollback is assumed.

### B3.3.3. Reuse and quiescence

**Evidence and outstanding obligations.** Consume B2-H17, A150 and A160 exactly. `Quiescent` is a candidate predicate on a usable place, not on a dead O13 root. `QuiescentStrong` additionally accounts for empty-footprint descendants. `LogicalFreshness` (B2.8.3) remains distinct. `Moved` does not become `Uninit` merely because an abstraction may reissue it.

- A150: effect idempotence; not unconditional repeat legality. The reported conditional `endUse_repeat_of_right` requires `WF3 s`, `I1 s'`, `HasRight s' .modify p` as well as its operation premises.

- A160(a): new places `QuiescentStrong` under the exact well-formedness/anchor/pin premises, including no static pin at **any new index**, not just the new leaves.

- A160(b): `Quiescent` after O12 under `WF3`, I1 and root grounding. The actual origin-chain exception means a derivative-grounded O12 need not establish that result.

- A160(c): general strong restoration refuted (empty-footprint descendant). No general acyclicity, no guaranteed absence of all blocking rights.

**Evidence and outstanding obligations.** A150 is exactly `endUseEff (endUseEff s p) p = endUseEff s p`. `endUse_repeat_of_right` also requires the first successful `EndUseStep k p s (.ok s')`; it establishes a second successful unchanged step under its full premises. A334/A336 include successful repeated O12 traces, not a general legality theorem. A418 is a repeated O3 rejection because the authority is no longer active (§62.1); it says nothing about repeated O12. B3-T12/A423 concerns O13, not the A160(c) O12 contrast. The intervening dependency/pin and lawful reuse twin is still open.

**Requirement.** A reuse request proves the requirements of its specific contract and relevant kernel operation. If that contract requires reset, the base plan contains that O12 (or a lawful abstraction protocol) at the structural reuse boundary, not a reset inserted after the proof fails. The established facts are derived from the exact effects, not by asserting `Quiescent` as a universal O10/O8/O4 condition. A fresh O14 unit has a new semantic identity; physical reuse is separately subject to S1 §82–83/C27–C29. O12 does not reclaim provider capacity by physical deallocation. Concurrent preservation of any quiescence predicate is exported to B7, not inferred from local ownership.

## B3.4. Rights, dependencies and lifetime obligations

Maintain separate relations for holder, owner, structural part, origin, mode, footprint, effective exercise, explicit D anchors and effective root-of-origin anchors. `D(p)` is not the same relation as holding a stored authority. An authority with an empty footprint may still be active, anchored and have descendants. Mode `Modify` alone does not prove access; a root may be unusable or blocked. Establish inherited `WF3`, I1–I4, `AnchorOrder`, `AnchorOrderHeld`, `NoDangling`, `NoOrphan` and their concurrent versions using the operation's preconditions and preservation results; do not use `NoOrphan` to conclude `ExercisableAt` or infer NoLock. `ArenaInv` remains the separate abstraction invariant. Both the actual state and the designated exercise witness matter for O3/O4/O12/O13.

**Inherited conditions and requirements.** Pin facts are attached to the appropriate storage leaves, including transitively dying owned storage, not merely to the binding name. Moving a value in-place and relocating its owner of stationary pinned storage are different. O15 and O16 retain their exact conditions, including `K.ExternalDone`. Ending an alias is not completion of an external operation. Do not silently drop a pin, release a grant by an invented unlock, wait for a task or add an `hb` edge.

**Requirement.** Represent dependencies on actual parts where the required resource is truly independent of the common root; retain actual root dependencies when they are required. B2-H16: A152/T21 demonstrates a common-root dependency blocking part O12 while whole-unit O13 succeeds with all dependents dying. Use O5/anchor contracts to test both precise part dependence and genuine root dependence. Do not remove or narrow an anchor merely to make an end admissible. Do not adopt a new storage granularity silently. If a concrete design obstruction is established, the only path is the targeted return of framing §5.2, with its evidence and hierarchy.

Authority/data dependency survival is stronger than ordinary future access. A usable place with an attached dependency may require its anchor to remain active until a designated removal or joint death even if there is no future read. A mandatory termination duty likewise does not cease at last ordinary read. The placement rules below use these facts; they do not create an additional kernel validity relation or extend storage lifetime past a structural boundary.

## B3.5. Reference placement by semantic last use

### B3.5.1. End units and operation selection

Placement concerns *end units*, not every lexical variable. An end unit has a structural role, a scope/activation, a declared end class, a fixed request template and a set of constituent resources. The class is resolved from elaboration and the declared contract. It does not depend on the result of the legality judgment. The following is the initial policy; the names are semantic contract fields, not proposed syntax.

| End class | Implicit request at an individual last-use frontier |
|---|---|
| `FrameAlias` (ordinary derived authority held by the current frame) | O3 on the designated authority. |
| `StoredAliasResidual` (ordinary place-held derived authority with a declared passive residual contract) | O3 on that authority using its holder-entry witness. Preserve passive representation and check `Residual`/Decode; no write or Uninit effect is invented. |
| `IndependentValueEnd` (independently terminable storage-bearing value/part under a declared end contract) | O12 on that value/part using its declared place witness. No owned storage may die, no termination obligation may be abandoned. The unit includes the resources actually ended by O12; no extra individual release for an authority already included in that effect. |
| `StructuralOrExplicit` | No early individual end. The explicit program operation or structural boundary supplies the end. |

For a stored ordinary alias, choose `StoredAliasResidual` if the resolved storage/type contract provides the passive residual permission and representation. Otherwise choose `IndependentValueEnd` if the contract designates the holder as an independently endable value/part and declares the allowed non-owning, non-obligatory O12 effect. Otherwise it belongs to `StructuralOrExplicit`; a necessary release must be expressed by a declared admissible operation or boundary. This priority is a rule over declared contracts, not a preference between legal candidate requests. There is no fallback from a selected O3 to O12 or vice versa. A declared permission still needs to be established at the request; it is not an assumption that all values of the type will satisfy the requested effects.

A member actually ended by the declared indivisible O12 is not assigned a duplicate individual end. Independent continuing member demands and separate surviving dependencies must be represented until their actual removal, transfer or joint death. Mere omission from the demand table does not remove a dependency. An interface cannot falsely declare that O12 has no owned-storage death. If the necessary permission/effect cannot be established, the plan is not accepted. The initial local witness fragment uses `StoredAliasResidual` with an explicitly admitted passive representation; this is not a classification of every future ERN pointer type.

A value that has no separate termination effect need not acquire an O12 solely because its ordinary reads cease. Its leaf initialization facts can survive until replacement or a structural boundary. An independent value carrying O5 dependencies may receive an `IndependentValueEnd` where its declared contract designates such an end; it is not authorized by the mere need to remove a blocking anchor. A mandatory terminator, early owned-storage death, root free, frame exit, unlock, unpin, task completion, arena reset or user code execution is not a last-use insertion. A mandatory O13/O7/O12 at a structural boundary remains part of the base graph and is not constrained by the no-owned-death rule for *early individual* ends. The inherited `EndAdmissible` check applies to all value-ending effects, including an independently allowed early O12 and a release that would abandon a termination carrier.

This resolves the O3/O12 choice at the B3 interface, without deciding a universal residual contract or type classification on behalf of Spec 4. Spec 4 must instantiate these fields, projections and content permissions by actual type/storage rules. The pure frame-held and declared local holder fragments do not need that future type system to exercise the placement mechanism. A restriction to this fragment in an exploratory proof is not a blanket prohibition of other future contracts.

### B3.5.2. Structural flow used for designation

Compute `Flow0` on the base graph, before individual ends are inserted. This is a syntactic flow of structural roles and declared effects, not a successful-kernel-state analysis. It follows the creation, binding, transfer, storage, explicit end and structural death effects announced by the plan on each corresponding edge. It records roles, holders, origin chains, declared dependencies, explicit end/transfer positions, the end units and the exercise route at each edge. It neither assumes the operations will be legal nor discards an edge because a precondition fails. An unresolved role or incompatible route at a point requiring a unique designation is a formation failure, not an instruction to search for another path. A request using an explicitly ended authority retains the reference to that role so that it cannot be made legal by rebinding it to a new one.

A `store` is a use of the authority installed and of its target witness; a `transfer` uses its source/destination witnesses and the actual content/resources transported. The latter are not ended at the source's last lexical reference, because the role follows the content. Explicit ending requests are uses of their operands until that request; their declared ending effects cut their roles afterwards. Their placement is unchanged. For explicit/structural joint effects, the set of members is derived from the declared ownership/holder/shape relation; unknown membership cannot be used to suppress an otherwise required end. Remote holder and opaque resources are described by declared interface effects, not guessed from local syntax.

For branch-specific definitions, keep incoming role bindings and their declared correspondences distinct until a common binding/route is available. If an edge carries a role only possibly present and the plan needs to perform an individual end on that edge, it must already have a control distinction or common guaranteed binding that designates the operation. In the initial discipline, an otherwise unresolved conditional end is a formation error. No implicit runtime drop flag, probe for an active authority, or hidden dynamic repair is introduced. This is a conservative limit to be exercised with positive twins. Pure control flow may retain different roles when no common designation is needed. When several names are guaranteed on all the relevant incoming paths to designate the same role by an equivalent exercise route for the same end, use the first such name in declared order. This choice changes neither the request nor its rank. It cannot resolve a difference of role or an incompatible route.

### B3.5.3. Ordinary demands and support demands

Each base node has a finite set `Uses(n)` of structural resource roles actually required by its declared action. Distinguish:

| Demand | Source |
|---|---|
| ValueUse | Reading, inspecting, transferring or otherwise using the typed value; distinct from reading a passive identifier. |
| AuthorityUse | Actual exercise and required origin/holder access chain, including derive/store/transfer witnesses. |
| DependencyUse | Required active anchors of a surviving value/place until their designated removal or joint death; not merely until its last read. |
| StorageUse | Usable identity and ownership/capacity state required for an actual operation or surviving resource. |
| ClosingUse | Actual operands and witnesses of explicitly designated closing/terminating actions, including deferred actions, O13 and O7 where applicable. |
| ContractUse | Resources/obligations that a declared interface requires to survive an interval or a transfer. |

A declaration alone or a name in Q is not an exercise. The effect of release and the event/ordering obligations are not inferred from absence of uses. A stored authority's own anchor on its holder, removed by O3, must not be confused with a separate surviving O5 dependency. If a surviving contract requires the same dependency, its demand is retained and legality/contents must be checked. An opaque summary must declare the requirements that survive its operation, even when the caller never mentions them again.

Define `Support_e(x,y)` on each edge of `Flow0`: keeping or ending the unit/role `x` according to its declared protocol requires role `y` until the corresponding action. It includes origin-chain survival, the actual dependencies of `x`, and the designated exercise route of an individual-end template of `x`. For stored aliases the last category follows B3.2.3. It includes recursively the resources required by the route, not every authority that could conceivably provide access. For O12 it also includes the declared place witness. A root or an external role that cannot be ended locally is still a possible support role. Storage and anchor obligations with no eligible early end have a structural or interface demand until the designated boundary. The support relation is indexed by the holder/owner flow: a legal transfer can change it. It is not a global permanent graph of all holders ever used.

The **end-template use** is specified before computing placement: for each end unit, instantiate its O3/O12 template and required route at each structural holder segment. A dependence from that unit to an exercise role is a demand derived from the template, independent of whether the later verifier succeeds. This closes the missing dependency of the initial proposal without guessing new requests after a failure. No successful exercise is asserted by adding the dependence.

**Requirements and modeling assumptions.** Support occurrences are indexed by the relevant edge and actual lifetime segment/activation of the roles and holder/owner relation. A suspension established for one pair of occurrences does not attach to every later instance at the same sites. After transfer, convergence or recreation, the declared substitutions and the still-required creation-edge condition must govern the support; neither an obsolete holder route nor a permanent site-pair flag may stand in for that correspondence. **Open obligations and questions.** The general finite representation of these occurrence-indexed relations and its adequacy remain open.

**Suspended route.** Let x be a stored role whose holder-entry route exercises `Modify` over its holder through a role p, or through the root. A distinct role c suspends that route when c derives, directly or transitively, from p (or from that root) and the footprint of c may contain a leaf of the holder of x. If x is still required on the edge that follows the creation of c, then `Support(c, x)` holds from that edge on, as part of the same least solution. In a cohort, the end of c precedes the end of x. The rule concerns the recorded individual-end route; it does not select a different exercisable authority or test a request for legality. The support occurrence follows the structural role maps and is restricted to the applicable lifetimes of its roles. Explicit ending requests and group effects retain their declared effects; their interaction with the added support, relocation, nested provider routes, conditional role presence and repeated activation is a specific proof and expressivity target, not a claim established by the O3 fixture script.

### B3.5.4. Backward equations

**Requirements and modeling assumptions.** Reference equations for a finite elaborated graph. For a finite set X of roles let

```
close_e(X) = least Y such that X ⊆ Y
                         and (x ∈ Y ∧ Support_e(x,y)) ⇒ y ∈ Y.
```

Use the analogous closure before each node. A role is a structural variable at this stage, not a claim that the corresponding authority is active. The equations use the base graph's explicitly announced definitions, consumes/ends, edge substitutions and demands. For a base operation with multiple outcomes, normalize the effects to edge blocks so each outcome has its own definitions, consumes and role map. A structural end of a group consumes the roles actually included by its declared effect, and has the demands of its actual exercise/contract, not a fictional sequence of independent releases. Transfer maps roles to their continuing destination positions, rather than treating transfer of a resource as its death.

```
Out(n) = union over outgoing edges e=(n,m)
         of inverse_role_map_e(LiveIn(m))
LiveIn(n) = close_before_n(Uses(n) ∪ Persist(n)
                           ∪ (Out(n) \ (Def(n) ∪ Kill(n))))
```

`Persist(n)` is the declared lifetime demand of a surviving structural-only/interface resource or dependent value; it is generated from structural effects/contracts, not from a failed operation. Role maps and the `Def`/`Kill` sets must respect each outcome. Apply edge closure in the successor coordinate system after role substitution; retain the edge-specific sets `L_e`, not just the union. At a join, liveness for a common predecessor is a union of possible future uses. At an exit, use the actual continuation/interface requirements, empty only where none is required. A non-escaping trap has no continuation. A loop uses the least solution of these monotone backward equations, not an unrolled list of future concrete executions. A role may remain active throughout an execution with no actual later use if its future use is still possible in the control graph. Path sensitivity means edge-sensitive frontiers, not prediction of future values or a universally earliest dynamic end.

The suspended-route support facts of B3.5.3 and the backward demands are computed as one least solution: start with the structural support and bottom for the additional facts, add a suspended-route occurrence only when the required-edge premise is established, and close under the stated equations. No unconditional overlap edge and no arbitrary maximal solution is substituted. For finite structural role/edge sets this is a finite monotone candidate construction; prove the role-map and loop cases explicitly.

The support closure is essential even where a role has no ordinary use: an end template using it counts. A cyclic support component may have a finite liveness closure; it is not rejected merely for existing. At a concrete individual-end frontier, precedence constraints on the pending operations are handled separately in §B3.5.6. A future explicit kill is not removed or delayed to satisfy the equations. If an earlier explicit kill conflicts with a later requirement, the resulting formation/legality obligation fails unless the declared role flow removes or changes the requirement. In particular a use after an explicit end is not repaired by extending the killed role.

**Open obligations and questions.** Formal targets: define `Flow0`, effect/role-map well-formedness, supports and the least solution precisely in the initial graph fragment; prove the computed demands cover all uses of the designated graph including inserted requests. The proof must not take that coverage as a premise of the end-template construction. Edge-specific substitutions, aliases introduced in loops and summaries for dynamic regions require explicit hypotheses or implementation in the formal model. These equations do not establish that all paths are safe.

### B3.5.5. Frontier construction

Normalize each base edge into a sequence with explicit pre/post boundaries for its original actions; a branch outcome has its own edge block. Use the role flow and the least liveness solution to designate an individual end when an eligible role's last required segment ends. The reference construction is:

1. Treat entry-provided roles permitted to end locally and new roles at successful definition as entering their first segment. An unused newly created ordinary alias has a frontier immediately after its creation, unless the same declared action transfers or ends it.
   The segment of an `IndependentValueEnd` unit does not begin when its place is created. It begins at the first operation that establishes, in the place of the unit or in one of its parts, something the end of the unit would end: an initialized leaf (O10, O11, a construction, or the destination of an O4), a held authority (O8), or an attached dependency (O5), which requires no initialized leaf (S1 §64). That operation plays the role of the definition in step 2: the frontier of the unit is never placed before it, and a unit not required afterwards ends at its post-action boundary, even if no read follows. A unit with no open occurrence has no individual end. While an occurrence is open, each such operation is a demand of the unit and opens no new occurrence; in particular a resource-preserving write (B3.3.2) does not. After the end of the unit, the next establishing operation opens a new occurrence, with its own segment.

   An O4 that moves a unit carries its open occurrence to the corresponding destination position, where the destination-side template applies (step 2): for the unit so carried the O4 opens no occurrence, and no end of it is placed at the source. For each unit that is not itself moved, decide by structural containment of the source and destination positions, before any occurrence is updated. An intersection of footprints is not containment. If the unit contains the destination and not the source, whether it strictly encloses the destination or corresponds to no source unit, the O4 is an establishing operation, and the transported value becomes one of its constituents (step 4). If the unit contains the source and not the destination, the O4 is a demand (S1 §63.3 requires the source leaves to be Init); the moved constituent leaves the unit and no longer contributes to its frontier; the occurrence of the unit stays open while something its end would end remains in the unit, and otherwise closes without an individual end. Such a closure is an occurrence-flow effect only: it is not O12, does not change `Moved` into `Uninit`, and does not discharge any surviving obligation. If the unit contains both, the O4 is a single demand of that unit: the constituent moves from the source position to the destination position inside it, the occurrence of the unit stays open with its creation rank, and the constituent keeps contributing to its frontier. Storage owned at the container level is not moved by a field transfer (S1 §63) and does not change the class of the unit. **Requirement.** If the unit at the exactly corresponding destination position already has an open occurrence when the O4 is requested, the role map is ambiguous and formation fails under step 5. For example (HC-04), take two single-leaf units with individual ends, an initialized source and a fresh destination. Of the establishing operations above, only O5 can open the destination occurrence while leaving the leaf uninitialized. If that occurrence is still required when O4 carries the source occurrence to it, formation fails. If the contract permits, attaching the dependency to the source before the transfer or to the destination after it avoids this collision.

   An occurrence still open on a backedge remains open under the role correspondence into the next iteration. If the flow would require two simultaneous instances of a role where the mapping must be unique, formation fails under step 5. A further demand of the same open unit does not by itself create a second instance. No end is inserted merely because an iteration finishes.

   This rule concerns the individual value end only, not the storage's identity or its structural closing or termination obligations. Duties carried by an uninitialized or empty place remain subject to `EndAdmissible` and the actual structural operations. The rule introduces no legality-directed insertion and replaces no declared explicit end. **Open obligations and questions.** The adequacy of this occurrence mapping, including zero-size content, replacement and reuse, remains to be established in the reference reconstruction.

2. For each transition from a required segment (including a definition and a use in the just-completed node) to an edge where the role is not required in the future, designate its eligible end at that edge's earliest post-action insertion boundary. A role live before a branch because one successor requires it, but not live along another successor, ends on the latter edge. A transferred role uses the destination-side template, unless the interface consumes it out of the local end discipline. This rule uses the full support-closed demand sets.

3. An explicit ending operation or declared group death that already ends a role is not followed by a duplicate end of the same role. A role of an individual end class whose last required use precedes a structural operation receives its individual end at that earlier frontier, even when the declared effect of the operation would also end it. A structural operation is the designated end of a role only when the operation itself requires that role, or when the role has class `StructuralOrExplicit`; in either case its declared effect must actually end the role. Preserve the actual structural request and verify its preconditions; do not assume group death legal. An explicit release is itself a use, so its role is not implicitly released before that explicit release merely because ordinary reads stopped.

4. A unit ending through O12 subsumes its declared constituent ends. All constituent support/use demands contribute to the unit's frontier. A surviving constituent with an independent continuing use prevents that early joint end under the same equations. If a unit has no early-end class, keep its structural/explicit obligations. It is not promoted to an early-end class to resolve a failing closure.

5. Form the finite cohort of requests at each selected boundary and order it as below. The constructed graph is the only plan submitted to the forward verifier. No re-placement after a failed verification. If the role map is ambiguous, a required individual operation is not representable at the frontier, or the cohort ordering has a cycle, report the corresponding static formation error.

The first-to-last segmentation is on structural occurrences, including iteration activation and actual branch edges. This prevents a second implicit end simply because the unaugmented role flow still mentions a dead holder, and prevents repeating an idempotent-effect O12 as a placement algorithm. For every applicable execution of a role's segment the target is exactly one end if the role is locally ended, or its specified transfer/joint death/explicit end, not a duplicated request on the same live identity. A path that never reaches a frontier (e.g. divergence/nonactivation) does not acquire a fictional end. The role-presence and frontier uniqueness properties are formal obligations, in particular on backedges and multi-outcome edges; they are not established by this textual algorithm alone.

### B3.5.6. Simultaneous ends: deterministic precedence

At one insertion boundary, use a directed precedence graph on the actual pending **requests**, not on the entire kernel's holder graph. For distinct requests A, B add A → B when:

- A ends a descendant whose surviving activity would prevent B from ending its origin;

- A ends the dependent value/removes the applicable anchor whose survival would prevent B from ending its anchor;

- A exercises or structurally requires a resource that B ends; include the holder-access route and its required support chain;

- A ends a role c that suspends the recorded route for a stored role x ended by B, with the suspended-route support established under B3.5.3;

- A is an earlier phase of a single declared protocol or a declared constituent ordering that must be respected.

These edges come from the declared resource roles/effects and templates, not by testing the kernel for legal permutations. Compute them conservatively from may-dependencies within the cohort. Do not add a self-edge for a dependency removed by a single indivisible O12/O7/O13; such a joint effect is checked against its actual preconditions. For an original explicit or structural operation following an inserted cohort, its relative position is fixed by the base plan, not a competing candidate. The rule does not imply that every prerequisite of an operation can be expressed by these edges; the forward check remains necessary (effective rights, external descendants, pinning and surviving anchors among others).

Among currently unconstrained requests choose the greatest canonical creation rank. For an ordinary role use the ordinal of its creation site in P23 structural elaboration. At equal creation ranks select the greatest result position and then the greatest structural projection in the canonical structural order of the elaboration. For roles of different activations use their canonical structural interface or activation slots. Slots are not an extra tie after projection. In straight-line code this selects the newest otherwise unrelated creation first. A transfer carries the creation rank of the transported role while changing its end template.

Where distinct incoming identities are represented by one explicit common interface position under B3.2, the common role has the rank of that position after the join. Stop using predecessor creation ranks to break ties there. The common position belongs to the structural order fixed before forward verification. A passage of the same role without a merge does not renumber it. A later actual merge applies this rule even to transported roles. Create no authority at the join. Preserve separate slots or justified summaries for simultaneous instances. Neither iteration count nor runtime identity breaks a tie.

**Assumptions and outstanding obligations.** Index common positions at the interface in declared structural order independently of traversal of predecessors, preserving the relative order of existing creation sites. Establish determinacy, mixed comparisons and P26 invariance, including errors. For example, initial definitions of p then q and backedge definitions of q then p would give opposite last-created orders. With common positions p below q and no precedence edge, both paths designate q then p at the common end. Without a compatible correspondence an operation requiring a single uniform role fails formation. There is no claim of a universal chronological runtime order.

**Requirement.** If the precedence graph of a cohort has a directed cycle, designation of those separate ends fails. Do not try another exercise route, insert an exterior end, replace an O3 by O12, combine requests into a new group end, or search for a different earlier placement. Existing base-plan joint effects remain admissible in their own domains. This is not a prohibition on all holding cycles or on all support cycles. In particular, some kernel cycles have legal closing plans and some direct frame exits are legal without individual ends. The policy may conservatively refuse a source that would have another legal plan.

### B3.5.7. Explicit control, limits and diagnostics

Explicit source control is obtained through the admissible operations, transfer/consumption, scoped execution, declared termination protocols and deferred actions. A legal `transfer` can change the holder-entry route and thereby remove a dependency on an old handle. Its source expression and invocation contract remain B4/Spec 4 work. No new source `end` or `release` syntax is specified; `end self` remains limited to its use as terminator notation. If a concrete source case cannot be expressed with the existing constructions, report it as an interface design question rather than silently adding syntax or letting the compiler choose a different plan.

Diagnostics distinguish ambiguous designation, unsupported role multiplicity, unschedulable individual ends, unavailable witness, missing Init/content fact, pin or surviving anchor, failure of a declared termination duty, and provider/capacity obligation. A diagnostic may point to a preceding `store` or end that caused loss of a route, without turning its suggested source rewrite into compiler repair. The first failing request in source order is not a semantic placement input.

**Inherited conditions and requirements.** No early implicit O12 may be used solely to close an inner unit by ending an exterior place. An independently designated end of such a place according to its own uses and contract can occur earlier, if legal. Distinguish those two situations. No artificial O12 of every local before O13 or O7. A legal structural/explicit O12 of a root is not prohibited: its main place remains usable, though its actual owned-storage effects and obligations must be verified. No automatic free, unpin, unlock, resetLock, wait, join or destructor as a repair.

### B3.5.8. Placement results and refinement

**Evidence.** A162/A163, `cy`, the twins and the new witness statements show that legal placement matters, even with no automatic destructor. They do not prove that the selected discipline is complete or that all construction-only states are closable. The exploratory study exercises the rule on all seven scenarios using fixed contracts and rederives the candidate schedules; the exploratory designation reproduces the nineteen O3-oriented annex plans, but C03/C04 show that the full end-class and activation rules are not realized by the exploratory functions.

**Inherited obligations.** CF-T50 and F3 remain intact. Even a release without an `acc` or `validity` event can change exercise, future legality, dependencies or allowed outcomes. O12 without owned death can change content validity and Init. A legal early end does not imply its physical realization may be freely moved. A pure authority marker may be erased only under C29 and the required correspondence/ordering obligations. Alternative placements require proof preserving the behavior and legality of the designated semantic plan, including actual validity/access/lifecycle/handoff events and observable content. The absence of one event class is not a general equivalence lemma.

## B3.6. Path-sensitive static judgment

### B3.6.1. Local finite fact domain

**Requirements and modeling assumptions.** The initial judgment uses a finite pointwise domain over the resolved local graph and its declared finite interface facts. It does not enumerate alternative concrete paths or solve arbitrary predicates. An analysis state is `Unreachable` or a product of the following components, with roles interpreted by a relation to concrete configurations (not by a single numerical assignment):

| Component | Facts |
|---|---|
| Control | Current region/frame/activation roles; actual bindings, registration and exit-class roles; compatible continuations. |
| Presence / initialization | May/must presence and usability of each role; per-leaf subset of Uninit/Init/Moved. |
| Identity | Exact or unknown role correspondences, freshness/non-alias facts, allocation and eligibility history; declared storage shapes. |
| Authority | May/must active, kind, mode, holder, origin and footprint membership; declared exercise routes. |
| Relations | May/must structural parts, ownership, anchor/dependency edges, origin and holder access relations; relevant disjointness/containment facts. |
| Content | Available, type-valid, exact value (if declared) as separate facts; active stored access relation, passive/residual and observed content contracts. |
| External effects | Pins, lifecycle and grant facts, completion and termination obligations, declared concurrent guarantees. |
| Provider | Owner/isolated slot relations, live units/capacity obligations, static shape/identity contracts. |

For each finite ground atom use possible truth values `{true}`, `{false}`, `{true,false}` (unknown); for finite-valued fields use sets of possible values. The empty possibility set denotes unreachable only when justified by the fixed rules (e.g. incompatible refinement of a known fact); no arbitrary inference of unreachability from an unproved precondition. Represent binary relations pointwise, not as Cartesian products of unrelated unary possibilities. `May` relation membership is a possible true atom; `Must` membership is a singleton true atom. Stable declared facts have a separate contract origin. Actual dynamic byte ranges, opaque families or unbounded values are not forced into an enumeration; use their declared finite projection/summary facts with sound interpretation, or the needed fact is unknown in this fragment.

The normative vocabulary for a resolved graph consists of the role/field atoms above, finite instantiations of the operation/contract premises, the declared outcome predicates and their projections, and fixed derived queries below. It does not grow by arbitrary compiler theorem discovery. An interface summary exports a finite list of such facts and the update/kill rules they induce. Extension of this vocabulary to future resolved operations is part of their normative contracts, not a compiler-specific refinement level.

Concretization `γ(A)` is over raw configurations and associated identity/contract interpretations in the independent B1 domains. It includes every compatible possibility, not just legal continuations. It does not require the future plan to succeed. Every accepted entry fact must follow from initialization or an independently checked interface guarantee. `Unreachable` has empty concretization and is not obtained by declaring an illegal request impossible. Relate each abstract role to a concrete fresh instance at each applicable configuration. The proof of this relation, including absence of coexisting instances in a singleton role, is required.

### B3.6.2. Join and fixed proof queries

Join of reachable states is pointwise union of possibility sets (equivalently intersection of must facts, union of may facts). `Unreachable` is the identity of join. Require compatible structural/interface bindings under the declared edge substitutions; an unsupported common binding remains unknown, never a choice of one incoming identity. No general disjunctive state, correlation between unrelated atoms, or preserved arbitrary path predicate. A relation between two roles is a first-class atom, so pointwise join does not discard that vocabulary. At a use after convergence a fact must be guaranteed on all incoming abstract states, not true on at least one path.

Use the following fixed conservative proof queries in the local fragment. A required primitive fact must be a singleton true fact or a fact obtained from the declared fixed query/contract rules; a required negative fact must be singleton false. Logical conjunction/disjunction/negation use their three-valued truth tables (unknown cannot prove a positive or negative obligation); finite universal quantification requires all instances guaranteed, existential quantification requires a designated witness or a guaranteed instance where the inherited clause allows one. Exercise existence is restricted to the designated witness as specified above. For absence of a possible obstructing path, use reachability in the may-relation graph; to prove a required positive structural path use the must-relation graph. Include empty-footprint edges where the clause concerns authority identity or dependency rather than footprint. These are sound conservative queries to be proved against the concrete relation, not complete decision procedures for arbitrary `HasRight` or heap properties. For an opaque family, the corresponding declared summary query must cover every member; absence of local enumerated members is not absence of obstacles.

Derive `ExercisableAt` by the designated finite holder route, checking actual role/holder identity, usability, effective rights for each required footprint and current frame at every required step under §43. Derive effective rights using the origin/mode/footprint facts and the exact S1 rules: a may-blocking incompatible derivative prevents a definite restored mode unless a guaranteed inherited exception applies. Use the same rule for `HasRight` over the designated region; empty footprint cases still require the other operation preconditions. `AnchorOrder`/`AnchorOrderHeld` use the exact structural/extended ancestor queries; remote anchors follow §B3.8. No right is inferred solely from I1, holder identity or a raw passive pointer name.

### B3.6.3. Operation transfer rules

**Requirements and modeling assumptions.** Compute forward abstract effects from the designated request and its announced outcome, never to choose a new request. For each operation use its inherited precondition formula with the fixed proof queries and the type/storage/abstraction premises. A positive proof of all required clauses (including those of the concurrent interface) is required at every reachable request. If the proof returns unknown, the judgment is rejected. For the forward calculation use the *announced effect*, not the fact that the proof succeeded; accumulate obligations separately and decide them on the final joined facts. No failing transfer creates `Unreachable` or removes the corresponding path. This permits ordinary monotone dataflow without hiding an illegal prefix.

Reference effect lifting for finite ground facts:

- Unmodified fields retain their possibilities only under the exact frame/effect condition (and stability under allowed interference). A definite assignment changes the field to its specified singleton. An unknown conditional update joins the old and updated possibilities; a known condition selects its specified branch. A write to a may-target updates all may targets conservatively and only must targets definitely. Role substitution after transfer is the structural correspondence, not an assumed alias identity.

- Bulk effects O12/O13/O7 and concurrent counterparts compute the may and must affected roles from the inherited ownership/holder/dependency/region relations. For every definitely affected role apply the corresponding field update; for possible affected roles join updated and retained facts; no effect on a proven unaffected role except under a declared interference. Killing a role clears its exercisability/content usability and records its actual identity end; does not make a surviving owner or neighbor dead by association. Use exact group effects, not repeated per-leaf O12.

- Conditions and effects of O1–O5/O8–O16 use §B3.3 and the full frozen clauses. For O4 check the correspondence and transport of anchors, holders and owners, both rights and resulting-state checks. For O8 verify the prospective holder/anchor update and §65.5 using its abstract post-effect; a pre-state right is not sufficient. For O3/O12/O13/O7 verify all descendants and surviving anchors with the correct exception and actual dead set, not just may-edges intersecting nonempty footprints. For O11 respect the declared discipline and potential content changes; for C18 preserve its exact distinctions.

- Creation on the successful outcome adds fresh role instances, using `ControlFrameCoherence` and the provider/shape/identity contracts. A permitted allocation `fail` preserves the old state and does not create bindings. An interface issue/failure has its own declared effect; no general preservation assumption. For calls, captures, tasks, arena protocols and other abstractions use their declared local effects and update vocabulary; if the necessary summary is absent, the full-language case is not settled by this fragment.

- For a definite content write, replace the relevant content fact under the declared contract; for an observation, bind a new justified result, forgetting the earlier observation's exact value except under an independent stability guarantee. On an uncertain update, join possibilities; do not empty V to make an obligation vacuous. Preserve the distinctions in §B3.9.

These rules specify the intended lifting discipline, including the fixed join and proof operations. The exact grounding of all kernel predicates (in particular dynamic shape/footprint summaries, the recursively exercisable route predicate, and all O12/O13/O7 affected-set queries) must be instantiated and proved in the reference reconstruction; the exploratory judgment demonstrably omits required controls. They are not claimed implemented by these descriptions. The initial finite fragment uses finite ordered shapes and explicit interface roles with decidable declared predicates; no unrestricted certificate language is authorized. Any additional proof rule needed for ordinary supported operations must be made part of the common judgment, not a private compiler option. The missing full grounding is a reference reconstruction obligation, not a delegation of normative acceptance to Spec 13.

### B3.6.4. Branches and refinements

Keep facts on each semantic edge until convergence. Refine by the declared discriminant/binding of `is`, `match`, or an issue result; by the elaborated defined safety control (e.g. bounds check before request formation); and by fixed facts of the declared control outcome. The refinement must be sound for all observations of that outcome and may propagate through subsequent operations/joins only while the fixed effect/stability rules preserve it. A known impossible declared outcome may be `Unreachable`; an unproved safety condition does not permit discarding the failure edge. A dynamic safety test is a defined semantic control operation before a dangerous request, never a `reject` converted to an error. B1-P08 and S1 §4 control this distinction.

No generic symbolic equality between arbitrary user predicates on different branches. In `if c { init(x) }; if c { read(x) }`, where c is not statically known and no declared refinement links the tests, the joined initialization fact is `{Uninit, Init}`; read is not justified. Initializing on both paths or placing the read inside the initializing branch is the positive twin. The ordinary `if i < len` does not automatically introduce a reusable bounds theorem into the normative judgment; the elaborated bounds check of an index operation supplies its specified success fact. A realization may eliminate a redundant check only with the required proof, without changing semantic acceptance. This restricts the initial analysis without asserting that all disjunctive domains would be infinite.

### B3.6.5. Loops and fixed point

**Requirements and modeling assumptions.** Each loop's header state is the join of the entry edge and all reaching backedges (including `continue` after its B2 exit plan). Solve the forward equations by the least fixed point in the information order of possible-state inclusion, with `Unreachable` bottom, the declared entry state seed and the edge transfers above. No unjustified equality of concrete states across iterations. The exit states are the actual break, condition and escaping edges, not the header state alone. The backward demand fixed point is separate and precedes this forward check.

For the finite local fragment, primitive possibility sets have finite height and the update and join definitions must be monotone in that order. A Boolean guarantee query that holds for all represented possibilities is antitone in that order (truth ordered `false < true`); its failure predicate is monotone. Queries returning abstract values must state their own output information order and prove the appropriate variance. Adding possibilities cannot turn an unproved universal readiness condition into a proved one merely by loss of precision. In particular, readiness is a separate obligation, not a transfer that drops failed paths; updates conditioned by unknown facts conservatively join. The formalization must establish monotonicity and coverage, not assume a chosen worklist will converge. If a contract requires an unbounded fact or repeated live identity outside the role model, it needs a declared summary abstraction; it is not handled by arbitrary widening thresholds or iteration limits. A finite projection must have sound role-renaming and loop-entry/exit correspondence. No loop annotation is required in the supported local fragment; the need for future contract annotations is an open interface matter.

A local scope created on each iteration has fresh semantic identities; its required O13/closing plan executes on every reaching exit from that activation, including continue. A carried outer resource is not ended on each iteration if there is a backedge/future use. A reset of a reusable still-live place is an explicit/structural operation with its own conditions. A pin, surviving descendant, anchor, skipped reinitialization or unfulfilled terminator cannot be widened away. Termination of the compiler's dataflow is distinct from termination of the source loop.

### B3.6.6. Acceptability and scope of determinability

The static judgment requires all local formation/route obligations, every reachable request's readiness and effect/content obligations, all contract/closing duties on their applicable edges, and independent interface guarantees needed for allowed rely. In the finite local fragment the above rules are intended to give a deterministic conservative calculation with a fixed vocabulary and queries. A conforming implementation must preserve that result. The general shape/contract/summary interface, exact local transfer/query instantiation and proof of finite-domain adequacy are open obligations of B3 and its receiving blocks, not evidence that the whole-language judgment is already decidable. No arbitrary SMT timeout or compiler-dependent proof search may define acceptance.

## B3.7. Exits, deferred uses, mandatory termination and provider

### B3.7.1. Structural exits

**Inherited conditions and requirements.** Consume the B2 graph and exact scope suffix: innermost first, actual selected actions in their single LIFO registration order, actual created units and bindings, required O13 for every automatic owned unit, O7 for a semantic frame exit, C6/C7 as applicable. Preparations and result transfers precede invalidation as required by their actual protocol. Individual ends may appear before, within or after the selected actions at the computed frontiers, not by reordering the actions. A value passed to a surviving destination cannot be silently released to unblock the source scope. An ordinary nested scope does not create a semantic frame; O7 is not its substitute for O13. O7 has its own legality and reanchoring to the first surviving active origin, including a place-held origin. No O7 for initial/base frame. `ScopeClosed` is a success postcondition composed from actual steps, not an input filter, nor a theorem that every legal prefix can close.

**Requirement.** The exit summary includes actual ended content, inactive authorities, lost/retained anchors, moved holders/owners, dead storage identities, surviving dependencies, pin and termination facts, provider reclamation, ordered actions and event obligations. It is calculated from the requests actually designated. A successful prefix is not successful closure; if a designated request fails static readiness the program is refused. B5 will supply the remaining changing issue-class and error-composition edges. No guarantee of closure after B1-D01 trap, during nonactivation, or on every diverging path. The continuation facts on landing require all structural obligations actually completed.

### B3.7.2. Deferred registrations

**Inherited conditions and requirements.** Delayed evaluation by default: uses of resolved bindings occur when the action is selected/executed, not merely when registered. Capture preparation evaluates only what the declared protocol evaluates at registration, and registration exists only after successful preparation. Immediate preparation still leaves a real content/resource obligation, even if a filtered action is later skipped. A skipped `errdefer` body contributes no body uses on that exit, but its prepared resources still need a disposition. Respect B2 restrictions on escaping actions and the actual ordered action graph; later actions see earlier actions' effects. Liveness is computed over these actual selected edge blocks, without arbitrary hoisting across registration or filtering. At an uncertain registration/filter use the B2 control distinctions; no independent dynamic drop mechanism. B5 completes failure/issue classification and B6 general callable capture interfaces.

### B3.7.3. `EndAdmissible` and duties

**Inherited conditions and requirements.** DS-B2-2: at every value-ending boundary, establish `EndAdmissible_T(Γ,p,k)` for the actual ended value/part/owned descendants. This includes replacement, partial initialization, zero-size carriers, endings of already Uninit owners with live owned roots, O7/O13, and release insofar as it abandons a carrier's declared responsibility. Distinguish carrying a duty from fulfilling it. A legal transfer propagates the duty to its receiving place/interface under the declared contract; a verified explicit terminator discharges it under its exact effects and outcome. Mere abandonment of a name, passive handle release or scope landing is not discharge. No implicit terminator, no general leak-freedom theorem, no universal linear type rule.

**Modeling assumptions.** Abstract interface `TerminationFact(role, protocol, phase)` records a possible/guaranteed outstanding duty and its declared carrier relation. A path with a possible outstanding duty cannot justify an end requiring none. A successful protocol updates the phase only according to its declared completion guarantee. Transfers preserve and relocate duties according to their contract; joins take the possible outstanding union, with must facts intersected. The exact type-level property, decomposition of partial/zero values, generic constraints and encapsulated verification belong to Spec 4 (B2-R08). B3 checks the abstract contract rather than inventing a destructor or concrete linear type. EX-22 completion-bearing task handle remains a candidate instantiated by B4/B7/Spec 4, not a universal obligation of every task handle.

**Inherited.** A mutex grant legally abandoned under C18 can leave the mutex unavailable indefinitely; grant presence alone is not a generic exit blocker. Actual pins, surviving authorities/dependencies, type/protocol-specific duties, and ordering conditions are checked. Observation of completion C8 is not consuming the handle by itself. No `resetLock`, unlock or join is invented on a path merely to make it close.

### B3.7.4. Provider and reuse boundary

**Inherited obligations.** B2-R01: keep `LocalPlaceSchema`, actual activation and binding creation, fresh iterations, legal partial entry and target/exit relations. B2-R02: use `ProviderOK`/`Hyg`, isolated slots under A165(b), exact O14 and O13 contracts, A180 place-count capacity fragment and `H-dealloc` on allocated identities. The budget must cover live created units, prepared temporaries and deferred-action storage until lawful reclamation; no release of capacity because O12/O7 only kills a logical region. The physical shape/byte/alignment/metadata/provider relation and truthful allocation/deallocation are still obligations. No general physical stack or deallocation theorem follows from A180/A193. B3 uses the provider proof as an independently established interface fact and tracks its effects on every edge; it does not reopen B2's closed proofs. Missing invocation/realization cases remain with B4/B8 and the relevant realization specifications.

## B3.8. Interference and concurrent validity

**Inherited conditions and requirements.** Preserve P33 rely/guarantee under an invariant established independently, not assuming C51 or the program's acceptance. A local analysis state must be closed under the allowed remote steps or weakened according to their declared effect before a request is justified. No assumption that the remote steps leave V empty or immutable, that a frame's root implies exclusive context access, or that observing a value ensures its exact contents remain stable. Track possible interference on holders, anchors, pin/completion, observed content and provider facts; use only stability derived from rights and actual contracts. Local route selection does not prevent a remote operation allowed by its contract from invalidating the route; verify readiness under the rely. A nonactivated request remains pending; subsequent retries must satisfy their actual conditions in the permitted states.

| Inherited concurrent family | B3 responsibility and boundary |
|---|---|
| C6/C7 | Exact actual global exit/termination and reparenting, surviving authority/anchor facts. No implicit wait or fake completion. B7 verifies global guarantees. |
| C8, C16–C18 | Separate invalid request from legal nonactivation/observation. Abandoned grant may be legal; no inherited `sw` by recovery alone. |
| C22 | Respect guarded/controller and interface restrictions for actual operations; no direct ordinary access or fake release to circumvent protocol. |
| C27–C29 | Preserve actual lifetime/access/sync classifications and order; no inferred `hb` from O3 or mere rights restoration. |
| C35–C42 | Atomic/Synchronized/Confined are storage disciplines, not access modes. O11 can change content under Observe where permitted; ordinary access to Atomic has exact C42 rights. No implicit Atomic observation or non-Atomic rf. |
| C43–C46 | Context capability includes noncurrent-frame authority under C43; current-frame exercise separate. Loss/gain and handoff conditions require actual ordering. |
| C47–C50 | Preserve actual publication, completion/join, controller `rf`/`mo`/`sw`, recovery and lifetime order; no publication by a bare authority restoration. Physical correspondence is stronger than abstract `ok`. B7/B8 and realization retain these obligations. |
| C51 | Local obligations contribute to independent event-safety composition; C51 not a trace filter. |

**Evidence and outstanding obligations.** B2-R07, H19 and corrected É-1: a remote O5 may attach an anchor to an accessible result under the actual result-frame extended-ancestor condition. The anchor need only be active; not automatically exercisable or possessed by the requesting context. The caller holding an owned root does not prove that no remote anchor can block O13. A188 demonstrates the issue and twins; A189 is limited to its reported conditions, not a general interference guarantee. B3 must consume a declared guarantee excluding unannounced blocking effects or accounting for them; B7 must establish it under justified invariants and all relevant steps. No rejection of all legitimate cross-context dependencies or assumption of quiescence stability.

**Open obligations and questions.** B1-R06–R08 and B2-R07 remain in B7: spawnVal/C5 transport and contents, `EffectHandoff`/`SyncOrdered` and coverage, O11/Atomic/Synchronized operations, lifecycle, completion/cancellation and real `hb`, provider effects and inventory. The proof obligations here are the B3 local interface and readiness under a stated rely; the rely cannot assume the desired soundness conclusion. Resolve any incompatible assumption at this interface before validation. No new concurrency model rule is adopted. Textual comparison against C35–C41 and C44–C51 confirms these receiving boundaries: C37 `rf` consistency is not a state-local precondition; C39 distinguishes successful O11 RMW, failed-CAS observation and empty-region store; C45 loss markers are not validity events; C46 does not replace LifetimeOrdered; C48/C49 recovery publication can synchronize through actual `rf` and memory orders, but does not restore missing order from the abandoned holder. This is a textual check only, not a verification of the B1 Lean definitions or a concurrency proof.

## B3.9. Content correspondence, eligibility and identity

### B3.9.1. B1-R02 — `StoredInv`, `HXfer` and request coverage

**Inherited evidence.** B1-P09 preserves passive content independently of `StoredAccess_S`. Authority activity and contents are different facts. `StoredInv` consists of `VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`. A120–A124 establish their preservation under exact fragment hypotheses (including `HXfer` for transfer, plus the chain hypotheses on domain/observed shared writes, initial invariant and `DDSound`); no general preservation for C5 follows. `witness_transfer_needs_hxfer` is a successful kernel transfer of an Atomic holder into a non-observed destination without the required V representation. A kernel-ok transfer is therefore not sufficient for the typed fragment's content correspondence.

**Requirements and open points.** At each designated O4 request in the B1 representation fragment, require exact `HXfer` as an independently justified state-and-request obligation, in addition to the O4 and declared type/representation contracts. Establish a source-to-destination correspondence for every moved holder and relevant content; transport existing entries or a legitimately specified value source, never synthesize V content from an authority identity. For the initial fragment require the source/domain compatibility facts that establish `HXfer` through the actual B1 definition. A transfer for which these facts are absent is not justified *in this representation fragment*. A more general ERN transfer may be supported by a demonstrably adequate enriched representation with an explicit correspondence proof, not by a general language ban on observed-to-local transfer. Need a positive transfer with stored authority and actual contents across the intended fragment, not merely an empty V example.

At O8 require representation of the installed access, holder/Init and applicable contract; at O3 preserve the passive content of the still-Init holder and remove only the active stored-access relation and its specified anchor. With `StoredAliasResidual`, prove the residual contract; with `IndependentValueEnd`, apply the O12 content-ending effects. For a residual leaf, typed projection of another independent field is admitted only by its projection contract; reading or transferring the entire original type requires its actual remaining validity. No stale authority becomes exercisable from its previous representation. O10/O11 preserve holder/authority relations per S1 and must separately establish coherent new contents; they are not implicit replacements of a stored authority. O12/O13/O7 remove or end content according to their actual effects, not merely by dropping entries that obstruct proof. No fake memory write or universal runtime tag.

**Inherited obligations.** `NoUncoveredAt` (B1 E37) is an obligation on the state and actual request of ordinary operations; `Judgment.wf` alone cannot establish it. A146 supplies it for seven instance forms and the concrete central witness, not a general theorem from `AcceptedInv`; A145 does not consume it. For each relevant ordinary request form, show exact coverage of observed-content effects by the chosen representation/operations under the independently established facts. Atomic and Synchronized observed contents require their declared actual observation/fixing mechanisms; no invented `rf` or access event for a logical holder update. Verify ordinary O3/O4/O8/O12/O13/O7 effects where applicable and ordinary writes/reads against E37. If an ordinary operation cannot satisfy the current fragment's coverage, do not erase the effect or filter its traces. Report the required interface/representation extension. O11 and concurrent creation/handoff coverage remain B7 with B8 generic composition. The overly permissive rely in A147's failed witness is not a proof of universal impossibility of transport.

### B3.9.2. B1-R03 — `ValidityOnce.ends`, eligibility history and `IdsBound`

**Inherited conditions and requirements.** Track a storage identity's actual lifetime separately from its contents and eligibility for representation/observation. O4 changes content and role/owner correspondence, not the physical validity of the source or destination by Moved/Init alone; O12 makes the main place Uninit but usable, and may end the validity of actual dying owned storage. O13/O7/C7 end the actual dead identities. Enter/spawn/alloc create new storage identities, not new epochs of a previously dead identity. A fresh logical identity may reuse bytes only under the concrete provenance/ordering correspondence. C27's actual event definitions prevail; no inferred validity event for a pure initialization change.

**Modeling assumptions.** Local history facts distinguish `(storage identity, content occurrence, eligibility/fixing history)`; a content occurrence is an analysis/history token, not intrinsic identity of an MVS value or a mandated runtime generation counter. A new valid initialization/transfer into a still-usable storage identity may start a new content occurrence. Track removal/reestablishment of the relevant representation eligibility after Moved/Uninit and transfer; a Synchronized fixing tied to earlier content cannot justify a later different content without the contract's actual new fixing or valid transport. Preserve the observed event order obligations and actual value origin. No arbitrary content token creates `validity` begin or event. B1 `ValidityOnce.birth` only concerns its initial fragment (storage begins with content in V and use restricted to creator); it is not adopted as a general ERN restriction on creation, Uninit allocation or spawn by value.

**Open obligations and questions.** Establish the state lemma corresponding to `ValidityOnce.ends` using initial freshness, well-formedness, actual successful transition preconditions and nonrevival of dead identities: identify the dead set of each relevant step, prove each ended identity was live and is not later revived or ended again, lift to the independent trace and the actual validity-event correspondence. Handle transitive owned deaths and O7/C7 jointly; do not count O12 of the main place or Moved as a lifetime end. Keep content eligibility/fixing history distinct from lifetime history. Use the B1 predicate with the exact signature and fields identified in the original evidence and final review. Do not replace it with a new predicate that is easier to prove. B1 gives an argument by cases without establishing the general theorem.

**Open obligations and questions.** Provide the local identity/role/anchor invariants needed for `IdsBound` (B1-P26/R03), including fresh allocation, dependency and holder correspondence, role substitutions under transfer and loop activation, and no reuse of stale designations. A117 commutation has its exact premises, including both existing orders and `IdsBound`; no blanket commutation follows. Establish P26 invariance of designation and verification under alpha-renaming, not numeric newest-first. The full identity and event composition with `EndedCoherent`, coverage and actual observations remains B8. No change to frozen kernel S1/S2 identities or runtime metadata is made.

---

<a id="spec3-B4"></a>

# IV. Invocation and Interface Contracts

DS-B4-1–5. **Open obligations and questions.** B4-O01–20, entry schema independence, destination preservation, modularity, effects under interference and OB-C07. In B4–B6 the letters P and D in the delivery protocol denote places.

## B4.1. Scope and inherited checking model

**Inherited.** DS-B3-1 fixes the elaborated plan before checking. DS-B3-2 places ends according to the last semantic demand, including its supports. Every applicable path must pass. Failure of a planned request gives no license to reorder operands, substitute a provider, switch a passing mode or insert a temporary. P07 separates designation, contents and exercise. P08 requires validity at use. P23 determines local order.

**Inherited obligations.** B3.5 has a partial model. B3.6 remains a set of requirements and modeling assumptions. A423 refutes E380 and E379 encounters counterexamples. B3 F1 and F2 remain open and F3 partial. B4 assumes no soundness theorem for that judgment. Its invocation obligations apply to actual requests and independently defined paths. The reference reconstruction retains the B3 obligations even where a B4 trace happens to succeed.

**Requirement.** An ordinary invocation stays in one execution context. It has a caller preparation, an entry, an installation in the new frame, a body and an outcome-specific continuation. The contract covers prefixes that never reach a return. Yield transfers authority holding. The notation has no implication of coroutine suspension. C5, cancellation and future suspension retain their separate boundaries.

## B4.2. Adopted decisions

| Decision | Operational commitment |
|---|---|
| DS-B4-1 · Modular Invocation Contracts | Check actual arguments through installation against a verified public contract. Check the body from the installed state. |
| DS-B4-2 · Ordered Evaluation and Authority Preparation | Evaluate in textual order. Reserve accesses and direct moves at their operand positions. Complete recoverably fallible entry preparation before the replacement phase. Release all replaced reservations before acquiring any replacement. |
| DS-B4-3 · Ordinary Passing and Frame Protocol | Yield fresh derivatives. O6 creates the frame. Incoming O4 transfers consume the corresponding direct sources in that frame. |
| DS-B4-4 · Effective and Contractual Invocation Protection | Apply O6.3 at entry, then enforce current per-leaf restrictions, actual relationships and any longer contractual commitments. |
| DS-B4-5 · Result Destinations and Surviving Obligations | Prepare the result before deferred actions. Complete the selected closures, deliver last and exit legally. Communicate surviving effects and routes. |

## B4.3. Public contract and modular boundary

**Inherited conditions and requirements.** S1 §64 requires safe interfaces to cover actual dependencies. OB-C07 requires the applicable Transferability/Shareability decisions to be independent of hidden bodies, including indirect calls. DS-B4-1 extends that approach to the full invocation contract. A safe implementation must establish its promises. An external or unsafe abstraction must assign responsibility for each contract obligation.

**Requirement.** Use a public precondition, a relation for every prefix, a classification of stops and a family of input–output relations indexed by outcome. The relations describe the individual operations of an execution. There is no general atomic call transition.

| Public information | Required use |
|---|---|
| Ordered shapes, types, modes, initialization, copying and consumption | Determine the elaboration and the installation obligations for each operand. |
| `parameterResourceRelations` | Describe overlaps, justified separation, projections, origins, holders, owners, routes, anchors, pins and relations between parameters. |
| Global, implicit and administrative requirements | Identify providers, footprints and permitted effects. Include access needed to exercise a provider. |
| Prefix effects | Cover changes, invalidations, consumption, allocations, duties and interactions even on paths that never return. |
| Outcome relations | Account for results, receivers, other reachable places, registers, surviving contexts and authorities, role substitutions, obligations transferred, discharged or outstanding. |
| Eligibility, waiting, completion and suspension compatibility | Distinguish eligibility, legal steps, progress promises and required actual ordering. Retain the framing's compatibility checks. |

The caller establishes the public conditions for the actual roles and represented states, including obligations arising from O4.6–9, without inspecting private locals. The callee justifies the prologue contract for every admissible instantiation, including frame creation, provider installation and actual parameter installation. The body starts from the resulting installed state. Its guarantees must suffice for each epilogue. Neither side may assume acceptance of the requests it has to justify.

**Assumptions and outstanding obligations.** `EntryLocalSchemaIndependence` requires equivalent entry verdicts for fresh well-formed private extensions of the same interface, corresponding projections on old identities and parameters, and preservation of the site verdict through installation up to admissible renaming. Prove separation of fresh roots, transport of exercise and anchoring through O6.2–4, then the installation corollary. A473 compares old projections of candidate effects only. Private layout stays private. Different implementations can require different stack budgets and encounter different resource outcomes.

## B4.4. Evaluation, reservations and the entry boundary

### B4.4.1. Operand positions

Designate the callable, then evaluate the receiver, if present, and the written arguments in textual order. Named association never permutes subevaluations. Each expression performs its own reads, conversions, transfers and nested calls at its position. Predesignating a destination acquires no implicit `Modify`. The operand modes below are design names. They do not fix surface syntax.

**Inherited conditions and requirements.** For ordinary calls, DS-B4-2 supersedes the provisional order “Value arguments first, in argument order, then accesses.” The S2 C5 reference transition for `spawn` remains unchanged.

**Inherited conditions and requirements.** **Ergonomic trade-off under rule 5 (§1).** Both orders allow `list.push(list.len())` under the usual contracts. The note gives that example. Applying its provisional order to a nested call that produces a value would let `v.pop()` run before the outer access in `v.push(v.pop())`. Likewise, in `f(i, bump(mut i))` with a read parameter, `f` could see the updated `i`. In B4 the earlier reservation blocks the nested ordinary `Modify` on overlapping leaves. To request the updated state, the programmer can compute the mutating argument in a preceding statement. B4 accepts this extra step to keep subevaluations in textual order independently of parameter modes (P23) and to protect the earlier access from that ordinary mutation. A permitted copy captures the earlier value. The same rule rejects `f(mut x, x.part)` when `x.part` goes to a read parameter: its reservation is the yielded authority and overlaps the `Modify` right taken on `x`. With a permitted `CopyValue`, the copy is read at its position and leaves no reservation, so this conflict does not arise. With `MoveValue` the conflict remains, since the replacement protocol takes a `Modify` right on `x.part` as well. The default mode of an unmarked parameter of primitive type is left to Spec 4 (implicit copy). Shared and external effects retain the limits in B4.4.4.

| Mode | At its position | Preparation and installation |
|---|---|---|
| `ObserveAccess` | Fresh O1 `Observe` on the designated footprint. | Retain and yield this derivative. Check actual exercise in the callee. |
| `ModifyAccess` | Fresh O1 `Observe`. | End by O3, acquire a fresh O1 `Modify` from the designated provider in the next phase and yield it. |
| Direct `MoveValue` | Designate the source and take a fresh O1 `Observe`. | Use the same replacement protocol. After O6, transfer by O4 to the fresh parameter local. |
| `CopyValue` | Read or prepare a permitted copy now. | Preserve admissible content in Q or legal staging. Install by the specified write or transfer. |

**Inherited conditions and requirements.** A reservation is an authority. It performs no O9 read and consumes no source. A designation in Q carries no independent ownership or authority. A staged value has its own real storage, supports and obligations when required. An earlier nested move may already have consumed its source.

### B4.4.2. Ordinary entry sequence

**The preparation boundary is adopted.** After the last operand, complete every remaining caller-side entry operation that can select a recoverable failure before the replacement phase begins. This includes obtaining the required entry resources. The boundary is a position in the plan even when the replacement list is empty. From that boundary through the corresponding O6 there is no local recoverable preparation edge for this invocation.

| Phase | Order and checks |
|---|---|
| 1 · Entry resources | While the operand reservations still live, complete recoverably fallible preparation under its own contracts. If a failure is selected, follow B4.4.3. |
| 2 · Replacement ends | In receiver then textual argument order, perform all designated O3 ends for reservations to be replaced. Retain the observations intended for yield. |
| 3 · Exclusive acquisitions | Traverse those same positions in the same order. Check each fresh O1 `Modify` in the state left by the preceding step. No upgrade from `Observe` exists. |
| 4 · Implicit access | Process already resolved implicit access requirements in declared order. These acquisitions obey the same boundary. Any future effectful provider needs an explicit plan and a compatible failure protocol. |
| 5 · Result authority | If required, derive the fresh `Modify` authority `r` over the caller's result destination. |
| 6 · O6 | Yield the complete parameter set in one legal entry. Installation in the new frame follows B4.5. |

The boundary also applies when phases 2–5 are all empty. It strengthens the requirement to obtain resources before deriving `r`. It neither fuses the steps nor adds a failure result to O6. Each request still needs its own witness and P08 justification. A blocked acquisition is a rejection. A reservation that prevents the proposed resource preparation cannot be silently released early. No stability across another context's steps follows from local order.

### B4.4.3. Interruption and effects

Before the boundary, the only temporary **argument authorities of this outer reservation protocol** on a recoverable interruption are the live `Observe` reservations of the executed prefix, including any that would have been yielded unchanged. The selected edge must account for each of them by legal, designated ends. There is no fresh replacement `Modify` or result `r` of this invocation to recover. If operands stop early, only reached positions count.

**Inherited conditions and requirements.** This single shape concerns the reservation inventory. Other effects remain. Account for staged values, earlier moves, temporaries, resources already obtained, obligations, and effects of nested calls in the actual state. A permitted kernel `fail` leaves its own input state unchanged and creates no successful binding. Other failures follow their declared contracts. Nonactivation executes no request and performs no cleanup (P33). B2 and B5 govern the applicable suffix, partial preparation and subsequent failure. Do not assume cleanup can succeed. A trap is globally terminal under B1-D01, without semantic cleanup. A failed check is never a recoverable outcome. A prefix cut at an arbitrary step establishes no selected edge.

**Evidence.** In `modify_acquired_before_a_failure_stays_active`, a root write fails after O3 followed by a fresh O1 `Modify`. Ending the derivative restores the write in the twin. Allowing a later resource failure would require tracking fresh acquisitions by prefix. This explains the choice of phase 1. The witness models the states around an interruption, without implementing a capacity failure. The rule makes no claim of zero implementation cost.

**Requirement.** For `f(mut x, g(y))`, if `g` returns and entry resources for `f` are unavailable, preserve the effects of `g` and handle the still-live reservations of `f`. No replacement on `x` has begun. Actual failure inside an entered callee, including a post-entry allocation, follows that activation's own outcome and exit protocol. It cannot be moved to phase 1 by assumption.

### B4.4.4. Stability, support and examples

**Inherited conditions and requirements.** An active reservation bars incompatible ordinary modifications on its covered leaves. It supplies no general snapshot of distinct owned storage, shared mutation or declared external effects. For example, an independently exercisable right may reach owned storage even while its owner is reserved. A permitted O11 can change the content or initialization of a covered leaf under the O11 contract. P08 requires the same logical designation, route, exercise, effective modes, anchors and all other preconditions at use, justified directly or by a stability proof. Never reevaluate an index implicitly or retarget reused bytes.

**Requirement.** In `Flow0`, demand each reservation through its yield, protocol O3 or selected interrupted-edge handling. Include required routes and anchors in `Support`. Prove every end. Releasing a reservation cannot force a later acquisition to succeed if a nested call left another observer alive.

| Schematic expression | Expected contrast under the applicable contracts |
|---|---|
| `list.push(list.len())`, `f(mut x, g(x))`, `f(move x, g(x))` | A nested read can succeed if it leaves no obstacle and all subsequent requests are legal. |
| `f(move x, h(mut x))`, `v.push(v.pop())` | Reject an ordinary overlapping mutation. Computing the mutating argument in a preceding statement is an explicit different program. |
| `f(i, bump(mut i))` | An ordinary overlapping mutation conflicts with a reserved read. A permitted copy captures the earlier value. |
| `f(move x, fallible())` | Before O6 this invocation has performed no incoming O4 on `x`. |
| `f(transform(move x), fallible())` | Retain consumption already performed by `transform`. |

**Evidence and outstanding obligations.** A501 refutes the unrestricted one-step claim E485. O7 of the holding frame can end the reservation and kill its local even without O3. A468 preserves the stated initialization projection and excludes a newly active covering own-mode `Modify` under its restrictions, including the O11 exception on the leaf. A469 derives usability and absence of effective `Modify` from `KInv` and `ObsCover`. A470 uses `DDSound`, initial `KInv`, `HeldAnchored`, `ObsCover` and E473, which requires coverage in every successor. Derive persistence separately for the intended interval, distinguishing holder changes via O6/O8, deactivation, nested exits and transitive deaths via O12/O13. Empty footprints need an identity argument. No unrestricted persistence result survives.

## B4.5. Entry, installation and invocation protection

### B4.5.1. Entry and fresh identities

**Inherited conditions and requirements.** The live current caller yields active derived authorities it holds. S1 §45 and O6.1 allow a derivative first derived in a different frame. CF-T56 exercises that latitude. Ordinary passing instead constructs fresh reborrows, possibly from a place-held provider. A yielded parameter has the new frame as sole holder. It supplies no retained caller copy or promise that the same identity will be returned.

**Inherited.** Check modes, footprints, anchoring, parameter rules, locals and root validity. In the complete candidate state, check O6.3 for every `Modify` parameter, including transfer, implicit and result parameters, then G4 over the whole state. Independent checks of parameters in isolation cannot replace this test. A471 describes accepted entry. Freshness of the ordinary elaboration requires its own argument.

**Requirement.** Index roles by activation and occurrence. Give each activation fresh identities for its parameter locals, result staging, provider and owner slots as required by its frame schema. Scope and evaluation units still require their own B2 creation and closure. Recursion repeats the protocol with fresh roles at each depth.

### B4.5.2. Incoming transfer

**Inherited conditions and requirements.** Install in textual order in the state produced by each preceding installation. For **each** incoming O4, establish the following conditions from the interface, actual providers and current state. The same S1 §63 obligations apply to result transfers.

1. Establish usability and exercisable `Modify` over **both** relevant footprints in the current frame. Verify effective modes and the designated routes.

2. Match all nodes of the ordered subtrees positionally. Every source leaf is `Init`, no destination leaf is `Init`, and the footprints are disjoint.

3. Preserve projections, derived validity and exclusivity. Apply O4.4 to external active derivatives with exactly the exercising source authority and its origin chain excepted. Check held authorities under O4.8.

4. Exclude every static or dynamic in-place source pin. Merely owned storage stays at its address and can remain pinned.

5. Establish non-escape and resulting dependency validity, `AnchorOrder` and `AnchorOrderHeld`, including still-usable owned storage. Prevent each moved held authority from covering a leaf of its new corresponding holder. Establish resulting destination usability.

**Inherited conditions and requirements.** Success leaves the source `Moved` and destination `Init`. Transport holders, owners, anchors, value occurrences and attached duties by part correspondence. Preserve `RootHeld` and the real representation contract. A partial structure allows only separately eligible field transfers. Container-level ownership stays with an untransferred container. No copy duplicates an exclusive right.

**Evidence and outstanding obligations.** Discard the conditions proposed as sufficient for task C1 in lot C (§15.1 of the exploratory report). In `observe_parameter_does_not_ground_the_incoming_transfer`, both entries are legal. With `Observe` the first incoming transfer is rejected after five accepted steps. With `Modify` all six steps succeed. Freshness, shape and an initialized source alone cannot supply the source right. The general derivation of O4.1–9, without an assumed successful O4, remains open.

### B4.5.3. Provider

**Assumptions and outstanding obligations.** In the B2 fragment establish `ProviderOK` by actual creation and legal initialization before O14, for example by O10 under an appropriate representation contract. Provider and slots are distinct usable leaves without structural parents, directly owned by the current frame, with exercisable `Modify` and no active derived coverage. The provider is `Init`. Establish `Hyg` for direct and indirect effects, including deferred bodies and failure continuations.

**Assumptions and outstanding obligations.** Separate a caller provider's persistent installation from its exercise in the current frame. During a nested call the caller is noncurrent. Prove the applicable facts again on return. Independently justify `K.Satisfiable`, remaining capacity, the peak budget and actual deallocation. A165(b) needs the corrected isolated slots. A180 bounds structural place demand under its finite solo assumptions. Physical budgeting includes bytes, alignment, metadata, temporaries, deferred work and unreclaimed allocations. `H-dealloc` concerns actually allocated identities. An initialized numeric value supplies no physical capacity.

### B4.5.4. Q7

**Inherited conditions and requirements.** At entry the direct origin of a `Modify` parameter is exercisable in no mode. During execution, for each covered leaf, an active `Modify` derivative suppresses the effective mode of its current ancestors there. Whole-authority exercise, effective mode on a leaf and a historical prohibition across reanchoring are distinct. DS-B4-4 requires the current restrictions and declared longer commitments. Early ends require the actual B3 and kernel checks, including active descendants and dependencies. Return alone guarantees no total restoration.

**Evidence.** CF-T47 retains the original framing case and its correction. In the original, yielding `t` exposes `q′`, sufficient on the entire holder of `o`. O6.3 fails. The comparison without `t` changes the verdict. In the corrected case `o` is the root of storage owned by a two-leaf aggregate. **`q` covers both holder leaves.** The derivative `q′` covers just one leaf and suppresses the effective mode of `q` there. No single provider has sufficient effective rights over the whole holder as required by `S3.ExercisableAt`. After legal O3 of `q′`, `q` suffices. Exercise via `o` permits the disjoint write and still fails on the leaf protected by `p`. A444–450 distinguish the candidate entry, actual entry and subsequent states.

## B4.6. Result, isolation and exit

### B4.6.1. Delivery sequence

For a result, the caller provides a suitable destination `D` and the fresh derivative `r` of own mode `Modify` on its leaves. The callee prepares the result in `P` in `FrameStorage`, surviving closure of the relevant scopes. A resultless completion invents no destination. A zero-byte value can still have a logical place and duties.

1. Evaluate the return expression and prepare `P` with its contents, resources and supports. Direct construction in `P` is possible. A consuming O4 into `P` occurs before deferred actions. Such an action cannot read a consumed source as `Init`.

2. Run the actual B2 suffix from inner to outer scopes, selecting registered actions by their filters in LIFO order within each scope, then the applicable closures. Preserve `P` and all required dependencies at every step. The destination must survive the exit plan.

3. On a delivering edge, establish and execute the final O4 from `P` to `D`. Check B4.5.2 and `HXfer` in the B1 fragment. Only actually transported obligations leave with the value.

4. The next local protocol step is O7/C6. No local user action, cleanup or separate O3 intervenes. Other contexts can step between delivery and exit. Check the applicable preconditions of O7/C6 at that point, including S1 §73.4 (B8.2.2).

5. After legal exit, apply the outcome's role correspondences. Resume the caller with the promised result and surviving obligations.

**Inherited conditions and requirements.** O7 needs a noninitial frame with a surviving caller, all due transfers completed, valid survivors and no static or dynamic pin on any dying leaf, including transitively owned storage. Reanchor surviving authorities and dependencies to the **first surviving active origin**, including one held by a usable place whose terminal owner survives. No dying local root can be prolonged. Preserve the survivor's footprint and own mode. Check resulting anchors, `AnchorOrderHeld` and the remaining contracts. C6 also checks global ancestry and reparents surviving context-initial frames as specified. It provides no implicit wait. Establish `ScopeClosed` as a landing postcondition.

**Requirement.** Once an ordinary result-bearing invocation has entered, every returning alternative delivers the outer result, including an error, through the same protocol. There is no additional recoverable nondelivery alternative from cancellation or cleanup. Preserve the actual effects of pre-entry failure and earlier partial work. A distinct declared protocol with nondelivery must account for its own effects. O4 or O7 rejection cannot become a recoverable error. A trap adds no exit. On a prefix without exit there is no fictitious extinction.

**Inherited obligations.** Close nested automatic and evaluation units, including those owned by frame slots. Keep direct frame locals distinct from O13-owned roots. Do not synthesize a free or an O12 for every local. C7 governs termination of a context-initial frame. B5 retains any permitted partial destination effects under other protocols. Explicit move notation for named noncopyable returns or assignments remains open.

### B4.6.2. Discipline and completeness of witnesses

Reserve the normal destination for the protocol. After O6, keep `r` active and held by the receiving activation through the state immediately preceding **its own** O7, including across nested calls and their exits. It is `StructuralOrExplicit` under B3.5.1 and B3.5.5. Legal O7 extinguishes it, also on a nondelivering exit. No last-use O3 is inserted for it.

The only permitted local exercise is as destination provider of the final O4, exactly once on delivery and zero times on a recoverable nondelivery. Count explicit and implicit use, provider chains, holder changes, derivation, storage, further yield, explicit attachment as an anchor, premature release, nested calls and abstraction effects. The initial O6 yield and structural O7 checks are administrative. An operation need not name `r` to use it.

In particular, count the actual provider of the current frame’s `Modify` over the result of O5. If that provider is `r`, directly or through its exercise chain, the request violates this rule even with a different anchor. Naming `r` as an anchor is a separate prohibited use without requiring exercise on the anchor side. Declaring the effect cannot authorize a forbidden use. Lawful dependencies established in P and carried through O4 must satisfy the outcome contract and the actual reanchoring checks.

**Inherited conditions and requirements.** **Witness completeness is an explicit premise.** Apply B3.2.2 to every request in the elaborated plan. Supply an `AuthorityWitness` per independent operand requiring access, including both sides of O4. Account for all required exercises, their providers, current holder routes, modes, projections, actual footprints and supporting identities. Include overlapping parent and part requests. Represent effects that require no exercise, such as citing an O5 anchor, in the effect contract. Empty or incomplete declarations cannot certify absence of use.

**Assumptions and outstanding obligations.** Establish the correspondence of those declarations with every concrete request and effect at each represented prefix, including substitutions, indirect effects and nested execution. From that independently justified correspondence, the protocol discipline and entry conditions, derive the necessary exclusions of actual uses and preservation claims. Assuming `¬KUse`, successful execution or destination preservation as a public premise would bypass this obligation.

**Evidence.** The external theorem `result_discipline_misses_an_undeclared_end` supplies the decisive pair. Place 0 has one part, destination 1. Its leaf is `Moved`. The callee receives authority 2 and executes `endUse 0` before delivery. With no declared witness on this request, `ResultDisc` holds and all nine kernel steps through exit succeed. The destination leaf has already changed to `Uninit` before delivery. Declaring the actual `Modify` witness on leaf 1 makes the discipline refuse the segment. This refutes the implication from the bare predicate to isolation. The omitted witness violates the required plan formation.

### B4.6.3. Scope of the isolation argument

**Assumptions and outstanding obligations.** Starting at the fresh O1, establish for every destination leaf that `r` is active, covers it, has own mode `Modify` and has no active descendant covering it. Transport the holder at entry, then preserve the activation and invariant across all relevant operations, including nested O7 and reanchoring. Under I1 any other active covering authority must be related by derivation. With covering descendants excluded, only strict ancestors remain. Their effective mode is absent by §43. This argument identifies the unique possible exercise on a directly covered leaf.

**Open obligations and questions.** To derive preservation, handle direct and transitive deaths, the exercise-chain exceptions in S1 §§69.2 and 70.3, owner movement, pinning, administrative effects and dependencies independent of exercise. Distinguish an operation exercised through `r` from an operation by an unrelated authority. Show what stays unchanged before delivery and on nondelivery. Prove the separate post-transfer state and legal exit. B7 must justify stability under interference, including the interval after the final transfer.

**Requirements and open points.** Retain the local owner-movement obligation in addition to the remote one. O6.3 excludes entry when the direct origin becomes exercisable. It does not exclude every future route to every owner. Check changes of origin and holder, including an origin held in the caller frame. R1-M applies under its frame and context conditions. Neither it nor O6.3 proves local isolation. Verify the complete plan before accepting the call. A restoration before exit does not excuse a prohibited intermediate use. See B8.2 for discriminating examples.

**Evidence.** A472 transports an existing invariant. A474–477 cover leaf restrictions and exclusivity under their premises. A479–480 identify chains containing `r` for the relevant ends. A490 and A493–494 require the applicable actual non-use conditions. Their projections concern usability, initialization and rights in the modeled fragment. A495 assumes a successful transfer and gives a resulting `Init` leaf and invariant. It supplies neither the choice and legality of that transfer nor the following exit. A524–526 concern one computed segment. Content, anchors, ownership, pins, completeness of effect classification and the general connection from plan to execution remain outstanding.

### B4.6.4. Initialization and replacement

An admissible initialization can use `D` directly. For replacement `x = f(x)`, predesignate `x`, use a distinct caller result place, then revalidate the same destination and apply B3.3.2. Perform any required structural end of the old contents and the designated establishment. Respect an already `Moved` state. Reject a replacement whose end would destroy a resource the result requires. Do not insert unconditional O12, a hidden initialization test or an alternative plan. Resource-preserving writes follow their own contract.

## B4.7. Return routes and surviving resources

### B4.7.1. Roles and substitutions

Preserve the B3.2.2 `AuthorityWitness` of each exercise. Record the **source role** of the reborrow, indexed by activation and occurrence, with the corresponding mode, projection and footprint. The original route documents that derivation. Later implicit ends resolve the current holder entries under B3.2.3.

The following notation specifies the information to carry.

| Binding or function | Meaning |
|---|---|
| `ReborrowBinding` | Tuple of parameter role, source role, projection, mode and footprint. |
| `ReturnRoute(k, entry)` | Apply `Substitute(exitMap[k], entry)` for the selected outcome. |
| `EndWitness(e, role)` | Resolve `ResolveHolderEntry(e, role)` in the current environment. |

O8 records the target provider. O4 updates moved holders positionally and updates only the transported owner routes for storage left in place. At an interface crossing substitute the declared caller source role for a temporary provider role. For `D` use the destination `Modify` witness's provider and projection. If a parameter itself survives stored in a place, retain its actual identity and effect. O7 changes kernel origins and anchors. Substitution changes the analysis plan and grants no right.

Follow the current holder recursively with a finite unique designation. A moved source retains its role. An ended source cannot revive. At a join require a justified common mapping or already planned edge distinctions. A required ambiguous or cyclic route fails formation. A designated but blocked route fails checking even if a different root is available. Compute supports including substitutions before checking. Never insert a local implicit O3 for a remote holder. Apply `StoredAliasResidual` for representations left after O3, B3.5.1 for classification and O12's own conditions. A transferred occurrence gets no extra end at its source.

### B4.7.2. Dependency bounds

**Inherited conditions and requirements.** S1 §79 permits a result dependent on a caller resource while forbidding artificial extension of a local origin. Each outcome's bound must cover actual dependencies of results, receivers, other accessible `Modify` places, owned contents and surviving contexts. Distinguish origins, direct and indirect leaves, holding, ownership, explicit anchors and termination duties (B2.3.2). Alternative sources in a bound create neither simultaneous authorities nor fictitious O5 requests. The notation `in` remains provisional. Defaulting, typing and expression of bounds remain with the receiving specifications.

**Inherited.** For O5 check exercisable `Modify` on the usable receiver, an active valid anchor representing a real dependency, preservation of existing anchors, and transitive obligations. The effective anchor's frame must be that of the receiver or an ancestor. The source holder's age alone cannot decide O5.3. A summary cannot circumvent O5.3, O8.4 or O4.7.

**Evidence.** `receiver_acquires_a_dependency_without_store` uses O5 alone. The receiver's dependency list changes from empty to `[0]` and remains so after O7. A callee-local anchor and an observation-only receiver fail in separate twins. While the dependency remains, ending the source fails. Ending the receiver first allows it. **Writing the source still succeeds.** This root anchor protects lifetime. In the O8 receiver example a stored authority also prevents the tested write while active. A435 concerns consuming transfer, A436 and A453 concern storage in a receiver, and A452 reads the dependent result. These effects require distinct checks.

### B4.7.3. Arenas

**Inherited obligations.** Preserve O17 administration and O18's separation of static checks, availability and rights. Require `MetaRight`, applicable region rights, destination `Modify` and resulting storage conditions. A handle alone supplies no administrative right. Distinguish an unavailable region's failure from rejection for missing rights. Two disjoint regions may be issued under the complete conditions. O19 respects blocking descendants and anchors with its empty-footprint exception. Reset creates no `Init` content.

**Evidence.** In the step 6 arena example, the reservation blocks ending the block holder. The issued block itself already prevents reset and makes its region unavailable for reissue. The successful twin releases the reservation and ends the holder before reset. Two successive ordinary calls retaining disjoint live blocks remain untested.

## B4.8. Composition and receiving interfaces

Direct, indirect and recursive calls follow the ordinary convention. An indirect target accepts at least the advertised inputs and meets all promised prefix effects, outcomes, protocols and guarantees. A hidden global requirement, unreported surviving authority or hidden duty invalidates substitution. Require lawful rights transmitted from the base frame for global access. Separate admissible comptime content from access to materialized constant storage. Visibility and operator selection grant no rights.

Check the ordinary call against its declared interface. Compile-time evaluation, body inspection and optimization may depend on an implementation. None supplies an undeclared ordinary-call guarantee. Materializing a constant or a string is distinct from using admissible compile-time content. Even immutable materialized storage needs a lawful route from the base. Inspection alone grants neither visibility for an invocation nor access to the referent.

**Assumptions and outstanding obligations.** Establish a representation of roles and states over each concrete prefix independently of acceptance. Prove request safety, stop classification and outcome representation separately. Compose caller obligations, the private prologue theorem, the installed body contract and epilogue guarantees without assuming successful prologues, epilogues or `ScopeClosed`. Separate `reject`, recoverable `fail`, terminal trap, waiting and nonreturn. Waiting does not restart operand evaluation. For recursion, finite-prefix induction with a stack relation is a candidate. Progress and any completion promise require separate justification.

**Inherited.** C43 `cap` includes noncurrent frames subject to its exclusions. Actual exercise still follows S1 §43. Neither O3 alone nor ordinary return creates `sw`. Declare surviving children, restrictions on reuse, completion and required order. C5 retains its Create, Transfer, Yield and Final checks composite. Its success cannot be exposed as ordinary O6 followed by O4. Keep OB-C09 shared across B4/B5/B7 and OB-C14 separate. Eligibility under OB-C07 never establishes step legality.

| Receiver | Work retained |
|---|---|
| B5 | Selected failures, partial preparation, resource exhaustion, propagation, cleanup failure and abnormal termination. |
| B6 | Callable environments, capture, escape, duties and interface effects. |
| B7 | Independent rely and guarantees, remote O5, C5/C6, cancellation, handoff, pinning, publication, completion and interference at every boundary. |
| B8 | Composition, event coverage, P26, prefix safety, realization and OB-C24. |
| Specs 4–6, 9 and 12 | Types, constraints, copy eligibility, validity, effects, dependency notation, generics and module interfaces. Specs 4 and 6 own the corresponding type and effect checks. |
| Specs 7, 8, 10, 11 and 13 | Operators, layout, libraries, interoperability, compilation and refinement. |

**Inherited.** Q14 remains at the A1 boundary. B5 and B7 supply Q15. Appendix B contains the single EX register. The provisional additional B1 exports do not extend it.

**Requirements and open points.** Measure site checking against summary size, role count, request count, route depth and outcome alternatives. Naive pairwise overlap checks can be quadratic. Any optimization of staging, inlining or frame reuse must justify order, contents, provenance, events and validity intervals. No performance guarantee follows from logical authority operations.

---

<a id="spec3-B5"></a>

# V. Errors, Cleanup and Abnormal Termination

**Inherited.** B1-D01. A2 is a framing assumption about automatic type destructors. This specification uses explicit operations and registered actions. It establishes no general leak-freedom requirement or frozen ban on future design work. **Open obligations and questions.** Prefix completeness, actions under interference, effect correspondence and B5.11–12 (Part IX).

### B5.0.2. Decision index

| Decision | Controlling clauses | Commitment |
|---|---|---|
| DS-B5-1 | B5.1, B5.8 | Single recoverable result channel, including cooperative cancellation |
| DS-B5-2 | B5.7 | Terminal ordinary stack exhaustion and explicit resource admission |
| DS-B5-3 | B5.2 | Declared direct error injection |
| DS-B5-4 | B5.4 | Ordered aggregate operand preparation |
| DS-B5-5 | B5.3 | Local propagation through consuming discrimination and return |
| DS-B5-6 | B5.5 | Designated withdrawal of abandoned reservations |
| DS-B5-7 | B5.6 | Stable closure reason and local handling of cleanup failures |
| DS-B5-8 | B5.9 | Normal program termination and external commitments |
| T1 | B5.6.4 | Terminating receiver contract on every returning alternative |
| T2 | B5.1.4 | Local use-context check for recoverable expressions |

A2 is retained for B5. No automatic type destructor, implicit rollback, recovery from `reject` or implicit multi-frame unwinding is introduced. D15 leaves the closed explorations intact. B3 soundness, B4 modularity and result isolation remain open.

### B5.0.3. Error domains and cleanup

**Inherited conditions and requirements.** Under DS-B5-3, when the error domains differ, `try` requires one declared direct injection and is otherwise ill-formed. B5 defines no `catch` form and no fallback form. These questions remain open. The preference of B5.2.2 for an attribute keeps `from` withdrawn. Under DS-B5-7 and B1-D01 a registered `defer` runs under both closure reasons. No action is implied after a global `trap`, on divergence or at a cut. In particular B5.9.3 implies no `unlock` or `join` after a `trap`. A registered `errdefer` runs only on an error exit, with `Error` as the reason selected by a return of the outer error alternative. T2 adds no discard form to the notation.

## B5.1. DS-B5-1 — Single recoverable result channel

### B5.1.1. Result and completion

An ordinary fallible invocation declares an outer discriminated result with success and error alternatives. Its interface specifies discrimination, projections, construction, surviving effects, resources and dependencies per alternative, including the effects of nonreturning prefixes where applicable. An error payload can own storage or hold authorities. An ordinary call returning an error delivers a value under B4.6 and S1 §45. The caller observes `normal(result)` after legal exit. Neither a handler lookup nor a hidden caller exit follows from delivery. A discriminant outside the declared alternatives selects none and cannot denote success. Establish its exclusion for a valid result on the typed machine from the result type contract. This creates no additional outcome.

**Inherited.** Keep B1.2's distinction between the requested operation, its outcome, the completion of a computation and the behavior of an execution. A local propagation is a `transfer` to the current invocation's epilogue. A closure reason is control information. It adds no kernel outcome or independent completion. Passive control data cannot own a right (B1-P10).

### B5.1.2. Edge classification

| Event | Local continuation | Reason for the activations actually left |
|---|---|---|
| Normal scope end, legal `break` or `continue` | B2 target | `Ordinary` |
| Return without a result, ordinary result, or outer success | Return epilogue | `Ordinary` |
| Explicit or implicit return of the outer error alternative | Return epilogue, then delivery | `Error` |
| Error received, matched, stored or handled locally | Selected caller branch | No caller closure merely from receipt |
| Propagation of a checked cancellation | Same local error return | `Error` |
| Permitted kernel or library `fail` | Operation-specific continuation | No automatic closure |
| Non-enabled request | Same local request, possible interference | No new closure |
| `reject` | No ordinary successor to that request | No recovery edge |
| Divergence, blocking or arbitrary prefix cut | No completion inferred | No synthetic suffix |
| Global `trap` | B1-D01 | No further ordinary action in any context |
| UB in S1's domain | S1 §§3, 6, 20.1 | No cleanup guarantee |

### B5.1.3. Outer alternative and timing

The resolved channel and the prepared outer alternative select the reason. A variable containing an outer error and its direct constructor agree. `Ok(Err(e))` is an outer success. An inner block producing an error as ordinary data can close under `Ordinary` before an outer return selects `Error`. Propagation inside the still-active block includes it in the error suffix. Never replay a closed scope.

Verify both alternatives when possible, keeping their effects correlated. Determine the prepared alternative exactly once for this selection. Account for each actual tag access. Proven construction knowledge may remove a redundant physical read under refinement. The alternative, representation and required supports must survive through delivery. A permitted mutation of an independent referent need not be forbidden.

### B5.1.4. T2 — Local use of a recoverable expression

Check the resolved outer type at expression-use formation. An expression of type `E!T` cannot be a standalone expression statement or the direct action of `defer` or `errdefer`. Apply the same rule to statements within an action block. A value-consuming or value-receiving context such as `try`, `match`, `is`, a compatible argument, return operand, binding or field initializer satisfies this local requirement. Ordinary typing and resource checks still apply. The test concerns the expression in its actual context, including a block whose yielded value is discarded.

`let ignored = file.close();` passes T2 even if the binding is never inspected. The name has no special meaning. T2 requires no whole-flow evidence of later discrimination. It does not discharge a duty in either alternative, release any authority or relax P05 or `EndAdmissible`. `if step(...) is ::Err(error) { ... }` remains admissible at this check. A new discard instruction is unnecessary. No universal `must_use` rule is inferred.

## B5.2. DS-B5-3 — Declared error injection

### B5.2.1. Resolution

Use identity when the resolved error domains coincide. For distinct domains, the target domain must explicitly designate exactly one variant accepting the whole source error domain as its payload for this injection. Resolve by the ordered pair of domains after type resolution. An undeclared variant of matching shape supplies no injection. Missing or ambiguous direct injection makes this use of `try` ill-formed. No transitive search, implicit widening, information loss, user call or additional recoverable branch. Explicit matching can implement contextual, lossy or fallible adaptations with their own effects.

### B5.2.2. Construction

Transport the extracted charge to the corresponding eligible payload part and establish the target alternative and its discriminant. Account for the actual writes and transfers. O4 applies between matching ordered shapes under §63.1–9. A source error and its larger enclosing target enum are not presumed shape-equal. Keep holder, ownership, anchor, validity, pin and termination obligations. An inactive variant does not make an `Uninit` leaf transferable. The completed representation must permit the final result operation.

**Open obligations and questions.** Specs 4 and 8 supply type and representation conditions. **Requirement.** A variant attribute such as `@inject File(FileError)` is preferred to overloading `from` or inferring an injection by shape. The spelling and position of the attribute remain for the language owner and Spec 12 to determine. The original description represents the declaration as semantic data.

## B5.3. DS-B5-5 — Local propagation and result delivery

### B5.3.1. Reference elaboration

For a compatible enclosing invocation, the reference plan of `try e` is the plan of the following consuming match, with the same regions, destinations, occurrence identities up to consistent renaming, extraction modes, effects and ordering.

```ern
match move e {
    ::Ok(v) => v,
    ::Err(x) => return ::Err(inject(x))
}
```

Evaluate `e` once. A nondelivering computation retains its own behavior. Discriminate a delivered result once at this branch. On success, establish the selected payload in the continuation. On error, skip remaining operands of the abandoned evaluation and prepare the enclosing invocation's error result while its outer reservations still live. The source of a required extraction must support the actual transfer. A mere observation cannot substitute for a consuming extraction.

### B5.3.2. Selected interruption

After the result of the returning invocation is ready in `P`, select its local return and stable `Error` reason. Process the abandoned protocols at their exit boundaries under B5.5. Close the remaining actual suffix under B5.6. Earlier withdrawals cannot be moved ahead of error preparation to make a conflicting operation legal. A locally handled error that continues an enclosing call keeps that call's reservations. Each propagating caller makes its own decision.

The consumed container and its remaining contents have their own prescribed ends. A payload transfer does not move unrelated container storage or dependencies. Close a region only after every required use and disposition. Count every established part, resource and support even when the binding or registration never completed. No implicit O12 of every aggregate part is required.

**Evidence.** In the conflicting preparation example, an ordinary write overlaps a still-reserved source. The kernel rejects the write before withdrawal. Moving withdrawal earlier admits the write at the kernel level and violates the designated order. This example does not establish a rejected withdrawal on a conforming edge. The exploratory order check counts the read of the discriminant and the preparation without relating them.

### B5.3.3. Delivery

**Inherited conditions and requirements.** Use the B4.6 staging place `P`, caller destination `D` and fresh result derivative `r` for a result-bearing invocation. A physically zero-size result can still require them. A resultless invocation has no artificial result protocol. On either delivered alternative, preserve `P` through the selected closures, perform one final authorized O4 into `D`, then O7/C6 as the next local protocol step. No separate O3 of `r`, action, cancellation check or user step intervenes. Other contexts can still interleave. A trap, wait or cut before exit implies no fictitious delivery, extinction or completion. B4's conditional nondelivery clause is unchanged. B5 introduces no recoverable nondelivery of an entered ordinary result-bearing call.

**Evidence.** The positive instance transfers the complete result into D before O7. A delivery label alone does not establish this transfer. The exploratory destination check can change its answer when authority identities are renumbered while destination places stay fixed. Destination isolation remains open.

**Open obligations and questions.** Verify `r`'s actual holder and permitted exercise throughout, including indirect uses and operations affecting `D` without exercising `r`. Prove destination identity, availability, contents, anchors, rights and pins under the permitted interference. A correct count of final O4 operations alone does not establish isolation.

### B5.3.4. Prefix effects and replacement

In `x = try f(x)`, predesignate `x`, receive the result separately and revalidate the same identity and route at use (P08). Propagating the error before replacement retains every real effect of `f`, including any prior consumption. A failing terminator follows its per-alternative contract. After an actual end, no old value revives. Check any remaining new value, owned storage and partial establishment on each successor. Preserve B3.3.2's distinction between replacement and resource-preserving writes. Resolve current holders after outcome substitution.

## B5.4. DS-B5-4 — Aggregate operand preparation

### B5.4.1. One designated plan

Evaluate aggregate literal fields in textual order. At a direct move position, designate the source and take the fresh `Observe` reservation under the B4 operand discipline. Perform permitted copies at their positions. Evaluate nested productions with their own protocols. Complete field expressions before committing direct moves to aggregate fields. For successful establishment, end the reservations to be replaced in field order before taking their replacement rights in field order. Check successive field transfers against the states they actually encounter. No artificial invocation, O6 or yield is created for a literal.

A selected interruption uses B5.3 and B5.5. Direct construction in `P` is permitted under this order. A physical implementation may change materialization only by refinement. No choice between early and late consumption is made after verification.

### B5.4.2. Discriminating cases

In `Splash { logo: move logo, background: try load(...) }`, failure of the latter operand leaves the direct logo source unconsumed by this literal. After its reservation is legally withdrawn, a registered `errdefer` may use it if the remaining authorities and contracts permit. An overlapping ordinary modification during the reservation fails. A compatible observation may succeed.

In `f(transform(move x), try g())`, the nested transfer already consumed `x`. In `f(open(path), try g())`, reject if the anonymous staged value bears a mandatory duty and no designated disposition exists. A named handle with a registered legal error action and a direct reserved move supplies the positive contrast. Partial nested constructions, captures or interrupted replacements remain real. The field rule alone grants no permission to transfer an incomplete whole.

**Evidence.** The literal elaborator counts nested entries correctly. Its direct-move examples succeed with consecutive reservation identities. A nested production that creates an authority before a later direct move can invalidate that numbering. The interrupted literal is exercised through the corresponding call sequence. The duty example uses a dynamic pin as a proxy.

## B5.5. DS-B5-6 — Reservations and withdrawal

### B5.5.1. Lifetime and owner

Index every reservation by protocol instance, activation, operand occurrence and fresh authority identity. Track it from its actual O1 acquisition to its designated replacement O3, its own successful yield, or its interrupted withdrawal. A reservation still owed by a suspended caller stays held by its creating frame. During a nested call that frame need not be current. Establish that it is current again when its O3 is due. Keep distinct the owning frame, the top frame and the authority's original source.

An observation yielded unchanged to its own callee ceases to be an outstanding reservation at yield. The parameter rules then apply. A replacement authority and the result derivative `r` have their own roles. A reservation supplies no data snapshot of separate owned storage, shared changes or external effects.

### B5.5.2. Independent designation

While an operand reservation is outstanding, the provider designated for another operand, implicit access, result preparation or body operation and every authority on its exercise route must be independent of that reservation. This applies across all still-open preparation protocols, including enclosing calls and literals. An outstanding reservation supplies no authority for another derivation and anchors no dependency. It remains with its owning frame, without storage, unrelated yield, early termination or reuse as another provider. Its own prescribed protocol operations, including withdrawal or its own yield, are not foreign uses.

Check actual resolved identities, including implicit accesses, route members, direct operation operands such as the anchor of O5, and effects of nested calls. A place identifier numerically equal to an authority identifier is not an authority use. Do not prohibit a newly established independent provider merely because it was created during evaluation. Never repair a forbidden designation by substituting its root.

**Evidence.** On accepted single-context prefixes of the sixteen-operation kernel fragment, under a contract satisfying `DDSound`, the designation check, the declared roles, the acquisition identity checks, the inherited invariants, the anchor bound `AnchorsExist` and the frame-depth conditions establish persistence and absence of surviving anchors for the reservations identified as due. `AnchorsExist` holds on reachable states. At the owning frame the designated withdrawals are executable.

**Open obligations and questions.** Prove that elaboration supplies complete and accurate roles, lifetimes, actual operands, routes and authority witnesses, including both sides of O4. The error example in the exploratory model supplies witnesses only for its acquisitions. The witness check does not validate all required exercises. The designation check reads the deallocation authority of O13 as an authority identity, although S1 §70.2 keeps it opaque to the authority kernel. Cover operations outside the fragment, remote interference and S1 §62.5 separately. No general source-expressivity theorem is claimed.

### B5.5.3. Interrupted and successful orders

On a genuine selected interruption, process abandoned protocols innermost first. After completing any required primitive-local restoration and preparing the applicable return, issue O3 for all and only still-due reservations of each abandoned protocol in reverse acquisition order. Include observations otherwise intended for yield. Preserve reservations of retained protocols. Check each release in its actual state. A blocked request cannot prompt a search for a different order. Do not reorder an already executed closure.

On call success retain B4.4.2, including the entry boundary even with an empty replacement list. Obtain entry resources under the operand reservations, perform all designated replacement ends in receiver then textual order, acquire the replacements, handle implicit requirements, derive `r` where required and enter through O6. B4 governs installation and protection. No recoverable preparation outcome for that invocation is selected from the boundary through installation.

### B5.5.4. Release commutation and limits

**Evidence.** In the supplied Lean access model, for any `s : S3` and distinct `a,b` with existing frame-held authority entries and both `ReleasePre s a` and `ReleasePre s b`, each `releaseEff` preserves the other `ReleasePre` and the two orders give equal final `S3`. This is a sufficient domain with no additional mode restriction. It is not a maximality claim. `HolderRight` implies that the frames are current under the two initial preconditions.

**Open obligations and questions.** The imported `ReleasePre` represents S1 §§62.1–4. S1 §62.5 separately requires applicable abstraction contracts to remain satisfied. The theorem alone yields no permission to reorder observable events, no equivalence under interference and no automatic list or elaborated-plan theorem. Keep reverse withdrawal as the designated semantics even when commutation is proved. For lists require distinct identities, preservation of remaining entries and preconditions, and the actual sequence of legal withdrawals. State all additional premises for a stronger observation or concurrency claim.

### B5.5.5. Required contrasts

**Evidence.** `held` has authority 5 stored in place 2 and a frame-held `Modify` 4 needed to release it. Each release alone succeeds. Releasing 4 then 5 stops at 8 with `reject`. The reverse succeeds at 9. Absence of a derivation relation alone is insufficient.

**Evidence.** With `pre` and `opsVia` of B5W2, B4's raw `elabFail 3 e0 c0 (opsVia src) 1 50` emits both plans. Through root 0 the returned dependency reanchors on 0 and withdrawal succeeds at 12. Through outer reservation 4 the yielded authority 5 reanchors the value on 4 at O7. Withdrawal stops at 11 with `reject`. Moving the dependent preserves the obstacle. Ending it first permits release in the kernel contrast. The second designation fails B5.5.2 independently of the later kernel verdict. The first must remain admitted at that check.

**Open obligations and questions.** This raw model admits absolute references. Its generation of a plan does not establish source reachability or static acceptance. Its parameter `k` cuts a subplan and its recovery list follows textual order. These one-reservation examples provide neither a real discriminant-selected edge nor a multi-reservation B5 ordering test. A521–A523 keep their original scope.

## B5.6. DS-B5-7 — Stable closure and local failure handling

### B5.6.1. Registration and selection

Use one registration order per dynamic activation. Register once the immediate preparation of that occurrence has succeeded. Delayed operations access the resolved bindings when executed. An interrupted preparation creates no completed registration. Account for all contents it actually established. Distinguish iterations, recursive activations and occurrences with identical bodies.

| Selected reason | `defer` | `errdefer` |
|---|---|---|
| `Ordinary` | Execute | Skip body |
| `Error` | Execute | Execute |

A skipped body contributes no body demand. Prepared captures and duties still need legal disposition. Do not drop a selected action merely because its source has been moved. A failed operation handled locally does not change the outer reason.

As soon as selection rules out a body on an edge, remove that body’s demands there. Perform each eligible individual end at the earliest insertion boundary of that edge at which the full support-closed demand has ceased, as designated by B3.5.5, step 2. That boundary can precede the first registered action executed on the edge. Do not hold an otherwise unused capture until the cursor reaches the skipped occurrence. If the body was impossible earlier, do not add a synthetic use at selection. Preserve every remaining user, support, explicit end, duty and structural constraint. The later cursor visit skips the body without duplicating any end.

Suppose an earlier error-only registration has an explicitly prepared observation of x and a later unconditional action needs exclusive modification of x. With both reasons possible up to selection, no other use and an eligible individual end, the ordinary edge ends the observation before that modification. On the error edge the earlier body still needs it. Reject the incompatible modification. Reversing registration order can allow the use and end before modification on the error edge. Check the ordinary edge separately. A detached copy would not test this conflict. A required termination duty survives filtering.

### B5.6.2. Execution and landing

Take the reversed active suffix beyond the retained prefix. A `continue` retains the relevant loop scope and `break` leaves it as specified in B2. At each activation visit registered occurrences in reverse order. A false filter advances past `skipped`. A selected occurrence enters `running` and the parent cursor advances only after the nested body and its own required closures complete. Nested registrations belong to their nested activation. Waiting preserves the cursor. Divergence adds no completion. A global trap stops all ordinary continuations without completing the action.

Place O3 and eligible O12 ends according to the actual B3 semantic demands and supports. Individual ends may precede, separate or occur inside actions. Preserve B3.5.1 classification and B3.5.6 cohort ordering. At its deadline each created automatic unit requires its own successful O13, even without an initialized leaf or completed binding. No request for an absent unit. Remove bindings and activations only after required dispositions. O13 and O7 remain distinct.

**Modeling assumptions.** Prove by induction on prefixes that removed original activations form a prefix of the reversed suffix, completed occurrences form a prefix of each filtered LIFO list, at most the next selected occurrence is running per level, and none is replayed. At the first landing derive completion of the applicable projections. These are control properties. They imply neither progress nor memory safety by themselves.

**Evidence.** The closure projection orders started occurrences. The error-path projection permits an intermediate continuation or landing. Exhaustion of the projected removal list alone does not establish landing.

### B5.6.3. Failures inside actions

B2.7.3 excludes structured transfers escaping an action into its enclosing invocation or loop. B5 resolves recoverable failure by DS-B5-5 and the stable reason. A `try` whose return would escape the action is ill-formed. A called function retains its own return boundary. Handle failures locally, transmit effects through permitted supports or follow an explicitly selected terminal behavior. Never replace the prepared public result or replay filters. T2 applies inside the body. An `errdefer` within a body that can only close ordinarily has an unreachable filter. Diagnostic severity is open.

To expose a fallible finalization, perform it before public return or store the outcome in an enclosing scope and combine results after closure. An early return bypasses a later combination. An explicit `Work`, `Close` or `Both` domain may preserve both charges. No implicit aggregation or second-error trap is required.

```ern
let file = try File::create(path);
{
    errdefer file.discard();
    try file.write(data);
}
try file.close();
```

Assume `discard` legally ends the still-available file and `close` consumes it. The block ends the registration before `close`. Without this block, a failed consuming close selects an action on a moved source. This extra block is an accepted ergonomic cost. No implicit disarming of `errdefer`.

### B5.6.4. T1 and A2

On **each** returning alternative of an `end self` method, no duty remains on the consumed receiver. A residual resource returned on failure travels in the error charge with its real rights and duties. A caller cannot reuse the old receiver. A terminator need not be infallible. A nonreturning prefix is not a discharge.

At each actual end establish `EndAdmissible` on affected parts and descendants, including partial aggregates, zero-size carriers, owners with `Uninit` contents, replacement and stored rights. A possible duty blocks any end requiring its absence. Transfer transports duties. Mutation is not proof of discharge. Permit explicit or deferred termination, legal transmission or admissible passive end. A2 supplies no implicit destructor, universal leak-freedom or progress claim.

### B5.6.5. Resource-specific checks

**Inherited conditions and requirements.** Respect S1 §§62–65, 69–78 and S2 C17–19, C22, C48–51. O5 alone grants no access. In the tested case it permits an ordinary write but prevents premature end. An incompatible stored `Observe` under O8 prevents that write. Other restrictions may also block cleanup. If a surviving returned error depends on a covering issued block under O19.2–3, unconditional reset fails. Copy an autonomous diagnostic out and end every relevant obstacle for the positive case. An empty footprint alone does not block reset. Reset creates no `Init` or freshness guarantee.

A grant release or frame exit supplies no automatic `unlock`. C17 requires the actual controller rights before and after the prospective release. C18 recovery needs independent order and publication. A caller's return or a parent's `join` does not account for every live descendant. Neither a request nor an error attests external completion. Each dynamic pin requires its own legal O16 with `K.ExternalDone` and exercisable `Modify`. Distinguish moving a pinned leaf from moving a permitted owner of stationary storage.

## B5.7. DS-B5-2 — Exhaustion

### B5.7.1. Ordinary calls

Ordinary physical stack exhaustion selects a defined global `trap` before entry and before any dangerous physical access, including prologue writes. This applies to recursion and calls from cleanup. No general recoverable stack-exhaustion branch is offered for ordinary calls. A user depth limit can return an ordinary error but does not establish a physical capacity bound.

**Modeling assumptions.** Establish budgets for live storage, alignment, provider, metadata, captures, staging, nested actions and recovery work. Sum simultaneous requirements and justify maxima for exclusive paths and reuse after actual restitution. Prove provider installation, isolation, exercise restoration and deallocation. A180 is not a byte bound. A raw automatic O14 failure contradicts the claimed availability guarantee for that instantiation of DS-B2-1. It cannot be hidden behind the ordinary stack rule.

### B5.7.2. Other resources

**Inherited conditions and requirements.** Check legality before dynamic availability where the contract so requires. Keep O14 and O18 failures under §§71 and 77. A defined primitive `fail` preserves its input state. Previously committed operand effects remain. Entry resources with an explicit recovery contract can still fail before B4.4.2's boundary. The caller handles that branch without inventing a callee, result or O7. Do not add `fail` to O6, O7, C4, C5, C6 or C7. A compiler limit or exhausted exploration fuel yields no language verdict.

## B5.8. Cooperative cancellation and OB-C09

### B5.8.1. Observation

Distinguish request, authorized observation and handling. A request changes no remote control state or rights by fiat. A voluntary check may yield ordinary data or a declared error such as `::Err(::Cancelled)`. The caller can handle or propagate it. There is no `Cancel` reason, hidden caller edge or asynchronous stack deletion. A check inside a deferred body can be handled locally. A function called by that body can propagate to its own caller under B5.6.3.

No user observation point occurs in the entry interval of B5.5.3 or between final O4 and O7. A pending non-enabled request is not converted into cancellation. B7 defines interruptible waiting, ordering, races with completion and any dissemination policy. No deadline, fairness or automatic descendant cancellation follows.

### B5.8.2. Composite creation

**Requirements and modeling assumptions.** Preserve C5's single abstract success. Evaluate arguments first. Reserve private construction, launch and publication resources before irreversible effects. Handle any admitted shortage or cancellation in the reversible preparation before destination construction. No internal cancellation-handling point or recoverable partial success is exposed in the reference semantics.

| Cut | Required observation |
|---|---|
| Argument evaluation | Keep actual earlier effects and obligations |
| Admission failure or selected cancellation | No public child, `start`, C5 consumption or yield |
| Private destinations, before consumption (CF-T60) | No public success, requests remain untreated in the composite |
| One or more sources consumed (CF-T32) | No recoverable failure exposing partial `Moved` sources |
| Yield or publication pending | No duplicated capacity or false rollback |
| Success before child's first step | Child exists, respect `start` and eventual lifecycle |
| Trap | Account for the physical prefix without fabricating cleanup or success |

Preserve Create, successive Transfer checks in the current state, Yield and Final checks with precisely C5's destination exception. A byte copy or an inverse O4 is insufficient evidence of restoration. A reversible alternative would require non-observation and equivalence to a corresponding unsuccessful attempt preserving independent interference. No restoration of an old global snapshot. Model real accesses of unsuccessful attempts and compensations.

**Open obligations and questions.** B7 owns the full OB-C09 refinement, including publication, failure prefixes, requests racing with commitment and S2 event order. OB-C14 remains distinct. No implicit `sw` follows from a return, withdrawal or interleaving index.

## B5.9. DS-B5-8 — Termination

### B5.9.1. Closed program

Retain P30 for reached ordinary closed-fragment configurations under the `EndedCoherent` obligation.

```text
NormalTerminal(σ) :=
  BootCompleted(σ) ∧ ∀ c ≠ c_init, ¬Live(σ,c)
```

The base frame never exits. User code executes in appropriate child frames. Entry returns through legal O7/C6. Its final administrative status carries no remaining termination duty, validity dependency or stored authority. An application error can produce a normal terminal state with a failure status. An explicit adapter can process richer values before that boundary. The base runs no implicit user terminator.

Legal surviving children may continue under C6 reparenting without implicit waiting or synchronization. A child depending incompatibly on a dying local can prevent entry exit. An independent blocked or diverging child can prevent terminality after entry returns. C7 governs actual completion of each non-initial context. Detachment does not remove a live context from P30.

### B5.9.2. External commitments

Internal normal termination does not imply external quiescence. `NoActiveDynamicPins` means that no active dynamic obligation remains. A dynamic pin on storage owned by the base can survive entry return. Static `K.Pinned` restrictions are distinct. A pin on a dying local or transitively dying owned storage prevents the relevant O7.3. An O16 requires an actual attestation, even when the program would like to finish.

**Open obligations and questions.** The hosting contract defines `ExternallyQuiescent` and the conditions for reuse, including callbacks, device operations, code lifetime, authority and visibility. A required drain belongs to the declared work of `BootCompleted`. Specs 9 and 11 govern the final boundary. C10 does not supply a universal external parent.

### B5.9.3. Terminal behaviors and events

**Inherited conditions and requirements.** B1-D01 stops all further ordinary continuations after `trap`, including any current cleanup. No implied O3, O7, O12, O13, C7, unpin, unlock, join, rollback, diagnostic or synthetic `complete`. Preserve the observed prefix. A global external cutoff requires a host contract. A local host fault while other activities continue requires a live protocol. S1 UB remains distinct.

**Open obligations and questions.** Relate physical cutoffs and operations in flight to the permitted prefix. Account for tests, retries, failed CAS reads, construction, validity and compensation events under C26–29, C35–51. Preserve `rf`, `mo`, `hb`, `SharedDiscipline`, `EncapsulatedTrace`, `HandoffOrdered`, `LifetimeOrdered` and `LockOrder` where required. `Moved` or `Uninit` alone is not `endValidity`. A CPU stop grants no immediate reuse of storage still accessed externally.

---

<a id="spec3-B6"></a>

# VI. Callable Values and Captures

DS-B6-1–10. **Open obligations and questions.** Representation, eligibility, repeated invocation, actual restoration, B6.15, B6.17–18 and the general termination property. Retain the six independent landing conclusions in B2.8.3 and B6.17.5 (Part IX).

### B6.0.2. Decision index

| Local ID | Adopted design | Clauses |
|---|---|---|
| DS-B6-1 | Retain capturing closures as anonymous aggregates associated with a callable operation. | B6.1 |
| DS-B6-2 | Default to observation alone. Require explicit initialization for other captures. | B6.2 |
| DS-B6-3 | Use aggregate construction with own storage of an observation. | B6.3–4 |
| DS-B6-4 | Apply ordinary rules for movement, holding, validity and end. | B6.5 |
| DS-B6-5 | Pass the whole receiver and exercise stored rights through the holder chain. | B6.6 |
| DS-B6-6 | Require integrity at every non-consuming return and check each invocation anew. | B6.7 |
| DS-B6-7 | Use a T1 consuming invocation as terminator for a duty-bearing anonymous closure. | B6.8 |
| DS-B6-8 | Determine escape and dependent results by the existing operations and contracts. | B6.9–10 |
| DS-B6-9 | Require the full public interface and start with equality of resolved interfaces. | B6.12–14 |
| DS-B6-10 | Compose with B5, concurrent transmission and compatibility with suspended computations under the existing disciplines. | B6.11, B6.15 |

### B6.0.3. Relationship to the design notes

**Inherited obligations.** The pointer fields and literal initializers follow the named aggregate examples (`*T`, `*mut T`, `&x`, `&mut x`). B6 supplies the semantic treatment of a stored authority. Dependency notation remains open, including a receiver retaining an argument. No notation for `spawn`, callable interfaces or retention is frozen. A body available for metaprogramming through `body_of` cannot stand in for public evidence required at a separate boundary.

## Callable values and capture determination

**Applicable decisions.** DS-B6-1 and DS-B6-2. **Open dependencies.** Binding correspondence across activations, typed copy eligibility, footprint precision and the surface language.

## B6.1. Callable value

### B6.1.1. Semantic model

**Requirements and modeling assumptions.** Write `C = ⟨K, E, Σ⟩` for a code designation, an environment value where required, and the applicable contract. Maintain their association during construction, selection, transfer, replacement and use. `Σ` can describe hidden state through public relations. Code identity alone does not determine the instance. The notation entails no physical triple, heap allocation, code pointer representation, size, calling convention, extra frame or runtime contract object.

### B6.1.2. Retained forms

| Form | Environment | Operation |
|---|---|---|
| Named or anonymous capture-free function | None required | Ordinary B4 call |
| Capturing closure | Anonymous aggregate | B4 call with receiver |
| Operation on named state | Named aggregate | B4 call with receiver |
| Selected function-table entry | As specified by the entry | Indirect B4 call |

An anonymous aggregate with an associated anonymous operation suffices. Distinct closures sharing `K` may have different owners, captures and obligations. Substituting another instance's state requires a valid association in its own right.

### B6.1.3. Why retain captures

Capture-free functions alone would force separately named state for every local stateful callback. A separate closure memory system would duplicate holding, movement and end rules and obscure allocation costs. An ordinary aggregate preserves local expression of state and makes its lifetime obligations inspectable. The price is the need to identify actual captured bindings and expose every relevant external relation.

## B6.2. Capture resolution

### B6.2.1. Unit of capture

Resolve free references before building the plan. Distinguish outer data bindings, parameters, local declarations, designations of code, explicit initializers, and global or implicit requirements. References already satisfied by an explicit capture need no implicit duplicate. Distinct activations of one declaration can furnish distinct bindings.

**Modeling assumptions.** `BindingInstance = (DeclarationId, ActivationId)`. Transport the plan under the B3 substitutions and correspondences. Repeated lexical names or equal numeric identifiers in unrelated contexts do not establish this relation.

### B6.2.2. Default determination

An otherwise free outer data reference defaults to observation. A snapshot needs an explicit eligible copy. Ownership needs an explicit transfer. External modification needs an explicit modifying access. A computed value or recoverable production needs an explicit expression with its applicable B5 behavior. An unmet write requirement fails even if the body contains an obvious assignment. Establish the modifying capture explicitly and invoke with adequate receiver rights to admit that write.

The reference plan takes explicit initializers in written order, then implicit observations in a deterministic structural order established after binding resolution. Carry that order across renaming. Sorting raw identifiers would allow a renaming to change the first acquisition. Retain the order on interrupted prefixes even when complete constructions agree on selected observations.

### B6.2.3. Projections and expressions

An occurrence of `items[next()]` in the body causes no implicit creation-time call of `next()`. An explicit initializer can request the computed designation at creation, subject to its effects. Share a single default capture among references to the same outer binding. Allow an explicit stable, legally designable projection for finer access. **Open obligations and questions.** Automatic minimization of footprints remains open.

**Evidence.** A704–A717 and A752–A757 concern represented inputs. A repeated scope identifier can defeat uniqueness in the exploratory resolver. The two tested acquisition orders agree only on selected projections after both stores, up to correspondence. Their one-acquisition prefixes distinguish them.

### B6.2.4. Syntax

**Inherited obligations.** `|x|` remains withdrawn. All examples below are semantic sketches. Closure expressions, capture lists and retention constraints await a surface specification.

## Environment construction, movement and end

**Applicable decisions.** DS-B6-3 and DS-B6-4. **Open dependencies.** B3/B5 role correspondence, `StoredInv`, `HXfer`, `EndAdmissible`, representation and resource contracts.

## B6.3. Common aggregate construction

### B6.3.1. Environment schema

Value fields take eligible copies, direct transfers or nested productions. Pointer fields can take `&x` or `&mut x`. A value field may itself carry holders, dependencies, owned storage and duties. Copying demands the copy contract, including preservation of any permitted relations and exclusion of duplicated exclusive rights. A self-contained copy can outlive its source. Copying a pointer-shaped representation supplies no such guarantee.

### B6.3.2. Reference plan

Apply DS-B5-4 to the aggregate. B6 specifies how pointer initializers participate in this plan.

| Initializer | At its field position | After expressions | Establishment |
|---|---|---|---|
| Eligible copy | Perform the contracted copy | — | Keep the effects actually produced |
| Direct `move x` | Designate and reserve by O1 `Observe` | O3 then fresh O1 `Modify` | O4 |
| `&x` | Designate and reserve by O1 `Observe` | Keep that reservation | O8 of that same authority |
| `&mut x` | Designate and reserve by O1 `Observe` | O3 then fresh O1 `Modify` | O8 of the replacement |
| Nested production | Run its own protocol | Keep actual effects | As contracted |

1. Evaluate field positions in the designated order.

2. Complete preparations that can select a recoverable interruption.

3. End all reservations requiring replacement in the order of the affected fields.

4. Acquire their fresh `Modify` authorities in that same order.

5. Perform the prescribed O4 and O8 operations in field order on successive states.

Each step has its own preconditions. There is no atomic upgrade, artificial O6, fictitious yielding or closure-specific frame.

**Inherited.** In a direct move of an aggregate literal, the replacement `Modify` authority is an ordinary derived authority held by the current frame. It is an end unit of class `FrameAlias` (B3.5.1). Its only demand is the source-side witness of the O4 (B3.5.2). B3.5.5, step 2, therefore designates its O3 at the earliest post-action insertion boundary of the edge that carries that O4, from the full support-closed demand sets.

**Requirement.** The reference plan of the literal is read with this end placed. Order it with the other ends of that boundary under B3.5.6 and verify its actual O3 preconditions with the rest of the plan. Place it once. Ending this authority does not restore the moved value. This provision does not release an authority stored by O8 or yielded by O6.

**Requirements and modeling assumptions.** This classification uses the full support closure. If a distinct later demand is claimed, establish that it is permitted and recompute the actual graph. The direct plan’s sole-demand premise would then require separate justification. Never extend the temporary to repair a failed placement. B8.2 tests multiple moves and simultaneous ends. The known omission in the exploratory literal constructor leaves this check to reference reconstruction.

**Evidence.** The exploratory literal fragment does not place this end. After the tested direct move the replacement authority stays active and frame-held. The root can then neither write to nor reserve the source region. A write through the replacement authority is accepted. After its release the root can do both.

The six-operation prefix stops the two root attempts at index 6. Writing through authority 3 succeeds in seven operations. Explicitly releasing 3 and then writing or reserving succeeds in eight. In A819 acquisition and reading the moved contents are separate questions. The manual release contrast does not exercise an implementation of B3.5 placement. The exploratory fragment is overly restrictive here.

**Evidence.** In an evaluated two-move trace the two ends are accepted after each O4 and after the second O4 in either order. The final verifier tested one O3 immediately after its corresponding O4 for each move, and both O3 operations after the second O4 in each order. All three variants accepted 13 operations and allowed root writes to both sources by step 15. Without these ends the first root write stopped after 11 operations. This external evaluation supplies no theorem about placement or freedom to reorder ends under B3.5.

### B6.3.3. Fourth endpoint of a reservation

The reservation role ends by prescribed replacement, own yielding, withdrawal on interruption or own storage by O8. In the last case the authority remains active with its new holder. Counting that event as O3 would destroy the very access the aggregate must retain.

### B6.3.4. Exact correspondence of storage

Match (1) protocol instance, (2) activation, (3) initializer occurrence, (4) fresh reservation identity, (5) owning frame, (6) observation role intended for storage, (7) designated destination leaf, (8) actual O8 and (9) conforming successor state. Check the acquisition against the designated source. Preserve the correspondence from designation through the store. A legal O8 to another eligible leaf fails the plan. The matching store passes under its other premises. Using the reservation as provider for another field fails. An independent legal provider, even one created during preparation, can serve that field.

**Evidence.** Own-storage persistence is conditional on the accepted pre-store segment and the stated B5 premises. The check of the destination and acquired identity does not independently bind the acquisition to the intended source. Reconstructing identities from supplied roles does not recover erased roles. Some call plans accepted by the exploratory model fail its own witness-correspondence check. Their O8 steps carry one witness where the check requires two, and their delivering O4 steps fail it as well.

### B6.3.5. Second-class authorities

**Inherited conditions and requirements.** A pointer value stores an authority under S1. It can participate in legal storage, transfer and exercise. A closure grants no way to extract unrestricted authority data, mint another exclusive right or recreate rights by changing representation. Use an actual derivation, store or transfer with its required support.

## B6.4. Interrupted construction and partial establishment

### B6.4.1. Selected interruption

**Inherited conditions and requirements.** Apply B5.3 and B5.5 at the selected interruption. Preserve the executed prefix, prepare the selected error as prescribed, withdraw still-due direct reservations in the prescribed reverse order and close the suffix actually left. Respect nested preparation and B5 constraints on what may occur during withdrawal. There is no rollback of completed nested stores, transfers, registrations or duties.

### B6.4.2. Direct and nested production

**Requirements and evidence.** Consider `{ a = &mut counter, b = move file, c = try prepare() }`. If the third initializer propagates before direct commitment, withdraw the reservations for `file` and `counter`. Neither direct initializer has consumed its source. Substitute a nested producer that has already consumed `file` for the second initializer. The same propagation now leaves that consumption effective. A767–A769 illustrate selected prefixes. A cleanup reading the old `file` must distinguish these paths.

### B6.4.3. Limits of abandonment

**Inherited conditions and requirements.** Every actually established part needs an admissible disposition even if the final binding never comes into existence. Invocation requires a complete callable. Finish and validate construction before use, or dispose of the partial units individually as permitted. A failed O4 or O8 legality check supplies no new recoverable alternative.

## B6.5. Movement, dependencies and self-reference

### B6.5.1. Movement

**Inherited conditions and requirements.** Apply O4.1–9 to actual ordered shapes, initialization states, footprints, exercisable rights, external authorities, pins, holders, owners, anchors and resulting conditions. Preserve internal relationships across the actual correspondence. A legal change of logical owner may leave owned storage physically stationary. Transfer of the enclosing value gives no permission to relocate pinned storage.

### B6.5.2. Dependencies

**Inherited.** O5 records a real dependency without granting access. O8 stores a derived authority. A plain write can coexist with the first in a state where an incompatible stored observation would prevent that write. End the conflict legally or use a disjoint region. Retain the dependency even where a write succeeds.

### B6.5.3. Self-reference

Permit an in-place configuration when its operations satisfy S1. Check later movement and end on their own states. **Evidence.** In step-2 witness 6 an internal observation can be stored, then blocks the tested transfer and O12. Removing it allows the tested operations. A794, A804–A805 and A814 give related contrasts.

**Open obligations and questions.** These facts give no general typed representation theorem for the residue.

**Evidence.** The review witnesses state the twins at fixed mode separately from the original evidence. A `Modify` authority over one part of a place is stored into the other part, with all nine store premises true, and so is an observation. A holder is not transferred into the place its `Modify` authority covers and is transferred into a free place. C3 and C4 stay partial because the original evidence does not state these twins.

### B6.5.4. Removed capture

After O3 removes an authority required by the schema, re-establish callability before invoking again. A leaf marked `Init` can lack this authority. Reconstruct the required capture legally to use the callable again. Independently check any movement or termination of the residue against the kernel, representation and resource contracts.

## Invocation, repetition and consumption

**Applicable decisions.** DS-B6-5, DS-B6-6 and DS-B6-7. **Open dependencies.** B4-O02–05 and B4-O07–16, installation protection, receiver validity and resource contracts.

## B6.6. Invocation protocol

### B6.6.1. Receiver

Use the whole environment as the ordinary receiver. `Observe` requires exercisable observation and permits compatible uses. `Modify` requires exercisable modification and permits compatible state changes. `MoveValue` requires a legal transfer to a local receiver for consumption. A function without an environment needs no fictitious receiver. Internal projections remain available for construction, designation and exercise. No public protocol for invocation on an arbitrary partition is adopted. Such a protocol would complicate alias and substitution checks. Split state explicitly when a whole receiver is too restrictive.

### B6.6.2. Preparation and entry

**Inherited conditions and requirements.** Apply DS-B4-2 to direct and indirect invocations.

1. Designate the callable and preserve the selected association.

2. Establish the receiver and operands in the prescribed order, including their reservations.

3. Complete recoverable preparations.

4. Perform the required replacement ends.

5. Acquire exclusive replacements.

6. Resolve implicit requirements by their declared protocol.

7. Derive `r` when the result protocol requires it.

8. Check O6 and install the invocation.

9. Perform prescribed incoming transfers.

Maintain hygiene, capacity, protection, provider and exercise obligations throughout. An operand failure before entry invokes B5 on the actual prefix. A nested call that already transferred a resource has changed this prefix. O6 establishes its own successor state. It cannot certify all subsequent transfers or the body.

### B6.6.3. Exercising a capture

**Inherited conditions and requirements.** Apply S1 §43 recursively. Access to the holder must support the requested use through the entire route, including the current frame. The following contrasts assume all other S1 conditions, including effective rights, coverage and validity.

| Receiver | Stored mode | Use | Verdict |
|---|---|---|---|
| `Observe` | `Observe` | Compatible read | Admit |
| `Observe` | `Modify` | Compatible read | Admit |
| `Observe` | `Modify` | Write | Reject |
| `Modify` | `Modify` | Compatible write | Admit |
| `Modify` | `Observe` | Write through the observation | Reject |

**Evidence.** A780–A781 distinguish these rows and a call without the holder. A route through an intermediate holder can succeed with the right links. A live authority inaccessible to the callee cannot justify its read. Transmit the required access to the holder or legally transmit an independently exercisable derivative.

### B6.6.4. O6.3

**Inherited.** For each `Modify` parameter with direct origin `o`, S1 §72.3 requires that `o` be exercisable in **no mode** in the resulting entry state. Passing access to the holder that makes `o` exercisable even for observation defeats this requirement. An `Observe` parameter does not itself impose that condition on its origin. Check every other parameter and every other O6 condition.

**Evidence.** Passing the derivative alone, or with a legal independent part, supplies positive contrasts. Distinct roots in step-2 witness 2 do not establish the projection case. In A772–A774 and A790–A791 distinguish a direct O6 experiment from an elaborated path. Observing the origin leaf can stop the exclusive acquisition before entry. Modifying the whole can reach O6. Record the first actual refusal. The global raw O6 contrast in A773 is distinct from these earlier stops.

## B6.7. Repeated invocation

### B6.7.1. Integrity

Every returning alternative of a non-consuming invocation, including a returned error, must leave a whole environment satisfying its use contract. This avoids an implicit residual-state protocol after failure. Nonreturning prefixes remain subject to prefix obligations.

**Modeling assumptions.** `Returning(k) ∧ NonConsuming(C) ⇒ Whole(E_k) ∧ ContractUse(E_k)`.

Check required fields, typed contents, held rights, actual dependencies and resource invariants. A legal replacement can change identities. Physical presence, a tag or initialization alone cannot establish the contract.

**Evidence.** The exploratory predicate `Whole` checks enumerated initialized leaves and, for pointer fields, the specified active rights, holders, modes and footprints in `D`. An inner frame without holder access can satisfy this test and fail both read and write. A complete schema, reachable returns and `ContractUse` remain obligations.

### B6.7.2. Replacing a capture

Temporary extraction requires lawful operations and restoration on every non-consuming return. In the first plan a returned allocation error exposes the hole unless repaired. In the second it occurs before extraction.

| Fails without restoration | Positive order under the remaining checks |
|---|---|
| `old = move E.buffer` | `replacement = try allocate()` |
| `E.buffer = try allocate()` | `old = move E.buffer` |
| `return old` | `E.buffer = move replacement`, then `return old` |

A consuming invocation may return a new state explicitly. Neither order waives replacement, termination or delivery checks.

### B6.7.3. Reinvocation

**Requirements and modeling assumptions.** Recheck the new invocation in the current state. The following abbreviation expands to the corresponding plans and checks on their successive states.

`CanInvoke(s,C,A) = CallableValid(s,C) ∧ ReceiverReady(s,C) ∧ ArgumentsReady(s,A) ∧ RequirementsMet(s,Σ) ∧ EntryAdmissible(s,C,A)`.

**Evidence.** A whole environment may contain a capture that the current frame cannot exercise. An outstanding dependent result may coexist with a second invocation. A conflicting right over another argument may prevent that invocation. In the tested consuming invocation the delivered observation survives the capture and is reanchored on the first surviving active origin, which can itself be held by a place. A view of an environment leaf and a view of an external source impose different restrictions.

A785 stops the next `Modify` acquisition on an argument at 18 despite integrity. Release of the outside observation permits completion at 24. A786 uses the same receiver mode twice with distinct destinations while the first view stays active. The two examples refute both one-sided characterizations at fixed interfaces. The exploratory test of formation and plan existence alone cannot decide the formula.

### B6.7.4. Reentrancy

An active invocation may still restrict the receiver or an argument. An overlapping incompatible recursive call fails where a later call after release, a compatible recursive use or a call on an independent environment can pass. Observation alone gives no general reentrancy guarantee. A787–A789 cover selected distinctions.

## B6.8. Consuming invocation and duties

### B6.8.1. Consumption

Transfer the environment by O4 into the `MoveValue` local receiver under B4. The old instance is unavailable for another invocation even on a returned error. Use a fresh or legally re-established instance. A second attempt must distinguish a dead old destination from a moved source by testing with a fresh destination as well (A775, A782–A784).

### B6.8.2. Duty transmitted by value

**Inherited conditions and requirements.** A transferred resource carries its termination duty according to its composition contract. A duty-bearing anonymous closure must provide a consuming invocation satisfying B5.6.4 T1 as its terminator. Non-consuming calls alone cannot supply this end. This decision avoids implicit teardown and a second anonymous termination operation. Named state with a separate terminator remains available. A derived access alone does not transfer the owner's duty.

### B6.8.3. Failure of a terminator

**Inherited.** No duty remains on the consumed receiver on **any** returning alternative. A residual resource may travel in an error charge with its real rights and duties. The old closure stays consumed. Prove the same resource was transported, discharged or otherwise accounted for exactly as required on the path. Returning an unrelated diagnostic cannot dispose of it. A nonreturning prefix establishes no discharge.

### B6.8.4. A closure never invoked

Abandoning a duty-bearing closure at scope exit fails. A legal transfer to another responsible party preserves the duty. A consuming T1 call may settle it. Keeping the resource outside under a separate disposition and capturing compatible access also works. A named aggregate may provide its own explicit terminator. Where no duty forbids passive end, check `EndAdmissible` on every affected part, including partial, zero-size and owned storage with `Uninit` contents.

**Evidence.** The duty calculation uses supplied place correspondences and discharge events. It does not establish their fidelity to transfers, releases or actual termination. A816 includes real O4 steps in examples. A supplied discharge after a read is independent evidence still owed. A false relocation to 99 can pass the pure T1 test. A late discharge can conceal an earlier end and duplicate records may disappear together. At-most-once and vacuous tests cannot establish exact accounting.

## Escape, results and cleanup

**Applicable decisions.** DS-B6-8 and the B5 composition part of DS-B6-10. **Open dependencies.** O7, B4-O10–12, the B5.11/F1 composition target and B5.11/F2 carry-over, B2 landing, result isolation and concurrency.

## B6.9. Escape

### B6.9.1. Principle

`EscapeAdmissible` abbreviates the checks required by each actual operation and crossed boundary. Follow the transitive supports of transferred or retained data through O4, O5, O7, O8, O12 and O13 as applicable, the validity contracts, B2 dispositions, B3 facts and B4/B5 protocols. No independent lifetime calculus, implicit allocation or extension of storage duration follows from capture.

### B6.9.2. CF-T19

| Configuration | Design verdict under other premises |
|---|---|
| Return a closure observing a dying local root | Reject |
| Construct and invoke it before the root ends, then close legally | Admit |
| Return an access derived lawfully from a surviving caller parameter | Admit with anchors, contract and delivery |
| Return an eligible autonomous copy | Admit |

**Evidence.** A801 stops the negative transfer after seven operations and supplies three positive configurations. A kernel-legal path can still violate an undeclared retention constraint.

### B6.9.3. Scope boundary

**Inherited conditions and requirements.** A frame may survive the O13 end of a scope-local unit. Moving a closure into an outer scope cannot keep the target alive. End the access in time, copy autonomously or preserve genuinely longer-lived support. A803 and step-2 witness 5 concern one frame. Freshness of all loop activations remains a separate B2/B3 obligation.

### B6.9.4. Default non-escape

**Inherited conditions and requirements.** Under S1 §64 a safe interface must declare the dependencies it actually requires. In the absence of the relevant permission, retain no dependent access received through the interface in a result, receiver, other modified place, callback queue, error charge or other surviving effect. Lawful local exercise can end before return. Declared retention with surviving support can pass. An eligible autonomous copy retains no source dependency. Surface notation is open.

**Evidence.** The retention check can miss a stored access moved through another local, a stored access established by a nested callee, and an O5 dependency moved into a surviving destination. It can also retain a record of an access already released. In the reviewed traces the surviving destination carries `[7]`, `[9]` or `[0]` respectively despite an empty computed summary. The nested access remains readable. In the release contrast the destination carries `[]`. These are correspondence failures of the check. S1 continues to track the actual state.

### B6.9.5. Joint trajectory

**Open obligations and questions.** Exhibit and justify on **one trajectory** a partial transfer of the environment, a change of owner of owned storage, an O5 dependency on a distinct place, the original support's end or blocked end, and the survival conditions of the destination and holders. Compare an invalidated support against a legally preserved or discharged dependency. A808 gives separate component examples and a direct dependency check. Their conjunction on one trajectory is outstanding.

## B6.10. Dependent results

### B6.10.1. Sources

The result can depend on the receiver, a held capture, an explicit parameter or another declared support. Check each relation on the relevant alternative and transport it with the operations actually performed. A dependency on the environment leaf and a dependency on its external referent have different consequences.

### B6.10.2. Delivery

**Inherited.** Prepare the result in `P`, close the suffixes actually left, perform the final O4 from `P` to `D`, take O7/C6 as the next local protocol step and apply the outcome correspondences. No user action of that context intervenes between final delivery and O7. Other contexts remain subject to S2. Check the actual use of `r`, the destination and the successor. A delivery label or `ExitPre` alone supplies no transfer. A807 contrasts an already `Init` destination with an admissible `Uninit` one.

### B6.10.3. Descendant view

**Evidence.** A806 records the following actual invocations. Numbers are trace-local authority identifiers. The columns track the view's origin around O7.

| Case | Delivered view | Before | After | Consequence |
|---|---:|---:|---:|---|
| (i) External source through a retained capture | 8 | 4 | 4 | The capture remains the origin. |
| (ii) Environment leaf | 7 | 4 | 1 | The parameter ends and the leaf remains constrained. |
| (iii) Consumed capture | 10 | 4 | 0 | The source root survives and supports the delivered view. |
| (iii′) Surviving intermediate observation | 11 | 5 | 4 | The first surviving active origin is held by place 4. Skipping it is wrong. |

**Evidence and outstanding obligations.** Apply S1 §73.4 with its actual premises. The following are bounded contrasts, with general composition still open.

| Question | Negative and positive sides | Evidence boundary |
|---|---|---|
| Held capture | Premature removal can fail while compatible retention succeeds. | A796, A806(i) |
| Dying root | Delivery relying on a dying local fails where an autonomous result succeeds. | A801, A807, distinct configurations |
| Ending intermediate | Invalid loss of support fails. Legal reanchoring may preserve the view beyond the capture. | A806(iii), (iii′) |
| Holder movement | An invalidated anchor or conflicting pin blocks transfer. A preserved association may move. | A795, A797, A805–A806 |
| Reinvocation | A real conflict blocks use. Compatible observation may coexist with another call. | A785–A789 |

Survival of an authority does not imply stability of its physical location. No general result isolation follows.

## B6.11. Errors, scopes, `defer` and `errdefer`

### B6.11.1. Creation and registration

**Inherited conditions and requirements.** Distinguish construction of an action's environment from registration of an occurrence. Interrupted preparation gives no complete registered occurrence. Keep the obligations of all established parts. A completed registration is tied to its actual activation. B5 T2 checks the resolved use context. A bare recoverable call as statement or direct deferred action fails. A compatible binding, field, argument, return or local handling can satisfy T2 without discharging the resource.

### B6.11.2. Selection

**Inherited.** Apply DS-B5-7 to the active suffix in per-activation LIFO order. Select `defer` for both closure reasons and `errdefer` for the selected `Error` reason. Local recovery followed by ordinary closure does not select `errdefer`. A skipped action still needs an admissible disposition of its environment.

### B6.11.3. Capture and cleanup

Consider `open file`, register `errdefer close(file)`, move `file` into a closure, then return an error. Cleanup cannot use the consumed source. Place the move after the last relevant recoverable operation with all remaining paths covered, keep the resource outside with compatible access, or establish a real disposition on the closure whose action can exercise the terminator. Verify action order, including the case in which a later action consumes the resource before an earlier action runs. Ending the replacement authority in B6.3.2 cannot repair missing contents.

### B6.11.4. Failure inside an action

**Inherited.** Keep the reason stable, protect the prepared result and respect B2 structured-transfer limits. A `try` escaping the action fails. Handle failure locally or use an independently called function's own return boundary. Preserve the remaining filters and actions. Divergence, a global `trap` or a cut does not complete the action, imply cleanup or discharge a duty. Preserve P05 and B5 exhaustion, cancellation observation and termination distinctions.

## Interfaces, substitution and transmission

**Applicable decisions.** DS-B6-9 and DS-B6-10. **Open dependencies.** Specs 4 and 6, B7/B8, physical realization and future suspended computations.

## B6.12. Callable interface

### B6.12.1. Public information

Apply B4.3 to indirect calls. A separately declared interface must provide the information needed for the retained checks without consulting the hidden body. The following groups organize that information without reducing B4.3.

| Public fact | Use |
|---|---|
| Types, ordered shapes and modes | Operand preparation, delivery and validity |
| Receiver mode | Required rights and possible consumption |
| `parameterResourceRelations` | Interactions of parameters, holders and resources |
| Global and administrative requirements | Identity, availability, route and exercise of providers |
| Dependencies and anchors | Retention and surviving effects |
| Prefix effects | Mutation, consumption and other relevant effects before any stop |
| Returning alternatives | Results, errors and substitutions by outcome |
| Duties | Transmission and discharge |
| Transferability and Shareability | Applicable eligibility |
| Waiting and possible completion | Associated control contracts |

Private environment relations can remain hidden only when they affect no public obligation.

### B6.12.2. CF-T20

**Inherited conditions and requirements.** OB-C07 requires the applicable transfer and sharing eligibility to be determinable from types, signatures and declared constraints. Local checking of an anonymous closure may inspect its actual captures. At a separate boundary, an eligibility that requires reading a private body fails. Sufficient declared constraints backed by verified satisfaction pass. Keep Transferability and Shareability distinct under C9. A836 treats eligibility as supplied abstract information. Derivation from types remains with Spec 4.

### B6.12.3. CF-T44

**Inherited conditions and requirements.** S1 §§28, 43 and 90 provide no ambient access. A generic constructor receiving a modifying parameter need not discover that its caller supplied a global. A legal route through the receiver can exercise an established capture. The contract still has to cover the actual requirement and effect.

| Access attempted | Contract | Kernel in A839 |
|---|---|---|
| Silent interface, ambient root | Reject | Reject |
| Silent interface, valid capturing environment and holder chain | Reject | Admit |
| Declared requirement with legal provider and transmission | Admit | Admit |
| Legally established capture and holder chain covered by contract | Admit | Admit |

**Evidence.** The second row runs for 12 steps. In the covered route, a modifying parameter on the environment supports exercise of a stored modifying capture on the global. A791 includes repeated use and an intermediate frame. The alternative requirement route derives from the caller's lawful chain and transmits under O6. Demanding an additional derivative on the global in every case would defeat the generic construction and can conflict with O6.3 if the holder accompanies it. The actual provider and capture must be bound to the right identities. There is no amendment to §28.

### B6.12.4. Separate checks

At definition, check actual captures, body prefixes, alternatives and survival against the interface. At construction and replacement, check the private association. At a separate call site, resolve the public contract and check the actual operands, rights and eligibility. A construction fact requires preservation or fresh verification at use. The body-independence guarantee of OB-C07 has its own scope. Additional modularity is a proof obligation.

## B6.13. Substitution

### B6.13.1. First discipline

Require equality of resolved public interfaces up to consistent renaming of formal roles. Well-formedness and canonical resolution precede comparison. Code identity and private environment layout are immaterial to that comparison. Validate an adapter as an ordinary implementation of its presented interface. Comparing its descriptions alone cannot validate its body.

**Evidence.** A826–A835 cover finite, ordered, well-formed descriptions. A834 proves both directions on that domain. Mapping the ordered parameter roles covers the target roles and injectivity on the relevant source roles supplies the bijection. All thirteen represented fields count, including opaque codes. Two absent roles can collapse to the same out-of-range index on malformed inputs. Reject malformed descriptions before comparison. Preserve order where the representation requires it.

### B6.13.2. Semantic inclusion

**Assumptions and outstanding obligations.** `Σimplementation ⊑ Σexpected` would require justified preconditions, prefixes, outcomes, stops, surviving effects, responsibilities and observable behaviors. Equality can require explicit adapters where an inclusion rule might admit substitution. Spec 6 retains semantic inclusion. B6 adopts no general variance or search procedure.

### B6.13.3. Prefix counterexample

**Requirements and evidence.** A target that writes and then diverges violates a read-only interface even if all return postconditions hold vacuously. Permit the write explicitly, supply the right and avoid an incompatible termination promise for the positive case. A837 exercises a finite prefix without a return. It establishes no infinite behavior.

**Evidence.** Prefix checks cover selected reads, writes and transfers. They omit stores, releases, ends of use, deallocations and pins as distinct effects. Requirement positions and modes do not by themselves establish provider identity. Interface equality is exact for well-formed ordered descriptions in the represented fragment. Body conformance, validity of private associations and operation legality remain separate obligations.

## B6.14. Manual dynamic dispatch

### B6.14.1. Function tables

Apply ordinary aggregate, designation and indirect-call rules. Establish (1) read access to a valid entry, (2) the identity of the selected target, (3) the association of code and state, (4) its validity through use, (5) satisfaction of the public interface and (6) lawful preparation of receiver and parameters. Check index bounds and actual replacement. A stale selection fails where renewed designation or an eligible independent copy survives.

A representative indirect path reads the selected entry, retains its valid association, prepares the receiver and arguments, resolves providers, enters by O6, transfers incoming values, exercises the linked holder, prepares `P`, closes the actual suffix, transfers to `D` and exits by O7/C6. Crossing the two holders fails at exercise in A840. Replacing the table cannot repair an earlier invalid designation.

### B6.14.2. Burn

**Requirements and open points.** CPU and GPU entries require their matching contexts. A signature-compatible GPU operation paired with CPU-only state fails. Select the matching state and maintain its association. A `TensorHandle` supplies no right to its `Tensor Context`. Validate identity, generation, `MetaRight`, administration and any required grant. An observation cannot substitute for administrative authority. Keep fresh O14 issuance distinct from O17–O19. A840–A842 cover selected table and arena cases. Full handle resolution and backend contracts remain open.

### B6.14.3. Boundaries

**Inherited obligations.** For traceability, retain EX-01–EX-24 with their receivers and recorded statuses in the single non-normative register (viewed in Appendix B). In particular EX-01–03, EX-05–07, EX-12–13, EX-20–21 and EX-24 carry eligibility, dependencies, function interfaces, dispatch, context rights, copy and error contracts. EX-08–11 retain variadics, the reflection question as corrected in Appendix B, numeric operators and `[F: Float]`. Any later order or transmission mechanism must preserve B1/B4. Closure ABI, size, a standard vtable, universal type erasure, overload syntax and CubeCL numeric families remain outside B6. EX-17–19 cover realization and external boundaries.

## B6.15. Concurrency and suspended computations

### B6.15.1. Concurrent transmission

**Inherited conditions and requirements.** A repeatedly invocable closure can remain `Confined`. Sharing code says nothing sufficient about sharing the environment. Check structural eligibility, actual rights and each transmission independently. In ECS and NNE workloads, incompatible overlapping modifications fail where actually disjoint regions can support two closures subject to O2, `DDSound` and all transmission conditions.

### B6.15.2. Interface to B7

**Inherited obligations.** Export actual captures, footprints, held and exercisable rights, owners and holders, anchors and dependencies, duties, prefix effects, and transmission and restitution relations. Preserve C5 ordering and transmission constraints, C22 routes and controllers, C43 `cap` distinct from current-frame exercise, and C6 without implicit synchronization or waiting. B7 retains concurrent guarantees, completion, publication and OB-C09. EX-04, EX-14, EX-16 and EX-22–23 retain their own scopes. A863–A865 supply limited projections and sequential contrasts. No `spawn`, cancellation or synchronized-abstraction theorem follows.

### B6.15.3. Compatibility with suspended computations

**Inherited obligations.** A1, F14, Q14 and EX-15 retain the future protocol. Preserve the following conditions without choosing a suspension representation.

| Case | Reject | Positive counterpart |
|---|---|---|
| CF-T28 | Incompatible use while waiting | Keep and respect the restrictions |
| CF-T29 | Loss of required pinned storage or premature unpinning | Preserve it and justify O16 under `ExternalDone` |
| CF-T30 | Migration inferred from eligibility alone | A future protocol establishing transmission, anchors and publication |

**Evidence.** The O16 contrast uses different contracts `KX` and `KB`. The positive migration protocol remains open. No resumption or migration semantics is introduced.

---

<a id="spec3-B7"></a>

# VII. Concurrent Control Flow and Cancellation

DS-B7-1–12. **Open obligations and questions.** Interface summaries, prefix stability, admission, F8–11, the C5 simulation and event correspondence. Apply the distinct checks below even when the kernel admits the entire script.

### B7.0.2. Decision index

| ID | Origin | Reference choice | Clauses |
|---|---|---|---|
| DS-B7-1 | P-B7-1, P4 | Compose under interference and require justified anchor provenance. | B7.1–2 |
| DS-B7-2 | P-B7-2, M2 | Evaluate in presentation order, reserve by occurrence and use R2. | B7.3, B7.6 |
| DS-B7-3 | P-B7-3, P2 | Admit before commitment. | B7.4 |
| DS-B7-4 | P-B7-4 | Preserve indivisible C4/C5 success and refine each prefix. | B7.5–8 |
| DS-B7-5 | P-B7-5 | Account for completion, descendants, observation and restitution separately. | B7.9–13 |
| DS-B7-6 | P-B7-6, P1 | Preserve non-enablement and require a protocol for interruptible waiting. | B7.14–15 |
| DS-B7-7 | P-B7-7, P3 | Process cancellation cooperatively. | B7.16–18 |
| DS-B7-8 | P-B7-8, P5 | Preserve mutex, recovery and atomic contracts. | B7.19–22 |
| DS-B7-9 | P-B7-9, revised M1 | Retire the unrestricted ancestry premise. Separate R1-M, R1-A.1 and R1-A.2. | B7.2, B7.30–33 |
| DS-B7-10 | P-B7-10 | Use scoped semantic contexts on a physical worker pool. | B7.34–37 |
| DS-B7-11 | P-B7-11, M3 | Keep independent tasks and a conditional minimal handle protocol. | B7.38–40 |
| DS-B7-12 | P-B7-12, P6 | Generate events and justify order without circular assumptions. | B7.23–29 |

**Requirements and evidence.** **Scope of the concurrency rules.** R1.a does not apply. Limit foreign-step stability to the C43 measure. Exclude unconditional replacement witnesses for direct value sources at launch. Do not infer the implication from C8 alone to releasability. Exclude the framing conjecture on its original domain. Exclude 4a, the proposed requirement to exercise the route of an anchor before attaching a new dependency. Apply the admission projection of B7.4. Its formalization remains outstanding. EX-22 retains its original decision status. The timing proposal in B7.2.5 remains open.

## Composition and creation

**Applicable decisions.** Separate acceptance, protocol and physical correspondence (framing §8.2). **Open dependencies.** Type contracts, exactness of summaries, the interference domain and storage identity.

## B7.1. Domain and interfaces

**Inherited conditions and requirements.** Apply B1 P35–P38. On `D(P)`, inspect every prefix, the next request, interruptions, non-enablement and `PendingReject` independently of the safety conclusion. Under satisfied contracts no safe program may reach an illegal request. Include divergence, cut prefixes and typed observations without first restricting the domain to safe graphs. Relate the relevant runs of `Exec_type` to events and to justified contents in `Exec_val` only after establishing the independent domain. A missing source in a proposed proof cannot eliminate an observation.

**Requirements and open points.** For a common invariant `J` defined independently of the conclusions, establish initialization, preservation for each family of steps, compatibility of each participant’s guarantees with the others’ assumptions, and revalidation on every resumption. An interference is any environment step possible under those contracts. Identify the verified provider of each relied-upon guarantee. Check availability, validity, exact content, admissibility of ending and order separately. Cover changes to `V`, registries, providers and contexts, including `issue`, `reset`, O11 under `Observe` and C6/C7. Test both orders of movement and reading of the content. Retain A117, A136, A147 and A189 at their original domains.

**Requirement.** Carry the eight families of B6.15.2 per occurrence. Track actual captures, footprints, held and exercisable rights, owners and holders, anchors and dependencies, duties, prefix effects, and transmission and restitution relations. Distinguish value, place, authority, context and activation identities. B4 signatures cover surviving effects on results, receivers, third parties and contexts. Check bodies, indirect calls and provider conformance to each requirement. Publish coherent code, environment, contract and occurrence. C9 and S1 §29 distinguish Transferability and Shareability. Observation, a handle or a global name establishes neither. OB-C07 and the type contracts remain open.

## B7.2. Anchor provenance and creation obligations

### B7.2.1. P4 and AvailableAnchor

For O5 begin with active authorities of the context’s live frames, including suspended frames. Close through place holders following the structure of C43, requiring one provider for the entire holder and excluding traversal of live `guarded`. For this provenance check alone, retain a route temporarily suspended by a descendant. Admit the first surviving origin actually substituted by O7 for the justified occurrence. History alone, a guessed identity or arbitrary ascent through origins is insufficient. The interface may restrict this set further.

Require an actual dependency, current-frame `Modify` exercise over the result, valid anchor height, preservation of existing anchors and transitive dependencies under S1 §64. Attaching an anchor grants no access. Distinguish identity alone, real transmission, storage too high in the frame tree and justified reanchoring. B3.2.2 allows an anchor that is itself unexercisable. Keep the B4.6.2 and B4.7.2 cases. Kernel `depend` examples establish the behavior of the encoded predicate. Value-level justification remains an interface obligation.

### B7.2.2. R1-A.1, incoming rights

In the projected final state `s′` of C4/C5, require `Allows(cap(s′,c,l),m)` for every entry demand `(l,m)` in the summary of the actual new child `c`. Include demands on transmitted rights through the prefix before its first relevant synchronization. Prove a resource created later by the child at the child step that creates it. Unrelated synchronization discharges nothing. Check effective modes, each link and C22. An `Observe` descendant can leave observation available. A `Modify` descendant suspends the origin on affected leaves. Keeping an active origin above a yielded parameter does not by itself prevent use of that parameter.

**Evidence.** In `cap_stable`, assume `DDSound`, `StaticsOK`, an `EncapsulatedTrace` from the initial state with empty registries and an encapsulated extension in which every requester differs from `c`. Contraposition of `local_loss` and induction give nondecreasing `capRank` on each leaf of `c`. Obtain the premises independently. No enumeration of dormant routes is needed for this threshold result. The finite-state test is decidable. The fidelity of a static check remains open.

**Evidence and outstanding obligations.** The entry stack is a singleton. The results `exercisable_of_capAttr`, `entry_exercisable` and `entry_exercisable4` address the existential bridge at their stated premises. The rank does not identify a persistent provider. At use, check the current frame, designated provider, effective mode, required coverage, `Init` when required and route legality. Per-leaf maxima can come from different providers. Recompute the effects of own steps. Later delegation needs separate availability and order proofs.

### B7.2.3. R1-A.2, promised ends

For each received parameter with explicit O3 planned before C7, exclude at yield every blocking dependency anchored on it, including earlier ones. Apply P4 in every context. Exclude remote O5 by identity alone. Distinguish a fresh protected derivative under B5.5 from direct yield of an old `d_i`. Track creation and reanchoring of `D`, removals, active descendants, holder changes and contracts. At release establish §62.1–5, including actual `Modify` exercise over a holding place when required. The §62.4 exception covers only the holding place whose anchor is removed simultaneously. A blocked O3 is a rejection. O7/C7 apply their own survival and reanchoring checks and may remain legal.

### B7.2.4. Scope

Apply R1-M independently of both R1-A checks. Even in the absence of immediate demand, later use requires survival and order. The reference checks do not extend the kernel preconditions of C4/C5.

### B7.2.5. Timing of dependency information

Classify each anchor occurrence over the interval in question. Responsibility follows the participant that can incur, transport or attach the dependency. Keep the obligation represented in that participant’s verified reasoning from inception. If an O5 remains due from it, perform that O5 legally **before loss of the last admissible route** justifying the attachment. Respect any earlier deadline from a mandatory actual representation, loss of the required result-side exercise or a decision without independent protection. Discharging one of several routes need not discharge the last one. Do not insert a second attachment for a dependency already represented and transported.

| Exposure | Guarantee to establish |
|---|---|
| Fresh frame-confined authority, with no foreign route or substitution into it | Enforce holder discipline and P4 in every context. Exclude direct foreign O5 on that identity. No remote attachment summary is needed for this particular risk once exclusion is established. Freshness alone is insufficient after transmission. |
| Authority accessible under a participant’s contract, including an admissible suspended route | Check its possible effects against the relying plan. The provider must justify the advertised exclusion or effects. The relying participant must justify that its decision remains valid. Removing access leaves earlier obligations to be accounted for. |
| Possible change of holder, value support or anchor | Preserve responsibility across the change. Account for the first surviving origin in each possible actual O7 substitution and its later substitutions. A possible outcome in a summary grants no permission to pick an arbitrary origin. |

Reclassify on changes including yield, receipt, O4, O7, O8 and restitution. The caller yields `r` to the receiving activation. Its special protection follows B4.6.2. A claim of confinement over the entire call by absence of any yield would be false.

**Open proposal.** **B7.2.5 / EX-03.** The general proposed test distinguishes obligations already incurred, including in-transit and received ones, from new obligations that interference can create. Before each decision that an existing obligation can invalidate, require a usable conservative representation or independent protection excluding the incompatible effect until it is accounted for. For each new possible effect identify the responsible participant, protected interval and verified guarantee or available legal treatment before commitment. A summary is not a kernel attachment. It cannot replace a required O5. This remains a proposal for the general representation and sufficiency test under F8.4, F8.6 and F11.4. No permission to omit a dependency follows. S3 retains timing and protocol correctness. Specs 4 and 6 must support expression and verification of the relations.

**Requirements and open points.** Protect withdrawals even before admission. Before `CommitBegin` a response to a conflict is available only through an actual allowed outcome with all its obligations. From `CommitBegin` exclude each interference incompatible with the remaining commitments through final checks and the last promised end, even after publication. An earlier absence check cannot establish this. Establish separately the stability of direct attachment exclusion, transport and reanchoring, descendants, holders, exercise, and applicable abstraction contracts. At each actual O3 derive S1 §62.1–5. Restart the argument in the state following each own step. P4 alone is no theorem of general O3 stability. See B8.2 for G and H.

## Launch and OB-C09

**Applicable decisions.** Keep presentation order, then a single public success. **Open dependencies.** Committed resources, faithful plans, legality at the transfer point and publication of every construction.

## B7.3. Operands, reservations and R2

Designate the callable and evaluate receiver and arguments in textual order. Each expression performs its own reads, conversions, captures and calls. A B4 wrapper may already have consumed a value. Reservation performs neither a read nor a copy. Index each reservation by protocol, activation, occurrence and fresh authority. Exclude its use by any other operation or control path, including as an O5 anchor. Do not substitute a root for a designated provider.

| Position | At evaluation | After admission |
|---|---|---|
| `ObserveAccess` | Fresh O1 `Observe` | Keep and yield this authority |
| `ModifyAccess` | Fresh O1 `Observe` | O3, then fresh O1 `Modify`, then yield |
| Direct `MoveValue` | Designation and fresh O1 `Observe` | O3, then R2. The creator keeps any separate witness |
| `CopyValue` | Permitted copy or contracted staging | Install according to the plan, using O4 for a transferred staging value. Duplicate no rights |
| Nested production | Full protocol at its position | Preserve actual effects, supports, duties and dependencies |

A reservation ends through replacement or preparation withdrawal by O3, its own yield, withdrawal on interruption, or its own O8 storage under the applicable B6 protocol. Replacement witnesses have distinct lifetimes. Preserve the temporary end before a continuation reuses the support, the B3.5 plan and the B6.3.2/B5.4.1 audit point. A reservation over an owner can prevent acquisition within owned storage. Check at each acquisition.

**R2.** Construct the final structural projection from the planned positional transfers and yields without presuming successful checks. Starting at active child-frame authorities, follow place holders to a fixed point. Owned roots follow `RootHeld`. Ignore effective modes and suspensions for this projection. A separate creator witness cannot justify itself by hiding a route. Intersection with at least one holder leaf is a conservative detection approximation only under a coverage proof. It licenses no exercise. Account separately for empty footprints and forms without bytes.

- If any leaf of an old source is reached, end its reservation without making a separate witness. At the transfer check an available provider must still justify the right, for example a root reached through a parameter yielded later or a holder transferred later. Establish the required handoff loss at its actual point.

- For an unreachable source keep the planned separate witness and prove its O3 at the designated end after the composite. Exclude foreign uses of this witness.

- Preserve pre-existing borrows. Check designations, O4/C5, R1-M, R1-A demands and later uses. R2 governs plan production. R1-A checks the promise regardless of the obstacle’s origin.

**Open obligations and questions.** Distinguish the full projection including fresh destinations under a justified renaming from detection on old source leaves. Prove totality for descriptors consulted by the closure and correspondence of the represented footprints. The static list in the exploratory model and `EnvAt` alone do not suffice (R7-03).

**Requirements and modeling assumptions.** Compute the structural transport and holder changes from the resolved operands with symbolic fresh positions before selecting the R2 list. Then instantiate the concrete withdrawals, replacements and accesses in order. Establish totality and adequacy of the descriptors, the old-role correspondence and the renaming of fresh identities before comparing images. A witness choice must not determine its own justification by masking the very reachability being tested. If independence cannot be justified, the choice remains unresolved. Do not search lists for a successful verdict.

## B7.4. Admission and commitment

Finish preparations that can have a recoverable outcome under reservations. Obtain launch and publication resources, metadata and actual usable destination storage. A reserved address range need not support the first write. A parked thread, queue ticket or pool slot suffices only under the full contract. Provide a bearer for commitments from the first possible success. Keep all earlier preparation effects.

**Requirements and open points.** Apply B7.1, B7.3 and P4 in **every context**. The admission check projects the actual planned composite, taking account of preceding withdrawals, replacements, yields, new identities and their positions. Check the relevant final `AnchorOrderC` and `AnchorOrderHeldC`. Evaluating a fixed `spawnValEff` computes an effect without checking C5 preconditions. Separately establish stability through all allowed interference and the legality of each withdrawal and promised end. The one-time projection cannot establish those conclusions.

**Requirement.** After the last permitted interruption point, `CommitBegin` opens the reference region without local recoverable failure, even with no replacements. End all reservations due for withdrawal in receiver then argument order. Then acquire required replacements in that order on successive states. Process resolved implicit accesses in declared order. Check intermediate effects and legal interference. These operations remain separate preparation steps. A blocked required right makes the plan inadmissible. An external request can be recorded while the target continues the protected protocol.

## B7.5. Abstract success

**Inherited conditions and requirements.** For access-only creation under C4, check a live creator and current frame, globally fresh context and frame identities, distinct actual yields of active derived authorities held by the creating frame, and the applicable reindexed O6 modes, origins, footprints, shapes and anchoring conditions. Create the initial frame parented to the creator frame, locals and roots. Yield to that new frame as sole holder. Check O6.3 there and O6.4 in the complete final state. A yielded active Modify derivative still suppresses incompatible exercise through its origin. The outcome is `ok` or `reject`. Derive preservation of `ConcurrentWF`, the authority invariants, both anchor orders, `NoDangling` and `NoOrphan` from the transition.

**Inherited conditions and requirements.** Any by-value transfer invokes C5 with all applicable C4 checks. Its reference transition has a single public success. Do not implement its semantics as ordinary O6 followed by O4 or expose successive public transfers. The following phases describe that reference step.

1. **Create.** Keep the live creator as executor for source checks. Create fresh identities, frame and fresh local destinations with `Uninit` leaves, no derivatives and child-held `Modify` roots under `RootHeld`. Defer yield.

2. **Transfer.** In explicit argument order, check each pair at phase entry against the effects of earlier pairs. Require usable initialized source, exercisable `Modify`, matching ordered shapes and disjoint footprints. Replace only the ordinary destination exercise of O4.1 by the fresh-construction condition. Apply §63.4 with its precise exception, §63.5 for in-place pinning, C22 and the separate R1-M discipline. No parameter to be yielded may cover any declared source leaf before consumption. Move each part to its counterpart with authorities, ownership and dependencies. Duplicate nothing. Old leaves become `Moved`, new leaves `Init`. Ownership transfer alone need not physically move owned storage.

3. **Yield.** Recheck each access parameter after transfers for activity, derived status and creator holding under §72.1. Preserve all independent pre-composite checks. Yield exactly those identities.

4. **Final checks.** Apply §§63.6–9, both anchor orders, local self-blocking prevention, final usability and O6.3–4. The direct origin of every `Modify` parameter must be unexercisable even in `Observe` from the new frame. Absence of an effective mode alone does not establish this check. Check the discipline on the final image before exposure. Derive global preservation.

**Requirement.** Order construction writes before publication. The child may act on success before any later creator O3. Identify the actual capability loss required for handoff separately from that O3. A failed inherited precondition yields `reject`. There is no recoverable C5 failure.

## B7.6. Order discriminator

**Requirements and evidence.** In CF-T22, X owns H. Keep a separate witness for X alone. X then H fails at the second source check without another provider. H then X permits transfer and immediate child rewriting of H in the example. Distinguish the transferred content from the old `Moved` place. A witness for each source had allowed both orders at kernel level and could block the child. Preserve explicit order without an implicit topological sort. Check direct overlap forbidden by C5 additional precondition 5 and holder exposure of an origin at final checks.

## B7.7–8. Failure, cancellation and refinement

| Point | Reference obligation |
|---|---|
| Interrupted evaluation or admission | Apply B7.1, B7.3 and P4 in every context. Preserve the prefix, handle acquired resources, publish no child. After local restoration and preparation of the outcome, abandon affected protocols from inner to outer. Perform O3 on all and only outstanding reservations in reverse acquisition order, including observations. Preserve retained protocols |
| Committed, before or during Create | Keep a recorded request pending. No fictitious publication or arbitrary frame removal |
| Destinations created, zero or more sources consumed | Finish the protocol outside local observation of cancellation. Keep private states inaccessible to other contexts. Represent actual effects even if a terminal stop cuts the continuation |
| Successful publication | The context exists and its duties survive. Later cancellation follows its own protocol. A worker error cannot undo launch |
| Global stop permitted by B1/B5 | Justify the terminal physical prefix. Invent no intermediate public success, cleanup, observation or continuation |

**Open obligations and questions.** F8 relates the preceding state, private steps, interference, public image and events. Project every success to the applicable C5 including check order, `V` and registry effects. Project each permitted pre-commit failure to the promised continuation with its earlier effects. Preserve authority, identity, resources, obligations and privacy at every prefix. Alternative rollback needs observable equivalence to an admitted outcome across all interferences, including losses, writes and validity intervals. Restoring bytes alone is insufficient. OB-C14 retains the reference transition proof. OB-C09 retains all interface obligations even in the absence of suspension.

## Context lifetime and restitution

**Applicable decisions.** Separate end of use, return of the right, completion, observation and order. **Open dependencies.** Complete summaries, B2/B3 end proofs and external resources.

## B7.9–10. Frame exit and surviving authority

**Inherited conditions and requirements.** C6 applies O7 to the current non-initial frame of the local stack. Transfer results legally and perform the dispositions on the edge actually taken before exit. Inspect every dying place, transitively owned storage, pins, rights, anchors and duties. Reanchor at the first active surviving origin, including one held by a place. A required origin with no survivor prevents exit. Surviving identities retain their footprints and own modes. Recheck the resulting state. Reparent directly attached initial child frames to the surviving parent specified by C6. Reparenting creates no right and entails no wait.

**Inherited conditions and requirements.** Declare every surviving effect of a call in its B4 contract even when C6 permits exit. CF-T23 and CF-T40 distinguish a loan of dying local storage, a declared loan reanchored on the caller and the same loan concealed from the caller.

## B7.11–12. Termination and observation

**Inherited conditions and requirements.** Apply C7 to the initial frame of a non-initial context only after its nested frames have exited. Check global exit conditions, dependencies from other contexts and outstanding dispositions. Record completion only after a legal step, ordering `complete` after the resulting validity ends. C7 neither joins descendants nor promises restitution of every historical right.

**Requirements and open points.** Track `OutstandingUse` by resource, activation, delegation path and potentially surviving effect. Include descendants, place-held authorities, dependencies, physical accesses still requiring order and external commitments. At a control-flow merge retain every possibility that has not been ruled out. Justify each discharge, transfer or restitution on error paths as well. A yielded derivative can end by O3, restoring a right while the task is still live. O3 alone creates no `sw`.

**Inherited.** C8 first checks that the requester is live. An unknown target gives `reject`. A known live target leaves the request disabled. A completed target gives repeatable `ok` without changing state. Successful observation receives `sw` from that target’s completion. Establish separately the synchronization chain covering the last users, restitution of the right, legality of its exercise and correct storage identities on reuse. Observing an intermediary covers only uses already ordered through it. The consuming receiver in B7.39 belongs to the library protocol.

## B7.13. End of the entry point

Retain B5.9 and P30 under `EndedCoherent`. In the closed fragment, `NormalTerminal(σ)` requires `BootCompleted(σ)` and no live context other than the initial one. The base frame never exits. Application failure can be a normal terminal status. An independent surviving child may continue or indefinitely prevent terminality. External commitments or dynamic pins can outlive internal completion. Keep `NoActiveDynamicPins` distinct from `ExternallyQuiescent`. A host requirement to drain activity belongs to the startup and termination contract. C10 and Specs 9 and 11 retain external activities.

## Waiting and cancellation

**Applicable decisions.** Cooperative request, handled by the target at declared points. **Open dependencies.** Attempt, wakeup, progress and cleanup contracts. No general fairness assumption.

## B7.14–15. Non-enablement and WaitProtocol

**Inherited conditions and requirements.** Non-enablement preserves the request and continuation. It produces no result, successful abstract transition, ordering or exit edge by itself. Other contexts may act. Reclassify each attempt in its actual state with independent illegality taking priority. Blocking, retry and yield are possible implementations. Account for polls, queue accesses, failed CAS, wakeups and metadata. Distinguish persistent waiting, a divergent loop and a cut prefix. No fairness assumption is implicit.

**Requirement.** Interruptible waiting requires a separately declared protocol. A polling protocol alternates token observation and a lawful total attempt, committing a single decision in local order. Record a successful acquisition and its grant obligations before reacting. If cancellation is observed first, invent no acquisition. A request can precede its observation. A blocking multi-source protocol must prove unique arbitration, single delivery, lawful removal of losing registrations and support validity through the last wakeup. A wakeup alone establishes no restitution.

**Requirements and open points.** An atomic flag published before C7 may end polling. It cannot establish C7 or progress toward it. A subsequent C8 can still wait. C16 supplies no public busy result. A distinct total attempt would need coherent C16 success, lawful observation of occupancy without a grant or rights mutation, or rejection for illegality. Justify controller access, events and any permitted spurious failure. No fourth mutex protocol is added. EX-16, OB-C05 and OB-C08 remain open. CF-T35 includes a request recorded during a disabled `acquire` and processed at the next legal point.

## B7.16–18. Cooperative cancellation

Require explicit authority to signal the correct activation and a lawful observation route for the target. The reference signal is monotone and idempotent per activation, with independently valid storage, fresh identity and ordered publication. A `release` store and an `acquire` load reading its publication give one reference scheme. The value read determines observation. Infer no delay bound, edge from a load that misses the publication or data ownership transfer from signaling. Prevent reuse while an old token remains accessible.

The requester cannot remove another context’s frame or revoke its rights by signaling. The target processes the request at a point where its local control can close the path. Use a permitted outcome such as a declared error or ordinary return. Retain the B5 exit reasons without adding `Cancel`. Distinguish request, path selection, propagation and completion. Apply actual B5 classification to `defer` and `errdefer`. An external cause alone cannot select `errdefer`.

| Target state | Required treatment |
|---|---|
| Before admission or during abandonable preparation | Apply B7.7 to actual committed effects. A failed preparation creates no child |
| Committed, constructing or publishing | Record the request, observe after the protected point, then dispose of actual effects |
| Before first invocation | Skip only if the contract closes all rights, supports and arguments and no environment duty requires consuming invocation. Otherwise enter and place the first check inside |
| Cleanup under way | Preserve the selected closure and continuation. A signal alone causes no reentry, replay or skipped action. Preserve the selected B5 reason throughout that closure |
| Tasks already launched | Stop avoidable launches. Account for every relevant published task even if it did no useful work. Signaling descendants requires authority. Distinguish independently surviving tasks |
| Pin, device, callback or external access | Maintain storage and rights. O16 requires actual `ExternalDone` before the applicable O7/O12/O13 checks. A request alone is insufficient |
| Global `trap` | Retain the B1-D01 prefix. No ordinary continuation, implicit cleanup, synthetic completion or publication |

**Open obligations and questions.** F11 must cover every such prefix, including concurrent requests during closure and indefinite blocking of an action responsible for restitution. Safety implies no termination guarantee. Arbitrary removal of activity or foreign revocation cannot serve as a C45 loss proof. Deferral of Q14 leaves OB-C09 in full.

## Synchronization

**Applicable decisions.** Apply C11–C25 without extending the operations. **Open dependencies.** Controller, library contracts, C35–C42 and C48–C50.

## B7.19–20. Mutex construction and acquisition

**Inherited.** Retain all eleven C13 conditions, including footprint separation, protected root owned by `M` in the reference layout, `K.SharedMutable(ctl)`, unique records and initialized leaves. Justify the initial ordinary write under `Modify`, initial placement in `mo` and order to every user. Registration creates no right. Evaluate C12 and C21 on current identity and positions through movement and death.

**Inherited conditions and requirements.** Preserve the six C22 restrictions throughout the public abstraction.

1. Exclude ordinary derivation directly from live `guarded`, including hidden creation in compound operations. Legal reanchoring of an existing descendant has its inherited meaning.

2. Keep synchronized derivation inside validated acquisition.

3. Check each C5 source at the start of its own transfer. Exclude independent transfer of the slot holding `guarded`, a strict structural subplace of that slot or the controller. A complete mutex or enclosing value remains eligible under O4. Prove preservation of `SyncInv`. Apply R1-M separately in the reference discipline.

4. Check actual controller accesses and effects, including ordinary reads. Merely naming an enclosing structure does not identify an access.

5. While live, exclude independent `endUse` on the controller and strict structural subplaces of the slot. Apply unchanged O12 to the slot, mutex or enclosing values.

6. For every actual ordinary right premise, including intermediate and prospective states, require a valid entire holder chain avoiding all live `guarded` authorities. A valid alternative chain suffices. Exempt the subject of C18.1 only for that recovery check. Its slot justification must still exclude every other live entry’s `guarded`. A derivative of a grant has a different origin from a new direct derivation of `guarded`.

**Inherited.** C14 requires the live entry, absence of a registered grant and the required effective and exercisable controller right. Verify C15 separately, including own mode `Modify` even for empty footprints. An ordinary route alone cannot authorize `deriveSync`. Under C16 first classify independent illegality, then lawful contention if occupancy prevents acquisition, then coherent success. An inactive recorded grant can still block. Expose no partial acquisition. Connect gain, RMW and the publication actually read under C48.

## B7.21. Unlock, abandonment and recovery

**Inherited conditions and requirements.** C17 requires a releasable active grant without blocking descendants or anchors, and controller rights both before and in the prospective state after O3. Failure of those conditions gives rejection. Order logical loss before the `release` publication of availability. O3 or frame exit without `unlock` can leave occupancy indefinitely. The local contract determines cleanup duties.

**Requirements and open points.** CF-T36 distinguishes three levels. If A retains shared access preventing B from exercising `Modify` over `guarded`, C18.1 fails. If A abandons the grant and returns that access by O3 alone, B may satisfy C18 without order from A. In the positive counterpart, actually observe A after termination, establish the other C18 premises, publish with `release` and have the appropriate acquisition read that publication or its release sequence. C18 does not require `grant = none`. Check relevant descendants, resolved controller, additional right, linearization and pending physical interferences. Recovery must preserve an already linearized acquisition. Treat a recorded grant that is still active as such an acquisition. Recovery is then not admissible, whatever the protected footprint. C18.2 yields this exclusion only when the footprint is nonempty. This is an acceptance condition of this specification derived from C48. It adds no precondition to C18 and does not require `grant = none`. Entry identity or new publication alone cannot repair missing prior order. Include delegated grants.

## B7.22. Access disciplines and CAS

**Inherited.** O9 and O10 remain non-atomic. C42 requires effective, exercisable `Modify` for these ordinary operations on `Atomic`. C37 governs atomic reads. O11 depends on each leaf’s discipline. `Synchronized` requires its protocol to order every applicable conflict. `Confined` excludes simultaneous present capabilities across contexts and requires handoff order. Justify atomic unit size and alignment. A nonempty composite store under C38 has at most one atomic leaf and the annotation exactly when required. An empty store may have no annotation subject to the remaining O11 obligations. Its empty effect alone produces no leaf event. An RMW requires exactly one atomic leaf.

| C40 operation | Permitted order |
|---|---|
| Atomic load or failed CAS | `relaxed`, `acquire`, `seq_cst` |
| Atomic store | `relaxed`, `release`, `seq_cst` |
| RMW or successful CAS | `relaxed`, `acquire`, `release`, `acq_rel`, `seq_cst` |

**Requirement.** Check independent success and failure orders. Successful CAS uses one indivisible modifying RMW under O11. Failure, including permitted spurious failure, uses C37 and adds neither a modification nor a grant. An illegal annotation is a static rejection. Constrain values, comparison, branch and `rf` through the model without a hidden graph lookup in the local predicate. EX-23 grants no additional mutation under `Observe`.

## Correspondence and events

**Applicable decisions.** Generate effects from the operations and the chosen realization. **Open dependencies.** F10, OB-C19/20/22/25–28, S1 §82 and C26–C53.

## B7.23–25. Coverage

Generate ordered typed events from their producing phases and chosen realization. Preserve context, storage identity, bytes, access kind, relevant values and annotations. Include auxiliary accesses, metadata, staging, failed attempts, discriminant reads, controllers and scheduler activity. A logical effect may have zero or several accesses. Place construction, gains, losses and validity events at their actual positions. Neither `Moved` nor `Uninit` ends validity. For loss inside the access step, prove `po(e1,r)` and the required publication order even when `r = i` at step level. Justify marker erasure only at the permitted domain and direction of C29/C34.

**Inherited.** On C26 graphs preserve the seven C34 conditions. Establish functional `rf` for reads with matching units and values, strict total per-unit `mo` including initialization, immediate RMW predecessor, coherence, irreflexive `hb`, `NoThinAir_ERN = acyclic(po ∪ sw ∪ rf)` and `SCConsistent` using `psc`. Separately require finite causal past `PrefixFinite((po ∪ sw ∪ rf)⁺)`. Do not require every `rf` source to precede the read in the abstract enumeration. Request order supplies no physical global order. RC11 remains comparative. No atomic `rf` for non-atomic contents.

## B7.26–29. Required ordering arguments

| **Open obligations and questions.** Case | **Open obligations and questions.** Chain to establish | Discriminator |
|---|---|---|
| Transmission | Creator access and relevant loss before `spawn`, `sw` to `start`, then child use. Each construction write precedes publication and reaches every other user by `hb` | Late write or a destination represented only by its birth |
| Restitution | For every actual user, last access and required loss before return publication, then observation and reuse. C7 loss precedes `complete`. Compose transitive observations | O3 alone, an unobserved delegate, or a `done` indication |
| Mutex | Earlier section, grant loss, publication, direct `rf` or contiguous same-unit RMW sequence under C48, acquisition, gain and next conflict | Intervening ordinary store, controller change or recovery lacking order from the old holder |
| Validity | Birth before construction, accesses within validity, caused ends before `complete`, old accesses and end before new accesses on overlapping bytes. Use internal order or `hb` as applicable | Same address, fresh identity and no order from the old stack |

**Inherited conditions and requirements.** Keep three obligations distinct. `HandoffOrdered` requires `hb(r(e1,e2,l),e2)` for each exclusive C44 pair, even when the loss occurs at the first access step. `SyncOrdered` names the separate requirement to establish actual synchronization order for nonexclusive conflicting non-atomic accesses on Synchronized storage under C51.2(d). `LifetimeOrdered` places accesses between the applicable validity boundaries, with program or declared intra-step order locally and `hb` across contexts. It includes the constraints on reuse for a distinct identity. Neither validity onset nor a loss of rights alone publishes the constructed bytes.

**Requirement.** Under C44 consider different-context conflicting ranges on the same logical leaf with at least one non-atomic access. Compare the earlier context’s capability at the access step with the mode used for the later access. Apply the distinct `Confined` criterion. Identify the end of the C45 incompatible period and prove `hb(r,e2)` under C46. L1 gives locality and state L2 gives exclusion. Establish existence, location and order of the actual loss marker separately. Nonexclusive synchronized conflicts require `SyncOrdered`. Cover effects on `V` through `EffectHandoff`, eligible fixing steps, `VSource` and generated protocol obligations checked under `PC` (Appendix A, P36). Include O8, `issue` and construction without equating their effects to a write label. Establish value, right and event correspondence separately.

**Evidence and outstanding obligations.** The four diagnostics from `B7W1.cross_context_runs_are_encapsulated_traces` and the B7-T85 delegate have generated negative instances in the exploratory evidence. A hand-supplied graph alone would not demonstrate generation. Separate kernel diagnostics from generated events of admitted plans. Establish C51 on the entire image of admitted programs before applying C52 under its premises. Preserve C53 projection boundaries. Encapsulation and simultaneous exclusion leave OB-C24 open.

## Ancestry and movement

**Applicable decisions.** Separate tree history, current exercise and the reference discipline. **Open dependencies.** Invariants on reachable states, transitive ownership, grants and anchors.

## B7.30–32. Counterexamples on the internal domain

**Evidence.** The unrestricted conjecture of framing §5 B7.1 fails even on encapsulated traces. These examples start with empty registries. S1 §40 separates composition from ownership. O4.4 and C5 additional precondition 5 do not treat all leaves of owned allocations as source leaves.

| Trajectory | Decisive fact | Result and boundary |
|---|---|---|
| B7.31 `movedOwner` | W receives `dH`. The creator moves X, owner of H, to sibling A. The frame of H becomes 3, outside the ancestry of 2. W can still write | Kernel and encapsulation admit the run. R1-M excludes the move |
| `movedByCall` | The creator enters a called frame and moves X there by O4. W can write. The called frame cannot exit in that state | No second launch is needed. The trajectory still contains a move |
| B7.32 `posted` | X owns H which owns B. W receives `dH`. A receives X and `dB`, stores an observation of its local in B, then releases `dB`. W can read the later frame’s local | Both anchor orders hold. Direct storage in a place anchored too high still fails |
| `retained` | The creator keeps `dH` on child-owned storage, writes after publication and prevents child termination until release in this example | R1-M rejects. Restitution alone does not establish C46 |
| `carried` | The creator keeps the active but suspended origin of `r_i` and moves the region’s owner. The child writes but cannot terminate even after O3 of `r_i` | R1-A.1 passes and R1-M rejects |
| `storedC5` | O8 stores `dH` in a creator place. Only an independent value moves while `dX` is yielded | R1-M passes and R1-A.1 rejects immediate use of H |

**Evidence.** In the original `posted` launch the worker’s outstanding access matters. Once returned, the same launch fails the final `originHidden` check. For the movement counterpart, terminate and join the worker, release `dB` and transfer X alone (B7-T94). Retaining `dB` in that variant violates the post-yield check. Distinguish the event-order counterpart B7-T97.

## B7.33. R1-M and remaining proof plan

At each O4 and the start of each individual C5 transfer determine the transitive owned storage following the parts actually transferred. Moving one field alone leaves container-level ownership with the container. When the destination frame is neither the source frame nor its ancestor, reject in the reference discipline any **active** derivative that covers a leaf of that storage and is held by a frame of a context other than the executor. Include suspended frames. For C5 also check after the actual yields that no creator frame retains such a derivative on the storage carried into the new branch. Under the same frame, context and timing conditions, both checks also exclude every active derivative whose current origin chain reaches a root of that owned storage, even if its footprint is empty. Such a derivative need not prevent access to any leaf, but C7 cannot terminate the child if the derivative would survive without a surviving active origin when that storage dies (S1 §73.4). Restrict the §63.4 exception to the source footprint. Apply §§63.6–7 and both anchor orders to place holders. There is no blanket ban on moving a local owner under borrow.

A usual positive counterpart observes restitution that has actually removed the obstacles. Joining an unrelated task does not suffice. For a mutex use C13.5 for protected storage and test an active grant at a third party after returning any access to the holder that would already block O4. This instance remains due. Preserve C22.3.

| Target | Status | Domain and remaining work |
|---|---|---|
| F9.a | **Evidence.** Refuted, objective F9.1 completed | In some internally reachable states current exercise on a leaf is possible outside its place’s ancestry |
| F9.b | **Assumptions and outstanding obligations.** `H-FrameHistory` | Prove a frame of a different context entered after creation of W cannot become W’s ancestor by ordinary internal transitions. Connect fresh identities to occurrence times over every prefix. Include stack extension, O6, C4/C5 and C6/C7 |
| Route lemma | **Open obligations and questions.** F9.3 | Use an actual §43 exercise route through place holders, full required coverage and effective anchors under §44. Derivation history alone fails |
| F9.c | **Assumptions and outstanding obligations.** `H-HeadLink` | Under the discipline from initialization, every active derivative held by a current frame covers only leaves of places in that frame or an ancestor of `top(c)`. Handle roots, leaf-to-effective-anchor links and induction along routes under `AnchorOrderHeld` separately. Derive or refute the restricted exercise consequence separately |
| F9.d | **Open obligations and questions.** F9.5 | Apply available results to each pool configuration. Separate exercise, validity and order |

**Open obligations and questions.** Never assume F9.c at admission. Derive the auxiliary facts for suspended frames upon return. Cover O1/O2/O4/O5/O6/O7/O8, changes of holder or owner, endings, arenas, `deriveSync`, `unlock`, `resetLock`, reparenting and justification for each inert case. Use the existing `spawn_ancestry`, `spawnVal_initial_parent`, `exitFrameC_ancestry`, `terminate_ancestry` and `opStepC_stk` only at their premises. A counterexample to a stronger claim need not refute its exercise corollary. Ancestry confers no right. C10 lies outside this internal domain.

## Scoped parallel-for

**Applicable decisions.** Temporary semantic contexts on persistent physical workers. **Open dependencies.** Actual disjointness, callable contract, scheduler, publication, draining and physical reuse.

## B7.34. Three configurations

| **Requirements and open points.** Configuration | **Requirements and open points.** Assessment |
|---|---|
| Pre-existing semantic contexts, foreign non-ancestor local frame | Age alone cannot decide legality. Test the forbidden direct transfer and B7.32’s indirect kernel route excluded by R1-M. General impossibility in the restricted domain depends on F9.c |
| Contexts created from the buffer frame or a relevant descendant | Candidate when every transmission is real and anchors remain valid. A queue creates no right. Repeated batches in a live context need their own iteration identity, live restitution and ordering |
| Persistent physical workers, temporary semantic contexts created from the scope | Reference scheme. Thread identity supplies no right to the next execution. Prove each resumption and stack reuse under C50–51 |

## B7.35. Scope protocol

**Requirements and open points.** Apply the following sequence including partial launches.

1. Acquire data and callable rights. Reserve administration and restitution supports even for partial success. Exclude persistent storage of a local right in a pool receiver anchored too high.

2. Apply O2 to actually disjoint modifiable regions. Maintain `DDSound` for declared disjointness. Separate boundaries, remainders, empty regions and zero-size physical leaves.

3. Yield eligible `d_i` directly or keep `d_i` and yield its reborrow `r_i`. In the latter case the scope loses incompatible use on the affected leaves. Apply C4/C5, R1 and R2. An independent by-value argument need not prevent this loan. A promised O3 on a directly yielded parameter remains subject to R1-A.2.

4. Record each success before the next possible interruption. Publish the actual work and execute under the corresponding semantic context. Maintain identity, non-escape and callable-right evidence.

5. On success, worker error, caller cancellation or failure after k launches, distinguish exactly the launched tasks. Never join an uncreated identity. Withdraw abandoned preparations, close unyielded payloads and account for every relevant launch. A created task with a consuming duty retains it.

6. Establish lawful end of every use and C7 of temporary contexts, followed by C8 or another justified protocol covering the required edges. Reconcile statuses, payloads, result dependencies and errors under the site contract. There is no universal worker-error priority. The protocol may wait indefinitely.

7. Justify remaining O3 steps, recomposition of rights, order on contents and effective closure before reuse. Cover queue, publication, completion, stack and reused-byte events. No thread per task is required. EX-04 and EX-14 remain open.

**Requirements and open points.** A fixed set of launches at distinct sites can use separate structural roles in the initial local fragment. When instances of the same role coexist across a loop backedge, B3.2 requires distinct structural slots or a declared family or summary contract. A run-time number of iterations alone does not imply coexistence without a static bound. For a family of coexisting instances without distinct slots, specify restitution of retained `d_i` explicitly in the scope protocol. B3.5.6 supplies no implicit order by iteration count or run-time identity. This specification does not establish a general family contract or the expressibility of a safe parallel-for whose number of coexisting tasks is not statically bounded. EX-04 tracks the typed interface for Spec 4 and EX-14 tracks the protocol for Specs 4 and 10. S3 retains the requirements above for each launch, partial batch and exit.

## B7.36–37. Application cases

**NNE.** Partition output ranges disjointly. Prove sharing and stability for inputs. Analyze in-place aliasing with another input range separately. Isolate private scratch and order reduction or publication after every relevant producer. Include uneven partitions and failure midway through a batch.

**ECS.** Partition columns or chunk ranges using actual leaves. Distinct indices may still share bitset words, counters, sparse sets or metadata. Give those resources separate ownership or a synchronization protocol. Delay structural mutations that could invalidate routes until ordered scope completion. Neither command queues nor identifier generations supply authority or validity.

## Other task interfaces

**Applicable decisions.** The scope remains the reference. The minimal handle is a conditional instance of the completion duty. **Open dependencies.** EX-22, the B4 interface, type contracts and encapsulation.

## B7.38. Three forms

The scoped form is the reference. An independent task can outlive the call under independently justified resources, validity, order and end responsibilities. An ordinary identifier grants no access. For a loan beyond scoped closure, examine a duty-bearing handle. This choice imposes no universal structured concurrency, new linear type or completion capability. EX-22 remains undecided at the public-interface boundary.

## B7.39. Conditional minimal handle

Derive `d0` on the data, store it by O8 in the appropriate handle place, derive `d1` from `d0` and yield `d1`. Carry the bearer’s duty and anchor in the signature. Dispose of actual construction effects on interruption before publication. Ensure an effective bearer on each branch after publication. The minimal `join(end self)` observes the correct target by C8, releases `d0` by O3 and lawfully ends its receiver. The return contract applies to returning edges.

| Clause | Reference condition |
|---|---|
| H1 | Before termination each delegator observes completion of each context to which it delegated a derivative of this loan, transitively. Track actual lineage through reanchoring. Release alone carries no order. An independent descendant is outside this duty |
| H2 | At termination neither task nor delegates leave a loan authority or dependency on its chain in surviving storage, including the creator’s. Check O8, O5, results, errors, holders and reanchoring. The handle’s own retention of `d0` is exactly the one removed under §62.4 |
| H3 | Apply P4 in every context. Exclude identity-only attachment. Check permitted actual dependencies and their ends |
| H4 | Encapsulate `d0` after construction. Exclude user access, extraction, diverted attachment and premature end. Track the handle’s real position and permitted transfers. Justify exclusive holder access from the terminator frame |
| H5 | Apply B3.7.3, `TerminationFact`, `EndAdmissible` and T1 of B5.6.4. Every return leaves no duty on the consumed receiver. A residual error must actually carry the resource if permitted. Non-returning waiting discharges nothing |

**Requirements and open points.** The minimal interface admits a loan-independent value or index. It excludes a view or payload requiring `d0` after return. Preserve independent results bearing their own rights and the ordinary B4 return domain. Passing responsibility for `d0` to a result, or delegate obligations to the caller, remains outside this model.

**Evidence.** In the witnesses the root route remains blocked after termination while the handle can make `d0` exercisable through its place. Encapsulation and duty are essential until the terminator. C8 leaves holder availability unchanged. Residual observation of that holder or a nested frame without transmitted access can allow C8 and prevent O3. A surviving O8 result or reanchored O5 dependency can suffice even with no other live context.

**Assumptions and outstanding obligations.** Prove the release lemma at the release instruction of the lawful terminator with the correct receiver, preserved identity and holding facts. Derive §62 conditions individually without assuming the grouped preconditions. For the separate order lemma, under event correspondence, induct on actual observed delegations with `po` to `complete`, `sw` to each `join` and `po` toward return and permitted reuse. A delegate that writes, releases and continues unobserved separates these lemmas.

## B7.40. Contracts and exit effects

Track task and bearer through the B3 alternatives, nested scopes, errors, handle movement, replacements and cleanup activation. Apply B4 to calls, B6 to capture and check actual surviving effects on the caller. A kernel exit passively releasing the handle cannot satisfy H5 by itself. C8 repeatability permits no second consumption of a receiver.

---

<a id="spec3-B8"></a>

# VIII. Composition and Whole-Program Requirements

**Inherited conditions and requirements.** Apply the decisions in B1–B7 together on one occurrence history. **Assumptions and outstanding obligations.** The following are the obligations of the whole specification. A proof about a smaller model or an individual example does not discharge them. Use the same contracts, identities, projection and program throughout a composition argument.

## B8.1. Whole-program discipline and feedback between chapters

For each permitted resolution of the program and its declared interfaces, use the following dependency order. A failure at a later stage supplies no new choice at an earlier one.

1. Form the shape and roles of each operation, its input and result contracts, explicit effects and declared outcome edges. Resolve target scopes within the invocation. Include pending states, private phases and interruption edges. Record the source, occupant and activation of each role separately.

2. Build the base graph with actual reservations, implicit parameters, replacements, captured resources, resource-bearing temporaries and exit templates. A deferred body adds demands exactly on selected paths. A prepared capture already contributes its established contents and duties. Compute phase-local structural projections from declared transports. No projection decides a legality check by presuming that it passed.

3. Designate an `AuthorityWitness` for every required independent exercise, including both sides of O4, partial overlaps, the result of O5 and the route into each holder. Record non-exercising effects and dependencies too. Establish correspondence by inspecting the resolved operation and its actual effect, independently of the annotation list. An empty list cannot certify absence of exercise. Apply the C22.6 route condition where required.

4. Calculate the joint least demand and support information, the edge substitutions, earliest eligible boundaries and unique ordered cohorts of B3. Include the actual logical ends in the plan. Distinguish the fixed point of the backward tables, stability of the base role flow and closure of the forward analysis. A successful iteration of one table proves none of the other conditions.

5. Check every reachable request of that plan and every participating body. For every applicable exit derive the promised relation from its actual prefix and suffix. Use the public interface for a recursive or indirect call and separately justify every implementation that may be selected. A body cannot fill in a missing public effect at a call site.

6. Establish the compatibility of all rely and guarantee conditions under an independently initialized invariant. Show preservation by each participant and coverage of the relevant interference, including changes to registries, availability, pending control, content and obligations. Revalidate at each resumption. A step cannot be removed because it breaks the intended invariant. Verify the protocol and concrete correspondence burdens of B8.3–5 separately.

| Feedback in framing §5.2 | Decisive information and direction of use |
|---|---|
| B2 to B1 and B3 | The actual activation, acquired units, binding and edge define the continuation. A successful landing cannot justify its own closing steps. |
| B3 to B2 | Apply B3 to each reset, support and end, including backedges and partial initialization. B2-R03 asks for legal execution. H20 requires the resulting closure facts and the actual continuation. |
| B4 to B1–3 | Resolve the public effect, order, destination and substitutions before computing demands. Verify installation and preservation after designation. Temporary lifetime cannot be justified by the assumed success of a transfer. |
| B5 to B1–4 | Establish the prepared outer alternative and resulting reason. Withdraw the actual abandoned occurrences. Selection and cursor progression have distinct effects. Do not select a reason retrospectively from a successful cleanup. |
| B6 to B2–5 | Use the actual environment as an aggregate with rights, storage and duties. Its move changes holders. Its invocation uses B4. Termination and filter effects are checked again under B3/B5. |
| B7 to B1–6 | A precomputed projection, suspended caller, observed completion or unchanged effective mode does not imply stability. Account for all phase boundaries, intervening actions and anchor substitutions. |
| B8 to all | An imported obligation retains its original domain. A later receipt, renaming or conditional proof cannot extend that domain. A contradiction in an accepted rule requires renewed design and validation. |

**Requirements and modeling assumptions.** On the first actual landing establish all six conclusions independently. `StorageEnded` concerns each due unit and no uncreated one. `NoInvalidSurvivor` covers every surviving place, authority, dependency and transitively affected owner. `TerminationObligationsSatisfied` accounts for duties by actual discharge or authorized transfer. `DeferredActionsResolved` records the selected sequence, filters and nested completion. `BindingsClosed` removes precisely the ended bindings. `ContinuationReady` establishes the required values, roles, rights and obligations at the actual target. Until landing prove the prefix properties, including the suspended cursor. Neither a proof about one deallocation nor syntactic departure implies this conjunction. Establish event order separately.

## B8.2. Discriminating compositions

These examples identify the first check at the specified level. When a later condition is under test establish all preceding ones. Diagnostic scripts that bypass plan formation are labeled as such. Appendix C gives the permanent contrasts.

### B8.2.1. Replacement, capture and interruption

**Requirements and evidence.** For `{ a: move x, b: &y, c: move z }` take independent sources, admissible fields and no additional demand on either direct-move replacement. The three observations in order are `ox,oy,oz`. Before commitment, abandonment of all three withdraws `oz,oy,ox` after the required preparation and restoration. For success, end `ox,oz` in that order, then acquire `mx,mz` in that order. After the O4 into a the first eligible cohort contains O3 of `mx`. The source x remains `Moved`. Reading it still fails. A compatible reinitialization can become legal. O8 into b stores `oy` and must not be followed by a withdrawal of that stored authority. After the O4 into c place the single O3 of `mz`. A coincident support end follows its dependent under B3.5.6. No independent second end is emitted by the literal.

**Evidence and outstanding obligations.** The explored `litReleases` covers reservations and the constructed literal omits the post-movement end of the temporary. In the reported contrast the root cannot then write or reserve while the replacement can write. Releasing it restores those possibilities. This is a reconstruction obligation. Do not copy the missing end into the language or apply the correction to an O8-held right, an O6 yield, `r` or the retained post-C5 witness.

In `f(move x, closure(move y), try g())` a nested construction may already have consumed y when the third operand escapes. A deferred read of y as initialized then fails, even though a direct reservation of x has not consumed x. Contrast a real transfer of the duty to surviving named storage and a legal withdrawal after preparing the outcome. If preparation itself needs incompatible access to x, that earlier check fails. For a loop-bound payload used by a deferred action on `continue`, retain its evaluation region through the last required action and complete the eligible ends before the next iteration. Repeating the name creates no authority over the former storage.

### B8.2.2. The destination and its owner

**Inherited conditions and requirements.** In `x = f(x)` use an independent caller result destination when x is being replaced. Revalidate the original target after f and check the end of its old contents before installing the new ones. A returned dependency on the contents that would be destroyed makes that replacement invalid. The same issue arises with an error payload derived from the receiver or a consumed callable. Check actual anchor order and held order at the first relevant O4. If they pass, O7 still requires a surviving origin. An action during closure can destroy a support even earlier. The positive case carries the dependency on a lawful surviving anchor, with the corresponding outcome contract and no intervening invalidation.

**Evidence.** Three external B8 observations on the H7c kernel, reported by the independent reviewer, delimit the effect of B4.6. X owns H. In the first setup the caller derives `r` directly on H and tries to yield an additional right on X.

| Statement | Exact scope |
|---|---|
| `entry_refused_with_an_access_on_the_owner` | Four prepared entries fail, for Observe and Modify at one and two ownership levels. With a full route to the direct origin, the entry fails O6.3 in these configurations. |
| `result_right_alone_delivers` | With `r` alone the script writes H, exits and reads H. A separate extension refuses a move of X. The script leaves no anchor on H. |
| `dependency_attached_on_the_destination` | O5 can use `r` as the implicit provider on the result side. The two scripts end with `D(3)=[3]` after reanchoring or `D(3)=[1]` on the other anchor. Both read back. These kernel results establish neither an actual value dependency nor admission under B4. |

`ownerP` already initialized H. The operation `.write 4 [3]` is O10. Even the script without O5 is no S3 delivery witness. For a positive delivery test use a separate fully initialized P, a compatible disjoint D without initialized leaves, and `r` only as final O4 destination provider. Exit legally and read back. Add an otherwise justified O5 on D before delivery using `r` for its result and a distinct anchor. Its first violation of this discipline is the implicit exercise. O5 itself does not require the destination to be initialized. This O4 pair remains unexecuted here.

**Evidence and outstanding obligations.** **Interposed origin.** In a separate, uncertified one-context evaluation reported at B8 step 3 the caller retains `u` on H and derives `r` from it. It yields `m` on X and `r`. Preparation takes eight accepted steps. Entry succeeds for either mode of `m`. With the required modification access on X the callee can move X into its own local storage. H’s frame changes. Both anchor orders and R1-M pass. O7 then refuses with or without the diagnostic write through `r`. Moving X back before exit permits exit in the reported comparison. Without the move, writing, returning and rereading succeed. Entry under Observe alone supplies no Modify for the move. This evaluation distinguishes the direct origin from the owner route. It is neither a certified theorem nor an accepted source execution. Local preservation of the destination must still be established.

**Open obligations and questions.** After an actual final O4 no further local action precedes O7. A remote step may still occur. Require a verified exclusion or a surviving effect compatible with exit. A silent summary cannot establish this. The corresponding concurrent, error-result and consuming-closure instances have no additional certification here.

### B8.2.3. A late anchor

**Requirements and evidence.** Apply P4 separately to each attachment. In the two-withdrawal kernel contrast an attachment to 5 blocks the first withdrawal. An attachment to 4 allows the withdrawal of 5 and blocks the next one. Without them both withdrawals succeed. If the only basis for the foreign attachment is a guessed private identity, P4 rejects that request earlier. Do not extrapolate to every attachment in the same configuration. In B, root 4 and witness 7 need separate analysis. In C the accessible stored provider 5 can be used as an anchor in the tested case without blocking withdrawal of 8.

| Application case | Discriminant under the combined discipline |
|---|---|
| E | A chain through whole holders can remain structurally available while a descendant prevents effective access. The isolated plan succeeds. Exercise alone would miss this possible anchor. |
| F | The third party reads, writes and records `depend 3 4` before giving up access. Final anchor order already fails in the admission projection despite R1-M. Merely deleting a required O5 is no lawful twin. |
| G | Releasing 9 removes the additional observation. The third party retains 7 covering all of place 2, which holds 5 covering all of place 1, which holds root 4. Suspension of 5 by 6 does not remove this provenance route. At G6 the structural reach test holds, the tested effective capability is absent and the kernel attachment precondition holds. A late attachment at item 6 after commitment defeats final anchor order. |
| H | A read through 9 can be legal without direct exercise of 4. O5 to 9 followed by O7 can produce `D(3)=[4]` just as direct attachment to 4 does. Equal final anchors do not prove equal provenance. Cover all possible justified first-surviving substitutions. |

**Requirements and open points.** G is the accessible-anchor case when the interface admits that other route. The third party is not shown ill-formed by release of 9. If 9 was its **last admissible route**, an outstanding required attachment must have been made before losing it. A provider hiding a forbidden effect fails its own contract check. A launcher lacking the required guarantee cannot justify commitment. A recorded early dependency can expose the conflict at admission. A positive launch contrast needs genuinely independent content or a legally eliminated conflict. The actual dependency remains an interface premise. The `Reached` approximation alone checks neither whole-holder coverage nor live guards. In this example the two holders have singleton footprints and the registries are empty.

### B8.2.4. Outstanding activity

| **Inherited conditions and requirements.** Composition | First defect | Positive contrast and remaining condition |
|---|---|---|
| Cancellation after k successes | Skipping a required consuming invocation leaves its duty. | Enter when required, observe at a lawful point and discharge or transfer under T1. Account for exactly k launches and remaining preparations, including k=0 and publication immediately before signaling. |
| Mutex transfer with a remote grant | Access to the holder may already block O4 before R1-M can be tested. | Return that access while retaining the grant to isolate R1-M. Then compare actual restitution and order. The full reachable contrast remains due. |
| Handle inside a consumed closure | A delegate can write and release without the required order, even when rights suffice for an end. | Observe the actual delegation chain and exercise through the holder in the terminating frame. Conversely keep an observation of that holder after completion to isolate the O3 failure. |
| Physical worker and device | A CPU join, cancellation request or function return supplies no general `ExternalDone`. | Cover all relevant producers, visibility and completion evidence. Then justify O16, the actual ends and reuse. No single semantic device context is assumed. |
| Remote dependency | Height can fail at O5.3 even with a real dependency. | Use the frame of the result, an available anchor and a compatible lifetime. Verify stability across the following steps independently. |

## B8.3. Refinement and trace granularity

**Requirements and modeling assumptions.** For each actual producer identify the context, activation, occurrence, attempt or phase and internal position. Keep the actual prefix of a partially realized phase. The progression rules and declared operations determine producers independently of whether a successful graph match can be found. A relation with witnesses is sufficient. No runtime event log is prescribed.

| Relation | Required account |
|---|---|
| Program to plan | Establish formation, unique designation up to justified correspondence, admissible substitution and conservative prefix and outcome summaries. Neither a legal kernel script nor a successful elaboration proves safe acceptance. |
| Protocol to public authority history | Relate the initial state, preceding effects, private transitions, intervening actions, outcomes and continuation. A successful value launch projects to one C5. Maintain a relation for an incomplete prefix without forcing an invented successful or restored state. |
| Producing history to graph and bytes | Cover real accesses, their permissions, representations, phases, validity intervals and order. Conversely justify the provenance of the events and markers used in the proof. A phase may produce zero, one or several events. Relate the actual computed and written values independently. |

**Requirement.** A legal wait or failed attempt can include reads, queue accesses or metadata effects without public progress. Attribute these to real attempts in the requesting context’s live interval. A recoverable pre-commit failure has no published child. Preserve its earlier actions, withdrawals and compensations. A global trap after a construction write and before publication retains the write and the actual validity events. It invents no child start or ordinary cleanup. On the success counterpart establish construction-before-publication and the order to every required remote access. The production record gives no local cancellation point inside the indivisible public action.

**Requirement.** For O4 and the transfer phases of C5, relate each value conveyed to its source content and the corresponding destination effect. Account for each actual read and write at its producing phase, including accesses absent from a public step classification. On an Atomic unit account for each read component by `rf` and each modification in `mo`, even under exclusive ordinary access. For Synchronized contents justify the value by an eligible source under B1.4.6–8. Account for any observation determining `V′`. A transfer alone requires neither a physical copy nor a separate observation in the private control. Preserve the correspondence for logical effects without a classified write, including O8.

**Inherited obligations.** Under OB-C09 this specification owes refinement of the by-value creation protocol of B7.3–8 to C5, including success, pre-commit refusals, cancellation, cleanup, interrupted prefixes and abnormal termination. B7.14–15 specifies conditions for interruptible waiting without supplying a general interruptible wait. Any additional passing convention or interruptible wait requires its own declared protocol and justification from the specification or realization introducing it. These assignments leave the S2 obligation in force. OB-C14 concerns S2 preservation of the four-phase reference transition. OB-C24 requires trace soundness for admitted programs under the actual type and safe-library contracts. Keep all three obligations separate. OB-C19 and OB-C20 require the corresponding marker and physical coverage arguments. Establish `ValidityCorr`, `CtlAtomic` and the B1 correspondence conditions Q1–Q4 separately from the framing questions with the same labels.

**Evidence and outstanding obligations.** In `ungated_transfer` at step 6 the read 10 precedes loss 12 and construction write 11 precedes publication 13, with child write 15. The explored `stepAcc` is empty for that C5. Its projection retains a single representative per step apart from separately handled markers. `corrQ1_fails_on_ungated` rules out `CorrQ1` for all access data **at that fixed projection**. `corrQ4_gen` does not repair it. A more general impossibility result would have to exclude reassignment to other steps. Require genuine provenance for each such assignment. In R7-04, a purported read 5 after `complete` 4 passes weak checks. Contrast an actual attempt during the requester’s lifetime. `Corresponds` and `StepOrders` alone establish no full value correspondence.

**Evidence.** B7-T97 remains open in the exploratory evidence. In the external relay the writer creates another context which completes and is joined by the worker. C8 does not require parenthood. The results `ordered_physical`, `no_race_here`, `relay_not_Q1` and `relay_not_admitted` coexist. The C5 at step 9 still fails R1-M. The relay is a contrast for ordering only.

## B8.4. F12 — Safety of accepted programs

**Assumptions and outstanding obligations.** **Target.** For every fixed admissible Θ and program P, every resolution and plan admitted under the reference rules, and every implementation meeting the stated contracts, establish the following implications. The contracts must be proved or independently supplied and checked at their actual boundaries. They may not restate the safety of this program or the success of its requests.

~~~text
SafeAccepted(Γ,P) ∧ EstablishedContracts(Θ,Γ,P)
  ⇒ (∀ d ∈ D(P), LocalObligations(d) ∧ ¬PendingReject(d))
   ∧ (∀ (t,G,ρ) ∈ Exec_type(P), SafeConcurrentTrace(public(t),G,ρ))
~~~

Here `LocalObligations` abbreviates the prefix-specific formation, preservation and next-demand claims below. `public(t)` denotes the inherited history with the producing correspondence retained for event obligations. Apply C51 to the events of that history. A successful transition can have several events (C26). Preserve each relevant access, its unit where applicable, its order and its producer. A projection to one representative per step requires a separate adequacy argument on its stated domain. The formula abbreviates a proof target and does not add a predicate to acceptance. Prove coverage of actual executions separately. Include every activation, typed observation, permitted branch, wait, schedule, interruption, nonreturning behavior and relevant prefix. Establish reachability or non-vacuity of each claimed distinguishing case.

**Requirements and modeling assumptions.** **Independence of rights.** No access right, termination fact, target validity or authority transfer may be inferred solely from an observed value. A tag can select a branch carrying independently justified resources. A grant or actual transfer can establish rights through its checked effect. `done` can end polling without establishing C7 or all obligations of C8. The local proof must work for all admitted typed observations without invoking future content coherence. Any contract that requires that coherence to justify these rights reopens the dependency argument.

1. **InitOK, ElabOK, ContentPres and LocalPres.** Construct the initial interpretation. At each represented prefix in `D(P)` relate roles and analysis facts to the actual state, including absence and activation freshness. Establish the legality of the actual next demand independently of successful traces. Cover each successor, non-enablement and terminal prefix. Derive `WF3`, `Inv3`, `AnchorOrderHeld`, `NoOrphan`, I5 under its premises, `ConcurrentWF` and applicable library invariants. Preserve content domains and holder representation. Establish the raw local well-formedness needed for coverage or an independent prefix argument. Exclude `PendingReject`.

2. **SourceOK, ValueCover and H3-Cover.** Establish typed observations for each `Exec_val`, the raw-to-typed transition image and then program simulation from `Exec_type` to `D(P)`. Transport controls, results, continuations, actual demands, pending states and interruptions. Distinguish any narrower `D_safe`. Cover initial values, effects, raw decoding, Atomic `rf` and eligible maximal Synchronized `VSource`. A causal induction uses C34 and finite causal past. Prove any additional noncausal dependency separately or by a justified joint induction. Do not assume C51 or uniqueness of maximal sources. A93–96 do not provide this full simulation.

3. **GraphCover.** Establish both required structural directions in B8.3 independently of value provenance. Include attempts, controllers, constructions, graph-only effects and partially realized steps. Prove the position of each relevant loss, including loss within a step. An event with no producer is a correspondence defect. Do not create a successful public step for it.

4. **EventSafe for all of `Exec_type`.** Derive C51.1 by encapsulation and C22.6. For C51.2 establish (a) the graph conditions with the independent realization burden, (b) legal atomics, (c) the Confined capacity bound and handoff, (d) ordering of Synchronized non-atomic conflicts by the applicable handoff or a verified protocol, (e) every additional O11 requirement and (f) the required handoff, lifetime, lifecycle and lock-order conditions. Preserve `HandoffOrdered`, `SyncOrdered` and `LifetimeOrdered` as distinct obligations. Exclusion follows from the machine. Order follows from justified graph edges linked to actual producers. No restriction to `Exec_val`, `R` or premise of `VCoherent`.

5. **VCoherent after C51.** Prove the relation of ordinary content to the actual fixing history under the exact correspondence and continuity premises, including `VEffectCorr`, `EffectHandoff`, `ValidityOnce`, `OrdAt` and coverage of fixing steps. Discharge `NoUncoveredAt`, `ObservedEffectsCovered` and the protocol obligations checked under `PC` (Appendix A, P36). Include O8, `issue` and constructions. Do not equate every logical effect with a physical write. Prove `ValidityOnce.ends` from the machine and freshness. A fragmentary restriction on `birth` cannot replace the construction, publication and use proof.

6. **Realize and first danger.** For every defined concrete behavior construct its representation in `Exec_val`. For each candidate prefix up to a first danger, including within encapsulated unsafe code, preserve the raw image or establish its impossibility independently. In particular prove that abstracting an observed result retains the relevant events. Do not suppress a racy prefix or an incoherent realization for want of a matching admissible graph. Use C52 for DRF only with its full C51, graph and physical correspondence premises. Establish the separate spatial, temporal, initialization, type and race guarantees at their actual operations.

**Open obligations and questions.** **Common non-vacuity test, B1-R09.** Use two distinct compatible places with an actual nonempty V content. Construct the initialized source and empty destination, justify the transfer representation, transmit under C5, read that very content in the receiving context, terminate and observe. Include independent interference before and after the move and read, testing both orders when permitted. Do not exchange a child's read with its own creation. Exhibit an actual step on a distinct leaf or registry. Derive its effects on V and sources instead of presupposing the expected read. In the negative case a rely allowing V alone to be cleared obstructs the read. A147 refutes the attempted composition on that setup. A110 is conditional, A132–136 do not supply acceptance, and the central A143/A145 graph is a different result. No collection of separately inhabited implications establishes the conjunction on one witness.

## B8.5. F13 — Conservativity

**Assumptions and obligations.** For every corresponding single-context state establish the two C24 directions for inherited O1–O16 and projected contracts at kernel level, including preconditions, outcomes, effects, exercise, ancestry, invariants and domain correspondence. Account for histories that previously had other contexts. A pure control step projects without a kernel request. A compound action needs its own simulation. Keep O17–19 under their actual library invariants. Distinguish additional safe-interface restrictions from inherited kernel equivalence.

For `writeShared` under the additional concurrent contract prove `ok_concurrent ⇒ ok_S1` with corresponding effects under valid projection to K. An otherwise eligible SharedMutable leaf with no selected discipline in a nonempty region separates the domains. Contrast compatible discipline, shape, order and remaining premises. Equality needs matching acceptance hypotheses over the claimed domain. C35/C53 do not retroactively strengthen O11.3. Keep OB-C21 and the S3 projection separate from OB-C12 and physical realization. No RC11 or target equivalence follows.

## B8.6. F14 — Compatibility boundary

**Inherited obligations.** A1 leaves Q14 and EX-15 with Spec 6 in coordination with Spec 4, then Specs 10 and 13. CF-T28–30 require preservation of rights during inactivity, actual pin discharge and justified transfer, publication and revalidation on any future resumption. They establish no construction or universal compatibility theorem. This edition introduces no coroutine, migration rule, public continuation value, `suspended` result or ERNScript guarantee. Waiting, cooperative cancellation and OB-C09 remain fully within S3.

## B8.7. Responsibility and design limits

| **Requirements and open points.** Receiver | Required contract | S3 retains |
|---|---|---|
| S3 reference and audit | Actual denotation of every accepted operation and independent comparison of text, model, statements, proofs and tests | Formation, elaboration, prefix legality, placement, closure, delivery, admission, cancellation, F12–14 and every missing S3 bridge |
| Spec 4 with Specs 5 and 6 | Type, copy, intrinsic validity, access representation, duties, generics, effect and retention summaries | Checking every use and transfer, holder routes, placements and outcomes, including partial ones |
| Specs 5, 9 and 13 | Body availability, implementation dependencies, visibility, module boundaries and distribution | No undeclared ordinary-call guarantee or ambient access from inspection |
| Spec 7 with Specs 4 and 5 | Operator resolution, numeric families and conversions | Actual operand order, rights, effects and call rules even for abstract operators |
| Specs 8 and 11 | Layout, storage, encodings, provenance and ABI | Logical initialization, ordering, transfers, source and destination correspondence |
| Specs 9 and 11 | Module order, host input, external contexts, completion and quiescence | Legal base preparation, transmission, exit, pending commitments and lifetime constraints |
| Spec 10 and safe libraries with Spec 4 | Administrative states, controller protocols, terminators, tasks, optional handle interface | Verified consumption of those contracts, including the S3 part of OB-C24 and the entire S3 C5 protocol |
| Realizations with Specs 8, 10, 11 and 13 | Bytes, stacks, pools, outstanding accesses, atomics, physical effects and optimization | Required observations, phase boundaries, refinement relation and abstract ordering |

**Open obligations and questions.** Keep arena administration distinct from an ordinary borrow dependency. A handle used for tensor dispatch supplies neither access nor `MetaRight`. Assignment or return spelling for named noncopyable values, capture notation, `in`, injection-attribute syntax and placement, unreachable-filter diagnostics and possible fallback or `catch` forms remain open at the relevant S3/4/6 and Spec 12 boundaries. The reference rules require resolved effects and support explicit matching. Adoption of EX-22 remains subject to a decision by the language owner. It is not a universal linear-type rule. No hidden runtime recycling, automatic destructor, unconditional fairness, progress, leak freedom, deadlock freedom or stack bound is inferred. Any GAI argument remains conditional on equal authorized observations and the other nondeterminism being fixed.

**Evidence.** The reference reconstruction in `formal/` concerns this text. Its local result concerns accepted programs of the modeled machine under the stated premises. The concurrent result uses `EventSafe` on `Fragment` under established contracts. The inherited single-representative projection additionally uses `Single`. Coverage of the C51 obligations and of initial sources must be checked independently of these names.

**Evidence and outstanding obligations.** The event proof restricts fresh identities and operations of created contexts, including nested creation, pinning, storage of authorities, lock registration and pointer-field reads. It also restricts storage of authorities and lock registration after creation, the locations and transport of Atomic and Synchronized leaves, and the Synchronized protocols covered by its exclusion contract. Numeric exposure of fresh identities in the model limits its renaming argument. These proof restrictions do not reject programs. Acceptance with calls or creation is derived. The computed judgment does not decide those cases. `Realize`, physical correspondence including prefixes before danger and the application of C52 under its full premises remain separate obligations.

---

<a id="spec3-D"></a>

# IX. Conformance Obligations

The following requirements and assignments apply as specified in the rules. Where a table omits evidence or a status column, the validated source retains the full record under the same identifiers. Each instruction to establish, prove or reconstruct a property binds the indicated receiver. Statements describing the scope of existing evidence remain informative. No proof status determines a program verdict.

A short label such as A1, B1 or C1 is local to its table. Cite it with the section and, where needed, the table, as in B5.11/A1. Preserve hyphens in identifiers.

## B1-R01–10. Execution and correspondence

| Duty | Receiver | Required demonstration |
|---|---|---|
| B1-R01 | B2 | Scopes, continuations, edges, frames, temporaries and defer. Entry, exit and validity contracts for B3. No implicit cleanup or new trap policy. |
| B1-R02 | B3 | Transfer acceptance and HXfer at request or justified richer representation. StoredInv and content across pertinent edges. Distinguish consumption, invalidation and validity end. Discharge ordinary NoUncoveredAt. |
| B1-R03 | B3 | ValidityOnce.ends state lemma from formation, freshness and preconditions. Eligibility after Init, Moved, Uninit and transfer. No normative birth restriction. Local identity and dependency invariants for IdsBound. |
| B1-R04 | B4, B6 | Modular calls, captures, destinations, transfer, yield, reborrow, effects and dependencies. §45/O4 before O7. Type and effect interface to Spec 4 and OB-C07. |
| B1-R05 | B5 | Outcomes, deferred actions, realization failures and legal cleanup under B1-D01. Cover attempts and effects. |
| B1-R06 | B7 | Rely and guarantee for V and registers including issue. Separate availability, validity and exact value. O11 under Observe and Confined exclusivity. Stability, compat and ends relative to independent invariants. Derive guarantees by family. |
| B1-R07 | B7 | Spawn including by value, terminate, join, C5, publication, ordered handoff and return, cancellation and EndedCoherent. StoredInv under spawnVal. Construction–publication–use in place of birth. Exercise accepted movement and V reads under all relevant schedules. |
| B1-R08 | B7 | Derive EffectHandoff and SyncOrdered from checked contracts, connect `PC` to generated protocol obligations, include O8, issue and unclassified logical effects and construction. Handle own marker without circularity. Synchronized fixing history and eligibility after return to Init. No non-Atomic rf. Concurrent and creation NoUncoveredAt and ObservedEffectsCovered. |
| B1-R09 | B8 | Compose LocalPres, H3-Cover, GraphCover, EventSafe, VCoherent with accepted V movement. Generic NoUncoveredAt, prefixes, checks, inhabitation, IdsBound and EndedCoherent. Transport A111 to typed instance and discharge P26 refinement and alpha duties where used. No completeness, universal progress or Realize inference. |
| B1-R10 | B8 and realization in Specs 4, 8, 10, 11, 13 by contract | Access, content, identity, storage history, graph-only and multi-events, intra-step phases, initial values, observations and physical order under C27–29, C50, OB-C19/20/22/27. Separate ValidityCorr, EffectHandoff, coverage, CtlAtomic and Q1–Q4. Realize including prefixes before danger. No invented event or removal of dangerous paths. |

## B2-R01–09. Scope and closure

| Local ID | Destination | Obligation / criterion |
|---|---|---|
| B2-R01 | B3 consumes; B4/B5/B6/B8 complete the omitted domains | Elaborated region/target/exit rules, activation and frame coherence, storage creation and terminal close witnesses, including partial entry and fresh iterations. Addresses the design interface for B1-R01; A168–A178/A193 cover only the structured fragment and §11.4 limits. |
| B2-R02 | B3, B4, B8 and realization | Use exact `ProviderOK`/`Hyg` and static O14 conditions; A165(b) requires isolated slots, A180 proves a static place-count capacity fragment, É-3 leaves `H-dealloc` on allocated identities. Establish installation, shape/part adequacy, physical capacity and truthful allocation/deallocation; no hidden parameter or dynamic stack discipline inferred from `K`. |
| B2-R03 | B3 | Path legality of the termination/release plan under the semantic discipline to be chosen in B3 (§9.2), including O3/O12/O13/O7, reset for reuse, earlier placement, actual uses and actions, partial paths, binding identity and `EndAdmissible`; integrate B1-R02/R03 without narrowing execution domains. A162/A163 refute local sufficiency; no blanket per-local O12 or acyclicity assumption. Acceptance criterion open. |
| B2-R04 | B4 | Invocation/result preparation and final transfer; argument evaluation and access timing consistent with P23, protection under §45/O6/O7; implicit parameters, constants, declared result dependencies (`in`), as applicable. Preserve B1-R04. |
| B2-R05 | B5 | Issue classification, `try`/error composition, `errdefer` and a failure during cleanup that does not change the closure reason (B5.6.2), partial captures/results, abnormal exits and pre-entry realization exhaustion, OB-C09. Respect B1-D01 and B1-R05. |
| B2-R06 | B6 | General callable/capture contracts, binding and resource escape, modular transfer of obligations, OB-C07; deferred action body interface does not settle closure types. |
| B2-R07 | B7 | Verify `depend` guarantee and rely with the result-frame test of É-1; reformulate A189 under justified invariant/exercise conditions, address `Avail`/`Touches` limits and all remaining operations and inventory corrections (§B2.8.4). Actual `hb`, concurrent provider effects, cancellation and C6/C7 completion. Preserve B1-R06–R08, C22 and C51. |
| B2-R08 | Spec 4 (and Specs 5/9/10 as needed) | Instantiate `EndAdmissible`, type-level implicit-end permission, propagation/partial values/zero-size/generic constraints/terminator verification/encapsulation; actual value-ending effects including transitive deaths under O7, not the carrier example as a type rule; pattern binding/copy/move contracts; container recycling and safe library interfaces. |
| B2-R09 | B8 and realization Specs 8/10/11/13 | Composition with B1-R09/R10, C27–C29/C50/C51, EX-17/19; missing `ScopeClosed`/A179 postconditions and independent event/acceptance composition, physical provider/stack realization, identity/validity/event correspondence and `ObsBeh` refinement, including failures and address observations. |

B1-R01–R10 retain the owners and requirements of the B1-R01–10 table above. B2 does not replace them with this ledger. EX-01–EX-24 and CF-T01–CF-T61 remain intact. B1's proposed EX-25/26 remain candidates, not adopted by this document. The automatic-storage realization and provider obligations specialize EX-17/19 and B1-R10; termination and pattern/type contracts specialize EX-20 and related library/type obligations. If the unique permanent registry needs a new entry or extension, prepare it at the authorized integration step under A4/A6/A10; no competing registry or new permanent identifier is created here. Spec 3 retains its own soundness obligations even when a contract is supplied by another spec.

## B3.12.1. Reference reconstruction obligations and receivers

**Open obligations and questions.** “B3 reference” denotes the reference reconstruction. Completion of exploratory work discharges none of these obligations. No further exploratory pass is implied. All inherited premises and interfaces remain in force exactly as stated.

| Obligation | Reference work and receiver |
|---|---|
| L1 / P26 / B1-R01 / B2-R01 | B3 reference: fresh activation and live-role injectivity, explicit absence, actual ownership after O4, declared per-edge substitutions and route resolution, alpha-commutation and `ControlFrameCoherence`. B4/B5/B6 extend interfaces; B8 composes. |
| L2–L3 / F3 | B3 reference: prove `Flow0`, content-occurrence definitions, transfer/reuse and members' real joint effects; cover inserted demands, occurrence-indexed suspension, conditional routes, unique ends on arbitrary paths, maximal rank and protocol precedence. B8/realization: refinement. |
| L4 / F2 | B3 reference: complete finite may/must relational domain, bound/fixity and actual CFG path coverage (no default non-edge), independent outcomes and refinements, complete frozen queries including shapes, owners, initial frame, surviving descendants/anchors, pins, and resulting O4/O8 conditions. No undocumented exclusions. |
| L5 / F1 | B3 reference: simulation and preservation with independently established premises; partial role bindings and dynamic owner/holder movement, actual effects of every operation, legal outcomes. B7: stability and concurrent invariants. |
| B2-R03/H20 | B3 reference: actual B2 suffix, LIFO selected actions, partial preparation, real created units and transfers, distinct O13/O7; `ScopeClosed` only as landing postcondition. B5/B7/B8 complete issues and composition. |
| B2-H16 | B3 reference: actual common-root dependencies, O12 part vs O13 jointly (A152/T21), legal part-local O5 contrast; do not erase common anchors. |
| B2-H17 / A150/A160 | B3 reference: reuse and post-O12 exercise, precise repeated-operation legality, dependency/pin contrast and LogicalFreshness; A160(a) under WF3/I3/PinsExisting and absence of static pin at every new index, A160(b) under WF3/I1/root grounding, A160(c) negative. B7: stability. |
| B2-R08 / EX-22 | B3 reference: inhabited `EndAdmissible`, all actual ends including partial/zero-size, uninitialized carriers, replacements, legal transmission/discharge and rejection of abandonment. Spec 4: type/representation contracts; B4/B7/Spec 4: possible completion-handle protocol. |
| B2-R02 | B3 reference: isolated slots, `ProviderOK`, `Hyg`, budget, restitution; B4/B8/realization: installation, physical capacity and deallocation. A180 not a byte bound. |
| L6 / B1-R02 | B3 reference: exact `StoredInv` components (`VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`); `HXfer` on corresponding leaves (Observed equivalence and type equality) or proved enriched projection; real nonempty V transfer and positive twin, residual representation, `NoUncoveredAt` at state/request and preservation for relevant O3/4/8/9/10/12/13/7. Exact A120–124 and A145–147 premises still to be surveyed; Spec 4, B7 (O11), B8 complete. |
| L7 / B1-R03 | B3 reference: `ValidityOnce.ends` after actual `EndsValidityV` forbids later `Touches` (fix/read/invalidate included), actual transitive death, freshness, non-reactivation, `IdsBound` origin/dependency bounds and eligibility history; no fabricated `endValidity` for Moved or main-place O12, no universal birth rule or A117 extension. B7/B8: C7, `EndedCoherent`, global traces. |
| B1-R04/R05 / B2-R04/R05/R06 | B4: invocation, arguments/results, reborrow and route updates; B5: issue/cleanup, preparation failure; B6: captures, escape and duty transfer; B7: cancellation/interference. |
| L8 / B1-R06–08 / B2-R07/H19 | B3 reference: explicit independent rely or conservative weakening. B7: O5 remote, É-1, C5/C43, actual handoff/validity, fixing, completion, pinning and guarantees. No general A189 consequence or C51 filter. |
| F3 / B1-R09/R10 / B2-R09 | B8/realization: exact correspondence of access, validity, observable behavior, C27–29/C45–51, physical reuse and erasure; no O3 synchronization by itself. |
| L9 / P31/P35–37 | B3 reference: real `LocalPres` and exclusion of `PendingReject` over independent D(P), no filtering by legality or termination. B8: interface simulation, coverage/GraphCover, EventSafe on Exec_type then VCoherent with exact premises. Realize, OB-C24, C51 global and DRF remain distinct. E380 is refuted; no restricted replacement has been proved. |

## B4.9. Invocation obligations

| ID | Requirement, evidence boundary and receiver |
| --- | --- |
| B4-O01 | B4 and B3 reference · P23/P26, L1, DS-B3-1. Extend fixed-mode reassociation to full plans, fresh occurrences and renaming. |
| B4-O02 | B4 · §45, O6, B1-R04. Establish generated fresh reborrows, parameter roles and exclusive yield on the plan. A471 concerns accepted entry. |
| B4-O03 | B4 · O6.1–4, L4. Complete entry protection, private-schema verdict equivalence and the installation corollary. |
| B4-O04 | B4, B1 and Spec 4 · O4.1–9, B2-R04, L5. Derive successive transfers including aggregates, holders, ownership, pins, anchors and contents. |
| B4-O05 | B4 and B3 reference · P08, L2–L3, F3, B2-R03. Establish persistence, supports, preparation order and actual acquisition conditions. |
| B4-O06 | B4 · CF-T47, F4. Both Q7 configurations with verdicts at the specified steps only. |
| B4-O07 | B4 · §§43–45, B2-H17, A150/A160. Extend leaf protection to early parameter ends, surviving chains and subsequent use. |
| B4-O08 | B4/B8 and realization · B2-R02/H14, A165/A180. Install and initialize the provider, establish hygiene, actual capacity and deallocation. |
| B4-O09 | B4 · B2-R02/H19, L8. Track persistent installation, current exercise, budget and restoration through nested invocations. |
| B4-O10 | B4/B2/B5 · B2-H08/H20, F5. Connect complete witnesses to isolation, actual closures, delivery and O7 with the first surviving origin. B7 covers interference. |
| B4-O11 | B4, B3 reference and Spec 4 · B2-R08, `EndAdmissible`, EX-22. Prove real transmission or discharge, including partial, zero-size and `Uninit` cases. |
| B4-O12 | B4 · §64, B2-H16, A152/T21. Prove outcome bounds, alternative sources, common and local anchors and surviving effects. |
| B4-O13 | B4/B6 and Spec 4 · OB-C07, B2-R06. General recursion, indirect compatibility, eligibility and transmitted global requirements. |
| B4-O14 | B4 and B3 reference · L1–L5, B3.2.3 and B3.5. Prove outcome substitution, current routes, moved providers and suspended supports. |
| B4-O15 | B4/B5 · B1-R05, B2-R03/R05/H20. Real selected edges, entry boundary, created units, LIFO closure and retained prefix effects. |
| B4-O16 | B4, B3 reference, Spec 4 and B8 · L6, B1-R02. Nonempty V, all representation components, `HXfer` and per-request `NoUncoveredAt`. |
| B4-O17 | B3 reference and B7/B8 · L7, B1-R03, P26. Actual death, `ValidityOnce.ends`, `Touches`, `IdsBound`, eligibility history and non-reactivation. |
| B4-O18 | B7 · L8, B1-R06–08, B2-R07/H19. Prefix stability through and after O7, remote O5, C5/C6, publication and completion. |
| B4-O19 | B4/B8 · L9, P31/P35–37, F1–F5. Complete frame property, unfiltered composition, `LocalPres`, exclusion of `PendingReject` and outcome representation. |
| B4-O20 | B8 and realization · F3, B1-R09/R10, B2-R09. Physical correspondence, events, erasure and reuse. |

## B4.10. Corpus and missing contrasts

**Evidence and outstanding obligations.** Distinguish elaboration, plan discipline, kernel behavior and interface satisfaction. An instance establishes only the indicated contrast. Each negative requires a positive twin at the relevant level. The following tables preserve the framing IDs and local tests. “Open” describes the requested exercise even where related kernel facts exist.

### B4.10.1. Framing corpus

| Case | Evidence and remaining contrast | Receiver |
|---|---|---|
| CF-T07 | A474 excludes incompatible ancestor access. A543 restores access after a local derivative ends. Preserve independent leaf use. | B4 |
| CF-T08 | Partial. A430 releases `q′`. Add early parameter release with and without an abandoned dependency. | B4 |
| CF-T09 | Partial. A437/A443/A451 show reanchoring cases. Track the full changing lineage, footprint and own mode. | B4 |
| CF-T10 | A541 tests fresh recursion through depth six. A542 shows loss of a directly yielded identity. Unbounded proof open. | B4 |
| CF-T11 | A435 accepts a result tied to a surviving caller resource. Pair with the dying-local case. | B4 |
| CF-T12 | A435 rejects the local dependency at transfer. Preserve the positive caller-anchor case. | B4 |
| CF-T13 | Open. Transfer the owner while its pinned storage remains stationary. | B4 prologue |
| CF-T14 | Open. Reject movement of a pinned in-place leaf under the otherwise corresponding conditions. | B4 prologue |
| CF-T15 | A521–522 compare preserved and consumed sources. Actual selected interruption and closure remain partial. | B4/B5 |
| CF-T40 | Open. Reject an unannounced surviving child authority. Require lawful end and ordering for advertised reuse. | B4/B7 |
| CF-T43 | Open. Distinct-place replacement versus conflict or destruction of a required anchor. | B4/B5 |
| CF-T44 | Open. Hidden global via indirect target versus declared requirement with legal yield. | B4/B6 |
| CF-T45 | Open. Handle operator missing the administration right versus authorized execution. | B1/B4, Specs 7/10 |
| CF-T47 | A444–450 distinguish the original entry failure, the comparison without `t` and corrected leaf behavior. | B4 |
| CF-T49 | Open. Abandoned completion duty versus justified completion and `LifetimeOrdered`. EX-22 remains a candidate. | B3/B4/B7 |
| CF-T52 | Partial. External O5 pair in B4.7.2, distinct from O8. Missing declared bounds and omission test. | B4 |
| CF-T55 | A471 and A542 address exclusive yield and identity loss. A431 tests a different simultaneous-yield conflict. | B4 |
| CF-T56 | A438 exercises legal onward yield of a previously received derivative at kernel level. Ordinary reborrow is fresh. | B4 |
| CF-T57 | A443/A451 read the first surviving place-held origin. A437 includes the blocked release. | B4 |
| CF-T58 | Open. Base-frame right through two calls versus visibility alone. | B4 |
| CF-T59 | A441/A432 contrast `Init` and admissible destination states. Add the incompatible-shape twin. | B4 |

### B4.10.2. Local tests

| Case | Contrast and disposition |
|---|---|
| B4-T01 | A431 contrasts joint yield of an authority and its `Modify` derivative with the derivative alone. B4.5. |
| B4-T02 | A445–446 show sensitivity to the yielded set. Separate single-parameter algorithm verdicts remain incomplete. B4.5. |
| B4-T03 | A439/A514 compare premature exclusive acquisition with reservation and nested reading. B4.4. |
| B4-T04 | Open. Invalidated indexed designation versus a stable one, without reevaluation. B4.4. |
| B4-T05 | A519–520 compare reserved reading and copying. Actual copied contents remain with B1/B4. |
| B4-T06 | Open. Double consumption versus disjoint or separately eligible sources. B4.4–5. |
| B4-T07 | Open. Partially initialized source versus an eligible field. B4 prologue. |
| B4-T08 | Open. O4 resulting-state obligations and their violating twins. B4 prologue. |
| B4-T09 | Open. Real provider installation and O14 versus missing initialization. B4 prologue. |
| B4-T10 | Partial. A541 is bounded. Establish fresh identities across arbitrary recursion. B4.8. |
| B4-T11 | Open. Duty transported or discharged versus abandonment. B4, B3 reference, Spec 4. |
| B4-T12 | A545 rejects individual O3 by discipline and fails later at O4. A527 uses structural exit. B4.6. |
| B4-T13 | Open. Deferred read after consumption into `P` versus a still-live source. B4.6/B5. |
| B4-T14 | Open. Replacement destroying a required anchor versus safe replacement. B4.6/B5. |
| B4-T15 | Open. Real alternative in a declared bound versus invented O5 anchors. B4.7. |
| B4-T16 | Open. Two disjoint live issues across calls versus blocked reset. B4.7.3. |
| B4-T17 | Open. Compatible target versus hidden effect, including nonreturn and a consumed result. B4/B6. |
| B4-T18 | Open. Nonempty V with `HXfer` and inherited negative. B1-R02/B4. |
| B4-T19 | Open. Installed noncurrent caller provider versus actual exercise after return. B4 prologue. |
| B4-T20 | Open. Possible dependency versus guaranteed fact at a join. B4 interfaces and B3 reference. |
| B4-T21 | Open. Zero-size duty transported versus abandoned. B4, B3 reference, Spec 4. |
| B4-T22 | Open. Resource failure before phase 2 versus successful entry. Include empty replacements. B4/B5. |
| B4-T23 | Partial. A460 gives suffix shape. A real failed closure preventing delivery remains with B4/B5. |
| B4-T24 | Open. Surviving child blocking premature restitution versus ordered reuse. B7. |
| B4-T25 | A501 refutes E485 by structural extinction on O7. Keep the interval target separate. B4.4.4. |
| B4-T26 | A523 truncates after a nested result derivation. Contrast actual entry and nondelivering exit. B4/B5. |
| B4-T27 | A532 uses `r` on a declared route. The kernel accepts the rendered operations and the discipline refuses. B4.6. |
| B4-T28 | A512/A513 contrast existential exercise with blocked designated chains. Positive route and final rights remain partial. B4.7. |
| B4-T29 | A531 exposes access after transfer. A527 supplies the disciplined twin. B4.6. |

## B4.11. Scope of the invocation tasks

| Task | Evidence and limits |
| --- | --- |
| A1 | A424–428, A454–455. Longest accepted prefix, next verdict and runner limits. |
| A2 | A429–443. Fifteen supplied instances with localized verdicts. |
| A3 | A444–450. Q7 configurations, complete candidate state and actual results. |
| A4 | A451–453. State projections on the reported return instances. |
| B1 | Scalar elaboration. Complete roles, supports, implicit requirements, aggregates and request coverage in B4 and B3 reference. |
| B2 | A456–459. Reassociation preserves preparation order and counters at fixed modes and subplans. |
| B3a | E485/A501. Exit of the holding frame defeats the unrestricted one-step target even if explicit O3 is excluded. |
| B3b | A468–470. Prove coverage persistence, including nested calls, empty footprints and the O11/O13 contrasts. |
| B4 | A440. A surviving observer can prevent the later acquisition after release. |
| B5 | A471 and entry instances. Yielded properties and origin protection conditional on accepted O6. |
| B6 | A473 compares old identities. Entry verdict equivalence and installation under private extensions remain open. |
| B7 | A521–523 and external evidence. B4/B5 must connect actual selected interruptions, prefixes and B1 trap semantics. |
| B8 | A514–522. Nine encoded site verdicts. Concrete copied content belongs to B1. |
| C1 | Derive the full incoming O4 contract. Reject the inadequate report §15.1 implication. |
| C2 | Two scalar installations. B4/B1/Spec 4 retain aggregates, holders, pins, anchors, partial sources and `HXfer`. |
| C3 | A474 per leaf and A543 local release. Add early parameter end and dependency abandonment cases. |
| C4 | B4/B2-R02. Installation, hygiene, O14, capacity, current exercise and return restoration. |
| D1 | A460–463 on plan shape. Connect B2/B5 closures and prove nondelivery restrictions. |
| D2 | A496 and tests. External converse settles Boolean exactness. Full detection of implicit effects remains outstanding. |
| D3 | A472, A474–495. Establish initial invariant, witness adequacy, all projections and B7 stability. |
| D4 | A432, A443, A451, A544. Check due delivery and real closure failures before transfer with B5. |
| D5 | B4 and B3.3.2. Distinct-place replacement and anchor preservation. |
| D6 | B4, B3 reference and Spec 4. Actual duty transmission and discharge, partial, zero-size and uninitialized cases. |
| E1 | B4 and B3 reference. Implement and justify finite unique resolution, transport, substitutions and supports. |
| E2 | A533. Supply a positive designated route and prove effective modes through the final request. |
| E3 | A435/A443/A451/A453. Add movement after return, ended sources, restoration, divergent outcomes and stored parameters. |
| E4 | O8 in delivery, separate O5 instance outside it. Prove bounds, effective anchor order and absence of fictitious anchors. |
| E5 | B4 and S1 arena contract. Two calls with disjoint live issues, then reset contrast. |
| F1 | Contract vocabulary. Exhibit satisfaction and verify independently defined prefixes, stops and outcomes. |
| F2 | A534–540. Extend frame reasoning to roots and indirect effects with B8. |
| F3 | B4/B8. Noncircular modular composition, prefix safety and outcome representation. |
| F4 | A541–542. Supply induction and cross-activation freshness at arbitrary depth. |
| F5 | B4/B6 and Spec 4. Indirect substitution, hidden effects, nonreturn and consumed result. |
| F6 | B4 and Specs 7/10. Transmit global and administrative rights through two calls. |
| F7 | Delivery traceability has omissions in references, receivers and twins. B4.9–12 record the corrections separately. |

### B4.11.3. Interpretation of evidence

**Evidence.** A514–516 accept 15, 17 and 17 steps respectively. A517–519 reject after three accepted steps at the nested exclusive acquisition. A520 accepts 17 steps with the copy read first. A521 and A522 accept two and ten steps respectively, leaving the source `Init` and `Moved` respectively. Both cut at `k = 0` without executing the failing subcall. A523 cuts at `k = 1` and leaves authority 5 active. The external step 6 example actually enters and exits without delivery, extinguishing that authority. Neither cut establishes a recoverable language edge after deriving `r`.

**Evidence.** In D1, A460 and A463 give the adjacent local delivery pair. A461 gives a body followed by supplied closures and exit. Its signature does not exclude O4 to `D` inside those lists. This is a reading of the statement, without an executed counterexample. Nondelivery requires the separate discipline and its adequacy. A432 shows why the protocol must track a due result independently of a runner exit verdict.

**Evidence.** In D2, A496 and the external `resultDiscB_complete` establish equivalence for the encoded predicate. `not_resultDisc_of_false` makes A528–532 and A545 six genuine predicate refusals. A528, A529, A531 and A532 have accepted kernel runs. A530 and A545 later fail at the final transfer. The counterexample in B4.6.2 separates exact Boolean decision from complete detection of real uses.

**Evidence.** A533 takes `RouteEx` on a nonempty chain to `ExercisableAt` for its head. A512 exports existential exercise of 2. A513 excludes the specific chains `[2]` and `[2, 0]`. The positive `RouteEx [2, 1]` and final footprint check are separate obligations. An existential provider cannot repair a blocked designation.

**Evidence and outstanding obligations.** A537 and A540 concern a covered leaf under a frame-held derived `Modify`, `NoLent`, a noncurrent frame and the respective step or `FrameRun` premises, including the applicable invariants and index bound. A private caller local protected only by its root lies outside that guarantee. A534 excludes direct exercise across the relevant frame boundary. Indirect dependencies, ownership, pinning and administration still need proof. E525–527 publish no satisfied contract instance. A permissive stop relation cannot exclude `PendingReject`. DS-B4-1 remains adopted and **modularity remains unproved**.

**Evidence and outstanding obligations.** The general `KernelOp` statements range over sixteen operations. O17–O19 are outside that quantification. The supplied tests do not establish O11, O13 or arena preservation under the full reservation or isolation protocol. The plan fragment is scalar. Exhausted elaboration fuel and a formation error may both produce `none`. Neither observation alone identifies a language rejection.

## B4.12. B3.12.1 obligations carried forward

**Inherited obligations.** All fifteen rows remain in force with their original premises and receivers. The summaries below identify their application to B4. The full inherited text prevails. “B3 reference” denotes the reference reconstruction. Completion of exploratory work discharges none of these obligations.

| Inherited row | Required work and receiver |
|---|---|
| L1 / P26 / B1-R01 / B2-R01 | B3 reference proves fresh activations, injective live roles, explicit absence, actual ownership after O4, edge substitutions, current routes, alpha-commutation and `ControlFrameCoherence`. B4–B6 extend the interface. B8 composes. |
| L2–L3 / F3 | B3 reference proves `Flow0`, contents and occurrence identity, transfer, reuse, joint effects, inserted demands, occurrence-indexed suspension, conditional routes, unique ends on arbitrary paths, maximal rank and protocol precedence. B8 and realization refine. |
| L4 / F2 | B3 reference proves the finite may/must relational domain, termination, bounds, fixity and coverage of real CFG paths, with no default non-edge. Include independent outcomes, refinements and all frozen queries on shapes, owners, initial frame, survivors, anchors, pins and resulting O4/O8 conditions. |
| L5 / F1 | B3 reference proves simulation and preservation with independent premises for partial roles, changing owners and holders, actual effects and legal outcomes. B4.6.2 exposes a missing-witness failure. B7 proves concurrent stability. |
| B2-R03/H20 | B3 reference connects actual B2 suffixes, selected LIFO actions, partial preparation, real units and transfers, distinct O13 and O7, and `ScopeClosed` as a postcondition. B5/B7/B8 complete outcomes and composition. |
| B2-H16 | B3 reference retains common-root anchors, O12 of a part versus joint O13 under A152/T21 and the legal part-local O5 contrast. A452 alone cannot establish this. |
| B2-H17 / A150/A160 | B3 reference proves reuse, post-O12 exercise, repeated legality, dependency and pin contrasts and `LogicalFreshness`. A160(a) needs WF3/I3/PinsExisting and no static pin at each new index. A160(b) needs WF3/I1/root grounding. A160(c) is negative. B7 covers stability. |
| B2-R08 / EX-22 | B3 reference supplies inhabited `EndAdmissible`, partial and zero-size ends, uninitialized carriers, replacements, legal transmission or discharge and rejection of abandonment. Spec 4 owns type and representation contracts. B4/B7/Spec 4 retain the possible completion-handle protocol. |
| B2-R02 | B3 reference retains isolated slots, `ProviderOK`, `Hyg`, budget and restitution. B4/B8 and realization establish installation, physical capacity and deallocation. A180 counts places. |
| L6 / B1-R02 | B3 reference establishes `StoredInv` through `VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`, and `HXfer` on corresponding leaves with Observed equivalence and type equality or a proved enrichment. Require real nonempty V transfer, a positive twin, residual representation and state/request `NoUncoveredAt` with preservation for relevant O3/4/8/9/10/12/13/7. Audit A120–124 and A145–147 premises. Spec 4, B7 for O11 and B8 complete. |
| L7 / B1-R03 | B3 reference proves `ValidityOnce.ends` following actual `EndsValidityV`, excluding later `Touches` including fix/read/invalidate, transitive death, freshness, non-reactivation, origin and dependency `IdsBound` and eligibility history. Neither `Moved` alone nor main-place O12 establishes a validity end. No universal birth rule or extension of A117. B7/B8 handle C7, `EndedCoherent` and global traces. |
| B1-R04/R05 / B2-R04/R05/R06 | B4 retains actual arguments, results, reborrow and route updates. B5 supplies outcomes, cleanup and preparation failure. B6 supplies capture, escape and duty transfer. B7 supplies cancellation and interference. |
| L8 / B1-R06–08 / B2-R07/H19 | B3 reference establishes an independent rely or conservative weakening. B7 handles remote O5, É-1, C5/C43, actual handoff and validity, fixing, completion, pins and guarantees. No general A189 consequence or C51 filter. |
| F3 / B1-R09/R10 / B2-R09 | B8 and realization prove correspondence of access, validity, observable behavior, C27–29/C45–51, physical reuse and erasure. O3 alone supplies no synchronization. |
| L9 / P31/P35–37 | B3 reference proves actual `LocalPres` and excludes `PendingReject` over independent D(P) without legality or termination filters. B8 proves interface simulation, coverage and `GraphCover`, `EventSafe` on `Exec_type`, then `VCoherent` under exact premises. Keep Realize, OB-C24, global C51 and DRF distinct. E380 remains refuted with no proved restricted replacement. |

## B5.11. Cleanup and termination obligations

| Task | Evidence and exact boundary |
| --- | --- |
| A1 | B5.5.4, A551–552. Two distinct existing frame-held entries, both initially releasable. A564–565 show why the holder condition matters. |
| A2 | B5.5.3–4, A553–558. For a duplicate-free list of initially releasable frame-held authorities, the remaining releases stay enabled. Reverse order succeeds and permutations give equal final states. |
| A3 | S1 §62.5 is documented. Preservation of abstraction contracts remains with the relevant abstractions. B7 and B8 retain interference and observable order. |
| B1 | B5.5.2. `desigDisc` checks annotated operands and routes. `witMatchAll` cannot certify complete exercises. B5.11.4 records missed exercises and a spurious designation. Role derivation and actual captures remain open. |
| B2 | B5.5.5, A596–605. Both raw edges and the route, O5, O8, omission, identity collision, nested use and own-yield contrasts under fixed annotations. |
| B3 | B5.5.1–2, A591 and A608. Persistence on accepted prefixes and the separate leaf guarantee under B5.11.3. |
| B4 | B5.5.3, A592–593, A618 and A625. At owner depth, release preconditions and the designated list follow for the identified due reservations. |
| C1 | B5.3, A625–634. A delivered alternative and nested withdrawals are exercised. Semantic branch selection, sub-call generation, protocol coverage and the entire suffix remain open. |
| C2 | B5.2 and B5.3.1, A637. `elabMatch (asMatch s) = (elabTry s).map TryPlan.branches` for every site of the fragment, including resolution failure. Typed input is the intended domain. |
| C3 | B5.4, A646–652. The O6 count and direct contrasts hold. Fresh numbering across nested productions, actual interrupted literals and resource duties remain open. |
| D1 | B5.6.1–2, A659–673. B2 supplies the cursor and path lemmas. Body simulation, completion, captures, waits and interference remain with the reference, B6 and B7. |
| D2 | B5.1.4 and B5.6.3–4, A674–680. T2 checks use contexts. T1 uses supplied duty data. `TermContract`, `EndOK` and `EndAdmissible` still require resource and Spec 4 contracts. |
| D3 | B5.3.3 and B5.6, A681–688. Local end, dependency, pin and cut cases. P preservation, D isolation, actual captures and remote effects remain open. |
| E1 | B5.7, A689–692. Abstract admission, explicit failures, installation phases and tail structure. Physical guard and diagnostic paths remain with realization. |
| E2 | B5.8, A693–697. Observed cancellation and an abstract creation machine. B7 retains OB-C09, C4/C5, publication, races and event order. |
| E3 | B5.9, A698–703. Base frame, local and static pins, attestation and entry status. B7 and Spec 9 retain live children and global termination. The host supplies external quiescence. |
| F1 | **Assumptions and outstanding obligations.** For every raw prefix of independently constructed `D(P)`, derive absence of `PendingReject` for requested closure operations from plan coverage, operand and witness adequacy, effect transport, body simulation on prefixes and outcomes, and independent interference stability. At any reached landing derive `StorageEnded`, `NoInvalidSurvivor`, `TerminationObligationsSatisfied`, `DeferredActionsResolved`, `BindingsClosed` and `ContinuationReady`. Their conjunction supplies `ScopeClosed`. Separately justify O7/C6 or C7 and event order. Do not select only executions already known to close or assume a successful epilogue. No liveness conclusion. This is the closure component of B8.4, with the B6 and B7 interfaces. **Evidence.** A618 and A625 settle the withdrawal subproblem only. They do not prove this conditional composition. |
| F2 | Preserve the fifteen rows of B3.12.1 through B4.12, all twenty B4.9 rows and the B4.10–11 limits with their original premises and receivers (B5.12.3–4). **Modeling assumptions.** The witness index states expected distinctions only. Each negative requires a reachable positive contrast at the discriminating point. Keep raw kernel, formation, protocol, contract and realization verdicts distinct. B5.12 corrects the attribution of the examples and records missing contrasts. |

### B5.11.3. What the withdrawal proof uses

**Evidence.** **Acquisition and persistence.** In `Persist`, `due_acquire` starts from a legal O1 `Observe`, `WF3` and the bound on existing anchors. Freshness excludes the new identifier from old origin chains and dependencies. `due_step` and `due_run` keep the entry active, derived, in mode `Observe` and held by the live creating frame. No authority has it in its origin chain and no place cites it as an anchor. `anchorsExist_reachable` (A609) supplies the bound from reachability, including static initial states. The proof does not infer that bound from `KInv` alone.

**Evidence.** **Exclusions.** `Breaks` tracks derivation or split from the reservation, its release, anchoring on it, yielding it and storing it. The owner's exit is excluded separately. A stored authority can follow an O4 payload, while a reservation held by its frame stays with that frame. O7 reanchoring under S1 §73.4 selects an old anchor or a member of its origin chain. Both routes exclude a due reservation. The O13 case uses the guards on deallocation. O11 preserves `Due`. The additional A608 conclusion about usability, unchanged initialization and exclusion of effective `Modify` requires membership in the footprint and absence of a shared write to that leaf. `due_resvRun` derives the coverage used by A470. O17–O19 are outside the sixteen constructors of `KernelOp`.

**Evidence.** **From a prefix to withdrawals.** In `PlanKernel` and `Withdrawal`, `dueOK` delimits each interval. For accepted steps, `frames_run` relates `Depth` to the actual stack, which consists of the nested frames followed by the starting stack. Depth zero restores the starting top. `ARun` checks the next authority identity at each declared acquisition. A618 requires `DDSound`, `KInv`, `HeldAnchored`, `AnchorsExist`, `desigDisc` on the plan with its remaining suffix, `ARun` on the prefix and a balanced return to depth zero. From these premises it derives `Due` for each remaining key, the top-frame equality and a `ReleaseRun` on the reversed identity list. A625 uses `edgeOrder` to identify that list on the edge. Neither theorem assumes success of the future withdrawals. Neither derives the missing roles from a source program.

**Evidence.** **Instances.** On `e1` the kernel accepts 19 steps before O3 for 9, 8 and 7, then closure, O4 and O7 for 25 steps in total. The review also exercised one and two protocols with `gSub 8` and `gSub 9`. The fresh-identity check succeeds on both prefixes and the full executions take 21 and 23 steps. These examples inhabit the identity premise. The sub-call and role data are supplied independently of the source grammar. The proof covers indirect effects within those accepted prefixes. Coverage of other indirect effects, including remote O5, remains open.

### B5.11.4. Eight external witnesses at H5

**Evidence.** Steps 6 and 7 supply separate files outside the branch. All eight statements replay under Lean 4.35.0 using the H5 modules. The first uses `propext` alone. The other seven use `propext` and `Quot.sound`. They do not enter the branch count of 158 written theorems. A stopped count gives the number of accepted steps before the rejected request.

| `B5W4` · Step 6 | Result and clause |
|---|---|
| `elaborated_edge_fails_the_witness_correspondence` | B5.5.2. `desigDisc` accepts `e1`. Only the first three of 19 plan steps carry witnesses. `witMatchAll` fails on `e1`, its withdrawals alone and `e0`. |
| `discipline_without_roles_admits_the_rejected_edge` | B5.5.2 and B5.5.5. Removing reservation roles from the annotation preserves the raw plan through 4. The check accepts it and the kernel rejects the withdrawal after 11 steps. The fixed roles in A598 exclude it. |
| `literal_plan_misnumbers_a_reservation_after_a_nested_production` | B5.4.2. A nested production creates 5 between direct moves. `elabLit` emits releases 4 and 5 instead of 4 and 6. Rejection follows 8 steps. Moving the nested production after both direct moves succeeds in 13 steps. The two direct moves alone succeed in 11. |

| `B5W5` · Step 7 response | Result and clause |
|---|---|
| `witness_check_ignores_transfers_modes_and_footprints` | B5.5.2. `witMatch` accepts O4 without either witness and a write with an empty-footprint `Observe` witness. `noRead` passes `desigDisc`, `edgeOrder` and `witMatchAll` and succeeds in 10 steps without a discriminant read. |
| `delivery_label_does_not_establish_the_transfer` | B5.3.3. In `labelOnly` the final transfer is replaced by `read 5 [7]`. `edgeOrder`, `desigDisc`, `prepStable [7]` and `destReserved [0,1,2]` hold. The kernel accepts 25 steps. Both leaves of D are `Uninit`, versus `Init` on `e1`. |
| `preparation_ahead_of_the_read_passes_the_order_check` | B5.3.1–2. In `prepFirst`, `write 5 [7]` precedes `read 6 [10]`. Both `edgeOrder` and `desigDisc` accept the permutation. The kernel accepts 25 steps. The ordinary constructor emits the original order. |
| `destination_check_depends_on_the_numbering_of_authorities` | B5.3.3. With fixed D and O5 on place 3, two extra empty-footprint derivations and releases change the anchor number from 1 to 3. Both runs succeed, in 5 and 9 steps. `destReserved` changes from false to true because `touchesD` compares the authority number with place numbers. |
| `deallocation_authority_is_read_as_a_designation` | B5.5.2. `free 3 7` followed by `release 7` succeeds in 9 steps including setup. `stepDesig 7` flags the unrelated token through `KOp.auths` in B4 `PlanFacts`. S1 §70.2 gives the token meaning through `FreeCompat`. The collision is a false positive. |

**Evidence.** The universal statement about failure on every elaborated edge in the step 6 note is withdrawn. The emitted withdrawal steps and a genuine tagged discriminant read lack witnesses. The unrestricted `IEdge` input also admits `noRead`, which has neither. The delivery theorem lists four checks. It makes no claim that `witMatchAll` succeeds on `labelOnly`. The order check counts exactly one `discr` label and requires at least one `prepare` label before the tail. It does not validate the operations behind them.

### B5.11.5. Other limits on interpretation

**Evidence.** **Earlier witnesses.** In the order given in §8.1 of the original report, the ten B5W1 targets correspond to A563, A570, A594, A635, A636, A642, A681, A682, A698 and A699 with the added verdicts in A700. The five B5W2 targets correspond to A551, A564 and A595–597. A563 compares activities in both configurations and explicitly compares initialization on the distinct-leaf configuration. The two B5W3 contrasts from step 4 distinguish a fully initialized common payload from an inactive uninitialized part (A634), and locate the first double-move refusal at the second replacement `Modify` acquisition before any transfer (A650).

- **Evidence.** **Preparation.** In A630, `e1c` passes the designation and order checks but `write 2 [3]` overlaps the reservation after 19 accepted steps. The write through 2 need not designate reservation 7. B4.4 excludes this ordinary modification. With early withdrawal the kernel accepts 26 steps and `edgeOrder` rejects the plan. A625 starts from an already accepted prefix.

- **Evidence.** **Injection.** The branch equality in A637 is between separate elaborations using common primitives. `resolveInj 10 ⟨20, [⟨0, 30, some 10⟩]⟩` selects variant 0 without checking payload type 30. B5.2 still requires a compatible payload after type resolution.

- **Evidence.** **Closure.** A661 projects starts of selected occurrences. A662 uses B2's exit-path result under reachability, an error transfer and a segment cut before any earlier landing. Its intermediate-continuation disjunct admits `itemsOf Rest = rem`. The original implication `rem = [] → Landed` in the original report (§12, revision 11) remains unproved. A663 covers ordinary completion with the corresponding cut. No result here forces the next step or supplies the full hypothesis of B5.6.2.

- **Evidence.** **Units and admission.** An empty logical allocation shape is rejected. Physical byte size is absent from the model. A logical support leaf can represent a physically zero-size carrier without testing its size. `Satisfiable` is always true under `kB`, so its unsatisfied O14 branch requires a different contract such as `kX`. The other legality checks still apply. A691 classifies successful `installs` output by phase. A692 fixes the shape of the tail with the supplied operation.

- **Evidence.** **Branch safety.** An incomplete witness check, an incorrect designation, a supplied tag or an incomplete end contract can invalidate a claimed implication from the executable checks. The eight external examples establish no source-level violation of an adopted decision.

## B5.12. Corpus and inherited interfaces

### B5.12.1. Framing cases assigned to B5

**Evidence and outstanding obligations.** The framing definitions control the case numbers. This table corrects §9.1 of the original report. A contribution can cover one feature of a case while its distinguishing contrast remains open.

| Case | Work retained |
| --- | --- |
| CF-T06 | B6 and end contracts must compare premature `endUse` with an end after the last deferred use. |
| CF-T15 | Connect earlier effects and the interruption on one generated path. B7 retains interference. |
| CF-T16 | B6 retains actual captures. |
| CF-T17 | Connect an actual failure inside an action with remaining actions, resources and O7. |
| CF-T18 | B7 retains the outstanding mutex grant, loss, release and unlock contrast. |
| CF-T37 | Realization retains recursion, the physical guard and diagnostic exhaustion. |
| CF-T38 | B7 retains actual operand effects and no new `fail` within C4/C5. |
| CF-T39 | Connect the error exit, O7 and the external contract. A682/A683 address arena reset. |
| CF-T60 | B7 retains cancellation and publication within the full C5 protocol. |
| CF-T61 | B7 and Spec 9 retain live children and surviving resources. |

**Open obligations and questions.** CF-T13/14 lack the specific pinned transfer pair. CF-T22/34/35/40/46/49 stay with B7. CF-T31/32 have only the A697 abstraction. CF-T33/36 retain the actual request during cleanup and mutex recovery. CF-T43 receives the interrupted replacement instance A652. The inherited B4-T22, B4-T23 and B4-T26 limits on admission, blocked ends and cut prefixes remain.

### B5.12.2. Local cases

| Case | Exercise and remaining limit |
|---|---|
| B5-T01 | A668 selects the outer alternative, including a variable and nested error data. |
| B5-T02 | A669 compares an inner block closing first with active propagation, 25 versus 29 steps. |
| B5-T03 | A638–640 cover direct, absent, ambiguous and undeclared injections on resolved data. |
| B5-T04 | A633 versus A626 retains or abandons reservations on the supplied path. |
| B5-T05 | A632 and A690 cover an empty list and a late preparation failure separately. |
| B5-T06 | A685 isolates O13 obstacles and positive contrasts. A complete delivery after cleanup remains open. |
| B5-T07 | A631/A687 exercise proper cuts without fabricated delivery. |
| B5-T08 | A688 holds for its identifiers. The B5W5 numbering contrast leaves indirect isolation open. |
| B5-T09 | A667/A684 separate partial or skipped registration from preparation duties. |
| B5-T10 | A661/A665/A666 exercise occurrence order, nested actions and waiting. |
| B5-T11 | A685 exercises an uninitialized unit. Physical zero size is outside the model. |
| B5-T12 | A690 exercises unavailable issuance. A682/A683 exercise illegal reset and a surviving dependency. |
| B5-T13 | A652 exercises interruption before replacement. General revalidation remains open. |
| B5-T14 | A664 exercises a trap during cleanup. The global multi-context effect remains with B7. |
| B5-T15 | A689 supplies the abstract guard. Exhaustion of the diagnostic path remains open. |
| B5-T16 | A703 checks the projected entry status. Host adaptation remains separate. |
| B5-T17 | A673 compares a preserved discriminant with corruption accepted by the kernel and detected by the filter. |
| B5-T18 | A696/A670 exercise observation and an intervening context step. The actual racing request remains with B7. |
| B5-T19 | A685 exercises joint and partial ends, pins and an O5 dependency. |
| B5-T20 | A685 rejects a post-end contact and admits an independent read. Nonempty `V`, `ValidityOnce.ends` and `Touches` remain open in general. |

**Evidence.** Cases B5-T21–27, local to the original report, record early withdrawals, alternative layouts, double moves, file cleanup, unattested unpinning, a younger local dependency and composite creation cuts. They create no new permanent framing identifiers.

### B5.12.3. B3.12.1 through B4.12

**Inherited obligations.** The first two columns reproduce the B4.12 carry-over. They describe obligations on the reference reconstruction and its receivers. The last column identifies the limited B5 contribution. An empty contribution leaves the inherited work unchanged.

| Inherited row | Required work and receiver from B4.12 | B5 contribution |
|---|---|---|
| L1 / P26 / B1-R01 / B2-R01 | B3 reference proves fresh activations, injective live roles, explicit absence, actual ownership after O4, edge substitutions, current routes, alpha-commutation and `ControlFrameCoherence`. B4–B6 extend the interface. B8 composes. | `RKey` and checked fresh indices on declared acquisitions. |
| L2–L3 / F3 | B3 reference proves `Flow0`, contents and occurrence identity, transfer, reuse, joint effects, inserted demands, occurrence-indexed suspension, conditional routes, unique ends on arbitrary paths, maximal rank and protocol precedence. B8 and realization refine. | Preparation and order examples, persistence on the declared interval. |
| L4 / F2 | B3 reference proves the finite may/must relational domain, termination, bounds, fixity and coverage of real CFG paths, with no default non-edge. Include independent outcomes, refinements and all frozen queries on shapes, owners, initial frame, survivors, anchors, pins and resulting O4/O8 conditions. | None. |
| L5 / F1 | B3 reference proves simulation and preservation with independent premises for partial roles, changing owners and holders, actual effects and legal outcomes. B4.6.2 exposes a missing-witness failure. B7 proves concurrent stability. | A602 detects one omission. B5W5 limits the coverage claim. |
| B2-R03/H20 | B3 reference connects actual B2 suffixes, selected LIFO actions, partial preparation, real units and transfers, distinct O13 and O7, and `ScopeClosed` as a postcondition. B5/B7/B8 complete outcomes and composition. | A659–667 cover selection and partial registration. A685 exercises unit ends. |
| B2-H16 | B3 reference retains common-root anchors, O12 of a part versus joint O13 under A152/T21 and the legal part-local O5 contrast. A452 alone cannot establish this. | A681 and A685 distinguish dependencies, stored authorities and ends. |
| B2-H17 / A150/A160 | B3 reference proves reuse, post-O12 exercise, repeated legality, dependency and pin contrasts and `LogicalFreshness`. A160(a) needs WF3/I3/PinsExisting and no static pin at each new index. A160(b) needs WF3/I1/root grounding. A160(c) is negative. B7 covers stability. | None. |
| B2-R08 / EX-22 | B3 reference supplies inhabited `EndAdmissible`, partial and zero-size ends, uninitialized carriers, replacements, legal transmission or discharge and rejection of abandonment. Spec 4 owns type and representation contracts. B4/B7/Spec 4 retain the possible completion-handle protocol. | A679 and the dynamic pin proxy. No general `EndAdmissible` instance. |
| B2-R02 | B3 reference retains isolated slots, `ProviderOK`, `Hyg`, budget and restitution. B4/B8 and realization establish installation, physical capacity and deallocation. A180 counts places. | None. |
| L6 / B1-R02 | B3 reference establishes `StoredInv` through `VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`, and `HXfer` on corresponding leaves with Observed equivalence and type equality or a proved enrichment. Require real nonempty V transfer, a positive twin, residual representation and state/request `NoUncoveredAt` with preservation for relevant O3/4/8/9/10/12/13/7. Audit A120–124 and A145–147 premises. Spec 4, B7 for O11 and B8 complete. | None. |
| L7 / B1-R03 | B3 reference proves `ValidityOnce.ends` following actual `EndsValidityV`, excluding later `Touches` including fix/read/invalidate, transitive death, freshness, non-reactivation, origin and dependency `IdsBound` and eligibility history. Neither `Moved` alone nor main-place O12 establishes a validity end. No universal birth rule or extension of A117. B7/B8 handle C7, `EndedCoherent` and global traces. | A685 tests post-end contact. A688 is sensitive to numbering. |
| B1-R04/R05 / B2-R04/R05/R06 | B4 retains actual arguments, results, reborrow and route updates. B5 supplies outcomes, cleanup and preparation failure. B6 supplies capture, escape and duty transfer. B7 supplies cancellation and interference. | A626, A631, A687 and A690 cover an edge, cuts and explicit failures. |
| L8 / B1-R06–08 / B2-R07/H19 | B3 reference establishes an independent rely or conservative weakening. B7 handles remote O5, É-1, C5/C43, actual handoff and validity, fixing, completion, pins and guarantees. No general A189 consequence or C51 filter. | No general interference result. |
| F3 / B1-R09/R10 / B2-R09 | B8 and realization prove correspondence of access, validity, observable behavior, C27–29/C45–51, physical reuse and erasure. O3 alone supplies no synchronization. | No physical refinement result. |
| L9 / P31/P35–37 | B3 reference proves actual `LocalPres` and excludes `PendingReject` over independent D(P) without legality or termination filters. B8 proves interface simulation, coverage and `GraphCover`, `EventSafe` on `Exec_type`, then `VCoherent` under exact premises. Keep Realize, OB-C24, global C51 and DRF distinct. E380 remains refuted with no proved restricted replacement. | A618/A625 cover only identified withdrawals on accepted prefixes. |

### B5.12.4. B4.9 and B4.10–11

**Inherited obligations.** The first three columns retain the B4.9 entries verbatim. The final column identifies evidence at H5. B4-O06 retains its original CF-T47 scope.

| ID | Coverage | Requirement, evidence boundary and receiver from B4.9 | B5 contribution |
|---|---|---|---|
| B4-O01 | partial | B4 and B3 reference · P23/P26, L1, DS-B3-1. Extend fixed-mode reassociation to full plans, fresh occurrences and renaming. | None. |
| B4-O02 | partial | B4 · §45, O6, B1-R04. Establish generated fresh reborrows, parameter roles and exclusive yield on the plan. A471 concerns accepted entry. | A605 exercises own yield and reuse. |
| B4-O03 | partial | B4 · O6.1–4, L4. Complete entry protection, private-schema verdict equivalence and the installation corollary. | A691 classifies successful installation output. |
| B4-O04 | partial | B4, B1 and Spec 4 · O4.1–9, B2-R04, L5. Derive successive transfers including aggregates, holders, ownership, pins, anchors and contents. | A634, A640 and A641 exercise result and payload transfers. |
| B4-O05 | partial | B4 and B3 reference · P08, L2–L3, F3, B2-R03. Establish persistence, supports, preparation order and actual acquisition conditions. | A591 and A608 give the scoped persistence results. |
| B4-O06 | proved | B4 · CF-T47, F4. Both Q7 configurations with verdicts at the specified steps only. | No extension. |
| B4-O07 | partial | B4 · §§43–45, B2-H17, A150/A160. Extend leaf protection to early parameter ends, surviving chains and subsequent use. | None. |
| B4-O08 | open | B4/B8 and realization · B2-R02/H14, A165/A180. Install and initialize the provider, establish hygiene, actual capacity and deallocation. | None. |
| B4-O09 | open | B4 · B2-R02/H19, L8. Track persistent installation, current exercise, budget and restoration through nested invocations. | None. |
| B4-O10 | partial | B4/B2/B5 · B2-H08/H20, F5. Connect complete witnesses to isolation, actual closures, delivery and O7 with the first surviving origin. B7 covers interference. | A626 delivers in the instance. A692 records the shape of the tail. |
| B4-O11 | open | B4, B3 reference and Spec 4 · B2-R08, `EndAdmissible`, EX-22. Prove real transmission or discharge, including partial, zero-size and `Uninit` cases. | A678–679 use a proxy and supplied duties. |
| B4-O12 | partial | B4 · §64, B2-H16, A152/T21. Prove outcome bounds, alternative sources, common and local anchors and surviving effects. | A681 and A685 exercise O5, O8 and blocked ends. |
| B4-O13 | partial | B4/B6 and Spec 4 · OB-C07, B2-R06. General recursion, indirect compatibility, eligibility and transmitted global requirements. | None. |
| B4-O14 | partial | B4 and B3 reference · L1–L5, B3.2.3 and B3.5. Prove outcome substitution, current routes, moved providers and suspended supports. | None. |
| B4-O15 | partial | B4/B5 · B1-R05, B2-R03/R05/H20. Real selected edges, entry boundary, created units, LIFO closure and retained prefix effects. | A626, A661 and A685 exercise interruption, occurrence order and units. |
| B4-O16 | open | B4, B3 reference, Spec 4 and B8 · L6, B1-R02. Nonempty V, all representation components, `HXfer` and per-request `NoUncoveredAt`. | None. |
| B4-O17 | open | B3 reference and B7/B8 · L7, B1-R03, P26. Actual death, `ValidityOnce.ends`, `Touches`, `IdsBound`, eligibility history and non-reactivation. | A685 tests contact after death. |
| B4-O18 | open | B7 · L8, B1-R06–08, B2-R07/H19. Prefix stability through and after O7, remote O5, C5/C6, publication and completion. | None. |
| B4-O19 | partial | B4/B8 · L9, P31/P35–37, F1–F5. Complete frame property, unfiltered composition, `LocalPres`, exclusion of `PendingReject` and outcome representation. | A618 and A625 establish the O3 fragment. |
| B4-O20 | open | B8 and realization · F3, B1-R09/R10, B2-R09. Physical correspondence, events, erasure and reuse. | None. |

**Evidence and outstanding obligations.** The remaining B4.10–11 limitations stand. The selected edge, cut prefixes and B2 trap example contribute to B4 task B7. A661 and A687 contribute to its D1, A626 to D4. D6 stays open. A461 alone cannot exclude another transfer to D during closure. A692 fixes the supplied tail structure only. No quantification over O17–O19 is added to the earlier kernel results.

## B6.17. Inherited obligations

### B6.17.1. B1 and B2

**Inherited obligations.** Retain all B1-R01–R10 and B2-R01–R09 obligations from the introducing tables of Part IX with their original hypotheses, receivers and limits. Historical statuses remain informative. Retain P03–15, P23–26 and P31–38. Keep the requested next step distinct from the behavior, including a cut prefix, waiting or divergence. Preserve `PendingReject`, designation versus content and exercise, `PreExec_0`, `Exec_0`, `D(P)`, `Exec_type` and `Exec_val`. A list of successful transitions alone cannot delimit the domain. Do not remove rejected or diverging paths by assuming success.

**Inherited obligations.** Keep `FrameStorage`, `ScopeStorage` and `EvaluationStorage`, actual creation, fresh activations and occurrences, active suffixes, selected actions, partial entry and disposition of the parts created. `ScopeClosed` must follow from the effective operations. Retain `ProviderOK`, `Hyg`, isolation, capacity and restitution. Keep the original conditions and counterexamples A117, A120–A124 and A145–A147 and the limits of A179, A180 and A193. A767–A769 and A821 do not generally connect the machines.

**Inherited obligations.** **B1 register.** This English rendering preserves traceability. The source wording takes precedence.

| ID | Receiver | Required work |
|---|---|---|
| B1-R01 | B2 | Scopes, continuations, edges, frames, temporaries and defer. Entry, exit and validity-duration contracts for B3 without implicit cleanup or a new trap policy. |
| B1-R02 | B3 | Transfer acceptance, HXfer at the request or an explicitly justified richer representation, StoredInv and content contracts on relevant edges. Distinguish consumption, invalidation and validity end. Discharge NoUncoveredAt for ordinary operations. |
| B1-R03 | B3 | Derive the ValidityOnce.ends state lemma from well-formedness, freshness and preconditions. Track eligibility history through Init, Moved, Uninit and transfer. Keep ValidityOnce.birth outside normative restrictions. Supply local identity and dependency invariants for IdsBound. |
| B1-R04 | B4/B6 | Modular calls, captures, destinations, transfer, yield, reborrow, effects and dependencies. Preserve §45/O4 before O7. Coordinate type and effect contracts with Spec 4 and OB-C07. |
| B1-R05 | B5 | Compose outcomes, deferred actions, realization failures and lawful cleanup. Preserve B1-D01 and cover attempts and effects. |
| B1-R06 | B7 | Guarantee and rely for V and registers including issue. Separate availability, validity and exact value. Cover O11 under Observe and Confined exclusivity. Relativize stability, compat and ends to an independent invariant. Prove guarantees by family. |
| B1-R07 | B7 | Spawn including by value, terminate, join, C5, publication, ordered transmission and restitution, cancellation and EndedCoherent. Preserve StoredInv under spawnVal. Replace birth restrictions by construction–publication–use reasoning. Exercise V movement and reading under relevant schedules. |
| B1-R08 | B7 | Prove EffectHandoff and SyncOrdered by verified contracts and relate `PC` to generated protocol obligations. Include O8, issue, unclassified logical effects and constructions, own markers without circularity, Synchronized fixation history and eligibility after return to Init. Exclude non-Atomic rf. Cover NoUncoveredAt and ObservedEffectsCovered for concurrent operations and creation. |
| B1-R09 | B8 | Compose LocalPres, H3-Cover, GraphCover, EventSafe and then VCoherent with accepted V movement. Discharge generic coverage, prefixes, checks, non-vacuity and IdsBound/EndedCoherent. Transport A111 where required and complete P26 refinement and renaming where used. No completeness, universal progress or Realize follows. |
| B1-R10 | Realization, Specs 4/8/10/11/13 and B8 per contract | Correspondence of accesses, contents, identities, storage histories, graph-only and multiple events, intra-step phase, initial values, observations and physical order under C27–C29, C50 and OB-C19/20/22/27. Distinguish ValidityCorr, EffectHandoff, coverage, CtlAtomic and Q1–Q4. Prove Realize for realizations and prefixes before danger without fictitious events or omitted hazards. |

**Inherited obligations.** **B2 register.** The following rows carry the B2 obligations forward with the fixed closure reason of B5.6.2. Relative references inside them belong to B2.

| Local ID | Destination | Obligation / criterion |
|---|---|---|
| B2-R01 | B3 consumes; B4/B5/B6/B8 complete the omitted domains | Elaborated region/target/exit rules, activation and frame coherence, storage creation and terminal close witnesses, including partial entry and fresh iterations. Addresses the design interface for B1-R01; A168–A178/A193 cover only the structured fragment and §11.4 limits. |
| B2-R02 | B3, B4, B8 and realization | Use exact `ProviderOK`/`Hyg` and static O14 conditions; A165(b) requires isolated slots, A180 proves a static place-count capacity fragment, É-3 leaves `H-dealloc` on allocated identities. Establish installation, shape/part adequacy, physical capacity and truthful allocation/deallocation; no hidden parameter or dynamic stack discipline inferred from `K`. |
| B2-R03 | B3 | Path legality of the termination/release plan under the semantic discipline to be chosen in B3 (§9.2), including O3/O12/O13/O7, reset for reuse, earlier placement, actual uses and actions, partial paths, binding identity and `EndAdmissible`; integrate B1-R02/R03 without narrowing execution domains. A162/A163 refute local sufficiency; no blanket per-local O12 or acyclicity assumption. Acceptance criterion open. |
| B2-R04 | B4 | Invocation/result preparation and final transfer; argument evaluation and access timing consistent with P23, protection under §45/O6/O7; implicit parameters, constants, declared result dependencies (`in`), as applicable. Preserve B1-R04. |
| B2-R05 | B5 | Issue classification, `try`/error composition, `errdefer` and a failure during cleanup that does not change the closure reason (B5.6.2), partial captures/results, abnormal exits and pre-entry realization exhaustion, OB-C09. Respect B1-D01 and B1-R05. |
| B2-R06 | B6 | General callable/capture contracts, binding and resource escape, modular transfer of obligations, OB-C07; deferred action body interface does not settle closure types. |
| B2-R07 | B7 | Verify `depend` guarantee and rely with the result-frame test of É-1; reformulate A189 under justified invariant/exercise conditions, address `Avail`/`Touches` limits and all remaining operations and inventory corrections (§B2.8.4). Actual `hb`, concurrent provider effects, cancellation and C6/C7 completion. Preserve B1-R06–R08, C22 and C51. |
| B2-R08 | Spec 4 (and Specs 5/9/10 as needed) | Instantiate `EndAdmissible`, type-level implicit-end permission, propagation/partial values/zero-size/generic constraints/terminator verification/encapsulation; actual value-ending effects including transitive deaths under O7, not the carrier example as a type rule; pattern binding/copy/move contracts; container recycling and safe library interfaces. |
| B2-R09 | B8 and realization Specs 8/10/11/13 | Composition with B1-R09/R10, C27–C29/C50/C51, EX-17/19; missing `ScopeClosed`/A179 postconditions and independent event/acceptance composition, physical provider/stack realization, identity/validity/event correspondence and `ObsBeh` refinement, including failures and address observations. |

**Source convention for B6.17.2–4.** The inherited columns and extracts reproduce the v1.1 B5 carry-over. Identifiers, local task names and relative references in them refer to their source blocks. The added B6 columns and applications leave every premise and receiver in force.

### B6.17.2. Fifteen rows of B3.12.1 through B4.12 and B5.12.3

**Inherited obligations.** The first two columns reproduce the B4.12 carry-over. They describe obligations on the reference reconstruction and its receivers. The third column identifies the limited B5 contribution. An empty contribution leaves the inherited work unchanged. The last column identifies the limited B6 contribution, as recorded in the exploratory report (§6.3) and qualified in B6.18. No inherited status changes.

| Inherited row | Required work and receiver from B4.12 | B5 contribution | B6 contribution |
|---|---|---|---|
| L1 / P26 / B1-R01 / B2-R01 | B3 reference proves fresh activations, injective live roles, explicit absence, actual ownership after O4, edge substitutions, current routes, alpha-commutation and `ControlFrameCoherence`. B4–B6 extend the interface. B8 composes. | `RKey` and checked fresh indices on declared acquisitions. | A729 and A766 read capture identities from the kernel on tested runs. A755 separates two activations. A715 renames the schema. |
| L2–L3 / F3 | B3 reference proves `Flow0`, contents and occurrence identity, transfer, reuse, joint effects, inserted demands, occurrence-indexed suspension, conditional routes, unique ends on arbitrary paths, maximal rank and protocol precedence. B8 and realization refine. | Preparation and order examples, persistence on the declared interval. | A753 gives the elaborated construction order and A767 an interruption plan. The fragment does not place the temporary end of B6.3.2. |
| L4 / F2 | B3 reference proves the finite may/must relational domain, termination, bounds, fixity and coverage of real CFG paths, with no default non-edge. Include independent outcomes, refinements and all frozen queries on shapes, owners, initial frame, survivors, anchors, pins and resulting O4/O8 conditions. | None. | None. |
| L5 / F1 | B3 reference proves simulation and preservation with independent premises for partial roles, changing owners and holders, actual effects and legal outcomes. B4.6.2 exposes a missing-witness failure. B7 proves concurrent stability. | A602 detects one omission. B5W5 limits the coverage claim. | A809 and A862 apply `whole_run` to the basic class. No simulation. |
| B2-R03/H20 | B3 reference connects actual B2 suffixes, selected LIFO actions, partial preparation, real units and transfers, distinct O13 and O7, and `ScopeClosed` as a postcondition. B5/B7/B8 complete outcomes and composition. | A659–667 cover selection and partial registration. A685 exercises unit ends. | A767–A769 cover the interrupted literal. A821 runs a deferred action on the machine. The two machines are not connected in general. |
| B2-H16 | B3 reference retains common-root anchors, O12 of a part versus joint O13 under A152/T21 and the legal part-local O5 contrast. A452 alone cannot establish this. | A681 and A685 distinguish dependencies, stored authorities and ends. | A803 and A808 exercise O12 and O13 under capture. |
| B2-H17 / A150/A160 | B3 reference proves reuse, post-O12 exercise, repeated legality, dependency and pin contrasts and `LogicalFreshness`. A160(a) needs WF3/I3/PinsExisting and no static pin at each new index. A160(b) needs WF3/I1/root grounding. A160(c) is negative. B7 covers stability. | None. | A805 and A865 exercise pins with captures. |
| B2-R08 / EX-22 | B3 reference supplies inhabited `EndAdmissible`, partial and zero-size ends, uninitialized carriers, replacements, legal transmission or discharge and rejection of abandonment. Spec 4 owns type and representation contracts. B4/B7/Spec 4 retain the possible completion-handle protocol. | A679 and the dynamic pin proxy. No general `EndAdmissible` instance. | A816–A818 and A820 apply T1 to elaborated plans with supplied duty data. No `EndAdmissible` instance. |
| B2-R02 | B3 reference retains isolated slots, `ProviderOK`, `Hyg`, budget and restitution. B4/B8 and realization establish installation, physical capacity and deallocation. A180 counts places. | None. | A782 performs the actual installation of the consuming invocation. |
| L6 / B1-R02 | B3 reference establishes `StoredInv` through `VInvO`, `StoredRepr`, `StoredUnique`, `HolderInit`, and `HXfer` on corresponding leaves with Observed equivalence and type equality or a proved enrichment. Require real nonempty V transfer, a positive twin, residual representation and state/request `NoUncoveredAt` with preservation for relevant O3/4/8/9/10/12/13/7. Audit A120–124 and A145–147 premises. Spec 4, B7 for O11 and B8 complete. | None. | None. |
| L7 / B1-R03 | B3 reference proves `ValidityOnce.ends` following actual `EndsValidityV`, excluding later `Touches` including fix/read/invalidate, transitive death, freshness, non-reactivation, origin and dependency `IdsBound` and eligibility history. Neither `Moved` alone nor main-place O12 establishes a validity end. No universal birth rule or extension of A117. B7/B8 handle C7, `EndedCoherent` and global traces. | A685 tests post-end contact. A688 is sensitive to numbering. | A841 rejects a stale designation. |
| B1-R04/R05 / B2-R04/R05/R06 | B4 retains actual arguments, results, reborrow and route updates. B5 supplies outcomes, cleanup and preparation failure. B6 supplies capture, escape and duty transfer. B7 supplies cancellation and interference. | A626, A631, A687 and A690 cover an edge, cuts and explicit failures. | A801–A808 give argument, result, capture and escape instances. A820 covers the duties of an error charge. The retention check has the limits of B6.9.4. |
| L8 / B1-R06–08 / B2-R07/H19 | B3 reference establishes an independent rely or conservative weakening. B7 handles remote O5, É-1, C5/C43, actual handoff and validity, fixing, completion, pins and guarantees. No general A189 consequence or C51 filter. | No general interference result. | None. The fragment is sequential. A863 projects facts for B7. |
| F3 / B1-R09/R10 / B2-R09 | B8 and realization prove correspondence of access, validity, observable behavior, C27–29/C45–51, physical reuse and erasure. O3 alone supplies no synchronization. | No physical refinement result. | None. |
| L9 / P31/P35–37 | B3 reference proves actual `LocalPres` and excludes `PendingReject` over independent D(P) without legality or termination filters. B8 proves interface simulation, coverage and `GraphCover`, `EventSafe` on `Exec_type`, then `VCoherent` under exact premises. Keep Realize, OB-C24, global C51 and DRF distinct. E380 remains refuted with no proved restricted replacement. | A618/A625 cover only identified withdrawals on accepted prefixes. | A844 gives `f1_no_reject` under `F1Prem`. A858 inhabits the premises on an accepted run. The link to `PendingReject` of B1 is an external premise. |

**Inherited obligations.** Apply these rows to capture identity and holder routes, order and support-closed demands, relational coverage, ownership changes, partial construction, surviving anchors, reuse and pins, end of residual resources, receiver installation, transported contents, non-reactivation, invocation and escape, publication, physical realization and unfiltered composition respectively. B3.5 remains partial, B3.6 a set of requirements and modeling assumptions, B3 F1 and F2 open and F3 partial. Preserve the counterexamples associated with E379 and the refutation of E380 by A423.

### B6.17.3. Twenty B4.9 obligations and B4.10–11 limits through B5.12.4

**Inherited obligations.** The first three columns retain the B4.9 entries verbatim. The fourth column identifies evidence at H5. B4-O06 retains its original CF-T47 scope. The last column identifies the limited B6 contribution, as recorded in the exploratory report (§6.3) and qualified in B6.18. No inherited status changes.

| ID | Coverage | Requirement, evidence boundary and receiver from B4.9 | B5 contribution | B6 contribution |
|---|---|---|---|---|
| B4-O01 | partial | B4 and B3 reference · P23/P26, L1, DS-B3-1. Extend fixed-mode reassociation to full plans, fresh occurrences and renaming. | None. | A715 and A716 cover capture plans and schema renamings. A716 assumes no implicit capture. |
| B4-O02 | partial | B4 · §45, O6, B1-R04. Establish generated fresh reborrows, parameter roles and exclusive yield on the plan. A471 concerns accepted entry. | A605 exercises own yield and reuse. | A780 exercises receiver yielding under observation and replacement under modification. |
| B4-O03 | partial | B4 · O6.1–4, L4. Complete entry protection, private-schema verdict equivalence and the installation corollary. | A691 classifies successful installation output. | A790 stops before O6 on the elaborated plan for parts of an environment. |
| B4-O04 | partial | B4, B1 and Spec 4 · O4.1–9, B2-R04, L5. Derive successive transfers including aggregates, holders, ownership, pins, anchors and contents. | A634, A640 and A641 exercise result and payload transfers. | A782 and A783 transfer the environment in the consuming invocation. |
| B4-O05 | partial | B4 and B3 reference · P08, L2–L3, F3, B2-R03. Establish persistence, supports, preparation order and actual acquisition conditions. | A591 and A608 give the scoped persistence results. | A749 gives conditional persistence of the reservation up to its O8. |
| B4-O06 | proved | B4 · CF-T47, F4. Both Q7 configurations with verdicts at the specified steps only. | No extension. | None. |
| B4-O07 | partial | B4 · §§43–45, B2-H17, A150/A160. Extend leaf protection to early parameter ends, surviving chains and subsequent use. | None. | A781 exercises a chain of holders. |
| B4-O08 | open | B4/B8 and realization · B2-R02/H14, A165/A180. Install and initialize the provider, establish hygiene, actual capacity and deallocation. | None. | None. |
| B4-O09 | open | B4 · B2-R02/H19, L8. Track persistent installation, current exercise, budget and restoration through nested invocations. | None. | A789 covers reentrancy. No restitution result. |
| B4-O10 | partial | B4/B2/B5 · B2-H08/H20, F5. Connect complete witnesses to isolation, actual closures, delivery and O7 with the first surviving origin. B7 covers interference. | A626 delivers in the instance. A692 records the shape of the tail. | A806 and A807 give actual deliveries of views. Witness correspondence is incomplete. |
| B4-O11 | open | B4, B3 reference and Spec 4 · B2-R08, `EndAdmissible`, EX-22. Prove real transmission or discharge, including partial, zero-size and `Uninit` cases. | A678–679 use a proxy and supplied duties. | A816 and A820 apply T1 and duty transport to supplied data. |
| B4-O12 | partial | B4 · §64, B2-H16, A152/T21. Prove outcome bounds, alternative sources, common and local anchors and surviving effects. | A681 and A685 exercise O5, O8 and blocked ends. | A808 exercises O5 and surviving effects. |
| B4-O13 | partial | B4/B6 and Spec 4 · OB-C07, B2-R06. General recursion, indirect compatibility, eligibility and transmitted global requirements. | None. | A835–A839 cover interfaces, supplied eligibility and globals. |
| B4-O14 | partial | B4 and B3 reference · L1–L5, B3.2.3 and B3.5. Prove outcome substitution, current routes, moved providers and suspended supports. | None. | A729 reads identities from the kernel. |
| B4-O15 | partial | B4/B5 · B1-R05, B2-R03/R05/H20. Real selected edges, entry boundary, created units, LIFO closure and retained prefix effects. | A626, A661 and A685 exercise interruption, occurrence order and units. | A767 covers interruption of the literal. |
| B4-O16 | open | B4, B3 reference, Spec 4 and B8 · L6, B1-R02. Nonempty V, all representation components, `HXfer` and per-request `NoUncoveredAt`. | None. | None. |
| B4-O17 | open | B3 reference and B7/B8 · L7, B1-R03, P26. Actual death, `ValidityOnce.ends`, `Touches`, `IdsBound`, eligibility history and non-reactivation. | A685 tests contact after death. | A841 rejects a stale designation. No general non-reactivation. |
| B4-O18 | open | B7 · L8, B1-R06–08, B2-R07/H19. Prefix stability through and after O7, remote O5, C5/C6, publication and completion. | None. | None. |
| B4-O19 | partial | B4/B8 · L9, P31/P35–37, F1–F5. Complete frame property, unfiltered composition, `LocalPres`, exclusion of `PendingReject` and outcome representation. | A618 and A625 establish the O3 fragment. | A844 gives the conditional composition fragment. |
| B4-O20 | open | B8 and realization · F3, B1-R09/R10, B2-R09. Physical correspondence, events, erasure and reuse. | None. | None. |

**Evidence and outstanding obligations.** The remaining B4.10–11 limitations stand. The selected edge, cut prefixes and B2 trap example contribute to B4 task B7. A661 and A687 contribute to its D1, A626 to D4. D6 stays open. A461 alone cannot exclude another transfer to D during closure. A692 fixes the supplied tail structure only. No quantification over O17–O19 is added to the earlier kernel results.

**Inherited obligations.** Carry B4.10–11 in full. E485 remains refuted by A501. A473 gives no general entry equivalence. A461 cannot exclude a hidden O4. `ResultDisc` without complete witness correspondence cannot establish isolation. B4 D6 stays open. Apply these limits to receiver reservations and yielding, installation, nested providers, real delivery, substitution, error cleanup, indirect requirements and effects. No B6 task upgrades a B4 entry.

### B6.17.4. B5.11 and its evidence boundaries

B6 carries forward the limits of the B5.11 task table, the withdrawal proof (B5.11.3) and the external witnesses (B5.11.4). Count the evidence only once.

**Evidence and outstanding obligations.** Keep the covered-leaf and write premises of A608, the `DDSound`, `KInv`, `HeldAnchored`, `AnchorsExist`, `desigDisc`, accepted-prefix, depth and frame-position conditions of A618 and `edgeOrder` for A625. A749 does not extend withdrawal to a general own-store proof. A766 addresses numbering, A760 the destination, and A806–A807 actual delivery examples. The O13 token collision, false roles and delivery labels, missing exercise witnesses and ordering obligations still matter.

### B6.17.5. Effective closure

| Required conclusion | **Evidence and outstanding obligations.** Evidence and remaining receiver |
|---|---|
| `StorageEnded` | A851 for one unit under its stated premises, illustrated by A860. Generalize in the reference reconstruction. |
| `NoInvalidSurvivor` | B3/B6 reference and B7, including remote effects. |
| `TerminationObligationsSatisfied` | B6 and Spec 4, with actual disposition of each resource. |
| `DeferredActionsResolved` | B2/B5/B6 composition, executed and skipped actions. |
| `BindingsClosed` | B2/B6/B7, actual activations and correspondence. |
| `ContinuationReady` | B2/B6/B7, real landing state and remaining obligations. |

**Evidence and outstanding obligations.** A851 requires a matching `free u a` at index `j`, `DeadPres` on later requests and interferences, a `Raw` reaching past `j`, and a start at or before `j` or prior death. Prove O7, progress and events separately. B8 retains the whole-spec audit.

## B6.18. Callable values and correspondence

The task table below retains the original scope, receivers and limits. Earlier witnesses and A8 cases are evidence only.

| Task | Evidence, limit and receiver |
| --- | --- |
| A1 | A704–A717, A752–A757. B6/P26 must justify the scope catalogue and commutation premises. |
| A2 | A747–A751, A758–A762. B6 with B3/B5 must derive source, roles, `dueOK` and correspondence across O8. |
| A3 | A763–A765. Separate generated replacements from raw partial-aggregate sequences and complete T04–06 and the temporary end. |
| A4 | A767–A769. Withdrawal 6 then 5 and nested effects. B6/B5 still need A618/A625 linkage, ordering and disposition. |
| A5 | A721–A738, A766. B6/P26 retain typed indices, exclusion of sentinel use and renaming of verdicts. |
| B1 | A780–A781. Five rows, chains and bare call. B6/B4 retain modes, routes and actual exercise witnesses. |
| B2 | A775, A782–A784. Real entry and transfer. Distinguish dead destination 2, fresh 3 and moved source. Elaborated global case and correspondence remain. |
| B3 | A785–A789 and A776–A777. Both requested implications are refuted at fixed interfaces. No sufficient characterization of callability. |
| B4 | A772, A774, A778, A790. B6/B4 must isolate actual first refusal and §72.3 on projected parts. |
| B5 | A773, A791. Specified global kernel instances, including joint-entry failure and legal routes, with the phase distinction in B6.6.4. |
| C1 | A801–A802. B6 retains missed retention through locals and nested calls. |
| C2 | A793, A803. Direct O13 and iteration-copy traces. B6/B2 retain activations and opaque tokens throughout. |
| C3 | A794, A799, A804, A814. Missing delivered fixed-mode T09 twin. Typed residue remains with Spec 4. |
| C4 | A795, A797, A805–A806. T17 twin missing at fixed mode. Separate local traces from true calls. |
| C5 | A796–A800, A806–A807. B6/B4 retain complete delivery witnesses, `r`, renaming and isolation of `D`. |
| C6 | A808. B6.9.5 joint trajectory and indirect O5 remain open. |
| D1 | A809–A814, A862. B6/B3 and Spec 4 must connect `Whole` and `ContractUse` to actual exits. |
| D2 | A815, A838. Duty-free extraction, failure and repair. B6/B5 retain discriminant order, preparation and O4 witnesses. |
| D3 | A816–A817. B6 and Spec 4 must justify actual transport, discharge and uniqueness. |
| D4 | A818. B6 and Spec 4 retain `EndAdmissible`, non-abandonment, zero size and `Uninit` owners. |
| D5 | A819, A821. B6/B5 must connect machine and steps, T55–58 and actual closure disposition. |
| D6 | A820. B6/B5 must link rights, stored authority and duty to the same transferred charge. |
| E1 | A836. Supplied abstract eligibility, transfer distinct from sharing and pin distinct from eligibility. Type derivation belongs to Spec 4. |
| E2 | A826–A835. Equality on resolved finite ordered `wf` descriptions. Adapters only at their presented interfaces. Inclusion stays with Spec 6. |
| E3 | A837. Read/write contrast on a finite nonreturning prefix with a supplied right. Divergence and effect completeness remain open. |
| E4 | A840–A842. B6 retains valid selection, replacement and identical code. Spec 8 retains identity, generation, administration, `MetaRight` and grants. |
| E5 | A839. Four precise pairs of verdicts with fixed providers and captures. B6/B4 retain general global binding. |
| F1 | A843–A862. B6/B8 must derive adequacy and landing on the independent domain. Interference stays with B7. |
| F2 | Report §§6.3, 8–10. Preserve the registers. Evidence kind, twins and receivers require the qualifications here and B8 audit. |
| F3 | A863–A865. B6 retains restitution and effective permissions, B7 guarantees, B8 refinement and A1/Q14 suspension. |

### B6.18.4. General claims and correspondence limits

**Evidence and outstanding obligations.** The following boundaries apply even to passing examples.

- **Resolution and symbolic execution.** `resolve_congr` assumes extensional agreement of `referenced` at a fixed site. Permuting or repeating body references differs from duplicating the scope catalogue. A716 assumes no implicit captures. A717 concerns the represented body expressions. A726 preserves an already successful lookup. A727 covers out-of-table `auth` and `place`. A729 gives an existential step and added creation correspondence without explicitly identifying that step as `xs[m]` in the conclusion. A736 preserves instantiation under extension for a scoped request. A737–A738 concern the trace reader. `runS` distinguishes a first refusal from `unresolved`. Cross-kind indices in `sinst` and defaults in `mlook`, `srcOf` and `STrace.before` preclude a general no-default claim. A defect on every well-formed generated plan does not follow.

- **Own storage.** A747 proves the equality on `map liftStep`. A748 gives an existential same-length `ORun`. A749 applies B5 persistence through the accepted segment up to O8 under its premises. A750 needs the owning frame current for §65.1. A751 assumes successful O8 to obtain its effects. The review gives a nonempty habitation argument with an independent read, a store, a blocked write and a write after release. It supplies no packaged general derivation of `dueOK` or §§65.2–65.5. Substituting source 1 for 0 with leaf 2 unchanged can pass `ownCheck` while failing independent `rolesFaithful`. Erasing supplied roles can defeat the provider discipline even though the intact own-store specification catches a missing store role.

- **Witness discipline.** `witValid` checks activity, own mode and coverage. Exercise requires more. Accepted `f3` and `fv` can fail `witTrace`. O8 lacks its destination witness in the affected representation. Delivering O4 also fails correspondence. `dueOK6` can treat a `free` token as an authority through `KOp.auths` even with empty `needs`. The contrast between tokens 3 and 7 is a pure check. Preserve all eight B5.11.4 limits.

- **Integrity.** `whole_run` assumes an accepted `ORun` in a class preserving `Whole ∧ U`. `wholePres_basic` covers read, write, derivation and dependency. A862 uses two writes and activity of 4 for `U`. Delivery, deferred actions, O7 and use-contract restoration are still owed. `info` can list 3 as exercisable at its own mode while a write stops at 7. A projection of eligibility or exercise cannot certify effective per-leaf permission.

- **Contract and table checks.** In the tested `fv` a receiver retention coexists with an empty computed prefix. Some nested writes are visible, yet `returns` can mistake a nested O7 for the outer return. Changing a required global from 0 to 99 with a fixed provider can pass the pure test. Require independent binding. A failed in-bounds premise can leave `List.set` unchanged while `replaceOK` passes. Check that the selected index exists and that the replacement occurred.

- **Composition.** `Raw` contains prior successful steps and `Indep` interference. `F1Prem.adequate` supplies local absence of rejection at invariant states. The induction transports the invariant and applies that premise. `run_prem` explicitly assumes a complete `ORun`. Successful interleaved reads preserve its state and determinism recovers the known verdict. A859 excludes these premises for `bad` at `transfer 3 0` after seven requests. The instance supplies no independent proof of general composition. Derive adequacy from actual witnesses, effects and simulation over `D(P)`. A successful-read stability result supplies neither progress nor general interference closure.

**Open obligations and questions.** The link between the next kernel request of the composition fragment and the front request of a B1 context (`PendingReject`), complete landing conditions, concurrent guarantees, the suspended-computation protocol and physical refinement remain outstanding.

### B6.18.6. Original obligation index

**Inherited obligations.** These 28 entries map the original questions to the executed tasks. They inherit the qualifications of the task table at the start of B6.18. They do not form another scored ledger.

| ID | Topic | Tasks |
|---|---|---|
| B6-O01 | Plan determination | A1 |
| B6-O02 | Code and environment | E4 |
| B6-O03 | Capture formation | A1 |
| B6-O04 | Copy | A1, A3 |
| B6-O05 | Transfer | A3, C4, C6 |
| B6-O06 | Access capture | A2, A3 |
| B6-O07 | Dependencies | C6 |
| B6-O08 | Ordered preparation | A2, A5 |
| B6-O09 | Interruption | A4 |
| B6-O10 | Ends of use | F1, F2 |
| B6-O11 | Movement and routes | B2, C4 |
| B6-O12 | Invocation | B1, B2, B4 |
| B6-O13 | Indirect exercise | B1, B5 |
| B6-O14 | Protection | B4 |
| B6-O15 | Repetition | B3, D1 |
| B6-O16 | Consumption | B2, D3 |
| B6-O17 | Dependent results | C5 |
| B6-O18 | Non-escape | C1, C2 |
| B6-O19 | Interfaces and OB-C07 | E1 |
| B6-O20 | Indirect substitution | E2, E3 |
| B6-O21 | Globals | B5, E5 |
| B6-O22 | Manual dispatch | E4 |
| B6-O23 | Termination duties | D3, D4 |
| B6-O24 | Deferred actions | D5 |
| B6-O25 | Contents and identities | A5, F2 |
| B6-O26 | Concurrency interface | F3 |
| B6-O27 | Future compatibility | F3 |
| B6-O28 | Local composition | F1 |

The superseded alternatives remain excluded from coverage demands. They were a separate four-mode construction protocol, reacquiring the stored observation, requiring another global derivative, public projected invocation, incomplete returning environments, first-occurrence ordering, implicit copying and dismantling the anonymous duty-bearing environment without invocation.

**Requirements and open points.** The temporary-end omission makes the exploratory plan too restrictive. Preserve B6.3.2 and the B8 audit item.

## B7.41. Contributions to earlier obligations

**Evidence and outstanding obligations.** The preceding tables preserve the inherited obligations and their scopes. The following table supplies the additional B7 column, linked by source ID. It covers only the work documented for that part. Earlier statuses remain unchanged, including B5 at 6 proved and 12 partial and B6 at 6 proved and 24 partial. Each remaining B7 proof goes to the named task in Spec 3 reference reconstruction. External evidence is separate.

| Inherited rows | Required contribution | B7 evidence and scope limit | Remaining receiver |
|---|---|---|---|
| B1-R06–08 | Rely and guarantee for `V` and registries, `StoredInv` under C5, `EndedCoherent`, both access orders, `NoUncoveredAt`, `ObservedEffectsCovered`, `EffectHandoff`, `SyncOrdered`, `PC` | `pre_hb_child` and concrete `HandoffOrdered` paths. No `SyncOrdered` instance or global effects result | F8.7, F10.2–3, F11.3–4, then B8/F12 |
| B2-R07 | Real anchor, result frame in `depend`, A189 with invariant and exercise, `Avail`, `Touches`, provider and landing effects | `cap_covered` on actual states. No general structural or result-anchor bridge | F8.2–4 and EX-03 for expression |
| B3.12.1 | Prefix legality under interference, actual holder and support, historical rights, effective end and duties, rejection during waiting and resumption | Concrete interleavings and `run_nF_mono` on identities only | F8.4–6, F9.2–4 and F11.1–4 |
| B4.9–11 | Complete summaries of surviving effects, transmission, order and C5 coverage, preparation interference, direct and indirect conformance | `entry_summary_and_promised_ends_read_from_the_site` and limited `EnvAt` checks. R7-03 and R7-06 delimit them | F8.1–4, F8.6–8, F10.3 and EX-21 |
| B5.11 | Withdrawal per occurrence, committed effects, actual error, request handling, actions, pins and terminality | `abortPlan_spec` establishes list shape only | F8.6, F8.8 and F11.1–3 |
| B6.15, B6.17–18 | Real plans, captures, own storage, `ContractUse`, integrity, retention, duties, prefix effects, correspondence, exercise, restitution and effective closure | No contribution discharging these contracts | F8.1, F9.5–6, F11.2–4. B8 audits temporary replacement end in B6.3.2 against B3.5 and B5.4.1 |

## B7.46. Assignment of outstanding work

**Inherited obligations.** The internal receiver of each remaining row is Spec 3 reference reconstruction, B7, under that row’s ID after normative validation. Other named receivers take only the stated interfaces. S2 internal verification targets and external contracts retain their separate scopes even when they share an ID. Proof of a kernel fact cannot by itself establish the language-level instance. The references to Appendices B and C in the source B7.46 refer to the B7 design record. See Appendices A and B here for proof families and the EX register.

## B7.47. Concurrency obligations and assignments

| Task | **Open obligations and questions.** Remaining work and interfaces |
| --- | --- |
| F8.1 | Total positional resolution over every prefix, staging, implicit operands, receivers, nested producers and B6.15.2 coverage. B4.9–11, OB-C07, EX-01 and EX-21 |
| F8.2 | Total environments, fresh renaming, coverage of full final projection, approximation, empty holders and O6.3. R7-03, B4.9–11 and OB-C09 |
| F8.3 | Pure plan check and its adequacy in both directions. Link the new context, designated and common providers, later resources and order. B7.2.2, R7-06 and EX-21 |
| F8.4 | P4, dependency timing, transitive anchors, reanchoring, all §62 checks at actual end and O13. B2-R07, B3.12.1 and EX-03 |
| F8.5 | Actual ownership closure, §§63.6 and 63.7 separately, plan-occurrence-state link. B7.2.4 and B7.33. Separate O4 from C5 refinement under OB-C09 |
| F8.6 | Admission under reservations, legal interference, irrevocable suffix and every abandonment withdrawal. B5.11, B4.9–11 and OB-C09 |
| F8.7 | Relate each `PhaseFail` to `SpawnValPre`, preserve `V`, `StoredInv`, registries and duties. B1-R06–08, OB-C14 internal, OB-C09 refinement |
| F8.8 | Every failure prefix, continuation, earlier effects, restoration and observable refinement. B7.7–8 and OB-C09 |
| F9.1 | Negative objective complete. No general order or safety conclusion |
| F9.2 | `FreshAfter`, creation time to numeric inequality and all prefixes. F9.b and OB-C13 for reparenting |
| F9.3 | Replace the false external `RouteOneLink` target. Actual §43 route and §44 anchor composition under B7.33, separate from F9.c |
| F9.4 | Initialization, suspended frames on return, induction, mutex instance and separate exercise consequence. R7-02, B7.33 and F9.c |
| F9.5 | Configurations 2 and 3, scope protocol, NNE, ECS, worker error and caller cancellation. F9.d, EX-04 and EX-14 |
| F9.6 | Pure H1–H5, actual terminator and both lemmas. B7.38–40, EX-22 pending decision, OB-C25 for order |
| F10.1 | Full physical provenance, attempts, validity and projection. OB-C19 internal erasure and external realization of marker purity, OB-C20, OB-C26 for atomic consistency, EX-19 |
| F10.2 | Universality, emitted plans and delivered B7-T97. B1-R07–08, OB-C25 and OB-C20 for physical accesses |
| F10.3 | `Rec7` to `ObsRec`, `VSource`, `PC`, `SyncOrdered` and mutex chain. B1-R06–08, OB-C11 and OB-C25, OB-C04–05 for mutex |
| F10.4 | C12–18, C21–22, CF-T36, inactive grants, controller and release sequence instances. OB-C04–05 for order and realization, OB-C08 and EX-16 for the interface |
| F10.5 | C40 table and CAS branches, C42, composite and empty stores, zero-size units, `Confined`, values and finite causality. OB-C23 for the atomic model, OB-C28 for authority and exposure, EX-23 for the safe CAS interface |
| F11.1 | Request and continuation preservation and resumption. C8 for join, B7 and OB-C09 for cancellation, OB-C05, OB-C08 and EX-16 for mutex |
| F11.2 | Request, observation and handling on all paths. B5.11, B6.15, B6.17–18 and OB-C09 |
| F11.3 | Outstanding uses, duties and exit guards. B5.11 and the six separate B6.17.5 conclusions below |
| F11.4 | Independent domain, rely and composition. B1-R06–08, B8/F12 and OB-C24 for overall composition |
| F11.5 | Maintain evidence limits and discharge untested contrasts. B7.41 and B8 consistency audit |

**Open obligations and questions.** **F11.3 routing.** Retain `StorageEnded` with reference reconstruction at A851’s actual scope, `NoInvalidSurvivor` with B3/B6 reconstruction and B7 remote effects, `TerminationObligationsSatisfied` with B6 and Spec 4, `DeferredActionsResolved` with B2/B5/B6, `BindingsClosed` with B2/B6/B7 on actual activations, and `ContinuationReady` with B2/B6/B7 on the actual landing state. None follows from the stopping behavior of the runner.

---

<a id="spec3-D8"></a>

# X. Reference Validation

**Open obligations and questions.** **D.8. Cross-specification cases and reference reconstruction.** All three duties are assigned to the implementer of the reference reconstruction at global step 6 of framing §9.2. They are distinct from internal B8 steps 4–7. They neither commission a further exploratory campaign nor reopen any block ledger.

## D.8.1. Required work and evidence of completion

| Duty | Scope | Required demonstration in the reference |
|---|---|---|
| S3-REF-01 | All 33 rows of [C.1](#spec3-C1), including their controls and the checks in D.8.2–3 | Exercise each row at the claimed levels against the complete validated text. Identify the plan, contract assumptions, actual reachable prefix or formation input, first discriminator, expected and obtained outcomes and the positive twin. Check every earlier premise on the branch under test. Record which contrast changes which premise. Cover the event and realization conditions where relevant. |
| S3-REF-02 | The four corrected rule sites in D.8.4 | Model each corrected clause, connect it to the reference judgment and demonstrate the listed distinguishing cases, including permitted behavior. Check both edits at B3.5.5. Preserve the frozen transition semantics. |
| S3-REF-03 | The 15 distinct external declarations identified in D.8.5 | Replay every statement against its corresponding reference definitions at the original level of abstraction. Record the reference statement, proof or replay result, commands, toolchain, dependencies, trust assumptions and axiom check. Compare any adaptation explicitly. Keep the historical predicate and the corrected rule distinct, especially for T11. |

**Open obligations and questions.** For each duty, provide a trace from the case or declaration to its source clause, reference definitions, test or theorem and result. An earlier failure leaves a later discriminator unexercised. A disabled request is not a rejection. A positive control must actually reach the intended point under a consistent set of premises. For a test of a proof condition, identify the invalid argument or countermodel and the corresponding valid argument. Do not recast it as an executable bad program. Record unreachable variants, missing representations, external premises, mismatches and outstanding work with their receivers. An unavailable check stays outstanding. A weaker statement or a result on an earlier predicate cannot discharge a changed rule.

**Open obligations and questions.** Keep acceptance, plan elaboration, kernel execution, protocol prefixes, physical correspondence, events and values separate in the report. When the case assumes an interface outside S3, exercise the S3 obligations under explicit realizable premises and name the external guarantee still needed. A successful conditional check supplies no general interface or safety theorem. These records support the read-only review of the pull requests at step 7 and the independent audit at step 8. A normative contradiction requires reconsideration of the design and renewed validation by the language owner.

## D.8.2. Evidence by case and remaining distinctions

**Evidence and outstanding obligations.** The key is identical to C.1. The source and control columns there and the scope column here form a single case record. **T** refers to a reported external Lean theorem on the indicated projection. **Eval** denotes a reported kernel evaluation without a theorem. **Read** denotes clause analysis, sometimes with finite checks of specified ranks, partitions or graphs. It gives no direct kernel witness for that case. These labels classify the strongest direct evidence in the two passes, not all related evidence in B1–B7. All 33 reference exercises are due.

| Case | Evidence | Scope and checks to retain |
|---|---|---|
| HC-01 | T01–T05 | Keep the successful abstract reset and the S3 refusal side by side. With a retained borrow isolate C18.1, with a covered leaf isolate C18.2. Check C48 ordering independently. |
| HC-02 | T06–T07 | Separate the source test from the destination lifetime. Test two outstanding pins and an intervening ordinary write separately from delivery. Check the whole suffix and external premises. |
| HC-03 | Read | Check distinct observers and repeated success by one. T15 also contains a one-observer subtrace in another case. It does not test the two observers or generate their events. |
| HC-04 | T08–T09 | Verify the actual anchor in both orders. Exercise O12 and placement separately. Distinguish construction by O10 after O5 and the common container of A-1. |
| HC-05 | Read | Retain the typed prefix even if a later values argument excludes it. Establish authority from state and effects, then check synchronization and values. |
| HC-06 | Read | Replay 06a–c. Verify that l removes the last conflicting route, check C46 and keep HandoffOrdered distinct from access ordering. |
| HC-07 | Read | Compare 07a–c. Check the incoming edge for mutex recovery separately. A moved association supplies no reads-from edge across distinct units. |
| HC-08 | Read | Check the order pair before selecting the branch. Verify the source of the failed acquire, any resulting edge, and faithful realization independently of authority. |
| HC-09 | Read | Check both reasons, the skipped action cursor, indefinite waiting and a return of rights without the required order. |
| HC-10 | Read | Isolate §62.2 by retaining a separate observer of h. Moving dependent data does not detach it. Keep EX-22 pending and the protocol conditional. |
| HC-11 | Read | Check a global stop at that cut without publication. Separate OB-C14 for the reference transition, OB-C09 for protocol prefixes and OB-C24 for admitted traces. |
| HC-12 | Read | Retain the earliest terminal prefix, with its producer, live state and outstanding duties. Do not synthesize cleanup, a caller step or a Cancel reason. |
| HC-13 | Read | Represent both validity intervals and test physical reuse separately from the race relation. Compare B-14 at allocation and scope boundaries. |
| HC-14 | Read | Check all placements of the independent action and private cuts. Separate acceptance, elaboration, physical correspondence, events and VCoherent. The proof mutation is not a legal S1 step. |
| A-1 | Read | Test U.L.a to U.R.b with four containment classes before updates. Track L’s remaining contents, establishment in R, the common U and an unrelated unit. Check exact transport separately, including the HC-04 collision. |
| A-2 | Eval | The last probe group exercises allocation, access and frame exit. It establishes neither O13 nor the individual end. Follow the O14 root separately from O8. The earlier omission claim was withdrawn. |
| A-3 | T11 | Exercise both R1-M filters at their own times. Keep the same-context O4 and O7 evaluation separate. With a caller-held derivative, movement can succeed yet exit fail. No general ban on moving borrowed owners follows. |
| B-01 | T10 | Separate observation-only reentry, the actual route to the capture, disjoint fields under a whole-receiver contract, and independent environments. |
| B-02 | T12 | Check first surviving active ancestor, destination protection and interference independently. An earlier structural O13 can move the first obstacle. O5 alone grants no read. |
| B-03 | T13 | Track the moved holder and the surviving view. Separately test a consuming call where O7 must stop at an active intermediate observation under B6.10.3. |
| B-04 | Read | Check Whole, the end of the temporary FrameAlias at its first eligible frontier and the actual disposition of the extracted value. Ending a witness restores no data. |
| B-05 | T11 | Compare covering, empty and absent derivatives. The covering release followed by termination is reported as an evaluation only. The empty extension is in the shared theorem. Keep type transfer premises explicit. |
| B-06 | Read | Exercise zero iterations, repeated continue and break. Keep every prefix of infinite iteration without assuming delivery or reuse before release. |
| B-07 | Read | Preserve the possible continuation of waiting. Distinguish a missing continuation after a terminal stop from missing prefix checks and fictitious cleanup. |
| B-08 | Read | Exercise continue on both relevant cleanup paths where applicable. Count neither a second opening at O10 nor a second end at the skipped cursor. |
| B-09 | Read | Use creation orders z,x,y and y,z,x with actual substitutions. Do not manufacture a cycle inside an indivisible death or infer reachability from rank permutations. |
| B-10 | Read | Test failure on each side of the nested consumption. Track the duty at its real support and avoid registering an incomplete action. |
| B-11 | Read | Mutate the table during preparation. Identify any earlier reservation conflict, otherwise check binding survival. Test Observe alone at preparation or exercise according to the summary. Keep backend contracts explicit. |
| B-12 | Read | Contrast inadmissible O18 destination with unavailable capacity and unchanged-state fail. Check empty issuance separately. Reset neither initializes bytes nor automatically ends an empty derivative. |
| B-13 | Read | Inspect the distinction between reset and release. A stronger device contract or outstanding external action needs its own checks. No arena execution is credited. |
| B-14 | Read | Apply HC-13 at a pool boundary. Track scope closure, provider and physical intervals independently of a same-leaf C44 conflict. |
| C-NNE | T14–T15 | Reconstruct the full fixed C4 batch, splits, reservations, yields, starts and ordered return. The two-task witness uses separate places and direct derivations. Test the one-value C5 variant separately with HC-14. |
| C-ECS | Read | Test interruption after a data write before marking. Invalidate all possibly written rows before re-exposure and discard incomplete commands under this contract. Check migration, reuse and the atomic OR alternative separately. |

**Evidence.** Nine rows have direct external theorem evidence, one has evaluation evidence only and 23 have clause analysis without direct kernel evidence. This classification counts rows. T11 serves two rows and is replayed once. T14 and T15 cover two projections of one reduced batch. HC-13 and B-14 share an ordering issue but have distinct fixtures. Burn is exercised within B-11 and B-12. Neither variants nor twins increase the row count.

**Evidence.** The file `volet-a-sondes.lean` supplies evaluations. The 21 probes, nine `#eval` groups and 29 calls to `obs` are separate counts. They add no theorem or case row. The same-context observation reported for v0.4.1 is supplemental evaluation evidence.

## D.8.3. Composite controls for C-NNE and C-ECS

**Assumptions and outstanding obligations.** Use the fixed three-site batch, a stable enclosing frame and fresh semantic children on the B7.34 configuration 3 interpretation. Physical workers may persist. Assume sufficient checked capacities for the successful run, representable arithmetic and actually disjoint data and metadata where required. Keep every supporting holder live. Check the following variants within their parent rows.

1. For C-NNE, start with zeroed disjoint output and separate sum and status slots. Split by O2 and retain each dᵢ. Reserve the four positions in order (input, output, sum, status). Keep the input observation and replace the three other reservations in the designated order after admission. Use the actual providers, including the reborrow of dᵢ. Verify all C4 yields and each publication, success record, worker access and status. Recheck R1, R2 and any promised release on the actual plan. Compare zero work, a singleton, the final short block, an aliased input and a shared accumulator.

2. In the C5 variant also transfer an initialized ordinary configuration leaf of value 7 to a fresh destination. Account for the separate source witness, construction before publication, legal child access before that witness ends, and the same value after an independent write to z. Test that write before launch, between launch and read, and after the read. Keep internal cuts distinct from public successes.

3. For C-ECS, keep W stable during loans. Derive accesses before yielding and establish `DDSound` where needed. Keep structural changes outside the worker. Check private logs against capacity, no surviving views, the ordered reduction, and fresh resolution after each relocation. Compare exclusive ownership per word and a legal atomic OR RMW or CAS loop. Two stores based on stale reads can lose an update. For a contract requiring atomic batch installation, the in-place example is insufficient.

4. For both batches, cover failure before any launch and after two launches, requests before and after commitment, worker error after a write, signal during cleanup, disabled observation and a terminal cut. On returning paths withdraw abandoned preparations, account for every actual success, check C7 and the required C8 observations, end retained accesses, then close storage as applicable. Never reduce an incomplete result as complete. Preserve real writes, live supports and actual prefix events on nonreturning paths. Check the order for reuse independently of the return of exercise rights.

5. For each realized trace, distinguish HandoffOrdered, SyncOrdered and LifetimeOrdered. Check worker publication and start, effective losses, completion, observation, validity intervals and contents under the applicable clauses. A supplied graph alone cannot establish that the implementation generated those events.

**Open obligations and questions.** Separate a fixed set of structural slots, including bounded reuse after closure, from coexisting instances whose count is not statically bounded. A run-time iteration count alone does not distinguish them. Apply B3.2 and B7.35. EX-04 tracks the typed interface for Spec 4 and EX-14 the family protocol for Specs 4 and 10. The reference checks do not assume that a general dynamic parallel-for is available. Finite checks do not determine asymptotic compilation cost, either within a function or across callers.

## D.8.4. Four corrected sites

| Site | Cases | Required contrast |
|---|---|---|
| B1.3 | HC-03, C-NNE | Successful C8 relies on actual completion without exhausting it. Exercise two observers and repeated success, live and unknown targets, and consumption of a library receiver at its own layer. |
| B3.5.5 | HC-04, A-1, with A-2 and B-08–09 as controls | Model the exact-position collision of two open occurrences and the distinct case of a nontransported common container. Classify source only, destination only, both or neither before updates. Preserve rank in the common container. Check actual demands, carried roles, remaining supports, closure without O12, and the first eligible frontier. |
| B7.21 | HC-01 | Admit the historical abstract trace at its own layer. Exclude recovery at S3 with a still-active recorded grant, even when empty. Exercise lawful recovery with an inactive record and check order, encapsulation and controller rights independently. |
| B7.33 | A-3, B-05 | At O4 and the start of each C5 transfer check the relevant foreign frames, including suspended frames. For C5 also check creator frames after actual yields. Preserve the frame and ancestry conditions of each filter. Test coverage and current origin chains to the transitive owned roots of the transferred parts, including empty and indirect derivatives, returned derivatives and container-level ownership left behind. |

**Open obligations and questions.** The four sites cover five case-driven changes. B7.35 supplies a scope boundary for the composite controls. HC-02 and A-2 retain the existing requirements. No inference of general preservation or monotonicity follows from this list.

## D.8.5. External replay ledger

**Evidence and outstanding obligations.** The local keys T01–T15 below belong only to D.8. They identify declarations, not new CF or B7 test numbers. The input digests follow the ledger. T01–T05 come from `hc01-mutex-empreinte-vide.lean`, T06–T07 from `hc02-destination-epinglee.lean`, T08–T09 from `hc04-dependance-avant-transfert.lean` and T10–T15 from `passe2-temoins-noyau.lean`. The original statements, including all conjuncts, are the replay targets. The descriptions delimit their scope.

| Key | Case | External declaration | Reported scope |
|---|---|---|---|
| T01 | HC-01 | `Ern.ConcurrencyModel.HC01.prefix_ok` | Acquisition, active grant, C18 precondition, reset and reacquisition. |
| T02 | HC-01 | `Ern.ConcurrencyModel.HC01.two_active_grants` | Two active empty grants, origin membership, I1, registry discipline and lack of coverage in the example. |
| T03 | HC-01 | `Ern.ConcurrencyModel.HC01.unlock_releases_the_recorded_grant_only` | Prospective unlock releases the recorded second grant, leaving the first active. Frame exit remains a possible end outside this statement. |
| T04 | HC-01 | `Ern.ConcurrencyModel.HC01.encapsulated` | Encapsulated six-step trace through the second acquisition. The later unlock is separate. |
| T05 | HC-01 | `Ern.ConcurrencyModel.HC01.retained_borrow_blocks_recovery` | A retained observation blocks recovery at C18.1 while the other tested conditions hold. |
| T06 | HC-02 | `HC02.transfer_into_pinned_destination` | In-place destination transfer, pin retained, source contrast, write and blocked exit. |
| T07 | HC-02 | `HC02.delivery_into_pinned_destination` | Callee delivery and exit, initialized pinned destination, caller read and refused caller exit. |
| T08 | HC-04 | `HC04.both_orders_accepted` | Both orders of dependency and transfer are accepted and leave the same dependency on the destination. Initialization and the read are stated for the dependency-first order. |
| T09 | HC-04 | `HC04.anchor_is_held` | The anchor blocks release in both orders, with a successful control before attachment. |
| T10 | B-01 | `Passe2.reentrant_modify_receiver` | Reservation, blocked reentrant Modify, successful and observation-only controls, exercise through the yielded parameter and return on selected scripts. No stored capture. |
| T11 | B-05, A-3 | `Passe2.empty_derivative_passes_r1m_and_blocks_c7` | Earlier R1-M outcomes, actual C5 moves, immediate termination controls, separate write and post-release termination extensions for the empty case. |
| T12 | B-02 | `Passe2.delivery_of_a_stored_borrow` | Stored local versus parameter-derived borrow, transfer, exit, surviving dependency and access checks. |
| T13 | B-03 | `Passe2.moved_holder_and_surviving_view` | Moved holder, surviving read, blocked release, ordered releases and earlier source-covering obstacle. |
| T14 | C-NNE | `Passe2.batch_isolation` | Two-task kernel prefixes with direct derivations, selected isolation, exercise and exit controls. |
| T15 | C-NNE | `Passe2.batch_return` | Kernel return of exercise, wait, repeated observation, unknown identity, exit controls and full reduced script. No event-order proof. |

**Open obligations and questions.** T11 contains a successful test of `keptEmpty` on the earlier R1-M predicate. In the reference, retain that predicate as a versioned comparison for the replay and reconstruct the kernel outcomes independently. Under the extended B7.33 creator filter the corresponding plan must fail. Report both results. Substituting the extended predicate into the historical success claim would change the statement. T01–T05 likewise preserve S2 outcomes while B7.21 governs S3 acceptance. The reference work must respect A7. No exploratory branch is merged.

**Replay inputs.** SHA-256 over the source file bytes.

| Source file | SHA-256 |
|---|---|
| `hc01-mutex-empreinte-vide.lean` | `b54ed7aaa80ae22b49ee7e07128b5278d6db87718b494b6a58944fc5d867d473` |
| `hc02-destination-epinglee.lean` | `b724df6dcec29257e34874673fd2122f614ffcb759eb813345a50bb3f5f97d9f` |
| `hc04-dependance-avant-transfert.lean` | `071b9f4b67703526c915ea231bb2491d1979b0c1867e59667a6c2918bb104440` |
| `passe2-temoins-noyau.lean` | `ba91155b46d00cca01615d6fcfd112327686aae24db2c94f241e2965d320667c` |

---

<a id="spec3-A"></a>

# Appendix A. Interfaces and Proof Families

This informative index locates the controlling clauses, interfaces and dependencies. A review site identifies where to check a dependency. Its presence does not establish a proof.

## A.1. Framing decisions and questions

**Inherited.** A1 defers suspension. A2 is the assumption in B5. A3 reserves normative validation for the specification as a whole. A4 and A6 establish one informative export register with stable identifiers and future English placement outside `specs/`. A5 preserves read-only review of reference pull requests and independent conformity audit. A7 prohibits merging exploratory branches. A8 requires a positive counterpart for every rejection. A9 requires a synchronized French version at normative validation and freeze, with English alone normative. A10 stabilizes CF-T54–61 and EX-24 without validating their outcomes.

| Question | Decision site | Proof or boundary |
|---|---|---|
| Q1 | Evaluation, B1.1–8 | F1, F10, F12–13 |
| Q2 | Scopes and automatic storage, B2.1–3 | F1–3, R03/H20 |
| Q3 | Branching and joins, B2.4 and B3.6 | F2 |
| Q4 | Loops and transfers, B2.5–6 and B3.5–7 | F2–3 |
| Q5 | End of use and restoration, B3.2–7 | F3 |
| Q6 | Invocation convention, B4.3–5 | F4–5 |
| Q7 | Protection across the call, B4.5–6 and B8.2 | F4, CF-T47 |
| Q8 | Results and temporaries, B2.3, B4.6–7, B6.3 | F5 |
| Q9 | Recoverable errors, B5.1–3 | F6 |
| Q10 | Cleanup and resources, B2.7–8 and B5.4–6 | F3, F6 |
| Q11 | Abnormal termination, B1.2 and B5.7–9 | F6, F11 |
| Q12 | Callable values, B6 | F7 |
| Q13 | Concurrency, B7 | F8–10 |
| Q14 | Deferred suspension and resumption, B8.6 | F14, EX-15 |
| Q15 | Cancellation and composites, B5.8 and B7 | F8, F11, OB-C09 |

## A.2. Framing proof families

**Inherited obligations.** Use the framing’s family IDs independently of earlier local task labels.

| Family | Scope retained | Receiver |
|---|---|---|
| F1 | Preserve `WF3`, `Inv3`, `AnchorOrderHeld`, `NoOrphan`, conditional I5, `ConcurrentWF` and library invariants without assuming the conclusion | B1–B8 |
| F2 | Check initialization, moves, rights, anchors, pinning and exit on every accepted path, including joins, loops and checked annotations | B2 and B3 |
| F3 | End placement, state and validity, equivalence only where established. `endUse` need not be a pure marker | B3 |
| F4 | O6.3–4, yield and reborrow, effective mode and actual exercise, Q7 and early ends | B4 |
| F5 | Caller destination, O4/O5/O7, reanchoring, complete interfaces and OB-C07 eligibility | B4 and B6 |
| F6 | Cleanup, errors, reservation failures, no synthetic trap, deallocation or unlock | B5 |
| F7 | Capture, environment, holders, repeated invocation, escape, indirect calls and type assumptions | B6 |
| F8 | Source and destination checks, order, yield, final effects, publication, failure and relational refinement under OB-C09/14 | B4, B5 and B7 |
| F9 | Ancestry conjecture and revised goals, movement, synchronized grants, reparenting, pools and conditional handle | B7 |
| F10 | Physical effects, justified order, failures, construction publication, conditional erasure and lifetime reuse | B7 and B8 |
| F11 | Cancellation points, cleanup, descendants, partial protocols and legal loss without deferring OB-C09 | B7 |
| F12 | Under explicit satisfied contracts derive only `SafeConcurrentTrace` for accepted programs without filtering. Derive DRF with C52 premises | B8, Specs 4 and 10 |
| F13 | Sequential conservativity and directional write projection. Require separate premises for equality | B8 |
| F14 | CF-T28–30 and A1 compatibility without a universal compatibility theorem | EX-15, Specs 6 and 4 |

## A.3. Two S2 obligation registers

**Inherited.** The first twelve entries are external contracts and the following twenty are internal targets. OB-C05, OB-C12, OB-C19 and OB-C28 each have both components. Preserve the wording of S2 v0.1 and distinguish its internal and external work.

The following are **requirements on dependent specifications or realizations**, not claims that a compiler or implementation has been proved correct. Their implementation and proof responsibility is outside the internal reference authority/event model unless an abstract component is separately identified.

| Reference | External contract or boundary |
|---|---|
| `OB-C05` | Reference mutex physical realization, controller accesses, successful and failed attempts, recovery publication, and justified `rf`/`sw`/`LockOrder` (C25, C41, C48, C49). |
| `OB-C07` | Cross-context transferability and shareability typing and interface contract — Specs 3/4 (C9; frozen Spec 1 §29). For a separately declared callable interface, the static eligibility of its parameter and result values for cross-context transfer or sharing (the transferability and shareability properties of C9) must be determinable from its declared types, signature, and applicable declared constraints, without inspecting the body of the callable. The body of a declared callable must be checked against its signature and declared contract; it may not provide additional, undeclared eligibility guarantees to callers. An anonymous callable, including a closure or suspended computation created within a body, may have its captures and resulting eligibility determined during local checking of that body; no particular capture-declaration syntax is imposed here. If such a value crosses a separately declared callable interface, the required eligibility must be expressible and verifiable through that interface. This contract applies to applicable constructs introduced by Spec 3 and to the typing and composition rules of Spec 4; it does not relocate the semantic conditions established by Spec 2. Static eligibility does not establish the legality of a particular transfer or shared access, which remains governed by the applicable authority, initialization, dependency, lifetime, and other step preconditions of Specs 1 and 2, together with their separate safe-trace and event-ordering obligations. |
| `OB-C08` | Reference mutex safe-interface and library contract enforcement — Specs 4 and 10 (C22). |
| `OB-C09` | By-value passing conventions, cancellation, abnormal termination, cleanup, and the refinement to the C5 reference transition — Spec 3. |
| `OB-C10` | External contexts and interoperability contract — Spec 11 (C10). |
| `OB-C12` | Concrete realization and refinement under Spec 1 §82; the abstract step-level component remains a separate formalization target (C25, C50). |
| `OB-C19` | Physical classification of pure authority markers and validity-event projections must be justified by the realization; the mathematical `po`/`hb` erasure property in C29 remains an internal proof target. |
| `OB-C20` | Coverage, authority, byte footprints, validity, and ordering for all actual physical accesses, including compound steps and failed attempts (C27–C29, C50). |
| `OB-C22` | Target feasibility and correct compilation of `NoThinAir_ERN` and the finite-causal-past admissibility requirement for unbounded event graphs, including optimization preservation and the interaction of atomic memory operations with context creation and completion observation (C34, C50). |
| `OB-C24` | Safe-code trace soundness of Specs 3/4 and safe libraries against `SafeConcurrentTrace` (C51, C52). |
| `OB-C27` | Target-specific correct compilation and performance consequences of atomic and memory-order rules, distinct from graph axioms (C34, C40, C50). |
| `OB-C28` | The abstract authority-premise inventory and its extended atomic cases are internal formalization targets; actual safe-interface enforcement and physical recovery coverage are obligations of Specs 4/10 and the relevant realizations (C17, C22, C23). |

### Internal verification targets of S2

The following named targets preserve the obligations referenced by C1–C53. They specify properties to prove, not proof status, and do not enlarge the language rules. An obligation appearing in both tables has an internal abstract component and an external realization or enforcement component.

| Reference | Internal verification target |
|---|---|
| `OB-C01` | Event model and definition of the permitted executions (C26–C34). |
| `OB-C02` | Conflict, synchronizes-with and happens-before relations (C30, C32, C33). |
| `OB-C03` | Atomic operations, memory orders and permitted observations (C37–C41). |
| `OB-C04` | `LockOrder` for successive protected critical sections (C48, C49). |
| `OB-C05` | Abstract part: correspondence between the reference mutex authority trace and its controller event graph (C48, C49). |
| `OB-C06` | Conditional data-race-freedom theorem under `SafeConcurrentTrace` and event/physical-correspondence premises (C52). |
| `OB-C11` | Event-order consequences of `spawn`, completion and `join` (C28, C47). |
| `OB-C12` | Abstract part: step-level refinement to the memory machine (C25, C50). |
| `OB-C13` | Preservation of frame ancestry and validity under reparenting (C3, C6, C7). |
| `OB-C14` | Preservation properties of the four-phase reference by-value `spawn` transition (C5). |
| `OB-C15` | Soundness of the `SyncAuthorized` contract with respect to library state (C14, C25). |
| `OB-C16` | Unified guard on live administrative identities (C13.7, Spec 1 §56). |
| `OB-C17` | L1 (C45). |
| `OB-C18` | L2 (C45). |
| `OB-C19` | Abstract part: erasure of pure-authority markers preserves `hb` (C29). |
| `OB-C21` | Directional conservativity of inherited `writeShared` under `K_C.SharedDiscipline` (C35, C53). |
| `OB-C23` | Atomic model: release sequences, global `seq_cst` consistency, coherence, and the relationship with RC11, including the restricted comparison target of C34 (C34, C48); well-foundedness of `(po ∪ sw ∪ rf)⁺` under `NoThinAir_ERN` and finite causal past (C34); for unbounded event graphs, finite causal past, finite-chain characterization of C48 release sequences, finite causal-prefix reduction, and forward preservation of finite causal past by pure-authority erasure (C26, C29, C34, C48). |
| `OB-C25` | Handoff ordering on reference executions, including negative and positive cases (C44–C47). |
| `OB-C26` | `EventConsistent` for any number of atomic units, non-vacuity of each conjunct, and invariance of all seven conjuncts and of `EventConsistent` under the C29 erasure of pure-authority markers, subject to the explicit premises that erased markers carry no `acc`, `sync`, or `validity` attribute and are endpoints of no `rf`, `mo`, or `sw` edge (C27, C29, C31–C34). |
| `OB-C28` | Abstract part: inventory of the authority premises read by every step, atomic cases included (C22.6, C39). |

**Internal proof targets are not erased by this external-contract list.** The mathematical erasure property of C29, the conditional composition theorem of C52, and the authority, order and coherence properties of C1–C53 remain formal verification targets. Their exact scope and assumptions are to be established in `formal/DESIGN.md`, without adding semantic axioms to this specification.

The external obligations remain open until separately discharged. Stating an obligation does not discharge it. A physical realization must not turn an unsuccessful authority operation into a successful abstract step, omit an actual memory access, or fabricate a synchronization edge.

## A.4. Frozen-clause index

The detailed index in A.4 of the validated source maps each cited Charter, S1 and S2 provision to its review sites.

## Execution domains and proof formulations

The following formulations explain the vocabulary of B1.8 and B8.4. They remain conditional. The rules in Parts I–VIII govern, including their corrections. No target, representation or local witness below adds a condition for program acceptance.

### P35. Behavior domains and non-circular correspondence

**Proof formulation and model.** Fix Θ (applicable contracts, declarations, availability and realization). `PreExec_0(P)` uses the B1.4–6 enriched machine’s progression relation with elaborated plans, local control, legal interface steps, **raw** structurally admissible observations and contractual results and effects. There is no intrinsic validity or provenance filter. Structural CAS branches use Match/Strong. Raw observations do not trivialize program read contract O9.3 or storage contracts. Include prefixes and pending configurations including PendingReject. Distinguish trap, fail and waiting. No VInv, C51 or absence of rejection defines this domain. Use the LRun projection and Corresponds for events. Keep pre-executions without a possible graph in the relevant local domain.

```
Exec_0(P) := { (t,G,ρ) | t ∈ PreExec_0(P) ∧ Corresponds(t,G,ρ)
                        ∧ EventConsistent(G) ∧ PrefixFinite((po∪sw∪rf)⁺) }
D(P)      := all typed-machine pre-executions (typed F-all),
             including prefixes and pending configurations,
             under fixed formation and entry contracts, without a safety filter
Exec_type(P) := { (t,G,ρ) ∈ Exec_0(P) | TypedObs(t) }
Exec_val(P)  := { (t,G,ρ) ∈ Exec_0(P) | ContentJustified(t,G,ρ) }
```

`TypedObs` requires each observation to belong to the relevant contract’s typed structural domain. Transport from Exec_type to D(P), including Q, continuations, results and pending requests, is an H3 simulation duty. No equality of machines is presumed. `ContentJustified` requires P21 enriched value coverage and correspondence, initial sources and actual effects, rf for Atomic, VSource for Synchronized observations, raw Encode/DecodeRaw relations (B1.4.1.4) and content/resource effect correspondence. For fixed-type fragment reads the raw relation equates source content and observation without a Valid guard. A Synchronized read requires an eligible hb-maximal source justifying its value, independent of uniqueness and SafeConcurrentTrace. Progression and contracts determine V reads. Their causal adequacy lemma follows C51. Separate raw decoding from typed result validity under established representation contracts. Never include the desired intrinsic validity in ContentJustified. Source coverage and representation validity require proof. C26 and C34 remain unchanged. No R constraint applies in Exec_0, Exec_type or D(P).

**Statement domains (P-1).** Local proof concerns D(P). C51 concerns all Exec_type(P) **without** value justification. Prove validity coverage on Exec_val(P) and transport Exec_type(P) to D(P). Two unordered Synchronized writes followed by a read after both joins can have several maximal fixing steps. Requiring uniqueness in Exec_val could hide a violation. Do not use this set for C51. A trace prefix need not be causally closed (rf from a later step, A62). Cover relevant prefixes explicitly. Realize must relate defined concrete behavior to Exec_val and prefixes before danger to the raw machine or independently exclude the danger. An inconsistent graph or sourceless value alone cannot remove a realization. Prove passage to the typed fragment and retain even unjustified typed executions for C51.

DS-1/B-2 removes standalone `BaseBeh`, `Rep`, `VRepresentable` and general renaming as foundations of safety. Realize, coverage and target preservation of values and effects remain. A79/A80 replay A65(b) on one trace with 1 unjustified and 0 justified. A143/A145 exercise acceptance and event safety on the central graph. No derivation of value justification from acceptance. Safety domains unchanged.

### P36. Proof contracts and adequacy

**Assumptions and outstanding obligations.** For the following proof contracts fix the declarations, plan, applicable interfaces and, for correspondence and order, the actual producing history. These names do not add a test of program safety to acceptance.

- **`PC` (protocol obligations).** For a derivation in context `c` let `O` be the protocol obligations generated for its operations, phases and boundaries. `PC(c,ob)` means that the independently justified protocol contract responsible for `ob` discharges that obligation at its declared scope, with its premises established at the site. Require `∀ ob ∈ O, PC(c,ob)`. Separately prove that generation covers all applicable obligations, including effects of O8, `issue` and construction even without a classified access. Derive the actual loss positions and orders under C44–46 and the applicable synchronization under C51.2(d) on the producing history. Checking an obligation supplies no assumed `SyncOrdered` or event-safety conclusion.

- **`ObservedEffectsCovered`.** Account for every content effect relevant to a possible observation of a leaf, including an ordinary `V` leaf, by its actual producer, position, storage identity and occurrence, including establishment, replacement, transfer and loss of usable content. Relate each value fixed to the effect that fixes it and each actual access to its graph event. Cover logical effects even when no physical write occurs. Account for admissible initial origins separately.

- **`EffectHandoff`.** For every ordinary `V` fixing or invalidating effect and conflicting access by another context on the same storage occurrence, establish the order of their actual positions in the direction required by the producing history. Where the earlier capability is incompatible with the mode used later, locate the relevant loss and prove the required order through the corresponding positions, including within a phase. Account also for effects with no classified write. Prove the applicable event orders for actual accesses under C44–46, and justify construction and publication separately. This does not impose an order on every pair of events.

- **`ValidityCorr`.** Relate each actual storage identity and validity interval to its producers and each access to the identity and interval it uses. Account in both directions for the required begin- and end-validity events at their actual positions, including initial storage and interrupted phases. `Moved` and `Uninit` alone do not end validity. Establish uniqueness where required by `ValidityOnce` and order under `LifetimeOrdered` separately.

- **`EndedCoherent`.** In a running configuration of the closed fragment, each live context has its corresponding control and frame stack. A terminated context has no live control, pending request or live frame and retains its required identity and completion record. Completion of the entry epilogue leaves the initial base live (B1.6).

**Modeling assumptions.** These names denote local targets, without normative EX/OB status or established proof. Quantify over all pertinent programs, prefixes, observations, graphs and parameters under established assumptions. Inventory every frozen, type, library or realization contract used and require discharge by its owner. Never assume `SafeConcurrentTrace` to conclude it.

| Obligation | Content and role |
|---|---|
| `InitOK` | Construct initial state and sources per P27–29 with declared invariants. No arbitrary Init. |
| `ElabOK` | Every plan from the judgment respects forms, modes, continuations, order, contracts and dependencies, preserving frozen operation meanings. |
| `LocalPres` | Preserve analysis state and step invariants. All requests in covered local domain legal. No reachable `PendingReject`. |
| `SourceOK` | Initial sources, Observed effect coverage, rf/VSource correspondence and computed content. Prove Synchronized validity (P-4) and conditional existence and uniqueness of relevant sources. |
| `VCoherent` | After C51 use A132–A134 under VEffectCorr, EffectHandoff, ValidityOnce and exact remaining premises. A135 exercises a move, A136 shows the need for order, A147 fails to compose with acceptance. Maximality and adequacy require continuity and coverage. No premise of LocalPres/EventSafe. |
| `ContentPres` | Preserve domain and passive contents under contracts, holder/representation coherence, transfer and content effects. No invented encoding or source. |
| `H3-Cover` | Exec_val to TypedObs, transition image and program simulation into D(P), retaining pending configurations and prefixes without C51 or provenance filtering for safety. |
| `GraphCover` | Both needed directions of structural event, access and validity correspondence. Cover graph-only events, composites, controllers and physical accesses including fail/poll. Separate `ValueCover` for SourceOK. No provenance filter on EventSafe. C27–29/C50, OB-C19/20. |
| `EventSafe` | Derive each C51 field on Exec_type without assuming Exec_val, VCoherent, R or the conclusion. |
| `Realize` | Every defined contractual realization is represented in Exec_val. Every candidate realization including encapsulated unsafe preserves correspondence of pre-danger prefixes or independently proves the danger impossible. Respect §82, C50, consistency, finite causal past and physical contracts. Omit no danger. |

**Modeling assumptions.** For Synchronized observations replace reliance on `NonUnitObsOK` with P-4. A justified observation has an hb-earlier VSource or covered initial origin. Its value comes from the fixing step’s content effect. Local formation and write/Decode contracts must ensure validity at the requested type. For fixed types and whole writes extend causal induction in `validity_coverage` along VSource edges, included under coverage in hb and hence in (po∪sw∪rf)⁺. Neither source uniqueness nor C51 enters this induction. Use rf for unit observations, O9.3 for V reads, LocalWF for local results and explicit contracts and coverage for transfers, constructions and unitless observations. Prove raw Decode preserves validity under the contract. Do not assume Synchronized validity in `NonUnitObsOK` even without an Atomic unit. Retain the historical predicate only in M2 or independently justified cases such as a zero-sized logical value. Prove well-foundedness and coverage separately for uncovered dependencies, composite effects and initial sources outside the graph. No circular reasoning. A63/A64 do not prove this lemma.

**Proof order.** (1) InitOK, ElabOK, ContentPres and LocalPres on D(P) without a graph under local contracts independent of C51. Establish LocallyWF on the raw domain required for coverage or supply a justified prefix argument. (2) H3-Cover and GraphCover under independent value, formation and realization duties. Simulate Exec_type into D(P) and prove EventSafe on Exec_type per P37. (3) Only then prove VCoherent using R, OrdAt, maximal source and adequacy under hpair and coverage with ordAt_of_safe and conditional results. Steps 1–2 cannot rely on 3. Where coverage needs preservation facts, prove them jointly by causal/control prefix induction without assuming the conclusion or treating a causally closed portion as a legal pre-execution (A62). Graph.wf_causal supplies a well-founded order for dependencies traced back in the graph. Other dependencies need a separate argument. Neither fresh renaming nor general reordering is a premise of C51.

**Requirements and modeling assumptions.** Keep the three implications of `H3-Cover` distinct.

1. **Value coverage.** For every Exec_val element prove TypedObs under independent contracts, using VSource for Synchronized validity (P-4). Realize must represent earlier danger at the raw level or independently exclude it. `validity_coverage` is a conditional component only.

2. **Transition image.** A raw execution with validated observations has corresponding typed steps with identical requests and effects. `raw_chain_image` covers successful fragment chains. `reject_typed` preserves the applicable classification separately. Test domain `gK ty0` differs syntactically from `rawK (gK tyB)`. No automatic program transport.

3. **Program image.** Transport elaboration, bound results, continuations, fail, wait and trap outcomes and pending configurations to pre-executions of P in `D(P)`, preserving contracts. A64 (last proposition) and A66/A68 do not discharge this duty. Typed chains alone are insufficient.

Establish `Exec_val ⊆ Exec_type`, then transport `π_t(Exec_type)` to `D(P)` including pending requests and establish Realize for each relevant concrete behavior. Defining inclusion through C51, R or desired validity would be circular. Exec_val correspondence does not filter C51. H3 carries no default universal termination or progress claim.

**Evidence.** A93–A96 prove coverage and raw-to-typed Prog image components under fragment premises. A97 gives generic judgment correctness. A110 composes C51 under nine remaining duties. Transport between typed kernel `D(P)` and safe interface `D_safe(P)` is conditional. A143/A145 exercise analogues of A119(b),(c) on an actual central witness graph. No delivered inhabitant of the complete chain with a V content effect. A147 is refuted for the requested witness. Neither A134 nor the conditional assembly establishes general soundness. B8 must exercise the chain with accepted movement after B3/B7 contributions. IF inhabitation and stability still apply, including results transport and pending requests. No provenance result filters safety.

### P37. Target composition theorem and normative limits

**Modeling assumptions.** Working form pending a final Lean statement. Fix Γ, Θ and P with declarations and entry contract established, `SafeAccepted(Γ,P)` by P31, independently verified type/library contracts and applicable realization duties explicitly discharged. Premises include neither SafeConcurrentTrace for P nor universal safety of its executions. Derive separately:

```
Local:    ∀ t∈D(P), no PendingReject reached, local invariants preserved.
Cover:    ∀ e∈Exec_val(P), TypedObs(e.t), and transport Exec_type → D(P).
Events:   ∀ e∈Exec_type(P), SafeConcurrentTrace(projection(e)).
Values:   under Events, coverage and exact premises, VCoherent(e).
Physical: Realize + Cover + Local + Events + physical obligations
          ⇒ S1 §2 / Charter §4.1 guarantees and DRF by C52 under its premises.
```

These targets are conditional. Events alone does not imply `Physical`. An abstract machine alone proves no realization. Realize includes concrete violations before danger. Local and Events use neither Values nor a VSource filter. To avoid a disguised EventSafe premise allocate C51, Q1–Q4 and C52 as follows.

| Field | Proof producer or independent obligation |
|---|---|
| C51.1 EncapsulatedTrace, C22.6 and C22.4 | Safe interface preserves controller restrictions and grant justification chains under OB-C28. Realization covers ProviderMeta and actual footprints. |
| C51.2(a) | EventConsistent in Exec_0. Establish consistency and finite causal past for every relevant realization (OB-C22/27). Do not discard inconsistent realizations. |
| C51.2(b) | Formation, LocalPres, C37–C42, type/storage contracts and GraphCover for actual access, order, kind, units and regions. |
| C51.2(c) | Confined capability invariant excluding guarded chains, OB-C07 transfer eligibility, L1/L2, operation preservation of capabilities. B7 and channel contracts for C46/handoff. |
| C51.2(d) | Named protocol contract or proven exclusive handoff established by safe body or verified unsafe abstraction. Prove actual sw/hb under C32/C44. Provenance or local class is insufficient. B7/Spec 10/library. |
| C51.2(e) | Formation and LocalPres for every concurrent O11 including inherited ones, C35–C40, discipline, annotation, region, kind and composite contract. |
| C51.2(f) HandoffOrdered | Rights transmission and return, B4/B7, channels and mutex protocols, C45–46 and actual orders. |
| C51.2(f) LifetimeOrdered | B2/B3/B7 lifetime, uses, publication before access, ordered end and reuse. S1 §82/C47/C50 realization. No implicit wait. |
| C51.2(f) lifecycle and LockOrder | C7/C8 and B7 entry/exit. C48–49 controller protocol with intervening reset and direct-rf. |
| CorrQ1 (C29/C31) | GraphCover relates access events to relevant steps or justified initial writes. Cover graph-only events. |
| CorrQ2 (C30/C38/C50) | GraphCover relates classified accesses, leaves, ranges, identities and event attributes under the exact reference signature. Establish physical refinement independently. |
| CorrQ3 (C51/C50) | GraphCover for physically conflicting accesses with distinct storage identities. End of one validity precedes the other beginning by hb in the allowed orientation. Import exact signature and prove realization link without fictitious identity. |
| CorrQ4 (C26) | GraphCover relates classified access steps to corresponding events. StepOrders alone cannot prove reverse observation/write coverage. |
| CtlAtomic, C29/C50 and OB-C19/20 | C22/C48 controllers, required atomic accesses and full §82 physical correspondence including exact ranges and validity. Q1–Q4 describe the roles identified in the reference reports. The associated checks import and verify the exact Lean signatures. |
| C52 | Conditional composition only after establishing C51, EventConsistent and applicable physical correspondence. OB-C24 remains a program soundness duty. |

Establish named encapsulated unsafe contracts for every permitted use (S1 §§1–6) without assuming current program safety. Outstanding B2/B3/B4/B7 and Specs 4/10/13 duties are explicit premises or exports. Defined contractual fail, trap, waiting and divergence are compatible with safety. UB never completes safe code. Nonactivation or absence of a successor alone proves no safety. B1.8 does not establish full S3 soundness before B8.

Abstract control adequacy can be parametric. Physical conclusions remain conditional on Specs 4/8/10/11/13 and targets. M1/M2 alone do not simulate the concrete machine, optimizer or physical atomics. Unspecified statics, representation types, external effect scope, external contexts and future suspension compatibility (A1) remain parameters. The limitations identified for `rLeaf`/`Atomic(4,4)` and `OneUnit` bound fragment proofs without changing the central witness. Establish exact physical range, alignment and identity. Distinguish redundant occurrences from distinct units. Retain C38 region and unit rules. Prove any normalization preserving semantically significant order or effects.

---

<a id="spec3-B"></a>

# Appendix B. Exported Requirements

This appendix gives an informative view of the single EX register at the date of validation. The register maintained outside `specs/` gives the current status of each entry.

**Inherited obligations.** This register presents framing §6 in English using Appendix C of B7. H denotes an inherited obligation, P a requirement of the language owner and C a design requirement. The letters here describe origin, independently of status. These criteria convey responsibilities and grant no permission or assumption. Neither the two additional B1 suggestions nor a possible mutex attempt create another EX identifier. Read the proposed EX-25 copy criteria with EX-20 and the EX-26 correspondence criteria with EX-19 and B1-R10.

**EX-09. Scope of reflection.** The original request concerned reflection as interface information. The per-function `@reflect` opt-in was withdrawn. DN001 revision 3 §§4.3 and 10 and DN002 revision 2 §§1, 10, 12, 16.1(9), 16.3–4, 17.10 and 18 record the distinction.

In the informative notation `body_of` can inspect available implementations transitively without an attribute. Unavailable bodies cause a compile-time error in that proposal. Inspection creates an implementation dependency. It confers no right to call private code. Check generated calls at the generation site. Spec 5 with Spec 13 addresses body availability and distribution. The original EX-09 recipients and open status remain. No reflection API is specified in S3.

| ID | Nature | Source | Criterion | Specs | Status |
| --- | --- | --- | --- | --- | --- |
| EX-01 | H | S1 §29, C9, OB-C07 | Separate Transferability and Shareability, structural eligibility and composition of resources and captures. Prove soundness apart from step legality. | 4 | Open |
| EX-02 | P, H for expressibility | Owner request, OB-C07, Charter §9 | Name the properties in generic constraints without body inspection. `[T: Transferable]` and `[T: Shareable]` remain illustrative. | 4,5,12 | Open |
| EX-03 | H + C | S1 §§64,79, O5/O8/O4, C6/C9 | Express actual dependencies in results, receivers, other parameters, captures and contexts. Check bodies and all anchor rules. The `in` clause remains hypothetical. | 4,6 | Open |
| EX-04 | P + C | Requested parallel-for, C51, OB-C24 | Prove a typed scoped task interface on a persistent physical pool with observation or synchronization on all required edges. | 4 | Open |
| EX-05 | C, H for anchors | S1 §§31–37,44,64,79, C9, OB-C07 | Prove required non-escape of captures and scoped objects, including errors, anchor constraints and composition. | 4 | Open |
| EX-06 | P + H for contracts | Owner request, S1 §§28,45,64, OB-C07 | Provide function types and signature compatibility conveying required contracts without implicit global rights. | 4 | Open |
| EX-07 | P | Manual dynamic dispatch, Burn | Express function tables and indirect calls with rights and types available through B4/B6 interfaces. | 4 | Open |
| EX-08 | P + C | Variadic arguments, Charter §§9–10 | Support homogeneous abstractions, design heterogeneous generic handling and respect C variadic ABI, order and transmission. | 4,5,10,11 | Open |
| EX-09 | P | Original reflection request, Charter §9 | Define scope, compatibility, contracts and metaprogramming subject to the withdrawal above. No frozen syntax or B4/B6 mechanism. | 4,5,9,12 | Open |
| EX-10 | P + C | Numeric operators, Charter §8 | Resolve extensibility, `a+b`, `a*2.0` and conversions without implicit rights. No overloading remains a working hypothesis. | 4,7 | Open |
| EX-11 | P | Requested `[F: Float]`, Charter §§8–9 | Design primitive families, properties, generic constraints, guaranteed operations, names and contracts. | 4,5,7,10 | Open |
| EX-12 | C + H for absence of ambient rights | S1 §§28,36,37,90, C19 | Account for required abstract-operation authorities explicitly or through checked transmission. Observation does not imply `MetaRight`. | 4,6 | Open |
| EX-13 | P + H for mechanism | S1 §§37,89 | Justify context handles by identity or generation, rights and validity. A handle alone grants no lifetime or access, including for Burn tensors. | 4,10 | Open |
| EX-14 | P + C | C1–8, C27–29, C47, C51 | Prove the scoped parallel-for protocol on persistent workers, publication, ECS/NNE data, all accesses and stack reuse. | 4,10 | Open |
| EX-15 | C, deferral approved | A1, Charter §5, OB-C07 | Suspension, captures, dependencies, resumption, possible migration, effects and specific cancellation. CF-T28–30. Spec 6 leads with 4, library 10 and realization 13. | 4,6,10,13 | Open |
| EX-16 | H | C22, C42, C51, OB-C08/28 | Enforce encapsulation of concurrent abstractions even for kernel successes. Justify recovery and actual accesses. | 4,10 | Open |
| EX-17 | H + C | S1 §82, Charter §§7,10, OB-C09/12 | Represent frames, temporaries, parameters and storage using physical conventions faithful to Spec 3. | 8,11,13 | Open |
| EX-18 | H | C10, OB-C10, S1 §§19,81 | Preserve authority, validity, conversions and provenance in external contexts, calls and interoperability. | 11 | Open |
| EX-19 | H | S1 §82, OB-C05/12/19/20/22/27/28, C50 | Justify physical coverage, order, validity, target atomics and RC11 comparison, projection and optimizations separately from abstract proofs. | 8,10,11,13 | Open |
| EX-20 | H + C | S1 §8, §§15–16, O4, §§81,86 | Prove type-level copy, move and validity including arenas and representations. Copy cannot duplicate exclusive rights. O4 applies to moves. | 4,8 | Open |
| EX-21 | C + H for anchoring | B4, S1 §64, OB-C07 | Express the complete signature summary and check bodies, effects and indirect calls. Extend body independence only with justification. | 4,6,9 | Open |
| EX-22 | C | B3/B4/B7, O7.3, C6.2, C51 | If adopted, a static completion duty with tracked exit facts and no invalid escape. No imposed linear type. | 4,6,10 | Decision pending |
| EX-23 | H | C39–42, C22, OB-C28 | Expose CAS safely with RMW success and readShared failure. Respect each branch’s annotation, rights and effect boundaries. | 4,10 | Open |
| EX-24 | C | Charter §6, B5, R3 | Express and verify error types, representation and composition in signatures under B5 without prematurely fixing their form. | 4,6 | Open |

---

<a id="spec3-C"></a>

# Appendix C. Examples and Counterexamples

These permanent cases illustrate the rules. Identify the first failing condition at the indicated level. Positive controls assume all other requirements. CF-T28–30 test compatibility only.

| Case | Source | Receiver and family | First discriminator | Positive control or contrast |
| --- | --- | --- | --- | --- |
| CF-T01 | S1 §41, O9, §84, path judgment. | B3 · F2 | A path reaching the common read leaves a leaf uninitialized. | Establish Init and the right on every incoming path or let the missing path leave before the read. |
| CF-T02 | S1 §41, O4.3, O9, §84, kernel. | B3 · F2 | Read an uninitialized part or move the incomplete whole. | Read or transfer only the established eligible part. |
| CF-T03 | S1 §§27,41,53, O4/O9, path judgment. | B3 · F2 | A branch consumes the value before the common read. | Re-establish it on every reaching path. |
| CF-T04 | S1 §25–27, O3/O12, graph. | B3 · F2 | A carried authority blocks an incompatible next-iteration use. | End it legally or carry a compatible invariant. |
| CF-T05 | S1 §§25–27,41, O9/O12, loop graph. | B2/B3 · F2 | Continue bypasses required reinitialization. | Reinitialize on each relevant backedge or avoid the read. |
| CF-T06 | S1 §25, O9/O12, §81. | B2/B3/B5 · F3 | An apparent last read precedes a selected deferred use. | Place the end after all such uses and supports. |
| CF-T07 | S1 §§26,43, O1/O3/O6/O7. | B4 · F4 | An active nested derivative blocks the requested leaf. | Use a disjoint leaf or restore the right by a legal end. |
| CF-T08 | S1 §§26,43,45,79, O3/O6.3/O7. | B4 · F4 | Infer restored exercise from early release of a parameter. | Check O3, the actual route and any longer commitment. |
| CF-T09 | S1 §43, O6.3, O7.4, §79, Q7. | B4 · F4 | Use a former origin relation as the current one after reanchoring. | Follow current links and separately enforce historical commitments. |
| CF-T10 | O1/O3/O6/O7, S1 §45. | B4 · F4 | A recursive invocation assumes an unavailable or duplicated right. | Yield actual derivatives at each entry and exit legally. |
| CF-T11 | S1 §§37,45,79, O4/O5/O7. | B4 · F5 | Reject every result dependent on its caller merely for that dependency. | Transfer and reanchor to an authorized surviving caller support. |
| CF-T12 | S1 §§37,45,79, O4/O5/O7. | B4 · F5 | A returned dependency reaches a dying local. | Use a surviving caller anchor and verify both orders and exit. |
| CF-T13 | S1 §35, O4.5, §87. | B4 · F5 | Forbid moving the owner solely because owned storage is pinned. | Move the owner with the pinned storage at its address and all O4 conditions met. |
| CF-T14 | S1 §35, O4.5, §87. | B4 · F5 | Move an in-place pinned source leaf. | Distinguish the stationary owned storage in CF-T13. |
| CF-T15 | S1 §§3,7,58, O6, OB-C09 for spawn. | B4/B5 · F6 | A later argument fails after earlier nested consumption. | Preserve that effect and withdraw only outstanding reservations. Compare a direct reservation. |
| CF-T16 | S1 §§25,41, O4/O9/O12, §81. | B2/B5 · F6 | Deferred use reads a consumed source. | Keep it available or exclude the action on that edge. |
| CF-T17 | Charter §6, O7/O12–O16, OB-C09. | B5 · F6 | An action tries to propagate failure out of cleanup. | Handle it locally and complete the remaining actions and exits legally. |
| CF-T18 | C16–C18,C22,C48–C49. | B5/B7 · F6/F10 | Treat grant abandonment or release as unlock. | Use C17 legally or classify C18 abandonment with its independent obligations. |
| CF-T19 | S1 §§31–37, O4/O5/O8, §79. | B6 · F7 | An escaping closure retains a dying local. | Invoke locally or transfer a properly anchored environment. |
| CF-T20 | OB-C07, C9. | B6 · F7 | Eligibility is available only from inspection of a hidden callable body. | Express it in the declared interface and check the body. |
| CF-T21 | C4/C5. | B7 · F8 | An access parameter covers a declared launch source before consumption. | Use disjoint eligible transmission and check again at yield. |
| CF-T22 | C5, O4, OB-C09. | B7 · F8 | Moving X before owned H removes the second source right. | Test H then X under the actual providers and R2 projection. |
| CF-T23 | C6/C7/C9, O7. | B7 · F9 | An outstanding child right covers a dying local at exit. | Discharge the right and order uses or allow an independent child to survive. |
| CF-T24 | C32,C43–C47,C51. | B7 · F10 | A logical release lacks the required inter-context order. | Order the actual loss before the conflicting access. |
| CF-T25 | C6–C8,C46–C47,C51. | B7 · F9/F10 | Joining an intermediate delegate misses a surviving relevant user. | Order all relevant delegated uses before restitution. |
| CF-T26 | S1 §§13,17,83, C27–C29,C50–C51. | B7 · F10 | Fresh identity reuses bytes without lifetime order. | Establish the required validity and access chains across reuse. |
| CF-T27 | C5,C27–C29,C47,C51. | B7 · F8/F10 | Construction is not ordered before a remote user. | Order construction before publication and every required access. |
| CF-T28 | S1 §43, C43, C51, future mechanism. | EX-15 · F14 | Inactive computation retains Modify during incompatible reuse. | Respect the restriction or restore the right lawfully before reuse. |
| CF-T29 | O7/O12/O15/O16, C51. | EX-15 · F14 | A pin or external obligation is lost during inactivity. | Preserve it until real completion evidence, legal O16 and end. |
| CF-T30 | C3/C9/C43–C51, OB-C07/24. | EX-15 · F14 | Resume in another context based on worker identity alone. | A future protocol must justify transfer, anchoring, eligibility, order and revalidation. |
| CF-T31 | C5, OB-C09, S1 §58. | B7 · F11 | Observe a request before construction and forget the acquired reservations. | If still abandonable withdraw them. After commitment defer local observation. |
| CF-T32 | C5, O4/O7/O12, OB-C09. | B7 · F11 | Cancel after a source was consumed and expose partial failure. | Protect the composite and account for the actual published outcome. |
| CF-T33 | O7/O12/O15/O16, C7, OB-C09. | B7 · F11 | Restart cleanup or drop the remaining pin when signaled. | Preserve reason, cursor, resources and actual nested work. |
| CF-T34 | C6/C7,C45–C47,C51. | B7 · F11 | Cancel a parent and assume descendant activity has ceased. | Signal lawfully and account for all relevant users, allowing independent survivors. |
| CF-T35 | C8,C16,C26,C45. | B7 · F11 | Treat cancellation as enabling a blocked acquire. | Preserve the wait or use a specified interruptible protocol. |
| CF-T36 | C18,C48–C49,C51. | B7 · F10 | Recover without the former holder’s required order. | Separate C18.1 illegality, unordered recovery and a genuinely ordered recovery. |
| CF-T37 | S1 §§3,7,58, O6, Charter §4.1. | B1/B5 · F6 | Ordinary stack exhaustion fabricates entry, runtime rejection or unsafe access. | Trap globally before danger. Contrast successful reservation and legal entry. |
| CF-T38 | C4/C5, OB-C09. | B5/B7 · F8 | Creation resources are unavailable after preparation effects. | Preserve effects and restore as required before commitment. Contrast successful launch. |
| CF-T39 | O7.3,O15/O16,C7. | B3/B5 · F6 | Error exit crosses a pin on dying storage. | Establish ExternalDone and legally unpin first. |
| CF-T40 | O7.4, C6, C46, B4 signature summary. | B4/B7 · F5/F9 | A child survives a call with a legally reanchored but unannounced right. | Declare it and delay caller reuse through actual end and required order. |
| CF-T41 | C3/C4/C6,C14–C15, O4/O5/O8, §44. | B7 · F9 | Age of a semantic pool worker alone is used to infer availability. | Check direct transmission and the posted route separately under R1-M. Compare a properly parented fresh context. |
| CF-T42 | C1–C8,C27–C29,C47,C51. | B7, EX-14 · F9 | Physical worker identity stands in for semantic authority. | Use fresh semantic contexts with actual transmission on the same physical pool. |
| CF-T43 | S1 §45,I1,O4,O6. | B4 · F5 | Replacement x = f(x) delivers onto initialized or overlapping storage. | Use a separate destination, revalidate x and perform the legal replacement. |
| CF-T44 | S1 §§28,90, O6, OB-C07 for eligibility. | B4/B6 · F7 | An indirect call uses an undisclosed global requirement. | Publish and actually transmit the right, including any captured dependency. |
| CF-T45 | S1 §§28,36,37,90,C19. | B1/B4, EX-10/12/13 · F5 | A handle operator assumes context or administrative rights. | Pass them legally or form a passive expression with no such access. |
| CF-T46 | C8,C16,C26–C29. | B1/B7 · F11 | A live join target or lock contention is misclassified or polls disappear. | Preserve the legal wait and cover every attempt. |
| CF-T47 | S1 §43, O1/O3/O8/O6.3. | B4 · F4 | The original Q7 example fails O6.3 at entry. | In the corrected example release the partial blocker. Disjoint use succeeds while covered use fails. |
| CF-T48 | O12.1–O12.3 and other preconditions, C27. | B2/B3 · F2 | Loop reuse meets a blocking descendant or surviving anchor. | End blockers legally and check actual reset or structural close. |
| CF-T49 | C6,C46,C51. | B3/B4/B7, EX-22 · F9 | Abandon a dependent task handle without completion evidence. | Use scoped observation or the conditional H1–H5 protocol. EX-22 remains pending. |
| CF-T50 | S1 §25,O12,C27–C29,C51. | B3 · F3 | Equate two placements despite changed legality or validity events. | Use the designated one or establish a permitted refinement. |
| CF-T51 | C39–C42,C22. | B7, EX-23 · F10 | A failed CAS writes or carries release or acq_rel failure order. | Use legal C37 failure and separately valid RMW success. |
| CF-T52 | S1 §64,O5/O8/O4, §44. | B4 · F5 | A receiver or third party gains a hidden or too-low dependency. | Check result-frame height and declare the actual surviving effect. Distinguish O5 and O8. |
| CF-T53 | S1 §19,O12,O7,§82,C27,C51. | B2/B3 · F3/F10 | Overlay storage while the old identity remains valid. | End the kind of storage actually allocated and establish physical reuse order. |
| CF-T54 | S1 §§43–44,49–57, O3, static analysis. | B3 · F2 | Choose a favorable incoming right after a join. | Dispose of blockers on each edge or establish compatible common roles. |
| CF-T55 | S1 §§45,51, O6/O7. | B4 · F4 | The caller retains an active copy after yield. | Yield the fresh reborrow exclusively and track the source under §43. |
| CF-T56 | S1 §45, O6.1. | B4 · F4 | Reject a derivative only because it was created in an earlier frame. | Check current caller holding and all O6 and convention conditions. |
| CF-T57 | O7.4, §79. | B4 · F5 | Skip a surviving active origin held by a usable place. | Stop at that first eligible origin. Compare A806(iii′). |
| CF-T58 | S1 §§28,90, O6. | B4 · F4 | A callee accesses a global by name alone. | Obtain the lawful route from the base through actual transmission. |
| CF-T59 | S1 §45, O4. | B4 · F5 | Deliver to initialized or shape-incompatible storage. | Use a disjoint caller destination without Init, matching ordered shape and real exercise. |
| CF-T60 | C5, OB-C09. | B7/B5 · F8/F11 | Observe cancellation after private creation but before the first transfer. | The protected interval already applies. Record the request without exposing a fictitious child. |
| CF-T61 | S1 §§28,39,47, C6–C8,C46–C51, B1/B5, Spec 9. | B1/B5/B7 · F11 | Treat entry return as an exit of the base while a child lives. | Return to boot, account for duties and live contexts, then apply NormalTerminal. |

<a id="spec3-C1"></a>

## C.1. Cross-specification cases

**Inherited obligations.** Under A8 and framing §§7.1, 7.4 and 9.2, retain these 33 cases as a separate permanent family. The original identifiers are local to the two passes, with HC-01–14 in the first and A-1–3, B-01–14, C-NNE and C-ECS in the second. The controls assume the other preconditions of the cited clauses. For a positive, waiting or terminal case the contrast identifies which different outcome would be wrong. Check the first discriminator at the stated layer. Treat additional variants in the same row as contrasts within that case.

**Evidence and outstanding obligations.** Read each row with the matching scope in [D.8](#spec3-D8). T01–T15 identify projections of external theorems. Eval denotes a kernel evaluation. Read denotes a clause review with any local finite calculations. None certifies the complete S3 judgment. This family leaves CF-T01–61 and the historical 133-entry B7 index unchanged.

| Case | Source clauses | Setup and first discriminator | Positive control or required contrast | Evidence |
|---|---|---|---|---|
| HC-01 | S1 §§43,62 · C12–18,C21–22,C48–49 · B7.19–21 | Acquire with an empty protected footprint, a real control unit and no retained borrow of the mutex. C18.2 can pass with the recorded grant active. B7.21 excludes recovery there, before a second acquisition. | Under a contract permitting abandonment, end the grant legally, retain its inactive record, exclude interference, meet C18 and publish availability by release. Check the subsequent acquire. Ordinary C17 is a separate route. | T01–T05 |
| HC-02 | S1 §§63.5,72–75 · C6,C24,C51 · B4.6,B5.3.3 | With an admissible external contract, move a complete result P into a distinct, usable, uninitialized caller destination D. A pin on P blocks O4 at §63.5. | Pin only D before deriving r. Deliver in place by the final O4 under r and exit by O7. D becomes Init and stays pinned. Discharge every pin before ending its storage. | T06–T07 |
| HC-03 | C7–8,C28,C32.3,C47 · B1.3,B7.11–12,B7.39 H5 | An unknown target rejects. An actual live target disables the request. Reusing an already consumed handle fails its receiver contract before another library call. | After real completion, let two live observers with lawful knowledge each succeed by C8. Repeat for the first observer. Each success has its own completion edge. Derive no mutual order from the shared predecessor alone. | Read |
| HC-04 | S1 §§44,63–64,69 · B3.5.1,B3.5.5 steps 1,5,B3.5.6 | Take exactly corresponding single-leaf units with individual ends. Keep the occurrence opened by O5(D,a) on uninitialized D needed while O4 carries the open source occurrence to D. Formation fails at the ambiguous role map even if the kernel permits the transfer. | If permitted, attach the real dependency to the source before transport or to D after transport. Keep an independent role of intermediate rank to expose order. Check one end of the resulting unit. | T08–T09 |
| HC-05 | S1 §§43,66 · C8,C37–43,C51 · B1.4.6–8,B1.8,B7.1,B8.4 | The child still holds Modify on x. In D(P), a typed flag observation can select the parent read before the child acts. The parent lacks exercise at O9.2 even on the expected flag value. | Use the flag to attempt C8 on the known identity. Wait while live. Read only on success with an independently established absence of retained descendants, holders and other obstacles. | Read |
| HC-06 | S1 §§43,62,66–67 · C28,C32,C43–47,C51 · B7.26–29,B8.4 | Child writes w, publishes release p, then loses the last incompatible capability l. Parent acquire a reads p before access r. Even with exercise restored before r, hb(w,r) need not give hb(l,r). The publication misses the loss. | Order w, l, p and retain the actual synchronization from p to a before r. Check both relations. With relaxed a and no other edge both can fail. | Read |
| HC-07 | C31–34,C40,C48–49 · B7.21–29 | After the ordered loss and release of HC-06, let acquire read a third party’s intervening same-value plain relaxed store. The release sequence breaks. A new release by that party without incoming order also fails to carry the loss. | Use a contiguous successful relaxed RMW reading the immediate predecessor on the same atomic unit. Check the actual read source and synchronization from the original release. | Read |
| HC-08 | S1 §68 · C35–42 · B1.4.6–8,B7.22 | An RMW over {a,b} with a Atomic and b Synchronized fails C39. Even on {a}, a CAS failure order of release fails statically, including on an observed successful run. | Use the singleton {a} with relaxed success and acquire failure under C40. Check a failed read without modification and a successful relaxed RMW separately. A compliant composite store has its own protocol. | Read |
| HC-09 | S1 §§43,62,66–67 · C7–8,C44–47 · B3.5.5,B5.6.1,B7.11–12 | Register an errdefer holding e on x, then a later defer modifying x. On Ordinary, ending e early still leaves a child reader d blocking Modify. On Error the selected use of e also matters. Mere release by the child can leave order missing. | Register modification first, error reader second and mandatory completion observation last. Run the observation first with supports live. Establish actual loss of d and no delegation. On Error read and end e, on Ordinary end e at the first eligible frontier, then modify. | Read |
| HC-10 | S1 §§44,62.3–4,64,73.4 · C6–8 · B4.6,B5.6.4,B6.17.5,B7.39 H1–H5 | Under the minimum handle protocol, a surviving diagnostic dependent on the task borrow already violates H2. In a separate kernel trace, reanchoring to d0 held by h and successful C8 still leave O3(d0) blocked by that diagnostic. | Produce an independent diagnostic and end its temporary supports. Complete, observe, obtain effective Modify on h, release d0 with its witness and end the receiver legally. | Read |
| HC-11 | S1 §§43,63,72 · C5,C47 · B5.8,B6.15.2,B7.3–8,B7.16–18 | Two independent moves are planned. If the second destination cannot be guaranteed writable, B7.4 admission fails before the first move. A late ordinary failure after consumption is no allowed fallback. | Detect shortage before commitment, retain acquired effects and release owed reservations in reverse order. With capacity guaranteed, record a cancellation request between transfers, finish the protected launch, publish once and observe at a legal point. | Read |
| HC-12 | S1 §§45,63,73 · C6,C26–29 · B1-D01,B4.6,B5.3.3,B5.9,B8.2.2 | Deliver a complete error by final O4. A global terminal stop before O7 preserves delivery and prevents return. Neither rollback nor a local cancellation test at the cut is justified. | Without the stop, perform legal O7 and resume with the error. A stop before O4 has no delivery. A finite analysis cut after O4 can still have a continuation. | Read |
| HC-13 | S1 §§40,70,82–83 · C28–30,C44–46,C50–51 · B2-R09,B7.23–29,B8.3 | Two distinct abstract identities use the same bytes across contexts. Even without a conflicting pair on the same leaf, abstract succession alone fails to justify LifetimeOrdered. | End the first lifetime effectively before completion. Observe by successful C8 before the next lifetime and use the new provenance, or establish equivalent provider synchronization. | Read |
| HC-14 | S1 §§63,66,82 · C5,C7–8,C27–29,C47,C51 · B1.8,B1-R09,B3.12.1 L6,B7.23–29,B8.3–4 | Transmit a nonempty ordinary leaf by value. Publishing before construction already violates C5/C47. In a separate proof mutation, erasing only V breaks preservation. A cut after construction and before publication still needs a producer. | For the same program, parameters, identities and mapping, justify HXfer, construction before publication, start, read of the same value, end, completion and join. Establish stability under an independent operation on z. | Read |
| A-1 | S1 §§43–44,63 · B3.5.1–6,B4.5.2 | For an eligible partial container U, establish U.a at rank 1, create independent alias t at rank 2, then move U.a to U.b. Reopening U at rank 3 or rejecting solely because U contains both positions gives the wrong plan. | Keep U open at rank 1. Branch to use both or to drop both demands. On the latter edge the common frontier gives O3(t) before O12(U). Confirm the other branch can read b and use t. | Read |
| A-2 | S1 §§69–71 · B2,B3.5.1,B3.5.5 | O14 can put the root of q under a usable Uninit owner p. A designated individual O12(p) that would kill owned storage fails the permission check. Arbitrary postponement is unavailable. | Under the provider contract, write and read q through a valid route. With no remaining blockers perform required O13(q), initialize p and justify its own end. Preserve structural ends where applicable. | Eval |
| A-3 | S1 §§63.4,73.4 · C5,C7 · B7.3–5,B7.33 | Repeat B-05 with a retained active derivative of empty footprint whose current origin chain reaches a root of carried storage H. The earlier leaf test passes. The corrected creator check fails on the projected post-yield state even though the child could write H in a kernel trace. | Release the derivative legally before preparation and show there is no other obstacle. In a separate kernel extension after creation, releasing it permits termination that was previously refused. | T11 |
| B-01 | S1 §§43,60,65,72 · B4.4–5,B6.3.2,B6.6–7 | In a mutating call on E, keep q observing a receiver leaf for use after recursion. An Observe reservation can succeed. After its release q still blocks the new whole-receiver O1 Modify before the second O6. | Complete q’s last use and designated O3 first. Replace through the parameter, check O6.3 with the suspended frame, exercise the stored capture in the nested call and verify Whole on each return. | T10 |
| B-02 | S1 §§44–45,63.6–7,73 · B4.6,B6.9–10 | A callee result buffer P holds a borrow rooted in a true local of the exiting frame. With no earlier region end, transfer to distinct caller D fails the resulting holder and anchor check at O4 before O7. | Derive the stored observation from an appropriate caller parameter. Deliver under r, exit by O7, then read via the surviving borrow. Release it before modifying the resource. | T12 |
| B-03 | S1 §§43,62–65,73 · B3.2,B6.5,B6.10 | A returned view v descends from h stored in E and covers external X only. O4(E,F) can move the holder. A permitted explicit O3(h) with F’s witness fails while v remains active. | End the view and its dependencies first, then release h through F under the residual representation contract. An external derivative covering E itself can instead block O4.4 earlier. | T13 |
| B-04 | S1 §63 · B5.4–6,B6.3.2,B6.7–8 | After extracting a required field in a nonconsuming call, a failed replacement cannot return an incomplete receiver even on Error. In the consuming variant a second invocation lacks an Init source after the first consumption. | Repair on the error edge or acquire the replacement first. For a second consuming call construct a fresh instance, preserving residual duties under B5.6.4 T1. A failure before consumption can leave the original available. | Read |
| B-05 | S1 §63.4 · C4–5,C7 · B6.8,B6.15,B7.2–5,B7.16–18,B7.33 | Move E owning H by C5. A creator frame retains a covering derivative of H for later use. The source footprint test alone misses it. Projected post-yield R1-M blocks admission before publication. | Finish the use and release the derivative before preparation. Check R2, transfers, yields and publication with no remaining route. Keep the creator witness distinct and honor any consuming duty even under cancellation. | T11 |
| B-06 | S1 §§63,66–67 · B2.5–6,B3.3,B3.5–6 | Initialize only P.a before a pre-test loop. Immediate false and continue followed by false reach O4(P,D) without Init on b. O4.3 fails even if the break edge wrote b. | Write b on every incomplete exit or return an independent alternative there. On break after b, close iteration and loop without progression. On continue run iteration cleanup and O13 before progression. | Read |
| B-07 | S1 §66 · C8 · B1.3–4,B1-D01,B2.4–6,B5.9 | One branch initializes b. On the other, disabled C8 on a live target can later succeed, exposing O9(b) without Init. A read before an infinite loop also fails at that read. | Initialize b after success and before the join point. Compare genuine divergence and a defined trap before the join point. Only their actual prefixes count. | Read |
| B-08 | S1 §§62,64,69 · B3.5.1–6,B5.6.1 | In each iteration O5(W,aᵢ) opens an occurrence of an individually endable nonowner W. O10 and a read follow. O3(aᵢ) before a pending deferred use of W conflicts with demand or the live dependency. | Run the last use, then O12(W) before O3(aᵢ). Let the next iteration open a fresh occurrence. For a skipped errdefer on Ordinary the frontier can precede the first body. On Error preserve its use. | Read |
| B-09 | B3.2,B3.5.5–6 | At a real join with justified common ranks x < y < z and only x before z required, predecessor-dependent selection violates placement. Opposite dependencies between distinct end requests cause formation failure. | With simultaneous demands and only x preceding z, select y, then x, then z from available roles on both incoming histories. Keep an unmerged role’s rank on mere traversal. | Read |
| B-10 | B5.4–6,B6.3–4,B6.8 | A nested production has already moved a duty into preparation storage. A reservation remains when the next operand fails. The unfinished defer is unavailable and passive closure fails EndAdmissible. | Establish a cleanup carrier before commitment. Keep the nested consumption, prepare the outcome, withdraw exactly the outstanding reservations in reverse acquisition order and end or lawfully transfer the residue. | Read |
| B-11 | S1 §§56,76–78 · B4.4,B6.14 | Burn dispatch with a checked index and equal signatures can still pair GPU code with CPU state. Designation fails. A stale generation fails resolution. A valid handle alone cannot supply the administrative MetaRight. | Resolve a current CPU pair, preserve the binding through operand evaluation, provide the required access through every holder, check O6, administration and delivery by O4 then O7. | Read |
| B-12 | S1 §§62,64,69,76–78,86 · B4.7,B5.6.1,B5.6.5,B6.14 | With valid O17, issue nonempty storage by O18 into distinct B and attach diagnostic D to g by O5. Early O19 fails §78.2. Trying O3(g) first with Modify on B still fails because D remains usable and requires the anchor (§62.3). The holding-place exception of §62.4 does not extend to D. | Produce an autonomous diagnostic, end the old D, legally end B by O12 and check MetaRight and nested entries before O19. Register deferred actions in reverse execution order with live supports. | Read |
| B-13 | S1 I5, §§69–70,73–78,86 · B5.6 | Pin an owned storage leaf before deriving internal. Assume address stability only, no conflicting use and no covering issuance. The pin alone does not block an otherwise legal O19 and survives it. After real administrative closure O13 fails §70.4. | Establish K.ExternalDone and obtain exercise for each O16, remove all pins, then free legally. Do not assume direct exercise of a root suspended by internal. | Read |
| B-14 | S1 §§70–71,83 · C27–29,C46–47,C50–51 · B2.1,B2.8,B7.26–29 | After legal O13 in A, O14 in B gives a fresh identity over the same bytes. Disjoint abstract lives and valid provider contracts alone do not establish LifetimeOrdered across contexts. | Order the effective end before complete(A), successful C8 by B, fresh birth, construction and access via the new provenance. Do not reuse the former typed route. | Read |
| C-NNE | S1 O1–3 · C4,C7–8,C46–47,C50–51 · B7.3–12,B7.26–29,B7.34–35 · framing §7.4 | Split five output leaves into blocks [0,2), [2,4), [4,5). An overlapping ordinary accumulator fails at split or preparation. A third failed admission after two successes leaves two actual children to drain, never three. | Use separate output, sum and status slots. Observe X=[1,2,3,4,5], write twice each input, complete and observe every success, release retained derivatives, then reduce only on three complete successes. Expect Y=[2,4,6,8,10] and sums 6,14,10 giving 30. | T14–T15 |
| C-ECS | S1 O2.3 · C4,C7–8,C35–42,C46–47,C50–51 · B7.26–29,B7.34–35 · framing §7.4 | For the same three row blocks, four flags per ordinary word give word sets {0},{0},{1}. O2.3 fails despite disjoint rows. Omitting the word fails the required entry access or the first undeclared exercise. | Use private masks and bounded private logs. Add V=[1,2,3,4,5] to zero P. After ordered return reduce 0011 and 1100 to 1111, with 0001 in the second word. Resolve identities and generations again before each structural command. | Read |
