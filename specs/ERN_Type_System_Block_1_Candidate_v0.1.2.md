# ERN Type System · Block 1 · Types, values and operations on places

**Working candidate v0.1.2 · 2 January 2027 · Awaiting owner validation.** This text is supplied for comparison. Only stabilized clauses expressly designated for authorized reference work may be used for encoding. Placement in `specs/` on the Specification 4 reference branch confers no validation, freeze or permission to merge.

The references in this text are to the ERN Language Charter v0, Memory Model v0.1 (S1), Concurrency Model v0.1 (S2) and Control Flow v0.1 (S3). Bare O-numbers denote S1 operations. C-numbers denote S2 rules or operations. B-numbers denote S3 clauses. TS-numbers identify clauses of this candidate. The examples use illustrative source notation. They specify judgments under the stated assumptions without prescribing a grammar.

## Scope and types

### TS-001 · Scope and force of a judgment

The type checker shall establish each required condition at its proper boundary. Distinguish formation and type identity, ordered shape, intrinsic validity of a value, initialization of a place, representation of the value and its access, and the right to perform this operation now. No one of these tests discharges the others. A value has no intrinsic identity under S1 §8. Declaration identity, resource identity and storage identity have their respective contracts.

This block specifies local judgments. S1 determines storage and authority effects, S2 determines concurrent use, and S3 determines evaluation, placement, path checking and control flow. Every applicable condition of those specifications continues to apply. A declared permission admits a candidate operation to the corresponding checks. A failed justification precludes acceptance on that basis. A negative defined test, a legal recoverable failure, an illegal request and an unavailable proof are distinct outcomes. A representation unable to express a legal case cannot supply evidence for that case or introduce a source restriction.

For each required contrast in this text, establish the common prefix up to the first discriminating check and supply the positive case reaching that check under the other assumptions. Use declaration evidence for declaration checks, actual effects for execution claims and quantified arguments for contract laws. Do not infer acceptance of a complete call, path or concurrent execution from a local result.

### TS-002 · Formation and identity

For each type occurrence, resolve the constructor, the kinds and order of its arguments and its declared requirements. Check arity, constant domains and applicable constraints. Expand transparent synonyms. Two nominal applications are equal exactly when they resolve to the same declaration with equal arguments in corresponding positions. Compare other constructors by constructor and ordered arguments, including any modes, extents and contract parameters belonging to the constructor. Compare constant arguments by their resolved typed values. Specification 5 supplies their computation. An alias cycle without a defining constructor determines no type.

In separate declarations, `type Meters = f32` denotes `f32`, whereas `struct Meters { value: f32 }` has a distinct nominal type. A separately declared `Seconds` of identical shape cannot replace that `Meters` in a direct transfer. Even for the same nominal type a representation that permutes unequal subtrees fails the shape check. A legal weakening of authority does not identify `*mut T` with `*T`.

### TS-003 · Scalar domains

The boolean domain consists of `false` and `true`. For widths n of 8, 16, 32 and 64 respectively, `u8`, `u16`, `u32` and `u64` have domain 0 through 2ⁿ − 1. At the same respective widths `i8`, `i16`, `i32` and `i64` have domain −2ⁿ⁻¹ through 2ⁿ⁻¹ − 1. The target contract supplies the widths of `usize` and `isize`, with respectively the unsigned and signed bounds at those widths. Equal widths do not identify distinct constructors. In particular 255 belongs to `u8` and 256 does not. No conversion or overflow behavior follows from this example.

`f16`, `f32` and `f64` have distinct domains. An implementation shall supply each applicable domain and the admitted operations. Specification 7 owns the numerical rules, including special values, rounding and conversion. Specifications 7 and 8 supply the relevant target constraints. A spare code for an aggregate representation does not extend a scalar domain. Ordinary self-contained scalar values admit ordinary copy and implicit end and carry no resource duty of their own.

### TS-004 · Values, impossible results and type parameters

`void` has one trivial value `{}` of physical size zero. `never` has no value. A channel with no result supplies no operand. Neither a missing result nor a failed evaluation constructs `never`. Divergence retains the effects of its prefix. A claim that a case has no value requires the corresponding empty-domain argument. It cannot rest on an empty observation domain or a missing successor of a legal request.

A compile-time value of type `type` denotes a formed type. A parameter `T` declared only by `[T: type]` is abstract. Check a generic body against the guarantees available at its definition. This bound alone grants neither duplication nor abandonment of a value of `T`. A body that loses its last such value without establishing a permitted end or transfer fails at its definition. A signature constraint supplies only its stated guarantees. No runtime representation for a universal type or value of a trait follows.

### TS-005 · Arrays, views and pointer types

`[N]T` is the ordered product of N elements of type `T` for an admissible nonnegative constant length. A parameterized length must satisfy the same condition for each instance. Length contributes to identity even if no element occupies bytes. An array of length zero has no element. Index N is outside the array. Capacity initializes nothing.

`[]T` denotes a sequence whose length and element correspondence are carried by the access. It occurs as a parameter or through a pointer. A field `items: []T` has no by-value formation here. `items: *[]T` uses a pointer field. The access determines the mode of the view. Equal lengths do not authorize a bulk copy.

`*T` and `*mut T` denote non-null access for observation and modification respectively, including access to a sequence. A complete stored pointer requires its representation and corresponding authority. The pointer place differs from its target. Absence can be represented by the absent alternative of `?*T`. A passive residue cannot be exercised as a pointer.

### TS-006 · Products and alternatives

A structure and an enumeration are nominal constructors which may take parameters. Their selectable fields and alternatives shall be unambiguous. A complete product supplies each ordered field with its required resources. A complete sum selects exactly one declared alternative and supplies its required ordered payload. Each component must be intrinsically valid and the applicable declared invariants must hold. An invariant cannot justify an invalid discriminant or a missing origin. Visibility does not erase private components.

`?T` abbreviates `Option[T]` with alternatives `::None` and `::Some(t)`. `E!T` abbreviates `Result[T, E]` with alternatives `::Ok(t)` and `::Err(e)`. The alternatives remain distinct when their payload types agree. No null value is introduced. `?never` has only the absent value. This clause defines alternative domains. Contextual injections, guards, error composition and calls require the separate interface and control rules. No extension of `try` follows.

`Cell`, `Atomic`, `Box`, containers, raw pointer abstractions and handles require their own contracts. Unions and SIMD vectors lie outside this catalogue, with Specifications 11 and 7 respectively. This block does not select an ABI or final spelling.

### TS-007 · Ordered parts and materialization

For each resolved form materialized in a place, supply a finite ordered tree of in-place parts and the projection contract of every path. Preserve composite nodes, field subtrees, array index order, leaf classes and domains, access conditions, ownership links and dependency points. Separately owned storage has its own root. Opaque descriptions are admissible only to the extent that the required client correspondences remain justifiable. Offsets, padding and physical arrangement do not replace this tree.

Expansion of components physically contained in the form must terminate. A direct unreduced recursive field fails this requirement. An indirection with finite representation may stop the expansion. Consumption of a field does not renumber other paths. Keep a traceable logical position for a byte-free part carrying state or a duty. If an empty array requires a position for the array itself, that position stands for no element. Distinguish zero byte size from an empty authority footprint. Neither fact excuses checking what actually ends.

## Values, variants and local operations

### TS-008 · Raw inspection and typed validity

Raw inspection may precede the formation of a typed value only within the domain of an operation permitting that inspection. Establish initialization of every byte read, bounds, alignment, provenance, authority and concurrent access conditions. Unaligned access requires an applicable dedicated contract. Establish decoding and the intrinsic domain before delivering typed data. Establish declared invariants separately and restore each lost guarantee before any use requiring it. These obligations apply to the relevant base and representation even for zero size or empty access. This clause settles no integer-to-pointer conversion. S1 §19 leaves that question open.

With equal initialization and permissions, a valid encoded tag may decode. An invalid tag must fail typed formation. Where provided, a defined validation error occurs at this boundary. It cannot deliver a typed value and add a control branch for an invalid tag. Withhold initialization in a separate ordinary read and S1 §66.1 blocks that read. Reuse of an address with the same bits does not restore old provenance. Raw storage, a typed `u8` leaf and an atomic observation unit are distinct contracts.

### TS-009 · Alternative representation and partial values

The active alternative determines program projections. No inactive payload may be used as data or as an access. Inactive positions carry no installed payload authority, ownership or active duty. Structural authority over their storage may persist. A change of alternative must first account for every old carrier by lawful end or transfer. Retain the effects of incomplete prefixes. Extracting a payload leaves a partial value. Its tag does not restore the payload or construct the absent alternative. A possibly failing guard cannot consume a payload still needed on a continuation.

For a fixed-shape representation with separate positions, fix positions per resolved form including its arguments, independently of the current tag. Establish the tag and all required positions. Omit an impossible payload only on proof of uninhabitedness for that form. S3 B5.2.2 and S1 §63.3 require every source leaf for a whole O4 to be `Init`, including inactive positions. With all other checks satisfied, a valid filled sum transfers. Leaving one such position `Uninit` prevents the transfer.

The representation supplier shall justify lawful production of every filler in its existing domain. Examples include an admitted scalar zero, a valid passive pointer code without an invented origin or authority, and a valid neutral phase that discharges nothing. An extra code admitted for the same leaf type would also enter that type's ordinary domain. Restricting projections cannot repair this. Do not fabricate an opaque identity. A representation without the required filler cannot cover that instance.

Filling is never a guarantee required of a type parameter. `fn none[T: type]() -> ?T { return ::None; }` forms the absent value unconditionally with respect to `T`. `?never` needs no payload slot in this scheme. `?f32` may use the same valid zero at the payload position of `::None` and `::Some(0)`. Their tags differ.

### TS-010 · Physical realization of alternatives

Under a representation requiring disjoint positive ranges for distinct leaves of one allocation, the separate positions contribute additively to storage, with tag, alignment and padding accounted for separately. This establishes no physical overlap and mandates no ABI. A compact representation sharing space among alternatives requires a distinct correspondence under Specification 8. Prove mutual exclusion, all transfer and projection results, unobservability of fillers and absence of reactivation. For a varying shape, justify the transfer correspondence and prepared destination for every alternative. Elimination of physical filler writes requires preservation of effects and observable events under Specifications 8 and 13.

### TS-011 · Local evaluation and access

For every local operation specify ordered operands, domain, defined tests, class of each outcome, result and effects. Perform required defined checks before the potentially illegal request. Preserve the means of access through each projection. Establish its path, bound and current exercisability at each use.

`EvalLocal` may supply admitted self-contained data or a justified designation with no hidden responsibility. A result requiring a place, stored rights or a responsibility must use `EvalInto` and the actual operations needed to establish it. Pure computation creates no authority. An ordinary read requires O9. A nonordinary leaf requires the operation and discipline applicable to it, including in evaluation effects. Its scalar payload grants no ordinary access to the cell. For every write check the declared destination, arity, domain and affected resources. A proof about operand types does not discharge those checks.

### TS-012 · Outcomes and opaque identities

Apply S3 B1.1 and B1.4–8, including IF-01 through IF-05. Classify each formed request independently of its observation. A conditional result may depend on that observation. For every structurally admissible observation of each enabled legal `ok` request, supply a successor in the declared success relation. Supply a nonempty observation domain, using a singleton where appropriate for a nonobserving operation. Justify `fail` by its own outcome contract. Neither frame exit nor context termination can have class `fail`. Keep the effects of the actual prefix on every exit. Each new context identity must be globally fresh.

Keep each identity obtained from C4, C5 or O15 opaque within its sort. Where the contract permits, two such identities of the same sort can be compared for equality. Reject comparison across sorts, synthesis from numbers, conversion to numbers and reliance on allocation order. Equality supplies no copy permission, authority or synchronization.

### TS-013 · Local operator key

For a binary operator in the bounded operator exception, there may be at most one entry for the operator and the exact ordered pair of resolved operand types. The pair may combine a nominal type and a scalar type. For a declared structure Vec3, the products of Vec3 by f32 and of Vec3 by Vec3 use two distinct keys. Reversing two distinct operand types gives a different key. Two entries for the same key conflict. Transparent aliases cannot create another key. Named functions admit no overloading. The interface rules must establish uniqueness across the applicable declarations. This clause does not supply their module composition or introduce conversions.

## Storage units and correspondence

### TS-014 · Unit boundaries and names

Retain S3 B2.1.3–5, B2.2–4 and B2.8.3. Keep the `FrameStorage` installed directly at O6 or by the applicable context entry. Use one unit for each materialized nested scope and each materialized evaluation region. Do not create a frame per scope or a root per variable or temporary. A region without a unit needs no O14 for that region. Activation, binding and storage identities remain distinct.

Resolve the `Layout` schema before judgment. Associate its identity, optional unit and ends with the prescribed departure and position pairs. Keep dynamic occurrences distinct. For each `UnitDecl` supply its provider, owner, ordered `UnitShape` and part names in `parts`. Use one root at index zero, an earlier parent for each nonroot node, the actual kind of each node, and the declared sibling order. Prove a bijection of structural positions with part paths, preserved under child traversal and transfer correspondence. Give each internal name a unique valid position. Independent bindings cannot alias by construction. A genuine alias needs its path and authority.

For example, number a unit, `x`, `x.a`, `x.z` and `y` from 0 to 4, with both fields under `x` and the two bindings under the root. At base b, a byte-free duty of `x.z` stays at b+3 when `x.a` is moved. A new allocated occurrence requires a fresh base. The root count alone proves neither typing of the names nor placement of ends.

### TS-015 · Provider and owner

For each storage operation the provider shall establish the required availability, capacity, identity freshness, deallocation compatibility, physical effects and actual budget. A count of logical positions does not establish physical capacity. For O14 require an initialized provider and a usable owner with the required modification access. The owner may be `Uninit`. It holds the root authority and the scope records a passive identity. Inventory live owned storage independently of the owner's initialization.

Determine the actual deaths for O13 and O7 separately. O12 alone promises no reclaimed physical capacity. For an `Uninit` owner with a live owned part, discharge or legally transfer that part's outstanding duty before losing it. Omitting that step must fail the end check even if the carrier is byte-free and a different part is uninitialized.

### TS-016 · Common root and surviving dependencies

Retain the actual anchors of all surviving parts, including partial and byte-free values. Under B2.1.5 a surviving dependency on the common originless root can block the end of a sibling despite effective `Modify`. With two parts 21 and 22 under unit 20 and a root anchor surviving in 21, O12 of 22 fails S1 §69.3. A joint O13 can pass if nothing outside the death set retains a blocking dependency.

In a separate comparison keep an external survivor 2. With its real dependency limited to derived authority 30 over 21, O12 of 22 may pass, followed by the end of 2, O3 of 30 and O13. Change only that dependency to the covering root and O12 must fail. A joint end cannot erase an external survivor. Never narrow an anchor merely to admit the request. This is the common-root requirement of B2-H16 and B2-T21. B2-T39's cycle condition remains separate.

## Published properties

### TS-017 · Declaration summaries

For every declaration derive and publish separate conditional guarantees for ordinary copy, implicit end, possible duty, transfer across contexts and sharing. Inspect the complete declaration, including private fields, applicable invariants, protocols and provider conditions. Distinguish a missing guarantee, a demonstrated incompatibility and a requirement still to be supplied. A structural guarantee never certifies a particular request.

At an ordinary use check the published contract and the actual operands, paths, rights, effects and surrounding state. Establish each implementation's conformance at its definition, including bodies needed to prove invariants, discharge, projection or provider effects. A client need not inspect those bodies to discover the contract. Explicit body or compile-time dependencies remain dependencies. Check global conditions where participants, providers, host assumptions, linkage, interference or resource flow interact.

After a change, recompute affected declaration components and recheck all dependent uses of changed guarantees, including indirect exports, constraints, modes, reservations, placements and diagnostics. Adding a private access field to an otherwise copyable public `Meters` can break the exported contract. A private implementation change preserving all relied-on facts requires rechecking that implementation. A layout change may require rebuilding clients without a new source judgment. Specifications 5, 9 and 13 own the relevant realization mechanisms.

### TS-018 · Ordinary copy

Ordinary copy requires reconstruction of independent content. Every component copied and each applicable invariant must permit it. It may neither transfer nor duplicate a resource identity, installed access, ownership or duty. An in-place `SharedMutable` leaf in the declared form excludes ordinary copy regardless of discipline, including a possible alternative with such a leaf. The current tag cannot change the guarantee. Any separate duplication operation must justify its own resulting storage identities and effects.

At the copy point read a complete admissible value under the current authority, establish the independent result and preserve the source subject to the actual evaluation effects. Copy grants no reservation on the source for later delivery. A permitted read of a shared cell can yield ordinary copyable scalar data. A structure `Counter { n: Cell[u32] }` cannot be silently copied. Under appropriate `get` and `set` contracts its shared mutation applies to the original cell. With `n: u32` alone the ordinary structure can be copied. Test the numeric read in that case. For `Atomic[u32]` retain C42's effective exercisable `Modify` requirement for an ordinary read in the safe concurrent interface and C37 for a dedicated atomic access. Observation never grants O10 by itself.

### TS-019 · Implicit end and possible duty

An unconditional implicit-end guarantee requires that all relevant contents and all possessions actually lost at every end covered by the guarantee admit termination without an explicit consumer. Include the producer's own restrictions. A container that could thereby abandon an open file lacks this unconditional guarantee.

A possible duty propagates from any own producer or any component that can bear the responsibility, including partial phases and owned contents whose end depends on the carrier. Include all relevant alternatives in the summary. A particular absent option of a file has no file payload to settle. Borrowing a file alone does not transfer its duty. Neither the possibility nor the absence of an actual duty establishes the legality of ending a place now.

### TS-020 · Transfer and sharing

Transfer between contexts requires permission for everything changing control, including carried accesses and possessions, protocol phases, provider conditions and destination constraints. Sharing requires that all simultaneously enabled accesses respect the discipline and interference guarantees for each exposed part and reachable target. Follow the edges relevant to the property in question. Exclusive ownership may permit transfer while preventing copy. Transfer alone guarantees neither sharing nor implicit end nor absence of a possible duty.

A provider's binding to the originating context defeats an incompatible transfer. Without the required `HandoffOrdered` guarantee, exclusivity alone cannot justify a change of context for a `Confined` leaf under C35. With that guarantee and all applicable contracts, the label alone does not defeat transfer. Exposure to two simultaneously capable contexts must respect C51. Check these three cases separately. A classification based on shape must distinguish every type distinction on which a positive guarantee relies, or obtain independent nominal evidence.

These are structural conditions. Specifications 2 and 3 retain the use and execution conditions. The concurrent part of Specification 4 owns the actual derivations and ordering arguments under C9, C35–42, C51–53 and OB-C07/08/24/28 in their respective domains. No task launch is authorized by this clause alone.

### TS-021 · Finite recursive calculation

Compute summaries once per parametric declaration over each finite component of mutually dependent declarations. At a constructor application substitute the argument summary for each corresponding formal requirement. A client evaluates the resulting summary. Do not enumerate an unbounded graph of concrete instantiations.

Use the finite vocabulary of pairs of property and formal parameter for each declaration. Retain fixed external conditions and any required value or provider conditions explicitly. Conjunctions of requirements admit the impossible case. Disjunctions of producers admit the no-producer case. For branching monotone contracts compare the Boolean functions over the same atoms, independently of expression length. First compute the least fixed point for possible duties starting with no producer. A closed cycle without a producer creates no duty. For each universal guarantee take the greatest fixed point of the local restrictions and substituted requirements, starting with the largest guarantee and respecting the duty bounds. For nonmonotone, circular opaque or unrepresentable conditions give a separate justification or leave the guarantee unestablished. A repeated vertex or depth limit decides nothing by itself.

For `Nest[T] { value: T, next: ?Box[Nest[[2]T]] }` with a transfer-preserving option, an exclusive box carrying its possessions and a provider allowing the handoff and return, let X(T) mean transfer of T. The equation F(T) = X(T) ∧ F([2]T) gives X from the initial unrestricted guarantee. Substitution gives X(T) ∧ X([2]T) = X(T). Thus the transfer summary is conditional on X(T). An incompatible affinity defeats that condition. This calculation neither requires infinitely many generated instances nor proves that arbitrary instances fit a target.

### TS-022 · Array summaries

For an array of known positive length propagate the corresponding element conditions. A length already resolved to zero in the declaration contributes no element requirement or producer. For `[N]T` with formal N use the condition of `T` without a test on N. A later zero instantiation does not relax that summary. Check constant formation separately and retain any own protocol of the enclosing type. A conservative summary creates no concrete duty on an absent element.

For `Buf[T: type, N: usize] { items: [N]T }` with no other impediment, ordinary copy requires ordinary copy of `T`. A parameter declared with `Buf[f32, 8]` satisfies the copy condition. If `File` lacks it, `Buf[File, 0]` lacks it as well, whereas a directly resolved `[0]File` has no such element requirement.

### TS-023 · Inhabitation and owned recursion

Establish inhabitation by realizable finite constructions from base cases with the required arguments and available resources. Finite in-place expansion alone does not establish a complete value. With strict ownership `Loop { next: Box[Loop] }` may have finite shape and no finite complete value. Partial prefixes remain subject to the same accounting.

For `Node { value: i32, next: ?Box[Node] }` assume a transferable integer, an option preserving transfer, an exclusive noncopyable `Box` carrying its owned storage with it, and a provider permitting the handoff and eventual return. No local transfer obstacle remains on the recursive edge. The empty alternative supplies a finite value. For each nonempty case apply the argument to the strictly owned successor and use the box contract. The state is finite and ownership chains are well founded towards the frame under S1 §§38 and 49.2–3. Descent among strict owned descendants cannot revisit an owner and reduces the number remaining. This establishes the conditional transfer criterion without assuming copy of `Box`. It gives no induction over arbitrary alias cycles. Compare an added field with mandatory affinity to the origin and the ordered handoff case of TS-020.

## Operations on places

### TS-024 · Bindings and consumption

A fixed `let` binding permits a verified deferred first initialization and no reassignment. Reinstallation after consumption is not another first definition. `let p = &mut x` permits writing through p when the required exercise, including that through its holder under S1 §43, is available. A variable binding `var p` cannot upgrade `Observe` to `Modify`.

Consumption of a named place in an assignment requires explicit intent, illustrated by `y = move x`. In `return x` a value result requiring consumption of that noncopyable place determines the intent. A deferred use can still forbid the move. Do not retry an illegal move as a copy. Final spelling belongs to Specification 12. The interface rules own the sources of dependencies carried by a move and retention outside the result.

### TS-025 · Unmarked value parameters

An explicit mode governs. For each unmarked ordinary value parameter resolve `CopyValue` exactly when its declaration and constraints guarantee ordinary copy. Otherwise resolve `ObserveAccess`. Resolve once at declaration time, before client instantiation. Size, an actual caller's alias pattern and failure of a later acquisition do not alter this decision. The capture rules of B6.2–3 remain independent.

Use `CopyValue` for `f32`, a nominal `Meters` containing just that scalar, the copyable `Buf[f32, 8]` of TS-022 and a large array of copyable scalars. For an unconstrained T use `ObserveAccess` even at an instantiation with `f32`. A sufficient copy requirement changes the declaration's result. Check that constraint at use. The `Counter` containing `Cell` in TS-018 and the noncopyable `Buf[File, 0]` of TS-022 receive `ObserveAccess`. Explicit observation remains available where permitted. A cost diagnostic may not change the mode. An optimized copy must preserve the value actually read and all observable effects.

### TS-026 · Overlap at call preparation

Apply S3 B4.4.1–4 and P08 to the resolved modes. For `f(mut x, x.part)` take an ordinary nonempty readable field, routes through the original rights, a valid intermediate when needed and otherwise valid preparations. The initial reservation for the first argument is `Observe`. Complete the potentially recoverable preparations before the acquisitions. The following local contrasts are required.

| Second mode | Preparation and release | Discriminating acquisition |
|---|---|---|
| `CopyValue` | Read the actual independent data by O9 at its position. Release the reservation of x. No field reservation remains. | O1 for `Modify` on x succeeds. |
| `ObserveAccess` | Release the reservation of x. Keep the field's observation for yield. | The first exclusive O1 on x fails. |
| Direct `MoveValue` | Release both reservations in the specified order. | The exclusive O1 on x succeeds. The exclusive O1 on its field fails. |

Use an independent `y.part` as the disjoint case. A moved source fails the copy read earlier and cannot witness a phase-three conflict. A reservation supplies no snapshot against O11 or permitted external effects. Full call composition and delivery remain subject to the interface rules.

### TS-027 · Consuming transfer

After type identity and value admissibility, require all of S1 §63.1–9 on the actual state and the specified resulting state. Check usability and exercisable `Modify` for both places, total ordered subtree correspondence, every source leaf `Init`, no destination leaf `Init` and disjoint footprints. Preserve exclusivity, validity and active projections. Apply the external derivative restriction with only the exercised source authority and its origin chain excepted as in §63.4. Check static and dynamic pins on the moved source leaves. A pin on merely owned storage left in place does not alone fail §63.5. Check the destination's own conditions separately.

Preserve surviving dependencies, nonescape, `AnchorOrder` and `AnchorOrderHeld` in the result. For each authority moved to a corresponding holder exclude every leaf of that new holder from its footprint. Establish destination usability after the effect. For each corresponding leaf establish equal leaf type and matching observation class under `HXfer`. Establish totality, injectivity, order and concrete content correspondence independently of any implication conditional on an existing match.

On success the source leaves become `Moved` and corresponding destination leaves become `Init`. Transport content, held rights, dependencies, ownership and responsibilities to their corresponding parts. Do not move bytes of merely owned storage. Moving a field leaves container-level ownership with the container. A moved indication does not establish physical invalidation. Test a nonempty representation with a stored derivative and a second initialized field. The derivative, its code and anchor must follow the transfer. Changing just the corresponding type or observation class invalidates the correspondence. A partial source with a hole fails whole O4 at §63.3 under the other assumptions. A complete field may still move where the declared invariants permit that hole.

### TS-028 · Derivatives of owned storage

At each O4 and the start of each individual C5 transfer compute the transitive ownership actually carried. Apply the reference discipline of B7.33. When the destination frame is neither the source frame nor its ancestor, exclude active derivatives held by a frame of a context other than the executor that cover a leaf of that storage or whose current origin chain reaches one of its roots. Include suspended frames and derivatives of empty footprint meeting the origin test. For C5 also apply the creator-frame check after the actual yields. Actual restitution removing the obstacle can permit a transfer. Joining an unrelated task does not suffice.

Do not extend the exception of §63.4 to owned storage. Place-held authorities retain their separate checks. Retain C13.5 and C22 for protected storage. The concurrent part of Specification 4 owns the associated execution proofs.

### TS-029 · Initialization, preserving writes and replacement

Classify the operation before execution under B3.3.2–3. Initialization establishes content on an admissible destination. A resource-preserving O10 or O11 must preserve the relevant identities, rights and obligations on every touched leaf according to the contract. Establish preservation even for a write of only the discriminant or part of an aggregate. An ordinary increment may qualify. Overwriting one open file with another does not. Permission for O8 to target certain initialized leaves licenses no loss.

For replacement, evaluate the designated destination first without inventing exclusion. Prepare the replacement with all its effects and duties. Preserve the old value as required by that evaluation. Revalidate the same destination and route under P08, perform the required designated structural end or explicit protocol, establish the new content by the specified operation and account for the temporary. If both initialized and noninitialized states are possible, supply one protocol justified in all such states or an authorized explicit test. No hidden flag or retry on failure selects a different operation.

If preparation stops before the end, retain the old content subject to effects already performed. If interrupted after an irreversible effect, keep the actual remainder and all outstanding duties. No rollback is implied. Preserve the specified occurrence order of construction and capture. O5 can open an occurrence without initializing data. A preserving write does not create a duplicate. Apply B3.5.1–5, B5.4.1 and B6.3.2 to replacement temporaries and any remaining frame right after O4. Never end the same indivisible effect twice.

## Resources and termination

### TS-030 · Resource contract and carriers

The resource contract shall identify its producers, admissible parts in every phase, carriers, obligating phases, authorized transfers and discharge operations. For every production and every outcome give the resulting phase and the relation between old and new carriers. Associate each duty with the resource in question and a real part, even without physical bytes. Do not count the same responsibility again at its parent. A bare frame-held authority alone creates no resource duty.

For coupled parts establish an invariant conserving identities and responsibilities and a protocol permitting separation and reunion. Otherwise the proposed decomposition is unavailable. A declaration by the called function, a name such as `close` or a neutral code cannot supply evidence of discharge. A valid transfer passes the duty to the actual recipient. A permitted end or discharge must account for the actual operation and state on each exit.

### TS-031 · Typed phases and precision

In an independent-phase representation give the phase leaf of each resource protocol its own internal leaf type, distinct from an ordinary scalar or pointer code type. For each leaf type t define `Due(t,v)` on phase codes, false outside its domain. The precise leaf bound is `∃ v, Due(t,v)`. A place passes the phase test for end exactly when no present content of its listed leaves is due at its type. Missing content cannot by itself represent a responsibility. Retain the actual correspondence to resources, including independently owned storage and other carriers. Prove it initially and through every transition. Phase tests do not replace operation invariants or legality checks.

Adding an unrelated file protocol cannot make an otherwise ordinary computed `f32` require a resource discharge. In `fn half(dt: f32) -> f32 { let h = dt * 0.5; return h; }` take an admitted multiplication, a materialized h, a copy on return and h still present at end. With all other conditions met, the ordinary calculation must pass the duty test just as a known ordinary constant does. A representation that marks every unknown scalar as potentially due solely because a file can refuse termination cannot justify this judgment.

### TS-032 · Path accounting and partial effects

Use the type contract to define what is owed and what discharges it. Apply S3 B2.3.2, B3.6–7 and B5.6.4 to track facts on each path. At a join retain all possibilities and only common guarantees. The declared discriminant of a variant test refines these facts on each outcome under B3.6.4, when the refinement is sound for every observation of that outcome. A calculation that omits this refinement cannot claim coverage of the case and supplies no rejection of the source. The interface part of Specification 4 owns guards and patterns.

For every actual end account for the parts affected and all associated deaths, including partial structures, zero-byte carriers, possessions of `Uninit` owners, transitive deaths at O7 and O13, replacement, and any O3 that would lose a carrier. Justify end admissibility on these contents. Check rights, descendants, anchors, pins, actions and order independently. Refuse abandonment of any duty still borne.

A `push` may transfer an open element to a container and a `pop` to its recipient. This grants no permission for `clear` to discard it. If ending A succeeds and ending B fails with B still due, preserve the effect on A and the remaining B, carrier and phase. A lawful error result may actually transport B. An error indication alone cannot. The interface and body checks of Specification 4 must establish the terminator, its identity, outcome effects, dependencies and remaining carriers. Specifications 5 and 10 retain their expression and library obligations.

### TS-033 · Discharge declarations

For each designated plan d, position i and positive discharge entry `settles(i) = some true` after reindexing, consider every represented state at i, every successful realization x of the operation and each resource r whose due carrier is overwritten in reliance on the entry. Establish the resource's `Discharges(x.performed, x.pre, x.post, r)`. For a conclusion of discharge in the operation record also establish that r was not moved and no residual obligation remains at r. A transport is distinct from a discharge. A newly produced duty must be recorded independently. An exit without the overwriting effect cannot remove a duty on the strength of the entry.

An absent entry requires prior absence of the duty for this overwrite. A retaining entry `some false` keeps the old duty in the accounting. A discharging entry may drop the old fact only under the obligation above. Contrast a permitted operation and an identical positive entry whose resource contract denies discharge. The latter fails at declaration justification even if a calculation trusting the entry accepts the write. A retaining entry cannot justify a later silent loss.

### TS-034 · Scope of loan duties

Keep separate the collective restitution justified by a common structured scope, a declared surviving loan under CF-T40, a specialized library protocol for a loan outliving that scope, and an independent task's justification of autonomy. The scope remains the reference form. The surviving loan retains its declared relation. Mere presence of a handle creates no universal duty and imposes no general linear type. Where a duty is actually carried, abandonment is forbidden and a lawful transfer conveys the duty.

Apply B3.7.3, B5.6.4, B7.9–10 and B7.38–40. The later public interface must express the required obligations of a specialized protocol. The concurrent part of Specification 4 owns H1 through H5 of B7.39 and the separate demonstrations of release and of ordering under EX-22. No such demonstration or general result about surviving loans follows from this clause.

## Stored access and last use

### TS-035 · Stored access and installation

For each active stored access establish the ordinary content invariant where applicable, a representation of the held derivative, its unique association with the holder, and initialization of the holder. Account separately for ownership roots. A code by itself cannot establish a live designation.

For O8 require an active derivative held by the current frame and a usable target leaf under exercisable `Modify` with no other active authority. Exclude coverage of the target and of its transitively owned storage by the derivative. Preserve other dependencies, respect `AnchorOrder` and establish `AnchorOrderHeld` and continued exercisable `Modify` on the target in the result. Respect the old content contract even when the target is already initialized. On success install the derivative and its representation, add its anchor, and initialize only that leaf. An ownership root cannot be installed by O8. O5 alone stores no right.

### TS-036 · Published residual permission

At definition examine the path of each ordinary pointer leaf. Include the protocol of the type declaring the carrier and every enclosing protocol engaging that path. An unrelated sibling's possible duty does not itself block this permission. An invariant covers its explicitly designated paths, their subparts and every pointer traversed to reach them. An invariant receiving the whole value covers all fields. Verify these dependencies at definition. An internal call cannot silently extend the scope. Unknown coverage is insufficient for permission.

Where no applicable protocol or declared invariant opposes the ordinary residual, derive and publish its permission with the passive representation without a user annotation. A special permission requires proof of compatibility at every enclosing level. Publish the path or role, end class, reinstallation conditions, residual state and independently available projections. Invalidate affected plans on change.

In `Tool { sel: Selection, log: File }` the independent duty of `log` survives the release of `sel.target` without changing its class. In `Tagged[B] { view: *mut Transform, extra: B }` resolve the class once, including for `B = File`. An invariant on `extra` alone leaves the ordinary default in place. A whole-value invariant precludes the default. In `Probe { target: *mut Transform, locked: bool }` the declared invariant `self.target.x >= 0.0` traverses `target`. While required it forbids an automatic end making that pointer unusable. An invariant confined to `locked` leaves the ordinary residual available.

### TS-037 · End selection and independent ends

Use B3.5.1 before legality checking. A `FrameAlias` uses O3 with its witness. For a stored ordinary alias select `StoredAliasResidual` and O3 first when the resolved contract grants the passive residual and representation. Use the actual holder-entry witness, updated on movement. Otherwise select `IndependentValueEnd` and the designated O12 only for a value or part with the declared independent non-owning end effect. Otherwise use `StructuralOrExplicit` with no individual implicit end. Do not retry a different class or route when the selected request fails. An authority ending in the indivisible O12 receives no duplicate release.

For every positive `valued(p)` declaration prove that the published enclosing contract designates p as independently endable. Its end shall kill no owned storage, abandon no duty, including one borne by a neighboring part, and preserve every declared invariant still required. Check these facts for the actual effect as well as the declaration. Checking only leaves that disappear cannot establish them.

With no residual permission and a later independent field read, a genuine independent declaration may select O12. If an invariant requires the pointer to remain usable and no such end is permitted, no automatic individual end is available. Forcing only the `valued` entry true must fail at declaration justification even if the resulting write through the origin would otherwise pass. Check actual occurrences under B3.5.5, including an O5 without initialization and two ends at one position in their prescribed order.

### TS-038 · Release, decoding and whole uses

For every positive `residual(h)` entry and every resolution of that holder role prove the exact residual permission under its enclosing contracts. Establish that elaboration includes every required published permission. The declaration does not prove a particular O3 legal. Check the active derivative, the current holder and its required exercise, descendants, all surviving dependencies and applicable abstraction contracts under S1 §62. Only the stored holder's own simultaneously removed anchor enjoys the corresponding exemption. An anchor on another usable place can still block release.

For each successful O3 the authority becomes inactive, its own holder anchor is removed, other dependencies remain and the effective modes are recomputed. It neither writes nor uninitializes the pointer leaf. Prove `Residual` and decoding in the resulting state. The unchanged passive code must denote permitted data, the representation and remaining invariants must hold, and each still-legal independent projection must yield the same data. The absence of an active access cannot prove these conclusions. A permitted O9 may still return data. A use requiring a designation then fails. Conversion of bits, copying, O4 and address reuse cannot reactivate the right. Reinstallation requires a newly justified operation.

Record demands in `Flow0` and their supports before inserting ends under B3.5.2–3. A complete read, transfer, argument or return demands every authority required by the active alternative and phase. A passive residue cannot meet that demand even when every leaf remains `Init`. An operation defined specifically on the residual state must establish its own domain.

### TS-039 · Reborrow and extraction

For `let n = e.name` with `name: *[]u8` justify projection and read of the holder, the unique active derivative, the target correspondence and recursive exercise under S1 §43. Derive `Observe` through O1. If n needs storage, install the new right by O8 or another justified operation. Retain the origin and all necessary anchors. The read does not transfer the field's own authority.

With a live externally held reborrow, an explicit early O3 of its origin fails §62.3. In a separate case with all earlier conditions met, O12 of e fails §69.2 when the descendant survives. Ending the derivative before the origin removes this particular obstacle. For explicit extraction of the field use O4 to a distinct compatible destination. Transfer its holder, code and dependencies and leave the source field `Moved` subject to the partial-value conditions. Observation alone can suffice for the reborrow but fails §63.1 for extraction. Reanchoring at a legal return needs the separate interface judgment.

### TS-040 · Selection at the last use

Take `Transform { x: f32, y: f32 }` and `Selection { target: *mut Transform, locked: bool }` with no own protocol or declared invariant opposing the residual. A body test of `!selection.locked` declares no type invariant. Require the following local judgments under the stated operation contracts.

1. Start with two initialized elements accessible by `Modify`. Establish routes and bounds. Borrow the first, set `first.x = 0.0` and end that borrow legally. Construct `selection` with `target: &mut transforms[1]` and `locked: false`, including O8 into a distinct leaf.
2. Use `nudge(mut selection, 1.5)` and `nudge(mut selection, -1.5)` with contracts preserving installation, dependencies and validity and adding no retention. The modifying parameter's direct origin is a caller right not exercisable in the called frame. Check S1 §72.3 after O6, global anchor order, exercise through the holder to the target, protection throughout and restitution on return. The second use keeps the occurrence live between calls.
3. With no remaining demand, action or blocking descendant, permit O3 through the holder after the second return with the derived residual. With effective `Modify` restored, `transforms[1].x = 0.0` succeeds. A later independent read of `selection.locked` remains possible.
4. Insert that write after the first return and before the second call. The original authority lacks effective modification on the leaf. The direct O10 plan without an intervening exclusive O1 fails at §67.1. Ending a preparation reservation alone does not remove the obstacle.
5. Instead require `archive(move selection)` of the complete value after the write following the second call. The whole demand prevents early O3 and the intervening direct write again fails. Conversely, after an explicit legal O3, complete transfer of that residual fails the complete-value condition.

With an invariant requiring a usable target, no independent end and a remaining need for `locked`, placement cannot invent an early release. The interface rules still have to establish the call and body contracts used in this example.

### TS-041 · Guards and protected access

The protected pointer of a guard carrying a restitution duty has no ordinary automatic residual. Represent the duty separately from pointer activity. In a phase representation the guard requires a distinct typed phase because its pointer code can remain unchanged across O3. Prevent isolated release that violates the protocol through the actual contract and encapsulation. A positive residual declaration contrary to the guard contract fails its justification, even when only another leaf carries the phase.

Require a performed `unlock` under C17–19 and C22 with their exact conditions and exceptions, and the neutral phase at the time permitted by that protocol before an exit requiring it. A phase write before a possibly unperformed unlock does not discharge. Contrast actual restitution with attempted abandonment by O3 or O12, including a protected empty footprint. Retain B3.7.3. Physical elimination of a phase write requires a realization argument under Specifications 8 and 13.

## Dynamic regions

### TS-042 · Separation before a split

For a dynamic view keep its accessible region and established separations in the judgment. The operational state retains the actual positions, leaves, supports and origins. Distinct index expressions do not justify two modification rights. A loop may instead return the first loan before taking the next.

Evaluate the view and indices once in the specified order. Preserve the designation. Check lengths, bounds and their arithmetic without overflow. For every admitted path establish the actual subregions and paths, their inclusion and their pairwise disjointness by structural composition or by `DeclaredDisjoint` with `DDSound(K)`. Establish stability of the facts used. Check exercise of the source, effective modification on each relevant leaf and absence of overlap with an earlier exclusive distribution. Only then perform O2, preserving the origins, conservation and validity required by S1 §61. On success each region has a frame-held derived `Modify`. The source stays active and loses effective modification only on the distributed leaves. No physical allocation occurs.

A negative defined check may deliver the specified alternative without derivation. It may not turn a prohibited O2 into recoverable failure. A false separation declaration fails the soundness obligation even if trusted by a local check. A right over multiple places does not by itself establish the existence of one place suitable for later stored designation.

### TS-043 · Required separation cases

For a four-element view with nonempty separately supported elements, indices 1 and 3 can pass and yield two usable derivatives. Equal indices 1 and 1 pass the bounds checks and fail separation before O2. Index 4 fails earlier at bounds. Verify two actually separate subviews and reuse after restitution. Different starts do not suffice for overlapping intervals. A bounds check alone does not establish stability. For a structure-of-arrays realization justify every affected column and any aliases.

In a 64-bit set stored as two 32-bit words with one leaf per word, indices 3 and 5 are in bounds but target the same leaf. The defined separation check is negative. In a separate direct request meeting the earlier conditions, §61.3 rejects the overlap. Indices 3 and 35 on the two distinct leaves pass this check. A genuinely empty footprint is set-disjoint from itself. Test all other conditions independently. A logical part without bytes may still have leaves.

## Reissue and fresh typed storage

### TS-044 · Administration and content

Under S1 §§62, 66, 69, 76–78 and 86 and S3 B2.8.3 and B3.3.3, distinguish administration, issue, logical end, construction and exposure. O3 of the right in `Scratch { impulses: *mut []f32 }` releases that derivative. O12 of `Scratch` ends the structure and what dies with it. Neither operation ends elements merely designated through the pointer. A borrower returning that block shall not end the caller's array on that basis.

O17 registers an administration without fabricating storage, rights or initialization. O19 alone restores availability and empties the issuance list. It does not erase content or reset element initialization. O18 does not initialize the issued elements or erase their bytes. Reissue alone grants no fresh-content guarantee. An O3 alone does not return a leaf to `available`.

In the control case use pair 3 over leaves 4 and 5, `internal` held in 6 and issued rights held in 7 and 8. Write 9 only on 4, return both rights, apply O19 without an O12 of 3, then reissue the selected leaf to holder 9. With valid designation, type and rights, O9 on 4 reads the old 9. An otherwise equivalent read on never-initialized 5 fails §66.1. The holder number and stored datum are independent.

### TS-045 · Contract of a fresh typed arena

The following library protocol promises logically fresh typed storage. Its simple domain is one stable storage place with reusable ordinary copyable elements already of the requested type, with established partition, alignment and leaf classes. Do not lose any noncopyable value, responsibility, ownership or still-required access carrier. The provider keeps the arena holder, metadata and issuance destinations outside the administered storage in this protocol. Preserve the actual route through `internal` and all supports. Exclude untracked installations, pins and writes to available positions, including through aliases and permitted interference.

At `init` the caller supplies exclusive control, the storage form and discipline, permission to end all earlier values and absence of blocking dependencies and static or dynamic pins. Publish the loss of all old values, even in elements never reissued. For the simple root contract require a separate structural root without blocking survivors and maintain that guarantee until use. If it cannot be maintained, publish and prove the full condition again at each `reset`. For a subplace sharing a root, a more general interface must require the full survivor proof from `init` onwards and at every reset. These restrictions belong to this library promise. S1 §76 admits other storage arrangements.

At `reset` the caller accounts for covering loans, necessary supports, all required transfers or ends, absence of static and dynamic pins, and dependency facts not guaranteed by encapsulation. A handle alone supplies no `MetaRight`. The producer of dependencies supplies a verified public bound. The provider and client jointly account for all real survivors, including outside callers. Preserve required conditions up to each effect and through private prefixes. The provider body alone cannot show that no external anchor exists.

### TS-046 · Establishment and collective reset

For each `init` prepare the external arena holder, initialized metadata and a legally installed active derivative of own mode `Modify` with exactly the footprint of `storage`. Establish the exercise and the cross-registry uniqueness of its identity required for registration. Through that derivative perform one designated O12 of the entire `storage` place and then O17. Establish the conditions of O17 in the actual post-end state, including initialization of all leaves of the arena value, holder and dependency invariants, both anchor orders and the administration invariant. O12 need not start with every leaf initialized. It leaves `storage` usable and its elements `Uninit`. Loss of the caller's old values occurs at O12. Registration starts with the administered leaves available and no issuances. No hidden initialization test is needed.

For each `reset` really recover control. Before committing to the end establish both the O12 conditions and the ability to perform O19 in its result. Exercise `Modify` through `internal` over all `storage`, perform one designated O12 of `storage`, then O19. Recheck these conditions even for consecutive resets. Preserve the live administration, `MetaRight`, the validity of `internal` and nested administrations. Under §78.2–3 exclude covering active descendants and surviving dependencies on covering anchors strictly below `internal`. A surviving empty derivative alone does not block those conditions.

For both ends check §69.1–4 and the resource contract for all deaths. Exempt the exercising authority and origin chain only as provided there. No authority being deactivated may leave an active descendant outside the effect, even one of empty footprint. Preserve the required anchors of all remaining usable places. Exclude static and dynamic pins on every leaf ending, including owned storage. A failed justification prevents the call. It is not an availability failure. Never undo an accomplished O12 by assumption. A single logical end promises no constant physical cost.

### TS-047 · Issue, freshness and exposure

Maintain this invariant at every exposed boundary. Every available leaf is non-`Init` and holds no active authority. For every subtree promised as a fresh place, exclude active authorities held at any node of the place. Establish the invariant by the designated O12 before registration or reset. Restrict construction to issued leaves. Exclude any intervening write or installation that would break the invariant, even when kernel rights alone would allow it. O17 and O19 alone cannot prove it.

`alloc` ends no former element. Check the type and request, then apply O18 in S1 §77 order.

1. Establish the live administration, active `internal`, `MetaRight`, containment, a usable destination leaf admissible for the block with no active authority, its exclusion from the region and the static validity and nonescape conditions. Previous initialization alone need not block receipt. A destination inside the requested region fails §77.2 even on an unavailable region.
2. With the static checks satisfied, any unavailable requested leaf yields `fail` with the entire state unchanged by the request. An empty request is always available. Do not perform a resulting-anchor test before this availability decision.
3. For an available region require effective `Modify` through `internal` and the resulting anchor order and continued modification access to the destination under §77.5–6. On success install the fresh derived block right and anchor at the destination, initialize only that leaf, remove issued leaves from availability and record the issuance without disturbing prior issuances. Missing permissions or failed anchor checks reject the request.
4. Carry the pre-issue invariant over to the actual emitted places immediately before construction or exposure as new storage. Supply valid supports and usable designations. An empty request adds no place to end. A delivery of uninitialized storage permits only uses allowed in that state. `alloc_filled` must establish every promised element, validity and coherence before making readable data available. Justify subsequent transport separately.

For an interrupted prefix retain its actual effects, constructed elements and responsibilities under a valid carrier. These operations confer neither a new allocation identity nor general quiescence. They create no new recoverable primitive outcomes.

### TS-048 · Discriminating arena cases

Repeat TS-044 with the designated O12 of pair 3 before O17 and after both block releases before O19. Use the actual access route through the derivative held by 6. The frame can modify 6. The derivative covers exactly 4 and 5 and has recovered effective modification on both. Its own anchor in 6 names the derivative with an origin, not the originless root. The old block anchors are gone. With no other blocking descendant, survivor, duty or pin, O12 leaves 3 usable, both leaves `Uninit` and `internal` active in 6. After O19 and reissue of 4, an immediate read fails §66.1. A legal O10 of 12 followed by O9 yields 12. Check the same contrast on 5 and loss of preexisting caller content even before the first issue.

Require separate variations with the other checks held fixed.

- A covering block still active on 4 defeats §69.1. In a separate O19-only test it blocks §78.2.
- An external survivor with a real O5 dependency on the common originless root can leave `Modify` intact yet fail §69.3. End the survivor first for the positive case. In `Engine { title: Title, scratch: [65536]f32 }` a dependency from `title` actually retained at that root under B4.7.2 can thus block ending `scratch`. Do not presume every field has that root dependency.
- A dynamic pin installed on 4 and still present after lawful restitution blocks §69.4. Compare a prior lawful O16 with `ExternalDone`. Test a static pin independently. A static allocation such as `FRAME_MEMORY` requires evidence that `K.Pinned` does not designate the leaves ending and no dynamic pin blocks them. Static storage alone settles neither fact.

### TS-049 · Specialized carriers and representation limits

For noncopyable contents or contents with responsibilities, require a specialized carrier with an inventory of the actual parts, rights, duties and outcomes. Before losing control of a block, establish lawful completion or actual transfer of the contents, responsibilities and supports. Merely changing the carrier of an occupied block leaves it unavailable for recycling. A failed end must leave the remainder under control or actually convey it through an admitted outcome.

An independently derived loan of external text stored in a suitable block leaf may remain active across O19 alone and prevent writing the text at its origin. With admissible end, no surviving descendant or dependent and an appropriate protocol, O12 of storage before O19 can end it. Recheck the real write right afterwards. Conversely, an active derivative of `internal` pointing inside the arena and held in another leaf may keep `internal` from recovering modification of the whole place even after external returns. Then O12 fails §69.1 and an independent O19 would fail §78.2 for a covering footprint. Establish the necessary prior restitution. No general internal cleanup order follows.

An already typed `[N]f32` with justified projections can support the typed example. Freshness cannot convert `[1048576]u8` into that storage. An out-of-domain floating code fails the one-byte leaf domain check. A single datum for four leaves fails the length check before the domain test. Four lawful byte writes still require decoding, alignment, initialization, validity and provenance before a floating read. O8 requires one logical leaf and S1 §82.3's representation. O14 cannot create a fresh allocation superposed on a live buffer. No opaque-cell mapping or changing leaf type is authorized here.

Two uses are not covered by the typed example. The first obtains typed elements from storage formed as bytes, stores the issued view of several elements in a structure and reads that view back. It requires a raw storage correspondence under Specifications 8 and 11, a justified rereading of a stored view of several elements, and a justified judgment for the actual follow and extension operations. The second also stores in one leaf of an arena an access into another block of the same arena. It additionally requires an account of such internal accesses before reset. The interface part of Specification 4 owns these results.

## Conformance of the local contract interface

### TS-050 · Domain of the contract obligations

The obligations in this section govern a realization organized by the local contract interface described in this text. They do not impose its representation on source programs. This text defines the names of that interface that it uses, including those of TS-014. A law is called inherited when the control flow reference already takes it as a premise. The tracking record identifies that use. Establish the six inherited targets of TS-051 through TS-054 on a compatible instance, with the three declaration guarantees of TS-055. For the precise mixed-phase account establish the separate obligations of TS-056. Give compatible witnesses for conditions used jointly. A witness for one contract cannot discharge a universal law for all contracts.

Fix the semantic contract Θ, declarations Γ, base rules G₀, a base plan and the designated plan d including inserted ends. Θ supplies the kernel and provider contract, a type `ty(l)` for each leaf index, validity `Valid(l,v)`, raw admissibility `RawOK(l,v)`, passive representation `repr(a)`, admissibility `LocalOK(τ,v)` for local values, operation domains, functions and results, dependency, end and discharge relations. Keep all of these distinct from the declarations consumed by the checker. State the supported forms, providers, machines and operations. Use one fixed interpretation per claim. Establish all use-site checks independently of declared data.

The initial local coverage requires finite ordered forms and real plans exercising ordinary data, a tag, a stored ordinary derivative and residual, a two-phase resource with a traceable carrier, two distinct positions of the same type, an explicit provider and an inhabited observation domain. For a typed arena require an actual correspondence for the promised places. Observe the following boundaries.

- A fixed index catalogue must fit every opening reached at each index, including kinds. Two alternative openings at the same base needing incompatible `bool` and `f32` domains cannot use that assignment. Compatible kinds and domains or distinct existing positions can supply a comparison. Do not split logical roots to force a fit.
- For the initial allocation and free case use a single provider meeting the full universal obligation of TS-051. One provider alone does not establish it. Two providers excluding each other's roots do not justify that entry.
- For a stored follow yielding a designation by a single place, supply a place with the exact ordered shape and footprint. In a flat four-element tree one element may qualify while the interval of elements 1 and 2 has no such subtree. An existing pair with those elements can qualify. Keep the data-only outcome distinct.

These boundaries restrict the evidence that can be claimed, never the quantifiers of an interface law.

### TS-051 · Rules.Declares on the designated plan

Let `G = G₀.on Γ d`. Establish `(G₀.on Γ d).Declares Θ d`. For a position i of d that keeps the operation at position j of the base plan, every entry of G indexed by positions, except its route, has at i the value of G₀ at j, and its route at i is that of Γ at j. An inserted end has no original position. Its entries are false domain, absent discharge, empty route and empty argument and result lists. Entries not indexed by positions are those of G₀. A position shift cannot confer permission. Include the operation clauses of TS-052 at the actual heads of d.

Leaf and place indices, type and content codes, contexts and authority identities in the following formulas range over natural numbers. A content list ls is any finite list of pairs of an index and an optional content code. A point pt is a context and shared pre-state. Boundaries k are value end, free, frame exit or release, with the corresponding argument where applicable. A place part records its place q and list ls. An authority part records a. In the table interpret semantic fields in Θ and checker fields in G. Each row is universally closed over all its free arguments with these contracts fixed.

| Field | Required implication or fact |
|---|---|
| `valid` | `G.valid(ty(l),v) = true → Valid(l,v)` |
| `ends` | `(∀ (l,c) ∈ ls, ∀ v, c = some(v) → G.owes(ty(l),v) = false) → EndAdmissible(pt,place(q,ls),k)` |
| `releases` | `EndAdmissible(pt,authority(a),k)` |
| `mayOwe` | `G.owes(t,v) = true → G.mayOwe(t) = true` |
| `stores` | `G.stores(ty(l)) = true → Valid(l,repr(a))` |
| `quiet` | `G.quiet(ty(l)) = true → G.owes(ty(l),repr(a)) = false` |
| `freeable` | `G.freeable = true → ∀ p a, Deallocable(p) ∧ FreeCompat(p,a)` in Θ's kernel contract |

The last obligation covers every identifier pair. It does not establish capacity, ownership or a particular legal free. The first six do not assume initialized, reachable, well-typed or distinct positions in their arguments. Admission of a bare authority part does not dispose of a guard duty.

### TS-052 · Declared operation domains

For code v and type code t define `Belongs(t,v)` as `G.valid(t,v) = true` or `∃ l, ty(l) = t ∧ Valid(l,v)`. Define `AllOf(ts,vs)` by equal list length and pointwise `Belongs` in order. Use both branches of membership. Write `as` for the ordered list replacing each v in vs by singleton data `data([v])`. A head H at i means `d.headAt(i) = some(H)`.

For every position i and all arguments of each stated head, assume that head at i and `G.domain(i) = true`. Require the following conclusions. Operation fields refer to Θ. Declared argument and output lists refer to G.

- `value(τ,v)` requires `LocalOK(τ,v)`.
- `pure(f,args)` requires for every vs with `AllOf(G.args(i),vs)` that `pureDom(f,as)` and `LocalOK(pureTy(f),pureFn(f,as))` hold and there exists rs with `pureFn(f,as) = data(rs)` and `AllOf(G.out(i),rs)`.
- `rmw(a,o,f,args)` requires for every such vs that `modDom(f,as)` holds and, for every l and v with `Valid(l,v)`, writing `w = modFn(f,as,v)`, that `Valid(l,w)` holds and there exists rs with `modRes(f,as,v,w) = data(rs)` and `AllOf(G.out(i),rs)`.
- `cas(a,s,f,c,e,n)` requires for every v with `AllOf(G.args(i),[v])` that `cmpDom(c,v)` holds.

A partial operation cannot claim an admitted domain containing unsupported operands by relying on their absence at runtime. A preceding test helps only through the quantified guarantees actually obtained. The pure result here is data. Justify a designation separately. The modification obligation ranges over every valid leaf, including a different type from the target. An untagged increment mapping boolean code 1 to 2 fails for a two-code boolean domain. Contrast an operation confined to disjoint tagged integer codes, preserving other domains and returning admitted data throughout. This comparison sets no arithmetic overflow rule. The comparison-domain result for `cas` establishes neither authority nor validity of the replacement.

### TS-053 · Type uniformity and observation

For `ty_law` require

`∀ l l′, ty(l) = ty(l′) → ∀ v, (Valid(l,v) ↔ Valid(l′,v)) ∧ (RawOK(l,v) ↔ RawOK(l′,v))`.

Neither relation implies the other by this law. The representation supplier must establish any raw-to-typed connection actually used. Test two distinct positions of equal type.

For this interface `Ordinary(l)` means that the leaf is not atomic and its shared discipline is not synchronized. A confined leaf can be ordinary in this sense. For each machine m in the claim require `ObsInhabited`,

`∀ l, ¬Ordinary(l) → ∃ v, LeafDom(m,l,v)`,

where `LeafDom(raw,l,v) = RawOK(l,v)` and `LeafDom(typed,l,v) = Valid(l,v)`. Include indices outside the current state. The witnesses need not coincide. A nonordinary leaf with empty required domain refutes this condition without requiring an execution. Existence, actual initialization and the observation selected are separate facts.

If concurrent representation additionally requires `∀ a l, ¬Ordinary(l) → Valid(l,repr(a))`, establish it separately. A two-code observation domain disjoint from passive codes cannot supply it. Do not enlarge the boolean domain on that account. The concurrent part and Specification 8 own that additional correspondence.

### TS-054 · End contracts and the inherited permutation

Write `partAt(st,r)` for the place part listing the leaves of the structural region of r in shared state st with their optional contents. Let `E(pt,b,k)` stand for `Θ.EndAdmissible(pt,b,k)`. For each applicable inherited claim establish all three laws.

- `EvenEnds` requires `∀ c c′ st r k k′, Passive(k) → E((c,st),partAt(st,r),k) → E((c′,st),partAt(st,r),k′)`. Passive source boundaries are value end, free and exit. The target includes release. The shared state and part are unchanged and arbitrary.
- `ByContents` uses `π₀(l,c) = c`. Require `∀ e e′ q q′ ls ls′ k, Perm(map(π₀,ls),map(π₀,ls′)) → (E(e,place(q,ls),k) ↔ E(e′,place(q′,ls′),k))`. Permutation preserves multiplicity and missing contents. The projection forgets indices and types. Use the same boundary, arbitrary endpoints, arbitrary places and arbitrary lists, including repeated indices and invalid combinations.
- `ReservationsEnd` requires `∀ pt a, E(pt,authority(a),release(a))`. This follows by specialization of `releases` without assuming a reservation exists. It grants no O3 request.

For an actual end, check every place index of the state that ends under that request, separately including transitive losses outside the owner's structural list. At O3 use the place part of the holder if place-held and the authority part otherwise. A place is `Owing` in st exactly when usable and there exist a context and a boundary at which E refuses its part in st. A genuine refusal of the end condition makes the request illegal and discharges nothing.

### TS-055 · Three independent declaration guarantees

Require all three justifications in addition to the six inherited targets.

1. For every `G.settles(i) = some true` apply TS-033 to every represented successful realization and affected carrier. For an operation record x claiming discharge of r require jointly `¬x.Moves(r)`, `Θ.Discharges(x.performed,x.pre,x.post,r)` and `¬Owing(x.post,r)`.
2. For every `Γ.residual(h) = true` establish TS-036 and TS-038 for each resolution, including the actual post-release decoding, invariants, projections and absence of reactivation.
3. For every `Γ.valued(p) = true` establish TS-037 for p under every relevant enclosing contract, including absence of owned deaths, absence of abandonment of neighboring duties and preservation of every declared invariant still required.

No entry is evidence for its own truth. Check the three false-declaration cases separately against their permitted counterparts. The obligations apply even when a checker that trusts the declaration would not distinguish the cases. Their conjunction alone proves no global absence of loss across all exits.

### TS-056 · Typed transport and limits of the inherited law

Under the inherited `ByContents`, `ends` and `mayOwe`, either no place end is refused or `∀ l, G.mayOwe(ty(l)) = true`. Indeed, take any refused list and replace every index by an arbitrary l. The projected list is unchanged, so refusal persists. By `ends` some present v in the new list has `G.owes(ty(l),v) = true`. Apply `mayOwe`. The list need not be a singleton. The conclusion concerns the image of ty. Merely declaring a file name does not supply a refusal.

Keep the inherited instance and the precise mixed instance distinct. For the former, a distinguishing code δ outside ordinary and passive codes can be treated as due on every leaf type for purposes of `owes`, even on invalid combinations. Admit place end exactly when no present δ occurs, and take the possible-duty bound true throughout. This illustrates the inherited permutation condition. It does not justify the precision required by TS-031. For an unknown pure result whose possible duty follows this bound, materialization followed by a nonconsuming copy retains the possible duty at the first end of h. Check that obstruction separately from a known constant.

For a separate typed-transport argument use `πΘ(l,c) = (ty(l),c)` and require

`∀ e e′ q q′ ls ls′ k, Perm(map(πΘ,ls),map(πΘ,ls′)) → (E(e,place(q,ls),k) ↔ E(e′,place(q′,ls′),k))`.

Keep the full domains of TS-054. The inherited law implies this condition by forgetting types. The converse fails for a common numeric code due at one type and neutral at another. For the precise independent-phase instance use `G.owes(t,v) = Due(t,v)`, `G.mayOwe(t) = (∃ v, Due(t,v))` and TS-031's absence test over the listed pairs. Establish the other five targets, the typed condition and TS-055 jointly on that instance. This alternative is a condition on the justification of typed transport. It neither changes the inherited law nor satisfies that law by substitution.

Under the typed condition, establish preservation and reflection of `Owing` for every corresponding transferred part on successful O4 and on each transfer of a successful C5. Retain the applicable independent premises. For O4 keep the input kernel invariant, source part membership and actual correspondence. For C5 keep the input and output invariants, original source indices, distinct destination roots, no duplicate entries, membership in the transfer list, source and destination usability, source part membership and correspondence in the extended tree. Derive the typed permutation from actual leaf bijections, contents and the type equalities required at each transfer. For C5 preserve the correspondence through later transfers. Neither transfer nor creation discharges or creates the transported duty by itself. Do not assume the typed permutation of the results, or the conclusion to be proved. The concurrent execution proof remains with the concurrent part.

### TS-057 · Coverage and responsibility

For every claimed judgment establish the actual input facts, operation contracts, path demands, designated ends, legal prefixes and effects on the machines concerned. Keep the declaration result, request judgment, representation correspondence and physical realization distinct. An operation trace alone supplies no acceptance judgment. An unsupported operation in one calculation supplies no source rejection. Establish the actual judgment route for stored follow and library extensions. Do not substitute a supplied designation for the required holder read.

For content coverage account for the relevant states and requests, including those whose legality must still be established. For the ordinary fragment prove the O8 target and the O4 leaves meet its ordinary-class conditions. An implication on existing correspondents alone cannot prove that every source leaf has one. Preserve the kernel and holder invariants, soundness of any declared separation and content preservation by extensions. Establish effects of O3, O9, O10, O12, O13 and O7 on their own domains. A change of holder by itself generates no reads-from edge. Atomic and synchronized contents need their own arguments. Preserve the distinction between event safety on its covered fragment and any stronger projection requiring a single representative.

The type implementation owns the published judgments and exact declaration checks. Providers own their premises, including capacity, compatibility, protection of availability and separation. Representation suppliers own the mapping, decoding, provenance and storage guarantees they use. The interface part of Specification 4 owns complete call composition, dependencies, guards, exits and borrow delivery. Its concurrent part owns eligibility in use, interference, restitution and ordering. Specifications 5, 6, 7, 8, 9, 10, 11, 12 and 13 retain respectively the applicable compile-time computation, inclusion, numerical, representation, module, library, interoperability, notation and compiler-realization obligations. Preserve S3's assignments, including B2-R08, L6/B1-R02 in B3.12.1, B4-O04, B4-O11, B4-O13 and B4-O16 in B4.9, B7.41 and B8. Keep the scope of EX-04 for separation and EX-20 for copy, transfer and validity. A limitation of evidence cannot remove a required check or transfer its responsibility.
