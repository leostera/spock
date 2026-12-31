# What the Lean proofs establish

The [paper](../../docs/papers/typed-tla.tex) fixes its artifact at v0.16.0 (`d0c9d45`).
The [language design](../../docs/rfds/RFD0001-spock-language.md), the other RFDs and this directory
continue to evolve. Use the theorem statement at the linked source revision when applying a result.
A proof about an abstract transition relation still requires evidence that the implementation
constructs that relation. None of these theorems certifies the complete executable.

## Values, expressions and actions

Compare the paper's value domains, operational semantics, static soundness and well-definedness
sections with RFD0001 and the [compiled engine](../../docs/rfds/RFD0004-compiled-engine.md).

* [Syntax](TypedTLA/Syntax.lean) defines the core judgments. `HasValType` permits duplicate
  set elements and repeated map keys. Atom values omit the source sort and its cardinality.
  A representation invariant is needed to interpret arbitrary input environments as mathematical
  sets, partial functions and disjoint atom sorts.
* [Order](TypedTLA/Order.lean) proves comparison laws on the encoded values and uniqueness of
  the minimum of a nonempty finite set. `forall_order_indep` takes a total Boolean predicate.
  Reordering a predicate that can fail requires a separate definedness argument.
* [Eval](TypedTLA/Eval.lean) proves that a successful evaluation has the **widened** type.
  `canonSet_strict` and `canonSet_eq_iff` give strict order and extensionality after
  canonicalization. Raw lists `[1,1]` and `[1]` still differ under structural equality.
  Neither interval membership at a state boundary nor success follows from expression typing.
* [Actions](TypedTLA/Actions.lean) treats returns, bindings, requirements, choices and alternatives.
  Under `wdAction`, enumeration reports no error and candidate membership agrees with
  `semAction`. The type theorem widens candidate types. The engine still has to check the
  declared state bounds when admitting candidates.
* [TypeCheck](TypedTLA/TypeCheck.lean) turns a successful structural check into
  a derivation of `HasType` or `HasActionType`. `infer_hint_witness` accepts an
  integer insertion with a matching empty-set hint and rejects a Boolean hint.
  `checkAction_error_witness` rejects a mistyped second branch and accepts an
  integer action that yields both a successor and a division error. Definedness
  remains a separate obligation. The checker skips subtyping and covers only
  this Lean syntax. There is no proof of equivalence to Rust type inference.
* [Structs](TypedTLA/Structs.lean) covers positional record operations and nested binary sums.
  `matchArmsExpr_hasType` checks both branches, including the final unused alternative.
  Arm evaluation assumes freshness for internal bindings such as `__sum`. A source-level name
  resolver and a simulation of every named expression remain separate obligations.
* [ClosuresTry](TypedTLA/ClosuresTry.lean) relates registered closures at equal evaluation fuel.
  Exhaustion and several errors share `none`. The `Result` translation needs a fresh identifier
  bound and agreement on user variables. Both evaluators truncate signed division toward zero.
  The model covers a restricted expression language and omits the full Rust `Option` lowering.
* [BitVec](TypedTLA/BitVec.lean) proves round trips, signed order, checked overflow, agreement
  in range and shift guards. Totality alone cannot identify the correct saturated endpoint.
  Transfer to mathematical integers requires agreement and absence of overflow.
* [Float](TypedTLA/Float.lean) relates canonical bit patterns, ordering and extrema. The rounding
  lemmas assume the supplied grid shift and prove arithmetic on scaled integers. Correct decimal
  tokenization, choice of scale and complete parser behavior require further proofs.
* [Rational](TypedTLA/Rational.lean) proves exact arithmetic for normalized rational numbers.
  The inline word results cover bounded numerator and denominator fields and comparison
  products. Checked intermediate overflow in the runtime's general rational arithmetic is separate.
* [TraitsSROA](TypedTLA/TraitsSROA.lean) rules out repeated explicit consumption under ownership
  and freshness assumptions. A yield may still duplicate or omit a live handle in this calculus.
  Effect summaries must be closed under direct facts and calls. `sroaStateIso` constructs
  an isomorphism for matching shapes and duplicate-free leaves with fixed background slots.
  Applying the transfer lemmas requires showing that the emitted layout satisfies these conditions.

## Induction, algorithms and finite observations

* [Inductive](TypedTLA/Inductive.lean) proves expression definedness adequacy.
  `wd_inv_sound` obtains invariant definedness from initialization and preservation.
  Requiring it on every state satisfying the inductive predicate would also constrain
  unreachable states. `reachable_wd_induction` permits current definedness when proving
  successor definedness. The abstract predicates must still be connected to the
  [generated obligations](../../docs/rfds/RFD0009-contracts-and-proofs.md).
  `math_int_refines_i64` assumes overflow freedom and initial and transition agreement.
  In `empty_overflow_region_counterexample`, both agreement obligations hold trivially
  because the region is empty, even though the concrete system violates the invariant.
* [EPR](TypedTLA/EPR.lean) decides satisfiability for the encoded function-free, sorted,
  existential-universal fragment with nonempty carriers. The proof starts with the matrix.
  The source-to-matrix translation of maps, domains, records and definedness obligations
  needs its own countermodel-preservation proof.
* [Fixpoint](TypedTLA/Fixpoint.lean) bounds stabilization by the length of a complete
  enumeration for a monotone operator. Duplicate entries may weaken the bound.
  A missing state invalidates the completeness premise.
* [Trace](TypedTLA/Trace.lean) equates a nonempty observed prefix's frontier with its
  witnesses. A labeled edge must belong to the underlying relation. Erasing labels can admit
  a stutter that would fail a second, disabled label. The [trace format](../../docs/rfds/RFD0008-trace-validation.md),
  initial labels and arbitrary hidden paths between observations need separate validation.
* [Refinement](TypedTLA/Refinement.lean) maps initial states and steps, allowing mapped
  stutters. Pullback tests equality **after** mapping. Temporal transfer also requires a
  [fairness argument](../../docs/rfds/RFD0005-refinement.md) for the mapped behavior.
* [Constraints](TypedTLA/Constraints.lean) relates visited endpoints to an independently
  defined `InteriorWalk`. Every earlier expansion must pass the constraints. The final edge or
  state may cross a boundary. An endpoint theorem alone gives no arrival-specific check.
* [Symmetry](TypedTLA/Symmetry.lean) assumes a canonical representative and equivariance
  of initialization, transitions and the invariant. Minimum choice gives an explicit failure
  under permutation. The group enumeration and the checker for those assumptions are separate.
* [Views](TypedTLA/Views.lean) proves that discoveries have concrete traces. Completeness and
  shortest violation depth require invariant and successor congruence. The counterexamples
  show how a [view](../../docs/rfds/RFD0007-symmetry-and-views.md) can hide safety or liveness violations.
* [COI](TypedTLA/COI.lean) assumes projection of initial states, transitions, observations
  and terminality plus lifting from **each** compatible dead-field assignment. Inductive
  transfer also needs an inhabitant for the discarded fields. Dependency inference and
  unrestricted liveness preservation lie outside the result.
* [POR](TypedTLA/POR.lean) derives full-graph reachability by induction on earlier parent
  discoveries. The graph must satisfy expansion and ample-set provisos, including disabled
  dependencies and the cycle condition. Mask independence requires frame and read determinacy.
  The four-to-three-state example demonstrates actual reduction. General shortest-path
  preservation and validation of the computed masks remain outside the proof.

* [SleepSets](TypedTLA/SleepSets.lean) compares two sequential breadth-first searches
  over deterministic action instances. Under closure, preservation of state constraints
  by sleepers, and commutation, both searches have identical discovery order, parent
  marks and generated counts after each expansion. Sleeping a constraint writer can
  lose a reachable state. This model leaves runtime footprint inference, parallel level
  barriers and any connection to the Rust engine unproved.
* [HoistCaching](TypedTLA/HoistCaching.lean) models hoisting, lazy caching, let sinking and
  invariant-guard loop break over `List Val × Bool` actions: it preserves successor lists
  and whether an error occurs, not which error is reported or its precedence. Exact
  error-order claims rest on Rust tests, not these proofs. `invariant_guard_break_equiv`
  assumes an infallible prefix (`hnoErr`); Rust's fallible-prefix break-floor raising is
  sound but unproven here. `vm_memo_sound` assumes the memoized 0-arg function body is a
  fixed pure/deterministic result, and does not prove the Rust memoization guards.
* [LazyDomains](TypedTLA/LazyDomains.lean) proves the Pascal rank-interval subset slicing,
  subset-guard narrowing (with an `Except ε` model that preserves the error value for two
  guards), and guarded-map/type-domain streaming equivalences. These are abstract models of
  the algorithms; they do not prove the Rust lowering or full compiler error precedence.
* [LazySets](TypedTLA/LazySets.lean) proves exact semantic equivalence and error-preservation
  boundaries for the zero-opcode lazy set lowerings: lazy `min`/`max`, unified `is_empty`
  and disjointness (including the early-exit merge behind `Op2::Disjoint`), filtered identity
  counting, membership and unordered quantifier streaming, and order-preserving `each_bind`
  streaming. The short-circuiting counterexamples show where totality premises are required.
  These proofs concern the abstract evaluator and do not verify the Rust compiler's lowering
  choices or error precedence.

## Graph representations and semantic diff

* [CompactGraph](TypedTLA/CompactGraph.lean) proves that the flat fixed-width word arena with
  collision-checked lookup and lazy decoding matches eager list storage (keyed and unkeyed),
  that CSR construction preserves successor lists and edge counts (including padded truncated
  frontiers), and that representative-based canonical projection and lazy HML predicate
  rendering match eager label tables. The hash function is arbitrary; the proof does not
  verify the Rust arena layout, parallel search, or memory budgets.
* [GraphIso](TypedTLA/GraphIso.lean) proves the specification-level soundness and completeness
  of the isomorphism verifier, initial structural invariants and active-cell directed
  refinement, twin-class reindexing, and prefix-fixing orbit pruning with verified
  automorphisms (plus counterexamples when pruning conditions are dropped). It proves the
  verifier specifications, not the Rust linear-time implementations; `NotIsomorphic` without
  a certificate remains a search/invariant conclusion.
* [BisimSim](TypedTLA/BisimSim.lean) proves Paige–Tarjan partition refinement soundness and
  completeness, split-DAG HML witness soundness (including the live initial predicate), strong
  bisimulation quotient invariance for strict and stuttering completed simulation, and the
  soundness of positive support and negative rank certificate verifiers, with counterexamples
  for dropped deadlock and monotonicity conditions. It proves the verifier specifications, not
  the Rust solvers; `NotBisimilar` without a certificate remains a search conclusion.

## Temporal and probabilistic reasoning

The relevant specifications are [liveness](../../docs/rfds/RFD0006-liveness.md),
[branching and bounded properties](../../docs/rfds/RFD0012-branching-and-bounded-properties.md)
and [temporal quantification and guarantees](../../docs/rfds/RFD0027-temporal-exists-and-guarantees.md).

* [Temporal](TypedTLA/Temporal.lean) proves stuttering invariance for the encoded logic on
  infinite behaviors. Enabledness and taken actions use state changes. Duality of the two
  guarded step constructors negates **both** the action and the companion formula.
  A source normalizer must preserve the truth value on stutters.
* [Tableau](TypedTLA/Tableau.lean) requires `StateBased` for the NNF translation and the
  final violation theorem. This excludes both step constructors recursively. Requiring
  the root and discharging eventualities rules out the empty tableau assignment.
  Equivalence to the executable generalized Büchi builder remains open.
* [FairCycle](TypedTLA/FairCycle.lean) proves existence of a reachable fair stuttering
  witness or closed walk, possibly with repeated vertices. A fair stuttering state may have
  outgoing edges. A deadlock may enable an external fair action. The result leaves SCC
  search, strong-fairness pruning and witness extraction to the implementation.
* [Branching](TypedTLA/Branching.lean) proves selected fixed points for progressing paths,
  including the treatment of deadlock. Fair reachability assumes a correct fair-continuation
  seed predicate. The bisimulation theorem takes matching whole behaviors in both directions.
  A local edge check requires its own lifting argument.
* [Bounded](TypedTLA/Bounded.lean) counts state changes. The trace `u,u,u,v` reaches `v`
  within one change. The reachability and dynamic programming theorems apply after bounds
  are assigned. Resolving named formulas and shadowed bounds is separate.
* [DeadlineSplit](TypedTLA/DeadlineSplit.lean) characterizes failure of the
  [bounded response check](../../docs/rfds/RFD0012-branching-and-bounded-properties.md)
  on a progressing behavior. The first change beyond the budget can already
  satisfy the goal. At a terminal state within budget, the goal must still
  be absent for a failure. `boundary_witness` tests both cut positions.
  `progress_required` shows why stuttering forever with an enabled exit
  breaks this characterization. The proof uses total state predicates and
  weak fairness of Next. It leaves diagnostic extraction and any additional
  model fairness conditions to the implementation.
* [Past](TypedTLA/Past.lean) distinguishes prefix locality (`PastOnly`) from invariance
  (`StutterSafe`). Raw previous and weak previous can observe inserted ticks. The Boolean
  monitor covers once, historically and since. Packed storage, partial predicates and the
  other previous operators require additional correspondence results.
* [Probability](TypedTLA/Probability.lean) proves a support fixed point and the absence
  of an avoiding trap. The infinite-run theorem assumes `StepFair`. The quantitative
  cylinder bounds use uniform branching and state-based schedulers. With unbounded
  distribution choices, a scheduler could give the goal probability 2⁻ⁿ at step n ≥ 2.
  The union bound then permits positive probability of avoiding it forever despite
  positive support at every step.
* [TemporalOps](TypedTLA/TemporalOps.lean) includes the empty prefix in safety closure.
  The safety monitor needs the stated satisfiability conditions. Finite hidden branching
  lets the belief construction splice finite witnesses into an infinite behavior.
  The general LTL result assumes correct input recognizers on all typed behaviors.
  `StepNBA.withValuation_prefix_iff` and `StepNBA.guarantees_iff` carry the shared endpoint
  between consecutive steps over finite state and control types. Two separately realizable
  edges may still be incompatible. For step-only predicates that depend solely on
  equality of the two full valuations, `StepNBA.uniform_live_iff` proves that control
  liveness suffices from every valuation. All literals on an edge must agree on one
  stay or change decision. A change needs two distinct values in the typed domain.
  The proof assumes that the predicates meet this condition. It does not verify
  the Rust classifier or table builder. Projection requires a stutter-invariant language.
  The edge-based weak complementation result is described below. General rank-based
  complementation on projected accepting edges and executable antichain pruning remain open.

`fair_prefix_iff` constructs a fair behavior from legal prefix steps and a fair suffix.
`guarantees_on_fair_paths_iff` applies this to `guarantees(F, G)` under shift-invariant
fairness. A prefix under test must occur on a fair model behavior. Extending that prefix to satisfy F or G
can use **any typed valuation**, including unreachable ones. When
extensions cannot be classified exactly, `guarantees_of_prefix_bounds` and
`not_guarantees_of_prefix_bounds` give separate sufficient conditions for a pass
and a failure. At each length n, a possible F prefix requires a witnessed G
prefix of length n + 1 for a pass. A witnessed F prefix with no possible G
extension proves a violation. The theorems require sound upper and lower bounds.
They do not license treating a possible continuation as a witness.

`StepNBA.grid_live_iff` compares two products of field domains. Each class
represented on one side must occur on the other, with at least two distinct
members there whenever the original class has at least two. The step relation
must agree for matching endpoint classes and per-field equality patterns.
`StepNBA.match_move` constructs the next valuation from any matching source.
`StepNBA.grid_live` transports an infinite accepting path without changing its
control sequence. These results concern suffixes starting at a matched pair.
They assume the same accepting controls and leave initial-state matching,
partition construction and the reduction to ordinary Büchi acceptance to the
caller.

`StepNBA.row_live_iff` proves the smaller construction used for interval
steps. An edge of `StepNBA.byRow` exists if some pair of concrete values
in the two rows takes that edge. Provided step truth depends only on the
two rows and the per-field equality pattern, `row_step_iff` shows that
every source value in the row admits such a move. `lift_row_path` threads
the chosen values through an infinite path. Erasing this hypothesis would
be unsound. In `row_uniformity_counterexample` a single Boolean transition
from false to true becomes an accepting loop when its field is erased.

`StepNBA.row_nonstutter_iff` characterizes moves between inhabited rows of a
product with some fields required equal and others required different.
It includes the case where both endpoints share a row but a nonfixed field
can change inside its class. The field domains are independent. No argument
here establishes that a correlated subset has the same moves.

For total comparisons of a single integer field against literals,
`integer_guard_witness_iff` proves that it suffices to try the lower bound,
each literal, and its successor, restricted to the declared interval.
All comparisons at the same instant share one value. The result allows arbitrary
Boolean combinations. The explicit checker uses the signed 64-bit interval
for Int and its nonnegative half for Nat, with wider arithmetic for cuts.
The separate `integer_guard_tails_iff` result covers mathematical integers
and naturals using strict outer bounds beyond the literals.
`guarantees_integer_guard_iff` relates the interval result to an eventual
state predicate when the field's image is exactly the declared interval.

`integer_guard_product_iff` chooses one representative per field for the
joint comparison profile. All guards on a field share that representative.
`guarantees_integer_guard_product_iff` requires the joint image of the fields
to cover the full product of declared intervals. Individual field bounds
alone would permit correlations that exclude some combinations.

The implementation uses signed interval constraints for state guards and
a product of interval classes for supported step guards. The proofs do not
verify the Rust lowering, order propagation, remainder analysis, finite
evaluation, search budgets or the classification of individual predicates.
A resource limit can stop the check. Unresolved prefix obligations produce
an inconclusive error and leave the property unchecked.

### Source contracts and separating examples

[TemporalContracts](TypedTLA/TemporalContracts.lean) compares RFD0027 with
[Specifying Systems §16.2.4, p. 316](https://lamport.azurewebsites.net/tla/book-21-07-04.pdf#page=334).
For the same total predicates and continuation domains, `tlaWhilePlus_iff` decomposes
TLA+ while-plus into the Spock prefix test and an implication on the infinite behavior.
The implication follows from the prefix test when the consequent is safety. Translating
untyped variables to bounded types can change the continuation domain even for a
safety property. Verifying the migration pass and its safety classification remains open.

The following examples in [TemporalContracts](TypedTLA/TemporalContracts.lean),
[TemporalAdequacy](TypedTLA/TemporalAdequacy.lean) and [TemporalOps](TypedTLA/TemporalOps.lean)
each establish both sides of a distinction on a concrete input. [Audit.lean](Audit.lean)
checks that both names in each pair refer to theorems and that the witness proves
a conjunction without premises. The meaning of the two sides still requires review.

| Claim under review | Distinguishing example | Implementation obligation |
| --- | --- | --- |
| `tlaWhilePlus_of_safety` | `whilePlus_progress_counterexample` keeps a bit false forever while every prefix permits progress. | Preserve the implication on import when the safety shortcut cannot be justified. |
| `safety_guarantees_iff_monitor` | `vacuity_requires_definedness` puts a division by zero on opposite sides of a false conjunct. | Preserve demanded errors and short-circuiting on fair roots before declaring vacuity. |
| `guarantees_general_ltl_bfs_iff` | `guarantees_model_agreement_insufficient` replaces recognizers by ones that agree on all model behaviors. Either verdict can flip. | Prove recognition over all typed continuations, including the empty prefix. |
| `StepNBA.row_live_iff` | `row_uniformity_counterexample` fabricates a loop by merging two endpoints. | Establish uniformity and independence for the actual guards and fields. |
| `enabled_on_view` | `projected_fairness_counterexample` distinguishes weak from strong fairness on a two-state cycle. | Count the same projected changes for enabled and taken actions, including enabled actions outside Next. |
| `safety_existsVar_iff_belief_nonempty` | `hidden_step_required` changes the hidden bit before the sole visible move. | Close beliefs under hidden moves. Compare quantifier duality on each behavior before quantifying over model paths. |
| `LiveProjection.fast_path_iff` | `StepTNBA.mixed_cycle_counterexample` alternates accepting and rejecting edges in a single control loop. | Prove one of the two weakness checks before using the breakpoint update. |

### Hiding and accepting edges

`StepTNBA.breakpoint_iff` gives the meaning of the two-set update in
[exists_var.rs](../../crates/spock_engine/src/temporal_ext/exists_var.rs).
Without a weakness assumption it complements the existence of a run whose edges
are **eventually all accepting**. Büchi acceptance needs only infinitely many
accepting edges. For a weak input automaton, `projected_weak_persistence` bridges
this gap by tracking visits inside hidden paths. `projected_weak_initial_bits`
discharges the assumptions and exhibits both outcomes on one machine.

[LiveProjection](TypedTLA/LiveProjection.lean) keeps the model vertex paired
with the projected control. `live_satisfies_rule` and `mask_iff_live` characterize
the unique solution of the SCC update by reachability of a cycle through an
accepting edge. `masked_accepting_run_iff` preserves each accepting run on legal
paths. `fast_path_iff` allows either weak input controls or homogeneous internal
edges in each reachable product SCC. `split_loops` demonstrates why restriction
to legal paths matters. The result assumes correct initial pairs, product edges,
acceptance labels, the mask recurrence and stutter invariance of the input language.
Verifying the generated graph, SCC traversal and packed sets remains open.

The three [executable oracles](../../redteam/README.md) compare observable answers
on finite fragments. Fairness checks enumerate recurrent subgraphs and replay
reported loops. Quantifier checks enumerate hidden transitions over one visible
jump and validate projected traces against possible lifts. Prefix checks compute
reachability over concrete typed values, including states outside the observed
graph. These tests do not establish arbitrary formula translation, general
complementation, evaluation order for partial atoms or correctness under resource
exhaustion.

## Optimizations and instrumentation

* [Ghost](TypedTLA/Ghost.lean) connects the taint judgment to erasure in the total
  expression model. Fair-liveness transfer requires action projection, lifting, exclusion
  of ghost-only action changes and inclusion of the fair action in `Next`. The language
  permits fairness on another action. Erasing its only differing ghost write can change
  which edges count as taken. Dropping a computation that might fail also needs justification.
* [CoverageTransforms](TypedTLA/CoverageTransforms.lean) relates execution of caller and
  write probes to their goals. Stuttering probes preserve reachability. Transferring
  a shortest witness assumes no earlier witness. The proof excludes arbitrary step-property
  preservation and leaves queue ordering and [probe generation](../../docs/rfds/RFD0016-test-generation.md)
  to the checker.
* [CollectionDomains](TypedTLA/CollectionDomains.lean) characterizes membership for
  union, powersets and total maps over finite lists. The empty domain has one map
  even if the codomain is empty. The size-first powerset and the GPU mask model
  select the same sublists. They may enumerate them in different orders. Interpreting
  the lists as sets and maps requires canonical inputs with distinct keys. These
  theorems leave representation limits and evaluation order to the implementation.
* [GpuLowering](TypedTLA/GpuLowering.lean) proves the balanced Boolean fold preserves
  short-circuit results, including errors. Wide-set packing preserves the input **masked**
  by the supplied possible bits. If analysis drops bit zero of a singleton mask, a live
  value is lost. The analysis, device layout and [Metal execution](../../docs/rfds/RFD0010-gpu-model-checking.md)
  need separate checks.
* [TypeDirectedOpts](TypedTLA/TypeDirectedOpts.lean) proves local identities, separation
  of small constructors from the empty set, and packing round trips for fitting fields.
  The modular addition and subtraction identities use Lean bitvectors. An integer offset
  computed in natural numbers still needs a width check. Correct slot classification,
  fallback storage and emitted instructions are independent obligations.

## How to extend the claims

Start with an explicit source judgment and a separately defined target operation.
Show that the premises hold for a concrete, nontrivial example. Try a counterexample
with one premise removed. For a compiler or search procedure, prove that the actual
construction supplies the hypotheses of the transfer theorem. Keep a runtime regression
for any gap that changes a verdict. The [dependency audit](Audit.lean) and kernel replay
check trust in the resulting terms. They cannot detect an inaccurate model.
