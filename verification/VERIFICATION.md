# What has been checked

Numbered sections refer to *Constant-time sensitivity queries for single-source mincuts in linear space*. The forest supplement is the companion paper *How many forests preserve reachability in a DAG?*

## 1. Executable evidence

The tested query implementation is in [local_width_two.hpp](code/local_width_two.hpp), [selected_paths.hpp](code/selected_paths.hpp) and [cut_queries.hpp](code/cut_queries.hpp). The polynomial entry point is `cuts::SourceIndex` in [flow.hpp](code/flow.hpp). [build.hpp](code/build.hpp) and [skeleton.hpp](code/skeleton.hpp) reconstruct the skeleton and compile temporary minimum-side witnesses. The two input generators are deliberately different.

| Driver | Independent check and scope |
|---|---|
| [check.cpp](code/check.cpp) | Warshall closure and literal incomparable triples, a separate per-cone colouring, cover tests, all ordered pairs of every accepted DAG on up to seven vertices with a fixed topological order. Five-vertex control where neither ordinary tree LCA is a real answer. Sampled larger inputs and two 200,000-vertex families. |
| [range_test.cpp](code/range_test.cpp) | Direct scanning of minima and maxima for three fields under five block sizes. Checks every requested ancestor and interval, including boundary offsets and intervals requiring six pieces. |
| [verify_cuts.cpp](code/verify_cuts.cpp) | Builds from the full cut family of a small connected instance. Checks both splitting and nonsplitting branches separately, field provenance for all proper paths in the reconstructed skeletons, point tests, lists and child witness orientation. This builder is exponential and restricted to small inputs. |
| [verify_flow.cpp](code/verify_flow.cpp) | Uses the polynomial construction in the CLI. Tests against a separate exhaustive minimizer for each update, including disconnected sources, loops, repeated directions, equal projections, two LCAs and unequal overlaps. Two 81-vertex families exercise multiword vertex sets. |
| [verify_reconstruction.cpp](code/verify_reconstruction.cpp) | Recomputes the full minimum-side families, directed separations, endpoint masks and all subpaths of projected edges. Deletes bridges or pairs of nonadjacent cycle edges from the reconstructed cactus to read off the canonical partitions. Verifies all feasible pivots for a reachable child. |
| [routing.py](code/routing.py) | Constructs a witnessing colour on the requested target set. Replay uses only that colour, the vertex, the graph and the fixed target set. |
| [targets.py](code/targets.py) | Checks all graph/subset combinations on five topologically ordered vertices. Tests exact replay of a constructed rank word and allows paths outside the requested set only along input arcs. |
| [obstruction.py](code/obstruction.py) | Constructs the seven- and eight-root examples from the supplement, computes width by antichains, checks reduced arcs and verifies paths of positive covering certificates. |
| [four_vertices.py](code/four_vertices.py) | Extreme-side data agree, but the two graphs give opposite answers on a common failure. The C++ residual-flow driver has a second check on this pair. |
| [five.py](code/five.py) | The reverse-search stopping set need not equal the lowest common ancestors. |
| [referee_cases.py](code/referee_cases.py) | Conversion of an anchor witness, the failure of a hierarchy pruning shortcut and the alternative all-pairs reduction on all connected simple graphs on 4, 5 and 6 vertices. |

The fixed-source seven-vertex counts use different denominators.

- [DAGs](evidence/dag.txt) have a fixed topological order and 21 possible arcs. The 1,527,015 accepted inputs give 74,823,735 ordered queries. The 1,400,688 queries with two minima require set equality, not one successful match.
- [Connected simple inputs](evidence/finite-seven.txt) number 1,866,256. The 59,456,208 updates count each present undirected pair once for removal and each unordered distinct pair once for insertion.
- [All simple inputs](evidence/flow-seven.txt) number 2,097,152 with source 0. Each counts 28 unordered insertions including loops and both orders of each present edge on deletion. Thus there are 102,760,448 listing calls and 719,323,136 point calls including the source. The two builders share the query code. The independent oracle for checking results uses direct capacity minimization.

During doubling the short-row index checks that each terminal endpoint comes from the same record node and endpoint kind. Matching values in unrelated fields cannot satisfy that check.

The polynomial constructor computes a compressed family of witnesses per feasible terminal pattern. It stores no per-query result cache. The small builder is retained to audit intermediate geometry. These are correctness checks, not speed measurements. A combined address-sanitizer attempt on an earlier prototype stalled during runtime initialization before main on this host. This package claims only the listed successful undefined-behaviour checks.

### Construction and projection checks

On every flow-based input the number of calls is the size of the original source component minus one. For the all-simple seven-vertex test the [record](evidence/flow-seven.txt) has 12,118,080 calls. The number of destination queries includes the source. A source point is always false.

[Reconstruction evidence](evidence/reconstruction.txt) covers 83,934 input instances. This count includes all connected labelled simple graphs of sizes 2 through 6, the connected five-label family with multiplicities 0, 1, 2, 1,200 seeded examples and 11 fixtures. The families overlap. Across 56,841 reconstructed skeletons the audit recovers 93,102 canonical splits. It checks every source-free terminal pattern against the full family of minimizing sides, including 9,390,686 ordered tests. For graphs with at most six labels it tries all assignments of inside, outside or free status for each destination. The count is 152,651,610. It checks the least and greatest sides for feasible assignments.

For each permitted choice of endpoint pivots the audit also compares the four record predicates with direct queries on the oriented trace families. There are 2,336,398 destination checks inside cones, including 344 overlap hits. A separate control changes a component flag, changes a projection and loses a terminal pattern. Each of these three alterations must fail for its own reason. The short sanitizer run uses 812 inputs. A further fixture on six labels checks the limitation in §19. A missing complementary side with mask 28 must be recovered from the original basis. This extra check is independent of the instance counters.

## 2. Formal proofs

The [Lean ZIP](source-lean.zip) contains `audit-index.json` with the source line of each of the 523 named declarations. A declaration is a definition, structure or theorem. [Types](evidence/types.txt), the [dependency walk](evidence/inventory.jsonl), [clean direct receipt](evidence/direct.json), [Lake receipt](evidence/lake.json) and [term comparison](evidence/comparison.json) are supplied. All 822 compiled declaration records match between the two builds. Only propext, Classical.choice and Quot.sound occur in the full local proof closure. The comparison also rejects different proofs of the same proposition. The names in the following map are exact.

| Part | Formal content | Scope boundary |
|---|---|---|
| §§2–4 | `TwoForests.On.suffix`, `path_iff`, `dag_two_forests`, `Paths.exact_test`, `inherit_record`, `fork_record`, `tie_rule` | Finite order and mathematical local tests. The traversal order maintenance and RAM costs remain external. |
| §4 | `TwoForests.Cross.unique`, `four_candidates`, `selected_iff`, `lca_index` | The finite candidate predicates use a canonical painting and a top. The proxy and Euler implementations of the tree operations are not Lean programs. |
| §§5–6 | `FastCuts.insertion_rule`, `removal`, `three_minima`, `envelope_iff`, `cut_forests`, `propagate`, `four_sides`, `peak_cover` | Undirected edge lists and arbitrary orientations. `ConnectedAt` means positive capacity for every nonempty side excluding the source. |
| §§7–8 | `FastCuts.report_width`, `report_decode`, `CutRecord.eight_runs`, `endpoint_selector`, `overlapping_or` | The two-interval layout and separation/union identity are geometric input. The selector proof establishes a predecessor field at the same maximal node. No machine word model is assumed in Lean. |
| §§9–12 | `FastCuts.forced`, `convert_side`, `anchor_translation`, `overlap` | A present edge and the lowest-common-ancestor assumptions are explicit. The overlap theorem uses nested terminal sets, a minimum barrier side of the specified orientation and an overlap witness. The trace proof in §§19–20 constructs these hypotheses directly from the network. |
| §§13–18 | `FastCuts.whole_tie`, `whole_rule`, `transfer` | The first two use equality on whole-cluster cuts or an oriented witness from the rank order. Transfer is the uncrossing step in all-pairs localization. |

| §§16–17 | `FastCuts.Trace.samples`, `FastCuts.Residual.with_vertex`, `FastCuts.Basis.feasible_iff`, `FastCuts.Basis.trace_feasible` | The fixed-trace compression and re-use of minimum sides are graph facts. The closed-set lemma accepts an arbitrary relation. Establishing the max-flow correspondence, constructing the skeleton and accounting for time are separate arguments. |
| §§19–20 | `FastCuts.Trace.band_chain`, `band_between`, `ask_iff`, `in_common`, `split_formula`, `delete_cone` | On the original graph, a selected nonsource LCA with allowed anchors and a destination belonging to the cone. The final rule combines the splitting and nonsplitting cases. It needs no supplied cactus, no barrier and no equality of terminal and destination cut values. |
| §20 | `FastCuts.Trace.Path.criterion` | Instantiates the four subpath records under the explicitly itemized terminal projection properties. |
| Supplement A | `ForestCost.Routing.constant`, `two_routes`, `layer_routes`, `ForestCost.height_free` | Arbitrary height, positive local width bound. Covers use input arcs with the child-to-parent convention. The implementation cost and efficient indexing corollaries are outside Lean. |
| Supplement B | `ForestCost.binary_upper`, `ForestCost.Words.fewer`, `ForestCost.binary_exact` | The extremal statement fixes a finite witness before quantifying the number of colours. The binary formula is formalized. The mixed-arity extension and the height-three upper bound are mathematical proofs. |

The supplement also proves the restricted case in [RankBits.lean](lean/RankBits.lean), [TargetUpper.lean](lean/TargetUpper.lean) and [TargetExact.lean](lean/TargetExact.lean). The interface is `ForestCost.Targets.Serves`, with the exact roots witness `ForestCost.Targets.roots_exact`. The finite [rank-bit audit](evidence/targets.json) includes 101,008 strict demands on five-vertex ordered graphs.

The 523 names include 353 theorem statements and 170 other named declarations. The module count includes the root supplying the remaining named checks. [Reader.lean.in](audit/Reader.lean.in) has fifteen exact type checks, including the original edge-list question and the quantifier order of both forest bounds. The [51 altered types](audit/mutations.json) have to fail on the requested terms with the expected fingerprints. A changed compiler or platform can invalidate diagnostic fingerprints, so inspect the actual mismatches before interpreting this as a proof error.

### How the checks differ

- [Direct rebuild](lean/rebuild.py) matches all 43 modules against the pinned source inventory, checks imports, compiles each module and runs the ordinary and empty-environment Lean checkers. Both local object trees began empty.
- [External consumer](audit/verify_lean.py) independently traverses the declarations in the new object tree. It reconstructs each named dependency set through constants, definitions, types and proof bodies. The combined closure visits 7,664 constants. The only axioms observed are `propext`, `Classical.choice` and `Quot.sound`.
- [Object comparison](audit/compare.py) checks the direct and Lake environments against one another including proof terms. On this toolchain the serialization difference is a package-name extension. Exchanging that field in temporary serializations reproduces the other hashes in both directions. Neither temporary serialization is imported. A control with a different proof of the same type must be rejected.

## 3. Remaining mathematical dependencies

The linear-space mincut index uses the normalized cactus, its forced-side and projection facts, and standard tree and order-maintenance algorithms. [STATEMENTS.md](STATEMENTS.md) details exactly where those enter. The choice of a storage layout, the word-RAM cost of the packed selectors and the correctness of the complete executable are outside Lean. The finite and proof checks serve different purposes.

The manuscripts disclose AI assistance. Private AI review carries no implication of acceptance by a venue, human review or a certificate of publication priority.

### Preprocessing accounting

Take n vertices in the connected core and m input edge copies. See §§16–17 of the mincut paper. Every step uses a fixed global source.

| Phase | Sufficient time |
|---|---|
| Read input, collect components and aggregate capacities | O(m+n²) |
| A dense Edmonds–Karp flow for each nonsource destination | O(n⁶) |
| Obtain all principal closures through residual searches | O(n⁴) |
| Check at most O(n³) terminal prefixes and O(n²) record tests | O(n⁵) |
| Recover the split structure and all endpoint signatures | O(n⁵ log n) |
| Rank the anchor profiles including repeated membership scans | O(n⁶) |

Total preprocessing is O(m+n⁶). The supporting sides, profiles and input storage fit in O(m+n⁴) working words. The returned index retains O(n) words. For disconnected input the component pass covers the entire input, and the core uses only its own vertices. No query reruns a flow.
