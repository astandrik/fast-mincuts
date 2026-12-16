# Reading the formal statements

[Literal input](audit/Reader.lean.in) · [Printed types](evidence/types.txt) · [Source index](lean/audit-index.json)

This is a source-to-statement map. The text was checked by separate consumer expressions in Lean. The comparison of the mathematical definitions with the prose remains a matter for readers. The ordinal numbers below are the fifteen positive checks at the end of the reader. For each theorem the complete quantifier order is retained there.

## 1. Networks and the failure criterion

The graph is a list of ordered pairs. Its cut capacity counts list entries with exactly one endpoint in the side. Reversing the written order has no effect, identical entries contribute separately, and loops contribute zero. A minimum side for u contains u, excludes s and has cost at most that of every other such side. A freely oriented optimum may contain the source.

[CutLogic.lean](lean/CutLogic.lean) defines the cost, source sides, separation predicate and changes by one copy. The independent reader reconstructs them from pairs and vertex sets. Check 2 reads one deletion. Checks 3 and 4 combine the graph, a specified cone, anchors and the compiled record predicates. Their key inputs are listed below. The two statements differ in whether the present edge is a membership assumption or already at the head of the input list.

| Input or condition | Where it comes from |
|---|---|
| V | Finite set of labels, arbitrary type and no fixed numbering. |
| Fintype V | Allows maximization, finite unions and the bounds on a finite family. |
| G | List of edges. In check 4 this is the list **after** the deletion. |
| s | Fixed source. The top node is the entire vertex set. |
| u | Destination. The minimum-side statements for check 4 imply u differs from s. |
| x | First endpoint of the present edge. |
| y | Second endpoint. No inequality is required in the cut predicate. |
| a | Anchor for x. |
| b | Anchor for y. |
| M | A member of the range of farthest sides. It is a set with a witness of representability. |
| Present edge | Check 3 takes either list orientation. Check 4 uses the graph formed by prepending (x,y) to G. |
| Lowest, first comparison | The farthest side of x is a subset of M. |
| Lowest, second comparison | The farthest side of y is a subset of M. |
| Lowest, minimality | Every represented W containing both farthest sides and contained in M equals M. |
| Proper node | M differs from the top. Source handling is separate. |
| Left anchor | a is x or its farthest side contains that of x and is a proper subset of M. |
| Right anchor | The corresponding condition for b and y. The child pivots in the algorithm satisfy these conditions. |
| In the cone | M is contained in the farthest side of u. |
| Original value r | In check 4 a minimum u-side of the original graph has cost r. |
| New value t | In check 4 a minimum u-side of the tail graph G has cost t. |

The cluster of M consists of vertices whose farthest side equals M. For a terminal side, both parts of the cluster are nonempty and the cost is the capacity of M. Its trace is the intersection with the cluster. The direction x inside and y outside is fixed before forming the family of traces. Anchor variations are witnessed by possibly different terminal sides at the same trace. In each record the lower constraint is an intersection and the upper exclusion is the complement within the cluster of the union. Empty record families return false.

- [CutTraces.lean](lean/CutTraces.lean) restricts a source optimum to the farthest side, preserving the entire trace and all anchor memberships. It proves nesting of the directed family using the actual edge.
- [TraceIntervals.lean](lean/TraceIntervals.lean) proves interpolation among realized traces, plus downward and upward persistence of the two anchor alternatives.
- [TraceRecords.lean](lean/TraceRecords.lean) proves that each of these intervals is read by one constrained separation record, with both empty and nonempty cases.
- [SplitQuery.lean](lean/SplitQuery.lean) derives the terminal barrier and both anchor positions. The old conditional [overlap proof](lean/Overlap.lean) is called with these witnesses.
- [ConeFormula.lean](lean/ConeFormula.lean) combines the overlap and gap cases, then the whole-node cases. Check 4 requires the equivalence between the strict decrease t < r and a disjunction of the two branches. The proof does not assume a path decomposition, complexity model or precomputed answer.

### Where the geometric input enters

Checks 10 and 11 separately reconstruct the constructor and use of [PathBridge.lean](lean/PathBridge.lean). These hypotheses are needed to evaluate the trace predicates by the specific path index. All the structural assertions refer to the terminal cluster and its realized minimum traces. None refers to the queried destination's answer.

| Field or bound | Required interpretation |
|---|---|
| n | Number of edges on the oriented, nonempty edge projection. |
| p | First index outside the left anchor prefix. |
| q | First index in the right anchor suffix. |
| 0 < n | Supplied only in the active splitting branch. |
| p ≤ n | A zero prefix is allowed. |
| q ≤ n | A zero suffix is allowed. |
| l | Tail-side terminal sets indexed by edges. |
| r | Head-side terminal sets indexed by edges. |
| sides, containment | For each edge both sets lie in the terminal cluster. |
| sides, existence | Each set separately contains a terminal. |
| hit | Incidence of an edge with the canonical split of a trace. |
| unique | A canonical split uses at most one edge of the proper path. |
| ends | The oriented subpath predicate is equivalent to an oriented outer hit with an edge in the indicated half-open range. |
| direction | The directed terminal band is exactly the outer forward separation predicate. |
| x_path | The left anchor admits both assignments exactly at a hit in the prefix. |
| y_path | The right anchor admits both assignments exactly at a hit in the suffix. |

The path criterion also requires a present edge, a proper LCA, two admissible anchors and a destination in its cone. It proves the same Boolean formula with path endpoints. The production of the above geometry follows the structural theorems cited in §§6–11 of the paper. The explicit reconstruction is a paper proof backed by an executable audit.

## 2. Preprocessing

Check 5 quantifies over a graph G, s, u and arbitrary sets of required and forbidden labels. It needs u different from s. It equates feasibility with possible inclusion of each required label and exclusion from the union of their least sides, including the minimum source-free side containing u. Empty and intersecting constraints are allowed. Check 6 fixes a proper node and a terminal that is required inside. It equates the cost test for extending any prefix with that same basis test.

Check 9 quantifies over a proper node and any nonempty trace D. There exists a family of at most |V|+1 sides of the prescribed cost, source orientation and trace **before** the choice of any optional required vertex and any forbidden set. The equivalence is required for all those choices with the source outside. For source-facing sides only membership and ordered pairs are obtained by reversing the stored tests. The six-vertex example on page 20 shows why general reversed constraints use the original basis. The family can be empty for an unrealized trace. See [OneFlow.lean](lean/OneFlow.lean) and [ResidualWitnesses.lean](lean/ResidualWitnesses.lean). Neither theorem assumes that the sample has already been computed by a correct program.

## 3. Forest covers

Check 1 uses the original descendant-oriented graph and requires two forests of cover edges. In the supplement and in checks 7, 8 and 12 through 15, an ordered pair in the relation r is read from child to parent. Every forest relation must be contained in r, must choose at most one parent per child, and must preserve reachability **within a single colour** for each ordered pair. These three requirements are expanded in the reader.

| Check | Quantifiers and scope |
|---|---|
| 7 · [binary_exact](lean/BinaryCover.lean) | For each natural h there exists a finite carrier and relation with a level assignment, consecutive levels on arcs, at most two parents and local width at most h+1. The same relation works for all palette sizes d. A d-cover exists if and only if 2^h ≤ d. |
| 8 · [height_free](lean/HeightFree.lean) | For any finite V and relation r, positive k, no loops, antisymmetric reflexive reachability, and local width at most k, there exists a cover by F(k) forests. The independent recurrence is proved equal to the implementation by induction. There is no bound on global width, indegree or height. |
| 12 · [binary_upper](lean/BinaryCover.lean) | For any relation with levels in 0 through h strictly decreasing on upward arcs and at most two parents, a cover using 2^h colours exists. Levels may be skipped. |
| 13 · [sparse](lean/TargetUpper.lean) | For any finite carrier, input relation r, h and R, a loop-free DAG with at most h+1 strictly visible designated ancestors per vertex has 2^h forests serving R. The relation is constrained only at the requested targets. |
| 14 · [antichain](lean/TargetUpper.lean) | Local width at most h+1 and an antichain of targets imply the required size bound. |
| 15 · [roots_exact](lean/TargetExact.lean) | One graded binary witness before any palette size. All its roots constitute the requested set. The cover exists exactly for d at least 2^h. |

The strict view and prefix extension of the rank code are in [RankBits.lean](lean/RankBits.lean). For each colour the test chooses a parent using the rank among the current strict ancestors belonging to R. Additional true reachabilities are permitted. The lower family uses only the need to reach individual fresh roots. A successful colour is fixed before the path begins.

Local width means that **every** finite antichain of reflexive ancestors of **any one** vertex has size at most the bound. [WordCones.lean](lean/WordCones.lean), [WordLower.lean](lean/WordLower.lean) and [FanBudget.lean](lean/FanBudget.lean) close the lower construction. The formal carrier allows repeated-letter words and unused representatives. Under the fresh-letter restriction the proof forces the same disjoint colour sets. The additional isolated vertices do not witness a lower bound.

The arbitrary-height recursion is proved in [StableFront.lean](lean/StableFront.lean), [Strata.lean](lean/Strata.lean), [SelectorPath.lean](lean/SelectorPath.lean), [LayerPick.lean](lean/LayerPick.lean) and [Synchronize.lean](lean/Synchronize.lean). [TwoTargets.lean](lean/TwoTargets.lean) and [TwoRoutes.lean](lean/TwoRoutes.lean) establish the restricted two-colour base separately in each incomparability component.

No generic mixed-arity theorem, exact height-three maximum for all k, processing-time bound or executable correctness theorem is attributed to the kernel.

## Integrity

The reader tests fifteen expected types and rejects 51 specific changes. Examples include deleting the edge premise, reversing a cone, exchanging anchors, adding an unrelated assumption, changing the logical combination, reversing a direction, shifting an endpoint, restricting height, lowering the palette and weakening the level constraint, changing the target set and inserting 65 extra propositions either separately or under a wrapper. Rejection of a changed type checks the contract. It alone says nothing about the mathematical truth of the changed statement. The complete negative cases are in [mutations.json](audit/mutations.json).
