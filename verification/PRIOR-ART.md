# Related results and limits of the claims

Literature check on 16 December 2026. The two manuscripts pose different questions. This note records the sources most likely to imply a claimed bound or change its interpretation. A search of public material cannot exclude an unindexed paper, private draft or simultaneous discovery.

## Single-source sensitivity

| Source | Existing guarantee | Where the comparison changes |
|---|---|---|
| [Bhanja, Parter and Petruschka, v2, Theorem 1.2](https://arxiv.org/pdf/2607.00894v2#page=4) | For fixed source, the fast structure uses O(n^{3/2}) space. A single failure test takes O(log n), and reporting costs O(log² n) amortized per reported vertex. Insertion already has a constant point test and constant amortized cost per reported vertex. The paper also gives a linear-space structure with linear reporting time. | We ask for the fast queries in O(n) words, with worst-case O(1) membership and O(1+k) total listing for either unit update. The additive one matters when k = 0. |
| [The same work, §9.1 and Lemma 9.1](https://arxiv.org/pdf/2607.00894v2#page=31) | The authors identify the space for ancestry and lowest common ancestors (LCAs) of the farthest-mincut DAG as an obstacle. Their construction already uses the width-two property of individual ancestor sets. | In the new representation each vertex uses paths in two forests of the input DAG. The paths remain consistent across different ancestor sets. Path-record storage in the cactus is a separate cost. |
| [Beyond Gomory–Hu, Theorem 1.1](https://arxiv.org/pdf/2611.06478#page=4) | O(n) space. For a chosen pair of terminals, O(n) time prepares its units and order. Subsequent separation tests for that pair take constant time. | Here only the source is fixed. Destinations may change on every query, and listing is output-sensitive over these destinations. The two-stage guarantee alone does not give those bounds. |
| [Bhanja, Kenneth-Mordoch and Petruschka, Theorems 1.3–1.5](https://arxiv.org/pdf/2609.31290#page=5) | Insertion in weighted graphs, including a linear-space all-pairs procedure with constant amortized time per possible vertex pair. | The denominator counts all possible pairs. The fixed-source list bound depends on the changed vertices. |
| [Choudhary and Saggi, December 2026](https://arxiv.org/abs/2612.22792) | Sensitivity for isolating and Steiner cuts with multiple updates. | The terminal constraints, supported updates and output differ. The present result concerns a single independent unit change to the initial graph. |

### Structural inputs

The paper inherits the setup of extreme sides, anchor replacement, representatives and the split versus whole-node distinction. Compare [Baswana, Gupta and Knollmann](https://doi.org/10.1007/s00453-022-00978-0) and [Bhanja et al., §§4–8](https://arxiv.org/pdf/2607.00894v2). The Boolean criterion is credited to that framework. The terminal-trace argument is an independent derivation designed for verification.

For the normalized cactus and the projection statements, see [Baswana and Pandey, v4, Theorems 9, 13 and 14](https://arxiv.org/pdf/2503.06266v4) and [Beyond Gomory–Hu, Theorems 2.3 and 2.4](https://arxiv.org/pdf/2611.06478). In particular, [Lemma 41 of the former](https://arxiv.org/pdf/2503.06266v4#page=34) already uses a linear number of flows in the terminal count to build a connectivity carcass. The one-flow-per-destination method here accounts for the full preprocessing of this index and reuses the same residual data for all constrained tests. Its mathematical starting point is the classical [Picard–Queyranne description of all minimum cuts](https://publications.polymtl.ca/5993/1/EP-R-79-15_Picard.pdf). The count of flow calls is an implementation guarantee, with no separate claim of priority or optimality for that count.

## Covering reachability by forests

The requested relation is the union of the reflexive reachabilities of spanning out-forests of the input. For a reachable pair, a single forest must contain a complete path with those very endpoints. Arcs may be shared across forests. The order of operations matters. Taking transitive closure after pooling the forest arcs would allow a path to change colours. Adding every transitive arc can change the value, as in the supplement's eight-root example.

| Source | Comparison |
|---|---|
| [Dilworth, 1950](https://doi.org/10.2307/1969503) and [Bosek and Micek, 2006](https://dmtcs.episciences.org/articles/3473/download) | Dilworth covers one order by chains. The adaptive game permits shrinking a label's colour set in a single upgrowing presentation. The lattice of maximum antichains is an established tool. The present difficulty is consistency at shared vertices of many overlapping ancestor sets. |
| [Bosek and Micek, §4, 2005](https://ruj.uj.edu.pl/bitstreams/646a3c30-b8e9-4516-9c41-7752bf6a36a1/download) and [Kloch, Proposition 3 and Theorem 4](https://rml.tcs.uj.edu.pl/rml-42/06-kloch.pdf) | The adaptive width-two value of two is already known. We require consistency across overlapping ancestor sets. The choice must be a single input parent for each colour at a shared vertex. |
| [Chen and Chen, ICDE 2011](https://www.acs.uwinnipeg.ca/ychen2/conferencePapers/DE110024.pdf) | Their introduction allows sharing of tree edges and retains a remaining graph. Its width is global. The forest objective requires exact coverage of all reachable pairs by the forests alone. |
| [Chen, Chen and Zhang, recursive DAG decomposition](https://www.acs.uwinnipeg.ca/ychen2/journalpapers/TKDE3220191.pdf) | Tree subqueries can have transformed endpoints. Edges in a recursively derived graph can represent paths of the input. These distinctions are explained in their introduction and in the discussion of the derived graph. |
| [Bulteau et al., SEA 2025](https://doi.org/10.4230/LIPIcs.SEA.2025.9) | The incremental reachability index uses chain partitions under global width. That width can be arbitrarily large even at local width two. |
| [Hörsch and Szigeti, §2.3](https://arxiv.org/pdf/2006.16190v3) | Packing arc-disjoint arborescences under prescribed reachability differs in both arc sharing and choice of pairs. |
| [Assadi, Hoppenworth and Wein](https://arxiv.org/pdf/2504.11256) | Their covering objects are DAGs and the objective concerns approximating distances. In our question even a DAG input has to be represented by out-forests. |
| [Chechik and Lifshitz](https://arxiv.org/pdf/2611.04731) | A directed tree-pair has an in-tree and an out-tree. The stretch bound depends on round-trip distance, which may be infinite on a DAG with comparable distinct vertices. The number of pairs touching an individual vertex is also a different measure. |

### Limits of the bounded-target assertion

The rank-word construction in the supplement needs at most k strict visible targets. This holds for an antichain R at local width k, but need not hold for a general R. Prior arborescence packings impose disjointness or prescribed root requirements of another kind. We do not infer a lower bound on all labeling schemes from the number of forests. The sharper preprocessing count via monotone layer search is a sufficient upper bound for computing the forest tables.

## Search scope

The search used alphaXiv, primary papers and web indexes, including the public author publication lists of [Koustav Bhanja](https://sites.google.com/view/koustav-bhanja/publications) and [Merav Parter](https://www.weizmann.ac.il/math/parter/publications). Search families included single-source mincut sensitivity, edge insertion and failure, farthest mincut DAG ancestry, cactus reconstruction, recursive DAG decomposition, spanning-tree compression of transitive closures, directed tree covers, local width, online adaptive chain partitions and reachability label schemes.

No source in the examined material supplied the same combined guarantees. The closest comparisons should be refreshed against new versions before circulation. The proof obligations, exact data model and limitations are summarized in [VERIFICATION.md](VERIFICATION.md).
