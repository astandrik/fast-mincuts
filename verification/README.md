# Verification files for two graph algorithms papers

This archive accompanies *Constant-time sensitivity queries for single-source mincuts in linear space* and *How many forests preserve reachability in a DAG?* The two papers share a Lean project and a test suite. Either PDF carries the complete set of verification files. Extract the ZIP before running the commands below.

[Verification map](VERIFICATION.md) · [Formal statements](STATEMENTS.md) · [Prior work](PRIOR-ART.md)

For the DAG paper, start with the [forest-cover checks](#forest-cover-checks). For both papers, the [Lean instructions](#lean-verification) explain how to build and replay the proofs. A successful integrity check validates files and saved outputs. A fresh Lean build is a separate step.

## Single-source mincuts

Fix the source of an undirected multigraph. A query removes one present edge copy or inserts one unit edge. Does the minimum cut value from the source to a given vertex change? Which vertices change? The index uses **O(n) words**, with worst-case **O(1)** time for one vertex and **O(1+k)** time for all k affected vertices. Every query starts from the same original graph. The index is static.

For a connected graph the builder uses one maximum flow per nonsource vertex. It reuses the resulting minimum-side bases for every question at construction time. The conservative construction bound is O(m+n⁶). A conservative bound on working storage is O(m+n⁴) words. The stored index discards the temporary matrices and witnesses. The reference code is designed to make correctness testable. No wall-time advantage is claimed.

## Start here

Use Python 3.10 or later and a C++17 compiler with the bit-count and trailing-zero builtins provided by GCC and Clang. Run commands from the extracted directory containing this file.

```sh
python3 -IB check.py --test-mutations
python3 -IB run_tests.py
```

The first command checks the files against the manifest, the inner ZIP against the editable Lean sources, and the recorded proof and test evidence. It also tests three deliberate corruptions in a temporary copy. The second compiles the CLI and the short tests in an empty directory. It runs the examples and checks monochromatic routes. Both commands work offline.

| Check | Command |
|---|---|
| Short suite with Clang and undefined-behaviour checks | `python3 -IB run_tests.py --cxx clang++ --ubsan` |
| Full enumerations including all seven-vertex cases and interval tests | `python3 -IB run_tests.py --all` |
| Two explicit DAGs on either side of the singleton-colour obstruction | `python3 -IB code/obstruction.py` |
| Construct colours and replay paths with a fixed rule | `python3 -IB code/routing.py` |

## Forest-cover checks

For DAGs with every ancestor set of width at most k, the forest paper bounds the number of spanning input forests required to cover the reachability relation using one forest per witnessing path. At k = 3 the known range here is 4 to 48. Page 10 of that paper gives the sharp value 2^(k−1) for antichain targets, including roots. Comparable targets in the same view can make its cardinality larger than its width. The unrestricted sharp value remains open. Run `python3 -IB code/targets.py` to check all 32,768 graph/subset combinations on five vertices.

## Run a query

```sh
RUN="$(mktemp -d)"
c++ -std=c++17 -O3 code/mincuts.cpp -o "$RUN/mincuts"
"$RUN/mincuts" < code/example.in
```

The first line is `n m s` for n vertices, m input edge records and source s. Vertices are numbered from zero. Each of the next m lines is `x y w` for a positive integer multiplicity w of the undirected edge. Repeated records add. Query lines run to end of file.

| Line | Output |
|---|---|
| `- x y u` | 1 if removing one existing copy changes the minimum cut to u, 0 otherwise |
| `+ x y u` | 1 if inserting one copy changes the minimum cut to u, 0 otherwise |
| `- x y -1` or `+ x y -1` | Count followed by all affected vertex IDs, each once, in traversal order |

An example deletion in [the input](code/example.in) affects exactly vertices 2, 3 and 4. See the [expected output](code/example.out). The caller guarantees the queried deletion is legal. The finished index does not retain an edge dictionary. A loop has no effect and the source is never reported. The C++ driver uses signed int IDs, positive int multiplicities and 64-bit capacities with a checked total. The quadratic split inventories use size-based indexing. Storage still has to fit on the machine. It handles disconnected graphs by indexing the source component separately. The capacity matrix, minimum-side bases and other auxiliary workspace are discarded before queries.

## Lean verification

The [inner project](source-lean.zip), also provided as [editable sources](lean/README.md), contains 43 local modules and no binary objects. Use Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, Git and Python 3.10+. The manifest pins nine external packages.

For a new checkout with elan and Lake the setup may download dependencies. Keep the manifest unchanged.

```sh
set -eu
RUN="$(mktemp -d)"
unzip -q source-lean.zip -d "$RUN"
PROJ="$RUN/source-lean"
(cd "$PROJ" && lake exe cache get && lake build ForestProofs && lake --no-build build ForestProofs)
TC="$(cd "$PROJ" && lean --print-prefix)"
PKGS="$PROJ/.lake/packages"
python3 -IB audit/verify_lean.py --toolchain "$TC" --packages "$PKGS" --report "$RUN/report"
```

For offline verification set `TC` to the matching Lean prefix, `PKGS` to the parent of the nine built Git checkouts and `RUN` to a new temporary directory. Then run just the last command above. Both local builds used a pre-existing dependency cache with checked revisions. A network installation of all dependencies was not tested. The direct route always recompiles the local modules from zero. It replays each module with leanchecker, then replays the entire closure with `leanchecker --fresh MincutAudit`. The outer reader runs independently on these objects. Exact diagnostic fingerprints and serialized object receipts are toolchain-specific. The kernel replay alone can also be run via the inner README.

### What a successful proof run means

The expected final messages are `PASS: 43 modules, 523 named checks and both kernel replays.` and `PASS independent reader and 51 type controls`. Only the three standard Lean axioms occur in the checked project closure. The [formal statements guide](STATEMENTS.md) distinguishes the original graph results from the transfer under a projection representation. The C++ program, RAM cost and the general cactus representation are outside the formalization. The higher-width results have their own scope in the supplement.

The manifest describes this frozen release. Work in a copy to experiment with changes. The supplied hashes are consistency checks and have no external signature. Neither proof reader uses private research sessions.
