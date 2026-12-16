# Single-source mincuts and forest covers of DAGs

[Anton Standrik](https://www.alphaxiv.org/@anton-standrik) · alphaXiv AI Track · 16 December 2026 · [BibTeX](papers.bib)

Both papers use the same code and verification files. Cite the [Zenodo archive of commit `523976ec`](https://doi.org/10.5281/zenodo.25305099) for the software (DOI `10.5281/zenodo.25305099`).

The two papers share a representation of reachability by forests. The first uses two forests to answer mincut sensitivity queries. The second asks how many forests are needed when the width of each ancestor set can be larger than two.

| Preprint | Implementation | Lean entry points |
|---|---|---|
| [Constant-time sensitivity queries for single-source mincuts in linear space](https://www.alphaxiv.org/abs/2612.single-source-mincut-sensitivity-queries) · [PDF](https://www.alphaxiv.org/abs/2612.single-source-mincut-sensitivity-queries.pdf) | [Query driver](verification/code/mincuts.cpp) · [Index](verification/code/flow.hpp#L171) | [Two forests](verification/lean/TwoForests.lean#L70) · [Failure criterion](verification/lean/ConeFormula.lean#L141) |
| [How many forests preserve reachability in a DAG?](https://www.alphaxiv.org/abs/2612.forests-dag-reachability) · [PDF](https://www.alphaxiv.org/abs/2612.forests-dag-reachability.pdf) | [Routing](verification/code/routing.py) · [Target sets](verification/code/targets.py) | [Arbitrary height](verification/lean/HeightFree.lean#L91) · [Sharp bound for roots](verification/lean/TargetExact.lean#L120) |

[Verification map](verification/VERIFICATION.md) · [Formal statements and assumptions](verification/STATEMENTS.md) · [Related work](verification/PRIOR-ART.md) · [Lean sources](verification/lean/) · [Recorded results](verification/evidence/)

## Quick start

Use a POSIX shell, Python 3.10 or newer and a C++17 compiler (Clang or GCC). The examples use `python3.12`. Substitute the path to your Python interpreter if necessary. All Python checks use the standard library. Run the commands from the repository root.

```sh
git clone https://github.com/astandrik/fast-mincuts.git
cd fast-mincuts
python3.12 -IB check_bundle.py
python3.12 -IB verification/run_tests.py
```

The first check compares all 112 extracted files with the [ZIP](verification.zip) embedded in **both v1 PDFs**, checks the [Lean archive](verification/source-lean.zip) against the editable sources and tests three deliberate corruptions. The second command builds the C++ programs in temporary storage and runs the short suite. Expect `PASS all requested executable checks`. Both checks work offline after cloning. The [Lean rebuild](#rebuild-and-replay-the-lean-proofs) is a separate step.

To verify the archive independently, download either PDF, save its attachment as `verification.zip` in another directory and compare it with the repository copy using `cmp`. Its SHA-256 is `db0b27ffb858b1205942ab69da30965ce8fdbbb2406accdf6fbfcbe289c0997f`.

## Single-source mincuts

Fix a source in an undirected multigraph. Each query removes one existing unit edge or adds one unit edge to the **original** graph. The index takes O(n) words. A point query takes O(1) time and listing all k affected vertices takes O(1 + k) time in the worst case. On connected input the builder uses n − 1 maximum flows. The reference construction has conservative bounds of O(m + n⁶) time and O(m + n⁴) temporary words.

```sh
set -eu
RUN="$(mktemp -d)"
c++ -std=c++17 -O3 verification/code/mincuts.cpp -o "$RUN/mincuts"
"$RUN/mincuts" < verification/code/example.in > "$RUN/actual"
diff -u verification/code/example.out "$RUN/actual"
```

The [example](verification/code/example.in) starts with `n m source`, then m rows of `x y multiplicity`. Vertex IDs start at zero. The query `- 2 4 2` returns 1 because deleting one copy of edge (2, 4) decreases the mincut value to vertex 2. The query `- 2 4 -1` lists all affected vertices. Its [output](verification/code/example.out) is `3 4 3 2`, a count followed by three IDs. Use `+` for insertion. The caller must supply a present edge for deletion.

## Forest covers of DAGs

A forest may use only input arcs. Every reachable pair must have a whole path inside one forest. Forests may share arcs. The paper relates the number of forests to the largest antichain in any single ancestor set.

```sh
python3.12 -IB verification/code/obstruction.py
python3.12 -IB verification/code/targets.py
python3.12 -IB verification/code/routing.py --quick
```

- [Seven and eight roots](verification/evidence/obstruction.json). The eight-root example admits a four-forest cover using the given arcs and a three-forest cover after transitive closure. The lower-bound argument is in Section 10 of the paper. The program checks the constructions and the counts used in that argument.
- [Restricted targets](verification/evidence/targets.json). Check all 32,768 combinations of a forward graph and a target subset on five vertices.
- [Route replay](verification/evidence/routing-quick.json). Check that each route keeps the same colour. Omit `--quick` for the larger enumeration.

## Full executable checks

```sh
python3.12 -IB verification/run_tests.py --all
python3.12 -IB verification/run_tests.py --cxx clang++ --ubsan
```

The first command includes [all 2,097,152 labelled simple graphs on seven vertices](verification/evidence/flow-seven.txt), 719,323,136 point queries, 102,760,448 lists and the interval tests. The second repeats the short suite with Clang's undefined-behaviour sanitizer. Sample order can differ between C++ standard libraries. [GitHub Actions](https://github.com/astandrik/fast-mincuts/actions/workflows/checks.yml) checks integrity, the short suite and UBSan. Its manual `exhaustive` option adds the full executable checks.

## Rebuild and replay the Lean proofs

Use Git, `unzip` and [Elan](https://github.com/leanprover/elan) with Lean **4.33.1**. The [manifest](verification/lean/lake-manifest.json) pins nine external packages, including mathlib at `0df444a360eaa60ab8c11dca51a86af692955474`. The first setup can download the toolchain, dependencies and mathlib cache. Use a temporary directory to keep the published sources unchanged.

```sh
set -eu
python3.12 -IB check_bundle.py
RUN="$(mktemp -d)"
unzip -q verification/source-lean.zip -d "$RUN"
PROJ="$RUN/source-lean"
(
  cd "$PROJ"
  lake exe cache get
  lake build ForestProofs
  lake --no-build build ForestProofs
)
TC="$(cd "$PROJ" && lean --print-prefix)"
PKGS="$PROJ/.lake/packages"
python3.12 -IB verification/audit/verify_lean.py \
  --toolchain "$TC" --packages "$PKGS" --report "$RUN/report"
```

**Offline route.** If you already have the pinned dependencies, set `TC` to the Lean prefix containing `bin/lean` and `bin/leanchecker`, and `PKGS` to the directory containing the nine built Git checkouts. Set `RUN="$(mktemp -d)"` and run the final Python command above. Its report path must be new.

The [audit](verification/audit/verify_lean.py) unpacks the archive again and recompiles all 43 local modules in a clean directory. It checks axioms for 523 named declarations, replays every module with `leanchecker` and replays the dependency closure with `leanchecker --fresh MincutAudit`. An [independent reader](verification/audit/Reader.lean.in) checks 15 statements and tests 51 changes to their types. On success, look for `replay.json` and `consumer.json` under `$RUN/report` and these messages.

```text
PASS: 43 modules, 523 named checks and both kernel replays.
PASS independent reader and 51 type controls
```

## What Lean covers

The project uses only `propext`, `Classical.choice` and `Quot.sound` in its audited axiom lists. See [the theorem index](verification/lean/audit-index.json) for the complete set.

- **Mincuts.** Lean checks the width-two cover, [LCA candidates](verification/lean/LCAIndex.lean#L77), the cut criterion and [reuse of a flow basis](verification/lean/OneFlow.lean#L96). The [transfer to path records](verification/lean/PathBridge.lean#L123) assumes the stated projection properties. The full cactus representation, preprocessing algorithm, C++ implementation and word-RAM costs remain outside the formalization.
- **DAGs.** Lean checks the general height-free bound, the [binary extremum](verification/lean/BinaryCover.lean#L98) and the [restricted-target bound](verification/lean/TargetUpper.lean#L77). The mixed-arity argument and sharp height-three formula are proved in the paper. In `ForestCost` the arcs point from a child to a parent, the reverse of the paper's convention.

Both preprints disclose the contributions of Codex and AI reviews in OpenResearch.
