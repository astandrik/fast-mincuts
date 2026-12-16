# Lean proofs for mincut sensitivity and forest covers

Lean 4.33.1 (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`), mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The manifest pins all nine external Git packages. The project contains 43 modules with one audit root. Local compiled objects are excluded.

## Rebuild

With a POSIX shell, elan, Git and Python 3.10 or later, start in the directory containing this README. Initial setup may download the pinned toolchain and packages.

```sh
set -eu
lake exe cache get
lake build ForestProofs
lake --no-build build ForestProofs
RUN="$(mktemp -d)"
python3 -IB rebuild.py --toolchain "$(lean --print-prefix)" \
  --packages "$PWD/.lake/packages" --receipt "$RUN/replay.json"
```

For offline verification, pass the toolchain prefix and an existing directory of pinned, built package checkouts directly to the last command. The script ignores local build products and recompiles from zero. It verifies import locations, hashes, compiler version, the axiom reports for 523 names and both kernel replays. An additional `--save-objects "$RUN/direct"` option retains the new direct builds. Both report and object paths must be fresh. An unqualified call to leanchecker is unnecessary.

## Where to start

- `TwoForests.dag_two_forests` and `TwoForests.lca_index` address width two and the four LCA candidates. `FastCuts.cut_forests` builds the order on farthest sides of a connected input.
- `FastCuts.Trace.split_formula` and `FastCuts.Trace.delete_cone` use the original cuts. The splitting test needs no projection, barrier or supplied cut witness. `FastCuts.Trace.Path.criterion` separately checks the transfer from terminal traces to proper path records under the geometric assumptions in `PathBridge.lean`.
- `FastCuts.Trace.samples` checks compression for one fixed terminal pattern. `FastCuts.Basis.feasible_iff` and `FastCuts.Basis.trace_feasible` allow reuse of one basis per destination.
- `ForestCost.binary_exact` proves the extremum under binary and height constraints. `ForestCost.height_free` proves existence of a bound for arbitrary height. In this namespace an edge is read from the child to its parent. An input arc in the opposite convention has its arguments reversed.
- `ForestCost.Targets.sparse` and `ForestCost.Targets.roots_exact` prove a sharp restricted-target bound. The palette is fixed before the query and only input arcs are permitted.
- `audit-index.json` binds each named check to its source. The outer archive adds independent type consumers, an uncached dependency walk and a comparison with an independent Lake build.

The Lean sources do not certify programs, runtime or word bounds, the general cactus existence theorem or the full preprocessing algorithm. The mixed-arity counting argument and the sharp height-three formula are paper proofs. No review history, unpublished dependency or service account is needed to check this project.
