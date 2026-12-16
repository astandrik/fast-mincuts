"""Literal cut enumeration and reverse search for the five-vertex example.
No libraries beyond Python 3.10+ are required. Labels identify vertices, not arcs.
"""
from collections import deque
from itertools import combinations
import json

labels = "shabt"
edges = {"sh": 5, "ha": 2, "hb": 2, "at": 1, "bt": 1}

def capacity(side):
    return sum(w for (x, y), w in edges.items() if (x in side) != (y in side))

def names(side):
    return "".join(v for v in labels if v in side)

def main():
    source = labels[0]
    dest = labels[1:]
    sides = [frozenset(vertices) for k in range(1, len(labels))
             for vertices in combinations(dest, k)]
    assert len(sides) == 2**len(dest)-1
    costs = {s: capacity(s) for s in sides}
    values = {u: min(costs[s] for s in sides if u in s) for u in dest}
    minimum = {u: [s for s in sides if u in s and costs[s] == values[u]] for u in dest}
    far = {u: frozenset.union(*minimum[u]) for u in dest}
    far[source] = frozenset(labels)
    assert len(set(far.values())) == len(labels)  # no contractions here
    assert all(far[u] in minimum[u] for u in dest)
    up = {v: {u for u in labels if v in far[u]} for v in labels}
    assert all((a in up[b]) == (far[b] <= far[a]) for a in labels for b in labels)
    parents = {v: {u for u in labels if far[v] < far[u] and not any(
        far[v] < far[w] < far[u] for w in labels)} for v in labels}
    assert max(map(len, parents.values())) == 2
    assert not any(all(x not in up[y] and y not in up[x] for x, y in combinations(triple, 2))
                   for cone in up.values() for triple in combinations(cone, 3))
    a, t = "a", "t"
    assert edges[a+t] == 1
    common = up[a] & up[t]
    lca = {u for u in common if not (common & (far[u] - {u}))}
    todo = deque([a, t])
    expanded, halt = set(), set()
    while todo:
        v = todo.popleft()
        if v in expanded or v in halt:
            continue
        if v in common:
            halt.add(v)
            continue
        expanded.add(v)
        todo.extend(sorted(parents[v]))
    less = {u for u in dest if min(costs[s] - int((a in s) != (t in s))
                                    for s in sides if u in s) < values[u]}
    separates = {u for u in dest if any((a in s) != (t in s) for s in minimum[u])}
    assert lca == {"a"} and halt == {"h", "a"} and halt - lca == {"h"}
    assert expanded == up[a] ^ up[t] == {"b", "t"}
    assert less == separates == {"a","b","t"}
    print(json.dumps({
        "all_sides": {names(s): costs[s] for s in sides},
        "values": values, "minimum": {u: list(map(names, minimum[u])) for u in dest},
        "far_with_dummy_source": {u: names(far[u]) for u in labels},
        "parents": {u: names(parents[u]) for u in labels},
        "endpoints": [a, t], "common": names(common), "lowest": names(lca),
        "halts": names(halt), "exclusive": names(expanded), "decreased": names(less)
    }, indent=2))

if __name__ == "__main__":
    main()
