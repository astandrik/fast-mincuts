"""Independent finite control for restricted-target reachability.

A colour is a bit word. During replay each step uses only that word, the
unchanged target subset, and the current vertex. The witness generator can
use the requested vertex, which is never passed to the replay rule.
"""
from itertools import combinations
import json


def require(ok, message):
    if not ok:
        raise ValueError(message)


def graph(code,n):
    return tuple(tuple(j for j in range(i) if (code >> (i*(i-1)//2 + j))&1) for i in range(n))


def evaluate(parents, totals):
    n = len(parents)
    above = []
    for v, row in enumerate(parents):
        anc = {v}
        for w in row:
            anc |= above[w]
        above.append(anc)
    for mask in range(1<<n):
        targets = {i for i in range(n) if (mask>>i)&1}
        views = [sorted((anc & targets)-{v}) for v,anc in enumerate(above)]
        cap = max(map(len,views))
        colours = 1<<max(cap-1,0)
        totals["views"] += 1
        if all(x not in above[y] and y not in above[x] for x,y in combinations(targets,2)):
            totals["antichains"] += 1
        # The first hop towards a selected vertex is always an actual input arc.
        hop = {}
        for v,possible in enumerate(views):
            for target in possible:
                hop[v,target] = next(w for w in reversed(parents[v]) if target in above[w])
        by_colour = []
        for colour in range(colours):
            reach = []
            for v,possible in enumerate(views):
                ans = {v}
                if possible:
                    rank = (colour & ((1<<(len(possible)-1))-1)).bit_count()
                    ans |= reach[hop[v,possible[rank]]]
                reach.append(ans)
            by_colour.append(reach)
        for v in range(n):
            reached = set.union(*(walk[v] for walk in by_colour))
            require(reached <= above[v] and reached & targets == above[v] & targets, "target set")
            for x in views[v]:
                sizes = []
                u = v
                while u!=x:
                    sizes.append((len(views[u])-1,views[u].index(x)))
                    u = hop[u,x]
                length, ones, colour = 0,0,0
                for new,rank in reversed(sizes):
                    require(0<=rank-ones<=new-length, "rank change")
                    colour |= ((1<<(rank-ones))-1)<<length
                    length,ones = new,rank
                require(colour<colours and x in by_colour[colour][v], "constructed colour")
                totals["strict"] += 1
                totals["hops"] += len(sizes)


def main():
    stats = dict(views=0,antichains=0,strict=0,hops=0)
    n=5
    for code in range(1 << (n*(n-1)//2)):
        evaluate(graph(code,n),stats)
    require(stats["views"]==32768 and stats["strict"]>0, "coverage")
    print(json.dumps(stats,sort_keys=True,indent=2))


if __name__ == "__main__":
    main()
