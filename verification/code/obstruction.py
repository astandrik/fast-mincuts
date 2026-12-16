#!/usr/bin/env python3
"""Explicit reduced and transitively closed controls for the forest lower bound."""
from itertools import combinations, product
import json


def need(ok, msg):
    if not ok:
        raise ValueError(msg)


def example(n):
    # Parallel labels are unnecessary. Each row lists actual parents.
    parents = [() for _ in range(n)]
    pairs = {}
    for a,b in combinations(range(n),2):
        pairs[a,b] = pairs[b,a] = len(parents)
        parents.append((a,b))
    wedges = []
    for a in range(n):
        for b,c in combinations([i for i in range(n) if i != a],2):
            l,r = pairs[a,b],pairs[a,c]
            wedges.append((len(parents),a,b,c,l,r))
            parents.append((l,r))
    return parents,wedges


def closure(rows):
    ancestors = []
    for v,ps in enumerate(rows):
        need(all(p<v for p in ps), "topological numbering")
        ancestors.append({v}.union(*(ancestors[p] for p in ps)))
    return ancestors


def check_cover(rows, fs):
    actual = closure(rows)
    covered = [{i} for i in range(len(rows))]
    for values in fs:
        f = [() if p is None else (p,) for p in values]
        for j,s in enumerate(f):
            need(set(s) <= set(rows[j]), "not an input arc")
        for out,reached in zip(covered,closure(f)):
            out.update(reached)
    need(actual == covered, "monochromatic reachability mismatch")


def audit(n):
    parents,wedges = example(n)
    above = closure(parents)
    largest = 0
    for v,cone in enumerate(above):
        for w in parents[v]:
            need(not any(w in above[z] for z in parents[v] if z!=w), "redundant arc")
        for i in range(1,len(cone)+1):
            if any(all(u not in above[w] and w not in above[u] for u,w in combinations(s,2))
                   for s in combinations(cone,i)):
                largest = max(largest,i)
    need(largest == 3, "width")
    # The unique two-step route to each private root forces a singleton
    # colour conflict for any two equally charged incidences at a root.
    shortage = 0
    for v,a,b,c,l,r in wedges:
        need(above[l] & above[r] == {a}, "incorrect overlap")
        need({q for q in parents[v] if b in above[q]} == {l}, "left route")
        need({q for q in parents[v] if c in above[q]} == {r}, "right route")
        for left in product([a,b],repeat=3):
            for right in product([a,c],repeat=3):
                if left.count(b)!=1 or right.count(c)!=1 or left.index(b)!=right.index(c):
                    continue
                # Even allowing an unused colour, no bottom assignment works.
                for choice in product([None,l,r],repeat=3):
                    hits = {left[i] if j==l else right[i] for i,j in enumerate(choice) if j}
                    need(not {b,c} <= hits, "singleton conflict escaped")
                shortage += 1
    need(shortage==3*len(wedges), "all collision classes")
    edge_count = sum(len(row) for row in parents)
    # The sharp positive threshold uses a regular tournament on seven roots.
    d = 3 if n<=7 else 4
    f = [[None]*len(parents) for _ in range(d)]
    short = [[None]*len(parents) for _ in range(3)]
    for i in range(n,len(parents)-len(wedges)):
        x,y = parents[i]
        if d==3:
            if (y-x)%7 > 3:
                x,y = y,x
            for j in range(3):
                f[j][i] = y if j+1==(y-x)%7 else x
        else:
            for j in range(4):
                f[j][i] = (x,y)[j%2]
        for j in range(3):
            short[j][i] = (x,y)[j%2]
    for v,a,b,c,l,r in wedges:
        if d==3:
            choices = next(z for z in product([l,r],repeat=3) if set(z)=={l,r} and
                           {f[i][p] for i,p in enumerate(z)}=={a,b,c})
        else:
            choices = (l,l,r,r)
        for i,p in enumerate(choices):
            f[i][v] = p
        u = next(i for i in range(3) if short[i][l]==b)
        w = next(i for i in range(3) if i!=u)
        third, = {a,b,c}-{b,short[w][r]}
        short[u][v],short[w][v],short[3-u-w][v]=l,r,third
    check_cover(parents,f)
    check_cover([tuple(s-{i}) for i,s in enumerate(above)],short)
    rows = n*(n-1)//2
    if d==4:
        need(rows>3*n,"insufficient pigeonhole gap")
    return dict(roots=n,vertices=len(parents),arcs=edge_count,width=largest,wedges=len(wedges),
                forced_conflicts=shortage,middle_rows=rows,singleton_slots=3*n,
                reduced_forest_number=d,closed_forest_number=3)


if __name__ == "__main__":
    print(json.dumps([audit(n) for n in [7,8]],indent=2))
