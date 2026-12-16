#!/usr/bin/env python3
"""Construct colours and replay paths without the target as routing state.

Vertices are numbered topologically, ancestors first. rows[v] is a bit mask
of the input parents of v. This finite audit is independent of the Lean code.
"""
from collections import Counter
from itertools import combinations, product
import argparse
import json
import random


def require(test, reason):
    if not test:
        raise ValueError(reason)


def members(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length()-1
        mask -= bit


def first(mask):
    return (mask & -mask).bit_length()-1


class Routes:
    def __init__(self, rows, counts):
        self.counts = counts
        self.n = len(rows)
        self.whole = (1 << self.n)-1
        self.rows = rows
        self.roots, self.next = [], []
        for v, row in enumerate(rows):
            require(0 <= row < (1 << v), "not topologically numbered")
            targets = 0
            choices = {}
            for y in members(row):
                above = self.roots[y] | (1 << y)
                for x in members(above):
                    choices.setdefault(x, y)
                targets |= above
            self.roots.append(targets)
            self.next.append(choices)
        # The order test does not inspect the routes or their colours.
        self.apart = [self.whole ^ (mask | (1 << i)) for i, mask in enumerate(self.roots)]
        for i, mask in enumerate(self.roots):
            for j in members(mask):
                self.apart[j] &= ~(1 << i)
        self.widths = {0: 0}
        self.fronts = {}
        self.colourings = {}
        self.layers = {}

    def width(self, mask):
        if mask not in self.widths:
            x = first(mask)
            self.widths[mask] = max(self.width(mask ^ (1 << x)), 1+self.width(mask & self.apart[x]))
        return self.widths[mask]

    def front(self, mask):
        if mask not in self.fronts:
            k = self.width(mask)
            winners = []
            def extend(chosen, avail, slots):
                if not slots:
                    shade = 0
                    for u in chosen:
                        shade |= (self.roots[u] | (1 << u))
                    winners.append((shade, tuple(chosen)))
                    return
                while self.width(avail) >= slots:
                    i = first(avail)
                    avail ^= 1 << i
                    extend(chosen+[i], avail & self.apart[i], slots-1)
            extend([], mask, k)
            shade, group = min(winners, key=lambda item:item[0].bit_count())
            require(all(shade & ~other == 0 for other, _ in winners), "no minimal shadow")
            self.fronts[mask] = group
        return self.fronts[mask]

    def pairs(self, mask):
        if mask not in self.colourings:
            if self.width(mask) > 2:
                return mask, mask
            unseen, channels = mask, [0, 0]
            while unseen:
                x = first(unseen)
                stack = [(x,0)]
                while stack:
                    v, b = stack.pop()
                    if unseen & (1 << v):
                        unseen ^= 1 << v
                        channels[b] |= 1 << v
                        neighbours = self.apart[v] & mask
                        if not neighbours:
                            channels[1-b] |= 1 << v
                        for t in members(neighbours):
                            stack.append((t,1-b))
                    else:
                        require(channels[b] & (1 << v), "improper colouring")
            self.colourings[mask] = tuple(channels)
        return self.colourings[mask]

    def peel(self, k, targets):
        if (k,targets) not in self.layers:
            result = []
            active = targets
            while active:
                layer = sum(1 << i for i in members(active)
                            if self.width(self.roots[i] & active) < k)
                require(layer, "empty peel")
                active ^= layer
                result.append(layer)
            self.layers[k,targets] = result
        return self.layers[k,targets]

    def select(self, k, targets, v, colour):
        # Total on nonempty views, including colours with no eligible layer.
        mask = self.roots[v] & targets
        if not mask:
            return None
        if k == 1:
            return mask.bit_length()-1
        if k == 2:
            return (self.pairs(mask)[colour] or mask).bit_length()-1
        e, j, before, after = colour
        layers = self.peel(k,targets)
        top = max((i for i in range(e%2,len(layers),2) if mask & layers[i]),default=-1)
        if top == -1:
            return first(mask)
        layer = layers[top]
        current = mask & layer
        if top%4 != e:
            return first(current)
        if self.width(current) < k:
            chosen = self.select(k-1,layer,v,after)
        elif self.width(current) == k:
            pivot = self.front(current)[j]
            restricted = layer & self.apart[pivot]
            restricted |= layer & self.roots[pivot]
            chosen = self.select(k-1,restricted,v,before)
        else:
            chosen = None
        return chosen if chosen is not None and current & (1 << chosen) else first(current)

    def edge(self, k, targets, v, colour):
        y = self.select(k,targets,v,colour)
        require(y is not None and targets & self.roots[v] & (1 << y), "invalid target")
        w = self.next[v][y]
        require(w < v and self.rows[v] & (1 << w), "shortcut")
        return w

    def find(self, k, targets, v, x):
        mask = self.roots[v] & targets
        require(mask & (1 << x) and self.width(mask) <= k, "selection premise")
        if k == 1:
            return 0
        if k == 2:
            return 0 if self.pairs(mask)[0] & (1 << x) else 1
        layers = self.peel(k,targets)
        t = next(i for i,l in enumerate(layers) if l & (1 << x))
        layer = layers[t]
        e = t%4
        if t+2 < len(layers) and layers[t+2] & mask:
            v = first(layers[t+2] & mask)
            self.counts["common_entries"] += 1
        current = layer & self.roots[v]
        require(current & (1 << x), "entry missed the target")
        if self.width(current) < k:
            sub = self.find(k-1,layer,v,x)
            return e,0,sub,sub
        a = self.front(current)
        j = next(i for i,p in enumerate(a) if self.apart[x] & (1 << p) or self.roots[p] & (1 << x))
        pivot = a[j]
        restricted = layer & (self.apart[pivot] | self.roots[pivot])
        require(self.width(restricted & current) < k, "width did not decrease")
        before = self.find(k-1,restricted,v,x)
        while v != x and self.width(layer & self.roots[v]) == k:
            require(self.front(layer & self.roots[v]) == a, "front changed")
            v = self.edge(k-1,restricted,v,before)
            self.counts["before_steps"] += 1
        if v == x:
            return e,j,before,before
        self.counts["drops"] += 1
        return e,j,before,self.find(k-1,layer,v,x)

    def test(self, v, targets, k):
        mask = targets & self.roots[v]
        for x in members(mask):
            c = self.find(k,targets,v,x)
            u = v
            while u != x:
                # The actual walk uses only the current vertex and fixed policy.
                u = self.edge(k,targets,u,c)
                require(u == x or self.roots[u] & (1 << x), "lost path")
                self.counts["steps"] += 1
            self.counts["routes"] += 1

    def test_all(self):
        k = max(1,max(map(self.width,self.roots)))
        for v in range(self.n):
            self.test(v,self.whole,k)
        self.counts["graphs"] += 1


def heights(counts):
    # All ordered profiles of k nonempty neighbourhoods over k labels. The
    # general construction counts a direct root parent as a singleton row.
    for k in (2,3,4):
        d = (k+1)**2//4
        for sets in product(range(1,1<<k),repeat=k):
            rows = []
            for mask in sets:
                a = list(members(mask))
                rows.append([a[t%len(a)] for t in range(d)])
            chosen = {}
            main = max(range(k), key=lambda j:sets[j].bit_count())
            all_labels = 0
            for s in sets:
                all_labels |= s
            remaining = all_labels
            if sets[main] == all_labels and len(rows) + all_labels.bit_count()-1 > d:
                other = (main+1)%k
                slot = d-1 if k>2 else next(c for c in range(d) if rows[main][c]==rows[other][c])
                chosen[slot] = other
                remaining &= ~(1 << rows[other][slot])
            for root in members(remaining & ~sets[main]):
                t = next(j for j in range(k) if sets[j] & (1 << root))
                c = next(c for c in range(d) if c not in chosen and rows[t][c]==root)
                chosen[c] = t
            for root in members(remaining & sets[main]):
                c = next(c for c in range(d) if c not in chosen and rows[main][c]==root)
                chosen[c] = main
            for i in range(k):
                if i not in chosen.values():
                    chosen[next(c for c in range(d) if c not in chosen)] = i
            reached = {rows[j][c] for c,j in chosen.items()}
            require(len(set(chosen.values()))==k and reached==set(members(all_labels)), "profile")
            counts["profiles"] += 1


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--quick",action="store_true")
    args = ap.parse_args()
    counts = Counter()
    heights(counts)
    n = 5 if args.quick else 6
    for code in range(1 << (n*(n-1)//2)):
        rows = [(code >> (i*(i-1)//2)) & ((1<<i)-1) for i in range(n)]
        Routes(rows,counts).test_all()
    rng = random.Random(1848)
    for k in (3,4,5):
        for r in range(12 if args.quick else 70):
            rows = []
            for layer in range(7):
                prior = list(range(max(0,(layer-1)*k),layer*k))
                for _ in range(k):
                    m = sum(1<<v for v in prior if r==0 or rng.random() < 0.81)
                    rows.append(m)
            test = Routes(rows,counts)
            for _ in range(10):
                v = rng.randrange(test.n)
                rset = rng.randrange(1<<test.n)
                need = max(1,test.width(test.roots[v] & rset))
                test.test(v,rset,need)
                counts["restricted"] += 1
            if r==0:
                test.test_all()
    require(counts["drops"] and counts["common_entries"],"missing phases")
    print(json.dumps(dict(sorted(counts.items())),indent=2))


if __name__ == "__main__":
    main()
