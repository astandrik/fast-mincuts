"""Referee examples and the alternative reporting reduction. Python 3.10+."""
from itertools import combinations, product
import json

def instance(n,edges):
    vertices=range(n)
    sides=[frozenset(v for v in vertices if (m>>v)&1) for m in range(0,1<<n,2)]
    cap={s:sum(w for (x,y),w in edges.items() if (x in s)!=(y in s)) for s in sides}
    return cap

def separated(c,u,v):
    return (u in c)!=(v in c)

def rates(n,cost):
    return {(a,b):min(w for side,w in cost.items() if separated(side,a,b))
            for a,b in combinations(range(n),2)}

def val(rate,u,v):
    return rate[tuple(sorted((u,v)))]

def test_anchors():
    # s,a,b,p,x with the edge xb.
    cap=instance(5,{(0,1):3,(1,2):2,(1,3):1,(3,4):1,(2,4):1})
    value=rates(5,cap)
    mins={v:[c for c,w in cap.items() if v in c and w==value[0,v]] for v in range(1,5)}
    far={v:frozenset.union(*sides) for v,sides in mins.items()}
    assert far[1]==far[2]=={1,2,3,4} and far[3]==far[4]=={3,4}
    a,b,p,x=1,2,3,4
    w=frozenset([b,x])
    assert w in mins[b] and separated(w,p,b) and not separated(w,x,b)
    fixed=w-far[p]
    assert fixed in mins[b] and separated(fixed,x,b) and fixed & {a,b}==w & {a,b}
    return dict(far={k:sorted(v) for k,v in far.items()},destination=b,failed=[x,b],
                original=sorted(w),converted=sorted(fixed),value=cap[w])

def groups(vertices,eq):
    result=[]
    for v in vertices:
        for part in result:
            if eq(part[0],v):part.append(v);break
        else:
            result.append([v])
    return result

def hierarchy(v,rate):
    if len(v)<2:return
    k=min(val(rate,x,y) for x,y in combinations(v,2))
    parts=groups(v,lambda x,y: val(rate,x,y)>k)
    assert len(parts)>=2
    yield v,k,parts
    for p in parts:
        yield from hierarchy(p,rate)

def all_pairs(n,edges):
    cap=instance(n,edges)
    before=rates(n,cap)
    if min(before.values())==0:return []
    levels=list(hierarchy(list(range(n)),before))
    total=[]
    for x,y in edges:
        after=rates(n,{s:w-int(separated(s,x,y)) for s,w in cap.items()})
        expected={pair for pair in before if before[pair]!=after[pair]}
        cluster={v for v in range(n) if v==x or val(before,x,v)>=before[x,y]}
        assert {v for pair in expected for v in pair}<=cluster
        assert len(expected)>=len(cluster)-1
        actual=[]; counter=0; productive=[]
        for vertices,k,parts in levels:
            if not set(vertices)<=cluster:continue
            def eq(i,j):
                nonlocal counter
                counter+=1
                return val(after,parts[i][0],parts[j][0])>=k
            classes=groups(range(len(parts)),eq)
            if len(classes)>1:productive.append(sorted(vertices))
            for i,j in combinations(classes,2):
                for p,q in product(i,j):
                    for u,v in product(parts[p],parts[q]):actual.append(tuple(sorted((u,v))))
        assert set(actual)==expected and len(actual)==len(expected)
        assert counter<=len(expected)+2*len(cluster)
        total.append(dict(edge=(x,y),pairs=len(expected),active=productive))
    return total

def main():
    # x,y,a,b,c.
    witness=all_pairs(5,{(0,1):1,(0,2):1,(1,3):1,(2,3):5,(2,4):3})[0]
    assert [2,3] in witness["active"] and [2,3,4] not in witness["active"]
    checks=[]
    for n in (4,5,6):
        e=list(combinations(range(n),2))
        graphs=queries=pairs=0
        for mask in range(1<<len(e)):
            data=all_pairs(n,{edge:1 for i,edge in enumerate(e) if (mask>>i)&1})
            if data:
                graphs+=1; queries+=len(data); pairs+=sum(d['pairs'] for d in data)
        checks.append(dict(n=n,graphs=graphs,failed_edges=queries,changed_pairs=pairs))
    print(json.dumps(dict(anchor=test_anchors(),pruning=witness,hierarchy=checks),indent=2))

if __name__=='__main__':main()
