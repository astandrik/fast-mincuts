"""Why nearest sides, farthest sides and mincut values alone are insufficient."""
import json
from itertools import combinations

def instance(weights):
    edges=dict(zip(combinations(range(4),2), weights))
    all_sides=[frozenset(i for i in [1,2,3] if (m>>i)&1) for m in range(2,16,2)]
    def cost(side, remove=False):
        return sum((w-int(remove and e==(1,3)))*int((e[0] in side)!=(e[1] in side))
                   for e,w in edges.items())
    truth={}
    for i in (1,2,3):
        choices=[a for a in all_sides if i in a]
        value=min(map(cost,choices))
        minima=[s for s in choices if cost(s)==value]
        truth[i]=dict(before=value,after=min(cost(s,True) for s in choices),
                      nearest=sorted(frozenset.intersection(*minima)),
                      farthest=sorted(frozenset.union(*minima)),sides=list(map(sorted,minima)))
    return truth

a=instance([0,1,3,2,2,1]);b=instance([1,0,3,1,2,3])
for v in (1,2,3):
    assert a[v]['nearest']==b[v]['nearest']==([v] if v!=3 else [1,2,3])
    assert a[v]['farthest']==b[v]['farthest']==[1,2,3]
    assert a[v]['before']==b[v]['before']==4
assert a[2]['after']==3 and b[2]['after']==4
assert [1,2] in a[2]['sides'] and [1,2] not in b[2]['sides']
print(json.dumps([a,b],indent=2))
