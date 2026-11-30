import itertools, sys
from checker_proto import shapes_ordered, shapes_unordered
from checker_fast import edge_info, set_partitions
def count(shape):
    par, ch = edge_info(shape); k=len(par)
    anc=[None]*k
    for e in range(k):
        v=par[e]; anc[e]= e if v==0 else anc[v-1]
    nconf=0; nmono=0
    for part in set_partitions(ch[0]):
        if len(part)<2: continue
        nconf+=1
        cls={}
        for i,b in enumerate(part):
            for e in b: cls[e]=i
        br=[cls[anc[e]] for e in range(k)]
        pairs=[(e,f) for e,f in itertools.combinations(range(k),2) if br[e]!=br[f]]
        # count full-support multisets of 5 pairs
        for c in itertools.combinations_with_replacement(pairs,5):
            s=set()
            for e,f in c: s.add(e); s.add(f)
            if len(s)==k: nmono+=1
    return nconf,nmono
for k in range(2,int(sys.argv[1])+1):
    for name,gen in (("unordered",shapes_unordered),("ordered",shapes_ordered)):
        T=C=M=0
        for s in gen(k):
            T+=1; c,m=count(s); C+=c; M+=m
        print(k,name,"trees",T,"configs",C,"monos",M,flush=True)
