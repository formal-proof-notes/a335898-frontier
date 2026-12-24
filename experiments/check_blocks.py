"""Direct, deterministic enumeration of maximal constant blocks and local checks."""
from itertools import groupby
from pathlib import Path
import json
def run(N=8_000_000):
    a=bytearray(N+1)
    a[1]=a[2]=1
    for i in range(3,N+1):
        a[i]=a[(i-2)//a[i-2]]+a[(i-1)//a[i-1]]
    maxima={};pos=1
    for v,g in groupby(a[1:]):
        size=sum(1 for _ in g)
        if v%2==1: assert size<=3
        if v not in maxima or maxima[v]['length']<size: maxima[v]=dict(length=size,start=pos,end=pos+size-1,count=1)
        elif maxima[v]['length']==size: maxima[v]['count']+=1
        pos+=size
    assert pos==N+1
    t,r=111,232
    for v in (8,16,32,64):
        assert maxima[v]==dict(length=r-t,start=t+1,end=r,count=1)
        print(v,maxima[v])
        assert max(a[:r+1])==v and a[r+1]==v+1 and min(a[t+1:])>=v
        assert a[t-2:t+1]==bytes([v,v-1,v-1])
        A=2*v*(t-1)
        t,r=A+3*((4*v-1)//3)+2,2*v*(r+1)
    print({key:maxima[key]['length'] for key in sorted(maxima) if key<17})
    out={'N':N,'maxima':maxima}
    Path(__file__).with_name('blocks.json').write_text(json.dumps(out,indent=2)+'\n')
if __name__=='__main__':run()
