"""Rebuild all numerical tables from integer arithmetic. Python >=3.10, C++17."""
from pathlib import Path
from collections import Counter
from math import gcd
import os,sys,json,hashlib,subprocess,tempfile,datetime,time
E=Path(__file__).resolve().parent
os.chdir(E)
def run(cmd):
    print(datetime.datetime.now(datetime.timezone.utc).isoformat(),*cmd,flush=True)
    t=time.monotonic()
    v=subprocess.run(cmd,stdout=subprocess.PIPE,check=True)
    print('exit',v.returncode,'elapsed',round(time.monotonic()-t,3),flush=True)
    return v.stdout
def prime_factors(s):
    p=2
    while p*p<=s:
        if s%p==0:
            yield p
            while s%p==0:s//=p
        p=3 if p==2 else p+2
    if s>1:yield s
def greedy(N=100000):
    # At least one common prime factor, so the minimum over the next unused multiples is exact.
    used={1,2}; x=[0,1,2]; nxt={}; even=0; double=None; prev=0; gap=0; counts=Counter()
    for i in range(3,N+1):
        s=x[-2]+x[-1];f=list(prime_factors(s))
        if 2 in f:even+=1;gap=max(gap,i-prev);prev=i
        for p in f:
            j=nxt.get(p,p)
            while j in used:j+=p
            nxt[p]=j
        pick=min(nxt[p] for p in f)
        if i<=1000:
            brute=next(m for m in range(1,pick+1) if m not in used and gcd(m,s)>1)
            assert brute==pick
        if s%2 and pick%2==0:
            assert pick//2 in used
            if double==None:double=[i,s,pick]
        counts.update(f);used.add(pick);x.append(pick)
    return dict(N=N,head=x[1:26],maximum=max(x),first_missing=next(i for i in range(1,N+2) if i not in used),
        fixed=[i for i in range(1,N+1) if x[i]==i],even_sum=even,max_gap_between_even_sum_including_origin=gap,
        first_even_term_from_odd_sum=double,prime_triggers={str(p):counts[p] for p in (2,3,5,7,11,13,17,19,23,29,31)})
def mixture(N=20000):
    a,b=1,6; seen=set();branches=Counter();drops=0; first=None; low=999999
    for i in range(3,N+1):
        assert (a,b) not in seen
        seen.add((a,b))
        s=a+b;d=3 if s%3==0 else 2 if s%2==0 else 1
        c=s//d
        assert gcd(b,c)==1 and d*d*b*c*c>=4*a*b*b
        if c<b:drops+=1
        if b*c*c<a*b*b and first is None:first=[i,a,b,c,d]
        branches[d]+=1
        balance=5*branches[1]-3*branches[3];low=min(low,balance)
        a,b=b,c
    return dict(N=N,distinct_predecessor_pairs=len(seen),branch_counts=dict(branches),drops=drops,
        first_potential_drop=first,final_bit_length=b.bit_length(),minimum_balance=low,final_balance=balance)
def independent(n=4000000):
    a=[0,1,1]
    for i in range(3,n+1):
        x,y=(i-1)//a[-1],(i-2)//a[-2]
        assert 0<x<i and 0<y<i
        a.append(a[x]+a[y])
    hist=Counter(a[1:]);pairs=[]
    for m in range(1,max(a)+1):
        if hist[m]:pairs.append([m,a.index(m),hist[m]])
    tail=[];t,r,v=111,232,8
    for k in range(3,14):
        u=2*v*(t-1);c=2*v*(t+1)
        row=dict(k=k,v=v,t=t,r=r,run=r-t,A=u,C=c,end_checks=t<=n,wave_checked=c<=n)
        if t<=n:
            assert a[t-2:t+2]==[v,v-1,v-1,v]
            assert min(a[t+1:])>=v
        if r<n:
            assert max(a[:r+1])==v and min(a[t+1:r+1])==v and a[r+1]==v+1
        if c<=n:
            assert all(a[j]==2*v-int((j-u)%3!=0) for j in range(u,c+1))
        tail.append(row)
        t2=u+3*((4*v-1)//3)+2
        assert t2==2*v*(t+1)+(k%2==0)
        t,r,v=t2,2*v*(r+1),2*v
    assert hashlib.sha256(''.join(f'{i} {a[i]}\n' for i in range(1,10001)).encode()).hexdigest()==Path('oeis_table.sha256').read_text().strip()
    return dict(N=n,first_and_count=pairs,dyadic_data=tail,first_drop=next(i for i in range(2,n+1) if a[i]<a[i-1]),
        first_skip=next(i for i in range(2,n+1) if a[i]>a[i-1]+1),
        first_record_gap=next(i for i in range(2,n+1) if a[i]>max(a[:i])+1) if n<100000 else firstgap(a))
def firstgap(a):
    high=1
    for i,x in enumerate(a):
        if x>high+1:return [i,high,x]
        high=max(x,high)
def parse(bs):
    data=[list(map(int,x.split())) for x in bs.decode().splitlines()]
    N,K,Q,H=data[0]
    arr=data[1:]
    assert len(arr)==H and sum(x[3] for x in arr)==N and Q<=K
    def cutoff(i):return next((x[0]-1 for x in arr if not x[i]),H)
    return dict(N=N,capacity=K,max_quotient=Q,max_value=H,continuous_prefix=cutoff(1),even_test_through=cutoff(4),
                odd_test_through=cutoff(5),sha256=hashlib.sha256(bs).hexdigest(),last_127=arr[126][2] if H>=127 else None)
def main():
    if not __debug__:raise RuntimeError('Run Python without -O')
    print('Python',sys.version,'no random inputs')
    result={'greedy':greedy(),'mixture':mixture(),'python':independent(),'scans':[]}
    print(result['greedy'],result['mixture'],flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/'scan')
        run(['g++','-O3','-std=c++17','-Wall','-Wextra','scan.cpp','-o',exe])
        raw=run([exe,'4000000','4000000'])
        assert [[m,f,c] for m,f,l,c,p,q in [map(int,row.split()) for row in raw.decode().splitlines()[1:]]]==result['python']['first_and_count']
        for file,N,K in [('scan_1e10.tsv',10**10,10**8),('scan_1e11.tsv',10**11,560000000)]:
            if '--full' in sys.argv:
                bs=run([exe,str(N),str(K)])
                if Path(file).exists(): assert Path(file).read_bytes()==bs
                else:Path(file).write_bytes(bs)
            elif Path(file).exists():bs=Path(file).read_bytes()
            else:continue
            result['scans'].append(parse(bs))
    print('cross-check passed',result['scans'],result['python']['first_record_gap'])
    out=json.dumps(result,indent=2,sort_keys=True)+'\n'
    if '--check' in sys.argv:
        assert json.loads(Path('results.json').read_text())==json.loads(out)
    else:Path('results.json').write_text(out)
if __name__=='__main__':main()
