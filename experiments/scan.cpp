// Deterministic streaming scan of A335898. Store an initial segment and two samples.
// Every access is bounds-checked explicitly, even in release mode.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = std::uint64_t;
int main(int argc, char **argv) {
    if (argc!=3) return 2;
    const U N=std::stoull(argv[1]), K=std::stoull(argv[2]);
    if(N<3 || K<2 || K>1000000000ULL || N>1000000000000ULL) return 3;
    std::vector<std::uint16_t> a(K+1);
    std::vector<U> first(65536), last(65536), count(65536), even(65536), odd(65536);
    a[1]=a[2]=1; first[1]=1; last[1]=2; count[1]=2;
    U x=1,y=1,prev=1,prevq=2,hi=1,maxq=2;
    for(U i=3; i<=N; ++i) {
        const U s=x+y;
        if(s<2 || s>i || s>=65536) return 4;
        if(i<=K) a[i]=s;
        const U q=i/s;
        if(!q || q>=i || q>K || !a[q]) {
            std::cerr<<"invalid index at "<<i<<" -> "<<q<<"\n"; return 5;
        }
        if(!first[s]) first[s]=i;
        last[s]=i; ++count[s]; hi=std::max(hi,s); maxq=std::max(maxq,q);
        const U z=a[q];
        // First occurrence of the two local certificates, indexed by the child level.
        if(prev==s) {
            if(q==prevq && !even[y]) even[y]=i-1;
            if(q==prevq+1 && z==y+1 && !odd[y]) odd[y]=i-1;
        }
        prev=s; prevq=q; x=y; y=z;
    }
    std::cout<<N<<" "<<K<<" "<<maxq<<" "<<hi<<"\n";
    for(U j=1;j<=hi;++j)
        std::cout<<j<<" "<<first[j]<<" "<<last[j]<<" "<<count[j]<<" "<<even[j]<<" "<<odd[j]<<"\n";
}
