#include "selected_paths.hpp"
#include <iostream>
#include <random>

using namespace selected;
using Rec=Record<6>;
// Track minima/maxima of three columns. Merging selects existing fields.
static Rec combine(Rec a,const Rec& b) {
    for (int i=0;i<6;++i) {
        int x=a.field[i],y=b.field[i];
        if (y>=0 && (x<0 || (i%2==0 ? y<x : y>x))) a.field[i]=y;
    }
    return a;
}
int main() {
    std::mt19937_64 rng(70293);
    long long cnt=0, counts[7]{};
    for (int b:{1,2,4,8,16}) {
        for (int n:{1,2,7,14,64,193,1000,16385}) {
            auto dir=std::make_shared<Tables>(std::max(32,n),b);
            for (int rep=0; rep<5; ++rep) {
                vector<int> p(n,n);
                vector<Rec> edges(n);
                for (int i=1;i<n;++i) {
                    p[i]=i-1;
                    if (rep==1) p[i]=int(rng()%i);
                    if (rep==2 && (i%17==0)) p[i]=int(rng()%i);
                    if (rep==3 && (i%19==0)) p[i]=n;
                    if (rep==4) p[i]=(i-1)/2;
                    if (p[i]!=n)
                        for (int j=0;j<6;j+=2)
                            edges[i].field[j]=edges[i].field[j+1]=int(rng()%1234567);
                }
                Vertical<6> q(p,edges,dir,combine,[](const Rec&,int i,const Rec&,int j){return i==j;});
                for (int x=0; x<n; ++x) {
                    int steps=0, y=x;
                    Rec expect;
                    while (true) {
                        require(q.up(x,steps)==y,"incorrect level ancestor");
                        Rec out;
                        int count=0;
                        q.pieces(x,y,[&](const Rec& r) { out=combine(out,r); ++count; });
                        require(out==expect && count<=6,"range mismatch");
                        ++cnt; ++counts[count];
                        if (p[y]==n) break;
                        int take=n<2000 ? 1 : int(rng()%280+1);
                        while (take-- && p[y]!=n) {
                            expect=combine(expect,edges[y]);
                            y=p[y]; ++steps;
                        }
                    }
                }
            }
        }
        std::cout<<"passed B="<<b<<" intervals so far "<<cnt<<std::endl;
    }
    require(counts[6]>0,"missing six-piece coverage");
    std::cout<<"intervals by piece count 0..6:";
    for (auto x:counts) std::cout<<" "<<x;
    std::cout<<"\nPASS\n";
}
