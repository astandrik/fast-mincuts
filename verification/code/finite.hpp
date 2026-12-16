#ifndef FINITE_INSTANCE_HPP
#define FINITE_INSTANCE_HPP
#include "build.hpp"
namespace cuts {
struct Instance {
    using Set=Mask;
    static constexpr bool fullAudit=true;
    vector<Mask> witnesses(Mask group) const {
        vector<Mask> result;
        for (Mask w=2;w<=all;w+=2)
            if ((w&group) && cap[w]==value[low(group)]) result.push_back(w);
        return result;
    }
    bool separates(int u,Mask a,Mask b) const {
        for (Mask side:minimum[u])
            if ((sub(a,side) && !(b&side)) || (sub(b,side) && !(a&side))) return true;
        return false;
    }
    int n;
    Mask all;
    Graph edges;
    vector<int> cap, value;
    vector<vector<Mask>> minimum;
    vector<Mask> far, nearSide;
    explicit Instance(int n_,Graph g) : n(n_),all(bit(n)-1),edges(std::move(g)),
            cap(bit(n)),value(n,100000000),minimum(n),far(n,0),nearSide(n,all) {
        require(2<=n && n<=16,"test builder size bound");
        for (Mask a=2; a<=all; a+=2) {
            for (auto [x,y,w]:edges) if (has(a,x)!=has(a,y)) cap[a]+=w;
            for (int u=1;u<n;++u) if (has(a,u)) {
                if (cap[a]<value[u]) { value[u]=cap[a]; minimum[u].clear(); }
                if (cap[a]==value[u]) minimum[u].push_back(a);
            }
        }
        far[0]=all;
        for (int u=1;u<n;++u) {
            require(value[u]>0,"use connected inputs");
            for (Mask a:minimum[u]) { far[u]|=a; nearSide[u]&=a; }
            require(cap[far[u]]==value[u] && cap[nearSide[u]]==value[u],"extremal cuts");
        }
    }
    // Independent definition: minimize after changing the edge multiplicity.
    Mask changed(int x,int y,int sign) const {
        vector<int> optimum(n,100000000);
        for (Mask a=2;a<=all;a+=2) {
            int weight=cap[a]+sign*(has(a,x)!=has(a,y));
            for (int u=1;u<n;++u) if (has(a,u))
                optimum[u]=std::min(optimum[u],weight);
        }
        Mask out=0;
        for (int u=1;u<n;++u) if (value[u]!=optimum[u]) out|=bit(u);
        return out;
    }
};


} // namespace cuts
#endif
