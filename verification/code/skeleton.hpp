// Recover the normalized cactus from its oriented terminal partitions.
// Input includes witnesses for endpoint membership and separation.
#ifndef MINCUT_SKELETON_HPP
#define MINCUT_SKELETON_HPP
#include "sets.hpp"
namespace cuts {
template<class M>
struct Geometry {
    M terminals;
    int root, n, real, total, cycles=0;
    vector<M> splits, family; // canonical terminal sides; actual s-free minimum sides
    vector<int> par, next, prev, depth, prefix, finish, order;
    vector<M> at, branch;
    vector<vector<int>> sides;
    vector<Pair> projections;
    vector<vector<int>> code, direction;
    std::map<M,std::size_t> index;

    int below(int a,int x) const { return prefix[a]<=prefix[x] && prefix[x]<finish[a]; }

    // A rooted split is strong if no other split crosses it. These splits
    // form a laminar backbone. At a cycle, the two-child unions recover
    // the order away from the parent, up to reversal.
    Geometry(int count, M group, const vector<M>& minimum)
        : terminals(group),root(low(group)),n(count) {
        std::set<M> all;
        for (M side:minimum) {
            M a=side&group;
            if (!a || a==group) continue;
            family.push_back(side);
            all.insert(has(a,root)?group^a:a);
        }
        require(!all.empty(),"skeleton needs a split");
        splits.assign(all.begin(),all.end());
        for (std::size_t i=0;i<splits.size();++i) index.emplace(splits[i],i);
        vector<M> cluster{group}, weak;
        for (M a:splits) {
            bool free=true;
            for (M b:splits) if (crosses(a,b)) { free=false; break; }
            if (free) cluster.push_back(a);
            else weak.push_back(a);
        }
        int base=int(cluster.size());
        auto strict_container=[&](M a) {
            int best=0;
            for (int i=1;i<base;++i)
                if (a!=cluster[i] && sub(a,cluster[i]) && sub(cluster[i],cluster[best]))
                    best=i;
            return best;
        };
        vector<vector<int>> children(base);
        at=cluster;
        for (int i=1;i<base;++i) {
            int p=strict_container(cluster[i]);
            children[p].push_back(i);
            at[p]=without(at[p],cluster[i]);
        }
        vector<bool> ring(base,false);
        for (M a:weak) ring[strict_container(a)]=true;
        real=base;
        vector<vector<int>> chain(base);
        for (int i=0;i<base;++i) if (ring[i]) {
            require(!at[i] && children[i].size()>=3 && i!=0,"invalid cycle");
            vector<int> endpoints;
            for (int a:children[i]) {
                int degree=0;
                for (int b:children[i])
                    if (a!=b && all.count(cluster[a]|cluster[b])) ++degree;
                require(degree==1 || degree==2,"bad split graph degree");
                if (degree==1) endpoints.push_back(a);
            }
            require(endpoints.size()==2,"bad split graph endpoints");
            int last=-1, cur=endpoints.front();
            while (cur!=-1) {
                chain[i].push_back(cur);
                int found=-1;
                for (int a:children[i])
                    if (a!=cur && a!=last && all.count(cluster[a]|cluster[cur])) found=a;
                last=cur; cur=found;
                require(chain[i].size()<=children[i].size(),"cyclic order failure");
            }
            require(chain[i].size()==children[i].size(),"disconnected split order");
            real+=int(chain[i].size()); ++cycles;
        }
        total=real+cycles;
        par.assign(total,total); next.assign(real,-1); prev.assign(real,-1);
        at.resize(real); branch.assign(real,0);
        vector<int> port(base,-1);
        int free=base,aux=real;
        for (int i=0;i<base;++i) {
            if (!ring[i]) {
                for (int a:children[i]) par[a]=i;
                continue;
            }
            int last=i;
            branch[i]=group^cluster[i];
            for (int a:chain[i]) {
                int v=free++;
                par[a]=v; port[a]=v; par[v]=aux;
                next[last]=v; prev[v]=last;
                branch[v]=cluster[a]; last=v;
            }
            next[last]=i; prev[i]=last;
            par[aux++]=i;
        }
        require(aux==total && free==real,"geometry size");
        vector<vector<int>> kids(total);
        for (int i=1;i<total;++i) kids[par[i]].push_back(i);
        prefix.resize(total); finish.resize(total); depth.resize(total);
        int clock=0;
        auto visit=[&](auto&& self,int a)->void {
            prefix[a]=clock++;
            if (a<real) for (int u:members(at[a])) order.push_back(u);
            for (int v:kids[a]) { depth[v]=depth[a]+1; self(self,v); }
            finish[a]=clock;
        };
        visit(visit,0);
        require(clock==total && int(order.size())==pop(group),"invalid traversal");
        // Each split gives one bit at each original skeleton node.
        for (M a:splits) {
            vector<int> flags(real);
            auto it=std::find(cluster.begin(),cluster.end(),a);
            if (it!=cluster.end()) {
                int u=int(it-cluster.begin());
                for (int j=0;j<real;++j) flags[j]=below(u,j);
            } else {
                int top=strict_container(a);
                for (int u:children[top]) if (sub(cluster[u],a))
                    for (int j=0;j<real;++j) flags[j]|=below(port[u],j);
            }
            M recovered=0;
            for (int j=0;j<real;++j) if (flags[j]) recovered|=at[j];
            require(recovered==a,"split lost on cactus");
            sides.push_back(flags);
        }
        // All terminal choices for a fixed split are oriented consistently.
        code.resize(n); direction.resize(n);
        projections.resize(n);
        for (int v=0;v<n;++v) {
            vector<int> types(splits.size(),0);
            for (M w:family) {
                bool flip=has(w,root);
                M a=flip?group^M(w&group):w&group;
                std::size_t id=index.at(a);
                code[v].push_back(int(has(w,v)));
                types[id]|=1<<int(has(w,v)!=flip);
            }
            int matches=0;
            for (int a=0;a<real;++a) for (int b=a;b<real;++b) {
                if (a==b && next[a]>=0) continue;
                bool good=true;
                for (std::size_t j=0;j<types.size();++j)
                    if (((1<<sides[j][a])|(1<<sides[j][b]))!=types[j]) {
                        good=false;break;
                    }
                if (good && !path(a,b).empty()) {
                    ++matches; projections[v]={a,b};
                }
            }
            require(matches==1,"nonunique or absent vertex projection");
            int a=projections[v].first;
            for (M w:family) {
                bool flip=has(w,root);
                std::size_t id=index.at(flip?group^M(w&group):w&group);
                bool withFirst=(has(w,v)!=flip)==bool(sides[id][a]);
                direction[v].push_back(!withFirst);
            }
        }
    }
    // Finite construction only, never used by a query.
    vector<int> path(int x,int y) const {
        vector<int> a,b;
        while (x!=y) {
            if (depth[x]>=depth[y]) { a.push_back(x); x=par[x]; }
            else { b.push_back(y); y=par[y]; }
        }
        a.push_back(x);
        a.insert(a.end(),b.rbegin(),b.rend());
        vector<int> realPath;
        for (int i=0;i<int(a.size());++i) {
            if (a[i]<real) realPath.push_back(a[i]);
            else if (next[a[i-1]]!=a[i+1] && next[a[i+1]]!=a[i-1]) return {};
        }
        return realPath;
    }
    M associated(int x,int y) const {
        if (next[x]==y) return branch[x]|branch[prev[x]];
        if (prev[x]==y) return branch[x]|branch[next[x]];
        require(par[x]==y || par[y]==x,"not a cactus edge");
        int a=par[x]==y?x:y;
        M side=0;
        for (int i=0;i<real;++i) if (below(a,i)) side|=at[i];
        return a==x ? side : terminals^side;
    }
    std::pair<M,M> ends(const vector<int>& a) const {
        require(a.size()>=2,"empty segment");
        return {associated(a[0],a[1]),associated(a.back(),a[a.size()-2])};
    }
};
} // namespace cuts
#endif
