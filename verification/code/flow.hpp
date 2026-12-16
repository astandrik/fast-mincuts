// Polynomial construction. Edges specify positive multiplicities of unit edges.
// The source of a connected core is vertex 0. At query time only the compiled
// Oracle, the names in the source component and the component lists survive.
#ifndef FLOW_ORACLE_HPP
#define FLOW_ORACLE_HPP
#include "build.hpp"
#include <limits>

namespace cuts {
using Capacity=std::int64_t;
using Matrix=vector<vector<Capacity>>;

// Edmonds--Karp on an integral capacity matrix. The algorithm is deliberately
// elementary. A cut is identified by the vertices on the side of start.
class Residual {
    int n, start, finish;
    Matrix left;
    vector<int> pred, order;
    bool augment() {
        std::fill(pred.begin(),pred.end(),-1);
        pred[start]=start;
        order.clear(); order.push_back(start);
        for (int i=0;i<int(order.size()) && pred[finish]<0;++i) {
            int a=order[i];
            for (int b=0;b<n+2;++b)
                if (pred[b]<0 && left[a][b]>0) {
                    pred[b]=a; order.push_back(b);
                }
        }
        if (pred[finish]<0) return false;
        Capacity path=std::numeric_limits<Capacity>::max();
        for (int b=finish;b!=start;b=pred[b]) path=std::min(path,left[pred[b]][b]);
        for (int b=finish;b!=start;b=pred[b]) {
            left[pred[b]][b]-=path; left[b][pred[b]]+=path;
        }
        value+=path;
        return true;
    }
    vector<char> reach(int origin,bool backwards) const {
        vector<char> mark(n+2);
        vector<int> q{origin};
        mark[origin]=1;
        for (int i=0;i<int(q.size());++i) {
            int a=q[i];
            for (int b=0;b<n+2;++b)
                if (!mark[b] && (backwards ? left[b][a] : left[a][b])>0) {
                    mark[b]=1; q.push_back(b);
                }
        }
        return mark;
    }
public:
    Capacity value=0;
    Residual(const Matrix& g, Capacity inf, const Bits& a, const Bits& b)
        : n(int(g.size())-2), start(n), finish(n+1),left(g),pred(n+2) {
        require(a && b && !(a&b),"inconsistent terminal constraints");
        for (int u:members(a)) left[start][u]=inf;
        for (int u:members(b)) left[u][finish]=inf;
        while (augment()) {}
        require(value<inf,"crossed a forced arc");
    }
    Bits near_side() const {
        Bits result;
        auto t=reach(start,false);
        for (int i=0;i<n;++i) if (t[i]) result.add(i);
        return result;
    }
    Bits far_side() const {
        Bits result;
        auto t=reach(finish,true);
        for (int i=0;i<n;++i) if (!t[i]) result.add(i);
        return result;
    }
    // With x required inside, this is the least original optimum containing x.
    Bits with(int x,const Bits& smallest) const {
        auto t=reach(x,false);
        require(!t[finish],"requested vertex not in any optimum");
        Bits result=smallest;
        for (int i=0;i<n;++i) if (t[i]) result.add(i);
        return result;
    }
};

struct FlowSource {
    using Set=Bits;
    static constexpr bool fullAudit=false;
    int n;
    Capacity inf=1;
    Matrix base;
    Bits source=Bits::singleton(0);
    vector<Bits> far, nearSide;
    vector<Capacity> value;
    Count flows=0;
    // For x in far[u], basis[u][x] is the least optimal u-side containing x.
    // The basis is preprocessing workspace only. An absent x has no entry.
    vector<vector<Bits>> basis;

    FlowSource(int count,const Graph& edges)
        : n(count), base(n+2,vector<Capacity>(n+2)),far(n),nearSide(n),value(n),
          basis(n,vector<Bits>(n)) {
        require(n>=1,"source required");
        for (auto [a,b,w]:edges) {
            require(a>=0 && b>=0 && a<n && b<n && w>0,"invalid multigraph");
            if (a==b) continue;
            require(inf<=std::numeric_limits<Capacity>::max()/2-w,"capacity sum too large");
            inf+=w; base[a][b]+=w; base[b][a]+=w;
        }
        for (int i=0;i<n;++i) far[0].add(i);
        nearSide[0]=far[0];
        for (int u=1;u<n;++u) {
            Residual q(base,inf,Bits::singleton(u),source);
            ++flows;
            value[u]=q.value; far[u]=q.far_side(); nearSide[u]=q.near_side();
            require(q.value>0,"connected component expected");
            for(int x:members(far[u]))
                basis[u][x]=has(nearSide[u],x)?nearSide[u]:q.with(x,nearSide[u]);
        }
    }

    // All feasible original optima are closed under union and intersection.
    // The least one containing a is the union of the indicated rows.
    bool least(int u,const Bits& a,const Bits& b,Bits& ans) const {
        if (!sub(a,far[u]) || (b&nearSide[u])) return false;
        ans=nearSide[u];
        for(int x:members(a)) ans|=basis[u][x];
        return !(ans&b);
    }
    bool oriented(int u,const Bits& a,const Bits& b) const {
        Bits ans;
        return least(u,a,b,ans);
    }
    bool separates(int u,const Bits& a,const Bits& b) const {
        return oriented(u,a,b) || oriented(u,b,a);
    }

    // The first included terminal fixes the destination. Every successful
    // prefix already extends to an optimum for this same destination.
    vector<Bits> witnesses(const Bits& group) const {
        auto vertices=members(group);
        std::set<Bits> samples;
        auto explore=[&](auto&& self,int u,int at,const Bits& in,const Bits& out)->void {
            Bits lowSide;
            if (!least(u,in,out,lowSide)) return;
            if (at==int(vertices.size())) {
                samples.insert(lowSide);
                Bits largest=lowSide;
                for(int x:members(without(far[u],lowSide))) {
                    const Bits& row=basis[u][x];
                    if(row&out) continue;
                    samples.insert(lowSide|row);
                    largest|=row;
                }
                samples.insert(largest);
                return;
            }
            Bits a=Bits::singleton(vertices[at]);
            self(self,u,at+1,in|a,out);
            self(self,u,at+1,in,out|a);
        };
        Bits excluded=source;
        for (int i=0;i<int(vertices.size());++i) {
            int u=vertices[i];
            Bits a=Bits::singleton(u);
            explore(explore,u,i+1,a,excluded);
            excluded|=a;
        }
        return vector<Bits>(samples.begin(),samples.end());
    }
};

class SourceIndex {
    int n,source;
    vector<int> component, local;
    vector<vector<int>> part;
    Oracle q;
    Count flow_count;
    bool inside(int v) const { return component[v]==component[source]; }
    void check(int v) const {
        if (v<0 || v>=n) throw std::out_of_range("invalid vertex");
    }
    vector<int> global(vector<int> result) const {
        for (int& v:result) v=part[0][v];
        return result;
    }
public:
    SourceIndex(int count,int s,const Graph& edges,Stats* audit=nullptr)
        : n(count),source(s),flow_count(0) {
        // Keep room for every auxiliary identifier and integer depth sum.
        require(n>0 && n<=std::numeric_limits<int>::max()/64,"invalid vertex count");
        check(s);
        vector<vector<int>> adj(n);
        for (auto [a,b,w]:edges) {
            check(a);check(b);
            require(w>0,"positive multiplicities required");
            adj[a].push_back(b); adj[b].push_back(a);
        }
        component.assign(n,-1); local.assign(n,-1);
        auto collect=[&](int first) {
            if (component[first]!=-1) return;
            int k=int(part.size());
            part.push_back({first});
            auto& queue=part.back();
            component[first]=k;
            for (int i=0;i<int(queue.size());++i) {
                int v=queue[i];local[v]=i;
                for (int u:adj[v]) if (component[u]==-1) {
                    component[u]=k;queue.push_back(u);
                }
            }
        };
        collect(s);
        for (int i=0;i<n;++i) collect(i);
        Graph induced;
        for (auto [a,b,w]:edges) if (inside(a) && a!=b)
            induced.push_back({local[a],local[b],w});
        FlowSource input(int(part[0].size()),induced);
        Stats temp;
        Builder<FlowSource> builder(input,audit?*audit:temp,0);
        q=std::move(builder.o);
        flow_count=input.flows;
    }
    Count preprocessing_flows() const { return flow_count; }

    // A failure query requires one present edge. Multiplicity is not a query
    // parameter. These methods intentionally do not retain the edge set.
    bool failure(int x,int y,int u) const {
        check(x);check(y);check(u);
        return x!=y && inside(x) && inside(y) && inside(u) && q.failed(local[x],local[y],local[u]);
    }
    bool insertion(int x,int y,int u) const {
        check(x);check(y);check(u);
        if (x==y) return false;
        if (!inside(x)) std::swap(x,y);
        if (!inside(x)) return false;
        if (!inside(y)) return component[y]==component[u];
        return inside(u) && q.inserted(local[x],local[y],local[u]);
    }
    vector<int> failures(int x,int y) {
        check(x);check(y);
        if (x==y || !inside(x) || !inside(y)) return {};
        return global(q.failures(local[x],local[y]));
    }
    vector<int> insertions(int x,int y) const {
        check(x);check(y);
        if (x==y) return {};
        if (!inside(x)) std::swap(x,y);
        if (!inside(x)) return {};
        if (!inside(y)) return part[component[y]];
        return global(q.insertions(local[x],local[y]));
    }
};
} // namespace cuts
#endif
