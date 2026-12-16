// Shared compilation from minimum-side witnesses to a static Oracle.
#ifndef MINCUT_BUILD_HPP
#define MINCUT_BUILD_HPP
#include "skeleton.hpp"
#include <iostream>
#include <string>
namespace cuts {
using Count=long long;
struct Stats {
    Count graphs=0, queries=0, fail=0, insert=0, empty=0;
    Count paths=0, cycles=0, skeletons=0, split=0, stretched=0, overlaps=0, coincident=0;
    Count boundary=0, passive=0, both=0, lifted=0, interior=0;
    int maxRuns=0, maxLength=0;
    void print(const std::string& label) const {
        std::cout<<label<<" graphs="<<graphs<<" updates="<<queries
                 <<" deletion="<<fail<<" insertion="<<insert<<" empty="<<empty
                 <<" splitChecks="<<split<<" interior="<<interior<<" boundary="<<boundary
                 <<" passive="<<passive<<" twoLCA="<<both<<" lifted="<<lifted
                 <<" skeletons="<<skeletons<<" cycles="<<cycles<<" proper="<<paths
                 <<" stretched="<<stretched<<" overlap="<<overlaps<<" equal="<<coincident
                 <<" maxRuns="<<maxRuns<<" maxLength="<<maxLength<<std::endl;
    }
};

template<class M>
struct Partition {
    int m=0;
    vector<int> node;
    vector<M> group,down;
    vector<vector<int>> parents, children;
    explicit Partition(const vector<M>& side) {
        std::map<M,int> index;
        for (int v=0;v<int(side.size());++v) {
            if (!index.count(side[v])) {
                index[side[v]]=m++;
                group.push_back(0); down.push_back(side[v]);
            }
            int a=index.at(side[v]);
            node.push_back(a);
            group[a]|=one<M>(v);
        }
        parents.resize(m); children.resize(m);
        for (int a=0;a<m;++a) for (int b=0;b<m;++b) {
            require(sub(down[b],down[a])==has(down[a],low(group[b])),"inconsistent sides");
            if (a==b || !sub(down[b],down[a])) continue;
            bool cover=true;
            for (int t=0;t<m;++t) if (t!=a && t!=b &&
                 sub(down[t],down[a]) && sub(down[b],down[t])) cover=false;
            if (cover) { children[a].push_back(b); parents[b].push_back(a); }
        }
    }
};

template<class Source>
struct Builder {
    using M=typename Source::Set;
    const Source& g;
    Stats& stats;
    Partition<M> d,t;
    Oracle o;
    Directory directory;
    vector<std::unique_ptr<Geometry<M>>> geo;
    vector<vector<M>> support;
    Builder(const Source& input, Stats& report, int testBlock) :
        g(input),stats(report),d(input.far),t(input.nearSide),
        directory(std::make_shared<selected::Tables>(8*g.n+16,testBlock)),geo(d.m),support(d.m) {
        o.node=d.node; o.pos.resize(g.n); o.local_index.resize(g.n);
        o.data.resize(d.m); o.printed.resize(g.n); o.seen.resize(d.m);
        lw2::Graph dag(d.m);
        for (int a=0;a<d.m;++a) {
            require(d.parents[a].size()<=2,"too many parents");
            for (int b:d.children[a]) dag.arc(a,b);
            auto& nd=o.data[a];
            nd.vertices=members(d.group[a]);
            if (a!=0) {
                support[a]=g.witnesses(d.group[a]);
                for (M s:support[a]) if (!sub(d.group[a],s)) nd.can_split=true;
                if (nd.can_split) {
                    geo[a]=std::make_unique<Geometry<M>>(g.n,d.group[a],support[a]);
                    nd.vertices=geo[a]->order;
                    ++stats.skeletons; stats.cycles+=geo[a]->cycles;
                }
            }
            for (int i=0;i<int(nd.vertices.size());++i) o.pos[nd.vertices[i]]=i;
        }
        o.dag=lw2::Index::build(dag);
        require(bool(o.dag),"farthest DAG rejected");
        o.near=t.node; o.near_parent.assign(t.m,t.m);
        for (int a=0;a<t.m;++a) {
            o.nearest.push_back(members(t.group[a]));
            if (a) {
                require(t.parents[a].size()==1,"nearest hierarchy");
                o.near_parent[a]=t.parents[a][0];
            }
        }
        o.tree=lw2::detail::Tree(o.near_parent);
        for (int u=0;u<g.n;++u) for (int v=0;v<g.n;++v) {
            require(o.tree.above(t.node[u],t.node[v])==has(g.nearSide[u],v),"nearest index");
            require(o.dag->reaches(d.node[u],d.node[v])==has(g.far[u],v),"farthest index");
        }
        for (int a=1;a<d.m;++a) {
            if (geo[a]) make_paths(a,*geo[a]);
            make_anchors(a);
        }
        // Only the parent incidences are needed for the source.
        for (int b:d.children[0]) o.data[b].incidences.emplace_back(0,-1);
    }
    M scalar(int mu, M a, M b) const {
        require(a && b && sub(a|b,d.down[mu]),"sets outside query cone");
        M result=0;
        for (int u=1;u<g.n;++u) if (sub(d.group[mu],g.far[u]))
            if (g.separates(u,a,b)) result|=one<M>(u);
        return result;
    }
    Rec encode(int mu, M good) const {
        Rec rec;
        int pos=0;
        for (int a=1;a<d.m;++a) {
            if (!(good&d.group[a])) continue;
            bool high=false;
            for (int b=1;b<d.m;++b)
                if (a!=b && (good&d.group[b]) && sub(d.down[a],d.down[b])) high=true;
            if (high) {
                require(sub(d.group[a],good),"non-full interior");
                ++stats.interior; continue;
            }
            require(pos<fields,"third maximal node");
            rec.field[pos]=a; ++stats.boundary;
            const auto& labels=o.data[a].vertices;
            int count=0;
            for (int i=0;i<int(labels.size());) {
                if (!has(good,labels[i])) { ++i;continue; }
                int end=i;
                while (end+1<int(labels.size()) && has(good,labels[end+1])) ++end;
                require(count<runs,"too many terminal runs");
                rec.field[pos+1+2*count]=i;
                rec.field[pos+2+2*count]=end;
                ++count; i=end+1;
            }
            stats.maxRuns=std::max(stats.maxRuns,count);
            pos+=span;
        }
        for (int u=1;u<g.n;++u) if (has(g.far[u],low(d.group[mu])))
            require(o.matches(rec,d.node[u],o.pos[u])==has(good,u),"record round trip");
        return rec;
    }
    Rec record(int mu,M a,M b) const { return encode(mu,scalar(mu,a,b)); }
    M edge_answer(int mu,const Geometry<M>& h,int a,int b) const {
        return scalar(mu,h.associated(a,b),h.associated(b,a));
    }
    // Check the entire maximal run count and both types of selectors, not
    // only the queries actually made by updates in this input graph.
    void verify_path(int mu,const Geometry<M>& h,const vector<int>& path) {
        ++stats.paths;
        stats.maxLength=std::max(stats.maxLength,int(path.size())-1);
        auto [a,b]=h.ends(path);
        M total=scalar(mu,a,b), sum=0;
        Rec summary=encode(mu,total);
        vector<Rec> atoms;
        for (int i=1;i<int(path.size());++i) {
            M m=edge_answer(mu,h,path[i-1],path[i]);
            sum|=m; atoms.push_back(encode(mu,m));
        }
        require(total==sum,"proper path identity");
        for (int i:{0,span}) if (summary.field[i]!=-1) {
            for (int j=0;j<span && summary.field[i+j]!=-1;++j) {
                bool ok=false;
                for (const auto& edge:atoms) for (int k:{0,span})
                    if (edge.field[k]==summary.field[i]) {
                        if (!j) ok=true;
                        else for (int t=1+(j%2==0);t<span;t+=2)
                            if (edge.field[k+t]==summary.field[i+j]) ok=true;
                    }
                require(ok,"missing endpoint of matching kind or node");
            }
        }
        auto v=o.data[mu].skeleton.path(path.front(),path.back());
        for (int u=1;u<g.n;++u) if (has(g.far[u],low(d.group[mu]))) {
            bool hit=false;
            for (const auto& r:v) hit=hit || o.matches(r,d.node[u],o.pos[u]);
            require(hit==has(total,u),"stored proper path OR");
        }
    }
    void make_paths(int a, const Geometry<M>& h) {
        auto& c=o.data[a].skeleton;
        c.real=h.real; c.depth=h.depth; c.next=h.next;
        c.tree=lw2::detail::Tree(h.par);
        vector<Rec> labels(h.real);
        c.cyclic.resize(h.real);
        vector<int> up(h.real,h.real);
        for (int i=0;i<h.real;++i) {
            if (h.next[i]!=-1) c.cyclic[i]=encode(a,edge_answer(a,h,i,h.next[i]));
            if (i==0) continue;
            int p=h.par[i];
            if (p>=h.real) {
                p=h.par[p];
                if (h.next[i]!=p && h.prev[i]!=p) continue;
            }
            up[i]=p; labels[i]=encode(a,edge_answer(a,h,i,p));
        }
        auto build=[&](const Rec& first,const Rec& second) {
            Rec result;
            vector<int> ids;
            for (auto q:{&first,&second}) for (int i:{0,span})
                if (q->field[i]>=0) ids.push_back(q->field[i]);
            std::sort(ids.begin(),ids.end());
            ids.erase(std::unique(ids.begin(),ids.end()),ids.end());
            int cursor=0;
            for (int target:ids) {
                bool maximal=true;
                for (int other:ids)
                    if (other!=target && o.dag->reaches(other,target)) maximal=false;
                if (!maximal) continue;
                require(cursor<fields,"too many maximal IDs");
                result.field[cursor]=target;
                vector<Pair> intervals;
                for (auto q:{&first,&second}) for (int i:{0,span})
                    if (q->field[i]==target)
                        for (int j=i+1;j<i+span && q->field[j]>=0;j+=2)
                            intervals.emplace_back(q->field[j],q->field[j+1]);
                std::sort(intervals.begin(),intervals.end());
                int next=cursor+1;
                for (auto [l,r]:intervals) {
                    if (next>cursor+1 && l<=result.field[next-1]+1)
                        result.field[next-1]=std::max(r,result.field[next-1]);
                    else {
                        require(next+1<cursor+span,"too many merged runs");
                        result.field[next++]=l;result.field[next++]=r;
                    }
                }
                cursor+=span;
            }
            return result;
        };
        // Record IDs, run starts and run ends may have the same numerical
        // value. Select only a field at the same node with the same role.
        auto sameField=[](const Rec& target,int i,const Rec& child,int j) {
            int a=i%span, b=j%span;
            bool sameKind=(a==0 || b==0) ? a==b : a%2==b%2;
            return sameKind && target.field[i-a]==child.field[j-b];
        };
        c.forest=selected::Vertical<fields>(up,std::move(labels),directory,build,sameField);
        if (!g.fullAudit) return;
        for (int x=0;x<h.real;++x) for (int y=0;y<h.real;++y) if (x!=y) {
            auto path=h.path(x,y);
            if (!path.empty()) verify_path(a,h,path);
        }
    }
    Anchor make_anchor(int a,int v) {
        Anchor z;
        z.together=record(a,d.group[a],one<M>(v));
        // Lex order of membership in sides containing the entire node.
        // Members precede nonmembers at the first different side.
        for (int u=0;u<g.n;++u)
            for (M w:support[a]) if (sub(d.group[a],w) && has(w,u)!=has(w,v)) {
                if (has(w,u)) ++z.tau;
                break;
            }
        if (geo[a]) {
            const auto& h=*geo[a];
            for (int u=0;u<g.n;++u) {
                if (h.code[u]<h.code[v]) ++z.phi;
                if (h.direction[u]<h.direction[v]) ++z.sigma;
            }
            z.left=h.projections[v].first;
            z.right=h.projections[v].second;
            if (z.left!=z.right) {
                ++stats.stretched;
                auto [l,r]=h.ends(h.path(z.left,z.right));
                z.side[0]=record(a,l|one<M>(v),r);
                z.side[1]=record(a,l,r|one<M>(v));
            }
        }
        return z;
    }
    void make_anchors(int a) {
        auto& nd=o.data[a];
        for (int v:nd.vertices) {
            o.local_index[v]=int(nd.local.size());
            nd.local.push_back(make_anchor(a,v));
        }
        for (int b:d.children[a]) {
            int vertex=low(d.group[b]);
            o.data[b].incidences.emplace_back(a,int(nd.local.size()));
            nd.local.push_back(make_anchor(a,vertex));
        }
    }
    void audit(int x,int y) {
        int a=o.node[x], b=o.node[y];
        auto result=o.dag->lowest(a,b);
        if (result.size()==2) ++stats.both;
        for (auto ans:result) {
            int mu=ans.lca;
            if (mu==0) continue;
            const auto& nd=o.data[mu];
            if (ans.to_x!=-1 || ans.to_y!=-1) ++stats.lifted;
            Formula f=o.formula(x,y,ans);
            const auto& l=o.anchor(mu,x,ans.to_x);
            const auto& r=o.anchor(mu,y,ans.to_y);
            if (f.overlap) ++stats.overlaps;
            if (l.phi!=r.phi && l.left==r.left && l.right==r.right) ++stats.coincident;
            for (int u=1;u<g.n;++u) if (has(g.far[u],low(d.group[mu]))) {
                ++stats.split;
                bool yes=false, whole=false;
                for (M w:g.minimum[u]) if (has(w,x)!=has(w,y)) {
                    if ((w&d.group[mu]) && !sub(d.group[mu],w)) yes=true;
                    else whole=true;
                }
                auto test=[&](const Rec& q){return o.matches(q,d.node[u],o.pos[u]);};
                require(test(f.unsplit)==whole,"unsplit branch");
                Formula g1=f; g1.unsplit=Rec();
                require(g1.eval(test)==yes,"split branch");
                require(o.inside(f,d.node[u],o.pos[u])==(whole||yes),"union predicate");
                if (!nd.can_split) ++stats.passive;
            }
        }
    }
};


} // namespace cuts
#endif
