// Small-instance audit for the transfer of Lemma 11 and the reconstruction
// of Lemma 13. No optimal sides or projected witnesses are used as ground truth
// until compared against every source-free cut. Vertex 0 is the source.
#include "finite.hpp"
#include "flow.hpp"
#include <random>

using namespace cuts;
using Shape = Geometry<Bits>;
using Compiler = Builder<FlowSource>;
using Family = std::map<Mask,vector<Mask>>;

struct Totals {
    Count graphs=0, nodes=0, skeletons=0, rings=0, splitEdges=0;
    Count traces=0, sideCount=0, saved=0, ordered=0;
    Count directed=0, formulas=0, decidable=0, gap=0, overlap=0, anchors=0;
    Count point=0, nontrivial=0, cases=0, held=0, two=0, longPath=0;
    Count rankTests=0,sharedRanks=0,constraints=0;
    int maxCycles=0;
    void print() const {
        std::cout<<"graphs="<<graphs<<" nodes="<<nodes<<" skeletons="<<skeletons
                 <<" cycles="<<rings<<" maxCycles="<<maxCycles
                 <<" canonical="<<splitEdges<<"\n"
                 <<"traces="<<traces<<" fullSides="<<sideCount<<" samples="<<saved
                 <<" orderedTests="<<ordered<<" point="<<point<<" path="<<nontrivial<<"\n"
                 <<"directedTests="<<directed<<" formulas="<<formulas
                 <<" active="<<decidable<<" pivotChanges="<<anchors<<" twoLCA="<<two
                 <<" subpaths="<<longPath<<"\n"
                 <<"coneChecks="<<cases<<" gapHits="<<gap<<" overlapHits="<<overlap
                 <<" wholeHits="<<held<<" rankTests="<<rankTests<<" sharedRanks="<<sharedRanks<<" constraints="<<constraints<<"\n";
    }
};

static Mask small(const Bits& b) {
    Mask w=0;
    for(int v:members(b)) w|=bit(v);
    return w;
}
static bool faces(Mask side,Mask a,Mask b) {
    return (side&a)==a && !(side&b);
}
static Mask and_all(const vector<Mask>& family, Mask universe) {
    Mask least=universe;
    for(Mask w:family) least&=w;
    return least;
}
static Mask or_all(const vector<Mask>& family) {
    Mask largest=0;
    for(Mask w:family) largest|=w;
    return largest;
}

// One source orientation per side. A proper trace can have its complementary
// orientation represented with the source excluded as well.
static Family check_samples(const Instance& g,Mask group,const vector<Bits>& stored,Totals& t) {
    Family expected,observed,both;
    int price=g.value[low(group)];
    for(Mask w=2;w<=g.all;w+=2) if((w&group) && g.cap[w]==price) {
        expected[w&group].push_back(w);
        if ((w&group)!=group) {
            both[w&group].push_back(w);
            both[group&~w].push_back(g.all^w);
        }
    }
    for(auto& item:stored) {
        Mask w=small(item);
        require(w<=g.all && w && !(w&1) && g.cap[w]==price && (w&group),"spurious side");
        observed[w&group].push_back(w);
    }
    require(expected.size()==observed.size(),"missing trace");
    for(const auto& [trace,sides]:expected) {
        const auto& subfamily=observed.at(trace);
        ++t.traces; t.sideCount+=sides.size(); t.saved+=subfamily.size();
        std::set<Mask> canonical{and_all(sides,g.all),or_all(sides)};
        for(int i=0;i<g.n;++i) {
            Mask meet=g.all, pairMask=0;
            bool occurs=false;
            for(Mask w:sides) if(has(w,i)) { meet&=w; occurs=true; }
            if(occurs) canonical.insert(meet);
            for(Mask w:subfamily) if(has(w,i)) pairMask|=(g.all^w);
            require(pairMask==(occurs?(g.all^meet):0),"ordered separation lost");
            t.ordered+=g.n;
        }
        require(canonical==std::set<Mask>(subfamily.begin(),subfamily.end()),"residual bases");
    }
    return both;
}

// Expand the returned parent and cycle links back to an undirected graph.
// Delete bridges and nonadjacent pairs of edges and read off both components.
// No use of the compiler's split-family traversal or its path routine.
static void reconstruct(const Instance& g,Mask group,const Family& all,const Shape& h,Totals& t) {
    ++t.skeletons;
    t.rings+=h.cycles;t.maxCycles=std::max(t.maxCycles,h.cycles);
    struct Arc { int a,b; };
    vector<Arc> edges;
    vector<vector<int>> ringEdges(h.total-h.real);
    vector<vector<std::pair<int,int>>> adj(h.real);
    auto link=[&](int a,int b){
        int e=int(edges.size());
        adj[a].emplace_back(b,e); adj[b].emplace_back(a,e);
        edges.push_back({a,b});
    };
    for(int i=1;i<h.real;++i) if(h.par[i]<h.real) link(i,h.par[i]);
    int bridges=int(edges.size());
    for(int i=0;i<h.real;++i) if(h.next[i]>=0) {
        int c=h.par[i]>=h.real?h.par[i]:h.par[h.next[i]];
        require(c>=h.real && c<h.total,"cycle hub");
        ringEdges[c-h.real].push_back(int(edges.size()));
        link(i,h.next[i]);
    }
    Mask assigned=0;
    for(int i=0;i<h.real;++i) {
        Mask m=small(h.at[i]);
        require(!(assigned&m),"terminal repeated");
        assigned|=m;
        if(h.next[i]>=0) require(!m && adj[i].size()==3,"cycle vertex not normalized");
    }
    require(assigned==group && int(edges.size())==h.real-1+h.cycles,"wrong carrier");
    std::set<Mask> generated;
    auto split=[&](int e,int f) {
        vector<int> side(h.real,-1);
        Mask first=0;
        for(int part:{0,1}) {
            int start=part?edges[e].b:edges[e].a;
            require(side[start]<0,"not a split");
            side[start]=part;
            vector<int> stack{start};
            while(!stack.empty()) {
                int v=stack.back();stack.pop_back();
                if(!part) first|=small(h.at[v]);
                for(auto [w,i]:adj[v]) if(i!=e && i!=f && side[w]<0) {
                    side[w]=part;
                    stack.push_back(w);
                }
            }
        }
        require(std::find(side.begin(),side.end(),-1)==side.end(),"third component");
        require(first && first!=group && all.count(first) && all.count(group^first),"extra split");
        bool keep=has(first,low(group));
        Mask key=keep?(group^first):first;
        require(generated.insert(key).second,"duplicate split");
        Bits rep;
        for(int v:members(key)) rep.add(v);
        auto id=h.index.at(rep);
        for(int i=0;i<h.real;++i)
            require(h.sides[id][i]==(side[i]==int(keep)),"invalid component map");
        const auto& copies=all.at(key);
        Mask least=and_all(copies,g.all),largest=or_all(copies);
        for(int v=0;v<g.n;++v) {
            auto [a,b]=h.projections[v];
            int i=side[a]==int(keep),j=side[b]==int(keep);
            require((i&&j)==has(least,v) && (i||j)==has(largest,v),"projection signature");
        }
        ++t.splitEdges;
    };
    for(int e=0;e<bridges;++e) split(e,-1);
    for(auto& ring:ringEdges) {
        require(ring.size()>=4,"small cycle");
        for(int i:ring) for(int j:ring) if(i<j) {
            auto [a,b]=edges[i];auto [c,d]=edges[j];
            if(a!=c && a!=d && b!=c && b!=d) split(i,j);
        }
    }
    require(generated.size()==h.splits.size() && generated.size()*2==all.size(),"incomplete splits");
    auto bridge=[&](int a,int b) {
        for(auto [v,i]:adj[a]) if(v==b) return i<bridges;
        return false;
    };
    for(auto [a,b]:h.projections) {
        if(a==b) { ++t.point;require(h.next[a]<0,"cycle point"); continue; }
        auto p=h.path(a,b);
        ++t.nontrivial;
        require(p.size()>=2 && bridge(a,p[1]) && bridge(b,p[p.size()-2]),"vertex path end");
    }
}

struct Signature {
    bool band=false, out=false, in=false;
};

static std::map<Mask,Signature> signature(const Instance& g,Mask group,const Family& all,
        int x,int y,int a,int b,Totals& t) {
    std::map<Mask,Signature> result;
    for(const auto& [trace,sides]:all) {
        Signature r;
        bool anchors=false;
        for(Mask w:sides) {
            r.band|=has(w,x)&&!has(w,y);
            r.out|=!has(w,a); r.in|=has(w,b);
            anchors|=has(w,a)&&!has(w,b);
            if(has(w,x)&&!has(w,y)) require(has(w,a)&&!has(w,b),"anchor forcing");
            ++t.directed;
        }
        require(anchors==r.band,"anchor translation");
        if(r.band) {
            for(const auto& [d,prev]:result) if(prev.band)
                require(sub(trace,d)||sub(d,trace),"crossing directed traces");
        }
        result.emplace(trace,r);
    }
    require(!result.count(0) && !result.count(group) && group<=g.all,"improper trace");
    return result;
}

// Test the geometric interface independently of any destination. Order the
// two anchors exactly as the query does, then check every subpath, including
// internal edges of a cycle, against all represented partitions.
static void check_path(const Shape& h,Mask group,const Anchor& x,const Anchor& y,
        const std::map<Mask,Signature>& sig,Totals& t) {
    int X[2]={x.left,x.right},Y[2]={y.left,y.right};
    int i=0,j=0;
    if (x.left==y.left && x.right==y.right) {
        require(x.left!=x.right && x.sigma!=y.sigma,"tie direction");
        i=x.sigma<y.sigma?0:1;j=1-i;
    } else {
        std::size_t longest=0;
        for(int r:{0,1}) for(int s:{0,1}) {
            auto path=h.path(X[r],Y[s]);
            if(path.size()>longest) { longest=path.size();i=r;j=s; }
        }
    }
    auto path=h.path(X[i],Y[j]);
    int n=int(path.size())-1;
    require(n>=1,"no projected edge");
    auto offset=[&](int v){
        int k=int(std::find(path.begin(),path.end(),v)-path.begin());
        require(k<=n,"anchor end off path");
        return k;
    };
    int p=offset(X[1-i]),q=offset(Y[1-j]);
    vector<Mask> left,right;
    for(int k=0;k<n;++k) {
        left.push_back(small(h.associated(path[k],path[k+1])));
        right.push_back(small(h.associated(path[k+1],path[k])));
        require(left[k] && right[k] && !(left[k]&right[k]),"edge ends");
        require(sub(left[k]|right[k],group),"nonterminal ends");
        if(k) require(sub(left[k-1],left[k]) && sub(right[k],right[k-1]),"nesting");
    }
    for(auto [d,r]:sig) {
        auto key=has(d,low(group))?group^d:d;
        Bits m;
        for(int v:members(key))m.add(v);
        const auto& sides=h.sides[h.index.at(m)];
        int hit=-1;
        for(int k=0;k<n;++k) if(sides[path[k]]!=sides[path[k+1]]) {
            require(hit<0,"multiple hits on a proper path");
            hit=k;
        }
        bool front=faces(d,left.front(),right.back());
        require(r.band==front,"edge projection orientation");
        for(int a=0;a<n;++a)for(int b=a;b<n;++b) {
            require(faces(d,left[a],right[b])==(front && a<=hit && hit<=b),"subpath faces");
            ++t.longPath;
        }
        // The reverse trace has both assignment bits complemented.
        auto reverse=sig.at(group^d);
        require((r.out && reverse.out)==(hit>=0 && hit<p),"left variability");
        require((r.in && reverse.in)==(hit>=q),"right variability");
    }
}

static void test_point(const Instance& g,const Compiler& b,int mu,int x,int y,int a,int z,
        int u,const Formula& f,const std::map<Mask,Signature>& sig,Totals& t) {
    Mask group=small(b.d.group[mu]);
    auto check=[&](const Rec& r) { return b.o.matches(r,b.o.node[u],b.o.pos[u]); };
    bool M=false,O=false,A=false,B=false,split=false,whole=false;
    for(Mask raw:g.minimum[u]) {
        if(has(raw,x)!=has(raw,y)) {
            if((group&raw) && (group&raw)!=group) split=true;
            else whole=true;
        }
        for(Mask side:{raw,raw^g.all}) {
            auto d=side&group;
            if(!d || d==group)continue;
            auto r=sig.at(d);
            if(!r.band)continue;
            M|=!r.out && !r.in;
            O|=r.out && r.in;
            A|=r.out && has(side,a);
            B|=r.in && !has(side,z);
        }
    }
    ++t.cases;t.gap+=M;t.overlap+=O;t.held+=whole;
    require(split==(M || (O && A && B) || (!O && (A || B))),"trace formula");
    bool pathHit=std::any_of(f.inner.begin(),f.inner.end(),check);
    require(M==(!f.overlap && pathHit) && O==(f.overlap && pathHit),"interior query");
    require(A==check(f.ax) && B==check(f.ay),"outer query");
    require(whole==check(f.unsplit),"whole query");
    require(f.eval(check)==(split||whole),"union");
}

// Compare the semantic order induced by *all* sides, allowing a different
// linear extension when two profiles are incomparable.
static void ranks(const Instance& g,const Compiler& compiler,int mu,Mask group,
                  const Family& both,Totals& t) {
    const auto& geometry=compiler.geo[mu];
    const auto& local=compiler.o.data[mu].local;
    vector<int> names=compiler.o.data[mu].vertices;
    for(int child:compiler.d.children[mu])names.push_back(low(compiler.d.group[child]));
    require(local.size()==names.size(),"anchor list");
    vector<Mask> whole;
    for(Mask w:g.minimum[low(group)]) if(sub(group,w))whole.push_back(w);
    auto order=[](int left,int right,bool xy,bool yx) {
        return left<right?xy:left>right?yx:!xy&&!yx;
    };
    for(int i=0;i<int(names.size());++i)for(int j=0;j<i;++j) {
        int x=names[i],y=names[j];
        auto& a=local[i];
        auto& b=local[j];
        bool xy=false,yx=false;
        for(Mask w:whole) {
            xy|=has(w,x)&&!has(w,y);
            yx|=has(w,y)&&!has(w,x);
        }
        require(order(a.tau,b.tau,xy,yx),"whole rank");
        ++t.rankTests;
        if(!geometry)continue;
        auto& geom=*geometry;
        bool same=(a.left==b.left && a.right==b.right && a.left!=a.right);
        bool different=false;
        xy=yx=false;
        for(auto& [d,sides]:both) {
            if(has(d,low(group)))continue;
            Bits key;
            for(int v:members(d))key.add(v);
            const auto& flags=geom.sides[geom.index.at(key)];
            bool crossesPath=same && flags[a.left]!=flags[a.right];
            for(Mask w:sides) if(has(w,x)!=has(w,y)) {
                different=true;
                if(same) {
                    require(crossesPath,"intact path has different assignments");
                    if(int(has(w,x))==flags[a.left])xy=true;else yx=true;
                }
            }
        }
        require(different==(a.phi!=b.phi),"equivalence ranks");
        if(same) {
            ++t.sharedRanks;
            require(order(a.sigma,b.sigma,xy,yx),"direction ranks");
        }
    }
}

// Ternary membership conditions: free, required inside, required outside.
// Compare feasibility, the least witness and the largest attainable side
// directly against the full optimizer family, including empty constraints.
static void constrained(const Instance& g,const FlowSource& f,Totals& t) {
    require(f.flows==g.n-1,"unexpected max-flow count");
    if(g.n>6)return;
    for(int u=1;u<g.n;++u) {
        for(Mask a=0;a<=g.all;++a) {
            Mask rest=g.all^a;
            Bits in;
            for(int x:members(a))in.add(x);
            for(Mask b=rest;;b=(b-1)&rest) {
                Bits out,w;
                for(int x:members(b))out.add(x);
                Mask minSide=g.all,maxSide=0;
                for(Mask side:g.minimum[u]) if(faces(side,a,b)) {
                    minSide&=side;
                    maxSide|=side;
                }
                bool yes=f.least(u,in,out,w);
                require(yes==bool(maxSide),"feasibility");
                ++t.constraints;
                if(yes) {
                    require(small(w)==minSide,"least constrained side");
                    Mask large=0;
                    for(int x:members(f.far[u])) if(!(f.basis[u][x]&out))
                        large|=small(f.basis[u][x]);
                    require(large==maxSide,"greatest constrained side");
                }
                if(!b)break;
            }
        }
    }
}

static void audit(int n,const Graph& edges,Totals& t) {
    Instance g(n,edges);
    FlowSource input(n,edges);
    constrained(g,input,t);
    Stats report;
    Compiler b(input,report,0);
    ++t.graphs;
    for(int u=1;u<n;++u)
        require(input.value[u]==g.value[u] && small(input.far[u])==g.far[u] &&
                small(input.nearSide[u])==g.nearSide[u],"extreme sides");
    for(int mu=1;mu<b.d.m;++mu) {
        Mask group=small(b.d.group[mu]);
        Mask down=small(b.d.down[mu]);
        ++t.nodes;
        Family sides=check_samples(g,group,b.support[mu],t);
        const auto& geom=b.geo[mu];
        require(bool(geom)==!sides.empty(),"capacity gate");
        if(geom)reconstruct(g,group,sides,*geom,t);
        ranks(g,b,mu,group,sides,t);
        // The extremal-side test enumerates every permitted pivot on every
        // child. It works without the query index's LCA or child selectors.
        auto choices=[&](int x) {
            if(has(group,x)) return bit(x);
            Mask out=0;
            for(int i:members(down&~group)) if(has(g.far[i],x)) {
                bool immediate=true;
                for(int j:members(down&~group)) if(g.far[j]!=g.far[i] && sub(g.far[i],g.far[j]))
                    immediate=false;
                if(immediate)out|=bit(i);
            }
            require(out,"missing pivot");
            return out;
        };
        for(auto [x0,y0,weight]:edges) {
            if(x0==y0 || !has(down,x0) || !has(down,y0))continue;
            bool lowest=true;
            for(int i:members(down&~group)) if(has(g.far[i],x0)&&has(g.far[i],y0))lowest=false;
            if(!lowest)continue;
            if(b.o.dag->lowest(b.o.node[x0],b.o.node[y0]).size()==2) ++t.two;
            for(int order:{0,1}) {
                int x=order?y0:x0,y=order?x0:y0;
                for(int a:members(choices(x)))for(int z:members(choices(y))) {
                    ++t.formulas;t.anchors+=(x!=a || y!=z);
                    auto X=b.make_anchor(mu,a),Y=b.make_anchor(mu,z);
                    auto sig=signature(g,group,sides,x,y,a,z,t);
                    bool present=false;
                    for(auto [d,r]:sig)present|=r.band;
                    require(present==(X.phi!=Y.phi),"distinguishability");
                    if(present) { ++t.decidable;check_path(*geom,group,X,Y,sig,t); }
                    auto f=compile(b.o.data[mu],X,Y);
                    for(int u=1;u<n;++u) if(sub(group,g.far[u]))
                        test_point(g,b,mu,x,y,a,z,u,f,sig,t);
                }
            }
        }
    }
}

static bool connected(int n,const Graph& g) {
    Mask reached=1,prior;
    do {
        prior=reached;
        for(auto [x,y,w]:g) if(has(reached,x)||has(reached,y))
            reached|=bit(x)|bit(y);
    } while(reached!=prior);
    return pop(reached)==n;
}
static void trial(int n,const Graph& g,Totals& t) {
    try { audit(n,g,t); }
    catch(const std::exception& e) {
        std::cerr<<"failed n="<<n<<" "<<e.what()<<"\n";
        for(auto [x,y,w]:g)std::cerr<<x<<" "<<y<<" "<<w<<"\n";
        throw;
    }
}
static void all_graphs(int n,int radix,Totals& t) {
    int end=1;
    for(int j=0;j<n*(n-1)/2;++j)end*=radix;
    for(int key=0;key<end;++key) {
        int x=key;
        Graph g;
        for(int a=0;a<n;++a)for(int b=a+1;b<n;++b,x/=radix)
            if(x%radix)g.push_back({a,b,x%radix});
        if(connected(n,g))trial(n,g,t);
    }
}
// Reversing a terminal pattern preserves the ordered two-vertex tests.
// Reversing *every* one-positive/many-negative request would be stronger.
static void orientation_limit() {
    Graph graph{{0,1,3}};
    for(int v:{3,4,5}) {
        graph.push_back({1,v,1});
        graph.push_back({2,v,1});
    }
    Instance g(6,graph);
    FlowSource flow(6,graph);
    require(g.far[1]==62 && g.far[2]==62 && g.value[2]==3,"six-label premise");
    Bits a=Bits::singleton(1),b=Bits::singleton(2);
    std::set<Mask> sampled,solutions;
    for(const auto& side:flow.witnesses(a|b)) if(has(side,2) && !has(side,1))
        sampled.insert(small(side));
    require(sampled==std::set<Mask>{4,12,20,36,60},"six-label samples");
    // Side must contain s,a,r and omit b,p,q. Its complement has b,p,q.
    // Re-evaluate all sides rather than relying on the residual table.
    for(Mask d=0;d<=g.all;++d) {
        if(!faces(d,bit(0)|bit(1)|bit(5),bit(2)|bit(3)|bit(4)))continue;
        int cost=0;
        for(auto [i,j,w]:graph) if(has(d,i)!=has(d,j))cost+=w;
        if(cost==3)solutions.insert(d);
    }
    require(solutions==std::set<Mask>{35} && !sampled.count(63^35),"reverse request lost");
    Bits lowSide;
    require(flow.least(2,b|Bits::singleton(3)|Bits::singleton(4),a|Bits::singleton(5),lowSide)
            && small(lowSide)==28,"general basis request");
    std::cout<<"sourceFacing=35 missingComplement=28 recoveredByBasis=28\n";
}

static void negative() {
    Graph e{{0,1,2},{1,2,1},{2,3,1},{3,4,1},{4,1,1}};
    FlowSource f(5,e);
    Instance g(5,e);
    Stats stat;
    Compiler c(f,stat,0);
    int mu=c.d.node[1];
    Mask group=small(c.d.group[mu]);
    auto samples=c.support[mu];
    Totals t;
    auto full=check_samples(g,group,samples,t);
    auto altered=*c.geo[mu];
    reconstruct(g,group,full,altered,t);
    auto reject=[](auto check,const char* message) {
        try { check(); }
        catch(const std::logic_error& ex) {
            if(std::string(ex.what())==message)return;
            throw;
        }
        throw std::logic_error("corruption not detected");
    };
    altered.sides[0][0]^=1;
    reject([&]{reconstruct(g,group,full,altered,t);},"invalid component map");
    altered=*c.geo[mu];
    altered.projections[1]=altered.projections[2];
    reject([&]{reconstruct(g,group,full,altered,t);},"projection signature");
    samples.erase(std::remove_if(samples.begin(),samples.end(),[&](const Bits& s) {
        return (small(s)&group)==group;
    }),samples.end());
    reject([&]{check_samples(g,group,samples,t);},"missing trace");
    std::cout<<"rejected=3\n";
}

int main(int argc,char** argv) {
    bool quick=argc==2 && std::string(argv[1])=="--quick";
    if(argc>1 && !quick) return 2;
    negative();
    orientation_limit();
    Totals t;
    trial(5,{{0,1,5},{0,2,5},{1,3,1},{2,3,1},{1,4,1},{2,4,1},{3,4,1}},t);
    trial(7,{{0,1,7},{1,2,5},{2,3,4},{3,4,5},{1,5,2},{5,3,1},
             {5,6,1},{2,6,1},{6,4,2}},t);
    trial(5,{{0,2,1},{0,3,2},{0,4,2},{1,2,1},{1,3,1},{1,4,2},{2,3,1},{3,4,1}},t);
    trial(5,{{0,1,3},{1,2,2},{1,3,1},{3,4,1},{4,2,1}},t);
    for(int n:{4,5,6,7,8}) {
        Graph cycle{{0,1,2}};
        for(int i=1;i<=n;++i)cycle.push_back({i,i%n+1,1});
        trial(n+1,cycle,t);
        if(n==4) {
            auto glued=cycle,joined=cycle;
            for(int i=4;i<=7;++i)glued.push_back({i,i==7?4:i+1,1});
            trial(8,glued,t);
            joined.push_back({4,5,2});
            for(int i=5;i<=8;++i)joined.push_back({i,i==8?5:i+1,1});
            trial(9,joined,t);
        }
    }
    for(int n=2;n<=(quick?5:6);++n) all_graphs(n,2,t);
    if(!quick) all_graphs(5,3,t);
    std::mt19937_64 rng(7230451);
    for(int r=0;r<(quick?30:1200);++r) {
        int n=5+int(rng()%6);
        Graph g;
        for(int i=1;i<n;++i)g.push_back({int(rng()%i),i,1+int(rng()%4)});
        for(int i=0;i<n;++i)for(int j=i+1;j<n;++j)
            if(rng()%6==0)g.push_back({i,j,1+int(rng()%4)});
        trial(n,g,t);
    }
    t.print();
    require(t.maxCycles>=2 && t.gap && t.overlap && t.held && t.nontrivial && t.anchors && t.two && t.sharedRanks,
            "insufficient coverage");
    std::cout<<"PASS\n";
}
