// Independent specification for small inputs, plus large structured tests.
#include "local_width_two.hpp"
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <string>

using namespace lw2;
using U = std::uint64_t;
using Edges = vector<std::pair<int,int>>;
static U bit(int i) { return U{1} << i; }
static int low(U x) {
    int i = 0;
    while (!(x & 1)) { ++i; x >>= 1; }
    return i;
}
struct Counts {
    U graphs = 0, valid = 0, queries = 0, answers[3]{}, tie = 0, dummy = 0,
      deep = 0, forced = 0, triple = 0, fork = 0;
    void print(std::string family, int n) const {
        std::cout << family << " n=" << n << " total=" << graphs
                  << " accepted=" << valid << " rejected3=" << triple
                  << " rejectedFork=" << fork << " pairs=" << queries
                  << " empty=" << answers[0] << " one=" << answers[1]
                  << " two=" << answers[2] << " ties=" << tie
                  << " dummy=" << dummy << " deep=" << deep
                  << " forced=" << forced << std::endl;
    }
};
static void ensure(bool ok, const char* where) {
    if (!ok) throw std::logic_error(where);
}
static bool verify(int n, const Edges& edges, const vector<int>& order, Counts& c) {
    try {
        ensure(n <= 63, "test size");
        Graph g(n);
        U adj[64]{}, anc[64]{}, inc[64]{};
        for (auto [a,b] : edges) {
            g.arc(a,b);
            adj[b] |= bit(a);
        }
        // Warshall closure, independent of the topological order and index.
        for (int i=0; i<n; ++i) anc[i]=adj[i]|bit(i);
        for (int k=0; k<n; ++k)
            for (int i=0; i<n; ++i)
                if (anc[i]&bit(k)) anc[i] |= anc[k];
        for (int i=0; i<n; ++i)
            for (int j=0; j<n; ++j)
                if (!(anc[i]&bit(j)) && !(anc[j]&bit(i))) inc[i] |= bit(j);
        bool valid=true;
        // Literal incomparable triple in an inclusive ancestor set.
        for (int i=0; i<n && valid; ++i)
            for (U a=anc[i]; a && valid; a&=a-1) {
                U both=inc[low(a)]&a;
                for (U b=both; b; b&=b-1)
                    if (inc[low(b)]&both) { valid=false; break; }
            }
        Events e;
        auto idx=Index::build(g,order,&e);
        ++c.graphs;
        c.tie+=e.tie; c.dummy+=e.tie_dummy; c.deep+=e.tie_deep; c.forced+=e.forced;
        c.triple+=e.reject_three; c.fork+=e.reject_test;
        ensure(bool(idx)==valid,"recognition");
        if (!valid) {
            ensure(e.reject_three+e.reject_test==1,"unexplained rejection");
            return false;
        }
        ++c.valid;
        auto cover = [&](int a, int b) {
            if (!(adj[b]&bit(a))) return false;
            for (U t=anc[b]&~(bit(a)|bit(b)); t; t&=t-1)
                if (anc[low(t)]&bit(a)) return false;
            return true;
        };
        for (int x=0; x<n; ++x) {
            // Build every incomparability component independently and two-colour it.
            U colors[2]{}, unseen=anc[x];
            for (int seed : order) {
                if (!(unseen&bit(seed))) continue;
                unseen &= ~bit(seed);
                if (!(inc[seed]&anc[x])) {
                    colors[0]|=bit(seed); colors[1]|=bit(seed);
                    continue;
                }
                colors[0]|=bit(seed);
                U pending=bit(seed);
                while (pending) {
                    int v=low(pending);
                    pending&=pending-1;
                    int b=bool(colors[1]&bit(v));
                    ensure(!(inc[v]&colors[b]),"two-colouring");
                    U more=inc[v]&unseen;
                    colors[1-b]|=more;
                    unseen&=~more;
                    pending|=more;
                }
            }
            for (int b=0; b<2; ++b) {
                U path=0;
                for (int v=x; v!=-1; v=idx->parent(b,v)) {
                    ensure(!(path&bit(v)),"parent cycle");
                    path|=bit(v);
                    int p=idx->parent(b,v);
                    if (p!=-1) ensure(cover(p,v),"non-cover edge");
                }
                ensure(path==colors[b],"wrong canonical path");
            }
            for (int y=0; y<n; ++y) {
                ++c.queries;
                ensure(idx->reaches(x,y)==bool(anc[y]&bit(x)),"wrong reachability");
                U common=anc[x]&anc[y], expected=common;
                for (U t=common; t; t&=t-1) {
                    int v=low(t);
                    expected &= ~(anc[v]&~bit(v));
                }
                auto answers=idx->lowest(x,y);
                ensure(answers.size()<=2,"too many answers");
                ++c.answers[answers.size()];
                for (const auto& h : answers) {
                    ensure(expected&bit(h.lca),"wrong or duplicate LCA");
                    expected&=~bit(h.lca);
                    auto check = [&](int endpoint, int witness) {
                        if (endpoint==h.lca) return witness==-1;
                        return witness>=0 && witness<n && cover(h.lca,witness)
                               && bool(anc[endpoint]&bit(witness));
                    };
                    ensure(check(x,h.to_x) && check(y,h.to_y),"child witness");
                }
                ensure(!expected,"missing LCA");
            }
        }
        return true;
    } catch (const std::exception& e) {
        std::cerr << "Failure " << e.what() << " order";
        for (int v : order) std::cerr << ' ' << v;
        std::cerr << " arcs";
        for (auto [a,b] : edges) std::cerr << ' ' << a << "->" << b;
        std::cerr << std::endl;
        throw;
    }
}
static vector<int> identity(int n) {
    vector<int> order(n);
    std::iota(order.begin(),order.end(),0);
    return order;
}
static void enumerate(int limit) {
    for (int n=0; n<=limit; ++n) {
        Edges all, edges;
        for (int v=1; v<n; ++v)
            for (int u=0; u<v; ++u) all.emplace_back(u,v);
        auto order=identity(n);
        Counts c;
        for (U s=0; s<bit(int(all.size())); ++s) {
            edges.clear();
            for (U t=s; t; t&=t-1) edges.push_back(all[low(t)]);
            verify(n,edges,order,c);
        }
        c.print("ordered",n);
        ensure(c.valid+c.triple+c.fork==c.graphs,"totals");
    }
}

static void samples(int trials) {
    std::mt19937_64 rnd(0xab12345ULL);
    Counts c;
    for (int t=0; t<trials; ++t) {
        int n=8+int(rnd()%56);
        auto order=identity(n);
        std::shuffle(order.begin(),order.end(),rnd);
        Edges edges;
        int last[2]={-1,-1};
        for (int i=0; i<n; ++i) {
            int b=int(rnd()%2);
            auto arc=[&](int j) {
                if (j>=0) edges.emplace_back(order[j],order[i]);
            };
            if (t%3==0 && i) {
                arc(int(rnd()%i));
                if (rnd()%2) arc(int(rnd()%i));
            } else if (t%3==1) {
                // Globally width two with extra cross and redundant arcs.
                arc(last[b]);
                if (i && rnd()%3) arc(int(rnd()%i));
                last[b]=i;
            } else if (i>0) {
                // Arbitrary width, attach leaves to a small top chain pair.
                int k=std::max(2,n/3);
                if (i<k) {
                    arc(last[b]);
                    last[b]=i;
                } else {
                    arc(int(rnd()%k)); arc(int(rnd()%k));
                }
            }
            if (!edges.empty() && rnd()%5==0) edges.push_back(edges.back());
        }
        std::shuffle(edges.begin(),edges.end(),rnd);
        bool ok=verify(n,edges,order,c);
        ensure(t%3==0 || ok,"positive family");
        if (t%31==0) {
            Graph g(n);
            for (auto [a,b] : edges) g.arc(a,b);
            ensure(verify(n,edges,g.topological(),c)==ok,"order dependence");
        }
    }
    c.print("sampled",63);
}
static void controls() {
    Graph cycle(2); cycle.arc(0,1); cycle.arc(1,0);
    ensure(!Index::build(cycle),"cycle accepted");
    Graph loop(1); loop.arc(0,0);
    ensure(!Index::build(loop),"loop accepted");
    Graph singleton(1);
    ensure(!Index::build(singleton,vector<int>{1}),"invalid order");
    Graph g(5); g.arc(0,3); g.arc(1,3); g.arc(2,4); g.arc(3,4);
    ensure(!Index::build(g),"indegree two is not enough");
    Graph h(4); h.arc(0,2); h.arc(0,3); h.arc(1,2); h.arc(1,3);
    auto i=Index::build(h);
    ensure(i && i->lowest(2,3).size()==2,"two minima");
    // No same-colour LCA in the original graph, even though 1 is common.
    Graph mixed(5); mixed.arc(0,3); mixed.arc(1,3); mixed.arc(1,4); mixed.arc(2,4);
    auto m=Index::build(mixed,identity(5));
    ensure(m && m->parent(1,3)==1 && m->parent(0,4)==1,"opposite colours");
    auto hits=m->lowest(3,4);
    ensure(hits.size()==1 && hits[0].lca==1 && hits[0].to_x==3 && hits[0].to_y==4,
           "opposite-colour LCA");
    std::cout << "controls passed" << std::endl;
}
static void stress(int n) {
    Graph line(n);
    for (int i=1; i<n; ++i) line.arc(i-1,i);
    auto a=Index::build(line);
    ensure(a && a->reaches(0,n-1) && !a->reaches(n-1,0),"long path");
    auto p=a->lowest(n-1,0);
    ensure(p.size()==1 && p[0].lca==0 && p[0].to_x==1 && p[0].to_y==-1,"line query");
    Graph ladder(n);
    for (int i=2; i<n; ++i) {
        int start=(i/2-1)*2;
        ladder.arc(start,i); ladder.arc(start+1,i);
    }
    auto b=Index::build(ladder);
    ensure(bool(b),"stacked diamonds");
    for (int i=2; i+1<n; i+=2) {
        auto ans=b->lowest(i,i+1);
        ensure(ans.size()==2 && ans[0].lca+ans[1].lca==2*i-3,"layer minima");
        for (auto h : ans) ensure(h.to_x==i && h.to_y==i+1,"layer children");
    }
    std::cout << "long path and paired layers n=" << n << " passed" << std::endl;
}
int main(int argc, char** argv) {
    bool small=argc==2 && std::string(argv[1])=="--quick";
    if (argc>1 && !small) return 2;
    controls();
    enumerate(small?6:7);
    samples(small?200:10000);
    stress(small?4096:200000);
    std::cout << "PASS" << std::endl;
}
