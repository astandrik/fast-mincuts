#include "flow.hpp"
#include <random>
#include <tuple>

using namespace cuts;

struct Numbers { long long graphs=0,updates=0,points=0,flows=0; };

// Unit updates are evaluated independently of any residual graph. Enumerate
// every side on the small instances, even when the graph is disconnected.
static void verify(int n,int source,const Graph& edges,Numbers& stats) {
    int x=-1,y=-1;
    try {
        vector<int> cap(bit(n));
        for (Mask m=1;m<bit(n);++m)
            for (auto [u,v,w]:edges) cap[m]+=w*(has(m,u)!=has(m,v));
        auto slow=[&](int a,int b,int delta) {
            vector<int> best(n,100000000);
            for (Mask m=1;m<bit(n);++m) if (!has(m,source)) {
                int v=cap[m]+delta*(has(m,a)!=has(m,b));
                for (int j=0;j<n;++j) if (has(m,j)) best[j]=std::min(best[j],v);
            }
            return best;
        };
        auto before=slow(0,0,0);
        SourceIndex q(n,source,edges);
        // Exactly one maximum flow for each vertex other than the source
        // in its connected component. The baseline capacities define it here.
        int core=0;
        for(int u=0;u<n;++u)if(u!=source && before[u]>0)++core;
        require(q.preprocessing_flows()==core,"flow count");
        ++stats.graphs; stats.flows+=q.preprocessing_flows();
        auto compare=[&](int sign) {
            auto after=slow(x,y,sign);
            auto changed=sign<0 ? q.failures(x,y) : q.insertions(x,y);
            vector<int> count(n);
            for (int u:changed) { require(0<=u && u<n,"unknown label"); ++count[u]; }
            for (int u=0;u<n;++u) {
                bool point=sign<0 ? q.failure(x,y,u) : q.insertion(x,y,u);
                bool actual=after[u]!=before[u];
                require(count[u]==int(actual) && point==actual,"oracle mismatch");
                ++stats.points;
            }
            ++stats.updates;
        };
        for (x=0;x<n;++x) for (y=x;y<n;++y) compare(1);
        for (auto e:edges) { x=e.x;y=e.y;compare(-1);std::swap(x,y);compare(-1); }
    } catch (const std::exception& ex) {
        std::cerr<<ex.what()<<" n="<<n<<" s="<<source<<" x="<<x<<" y="<<y;
        for (auto [a,b,w]:edges) std::cerr<<' '<<a<<'-'<<b<<'/'<<w;
        std::cerr<<std::endl;
        throw;
    }
}
static void show(const char* label,Numbers s) {
    std::cout<<label<<" graphs="<<s.graphs<<" updates="<<s.updates
             <<" points="<<s.points<<" flows="<<s.flows<<std::endl;
}
static void enumerate(int n,int radix) {
    int end=1;
    for (int i=0;i<n*(n-1)/2;++i) end*=radix;
    Numbers s;
    for (int v=0;v<end;++v) {
        Graph graph;
        int k=v;
        for (int x=0;x<n;++x) for (int y=x+1;y<n;++y,k/=radix)
            if (k%radix) graph.push_back({x,y,k%radix});
        verify(n,0,graph,s);
    }
    std::cout<<"n="<<n<<" radix="<<radix<<" ";
    show("all",s);
}

static void critical() {
    Numbers s;
    // Matching nearest sides, farthest sides and old values do not suffice.
    Graph one{{0,2,1},{0,3,3},{1,2,2},{1,3,2},{2,3,1}};
    Graph two{{0,1,1},{0,3,3},{1,2,1},{1,3,2},{2,3,3}};
    FlowSource I(4,one), II(4,two);
    require(I.far==II.far && I.nearSide==II.nearSide && I.value==II.value,
            "different extreme cut data");
    require(SourceIndex(4,0,one).failure(1,3,2) && !SourceIndex(4,0,two).failure(1,3,2),
            "extreme cut shortcut");
    // Equal nontrivial projections. Changing AND to OR gives a false positive.
    Graph h{{0,2,1},{0,3,2},{0,4,2},{1,2,1},{1,3,1},{1,4,2},{2,3,1},{3,4,1}};
    SourceIndex eq(5,0,h);
    require(!eq.failure(1,2,3) && eq.failure(1,2,4),"conjunction control");
    // Identical point projections. The whole-node test remains necessary.
    Graph f{{0,1,2},{0,3,1},{1,3,1},{1,2,3}};
    SourceIndex point(4,0,f);
    require(point.failure(1,3,1) && point.failure(1,3,2),"whole-node control");
    vector<std::pair<int,Graph>> cases{
        {4,one},{4,two},{5,h},{4,f},{1,{{0,0,1}}},{5,{{1,2,2},{3,4,2},{2,2,1}}},
        {5,{{0,1,5},{1,2,2},{1,3,2},{2,4,1},{3,4,1}}},
        {5,{{0,1,3},{1,2,2},{1,3,1},{3,4,1},{4,2,1}}},
        {5,{{0,1,5},{0,2,5},{1,3,1},{2,3,1},{1,4,1},{2,4,1},{3,4,1}}},
        {7,{{0,1,7},{1,2,5},{2,3,4},{3,4,5},{1,5,2},{5,3,1},{5,6,1},{2,6,1},{6,4,2}}},
        {8,{{0,1,4},{1,2,4},{2,3,4},{3,4,2},{4,5,2},{5,6,2},{3,6,2},{5,7,4}}}
    };
    for (const auto& [n,edges]:cases) for (int source=0;source<n;++source)
        verify(n,source,edges,s);
    show("critical",s);
}

static void larger() {
    // Two independently characterized graph families with n beyond 64.
    int n=81;
    Graph path;
    for (int i=1;i<n;++i) path.push_back({i-1,i,1});
    SourceIndex p(n,0,path);
    for (int i=1;i<n;++i) {
        auto xs=p.failures(i-1,i);
        require(int(xs.size())==n-i,"path suffix size");
        for (int j=0;j<n;++j) {
            require(p.failure(i-1,i,j)==(j>=i),"path suffix test");
            require(p.insertion(0,i,j)==(j>0 && j<=i),"path prefix test");
        }
    }
    Graph family;
    int last=9;
    for (int i=1;i<=last;++i) family.push_back({0,i,2*n});
    vector<Pair> choice(n);
    for (int v=last+1;v<n;++v) {
        int a=1+(v%last),b=1+((v/last+v)%(last-1));
        if (b>=a) ++b;
        family.push_back({v,a,1});family.push_back({v,b,1}); choice[v]={a,b};
    }
    SourceIndex q(n,0,family);
    for (int v=last+1;v<n;++v) for (int i=1;i<=last;++i)
        require(q.insertion(i,v,i)==(choice[v].first!=i && choice[v].second!=i),
                "chosen parent incidence");
    std::cout<<"structured beyond one machine word n="<<n
             <<" pathFlows="<<p.preprocessing_flows()<<" incidenceFlows="
             <<q.preprocessing_flows()<<std::endl;
}
int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="--seven") {
        enumerate(7,2);
        std::cout<<"PASS"<<std::endl;
        return 0;
    }
    bool quick=argc==2 && std::string(argv[1])=="--quick";
    if (argc>1 && !quick) return 2;
    critical();
    for (int n=1;n<=(quick?5:6);++n) enumerate(n,2);
    if (!quick) enumerate(5,3);
    std::mt19937_64 rng(0x261217ULL);
    Numbers s;
    for (int r=0;r<(quick?80:2000);++r) {
        int n=5+int(rng()%6);
        Graph g;
        for (int i=0;i<n;++i) for (int j=i;j<n;++j)
            if (rng()%9<=unsigned(r%5)) g.push_back({i,j,1+int(rng()%4)});
        verify(n,int(rng()%n),g,s);
    }
    show("sampled",s);
    if (!quick) larger();
    std::cout<<"PASS"<<std::endl;
}
