#include "finite.hpp"
#include <random>

namespace cuts {
static Mask bits(const vector<int>& out) {
    Mask m=0;
    for (int x:out) { require(!has(m,x),"duplicate"); m|=bit(x); }
    return m;
}
static bool connected(int n,const Graph& g) {
    Mask m=1;
    for (int i=0;i<n;++i) for (auto [x,y,w]:g) {
        (void)w;
        Mask e=bit(x)|bit(y);
        if (e&m) m|=e;
    }
    return m==bit(n)-1;
}
static void verify(int n,const Graph& edges,Stats& stats,int testBlock=0) {
    if (!connected(n,edges)) return;
    int x=-1,y=-1;
    try {
        Instance graph(n,edges);
        Builder<Instance> b(graph,stats,testBlock);
        for (auto edge:edges) {
            x=edge.x; y=edge.y;
            b.audit(x,y); b.audit(y,x);
        }
        // Move out the compact index. Its fields have no references back
        // to the verification builder or to the original graph.
        Oracle q=std::move(b.o);
        for (x=0;x<n;++x) for (y=x+1;y<n;++y) {
            Mask wanted=graph.changed(x,y,1);
            ++stats.queries; ++stats.insert;
            require(bits(q.insertions(x,y))==wanted,"insertion listing");
            for (int u=1;u<n;++u)
                require(q.inserted(x,y,u)==has(wanted,u),"insertion point");
        }
        for (auto edge:edges) {
            x=edge.x; y=edge.y;
            Mask wanted=graph.changed(x,y,-1);
            ++stats.queries; ++stats.fail;
            if (!wanted) ++stats.empty;
            require(bits(q.failures(x,y))==wanted && bits(q.failures(y,x))==wanted,
                    "failure listing");
            for (int u=1;u<n;++u)
                require(q.failed(x,y,u)==has(wanted,u) && q.failed(y,x,u)==has(wanted,u),
                        "failure point");
        }
        ++stats.graphs;
    } catch (const std::exception& ex) {
        std::cerr<<"FAILED "<<ex.what()<<" n="<<n<<" query="<<x<<","<<y<<" edges";
        for (auto [u,v,w]:edges) std::cerr<<" "<<u<<"-"<<v<<"/"<<w;
        std::cerr<<std::endl;
        throw;
    }
}

static void enumerate(int n,int radix) {
    Stats stats;
    int count=1;
    for (int i=0;i<n*(n-1)/2;++i) count*=radix;
    for (int code=0;code<count;++code) {
        Graph g;
        int q=code;
        for (int x=0;x<n;++x) for (int y=x+1;y<n;++y,q/=radix)
            if (q%radix) g.push_back({x,y,q%radix});
        verify(n,g,stats);
    }
    stats.print("exhaustive n="+std::to_string(n)+" radix="+std::to_string(radix));
}

static void fixtures() {
    Stats stats;
    verify(5,{{0,1,5},{1,2,2},{1,3,2},{2,4,1},{3,4,1}},stats);
    // The present edge 3--4 has two incomparable lowest common ancestors.
    verify(5,{{0,1,5},{0,2,5},{1,3,1},{2,3,1},{1,4,1},{2,4,1},{3,4,1}},stats);
    require(stats.both>0,"no two-LCA failure query");
    // A saturated chain on 1..4 of value seven with two bypasses.
    // The two distinct stretched projections of 5 and 6 overlap at 2--3.
    verify(7,{{0,1,7},{1,2,5},{2,3,4},{3,4,5},{1,5,2},{5,3,1},
              {5,6,1},{2,6,1},{6,4,2}},stats);
    require(stats.overlaps>stats.coincident,"missing distinct overlap case");
    // A cycle separated from the source by a double edge, and a tree.
    for (int b:{1,2,4,8,16}) {
        Graph cycle{{0,1,2},{1,11,1}};
        for (int j=1;j<11;++j) cycle.push_back({j,j+1,1});
        verify(12,cycle,stats,b);
        Graph path;
        for (int j=0;j<11;++j) path.push_back({j,j+1,1});
        verify(12,path,stats,b);
        Graph chain{{0,1,2},{1,2,2},{2,3,2},{3,4,2},{4,5,1},{5,6,1},
                    {6,7,1},{4,7,1},{6,8,2},{8,9,2},{9,10,2}};
        verify(11,chain,stats,b);
    }
    stats.print("fixtures");
    require(stats.cycles>0 && stats.maxLength>4,"missing cyclic or long paths");
}
static void random_checks(int count) {
    Stats stats;
    std::mt19937_64 rng(18748171);
    for (int trial=0;trial<count;++trial) {
        int n=5+int(rng()%5);
        Graph g;
        for (int j=1;j<n;++j) {
            int mandatory=int(rng()%j);
            for (int i=0;i<j;++i) if (i==mandatory || rng()%7<=unsigned(trial%3))
                g.push_back({i,j,1+int(rng()%unsigned(1+trial%4))});
        }
        verify(n,g,stats,1<<(trial%5));
    }
    stats.print("random");
}
} // namespace cuts
int main(int argc,char** argv) {
    if (argc==2 && std::string(argv[1])=="--seven") {
        cuts::enumerate(7,2);
        std::cout<<"PASS"<<std::endl;
        return 0;
    }
    bool quick=argc==2 && std::string(argv[1])=="--quick";
    if (argc>1 && !quick) return 2;
    cuts::fixtures();
    for (int n=2;n<=(quick?5:6);++n) cuts::enumerate(n,2);
    if (!quick) cuts::enumerate(5,3);
    cuts::random_checks(quick?200:10000);
    std::cout<<"PASS"<<std::endl;
}
