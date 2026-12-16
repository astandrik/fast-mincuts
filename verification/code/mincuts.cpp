// A minimal stdin/stdout driver. All labels are zero-based. A weight means
// the number of parallel unit edges; each query changes just one copy.
#include "flow.hpp"

int main() {
    int n, m, s;
    if (!(std::cin>>n>>m>>s) || n<1 || m<0) return 2;
    try {
        auto index=[&]() {
            cuts::Graph g;
            for (int i=0;i<m;++i) {
                int x,y,w;
                if (!(std::cin>>x>>y>>w)) throw std::invalid_argument("bad input edge");
                g.push_back({x,y,w});
            }
            return cuts::SourceIndex(n,s,g);
        }();
        char update;
        while (std::cin>>update) {
            int x,y,destination;
            if ((update!='+' && update!='-') || !(std::cin>>x>>y>>destination) ||
                destination < -1) throw std::invalid_argument("bad query");
            if (destination==-1) {
                auto list=update=='+' ? index.insertions(x,y) : index.failures(x,y);
                std::cout<<list.size();
                for (int t:list) std::cout<<" "<<t;
                std::cout<<"\n";
            } else {
                bool result=update=='+' ? index.insertion(x,y,destination) :
                                          index.failure(x,y,destination);
                std::cout<<int(result)<<"\n";
            }
        }
    } catch (const std::exception& e) {
        std::cerr<<e.what()<<"\n";
        return 1;
    }
}
