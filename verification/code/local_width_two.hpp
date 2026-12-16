// C++17 reference implementation. Arcs go from ancestors to descendants.
// Binary lifting is used only while building the index.
#ifndef LOCAL_WIDTH_TWO_HPP
#define LOCAL_WIDTH_TWO_HPP
#include <algorithm>
#include <array>
#include <cassert>
#include <limits>
#include <optional>
#include <stdexcept>
#include <utility>
#include <vector>

namespace lw2 {
using std::vector;

class Graph {
    vector<vector<int>> in_, out_;
public:
    explicit Graph(int n) {
        if (n < 0 || n > (std::numeric_limits<int>::max()-8)/5)
            throw std::invalid_argument("invalid order");
        in_.resize(n);
        out_.resize(n);
    }
    int size() const { return int(in_.size()); }
    void arc(int a, int b) {
        if (a < 0 || b < 0 || a >= size() || b >= size())
            throw std::out_of_range("arc endpoint");
        in_[b].push_back(a);
        out_[a].push_back(b);
    }
    const vector<int>& incoming(int x) const { return in_[x]; }
    vector<int> topological() const {
        vector<int> order;
        vector<std::size_t> d(size());
        for (int x = 0; x < size(); ++x) {
            d[x] = in_[x].size();
            if (!d[x]) order.push_back(x);
        }
        for (std::size_t i = 0; i < order.size(); ++i)
            for (int x : out_[order[i]])
                if (!--d[x]) order.push_back(x);
        return order;
    }
};

// Optional audit counters, unnecessary after preprocessing.
struct Events {
    long long zero = 0, one = 0, forced = 0, tie = 0;
    long long tie_dummy = 0, tie_deep = 0, reject_three = 0, reject_test = 0;
};

namespace detail {
class GrowingTree {
    vector<vector<int>> up;
    vector<int> depth;
    int lift(int x, int distance) const {
        for (int i = 0; distance; ++i, distance >>= 1)
            if (distance & 1) x = up[i][x];
        return x;
    }
public:
    // The auxiliary root is n. All actual vertices have positive depth.
    explicit GrowingTree(int n) : depth(n+1) {
        int levels = 1;
        for (int k = n; k > 1; k >>= 1) ++levels;
        up.assign(levels, vector<int>(n+1, n));
    }
    void insert(int x, int parent) {
        depth[x] = depth[parent] + 1;
        up[0][x] = parent;
        for (int i = 1; i < int(up.size()); ++i)
            up[i][x] = up[i-1][up[i-1][x]];
    }
    bool above(int a, int x) const {
        return depth[a] <= depth[x] && lift(x,depth[x]-depth[a]) == a;
    }
    std::pair<int,int> children(int x, int y) const {
        // Inputs incomparable. Keep both strictly below their LCA.
        if (depth[x] > depth[y]) x = lift(x,depth[x]-depth[y]);
        if (depth[y] > depth[x]) y = lift(y,depth[y]-depth[x]);
        assert(x != y);
        for (int i = int(up.size())-1; i >= 0; --i) {
            if (up[i][x] == up[i][y]) continue;
            x = up[i][x];
            y = up[i][y];
        }
        return {x,y};
    }
    int parent(int v) const { return up[0][v]; }
    vector<int> release() {
        up[0].pop_back();
        return std::move(up[0]);
    }
};

using Parents = std::array<vector<int>,2>;
inline std::optional<Parents> recognize(const Graph& graph, const vector<int>& order,
                                        Events& events) {
    int n = graph.size();
    if (order.size() != std::size_t(n)) return std::nullopt;
    vector<int> rank(n, -1), r(n, n), b(n, n);
    GrowingTree red(n), blue(n);
    auto above = [&](int a, int x) { return red.above(a,x) || blue.above(a,x); };
    auto passes = [&](int p, int q) {
        return (b[p] == n || blue.above(b[p], q)) &&
               (r[q] == n || red.above(r[q], p));
    };
    for (int i = 0; i < n; ++i) {
        int x = order[i];
        if (x < 0 || x >= n || rank[x] != -1) return std::nullopt;
        int a[2], count = 0;
        for (int u : graph.incoming(x)) {
            if (rank[u] == -1) return std::nullopt;
            if ((count && above(u,a[0])) || (count == 2 && above(u,a[1]))) continue;
            int kept = 0;
            for (int j = 0; j < count; ++j)
                if (!above(a[j],u)) a[kept++] = a[j];
            if (kept == 2) {
                ++events.reject_three;
                return std::nullopt;
            }
            a[kept] = u;
            count = kept+1;
        }
        rank[x] = i;
        int p = n, q = n;
        if (count == 0) {
            ++events.zero;
        } else if (count == 1) {
            ++events.one;
            p = q = a[0];
            r[x] = r[p];
            b[x] = b[p];
        } else {
            p = a[0];
            q = a[1];
            bool forward = passes(p,q), backward = passes(q,p);
            if (!forward && !backward) {
                ++events.reject_test;
                return std::nullopt;
            }
            if (forward && backward) {
                ++events.tie;
                auto [u,v] = red.children(p,q);
                if (red.parent(u) == n) ++events.tie_dummy;
                if (u != p || v != q) ++events.tie_deep;
                if (rank[u] > rank[v]) std::swap(p,q);
            } else {
                ++events.forced;
                if (backward) std::swap(p,q);
            }
            r[x] = p;
            b[x] = q;
        }
        red.insert(x,p);
        blue.insert(x,q);
    }
    return Parents{red.release(),blue.release()};
}

// ±1 RMQ over an Euler walk. Both extreme minima are needed for witnesses.
class Tree {
    struct Range { int first, last; };
    vector<int> tour, depth, enter, leave;
    vector<int> shape, lg;
    vector<Range> micro;
    vector<vector<Range>> sparse;
    int width = 1;
    Range best(Range a, Range b) const {
        int x=depth[a.first], y=depth[b.first];
        if (x != y) return x < y ? a : b;
        return {std::min(a.first,b.first),std::max(a.last,b.last)};
    }
    int offset(int code, int l, int r) const {
        return (code*width+l)*width+r;
    }
    Range small(int block, int l, int r) const {
        auto a=micro[offset(shape[block],l,r)];
        return {block*width+a.first,block*width+a.last};
    }
    Range minima(int l, int r) const {
        int a=l/width, b=r/width;
        if (a==b) return small(a,l%width,r%width);
        auto res=best(small(a,l%width,width-1),small(b,0,r%width));
        if (b-a>1) {
            int d=lg[b-a-1];
            res=best(res,best(sparse[d][a+1],sparse[d][b-(1<<d)]));
        }
        return res;
    }
    void build_tables() {
        int m=int(tour.size()), exponent=0;
        for (int i=m; i>1; i/=2) ++exponent;
        width=std::max(1,exponent/2);
        int codes=1<<(width-1);
        micro.resize(codes*width*width);
        vector<int> rel(width);
        for (int t=0; t<codes; ++t) {
            for (int j=1; j<width; ++j)
                rel[j]=rel[j-1]+((t>>(j-1))&1 ? 1 : -1);
            for (int l=0; l<width; ++l) {
                Range a{l,l};
                for (int r=l; r<width; ++r) {
                    if (rel[r]<rel[a.first]) a={r,r};
                    else if (rel[r]==rel[a.first]) a.last=r;
                    micro[offset(t,l,r)]=a;
                }
            }
        }
        int blocks=(m-1)/width+1;
        shape.assign(blocks,0);
        lg.resize(blocks+1);
        for (int i=2; i<=blocks; ++i) lg[i]=lg[i/2]+1;
        sparse.resize(lg[blocks]+1);
        for (int i=0; i<blocks; ++i) {
            int start=i*width, len=std::min(width,m-start);
            for (int j=1; j<len; ++j)
                if (depth[start+j]>depth[start+j-1]) shape[i]|=1<<(j-1);
            sparse[0].push_back(small(i,0,len-1));
        }
        for (int d=1; d<=lg[blocks]; ++d) {
            int h=1<<(d-1);
            for (int i=0; i<=blocks-2*h; ++i)
                sparse[d].push_back(best(sparse[d-1][i],sparse[d-1][i+h]));
        }
    }
public:
    struct Join { int node, first_child, second_child; };
    // A sentinel at par.size() joins the roots. No recursive traversal.
    Tree() = default;
    explicit Tree(const vector<int>& par) {
        int n=int(par.size());
        vector<vector<int>> children(n+1);
        for (int i=0; i<n; ++i) children[par[i]].push_back(i);
        enter.resize(n+1);
        leave.resize(n+1);
        vector<int> stack{n};
        auto append=[&](int v) {
            tour.push_back(v);
            depth.push_back(int(stack.size())-1);
        };
        append(n);
        while (!stack.empty()) {
            int v=stack.back();
            if (children[v].empty()) {
                leave[v]=int(tour.size())-1;
                stack.pop_back();
                if (!stack.empty()) append(stack.back());
            } else {
                int u=children[v].back();
                children[v].pop_back();
                stack.push_back(u);
                enter[u]=int(tour.size());
                append(u);
            }
        }
        assert(int(tour.size())==2*n+1);
        build_tables();
    }
    bool above(int v, int x) const {
        return enter[v]<=enter[x] && enter[x]<=leave[v];
    }
    Join join(int a, int b) const {
        bool rev=enter[a]>enter[b];
        if (rev) std::swap(a,b);
        auto s=minima(enter[a],enter[b]);
        int t=tour[s.first];
        assert(tour[s.last]==t);
        int x=t==a ? -1 : tour[s.first-1];
        int y=t==b ? -1 : tour[s.last+1];
        if (rev) std::swap(x,y);
        return {t,x,y};
    }
};
} // namespace detail

// -1 denotes a missing witness or parent. Only query vertices 0,...,n-1.
struct Answer { int lca, to_x, to_y; };
class Index {
    int n;
    detail::Parents par;
    detail::Tree f[2], blocks, entry[2];
    vector<int> component;
    Index(detail::Parents parents, const vector<int>& order)
        : n(int(order.size())), par(std::move(parents)), component(n+1) {
        // n is the common artificial top. Keep just the shared parent edges.
        vector<int> common(n+1,n+1);
        vector<int> roots{n};
        component[n]=n+1;
        for (int x : order) {
            if (par[0][x]==par[1][x]) {
                common[x]=par[0][x];
                component[x]=component[common[x]];
            } else {
                component[x]=n+1+int(roots.size());
                roots.push_back(x);
            }
        }
        blocks=detail::Tree(common);
        for (int b=0; b<2; ++b) {
            f[b]=detail::Tree(par[b]);
            // A component proxy is the parent of its members. Its own parent
            // is the first vertex just outside the component on the b-path.
            vector<int> link=component;
            for (int r : roots)
                link.push_back(r==n ? n+1+int(roots.size()) : par[b][r]);
            entry[b]=detail::Tree(link);
        }
    }
    int enter(int b, int x, int c) const {
        auto a=entry[b].join(c,x);
        return a.node==c ? a.second_child : -1;
    }
    int mixed(int x, int y, int redChild) const {
        if (redChild<0) return -1;
        int c=component[redChild];
        int a=enter(0,x,c), b=enter(1,y,c);
        if (a<0 || b<0) return -1;
        return blocks.join(a,b).node;
    }
    int witness(int v, int x) const {
        const auto& tree=f[f[0].above(v,x)?0:1];
        auto a=tree.join(v,x);
        assert(a.node==v);
        return a.second_child;
    }
public:
    static std::optional<Index> build(const Graph& graph, const vector<int>& order,
                                      Events* report = nullptr) {
        Events local;
        auto par=detail::recognize(graph,order,local);
        if (report) *report=local;
        if (!par) return std::nullopt;
        return Index(std::move(*par),order);
    }
    static std::optional<Index> build(const Graph& g) {
        return build(g,g.topological());
    }
    bool reaches(int a, int x) const {
        return f[0].above(a,x) || f[1].above(a,x);
    }
    int parent(int color, int x) const {
        return par[color][x]==n ? -1 : par[color][x];
    }
    vector<Answer> lowest(int x, int y) const {
        auto red=f[0].join(x,y);
        int a[4]={red.node,f[1].join(x,y).node,
                  mixed(x,y,red.first_child),mixed(y,x,red.second_child)};
        vector<Answer> result;
        for (int i=0; i<4; ++i) {
            int v=a[i];
            if (v<0 || v>=n) continue;
            bool keep=true;
            for (int j=0; j<4; ++j) {
                int u=a[j];
                if (u<0 || u>=n) continue;
                if ((v==u && j<i) || (v!=u && reaches(v,u))) keep=false;
            }
            if (keep) result.push_back({v,witness(v,x),witness(v,y)});
        }
        return result;
    }
};
} // namespace lw2
#endif
