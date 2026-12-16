// Query-side code. No graph or cut family is retained. The accompanying
// exponential builder is for independent checks on small connected graphs.
#ifndef CUT_QUERIES_HPP
#define CUT_QUERIES_HPP
#include "selected_paths.hpp"

namespace cuts {
using selected::require;
using selected::Directory;
using std::vector;
using Pair=std::pair<int,int>;

constexpr int runs=8, span=1+2*runs, fields=2*span;
using Rec=selected::Record<fields>;
using Part=vector<Rec>;

struct Cactus {
    int real=0;
    vector<int> depth, next;
    vector<Rec> cyclic;
    lw2::detail::Tree tree;
    selected::Vertical<fields> forest;

    int distance(int a, int b) const {
        int r=tree.join(a,b).node;
        return depth[a]+depth[b]-2*depth[r];
    }
    Part path(int a,int b) const {
        Part records;
        auto emit=[&](const Rec& r) { records.push_back(r); };
        auto q=tree.join(a,b);
        if (q.node<real) {
            forest.pieces(a,q.node,emit);
            forest.pieces(b,q.node,emit);
        } else {
            int x=q.first_child,y=q.second_child;
            forest.pieces(a,x,emit);
            if (next[x]==y) emit(cyclic[x]);
            else {
                require(next[y]==x,"improper cycle crossing");
                emit(cyclic[y]);
            }
            forest.pieces(b,y,emit);
        }
        require(records.size()<=13,"piece bound exceeded");
        return records;
    }
};

// The node number of the owning farthest side is known from its table.
struct Anchor {
    int left=-1, right=-1;
    int phi=-1, sigma=-1, tau=-1;
    Rec side[2], together;
};
struct Node {
    vector<int> vertices;
    vector<Anchor> local;
    vector<Pair> incidences; // at most two pairs: parent node, slot in that parent
    Cactus skeleton;
    bool can_split=false;
};

struct Formula {
    Rec unsplit, ax, ay;
    Part inner;
    bool overlap=false;
    template<class Eval>
    bool eval(Eval test) const {
        if (test(unsplit)) return true;
        bool hit=false;
        for (const Rec& r:inner) hit=hit || test(r);
        if (hit && !overlap) return true;
        if (hit) return test(ax) && test(ay);
        return test(ax) || test(ay);
    }
    template<class Visit>
    void records(Visit f) const {
        f(unsplit); f(ax); f(ay);
        for (const Rec& r:inner) f(r);
    }
};

inline Formula compile(const Node& n,const Anchor& x,const Anchor& y) {
    Formula f;
    if (x.tau!=y.tau) f.unsplit=(x.tau>y.tau ? x : y).together;
    if (!n.can_split || x.phi==y.phi) return f;
    const auto& g=n.skeleton;
    int xend[2]={x.left,x.right}, yend[2]={y.left,y.right};
    int i=0, j=0;
    if (x.left==y.left && x.right==y.right) {
        require(x.left!=x.right && x.sigma!=y.sigma,"equal projection direction");
        i=x.sigma<y.sigma ? 0 : 1;
        j=1-i;
    } else {
        int far=-1;
        for (int a=0;a<2;++a)
            for (int b=0;b<2;++b) {
                int d=g.distance(xend[a],yend[b]);
                if (d>far) { i=a; j=b; far=d; }
            }
    }
    int a=xend[i], b=yend[j], p=xend[1-i], q=yend[1-j];
    require(a!=b && g.distance(a,p)+g.distance(p,b)==g.distance(a,b) &&
            g.distance(a,q)+g.distance(q,b)==g.distance(a,b),"inconsistent extrema");
    f.ax=x.side[i]; f.ay=y.side[j];
    f.overlap=g.distance(a,p)>g.distance(a,q);
    f.inner=g.path(p,q);
    return f;
}

struct Oracle {
    int source=0;
    vector<int> node, pos, local_index;
    vector<Node> data;
    std::optional<lw2::Index> dag;
    vector<int> near, near_parent;
    vector<vector<int>> nearest;
    lw2::detail::Tree tree;
    // Reusable catch-and-clear lists avoid O(n) initialization per query.
    vector<unsigned char> printed, seen;

    const Anchor& anchor(int a,int x,int child) const {
        if (child==-1) {
            require(node[x]==a,"bad same-node witness");
            return data[a].local[local_index[x]];
        }
        for (auto [parent,slot]:data[child].incidences)
            if (parent==a) return data[a].local[slot];
        throw std::logic_error("unknown parent arc");
    }
    Formula formula(int x,int y,const lw2::Answer& a) const {
        return compile(data[a.lca],anchor(a.lca,x,a.to_x),anchor(a.lca,y,a.to_y));
    }
    bool matches(const Rec& r,int nu,int coordinate) const {
        for (int i:{0,span}) {
            int m=r.field[i];
            if (m<0) break;
            if (m!=nu) {
                if (dag->reaches(m,nu)) return true;
                continue;
            }
            for (int j=i+1;j<i+span && r.field[j]>=0;j+=2)
                if (r.field[j]<=coordinate && coordinate<=r.field[j+1]) return true;
        }
        return false;
    }
    bool inside(const Formula& f,int nu,int coordinate) const {
        return f.eval([&](const Rec& r){ return matches(r,nu,coordinate); });
    }
    // All true ranges of one node. The number of breakpoints is bounded
    // by the formula size, even if a node contains many vertices.
    template<class Emit>
    bool ranges(const Formula& f,int nu,Emit emit) const {
        vector<int> cut{0,int(data[nu].vertices.size())};
        f.records([&](const Rec& r) {
            for (int i:{0,span}) if (r.field[i]==nu)
                for (int j=i+1;j<i+span && r.field[j]>=0;j+=2) {
                    cut.push_back(r.field[j]); cut.push_back(1+r.field[j+1]);
                }
        });
        std::sort(cut.begin(),cut.end());
        bool found=false;
        for (int i=1;i<int(cut.size());++i) {
            int a=cut[i-1], b=cut[i];
            if (a==b || !inside(f,nu,a)) continue;
            found=true;
            for (int j=a;j<b;++j) emit(data[nu].vertices[j]);
        }
        return found;
    }
    bool failed(int x,int y,int u) const {
        if (x==y || u==source) return false;
        int z=node[u];
        bool rx=dag->reaches(z,node[x]), ry=dag->reaches(z,node[y]);
        if (!rx || !ry) return rx!=ry;
        for (auto a:dag->lowest(node[x],node[y]))
            if (dag->reaches(z,a.lca)) return inside(formula(x,y,a),z,pos[u]);
        throw std::logic_error("a common ancestor has no minimum below it");
    }
    template<class Visit>
    void reverse(int a,int b,Visit expand) {
        vector<int> queue;
        auto add=[&](int m) {
            if (m>=0 && !seen[m]) { seen[m]=1; queue.push_back(m); }
        };
        add(a); add(b);
        for (std::size_t i=0;i<queue.size();++i) {
            int m=queue[i];
            if (m==node[source] || !expand(m)) continue;
            for (auto [p,slot]:data[m].incidences) { (void)slot; add(p); }
        }
        for (int m:queue) seen[m]=0;
    }
    vector<int> failures(int x,int y) {
        vector<int> out;
        if (x==y) return out;
        auto emit=[&](int u) {
            if (!printed[u]) { printed[u]=1; out.push_back(u); }
        };
        int a=node[x], b=node[y];
        reverse(a,b,[&](int z) {
            if (dag->reaches(z,a) && dag->reaches(z,b)) return false;
            for (int u:data[z].vertices) emit(u);
            return true;
        });
        for (auto w:dag->lowest(a,b)) {
            if (w.lca==node[source]) continue;
            auto f=formula(x,y,w);
            reverse(w.lca,-1,[&](int z) { return ranges(f,z,emit); });
        }
        for (int u:out) printed[u]=0;
        return out;
    }
    bool inserted(int x,int y,int u) const {
        if (x==y || u==source) return false;
        return (tree.above(near[u],near[x]) && !dag->reaches(node[u],node[y])) ||
               (tree.above(near[u],near[y]) && !dag->reaches(node[u],node[x]));
    }
    vector<int> insertions(int x,int y) const {
        vector<int> out;
        if (x==y) return out;
        auto walk=[&](int a,int b) {
            for (int m=near[a]; m!=near[source]; m=near_parent[m]) {
                int z=node[nearest[m].front()];
                if (dag->reaches(z,node[b])) break;
                out.insert(out.end(),nearest[m].begin(),nearest[m].end());
            }
        };
        walk(x,y); walk(y,x);
        return out;
    }
};
} // namespace cuts
#endif
