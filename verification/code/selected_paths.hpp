// C++17 tree range records. Structural preprocessing only uses tree data.
// The merge callback is used only on adjacent valid intervals.
#ifndef SELECTED_PATHS_HPP
#define SELECTED_PATHS_HPP
#include "local_width_two.hpp"
#include <cstdint>
#include <memory>

namespace selected {
using std::vector;
inline void require(bool ok, const char* why) {
    if (!ok) throw std::logic_error(why);
}

// Shared logarithm and selection tables; b is a power of two, <= log(n)/2
// up to rounding and the constant-size base cases.
struct Tables {
    int b=1;
    vector<int> lg, select;
    explicit Tables(int bound, int testBlock=0) : lg(bound+2) {
        for (int i=2; i<=bound+1; ++i) lg[i]=lg[i/2]+1;
        while (4*b<=lg[bound+1]) b*=2;
        if (testBlock) b=testBlock;
        require(1<=b && b<=16 && (b&(b-1))==0 && b<=bound,"invalid block size");
        select.assign((1<<b)*b,-1);
        for (int m=1; m<(1<<b); ++m) {
            int j=0;
            for (int i=b-1; i>=0; --i)
                if (m&(1<<i)) select[m*b+j++]=i;
        }
    }
};
using Directory = std::shared_ptr<const Tables>;

// A level ancestor directory. Longest-child ladders are extended upward
// by their own length. Only O(n/b) marked vertices have full jump tables.
// Each remaining component has less than b vertices. Its preorder numbers
// on a root path fit in one mask, most recent bit first in select[].
class Levels {
    struct Ladder { vector<int> nodes; };
    Directory table;
    vector<int> dep, ladder, at, mark, small, mask;
    vector<vector<int>> chunks, jump;
    vector<Ladder> lines;
public:
    Levels() = default;
    Levels(const vector<int>& parent, Directory data) : table(std::move(data)) {
        int n=int(parent.size()), b=table->b;
        require(n<int(table->lg.size())-1,"level directory capacity");
        vector<vector<int>> kids(n+1);
        for (int i=0;i<n;++i) {
            require(parent[i]>=0 && parent[i]<=n,"invalid parent");
            kids[parent[i]].push_back(i);
        }
        vector<int> order=kids[n];
        dep.assign(n+1,-1);
        for (int i=0;i<int(order.size());++i) {
            int u=order[i];
            dep[u]=dep[parent[u]]+1;
            for (int w:kids[u]) order.push_back(w);
        }
        require(int(order.size())==n,"cycle in parent data");
        vector<int> longKid(n,-1), h(n,1), balance(n,1);
        vector<bool> special(n,false);
        for (auto i=order.rbegin();i!=order.rend();++i) {
            int u=*i;
            for (int w:kids[u]) {
                balance[u]+=balance[w];
                if (1+h[w]>h[u]) { h[u]=1+h[w]; longKid[u]=w; }
            }
            if (balance[u]>=b) { special[u]=true; balance[u]=0; }
        }
        ladder.resize(n); at.resize(n);
        mark.assign(n+1,n); small.assign(n+1,-1); mask.resize(n+1);
        for (int u:order) {
            int p=parent[u];
            if (p==n || longKid[p]!=u) {
                vector<int> line;
                for (int z=p;z!=n && int(line.size())<h[u];z=parent[z]) line.push_back(z);
                std::reverse(line.begin(),line.end());
                for (int z=u;z!=-1;z=longKid[z]) {
                    ladder[z]=int(lines.size()); at[z]=int(line.size()); line.push_back(z);
                }
                lines.push_back({std::move(line)});
            }
            if (special[u]) {
                mark[u]=u;
            } else {
                mark[u]=mark[p];
                if (small[p]<0) { small[u]=int(chunks.size()); chunks.emplace_back(); }
                else small[u]=small[p];
                auto& part=chunks[small[u]];
                require(int(part.size())<b,"oversized microtree");
                mask[u]=mask[p] | (1<<int(part.size()));
                part.push_back(u);
            }
        }
        // BFS order suffices for the path masks: a parent precedes its children.
        jump.resize(n);
        vector<int> path, stack=kids[n];
        while (!stack.empty()) {
            int v=stack.back(); stack.pop_back();
            path.resize(dep[v]); path.push_back(v);
            if (special[v]) {
                for (int i=0; i<=table->lg[dep[v]] && (1<<i)<=dep[v]; ++i)
                    jump[v].push_back(path[dep[v]-(1<<i)]);
            }
            for (int w:kids[v]) stack.push_back(w);
        }
    }
    int depth(int u) const { return dep[u]; }
    int up(int u,int d) const {
        require(0<=d && d<=dep[u],"level query outside tree");
        if (!d) return u;
        int z=mark[u];
        if (d<dep[u]-dep[z]) {
            int i=table->select[mask[u]*table->b+d];
            require(i>=0,"missing level bit");
            return chunks[small[u]][i];
        }
        d-=dep[u]-dep[z];
        if (!d) return z;
        int j=table->lg[d];
        int v=jump[z][j];
        int pos=at[v]-(d-(1<<j));
        require(pos>=0,"ladder too short");
        return lines[ladder[v]].nodes[pos];
    }
};

// Fixed-width slots. Reading a selector never scans its row.
class Packed {
    std::size_t bits=0;
    std::uint64_t mask=0;
    vector<std::uint64_t> data;
public:
    void init(std::size_t slots,int maximum) {
        bits=1;
        while ((std::uint64_t(1)<<bits)<=std::uint64_t(maximum)) ++bits;
        require(bits<=32,"fields too wide");
        mask=(std::uint64_t(1)<<bits)-1;
        data.assign((slots*bits+63)/64+1,0);
    }
    void put(std::size_t k,int v) {
        auto z=std::uint64_t(v);
        require(z<=mask,"selector overflow");
        std::size_t offset=k*bits, i=offset/64, shift=offset%64;
        data[i]|=z<<shift;
        if (shift+bits>64) data[i+1]|=z>>(64-shift);
    }
    int get(std::size_t k) const {
        std::size_t offset=k*bits, i=offset/64, shift=offset%64;
        std::uint64_t z=data[i]>>shift;
        if (shift+bits>64) z|=data[i+1]<<(64-shift);
        return int(z&mask);
    }
};

template<int Fields>
struct Record {
    std::array<int,Fields> field;
    Record() { field.fill(-1); }
    bool operator==(const Record& b) const { return field==b.field; }
};

// A callback merges summaries of two adjacent upward intervals.
// Every nonempty field must occur on an edge of that very interval.
// Selectors are inherited from one child during doubling.
template<int Fields>
class Vertical {
public:
    using Rec=Record<Fields>;
private:
    Directory table;
    Levels levels;
    vector<Rec> edge;
    vector<vector<Rec>> macro;
    int residue=0, cols=0;
    Packed shortRows;
    std::size_t start(int x, int j) const {
        return (std::size_t(x)*cols+j)*Fields;
    }
    Rec micro(int x,int j) const {
        Rec r;
        std::size_t off=start(x,j);
        for (int i=0;i<Fields;++i) {
            int k=shortRows.get(off+i)-1;
            if (k>=0) r.field[i]=edge[levels.up(x,k/Fields)].field[k%Fields];
        }
        return r;
    }
    template<class Emit>
    void fringe(int x, int length, Emit& emit) const {
        if (!length) return;
        int j=table->lg[length], len=1<<j;
        emit(micro(x,j));
        if (len<length) emit(micro(levels.up(x,length-len),j));
    }
public:
    Vertical() = default;
    template<class Build,class FieldMatch>
    Vertical(const vector<int>& par, vector<Rec> edges, Directory dir, Build join,FieldMatch matches)
        : table(dir),levels(par,dir),edge(std::move(edges)) {
        int n=int(par.size()), b=table->b;
        require(int(edge.size())==n,"edge records missing");
        cols=table->lg[b]+1;
        shortRows.init(std::size_t(n)*cols*Fields,b*Fields);
        // Do not allocate b counters per skeleton when the forest is tiny.
        if (n<b) residue=n;
        else {
            vector<int> freq(b);
            for (int u=0;u<n;++u) ++freq[levels.depth(u)%b];
            residue=int(std::min_element(freq.begin(),freq.end())-freq.begin());
        }
        macro.resize(n);
        for (int j=0;j<cols && (1<<j)<=n;++j) for (int x=0;x<n;++x) {
            if (levels.depth(x)<(1<<j)) continue;
            std::size_t pos=start(x,j);
            if (j==0) {
                for (int f=0;f<Fields;++f)
                    if (edge[x].field[f]>=0) shortRows.put(pos+f,f+1);
                continue;
            }
            int len=1<<(j-1), y=levels.up(x,len);
            Rec left=micro(x,j-1), right=micro(y,j-1);
            Rec merged=join(left,right);
            for (int i=0;i<Fields;++i) {
                int target=merged.field[i];
                if (target<0) continue;
                int selector=0;
                for (int f=0;f<Fields;++f) {
                    if (left.field[f]==target && matches(merged,i,left,f)) {
                        selector=shortRows.get(start(x,j-1)+f);
                        break;
                    }
                    if (right.field[f]==target && matches(merged,i,right,f)) {
                        selector=shortRows.get(start(y,j-1)+f)+len*Fields;
                        break;
                    }
                }
                require(selector>0,"cannot select merged field");
                int off=(selector-1)/Fields, field=(selector-1)%Fields;
                require(matches(merged,i,edge[levels.up(x,off)],field),"wrong provenance");
                shortRows.put(pos+i,selector);
            }
            require(micro(x,j)==merged,"short record round trip");
        }
        vector<int> marked;
        for (int x=0;x<n;++x)
            if (levels.depth(x)>=b && levels.depth(x)%b==residue) {
                marked.push_back(x);
                macro[x].push_back(micro(x,cols-1));
            }
        for (int j=1;(1<<j)<=n/b;++j) for (int x:marked) {
            int half=b*(1<<(j-1));
            if (levels.depth(x)<2*half) continue;
            int y=levels.up(x,half);
            macro[x].push_back(join(macro[x][j-1],macro[y][j-1]));
        }
    }
    int up(int x,int d) const { return levels.up(x,d); }
    template<class Emit>
    void pieces(int x,int top,Emit emit) const {
        int b=table->b, dx=levels.depth(x), dt=levels.depth(top), len=dx-dt;
        require(len>=0 && levels.up(x,len)==top,"not a vertical path");
        if (len<=b) { fringe(x,len,emit); return; }
        int first=(dx-residue+b)%b, tail=((residue-dt)%b+b)%b;
        int steps=(len-first-tail)/b;
        require(steps>=0 && first+steps*b+tail==len,"invalid marked interval");
        fringe(x,first,emit);
        if (steps) {
            int j=table->lg[steps];
            emit(macro[levels.up(x,first)][j]);
            if ((1<<j)<steps) emit(macro[levels.up(x,len-tail-b*(1<<j))][j]);
        }
        fringe(levels.up(x,len-tail),tail,emit);
    }
};
} // namespace selected
#endif
