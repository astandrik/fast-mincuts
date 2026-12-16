// Variable-size vertex sets for the flow-based builder.
#ifndef CUT_VERTEX_SETS_HPP
#define CUT_VERTEX_SETS_HPP
#include "cut_queries.hpp"
#include <algorithm>
#include <cstdint>
#include <map>
#include <set>
#include <numeric>

namespace cuts {
class Bits {
    using Word=std::uint64_t;
    vector<Word> data;
    void trim() { while (!data.empty() && !data.back()) data.pop_back(); }
public:
    Bits() = default;
    Bits(int zero) { require(!zero,"non-empty integer initializer"); }
    explicit operator bool() const { return !data.empty(); }
    void add(int v) {
        require(v>=0,"negative index");
        if (data.size()<=std::size_t(v/64)) data.resize(v/64+1,0);
        data[v/64]|=Word(1)<<(v%64);
    }
    static Bits singleton(int x) { Bits a; a.add(x); return a; }
    friend bool operator<(const Bits& a,const Bits& b) { return a.data<b.data; }
    friend bool operator==(const Bits& a,const Bits& b) { return a.data==b.data; }
    friend bool operator!=(const Bits& a,const Bits& b) { return !(a==b); }
    Bits& operator|=(const Bits& b) {
        data.resize(std::max(data.size(),b.data.size()),0);
        for (std::size_t i=0;i<b.data.size();++i) data[i]|=b.data[i];
        return *this;
    }
    friend Bits operator|(Bits a,const Bits& b) { a|=b; return a; }
    friend Bits operator^(Bits a,const Bits& b) {
        a.data.resize(std::max(a.data.size(),b.data.size()),0);
        for (std::size_t i=0;i<b.data.size();++i) a.data[i]^=b.data[i];
        a.trim(); return a;
    }
    friend Bits operator&(Bits a,const Bits& b) {
        a.data.resize(std::min(a.data.size(),b.data.size()));
        for (std::size_t i=0;i<a.data.size();++i) a.data[i]&=b.data[i];
        a.trim(); return a;
    }
    friend Bits without(Bits a,const Bits& b) {
        for (std::size_t i=0;i<std::min(a.data.size(),b.data.size());++i)
            a.data[i]&=~b.data[i];
        a.trim(); return a;
    }
    friend bool sub(const Bits& a,const Bits& b) {
        if (b.data.size()<a.data.size()) return false;
        for (std::size_t i=0;i<a.data.size();++i)
            if (a.data[i]&~b.data[i]) return false;
        return true;
    }
    friend bool has(const Bits& a,int v) {
        return v>=0 && std::size_t(v/64)<a.data.size() && (a.data[v/64]>>(v%64)&1);
    }
    friend int low(const Bits& a) {
        for (std::size_t i=0;i<a.data.size();++i)
            if (a.data[i]) return 64*int(i)+__builtin_ctzll(a.data[i]);
        throw std::logic_error("empty set");
    }
    friend int pop(const Bits& a) {
        int r=0;
        for (Word w:a.data) r+=__builtin_popcountll(w);
        return r;
    }
    friend vector<int> members(const Bits& a) {
        vector<int> result;
        for (std::size_t i=0;i<a.data.size();++i)
            for (Word w=a.data[i]; w; w&=w-1)
                result.push_back(64*int(i)+__builtin_ctzll(w));
        return result;
    }
    friend bool crosses(const Bits& a,const Bits& b) {
        return (a&b) && !sub(a,b) && !sub(b,a);
    }
};
using Mask=unsigned;
inline Mask bit(int v) { return Mask(1)<<v; }
inline int low(Mask a) { require(a!=0,"empty set"); return __builtin_ctz(a); }
inline int pop(Mask a) { return __builtin_popcount(a); }
inline bool has(Mask a,int v) { return (a&bit(v))!=0; }
inline bool sub(Mask a,Mask b) { return !(a&~b); }
inline bool crosses(Mask a,Mask b) { return (a&b) && (a&~b) && (b&~a); }
inline Mask without(Mask a,Mask b) { return a&~b; }
inline vector<int> members(Mask m) {
    vector<int> v;
    for (;m;m&=m-1) v.push_back(low(m));
    return v;
}
template<class M> M one(int x) { return M::singleton(x); }
template<> inline Mask one<Mask>(int x) { return bit(x); }

struct Edge { int x, y, weight; };
using Graph=vector<Edge>;
} // namespace cuts
#endif
