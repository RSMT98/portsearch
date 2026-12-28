#pragma once
#include "block_algebra.hpp"
#include <array>
#include <cstdint>

namespace blocks {
// Changing physical slots doesn't change the spanning tree. Compile each
// fundamental cycle once per directed multigraph. Stitch it from paths inside
// the selected components, eliminating the artificial paths to their roots.
class Routes {
    struct Segment {
        uint64_t bits = 0;
        unsigned width = 0;
    };
    struct Turn {
        const int* in;
        const int* out;
        const Segment* table;
        size_t stride;
    };
    struct Arc {
        const Edge* edge;
        bool forward;
        int source() const { return forward ? edge->from : edge->to; }
    };
    struct Cached { uint64_t key=0; Summary summary; };
    const Parts& parts;
    std::vector<std::vector<Segment>> tables;
    std::vector<std::vector<Turn>> turns;
    std::vector<const Edge*> forest;
    std::vector<Arc> cycle;

    static Segment segment(const Component& part, size_t i, size_t j) {
        auto path = [&](size_t k) -> const Word& {
            return k < part.x.size() ? part.x[k].path : part.y[k-part.x.size()].path;
        };
        Word w;
        const auto& from=path(i);
        for (auto k=from.rbegin();k!=from.rend();++k) w.push_back(*k^1);
        for (char c:path(j)) algebra::push(w,c);
        // Missing outgoing x or y ensures this join cannot backtrack.
        if (j<part.x.size()) {w.push_back(0);w.push_back(3);}
        else {w.push_back(2);w.push_back(1);}
        Segment s;
        s.width=unsigned(w.size()*2);
        if (s.width<64) for (char c:w) s.bits=(s.bits<<2)|c;
        return s;
    }

    bool path(int u, int target, int previous) {
        if (u==target) return true;
        for (auto e:forest) {
            if (e->from!=u && e->to!=u) continue;
            int v=e->from+e->to-u;
            if (v==previous) continue;
            cycle.push_back({e,e->from==u});
            if (path(v,target,u)) return true;
            cycle.pop_back();
        }
        return false;
    }

    static Summary lookup(uint64_t code) {
        // The leading one encodes length, including any leading x's. No
        // collision assumption: on a miss decode the exact two-bit word.
        static thread_local std::array<Cached,65536> cache{};
        auto& hit=cache[(code*11400714819323198485ull)>>48];
        if (hit.key!=code) {
            auto& engine=algebra::recognizer();
            auto& word=engine.word;
            int length=(63-__builtin_clzll(code))/2;
            word.resize(length);
            for (int j=0;j<length;++j) word[j]=char((code>>(2*(length-1-j)))&3);
            hit.summary=engine.summarize(word);
            hit.key=code;
        }
        return hit.summary;
    }
public:
    explicit Routes(const Parts& p):parts(p),tables(p.size()) {
        for (size_t t=0;t<p.size();++t) {
            size_t n=p[t]->x.size()+p[t]->y.size();
            tables[t].reserve(n*n);
            for (size_t i=0;i<n;++i) for (size_t j=0;j<n;++j)
                tables[t].push_back(segment(*p[t],i,j));
        }
    }
    void compile(const std::vector<Edge>& edges) {
        forest.clear();turns.resize(edges.size());
        for (size_t k=0;k<edges.size();++k) {
            const auto& e=edges[k];
            auto& route=turns[k];route.clear();
            cycle.clear();
            if (!path(e.to,e.from,-1)) {forest.push_back(&e);continue;}
            cycle.push_back({&e,true});
            Arc last=cycle.back();
            for (auto a:cycle) {
                int i=a.source();
                size_t x=parts[i]->x.size(), stride=x+parts[i]->y.size();
                // A forward arc arrives on a y slot and leaves on x.
                size_t offset=(last.forward ? x*stride : 0)+(a.forward ? 0 : x);
                route.push_back({last.forward ? &last.edge->v : &last.edge->u,
                                 a.forward ? &a.edge->u : &a.edge->v,
                                 tables[i].data()+offset,stride});
                last=a;
            }
        }
    }
    Summary advance(size_t index, Summary state, const std::vector<Edge>& edges) const {
        if (turns[index].empty() || (state.domain && state.x<0)) return state;
        uint64_t code=1;
        for (auto& t:turns[index]) {
            const auto& s=t.table[*t.in*t.stride+*t.out];
            if (s.width>unsigned(__builtin_clzll(code))) {
                // Unbounded-length route: use literal forest paths. Later
                // slots are not assigned yet, so use only the closed prefix.
                std::vector<Edge> prefix(edges.begin(),edges.begin()+index+1);
                return relations(parts,prefix);
            }
            code=(code<<s.width)|s.bits;
        }
        return merge(state,lookup(code));
    }
};
} // namespace blocks
