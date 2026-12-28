#pragma once
#include "block_pairs.hpp"
#include <cstdint>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace blocks {
// Set once before any chart is decoded or workers are launched.
inline bool joint_relators = false;
inline bool deep_relators = false;
using Word = std::string;  // x,X,y,Y = 0,1,2,3
struct Edge { int from, to, u, v; };
struct Slot { int vertex; Word path; };
struct Component {
    std::vector<Slot> x, y;
    std::vector<unsigned char> is_both;
    int both = 0;
    Word prior; // E015 loop ownership when shortest paths have a tie
    bool owned(const Edge& loop, bool shape) const {
        return prior.empty() ? shape : prior[loop.u*y.size()+loop.v] != 0;
    }
};
struct Summary {
    // Row span: (0,0) zero, (-1,0) plane, otherwise a primitive line
    // whose first nonzero coordinate is positive.
    int x=0, y=0;
    bool domain=false;
    bool modular=false; // nontrivial H has a character; NOT a domain proof
    bool prior=false; // only inspected on a single-loop histogram
    uint64_t word=0; // one unpaired short relator for the v4/v6 inference
    bool operator<(const Summary& b) const {
        return std::tie(x,y,domain,modular,word,prior)<std::tie(b.x,b.y,b.domain,b.modular,b.word,b.prior);
    }
    bool operator==(const Summary& b) const {
        return x==b.x && y==b.y && domain==b.domain && modular==b.modular &&
               word==b.word && prior==b.prior;
    }
};
inline Summary merge(Summary a, Summary b, bool pair=true) {
    bool known=a.domain || b.domain;
    uint64_t word=0;
    if (!known) {
        if (pair && a.word && b.word) known=pairs::proves(a.word,b.word,deep_relators);
        else word=a.word ? a.word : b.word;
    }
    const bool modular=!known && (a.modular || b.modular);
    if (a.x<0 || b.x<0 || a.x*b.y!=a.y*b.x) return {-1,0,known,modular,false,word};
    if (!a.x && !a.y) a=b;
    return {a.x,a.y,known,modular,false,word};
}
using Parts = std::vector<const Component*>;
using Histogram = std::vector<std::pair<Summary, uint64_t>>;
using SplitHistogram = std::vector<std::pair<uint8_t, Histogram>>;
struct Block {
    unsigned mask;
    int edges;
    const Histogram* counts;
    const SplitHistogram* split = nullptr;
};
using Slots = std::vector<std::pair<int,int>>;
} // namespace blocks
