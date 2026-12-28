#pragma once
#include "block_types.hpp"
#include <algorithm>
#include <cstdlib>
#include <deque>
#include <functional>
#include <numeric>
#include <string_view>

namespace blocks {
namespace algebra {
using View = std::string_view;

inline void push(Word& w, char c) {
    if (!w.empty() && w.back() == (c ^ 1)) w.pop_back();
    else w.push_back(c);
}

// Read h_from^-1 h_to = p_u x Y p_v^-1, or its inverse.
inline void append(Word& w, const Parts& parts, const Edge& e, bool forward) {
    const Word& x = parts[e.from]->x[e.u].path;
    const Word& y = parts[e.to]->y[e.v].path;
    for (char c : forward ? x : y) push(w, c);
    push(w, forward ? 0 : 2);
    push(w, forward ? 3 : 1);
    const Word& tail = forward ? y : x;
    for (auto i = tail.rbegin(); i != tail.rend(); ++i) push(w, *i ^ 1);
}

inline View cyclic(View w) {
    while (!w.empty() && w.front() == (w.back() ^ 1)) {
        w.remove_prefix(1);
        w.remove_suffix(1);
    }
    return w;
}

inline View root(View w) {
    for (std::size_t p = 1; p <= w.size()/2; ++p)
        if (w.size()%p == 0 && w.substr(p) == w.substr(0, w.size()-p))
            return w.substr(0, p);
    return w;
}

struct Recognizer {
    struct Entry { Word key; Summary value; };
    // Direct-mapped, with an exact key check. A collision can only evict work.
    std::vector<Entry> cache{1 << 16};
    std::deque<Word> changes; // Growing the scratch stack preserves parent views.
    Word word;

    Summary summarize(View w, std::size_t depth = 0) {
        w = cyclic(w);
        if (w.empty()) return {};
        auto& slot = cache[std::hash<View>{}(w) % cache.size()];
        if (View(slot.key) == w) return slot.value;
        const View r = root(w);
        Summary result = inspect(r, depth);
        if (joint_relators && !result.domain) result.word = pairs::encode(r, deep_relators);
        slot.key.assign(w);
        slot.value = result;
        return result;
    }

    Summary inspect(View r, std::size_t depth) {
        int count[2]{}, exponent[2]{}, gap[2]{};
        for (char c : r) {
            int g = c >> 1, sign = (c & 1) ? -1 : 1;
            ++count[g];
            exponent[g] += sign;
            if (count[g ^ 1] == 1) gap[g ^ 1] += sign;
        }
        // Free/cyclic reduction preserves the row; extracting a TF power root
        // only rescales it. Never take the row from a Nielsen-changed basis.
        int x = exponent[0], y = exponent[1];
        if (x < 0 || (!x && y < 0)) { x = -x; y = -y; }
        int d = std::gcd(x, y);
        if (d) { x /= d; y /= d; }
        bool modular = false;
        for (int g = 0; g < 2; ++g) {
            if (count[g] == 1) return {x, y, true};
            if (count[g] != 2) continue;
            int m = gap[g], n = exponent[g ^ 1] - m;
            if (exponent[g] ? std::abs(m-n) <= 2 : std::min(std::abs(m), std::abs(n)) == 1)
                return {x, y, true};
            // t b^m T = b^-n makes H commensurate <b>. Unless b=1,
            // the absolute index ratio gives a nonzero log character.
            if (joint_relators && !exponent[g] && m && n && std::abs(m)!=std::abs(n))
                modular = true;
        }
        // E015 _domain: try every strict descent g -> g h, h the other
        // generator or its inverse. An automorphism cannot turn a non-power
        // into a proper power, so cyclic length suffices for the descent test.
        if (changes.size() == depth) changes.emplace_back();
        Word& image = changes[depth];
        for (char g : {0, 2}) for (char h : {g ^ 2, g ^ 3}) {
            image.clear();
            for (char c : r) {
                if (c == (g ^ 1)) push(image, h ^ 1);
                push(image, c);
                if (c == g) push(image, h);
            }
            View child = cyclic(image);
            if (child.size() < r.size()) {
                const Summary desc = summarize(child, depth + 1);
                if (desc.domain) return {x, y, true};
                modular |= desc.modular;
            }
        }
        return {x, y, false, modular};
    }
};

inline Recognizer& recognizer() {
    static thread_local Recognizer state;
    return state;
}

// One pointer per non-root vertex, directed towards its current tree root.
// The two paths are reused both to reroot a tree and to read a chord cycle.
struct Forest {
    std::vector<const Edge*> parent;
    std::vector<int> from, to;

    void trace(int v, std::vector<int>& path) const {
        path.clear();
        path.push_back(v);
        while (const Edge* e = parent[v]) {
            v = e->from == v ? e->to : e->from;
            path.push_back(v);
        }
    }

    bool cycle(Word& w, const Parts& parts, const Edge& e) {
        w.clear();
        if (e.from == e.to) {
            append(w, parts, e, true);
            return true;
        }
        trace(e.from, from);
        trace(e.to, to);
        if (from.back() != to.back()) {
            for (std::size_t j = to.size()-1; j; --j) parent[to[j]] = parent[to[j-1]];
            parent[e.to] = &e;
            return false;
        }
        // Remove the common tail. Read LCA -> from -> to -> LCA.
        while (!from.empty() && !to.empty() && from.back() == to.back()) {
            from.pop_back();
            to.pop_back();
        }
        for (auto i = from.rbegin(); i != from.rend(); ++i)
            append(w, parts, *parent[*i], parent[*i]->to == *i);
        append(w, parts, e, true);
        for (int v : to) append(w, parts, *parent[v], parent[v]->from == v);
        return true;
    }
};
} // namespace algebra

inline Summary relation(const Word& w) {
    auto& state = algebra::recognizer();
    state.word.clear();
    for (char c : w) algebra::push(state.word, c);
    return state.summarize(state.word);
}

// Greedy spanning tree in the caller's edge order. Only chords contribute;
// the caller merges internal component relators separately, exactly once.
inline Summary relations(const Parts& parts, const std::vector<Edge>& edges) {
    static thread_local algebra::Forest forest;
    forest.parent.assign(parts.size(), nullptr);
    auto& state = algebra::recognizer();
    Summary result;
    for (const auto& e : edges) if (forest.cycle(state.word, parts, e)) {
        result = merge(result, state.summarize(state.word));
        if (result.domain && result.x < 0) break;
    }
    return result;
}
} // namespace blocks
