#pragma once

#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace tc {
namespace replay {

inline void require(bool ok) {
    if (!ok) throw std::runtime_error("invalid Cayley table proof");
}

// A row denotes a group element, not a distinct coset. Each link p -c-> q
// asserts p*c=q in every image being considered. Fold both signs, so two
// outgoing or two incoming links of the same label imply an equality.
class Table {
    struct Row {
        std::array<int, 32> edge;
        int parent = -1;  // negative class size at a representative
        Row() { edge.fill(-1); }
    };
    std::vector<Row> rows{1};
    std::vector<std::pair<int, int>> pending;

    int find(int p) {
        if (rows[p].parent < 0) return p;
        return rows[p].parent = find(rows[p].parent);
    }

    void equate(int p, int q) {
        require(find(p) != find(q));
        pending.emplace_back(p, q);
        while (!pending.empty()) {
            int a = find(pending.back().first), b = find(pending.back().second);
            pending.pop_back();
            if (a == b) continue;
            if (rows[a].parent > rows[b].parent) std::swap(a, b);
            rows[a].parent += rows[b].parent;
            rows[b].parent = a;
            for (int c = 0; c < 32; ++c) {
                int v = rows[b].edge[c];
                if (v < 0) continue;
                int& u = rows[a].edge[c];
                if (u < 0) u = v;
                else pending.emplace_back(u, v);
            }
        }
    }

    int step(int p, int c) {
        int t = rows[p].edge[c];
        return t < 0 ? -1 : find(t);
    }

public:
    int size() const { return static_cast<int>(rows.size()); }

    void introduce(int p, int c) {
        require(p < size() && size() < 65536);
        p = find(p);
        require(step(p, c) < 0);
        int q = size();
        rows.emplace_back();
        rows[p].edge[c] = q;
        rows[q].edge[c ^ 1] = p;
    }

    // Every cyclic shift of a relator must return to the starting row. Read
    // the longest known prefix, then read the suffix in reverse. Only a
    // single missing link or a forced identification may be recorded.
    void deduce(int start, const std::string& r, int offset) {
        require(start < size());
        const int n = static_cast<int>(r.size());
        const auto letter = [&](int i) { return r[(offset + i) % n]; };
        int left = find(start), right = left, i = 0, j = n;
        while (i < j) {
            int next = step(left, letter(i));
            if (next < 0) break;
            ++i;
            left = next;
        }
        while (i < j) {
            int prev = step(right, letter(j - 1) ^ 1);
            if (prev < 0) break;
            --j;
            right = prev;
        }
        if (i == j) equate(left, right);
        else {
            require(i + 1 == j);
            int c = letter(i);
            rows[left].edge[c] = right;
            rows[right].edge[c ^ 1] = left;
        }
    }

    // p*w^k=p implies w^k=1 by cancellation, hence w=1 by torsion-freeness.
    // In particular, neither p=1 nor any unique-root hypothesis is needed.
    void cycle(int start, const std::string& word, int k) {
        require(start < size() && k > 0 && k <= size());
        int p = find(start);
        for (int i = 0; i < k; ++i) {
            for (unsigned char c : word) {
                p = step(p, c);
                require(p >= 0);
            }
        }
        require(p == find(start));
    }
};

} // namespace replay

// Canonical unsigned LEB128 fields, except for literal letters in a TF root.
// 0 goal start exponent: final cycle; 1 length letters start exponent: learn
// a root; 2+c start: fresh edge; 34+index start: relator scan, with rotations
// numbered by letter position in the concatenation of input and learned words.
template<class Next>
void verify(const std::vector<std::string>& rels, const std::vector<std::string>& goals, Next byte) {
    using replay::require;
    auto number = [&]() {
        int value = 0;
        for (int shift = 0; shift <= 14; shift += 7) {
            unsigned char b = byte();
            value |= (b & 127) << shift;
            if (b < 128) {
                require(value <= 65536 && (shift == 0 || b != 0));
                return value;
            }
        }
        throw std::runtime_error("overlong Cayley proof field");
    };
    require(rels.size() <= 255 && goals.size() <= 256);
    for (const auto* list : {&rels, &goals}) {
        for (const auto& w : *list) {
            require(w.size() <= 4096);
            for (unsigned char c : w) require(c < 32);
        }
    }
    replay::Table table;
    std::vector<std::string> learned;
    std::uint64_t work = 0;
    for (int steps = 0; steps < 1200000; ++steps) {
        int tag = number();
        if (tag <= 1) {
            int arg = number();
            if (tag == 0) require(arg < static_cast<int>(goals.size()));
            else {
                require(arg > 0 && arg <= 32 && learned.size() < 32);
                std::string root;
                for (int i = 0; i < arg; ++i) {
                    unsigned char c = byte();
                    require(c < 32);
                    root.push_back(static_cast<char>(c));
                }
                learned.push_back(std::move(root));
            }
            const auto& word = tag == 0 ? goals[arg] : learned.back();
            int start = number();
            int k = number();
            work += word.size() * std::uint64_t(k);
            require(work <= 67108864);
            table.cycle(start, word, k);
            if (tag == 0) return;
        } else if (tag < 34) {
            table.introduce(number(), tag - 2);
        } else {
            int offset = tag - 34;
            const std::string* rel = nullptr;
            for (std::size_t i = 0; i < rels.size() + learned.size(); ++i) {
                const auto& w = i < rels.size() ? rels[i] : learned[i - rels.size()];
                if (offset < static_cast<int>(w.size())) {
                    rel = &w;
                    break;
                }
                offset -= static_cast<int>(w.size());
            }
            require(rel != nullptr);
            work += rel->size();
            require(work <= 67108864);
            table.deduce(number(), *rel, offset);
        }
    }
    throw std::runtime_error("Cayley proof step limit");
}

} // namespace tc
