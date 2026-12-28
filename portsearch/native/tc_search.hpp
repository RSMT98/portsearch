#pragma once

#include <algorithm>
#include <array>
#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace tc {
namespace discovery {

using Word = std::string;
using Words = std::vector<Word>;

// The search is untrusted. Emit only productive scans, explicit definitions,
// and witnessed cycles. No queue order or representative convention is part
// of the proof: all row references are immutable birth numbers.
class Search {
    struct Row {
        std::array<int, 32> edge;
        int parent;
        explicit Row(int id) : parent(id) { edge.fill(-1); }
    };
    struct Edge { int row, letter; };
    struct Rotation { int pos, len, index; };
    struct Cycle { int start, exponent; };

    const Words& goals;
    std::vector<Row> table;
    std::vector<Edge> events;
    std::vector<std::pair<int, int>> conflicts;
    std::vector<int> columns, visited;
    std::array<std::vector<Rotation>, 32> watch;
    std::vector<Rotation> units;
    Words probes;
    Word tape, proof;
    int letters = 0, cursor = 0, live = 1;
    Edge preferred{-1, 0};
    std::int64_t fuel = 67108864;

    void emit(int value) {
        while (value >= 128) {
            proof.push_back(static_cast<char>(128 | (value & 127)));
            value >>= 7;
        }
        proof.push_back(static_cast<char>(value));
    }

    int find(int p) {
        while (table[p].parent != p) {
            table[p].parent = table[table[p].parent].parent;
            p = table[p].parent;
        }
        return p;
    }
    int go(int p, int c) {
        int q = table[p].edge[c];
        return q < 0 ? -1 : find(q);
    }
    void connect(int p, int c, int q) {
        table[p].edge[c] = q;
        table[q].edge[c ^ 1] = p;
        events.push_back({p, c});
    }
    void fold(int a, int b) {
        conflicts.emplace_back(a, b);
        while (!conflicts.empty()) {
            int p = find(conflicts.back().first), q = find(conflicts.back().second);
            conflicts.pop_back();
            if (p == q) continue;
            if (p > q) std::swap(p, q);
            table[q].parent = p;
            --live;
            for (int c : columns) {
                int dest = table[q].edge[c];
                if (dest < 0) continue;
                int& slot = table[p].edge[c];
                if (slot < 0) {
                    slot = dest;
                    events.push_back({p, c});
                } else if (slot != dest) conflicts.emplace_back(slot, dest);
            }
        }
    }

    // The doubled tape makes both ends of a cyclic rotation contiguous.
    // One new edge can unlock a scan at any occurrence, in either direction.
    void scan(int start, Rotation r) {
        fuel -= r.len;
        int left = start, right = start, lo = r.pos, hi = lo + r.len;
        while (lo < hi) {
            int q = go(left, tape[lo]);
            if (q < 0) break;
            left = q;
            ++lo;
        }
        while (hi > lo + 1) {
            int q = go(right, tape[hi - 1] ^ 1);
            if (q < 0) {
                if (hi == lo + 2) preferred = {left, tape[lo]};
                return;
            }
            right = q;
            --hi;
        }
        if (lo == hi && left == right) return;
        emit(34 + r.index);
        emit(start);
        if (lo == hi) fold(left, right);
        else {
            int c = tape[lo], prev = go(right, c ^ 1);
            if (prev < 0) connect(left, c, right);
            else fold(left, prev);
        }
    }

    void index(const Word& r, bool learned) {
        int pos = static_cast<int>(tape.size()), n = static_cast<int>(r.size());
        tape += r;
        tape += r;
        for (int i = 0; i < n; ++i) {
            Rotation rule{pos + i, n, letters++};
            if (n == 1) units.push_back(rule);
            else watch[static_cast<unsigned char>(r[i])].push_back(rule);
            if (learned || n == 1) {
                for (int j = 0; j < static_cast<int>(table.size()) && fuel > 0; ++j)
                    if (table[j].parent == j) scan(j, rule);
            }
        }
    }

    void propagate() {
        for (std::size_t i = 0; i < events.size() && fuel > 0; ++i) {
            auto [p, c] = events[i];
            for (auto r : watch[c]) scan(find(p), r);
            int q = go(find(p), c);
            for (auto r : watch[c ^ 1]) scan(find(q), r);
        }
        events.clear();
    }

    // Complete a short relator at the identity to seed the table. Thereafter
    // interleave preferred two-gap definitions with breadth-first Felsch.
    Edge choose(const Word& seed, int count) {
        int p = 0;
        for (int c : seed) {
            int q = go(p, c);
            if (q < 0) return {p, c};
            p = q;
        }
        if (preferred.row >= 0 && count % 3 != 0) {
            auto [row, c] = preferred;
            preferred.row = -1;
            row = find(row);
            if (go(row, c) < 0) return {row, c};
        }
        while (cursor < count) {
            if (table[cursor].parent == cursor) {
                for (int c : columns) if (table[cursor].edge[c] < 0) return {cursor, c};
            }
            ++cursor;
        }
        return {-1, 0};
    }

    // Right multiplication by a word is a partial injection on live rows.
    // Timestamp each walk to find cycles in linear time, including those
    // in components of this partial map not containing the identity.
    Cycle cycle(const Word& word) {
        visited.assign(table.size(), 0);
        int tick = 0;
        for (int p = 0; p < static_cast<int>(table.size()) && fuel > 0; ++p) {
            if (table[p].parent != p || visited[p]) continue;
            int q = p, before = tick;
            while (q >= 0 && !visited[q] && fuel > 0) {
                visited[q] = ++tick;
                fuel -= static_cast<int>(word.size()) + 1;
                for (int c : word) {
                    q = go(q, c);
                    if (q < 0) break;
                }
            }
            if (q >= 0 && visited[q] > before) return {q, tick - visited[q] + 1};
        }
        return {-1, 0};
    }

    bool finish() {
        for (int i = 0; i < static_cast<int>(goals.size()) && fuel > 0; ++i) {
            auto [p, k] = cycle(goals[i]);
            if (p < 0 || fuel < 0) continue;
            emit(0);
            emit(i);
            emit(p);
            emit(k);
            return true;
        }
        return false;
    }

    // Learn short roots globally rather than identifying just the rows of
    // their cycles. A one-turn loop also transports to every other row.
    bool learn() {
        for (auto& root : probes) {
            if (root.empty() || fuel <= 0) continue;
            auto [p, k] = cycle(root);
            if (p < 0) continue;
            emit(1);
            emit(static_cast<int>(root.size()));
            proof += root;
            emit(p);
            emit(k);
            index(root, true);
            root.clear();
            return true;
        }
        return false;
    }

public:
    explicit Search(const Words& targets) : goals(targets) {}

    Word run(const Words& rels, int budget, int total) {
        const int cap = std::min(budget + 1, 1024);
        table.reserve(cap);
        table.emplace_back(0);
        events.reserve(cap);
        proof.reserve(4 * cap);
        tape.reserve(2 * total);
        std::array<int, 16> weight{};
        const Word* seed = nullptr;
        for (const auto& r : rels) {
            if (r.empty()) continue;
            if (!seed || r.size() < seed->size()) seed = &r;
            for (int c : r) weight[c / 2] += 1 + 256 / static_cast<int>(r.size());
        }
        for (int g = 0; g < 16; ++g) if (weight[g]) columns.push_back(2 * g);
        std::sort(columns.begin(), columns.end(), [&](int a, int b) {
            return weight[a / 2] > weight[b / 2] || (weight[a / 2] == weight[b / 2] && a < b);
        });
        const int rank = static_cast<int>(columns.size());
        for (int c : columns) probes.emplace_back(1, static_cast<char>(c));
        for (int a : columns) for (int b : columns) if (a != b) {
            for (int c : {b, b ^ 1}) {
                if (a < b && probes.size() < 32) probes.push_back(Word{char(a), char(c)});
                if (rank <= 3 && probes.size() < 32) probes.push_back(Word{char(a), char(a), char(c)});
            }
        }
        for (int i = 0; i < rank; ++i) columns.push_back(columns[i] ^ 1);
        for (const auto& r : rels) index(r, false);
        int checkpoint = 1, previous = 1;
        for (int count = 1; fuel > 0; ++count) {
            propagate();
            if (fuel <= 0) break;
            Edge next = count > budget || !seed ? Edge{-1, 0} : choose(*seed, count);
            if (count >= checkpoint || live * 2 < previous || next.row < 0) {
                do {
                    if (finish()) return std::move(proof);
                    if (!learn()) break;
                    propagate();
                } while (fuel > 0);
                if (fuel <= 0 || next.row < 0) break;
                checkpoint = 2 * count;
                previous = live;
                next.row = find(next.row);
                if (go(next.row, next.letter) >= 0) next = choose(*seed, count);
                if (next.row < 0) break;
            }
            emit(2 + next.letter);
            emit(next.row);
            table.emplace_back(count);
            ++live;
            connect(next.row, next.letter, count);
            for (auto r : units) scan(find(count), r);
        }
        return {};
    }
};

} // namespace discovery

// budget counts fresh definitions beyond row zero, including rows later folded.
// A nonpositive budget disables the oracle. Resource limits mean UNKNOWN.
inline std::string propose(const std::vector<std::string>& rels,
                           const std::vector<std::string>& goals, int budget) {
    if (budget <= 0 || goals.empty() || goals.size() > 256 || rels.size() > 255) return {};
    int total = 0;
    for (const auto* list : {&rels, &goals}) {
        for (const auto& w : *list) {
            if (w.size() > 4096) return {};
            for (unsigned char c : w) if (c >= 32) return {};
            if (list == &rels) total += static_cast<int>(w.size());
        }
    }
    if (total > 8192) return {};
    return discovery::Search(goals).run(rels, std::min(budget, 65535), total);
}

} // namespace tc
