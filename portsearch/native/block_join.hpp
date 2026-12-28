#pragma once

#include "block_types.hpp"

#include <algorithm>
#include <array>
#include <cstddef>
#include <cstdint>
#include <cstring>
#include <tuple>
#include <vector>

namespace blocks {
namespace join {

using Pair = Slots::value_type;
__extension__ using Wide = unsigned __int128;

// Compact fixed-size node: x, y, q <= 100, load <= 200.
struct Node {
    uint8_t x = 0, y = 0, q = 0, pad = 0;
    int16_t load = 0, pad2 = 0;
    bool operator<(const Node& o) const {
        return std::tie(x, y, q, load) < std::tie(o.x, o.y, o.q, o.load);
    }
    bool operator==(const Node& o) const {
        return x == o.x && y == o.y && q == o.q && load == o.load;
    }
};

struct Forest {
    int16_t edges = 0, size = 0, sources = -1;
    uint16_t valid = 0;
    std::array<Node, 20> nodes{};

    bool same_key(const Forest& o) const {
        return valid && o.valid && edges == o.edges && size == o.size && sources == o.sources &&
               std::memcmp(nodes.data(), o.nodes.data(), std::size_t(size) * sizeof(Node)) == 0;
    }

    std::size_t hash() const {
        std::size_t h = std::size_t(uint16_t(edges)) * 1000003u + std::size_t(uint16_t(sources));
        for (int i = 0; i < size; ++i) {
            const auto& nd = nodes[i];
            h = h * 1000003u + nd.x;
            h = h * 1000003u + nd.y;
            h = h * 1000003u + nd.q;
            h = h * 1000003u + uint16_t(nd.load);
        }
        h ^= h >> 33;
        h *= 0xff51afd7ed558ccdULL;
        h ^= h >> 33;
        return h;
    }
};

struct Counts {
    uint64_t all = 0, forced = 0;
};

struct ScalarCache {
    struct Slot {
        Forest key{};
        Counts val{};
    };
    static constexpr std::size_t mask = (1u << 17) - 1u;
    std::vector<Slot> table{mask + 1u};
};

inline Counts forests(Forest& f, ScalarCache& cache) {
    if (!f.edges) {
        const bool forced = f.sources >= 0 &&
            (f.nodes[0].load > f.sources || f.nodes[1].load > f.sources);
        return {1, forced};
    }
    if (f.edges == 1 && f.sources < 0) {
        uint64_t x = 0, y = 0, within = 0;
        for (int i = 0; i < f.size; ++i) {
            x += f.nodes[i].x;
            y += f.nodes[i].y;
            within += uint64_t(f.nodes[i].x) * f.nodes[i].y;
        }
        return {x * y - within, 0};
    }
    std::sort(f.nodes.begin(), f.nodes.begin() + f.size);
    f.valid = 1;
    auto& slot = cache.table[f.hash() & ScalarCache::mask];
    if (slot.key.same_key(f)) return slot.val;

    Wide total = 0, forced = 0;
    Forest next{int16_t(f.edges - 1), int16_t(f.size - 1), f.sources, 1, {}};
    for (int i = 0; i < f.size; ++i) {
        const auto& ni = f.nodes[i];
        for (int j = 0; j < i; ++j) {
            const auto& nj = f.nodes[j];
            const uint64_t choices = uint64_t(ni.x) * nj.y + uint64_t(ni.y) * nj.x;
            if (!choices) continue;
            int n = 0;
            for (int k = 0; k < f.size; ++k)
                if (k != i && k != j) next.nodes[n++] = f.nodes[k];
            next.nodes[n] = {uint8_t(ni.x + nj.x - 1), uint8_t(ni.y + nj.y - 1), 0, 0,
                             int16_t(f.sources < 0 ? 0 : ni.load + nj.load - 1), 0};
            const Counts tail = forests(next, cache);
            total += Wide(choices) * tail.all;
            forced += Wide(choices) * tail.forced;
        }
    }
    const Counts result{static_cast<uint64_t>(total / unsigned(f.edges)),
                        static_cast<uint64_t>(forced / unsigned(f.edges))};
    slot.key = f;
    slot.val = result;
    return result;
}

struct VectorCache {
    int stride = 0;
    static constexpr std::size_t buckets = 1u << 16; // 65,536 2-way buckets = 131,072 slots
    static constexpr std::size_t mask = buckets - 1u;
    std::vector<Forest> keys;
    std::vector<uint64_t> values; // 2 * stride per slot (all[0..max_g], forced[0..max_g])
    std::vector<uint8_t> clock;

    void ensure(int s) {
        if (stride == s && !keys.empty()) return;
        stride = s;
        const std::size_t slots = buckets * 2u;
        keys.assign(slots, Forest{});
        values.assign(slots * std::size_t(2 * stride), 0);
        clock.assign(buckets, 0);
    }
};

inline void forests_by_g(Forest& f, VectorCache& cache, uint64_t* out_all, uint64_t* out_forced) {
    const int stride = cache.stride;
    std::fill_n(out_all, stride, 0);
    std::fill_n(out_forced, stride, 0);
    if (!f.edges) {
        int g = 0;
        for (int i = 0; i < f.size; ++i) g += f.nodes[i].q;
        if (g < stride) {
            out_all[g] = 1;
            if (f.sources >= 0 && (f.nodes[0].load > f.sources || f.nodes[1].load > f.sources))
                out_forced[g] = 1;
        }
        return;
    }
    if (f.edges == 1 && f.sources < 0) {
        int Q = 0;
        uint64_t X0 = 0, Y0 = 0, diag0 = 0, diag1 = 0, diag2 = 0;
        for (int i = 0; i < f.size; ++i) {
            const uint64_t q = f.nodes[i].q;
            const uint64_t x0 = f.nodes[i].x - q;
            const uint64_t y0 = f.nodes[i].y - q;
            Q += int(q);
            X0 += x0;
            Y0 += y0;
            diag0 += x0 * y0;
            diag1 += q * (x0 + y0);
            diag2 += q * q;
        }
        if (Q < stride) out_all[Q] = X0 * Y0 - diag0;
        if (Q >= 1 && Q - 1 < stride) out_all[Q - 1] = uint64_t(Q) * (X0 + Y0) - diag1;
        if (Q >= 2 && Q - 2 < stride) out_all[Q - 2] = uint64_t(Q) * uint64_t(Q) - diag2;
        return;
    }
    std::sort(f.nodes.begin(), f.nodes.begin() + f.size);
    f.valid = 1;
    const std::size_t bkt = f.hash() & VectorCache::mask;
    for (std::size_t w = 0; w < 2; ++w) {
        const std::size_t slot = bkt * 2u + w;
        if (cache.keys[slot].same_key(f)) {
            const uint64_t* src = cache.values.data() + slot * std::size_t(2 * stride);
            std::copy_n(src, stride, out_all);
            std::copy_n(src + stride, stride, out_forced);
            return;
        }
    }

    // Group equal sorted nodes with multiplicities to collapse identical contractions.
    std::array<Node, 20> uniq{};
    std::array<int, 20> mult{}, first_pos{};
    int U = 0;
    for (int i = 0; i < f.size; ++i) {
        if (U && f.nodes[i] == uniq[U - 1]) ++mult[U - 1];
        else {
            uniq[U] = f.nodes[i];
            mult[U] = 1;
            first_pos[U] = i;
            ++U;
        }
    }

    std::array<Wide, 102> tot_all{}, tot_forced{};
    std::array<uint64_t, 102> child_all{}, child_forced{};
    Forest next{int16_t(f.edges - 1), int16_t(f.size - 1), f.sources, 1, {}};
    for (int u = 0; u < U; ++u) {
        const auto& ni = uniq[u];
        for (int v = 0; v <= u; ++v) {
            if (u == v && mult[u] < 2) continue;
            const auto& nj = uniq[v];
            const uint64_t pairs = (u == v)
                ? uint64_t(mult[u]) * uint64_t(mult[u] - 1) / 2u
                : uint64_t(mult[u]) * uint64_t(mult[v]);
            const uint64_t w0 = uint64_t(ni.x - ni.q) * (nj.y - nj.q) +
                                uint64_t(nj.x - nj.q) * (ni.y - ni.q);
            const uint64_t w1 = uint64_t(ni.q) * (nj.y - nj.q) + uint64_t(ni.x - ni.q) * nj.q +
                                uint64_t(nj.q) * (ni.y - ni.q) + uint64_t(nj.x - nj.q) * ni.q;
            const uint64_t w2 = 2 * uint64_t(ni.q) * nj.q;
            if (!(w0 | w1 | w2)) continue;
            const int skip0 = first_pos[v];
            const int skip1 = (u == v) ? (first_pos[u] + 1) : first_pos[u];
            const uint64_t weights[3] = {w0, w1, w2};
            for (int dq = 0; dq < 3; ++dq) {
                if (!weights[dq]) continue;
                int n = 0;
                for (int k = 0; k < f.size; ++k)
                    if (k != skip0 && k != skip1) next.nodes[n++] = f.nodes[k];
                next.nodes[n] = {uint8_t(ni.x + nj.x - 1), uint8_t(ni.y + nj.y - 1),
                                 uint8_t(ni.q + nj.q - dq), 0,
                                 int16_t(f.sources < 0 ? 0 : ni.load + nj.load - 1), 0};
                forests_by_g(next, cache, child_all.data(), child_forced.data());
                const Wide w = Wide(pairs) * weights[dq];
                for (int g = 0; g < stride; ++g) {
                    if (child_all[g]) tot_all[g] += w * child_all[g];
                    if (child_forced[g]) tot_forced[g] += w * child_forced[g];
                }
            }
        }
    }
    std::size_t way = cache.keys[bkt * 2u].valid
        ? (cache.keys[bkt * 2u + 1u].valid ? (cache.clock[bkt] ^= 1u) : 1u)
        : 0u;
    const std::size_t dst_slot = bkt * 2u + way;
    uint64_t* dst = cache.values.data() + dst_slot * std::size_t(2 * stride);
    for (int g = 0; g < stride; ++g) {
        out_all[g] = dst[g] = static_cast<uint64_t>(tot_all[g] / unsigned(f.edges));
        out_forced[g] = dst[stride + g] = static_cast<uint64_t>(tot_forced[g] / unsigned(f.edges));
    }
    cache.keys[dst_slot] = f;
}

struct Choice {
    Block block;
    Pair remaining;
    int load;
};

struct Counter {
    const Slots& slots;
    const std::vector<int>* both_slots;
    ScalarCache* scache;
    VectorCache* vcache;
    std::vector<Choice> choices;
    const std::vector<int>* loads;
    int sources;
    Summary initial;
    bool uniform_slots;
    std::array<const Choice*, 20> selected{};
    std::array<uint8_t, 20> selected_q{};
    std::array<Wide, 102> acc{};

    struct Mass {
        Wide all = 0, conditional = 0;
    };
    void classify(int pos, int depth, Summary state, Wide mass, bool connected, bool two,
                  Mass& bins) const {
        for (const auto& [summary, weight] : *selected[pos]->block.counts) {
            if (connected && depth==1 && selected[0]->block.edges==1 &&
                (initial.domain || summary.prior)) continue; // already in E015
            const Summary joined = merge(state, summary);
            if (pos + 1 < depth)
                classify(pos + 1, depth, joined, mass * weight, connected, two, bins);
            else if ((joined.domain || joined.modular) && (connected || joined.x < 0))
                bins.all += mass * weight;
            else if (two && joined.domain) bins.conditional += mass * weight;
        }
    }

    Wide eval_split_leaf(unsigned free, int depth, int r, int n, Mass bins) {
        if (uniform_slots) {
            bins.all += bins.conditional;
            bins.conditional = 0;
        }
        if (!bins.all && !bins.conditional) return 0;
        if (!r && !bins.conditional) {
            int g = 0;
            for (int i = 0; i < depth; ++i) g += selected_q[i];
            for (unsigned bits = free; bits; bits &= bits - 1)
                g += (*both_slots)[__builtin_ctz(bits)];
            if (g < vcache->stride) {
                acc[g] += bins.all;
                return bins.all;
            }
            return 0;
        }
        Forest f{int16_t(r), int16_t(n), int16_t(bins.conditional ? sources : -1), 1, {}};
        for (int i = 0; i < depth; ++i) {
            const auto& choice = *selected[i];
            f.nodes[i] = {uint8_t(choice.remaining.first), uint8_t(choice.remaining.second),
                          selected_q[i], 0, int16_t(bins.conditional ? choice.load : 0), 0};
        }
        int k = depth;
        for (unsigned bits = free; bits; bits &= bits - 1) {
            const int i = __builtin_ctz(bits);
            f.nodes[k++] = {uint8_t(slots[i].first), uint8_t(slots[i].second),
                            uint8_t((*both_slots)[i]), 0,
                            int16_t(bins.conditional ? (*loads)[i] : 0), 0};
        }
        std::array<uint64_t, 102> tall{}, tforced{};
        forests_by_g(f, *vcache, tall.data(), tforced.data());
        Wide sum = 0;
        for (int g = 0; g < vcache->stride; ++g) {
            Wide term = bins.all * tall[g] + bins.conditional * tforced[g];
            acc[g] += term;
            sum += term;
        }
        return sum;
    }

    void classify_q_rec(int pos, int depth, Summary state, Wide mass, bool connected, bool two,
                        Mass& bins) const {
        const auto& h = (*selected[pos]->block.split)[selected_q[pos]].second;
        for (const auto& [summary, weight] : h) {
            if (connected && depth == 1 && selected[0]->block.edges == 1 &&
                (initial.domain || summary.prior)) continue;
            const Summary joined = merge(state, summary);
            if (pos + 1 < depth)
                classify_q_rec(pos + 1, depth, joined, mass * weight, connected, two, bins);
            else if ((joined.domain || joined.modular) && (connected || joined.x < 0))
                bins.all += mass * weight;
            else if (two && joined.domain)
                bins.conditional += mass * weight;
        }
    }

    Wide enumerate_q_tuples(int pos, unsigned free, int depth, int r, int n,
                            std::array<uint8_t, 20>& q_vals) {
        if (pos == depth) {
            Mass bins;
            classify_q_rec(0, depth, initial, 1, r == n - 1, loads && r == n - 2, bins);
            std::array<uint8_t, 20> saved = selected_q;
            selected_q = q_vals;
            Wide res = eval_split_leaf(free, depth, r, n, bins);
            selected_q = saved;
            return res;
        }
        Wide total = 0;
        const auto& sp = *selected[pos]->block.split;
        for (std::size_t idx = 0; idx < sp.size(); ++idx) {
            selected_q[pos] = uint8_t(idx);
            q_vals[pos] = sp[idx].first;
            total += enumerate_q_tuples(pos + 1, free, depth, r, n, q_vals);
        }
        return total;
    }

    Wide finish(unsigned free, int depth, int r, int n) {
        if (!vcache) {
            Mass bins;
            if (depth) classify(0, depth, initial, 1, r == n - 1, loads && r == n - 2, bins);
            else if (initial.modular) bins.all = 1;
            else bins.conditional = 1;
            if (uniform_slots) {
                bins.all += bins.conditional;
                bins.conditional = 0;
            }
            if (!bins.conditional && (!bins.all || !r)) return bins.all;
            Forest f{int16_t(r), int16_t(n), int16_t(bins.conditional ? sources : -1), 1, {}};
            for (int i = 0; i < depth; ++i) {
                const auto& choice = *selected[i];
                f.nodes[i] = {uint8_t(choice.remaining.first), uint8_t(choice.remaining.second),
                              0, 0, int16_t(bins.conditional ? choice.load : 0), 0};
            }
            int k = depth;
            for (unsigned bits = free; bits; bits &= bits - 1) {
                const int i = __builtin_ctz(bits);
                f.nodes[k++] = {uint8_t(slots[i].first), uint8_t(slots[i].second),
                                0, 0, int16_t(bins.conditional ? (*loads)[i] : 0), 0};
            }
            const Counts tails = forests(f, *scache);
            return bins.all * tails.all + bins.conditional * tails.forced;
        }
        if (!depth) {
            Mass bins;
            if (initial.modular) bins.all = 1;
            else bins.conditional = 1;
            return eval_split_leaf(free, 0, r, n, bins);
        }
        std::array<uint8_t, 20> q_vals{};
        return enumerate_q_tuples(0, free, depth, r, n, q_vals);
    }

    Wide visit(std::size_t start, unsigned free, int depth, int left) {
        Wide result = 0;
        for (std::size_t i = start; i < choices.size(); ++i) {
            const Block& block = choices[i].block;
            if (block.edges > left) break;
            if ((block.mask & free) != block.mask) continue;
            const unsigned unused = free ^ block.mask;
            const int r = left - block.edges;
            const int n = depth + 1 + __builtin_popcount(unused);
            const bool connected = r == n - 1;
            const bool terminal = r < n &&
                (joint_relators || !(connected && depth == 0 && block.edges == 1));
            const bool extend = unused && i + 1 < choices.size() && choices[i + 1].block.edges <= r;
            if (!terminal && !extend) continue;
            selected[depth] = &choices[i];
            if (terminal) result += finish(unused, depth + 1, r, n);
            if (extend) result += visit(i + 1, unused, depth + 1, r);
        }
        return result;
    }
};

inline int compute_sources(const Slots& slots, const std::vector<int>* loads, int b) {
    if (!loads) return -1;
    int total = 0, slot_count = 0;
    for (std::size_t i = 0; i < slots.size(); ++i) {
        total += (*loads)[i];
        slot_count += slots[i].first + slots[i].second;
    }
    const int type5 = (total - slot_count) / 2;
    return slot_count + type5 - 2 * b;
}

inline void populate_choices(Counter& counter, const Slots& slots,
                             const std::vector<Block>& blocks, int b,
                             const std::vector<int>* loads) {
    counter.choices.reserve(blocks.size());
    for (const auto& block : blocks) {
        const bool empty = block.counts ? block.counts->empty() : (!block.split || block.split->empty());
        if (block.edges > b || empty) continue;
        int x = -block.edges, y = -block.edges, load = -block.edges;
        for (unsigned bits = block.mask; bits; bits &= bits - 1) {
            const int i = __builtin_ctz(bits);
            const auto [u, v] = slots[i];
            x += u;
            y += v;
            if (loads) load += (*loads)[i];
        }
        counter.choices.push_back({block, {x, y}, load});
    }
    std::sort(counter.choices.begin(), counter.choices.end(), [](const auto& a, const auto& b) {
        if (a.block.edges != b.block.edges) return a.block.edges < b.block.edges;
        const int ca = __builtin_ctz(a.block.mask), cb = __builtin_ctz(b.block.mask);
        if (ca != cb) return ca < cb;
        return a.block.mask < b.block.mask;
    });
}

} // namespace join

inline uint64_t count(const Slots& slots, const std::vector<Block>& blocks, int b, Summary initial,
                      const std::vector<int>* loads = nullptr, bool uniform_slots = false) {
    static thread_local join::ScalarCache cache;
    const int sources = join::compute_sources(slots, loads, b);
    join::Counter counter{slots, nullptr, &cache, nullptr, {}, loads, sources, initial, uniform_slots};
    join::populate_choices(counter, slots, blocks, b, loads);
    const unsigned all = (1u << slots.size()) - 1;
    join::Wide result = counter.visit(0, all, 0, b);
    if ((loads && initial.domain && b == int(slots.size()) - 2) ||
        (initial.modular && b < int(slots.size()) &&
         (initial.x < 0 || b == int(slots.size()) - 1)))
        result += counter.finish(all, 0, b, int(slots.size()));
    return static_cast<uint64_t>(result);
}

inline void count_by_g(const Slots& slots, const std::vector<int>& both_slots,
                       const std::vector<Block>& blocks, int b, int max_g, Summary initial,
                       const std::vector<int>* loads, bool uniform_slots,
                       std::vector<uint64_t>& out) {
    static thread_local join::VectorCache cache;
    cache.ensure(max_g + 1);
    const int sources = join::compute_sources(slots, loads, b);
    join::Counter counter{slots, &both_slots, nullptr, &cache, {}, loads, sources, initial, uniform_slots};
    join::populate_choices(counter, slots, blocks, b, loads);
    const unsigned all = (1u << slots.size()) - 1;
    counter.visit(0, all, 0, b);
    if ((loads && initial.domain && b == int(slots.size()) - 2) ||
        (initial.modular && b < int(slots.size()) &&
         (initial.x < 0 || b == int(slots.size()) - 1)))
        counter.finish(all, 0, b, int(slots.size()));
    out.resize(std::size_t(max_g + 1));
    for (int g = 0; g <= max_g; ++g) out[g] = static_cast<uint64_t>(counter.acc[g]);
}

} // namespace blocks
