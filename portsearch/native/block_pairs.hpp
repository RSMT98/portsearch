#pragma once
#include "tc_check.hpp"
#include "tc_search.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <mutex>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace blocks::pairs {
inline bool proves(uint64_t a64, uint64_t b64, bool deep = false);
namespace detail {
__extension__ using U128 = unsigned __int128;

// The sentinel is at bit width. Each two-bit window of the doubled word
// starts a rotation; do the same for the reversed, sign-toggled word.
inline uint32_t canonical(uint32_t code, int width) {
    uint32_t inverse = 0;
    for (uint32_t w = code; w > 1; w >>= 2)
        inverse = (inverse << 2) | ((w & 3) ^ 1);
    const uint32_t sentinel = 1u << width, mask = sentinel - 1;
    code &= mask;
    uint64_t f = (uint64_t(code) << width) | code;
    uint64_t r = (uint64_t(inverse) << width) | inverse;
    uint32_t best = std::min(code, inverse);
    for (int i = 2; i < width; i += 2) {
        f >>= 2;
        r >>= 2;
        best = std::min(best, std::min(uint32_t(f) & mask, uint32_t(r) & mask));
    }
    return sentinel | best;
}

inline uint64_t canonical64(uint64_t code, int width) {
    uint64_t inverse = 0;
    for (uint64_t w = code; w > 1; w >>= 2)
        inverse = (inverse << 2) | ((w & 3ULL) ^ 1ULL);
    const uint64_t sentinel = 1ULL << width, mask = sentinel - 1ULL;
    code &= mask;
    U128 f = (U128(code) << width) | code;
    U128 r = (U128(inverse) << width) | inverse;
    uint64_t best = std::min(code, inverse);
    for (int i = 2; i < width; i += 2) {
        f >>= 2;
        r >>= 2;
        best = std::min(best, std::min(uint64_t(f) & mask, uint64_t(r) & mask));
    }
    return sentinel | best;
}

inline uint64_t key(uint32_t a, uint32_t b) {
    if (b < a) std::swap(a, b);
    return (uint64_t(a) << 32) | b;
}

// Flip both generator signs, flip just y, and exchange the generators.
// These three choices enumerate all eight signed permutations. The same
// substitution must be made in BOTH relators; it preserves <x,y>.
inline uint32_t image(uint32_t code, int width, unsigned symmetry) {
    const uint32_t signs = ((1u << width) - 1) & 0x55555555u;
    if (symmetry & 1) code ^= signs;
    if (symmetry & 2) code ^= (code >> 1) & signs;
    if (symmetry & 4) code ^= signs << 1;
    return canonical(code, width);
}

inline uint64_t image64(uint64_t code, int width, unsigned symmetry) {
    const uint64_t signs = ((1ULL << width) - 1ULL) & 0x5555555555555555ULL;
    if (symmetry & 1) code ^= signs;
    if (symmetry & 2) code ^= (code >> 1) & signs;
    if (symmetry & 4) code ^= signs << 1;
    return canonical64(code, width);
}

inline void decode(uint32_t code, std::string& w) {
    w.resize((31 - __builtin_clz(code)) / 2);
    for (auto i = w.rbegin(); i != w.rend(); ++i, code >>= 2) *i = char(code & 3);
}

inline void decode64(uint64_t code, std::string& w) {
    w.resize((63 - __builtin_clzll(code)) / 2);
    for (auto i = w.rbegin(); i != w.rend(); ++i, code >>= 2) *i = char(code & 3ULL);
}

inline std::atomic<uint64_t> proposals{0}, proofs{0}, central_proofs{0};

inline bool prove(uint64_t pair) {
    static thread_local std::vector<std::string> rels(2);
    decode(uint32_t(pair >> 32), rels[0]);
    decode(uint32_t(pair), rels[1]);
    // Any of x, y, xy, xY, xyXY trivial makes the actual subgroup abelian.
    static const std::vector<std::string> goals{{0}, {2}, {0, 2}, {0, 3}, {0, 2, 1, 3}};
    proposals.fetch_add(1, std::memory_order_relaxed);
    const auto proof = tc::propose(rels, goals, 64);
    if (proof.empty()) return false;
    std::size_t pos = 0;
    tc::verify(rels, goals, [&]() -> unsigned char {
        if (pos == proof.size()) throw std::runtime_error("truncated Cayley proof");
        return static_cast<unsigned char>(proof[pos++]);
    });
    if (pos != proof.size()) throw std::runtime_error("trailing Cayley proof instructions");
    proofs.fetch_add(1, std::memory_order_relaxed);
    return true;
}

// Ordinary Todd-Coxeter coset verifier (NO root extraction) for central
// quotients Q = H/<c>. Proves [Q : <sub_word>] <= max_cosets < infinity.
struct CosetStep { int op, a, b, c; };

inline void coset_verify(const std::vector<std::string>& rels, const std::string& sub,
                         const std::vector<CosetStep>& steps) {
    auto req = [](bool ok) { if (!ok) throw std::runtime_error("invalid central coset proof"); };
    struct Row {
        std::array<int, 4> edge{-1, -1, -1, -1};
        int parent = -1;
    };
    std::vector<Row> rows(1);
    std::vector<std::pair<int, int>> pending;
    auto find = [&](auto& self, int p) -> int {
        return rows[p].parent < 0 ? p : (rows[p].parent = self(self, rows[p].parent));
    };
    auto step = [&](int p, int c) -> int {
        int t = rows[p].edge[c];
        return t < 0 ? -1 : find(find, t);
    };
    auto equate = [&](int p, int q) {
        p = find(find, p); q = find(find, q);
        if (p == q) return;
        pending.emplace_back(p, q);
        while (!pending.empty()) {
            int a = find(find, pending.back().first), b = find(find, pending.back().second);
            pending.pop_back();
            if (a == b) continue;
            if (rows[a].parent > rows[b].parent) std::swap(a, b);
            rows[a].parent += rows[b].parent;
            rows[b].parent = a;
            for (int c = 0; c < 4; ++c) {
                int v = rows[b].edge[c];
                if (v < 0) continue;
                int& u = rows[a].edge[c];
                if (u < 0) u = v;
                else pending.emplace_back(u, v);
            }
        }
    };
    auto deduce = [&](int start, const std::string& r, int offset) {
        req(start >= 0 && start < int(rows.size()) && !r.empty());
        const int n = int(r.size());
        req(offset >= 0 && offset < n);
        auto letter = [&](int i) { return static_cast<unsigned char>(r[(offset + i) % n]); };
        int left = find(find, start), right = left, i = 0, j = n;
        while (i < j) {
            int nxt = step(left, letter(i));
            if (nxt < 0) break;
            ++i; left = nxt;
        }
        while (i < j) {
            int prv = step(right, letter(j - 1) ^ 1);
            if (prv < 0) break;
            --j; right = prv;
        }
        if (i == j) equate(left, right);
        else {
            req(i + 1 == j);
            int c = letter(i);
            int u = rows[left].edge[c], v = rows[right].edge[c ^ 1];
            if (u >= 0) equate(u, right);
            else rows[left].edge[c] = right;
            left = find(find, left); right = find(find, right);
            v = rows[right].edge[c ^ 1];
            if (v >= 0) equate(v, left);
            else rows[right].edge[c ^ 1] = left;
        }
    };
    req(!steps.empty() && steps.size() <= 200000);
    for (std::size_t idx = 0; idx < steps.size(); ++idx) {
        const auto& s = steps[idx];
        if (s.op == 1) {
            req(s.a >= 0 && s.a < int(rows.size()) && rows.size() <= 256 && s.b >= 0 && s.b < 4);
            int p = find(find, s.a);
            req(step(p, s.b) < 0);
            int q = int(rows.size());
            rows.emplace_back();
            rows[p].edge[s.b] = q;
            rows[q].edge[s.b ^ 1] = p;
        } else if (s.op == 2) {
            if (s.a == -1) {
                req(!sub.empty() && s.b == 0 && s.c == 0);
                deduce(0, sub, 0);
            } else {
                req(s.a >= 0 && s.a < int(rels.size()));
                deduce(s.b, rels[s.a], s.c);
            }
        } else if (s.op == 0) {
            req(idx + 1 == steps.size());
            int r0 = find(find, 0);
            std::vector<int> queue{r0};
            std::vector<unsigned char> seen(rows.size(), 0);
            seen[r0] = 1;
            for (std::size_t qi = 0; qi < queue.size(); ++qi) {
                int r = queue[qi];
                req(rows[r].parent < 0);
                for (int c = 0; c < 4; ++c) {
                    int t = step(r, c);
                    req(t >= 0 && step(t, c ^ 1) == r);
                    if (!seen[t]) { seen[t] = 1; queue.push_back(t); }
                }
            }
            req(!queue.empty() && queue.size() <= 256);
            int p = r0;
            for (unsigned char c : sub) p = step(p, c);
            req(p == r0);
            for (int r : queue) {
                for (const auto& rel : rels) {
                    int cur = r;
                    for (unsigned char c : rel) cur = step(cur, c);
                    req(cur == r);
                }
            }
            return;
        } else {
            throw std::runtime_error("unknown central coset opcode");
        }
    }
    throw std::runtime_error("unterminated central coset proof");
}

inline std::vector<CosetStep> coset_propose(const std::vector<std::string>& rels,
                                            const std::string& sub, int budget) {
    struct Row {
        std::array<int, 4> edge{-1, -1, -1, -1};
        int parent;
        explicit Row(int id) : parent(id) {}
    };
    std::vector<Row> rows;
    rows.reserve(budget + 1);
    rows.emplace_back(0);
    std::vector<CosetStep> out;
    std::vector<std::pair<int, int>> conflicts;
    int live = 1;
    auto find = [&](int p) {
        while (rows[p].parent != p) {
            rows[p].parent = rows[rows[p].parent].parent;
            p = rows[p].parent;
        }
        return p;
    };
    auto go = [&](int p, int c) {
        int q = rows[p].edge[c];
        return q < 0 ? -1 : find(q);
    };
    auto fold = [&](int a, int b) {
        conflicts.emplace_back(a, b);
        while (!conflicts.empty()) {
            int p = find(conflicts.back().first), q = find(conflicts.back().second);
            conflicts.pop_back();
            if (p == q) continue;
            if (p > q) std::swap(p, q);
            rows[q].parent = p;
            --live;
            for (int c = 0; c < 4; ++c) {
                int dest = rows[q].edge[c];
                if (dest < 0) continue;
                int& slot = rows[p].edge[c];
                if (slot < 0) slot = dest;
                else if (slot != dest) conflicts.emplace_back(slot, dest);
            }
        }
    };
    auto scan = [&](int rel_id, int start, const std::string& r) -> bool {
        const int n = int(r.size());
        if (!n) return false;
        int s = find(start);
        int left = s, right = s, i = 0, j = n;
        while (i < j) {
            int q = go(left, static_cast<unsigned char>(r[i]));
            if (q < 0) break;
            ++i; left = q;
        }
        while (j > i + 1) {
            int q = go(right, static_cast<unsigned char>(r[j - 1]) ^ 1);
            if (q < 0) return false;
            --j; right = q;
        }
        if (i == j && left == right) return false;
        out.push_back({2, rel_id, rel_id == -1 ? 0 : start, 0});
        if (i == j) fold(left, right);
        else {
            int c = static_cast<unsigned char>(r[i]);
            int prev = go(right, c ^ 1);
            if (prev >= 0) fold(left, prev);
            else {
                left = find(left); right = find(right);
                rows[left].edge[c] = right;
                int rev = rows[right].edge[c ^ 1];
                if (rev >= 0) fold(rev, left);
                else rows[right].edge[c ^ 1] = left;
            }
        }
        return true;
    };
    auto saturate = [&]() {
        bool changed = true;
        while (changed && out.size() < 150000) {
            changed = false;
            if (!sub.empty()) {
                if (scan(-1, 0, sub)) changed = true;
            }
            for (int r_idx = 0; r_idx < int(rels.size()); ++r_idx) {
                const auto& r = rels[r_idx];
                for (int row = 0; row < int(rows.size()); ++row) {
                    if (rows[row].parent != row) continue;
                    if (scan(r_idx, row, r)) changed = true;
                }
            }
        }
    };
    // First trace sub from row 0 if length > 1 so 0 * sub = 0 closes immediately.
    if (sub.size() > 1) {
        int cur = 0;
        for (std::size_t i = 0; i + 1 < sub.size() && int(rows.size()) <= budget; ++i) {
            int c = static_cast<unsigned char>(sub[i]);
            int nxt = go(cur, c);
            if (nxt < 0) {
                nxt = int(rows.size());
                out.push_back({1, cur, c, 0});
                rows.emplace_back(nxt);
                ++live;
                rows[find(cur)].edge[c] = nxt;
                rows[nxt].edge[c ^ 1] = find(cur);
            }
            cur = nxt;
        }
    }
    int cursor = 0;
    for (;;) {
        saturate();
        while (cursor < int(rows.size())) {
            if (rows[cursor].parent == cursor) {
                int miss = -1;
                for (int c = 0; c < 4; ++c) if (rows[cursor].edge[c] < 0) { miss = c; break; }
                if (miss >= 0) {
                    if (int(rows.size()) > budget) return {};
                    int nxt = int(rows.size());
                    out.push_back({1, cursor, miss, 0});
                    rows.emplace_back(nxt);
                    ++live;
                    rows[cursor].edge[miss] = nxt;
                    rows[nxt].edge[miss ^ 1] = cursor;
                    break;
                }
            }
            ++cursor;
        }
        if (cursor >= int(rows.size())) {
            out.push_back({0, 0, 0, 0});
            return out;
        }
    }
}

struct BufWord {
    uint16_t n = 0;
    char d[254]{};
    bool empty() const { return n == 0; }
    std::size_t size() const { return n; }
    char operator[](std::size_t i) const { return d[i]; }
    bool operator==(const BufWord& o) const {
        return n == o.n && std::char_traits<char>::compare(d, o.d, n) == 0;
    }
    std::string str() const { return std::string(d, n); }
};

inline void decode64_buf(uint64_t code, BufWord& w) {
    w.n = uint16_t((63 - __builtin_clzll(code)) / 2);
    for (int i = int(w.n) - 1; i >= 0; --i, code >>= 2) w.d[i] = char(code & 3ULL);
}

inline uint64_t pack64_buf(const BufWord& w) {
    uint64_t c = 1;
    for (uint16_t i = 0; i < w.n; ++i) c = (c << 2) | static_cast<unsigned char>(w.d[i]);
    return canonical64(c, int(2 * w.n));
}

inline void push_red_buf(BufWord& w, char c, uint16_t cap = 240) {
    if (w.n && w.d[w.n - 1] == (c ^ 1)) --w.n;
    else if (w.n < cap) w.d[w.n++] = c;
    else w.n = 250; // overflow sentinel
}

inline void cyc_root_buf(BufWord& w) {
    if (w.n >= 250) return;
    uint16_t s = 0;
    while (2 * s < w.n && w.d[s] == (w.d[w.n - 1 - s] ^ 1)) ++s;
    if (s) {
        w.n = uint16_t(w.n - 2 * s);
        if (w.n) std::char_traits<char>::move(w.d, w.d + s, w.n);
    }
    if (w.n >= 2) {
        std::string_view sv(w.d, w.n);
        for (uint16_t p = 1; p <= w.n / 2; ++p) {
            if (w.n % p == 0 && sv.substr(p) == sv.substr(0, w.n - p)) {
                w.n = p;
                break;
            }
        }
    }
}

inline bool apply_nielsen_buf(const BufWord& w, char g, char h, BufWord& out, uint16_t cap = 240) {
    out.n = 0;
    for (uint16_t i = 0; i < w.n; ++i) {
        const char c = w.d[i];
        if (c == (g ^ 1)) push_red_buf(out, char(h ^ 1), cap);
        push_red_buf(out, c, cap);
        if (c == g) push_red_buf(out, h, cap);
        if (out.n >= 250) return false;
    }
    cyc_root_buf(out);
    return out.n > 0 && out.n < 250;
}

inline bool nonzero_abelianization(const BufWord& w) {
    int ex = 0, ey = 0;
    for (uint16_t i = 0; i < w.n; ++i) {
        const unsigned char c = static_cast<unsigned char>(w.d[i]);
        const int sgn = (c & 1) ? -1 : 1;
        if (c < 2) ex += sgn;
        else ey += sgn;
    }
    return ex != 0 || ey != 0;
}

inline bool central_power_runs_buf(const BufWord& a, int& p_out, int& q_out) {
    if (a.n < 4) return false;
    uint16_t split = 0;
    while (split < a.n && a.d[split] == a.d[0]) ++split;
    if (split == a.n) return false;
    char w[254];
    if (a.d[a.n - 1] == a.d[0]) {
        std::char_traits<char>::copy(w, a.d + split, a.n - split);
        std::char_traits<char>::copy(w + (a.n - split), a.d, split);
    } else {
        std::char_traits<char>::copy(w, a.d, a.n);
    }
    uint16_t i = 0;
    while (i < a.n && w[i] == w[0]) ++i;
    if (i == 0 || i == a.n) return false;
    const char c0 = w[0], c1 = w[i];
    if ((c0 >> 1) == (c1 >> 1)) return false;
    for (uint16_t j = i; j < a.n; ++j) if (w[j] != c1) return false;
    const int len0 = int(i), len1 = int(a.n - i);
    if (len0 < 2 || len1 < 2) return false;
    p_out = (c0 >> 1) == 0 ? len0 : len1;
    q_out = (c0 >> 1) == 0 ? len1 : len0;
    return true;
}

// One atomic contains the full key and result. No separate payload needs
// synchronization: concurrent misses and replacements only cost recomputation.
struct Slot { std::atomic<uint64_t> entry{0}; };
inline constexpr unsigned index_bits = 24;
alignas(64) inline Slot cache[1u << index_bits];

template<class Compute>
inline bool cached(uint64_t pair, Compute compute) {
    const unsigned start = (pair * 0x9e3779b97f4a7c15ULL) >> (64 - index_bits);
    Slot* target = &cache[start];
    for (unsigned i = 0; i < 8; ++i) {
        Slot& slot = cache[(start + i) & ((1u << index_bits) - 1)];
        const uint64_t entry = slot.entry.load(std::memory_order_relaxed);
        if ((entry >> 1) == pair) return (entry & 1) != 0;
        if (!entry) {
            target = &slot;
            break;
        }
    }
    const bool result = compute();
    target->entry.store((pair << 1) | result, std::memory_order_relaxed);
    return result;
}

// Contiguous 4-way set-associative SeqLock cache for 64+64-bit relator pairs:
// lock-free reads with exact 128-bit key verification, shard-locked writes.
struct DeepSlot {
    std::atomic<uint64_t> seq{0}; // bit 0: busy, bit 1: result, bits 2..63: version (>= 1)
    std::atomic<uint64_t> a{0};
    std::atomic<uint64_t> b{0};
};
inline constexpr unsigned deep_bits = 23; // 8,388,608 slots (2,097,152 4-way buckets)
inline constexpr unsigned deep_shards = 1024;
alignas(64) inline DeepSlot deep_cache[1u << deep_bits];
inline std::mutex deep_locks[deep_shards];

inline bool deep_lookup(uint64_t a, uint64_t b, bool& out) {
    const uint64_t h = (a * 0x9e3779b97f4a7c15ULL) ^ (b * 0xbf58476d1ce4e5b9ULL);
    const unsigned bucket = unsigned(h >> (64 - (deep_bits - 2)));
    const unsigned base = bucket << 2;
    for (unsigned i = 0; i < 4; ++i) {
        const auto& slot = deep_cache[base + i];
        const uint64_t s1 = slot.seq.load(std::memory_order_acquire);
        if (!s1) return false;
        if (s1 & 1ULL) continue;
        const uint64_t sa = slot.a.load(std::memory_order_acquire);
        const uint64_t sb = slot.b.load(std::memory_order_acquire);
        const uint64_t s2 = slot.seq.load(std::memory_order_relaxed);
        if (s1 == s2 && sa == a && sb == b) {
            out = (s1 & 2ULL) != 0;
            return true;
        }
    }
    return false;
}

inline void deep_store(uint64_t a, uint64_t b, bool result) {
    const uint64_t h = (a * 0x9e3779b97f4a7c15ULL) ^ (b * 0xbf58476d1ce4e5b9ULL);
    const unsigned bucket = unsigned(h >> (64 - (deep_bits - 2)));
    const unsigned base = bucket << 2;
    std::lock_guard<std::mutex> guard(deep_locks[bucket & (deep_shards - 1)]);
    unsigned target = base;
    uint64_t min_ver = ~uint64_t(0);
    for (unsigned i = 0; i < 4; ++i) {
        auto& slot = deep_cache[base + i];
        const uint64_t s = slot.seq.load(std::memory_order_relaxed);
        if (!s) { target = base + i; break; }
        if (slot.a.load(std::memory_order_relaxed) == a &&
            slot.b.load(std::memory_order_relaxed) == b) return;
        if ((s >> 2) < min_ver) { min_ver = (s >> 2); target = base + i; }
    }
    auto& dst = deep_cache[target];
    const uint64_t next_ver = (dst.seq.load(std::memory_order_relaxed) >> 2) + 1ULL;
    dst.seq.fetch_or(1ULL, std::memory_order_acq_rel);
    // A reader acquiring either new key half must also see the preceding
    // busy bit (or a later sequence) on its final sequence load. Relaxed
    // stores would not establish that happens-before edge on weak hardware.
    dst.a.store(a, std::memory_order_release);
    dst.b.store(b, std::memory_order_release);
    dst.seq.store((next_ver << 2) | (result ? 2ULL : 0ULL), std::memory_order_release);
}

inline std::pair<uint64_t, uint64_t> canonical_pair64(uint64_t a, uint64_t b) {
    if (b < a) std::swap(a, b);
    const int wa = 63 - __builtin_clzll(a), wb = 63 - __builtin_clzll(b);
    std::pair<uint64_t, uint64_t> rep{a, b};
    for (unsigned s = 1; s < 8; ++s) {
        uint64_t ia = image64(a, wa, s), ib = image64(b, wb, s);
        if (ib < ia) std::swap(ia, ib);
        if (std::make_pair(ia, ib) < rep) rep = {ia, ib};
    }
    return rep;
}

inline constexpr uint64_t CENTRAL_FLAG = 1ULL << 62;

inline bool single_word_is_central(const BufWord& start) {
    if (!nonzero_abelianization(start)) return false;
    BufWord primary = start, np;
    for (int step = 0; step < 64; ++step) {
        bool moved = false;
        for (char g : {char(0), char(2)}) {
            for (char h : {char(g ^ 2), char(g ^ 3)}) {
                if (apply_nielsen_buf(primary, g, h, np, 240) && np.n < primary.n) {
                    primary = np;
                    moved = true;
                    break;
                }
            }
            if (moved) break;
        }
        if (!moved) break;
    }
    int p = 0, q = 0;
    return central_power_runs_buf(primary, p, q) && p <= 64 && q <= 64;
}

inline bool prove_reduced(const BufWord& r0, const BufWord& r1, bool c0, bool c1, bool skip_tc = false) {
    proposals.fetch_add(1, std::memory_order_relaxed);
    if (!skip_tc && r0.n + r1.n <= 20) {
        static const std::vector<std::string> goals{{0}, {2}, {0, 2}, {0, 3}, {0, 2, 1, 3}};
        std::vector<std::string> rels{r0.str(), r1.str()};
        const auto proof = tc::propose(rels, goals, 64);
        if (!proof.empty()) {
            std::size_t pos = 0;
            tc::verify(rels, goals, [&]() -> unsigned char {
                if (pos == proof.size()) throw std::runtime_error("truncated Cayley proof");
                return static_cast<unsigned char>(proof[pos++]);
            });
            if (pos != proof.size()) throw std::runtime_error("trailing Cayley proof instructions");
            proofs.fetch_add(1, std::memory_order_relaxed);
            return true;
        }
    }
    if (!c0 && !c1) return false;
    for (int dir = 0; dir < 2; ++dir) {
        if (!(dir ? c1 : c0)) continue;
        BufWord primary = dir ? r1 : r0;
        BufWord secondary = dir ? r0 : r1;
        BufWord np, ns;
        bool ok = true;
        for (int step = 0; step < 64; ++step) {
            bool moved = false;
            for (char g : {char(0), char(2)}) {
                for (char h : {char(g ^ 2), char(g ^ 3)}) {
                    if (apply_nielsen_buf(primary, g, h, np, 240) && np.n < primary.n) {
                        if (!apply_nielsen_buf(secondary, g, h, ns, 240) || ns.n > 192) {
                            ok = false;
                            break;
                        }
                        primary = np;
                        secondary = ns;
                        moved = true;
                        break;
                    }
                }
                if (moved || !ok) break;
            }
            if (!moved || !ok) break;
        }
        if (!ok) continue;
        int p = 0, q = 0;
        if (!central_power_runs_buf(primary, p, q) || p > 64 || q > 64) continue;
        std::vector<std::string> qrels{
            std::string(std::size_t(p), char(0)),
            std::string(std::size_t(q), char(2)),
            secondary.str()
        };
        static const std::array<std::string, 3> subs{
            std::string{}, std::string{0, 2}, std::string{0, 3}
        };
        for (const auto& sub : subs) {
            auto steps = coset_propose(qrels, sub, 128);
            if (!steps.empty()) {
                coset_verify(qrels, sub, steps);
                proofs.fetch_add(1, std::memory_order_relaxed);
                central_proofs.fetch_add(1, std::memory_order_relaxed);
                return true;
            }
        }
    }
    return false;
}

// Symmetry-canonical single-word central-power check: invariant under all 8
// signed generator permutations and all cyclic rotations/inversions.
inline constexpr unsigned cw_bits = 20;
alignas(64) inline std::atomic<uint64_t> central_word_cache[1u << cw_bits];

inline bool is_central64(uint64_t can) {
    if (can < 4 || can >= (1ULL << 61)) return false;
    const int w = 63 - __builtin_clzll(can);
    uint64_t sym = can;
    for (unsigned s = 1; s < 8; ++s) sym = std::min(sym, image64(can, w, s));
    const unsigned idx = unsigned((sym * 0x9e3779b97f4a7c15ULL) >> (64 - cw_bits));
    for (unsigned i = 0; i < 4; ++i) {
        const uint64_t entry = central_word_cache[(idx + i) & ((1u << cw_bits) - 1)].load(std::memory_order_relaxed);
        if ((entry >> 2) == sym && (entry & 2ULL)) return (entry & 1ULL) != 0;
        if (!entry) break;
    }
    BufWord start;
    decode64_buf(sym, start);
    const bool res = single_word_is_central(start);
    unsigned target = idx;
    for (unsigned i = 0; i < 4; ++i) {
        const unsigned pos = (idx + i) & ((1u << cw_bits) - 1);
        const uint64_t entry = central_word_cache[pos].load(std::memory_order_relaxed);
        if ((entry >> 2) == sym && (entry & 2ULL)) return res;
        if (!entry) { target = pos; break; }
    }
    central_word_cache[target].store((sym << 2) | 2ULL | uint64_t(res), std::memory_order_relaxed);
    return res;
}

inline bool eval_reduced_canonical(uint64_t ra, uint64_t rb) {
    if (ra == rb) return false;
    const bool fits_v4 = (ra | rb) < (1ULL << 27) &&
        (63 - __builtin_clzll(ra)) + (63 - __builtin_clzll(rb)) <= 36;
    if (fits_v4 && proves(ra, rb, false)) return true;
    const bool rc0 = is_central64(ra);
    const bool rc1 = is_central64(rb);
    if (fits_v4 && !rc0 && !rc1) return false;
    bool result = false;
    if (deep_lookup(ra, rb, result)) return result;
    BufWord r0, r1;
    decode64_buf(ra, r0);
    decode64_buf(rb, r1);
    if (!rc0 && !rc1 && r0.n + r1.n > 20) {
        result = false;
    } else {
        result = prove_reduced(r0, r1, rc0, rc1, fits_v4);
    }
    deep_store(ra, rb, result);
    return result;
}

inline bool cached_deep(uint64_t a, uint64_t b) {
    const auto rep = canonical_pair64(a, b);
    bool result = false;
    if (deep_lookup(rep.first, rep.second, result)) return result;
    // Simultaneous 2-generator greedy Nielsen reduction on canonical rep.
    BufWord r0, r1, n0, n1;
    decode64_buf(rep.first, r0);
    decode64_buf(rep.second, r1);
    for (int step = 0; step < 64; ++step) {
        bool improved = false;
        const uint16_t cur = uint16_t(r0.n + r1.n);
        for (char g : {char(0), char(2)}) {
            for (char h : {char(g ^ 2), char(g ^ 3)}) {
                if (!apply_nielsen_buf(r0, g, h, n0, 240)) continue;
                if (n0.n > cur) continue;
                if (!apply_nielsen_buf(r1, g, h, n1, 240)) continue;
                if (n0.n + n1.n < cur) {
                    r0 = n0;
                    r1 = n1;
                    improved = true;
                    break;
                }
            }
            if (improved) break;
        }
        if (!improved) break;
    }
    if (r0 == r1) {
        result = false;
    } else if (r0.n <= 30 && r1.n <= 30) {
        const auto red = canonical_pair64(pack64_buf(r0), pack64_buf(r1));
        result = eval_reduced_canonical(red.first, red.second);
    } else {
        const bool rc0 = single_word_is_central(r0);
        const bool rc1 = single_word_is_central(r1);
        result = (!rc0 && !rc1 && r0.n + r1.n > 20) ? false : prove_reduced(r0, r1, rc0, rc1, false);
    }
    deep_store(rep.first, rep.second, result);
    return result;
}
} // namespace detail

inline uint64_t encode(std::string_view w, bool deep = false) {
    if (!deep) {
        if (w.empty() || w.size() > 13) return 0;
        uint32_t code = 1;
        for (unsigned char c : w) {
            if (c > 3) return 0;
            code = (code << 2) | c;
        }
        return detail::canonical(code, int(2 * w.size()));
    }
    if (w.empty() || w.size() > 30) return 0;
    uint64_t code = 1;
    for (unsigned char c : w) {
        if (c > 3) return 0;
        code = (code << 2) | c;
    }
    const uint64_t can = detail::canonical64(code, int(2 * w.size()));
    return detail::is_central64(can) ? (can | detail::CENTRAL_FLAG) : can;
}

inline bool proves(uint64_t a64, uint64_t b64, bool deep) {
    if (!deep) {
        if ((a64 | b64) >= (1ULL << 27)) return false;
        uint32_t a = uint32_t(a64), b = uint32_t(b64);
        if (a == b || a < 4 || b < 4) return false;
        const int wa = 31 - __builtin_clz(a), wb = 31 - __builtin_clz(b);
        if (((wa | wb) & 1) || wa + wb > 36) return false;
        const uint64_t raw = detail::key(a, b);
        return detail::cached(raw, [=] {
            uint64_t rep = raw;
            for (unsigned s = 1; s < 8; ++s)
                rep = std::min(rep, detail::key(detail::image(a, wa, s), detail::image(b, wb, s)));
            if (rep == raw) return detail::prove(rep);
            return detail::cached(rep, [=] { return detail::prove(rep); });
        });
    }
    const bool ca = (a64 & detail::CENTRAL_FLAG) != 0;
    const bool cb = (b64 & detail::CENTRAL_FLAG) != 0;
    a64 &= ~detail::CENTRAL_FLAG;
    b64 &= ~detail::CENTRAL_FLAG;
    if (a64 == b64 || a64 < 4 || b64 < 4 || (a64 | b64) >= (1ULL << 61)) return false;
    const int wa = 63 - __builtin_clzll(a64), wb = 63 - __builtin_clzll(b64);
    if ((wa | wb) & 1) return false;
    if ((a64 | b64) < (1ULL << 27) && wa + wb <= 36 && proves(a64, b64, false)) return true;
    const bool any_c = ca || cb || detail::is_central64(a64) || detail::is_central64(b64);
    if (!any_c && wa + wb > 44) return false; // > 22 raw letters with neither central
    return detail::cached_deep(a64, b64);
}

inline uint64_t attempted() { return detail::proposals.load(std::memory_order_relaxed); }
inline uint64_t admitted() { return detail::proofs.load(std::memory_order_relaxed); }
inline uint64_t central_admitted() { return detail::central_proofs.load(std::memory_order_relaxed); }
} // namespace blocks::pairs
