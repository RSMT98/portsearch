// Independent extension proof replay. No producer state or search code.
// Each tree partitions the *acyclic* completions of its input; all algebra
// assumes an actual TF completion with D nonzero, not an abstract TF quotient
// of just the edges that have been read so far.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <filesystem>
#include <functional>
#include <initializer_list>
#include <limits>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <vector>
#ifdef PORTSEARCH_PROFILE
#include <boost/multiprecision/cpp_int.hpp>
#endif
#include "tc_check.hpp"

namespace {
using Byte = unsigned char;
using Word = std::string;  // 0,1,2,3,... = x,X,y,Y,...; inverse toggles bit 0
using Mask = unsigned;
using Ports = std::vector<Byte>;
constexpr Byte free_slot = 255;
constexpr std::size_t word_limit = 4096;

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

// The header describes an odd host, not just a component in an unknown
// ambient graph. Check the inventory in signed arithmetic before assigning
// any byte IDs. In legacy modes the same layout is instantiated at (3,3,3).
struct Layout {
    std::size_t vertices = 0;
    Ports selected, xy_targets, w_sources, w_targets, z_sources, z_targets, type_four;
    std::array<bool, 256> is_selected{};
    bool flow_bound;
    bool v2;
    bool yxz_bound;
    bool betti_w_bound;

    Layout(int a, int b, int c, bool flow = false, bool version2 = false) {
        require((2 * a + c) % 2 == 1, "profile must have odd selected count");
        int side = a + c - b;
        int middle = 2 * side - b;
        // Integer matching multiplicities imply |U| <= 2*side-1 when
        // x or y is trivial. Only the flow-version proof may use this.
        flow_bound = (flow || version2) && 2 * side - 1 < 14;
        v2 = version2;
        int sel = 2 * a + c;
        yxz_bound = version2 && (sel < 14 || (b + c + middle) < 14 || (sel == 15 && 2 * b > c));
        betti_w_bound = version2 && sel <= 33;
        int counts[] = {side, a, b, a, middle, c, side};
        int offset[8]{};
        for (int i = 0; i < 7; ++i) {
            require(counts[i] >= 0, "unbalanced profile");
            offset[i + 1] = offset[i] + counts[i];
        }
        require(offset[7] <= free_slot, "profile exceeds 255 vertices");
        vertices = offset[7];
        auto ports = [&](std::initializer_list<int> types) {
            Ports ids;
            for (int t : types)
                for (int v = offset[t]; v < offset[t + 1]; ++v) ids.push_back(static_cast<Byte>(v));
            return ids;
        };
        selected = ports({1, 3, 5});
        for (Byte s : selected) is_selected[s] = true;
        xy_targets = ports({0, 1, 2, 2, 3, 6});
        w_sources = ports({0, 5, 6});
        w_targets = ports({2, 5});
        type_four = ports({4});
        z_sources = ports({0, 3, 4});
        z_targets = ports({1, 4, 6});
    }

    // Killing x or y only bounds D by four. This needs the separate
    // four-term support bound (opposite support at least fourteen).
    bool protect_xy() const { return selected.size() < 14 || flow_bound; }
    bool protect_yxz() const { return yxz_bound; }
};

// One pass through a possibly piped binary proof. EOF is only legal *after*
// every tree required by the input, never in place of an OPEN instruction.
struct Reader {
    std::FILE* file;
    Byte buffer[65536];
    std::size_t pos = 0, end = 0;

    explicit Reader(std::FILE* f) : file(f) {}

    bool more() {
        if (pos == end) {
            pos = 0;
            end = std::fread(buffer, 1, sizeof buffer, file);
            require(!std::ferror(file), "input read error");
        }
        return pos < end;
    }

    Byte byte() {
        require(pos < end || more(), "truncated record or proof");
        return buffer[pos++];
    }
};

void report(std::uint64_t n) {
    Byte bytes[8];
    for (auto& b : bytes) {
        b = static_cast<Byte>(n);
        n >>= 8;
    }
    require(std::fwrite(bytes, 1, sizeof bytes, stdout) == sizeof bytes, "count write error");
}

Mask generator(int c) { return 1u << (c / 2); }

void push(Word& out, char c) {
    if (!out.empty() && out.back() == (c ^ 1)) out.pop_back();
    else {
        require(out.size() < word_limit, "word expansion limit");
        out.push_back(c);
    }
}

void append(Word& out, const Word& word) {
    for (char c : word) push(out, c);
}

void append_inverse(Word& out, const Word& word, std::size_t start = 0) {
    for (std::size_t i = word.size(); i > start; --i) push(out, word[i - 1] ^ 1);
}

Word product(Word left, const Word& right) {
    append(left, right);
    return left;
}

void invert(Word& word) {
    std::reverse(word.begin(), word.end());
    for (char& c : word) c ^= 1;
}

// After k matches a lexicographic loss rules out the next k starting
// positions on the losing side as well. Both candidates are actual offsets.
void least_rotation(Word& word) {
    const auto n = word.size();
    std::size_t i = 0, j = 1, k = 0;
    while (i < n && j < n && k < n) {
        char a = word[i + k < n ? i + k : i + k - n];
        char b = word[j + k < n ? j + k : j + k - n];
        if (a == b) {
            ++k;
            continue;
        }
        if (a > b) {
            i += k + 1;
            if (i == j) ++i;
        } else {
            j += k + 1;
            if (j == i) ++j;
        }
        k = 0;
    }
    auto first = std::min(i, j);
    if (first) std::rotate(word.begin(), word.begin() + first, word.end());
}

// Input is freely reduced. Only a power of the ENTIRE cyclic word licenses
// TF root extraction; no equality of two arbitrary roots is inferred.
Word canonical(Word word) {
    std::size_t strip = 0;
    while (2 * strip < word.size() && word[strip] == (word[word.size() - 1 - strip] ^ 1)) ++strip;
    if (strip) {
        word.resize(word.size() - strip);
        word.erase(0, strip);
    }
    const auto n = word.size();
    for (std::size_t p = 1; p <= n / 2; ++p) {
        if (word[p] == word[0] && n % p == 0 && std::memcmp(word.data(), word.data() + p, n - p) == 0) {
            word.resize(p);
            break;
        }
    }
    if (word.size() == 1) word[0] &= ~1;
    else if (!word.empty()) {
        Word other = word;
        invert(other);
        least_rotation(word);
        least_rotation(other);
        if (other < word) return other;
    }
    return word;
}

// Bounded direct-mapped caches. Hashes select slots only; reuse requires
// equality of the complete binary word, including its length and any NULs.
Word normal(Word word) {
    if (word.empty() || word.size() > 64) return canonical(std::move(word));
    static std::array<std::pair<Word, Word>, 16384> cache;
    auto& entry = cache[std::hash<Word>{}(word) % cache.size()];
    if (entry.first != word) {
        entry.first = word;
        entry.second = canonical(std::move(word));
    }
    return entry.second;
}

Word substitute(const Word& word, char g, const Word& replacement) {
    Word out;
    for (char c : word) {
        if (c == g) append(out, replacement);
        else if (c == (g ^ 1)) append_inverse(out, replacement);
        else push(out, c);
    }
    return out;
}

// For A^e B^m A^f B^n with e,f in {1,-1}, the cyclic gap before the
// first A continues after the second. Both signs of each power matter.
bool special(const Word& word, char a) {
    int count = 0, exponent = 0, gap[2]{};
    for (char c : word) {
        int sign = (c & 1) ? -1 : 1;
        if ((c & ~1) == a) {
            if (++count > 2) return false;
            exponent += sign;
        } else gap[count % 2] += sign;
    }
    if (count != 2) return false;
    if (exponent == 0) return std::min(std::abs(gap[0]), std::abs(gap[1])) == 1;
    return std::abs(gap[0] - gap[1]) <= 2;
}

bool unequal_commensuration(const Word& word, char a) {
    int count = 0, exponent = 0, gap[2]{};
    for (char c : word) {
        int sign = (c & 1) ? -1 : 1;
        if ((c & ~1) == a) {
            if (++count > 2) return false;
            exponent += sign;
        } else gap[count % 2] += sign;
    }
    return count == 2 && exponent == 0 && gap[0] != 0 && gap[1] != 0 &&
           std::abs(gap[0]) != std::abs(gap[1]);
}

// Bit 0: E013 solvable/domain shape; Bit 1: unequal-index commensuration.
unsigned shorten_flags(Word word, char low, char high) {
    for (;;) {
        if (word.size() == 1 || special(word, low) || special(word, high)) return 1u;
        bool changed = false;
        for (int move = 0; move < 4; ++move) {
            char a = move < 2 ? low : high;
            char b = (move < 2 ? high : low) ^ (move & 1);
            Word next = normal(substitute(word, a, Word{a, b}));
            if (next.size() < word.size()) {
                word = std::move(next);
                changed = true;
                break;
            }
        }
        if (!changed)
            return (unequal_commensuration(word, low) || unequal_commensuration(word, high)) ? 2u : 0u;
    }
}

// Caller checks the relator uses at most the two support generators. A
// canonical one-generator relator already has length one; otherwise the
// two letters (and hence their order) are determined by the relator alone.
unsigned rank_two_flags(const Word& word) {
    if (word.size() == 1) return 1u;
    static std::array<std::pair<Word, unsigned>, 32768> cache;
    auto& entry = cache[std::hash<Word>{}(word) % cache.size()];
    if (entry.first == word) return entry.second;
    char low = word[0] & ~1, high = low;
    for (char c : word) {
        low = std::min(low, static_cast<char>(c & ~1));
        high = std::max(high, static_cast<char>(c & ~1));
    }
    require(low != high, "unreduced one-generator power");
    unsigned result = shorten_flags(word, low, high);
    if (word.size() <= 64) entry = {word, result};
    return result;
}

struct Relation {
    Word word;
    Mask letters = 0;

    Relation() = default;
    explicit Relation(Word w) : word(std::move(w)) {
        for (char c : word) letters |= generator(c);
    }
};

struct Support {
    int size = -1;
    Mask letters = 0;
};

// Cancel literal terms in F2. For any odd word u, the union of letters in
// all reduced u^-1 v is exactly the union after deleting the longest common
// prefix of the odd words. This also covers the untranslated rank test:
// deleting a prefix cannot introduce any new generator.
template<std::size_t Capacity>
struct Parity {
    const Word* odd[Capacity];
    int n = 0;

    void toggle(const Word& term) {
        for (int i = 0; i < n; ++i) {
            if (*odd[i] == term) {
                odd[i] = odd[--n];
                return;
            }
        }
        odd[n++] = &term;
    }

    Support support() const {
        if (n < 2) return {n, 0};
        const Word& first = *odd[0];
        auto prefix = first.size();
        for (int i = 1; i < n && prefix; ++i) {
            auto end = std::min(prefix, odd[i]->size());
            prefix = 0;
            while (prefix < end && first[prefix] == (*odd[i])[prefix]) ++prefix;
        }
        Mask letters = 0;
        for (int i = 0; i < n; ++i) {
            const Word& word = *odd[i];
            for (auto j = prefix; j < word.size(); ++j) letters |= generator(word[j]);
        }
        return {n, letters};
    }
};

struct Algebra {
    const Layout& layout;
    std::vector<Word> h;
    std::array<Word, 4> g;
    std::vector<Relation> rels;
    Mask live = 0;
    // Only substitutions change selected h or g. Adding edge relators or
    // naming type 4 does not invalidate either parity computation.
    Support u, d;

    explicit Algebra(const Layout& ports) : layout(ports) {}

    bool add(Word word) {
        word = normal(std::move(word));
        if (word.empty()) return false;
        for (const auto& r : rels) if (r.word == word) return false;
        require(rels.size() < 255, "too many relators");
        rels.emplace_back(std::move(word));
        return true;
    }

    void edge(int s, int label, int t) {
        Word word = product(h[s], g[label]);
        append_inverse(word, h[t]);
        add(std::move(word));
    }

    bool start(const Ports& xy) {
        h.resize(layout.vertices);
        for (auto& word : h) word.clear();
        for (int i = 0; i < 4; ++i) g[i].assign(1, char(2 * i));
        rels.clear();
        live = 15;
        u = d = {};
        std::array<Byte, 4> adj[free_slot];
        for (std::size_t i = 0; i < layout.vertices; ++i) adj[i].fill(free_slot);
        for (std::size_t i = 0; i < xy.size(); ++i) {
            Byte s = xy[i], t = layout.xy_targets[i];
            int c = i < layout.selected.size() ? 0 : 2;
            require(layout.is_selected[s], "invalid x/y source");
            require(adj[s][c] == free_slot, "repeated x/y source");
            adj[s][c] = t;
            adj[t][c ^ 1] = s;
        }
        bool seen[free_slot]{};
        int components = 0;
        for (Byte seed : layout.selected) {
            if (seen[seed]) continue;
            // All sources have been validated above. Never alias a prefix
            // or truncate the forest to fit the 24-letter proof alphabet.
            if (components == 9) return false;
            if (components) {
                char prefix = 6 + 2 * components;
                live |= generator(prefix);
                h[seed].push_back(prefix);
            }
            ++components;
            Byte queue[free_slot];
            int end = 0;
            seen[seed] = true;
            queue[end++] = seed;
            for (int pos = 0; pos < end; ++pos) {
                Byte s = queue[pos];
                for (int c : {0, 2, 1, 3}) {
                    Byte t = adj[s][c];
                    if (t == free_slot || seen[t]) continue;
                    seen[t] = true;
                    queue[end++] = t;
                    h[t] = h[s];
                    push(h[t], c);
                }
            }
        }
        for (std::size_t i = 0; i < xy.size(); ++i)
            edge(xy[i], i < layout.selected.size() ? 0 : 1, layout.xy_targets[i]);
        return true;
    }

    const Word& relation(Byte index) const {
        require(index < rels.size(), "invalid relator index");
        return rels[index].word;
    }

    Word operand(Reader& proof) const {
        Word word = relation(proof.byte());
        int orientation = proof.byte();
        std::size_t shift = orientation & 127;
        require(shift < word.size(), "invalid relator rotation");
        if (orientation & 128) invert(word);
        std::rotate(word.begin(), word.begin() + shift, word.end());
        return word;
    }

    void overlap(Reader& proof) {
        Word left = operand(proof);
        Word right = operand(proof);
        std::size_t k = proof.byte();
        require(k && k <= left.size() && k <= right.size() && left.compare(0, k, right, 0, k) == 0,
                "invalid relator overlap");
        left.erase(0, k);
        append_inverse(left, right, k);
        require(add(std::move(left)), "empty or duplicate consequence");
    }

    void check_letter(Byte c) const {
        require(c < 24 && (live & generator(c)), "unknown or eliminated letter");
    }

    // Write directly to this depth's scratch state on the first substitution.
    // Later substitutions transform it in place. Compaction never overwrites
    // any unread relator, and retains the first copy in the original order.
    void transform(const Algebra& from, char a, const Word& image) {
        h.resize(layout.vertices);
        for (std::size_t i = 0; i < h.size(); ++i) h[i] = substitute(from.h[i], a, image);
        for (int i = 0; i < 4; ++i) g[i] = substitute(from.g[i], a, image);
        live = from.live;
        u = d = {};
        if (this != &from) rels.resize(from.rels.size());
        std::size_t kept = 0;
        for (const auto& old : from.rels) {
            Word word = normal(substitute(old.word, a, image));
            if (word.empty()) continue;
            std::size_t i = 0;
            while (i < kept && rels[i].word != word) ++i;
            if (i == kept) rels[kept++] = Relation(std::move(word));
        }
        rels.resize(kept);
    }

    void eliminate(const Algebra& from, Byte index, Byte a) {
        from.check_letter(a);
        require(!(a & 1), "signed elimination generator");
        const Word& r = from.relation(index);
        auto pos = Word::npos;
        for (std::size_t i = 0; i < r.size(); ++i) {
            if ((r[i] & ~1) != a) continue;
            require(pos == Word::npos, "multiple occurrences in elimination");
            pos = i;
        }
        require(pos != Word::npos, "missing elimination generator");
        // p a^e q = 1 gives a = (q p)^(-e).
        Word image = r.substr(pos + 1);
        image.append(r, 0, pos);
        if (r[pos] == a) invert(image);
        transform(from, a, image);
        live &= ~generator(a);
    }

    void nielsen(const Algebra& from, Byte a, Byte b) {
        from.check_letter(a);
        from.check_letter(b);
        require(!(a & 1) && (b & ~1) != a, "invalid Nielsen move");
        transform(from, a, Word{char(a), char(b)});
    }

    Support selected_support() {
        if (u.size < 0) {
            Parity<free_slot> terms;
            for (Byte s : layout.selected) terms.toggle(h[s]);
            u = terms.support();
        }
        return u;
    }

    Support d_support() {
        if (d.size < 0) {
            const auto& [x, y, w, z] = g;
            const Word identity;
            Word xw = product(x, w), yw = product(y, w);
            Word xz = product(x, z), wz = product(w, z);
            Word xwz = product(xw, z), ywz = product(yw, z);
            Parity<10> terms;
            terms.toggle(identity);
            terms.toggle(y);
            terms.toggle(z);
            terms.toggle(w);
            terms.toggle(xw);
            terms.toggle(yw);
            terms.toggle(xz);
            terms.toggle(wz);
            terms.toggle(xwz);
            terms.toggle(ywz);
            d = terms.support();
        }
        return d;
    }

    bool excluded_by_rank(Support support) const {
        // Empty D contradicts the premise directly. U is always odd.
        Mask letters = support.letters;
        Mask rest = letters & (letters - 1);
        if (!rest) return true;
        if (rest & (rest - 1)) return false;
        bool has_modular = false, has_row = false, has_plane = false;
        std::int64_t row_a = 0, row_b = 0;
        const int low_g = 2 * __builtin_ctz(letters);
        for (const auto& r : rels) {
            if (r.letters & ~letters) continue;
            unsigned flags = rank_two_flags(r.word);
            if (flags & 1u) return true;
            if (!layout.v2) continue;
            if (flags & 2u) has_modular = true;
            if (!has_plane) {
                std::int64_t ea = 0, eb = 0;
                for (char c : r.word) {
                    int s = (c & 1) ? -1 : 1;
                    if ((c & ~1) == low_g) ea += s;
                    else eb += s;
                }
                if (ea || eb) {
                    if (!has_row) {
                        row_a = ea;
                        row_b = eb;
                        has_row = true;
                    } else if (row_a * eb != row_b * ea) {
                        has_plane = true;
                    }
                }
            }
            if (has_modular && has_plane) return true;
        }
        return false;
    }

    bool protected_identity() const {
        const auto& [x, y, w, z] = g;
        return (layout.protect_xy() && (x.empty() || y.empty())) ||
               w.empty() || z.empty() || x == y || x == product(y, z) ||
               (layout.protect_yxz() && y == product(x, z));
    }

    void character(Reader& proof) const {
        require(layout.v2, "character opcode requires profile-v2");
        std::array<std::int64_t, 12> vec{};
        int count = proof.byte();
        require(count >= 1 && count <= 12, "invalid character support size");
        int prev = -1;
        for (int i = 0; i < count; ++i) {
            int idx = proof.byte();
            require(idx > prev && idx < 12 && (live & (1u << idx)), "invalid character generator");
            prev = idx;
            std::uint32_t raw = 0;
            for (int b = 0; b < 4; ++b) raw |= std::uint32_t(proof.byte()) << (8 * b);
            auto val = static_cast<std::int32_t>(raw);
            require(val != 0 && val != std::numeric_limits<std::int32_t>::min(),
                    "invalid character weight");
            vec[idx] = val;
        }
        auto eval = [&](const Word& w) -> std::int64_t {
            std::int64_t sum = 0;
            for (char c : w) {
                int idx = static_cast<unsigned char>(c) >> 1;
                require(idx < 12, "word letter out of range");
                sum += (c & 1) ? -vec[idx] : vec[idx];
            }
            return sum;
        };
        for (const auto& r : rels) require(eval(r.word) == 0, "character does not vanish on relator");
        const std::int64_t cx = eval(g[0]), cy = eval(g[1]), cw = eval(g[2]), cz = eval(g[3]);
        require(cx != 0 || cy != 0 || cz != 0 || (layout.betti_w_bound && cw != 0),
                "character does not trigger K obstruction");
    }

    void table(Reader& proof) const {
        std::vector<Word> equations, goals(g.begin() + (layout.protect_xy() ? 0 : 2), g.end());
        for (const auto& r : rels) equations.push_back(r.word);
        auto xy = g[0], xzy = g[0];
        append_inverse(xy, g[1]);
        append_inverse(xzy, g[3]);
        append_inverse(xzy, g[1]);
        goals.push_back(xy);
        goals.push_back(xzy);
        if (layout.protect_yxz()) {
            auto yzx = g[1];
            append_inverse(yzx, g[3]);
            append_inverse(yzx, g[0]);
            goals.push_back(yzx);
        }
        // Killing either of two generators makes all of U a translate
        // of a Laurent polynomial, even when the letters are auxiliary.
        Mask letters = 0;
        for (Byte s : layout.selected) for (char c : h[s]) letters |= generator(c);
        if (__builtin_popcount(letters) == 2)
            for (int i = 0; i < 12; ++i)
                if (letters & (1u << i)) goals.emplace_back(1, char(i*2));
        tc::verify(equations, goals, [&]() { return proof.byte(); });
    }
};

template<class Count>
struct Matching {
    const Ports& sources;
    const Ports& targets;
    const int label;
    Ports incoming;
    std::array<bool, 256> is_source{};
    std::array<Byte, free_slot> next;
    std::size_t used = 0;

    Matching(const Ports& s, const Ports& t, int generator_index)
        : sources(s), targets(t), label(generator_index), incoming(t.size(), free_slot) {
        for (Byte v : sources) is_source[v] = true;
        next.fill(free_slot);
    }

    bool complete() const { return used == targets.size(); }

    Byte end(Byte t) const {
        while (next[t] != free_slot) t = next[t];
        return t;
    }

    void bind(std::size_t i, Byte s) {
        next[s] = targets[i];
        incoming[i] = s;
        ++used;
    }

    void unbind(std::size_t i) {
        next[incoming[i]] = free_slot;
        incoming[i] = free_slot;
        --used;
    }

    // Path contraction: of the m unfilled targets, r can still return to
    // a source. The exact acyclic count is P(n,m)*(1-r/n), including the
    // case r=n of no legal completions. No division at n=0 is needed.
    std::size_t first_factor() const {
        if (complete()) return 1;
        std::size_t n = sources.size() - used;
        for (std::size_t i = 0; i < targets.size(); ++i) {
            if (incoming[i] == free_slot && is_source[end(targets[i])]) --n;
        }
        return n;
    }

    Count count() const {
        Count result = first_factor();
        for (std::size_t j = used + 1; j < targets.size(); ++j) result *= sources.size() - j;
        return result;
    }
};

template<class Count>
struct Replay {
    Reader proof{stdin};
    std::FILE* opens;
    const Layout& layout;
    Ports xy, region;
    Matching<Count> w, z;
    Algebra base;
    // A split always consumes a target. Nodes with only overlap instructions
    // share their parent's storage; the caller rolls back appended relators.
    std::vector<Algebra> scratch;

    Replay(std::FILE* output, const Layout& ports)
        : opens(output), layout(ports), xy(ports.xy_targets.size()),
          region(xy.size() + ports.w_targets.size() + ports.z_targets.size()),
          w(ports.w_sources, ports.w_targets, 2), z(ports.z_sources, ports.z_targets, 3),
          base(ports), scratch(ports.w_targets.size() + ports.z_targets.size() + 1, Algebra(ports)) {}

    void name_type_four(Algebra& state) const {
        std::size_t i = 0;
        for (Byte s : w.sources) {
            if (w.next[s] == free_slot) state.h[layout.type_four[i++]] = product(state.h[s], state.g[2]);
        }
    }

    Count open_region() {
        Count mass = w.count() * z.count();
        if (mass) {
            auto next = std::copy(xy.begin(), xy.end(), region.begin());
            next = std::copy(w.incoming.begin(), w.incoming.end(), next);
            std::copy(z.incoming.begin(), z.incoming.end(), next);
            require(std::fwrite(region.data(), 1, region.size(), opens) == region.size(), "open record write error");
        }
        return mass;
    }

    Count split(Algebra& state, Matching<Count>& matching, int depth) {
        Byte target = proof.byte();
        auto it = std::find(matching.targets.begin(), matching.targets.end(), target);
        require(it != matching.targets.end(), "invalid split target");
        std::size_t slot = it - matching.targets.begin();
        require(matching.incoming[slot] == free_slot, "target already filled");
        // Only the source at the end of this path would close a pure cycle.
        Byte forbidden = matching.end(target);
        Count total = 0;
        const auto before = state.rels.size();
        for (Byte source : matching.sources) {
            if (matching.next[source] != free_slot || source == forbidden) continue;
            matching.bind(slot, source);
            state.edge(source, matching.label, target);
            const bool names_four = matching.label == 2 && w.complete();
            if (names_four) name_type_four(state);
            total += tree(state, depth + 1);
            if (names_four) for (Byte v : layout.type_four) state.h[v].clear();
            state.rels.resize(before);
            matching.unbind(slot);
        }
        return total;
    }

    Count tree(Algebra& inherited, int depth) {
        Algebra* state = &inherited;
        for (;;) {
            Byte op = proof.byte();
            switch (op) {
                case 0: return open_region();
                case 1: return split(*state, w, depth);
                case 2:
                    require(w.complete(), "z split before completing w");
                    return split(*state, z, depth);
                case 3:
                    require(state->excluded_by_rank(state->selected_support()) ||
                            state->excluded_by_rank(state->d_support()), "unsupported regularity claim");
                    return 0;
                case 4:
                    require(state->selected_support().size + state->d_support().size < 16,
                            "insufficient support cancellation");
                    return 0;
                case 5:
                    require(state->protected_identity(), "missing protected identity");
                    return 0;
                case 6:
                    state->table(proof);
                    return 0;
                case 7:
                    require(w.complete() && z.complete(),
                            "character certificate requires complete matching");
                    state->character(proof);
                    return 0;
                case 10:
                    state->overlap(proof);
                    break;
                case 11: case 12: {
                    Byte first = proof.byte();
                    Byte second = proof.byte();
                    if (op == 11) scratch[depth].eliminate(*state, first, second);
                    else scratch[depth].nielsen(*state, first, second);
                    state = &scratch[depth];
                    break;
                }
                default: throw std::runtime_error("unknown extension opcode");
            }
        }
    }

    void fixed(Matching<Count>& matching, std::size_t slot, Byte source, bool supported) {
        require(matching.is_source[source], "invalid fixed source");
        require(matching.next[source] == free_slot && matching.end(matching.targets[slot]) != source,
                "duplicate or cyclic fixed source");
        matching.bind(slot, source);
        if (supported) base.edge(source, matching.label, matching.targets[slot]);
    }

    Count resume(Reader& tasks, bool supported) {
        for (std::size_t i = 0; i < w.incoming.size(); ++i) {
            Byte s = tasks.byte();
            if (s != free_slot) fixed(w, i, s, supported);
        }
        if (supported && w.complete()) name_type_four(base);
        for (std::size_t i = 0; i < z.incoming.size(); ++i) {
            Byte s = tasks.byte();
            if (s != free_slot) {
                require(w.complete(), "fixed z before completing w");
                fixed(z, i, s, supported);
            }
        }
        require(w.first_factor() && z.first_factor(), "empty refinement region");
        Count total;
        if (supported) total = tree(base, 0);
        else {
            require(proof.byte() == 0, "too many x/y components: expected OPEN");
            total = open_region();
        }
        for (std::size_t i = 0; i < z.incoming.size(); ++i) if (z.incoming[i] != free_slot) z.unbind(i);
        for (std::size_t i = 0; i < w.incoming.size(); ++i) if (w.incoming[i] != free_slot) w.unbind(i);
        return total;
    }

    Count task(Reader& tasks, bool refine) {
        for (Byte& s : xy) s = tasks.byte();
        const bool supported = base.start(xy);
        if (refine) return resume(tasks, supported);
        // Only E013's initial B(3) queue has a mode byte and explicit lists.
        require(supported, "too many x/y components");
        Byte mode = tasks.byte();
        if (mode == 0) return tree(base, 0);
        require(mode == 1, "invalid task kind");
        int n = tasks.byte();
        n += 256 * tasks.byte();
        require(n > 0 && n <= 40320, "invalid w list length");
        Count total = 0;
        Ports previous;
        const auto before = base.rels.size();
        for (int j = 0; j < n; ++j) {
            for (std::size_t i = 0; i < w.incoming.size(); ++i) fixed(w, i, tasks.byte(), true);
            require(j == 0 || previous < w.incoming, "unordered or duplicate w list");
            if (j + 1 < n) previous = w.incoming;
            name_type_four(base);
            total += tree(base, 0);
            base.rels.resize(before);
            for (std::size_t i = 0; i < w.incoming.size(); ++i) w.unbind(i);
        }
        return total;
    }
};

template<class Count>
void check(Reader& tasks, const char* path, const Layout& layout, bool refine) {
    std::FILE* output = std::fopen(path, "wb");
    require(output != nullptr, "cannot write open records");
    Replay<Count> replay(output, layout);
    while (tasks.more()) {
        Count n = replay.task(tasks, refine);
        if constexpr (std::is_same_v<Count, std::uint64_t>) report(n);
        else require(std::fprintf(stdout, "%s\n", n.str().c_str()) > 0, "count write error");
    }
    require(!replay.proof.more(), "trailing proof data");
    require(std::fclose(output) == 0, "open record close error");
}
} // namespace

int main(int argc, char** argv) {
    try {
        const bool v2 = argc == 4 && std::strcmp(argv[3], "profile-v2") == 0;
        const bool flow = v2 || (argc == 4 && std::strcmp(argv[3], "profile-flow") == 0);
        const bool profile = flow || (argc == 4 && std::strcmp(argv[3], "profile") == 0);
        require(argc == 3 || profile || (argc == 4 && std::strcmp(argv[3], "resume") == 0),
                "usage: extension_check TASKS OPEN_RECORDS [resume|profile|profile-flow|profile-v2]");
        require(!std::filesystem::exists(argv[2]) || !std::filesystem::equivalent(argv[1], argv[2]),
                "input and output are the same file");
        std::FILE* input = std::fopen(argv[1], "rb");
        require(input != nullptr, "cannot open tasks");
        Reader tasks(input);
        if (profile) {
#ifdef PORTSEARCH_PROFILE
            int a = tasks.byte();
            int b = tasks.byte();
            int c = tasks.byte();
            check<boost::multiprecision::cpp_int>(tasks, argv[2], Layout(a, b, c, flow, v2), true);
#else
            throw std::runtime_error("build with -DPORTSEARCH_PROFILE and Boost.Multiprecision for profiles");
#endif
        } else check<std::uint64_t>(tasks, argv[2], Layout(3, 3, 3), argc == 4);
        require(std::fclose(input) == 0, "task close error");
        require(std::fflush(stdout) == 0 && !std::ferror(stdout), "count flush error");
        return 0;
    } catch (const std::exception& e) {
        std::fprintf(stderr, "extension_check: %s\n", e.what());
        return 1;
    }
}
