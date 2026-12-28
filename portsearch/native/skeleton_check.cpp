// Independent uniform B(3) x/y + partial-w certificate replay. No producer code.
// A word in the current two generators uses bytes x,y,X,Y = 0,1,2,3.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

namespace {
using Word = std::string;
using Relations = std::vector<Word>;
constexpr int selected[] = {3, 4, 5, 9, 10, 11, 15, 16, 17};
constexpr int w_sources[] = {0, 1, 2, 15, 16, 17, 18, 19, 20};
constexpr int w_targets[] = {6, 7, 8, 15, 16, 17};
constexpr int z_sources[] = {0, 1, 2, 9, 10, 11, 12, 13, 14};
constexpr int z_targets[] = {3, 4, 5, 18, 19, 20, 12, 13, 14};
constexpr std::size_t max_relator = 1024;

void require(bool ok, const char* reason) {
    if (!ok) throw std::runtime_error(reason);
}

int byte() {
    int b = std::getchar();
    require(b != EOF, "truncated proof or read error");
    return b;
}

void push(Word& w, char c) {
    if (!w.empty() && w.back() == (c ^ 2)) w.pop_back();
    else w.push_back(c);
}

void append_inverse(Word& w, const Word& suffix) {
    for (auto it = suffix.rbegin(); it != suffix.rend(); ++it) push(w, *it ^ 2);
}

Word inverse(const Word& w) {
    Word result(w.rbegin(), w.rend());
    for (char& c : result) c ^= 2;
    return result;
}

// A mismatch after k equal letters discards the losing start and its next
// k successors. All positions are size_t, independently of proof byte widths.
void least_rotation(Word& w) {
    const auto n = w.size();
    std::size_t i = 0, j = 1, k = 0;
    while (i < n && j < n && k < n) {
        char a = w[(i + k) % n], b = w[(j + k) % n];
        if (a == b) {
            ++k;
        } else {
            auto& loser = a > b ? i : j;
            loser += k + 1;
            if (i == j) ++loser;
            k = 0;
        }
    }
    std::rotate(w.begin(), w.begin() + std::min(i, j), w.end());
}

// Input has already been freely reduced by push(). Only an exact power of
// the entire cyclic word licenses the TF root operation.
Word canonical(Word w) {
    std::size_t trim = 0;
    while (2 * trim < w.size() && w[trim] == (w[w.size() - trim - 1] ^ 2)) ++trim;
    if (trim) {
        w.resize(w.size() - trim);
        w.erase(0, trim);
    }
    if (w.empty()) return w;
    for (std::size_t period = 1; period <= w.size() / 2; ++period) {
        if (w.size() % period == 0 && w.compare(period, Word::npos, w, 0, w.size() - period) == 0) {
            w.resize(period);
            break;
        }
    }
    Word rev = inverse(w);
    least_rotation(w);
    least_rotation(rev);
    return rev < w ? std::move(rev) : std::move(w);
}

std::array<int, 2> sums(const Word& w) {
    std::array<int, 2> total{};
    for (char c : w) total[c & 1] += c < 2 ? 1 : -1;
    return total;
}

bool special_shape(const Word& w) {
    for (int a : {0, 1}) {
        int occurrences = 0, exponent = 0, gaps[2]{};
        for (char c : w) {
            int sign = c < 2 ? 1 : -1;
            if ((c & 1) == a) {
                if (++occurrences > 2) break;
                exponent += sign;
            } else {
                // The pieces before the first A and after the second form one gap.
                gaps[occurrences % 2] += sign;
            }
        }
        if (occurrences != 2) continue;
        if (exponent == 0 && std::min(std::abs(gaps[0]), std::abs(gaps[1])) == 1) return true;
        if (exponent != 0 && std::abs(gaps[0] - gaps[1]) <= 2) return true;
    }
    return false;
}

// Apply a -> a b, including the reversed substitution A -> B A.
Word substitute(const Word& w, char a, char b) {
    Word image;
    image.reserve(w.size() * 2);
    for (char c : w) {
        if (c == (a ^ 2)) push(image, b ^ 2);
        push(image, c);
        if (c == a) push(image, b);
    }
    return canonical(std::move(image));
}

bool reduce(Word w, bool primitive_only) {
    for (;;) {
        if (w.size() == 1 || (!primitive_only && special_shape(w))) return true;
        bool shorter = false;
        for (int move = 0; move < 4; ++move) {
            char a = move / 2;
            char b = (a ^ 1) + 2 * (move % 2);
            Word next = substitute(w, a, b);
            if (next.size() < w.size()) {
                w = std::move(next);
                shorter = true;
                break;
            }
        }
        if (!shorter) return false;
    }
}

bool theorem(const Word& w, bool primitive_only = false) {
    // Cache only exact canonical words, with separate terminal predicates.
    static std::unordered_map<Word, bool> caches[2];
    auto& cache = caches[primitive_only];
    auto found = cache.find(w);
    if (found != cache.end()) return found->second;
    bool result = reduce(w, primitive_only);
    if (w.size() <= 64) {
        if (cache.size() >= 262144) cache.clear();
        cache.emplace(w, result);
    }
    return result;
}

Word operand(const Relations& rels) {
    auto index = static_cast<std::size_t>(byte());
    int code = byte();
    require(index < rels.size(), "overlap references a missing relator");
    const Word& base = rels[index];
    auto shift = static_cast<std::size_t>(code & 127);
    require(shift < base.size(), "overlap rotation outside relator");
    Word w = code & 128 ? inverse(base) : base;
    std::rotate(w.begin(), w.begin() + shift, w.end());
    return w;
}

void check_rank_two(Relations& rels, bool primitive = false) {
    int steps = byte();
    require(steps != 255, "invalid overlap count");
    if (!steps) {
        require(!primitive, "missing cyclic reduction proof");
        for (auto it = rels.rbegin(); it != rels.rend(); ++it) {
            if (theorem(*it)) return;
        }
        throw std::runtime_error("no rank-two terminal relator");
    }
    for (int step = 0; step < steps; ++step) {
        Word left = operand(rels);
        Word right = operand(rels);
        auto count = static_cast<std::size_t>(byte());
        require(count && count <= std::min(left.size(), right.size()) &&
                left.compare(0, count, right, 0, count) == 0, "invalid common prefix");
        left.erase(0, count);
        right.erase(0, count);
        append_inverse(left, right);
        Word derived = canonical(std::move(left));
        require(!derived.empty(), "empty overlap conclusion");
        require(derived.size() <= max_relator, "overlap exceeds relator size limit");
        rels.push_back(std::move(derived));
    }
    require(theorem(rels.back(), primitive), "last overlap does not prove a rank-two terminal");
}

struct Replay {
    std::array<Word, 21> h;
    std::array<int, 21> component;
    std::array<int, 21> forward;
    Relations rels;
    int components = 0;
    bool rank_two = false, xy_excluded = false, cyclic = false;

    bool refinement;
    bool z_tail = false;
    bool singleton_rule = false;
    Replay(const unsigned char* sources, bool refinement) : refinement(refinement) {
        component.fill(-1);
        forward.fill(-1);
        std::array<std::array<int, 4>, 21> adj;
        for (auto& ports : adj) ports.fill(-1);
        for (int i = 0; i < 18; ++i) {
            int s = sources[i], label = i / 9;
            int t = i < 9 ? i : (i < 15 ? i - 3 : i + 3);
            require(s <= 17 && (s / 3) % 2 == 1, "invalid selected source");
            require(adj[s][label] == -1, "duplicate x or y source");
            adj[s][label] = t;
            adj[t][label ^ 2] = s;
        }
        // Each edge is consumed on first encounter, in either orientation.
        int queue[18];
        for (int seed = 0; seed <= 20; ++seed) {
            if (seed / 3 == 4 || component[seed] != -1) continue;
            component[seed] = components++;
            queue[0] = seed;
            int end = 1;
            for (int pos = 0; pos < end; ++pos) {
                int s = queue[pos];
                for (int c = 0; c < 4; ++c) {
                    int t = adj[s][c];
                    if (t == -1) continue;
                    adj[t][c ^ 2] = -1;
                    Word path = h[s];
                    push(path, c);
                    if (component[t] == -1) {
                        component[t] = component[s];
                        h[t] = std::move(path);
                        queue[end++] = t;
                    } else {
                        append_inverse(path, h[t]);
                        auto r = canonical(std::move(path));
                        if (!r.empty()) rels.push_back(std::move(r));
                    }
                }
            }
        }
        std::sort(rels.begin(), rels.end());
        rels.erase(std::unique(rels.begin(), rels.end()), rels.end());
        rank_two = components == 1;
        project();
    }

    void project() {
        for (const auto& r : rels) {
            if (!theorem(r, true)) continue;
            // Take the exponent vector from the ORIGINAL root, not its image.
            auto ab = sums(r);
            int p = ab[1], q = -ab[0];
            int d = std::gcd(p, q);
            require(d != 0, "primitive relator has zero exponent vector");
            if (p < 0 || (!p && q < 0)) d = -d;
            p /= d;
            q /= d;
            auto power = [p, q](const Word& word) {
                auto v = sums(word);
                return p * v[0] + q * v[1];
            };
            cyclic = true;
            xy_excluded = !p || !q || p == q || std::any_of(rels.begin(), rels.end(),
                [&](const Word& word) { return power(word) != 0; });
            if (components > 1) {
                for (int v = 0; v <= 20; ++v) {
                    if (component[v] < 0) continue;
                    int e = power(h[v]);
                    h[v].assign(component[v] == 1 ? 1 : 0, char(1));
                    h[v].append(std::abs(e), e < 0 ? char(2) : char(0));
                }
                rank_two = components == 2 && !xy_excluded;
            }
            break;
        }
        if (components > 1 && cyclic) rels.clear();
    }

    bool small_support() const {
        if (components > 1 && !cyclic) return false;
        int odd[9], size = 0;
        for (int v : selected) {
            int j = 0;
            while (j < size && (component[v] != component[odd[j]] || h[v] != h[odd[j]])) ++j;
            if (j == size) odd[size++] = v;
            else odd[j] = odd[--size];
        }
        return size <= 5;
    }

    // Fixed edges are an injection. A cycle can only be created by a new
    // edge into its own path. On acyclic paths, follow to the unfilled end.
    int end_of_path(int t) const {
        while (forward[t] != -1) t = forward[t];
        return t;
    }

    std::uint32_t acyclic_count(int depth) const {
        int n = 9 - depth, r = 0;
        std::uint32_t total = 1;
        for (int i = depth; i < 6; ++i) {
            total *= 9 - i;
            // A path ending at a type-2 sink cannot participate in a cycle.
            if (end_of_path(w_targets[i]) >= 15) ++r;
        }
        // Contract fixed paths. Of the remaining targets, r can also act as
        // sources. Inclusion-exclusion over disjoint cycles leaves 1-r/n.
        return total * (n - r) / n;
    }

    void fix_w(const unsigned char* sources) {
        z_tail = true;
        bool seen[21]{};
        for (int i = 0; i < 9; ++i) {
            int s = sources[i];
            require((s < 3 || (15 <= s && s <= 20)) && !seen[s], "invalid w matching");
            seen[s] = true;
        }
        if (!rank_two) return;
        Word w = inverse(h[sources[0]]);
        for (auto c : h[6]) push(w, c);
        for (int i = 1; i < 9; ++i) {
            Word target = h[sources[i]];
            for (auto c : w) push(target, c);
            if (i >= 6) {
                h[i+6] = std::move(target);
            } else {
                append_inverse(target, h[w_targets[i]]);
                auto r = canonical(std::move(target));
                if (!r.empty()) rels.push_back(std::move(r));
            }
        }
    }

    std::uint32_t tree(int depth, const Word& w, bool cycle, bool loop) {
        switch (byte()) {
            case 0: {
                if (cycle) return 0;
                if (!z_tail) return acyclic_count(depth);
                std::uint32_t remaining = 1;
                for (int i = 2; i <= 9-depth; ++i) remaining *= i;
                return remaining;
            }
            case 1:
                require(rank_two, "rank-two proof outside rank-two scope");
                check_rank_two(rels);
                return 0;
            case 2:
                require(rank_two && depth < (z_tail ? 9 : 6), "illegal matching split");
                break;
            case 3:
                require(loop || cycle, "no literal loop or pure cycle");
                return 0;
            case 4:
                require(xy_excluded, "missing cyclic x/y exclusion");
                return 0;
            case 5:
                require(small_support(), "insufficient U parity cancellations");
                return 0;
            case 6: {
                require(refinement && depth == 0 && components > 1 && !cyclic,
                        "character obstruction outside refinement scope");
                bool independent = false;
                for (auto& left : rels) for (auto& right : rels) {
                    auto a = sums(left), b = sums(right);
                    independent |= a[0]*b[1] != a[1]*b[0];
                }
                require(independent, "character obstruction needs rank two");
                check_rank_two(rels);
                return 0;
            }
            case 7:
                require(refinement && depth == 0 && components > 1 && !cyclic,
                        "cyclic projection outside refinement scope");
                check_rank_two(rels, true);
                project();
                require(cyclic, "cyclic projection failed");
                return tree(depth, w, cycle, loop);
            case 8: {
                require(singleton_rule && depth == 0 && components == 2 && !cyclic,
                        "singleton exclusion outside permitted scope");
                int lone = -1;
                for (int v = 15; v < 18; ++v) {
                    bool alone = true;
                    for (int u : selected) if (u != v && component[u] == component[v]) alone = false;
                    if (alone) lone = v;
                }
                require(lone >= 0, "missing singleton selected type 5");
                // Check the forcing argument on physical domains, not names
                // of potential classes. All possible internal preimages of
                // lone give w in {1,X,Y}; a second, internal edge in the
                // large component is unavoidable by counting.
                int outside = 0, sinks = 0;
                for (int s : w_sources) if (component[s] == component[lone]) {
                    Word relative = inverse(h[lone]);
                    for (char c : h[s]) push(relative, c);
                    require(relative.empty() || (relative.size() == 1 && relative[0] < 2),
                            "unsupported singleton w source");
                    ++outside;
                }
                for (int t : w_targets) if (component[t] != component[lone]) ++sinks;
                require(sinks > outside, "no forced internal w edge");
                check_rank_two(rels);
                return 0;
            }
            default: throw std::runtime_error("unknown proof opcode");
        }
        int target = (z_tail ? z_targets : w_targets)[depth];
        std::uint32_t count = 0;
        for (int source : (z_tail ? z_sources : w_sources)) {
            if (forward[source] != -1) continue;
            const auto before = rels.size();
            bool child_cycle = cycle || end_of_path(target) == source;
            bool child_loop = loop || h[source] == h[target];
            forward[source] = target;
            if (depth == 0) {
                Word value = inverse(h[source]);
                for (char c : h[target]) push(value, c);
                count += tree(1, value, child_cycle, child_loop);
            } else {
                Word path = h[source];
                for (char c : w) push(path, c);
                append_inverse(path, h[target]);
                Word r = canonical(std::move(path));
                if (!r.empty()) rels.push_back(std::move(r));
                count += tree(depth + 1, w, child_cycle, child_loop);
            }
            // Restore both w and proof-step relators, including duplicates.
            rels.resize(before);
            forward[source] = -1;
        }
        return count;
    }
};
} // namespace

int main(int argc, char **argv) {
    bool singleton = argc == 2 && std::string(argv[1]) == "singleton";
    bool refinement = singleton || (argc == 2 && std::string(argv[1]) == "refine");
    bool z_tail = argc == 2 && std::string(argv[1]) == "z";
    if (argc != 1 && !refinement && !z_tail) return 2;
    const std::size_t width = z_tail ? 27 : 18;
    std::size_t record = 1;
    try {
        for (;; ++record) {
            unsigned char row[31];
            auto read = std::fread(row, 1, width, stdin);
            require(!std::ferror(stdin), "input read error");
            if (!read && std::feof(stdin)) break;
            require(read == width, "truncated matching assignment");
            Replay replay(row, refinement);
            replay.singleton_rule = singleton;
            if (z_tail) replay.fix_w(row+18);
            auto count = replay.tree(0, {}, false, false);
            for (int i = 0; i < 4; ++i) row[width + i] = static_cast<unsigned char>(count >> (8 * i));
            require(std::fwrite(row, 1, width+4, stdout) == width+4, "output write error");
        }
        require(std::fflush(stdout) == 0, "output flush error");
    } catch (const std::exception& e) {
        std::fprintf(stderr, "skeleton_check: record %zu: %s\n", record, e.what());
        return 1;
    }
}
