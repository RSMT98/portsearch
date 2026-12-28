// Untrusted proof producer. Algorithm adapted from the user-supplied Phase50
// potential_tf_support_core.cpp; native admission is support_verify.py.
// This worker proves conditional equations, never actual nonidentity torsion.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
constexpr array<int, 8> inverse_letter{4, 3, 5, 1, 0, 2, 7, 6};
struct Edge {
    int label, source, target;
};
struct Limit {};
struct Found {};
string integers(const vector<int> &values) {
    ostringstream out;
    out << '[';
    for (size_t i = 0; i < values.size(); ++i) {
        if (i)
            out << ',';
        out << values[i];
    }
    out << ']';
    return out.str();
}
struct Worker {
    int n;
    uint64_t budget, work = 0;
    vector<Edge> edges;
    vector<int> parent;
    // Bits 0 and 1 are the parity of U and D in each current root.
    vector<uint8_t> odd;
    int u_bound = 0, d_bound = 0;
    vector<array<int, 8>> adj, edge_at;
    vector<string> steps;
    Worker(int size, uint64_t limit) : n(size), budget(limit), parent(n), odd(n), adj(n), edge_at(n) {
        iota(parent.begin(), parent.end(), 0);
    }
    void spend(uint64_t amount = 1) {
        work += amount;
        if (work > budget)
            throw Limit{};
    }
    int root(int v) {
        while (parent[v] != v) {
            parent[v] = parent[parent[v]];
            v = parent[v];
        }
        return v;
    }
    bool read_terms(int count, uint8_t bit, int &bound) {
        for (int i = 0; i < count; ++i) {
            int v;
            if (!(cin >> v) || v < 0 || v >= n)
                return false;
            odd[v] ^= bit;
            bound += (odd[v] & bit) ? 1 : -1;
        }
        return true;
    }
    void join(int a, int b) {
        a = root(a);
        b = root(b);
        if (a != b) {
            if (a > b)
                swap(a, b);
            // Only a pair of odd classes removes two terms.
            const int cancelled = odd[a] & odd[b];
            u_bound -= 2 * (cancelled & 1);
            d_bound -= cancelled & 2;
            odd[a] ^= odd[b];
            parent[b] = a;
        }
        if (excluded())
            throw Found{};
    }
    bool excluded() const {
        return d_bound <= 2 || u_bound + d_bound < 16;
    }
    void fold() {
        // Scan original equations once, then merge only the eight affected
        // adjacency slots. Repeated whole-edge rescans made large folds quadratic.
        for (auto &row : adj)
            row.fill(-1);
        for (auto &row : edge_at)
            row.fill(-1);
        struct Conflict {
            int at, letter, left, right, left_id, right_id;
        };
        vector<Conflict> pending;
        auto insert = [&](int at, int letter, int target, int id) {
            if (adj[at][letter] < 0) {
                adj[at][letter] = target;
                edge_at[at][letter] = id;
            } else if (root(adj[at][letter]) != root(target)) {
                pending.push_back({at, letter, adj[at][letter], target, edge_at[at][letter], id});
            }
        };
        for (size_t id = 0; id < edges.size(); ++id) {
            spend();
            auto e = edges[id];
            int u = root(e.source), v = root(e.target);
            insert(u, e.label, v, id);
            insert(v, inverse_letter[e.label], u, id);
        }
        for (size_t i = 0; i < pending.size(); ++i) {
            spend();
            auto c = pending[i];
            int a = root(c.left), b = root(c.right);
            if (a == b)
                continue;
            ostringstream s;
            s << "{\"kind\":\"fold\",\"at\":" << root(c.at) << ",\"letter\":" << c.letter
              << ",\"targets\":" << integers({a, b})
              << ",\"edge_ids\":" << integers({c.left_id, c.right_id}) << '}';
            steps.push_back(s.str());
            join(a, b);
            int keep = min(a, b), removed = max(a, b);
            for (int q = 0; q < 8; ++q) {
                spend();
                if (adj[removed][q] >= 0)
                    insert(keep, q, adj[removed][q], edge_at[removed][q]);
            }
        }
        for (int v = 0; v < n; ++v)
            if (root(v) == v)
                for (int q = 0; q < 8; ++q)
                    if (adj[v][q] >= 0)
                        adj[v][q] = root(adj[v][q]);
    }
    vector<int> trace(int start, const vector<int> &word) {
        vector<int> ids;
        for (int q : word) {
            spend();
            if (adj[start][q] < 0)
                throw runtime_error("Missing witness edge");
            ids.push_back(edge_at[start][q]);
            start = adj[start][q];
        }
        return ids;
    }
    bool deduce() {
        vector<int> vertices, index(n, -1);
        for (int v = 0; v < n; ++v)
            if (root(v) == v) {
                index[v] = vertices.size();
                vertices.push_back(v);
            }
        const size_t r = vertices.size(), square = r * r;
        // A resource bound produces UNKNOWN, never an omitted-case exclusion.
        if (square > max<uint64_t>(64 * budget, 1024))
            throw Limit{};
        vector<array<int, 8>> transitions(r);
        for (size_t i = 0; i < r; ++i)
            for (int q = 0; q < 8; ++q) {
                int v = adj[vertices[i]][q];
                transitions[i][q] = v < 0 ? -1 : index[v];
            }
        vector<uint64_t> seen((square + 63) / 64);
        auto visited = [&](size_t k) { return (seen[k / 64] >> (k % 64)) & 1; };
        auto mark = [&](size_t k) { seen[k / 64] |= uint64_t(1) << (k % 64); };
        vector<size_t> first(r), second(r), mapping(r), where(r);
        vector<uint64_t> first_stamp(r), second_stamp(r), map_stamp(r), done_stamp(r),
            route_stamp(r);
        uint64_t stamp = 0, epoch = 0;
        vector<size_t> todo, route;
        vector<int> predecessor, letter;
        for (size_t a = 0; a < r; ++a)
            for (size_t b = 0; b < r; ++b) {
                spend();
                size_t initial = a * r + b;
                if (a == b || visited(initial))
                    continue;
                ++stamp;
                todo.assign(1, initial);
                predecessor.assign(1, -1);
                letter.assign(1, -1);
                mark(initial);
                auto path = [&](size_t i) {
                    vector<int> w;
                    while (predecessor[i] >= 0) {
                        w.push_back(letter[i]);
                        i = predecessor[i];
                    }
                    reverse(w.begin(), w.end());
                    return w;
                };
                auto witness = [&](size_t from, size_t to) {
                    auto x = path(from), y = path(to);
                    vector<int> w;
                    for (auto it = x.rbegin(); it != x.rend(); ++it)
                        w.push_back(inverse_letter[*it]);
                    for (int q : y) {
                        if (!w.empty() && w.back() == inverse_letter[q])
                            w.pop_back();
                        else
                            w.push_back(q);
                    }
                    return w;
                };
                for (size_t h = 0; h < todo.size(); ++h) {
                    spend();
                    size_t u = todo[h] / r, v = todo[h] % r, old = 0;
                    int closed = -1;
                    if (first_stamp[u] == stamp && todo[first[u]] % r != v) {
                        old = first[u];
                        closed = 0;
                    } else if (second_stamp[v] == stamp && todo[second[v]] / r != u) {
                        old = second[v];
                        closed = 1;
                    }
                    if (closed >= 0) {
                        size_t previous = todo[old];
                        auto w = witness(old, h);
                        vector<int> starts{vertices[previous / r], vertices[previous % r]},
                            finish{vertices[u], vertices[v]};
                        auto left = trace(starts[0], w), right = trace(starts[1], w);
                        ostringstream s;
                        s << "{\"kind\":\"path\",\"start\":" << integers(starts)
                          << ",\"end\":" << integers(finish) << ",\"word\":" << integers(w)
                          << ",\"edge_ids\":[" << integers(left) << ',' << integers(right)
                          << "],\"closed_coordinate\":" << closed << '}';
                        steps.push_back(s.str());
                        join(starts[1 - closed], finish[1 - closed]);
                        return true;
                    }
                    first_stamp[u] = second_stamp[v] = stamp;
                    first[u] = second[v] = h;
                    for (int q = 0; q < 8; ++q) {
                        spend();
                        int x = transitions[u][q], y = transitions[v][q];
                        if (x < 0 || y < 0)
                            continue;
                        if (x == y)
                            throw runtime_error("Unfolded inverse conflict");
                        size_t next = size_t(x) * r + y;
                        if (!visited(next)) {
                            mark(next);
                            todo.push_back(next);
                            predecessor.push_back(h);
                            letter.push_back(q);
                        }
                    }
                }
                for (size_t pair : todo) {
                    size_t u = pair / r;
                    mapping[u] = pair % r;
                    map_stamp[u] = stamp;
                }
                for (size_t pair : todo) {
                    size_t u = pair / r;
                    if (done_stamp[u] == stamp)
                        continue;
                    route.clear();
                    size_t v = u;
                    ++epoch;
                    while (map_stamp[v] == stamp && route_stamp[v] != epoch &&
                           done_stamp[v] != stamp) {
                        spend();
                        where[v] = route.size();
                        route_stamp[v] = epoch;
                        route.push_back(v);
                        v = mapping[v];
                    }
                    for (size_t item : route)
                        done_stamp[item] = stamp;
                    if (route_stamp[v] != epoch)
                        continue;
                    vector<size_t> cycle(route.begin() + where[v], route.end());
                    if (cycle.size() < 2)
                        throw runtime_error("Diagonal root cycle");
                    size_t base = first[cycle[0]];
                    vector<int> named;
                    for (size_t c : cycle)
                        named.push_back(vertices[c]);
                    vector<vector<int>> words, left, right;
                    for (size_t c : cycle) {
                        auto w = witness(base, first[c]);
                        words.push_back(w);
                        left.push_back(trace(named[0], w));
                        right.push_back(trace(named[1], w));
                    }
                    ostringstream s;
                    s << "{\"kind\":\"TF_root\",\"cycle\":" << integers(named) << ",\"words\":[";
                    for (size_t j = 0; j < words.size(); ++j) {
                        if (j)
                            s << ',';
                        s << integers(words[j]);
                    }
                    s << "],\"paths\":[";
                    for (size_t j = 0; j < words.size(); ++j) {
                        if (j)
                            s << ',';
                        s << '[' << integers(left[j]) << ',' << integers(right[j]) << ']';
                    }
                    s << "]}";
                    steps.push_back(s.str());
                    join(named[0], named[1]);
                    return true;
                }
            }
        return false;
    }
    void run() {
        bool proved = false, limited = false;
        try {
            for (;;) {
                if (excluded()) {
                    proved = true;
                    break;
                }
                fold();
                if (!deduce())
                    break;
            }
        } catch (const Found &) {
            proved = true;
        } catch (const Limit &) {
            limited = true;
        }
        cout << "{\"status\":\""
             << (proved    ? "EXCLUDED"
                 : limited ? "LIMIT"
                           : "UNKNOWN")
             << "\",\"work\":" << work << ",\"steps\":[";
        for (size_t i = 0; i < steps.size(); ++i) {
            if (i)
                cout << ',';
            cout << steps[i];
        }
        cout << "],\"U_bound\":" << u_bound << ",\"D_bound\":" << d_bound << "}\n"
             << flush;
    }
};
int main() {
    ios::sync_with_stdio(false);
    cin.tie(nullptr);
    int n, m, d, u;
    uint64_t budget;
    while (cin >> n >> m >> d >> u >> budget) {
        if (n < 1 || m < 0 || d < 0 || u < 0 || n > 1000000 || m > 4000000)
            return 2;
        Worker worker(n, budget);
        worker.edges.resize(m);
        for (auto &e : worker.edges) {
            if (!(cin >> e.label >> e.source >> e.target) || e.label < 0 || e.label >= 8 ||
                e.source < 0 || e.target < 0 || e.source >= n || e.target >= n)
                return 2;
        }
        if (!worker.read_terms(d, 2, worker.d_bound) || !worker.read_terms(u, 1, worker.u_bound))
            return 2;
        worker.run();
    }
}
