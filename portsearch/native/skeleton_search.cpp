// Untrusted k3 proof search. skeleton_check.cpp rederives every premise.
#include <algorithm>
#include <array>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <vector>
using namespace std;
using Word = string; // x,y,X,Y = 0,1,2,3 (local encoding, not port indices)
using Relations = vector<Word>;

void push(Word &w, char a) {
    if (!w.empty() && w.back() == (a ^ 2)) w.pop_back();
    else w.push_back(a);
}
Word inv(Word w) {
    reverse(w.begin(), w.end());
    for (char &a : w) a ^= 2;
    return w;
}
Word mul(Word w, const Word &v) {
    for (char a : v) push(w, a);
    return w;
}
Word root(Word w) {
    size_t i = 0, n = w.size();
    while (i < n && w[i] == (w[n-1] ^ 2)) { ++i; --n; }
    if (i) w = w.substr(i, n-i);
    n = w.size();
    for (size_t j = 1; j*2 <= n; ++j)
        if (n%j == 0 && !w.compare(0, n-j, w, j, n-j)) { w.resize(j); break; }
    Word best = w;
    for (int dir = 0; dir < 2; ++dir) {
        Word twice = w+w;
        for (size_t j = 0; j < w.size(); ++j)
            if (twice.compare(j, w.size(), best) < 0) best.assign(twice, j, w.size());
        w = inv(w);
    }
    return best;
}

bool special(const Word &w) {
    for (int a : {0,1}) {
        int e = 0, f = 0, m = 0, n = 0, count = 0;
        for (char c : w) {
            int sign = c < 2 ? 1 : -1;
            if ((c&1) == a) {
                (++count == 1 ? e : f) = sign;
            } else (count == 1 ? m : n) += sign;
        }
        if (count == 2 && (e == f ? abs(m-n) <= 2 : min(abs(m),abs(n)) == 1)) return true;
    }
    return false;
}
// 2 = primitive under TF, 1 = solvable, 0 = not recognized.
int classify(const Word &w) {
    if (w.size() <= 1) return w.empty() ? 0 : 2;
    static unordered_map<Word,int> cache;
    auto found = cache.find(w);
    if (found != cache.end()) return found->second;
    int result = special(w);
    for (int op = 0; op < 4; ++op) {
        int a = op/2, b = (1-a) + (op%2)*2;
        Word z;
        for (char c : w) {
            if (c == (a^2)) push(z,b^2);
            push(z,c);
            if (c == a) push(z,b);
        }
        z = root(z);
        if (z.size() < w.size()) { result = max(result,classify(z)); break; }
    }
    if (cache.size() >= 300000) cache.clear();
    cache.emplace(w,result);
    return result;
}

struct Step { unsigned char i, a, j, b, len; };
struct Reduction { Word word; Step step{}; };
// Cache reductions on ordered pairs, independent of graph names and depth.
Reduction shorten(const Word &u, const Word &v) {
    static unordered_map<Word,Reduction> cache;
    Word key = u + char(4) + v;
    auto hit = cache.find(key);
    if (hit != cache.end()) return hit->second;
    Reduction best;
    if (u.size() > 127 || v.size() > 127) return best;
    const Word twice = u+u;
    for (int dir : {0,128}) {
        Word y = dir ? inv(v) : v;
        y += y;
        for (unsigned a = 0; a < u.size(); ++a) {
            for (unsigned b = 0; b < v.size(); ++b) {
                unsigned k = 0;
                while (k < min(u.size(),v.size()) && twice[a+k] == y[b+k]) ++k;
                if (!k || 2*k < min(u.size(),v.size())) continue;
                Word after = root(mul(twice.substr(a+k,u.size()-k),inv(y.substr(b+k,v.size()-k))));
                if (after.empty() || after.size() > 32 || after == u || after == v) continue;
                if (best.word.empty() || after.size() < best.word.size()) {
                    best.word = after;
                    best.step.a = a;
                    best.step.b = b+dir;
                    best.step.len = k;
                }
            }
        }
    }
    if (cache.size() >= 200000) cache.clear();
    cache.emplace(std::move(key),best);
    return best;
}

// Search a bounded overlap DAG; failed discovery never justifies a cut.
bool refute(Relations rel, int budget, Word &out, char opcode = 1, Word *primitive = nullptr) {
    const int threshold = primitive ? 2 : 1;
    for (const Word &r : rel) if (classify(r) >= threshold) {
        if (primitive) *primitive = r;
        out.push_back(opcode); out.push_back(0); return true;
    }
    array<Step,12> steps;
    for (int n = 0; n < budget; ++n) {
        Reduction best;
        for (size_t j = 1; j < rel.size(); ++j) for (size_t i = 0; i < j; ++i) {
            if (rel[i] == rel[j]) continue;
            auto h = shorten(rel[i],rel[j]);
            if (h.word.empty() || find(rel.begin(),rel.end(),h.word) != rel.end()) continue;
            h.step.i = i; h.step.j = j;
            if (classify(h.word) >= threshold) {
                if (primitive) *primitive = h.word;
                steps[n] = h.step;
                out.push_back(opcode); out.push_back(n+1);
                for (int k = 0; k <= n; ++k) {
                    auto s = steps[k];
                    for (auto v : {s.i,s.a,s.j,s.b,s.len}) out.push_back(char(v));
                }
                return true;
            }
            if (best.word.empty() || h.word.size() < best.word.size()) best = std::move(h);
        }
        if (best.word.empty()) break;
        steps[n] = best.step;
        rel.push_back(std::move(best.word));
    }
    return false;
}
// For the much smaller multi-component frontier, keep alternative overlaps,
// including self overlaps and temporarily longer consequences. Use the same
// proof instructions; neither a size cutoff nor a failed search is a reason.
bool saturate(Relations rel, Word &out, char opcode, Word *primitive = nullptr) {
    if (refute(rel,12,out,opcode,primitive)) return true;
    if (rel.empty()) return false;
    Word trace;
    size_t initial = rel.size();
    for (size_t j = 0; j < rel.size() && rel.size() < initial+32; ++j) {
        for (size_t i = 0; i <= j; ++i) {
            Word a = rel[i]+rel[i];
            for (int dir : {0,128}) {
                Word b = dir ? inv(rel[j]) : rel[j];
                b += b;
                for (size_t x = 0; x < rel[i].size(); ++x) {
                    for (size_t y = 0; y < rel[j].size(); ++y) {
                        size_t n = rel[i].size(), m = rel[j].size(), k = 0;
                        if (a[x] != b[y] || a[x+n-1] == b[y+m-1]) continue;
                        while (k < min(n,m) && a[x+k] == b[y+k]) ++k;
                        Word r = root(mul(a.substr(x+k,n-k),inv(b.substr(y+k,m-k))));
                        if (r.empty() || r.size() > 14 || find(rel.begin(),rel.end(),r) != rel.end()) continue;
                        for (auto v : {i,x,j,y+dir,k}) trace.push_back(char(v));
                        if (classify(r) >= (primitive ? 2 : 1)) {
                            if (primitive) *primitive = r;
                            out.push_back(opcode);
                            out.push_back(char(trace.size()/5));
                            out += trace;
                            return true;
                        }
                        rel.push_back(std::move(r));
                        if (rel.size() >= initial+32) return false;
                    }
                }
            }
        }
    }
    return false;
}

int exponent(const Word &w,int a) {
    return count(w.begin(),w.end(),a)-count(w.begin(),w.end(),a^2);
}
constexpr int S[] = {3,4,5,9,10,11,15,16,17};
constexpr int W[] = {0,1,2,15,16,17,18,19,20};
constexpr int T[] = {6,7,8,15,16,17};
constexpr int Z[] = {0,1,2,9,10,11,12,13,14};
constexpr int ZT[] = {3,4,5,18,19,20,12,13,14};
struct Case {
    array<Word,21> pot;
    Relations rel;
    Word proof;
    int depth;
    bool refine;
    const unsigned char *fixed_w = nullptr;
    void branch(int level, int used, const Word &w) {
        if (level && w.empty()) { proof.push_back(3); return; }
        if (level >= 2 && refute(rel,fixed_w ? 10 : 4,proof)) return;
        if (level == depth) { proof.push_back(0); return; }
        proof.push_back(2);
        const auto &target = pot[(fixed_w ? ZT : T)[level]];
        for (int j = 0; j < 9; ++j) if (!(used & (1<<j))) {
            const auto &source = pot[(fixed_w ? Z : W)[j]];
            if (source == target) { proof.push_back(3); continue; }
            if (!level) { branch(1,1<<j,mul(inv(source),target)); continue; }
            Word r = root(mul(mul(source,w),inv(target)));
            if (!r.empty()) rel.push_back(r);
            branch(level+1,used|(1<<j),w);
            if (!r.empty()) rel.pop_back();
        }
    }
    void run(const unsigned char *src) {
        int adj[21][4];
        for (auto &row : adj) fill(begin(row),end(row),-1);
        for (int i = 0; i < 18; ++i) {
            int t = i < 9 ? i : i < 15 ? i-3 : i+3;
            int l = i/9;
            adj[src[i]][l] = t;
            adj[t][l+2] = src[i];
        }
        int component[21]{}, parts = 0, q[21];
        for (int i = 0; i < 21; ++i) if (i/3 != 4 && !component[i]) {
            q[0] = i; component[i] = ++parts;
            int end = 1;
            for (int j = 0; j < end; ++j) {
                int u = q[j];
                for (char l = 0; l < 4; ++l) {
                    int v = adj[u][int(l)];
                    if (v == -1) continue;
                    if (!component[v]) {
                        component[v] = parts; q[end++] = v;
                        pot[v] = pot[u]; push(pot[v],l);
                    } else if (l < 2) {
                        auto r = root(mul(pot[u]+l,inv(pot[v])));
                        if (!r.empty()) rel.push_back(std::move(r));
                    }
                }
            }
        }
        sort(rel.begin(),rel.end());
        rel.erase(unique(rel.begin(),rel.end()),rel.end());
        if (parts == 1) {
            if (refute(rel,0,proof)) return;
            int odd = 0;
            for (int i : S) {
                int before = 0;
                for (int j : S) if (j < i && pot[i] == pot[j]) ++before;
                odd += before%2 ? -1 : 1;
            }
            if (odd <= 5) { proof.push_back(5); return; }
        } else {
            auto it = find_if(rel.begin(),rel.end(),[](auto &r){return classify(r)==2;});
            Word primitive;
            if (it != rel.end()) primitive = *it;
            else {
                if (!refine) { proof.push_back(0); return; }
                // A lone type-5 term must receive w from the other component:
                // w = 1, X, Y would all make |D| <= 6. Another w edge is
                // internal there, so all of U lies in one <x,y> coset.
                if (parts == 2) {
                    int count[3]{};
                    for (int v : S) ++count[component[v]];
                    for (int v : {15,16,17}) if (count[component[v]] == 1) {
                        if (!saturate(rel,proof,8)) proof.push_back(0);
                        return;
                    }
                }
                // A nontrivial TF quotient of any recognized shape has a
                // nonzero character. Two independent exponent rows forbid it.
                for (auto &u : rel) for (auto &v : rel) {
                    if (exponent(u,0)*exponent(v,1) != exponent(u,1)*exponent(v,0)) {
                        if (!saturate(rel,proof,6)) proof.push_back(0);
                        return;
                    }
                }
                if (!saturate(rel,proof,7,&primitive)) { proof.push_back(0); return; }
            }
            int p = exponent(primitive,1), b = -exponent(primitive,0), g = gcd(p,b);
            if (!g) { proof.push_back(0); return; }
            if (p < 0 || (!p && b < 0)) g = -g;
            p /= g; b /= g;
            auto height = [&](const Word &r){return p*exponent(r,0)+b*exponent(r,1);};
            if (!p || !b || p == b || any_of(rel.begin(),rel.end(),height)) {
                proof.push_back(4); return;
            }
            int parity = 0;
            for (int i : S) {
                int prior = 0;
                for (int j : S) if (j < i && component[i] == component[j] &&
                                    height(pot[i]) == height(pot[j])) ++prior;
                parity += prior%2 ? -1 : 1;
            }
            if (parity <= 5) { proof.push_back(5); return; }
            if (parts != 2) { proof.push_back(0); return; }
            for (int i = 0; i < 21; ++i) {
                int h = height(pot[i]);
                pot[i] = Word(component[i]==2,1) + Word(abs(h), h<0 ? 2 : 0);
            }
            rel.clear();
        }
        if (fixed_w) {
            Word w = mul(inv(pot[fixed_w[0]]),pot[T[0]]);
            for (int j = 1; j < 6; ++j) {
                Word r = root(mul(mul(pot[fixed_w[j]],w),inv(pot[T[j]])));
                if (!r.empty()) rel.push_back(r);
            }
            for (int i = 0; i < 3; ++i) pot[12+i] = mul(pot[fixed_w[6+i]],w);
            if (refute(rel,10,proof)) return;
        }
        branch(0,0,{});
    }
};
int main(int argc,char **argv) {
    bool tail = argc == 2 && string(argv[1]) == "z";
    if (!tail && (argc != 2 || string(argv[1]).size()!=1 || argv[1][0]<'0' || argv[1][0]>'7')) return 2;
    ios::sync_with_stdio(false); cin.tie(nullptr);
    unsigned char src[27];
    int width = tail ? 27 : 18;
    while (cin.read(reinterpret_cast<char*>(src),width)) {
        for (int j = 0; j < width; ++j) {
            const auto *domain = j < 18 ? S : W;
            if (find(domain,domain+9,src[j])==domain+9) return 2;
        }
        Case item;
        item.refine = argv[1][0] == '7';
        item.depth = item.refine ? 6 : argv[1][0]-'0';
        if (tail) { item.fixed_w = src+18; item.depth = 9; }
        item.run(src);
        cout.write(reinterpret_cast<char*>(src),width);
        cout << item.proof;
    }
    return cin.gcount() || !cout ? 2 : 0;
}
