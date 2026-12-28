// Count disjoint families of typed partial injections without expanding the
// bridge forest. 'test' reconstructs the same predicate on concrete matchings.
#include "block_types.hpp"
#include "block_algebra.hpp"
#include "block_join.hpp"
#include "block_routes.hpp"
#include <algorithm>
#include <array>
#include <atomic>
#include <cstring>
#include <exception>
#include <iostream>
#include <map>
#include <mutex>
#include <numeric>
#include <stdexcept>
#include <thread>
#include <unordered_map>
#include <utility>

namespace blocks {
using std::size_t;
using Key = std::vector<int>;
struct Chart {
    Key ids, loads;
    Summary initial;
    std::vector<int> node, out, in;
};

// Component indices in the chart follow discovery order, both here and in
// pointwise mode. Local vertex numbers disappear from the reusable key; only
// relative paths, available slots, and their coincidence pattern matter.
struct Catalogue {
    int a, b, c, n, limit;
    bool two_cosets = false;
    bool uniform_slots = false;
    std::vector<Component> pool;
    std::unordered_map<Word, int> intern;
    Catalogue(int a,int b,int c,int limit): a(a),b(b),c(c),n(2*a+c),limit(std::min(b,limit)) {
        if (a<0 || b<0 || c<=0 || !(c&1) || n>100 || 2*(a+c)<3*b || limit<1)
            throw std::runtime_error("unsupported chart dimensions");
        // Bound every intermediate matching layer independently of Python.
        // M(j+1)/M(j)=(a+c-j)^2/(j+1) for labelled partial injections.
        __extension__ unsigned __int128 ways=1;
        for (int j=0;j<b;++j) {
            ways=ways*(a+c-j)*(a+c-j)/(j+1);
            if (ways>=((__extension__ (unsigned __int128)(1))<<62))
                throw std::runtime_error("mixed block count exceeds exact capacity");
        }
    }
    // E015 inserts adjacency entries in target order, not letter order.
    // A connected singleton loop needs b initial components. If b<=c
    // this is possible only for a forest, where every path is unique.
    std::vector<Word> prior_paths(const std::vector<std::array<int,4>>& adj) const {
        if (!joint_relators || b<=c) return {};
        std::vector<Word> paths(n);
        Key seen(n);
        for (int root=0;root<n;++root) if (!seen[root]) {
            Key queue{root};
            seen[root]=1;
            for (size_t j=0;j<queue.size();++j) {
                int u=queue[j];
                std::array<int,4> order{0,1,2,3};
                auto target=[&](int l){return l&1 ? u : adj[u][l];};
                std::sort(order.begin(),order.end(),[&](int i,int k){return target(i)<target(k);});
                for (int l:order) {
                    int v=adj[u][l];
                    if (v<0 || seen[v]) continue;
                    seen[v]=1; paths[v]=paths[u]+char(l); queue.push_back(v);
                }
            }
        }
        return paths;
    }
    Chart decode(const unsigned char* parents) {
        std::vector<std::array<int,4>> adj(n, {-1,-1,-1,-1});
        for (int t=0; t<2*a; ++t) {
            int u=parents[t], l=t<a ? 0 : 2;
            if (u>=n || adj[u][l]>=0) throw std::runtime_error("invalid parent slots");
            adj[u][l]=t; adj[t][l+1]=u;
        }
        Chart chart;
        const auto prior=prior_paths(adj);
        chart.node.assign(n,-1); chart.out.assign(n,-1); chart.in.assign(n,-1);
        std::vector<Word> paths(n);
        for (int root=0;root<n;++root) if (chart.node[root]<0) {
            int id=int(chart.ids.size());
            chart.node[root]=id;
            Key queue{root};
            for (size_t j=0;j<queue.size();++j) {
                int u=queue[j];
                for (int l:{0,2,1,3}) {
                    int v=adj[u][l];
                    if (v<0 || chart.node[v]>=0) continue;
                    chart.node[v]=id; paths[v]=paths[u]+char(l); queue.push_back(v);
                }
            }
            Component part;
            Word code;
            int index=0;
            for (int u:queue) {
                bool x=adj[u][0]<0, y=adj[u][2]<0;
                if (!x && !y) continue;
                code.push_back(char(4+x+2*y)); code+=paths[u];
                part.is_both.push_back(static_cast<unsigned char>(x && y));
                part.both += (x && y);
                if (x) {chart.out[u]=int(part.x.size());part.x.push_back({index,paths[u]});}
                if (y) {chart.in[u]=int(part.y.size());part.y.push_back({index,paths[u]});}
                ++index;
            }
            if (!prior.empty() && std::any_of(queue.begin(),queue.end(),
                    [&](int v){return paths[v]!=prior[v];})) {
                part.prior.resize(part.x.size()*part.y.size());
                for (int u:queue) if (chart.out[u]>=0)
                    for (int v:queue) if (chart.in[v]>=0) {
                        Word loop=prior[u]+Word{0,3};
                        for (auto k=prior[v].rbegin();k!=prior[v].rend();++k) loop+=char(*k^1);
                        part.prior[chart.out[u]*part.y.size()+chart.in[v]]=relation(loop).domain;
                    }
                code+=char(8); // outside both the alphabet and slot markers
                code+=part.prior;
            }
            auto [it, fresh]=intern.emplace(std::move(code),int(pool.size()));
            if (fresh) pool.push_back(std::move(part));
            chart.ids.push_back(it->second);
            // x/y free slots + two w incidences per type-5 vertex.
            int load=0;
            for (int u:queue) load+=(adj[u][0]<0)+(adj[u][2]<0)+2*(u>=2*a);
            chart.loads.push_back(load);
        }
        for (int t=0;t<2*a;++t) {
            int u=parents[t];
            Word loop=paths[u]+char(t<a ? 0 : 2);
            for (auto it=paths[t].rbegin();it!=paths[t].rend();++it) loop+=char(*it^1);
            // The pure-forest partition uses the original single-word
            // theorem. Retain the first unresolved key for a later block.
            chart.initial=merge(chart.initial,relation(loop),false);
        }
        return chart;
    }
};

// Connected and stays connected after deleting any one edge. Parallel edges
// are separate; an internal edge is never a bridge.
static bool bridgeless(int m,const std::vector<Edge>& edges) {
    if (m==1) return true;
    if (m==2) {
        int cross=0;
        for (auto e:edges) cross+=e.from!=e.to;
        return cross>=2;
    }
    for (size_t omit=0;omit<edges.size();++omit) {
        unsigned reachable=1, old;
        do {
            old=reachable;
            for (size_t i=0;i<edges.size();++i) if (i!=omit) {
                auto e=edges[i];
                unsigned pair=(1u<<e.from)|(1u<<e.to);
                if (reachable&pair) reachable|=pair;
            }
        } while (old!=reachable);
        if (reachable+1!=(1u<<m)) return false;
    }
    return true;
}

// Fast reusable open-addressed histogram accumulator avoiding std::map nodes.
struct FlatHist {
    struct Entry {
        Summary summary{};
        uint64_t weight = 0;
        uint8_t both = 0;
        uint8_t used = 0;
    };
    std::vector<Entry> table{256};
    std::vector<size_t> dirty;
    size_t count = 0;

    static size_t hash_key(const Summary& s, uint8_t both) {
        size_t h = uint64_t(uint32_t(s.x)) * 0x9e3779b97f4a7c15ULL;
        h ^= uint64_t(uint32_t(s.y)) * 0xbf58476d1ce4e5b9ULL;
        h ^= s.word * 0x94d049bb133111ebULL;
        unsigned flags = unsigned(s.domain) | (unsigned(s.modular) << 1) |
                         (unsigned(s.prior) << 2) | (unsigned(both) << 3);
        h ^= uint64_t(flags) * 0x2545f4914f6cdd1dULL;
        return h ^ (h >> 32);
    }

    void grow() {
        std::vector<Entry> old = std::move(table);
        table.assign(old.size() * 2, Entry{});
        dirty.clear();
        const size_t mask = table.size() - 1;
        for (const auto& e : old) if (e.used) {
            size_t idx = hash_key(e.summary, e.both) & mask;
            while (table[idx].used) idx = (idx + 1) & mask;
            table[idx] = e;
            dirty.push_back(idx);
        }
    }

    void add(const Summary& s, uint8_t both, uint64_t delta = 1) {
        if ((count + 1) * 2 >= table.size()) grow();
        const size_t mask = table.size() - 1;
        size_t idx = hash_key(s, both) & mask;
        while (table[idx].used) {
            if (table[idx].both == both && table[idx].summary == s) {
                table[idx].weight += delta;
                return;
            }
            idx = (idx + 1) & mask;
        }
        table[idx] = {s, delta, both, 1};
        dirty.push_back(idx);
        ++count;
    }

    void clear() {
        for (size_t idx : dirty) table[idx].used = 0;
        dirty.clear();
        count = 0;
    }
};

// For each connected multigraph of components choose physical slots without
// replacement. Identical directed edges use increasing x slots, so each
// partial injection occurs once. A local path that closes a pure xY cycle is
// already counted by the v1 partition and is not included in the histogram.
struct Enumerator {
    Parts parts;
    Routes routes;
    std::vector<int> degree, nx, ny, base, use_out, use_in, next, both_vertices;
    std::vector<Edge> edges;
    FlatHist hist;
    int m;
    Summary seed;
    bool keep_word = true;
    explicit Enumerator(Parts p):parts(std::move(p)),routes(parts),m(int(parts.size())) {
        int off=0, ox=0, oy=0;
        for (auto* part:parts) {
            base.push_back(off);
            if (deep_relators) {
                for (size_t k=0;k<part->is_both.size();++k)
                    if (part->is_both[k]) both_vertices.push_back(off+int(k));
            }
            nx.push_back(int(part->x.size())); ny.push_back(int(part->y.size()));
            ox+=nx.back();oy+=ny.back();off+=nx.back()+ny.back();
        }
        use_out.resize(off);use_in.resize(off);next.assign(off,-1);degree.resize(m);
        edges.reserve(std::min(ox,oy));
    }
    void assign(size_t pos,Summary summary) {
        if (pos==edges.size()) {
            if (pos==1) summary.prior=parts[0]->owned(edges[0],summary.domain);
            if (!keep_word) summary.word=0;
            uint8_t rem_both = 0;
            if (deep_relators) {
                for (int s : both_vertices) rem_both += (!use_out[s] && !use_in[s]);
            }
            hist.add(summary, rem_both);
            return;
        }
        Edge& e=edges[pos];
        int lo=0;
        if (pos && edges[pos-1].from==e.from && edges[pos-1].to==e.to)
            lo=edges[pos-1].u+1;
        for (int i=lo;i<int(parts[e.from]->x.size());++i) {
            int s=base[e.from]+parts[e.from]->x[i].vertex;
            if (use_out[s]) continue;
            e.u=i;use_out[s]=1;
            for (int j=0;j<int(parts[e.to]->y.size());++j) {
                int t=base[e.to]+parts[e.to]->y[j].vertex;
                if (use_in[t]) continue;
                int v=t;
                while (next[v]>=0) v=next[v];
                if (v==s) continue;
                e.v=j;use_in[t]=1;next[s]=t;
                assign(pos+1,routes.advance(pos,summary,edges));
                use_in[t]=0;next[s]=-1;
            }
            use_out[s]=0;
        }
    }
    void topology(int first,int left,int missing) {
        if (missing>2*left) return;
        if (!left) {
            if (bridgeless(m,edges)) {
                routes.compile(edges);
                assign(0,seed);
            }
            return;
        }
        for (int pair=first;pair<m*m;++pair) {
            int i=pair/m, j=pair%m;
            if (nx[i]==0 || ny[j]==0) continue;
            int change=0;
            if (i!=j) {change+=(degree[i]++<2);change+=(degree[j]++<2);}
            --nx[i];--ny[j];
            edges.push_back({i,j,0,0});
            topology(pair,left-1,missing-change);
            edges.pop_back();
            ++nx[i];++ny[j];
            if (i!=j) {--degree[i];--degree[j];}
        }
    }
    SplitHistogram run(int n) {
        hist.clear();
        topology(0,n,m==1?0:2*m);
        if (!hist.count) return {};
        if (!deep_relators) {
            Histogram out;
            out.reserve(hist.count);
            for (size_t idx : hist.dirty)
                out.emplace_back(hist.table[idx].summary, hist.table[idx].weight);
            std::sort(out.begin(), out.end());
            return {{0, std::move(out)}};
        }
        std::array<Histogram, 102> buckets;
        int max_q = 0;
        for (size_t idx : hist.dirty) {
            const auto& e = hist.table[idx];
            buckets[e.both].emplace_back(e.summary, e.weight);
            if (e.both > max_q) max_q = e.both;
        }
        SplitHistogram result;
        for (int q = 0; q <= max_q; ++q) {
            if (buckets[q].empty()) continue;
            std::sort(buckets[q].begin(), buckets[q].end());
            result.emplace_back(uint8_t(q), std::move(buckets[q]));
        }
        return result;
    }
};

struct SubsetKey {
    uint8_t len = 0;
    std::array<int, 20> ids{};
    bool operator==(const SubsetKey& o) const {
        return len == o.len && std::memcmp(ids.data(), o.ids.data(), size_t(len) * sizeof(int)) == 0;
    }
};

struct SubsetKeyHash {
    size_t operator()(const SubsetKey& k) const {
        size_t h = k.len * 0x9e3779b97f4a7c15ULL;
        for (int i = 0; i < k.len; ++i)
            h ^= uint64_t(uint32_t(k.ids[i])) * 0xbf58476d1ce4e5b9ULL + (h << 6) + (h >> 2);
        return h;
    }
};

struct Family {
    std::once_flag ready;
    std::atomic<size_t> remaining{0};
    int last_word_order = -1;
    std::vector<SplitHistogram> histograms;

    void observe(const Summary& initial, int b) {
        // A known domain survives every merge. Otherwise a final b-edge
        // block can pair only with the initial word, not with another block.
        if (!initial.domain)
            last_word_order=std::max(last_word_order,initial.word ? b : b-1);
        remaining.fetch_add(1,std::memory_order_relaxed);
    }

    void prepare(const SubsetKey& key, const Catalogue& db) {
        std::call_once(ready,[&] {
            Parts parts;
            parts.reserve(key.len);
            for (int i=0;i<key.len;++i) parts.push_back(&db.pool[key.ids[i]]);
            Enumerator task(std::move(parts));
            // If every consumer already has a domain proof, only the row
            // span matters. Preserve the route order and skip pair proofs.
            task.seed.domain=last_word_order<0;
            std::vector<SplitHistogram> result;
            result.reserve(size_t(db.limit-key.len+1));
            for (int j=key.len;j<=db.limit;++j) {
                task.keep_word=j<=last_word_order;
                result.push_back(task.run(j));
            }
            histograms=std::move(result);
        });
    }

    void release() {
        // Every mask owns one use, even when several masks in a chart
        // have the same key. The last decrement acquires all prior joins.
        if (remaining.fetch_sub(1,std::memory_order_acq_rel)==1)
            std::vector<SplitHistogram>().swap(histograms);
    }
};

// Enumerate node subsets once, even for repeated copies of the same type.
// Keys are ordered by chart node number, not by pool insertion order.
template<class F> void subsets(const Key& ids,int limit,F visit) {
    SubsetKey key;
    auto choose=[&](auto& self,int start,unsigned mask)->void {
        if (int(key.len)>=limit) return;
        for (int i=start;i<int(ids.size());++i) {
            key.ids[key.len++]=ids[i];
            unsigned next=mask|(1u<<i);
            visit(key,next);
            self(self,i+1,next);
            --key.len;
        }
    };
    choose(choose,0,0);
}

static void census(Catalogue& db,int workers) {
    std::vector<Chart> charts;
    std::unordered_map<SubsetKey,Family,SubsetKeyHash> families;
    families.reserve(1 << 16);
    std::vector<unsigned char> row(2*db.a);
    size_t unsupported=0;
    // A one-byte delimiter also represents an empty pair of injections.
    while (std::cin.get()!=EOF) {
        if (!std::cin.read(reinterpret_cast<char*>(row.data()),row.size()))
            throw std::runtime_error("truncated mixed chart");
        auto ch=db.decode(row.data());
        if (ch.ids.size()>20) {charts.emplace_back(); ++unsupported; continue;}
        subsets(ch.ids,db.limit,[&](const SubsetKey& k,unsigned){
            families[k].observe(ch.initial,db.b);
        });
        charts.push_back({std::move(ch.ids),std::move(ch.loads),ch.initial,{},{},{}});
    }
    std::atomic<size_t> cursor{0};
    std::exception_ptr failure;
    std::mutex lock;
    const int max_g = db.a + db.c - db.b;
    std::vector<uint64_t> totals(deep_relators ? 0 : charts.size());
    std::vector<std::vector<uint64_t>> totals_by_g(deep_relators ? charts.size() : 0);
    auto join=[&]{
        try {
            Slots slots;
            std::vector<int> both_slots;
            std::vector<Block> available;
            std::vector<Family*> used;
            for (;;) {
                size_t index=cursor.fetch_add(1);
                if (index>=charts.size()) break;
                const auto& ch=charts[index];
                if (ch.ids.empty()) {
                    if (deep_relators) totals_by_g[index].assign(size_t(max_g + 1), 0);
                    continue;
                }
                slots.clear();
                available.clear();
                used.clear();
                for (int id:ch.ids) slots.emplace_back(db.pool[id].x.size(),db.pool[id].y.size());
                // The map and pool are frozen. Build a family exactly once
                // on first demand, before publishing any pointers into it.
                subsets(ch.ids,db.limit,[&](const SubsetKey& k,unsigned mask) {
                    Family& fam=families.at(k);
                    fam.prepare(k,db);
                    used.push_back(&fam);
                    int j=k.len;
                    for (const auto& split_h : fam.histograms) {
                        if (!split_h.empty()) {
                            if (!deep_relators) available.push_back({mask, j, &split_h[0].second, nullptr});
                            else available.push_back({mask, j, nullptr, &split_h});
                        }
                        ++j;
                    }
                });
                if (!deep_relators) {
                    totals[index]=count(slots,available,db.b,ch.initial,
                                        db.two_cosets ? &ch.loads : nullptr,db.uniform_slots);
                } else {
                    both_slots.clear();
                    for (int id:ch.ids) both_slots.push_back(db.pool[id].both);
                    count_by_g(slots,both_slots,available,db.b,max_g,ch.initial,
                               db.two_cosets ? &ch.loads : nullptr,db.uniform_slots,
                               totals_by_g[index]);
                }
                for (Family* fam:used) fam->release();
            }
        } catch (...) {
            std::lock_guard<std::mutex> guard(lock);
            failure=std::current_exception();cursor=charts.size();
        }
    };
    std::vector<std::thread> threads;
    for (int i=1;i<workers;++i) threads.emplace_back(join);
    join();
    for (auto& t:threads) t.join();
    if (failure) std::rethrow_exception(failure);
    if (!deep_relators) {
        for (uint64_t total:totals) std::cout<<total<<'\n';
    } else {
        for (const auto& row_g : totals_by_g) {
            for (int g = 0; g <= max_g; ++g) {
                if (g) std::cout << ' ';
                std::cout << (g < int(row_g.size()) ? row_g[g] : 0);
            }
            std::cout << '\n';
        }
    }
    std::cerr<<"{\"profiles\":"<<db.pool.size()<<",\"block_sets\":"<<families.size()
             <<",\"component_limit\":20,\"over_limit_charts\":"<<unsupported;
    if (joint_relators) std::cerr<<",\"table_attempts\":"<<pairs::attempted()
                                <<",\"table_proofs\":"<<pairs::admitted();
    if (deep_relators) std::cerr<<",\"central_proofs\":"<<pairs::central_admitted();
    std::cerr<<"}\n";
}

// Membership uses individual edge deletions, independent of topology and
// forest counting. Input is a pair of local injections followed by (xs,ys).
static bool member(Catalogue& db,const unsigned char* row) {
    auto ch=db.decode(row);
    int m=int(ch.ids.size());
    if (m>20) return false;
    std::vector<Edge> edges;
    const auto* xs=row+2*db.a;
    const auto* ys=xs+db.b;
    Key next(db.n,-1),incoming(db.n,-1);
    for (int j=0;j<db.b;++j) {
        int s=xs[j],t=ys[j];
        if (s>=db.n || t>=db.n || ch.out[s]<0 || ch.in[t]<0 || next[s]>=0 || incoming[t]>=0)
            throw std::runtime_error("invalid type-2 pair");
        int v=t;
        while (next[v]>=0) v=next[v];
        if (v==s) return false;
        incoming[t]=s;next[s]=t;
        edges.push_back({ch.node[s],ch.node[t],ch.out[s],ch.in[t]});
    }
    auto components=[&](unsigned omit,bool core,const Key& bridges) {
        Key group(m);std::iota(group.begin(),group.end(),0);
        for (unsigned j=0;j<edges.size();++j) if (j!=omit && (!core || !bridges[j])) {
            auto e=edges[j];int a=group[e.from],b=group[e.to];
            if (a!=b) std::replace(group.begin(),group.end(),b,a);
        }
        return group;
    };
    Key bridge;
    int cyclic=0;
    for (unsigned j=0;j<edges.size();++j) {
        Key group=components(j,false,{});
        bool cut=group[edges[j].from]!=group[edges[j].to];
        bridge.push_back(cut);cyclic+=!cut;
    }
    if (!cyclic && !db.two_cosets) return false;
    Key groups=components(edges.size(),true,bridge);
    auto all=components(edges.size(),false,{});
    bool connected=std::all_of(all.begin(),all.end(),[&](int i){return i==all[0];});
    if (cyclic<=1 && connected && (!joint_relators || ch.initial.domain)) return false;
    Summary summary=ch.initial;
    std::vector<std::pair<std::pair<int,int>,Summary>> ordered;
    for (int root=0;root<m;++root) if (groups[root]==root) {
        Parts parts;
        Key index(m);
        for (int i=0;i<m;++i) if (groups[i]==root) {
            index[i]=int(parts.size());parts.push_back(&db.pool[ch.ids[i]]);
        }
        std::vector<Edge> block;
        for (unsigned j=0;j<edges.size();++j) if (!bridge[j] && groups[edges[j].from]==root) {
            auto e=edges[j];e.from=index[e.from];e.to=index[e.to];block.push_back(e);
        }
        if (int(block.size())>db.limit) return false;
        if (block.empty()) continue;
        std::sort(block.begin(),block.end(),[](Edge a,Edge b){
            return std::tie(a.from,a.to,a.u)<std::tie(b.from,b.to,b.u);
        });
        const int first=int(std::find(groups.begin(),groups.end(),root)-groups.begin());
        const Summary local=relations(parts,block);
        if (connected && cyclic==1 && parts[0]->owned(block[0],local.domain)) return false;
        ordered.push_back({{int(block.size()),first},local});
    }
    std::sort(ordered.begin(),ordered.end());
    for (const auto& item:ordered) summary=merge(summary,item.second);
    if (summary.modular && (connected || summary.x<0)) return true;
    if (!summary.domain) return false;
    if (cyclic && (connected || summary.x<0)) return true;
    if (!db.two_cosets || connected) return false;
    Key load(m);
    int pieces=0;
    for (int i=0;i<m;++i) {
        load[all[i]]+=ch.loads[i];
        pieces+=all[i]==i;
    }
    if (pieces!=2) return false;
    if (db.uniform_slots) return true;
    for (auto e:edges) --load[all[e.from]];
    const int w=2*(db.a+db.c-db.b)+db.c;
    return *std::max_element(load.begin(),load.end())>w;
}
} // namespace blocks

int main(int argc,char** argv) {
    try {
        if (argc!=7) return 2;
        std::ios::sync_with_stdio(false);std::cin.tie(nullptr);
        int a=std::stoi(argv[1]), b=std::stoi(argv[2]), c=std::stoi(argv[3]);
        int limit=std::stoi(argv[4]), threads=std::stoi(argv[5]);
        if (a<0 || b<0 || c<0 || a>100 || b>100 || c>100 || threads<1 || threads>128) return 2;
        blocks::Catalogue db(a,b,c,limit);
        const std::string mode(argv[6]);
        blocks::deep_relators=mode=="count6" || mode=="test6";
        blocks::joint_relators=blocks::deep_relators || mode=="count4" || mode=="test4";
        bool flow=mode=="count3" || mode=="test3" || blocks::joint_relators;
        db.two_cosets=flow || mode=="count2" || mode=="test2";
        db.uniform_slots=flow && a==b && b==c; // c odd checked on construction
        if (mode=="count" || mode=="count2" || mode=="count3" || mode=="count4" || mode=="count6")
            blocks::census(db,threads);
        else if (mode=="test" || mode=="test2" || mode=="test3" || mode=="test4" || mode=="test6") {
            std::vector<unsigned char> data(2*(a+b));
            if (data.empty()) return 2;
            while (std::cin.read(reinterpret_cast<char*>(data.data()),data.size()))
                std::cout.put(char(blocks::member(db,data.data())));
            if (std::cin.gcount()) return 2;
        } else return 2;
        std::cout.flush();
        return std::cin.bad() || !std::cout ? 2 : 0;
    } catch (const std::exception& error) {std::cerr<<error.what()<<'\n';return 1;}
}
