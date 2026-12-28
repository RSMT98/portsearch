// Untrusted finite search. Emit a sequence of checked branch instructions;
// a budget stop emits OPEN, never an exclusion. Local letter inverse is xor 1.
#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <deque>
#include <fstream>
#include <initializer_list>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
#include "tc_search.hpp"

namespace {
using Word = std::string;
using Rels = std::vector<Word>;
using std::size_t;
using std::min;
using Byte = unsigned char;
constexpr Byte empty=255;
constexpr int X=0, Y=1, W=2, Z=3;
constexpr size_t max_relations=255, max_word=4096;

// One layout per stream. The original queue and resume formats implicitly
// specify (3,3,3); all three formats use the same physical port order.
struct Layout {
    std::vector<Byte> type,selected,xy,src[2],dst[2];
    int first_four,depth;
    bool flow_bound,v2,yxz_bound,betti_w_bound;

    Layout(int a,int b,int c,bool flow=false,bool version2=false) {
        int outer=a+c-b, middle=2*outer-b;
        if (outer<0 || middle<0 || !(c&1)) throw std::runtime_error("invalid odd profile");
        flow_bound=(flow || version2) && 2*outer<=14;
        v2=version2;
        int sel=2*a+c;
        yxz_bound=version2 && (sel<14 || (b+c+middle)<14 || (sel==15 && 2*b>c));
        betti_w_bound=version2 && sel<=33;
        const int counts[]={outer,a,b,a,middle,c,outer};
        int begin[8]={};
        for (int t=0;t<7;++t) begin[t+1]=begin[t]+counts[t];
        if (begin[7]>empty) throw std::runtime_error("profile exceeds byte vertex range");
        for (int t=0;t<7;++t) type.insert(type.end(),counts[t],Byte(t));
        auto ports=[&](std::initializer_list<int> types) {
            std::vector<Byte> ids;
            for (int t:types) for (int i=begin[t];i<begin[t+1];++i) ids.push_back(Byte(i));
            return ids;
        };
        selected=ports({1,3,5});
        xy=ports({0,1,2,2,3,6});
        src[0]=ports({0,5,6}); dst[0]=ports({2,5});
        src[1]=ports({0,3,4}); dst[1]=ports({1,4,6});
        first_four=begin[4];
        depth=int(dst[0].size()+dst[1].size());
    }

    bool protect_xy() const {return selected.size()<14 || flow_bound;}
    bool protect_yxz() const {return yxz_bound;}
};
using Clock = std::chrono::steady_clock;
int maximum, effort, order, table_limit;
uint64_t nodes=0, splits[2]{}, terminals[8]{}, subs=0, work=0;

void add(Word& w, char c) {
    if (!w.empty() && w.back()==(c^1)) w.pop_back(); else w.push_back(c);
}
void append(Word& w, const Word& v) { for (char c : v) add(w,c); }
void subtract(Word& w, const Word& v) {
    for (auto j=v.rbegin();j!=v.rend();++j) add(w,*j^1);
}
Word inv(const Word& w) {
    Word r(w.rbegin(),w.rend());
    for (char& c:r) c^=1;
    return r;
}
Word normal(Word w) {
    size_t i=0,n=w.size();
    while (i<n && w[i]==(w[n-1]^1)) {++i;--n;}
    if (i) w=w.substr(i,n-i);
    if (w.size()<=1) { if (!w.empty()) w[0]&=~1; return w; }
    n=w.size();
    for (size_t j=1; j*2<=n; ++j) if (n%j==0 && !w.compare(0,n-j,w,j,n-j)) {
        w.resize(j);break;
    }
    Word best=w;
    for (int d=0;d<2;++d) {
        Word t=w+w;
        for (size_t j=0;j<w.size();++j) if (w[j]<=best[0] && t.compare(j,w.size(),best)<0)
            best.assign(t,j,w.size());
        if (!d) w=inv(w);
    }
    return best;
}
unsigned mask(const Word& w) {
    unsigned m=0;
    for (char a:w) m|=1u<<(a/2);
    return m;
}
int first(unsigned m) {return 2*__builtin_ctz(m);}
int rank(unsigned m) {return __builtin_popcount(m);}
unsigned singles(const Word& w) {
    unsigned seen=0,multiple=0;
    for (char c:w) {
        unsigned b=1u<<(c/2);
        multiple|=seen&b;seen|=b;
    }
    return seen&~multiple;
}
bool substitute(Word& v,const Word& w,int a,const Word& pos,const Word& neg) {
    size_t i=0;
    while (i<w.size() && (w[i]&~1)!=a) ++i;
    v.assign(w,0,i);
    for (;i<w.size();++i) {
        char c=w[i];
        if ((c&~1)==a) append(v,c==a?pos:neg); else add(v,c);
        // A reduced image cancels a prefix before growing, so the peak
        // during each append is attained at one of its two endpoints.
        if (v.size()>max_word) return false;
    }
    return true;
}
bool special(const Word& w, int a) {
    int count=0,s=0,m=0,n=0;
    for (char c:w) {
        int e=(c&1)?-1:1;
        if ((c&~1)==a) {s+=e; if (++count>2) return false;}
        else (count==1?m:n)+=e;
    }
    return count==2 && (s==0?min(abs(m),abs(n))==1:abs(m-n)<=2);
}
bool unequal_commensuration(const Word& w, int a) {
    int count=0,s=0,m=0,n=0;
    for (char c:w) {
        int e=(c&1)?-1:1;
        if ((c&~1)==a) {s+=e; if (++count>2) return false;}
        else (count==1?m:n)+=e;
    }
    return count==2 && s==0 && m!=0 && n!=0 && abs(m)!=abs(n);
}
// Bit 0: E013 solvable/domain shape; Bit 1: unequal-index commensuration.
unsigned shape_flags(const Word& w) {
    if (w.size()==1) return 1u;
    unsigned m=mask(w);
    if (rank(m)!=2) return 0u;
    static std::unordered_map<Word,unsigned> memo;
    auto found=memo.find(w);
    if (found!=memo.end()) return found->second;
    int a=first(m), b=first(m&(m-1));
    unsigned hit=(special(w,a)||special(w,b)) ? 1u : 0u;
    if (!hit && w.size()<=48) {
        bool moved=false;
        for (int j=0;j<4;++j) {
            int g=(j<2?a:b);
            Word v{char(g),char((j<2?b:a)^(j&1))};
            Word changed;
            if (!substitute(changed,w,g,v,inv(v))) continue;
            auto r=normal(std::move(changed));
            if (r.size()<w.size()) {hit=shape_flags(r);moved=true;break;}
        }
        if (!moved && (unequal_commensuration(w,a)||unequal_commensuration(w,b))) hit=2u;
    } else if (!hit && (unequal_commensuration(w,a)||unequal_commensuration(w,b))) hit=2u;
    if (memo.size()>=160000) memo.clear();
    memo.emplace(w,hit);
    return hit;
}
bool shape(const Word& w) { return (shape_flags(w)&1u)!=0; }

struct Step { int i=0,a=0,j=0,b=0,k=0; };
struct Hit { Word r; Step step; };
// Keep the shortest product of oriented relators, with enough information
// to replay without the heuristic. Opposite orientation of both is redundant.
Hit combine(const Word& u,const Word& v) {
    if (u.size()>56 || v.size()>56) return {};
    static std::unordered_map<Word,Hit> cache;
    Word key=u+char(63)+v;
    auto old=cache.find(key);
    if (old!=cache.end()) return old->second;
    int n=int(u.size()),m=int(v.size());
    Hit best;
    Word x=u+u;
    for (int d:{0,128}) {
        Word y=d?inv(v):v; y+=y;
        for (int i=0;i<n;++i) for (int j=0;j<m;++j) {
            if (x[i]!=y[j] || x[i+n-1]==y[j+m-1]) continue;
            int k=1;
            while (k<min(n,m) && x[i+k]==y[j+k]) ++k;
            if (2*k+1<min(n,m)) continue;
            Word r=x.substr(i+k,n-k);
            for (int s=j+m-1;s>=j+k;--s) add(r,y[s]^1);
            r=normal(std::move(r));
            if (r.empty() || r==u || r==v || r.size()>24) continue;
            if (best.r.empty() || r.size()<best.r.size()) best={std::move(r),{0,i,0,j+d,k}};
        }
    }
    if (cache.size()>=150000) cache.clear();
    cache.emplace(std::move(key),best);
    return best;
}

bool unique(const Rels& r,const Word& v) {return !v.empty() && std::find(r.begin(),r.end(),v)==r.end();}
struct State {
    const Layout& ports;
    std::vector<Word> h;
    std::array<Word,4> g;
    Rels rel;
    unsigned group=0,live=0;
    explicit State(const Layout& layout) : ports(layout),h(layout.type.size()) {}
    void update() {
        group=0;
        for (int s:ports.selected) group|=mask(h[s]);
    }
    void equation(int s,int l,int t) {
        Word w=h[s]; append(w,g[l]); subtract(w,h[t]);
        w=normal(std::move(w));
        if (unique(rel,w)) rel.push_back(std::move(w));
    }
    bool start(const Byte* row) {
        rel.clear();
        live=15;
        for (int i=0;i<4;++i) g[i].assign(1,char(2*i));
        std::array<Byte,4> adj[empty];
        for (size_t i=0;i<h.size();++i) adj[i].fill(empty);
        for (size_t j=0;j<ports.xy.size();++j) {
            int s=row[j],t=ports.xy[j],letter=j<ports.selected.size()?0:2;
            if (size_t(s)>=h.size() || !(ports.type[s]&1) || adj[s][letter]!=empty)
                throw std::runtime_error("invalid x/y source");
            adj[s][letter]=t; adj[t][letter^1]=s;
        }
        int components=0;
        Byte queue[empty];
        bool seen[empty]{};
        for (int start:ports.selected) if (!seen[start]) {
            // The replay alphabet has four marked and eight prefix pairs.
            if (components==9) return false;
            h[start].clear();
            if (components) {
                char prefix=char(6+2*components);
                live|=1u<<(prefix/2);
                h[start].push_back(prefix);
            }
            ++components; seen[start]=true; queue[0]=start;
            int end=1;
            for (int i=0;i<end;++i) for (int letter:{0,2,1,3}) {
                int s=queue[i], t=adj[s][letter];
                if (t==empty || seen[t]) continue;
                h[t]=h[s]; add(h[t],letter); queue[end++]=t; seen[t]=true;
            }
        }
        for (size_t i=0;i<ports.xy.size();++i)
            equation(row[i],i<ports.selected.size()?X:Y,ports.xy[i]);
        if (rel.size()+ports.depth>max_relations) return false;
        update();
        return true;
    }
    // Tietze elimination, or a Nielsen change of basis, is global. Apply to
    // both the pending matching equations and every original marked term.
    bool change(const State& from,int a,const Word& positive) {
        const auto negative=inv(positive);
        for (size_t i=0;i<h.size();++i) {
            if (!substitute(h[i],from.h[i],a,positive,negative) || h[i].size()>96) return false;
        }
        for (int i=0;i<4;++i) {
            if (!substitute(g[i],from.g[i],a,positive,negative) || g[i].size()>96) return false;
        }
        rel.clear();
        for (const auto& r:from.rel) {
            Word w;
            if (!substitute(w,r,a,positive,negative)) return false;
            w=normal(std::move(w));
            if (w.size()>100) return false;
            if (unique(rel,w)) rel.push_back(std::move(w));
        }
        live=from.live&~(1u<<(a/2));
        update();return true;
    }
    bool excluded_rank2(unsigned letters, const Word* extra=nullptr) const {
        if (rank(letters)<=1) return true;
        if (rank(letters)!=2) return false;
        bool has_mod=false, has_row=false, has_plane=false;
        int64_t ra=0, rb=0;
        const int low_g=first(letters);
        auto scan_word=[&](const Word& r)->bool {
            if (mask(r)&~letters) return false;
            unsigned fl=(r.size()==1) ? 1u : shape_flags(r);
            if (fl&1u) return true;
            if (!ports.v2) return false;
            if (fl&2u) has_mod=true;
            if (!has_plane) {
                int64_t ea=0, eb=0;
                for (char c:r) {
                    int s=(c&1)?-1:1;
                    if ((c&~1)==low_g) ea+=s; else eb+=s;
                }
                if (ea || eb) {
                    if (!has_row) { ra=ea; rb=eb; has_row=true; }
                    else if (ra*eb != rb*ea) has_plane=true;
                }
            }
            return has_mod && has_plane;
        };
        for (const auto& r:rel) if (scan_word(r)) return true;
        if (extra && scan_word(*extra)) return true;
        return false;
    }
    bool regular(const Word& r) const {return rank(group)==2 && !(mask(r)&~group) && shape(r);}
    bool regular_candidate(const Word& r) const {
        if (regular(r)) return true;
        return ports.v2 && rank(group)==2 && !(mask(r)&~group) && excluded_rank2(group,&r);
    }
    int terminal() const {
        if (excluded_rank2(group)) return 3;
        if ((ports.protect_xy() && (g[X].empty() || g[Y].empty())) ||
            g[W].empty() || g[Z].empty() || g[X]==g[Y]) return 5;
        Word yz=g[Y];append(yz,g[Z]); if (g[X]==yz) return 5;
        if (ports.protect_yxz()) { Word xz=g[X];append(xz,g[Z]); if (g[Y]==xz) return 5; }
        const Word* odd[empty];
        int n=0;
        for (int v:ports.selected) {
            int j=0;
            while(j<n && *odd[j]!=h[v]) ++j;
            if(j==n) odd[n++]=&h[v]; else odd[j]=odd[--n];
        }
        if(n<=5) return 4;
        if (rank(group)>2) {
            unsigned used=0; for(int j=0;j<n;++j) used|=mask(*odd[j]);
            if (excluded_rank2(used)) return 3;
        }
        if (n>=16) return 0;
        std::array<Word,10> d;
        d[1]=g[Y];d[2]=g[Z];d[3]=g[W];d[4]=g[X];append(d[4],g[W]);
        d[5]=g[Y];append(d[5],g[W]); d[6]=g[X];append(d[6],g[Z]);
        for(int i=3;i<6;++i) {d[i+4]=d[i];append(d[i+4],g[Z]);}
        for(int i=0;i<10;++i) for(int j=0;j<i;++j) if(d[i]==d[j]) {
            int count=0;
            for(int t=0;t<10;++t) {
                int prior=0; for(int p=0;p<t;++p) prior+=d[p]==d[t];
                count+=prior%2?-1:1;
            }
            return count+n<16 ? 4 : 0;
        }
        return 0;
    }
};

void emit(Word& proof,const Step& t) {
    for(int x:{10,t.i,t.a,t.j,t.b,t.k}) proof.push_back(char(x));
}
// Limit saturation independently of branching. Reuse an exact pair cache,
// and shrink words before trying longer consequences.
bool close(State& s,Word& proof,int limit) {
    auto& rel=s.rel;
    if (rank(s.group)!=2 || rel.size()<2) return false;
    size_t before=rel.size();
    std::array<Step,40> path;
    for (int n=0;n<limit && rel.size()<200;++n) {
        Hit best;
        for (size_t j=rel.size();j-->1;) for (size_t i=0;i<j;++i) {
            auto h=combine(rel[i],rel[j]);
            if (!unique(rel,h.r)) continue;
            h.step.i=i; h.step.j=j;
            if(s.regular_candidate(h.r)) {
                for(int k=0;k<n;++k) emit(proof,path[k]);
                emit(proof,h.step);proof.push_back(3);rel.resize(before);return true;
            }
            if(best.r.empty() || h.r.size()<best.r.size()) best=std::move(h);
        }
        if (best.r.empty()) break;
        path[n]=best.step;rel.push_back(std::move(best.r));
    }
    rel.resize(before);return false;
}

struct Matching {
    Byte forward[empty],source[empty];
    int count=0;
    void reset(size_t vertices,size_t targets) {
        std::fill_n(forward,vertices,empty);
        std::fill_n(source,targets,empty);
        count=0;
    }
    int end(int t) const {
        while (forward[t]!=empty) t=forward[t];
        return t;
    }
    void link(int t,int i,int s) {forward[s]=t;source[i]=s;++count;}
    void pop(int i) {forward[source[i]]=empty; source[i]=empty;--count;}
    void complete(State& s) const {
        int v=s.ports.first_four;
        for (int u:s.ports.src[0]) if (forward[u]==empty) {
            s.h[v]=s.h[u];append(s.h[v++],s.g[W]);
        }
    }
};

struct Search {
    const Layout& ports;
    // Branches share their parent's equations. Only a global substitution
    // needs independent word storage, reused across siblings and input rows.
    std::deque<State> scratch;
    size_t active=0;
    Matching match[2];
    Word proof;
    size_t local=0;
    explicit Search(const Layout& layout) : ports(layout) {}
    bool w_done() const {return size_t(match[0].count)==ports.dst[0].size();}
    void clear_four(State& s) const {
        for (size_t i=ports.first_four;i<s.h.size() && ports.type[i]==4;++i) s.h[i].clear();
    }
    void leaf(int op) {proof.push_back(char(op));++terminals[op];}
    // Pick a short definition for an extra generator. Once U is in two
    // generators preserve that basis for cheap re-use on adjacent leaves.
    bool eliminate(State& s,int& ri,int& g) {
        int best=10000;
        for(size_t i=0;i<s.rel.size();++i) {
            const Word& w=s.rel[i];
            unsigned once=singles(w);
            while(once) {
                int a=first(once);once&=once-1;
                if(rank(s.group)<=2 && (s.group&(1u<<(a/2)))) continue;
                // Prefer removing a component prefix to substituting a long
                // expression into every occurrence of a marked generator.
                int score=10*int(w.size())+(a<4?45:a<8?5:0);
                if(score<best) {best=score;ri=int(i);g=a;}
            }
        }
        return best<450;
    }
    // Reveal a Tietze definition hidden by the current basis. Unlike the
    // rank-two terminal this applies to any number of component prefixes.
    bool simplify(State& s,int layer,int passes,int remaining) {
        const size_t mark=proof.size(),before=s.rel.size();
        bool solved=false;
        // A successful simplification can continue branching. Leave room
        // for every remaining edge even if they all give distinct equations.
        for (int step=0;step<min(effort,12) && s.rel.size()<100 &&
             s.rel.size()+remaining<max_relations;++step) {
            Hit best;
            int cost=100000;
            for(size_t j=0;j<s.rel.size();++j) for(size_t i=0;i<j;++i) {
                Hit h=combine(s.rel[i],s.rel[j]);
                if (!unique(s.rel,h.r)) continue;
                h.step.i=i;h.step.j=j;
                if(s.regular_candidate(h.r)) {
                    emit(proof,h.step);leaf(3);s.rel.resize(before);return true;
                }
                unsigned possible=singles(h.r);
                if(rank(s.group)<=2) possible&=~s.group;
                int score=int(h.r.size())*10-(possible?30:0);
                if(score<cost) {cost=score;best=std::move(h);}
            }
            if (best.r.empty()) break;
            emit(proof,best.step);
            s.rel.push_back(std::move(best.r));
            int i,g;
            if (eliminate(s,i,g)) {
                walk(s,layer,true,passes+1);
                solved=true;break;
            }
        }
        s.rel.resize(before);
        if (!solved) proof.resize(mark);
        return solved;
    }
    bool character(const State& s) {
        if (!ports.v2) return false;
        __extension__ using Wide = __int128;
        auto wabs=[](Wide x){return x<0?-x:x;};
        auto wgcd=[&](Wide a,Wide b){
            a=wabs(a); b=wabs(b);
            while(b){Wide t=a%b;a=b;b=t;}
            return a;
        };
        constexpr Wide cap = Wide(1)<<54;
        std::array<int,12> cols{};
        std::array<int,12> pos_of; pos_of.fill(-1);
        int ncols=0;
        for (int idx=0;idx<12;++idx) if (s.live&(1u<<idx)) {
            pos_of[idx]=ncols;
            cols[ncols++]=idx;
        }
        if (!ncols) return false;
        std::vector<std::array<Wide,12>> mat;
        mat.reserve(s.rel.size());
        for (const auto& r:s.rel) {
            std::array<Wide,12> row{};
            bool any=false;
            for (char c:r) {
                int idx=static_cast<unsigned char>(c)>>1;
                if (idx>=12 || pos_of[idx]<0) return false;
                row[pos_of[idx]]+=(c&1)?-1:1;
            }
            for (int j=0;j<ncols;++j) if (row[j]) { any=true; break; }
            if (any) mat.push_back(row);
        }
        std::array<int,12> pivot_col{};
        std::array<bool,12> is_pivot{};
        int rank_r=0;
        for (int col=0;col<ncols && rank_r<int(mat.size());++col) {
            int sel=-1;
            for (int r=rank_r;r<int(mat.size());++r) if (mat[r][col]!=0) {
                if (sel<0 || wabs(mat[r][col])<wabs(mat[sel][col])) sel=r;
            }
            if (sel<0) continue;
            std::swap(mat[rank_r],mat[sel]);
            if (mat[rank_r][col]<0) for (int j=col;j<ncols;++j) mat[rank_r][j]=-mat[rank_r][j];
            const Wide pv=mat[rank_r][col];
            for (int r=0;r<int(mat.size());++r) if (r!=rank_r && mat[r][col]!=0) {
                const Wide f=mat[r][col], g=wgcd(pv,f);
                const Wide mp=pv/g, mf=f/g;
                Wide row_g=0;
                for (int j=0;j<ncols;++j) {
                    mat[r][j]=mat[r][j]*mp - mat[rank_r][j]*mf;
                    if (wabs(mat[r][j])>cap) return false;
                    row_g=wgcd(row_g,mat[r][j]);
                }
                if (row_g>1) for (int j=0;j<ncols;++j) mat[r][j]/=row_g;
                if (r<rank_r && mat[r][pivot_col[r]]<0)
                    for (int j=0;j<ncols;++j) mat[r][j]=-mat[r][j];
            }
            pivot_col[rank_r]=col;
            is_pivot[col]=true;
            ++rank_r;
        }
        if (rank_r==ncols) return false;
        Wide lcm_piv=1;
        for (int i=0;i<rank_r;++i) {
            Wide d=mat[i][pivot_col[i]];
            Wide g=wgcd(lcm_piv,d);
            if (lcm_piv/g > cap/wabs(d)) return false;
            lcm_piv=(lcm_piv/g)*d;
        }
        for (int free_c=0;free_c<ncols;++free_c) if (!is_pivot[free_c]) {
            std::array<Wide,12> local{};
            local[free_c]=lcm_piv;
            Wide g_all=lcm_piv;
            bool ok=true;
            for (int i=0;i<rank_r;++i) {
                Wide d=mat[i][pivot_col[i]];
                Wide val=-(lcm_piv/d)*mat[i][free_c];
                if (wabs(val)>cap) { ok=false; break; }
                local[pivot_col[i]]=val;
                g_all=wgcd(g_all,val);
            }
            if (!ok || g_all==0) continue;
            std::array<int64_t,12> vec{};
            int nz=0;
            for (int j=0;j<ncols;++j) if (local[j]!=0) {
                Wide v=local[j]/g_all;
                if (wabs(v)>Wide(std::numeric_limits<int32_t>::max())) { ok=false; break; }
                vec[cols[j]]=static_cast<int64_t>(v);
                ++nz;
            }
            if (!ok || !nz) continue;
            auto eval=[&](const Word& w)->int64_t {
                int64_t sum=0;
                for (char c:w) {
                    int idx=static_cast<unsigned char>(c)>>1;
                    sum+=(c&1)?-vec[idx]:vec[idx];
                }
                return sum;
            };
            for (const auto& r:s.rel) if (eval(r)!=0) { ok=false; break; }
            if (!ok) continue;
            int64_t cx=eval(s.g[X]), cy=eval(s.g[Y]), cw=eval(s.g[W]), cz=eval(s.g[Z]);
            if (cx!=0 || cy!=0 || cz!=0 || (ports.betti_w_bound && cw!=0)) {
                leaf(7);
                proof.push_back(char(nz));
                for (int idx=0;idx<12;++idx) if (vec[idx]!=0) {
                    proof.push_back(char(idx));
                    uint32_t raw=static_cast<uint32_t>(static_cast<int32_t>(vec[idx]));
                    for (int b=0;b<4;++b) proof.push_back(char((raw>>(8*b))&255u));
                }
                return true;
            }
        }
        return false;
    }
    bool table(const State& s) {
        Rels goals;
        goals.reserve(9);
        goals.insert(goals.end(),s.g.begin()+(ports.protect_xy()?X:W),s.g.end());
        Word a=s.g[X],b=a;
        subtract(a,s.g[Y]);subtract(b,s.g[Z]);subtract(b,s.g[Y]);
        goals.push_back(std::move(a));goals.push_back(std::move(b));
        if (ports.protect_yxz()) {
            Word c=s.g[Y]; subtract(c,s.g[Z]); subtract(c,s.g[X]);
            goals.push_back(std::move(c));
        }
        if (rank(s.group)==2)
            for(unsigned m=s.group;m;m&=m-1) goals.emplace_back(1,char(first(m)));
        auto packet=tc::propose(s.rel,goals,table_limit);
        if (packet.empty()) return false;
        leaf(6);proof+=packet;
        return true;
    }
    void walk(State& s,int layer,bool fresh,int passes=0) {
        ++nodes;
        int level=match[0].count+match[1].count;
        if(fresh) {
            int op=s.terminal(); if (op) {leaf(op);return;}
        } else if(!s.rel.empty() && (s.regular(s.rel.back()) ||
                  (ports.v2 && rank(s.group)==2 && !(mask(s.rel.back())&~s.group) &&
                   s.excluded_rank2(s.group)))) {
            leaf(3);return;
        }
        if (passes<9 && (fresh || rank(s.group)>2 || match[layer].count==1 ||
                         (!s.rel.empty() && (mask(s.rel.back())&~s.group)))) {
            int i=0,g=0;
            if(eliminate(s,i,g)) {
                auto& w=s.rel[i]; size_t p=0;
                while((w[p]&~1)!=g) ++p;
                Word value=w.substr(p+1);
                value.append(w,0,p);
                if(w[p]==g) value=inv(value);
                if (active==scratch.size()) scratch.emplace_back(ports);
                State& next=scratch[active];
                if(next.change(s,g,value)) {
                    proof.push_back(11);proof.push_back(i);proof.push_back(g);++subs;
                    ++active;walk(next,layer,true,passes+1);--active;return;
                }
            }
        }
        if (close(s,proof,effort)) {++terminals[3];return;}
        if (passes<7 && effort && rank(s.group)>2 && s.rel.size()>1 &&
            simplify(s,layer,passes,ports.depth-level)) return;
        if (level==ports.depth && character(s)) return;
        if (table_limit && table(s)) return;
        if (level>=maximum || local>=work) {leaf(0);return;}
        ++local;
        auto& m=match[layer];
        int choice=-1, best=100000000;
        const int size=int(ports.dst[layer].size());
        const int label=layer?Z:W;
        const bool mrv=!order && rank(s.group)==2 && !(mask(s.g[label])&~s.group);
        Word probe;
        for(int j=0;j<size;++j) if(m.source[j]==empty) {
            int v=ports.dst[layer][j];
            int score;
            if(order) score=(j+order)%size;
            else {
                int base_score=int(s.h[v].size())*10 + (ports.type[v]==(layer?4:5)?-5:0);
                if(mrv && !(mask(s.h[v])&~s.group)) {
                    int alive=0, forb=m.end(v);
                    for(int u:ports.src[layer]) if(m.forward[u]==empty && u!=forb) {
                        if(mask(s.h[u])&~s.group) { ++alive; continue; }
                        probe=s.h[u]; append(probe,s.g[label]); subtract(probe,s.h[v]);
                        probe=normal(std::move(probe));
                        if(probe.empty() || !s.regular_candidate(probe)) ++alive;
                    }
                    score=alive*10000 + base_score;
                    if(alive==0) {choice=j;break;}
                } else score=1000000 + base_score;
            }
            if(score<best) {best=score;choice=j;}
        }
        if(choice<0) throw std::runtime_error("no split");
        int t=ports.dst[layer][choice],forbidden=m.end(t);
        proof.push_back(1+layer);proof.push_back(t);++splits[layer];
        for(int u:ports.src[layer]) if(m.forward[u]==empty && u!=forbidden) {
            auto before=s.rel.size();
            s.equation(u,layer?Z:W,t);
            m.link(t,choice,u);
            bool finish=layer==0 && w_done();
            if (finish) m.complete(s);
            walk(s,finish?1:layer,false);
            if (finish) clear_four(s);
            s.rel.resize(before);m.pop(choice);
        }
    }
    void fixed(State& s,int l,const Byte* row,bool supported) {
        const auto& src=ports.src[l];
        for(size_t i=0;i<ports.dst[l].size();++i) if(row[i]!=empty) {
            int u=row[i],t=ports.dst[l][i];
            if ((l && !w_done()) || std::find(src.begin(),src.end(),u)==src.end() ||
                match[l].forward[u]!=empty || match[l].end(t)==u)
                throw std::runtime_error("invalid matching");
            match[l].link(t,i,u);
            if (supported) s.equation(u,l?Z:W,t);
        }
    }
    void root(State& s,const Byte* row,bool resume,bool supported) {
        local=0;proof.clear();
        const auto before=s.rel.size();
        for (int l=0;l<2;++l) match[l].reset(s.h.size(),ports.dst[l].size());
        if (row) fixed(s,0,row,supported);
        if (supported && w_done()) match[0].complete(s);
        if (resume) fixed(s,1,row+ports.dst[0].size(),supported);
        if (supported) walk(s,w_done(),true);
        else {++nodes;leaf(0);}
        if (supported && w_done()) clear_four(s);
        s.rel.resize(before);
        std::cout<<proof;
    }
};
void read(std::istream& f,unsigned char* p,int n) {
    if (!f.read(reinterpret_cast<char*>(p),n)) throw std::runtime_error("short task");
}
} // namespace
int main(int argc,char** argv) {
    try {
        if(argc!=8) throw std::runtime_error("tasks max-depth overlaps order work table-rows queue|resume|profile|profile-flow|profile-v2");
        std::ios::sync_with_stdio(false);
        std::ifstream input(argv[1],std::ios::binary);
        if(!input) throw std::runtime_error("missing tasks");
        maximum=std::stoi(argv[2]);effort=std::stoi(argv[3]);order=std::stoi(argv[4]);work=std::stoull(argv[5]);
        const std::string mode=argv[7];
        const bool v2=mode=="profile-v2";
        bool profile=v2 || mode=="profile" || mode=="profile-flow",resume=profile || mode=="resume";
        if (!resume && mode!="queue") throw std::runtime_error("invalid task mode");
        Byte header[3]={3,3,3};
        if (profile) read(input,header,3);
        const Layout ports(header[0],header[1],header[2],mode=="profile-flow",v2);
        if(maximum<0 || maximum>ports.depth || effort<0 || effort>40 || order<0 || order>(profile?255:9)) return 2;
        table_limit=std::stoi(argv[6]);
        if (table_limit<0 || table_limit>65535) return 2;
        State base(ports);
        Search run(ports);
        std::vector<Byte> xyrow(ports.xy.size()),previous,slots(ports.depth);
        bool supported=false;
        auto begin=Clock::now(); uint64_t roots=0;
        while(input.peek()!=EOF) {
            read(input,xyrow.data(),xyrow.size());
            if (xyrow!=previous) {
                supported=base.start(xyrow.data());
                if (previous.empty()) previous.resize(xyrow.size());
                previous.swap(xyrow);
            }
            int kind=resume?2:input.get(), num=1;
            if(kind==1) {
                Byte count[2];read(input,count,2);num=count[0]+256*count[1];
                if (!num) throw std::runtime_error("empty w list");
            } else if (!resume && kind!=0) throw std::runtime_error("invalid task kind");
            for(int i=0;i<num;++i) {
                ++roots;
                if (kind) read(input,slots.data(),resume?ports.depth:ports.dst[0].size());
                run.root(base,kind?slots.data():nullptr,resume,supported);
            }
        }
        if (input.bad()) throw std::runtime_error("task read error");
        std::cout.flush();
        std::cerr<<"{\"seconds\":"<<std::chrono::duration<double>(Clock::now()-begin).count()
                 <<",\"roots\":"<<roots<<",\"nodes\":"<<nodes<<",\"w_splits\":"<<splits[0]
                 <<",\"z_splits\":"<<splits[1]<<",\"changes\":"<<subs<<",\"regular\":"<<terminals[3]
                 <<",\"table\":"<<terminals[6]<<",\"character\":"<<terminals[7]
                 <<",\"support\":"<<terminals[4]<<",\"protected\":"<<terminals[5]<<",\"open\":"<<terminals[0]<<"}\n";
        return std::cout?0:1;
    } catch(const std::exception& e) {std::cerr<<e.what()<<'\n';return 1;}
}
