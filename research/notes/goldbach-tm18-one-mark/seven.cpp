// C++17. Exact necessary conditions for SevenBlank. See Seven.md.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>

namespace {
using Word = std::uint64_t;
constexpr int O = 14, P = 15, halt = -1, unknown = -2;
constexpr int zero = 24; // coordinates -24 through 39
constexpr int samples = 7;
constexpr Word bit(int i) { return Word{1} << i; }
constexpr Word segment(int lo, int hi) { return bit(zero+hi+1) - bit(zero+lo); }
constexpr Word pair_tape(int p, int q) {
    return segment(0,p) | segment(p+2,p+q+2);
}
constexpr int state(int a) { return a / 4; }
constexpr int shift(int a) { return (a & 2) ? 1 : -1; }
constexpr Word write(Word t, int h, int a) { return (a & 1) ? t | bit(h) : t & ~bit(h); }

struct Test {
    int start, head;
    Word tape, target, guard[2];
};

Test sample(int w, int k, int x, int z) {
    int p = k==0 ? 2*x : k==1 ? z : x;
    int q = k==1 ? 2*x : z;
    Test g{};
    g.start = k==2 ? O : 2;
    g.head = zero + (k==0 ? x+2 : x+z+4);
    g.tape = segment(1,p) | segment(p+(k==0 ? 2 : 3),p+q+2);
    if (k!=0 && w) g.tape |= bit(zero+p+1);
    if (k==2 && w) g.tape |= bit(zero+p+q+3);
    g.target = k==2 ? pair_tape(p+q,2) : pair_tape(p-1,q+1);
    for (int t : {0,1}) {
        Word mask = bit(zero+(k==1 ? p+3 : 2));
        if (k==0 && x==4) mask |= bit(zero+x+3);
        if (k==1 && x==3) mask |= bit(zero+p+x+5);
        if (k!=2 || z==3) mask |= bit(zero+(k==1 ? t+1 : p+3));
        g.guard[t] = mask;
    }
    return g;
}

struct Node {
    Word tape;
    int head, row, incoming;
};

struct Search {
    int table[36];
    Test test[samples];
    std::uint64_t splits = 0, survivors = 0;
    explicit Search(int w) {
        const std::string rule[] = {
            "1RA1RK","0LM0RB","0RN???",w ? "1RO0RB" : "0RO0RB","---1RD","0RF1LM",
            "0LG1LH","0LH0LI","0RA1RL","???1RE","1RC1RD","0RL1RF",
            "1LG1RB","0RN0RB","???0RJ","??????","??????","??????"
        };
        for (int i=0; i<36; ++i) {
            auto a = rule[i/2].substr(3*(i%2),3);
            table[i] = a=="???" ? unknown : a=="---" ? halt :
                4*(a[2]-'A') + 2*(a[1]=='R') + (a[0]=='1');
        }
        test[0] = sample(w,0,2,2);
        test[1] = sample(w,0,3,2);
        test[2] = sample(w,0,4,2);
        test[3] = sample(w,1,2,2);
        test[4] = sample(w,1,3,2);
        test[5] = sample(w,2,2,2);
        test[6] = sample(w,2,2,3);
    }

    std::string describe() const {
        std::string out;
        for (int k=0; k<36; ++k) {
            if (k && k%2==0) out+=' ';
            int a=table[k];
            if (a<0) out+=a==halt ? "---" : "???";
            else {
                out+=char('0'+(a&1));
                out+=shift(a)>0 ? 'R' : 'L';
                out+=char('A'+state(a));
            }
        }
        return out;
    }

    // Keep the interval between two guarded cells. A return from the
    // exterior is allowed in ANY state obeying the crossing constraint.
    bool interval(const Test &g, int end, int L, int R) const {
        if (L>=R || zero+end>=L || !(g.guard[end]&bit(L)) || !(g.guard[end]&bit(R)))
            std::abort();
        Word mask = bit(R+1)-bit(L);
        Word goal = (g.target<<end)&mask;
        Node todo[96];
        int n=0;
        auto append = [&](Word f, int h, int s, int d) {
            for (int j=0; j<n; ++j) {
                auto a=todo[j];
                if (a.tape==f && a.head==h && a.row==s && a.incoming==d) return true;
            }
            if (n==96) return false;
            todo[n++]={f,h,s,d};
            return true;
        };
        auto enter = [&](Word f, int h, int d) {
            for (int s=0; s<18; ++s) {
                int a = table[2*s+int((f>>h)&1)];
                if (a==unknown) {
                    if (!append(f|bit(h),h+d,s,d) || !append(f&~bit(h),h+d,s,d)) return false;
                } else if (a>=0 && state(a)==s && shift(a)==d) {
                    if (!append(write(f,h,a),h+d,s,d)) return false;
                }
            }
            return true;
        };
        Word f = g.tape&mask;
        if (g.head<L) {
            if (f==goal || !enter(f,L,1)) return true;
        } else if (g.head>R) {
            if (!enter(f,R,-1)) return true;
        } else append(f,g.head,g.start,0);
        for (int i=0; i<n; ++i) {
            auto [v,h,s,d]=todo[i];
            int a=table[2*s+int((v>>h)&1)];
            if (a==unknown) return true;
            if (a==halt) continue;
            if ((g.guard[end]&bit(h)) && (shift(a)!=d || state(a)!=s)) continue;
            v=write(v,h,a);
            h+=shift(a);
            if (h<L) {
                if (v==goal || !enter(v,L,1)) return true;
            } else if (h>R) {
                if (!enter(v,R,-1)) return true;
            } else if (!append(v,h,state(a),shift(a))) return true;
        }
        return false;
    }

    bool intervals(const Test &g) const {
        for (int t : {0,1}) {
            int l=zero+1, r=zero+14;
            while (l<=r && !(g.guard[t]&bit(l))) ++l;
            while (r>l && !(g.guard[t]&bit(r))) --r;
            if (l>=r) return true;
            if (!interval(g,t,l,r)) continue;
            int mid=l+1;
            while (mid<r && !(g.guard[t]&bit(mid))) ++mid;
            if (mid==r || (interval(g,t,l,mid) && interval(g,t,mid,r))) return true;
        }
        return false;
    }

    static constexpr int keep=-1, fail=-2;
    static constexpr int maxSteps=48;
    // Return a missing cell to split on, a rejection, or keep (including timeouts).
    int trace(const Test &g, bool blank=false) const {
        int s=g.start, h=g.head, d=0, ends=3;
        Word v=g.tape;
        struct Previous { Word tape; int head, link; };
        Previous history[maxSteps];
        int last[18];
        std::fill(last,last+18,-1);
        for (int n=0; n<maxSteps; ++n) {
            if (h<1 || h>56) return keep;
            if (s==O) {
                if (blank && ((v>>h)&127)==119) return keep;
                if (!blank && (h==zero || h==zero+1) && (ends&(1<<(h-zero))) &&
                    v==(g.target<<(h-zero))) return keep;
            }
            int key=2*s+int((v>>h)&1);
            int a=table[key];
            if (a==unknown) return key;
            if (a==halt) return fail;
            for (int j=last[s]; j>=0; j=history[j].link) {
                auto old=history[j];
                int delta=h-old.head;
                if (!delta) {
                    if (old.tape==v) return fail;
                    continue;
                }
                int lo=old.head, hi=old.head;
                for (int u=j+1; u<n; ++u) {
                    lo=std::min(lo,history[u].head);
                    hi=std::max(hi,history[u].head);
                }
                if (delta>0 && (blank || lo>zero+1)) {
                    if ((v>>(lo+delta))==(old.tape>>lo)) return fail;
                }
                if (delta<0 && (blank || hi<zero)) {
                    int b=63-hi-(blank ? 6 : 0);
                    if ((v<<(b-delta))==(old.tape<<b)) return fail;
                }
            }
            history[n]={v,h,last[s]};
            last[s]=n;
            if (!blank && (state(a)!=s || d!=shift(a))) {
                for (int t : {0,1}) if (g.guard[t]&bit(h)) ends&=~(1<<t);
                if (!ends) return fail;
            }
            v=write(v,h,a);
            s=state(a);
            d=shift(a);
            h+=d;
        }
        return keep;
    }

    bool entry() const {
        for (int s=0; s<18; ++s)
            if (trace({s,zero,0,0,{0,0}},true)!=fail) return true;
        return false;
    }

    // Exact predecessors for both possible end positions. Only the
    // intersection of the two guard masks is needed for this test.
    bool backwards(const Test &g) const {
        Node todo[160]={{g.target,zero,O,0},{g.target<<1,zero+1,O,0}};
        int n=2;
        for (int j=0; j<n; ++j) {
            auto [v,h,s,dir]=todo[j];
            if (h<=1 || h>=62 || (s==g.start && h==g.head && v==g.tape)) return true;
            for (int k=0; k<36; ++k) {
                int a=table[k];
                if (a==unknown) return true;
                if (a==halt || state(a)!=s) continue;
                int prev=h-shift(a);
                if (int((v>>prev)&1)!=(a&1)) continue;
                if ((g.guard[0]&g.guard[1]&bit(prev)) && k/2!=s) continue;
                Word f=write(v,prev,k);
                bool seen=false;
                for (int i=0; i<n; ++i) {
                    auto old=todo[i];
                    if (old.head==prev && old.row==k/2 && old.tape==f) {seen=true;break;}
                }
                if (!seen) {
                    if (n==160) return true;
                    todo[n++]={f,prev,k/2,0};
                }
            }
        }
        return false;
    }

    // A first crossing of coordinate 2 on the left-composite path
    // reads 1, goes left and keeps its state.
    bool left() const {
        for (int s=0; s<18; ++s) {
            int a=table[2*s+1];
            if (a==unknown || (a>=0 && state(a)==s && shift(a)==-1)) return true;
        }
        return false;
    }

    // The first free cell is always C1. In main each choice is shared by
    // 18 jobs. Split the NEXT set of actions by (a+1) modulo 18.
    void visit(int fresh, int step, int slice=-1) {
        if (!left()) return;
        int split=-1;
        for (int i : {2,6,4,3,0,1,5}) {
            int result=trace(test[i]);
            if (result==fail) return;
            if (result>=0 && split<0) split=result;
        }
        if (step>=4) {
            for (int i : {6,4,2,3,0,1}) if (!intervals(test[i])) return;
        }
        const bool read = split>=0;
        if (step==9 || split<0) {
            if (!entry()) return;
            if (step==9) {
                for (int a : table) if (a==unknown) std::abort();
                for (int i : {2,6,4,3,0,1,5}) if (!backwards(test[i])) return;
                ++survivors;
                #ifdef _OPENMP
                #pragma omp critical
                #endif
                std::cout<<describe()<<'\n';
                return;
            }
            for (int i : {28,18,30,31,32,33,34,35,5})
                if (table[i]==unknown) {split=i;break;}
        }
        if (split<0 || table[split]!=unknown) std::abort();
        if (slice<=0) ++splits;
        // A split forced by a visit can't be a missing action. Splitting
        // on an unvisited cell happens only after all trace tests above.
        // Expose a row first if the split itself lies in an unused row.
        int first=std::max(fresh,split/2+1);
        for (int a=read ? 0 : -1; a<4*std::min(first+1,18); ++a) {
            if (slice>=0 && (a+1)%18!=slice) continue;
            table[split]=a;
            visit(first+(a>=0 && state(a)==first),step+1);
        }
        table[split]=unknown;
    }
};
} // namespace

int main() {
    for (int w : {0,1}) {
        std::uint64_t splits=0,survivors=0;
        #ifdef _OPENMP
        #pragma omp parallel for schedule(dynamic,1) reduction(+:splits,survivors)
        #endif
        for (int task=0; task<64*18; ++task) {
            int first=task%64, slice=task/64;
            Search job(w);
            job.table[5]=first;
            job.visit(P+(state(first)==P),1,slice);
            splits+=job.splits;
            survivors+=job.survivors;
        }
        std::cerr<<"w="<<w<<" splits="<<splits<<" survivors="<<survivors<<std::endl;
    }
    std::cout.flush();
    return std::cout ? 0 : 1;
}
