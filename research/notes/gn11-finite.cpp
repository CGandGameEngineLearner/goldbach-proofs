// Direct finite check for the two signed GN11 inequalities.
// This separate computation does not enter the Lean proof.
// Build with a C++17 compiler, e.g. g++ -O3 -std=c++17 -pthread gn11-finite.cpp
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <thread>
#include <vector>

static int addmod(int x, int y, int p) {
    const int z = x + y;
    return z >= p ? z-p : z;
}

// Count y for every residue r = y^2. Cubic values are computed by three
// successive forward differences. All additions have operands below q.
static int trace(int q, std::vector<unsigned char>& count) {
    count.assign(q,0);
    int sq = 0, dsq = 1;
    for (int i=0; i<q; ++i) {
        ++count[sq];
        sq = addmod(sq,dsq,q);
        dsq = addmod(dsq,2,q);
    }
    int v = 1, dv = 2, ddv = 6, points = 0;
    for (int i=0; i<q; ++i) {
        points += count[v];
        v = addmod(v,dv,q);
        dv = addmod(dv,ddv,q);
        ddv = addmod(ddv,6,q);
    }
    return q - points;
}

int main(int argc, char** argv) {
    constexpr int low = 16384;
    const int limit = argc>1 ? std::atoi(argv[1]) : 1048576;
    const int jobs = argc>2 ? std::atoi(argv[2]) : 2;
    if (limit < low || limit > 4194304 || limit%2 || jobs<1 || jobs>16) return 2;
    std::vector<unsigned char> prime(limit+1,1);
    prime[0] = prime[1] = 0;
    for (int p=2; p*p<=limit; ++p)
        if (prime[p]) for (int j=p*p; j<=limit; j+=p) prime[j] = 0;
    std::vector<int> primes;
    for (int p=3; p<=limit; ++p) if (prime[p]) primes.push_back(p);

    std::vector<int> tr(limit+1);
    std::atomic<std::size_t> ix{0};
    auto job = [&]() {
        std::vector<unsigned char> count;
        for (;;) {
            const auto i = ix.fetch_add(1);
            if (i >= primes.size()) return;
            const int q = primes[i];
            if (q > low/2) tr[q] = trace(q,count);
        }
    };
    std::vector<std::thread> workers;
    for (int i=0; i<jobs; ++i) workers.emplace_back(job);
    for (auto& w : workers) w.join();

    int failed = 0;
    for (int s : {1,-1}) {
        std::vector<int> hist(limit+1);
        auto good = [&](int q) {
            const std::int64_t t = s * tr[q];
            return t>0 && t*t>q;
        };
        for (int q : primes) {
            if (q <= low/2 || !good(q)) continue;
            for (int p : primes) {
                if (p>=q || p+q>limit) break;
                ++hist[p+q];
            }
        }
        int missing = 0, worst = low;
        for (int n=low; n<=limit; n+=2) {
            if (!hist[n]) ++missing;
            if (hist[n] < hist[worst]) worst = n;
        }
        std::printf("sign=%d max=%d evens=%d missing=%d min=%d first=%d\n",
                    s,limit,(limit-low)/2+1,missing,hist[worst],worst);
        int listed = 0;
        std::printf("q for the first minimizer");
        for (int q=worst/2+1; q<=worst-3; ++q)
            if (prime[q] && prime[worst-q] && good(q)) {
                std::printf(" %d",q);
                ++listed;
            }
        std::puts("");
        if (listed != hist[worst] || missing != 0) failed = 1;
    }
    return failed;
}
