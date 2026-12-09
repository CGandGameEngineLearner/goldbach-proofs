// x2indep.c -- independent cross-check implementation.
// Quantity: for each modulus q in QS, over coprime classes a (gcd(a,q)=1),
//   ratio(x) = |phi(q)*psi(x;q,a) - x| / (phi(q)*sqrt(x)),   psi = sum_{n<=x, n=a mod q} Lambda(n)
// reported as the maximum over 1<=x<=limit, plus the argmax residue and argmax n.
//
// Design (deliberately unlike x2full4.c):
//   * single threaded, no OpenMP, no bitsets: plain byte array over ALL integers of the block
//     (composite -> 1, so every unmarked n>=2 is prime);
//   * plain running sums per class (no Kahan, no jump list), accumulated in long double;
//   * block by block: sieve block, collect every prime power in the block together with log p,
//     sort them by n with insertion sort, then walk them ascending;
//   * primes up to sqrt(limit) by a plain Eratosthenes over the whole range;
//   * class index via n % q (64-bit integer modulo), no reciprocal tricks.
// Build: gcc -O2 -o x2indep.exe x2indep.c

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#define NQ 21
#define QMAX 105

static const uint64_t QS[NQ] = {12, 20, 24, 28, 36, 40, 44, 48, 52, 56, 60,
                                68, 72, 76, 80, 84, 88, 92, 96, 100, 104};
static const uint64_t PHI_CHECK[NQ] = {4, 8, 8, 12, 12, 16, 20, 16, 24, 24, 16,
                                      32, 24, 36, 32, 24, 40, 44, 32, 40, 48};

typedef struct {
    uint64_t n;
    long double lam;
} PP;

static long double sums[NQ][QMAX];
static long double best_r[NQ][QMAX];
static uint64_t best_n[NQ][QMAX];
static int cop[NQ][QMAX];

static double now_sec(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

int main(int argc, char **argv) {
    uint64_t limit = 10000000000ULL;
    uint64_t block = 1ULL << 23;
    const char *outpath = "x2indep.log";
    int eval_all = 0;

    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-l")) limit = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-b")) block = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-o")) outpath = argv[++i];
        else if (!strcmp(argv[i], "-A")) eval_all = 1;
        else { fprintf(stderr, "unknown arg %s\n", argv[i]); return 1; }
    }
    if (limit < 2) { fprintf(stderr, "limit too small\n"); return 1; }
    if (block < 1024) block = 1024;

    // ---- phi by counting reduced residues; assert the expected table ----
    uint64_t phi[NQ];
    for (int qi = 0; qi < NQ; qi++) {
        uint64_t q = QS[qi], c = 0;
        for (uint64_t a = 1; a < q; a++) if (gcd64(a, q) == 1) c++;
        phi[qi] = c;
        if (c != PHI_CHECK[qi]) {
            fprintf(stderr, "phi mismatch q=%llu computed=%llu expected=%llu\n",
                    (unsigned long long)q, (unsigned long long)c,
                    (unsigned long long)PHI_CHECK[qi]);
            return 2;
        }
        for (uint64_t a = 0; a < q; a++) cop[qi][a] = (gcd64(a, q) == 1);
    }

    // ---- primes up to sqrt(limit) ----
    uint64_t root = (uint64_t)sqrtl((long double)limit) + 2;
    unsigned char *smallcomp = (unsigned char *)calloc((size_t)root + 1, 1);
    if (!smallcomp) { fprintf(stderr, "oom small\n"); return 1; }
    for (uint64_t i = 2; i * i <= root; i++)
        if (!smallcomp[i])
            for (uint64_t j = i * i; j <= root; j += i) smallcomp[j] = 1;
    size_t np = 0;
    for (uint64_t i = 2; i <= root; i++) if (!smallcomp[i]) np++;
    uint64_t *primes = (uint64_t *)malloc(np * sizeof(uint64_t));
    if (!primes) { fprintf(stderr, "oom primes\n"); return 1; }
    size_t k = 0;
    for (uint64_t i = 2; i <= root; i++) if (!smallcomp[i]) primes[k++] = i;
    free(smallcomp);

    unsigned char *comp = (unsigned char *)malloc((size_t)block);
    size_t cap = (size_t)(block / 2) + 4096;
    PP *pp = (PP *)malloc(cap * sizeof(PP));
    if (!comp || !pp) { fprintf(stderr, "oom block\n"); return 1; }

    for (int qi = 0; qi < NQ; qi++)
        for (uint64_t a = 0; a < QS[qi]; a++) { sums[qi][a] = 0.0L; best_r[qi][a] = -1.0L; best_n[qi][a] = 0; }

    FILE *out = fopen(outpath, "w");
    if (!out) { fprintf(stderr, "cannot open %s\n", outpath); return 1; }

    double t0 = now_sec();
    fprintf(out, "START program=x2indep limit=%llu block=%llu small_primes=%zu eval_all=%d\n",
            (unsigned long long)limit, (unsigned long long)block, np, eval_all);
    fflush(out);

    for (uint64_t lo = 2; lo <= limit; lo += block) {
        uint64_t hi = lo + block - 1;
        if (hi > limit) hi = limit;
        size_t len = (size_t)(hi - lo + 1);

        // 1. mark composites in [lo,hi] (byte per integer, all residues)
        memset(comp, 0, len);
        for (size_t ip = 0; ip < np; ip++) {
            uint64_t p = primes[ip];
            if (p * p > hi) break;
            uint64_t start = ((lo + p - 1) / p) * p;
            if (start < p * p) start = p * p;
            if (start > hi) continue;
            for (uint64_t m = start; m <= hi; m += p) comp[m - lo] = 1;
        }

        // 2. collect all prime powers of the block
        size_t cnt = 0;
        // 2a. primes of the block, straight from the byte array (Lambda(p) = log p)
        for (uint64_t n = lo; n <= hi; n++) {
            if (comp[n - lo]) continue;      // unmarked n >= 2 is prime
            if (cnt == cap) {
                cap *= 2;
                pp = (PP *)realloc(pp, cap * sizeof(PP));
                if (!pp) { fprintf(stderr, "oom grow\n"); return 1; }
            }
            pp[cnt].n = n;
            pp[cnt].lam = logl((long double)n);
            cnt++;
        }
        // 2b. higher powers p^2, p^3, ... of every prime p <= sqrt(hi); their base
        //     prime usually lies below the block, so they must come from the prime list
        for (size_t ip = 0; ip < np; ip++) {
            uint64_t p = primes[ip];
            if (p * p > hi) break;
            long double lg = logl((long double)p);
            uint64_t pk = p * p;
            for (;;) {
                if (pk >= lo) {
                    if (cnt == cap) {
                        cap *= 2;
                        pp = (PP *)realloc(pp, cap * sizeof(PP));
                        if (!pp) { fprintf(stderr, "oom grow\n"); return 1; }
                    }
                    pp[cnt].n = pk;
                    pp[cnt].lam = lg;
                    cnt++;
                }
                if (pk > hi / p) break;
                pk *= p;
            }
        }

        // 3. order by n (insertion sort; the list is nearly sorted already)
        for (size_t i = 1; i < cnt; i++) {
            PP key = pp[i];
            size_t j = i;
            while (j > 0 && pp[j - 1].n > key.n) { pp[j] = pp[j - 1]; j--; }
            pp[j] = key;
        }

        // 4. accumulate Lambda and take the max ratio
        for (size_t i = 0; i < cnt; i++) {
            uint64_t n = pp[i].n;
            long double lg = pp[i].lam;
            long double sq = sqrtl((long double)n);
            for (int qi = 0; qi < NQ; qi++) {
                uint64_t q = QS[qi];
                uint64_t a = n % q;
                if (cop[qi][a]) sums[qi][a] += lg;
                if (eval_all) {
                    long double ph = (long double)phi[qi];
                    for (uint64_t c = 0; c < q; c++) {
                        if (!cop[qi][c]) continue;
                        long double d = ph * sums[qi][c] - (long double)n;
                        if (d < 0.0L) d = -d;
                        long double r = d / (ph * sq);
                        if (r > best_r[qi][c]) { best_r[qi][c] = r; best_n[qi][c] = n; }
                    }
                } else if (cop[qi][a]) {
                    long double ph = (long double)phi[qi];
                    long double d = ph * sums[qi][a] - (long double)n;
                    if (d < 0.0L) d = -d;
                    long double r = d / (ph * sq);
                    if (r > best_r[qi][a]) { best_r[qi][a] = r; best_n[qi][a] = n; }
                }
            }
        }
    }

    double t1 = now_sec();
    double el = t1 - t0;
    fprintf(out, "DONE limit=%llu time=%.2f speed=%.4e/s\n",
            (unsigned long long)limit, el, (double)limit / el);

    for (int qi = 0; qi < NQ; qi++) {
        long double best = -1.0L;
        uint64_t ba = 0;
        for (uint64_t c = 0; c < QS[qi]; c++)
            if (cop[qi][c] && best_r[qi][c] > best) { best = best_r[qi][c]; ba = c; }
        fprintf(out, "QRESULT q=%llu phi=%llu maxr=%.9f class=%llu argn=%llu\n",
                (unsigned long long)QS[qi], (unsigned long long)phi[qi], (double)best,
                (unsigned long long)ba, (unsigned long long)best_n[qi][ba]);
    }
    fflush(out);
    fclose(out);

    printf("x2indep limit=%llu time=%.2fs speed=%.4e/s\n",
           (unsigned long long)limit, el, (double)limit / el);
    free(comp); free(pp); free(primes);
    return 0;
}
