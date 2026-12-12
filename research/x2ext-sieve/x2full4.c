// x2full4.c — robust segmented sieve for sum_{n<=x} Lambda(n) vs x/phi(q) over CP classes.
// Hardened vs x2full3: atomic checkpoints (tmp+MoveFileEx), progress %/ETA heartbeats,
// checkpoint/limit consistency guard, fwrite error detection, resume size validation.
// Build: gcc -O3 -march=native -funroll-loops -fopenmp -o x2full4.exe x2full4.c
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <omp.h>

#define NQ 21
static const uint64_t QS[NQ] = {12,20,24,28,36,40,44,48,52,56,60,68,72,76,80,84,88,92,96,100,104};
#define CMAX 105
static const double C_BOUND = 1.745;

#ifndef MOVEFILE_REPLACE_EXISTING
#define MOVEFILE_REPLACE_EXISTING 0x1
#endif
__declspec(dllimport) int __stdcall MoveFileExA(const char *lpExistingFileName,
                                                const char *lpNewFileName,
                                                unsigned long dwFlags);

static double now_sec(void) {
    struct timespec ts; timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}
static uint64_t gcd64(uint64_t a, uint64_t b) { while (b) { uint64_t t = a % b; a = b; b = t; } return a; }

typedef struct {
    uint64_t last_n, next_decade, n_jump;
    double psi[NQ][CMAX], kahan[NQ][CMAX], maxr[NQ][CMAX];
    uint64_t argn[NQ][CMAX];
} State;
typedef struct { uint64_t n; double lam; } Jump;

static uint32_t *small_primes(uint64_t n, size_t *count) {
    size_t sz = (size_t)n + 1;
    unsigned char *comp = (unsigned char *)calloc(sz, 1);
    for (uint64_t i = 2; i * i <= n; i++)
        if (!comp[i]) for (uint64_t j = i * i; j <= n; j += i) comp[j] = 1;
    size_t c = 0;
    for (uint64_t i = 2; i <= n; i++) if (!comp[i]) c++;
    uint32_t *p = (uint32_t *)malloc(c * sizeof(uint32_t));
    size_t k = 0;
    for (uint64_t i = 2; i <= n; i++) if (!comp[i]) p[k++] = (uint32_t)i;
    free(comp); *count = c; return p;
}

static inline void setbit(uint64_t *bits, uint64_t idx) { bits[idx >> 6] |= (uint64_t)1 << (idx & 63); }
static inline int getbit(const uint64_t *bits, uint64_t idx) { return (int)((bits[idx >> 6] >> (idx & 63)) & 1); }

// write state via tmp file then atomic replace, so a kill mid-write never corrupts it
static int save_state(const char *path, const State *s) {
    size_t n = strlen(path);
    char *tmp = (char *)malloc(n + 8);
    if (!tmp) return 0;
    sprintf(tmp, "%s.tmp", path);
    FILE *f = fopen(tmp, "wb");
    if (!f) { free(tmp); return 0; }
    int ok = (fwrite(s, sizeof(*s), 1, f) == 1);
    if (fflush(f) != 0) ok = 0;
    if (fclose(f) != 0) ok = 0;
    if (!ok) { remove(tmp); free(tmp); return 0; }
    if (!MoveFileExA(tmp, path, MOVEFILE_REPLACE_EXISTING)) {
        remove(path);
        if (rename(tmp, path) != 0) { free(tmp); return 0; }
    }
    free(tmp);
    return 1;
}

static int load_state(const char *path, State *s, int *have) {
    *have = 0;
    FILE *f = fopen(path, "rb");
    if (!f) return 1;                       // absent is fine
    fseek(f, 0, SEEK_END);
    long sz = ftell(f);
    fseek(f, 0, SEEK_SET);
    if ((size_t)sz != sizeof(*s)) {         // stale/foreign checkpoint: ignore it
        fprintf(stderr, "WARN checkpoint size %ld != %zu, ignoring\n", sz, sizeof(*s));
        fclose(f);
        return 1;
    }
    if (fread(s, sizeof(*s), 1, f) == 1) *have = 1;
    fclose(f);
    return 1;
}

int main(int argc, char **argv) {
    uint64_t limit = 12345000000000ULL, seg = 1u << 23;
    const char *outpath = "full4.log", *ckptpath = NULL;
    uint64_t ckpt_every = 512, prog_every = 512;
    int threads = 10;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "-l")) limit = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-s")) seg = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-o")) outpath = argv[++i];
        else if (!strcmp(argv[i], "--ckpt")) ckptpath = argv[++i];
        else if (!strcmp(argv[i], "--ckpt-every")) ckpt_every = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "--progress")) prog_every = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-t")) threads = atoi(argv[++i]);
        else { fprintf(stderr, "unknown %s\n", argv[i]); return 1; }
    }
    if (seg < 2048) seg = 2048;
    if (ckpt_every == 0) ckpt_every = 1;
    if (prog_every == 0) prog_every = 1;
    if (threads < 1) threads = 1;
    if (limit < 2) { fprintf(stderr, "limit too small\n"); return 1; }

    uint64_t maxodd = seg / 2 + 2;
    uint64_t maxwords = (maxodd + 63) / 64;
    uint64_t *bits = (uint64_t *)malloc(maxwords * sizeof(uint64_t));
    uint64_t *bitsAll = (uint64_t *)malloc((size_t)threads * maxwords * sizeof(uint64_t));
    double *lam = (double *)malloc(maxodd * sizeof(double));
    Jump *jumps = (Jump *)malloc(maxodd * sizeof(Jump));
    if (!bits || !bitsAll || !lam || !jumps) { fprintf(stderr, "oom\n"); return 1; }

    uint64_t phis[NQ];
    int cop[NQ][CMAX];
    double invq[NQ];
    for (int qi = 0; qi < NQ; qi++) {
        uint64_t q = QS[qi], m = q, phi = q;
        for (uint64_t p = 2; p * p <= m; p++)
            if (m % p == 0) { while (m % p == 0) m /= p; phi -= phi / p; }
        if (m > 1) phi -= phi / m;
        phis[qi] = phi; invq[qi] = 1.0 / (double)q;
        for (uint64_t c = 0; c < q; c++) cop[qi][c] = (gcd64(c, q) == 1);
    }

    State st;
    memset(&st, 0, sizeof(st));
    st.next_decade = 10;
    uint64_t start_n = 2;
    int resumed = 0;
    if (ckptpath) {
        load_state(ckptpath, &st, &resumed);
        if (resumed) start_n = st.last_n + 1;
    }

    if (getenv("X2DBG")) {
        for (int qi = 0; qi < NQ; qi++)
            for (uint64_t c = 0; c < QS[qi]; c++)
                if (cop[qi][c]) fprintf(stderr, "LOADED q=%llu c=%llu psi=%.17g mx=%.17g\n",
                        (unsigned long long)QS[qi], (unsigned long long)c, st.psi[qi][c], st.maxr[qi][c]);
    }

    size_t np = 0;
    uint32_t *primes = small_primes((uint64_t)sqrtl((long double)limit) + 2, &np);

    FILE *out = fopen(outpath, "a");
    if (!out) { fprintf(stderr, "cannot open out\n"); return 1; }
    double t0 = now_sec();
    uint64_t segs_left = (limit >= start_n) ? ((limit - start_n) / seg + 1) : 0;
    fprintf(out, "START start_n=%llu limit=%llu seg=%llu threads=%d primes=%zu segs_left=%llu resumed=%d\n",
            (unsigned long long)start_n, (unsigned long long)limit,
            (unsigned long long)seg, threads, np,
            (unsigned long long)segs_left, resumed);
    fflush(out);

    if (start_n > limit) {
        fprintf(out, "DONE limit=%llu time=0.0 jumps=%llu speed=0/s (already complete)\n",
                (unsigned long long)limit, (unsigned long long)st.n_jump);
        fflush(out); fclose(out);
        goto emit_results;
    }

    {
    uint64_t seg_idx = 0;
    for (uint64_t lo = start_n; lo <= limit; lo += seg, seg_idx++) {
        uint64_t hi = lo + seg - 1;
        if (hi > limit) hi = limit;
        uint64_t base = lo | 1ULL;
        uint64_t nodd = (hi >= base) ? ((hi - base) / 2 + 1) : 0;
        uint64_t words = (nodd + 63) / 64;
        memset(bitsAll, 0, (size_t)threads * maxwords * sizeof(uint64_t));
        memset(lam, 0, nodd * sizeof(double));

        #pragma omp parallel num_threads(threads)
        {
            int tid = omp_get_thread_num();
            uint64_t *my = bitsAll + (size_t)tid * maxwords;
            #pragma omp for schedule(dynamic, 64)
            for (long long ip = 0; ip < (long long)np; ip++) {
                uint64_t p = primes[ip];
                if (p < 3) continue;
                if (p * p > hi) continue;
                uint64_t start = ((lo + p - 1) / p) * p;
                if (start < p * p) start = p * p;
                if ((start & 1ULL) == 0) start += p;
                uint64_t step = 2 * p;
                for (uint64_t m = start; m <= hi; m += step)
                    setbit(my, (m - base) >> 1);
            }
        }
        for (uint64_t w = 0; w < words; w++) {
            uint64_t v = 0;
            for (int t = 0; t < threads; t++) v |= bitsAll[(size_t)t * maxwords + w];
            bits[w] = v;
        }
        for (size_t ip = 0; ip < np; ip++) {
            uint64_t p = primes[ip];
            if (p < 3) continue;
            if (p * p > hi) break;
            double logp = log((double)p);
            uint64_t pk = p * p;
            while (pk <= hi) {
                if (pk >= base) lam[(pk - base) >> 1] += logp;
                if (pk > hi / p) break;
                pk *= p;
            }
        }
        size_t nj = 0;
        uint64_t even_n[64]; double even_l[64]; size_t ne = 0;
        if (lo <= 2 && 2 <= hi) { even_n[ne] = 2; even_l[ne] = log(2.0); ne++; }
        for (uint64_t pk = 4; pk <= hi && ne < 64; pk *= 2) {
            if (pk >= lo) { even_n[ne] = pk; even_l[ne] = log(2.0); ne++; }
            if (pk > hi / 2) break;
        }
        size_t ie = 0;
        for (uint64_t k = 0; k < nodd; k++) {
            uint64_t n = base + 2 * k;
            while (ie < ne && even_n[ie] < n) {
                jumps[nj].n = even_n[ie]; jumps[nj].lam = even_l[ie]; nj++; ie++;
            }
            double L = lam[k];
            if (!getbit(bits, k)) L += log((double)n);
            if (L > 0.0) { jumps[nj].n = n; jumps[nj].lam = L; nj++; }
        }
        while (ie < ne) { jumps[nj].n = even_n[ie]; jumps[nj].lam = even_l[ie]; nj++; ie++; }
        st.n_jump += nj;

        #pragma omp parallel for schedule(static) num_threads(threads)
        for (int qi = 0; qi < NQ; qi++) {
            uint64_t q = QS[qi], phi = phis[qi];
            double *psi = st.psi[qi], *kah = st.kahan[qi], *mx = st.maxr[qi];
            uint64_t *ar = st.argn[qi];
            const int *cp = cop[qi];
            for (size_t k = 0; k < nj; k++) {
                uint64_t n = jumps[k].n;
                uint64_t a = n - q * (uint64_t)((double)n * invq[qi]);
                if (a >= q) a -= q;
                if (a > n) a += q;
                if (!cp[a]) continue;
                double y = jumps[k].lam - kah[a];
                double t = psi[a] + y;
                kah[a] = (t - psi[a]) - y;
                psi[a] = t;
                double dev = fabs((double)phi * psi[a] - (double)n);
                double den = (double)phi * sqrt((double)n);
                double r = dev / den;
                if (r > mx[a]) { mx[a] = r; ar[a] = n; }
            }
        }

        while (st.next_decade <= hi) {
            double best = 0; int bq = 0; uint64_t ba = 0;
            for (int qi = 0; qi < NQ; qi++) {
                uint64_t q = QS[qi];
                for (uint64_t c = 0; c < q; c++)
                    if (cop[qi][c] && st.maxr[qi][c] > best) { best = st.maxr[qi][c]; bq = qi; ba = c; }
            }
            fprintf(out, "DECADE %llu maxr %.9f q %llu class %llu argn %llu\n",
                    (unsigned long long)st.next_decade, best,
                    (unsigned long long)QS[bq], (unsigned long long)ba,
                    (unsigned long long)st.argn[bq][ba]);
            fflush(out);
            st.next_decade *= 10;
        }

        st.last_n = hi;
        if (ckptpath && (seg_idx % ckpt_every == 0)) {
            if (!save_state(ckptpath, &st))
                fprintf(out, "CKPTFAIL n=%llu\n", (unsigned long long)hi);
        }
        if (seg_idx % prog_every == 0) {
            double el = now_sec() - t0;
            double sp = (el > 0) ? (double)(hi - start_n + 1) / el : 0.0;
            double eta = (sp > 0) ? (double)(limit - hi) / sp : -1.0;
            fprintf(out, "PROGRESS n=%llu pct=%.4f sp=%.3e/s eta=%.0fs elapsed=%.0fs jumps=%llu\n",
                    (unsigned long long)hi, 100.0 * (double)hi / (double)limit,
                    sp, eta, el, (unsigned long long)st.n_jump);
            fflush(out);
        }
    }
    }

    double t1 = now_sec();
    if (getenv("X2DBG")) {
        for (int qi = 0; qi < NQ; qi++)
            for (uint64_t c = 0; c < QS[qi]; c++)
                if (cop[qi][c]) fprintf(stderr, "FINAL q=%llu c=%llu psi=%.17g mx=%.17g\n",
                        (unsigned long long)QS[qi], (unsigned long long)c, st.psi[qi][c], st.maxr[qi][c]);
    }
    fprintf(out, "DONE limit=%llu time=%.1f jumps=%llu speed=%.3e/s\n",
            (unsigned long long)limit, t1 - t0, (unsigned long long)st.n_jump,
            (double)(limit - start_n) / (t1 - t0));

emit_results:
    for (int qi = 0; qi < NQ; qi++) {
        uint64_t q = QS[qi];
        double best = 0; uint64_t ba = 0;
        for (uint64_t c = 0; c < q; c++) if (cop[qi][c] && st.maxr[qi][c] > best) { best = st.maxr[qi][c]; ba = c; }
        fprintf(out, "QRESULT q=%llu phi=%llu maxr=%.9f class=%llu argn=%llu PASS=%d\n",
                (unsigned long long)q, (unsigned long long)phis[qi], best,
                (unsigned long long)ba, (unsigned long long)st.argn[qi][ba],
                best <= C_BOUND ? 1 : 0);
    }
    fflush(out); fclose(out);
    free(bits); free(bitsAll); free(lam); free(jumps); free(primes);
    return 0;
}
