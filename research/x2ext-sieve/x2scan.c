// x2scan.c — segmented sieve computing psi(x;q,a) running maximum of
// |phi*psi - x| / (phi*sqrt(x)) for x <= limit, over classes a coprime to q.
// Compile: gcc -O3 -march=native -funroll-loops -o x2scan.exe x2scan.c
// Usage: x2scan.exe -q 104 -l 10000000000 -s 8388608 -o out.txt [-t 1]
// Self-test: x2scan.exe --selftest 200   (prints LAM n value for 2<=n<=200)

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

static uint64_t gcd64(uint64_t a, uint64_t b) {
    while (b) { uint64_t t = a % b; a = b; b = t; }
    return a;
}

static double now_sec(void) {
    struct timespec ts;
    timespec_get(&ts, TIME_UTC);
    return (double)ts.tv_sec + 1e-9 * (double)ts.tv_nsec;
}

// simple sieve of Eratosthenes, returns primes <= n
static uint32_t *small_primes(uint64_t n, size_t *count) {
    size_t sz = (size_t)n + 1;
    unsigned char *comp = (unsigned char *)calloc(sz, 1);
    if (!comp) { fprintf(stderr, "oom\n"); exit(1); }
    for (uint64_t i = 2; i * i <= n; i++)
        if (!comp[i])
            for (uint64_t j = i * i; j <= n; j += i) comp[j] = 1;
    size_t c = 0;
    for (uint64_t i = 2; i <= n; i++) if (!comp[i]) c++;
    uint32_t *p = (uint32_t *)malloc(c * sizeof(uint32_t));
    size_t k = 0;
    for (uint64_t i = 2; i <= n; i++) if (!comp[i]) p[k++] = (uint32_t)i;
    free(comp);
    *count = c;
    return p;
}

static void selftest(uint64_t nmax) {
    // compute Lambda via a trivial SPF sieve for n <= nmax
    size_t sz = (size_t)nmax + 1;
    uint64_t *spf = (uint64_t *)malloc(sz * sizeof(uint64_t));
    for (size_t i = 0; i <= nmax; i++) spf[i] = 0;
    for (uint64_t i = 2; i <= nmax; i++)
        if (!spf[i])
            for (uint64_t j = i; j <= nmax; j += i)
                if (!spf[j]) spf[j] = i;
    for (uint64_t n = 2; n <= nmax; n++) {
        uint64_t m = n, p = spf[n];
        int e = 0;
        while (m % p == 0) { m /= p; e++; }
        double lam = (m == 1) ? log((double)p) : 0.0;
        printf("LAM %llu %.17g\n", (unsigned long long)n, lam);
    }
    free(spf);
}

int main(int argc, char **argv) {
    uint64_t q = 12, limit = 1000000, seg = 1u << 23;
    const char *outpath = NULL;
    int dump = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--selftest")) {
            selftest(strtoull(argv[++i], NULL, 10));
            return 0;
        } else if (!strcmp(argv[i], "-d")) dump = 1;
        else if (!strcmp(argv[i], "-q")) q = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-l")) limit = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-s")) seg = strtoull(argv[++i], NULL, 10);
        else if (!strcmp(argv[i], "-o")) outpath = argv[++i];
        else { fprintf(stderr, "unknown arg %s\n", argv[i]); return 1; }
    }
    if (q < 2 || q > 1000 || limit < 10) { fprintf(stderr, "bad args\n"); return 1; }
    if (seg < 1024) seg = 1024;

    FILE *out = outpath ? fopen(outpath, "w") : stdout;
    if (!out) { fprintf(stderr, "cannot open out\n"); return 1; }

    double *lam = (double *)malloc(seg * sizeof(double));
    unsigned char *comp = (unsigned char *)malloc(seg);
    if (!lam || !comp) { fprintf(stderr, "oom lam\n"); return 1; }

    size_t np = 0;
    uint32_t *primes = small_primes((uint64_t)sqrtl((long double)limit) + 2, &np);

    double *psi = (double *)calloc(q, sizeof(double));
    double *kahan = (double *)calloc(q, sizeof(double));
    double *maxr = (double *)calloc(q, sizeof(double));
    uint64_t *argn = (uint64_t *)calloc(q, sizeof(uint64_t));
    if (!psi || !kahan || !maxr || !argn) { fprintf(stderr, "oom psi\n"); return 1; }

    // phi(q)
    uint64_t phi = q;
    {
        uint64_t m = q;
        for (uint64_t p = 2; p * p <= m; p++)
            if (m % p == 0) { while (m % p == 0) m /= p; phi -= phi / p; }
        if (m > 1) phi -= phi / m;
    }

    double t0 = now_sec();
    uint64_t n_prime = 0, n_jump = 0;
    uint64_t next_decade = 10;

    for (uint64_t lo = 2; lo <= limit; lo += seg) {
        uint64_t hi = lo + seg - 1;
        if (hi > limit) hi = limit;
        size_t len = (size_t)(hi - lo + 1);
        memset(comp, 0, len);
        memset(lam, 0, len * sizeof(double));

        // mark composites: for every prime p <= sqrt(hi), mark multiples >= max(p*p, lo)
        for (size_t ip = 0; ip < np; ip++) {
            uint64_t p = primes[ip];
            if (p * p > hi) break;
            uint64_t start = ((lo + p - 1) / p) * p;
            if (start < p * p) start = p * p;
            for (uint64_t m = start; m <= hi; m += p) comp[m - lo] = 1;
            // prime powers p^k (k >= 2) are composites with Lambda = log p
            double logp = log((double)p);
            uint64_t pk = p * p;
            while (pk <= hi) {
                if (pk >= lo) lam[pk - lo] += logp;
                if (pk > hi / p) break;
                pk *= p;
            }
        }
        for (size_t i = 0; i < len; i++) {
            if (!comp[i]) {
                uint64_t n = lo + i;
                if (n > 1) { lam[i] += log((double)n); n_prime++; }
            }
        }
        for (size_t i = 0; i < len; i++) {
            if (lam[i] <= 0.0) continue;
            uint64_t n = lo + i;
            uint64_t a = n % q;
            if (gcd64(a, q) != 1) continue;
            n_jump++;
            // Kahan-compensated accumulation
            double y = lam[i] - kahan[a];
            double t = psi[a] + y;
            kahan[a] = (t - psi[a]) - y;
            psi[a] = t;
            double dev = fabs((double)phi * psi[a] - (double)n);
            double den = (double)phi * sqrt((double)n);
            double r = dev / den;
            if (r > maxr[a]) { maxr[a] = r; argn[a] = n; }
            if (n >= next_decade) {
                double best = 0; uint64_t besta = 0;
                for (uint64_t c = 0; c < q; c++) if (gcd64(c, q) == 1 && maxr[c] > best) { best = maxr[c]; besta = c; }
                fprintf(out, "DECADE %llu maxr %.9f class %llu argn %llu\n",
                        (unsigned long long)next_decade, best, (unsigned long long)besta,
                        (unsigned long long)argn[besta]);
                fflush(out);
                next_decade *= 10;
            }
        }
    }

    double t1 = now_sec();
    double best = 0; uint64_t besta = 0;
    for (uint64_t c = 0; c < q; c++) if (gcd64(c, q) == 1 && maxr[c] > best) { best = maxr[c]; besta = c; }
    fprintf(out, "RESULT q=%llu limit=%llu phi=%llu seg=%llu time=%.3f ns_per_s=%.3e jumps=%llu primes=%llu\n",
            (unsigned long long)q, (unsigned long long)limit, (unsigned long long)phi,
            (unsigned long long)seg, t1 - t0,
            (double)limit / (t1 - t0), (unsigned long long)n_jump, (unsigned long long)n_prime);
    fprintf(out, "MAXR %.9f class %llu argn %llu psi_at_argn %.6f\n",
            best, (unsigned long long)besta, (unsigned long long)argn[besta], psi[besta]);
    if (dump) {
        for (uint64_t c = 0; c < q; c++) {
            if (gcd64(c, q) != 1) continue;
            fprintf(out, "CLASS %llu maxr %.9f argn %llu psi_end %.6f\n",
                    (unsigned long long)c, maxr[c],
                    (unsigned long long)argn[c], psi[c]);
        }
    }
    fflush(out);
    if (out != stdout) fclose(out);
    free(lam); free(comp); free(primes); free(psi); free(kahan); free(maxr); free(argn);
    return 0;
}
