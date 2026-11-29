// Certificate generator (C# port of cert_gen.py) for the window child tasks.
//
// Emits rows  q a l r L U  with  L <= psi(l;q,a), psi(r;q,a) <= U  (scale 1e-6)
// and checks  max(r/phi(q)-L/1e6, U/1e6-l/phi(q)) <= 4*sqrt(l)+log(l).
//
// Grid: g -> g + max(minStep, ceil(4*sqrt(g))); modulus q emits every
// kq = max(1, phi(q)/2) grid points.
//
// Speed trick: residues k mod q are advanced incrementally from one prime to the
// next with a precomputed gap table (gaps are < 4096 below 1e12), so the hot loop
// has no 64-bit division.
//
// Build:  csc.exe /optimize+ /out:cert_gen.exe cert_gen.cs
// Run:    cert_gen.exe <lo> <hi> <outPath> [minStep] [maxQ]
using System;
using System.IO;
using System.Text;
using System.Diagnostics;

static class CertGen
{
    const long SCALE = 1000000;
    const int GAP = 4096;
    static int[] QS;
    static int[] PHI;
    static bool[][] COP;
    static int NQ;

    static int Totient(int n)
    {
        int r = n, m = n, p = 2;
        while ((long)p * p <= m)
        {
            if (m % p == 0) { while (m % p == 0) m /= p; r -= r / p; }
            p++;
        }
        if (m > 1) r -= r / m;
        return r;
    }

    static int[] BasePrimes(long limit)
    {
        bool[] s = new bool[limit + 1];
        for (long i = 2; i <= limit; i++) s[i] = true;
        for (long i = 2; i * i <= limit; i++)
            if (s[i])
                for (long j = i * i; j <= limit; j += i) s[j] = false;
        int cnt = 0;
        for (long i = 2; i <= limit; i++) if (s[i]) cnt++;
        int[] res = new int[cnt];
        int k = 0;
        for (long i = 2; i <= limit; i++) if (s[i]) res[k++] = (int)i;
        return res;
    }

    static long LogLo(long p) { return (long)Math.Floor(Math.Log((double)p) * SCALE) - 1; }
    static long LogHi(long p) { return (long)Math.Ceiling(Math.Log((double)p) * SCALE) + 1; }

    static long[][] accLo, accHi, snapLo;
    static int[] basePrimes;
    static int[][] gapMod;      // raw gap -> gap mod q
    static int[] resCur;        // residue of the last prime, per q

    static void AddRange(long s, long e)
    {
        int len = checked((int)(e - s + 1));
        bool[] mask = new bool[len];
        for (int i = 0; i < len; i++) mask[i] = true;
        if (s <= 1 && 1 <= e) mask[1 - s] = false;
        foreach (int p in basePrimes)
        {
            long pp = (long)p * p;
            if (pp > e) break;
            long first = Math.Max(pp, ((s + p - 1) / p) * p);
            if (first > e) continue;
            for (long m = first; m <= e; m += p) mask[m - s] = false;
        }

        long prev = 0;
        bool firstPrime = true;
        for (int i = 0; i < len; i++)
        {
            if (!mask[i]) continue;
            long k = s + i;
            if (firstPrime)
            {
                for (int qi = 0; qi < NQ; qi++) resCur[qi] = (int)(k % QS[qi]);
                firstPrime = false;
            }
            else
            {
                int gap = (int)(k - prev);
                if (gap < GAP)
                {
                    for (int qi = 0; qi < NQ; qi++)
                    {
                        int rr = resCur[qi] + gapMod[qi][gap];
                        if (rr >= QS[qi]) rr -= QS[qi];
                        resCur[qi] = rr;
                    }
                }
                else
                {
                    for (int qi = 0; qi < NQ; qi++)
                    {
                        int rr = resCur[qi] + gap % QS[qi];
                        if (rr >= QS[qi]) rr -= QS[qi];
                        resCur[qi] = rr;
                    }
                }
            }
            prev = k;
            long lo = LogLo(k), hi = LogHi(k);
            for (int qi = 0; qi < NQ; qi++)
            {
                int a = resCur[qi];
                if (COP[qi][a]) { accLo[qi][a] += lo; accHi[qi][a] += hi; }
            }
        }

        foreach (int p in basePrimes)
        {
            long pp = (long)p * p;
            if (pp > e) break;
            long pe = pp;
            long lo = LogLo(p), hi = LogHi(p);
            while (pe <= e)
            {
                if (pe >= s)
                {
                    for (int qi = 0; qi < NQ; qi++)
                    {
                        int a = (int)(pe % QS[qi]);
                        if (COP[qi][a]) { accLo[qi][a] += lo; accHi[qi][a] += hi; }
                    }
                }
                if (pe > e / p) break;
                pe *= p;
            }
        }
    }

    static StreamWriter outW;
    static long rows = 0, fails = 0;

    static void Emit(int qi, long l, long r)
    {
        int q = QS[qi];
        double corridor = 4.0 * Math.Sqrt(l) + Math.Log(l);
        for (int a = 0; a < q; a++)
        {
            if (!COP[qi][a]) continue;
            long L = snapLo[qi][a];
            long U = accHi[qi][a];
            double bound = Math.Max((double)r / PHI[qi] - (double)L / SCALE,
                                    (double)U / SCALE - (double)l / PHI[qi]);
            if (bound > corridor)
            {
                fails++;
                if (fails <= 20)
                    Console.Error.WriteLine(string.Format("CORRIDOR FAIL q={0} a={1} [{2},{3}] bound={4:F1} corridor={5:F1}",
                        q, a, l, r, bound, corridor));
            }
            outW.Write(q); outW.Write(' '); outW.Write(a); outW.Write(' ');
            outW.Write(l); outW.Write(' '); outW.Write(r); outW.Write(' ');
            outW.Write(L); outW.Write(' '); outW.Write(U); outW.Write('\n');
            rows++;
        }
    }

    static int Gcd(int a, int b) { while (b != 0) { int t = a % b; a = b; b = t; } return a; }

    static void Main(string[] args)
    {
        long lo = long.Parse(args[0]);
        long hi = long.Parse(args[1]);
        string outPath = args[2];
        long minStep = args.Length > 3 ? long.Parse(args[3]) : 200000L;
        int maxQ = args.Length > 4 ? int.Parse(args[4]) : 105;

        var ql = new System.Collections.Generic.List<int>();
        for (int q = 3; q <= maxQ; q++) ql.Add(q);
        QS = ql.ToArray();
        NQ = QS.Length;
        PHI = new int[NQ];
        COP = new bool[NQ][];
        gapMod = new int[NQ][];
        resCur = new int[NQ];
        for (int i = 0; i < NQ; i++)
        {
            PHI[i] = Totient(QS[i]);
            COP[i] = new bool[QS[i]];
            for (int a = 0; a < QS[i]; a++) COP[i][a] = Gcd(a, QS[i]) == 1;
            gapMod[i] = new int[GAP];
            for (int gg = 0; gg < GAP; gg++) gapMod[i][gg] = gg % QS[i];
        }
        accLo = new long[NQ][]; accHi = new long[NQ][]; snapLo = new long[NQ][];
        for (int i = 0; i < NQ; i++)
        {
            accLo[i] = new long[QS[i]];
            accHi[i] = new long[QS[i]];
            snapLo[i] = new long[QS[i]];
        }
        basePrimes = BasePrimes((long)Math.Sqrt(hi) + 1);
        Console.Error.WriteLine(string.Format("base primes: {0}", basePrimes.Length));

        var sw = Stopwatch.StartNew();
        const long chunk = 1L << 22;
        for (long s = 2; s <= lo; s += chunk)
            AddRange(s, Math.Min(s + chunk - 1, lo));
        for (int i = 0; i < NQ; i++) Array.Copy(accLo[i], snapLo[i], QS[i]);
        Console.Error.WriteLine(string.Format("phase1 done at {0} in {1:F0}s", lo, sw.Elapsed.TotalSeconds));

        outW = new StreamWriter(outPath, false, new UTF8Encoding(false), 1 << 20);
        long g = lo, idx = 0;
        long[] last = new long[NQ];
        int[] kq = new int[NQ];
        for (int i = 0; i < NQ; i++) { last[i] = lo; kq[i] = Math.Max(1, PHI[i] / 2); }

        while (g < hi)
        {
            long step = Math.Max(minStep, (long)Math.Ceiling(4.0 * Math.Sqrt(g)));
            long r = Math.Min(g + step, hi);
            for (long s = g + 1; s <= r; s += chunk)
                AddRange(s, Math.Min(s + chunk - 1, r));
            idx++;
            for (int qi = 0; qi < NQ; qi++)
            {
                if (idx % kq[qi] != 0) continue;
                Emit(qi, last[qi], r);
                Array.Copy(accLo[qi], snapLo[qi], QS[qi]);
                last[qi] = r;
            }
            g = r;
            if (idx % 500 == 0)
                Console.Error.WriteLine(string.Format("  grid={0} rows={1} {2:F0}s", g, rows, sw.Elapsed.TotalSeconds));
        }
        for (int qi = 0; qi < NQ; qi++)
            if (last[qi] < hi)
            {
                Emit(qi, last[qi], hi);
                Array.Copy(accLo[qi], snapLo[qi], QS[qi]);
                last[qi] = hi;
            }
        outW.Flush();
        outW.Close();
        Console.WriteLine(string.Format("rows={0} corridor_fails={1} -> {2}", rows, fails, outPath));
    }
}
