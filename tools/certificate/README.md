# Numeric certificate for the window segments (data, not a proof)

This directory holds the **generator** for the enclosure tables that the window
child tasks need, together with the exact output format. It is a *data* tool:
it does **not** produce a Lean proof, and cannot be submitted as one (see
"Why this cannot be a proof" below).

## What is computed

For every modulus `q` in `[3, 105]` and every class `a` coprime to `q`, rigorous
fixed-point enclosures of

    psi(n; q, a) = sum_{k <= n, k = a (mod q)} Lambda(k)

at the grid points `n = lo, lo + step, ...`, together with the corridor check

    max( r/phi(q) - L/1e6,  U/1e6 - l/phi(q) ) <= 4*sqrt(l) + log(l).

Each output row is

    q a l r L U          # L <= psi(l;q,a) * 1e6,  psi(r;q,a) * 1e6 <= U

(the corridor is evaluated at the **left** endpoint `l`, where `4*sqrt(n) + log n`
is smallest; the right endpoint is covered by monotonicity).

## Implementations

* `cert_gen.cs` — the fast one (C#; compile with
  `csc.exe /optimize+ /out:cert_gen.exe cert_gen.cs`, run
  `cert_gen.exe <lo> <hi> <out> [minStep] [maxQ]`).
  Grid: `g -> g + max(minStep, ceil(4*sqrt(g)))`; modulus `q` emits every
  `max(1, phi(q)/2)` grid points. Residues are advanced incrementally with a
  gap table, so the hot loop has no 64-bit division.
* `cert_gen.py` — the reference one (numpy), same format, two grid modes
  (`--step S` or `--adaptive`); `--selftest` checks every emitted enclosure
  against a brute-force factorisation on `[1000, 2000]`.

Both are meant to be run independently; the contract is that their outputs agree
on the enclosures (intersection of the two intervals is still a valid enclosure).

## Numerical contract

* logarithms: `lo_p = floor(1e6 * log p) - 1`, `hi_p = ceil(1e6 * log p) + 1`;
  libm's `log` is accurate to < 1e-16 relative (< 1e-9 after scaling), so the
  `+-1` margin makes the enclosure rigorous at this scale;
* running sums are `int64` with scale `1e6` (fits comfortably: `psi <= 1e12`);
* prime powers `p^e`, `e >= 2`, are added separately (about `1e5` of them below
  `1e12`);
* the sieve itself is trusted by construction; the second implementation is the
  cross-check.

## Validation done so far

| check | result |
|---|---|
| Python selftest `[1000,2000]` vs brute force (both grid modes) | 248 enclosure checks, **0 violations**, 0 corridor failures |
| C# vs Python on the same small range | identical rows |
| `[8e9, 1e10]`, step `2e5`, all 103 moduli | **33,720,000 rows, 0 corridor failures**, ~6 min, 1.91 GB |
| independent cross-check | our lower bound for `psi(8e9; 3, 1)` is `3999979232.47`, inside `[3999978820, 3999980197]` reported by another implementation |

`sample-window-8e9.txt` is the first 2000 rows of the `[8e9, 1e10]` table
(format illustration only; it is **not** a complete cover).

## Why this cannot be a proof (and what would consume it)

A Lean submission would have to *prove* `L <= psi(l;q,a)`. The only sound ways
are (a) replay the computation inside the kernel, or (b) trust the data.

Kernel replay is not an engineering problem, it is out of reach; measured on
this machine with `decide` (kernel reduction) on a `sum_{k<N} (k % 7)` load:

* `N = 1e4` passes in well under a second,
* `N = 2e5` already fails with `maximum recursion depth has been reached`
  (even at `set_option maxRecDepth 400000`), because `Finset.sum` reduces
  non-tail-recursively;
* throughput is `10^5 - 10^6` steps/s, while the window certificate needs about
  `pi(1e12) * 103 ~ 3.8e12` "mod + add" steps, i.e. weeks to years.

So the table is only useful under a *trusted data* mechanism (an audited,
importable module), which is exactly what discussion #3914 asks for. If the
platform instead trusts the *theorem* (BMOR Theorem 1.9 as an audited import),
the window segment follows from it mechanically (`window_of_thm19`), and this
directory is not needed at all.

## Status of the ranges

* `[8e9, 1e10]`: generated (`cert_a.txt`, 33,720,000 rows, 1.91 GB), 0 corridor failures.
* `[1e10, 1e12]`: generated (`cert_b.txt`, 92,702,822 rows, 5.71 GB) with the adaptive
  grid; coverage keyed by `(q, a)` is contiguous with 0 gaps over all 3372 classes,
  0 corridor failures, 6.4 h on one core.
* `[1e12, 4e13]`: same machinery (the tail's first range, covered by the same
  Theorem 1.9).

### Data availability

The full tables (~7.6 GB) are published as release assets:

<https://github.com/lyl7780/goldbach-proofs/releases/tag/window-cert-v1>

| asset | range | rows | bytes |
|---|---|---|---|
| `cert_a.txt` | `[8e9, 1e10]`, step `2e5` | 33,720,000 | 2,049,899,957 |
| `cert_b.part1..4.txt` | `[1e10, 1e12]`, adaptive grid | 92,702,822 | 6,135,325,740 |
| `MANIFEST.txt` | sha256 + row counts per part | — | — |

`cert_b.txt` is split into four parts (GitHub's per-asset limit); reassemble with

```
cat cert_b.part1.txt cert_b.part2.txt cert_b.part3.txt cert_b.part4.txt > cert_b.txt
```

and verify against `MANIFEST.txt`.

Boundary consistency between the two halves: at `n = 10^10` the lower bound from
`cert_b` never exceeds the upper bound from `cert_a` (0 violations over the
compared classes, maximum gap 682.6 psi-units, consistent with the `+-1`-per-prime
margins).

