# Partial formalization: `L-goldbach-liouville-shifted-primes` (incomplete)

Status: **incomplete**. This directory does NOT prove

```lean
theorem Conjectures.Goldbach.LiouvilleShiftedPrimes : ...
```

which remains `sorry` in `lean/Conjectures/Goldbach/LiouvilleShiftedPrimes.lean`.

## What is here

Ten self-contained modules (each `import Mathlib`, no interdependencies, each
compiles with `rc=0 err=0` on `leanprover/lean4:v4.36.0` + current Mathlib):

| module | main content |
| --- | --- |
| `T2InnerLog` | `T2inner` naming, `abs_T2inner_le_tau_mul_log` |
| `SieveWeight` | `sum_cprime_eq_Wtrunc` and related sieve-weight identities |
| `SiegelAbelSum` | periodic partial sums, `norm_partial_sum_le` |
| `SiegelModulus` | `changeLevel` multiplicativity / squaring / unit facts |
| `SiegelOneReal` | `zetaMul` at `1`, real-vs-complex norm bridge |
| `SiegelPole` | pole removal, analyticity of `Hreg`, disk bound |
| `SiegelRLower` | lower bounds for reciprocal geometric sums |
| `SiegelTaylor` | exponential / logarithm Taylor truncation bounds |
| `SiegelTsumBound` | `tsum_rpow_three_halves_le_four : (∑' n, n^(-3/2)) ≤ 4` |
| `T3Uniform` | `t3_field_iff_abs_sum`: uniform-`F` bound ⟺ ℓ¹ absolute control |

These are local lemmas. Their compilation is verified; this directory does **not**
establish that any Siegel-type lower bound has been closed, nor that the target
theorem is reachable from them.

## The `t3` hypothesis is refuted by a counterexample

The natural Type-II hypothesis `t3` (`∀ F, |F| ≤ 1 → TotalT3Bound ...`) cannot
hold. Take `(Z,U,V) = (0,0,1)` and `F ≡ 1`. Then `T3_major = 0`, `siftedR 0 ≡ 1`,
`cV 1 r = log r`, and with `U = 0` the two filters `U < d`, `U < k/d` remove
nothing; the `d = k` term that moves to the major branch contributes
`μ k · log 1 = 0` anyway. The inner sum is therefore the full divisor sum

```
Σ_{d | k} μ(d) · log(k/d) = Λ(k) ,
```

so

```
T3n x 0 0 1 (fun _ => 1) = Σ_{x<k≤2x} Λ k = ψ(2x) − ψ(x) .
```

(It is `ψ`, not `θ`.) By the prime number theorem `(ψ(2x) − ψ(x))/x → 1`, whereas
the field demands `≤ CD · x · (log x)^{-A}`, which is `o(x)`. So the field fails
for every fixed `CD` once `A ≥ 1`.

What is **machine-checked** here is the reduction `t3_field_iff_abs_sum`
(uniformity in `F` ⟺ ℓ¹ control of the kernel) and `T3_sparse_eq_sum_core`
(the kernel form). What is **paper plus numerics** is the counterexample above:
`θ(2x) − θ(x)` evaluates to `997.77` at `x = 10³` and `9963.11` at `x = 10⁴`.
There is no Lean theorem stating `¬ t3`.

With the parameters the assembly actually uses (`Z = U = V = ⌊log x⌋`), the
kernel becomes `Λ k − log k` and the numerical ratios `|Σ core| / (x log x)` are
`0.1386 / 0.1302 / 0.1279` at `x = 10³ / 10⁴ / 10⁵`. That is a diagnostic only;
three sample points do not establish an asymptotic statement.

Any conditional assembly whose hypothesis set contains that `t3` is therefore
vacuously true, regardless of how cleanly it compiles.

## What would be needed

`Σ Λ(n)λ(n+2) = o(x)` via Vaughan reduces to `T1n − T2n + T3n`. Individual sums
are of order `x log x`; only the *difference* is small. The correct object is the
paper's `prop:D` difference form `|Q_Y − Q_Y^maj|`, not any individual sum.