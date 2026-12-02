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

## Negative result carried by `T3Uniform`

The task's natural Type-II hypothesis `t3` (`∀ F, |F| ≤ 1 → TotalT3Bound ...`)
is **false**. With `(Z,U,V) = (0,0,1)` and `F ≡ 1` one gets `T3_major = 0`,
`siftedR 0 ≡ 1`, `cV 1 r = log r`, so the inner sum collapses to `Λ k` and

```
T3n x 0 0 1 (fun _ => 1) = Σ_{x<k≤2x} Λ k = θ(2x) − θ(x) ~ x ,
```

which cannot be `≤ CD · x · (log x)^{-A}` for any fixed `CD` when `A ≥ 1`.
With the parameters the assembly actually uses (`Z = U = V = ⌊log x⌋`) one gets
`|T3n| ≍ 0.13 · x · log x`. See `t3_field_iff_abs_sum` for the machine-checked
reduction and `T3_sparse_eq_sum_core` for the kernel form.

Any conditional assembly whose hypothesis set contains that `t3` is therefore
vacuously true, regardless of how cleanly it compiles.

## What would be needed

`Σ Λ(n)λ(n+2) = o(x)` via Vaughan reduces to `T1n − T2n + T3n`. Each single sum
is of size `x log x`; only the *difference* is small. The correct object is the
paper's `prop:D` difference form `|Q_Y − Q_Y^maj|`, not any individual sum.
