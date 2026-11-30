# Endpoint parameter monotonicity

This reference proof isolates the elementary order structure of the parameter

$$
\tau(a,\varepsilon)=\frac{a-1}{a}-\varepsilon
$$

used in the Pan–Ding switched-semiprime endpoint reduction. The registered
catalogue entry is
[`L-goldbach-panding-endpoint-bound`](../../problems/goldbach/routes/explicit-sieve-analytic-inputs/tasks/L-goldbach-panding-endpoint-bound.json),
whose source is [Pan–Ding (1975)](https://doi.org/10.1007/BF02006964).

## New results

The Lean module proves:

1. `ε₁ < ε₂` implies `τ(a, ε₂) < τ(a, ε₁)` for every real `a`.
2. `τ` is strictly increasing in `a` on the positive half-line.
3. The endpoint interval has the exact preimage

   $$
   \frac{2}{9}<\tau(a,\varepsilon)<\frac{1}{2}
   \quad\Longleftrightarrow\quad
   \frac{a-1}{a}-\frac12
   <\varepsilon<
   \frac{a-1}{a}-\frac29.
   $$

4. On `3/2 < a < 2` and
   `0 < ε < (1/3)((a-1)/a)`, the sharper comparison

   $$
   \frac23\frac{a-1}{a}<\tau(a,\varepsilon)
   $$

   holds, together with `2/9 < τ < 1/2` and positivity of
   `log((1-τ)/τ)`.

5. On the same range, both
   `log((1-τ)/τ)` and `ε log((1-τ)/τ)` strictly increase with `ε`.

The exact preimage in item 3 is strictly more informative than the sufficient
`ε` bound. It also shows that the existing bound becomes exact only at the
closed limiting parameter value `a = 3/2`.

## Scope

This is an independent parameter-algebra artifact. It does not prove the
Pan–Ding semiprime counting theorem, the endpoint sieve estimate, or any new
Goldbach implication. It is intended to remove repeated arithmetic and
monotonicity boilerplate from future formalizations of reductions using the
same parameter.

## Verification

The repository pins Lean 4.36.0 and the Mathlib revision in
`lean/lake-manifest.json`. From the repository root:

```powershell
cd lean
lake env lean --version
lake env lean ../research/reference-proofs/EndpointParameterMonotonicity.lean
```

The module imports only `Mathlib`, contains no `sorry`, and uses no project
axioms or imported verified modules. The public theorem names are
`Conjectures.Goldbach.EndpointParameterExactRange` and
`Conjectures.Goldbach.EndpointParameterMonotonicity`; the logarithmic
monotonicity and error-factor versions are also exposed as public theorems.
