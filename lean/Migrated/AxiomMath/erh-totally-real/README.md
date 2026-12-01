[![](https://axiommath.ai/favicon.ico)](https://axiommath.ai/)

# The extended Riemann hypothesis for totally real fields

This is a Lean 4 proof that the Dedekind zeta function of every totally real number field, and more generally the
L-function of every norm-composed Dirichlet character over a totally real or CM field, has no zeros with real part
greater than 1/2. The proof is conditional on three published theorems, which enter as axioms.

## Main results

The theorems are in [main.lean](main.lean). Each conclusion holds in the half-plane `1/2 < Re s`.

| Lean theorem | Statement |
|---|---|
| `totallyReal_normTwist` | `L_k(s, χ ∘ N_{k/ℚ}) ≠ 0` for `k` totally real and `χ` a Dirichlet character |
| `totallyReal_poleRemovedZeta` | `(s - 1) ζ_k(s) ≠ 0` for `k` totally real |
| `totallyReal_uniformSign` | `L_k(s, ξ) ≠ 0` for `ξ` a totally even or totally odd narrow ray-class character of a totally real `k` |
| `cm_normTwist` | `L_K(s, χ ∘ N_{K/ℚ}) ≠ 0` for `K` a CM field |
| `cm_poleRemovedZeta` | `(s - 1) ζ_K(s) ≠ 0` for `K` a CM field |
| `centralConj_normTwist` | the same for number fields with an automorphism acting as complex conjugation under every embedding |
| `centralConj_poleRemovedZeta` | the same for `(s - 1) ζ_K(s)` |

Here `L_K(s, ξ)` is the entire L-function of a ray-class character, with the pole of the principal character removed;
it is not the gamma-completed function.

## Assumptions

The three cited theorems are stated in [external.lean](external.lean), each next to its exact source, theorem number
and specialization. No other file declares an axiom.

* `External.averagedColmez`: X. Yuan and S.-W. Zhang, *On the averaged Colmez conjecture*, Ann. of Math. 187 (2018),
  Theorem 1.1.
* `External.dasguptaKakde`: S. Dasgupta and M. Kakde, *On the Brumer–Stark conjecture*, Ann. of Math. 197 (2023),
  Theorem 1.3.
* `External.dkswDyadicUnits`: S. Dasgupta, M. Kakde, J. Silliman and J. Wang, *The Brumer–Stark conjecture over Z*,
  arXiv:2310.16399v1, Theorem 1.1.

Each public theorem depends on these three axioms and the standard axioms `propext`, `Classical.choice` and
`Quot.sound`, and on nothing else. The repository does not prove the cited theorems.

## Building

With [elan](https://github.com/leanprover/elan) installed, run `lake build`. The project uses Lean 4.36.0 and depends
on [Mathlib](https://github.com/leanprover-community/mathlib4) and
[DedekindZetaZeroFree](https://github.com/AxiomMath/DedekindZetaZeroFree). To see the axioms of a theorem, add
`#print axioms LiteratureERH.totallyReal_poleRemovedZeta` (or another name from `main.lean`) to a file that
imports `main`.

## License

Apache 2.0. The proof builds on the Lean proof of the Generalized Riemann Hypothesis for Dirichlet L-functions by
Levent Alpöge and its readable edition; see [NOTICE](NOTICE) and [ATTRIBUTION.md](ATTRIBUTION.md).
