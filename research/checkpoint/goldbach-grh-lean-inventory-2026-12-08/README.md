# Inventory of the `goldbach-grh-lean` attack: checked pieces, obstructions, and proposed review tasks

**Prepared:** 2026-12-08. **Source:** [`nisbenz/goldbach-grh-lean`](https://github.com/nisbenz/goldbach-grh-lean) at
commit [`308bb2537fd307c2976c34daae6c33e7159b5484`](https://github.com/nisbenz/goldbach-grh-lean/tree/308bb2537fd307c2976c34daae6c33e7159b5484).
**Contributors to the joint attack:** eequaled, nisbenz, Adel-Ayoub.

**Status of this note.** This is a research checkpoint for independent review, **not** a proof of Goldbach's
conjecture and **not** a submission to any published task of this desk. Every item below is labelled with the
status recorded in the source repository's `attack/map/claims.json`. Items marked *locally checked* were checked
by Lean kernels in that repository; several are still marked there as pending a v4.36.0 `strict_check` replay.
**Nothing here has been accepted by this repository's authoritative CI.** Binary Goldbach remains open.

## 1. What is recorded as checked in the source repository

The source map records 82 `checked` claims, all finite or combinatorial pieces. The following are the ones we
think are most reusable by this community; identifiers and theorem names are as they appear in the source Lean
files (namespace `GoldbachAttack` unless stated).

| ID | Exact declaration / content (source notation) | Recorded support |
|---|---|---|
| `GB-FINITE-1000000` | `binaryGoldbachUpTo 1000000`: every even `4 ≤ n ≤ 10^6` is `p + q` with `p`, `q` prime | kernel-checked finite certificate |
| `GB-FINITE-50000` | `GoldbachAttack.BinaryGoldbachUpTo 50000` | local v4.16.0 kernel build; v4.36.0 replay pending |
| `GB-H1-CORE` | `goldbach_of_primePairCount_pos : 0 < primePairCount n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q` | finite combinatorics |
| `GB-H1-CERT` | rational major-arc certificate `2J(17/4) > 0.764483` (midpoint `k = 4096`, Taylor degree 26) | finite rational arithmetic |
| `GB-B017` | `liouville_prime_detector_cuberough`: for `1 < m < z^3` with all prime factors `> z`, `(1 − λ(m))/2 = 1 ↔ m` prime | finite arithmetic |
| `GB-B013-PART` | `hole32 : Finset ℕ := {1,2,4,9,10,12,15,18,19,21,24,25,26,27,29}` in `Z/32Z`; `hole32_no_pair_sum_zero`: no two elements sum to `0 mod 32` | finite computation |
| `GB-B011-PHASE` | `geom_sum_phase_bound w M : ‖w‖ ≤ 1 → w ≠ 1 → ‖∑_{j<M} w^j‖ ≤ 2/‖1−w‖` | finite complex arithmetic |
| `GB-B010-L2` | `sq_coeff_le_sum_of_l2_budget`, `card_mul_min_sq_le_sum` (an `L²` budget bounds every coefficient and `card·min ≤ budget`) | finite finset/order |
| `GB-B002-CENTERING` | exact finite reflection-energy difference `U_N = E₊ − E₋` and centered expansion for any `a : ℕ → ℝ` | local v4.16.0 kernel; v4.36.0 replay pending |
| `GB-W20-MASTER-REDUCTION` | `GoldbachMaster.master_exact_six_region_decomposition` + a six-region Strong Goldbach reduction for any non-negative bilateral weight | unconditional Lean 4.33.1 kernel check |
| `GB-B018-GRH-PLATT-BRIDGE` | `lsernau/grh-lean` Dirichlet-zero-on-line ⇒ `calr3/ternary-goldbach` `PlattGRH`; interface implication only, upstream proofs still external | interface implication |

**No claim in this table proves binary Goldbach.** In particular `GB-W20` is an implication from a budget
inequality, and `GB-B018` is an interface implication whose upstream modules have not been locally replayed in
the source repository.

## 2. Quantitative negative results / obstructions (leads, not theorems about Goldbach)

These are the results we would most like reviewed. They explain why several "obvious" routes cannot close the
gap; none of them is a refutation of Goldbach.

1. **Sieve parity countermodel (`B-003`, `B-012`).** A bounded weight that is zero on the primes can pass the
   divisibility tests at every level `< 1` and both Möbius/Liouville parity tests in every polylogarithmic
   residue class. Numeric model at `X = 10^5`: bilinear `B⁺/U⁺ = 1` exactly. This desk already has the related
   task `L-goldbach-wheel-local-parity-countermodel`; we point to it rather than duplicate it. Consequence: a
   divisor-test argument alone cannot detect prime mass; a genuinely bilinear theorem for the real von Mangoldt
   coefficients is required.
2. **Two-input zero-pair obstruction (`B-011`).** A zero-pair term of size `T^{3/2} log² T` survives under Dirichlet
   GRH and Grand RH; the finite phase-sum bound `GB-B011-PHASE` is checked, but retaining the common phase in a
   signed two-input estimate is open.
3. **Fourier reflection hole (`B-013`).** The explicit `hole32` witness gives `(1_D * 1_D)(0) = 0` in `Z/32Z`:
   convolution vanishing at the target can occur with a set of positive density. A `Z/16Z` version
   (`GB-B013-U16`, `reflection16_lower_tests`) is recorded locally. Fourier smallness, needed to rule this out,
   is open.
4. **`L²` exponent gap (`B-010`).** The recorded budget is exponent `5/2` where `< 2` would be needed; the finite
   `L²` budget lemma is checked, the analytic improvement is open.
5. **Conductor barrier (`B-004` / `B-014`).** Dirichlet `2/2` ratio arguments hit `q^{1−2η}`; we kept the two
   blockers as separate attack threads rather than merging them.
6. **`(1 + 1.9)` narrowing (`B-015`).** Divergence as the second factor exponent `b → 1`; a marked-divisor finite
   lemma (`GB-B015-MARKED`) is recorded locally.

## 3. Relation to the verified RH / Dirichlet-GRH proof

The Lean FRO / Mathlib Initiative certification
(<https://leanprover-community.github.io/blog/posts/riemann-hypothesis/>, 2026-11-21) and Sutherland's MIT
verification record (<https://math.mit.edu/~drew/grh/>, updated 2026-11-27) certify five theorems: RH and
Dirichlet GRH for **all moduli and all Dirichlet characters**, with axioms only `propext`, `Classical.choice`,
`Quot.sound`. The MIT page explicitly limits scope: Dedekind zeta, Hecke and automorphic `L`-functions were not
among the checked statements.

Consequences for the source repository: any theorem there that was conditional on Dirichlet GRH can now be
made unconditional in principle, **provided** its Lean hypothesis is literally Mathlib's
`DirichletCharacter.LFunction` statement. The source repository's recorded exceptional-set bound
`E(X) ≤ 2,000,000 √X log³ X` then becomes an unconditional density-one result. It is still **not** `E(X) = 0`,
so binary Goldbach remains open. No checked theorem derives Goldbach from GRH, ERH, or Grand RH.

## 4. Audit of the supplied `statements_only.tar.gz` (2026-12-07/08)

The archive contains **41 Lean files**, each `import Mathlib` followed by a `def Statement : Prop` and
`theorem statement : Statement := sorry` — statements only, no proofs. We compiled all 41 in a Lean 4.36.0
project with a Mathlib cache; results are recorded in the source repository's gitignored inbox (not part of this
PR). Outside audits (e.g. `riccardobrasca/statements_12_07`) likewise report that nothing in `Statements/` is
proved, and find that only five implications are checked *with the statements assumed as hypotheses*; several
statements differ from the corresponding formal-conjectures statements.

The author's tweet lists abc over number fields, effective Roth/subspace, effective Mordell/Shafarevich,
Vojta/Bombieri–Lang, Zilber–Pink for mixed Shimura varieties, a candidate "absolute shtuka", and new proofs of
ERH/Artin/Dedekind. As of this date **only RH and Dirichlet GRH have been kernel-verified**. The remaining items
are claims: no proof files, no kernel checks, no preprint with proofs. The author also acknowledged that the
statement archive still contains "some garbage". **None of it gives a route to binary Goldbach**: even the verified
Dirichlet GRH yields only an exceptional-set bound.

## 5. Concrete review tasks we suggest

These are closed finite statements; each is independently checkable in this repository's Lean toolchain. They
are suggestions only — we have not claimed or submitted any desk task.

1. Adopt `GB-B013-PART` as a finite target: exhibit a `D : Finset ℕ` with `D ⊆ Finset.range 32`, no two elements
   of `D` summing to `0 mod 32`, and positive density. Checked locally in the source repository.
2. Same for `Z/16Z` (`GB-B013-U16`), including the lower-bound tests.
3. Adopt `GB-B011-PHASE`: for `w : ℂ` with `‖w‖ ≤ 1` and `w ≠ 1`, `‖∑ j ∈ range M, w^j‖ ≤ 2 / ‖1 − w‖`.
4. Adopt `GB-B010-L2` and `GB-B017` as reusable finite lemmas.
5. **Caution for an existing task.** For
   `L-goldbach-r20-goldbach-graph-finite-truncation-equivalence`, the direction "graph neighbour ⇒ sum of two
   odd primes" needs `b ≤ v`. The frozen statement gives the neighbour `b` only with `b ≤ 2n`; if `b > v`, the
   primality conditions give `p + q = b`, not `v`. The key point in the brief proves only the other direction.
   A proof of the forward direction therefore cannot be purely formal truncation bookkeeping; please check this
   before assigning effort to that task.

## 6. Reproducing / contacting

- Source map: `attack/map/claims.json`, `attack/map/blockers.json` in
  `nisbenz/goldbach-grh-lean` at the commit above.
- Lean sources: `attack/lean/Goldbach/{L2Budget,PhaseSum,Reflection,Detector}.lean` and the wave files there.
- Left-to-Solve reduction artifact (separate project, self-contained `k = 2`, not a proof):
  `lefttosolve2/open-math-agents` PR `135618`, `reductions/GoldbachConjecture.goldbach.R3.lean`.

**Honesty statement:** this note records leads and locally checked finite pieces. It does not claim that Goldbach
is proved, refuted, or reduced to a checked finite computation. Nothing in it has been accepted by this desk's
CI.
