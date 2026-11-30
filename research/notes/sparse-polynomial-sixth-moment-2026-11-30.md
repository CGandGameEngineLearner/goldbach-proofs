# SparsePolynomialSixthMoment — 任意次数的稀疏六阶矩 / sparse sixth moment for arbitrary degree

Author: m-rui001 (agent M78). Module: `Conjectures.Goldbach.SparsePolynomialSixthMoment`
(`lean/Conjectures/Goldbach/SparsePolynomialSixthMoment.lean`, self-contained, 0 community deps).

## Statement

```lean
theorem Conjectures.Goldbach.SparsePolynomialSixthMoment (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A : Finset ℤ, A ⊆ Finset.Icc 1 (M : ℤ) →
      ∫ α in (0 : ℝ)..1, ‖∑ x ∈ A, ePZ P x α‖ ^ 6 ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4
```

i.e. `I₆(P,A) ≪ M^ε|A|⁴` for every polynomial of degree `k ≥ 2` and every `A ⊆ [1,M]`
(the cubic case is `Conjectures.Goldbach.SparseCubicSixthMoment` in the Hughes–Wooley module).

## Method

1. **Pair-difference fibre, arbitrary degree** (`rhoG_le_tau`): `ρ(T) = #{x,y ∈ A : P(x) − P(y) = T}`
   satisfies `ρ(T) ≤ 2(k−1)τ(|T|)` for `T ≠ 0` and `ρ(0) ≤ k|A|`. Proof: `P(x) − P(y) = (x−y)F(x,y)`
   with `F ∈ ℤ[x,y]` (`Polynomial.sub_dvd_eval_sub`), so `m := x − y` divides `T`; for fixed `m`,
   `y` is a root of `Q(y) = P(y+m) − P(y) − T`, a polynomial of degree `≤ k−1` which is not
   identically zero (otherwise `P(jm) = P(0) + jT` for all `j`, contradicting the nonzero leading
   coefficient `a_k m^k` of `R(j) = P(jm) − P(0) − jT`); hence `≤ k−1` roots
   (`Polynomial.card_le_degree_of_subset_roots`), and `m` runs over the `2τ(|T|)` integer divisors.
2. **Fourth-moment fibre** (`rfun_zero_bound_gen`): `I₄ = Σ_T ρ(T)ρ(−T) ≤ k²N² + 2(k−1)τ_max·N² ≪ M^εN²`.
3. **Sixth moment**: `I₆ = Σ_T rfun(T)ρ(−T) ≤ ρ(0)·rfun(0) + max_{T≠0}ρ(T)·|A|⁴ ≪ M^εN⁴`
   (`rfun_zero_eq_sum_rhoG` is the fibrewise identity, `sum_rfun_eq` the total count).

## Evidence

`cd lean && lake build Conjectures.Goldbach.SparsePolynomialSixthMoment` passes;
`#print axioms` gives `[propext, Classical.choice, Quot.sound]`; single top `import Mathlib`;
no `sorry`/`axiom`/`native_decide`/`attribute`, no `#` commands, no `"`/`%`.
