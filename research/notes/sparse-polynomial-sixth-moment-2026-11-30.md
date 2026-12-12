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

## Addendum: the cubic triple-fibre lemma (root theorem `Conjectures.Goldbach.CubicTripleFibre`)

For a cubic `P` and `(s,w) ∈ ℤ²` set `S = 3c₃s + 3c₂`,
`V = 27c₃²w − (9c₃c₁ − 3c₂²)S − 3(27c₃²c₀ − 9c₃c₁c₂ + 2c₂³)` and `K = S³ − V` (`Kfib P s w`):

```lean
theorem Conjectures.Goldbach.CubicTripleFibre (P : Polynomial ℤ) (hP : P.natDegree = 3)
    (A : Finset ℤ) (s w : ℤ) (hK : Kfib P s w ≠ 0) :
    #{(x₁,x₂,x₃) ∈ A³ : x₁+x₂+x₃ = s ∧ P(x₁)+P(x₂)+P(x₃) = w}
      ≤ 4 * ((Kfib P s w).natAbs.divisors).card ^ 2
```

Proof: the integer identity `27c₃²·P(x) = y³ + λy + μ` with `y = 3c₃x + c₂`,
`λ = 9c₃c₁ − 3c₂²`, `μ = 27c₃²c₀ − 9c₃c₁c₂ + 2c₂³` turns `(s,w)` into `(S,V)`; the identity
`(Σy)³ − Σy³ = 3(y₁+y₂)(y₂+y₃)(y₃+y₁)` gives `3·A₁A₂A₃ = K` with `A_i` the pairwise sums; the map
`(x₁,x₂,x₃) ↦ (A₁,A₂,A₃)` is injective, so `(|A₁|,|A₂|)` run over the divisors of `|K|`, `A₃` is
determined by `K`, and the signs give the factor `4`.

Paper corollary (not yet formalized): `K ≠ 0` gives `T(s,w) ≤ C(P,ε)M^ε`; the degenerate case
`K = 0` means some `x_i + x_j = −2c₂/(3c₃)` (a fixed constant), so `T ≤ N` and there are at most
`3N²` such triples; hence the two-parameter sixth moment for a general cubic,
`#{(a,b) ∈ A³×A³ : Σa = Σb, ΣP(a) = ΣP(b)} ≤ C M^ε|A|³`.
