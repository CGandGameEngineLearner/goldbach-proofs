import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Order
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.Antidiag.Finsupp
import Mathlib.Data.Finsupp.Weight
import Mathlib.Tactic.LinearCombination

/-!
# Integrality and reduction of the scaled logarithm of a contracting endomorphism (node C3a)

Source: `h1-full-proof-audit.md`, §3, lines 114–131: "Multiplication by pi is pi0 times an
integral invertible companion matrix plus an integral nonlinear part. Degree-by-degree inversion
of `U -> M U - pi0^(n-1) U(MZ)`, `n >= 2`, is integral: after multiplying by `M^-1`, the second
term is a strict valuation contraction. This proves integrality of the scaled exponential and
logarithm. Their exact reduced relation is (3) ... modulo the maximal ideal".

This file proves the general algebraic statement behind these lines, for the logarithm.

Let `O` be a commutative ring, `π0` an element of its Jacobson radical, `M` a square matrix over
`O` with invertible determinant, indexed by a finite type `σ`, and `N' : σ → MvPowerSeries σ O`
a family of series with no terms of degree `≤ 1`. Put `P i = π0 · (∑ j, M i j · X j + N' i)`
(`mulPi`). Let `φ : O →+* K` be a ring homomorphism such that `φ π0` is not a zero divisor.
A logarithm is a family `L : σ → MvPowerSeries σ K` with `L i ≡ X i` modulo degree 2 and
`L i ∘ P = π0 · ∑ j, M i j · L j`.

## Main results

* `isUnit_det_sub_smul`, `inv_sub_smul_sub_inv_mem` (S2): if `det A` is a unit and `π` is in the
  Jacobson radical, then `det (A - π • B)` is a unit and `(A - π • B)⁻¹ ≡ A⁻¹` modulo `π`.
* `coeff_subst_mulPi`, `coeff_subst_mulPi_of_two_le` (S1): the coefficient of a monomial of
  degree `n` in `f ∘ P`, as a finite sum over exponents of degree `≤ n`, and its split form.
* `exists_coeff_eq` (S3): the induction on the degree.
* `coeff_mem_range` (L1): every coefficient of the logarithm is in the range of `φ`.
* `coeff_sub_mem_span` (L2): if `φ` is injective, an integral coefficient of the logarithm in
  degree `≥ 2` is congruent modulo `π0` to the coefficient of `M⁻¹ N'`.
-/

open MvPowerSeries Matrix
open scoped Kronecker

namespace Tate.ScaledLogarithm

variable {O K : Type*} [CommRing O] [CommRing K]

/-! ### (S2) The linear algebra -/

section LinearAlgebra

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The determinant of `A - π • B` is congruent to the determinant of `A` modulo `π` (audit
lines 117–121: the second term of `U -> M U - pi0^(n-1) U(MZ)` is a contraction). -/
theorem det_sub_smul_sub_det_mem (π : O) (A B : Matrix ι ι O) :
    (A - π • B).det - A.det ∈ Ideal.span {π} := by
  rw [← Ideal.Quotient.eq, RingHom.map_det, RingHom.map_det]
  congr 1
  ext p q
  simp [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self π)]

/-- (S2) If `det A` is a unit and `π` is in the Jacobson radical, then `det (A - π • B)` is a
unit (audit lines 117–121: "Degree-by-degree inversion ... is integral"). -/
theorem isUnit_det_sub_smul {π : O} (hπ : π ∈ Ideal.jacobson (⊥ : Ideal O))
    (A B : Matrix ι ι O) (hA : IsUnit A.det) : IsUnit (A - π • B).det := by
  have hj : (A - π • B).det - A.det ∈ Ideal.jacobson (⊥ : Ideal O) :=
    (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ)) (det_sub_smul_sub_det_mem π A B)
  obtain ⟨u, hu⟩ := hA
  rw [Ideal.jacobson_bot] at hj
  have h1 := (Ring.mem_jacobson_iff.mp hj) (↑u⁻¹ : O)
  have h2 : (A - π • B).det = (((A - π • B).det - A.det) * ↑u⁻¹ + 1) * u := by
    rw [← hu, add_mul, mul_assoc, Units.inv_mul, mul_one, one_mul, sub_add_cancel]
  rw [h2]
  exact h1.mul u.isUnit

/-- (S2) If `det A` is a unit and `π` is in the Jacobson radical, then every entry of
`(A - π • B)⁻¹ - A⁻¹` is a multiple of `π` (audit lines 117–121). -/
theorem inv_sub_smul_sub_inv_mem {π : O} (hπ : π ∈ Ideal.jacobson (⊥ : Ideal O))
    (A B : Matrix ι ι O) (hA : IsUnit A.det) (p q : ι) :
    (A - π • B)⁻¹ p q - A⁻¹ p q ∈ Ideal.span {π} := by
  have hD := isUnit_det_sub_smul hπ A B hA
  have h3 : (A - π • B)⁻¹ * (A - (A - π • B)) * A⁻¹ = (A - π • B)⁻¹ - A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ hD, Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ hA, Matrix.one_mul, Matrix.mul_one]
  have h : (A - π • B)⁻¹ - A⁻¹ = π • ((A - π • B)⁻¹ * B * A⁻¹) := by
    rw [← h3, sub_sub_cancel, Matrix.mul_smul, Matrix.smul_mul]
  have h' := congrFun (congrFun h p) q
  rw [Matrix.sub_apply] at h'
  rw [h', Matrix.smul_apply, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π)

/-- Transport of (S2) along a ring homomorphism `φ : O →+* K`: a solution over `K` of a linear
system with integral invertible matrix and integral right-hand side is integral (audit lines
117–121). -/
theorem eq_map_inv_mulVec (φ : O →+* K) (D : Matrix ι ι O) (hD : IsUnit D.det) (u : ι → K)
    (w : ι → O) (h : (D.map φ) *ᵥ u = φ ∘ w) : u = φ ∘ (D⁻¹ *ᵥ w) := by
  funext p
  have h1 : (D⁻¹.map φ) *ᵥ ((D.map φ) *ᵥ u) = u := by
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ hD,
      Matrix.map_one _ (map_zero φ) (map_one φ), Matrix.one_mulVec]
  rw [Function.comp_apply, RingHom.map_mulVec, ← h, h1]

/-- The product of `M' ⊗ 1` with a vector, at the index `(i, m)`. -/
theorem kronecker_one_mulVec {R σ τ : Type*} [CommRing R] [Fintype σ] [Fintype τ]
    [DecidableEq τ] (M' : Matrix σ σ R) (v : σ × τ → R) (i : σ) (m : τ) :
    ((M' ⊗ₖ (1 : Matrix τ τ R)) *ᵥ v) (i, m) = ∑ j, M' i j * v (j, m) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.kroneckerMap_apply]

end LinearAlgebra

/-! ### The series `P i = π0 · (∑ j, M i j · X j + N' i)` -/

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The series `∑ k, M j k · X k + N' j`: the "integral invertible companion matrix plus an
integral nonlinear part" of audit lines 115–116. -/
noncomputable def companion (M : Matrix σ σ O) (N' : σ → MvPowerSeries σ O) (j : σ) :
    MvPowerSeries σ O :=
  (∑ k, C (M j k) * X k) + N' j

/-- The series `P j = π0 · (∑ k, M j k · X k + N' j)`: "Multiplication by pi is pi0 times an
integral invertible companion matrix plus an integral nonlinear part" (audit lines 115–116). -/
noncomputable def mulPi (π0 : O) (M : Matrix σ σ O) (N' : σ → MvPowerSeries σ O) (j : σ) :
    MvPowerSeries σ O :=
  C π0 * companion M N' j

/-- The monomial `X ^ e` evaluated at the series `companion M N'`: the product over `s` of
`(companion M N' s) ^ (e s)`. Its coefficients are the entries of the map `U -> U(MZ)` of audit
line 119. -/
noncomputable def monomialSubst (M : Matrix σ σ O) (N' : σ → MvPowerSeries σ O)
    (e : σ →₀ ℕ) : MvPowerSeries σ O :=
  e.prod fun s k ↦ companion M N' s ^ k

variable (σ) in
/-- The finite set of exponents of degree `n` in the variables `σ`. -/
def degreeFinset (n : ℕ) : Finset (σ →₀ ℕ) :=
  Finset.finsuppAntidiag Finset.univ n

/-- An exponent is in `degreeFinset σ n` if and only if its degree is `n`. -/
theorem mem_degreeFinset {n : ℕ} {e : σ →₀ ℕ} : e ∈ degreeFinset σ n ↔ e.degree = n := by
  simp [degreeFinset, Finsupp.degree_eq_sum]

variable {π0 : O} {M : Matrix σ σ O} {N' : σ → MvPowerSeries σ O}

omit [DecidableEq σ] in
/-- The series `companion M N' j` has constant coefficient zero when `N'` has no terms of
degree `≤ 1`. -/
theorem constantCoeff_companion (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (j : σ) :
    constantCoeff (companion M N' j) = 0 := by
  have h0 : constantCoeff (N' j) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    exact hN j 0 (by simp)
  simp [companion, h0]

/-- In degree `≥ 2` the coefficients of `companion M N' j` are those of `N' j`. -/
theorem coeff_companion {m : σ →₀ ℕ} (hm : 2 ≤ m.degree) (j : σ) :
    coeff m (companion M N' j) = coeff m (N' j) := by
  rw [companion, map_add, map_sum, Finset.sum_eq_zero, zero_add]
  intro k _
  rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
  rintro rfl
  simp at hm

omit [DecidableEq σ] in
/-- The series `monomialSubst M N' e` has no terms of degree less than the degree of `e`. -/
theorem coeff_monomialSubst_eq_zero (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0)
    {m e : σ →₀ ℕ} (h : m.degree < e.degree) : coeff m (monomialSubst M N' e) = 0 := by
  apply coeff_of_lt_order
  calc (m.degree : ℕ∞) < (e.degree : ℕ∞) := by exact_mod_cast h
    _ = ∑ i ∈ e.support, (e i : ℕ∞) := by rw [Finsupp.degree_apply]; push_cast; rfl
    _ ≤ ∑ i ∈ e.support, (companion M N' i ^ e i).order :=
      Finset.sum_le_sum fun i _ ↦
        le_order_pow_of_constantCoeff_eq_zero _ (constantCoeff_companion hN i)
    _ ≤ (monomialSubst M N' e).order := le_order_prod _ _

omit [DecidableEq σ] in
/-- The series `monomialSubst M N'` at the exponent of a variable is `companion M N'`. -/
theorem monomialSubst_single (j : σ) :
    monomialSubst M N' (Finsupp.single j 1) = companion M N' j := by
  simp [monomialSubst]

omit [DecidableEq σ] in
/-- The monomial `X ^ e` evaluated at the image of `P` under `φ` is `φ π0 ^ |e|` times the image
of `monomialSubst M N' e`. -/
theorem prod_map_mulPi (φ : O →+* K) (e : σ →₀ ℕ) :
    (e.prod fun s k ↦ (map φ (mulPi π0 M N' s)) ^ k) =
      C (φ π0 ^ e.degree) * map φ (monomialSubst M N' e) := by
  simp only [mulPi, monomialSubst, Finsupp.prod, map_mul, map_C, mul_pow,
    Finset.prod_mul_distrib, map_prod, map_pow, Finsupp.degree_apply,
    Finset.prod_pow_eq_pow_sum]

/-! ### (S1) The coefficient formula -/

/-- (S1) The coefficient of a monomial `m` in `f ∘ P`: the finite sum, over the exponents `e` of
degree `k ≤ |m|`, of `π0 ^ k` times the coefficient of `m` in `monomialSubst M N' e` times the
coefficient of `e` in `f` (audit lines 117–121). -/
theorem coeff_subst_mulPi (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (φ : O →+* K)
    (f : MvPowerSeries σ K) (m : σ →₀ ℕ) :
    coeff m (f.subst fun j ↦ map φ (mulPi π0 M N' j)) =
      ∑ k ∈ Finset.range (m.degree + 1), ∑ e ∈ degreeFinset σ k,
        φ π0 ^ k * (φ (coeff m (monomialSubst M N' e)) * coeff e f) := by
  have ha : HasSubst (fun j ↦ map φ (mulPi π0 M N' j)) :=
    hasSubst_of_constantCoeff_zero fun s ↦ by simp [mulPi, constantCoeff_companion hN]
  have hdis : Set.PairwiseDisjoint (↑(Finset.range (m.degree + 1))) (degreeFinset σ) := by
    intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun e ha hb ↦
      hab ((mem_degreeFinset.mp ha).symm.trans (mem_degreeFinset.mp hb))
  have hrhs : ∑ k ∈ Finset.range (m.degree + 1), ∑ e ∈ degreeFinset σ k,
      φ π0 ^ k * (φ (coeff m (monomialSubst M N' e)) * coeff e f) =
      ∑ e ∈ (Finset.range (m.degree + 1)).biUnion (degreeFinset σ),
        φ π0 ^ e.degree * (φ (coeff m (monomialSubst M N' e)) * coeff e f) := by
    rw [Finset.sum_biUnion hdis]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun e he ↦ by
      rw [mem_degreeFinset.mp he]
  rw [coeff_subst ha, hrhs, finsum_eq_sum_of_support_subset]
  · refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [prod_map_mulPi, coeff_C_mul, coeff_map, smul_eq_mul]
    ring
  · intro e he
    by_contra hne
    apply he
    have hlt : m.degree < e.degree := by
      by_contra hle
      exact hne (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨e.degree, Finset.mem_range.mpr (by omega), mem_degreeFinset.mpr rfl⟩))
    simp only
    rw [prod_map_mulPi, coeff_C_mul, coeff_map, coeff_monomialSubst_eq_zero hN hlt]
    simp

omit [Fintype σ] [DecidableEq σ] in
/-- An exponent of degree one is the exponent of a variable. -/
theorem exists_eq_single_of_degree_eq_one {e : σ →₀ ℕ} (h : e.degree = 1) :
    ∃ j, e = Finsupp.single j 1 := by
  have h' : e ∈ {d : σ →₀ ℕ | d.degree = 1} := h
  rw [← Finsupp.range_single_one] at h'
  obtain ⟨j, hj⟩ := h'
  exact ⟨j, hj.symm⟩

/-- (S1), split form: for a series `f` with `f ≡ X i` modulo degree 2 and a monomial `m` of
degree `n + 2`, the coefficient of `m` in `f ∘ P` is the sum of the term `π0 · coeff m (N' i)`
from the exponents of degree 1, the terms from the exponents of degree `k + 2 < n + 2`, which
carry `π0 ^ (k + 2)`, and the terms from the exponents of degree `n + 2`, which carry
`π0 ^ (n + 2)` (audit lines 117–121). -/
theorem coeff_subst_mulPi_of_two_le (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0)
    (φ : O →+* K) {f : MvPowerSeries σ K} {i : σ} (hf0 : constantCoeff f = 0)
    (hf1 : ∀ j, coeff (Finsupp.single j 1) f = if j = i then 1 else 0) (n : ℕ)
    {m : σ →₀ ℕ} (hm : m.degree = n + 2) :
    coeff m (f.subst fun j ↦ map φ (mulPi π0 M N' j)) =
      φ π0 * φ (coeff m (N' i)) +
      φ π0 ^ 2 * (∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        φ π0 ^ k * (φ (coeff m (monomialSubst M N' e)) * coeff e f)) +
      φ π0 ^ (n + 2) * ∑ e ∈ degreeFinset σ (n + 2),
        φ (coeff m (monomialSubst M N' e)) * coeff e f := by
  have h0 : ∑ e ∈ degreeFinset σ 0,
      φ π0 ^ 0 * (φ (coeff m (monomialSubst M N' e)) * coeff e f) = 0 := by
    have : degreeFinset σ 0 = {0} := by simp [degreeFinset]
    rw [this, Finset.sum_singleton, coeff_zero_eq_constantCoeff_apply, hf0]
    simp
  have h1 : ∑ e ∈ degreeFinset σ (0 + 1),
      φ π0 ^ (0 + 1) * (φ (coeff m (monomialSubst M N' e)) * coeff e f) =
      φ π0 * φ (coeff m (N' i)) := by
    rw [Finset.sum_eq_single (Finsupp.single i 1)]
    · rw [monomialSubst_single, coeff_companion (by omega), hf1, ite_eq_left rfl]
      ring
    · intro e he hne
      obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one (mem_degreeFinset.mp he)
      rw [hf1, ite_eq_right (fun hji ↦ hne (by rw [hji])), mul_zero, mul_zero]
    · intro hni
      exact absurd (mem_degreeFinset.mpr (by simp)) hni
  have h2 : ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 1 + 1),
      φ π0 ^ (k + 1 + 1) * (φ (coeff m (monomialSubst M N' e)) * coeff e f) =
      φ π0 ^ 2 * (∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        φ π0 ^ k * (φ (coeff m (monomialSubst M N' e)) * coeff e f)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ ↦ by ring
  rw [coeff_subst_mulPi hN, hm, Finset.sum_range_succ, Finset.sum_range_succ',
    Finset.sum_range_succ', h0, h1, h2, ← Finset.mul_sum]
  ring

/-! ### (S3) The induction on the degree -/

/-- The equation of degree `n + 2` for the coefficients of a logarithm, after cancelling one
factor `π0`: `∑ j, M i j · u j m - π0 ^ (n + 1) · ∑_{|e| = n + 2} c e m · u i e` equals
`coeff m (N' i)` plus `π0` times a combination of the coefficients `u i e` of lower degree
(audit lines 117–121: "Degree-by-degree inversion of `U -> M U - pi0^(n-1) U(MZ)`"). -/
theorem coeff_logarithm_eq (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (φ : O →+* K)
    (hnzd : ∀ a : K, φ π0 * a = 0 → a = 0) {L : σ → MvPowerSeries σ K}
    (hL0 : ∀ i, constantCoeff (L i) = 0)
    (hL1 : ∀ i j, coeff (Finsupp.single j 1) (L i) = if j = i then 1 else 0)
    (hfe : ∀ i, (L i).subst (fun j ↦ map φ (mulPi π0 M N' j)) =
      C (φ π0) * ∑ j, C (φ (M i j)) * L j)
    (i : σ) (n : ℕ) {m : σ →₀ ℕ} (hm : m.degree = n + 2) :
    ∑ j, φ (M i j) * coeff m (L j) - φ π0 ^ (n + 1) * ∑ e ∈ degreeFinset σ (n + 2),
        φ (coeff m (monomialSubst M N' e)) * coeff e (L i) =
      φ (coeff m (N' i)) + φ π0 * ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
        φ π0 ^ k * (φ (coeff m (monomialSubst M N' e)) * coeff e (L i)) := by
  have h := congrArg (coeff m) (hfe i)
  rw [coeff_subst_mulPi_of_two_le hN φ (hL0 i) (hL1 i) n hm, coeff_C_mul, map_sum] at h
  simp only [coeff_C_mul] at h
  rw [← sub_eq_zero]
  apply hnzd
  linear_combination (-1 : K) * h

/-- (S3) The induction on the degree, giving (L1) and (L2) together: for a logarithm `L` of
`P = π0 · (M X + N')`, every coefficient `coeff m (L i)` is the image under `φ` of an element
`a` of `O`, and when `m` has degree `≥ 2` this `a` can be taken congruent modulo `π0` to the
coefficient of `m` in `∑ j, M⁻¹ i j · N' j` (audit lines 117–124: "This proves integrality of
the scaled exponential and logarithm. Their exact reduced relation is (3)"). -/
theorem exists_coeff_eq (hπ : π0 ∈ Ideal.jacobson (⊥ : Ideal O)) (hM : IsUnit M.det)
    (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (φ : O →+* K)
    (hnzd : ∀ a : K, φ π0 * a = 0 → a = 0) {L : σ → MvPowerSeries σ K}
    (hL0 : ∀ i, constantCoeff (L i) = 0)
    (hL1 : ∀ i j, coeff (Finsupp.single j 1) (L i) = if j = i then 1 else 0)
    (hfe : ∀ i, (L i).subst (fun j ↦ map φ (mulPi π0 M N' j)) =
      C (φ π0) * ∑ j, C (φ (M i j)) * L j)
    (n : ℕ) (i : σ) (m : σ →₀ ℕ) (hm : m.degree = n) :
    ∃ a : O, φ a = coeff m (L i) ∧
      (2 ≤ n → a - ∑ j, M⁻¹ i j * coeff m (N' j) ∈ Ideal.span {π0}) := by
  induction n using Nat.strong_induction_on generalizing i m with
  | _ n ih =>
  rcases n with _ | _ | n
  · have hm0 : m = 0 := (Finsupp.degree_eq_zero_iff m).mp hm
    subst hm0
    exact ⟨0, by rw [map_zero, coeff_zero_eq_constantCoeff_apply, hL0], fun h ↦ by omega⟩
  · obtain ⟨j, rfl⟩ := exists_eq_single_of_degree_eq_one hm
    refine ⟨if j = i then 1 else 0, ?_, fun h ↦ by omega⟩
    rw [hL1]
    split_ifs <;> simp
  · have ih' : ∀ j e, e.degree < n + 2 → ∃ a, φ a = coeff e (L j) :=
      fun j e he ↦ (ih _ he j e rfl).imp fun a h ↦ h.1
    choose! b hb using ih'
    let S := degreeFinset σ (n + 2)
    let A : Matrix (σ × S) (σ × S) O := M ⊗ₖ (1 : Matrix S S O)
    let B : Matrix (σ × S) (σ × S) O := Matrix.of fun p q ↦
      if p.1 = q.1 then π0 ^ n * coeff (p.2 : σ →₀ ℕ) (monomialSubst M N' q.2) else 0
    let r : σ × S → O := fun p ↦ ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
      π0 ^ k * (coeff (p.2 : σ →₀ ℕ) (monomialSubst M N' e) * b p.1 e)
    let w : σ × S → O := fun p ↦ coeff (p.2 : σ →₀ ℕ) (N' p.1) + π0 * r p
    let u : σ × S → K := fun p ↦ coeff (p.2 : σ →₀ ℕ) (L p.1)
    have hA : IsUnit A.det := by
      rw [Matrix.det_kronecker, Matrix.det_one, one_pow, mul_one]
      exact hM.pow _
    have hD := isUnit_det_sub_smul hπ A B hA
    have hsys : ((A - π0 • B).map φ) *ᵥ u = φ ∘ w := by
      funext ⟨i', ⟨m', hm'⟩⟩
      have hk := coeff_logarithm_eq hN φ hnzd hL0 hL1 hfe i' n (mem_degreeFinset.mp hm')
      have hr : φ (w (i', ⟨m', hm'⟩)) = φ (coeff m' (N' i')) +
          φ π0 * ∑ k ∈ Finset.range n, ∑ e ∈ degreeFinset σ (k + 2),
            φ π0 ^ k * (φ (coeff m' (monomialSubst M N' e)) * coeff e (L i')) := by
        simp only [w, r, map_add, map_mul, map_sum, map_pow]
        congr 2
        refine Finset.sum_congr rfl fun k hk ↦ Finset.sum_congr rfl fun e he ↦ ?_
        rw [hb i' e (by
          have := mem_degreeFinset.mp he
          have := Finset.mem_range.mp hk
          omega)]
      have hmap : (A - π0 • B).map φ = (A.map φ) - φ π0 • B.map φ := by
        ext p q
        simp
      have h1 : ((A.map φ) *ᵥ u) (i', ⟨m', hm'⟩) = ∑ j, φ (M i' j) * coeff m' (L j) := by
        have hA' : A.map φ = (M.map φ) ⊗ₖ (1 : Matrix S S K) := by
          ext p q
          simp [A, Matrix.kroneckerMap_apply, Matrix.one_apply, apply_ite φ]
        rw [hA', kronecker_one_mulVec]
        rfl
      have h2 : ((B.map φ) *ᵥ u) (i', ⟨m', hm'⟩) = φ π0 ^ n * ∑ e ∈ degreeFinset σ (n + 2),
          φ (coeff m' (monomialSubst M N' e)) * coeff e (L i') := by
        rw [Finset.mul_sum, ← Finset.sum_coe_sort (degreeFinset σ (n + 2))]
        simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.map_apply, B,
          Matrix.of_apply, apply_ite φ, map_zero, ite_mul, zero_mul, map_mul, map_pow, u]
        rw [Finset.sum_comm]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
        rfl
      rw [Function.comp_apply, hr, ← hk, hmap, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Pi.sub_apply, Pi.smul_apply, h1, h2, smul_eq_mul]
      ring
    have hu := eq_map_inv_mulVec φ _ hD u w hsys
    have hmS : m ∈ S := mem_degreeFinset.mpr hm
    refine ⟨((A - π0 • B)⁻¹ *ᵥ w) (i, ⟨m, hmS⟩), (congrFun hu (i, ⟨m, hmS⟩)).symm, fun _ ↦ ?_⟩
    have e1 : ((A - π0 • B)⁻¹ *ᵥ w) (i, ⟨m, hmS⟩) - (A⁻¹ *ᵥ w) (i, ⟨m, hmS⟩) ∈
        Ideal.span {π0} := by
      rw [← Pi.sub_apply, ← Matrix.sub_mulVec]
      refine Ideal.sum_mem _ fun q _ ↦ Ideal.mul_mem_right _ _ ?_
      exact inv_sub_smul_sub_inv_mem hπ A B hA _ _
    have e2 : (A⁻¹ *ᵥ w) (i, ⟨m, hmS⟩) - ∑ j, M⁻¹ i j * coeff m (N' j) ∈ Ideal.span {π0} := by
      have hA' : A⁻¹ = M⁻¹ ⊗ₖ (1 : Matrix S S O) := by
        rw [Matrix.inv_kronecker, inv_one]
      have : (A⁻¹ *ᵥ w) (i, ⟨m, hmS⟩) - ∑ j, M⁻¹ i j * coeff m (N' j) =
          π0 * ∑ j, M⁻¹ i j * r (j, ⟨m, hmS⟩) := by
        rw [hA', kronecker_one_mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [w]
        ring
      rw [this]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self π0)
    have := Ideal.add_mem _ e1 e2
    rwa [sub_add_sub_cancel] at this

/-! ### (L1) and (L2) -/

/-- (L1) Integrality of the scaled logarithm (audit lines 121–122: "This proves integrality of
the scaled exponential and logarithm"): if `π0` is in the Jacobson radical of `O`, `det M` is a
unit, `N'` has no terms of degree `≤ 1`, `φ π0` is not a zero divisor of `K`, and `L` is a
logarithm of `P = π0 · (M X + N')` over `K`, then every coefficient of every `L i` is in the
range of `φ`. -/
theorem coeff_mem_range (hπ : π0 ∈ Ideal.jacobson (⊥ : Ideal O)) (hM : IsUnit M.det)
    (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (φ : O →+* K)
    (hnzd : ∀ a : K, φ π0 * a = 0 → a = 0) {L : σ → MvPowerSeries σ K}
    (hL0 : ∀ i, constantCoeff (L i) = 0)
    (hL1 : ∀ i j, coeff (Finsupp.single j 1) (L i) = if j = i then 1 else 0)
    (hfe : ∀ i, (L i).subst (fun j ↦ map φ (mulPi π0 M N' j)) =
      C (φ π0) * ∑ j, C (φ (M i j)) * L j)
    (i : σ) (d : σ →₀ ℕ) : ∃ a : O, φ a = coeff d (L i) :=
  (exists_coeff_eq hπ hM hN φ hnzd hL0 hL1 hfe d.degree i d rfl).imp fun _ h ↦ h.1

/-- (L2) Reduction of the scaled logarithm (audit lines 122–131, "Their exact reduced relation
is (3) ... modulo the maximal ideal"): under the hypotheses of `coeff_mem_range` and with `φ`
injective, if `a` is the element of `O` with image `coeff d (L i)` and `d` has degree `≥ 2`,
then `a` is congruent modulo `π0` to the coefficient of `d` in `∑ j, M⁻¹ i j · N' j`. So the
reduced logarithm is `X i + ∑ j, M⁻¹ i j · N' j`. -/
theorem coeff_sub_mem_span (hπ : π0 ∈ Ideal.jacobson (⊥ : Ideal O)) (hM : IsUnit M.det)
    (hN : ∀ i d, d.degree ≤ 1 → coeff d (N' i) = 0) (φ : O →+* K)
    (hφ : Function.Injective φ)
    (hnzd : ∀ a : K, φ π0 * a = 0 → a = 0) {L : σ → MvPowerSeries σ K}
    (hL0 : ∀ i, constantCoeff (L i) = 0)
    (hL1 : ∀ i j, coeff (Finsupp.single j 1) (L i) = if j = i then 1 else 0)
    (hfe : ∀ i, (L i).subst (fun j ↦ map φ (mulPi π0 M N' j)) =
      C (φ π0) * ∑ j, C (φ (M i j)) * L j)
    (i : σ) (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) (a : O) (ha : φ a = coeff d (L i)) :
    a - ∑ j, M⁻¹ i j * coeff d (N' j) ∈ Ideal.span {π0} := by
  obtain ⟨a', ha', h⟩ := exists_coeff_eq hπ hM hN φ hnzd hL0 hL1 hfe d.degree i d rfl
  rw [hφ (ha.trans ha'.symm)]
  exact h hd

end Tate.ScaledLogarithm
