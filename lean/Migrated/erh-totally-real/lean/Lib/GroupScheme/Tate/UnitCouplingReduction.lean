import Lib.GroupScheme.Tate.ScaledExponential
import Mathlib

/-!
# The algebra of the unit coupling (node H1.UC)

This file proves the algebraic part of equation (9) of `h1-full-proof-audit.md` §5: the unit
coefficients of the logarithmic derivative `h_j` in scaled Lie coordinates, deduced from the
kernel congruence (8) and from the scaled exponential.

## Dictionary with the audit

`K` is an ultrametric normed field, `p` a prime number with `‖p‖ < 1`, and `σ` a finite type of
variables (the scaled formal coordinates; the same type indexes the scaled Lie coordinates).

* `E : σ → MvPowerSeries σ K` is the scaled exponential (`Tate.ScaledExponential`): an integral
  family with zero constant terms and `E x ≡ X x` modulo degree 2, expressing the scaled formal
  coordinates in the scaled Lie coordinates.
* `i₀ : σ` is the last mark before the conjugate of `j`, and `dd` (with `1 ≤ dd`) is the distance.
* `Ds : MvPowerSeries σ K` is the normalised function `(t_j / t_*) · D_j(tY)` in scaled formal
  coordinates. By the kernel congruence (8), `D_j ≡ u · x_i ^ (p ^ d)` on the kernel modulo `p`
  with `u` a unit; here this reads: the coefficient of `Ds` at `X i₀ ^ p ^ dd` has norm `1` and
  every other coefficient of `Ds` has norm `< 1`.
* `H : MvPowerSeries σ K` is the logarithmic derivative `κ₀⁻¹ t_j h_j(tZ)` in scaled Lie
  coordinates: it has zero constant term, its linear coefficients have norm `< 1`, and it
  satisfies `Ds ∘ E = H - p⁻¹ · H(pZ)`, which is the relation `D_j = p · h_j - h_j ∘ [p]` in Lie
  coordinates, where `[p]` is multiplication by `p`.

## Results

* `norm_coeff_eq_of_two_le`: in degree `≥ 2` the coefficients of `H` and of `Ds ∘ E` have the
  same norm.
* `norm_coeff_subst_sub_lt_one`: `Ds ∘ E ≡ u · E i₀ ^ p ^ dd` modulo the maximal ideal.
* `norm_coeff_eq_one_iff`: in degree `≥ 2`, the coefficient of `H` at `a` is a unit if and only
  if `a = p ^ dd • m` with the coefficient of `E i₀` at `m` a unit.
* `norm_coeff_le_one`: `H` is integral.
* `isLeastDegUnit`: the coefficient of `H` at `X i₀ ^ p ^ dd` is a unit, and every other
  coefficient of `H` of degree `≤ p ^ dd` has norm `< 1`.
* `norm_coeff_chain`: every unit monomial `m` of `E i₀` gives the unit monomial `p ^ dd • m`
  of `H`.

## What is not in this file

The two-variable statement `hderiv` (which produces the relation between `Ds`, `E` and `H`) and
the geometric inputs (the integrality of `D_j`, the unit `u` of the kernel congruence) are not
proved here: they enter only as the hypotheses on `Ds` and `H`.
-/

open MvPowerSeries

namespace Tate.UnitCouplingReduction

open Tate.ScaledExponential

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {σ : Type*} {p : ℕ}
  {E : σ → MvPowerSeries σ K} {i₀ : σ} {dd : ℕ} {Ds H : MvPowerSeries σ K}

/-- In degree `≥ 2` the coefficients of `H` and of `Ds ∘ E` have the same norm. Indeed the
relation `Ds ∘ E = H - p⁻¹ · H(pZ)` gives, at an exponent `a` of degree `n + 1`,
`coeff a (Ds ∘ E) = (1 - p ^ n) · coeff a H`, and `1 - p ^ n` has norm `1` for `n ≥ 1`. -/
theorem norm_coeff_eq_of_two_le (hpK : ‖(p : K)‖ < 1)
    (hrel : Ds.subst E = H - C (p : K)⁻¹ * rescale (fun _ : σ ↦ (p : K)) H)
    {a : σ →₀ ℕ} (ha : 2 ≤ a.degree) : ‖coeff a H‖ = ‖coeff a (Ds.subst E)‖ := by
  obtain ⟨n, hn⟩ : ∃ n, a.degree = n + 1 := ⟨a.degree - 1, by omega⟩
  have hn0 : n ≠ 0 := by omega
  have hprod : (a.prod fun _ m ↦ (p : K) ^ m) = (p : K) ^ (n + 1) := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hn]
  have hpn : (p : K)⁻¹ * (p : K) ^ (n + 1) = (p : K) ^ n := by
    rcases eq_or_ne (p : K) 0 with h0 | h0
    · rw [h0, inv_zero, zero_mul, zero_pow hn0]
    · rw [pow_succ, mul_comm, mul_assoc, mul_inv_cancel₀ h0, mul_one]
  have hcoeff : coeff a (Ds.subst E) = (1 - (p : K) ^ n) * coeff a H := by
    rw [hrel, map_sub, coeff_C_mul, coeff_rescale, hprod, ← mul_assoc, hpn]
    ring
  have hunit : ‖1 - (p : K) ^ n‖ = 1 := by
    refine Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt (b := 1) ?_ norm_one
    rw [sub_sub_cancel_left, norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hpK hn0
  rw [hcoeff, norm_mul, hunit, one_mul]

omit [IsUltrametricDist K] in
/-- The series `Ds` is integral: its coefficient at `X i₀ ^ p ^ dd` has norm `1` and the others
have norm `< 1`. -/
theorem norm_coeff_Ds_le_one (hDs1 : ‖coeff (Finsupp.single i₀ (p ^ dd)) Ds‖ = 1)
    (hDslt : ∀ a, a ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff a Ds‖ < 1) (a : σ →₀ ℕ) :
    ‖coeff a Ds‖ ≤ 1 := by
  by_cases h : a = Finsupp.single i₀ (p ^ dd)
  · rw [h]
    exact hDs1.le
  · exact (hDslt a h).le

/-- The series `Ds ∘ E` modulo the maximal ideal: if every coefficient of `Ds` other than the
coefficient `u` of `X i₀ ^ p ^ dd` has norm `< 1`, and `E` is an integral family with zero
constant terms, then every coefficient of `Ds ∘ E - u · E i₀ ^ p ^ dd` has norm `< 1`. -/
theorem norm_coeff_subst_sub_lt_one [Finite σ] [DecidableEq σ]
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hDslt : ∀ a, a ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff a Ds‖ < 1) (a : σ →₀ ℕ) :
    ‖coeff a (Ds.subst E) -
      coeff (Finsupp.single i₀ (p ^ dd)) Ds * coeff a (E i₀ ^ p ^ dd)‖ < 1 := by
  have hEs := hasSubst_of_constantCoeff_zero hE0
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = Finsupp.single i₀ (p ^ dd) := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = coeff e₀ Ds := ⟨_, rfl⟩
  rw [← he₀] at hDslt ⊢
  rw [← hu]
  have hR : ∀ e, ‖coeff e (Ds - monomial e₀ u)‖ < 1 := by
    intro e
    rw [map_sub, coeff_monomial]
    split_ifs with he
    · rw [he, hu, sub_self, norm_zero]
      exact zero_lt_one
    · rw [sub_zero]
      exact hDslt e he
  have hmon : (monomial e₀ u).subst E = C u * E i₀ ^ p ^ dd := by
    rw [subst_monomial hEs, ← c_eq_algebraMap, he₀,
      Finsupp.prod_single_index (h := fun y n ↦ E y ^ n) (pow_zero _)]
  have h1 := norm_coeff_subst_lt_one hR hE hE0 a
  rwa [subst_sub hEs, hmon, map_sub, coeff_C_mul] at h1

/-- The unit coefficients of `H` (equation (9)). Let `p` be a prime number with `‖p‖ < 1`, `E` an
integral family with zero constant terms, `Ds` a series whose coefficient at `X i₀ ^ p ^ dd` has
norm `1` and whose other coefficients have norm `< 1`, and `Ds ∘ E = H - p⁻¹ · H(pZ)`. Then for
an exponent `a` of degree `≥ 2`, the coefficient of `H` at `a` has norm `1` if and only if
`a = p ^ dd • m` for an exponent `m` at which the coefficient of `E i₀` has norm `1`. -/
theorem norm_coeff_eq_one_iff [Finite σ] [DecidableEq σ] [hp : Fact p.Prime]
    (hpK : ‖(p : K)‖ < 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hDs1 : ‖coeff (Finsupp.single i₀ (p ^ dd)) Ds‖ = 1)
    (hDslt : ∀ a, a ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff a Ds‖ < 1)
    (hrel : Ds.subst E = H - C (p : K)⁻¹ * rescale (fun _ : σ ↦ (p : K)) H)
    {a : σ →₀ ℕ} (ha : 2 ≤ a.degree) :
    ‖coeff a H‖ = 1 ↔ ∃ m : σ →₀ ℕ, a = p ^ dd • m ∧ ‖coeff m (E i₀)‖ = 1 := by
  have h := norm_coeff_subst_sub_lt_one hE hE0 hDslt a
  rw [norm_coeff_eq_of_two_le hpK hrel ha,
    ← Tate.FrobeniusPowerSeries.norm_coeff_pow_prime_pow_eq_one_iff hpK (hE i₀) dd a]
  constructor
  · intro h1
    rw [norm_sub_rev] at h
    have h3 := Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt h h1
    rwa [norm_mul, hDs1, one_mul] at h3
  · intro h1
    exact Tate.FrobeniusPowerSeries.norm_eq_one_of_norm_sub_lt h
      (by rw [norm_mul, hDs1, one_mul]; exact h1)

/-- The series `H` is integral. Its constant term is zero, its linear coefficients have norm
`< 1`, and in degree `≥ 2` its coefficients have the norm of the coefficients of the integral
series `Ds ∘ E`. -/
theorem norm_coeff_le_one [Finite σ] (hpK : ‖(p : K)‖ < 1)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hDs1 : ‖coeff (Finsupp.single i₀ (p ^ dd)) Ds‖ = 1)
    (hDslt : ∀ a, a ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff a Ds‖ < 1)
    (hH0 : constantCoeff H = 0) (hHlin : ∀ y, ‖coeff (Finsupp.single y 1) H‖ < 1)
    (hrel : Ds.subst E = H - C (p : K)⁻¹ * rescale (fun _ : σ ↦ (p : K)) H)
    (a : σ →₀ ℕ) : ‖coeff a H‖ ≤ 1 := by
  rcases Nat.lt_or_ge a.degree 2 with h2 | h2
  · rcases Nat.lt_or_ge a.degree 1 with h1 | h1
    · have ha0 : a = 0 := (Finsupp.degree_eq_zero_iff a).mp (by omega)
      rw [ha0, coeff_zero_eq_constantCoeff_apply, hH0, norm_zero]
      exact zero_le_one
    · obtain ⟨y, rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one
        (le_antisymm (by omega) h1)
      exact (hHlin y).le
  · rw [norm_coeff_eq_of_two_le hpK hrel h2]
    exact Tate.LimitEndomorphism.norm_coeff_subst_le (norm_coeff_Ds_le_one hDs1 hDslt) hE hE0 a

/-- The monomial `X i₀ ^ p ^ dd` is the unit monomial of least degree of `H` (the shape of
`IsLeastDegUnitModMax`). With the hypotheses of `norm_coeff_eq_one_iff`, `1 ≤ dd`, `E x ≡ X x`
modulo degree 2, zero constant term of `H` and linear coefficients of `H` of norm `< 1`: the
coefficient of `H` at `X i₀ ^ p ^ dd` has norm `1`, and every other coefficient of `H` at an
exponent of degree `≤ p ^ dd` has norm `< 1`. -/
theorem isLeastDegUnit [Finite σ] [DecidableEq σ] [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1)
    (hdd : 1 ≤ dd)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hE1 : ∀ x y, coeff (Finsupp.single y 1) (E x) = if y = x then 1 else 0)
    (hDs1 : ‖coeff (Finsupp.single i₀ (p ^ dd)) Ds‖ = 1)
    (hDslt : ∀ a, a ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff a Ds‖ < 1)
    (hH0 : constantCoeff H = 0) (hHlin : ∀ y, ‖coeff (Finsupp.single y 1) H‖ < 1)
    (hrel : Ds.subst E = H - C (p : K)⁻¹ * rescale (fun _ : σ ↦ (p : K)) H) :
    ‖coeff (Finsupp.single i₀ (p ^ dd)) H‖ = 1 ∧
      ∀ β : σ →₀ ℕ, β.degree ≤ (Finsupp.single i₀ (p ^ dd)).degree →
        β ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff β H‖ < 1 := by
  have hpd : 0 < p ^ dd := pow_pos hp.out.pos dd
  have hsmul : Finsupp.single i₀ (p ^ dd) = p ^ dd • Finsupp.single i₀ 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hdeg : 2 ≤ (Finsupp.single i₀ (p ^ dd)).degree := by
    rw [Finsupp.degree_single]
    exact hp.out.two_le.trans (Nat.le_self_pow (by omega) p)
  refine ⟨?_, fun β hβ hne ↦ ?_⟩
  · rw [norm_coeff_eq_one_iff hpK hE hE0 hDs1 hDslt hrel hdeg]
    refine ⟨Finsupp.single i₀ 1, hsmul, ?_⟩
    rw [hE1]
    simp only [↓reduceIte, norm_one]
  · refine lt_of_le_of_ne (norm_coeff_le_one hpK hE hE0 hDs1 hDslt hH0 hHlin hrel β) fun h1 ↦ ?_
    rcases Nat.lt_or_ge β.degree 2 with h2 | h2
    · have hlt : ‖coeff β H‖ < 1 := by
        rcases Nat.lt_or_ge β.degree 1 with h0 | h0
        · have hβ0 : β = 0 := (Finsupp.degree_eq_zero_iff β).mp (by omega)
          rw [hβ0, coeff_zero_eq_constantCoeff_apply, hH0, norm_zero]
          exact zero_lt_one
        · obtain ⟨y, rfl⟩ := Tate.ScaledLogarithm.exists_eq_single_of_degree_eq_one
            (le_antisymm (by omega) h0)
          exact hHlin y
      exact absurd h1 hlt.ne
    · obtain ⟨m, rfl, hm⟩ := (norm_coeff_eq_one_iff hpK hE hE0 hDs1 hDslt hrel h2).mp h1
      rw [Finsupp.degree_single, map_nsmul, smul_eq_mul] at hβ
      have hm1 : m.degree ≤ 1 := by
        by_contra hgt
        have h3 : p ^ dd * 2 ≤ p ^ dd * m.degree := Nat.mul_le_mul_left _ (by omega)
        omega
      have hX := Tate.CharacterCongruence.coeff_sub_X_eq_zero hE0 hE1 i₀ m hm1
      rw [map_sub, sub_eq_zero] at hX
      rw [hX, coeff_X] at hm
      split_ifs at hm with hmi
      · exact hne (by rw [hmi, hsmul])
      · rw [norm_zero] at hm
        exact zero_ne_one hm

/-- Every unit monomial of `E i₀` gives a unit monomial of `H`. With the hypotheses of
`norm_coeff_eq_one_iff` and `1 ≤ dd`: if the coefficient of `E i₀` at `m` has norm `1`, then the
coefficient of `H` at `p ^ dd • m` has norm `1`. -/
theorem norm_coeff_chain [Finite σ] [DecidableEq σ] [hp : Fact p.Prime] (hpK : ‖(p : K)‖ < 1)
    (hdd : 1 ≤ dd)
    (hE : ∀ x a, ‖coeff a (E x)‖ ≤ 1) (hE0 : ∀ x, constantCoeff (E x) = 0)
    (hDs1 : ‖coeff (Finsupp.single i₀ (p ^ dd)) Ds‖ = 1)
    (hDslt : ∀ a, a ≠ Finsupp.single i₀ (p ^ dd) → ‖coeff a Ds‖ < 1)
    (hrel : Ds.subst E = H - C (p : K)⁻¹ * rescale (fun _ : σ ↦ (p : K)) H)
    {m : σ →₀ ℕ} (hm : ‖coeff m (E i₀)‖ = 1) : ‖coeff (p ^ dd • m) H‖ = 1 := by
  have hm0 : m ≠ 0 := fun h0 ↦ by
    rw [h0, coeff_zero_eq_constantCoeff_apply, hE0, norm_zero] at hm
    exact zero_ne_one hm
  have hmdeg : 1 ≤ m.degree := by
    by_contra hlt
    exact hm0 ((Finsupp.degree_eq_zero_iff m).mp (by omega))
  have hdeg : 2 ≤ (p ^ dd • m).degree := by
    rw [map_nsmul, smul_eq_mul]
    exact (hp.out.two_le.trans (Nat.le_self_pow (by omega) p)).trans
      (Nat.le_mul_of_pos_right _ hmdeg)
  rw [norm_coeff_eq_one_iff hpK hE hE0 hDs1 hDslt hrel hdeg]
  exact ⟨m, rfl, hm⟩

end Tate.UnitCouplingReduction
