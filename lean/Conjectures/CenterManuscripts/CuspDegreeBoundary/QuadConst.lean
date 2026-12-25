import Mathlib

/-! A rational function satisfying a nonzero quadratic equation over the constants is constant. -/

open Polynomial

namespace CDB
noncomputable section

theorem poly_quad_const {K : Type*} [Field K] (q : K[X]) (c2 c1 c0 : K) (h2 : c2 ≠ 0)
    (h : C c2 * q ^ 2 + C c1 * q + C c0 = 0) : q.natDegree = 0 := by
  by_contra hn
  have hA : (C c2 * q ^ 2).natDegree = 2 * q.natDegree := by
    rw [natDegree_C_mul h2, natDegree_pow]
  have hB : (C c1 * q + C c0).natDegree < (C c2 * q ^ 2).natDegree := by
    rw [hA]
    have : (C c1 * q + C c0).natDegree ≤ q.natDegree :=
      natDegree_add_le_of_degree_le (natDegree_C_mul_le _ _) (by rw [natDegree_C]; omega)
    omega
  have h3 := natDegree_add_eq_left_of_natDegree_lt hB
  rw [← add_assoc, h, natDegree_zero, hA] at h3
  omega

theorem alg_C {K : Type*} [Field K] (a : K) :
    algebraMap K[X] (RatFunc K) (C a) = algebraMap K (RatFunc K) a :=
  (IsScalarTower.algebraMap_apply K K[X] (RatFunc K) a).symm

theorem ratfunc_quad_const {K : Type*} [Field K] (w : RatFunc K) (c2 c1 c0 : K)
    (hne : c2 ≠ 0 ∨ c1 ≠ 0 ∨ c0 ≠ 0)
    (h : algebraMap K (RatFunc K) c2 * w ^ 2 + algebraMap K (RatFunc K) c1 * w +
      algebraMap K (RatFunc K) c0 = 0) :
    ∃ a : K, w = algebraMap K (RatFunc K) a := by
  set φ := algebraMap K (RatFunc K)
  by_cases h2 : c2 = 0
  · rw [h2, map_zero, zero_mul, zero_add] at h
    by_cases h1 : c1 = 0
    · rw [h1, map_zero, zero_mul, zero_add] at h
      have h0 : c0 = 0 := (map_eq_zero_iff φ φ.injective).mp h
      exfalso; rcases hne with h' | h' | h' <;> contradiction
    · refine ⟨-c0 / c1, ?_⟩
      have hc : φ c1 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr h1
      rw [map_div₀, map_neg]
      field_simp
      linear_combination h
  · have hc : φ c2 ≠ 0 := (map_ne_zero_iff φ φ.injective).mpr h2
    have hint : IsIntegral K[X] w := by
      refine ⟨X ^ 2 + C (C (c1 / c2)) * X + C (C (c0 / c2)), ?_, ?_⟩
      · monicity!
      · simp only [eval₂_add, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow, alg_C]
        change w ^ 2 + φ (c1 / c2) * w + φ (c0 / c2) = 0
        rw [map_div₀, map_div₀]
        have e : w ^ 2 + φ c1 / φ c2 * w + φ c0 / φ c2 =
            (φ c2)⁻¹ * (φ c2 * w ^ 2 + φ c1 * w + φ c0) := by
          field_simp
        rw [e, h, mul_zero]
    obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hpoly : C c2 * q ^ 2 + C c1 * q + C c0 = 0 := by
      apply RatFunc.algebraMap_injective K
      simp only [map_add, map_mul, map_pow, alg_C, hq, map_zero]
      exact h
    have hd := poly_quad_const q _ _ _ h2 hpoly
    refine ⟨q.coeff 0, ?_⟩
    rw [← hq, eq_C_of_natDegree_eq_zero hd, alg_C, coeff_C_zero]

theorem sq_const (w : RatFunc ℚ) (q : ℚ) (h : w ^ 2 = algebraMap ℚ (RatFunc ℚ) q) :
    ∃ a : ℚ, w = algebraMap ℚ (RatFunc ℚ) a := by
  obtain ⟨a, ha⟩ := ratfunc_quad_const w 1 0 (-q) (Or.inl one_ne_zero) (by
    simp only [map_one, map_zero, map_neg, eq_ratCast] at h ⊢
    rw [h]; ring)
  refine ⟨a, ?_⟩
  rw [ha]
  simp only [eq_ratCast]

end
end CDB
