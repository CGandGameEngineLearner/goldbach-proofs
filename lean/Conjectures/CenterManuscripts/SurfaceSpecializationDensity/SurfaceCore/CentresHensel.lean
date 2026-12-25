import Mathlib

/-!
Centres, part 1: Newton lifting of square roots modulo powers of `(T - c)^2 - r`,
pairwise coprimality of these quadratics, the Chinese remainder theorem and
clearing denominators in `ℚ[T]`.
-/

namespace SurfaceCore

open Polynomial

/-- Newton iteration for a square root of `r` modulo powers of `x^2 - r`. -/
theorem centres_newton {R : Type*} [CommRing R] (x r s : R) (hs : 2 * s * r = 1) :
    ∀ n : ℕ, ∃ ρ q g : R, ρ = x + (x ^ 2 - r) * q ∧ ρ ^ 2 - r = (x ^ 2 - r) ^ (n + 1) * g := by
  intro n
  induction n with
  | zero => exact ⟨x, 0, 1, by ring, by ring⟩
  | succ n ih =>
    obtain ⟨ρ, q, g, hρ, hg⟩ := ih
    have h1 : 1 - 2 * ρ * (s * x) = (x ^ 2 - r) * (-(2 * s * (1 + q * x))) := by
      linear_combination (-1 : R) * hs + (-2 * s * x) * hρ
    refine ⟨ρ - (ρ ^ 2 - r) * (s * x), q - (x ^ 2 - r) ^ n * g * (s * x),
      g * (-(2 * s * (1 + q * x))) + (s * x) ^ 2 * (x ^ 2 - r) ^ n * g ^ 2, ?_, ?_⟩
    · linear_combination hρ - (s * x) * hg
    · linear_combination (ρ ^ 2 - r) * h1 + ((x ^ 2 - r) * (-(2 * s * (1 + q * x))) +
        (s * x) ^ 2 * (ρ ^ 2 - r + (x ^ 2 - r) ^ (n + 1) * g)) * hg

theorem hensel_sqrt (c r : ℤ) (hr : ¬ IsSquare r) (n : ℕ) : ∃ ρ : Polynomial ℚ,
    ((X - C (c:ℚ))^2 - C (r:ℚ))^n ∣ ρ^2 - C (r:ℚ) ∧
    ((X - C (c:ℚ))^2 - C (r:ℚ)) ∣ ρ - (X - C (c:ℚ)) := by
  have hr0 : (r : ℚ) ≠ 0 := by
    intro h
    apply hr
    rw [Int.cast_eq_zero.mp h]
    exact ⟨0, by ring⟩
  have hs' : (2 : ℚ) * (2 * (r : ℚ))⁻¹ * r = 1 := by field_simp
  have hs : 2 * C ((2 * (r:ℚ))⁻¹) * C (r:ℚ) = (1 : Polynomial ℚ) := by
    rw [← map_ofNat C 2, ← C_mul, ← C_mul, hs', C_1]
  obtain ⟨ρ, q, g, hρ, hg⟩ := centres_newton (X - C (c:ℚ)) (C (r:ℚ)) _ hs n
  refine ⟨ρ, ?_, ?_⟩
  · rw [hg]
    exact (pow_dvd_pow _ (Nat.le_succ n)).trans (dvd_mul_right _ _)
  · rw [hρ]
    exact ⟨q, by ring⟩

theorem centres_fq_natDegree (c r : ℚ) : ((X - C c) ^ 2 - C r : Polynomial ℚ).natDegree = 2 := by
  rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]

theorem centres_fq_irred (c r : ℚ) (hr : ¬ IsSquare r) :
    Irreducible ((X - C c) ^ 2 - C r : Polynomial ℚ) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [centres_fq_natDegree]; simp
  · intro x hx
    apply hr
    simp only [IsRoot, eval_sub, eval_pow, eval_X, eval_C] at hx
    exact ⟨x - c, by linear_combination -hx⟩

theorem centres_fq_coprime (c c' r r' : ℚ) (hr : ¬ IsSquare r) (hc : c ≠ c') :
    IsCoprime ((X - C c) ^ 2 - C r : Polynomial ℚ) ((X - C c') ^ 2 - C r') := by
  rw [(centres_fq_irred c r hr).coprime_iff_not_dvd]
  intro h
  have h2 : ((X - C c) ^ 2 - C r : Polynomial ℚ) ∣
      ((X - C c') ^ 2 - C r') - ((X - C c) ^ 2 - C r) := dvd_sub h dvd_rfl
  have hL : ((X - C c') ^ 2 - C r') - ((X - C c) ^ 2 - C r) =
      C (2 * (c - c')) * X + C (c' ^ 2 - c ^ 2 - r' + r) := by
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat]
    ring
  rw [hL] at h2
  have hne : C (2 * (c - c')) * X + C (c' ^ 2 - c ^ 2 - r' + r) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) h0
    simp only [coeff_add, coeff_C_mul, coeff_X_one, coeff_C, mul_one, one_ne_zero,
      ite_false, add_zero, coeff_zero] at h1
    exact hc (by linarith)
  have h3 := natDegree_le_of_dvd h2 hne
  rw [centres_fq_natDegree] at h3
  have h4 : (C (2 * (c - c')) * X + C (c' ^ 2 - c ^ 2 - r' + r)).natDegree ≤ 1 :=
    natDegree_linear_le
  omega

/-- Chinese remainder theorem for pairwise coprime elements indexed by `i < n`. -/
theorem centres_crt {R : Type*} [CommRing R] (g x : ℕ → R) :
    ∀ n : ℕ, (∀ i < n, ∀ j < n, i ≠ j → IsCoprime (g i) (g j)) →
      ∃ P : R, ∀ i < n, g i ∣ P - x i := by
  intro n
  induction n with
  | zero => intro _; exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro hcop
    obtain ⟨P, hP⟩ := ih (fun i hi j hj hij => hcop i (by omega) j (by omega) hij)
    have hG : IsCoprime (∏ i ∈ Finset.range n, g i) (g n) :=
      IsCoprime.prod_left (fun i hi => hcop i (by simp at hi; omega) n (by omega)
        (by simp at hi; omega))
    obtain ⟨u, v, huv⟩ := hG
    refine ⟨P + (x n - P) * u * ∏ i ∈ Finset.range n, g i, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | hi'
    · have hd : g i ∣ ∏ j ∈ Finset.range n, g j := Finset.dvd_prod_of_mem _ (by simpa using hi')
      have e : P + (x n - P) * u * ∏ j ∈ Finset.range n, g j - x i =
          (P - x i) + (x n - P) * u * ∏ j ∈ Finset.range n, g j := by ring
      rw [e]
      exact dvd_add (hP i hi') (dvd_mul_of_dvd_right hd _)
    · rw [hi']
      refine ⟨(P - x n) * v, ?_⟩
      linear_combination (-(P - x n)) * huv

/-- Clearing denominators of a rational polynomial. -/
theorem centres_clear (P : Polynomial ℚ) : ∃ (D : ℕ) (Q : Polynomial ℤ), 0 < D ∧
    Q.map (Int.castRingHom ℚ) = C (D : ℚ) * P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨D1, Q1, h1, e1⟩ := hp
    obtain ⟨D2, Q2, h2, e2⟩ := hq
    refine ⟨D1 * D2, C (D2 : ℤ) * Q1 + C (D1 : ℤ) * Q2, Nat.mul_pos h1 h2, ?_⟩
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, e1, e2, map_C, map_C,
      Nat.cast_mul, C_mul]
    simp only [eq_intCast, Int.cast_natCast]
    ring
  | monomial n a =>
    refine ⟨a.den, monomial n a.num, a.den_pos, ?_⟩
    rw [map_monomial, C_mul_monomial]
    congr 1
    simp

end SurfaceCore
