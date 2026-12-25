import Mathlib

/-!
Uniqueness of `F`-adic expansions with constant coefficients `x + y ρ` modulo powers of
`f = (T - c)^2 - r` (used for the readings (eval24)).
-/

namespace SurfaceCore

open Polynomial

theorem not_isSquare_rat_of_int {r : ℤ} (hr : ¬ IsSquare r) : ¬ IsSquare (r : ℚ) := by
  rintro ⟨q, hq⟩
  apply hr
  have h1 : IsSquare ((r : ℚ)) := ⟨q, hq⟩
  rw [Rat.isSquare_intCast_iff] at h1
  exact h1

/-- A polynomial `x + y (T - c)` divisible by `(T - c)^2 - r` is zero. -/
theorem lin_dvd_f {c r x y : ℚ} (h : ((X - C c) ^ 2 - C r : Polynomial ℚ) ∣ C x + C y * (X - C c)) :
    x = 0 ∧ y = 0 := by
  have hf0 : ((X - C c) ^ 2 - C r : Polynomial ℚ) ≠ 0 := by
    intro h0
    have := congrArg (Polynomial.natDegree) h0
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C] at this
    simp at this
  have hdeg : ((X - C c) ^ 2 - C r : Polynomial ℚ).natDegree = 2 := by
    rw [natDegree_sub_C, natDegree_pow, natDegree_X_sub_C]
  by_cases hz : C x + C y * (X - C c) = 0
  · have h1 := congrArg (fun p : Polynomial ℚ => p.coeff 1) hz
    have h0 := congrArg (fun p => Polynomial.eval c p) hz
    simp at h1 h0
    exact ⟨h0, by simpa using h1⟩
  · exfalso
    have := Polynomial.natDegree_le_of_dvd h hz
    rw [hdeg] at this
    have h2 : (C x + C y * (X - C c) : Polynomial ℚ).natDegree ≤ 1 := by
      refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_le _ _).trans (by simp)
    omega

/-- Expansions in powers of `F = f g` with coefficients `x_j + y_j ρ`. -/
theorem const_expansion (c : ℚ) (f ρ g : Polynomial ℚ) (hf0 : f ≠ 0)
    (hlin : ∀ x y : ℚ, f ∣ C x + C y * (X - C c) → x = 0 ∧ y = 0)
    (hρ : f ∣ ρ - (X - C c)) (hg : IsCoprime f g) :
    ∀ (k : ℕ) (x y : ℕ → ℚ),
      f ^ k ∣ ∑ j ∈ Finset.range k, (f * g) ^ j * (C (x j) + C (y j) * ρ) →
      ∀ j < k, x j = 0 ∧ y j = 0 := by
  intro k
  induction k with
  | zero => intro x y _ j hj; omega
  | succ k ih =>
    intro x y hdiv
    have hsplit := Finset.sum_range_succ' (fun j => (f * g) ^ j * (C (x j) + C (y j) * ρ)) k
    have hrestF : f ∣ ∑ j ∈ Finset.range k, (f * g) ^ (j + 1) * (C (x (j + 1)) + C (y (j + 1)) * ρ) := by
      refine Finset.dvd_sum (fun j _ => ?_)
      have : (f * g) ^ (j + 1) = f * (g * (f * g) ^ j) := by ring
      rw [this, mul_assoc]; exact dvd_mul_right _ _
    have h0 : f ∣ C (x 0) + C (y 0) * ρ := by
      have hf : f ∣ ∑ j ∈ Finset.range (k + 1), (f * g) ^ j * (C (x j) + C (y j) * ρ) :=
        (dvd_pow_self f (by omega)).trans hdiv
      rw [hsplit] at hf
      have := (dvd_add_right hrestF).mp hf
      simpa using this
    have h0' : f ∣ C (x 0) + C (y 0) * (X - C c) := by
      have e : C (x 0) + C (y 0) * (X - C c) = (C (x 0) + C (y 0) * ρ) - C (y 0) * (ρ - (X - C c)) := by
        ring
      rw [e]; exact dvd_sub h0 (dvd_mul_of_dvd_right hρ _)
    obtain ⟨hx0, hy0⟩ := hlin _ _ h0'
    have hrest : f ^ k ∣ ∑ j ∈ Finset.range k, (f * g) ^ j * (C (x (j + 1)) + C (y (j + 1)) * ρ) := by
      rw [hsplit, hx0, hy0] at hdiv
      simp only [map_zero, zero_mul, add_zero, pow_zero, one_mul] at hdiv
      have e : ∑ j ∈ Finset.range k, (f * g) ^ (j + 1) * (C (x (j + 1)) + C (y (j + 1)) * ρ) =
          f * (g * ∑ j ∈ Finset.range k, (f * g) ^ j * (C (x (j + 1)) + C (y (j + 1)) * ρ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring)
      rw [e, pow_succ, mul_comm (f ^ k) f] at hdiv
      have h2 := (mul_dvd_mul_iff_left hf0).mp hdiv
      exact (IsCoprime.pow_left hg).dvd_of_dvd_mul_left h2
    intro j hj
    rcases j with _ | j
    · exact ⟨hx0, hy0⟩
    · exact ih (fun i => x (i + 1)) (fun i => y (i + 1)) hrest j (by omega)

end SurfaceCore
