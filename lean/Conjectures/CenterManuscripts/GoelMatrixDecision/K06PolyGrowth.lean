import Conjectures.CenterManuscripts.GoelMatrixDecision.K05Approximation

/-
SPDX-License-Identifier: Apache-2.0
Orbit intersection using the effective subspace theorem in lsernau/abc-lean
at commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Copyright 2026 Anthropic, PBC
https://github.com/lsernau/abc-lean/tree/6b1a33c1a32933e35fb9584b09ac00f74f4eea16
Proof of the subspace theorem by Alpöge et al. with Claude, rewritten by
Luke Sernau with Claude. See the root file for the full Apache 2.0 license,
attribution and notices.
-/

open NumberField Finset
namespace OrbitMeet

open Size Polynomial

variable {P Q : ℂ[X]} {m n H d t : ℕ} {τ : GrowthScale}

theorem small_value (hp : P ≠ 0) (deg : P.natDegree = d + 1)
    (c : ∀ i, ‖P.coeff i‖ ≤ H) (inv : ‖P.leadingCoeff⁻¹‖ ≤ H)
    (hn : 1 ≤ n) (he : ‖P.eval (n : ℂ)‖ ≤ H) :
    n ≤ (d + 2) * H * H := by
  have one : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let S := ∑ i ∈ range (d+1), P.coeff i * (n : ℂ) ^ i
  have rest : ‖S‖ ≤ ((d : ℝ) + 1) * (H * (n : ℝ) ^ d) := by
    refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ ((H : ℝ) * (n : ℝ) ^ d) ?_).trans ?_)
    · intro i hi
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      exact mul_le_mul (c i) (pow_le_pow_right₀ one (Nat.le_of_lt_succ (mem_range.1 hi)))
        (by positivity) (by positivity)
    · simp [nsmul_eq_mul]
  have diff : P.eval (n : ℂ) - S = P.leadingCoeff * (n : ℂ) ^ (d+1) := by
    rw [eval_eq_sum_range, deg, sum_range_succ, add_sub_cancel_left, leadingCoeff, deg]
  have eq : (n : ℂ) ^ (d+1) = (P.eval (n : ℂ) - S) * P.leadingCoeff⁻¹ := by
    rw [diff, mul_comm P.leadingCoeff, mul_assoc, mul_inv_cancel₀ (leadingCoeff_ne_zero.2 hp), mul_one]
  have main := calc (n : ℝ) ^ (d+1)
    _ = ‖(n : ℂ) ^ (d+1)‖ := by simp
    _ = ‖P.eval (n : ℂ) - S‖ * ‖P.leadingCoeff⁻¹‖ := by rw [eq, norm_mul]
    _ ≤ (H + ((d : ℝ) + 1) * (H * (n : ℝ) ^ d)) * H :=
      mul_le_mul ((norm_sub_le ..).trans (add_le_add he rest)) inv (by positivity) (by positivity)
  have h' : (n : ℝ) ≤ ((d : ℝ) + 2) * H * H := by
    apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ) ^ d by positivity)
    rw [pow_succ] at main
    have hH : (H : ℝ) ^ 2 ≤ (H : ℝ) ^ 2 * (n : ℝ) ^ d :=
      le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ one)
    linarith only [main, hH]
  exact_mod_cast h'

def evalCap (τ : GrowthScale) (t : ℕ) : ℕ := 2 ^ (τ (t+2) + 1)

def evalCut (τ : GrowthScale) (t : ℕ) : ℕ :=
  (τ.dim t + 2) * evalCap τ t * evalCap τ t + 1

theorem small_value_constant (hp : P ≠ 0)
    (deg : P.natDegree ≤ τ.dim t)
    (c : ∀ i, P.coeff i ∈ smallPolyRoots (τ t) ∅) (hn : evalCut τ t ≤ n)
    (he : ‖P.eval (n : ℂ)‖ ≤ evalCap τ t) : P.natDegree = 0 := by
  by_contra h
  obtain ⟨d, e⟩ := Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero h)
  have upper (i) : ‖P.coeff i‖ ≤ evalCap τ t := by
    unfold evalCap
    push_cast
    exact norm_le_of_mem_smallPolyRoots (smallPolyRoots_mono (τ.mono le_self_add) le_rfl (c i))
  have inv : ‖P.leadingCoeff⁻¹‖ ≤ evalCap τ t := by
    unfold evalCap
    push_cast
    exact norm_le_of_mem_smallPolyRoots (inv_mem_smallPolyRoots (c _))
  unfold evalCut at hn
  have h' := small_value hp e upper inv (by omega) he
  refine (Nat.not_lt_of_ge h') (lt_of_le_of_lt ?_ hn)
  gcongr
  omega

theorem eval_inv_bound (hp : P ≠ 0)
    (deg : P.natDegree ≤ τ.dim t)
    (c : ∀ i, P.coeff i ∈ smallPolyRoots (τ t) ∅) (hn : evalCut τ t ≤ n) :
    ‖(P.eval (n : ℂ))⁻¹‖ ≤ evalCap τ t := by
  by_cases he : ‖P.eval (n : ℂ)‖ ≤ evalCap τ t
  · have h := small_value_constant hp deg c hn he
    rw [eq_C_of_natDegree_eq_zero h, eval_C]
    unfold evalCap
    push_cast
    exact norm_le_of_mem_smallPolyRoots (inv_mem_smallPolyRoots (c _))
  · have cap : (1 : ℝ) ≤ evalCap τ t := by unfold evalCap; exact_mod_cast Nat.one_le_pow _ 2 (by decide)
    rw [norm_inv]
    exact (inv_le_one_of_one_le₀ (cap.trans (lt_of_not_ge he).le)).trans cap
end OrbitMeet
