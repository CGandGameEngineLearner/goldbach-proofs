import Mathlib

/-!
# Midpoint weights, divisor counts and a Rankin ratio

Original formalization of the supplied prime predecessor statements
(openai/math, Apache-2.0, revision 25d68c071b4859f800ddbe07a3d51f37830104d2).
Sum both geometric progressions. The divisor involution gives the
first count, and inclusion of divisor sets controls the second.
-/

namespace NTen
open Filter Topology

lemma mid : (∀ (c₁ c₂ s0 r₀ : ℝ) (J J₀ K : ℕ),
      0 < c₁ → c₁ < c₂ → 0 < s0 → 0 < r₀ →
      r₀ * (∑ j ∈ Finset.range J, ((c₁ + c₂) / 2) * s0 * (1 / 2 : ℝ) ^ j) =
        r₀ * (c₁ + c₂) * s0 * (1 - (1 / 2 : ℝ) ^ J) ∧
      r₀ * (∑ j ∈ Finset.Ico J₀ (J₀ + K), c₂ * s0 * (1 / 2 : ℝ) ^ j) ≤
        2 * r₀ * c₂ * s0 * (1 / 2 : ℝ) ^ J₀) := by
  intro c d s r J A B hc hcd hs hr
  have hd := hc.trans hcd
  constructor
  · rw [← Finset.mul_sum, ← geom_sum_mul_neg]
    ring
  · rw [← Finset.mul_sum]
    have h := geom_sum_Ico_le_of_lt_one (m := A) (n := A+B)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (mul_pos hd hs).le) hr.le).trans_eq (by ring)

lemma divs : (∀ n : ℕ, 1 ≤ n →
      (n.divisors.sigma (fun d => (n / d).divisors)).card = (∑ d ∈ n.divisors, d.divisors.card) ∧
      (∑ d ∈ n.divisors, (d.divisors.card) ^ 2) ≤ (n.divisors.card) ^ 3) := by
  intro n hn
  constructor
  · rw [Finset.card_sigma]
    exact Nat.sum_div_divisors n (fun d => d.divisors.card)
  calc
    _ ≤ ∑ _d ∈ n.divisors, (n.divisors.card)^2 := by
      refine Finset.sum_le_sum fun d hd => Nat.pow_le_pow_left (Finset.card_le_card ?_) _
      exact Nat.divisors_subset_of_dvd (by omega) (Nat.dvd_of_mem_divisors hd)
    _ = _ := by rw [Finset.sum_const, smul_eq_mul]; ring

end NTen

namespace NTen

lemma rank :
    (∀ p L σ : ℝ, 1 ≤ p → 1 ≤ L → 0 < σ →
      let δ : ℝ := L ^ (-(2 / 5 : ℝ))
      (Real.log p ≤ L ^ (2 / 5 : ℝ) → p ^ δ ≤ Real.exp 1) ∧
      (∀ r : ℝ, Real.exp (σ * L) < r → Real.exp (σ * L ^ (3 / 5 : ℝ)) < r ^ δ)) := by
  intro p L σ hp hL _ δ
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hδ : 0 < δ := Real.rpow_pos_of_pos hL' _
  constructor
  · intro h
    rw [Real.rpow_def_of_pos hp', Real.exp_le_exp]
    refine (mul_le_mul_of_nonneg_right h hδ.le).trans ?_
    unfold δ
    rw [← Real.rpow_add hL', add_neg_cancel, Real.rpow_zero]
  · intro r hr
    have hr' := (Real.exp_pos _).trans hr
    have hh := Real.log_lt_log (Real.exp_pos _) hr
    rw [Real.log_exp] at hh
    rw [Real.rpow_def_of_pos hr', Real.exp_lt_exp]
    have eq : L ^ (3 / 5 : ℝ) = L * δ := by
      unfold δ
      rw [show (3:ℝ)/5 = 1 + -(2/5:ℝ) by norm_num, Real.rpow_add hL', Real.rpow_one]
    rw [eq, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hh hδ

lemma tail :
    (∀ p q₀ δ : ℝ, 6 ≤ p → 0 < q₀ → q₀ ≤ 1 → 0 ≤ δ → p ^ δ ≤ Real.exp 1 →
      p / Real.exp 1 ≤ p ^ (1 - δ) ∧
      1 + q₀ / (p ^ (1 - δ) - 1) ≤ 1 + 2 * Real.exp 1 * q₀ / p) := by
  intro p q₀ δ hp hq _ _ hd
  have hp' : 0 < p := by linarith
  have he := Real.exp_pos 1
  have hb : p / Real.exp 1 ≤ p ^ (1 - δ) := by
    rw [Real.rpow_sub hp', Real.rpow_one]
    exact div_le_div_of_nonneg_left hp'.le (Real.rpow_pos_of_pos hp' _) hd
  refine ⟨hb, add_le_add_right ?_ 1⟩
  have h₂ : 2 * Real.exp 1 ≤ p := by linarith only [Real.exp_one_lt_three, hp]
  have h₃ : p ≤ p ^ (1 - δ) * Real.exp 1 := (div_le_iff₀ he).mp hb
  have h₄ : p ≤ 2 * Real.exp 1 * (p ^ (1 - δ) - 1) := by linarith only [h₂, h₃]
  have h₅ : 0 < p ^ (1 - δ) - 1 :=
    pos_of_mul_pos_right (hp'.trans_le h₄) (by positivity)
  rw [div_le_div_iff₀ h₅ hp']
  linarith only [mul_le_mul_of_nonneg_left h₄ hq.le]

end NTen

theorem Conjectures.Goldbach.RoughEvenPredMidpointSumAndRankinRatio : (by
  classical
  exact
    (∀ (c₁ c₂ s0 r₀ : ℝ) (J J₀ K : ℕ),
      0 < c₁ → c₁ < c₂ → 0 < s0 → 0 < r₀ →
      r₀ * (∑ j ∈ Finset.range J, ((c₁ + c₂) / 2) * s0 * (1 / 2 : ℝ) ^ j) =
        r₀ * (c₁ + c₂) * s0 * (1 - (1 / 2 : ℝ) ^ J) ∧
      r₀ * (∑ j ∈ Finset.Ico J₀ (J₀ + K), c₂ * s0 * (1 / 2 : ℝ) ^ j) ≤
        2 * r₀ * c₂ * s0 * (1 / 2 : ℝ) ^ J₀) ∧
    (∀ n : ℕ, 1 ≤ n →
      (n.divisors.sigma (fun d => (n / d).divisors)).card = (∑ d ∈ n.divisors, d.divisors.card) ∧
      (∑ d ∈ n.divisors, (d.divisors.card) ^ 2) ≤ (n.divisors.card) ^ 3) ∧
    (∀ p L σ : ℝ, 1 ≤ p → 1 ≤ L → 0 < σ →
      let δ : ℝ := L ^ (-(2 / 5 : ℝ))
      (Real.log p ≤ L ^ (2 / 5 : ℝ) → p ^ δ ≤ Real.exp 1) ∧
      (∀ r : ℝ, Real.exp (σ * L) < r → Real.exp (σ * L ^ (3 / 5 : ℝ)) < r ^ δ)) ∧
    (∀ p q₀ δ : ℝ, 6 ≤ p → 0 < q₀ → q₀ ≤ 1 → 0 ≤ δ → p ^ δ ≤ Real.exp 1 →
      p / Real.exp 1 ≤ p ^ (1 - δ) ∧
      1 + q₀ / (p ^ (1 - δ) - 1) ≤ 1 + 2 * Real.exp 1 * q₀ / p)) := by
  exact ⟨NTen.mid, NTen.divs, NTen.rank, NTen.tail⟩
