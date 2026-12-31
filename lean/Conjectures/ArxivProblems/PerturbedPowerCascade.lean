import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

section
namespace RankSharp

open Finset

theorem power_bound {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (m : ℕ) :
    |x^m-y^m| ≤ m * |x-y| := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hp : |y^m| ≤ 1 := by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) hy
    calc
      _ = |x * (x^m-y^m) + y^m * (x-y)| := by rw [pow_succ, pow_succ]; congr 1; ring
      _ ≤ |x * (x^m-y^m)| + |y^m * (x-y)| := abs_add_le _ _
      _ ≤ 1 * (m * |x-y|) + 1 * |x-y| := by
        rw [abs_mul, abs_mul]
        exact add_le_add (mul_le_mul hx ih (abs_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
      _ = _ := by rw [Nat.cast_succ]; ring

theorem true_chain {m : ℕ} (r : ℕ → ℝ) (h : r 0 = 1/2)
    (step : ∀ i, r (i+1) = (r i)^m) (q : ℕ) :
    r q = (1/2 : ℝ)^(m^q) := by
  induction q with
  | zero => simp [h]
  | succ i ih => rw [step, ih, ← pow_mul, pow_succ m i]

theorem chain_error {m : ℕ} (hm : 1 ≤ m)
    (x a r : ℕ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, |r i| ≤ 1)
    (h0 : a 0 = r 0) (ha : ∀ i, a (i+1) = (x i)^m) (hs : ∀ i, r (i+1) = (r i)^m)
    (q : ℕ) :
    |a q-r q| ≤ (m : ℝ)^q * ∑ i ∈ range q, |x i-a i| := by
  induction q with
  | zero => simp [h0]
  | succ q ih =>
    have hu : 1 ≤ (m : ℝ)^q := one_le_pow₀ (Nat.one_le_cast.mpr hm)
    calc
      _ = |(x q)^m - (r q)^m| := by rw [ha, hs]
      _ ≤ (m : ℝ) * |x q-r q| := power_bound (hx q) (hr q) m
      _ ≤ (m : ℝ) * (|a q-r q| + |x q-a q|) := by
        rw [add_comm]
        exact mul_le_mul_of_nonneg_left (abs_sub_le (x q) (a q) (r q)) (by positivity)
      _ ≤ (m : ℝ) * ((m : ℝ)^q * (∑ i ∈ range q, |x i-a i|) +
                      (m : ℝ)^q * |x q-a q|) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact add_le_add ih (le_mul_of_one_le_left (abs_nonneg _) hu)
      _ = _ := by rw [sum_range_succ, pow_succ]; ring

theorem chain_penalty {m : ℕ} (hm : 1 ≤ m)
    (x a r : ℕ → ℝ) (hx : ∀ i, |x i| ≤ 1) (hr : ∀ i, |r i| ≤ 1)
    (h0 : a 0 = r 0) (ha : ∀ i, a (i+1) = (x i)^m) (hs : ∀ i, r (i+1) = (r i)^m)
    (q : ℕ) :
    (a q)^2 - 2 * q * ((m : ℝ)^q)^2 * (∑ i ∈ range q, (x i-a i)^2) ≤ 2 * (r q)^2 := by
  have h := chain_error hm x a r hx hr h0 ha hs q
  have h' := (sq_le_sq₀ (abs_nonneg _) (le_trans (abs_nonneg _) h)).mpr h
  rw [sq_abs, mul_pow] at h'
  have hc := sum_mul_sq_le_sq_mul_sq (range q) (fun _ => (1 : ℝ)) (fun i => |x i-a i|)
  simp only [one_mul, one_pow, sq_abs, sum_const, card_range, nsmul_eq_mul, mul_one] at hc
  have hs' := h'.trans (mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  linarith [sq_nonneg (a q - 2 * r q)]

end RankSharp
end

theorem Conjectures.ArxivProblems.PerturbedPowerCascade :
  (by
  classical
  exact ∀ m : ℕ, 1 ≤ m → ∀ (x a r : ℕ → ℝ), (∀ i, |x i| ≤ 1) → (∀ i, |r i| ≤ 1) →
    a 0 = r 0 → (∀ i, a (i+1) = (x i)^m) → (∀ i, r (i+1) = (r i)^m) →
    ∀ q : ℕ, |a q-r q| ≤ (m:ℝ)^q * ∑ i ∈ Finset.range q, |x i-a i| ∧
      (a q)^2 - 2 * q * ((m : ℝ)^q)^2 * (∑ i ∈ Finset.range q, (x i-a i)^2) ≤ 2 * (r q)^2) := by
  intro m hm x a r hx hr h0 ha hs q
  exact ⟨RankSharp.chain_error hm x a r hx hr h0 ha hs q,
    RankSharp.chain_penalty hm x a r hx hr h0 ha hs q⟩
