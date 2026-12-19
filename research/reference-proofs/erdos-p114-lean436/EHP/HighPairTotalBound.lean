module

public import EHP.HighPairZeroRow
public import EHP.NonnegativeMatrixDecomposition

@[expose] public section

noncomputable section

open scoped BigOperators

namespace EHP

theorem high_pair_total_bound (n : ℕ) (hn : 0 < n) (x s T H A : ℝ) (a : ℕ → ℂ)
    (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1) (hs : 0 ≤ s)
    (hT0 : 0 ≤ T) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x s (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x s (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x s q)^2))
    (hwA : (∑' q, (curvedLinearWeight x s q)^2) ≤ A^2) :
    Summable (fun jk : ℕ × ℕ => highPairKernel n x s jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) ∧
      (∑' jk : ℕ × ℕ, highPairKernel n x s jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) ≤
        T*H^2+2*H*A := by
  let w : ℕ → ℕ → ℝ := fun j k => highPairKernel n x s j k*‖a j‖*‖a k‖
  obtain ⟨hlin, hlinB⟩ := high_pair_linear_bound n hn x s H A a hx1 hs hH hA ha haH hw hwA
  obtain ⟨hr, hrB⟩ := high_pair_zero_row_sum n hn x s a ha0 hx hx1 hnx hlin
  obtain ⟨ht, htB⟩ := high_pair_quadratic_bound n x s T H a hs hT0 hrow hT ha haH
  have hw0 (j k : ℕ) : 0 ≤ w j k := by
    exact mul_nonneg (mul_nonneg (highPairKernel_nonneg n x s hs j k) (norm_nonneg _)) (norm_nonneg _)
  have hsym (j k : ℕ) : w j k = w k j := by
    dsimp only [w]
    rw [highPairKernel_symm n x s j k]
    ring
  have h00 : w 0 0 = 0 := by
    have hh : ¬ (1 : ℝ) < ((0 : ℝ)+0-1)*x := by linarith
    simp only [w, highPairKernel, Nat.cast_zero, hh, and_false, ite_false, zero_mul]
  have h1 (k : ℕ) : w 1 k = 0 := by simp only [w, ha1, norm_zero, mul_zero, zero_mul]
  obtain ⟨hS, hSB⟩ := nonnegative_matrix_decomposition w hw0 hsym h00 h1 hr ht
  refine ⟨hS, ?_⟩
  change (∑' jk : ℕ × ℕ, w jk.1 jk.2) ≤ _
  rw [hSB]
  change 2*(∑' k, highPairKernel n x s 0 k*‖a 0‖*‖a k‖)+
    (∑' jk : ℕ × ℕ, highPairKernel n x s (jk.1+2) (jk.2+2)*‖a (jk.1+2)‖*‖a (jk.2+2)‖) ≤ _
  rw [hrB]
  linarith only [hlinB, htB]

end EHP
