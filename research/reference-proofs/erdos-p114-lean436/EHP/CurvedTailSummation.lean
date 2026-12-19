module

public import EHP.LowTailContribution
public import EHP.HighPairTotalBound

@[expose] public section

noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators

namespace EHP

theorem curvedTailPairChange_remainder_bound (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ → ℂ) (x τ R : ℝ) (hx : 0 < x) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (jk : ℕ × ℕ) (hleft : jk ≠ (n,0)) (hright : jk ≠ (0,n)) :
    curvedTailPairChange n a x τ R jk ≤
      2*τ*(curvedRayStart τ R)^(1+x)*
        (highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*‖a jk.1‖*‖a jk.2‖) := by
  by_cases hc : (jk.1 : ZMod n) = (jk.2 : ZMod n)
  · by_cases hv : 1 < ((jk.1 : ℝ)+(jk.2 : ℝ)-1)*x
    · exact curvedTailPairChange_high_bound n a x τ R hx hτ hR hsmall jk hc hv
    · have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have hxval : x = (n : ℝ)⁻¹ := by
        apply mul_left_cancel₀ hnR
        rw [hnx, mul_inv_cancel₀ hnR]
      have hs : jk.1+jk.2 ≤ n+1 :=
        (pair_exponent_le_one_iff n jk.1 jk.2 (by omega)).mp (by simpa only [← hxval] using not_lt.mp hv)
      rcases low_congruent_pair_classification n jk.1 jk.2 hn hc hs with he | he | he
      · have hjk : jk = (jk.1,jk.1) := Prod.ext rfl he.symm
        have hdiag := curvedTailPairChange_low_diagonal n a x τ R hx hτ hR jk.1
          (by have hh := not_lt.mp hv; rw [← he] at hh; nlinarith only [hh])
        have hvdiag : ¬ 1 < ((jk.1 : ℝ)+(jk.1 : ℝ)-1)*x := by
          simpa only [← he] using hv
        rw [hjk, highPairKernel, ite_eq_right (fun h => hvdiag h.2), zero_mul, zero_mul, mul_zero]
        exact hdiag
      · exact (hright (Prod.ext he.1 he.2)).elim
      · exact (hleft (Prod.ext he.1 he.2)).elim
  · rw [curvedTailPairChange_noncongruent n a x τ R jk hc]
    simp only [highPairKernel, hc, false_and, ite_false, zero_mul, mul_zero, le_refl]

/-- Summation of all coefficient contributions. The hypotheses on the
scalar matrix and linear weights are precisely the separate numerical
bounds needed for a quantitative application. -/
theorem curved_tail_bound_from_pair_sum (n : ℕ) (hn : 2 ≤ n)
    (a : ℕ → ℂ) (x τ R T H A S : ℝ)
    (hx : 0 < x) (hx1 : x < 1) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hR : 0 < R) (hsmall : τ*R ≤ 1/2)
    (hT0 : 0 ≤ T) (hH : 0 ≤ H) (hA : 0 ≤ A) (ha0 : a 0 = 1) (ha1 : a 1 = 0)
    (hrow : ∀ j, Summable (fun k => highPairKernel n x (curvedRayStart τ R) (j+2) (k+2)))
    (hT : ∀ j, (∑' k, highPairKernel n x (curvedRayStart τ R) (j+2) (k+2)) ≤ T)
    (ha : Summable (fun j => ‖a (j+2)‖^2))
    (haH : (∑' j, ‖a (j+2)‖^2) ≤ H^2)
    (hw : Summable (fun q => (curvedLinearWeight x (curvedRayStart τ R) q)^2))
    (hwA : (∑' q, (curvedLinearWeight x (curvedRayStart τ R) q)^2) ≤ A^2)
    (hS : HasSum (curvedTailPairChange n a x τ R) S) :
    S ≤ 2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) +
      2*τ*(curvedRayStart τ R)^(1+x)*(T*H^2+2*H*A) := by
  let B : ℕ × ℕ → ℝ := fun jk => highPairKernel n x (curvedRayStart τ R) jk.1 jk.2*
    ‖a jk.1‖*‖a jk.2‖
  let D : ℝ := 2*τ*(curvedRayStart τ R)^(1+x)
  have hs := (curvedRayStart_mem τ R hτ hR).1
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB0 (jk : ℕ × ℕ) : 0 ≤ B jk := by
    exact mul_nonneg (mul_nonneg (highPairKernel_nonneg n x (curvedRayStart τ R) hs.le _ _)
      (norm_nonneg _)) (norm_nonneg _)
  obtain ⟨hB, hBT⟩ := high_pair_total_bound n (by omega) x (curvedRayStart τ R) T H A a
    hx hx1 hnx hs.le hT0 hH hA ha0 ha1 hrow hT ha haH hw hwA
  have hdistinct : (0,n) ≠ (n,0) := by simp [show n ≠ 0 by omega]
  have hrem := hasSum_ite_sub_hasSum (hasSum_ite_sub_hasSum hS (n,0)) (0,n)
  simp only [hdistinct, ite_false] at hrem
  have hpoint (jk : ℕ × ℕ) :
      (if jk = (0,n) then 0 else if jk = (n,0) then 0 else curvedTailPairChange n a x τ R jk) ≤
        D*B jk := by
    by_cases hr : jk = (0,n)
    · simp only [hr, ite_true]
      exact mul_nonneg hD (hB0 _)
    by_cases hl : jk = (n,0)
    · simp only [hl, ite_true, ite_self]
      exact mul_nonneg hD (hB0 _)
    simp only [hr, hl, ite_false]
    exact curvedTailPairChange_remainder_bound n hn a x τ R hx hnx hτ hR hsmall jk hl hr
  have hb := Summable.tsum_le_tsum hpoint hrem.summable (hB.mul_left D)
  rw [hrem.tsum_eq, tsum_mul_left] at hb
  have hbT := mul_le_mul_of_nonneg_left hBT hD
  have hfirst := curvedTailPairChange_first_pair_bound n a x τ R hn ha0 hnx hx hx1 hτ hR
  change S ≤ _+D*(T*H^2+2*H*A)
  linarith only [hb, hbT, hfirst]

end EHP
