module

public import EHP.LowPairClassification
public import EHP.CurvedFirstPairBeta

@[expose] public section

noncomputable section

open Complex Set MeasureTheory
open scoped Topology BigOperators ComplexConjugate

namespace EHP

theorem first_inverse_pair_sum (n : ℕ) (a : ℕ → ℂ) (x r θ : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    inversePairTerm a x r θ (n,0) + inversePairTerm a x r θ (0,n) =
      ((r^(x-2) : ℝ) : ℂ)*
        (a n*Complex.exp (((-θ : ℝ) : ℂ)*I) + conj (a n)*Complex.exp ((θ : ℂ)*I)) := by
  have he : -1-((n : ℝ)-1)*x = x-2 := by nlinarith only [hnx]
  have hp : -(n : ℝ)*x*θ = -θ := by linear_combination -θ*hnx
  have hq : -(-(n : ℝ))*x*θ = θ := by linear_combination θ*hnx
  simp only [inversePairTerm, Nat.cast_zero, add_zero, zero_add, sub_zero, zero_sub,
    ha0, map_one, one_mul, mul_one, he, hp, hq]
  ring

theorem first_inverse_pairs_two_angles (n : ℕ) (a : ℕ → ℂ) (x r θ : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    (inversePairTerm a x r θ (n,0) + inversePairTerm a x r θ (0,n) +
      (inversePairTerm a x r (Real.pi-θ) (n,0) +
        inversePairTerm a x r (Real.pi-θ) (0,n))).re =
      r^(x-2)*(4*(a n).im*Real.sin θ) := by
  rw [first_inverse_pair_sum n a x r θ ha0 hnx,
    first_inverse_pair_sum n a x r (Real.pi-θ) ha0 hnx, ← mul_add]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  congr 1
  simpa only [add_assoc] using first_pair_two_arm_phase (a n) θ

theorem first_inverse_pairs_straight_cancel (n : ℕ) (a : ℕ → ℂ) (x r : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1) :
    (inversePairTerm a x r 0 (n,0) + inversePairTerm a x r 0 (0,n) +
      (inversePairTerm a x r Real.pi (n,0) + inversePairTerm a x r Real.pi (0,n))).re = 0 := by
  simpa using first_inverse_pairs_two_angles n a x r 0 ha0 hnx

def firstCurvedPairContribution (n : ℕ) (a : ℕ → ℂ) (x τ r : ℝ) : ℝ :=
  (curvedPairTerm n a x τ 0 1 (n,0) r + curvedPairTerm n a x τ 0 1 (0,n) r +
    (curvedPairTerm n a x τ Real.pi (-1) (n,0) r +
      curvedPairTerm n a x τ Real.pi (-1) (0,n) r)).re

theorem first_curved_pair_density (n : ℕ) (a : ℕ → ℂ) (x τ r : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hτ : 0 < τ) (hr : r ∈ Ioo (0 : ℝ) (1/τ)) :
    firstCurvedPairContribution n a x τ r =
      (4*(a n).im*τ)*(r^(x-1)/Real.sqrt (1-(τ*r)^2)) := by
  have htr : 0 ≤ τ*r := mul_nonneg hτ.le hr.1.le
  have htr1 : τ*r ≤ 1 := by nlinarith [(lt_div_iff₀ hτ).mp hr.2]
  unfold firstCurvedPairContribution curvedPairTerm
  simp only [ZMod.natCast_self, Nat.cast_zero, ite_true, zero_add, one_mul, neg_one_mul,
    ← sub_eq_add_neg]
  rw [← add_div, ← add_div, ← add_div]
  rw [Complex.div_ofReal_re, first_inverse_pairs_two_angles n a x r _ ha0 hnx,
    Real.sin_arcsin (by linarith) htr1]
  have hp : r^(x-2)*r = r^(x-1) := by
    calc
      _ = r^(x-2)*r^(1 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr.1]; congr 1; ring
  calc
    _ = (4*(a n).im*τ)*(r^(x-2)*r)/Real.sqrt (1-(τ*r)^2) := by ring
    _ = _ := by rw [hp]; ring

/-- The complete signed first-pair contribution is bounded using its
positive imaginary part, without taking the modulus of the coefficient. -/
theorem first_curved_pair_integral_bound (n : ℕ) (a : ℕ → ℂ) (x τ s : ℝ)
    (ha0 : a 0 = 1) (hnx : (n : ℝ)*x = 1)
    (hx : 0 < x) (hτ : 0 < τ) (hs : 0 < s) (_hst : s < 1/τ) :
    IntegrableOn (firstCurvedPairContribution n a x τ) (Ioo s (1/τ)) ∧
      (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) ≤
        2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*τ^(1-x) := by
  let w : ℝ → ℝ := fun r => r^(x-1)/Real.sqrt (1-(τ*r)^2)
  obtain ⟨hiW, hbeta⟩ := curved_first_pair_beta_integral τ x hτ hx
  have hsub : Ioo s (1/τ) ⊆ Ioo (0 : ℝ) (1/τ) :=
    fun r hr => ⟨hs.trans hr.1, hr.2⟩
  have hiWs : IntegrableOn w (Ioo s (1/τ)) := hiW.mono_set hsub
  have hi : IntegrableOn (firstCurvedPairContribution n a x τ) (Ioo s (1/τ)) := by
    apply (hiWs.const_mul (4*(a n).im*τ)).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact (first_curved_pair_density n a x τ r ha0 hnx hτ (hsub hr)).symm
  refine ⟨hi, ?_⟩
  have he : (∫ r in Ioo s (1/τ), firstCurvedPairContribution n a x τ r) =
      (4*(a n).im*τ)*(∫ r in Ioo s (1/τ), w r) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioo
      (fun r hr => first_curved_pair_density n a x τ r ha0 hnx hτ (hsub hr))
  have hnW (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) (1/τ)) : 0 ≤ w r :=
    div_nonneg (Real.rpow_nonneg hr.1.le _) (Real.sqrt_nonneg _)
  have hint : 0 ≤ ∫ r in Ioo s (1/τ), w r :=
    setIntegral_nonneg measurableSet_Ioo (fun r hr => hnW r (hsub hr))
  have hmono : (∫ r in Ioo s (1/τ), w r) ≤ ∫ r in Ioo (0 : ℝ) (1/τ), w r := by
    apply setIntegral_mono_set hiW
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
      exact hnW r hr
    · exact Filter.Eventually.of_forall hsub
  have hp : τ*τ^(-x) = τ^(1-x) := by
    calc
      _ = τ^(1 : ℝ)*τ^(-x) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hτ]; congr 1
  rw [he]
  calc
    _ ≤ (4*max 0 (a n).im*τ)*(∫ r in Ioo s (1/τ), w r) := by gcongr; exact le_max_right _ _
    _ ≤ (4*max 0 (a n).im*τ)*(∫ r in Ioo (0 : ℝ) (1/τ), w r) :=
      mul_le_mul_of_nonneg_left hmono (by positivity)
    _ = (4*max 0 (a n).im*τ)*(τ^(-x)/2*realBetaIntegral (x/2) (1/2)) := by rw [hbeta]
    _ = 2*max 0 (a n).im*realBetaIntegral (x/2) (1/2)*(τ*τ^(-x)) := by ring
    _ = _ := by rw [hp]

end EHP
