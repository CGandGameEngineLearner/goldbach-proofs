import Conjectures.Goldbach.F8Direct.HurwitzEMError

namespace F8Direct.EM10
open Finset Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
noncomputable section

def evenCorrection (s : ℂ) (a : ℝ) (k : ℕ) : ℂ :=
  (bernoulli (2*k) : ℂ)/(Nat.factorial (2*k) : ℂ) *
    (ascPochhammer ℂ (2*k-1)).eval s * ((400 : ℂ)+a)^(-s-(2*k-1))

theorem boundarySum_ten_eq_five (s : ℂ) (a : ℝ) :
    boundarySum 10 s a 400 = (1/2 : ℂ)*((400 : ℂ)+a)^(-s) -
      ∑ k ∈ Finset.Icc (1 : ℕ) 5, evenCorrection s a k := by
  have hb (j : ℕ) : bernoulliKernel j (400 : ℝ) =
      (bernoulli j : ℝ)/(j.factorial : ℝ) := by
    simpa using bernoulliKernel_intCast j (400 : ℤ)
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd (by decide) (by norm_num)
  unfold boundarySum
  simp_rw [hb]
  norm_num [Finset.sum_Icc_succ_top, powerDerivative, evenCorrection,
    Algebra.smul_def, h3,h5,h7,h9]
  push_cast
  ring_nf

theorem hurwitzApprox_eq_five (s : ℂ) (a : ℝ) :
    hurwitzApprox s a =
      (∑ n ∈ Finset.range 400, ((n : ℂ)+a)^(-s)) +
      ((400 : ℂ)+a)^(1-s)/(s-1) +
      (1/2 : ℂ)*((400 : ℂ)+a)^(-s) +
      ∑ k ∈ Finset.Icc (1 : ℕ) 5, evenCorrection s a k := by
  have hsum : (∑ n ∈ Finset.Icc (0 : ℕ) 400, ((n : ℂ)+a)^(-s)) =
      (∑ n ∈ Finset.range 400, ((n : ℂ)+a)^(-s)) + ((400 : ℂ)+a)^(-s) := by
    rw [← Nat.range_succ_eq_Icc_zero, Finset.sum_range_succ]
    norm_num
  rw [hurwitzApprox, boundarySum_ten_eq_five, hsum]
  have hd : ((400 : ℂ)+a)^(1-s)/(1-s) = -(((400 : ℂ)+a)^(1-s)/(s-1)) := by
    nth_rw 2 [show (1 : ℂ)-s = -(s-1) by ring]
    rw [div_neg]
  rw [hd]
  ring

theorem hurwitzZeta_eq_five_with_remainder {σ a : ℝ} (hσ : 1/2 ≤ σ)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) ((σ : ℂ)+1000*Complex.I) =
      (∑ n ∈ Finset.range 400, ((n : ℂ)+a)^(-((σ : ℂ)+1000*Complex.I))) +
      ((400 : ℂ)+a)^(1-((σ : ℂ)+1000*Complex.I))/(((σ : ℂ)+1000*Complex.I)-1) +
      (1/2 : ℂ)*((400 : ℂ)+a)^(-((σ : ℂ)+1000*Complex.I)) +
      (∑ k ∈ Finset.Icc (1 : ℕ) 5, evenCorrection ((σ : ℂ)+1000*Complex.I) a k) +
      hurwitzRemainder σ a := by
  have h := hurwitzZeta_sub_approx hσ ha
  rw [hurwitzApprox_eq_five] at h
  linear_combination h

end
end F8Direct.EM10
