import Conjectures.Goldbach.F8Direct.HurwitzEMLift
import Conjectures.Goldbach.F8Direct.EM10Bounds
import Conjectures.Goldbach.F8Direct.InheritedCritical

namespace F8Direct.EM10
open Finset Set MeasureTheory
open AnalyticNumberTheory.AnalyticTools.Summation
noncomputable section

def hurwitzApprox (s : ℂ) (a : ℝ) : ℂ :=
  (∑ n ∈ Finset.Icc (0 : ℕ) 400, ((n : ℂ)+a)^(-s)) -
    ((400 : ℂ)+a)^(1-s)/(1-s) - boundarySum 10 s a 400

def characterApprox (s : ℂ) : ℂ :=
  (3 : ℂ)^(-s)*(hurwitzApprox s (1/3)-hurwitzApprox s (2/3))

theorem kernelDerivative_ten (σ a x : ℝ) :
    kernelDerivative 10 ((σ : ℂ)+1000*Complex.I) a x =
      ((ascPochhammer ℂ 10).eval ((σ : ℂ)+1000*Complex.I)/(Nat.factorial 10 : ℂ)) *
        tailIntegrand σ a x := by
  simp only [kernelDerivative, powerDerivative, bernoulliKernel, periodicBernoulli,
    tailIntegrand, Algebra.smul_def]
  push_cast
  norm_num only [show (-1 : ℂ)^10 = 1 by norm_num, one_mul]
  simp only [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  congr 2
  exact mul_comm _ _

theorem hurwitzRemainder_eq_integral (σ a : ℝ) :
    hurwitzRemainder σ a =
      -(∫ x in Set.Ioi (400 : ℝ), kernelDerivative 10 ((σ : ℂ)+1000*Complex.I) a x) := by
  simp_rw [kernelDerivative_ten]
  rw [integral_const_mul]
  simp only [hurwitzRemainder, neg_mul]

theorem hurwitzZeta_sub_approx {σ a : ℝ} (hσ : 1/2 ≤ σ)
    (ha : a ∈ Set.Ioc (0 : ℝ) 1) :
    HurwitzZeta.hurwitzZeta (a : UnitAddCircle) ((σ : ℂ)+1000*Complex.I) -
      hurwitzApprox ((σ : ℂ)+1000*Complex.I) a = hurwitzRemainder σ a := by
  have hs : 0 < ((σ : ℂ)+1000*Complex.I).re := by simp; linarith
  have hs1 : (σ : ℂ)+1000*Complex.I ≠ 1 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  rw [hurwitzZeta_eq_order_ten ha hs hs1, hurwitzRemainder_eq_integral]
  dsimp only [hurwitzApprox]
  ring

theorem actual_character_hurwitz (s : ℂ) :
    Zero1.chi.LFunction s = (3 : ℂ)^(-s)*
      (HurwitzZeta.hurwitzZeta ((1/3 : ℝ) : UnitAddCircle) s -
        HurwitzZeta.hurwitzZeta ((2/3 : ℝ) : UnitAddCircle) s) := by
  rw [Zero1.actualFn]
  have h1 : ZMod.toAddCircle (1 : ZMod 3) = ((1/3 : ℝ) : UnitAddCircle) := by
    simpa using (ZMod.toAddCircle_natCast (N := 3) 1)
  have h2 : ZMod.toAddCircle (2 : ZMod 3) = ((2/3 : ℝ) : UnitAddCircle) := by
    simpa using (ZMod.toAddCircle_natCast (N := 3) 2)
  rw [h1,h2]

theorem actual_character_sub_approx {σ : ℝ} (hσ : 1/2 ≤ σ) :
    Zero1.chi.LFunction ((σ : ℂ)+1000*Complex.I) -
      characterApprox ((σ : ℂ)+1000*Complex.I) = characterRemainder σ := by
  have h1 := hurwitzZeta_sub_approx hσ (a := 1/3) (by constructor <;> norm_num)
  have h2 := hurwitzZeta_sub_approx hσ (a := 2/3) (by constructor <;> norm_num)
  rw [actual_character_hurwitz]
  dsimp only [characterApprox, characterRemainder]
  linear_combination (3 : ℂ)^(-((σ : ℂ)+1000*Complex.I))*h1 -
    (3 : ℂ)^(-((σ : ℂ)+1000*Complex.I))*h2

theorem norm_actual_character_sub_approx_lt {σ : ℝ}
    (hσ0 : 1/2 ≤ σ) (hσ1 : σ ≤ 5/4) :
    ‖Zero1.chi.LFunction ((σ : ℂ)+1000*Complex.I) -
      characterApprox ((σ : ℂ)+1000*Complex.I)‖ < 21/25000 := by
  rw [actual_character_sub_approx hσ0]
  exact norm_characterRemainder_lt hσ0 hσ1

end
end F8Direct.EM10
