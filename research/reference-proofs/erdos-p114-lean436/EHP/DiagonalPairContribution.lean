module

public import EHP.CurvedLowDiagonal
public import EHP.CurvedPairSeries

@[expose] public section

noncomputable section

open Complex Set MeasureTheory
open scoped Topology ComplexConjugate

namespace EHP

theorem inversePairTerm_diagonal (a : ℕ → ℂ) (x r θ : ℝ) (j : ℕ) :
    inversePairTerm a x r θ (j,j) =
      ((‖a j‖^2*r^(-1-((2 : ℝ)*j-1)*x) : ℝ) : ℂ) := by
  simp only [inversePairTerm, sub_self, neg_zero, zero_mul, Complex.ofReal_zero,
    Complex.exp_zero, mul_one]
  rw [Complex.mul_conj']
  push_cast
  congr 2
  congr 1
  ring

theorem curvedPairTerm_diagonal (n : ℕ) (a : ℕ → ℂ) (x τ θ ε r : ℝ) (j : ℕ) :
    curvedPairTerm n a x τ θ ε (j,j) r =
      ((‖a j‖^2*curvedRayWeight τ (1+((2 : ℝ)*j-1)*x) r : ℝ) : ℂ) := by
  rw [curvedPairTerm, ite_eq_left rfl, inversePairTerm_diagonal]
  unfold curvedRayWeight
  rw [show -(1+((2 : ℝ)*j-1)*x) = -1-((2 : ℝ)*j-1)*x by ring]
  push_cast
  ring

/-- Low diagonal pairs are discarded with their actual nonpositive
sign after integration; they are not included in the absolute-error sum. -/
theorem diagonal_pair_change_nonpos (n : ℕ) (a : ℕ → ℂ) (x τ θ ε R : ℝ)
    (j : ℕ) (hτ : 0 < τ) (hR : 0 < R)
    (hv : 0 < ((2 : ℝ)*j-1)*x) (hv1 : ((2 : ℝ)*j-1)*x ≤ 1) :
    ((∫ r in (curvedRayStart τ R)..(1/τ), curvedPairTerm n a x τ θ ε (j,j) r) -
      (∫ r in Ioi R, inversePairTerm a x r θ (j,j))).re ≤ 0 := by
  simp_rw [curvedPairTerm_diagonal, inversePairTerm_diagonal]
  rw [intervalIntegral.integral_ofReal, integral_complex_ofReal,
    Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re,
    intervalIntegral.integral_const_mul, integral_const_mul]
  have hh := (curved_low_diagonal_integral τ (((2 : ℝ)*j-1)*x) R hτ hR hv hv1).2
  nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ‖a j‖)]

end EHP
