module

public import EHP.QuadraticLineDeficit
public import EHP.RootEnergyBridge
public import EHP.WeightedRootSimilarity

@[expose] public section

noncomputable section

open Polynomial MeasureTheory Filter Set
open scoped Topology ENNReal NNReal

namespace EHP

def equalPairConstant : ℝ := sineRootIntegral ^ 2 / (2*Real.pi)

theorem equalPairConstant_nonneg : 0 ≤ equalPairConstant :=
  div_nonneg (sq_nonneg _) Real.two_pi_pos.le

theorem opposite_unit_roots :
    (List.ofFn (![-1,1] : Fin 2 → ℂ) : Multiset ℂ) =
      (X^2 + C (-1) : ℂ[X]).roots := by
  have he : (X^2 + C (-1) : ℂ[X]) = (X-C (-1))*(X-C 1) := by
    simp
    ring
  rw [he, roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)),
    roots_X_sub_C, roots_X_sub_C]
  simp [List.ofFn_succ]
  rfl

theorem opposite_unit_root_energy :
    weightedRootEnergy (![-1,1] : Fin 2 → ℂ) (fun _ => 1) =
      ENNReal.ofReal (sineRootIntegral^2 / Real.pi) := by
  have hp : (X^2 + C (-1) : ℂ[X]).Monic := monic_X_pow_add_C _ (by decide)
  have hn : 0 < (X^2 + C (-1) : ℂ[X]).natDegree := by rw [natDegree_X_pow_add_C]; decide
  rw [← angular_mean_eq_weightedRootEnergy _ hp hn _ opposite_unit_roots]
  have he (φ : ℝ) : affineLineDeficit (X^2 + C (-1)) 0
      (Complex.exp ((φ:ℂ)*Complex.I)) =
      sineRootIntegral * Real.sqrt |Real.sin φ| := by
    rw [quadratic_affineLineDeficit]
    simp [Complex.mul_im, Complex.exp_im]
  simp_rw [he]
  have hI := sineRootIntegral_nonneg
  have hc : Continuous (fun φ : ℝ => sineRootIntegral * Real.sqrt |Real.sin φ|) := by fun_prop
  have hi := hc.continuousOn.integrableOn_Icc
    (a := -(Real.pi/2)) (b := Real.pi/2) (μ := volume)
  have hint : (∫⁻ φ in Ioo (-(Real.pi/2)) (Real.pi/2),
      ENNReal.ofReal (sineRootIntegral * Real.sqrt |Real.sin φ|)) =
        ENNReal.ofReal (sineRootIntegral^2) := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc,
      ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall (fun _ => by positivity)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_const_mul, integral_sqrt_abs_sin_symmetric, ← sq]
  rw [hint, ← ENNReal.ofReal_inv_of_pos Real.pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le)]
  congr 1
  ring

/-- The energy of two equal point masses depends only on their distance. -/
theorem equal_pair_root_energy (a b : ℂ) :
    weightedRootEnergy (![a,b] : Fin 2 → ℂ) (fun _ => 1) =
      ENNReal.ofReal (equalPairConstant * ‖a-b‖) := by
  by_cases hab : a = b
  · subst b
    have he (z : ℂ) :
        weightedRootDefect (![a,a] : Fin 2 → ℂ) (fun _ => 1) z = 0 := by
      simp only [weightedRootDefect, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, one_mul, one_smul]
      rw [← two_smul ℝ (1/(z-a)), norm_smul]
      norm_num
      ring
    simp only [weightedRootEnergy, he, ENNReal.ofReal_zero, lintegral_zero,
      mul_zero, sub_self, norm_zero]
  · let s : ℂ := (b-a)/2
    let t : ℂ := (a+b)/2
    have hs : s ≠ 0 := div_ne_zero (sub_ne_zero.mpr (Ne.symm hab)) (by norm_num)
    have he : (![a,b] : Fin 2 → ℂ) = fun j => s * (![-1,1] : Fin 2 → ℂ) j + t := by
      funext j
      fin_cases j <;> simp [s,t] <;> ring
    rw [he, weightedRootEnergy_affine _ _ s t hs, opposite_unit_root_energy,
      ← ENNReal.ofReal_mul (norm_nonneg _)]
    have hnorm : ‖s‖ = ‖a-b‖/2 := by
      simp only [s, norm_div, norm_sub_rev]
      norm_num
    rw [hnorm]
    congr 1
    unfold equalPairConstant
    ring

end EHP

