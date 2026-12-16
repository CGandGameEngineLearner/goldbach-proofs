module

public import EHP.BivariatePolynomial
public import EHP.Deformation.GlobalExistence
public import EHP.Deformation.LinearODE

@[expose] public section

noncomputable section

open MvPolynomial Metric Set
open scoped Topology

namespace EHP

/-- Introducing the reciprocal of the partial derivative makes the
implicit-function differential equation an entire polynomial system. -/
def implicitPolynomialVectorField (P : MvPolynomial (Fin 2) ℂ) (x : Fin 3 → ℂ) : Fin 3 → ℂ :=
  let A := bivariateEval (pderiv 0 P) (x 0) (x 1)
  let B₀ := bivariateEval (pderiv 0 (pderiv 1 P)) (x 0) (x 1)
  let B₁ := bivariateEval (pderiv 1 (pderiv 1 P)) (x 0) (x 1)
  ![1, -A * x 2, -(x 2)^2 * (B₀ + B₁ * (-A * x 2))]

theorem implicitPolynomialVectorField_analytic (P : MvPolynomial (Fin 2) ℂ) :
    AnalyticOnNhd ℂ (implicitPolynomialVectorField P) univ := by
  intro x hx
  apply AnalyticAt.pi
  intro i
  have ht := (ContinuousLinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hy := (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hq := (ContinuousLinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).analyticAt x
  have hA := bivariateEval_analyticAt (pderiv 0 P) (fun x : Fin 3 → ℂ => x 0)
    (fun x => x 1) x ht hy
  have hB₀ := bivariateEval_analyticAt (pderiv 0 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  have hB₁ := bivariateEval_analyticAt (pderiv 1 (pderiv 1 P))
    (fun x : Fin 3 → ℂ => x 0) (fun x => x 1) x ht hy
  fin_cases i
  · exact analyticAt_const
  · exact hA.neg.mul hq
  · exact (hq.pow 2).neg.mul (hB₀.add (hB₁.mul (hA.neg.mul hq)))

theorem implicitPolynomialFlow_invariants (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (f : ℂ → Fin 3 → ℂ) (U : Set ℂ) (hU : IsOpen U) (hUc : IsPreconnected U) (h0 : 0 ∈ U)
    (hf0 : f 0 = ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹])
    (hf : ∀ z ∈ U, HasDerivAt f (implicitPolynomialVectorField P (f z)) z) :
    ∀ z ∈ U, f z 0 = z ∧ bivariateEval P z (f z 1) = bivariateEval P 0 a ∧
      f z 2 * bivariateEval (pderiv 1 P) z (f z 1) = 1 := by
  have hcoord (i : Fin 3) (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun t => f t i) (implicitPolynomialVectorField P (f z) i) z :=
    (ContinuousLinearMap.proj i : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt z (hf z hz)
  have ht (z : ℂ) (hz : z ∈ U) : f z 0 = z := by
    have hd (w : ℂ) (hw : w ∈ U) : HasDerivAt (fun t => f t 0 - t) 0 w := by
      simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, sub_self] using!
        (hcoord 0 w hw).sub (hasDerivAt_id w)
    have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hd w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hd w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, sub_zero, sub_eq_zero] using H
  let Q := pderiv 1 P
  let W : ℂ → ℂ := fun z => bivariateEval (pderiv 0 Q) (f z 0) (f z 1) +
    bivariateEval (pderiv 1 Q) (f z 0) (f z 1) *
      (-bivariateEval (pderiv 0 P) (f z 0) (f z 1) * f z 2)
  have hQ (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval Q (f z 0) (f z 1)) (W z) z := by
    simpa only [implicitPolynomialVectorField, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_one, W, Q] using
      bivariateEval_hasDerivAt Q (fun z => f z 0) (fun z => f z 1) _ _ z
        (hcoord 0 z hz) (hcoord 1 z hz)
  have hprod (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
        ((-f z 2 * W z) * (f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)) z := by
    convert! ((hcoord 2 z hz).mul (hQ z hz)).sub_const 1 using 1
    simp [implicitPolynomialVectorField, W, Q]
    ring
  have ha (i : Fin 3) : AnalyticAt ℂ (fun z => f z i) 0 :=
    ((show DifferentiableOn ℂ (fun z => f z i) U from
      fun z hz => (hcoord i z hz).differentiableAt.differentiableWithinAt).analyticOnNhd hU) 0 h0
  have hWa : AnalyticAt ℂ W 0 :=
    (bivariateEval_analyticAt (pderiv 0 Q) _ _ _ (ha 0) (ha 1)).add
      ((bivariateEval_analyticAt (pderiv 1 Q) _ _ _ (ha 0) (ha 1)).mul
        ((bivariateEval_analyticAt (pderiv 0 P) _ _ _ (ha 0) (ha 1)).neg.mul (ha 2)))
  have hzero := holomorphic_linear_ode_zero (fun z => -f z 2 * W z)
    (fun z => f z 2 * bivariateEval Q (f z 0) (f z 1) - 1)
    U hU hUc h0 ((ha 2).neg.mul hWa) hprod
    (by simp [hf0, Q, hpartial])
  have hmul (z : ℂ) (hz : z ∈ U) :
      f z 2 * bivariateEval Q (f z 0) (f z 1) = 1 := sub_eq_zero.mp (hzero z hz)
  have hPder (z : ℂ) (hz : z ∈ U) :
      HasDerivAt (fun z => bivariateEval P (f z 0) (f z 1)) 0 z := by
    convert bivariateEval_hasDerivAt P (fun z => f z 0) (fun z => f z 1) _ _ z
      (hcoord 0 z hz) (hcoord 1 z hz) using 1
    simp only [implicitPolynomialVectorField, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one]
    have H := hmul z hz
    dsimp only [Q] at H
    linear_combination bivariateEval (pderiv 0 P) (f z 0) (f z 1) * H
  intro z hz
  refine ⟨ht z hz, ?_, ?_⟩
  · have H := hU.is_const_of_deriv_eq_zero hUc
      (fun w hw => (hPder w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hPder w hw).deriv) hz h0
    simpa only [hf0, Matrix.cons_val_zero, Matrix.cons_val_one, ht z hz] using H
  · simpa only [Q, ht z hz] using hmul z hz

/-- A bounded implicit root and reciprocal partial derivative extend
holomorphically throughout the disk. The bounds are hypotheses to be
verified from the particular polynomial, not added axioms. -/
theorem exists_polynomial_implicit_function_on_disk (P : MvPolynomial (Fin 2) ℂ) (a : ℂ)
    (hpartial : bivariateEval (pderiv 1 P) 0 a ≠ 0)
    (hbound : ∀ R : ℝ, 0 < R → R < 1 → ∃ B : ℝ, 0 ≤ B ∧
      ∀ t y : ℂ, ‖t‖ ≤ R → bivariateEval P t y = bivariateEval P 0 a →
        ‖y‖ ≤ B ∧ ‖(bivariateEval (pderiv 1 P) t y)⁻¹‖ ≤ B) :
    ∃ g : ℂ → ℂ, g 0 = a ∧ AnalyticOnNhd ℂ g (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1,
        bivariateEval P t (g t) = bivariateEval P 0 a ∧
        bivariateEval (pderiv 1 P) t (g t) ≠ 0 := by
  let init : Fin 3 → ℂ := ![0, a, (bivariateEval (pderiv 1 P) 0 a)⁻¹]
  obtain ⟨f, hf0, hf⟩ := exists_holomorphic_ode_on_unitDisk_of_bound
    (implicitPolynomialVectorField P) (implicitPolynomialVectorField_analytic P) init (by
      intro R hR hR1
      obtain ⟨B, hB, hBbound⟩ := hbound R hR hR1
      refine ⟨max 1 B, ?_⟩
      intro r hr hrR f hf0 hf z hz
      have hinv := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) r)
        isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected (mem_ball_self hr) hf0 hf z hz
      have hzR : ‖z‖ ≤ R := (show ‖z‖ < r by simpa only [mem_ball, dist_zero_right] using hz).le.trans hrR
      obtain ⟨hy, hq⟩ := hBbound z (f z 1) hzR hinv.2.1
      have hqeq : f z 2 = (bivariateEval (pderiv 1 P) z (f z 1))⁻¹ := by
        have hne : bivariateEval (pderiv 1 P) z (f z 1) ≠ 0 := by
          intro he; rw [he, mul_zero] at hinv; exact zero_ne_one hinv.2.2
        apply (mul_eq_one_iff_eq_inv₀ hne).mp
        exact hinv.2.2
      apply (pi_norm_le_iff_of_nonneg (le_max_left 1 B |>.trans' zero_le_one)).mpr
      intro i
      fin_cases i
      · change ‖f z 0‖ ≤ max 1 B
        rw [hinv.1]
        exact (hzR.trans hR1.le).trans (le_max_left _ _)
      · exact hy.trans (le_max_right _ _)
      · change ‖f z 2‖ ≤ max 1 B
        rw [hqeq]
        exact hq.trans (le_max_right _ _))
  have hd (t : ℂ) (ht : t ∈ ball (0 : ℂ) 1) :=
    (ContinuousLinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt t (hf t ht)
  refine ⟨fun t => f t 1, ?_, ?_, ?_⟩
  · simp [hf0, init]
  · exact (show DifferentiableOn ℂ (fun t => f t 1) (ball (0 : ℂ) 1) from
      fun t ht => (hd t ht).differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  · intro t ht
    have H := implicitPolynomialFlow_invariants P a hpartial f (ball (0 : ℂ) 1)
      isOpen_ball (convex_ball (0 : ℂ) 1).isPreconnected (mem_ball_self zero_lt_one) hf0 hf t ht
    refine ⟨H.2.1, ?_⟩
    intro he
    have heq := H.2.2
    rw [he, mul_zero] at heq
    exact zero_ne_one heq

end EHP
