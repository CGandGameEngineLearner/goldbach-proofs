module

public import EHP.RootResolvent
public import EHP.Deformation.SquareRoot

@[expose] public section

noncomputable section

open Polynomial Complex MeasureTheory Filter Set Metric Finset
open scoped Topology ENNReal NNReal

namespace EHP

theorem rootProduct_analytic {m : ℕ} (ξ : Fin m → ℂ) (t : ℂ) :
    AnalyticAt ℂ (rootProduct ξ) t := by
  exact Finset.analyticAt_fun_prod _ (fun j _ => analyticAt_const.sub
    (analyticAt_const.mul analyticAt_id))

theorem rootProduct_ne_zero {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1)
    (t : ℂ) (ht : ‖t‖ < 1) : rootProduct ξ t≠0 := by
  have h := (rootProduct_bounds ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl).1
  exact norm_ne_zero_iff.mp (ne_of_gt ((pow_pos (by linarith : 0 < 1-‖t‖) m).trans_le h))

theorem rootResolvent_analytic {m : ℕ} (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    AnalyticOnNhd ℂ (rootResolvent ξ) (ball (0 : ℂ) 1) := by
  intro t ht
  apply AnalyticAt.div_const
  apply Finset.analyticAt_fun_sum
  intro j hj
  apply (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv
  apply inverse_disk_nonzero (ξ j*t) ‖t‖ (mem_ball_zero_iff.mp ht)
  rw [norm_mul]
  nlinarith [hξ j,norm_nonneg t,norm_nonneg (ξ j)]

theorem rootResolvent_ne_zero {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (t : ℂ) (ht : ‖t‖ < 1) :
    rootResolvent ξ t≠0 := by
  have h := rootResolvent_realpart_bound hm ξ hξ t ‖t‖ (norm_nonneg t) ht le_rfl
  have hp : 0 < (rootResolvent ξ t).re := (by positivity : 0 < 1/(1+‖t‖)).trans_le h
  intro he
  rw [he,Complex.zero_re] at hp
  exact lt_irrefl _ hp

theorem rootResolvent_zero {m : ℕ} (hm : 0 < m) (ξ : Fin m → ℂ) :
    rootResolvent ξ 0=1 := by
  have hmC : (m : ℂ)≠0 := by exact_mod_cast hm.ne'
  simp [rootResolvent,hmC]

theorem rootProduct_zero {m : ℕ} (ξ : Fin m → ℂ) : rootProduct ξ 0=1 := by
  simp [rootProduct]

theorem rootResolvent_square_root {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) :
    ∃ H : ℂ → ℂ, H 0=1 ∧ AnalyticOnNhd ℂ H (ball (0 : ℂ) 1) ∧
      ∀ t ∈ ball (0 : ℂ) 1, H t^2=rootResolvent ξ t ∧ H t≠0 ∧
        ‖H t‖^2=‖rootResolvent ξ t‖ := by
  exact exists_normalized_analytic_square_root (rootResolvent ξ) 1 zero_lt_one
    (rootResolvent_analytic ξ hξ)
    (fun t ht => rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht))
    (rootResolvent_zero hm ξ)

theorem rootProduct_polynomial_identity (p : ℂ[X]) (hp : p.Monic)
    (ξ : Fin p.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots)
    (z : ℂ) (hz : z≠0) : p.eval z=z^p.natDegree*rootProduct ξ z⁻¹ := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hp,← hξ]
  simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  have he (j : Fin p.natDegree) : z-ξ j=z*(1-ξ j*z⁻¹) := by field_simp
  simp_rw [he]
  rw [Finset.prod_mul_distrib]
  simp [rootProduct]

theorem rootResolvent_logDerivative (p : ℂ[X]) (hp : p.Monic)
    (hn : 0 < p.natDegree) (ξ : Fin p.natDegree → ℂ)
    (hξ : (List.ofFn ξ : Multiset ℂ)=p.roots) (hunit : ∀ j, ‖ξ j‖ ≤ 1)
    (z : ℂ) (hz : 1 < ‖z‖) :
    p.derivative.eval z/p.eval z = (p.natDegree : ℂ)*rootResolvent ξ z⁻¹/z := by
  have hz0 : z≠0 := norm_ne_zero_iff.mp (by linarith : ‖z‖≠0)
  have ht : ‖z⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hz
  have hpz : p.eval z≠0 := by
    rw [rootProduct_polynomial_identity p hp ξ hξ z hz0]
    exact mul_ne_zero (pow_ne_zero _ hz0) (rootProduct_ne_zero ξ hunit _ ht)
  have hm : (p.natDegree : ℂ)≠0 := by exact_mod_cast hn.ne'
  rw [root_enumeration_logarithmic_derivative p ξ hξ z hpz,rootResolvent,
    mul_div_cancel₀ _ hm,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : z-ξ j≠0 := by
    intro he
    have heq := sub_eq_zero.mp he
    rw [heq] at hz
    linarith [hunit j]
  have hden : 1-ξ j*z⁻¹≠0 := inverse_disk_nonzero _ ‖z⁻¹‖ ht (by
    rw [norm_mul]; nlinarith [hunit j,norm_nonneg (ξ j),norm_nonneg z⁻¹])
  field_simp

end EHP
