module

public import Mathlib.Analysis.Polynomial.Fourier
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Complex Polynomial Finset Metric
open scoped ComplexConjugate

namespace EHP

private def reflectedRootFactor (ξ : ℂ) : ℂ[X] :=
  if 1 < ‖ξ‖ then 1 - C (conj ξ) * X else X - C ξ

private theorem reflectedRootFactor_degree (ξ : ℂ) : (reflectedRootFactor ξ).natDegree ≤ 1 := by
  unfold reflectedRootFactor
  split
  · exact (natDegree_sub_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_le (conj ξ) (X : ℂ[X])))
  · simp

private theorem reflectedRootFactor_endpoints (ξ : ℂ) :
    ‖(reflectedRootFactor ξ).coeff 0‖ = min 1 ‖ξ‖ ∧
    ‖(reflectedRootFactor ξ).coeff 1‖ = max 1 ‖ξ‖ := by
  by_cases h : 1 < ‖ξ‖
  · simp [reflectedRootFactor,h,min_eq_left h.le,max_eq_right h.le,coeff_one]
  · have h' := le_of_not_gt h
    simp [reflectedRootFactor,h,min_eq_right h',max_eq_left h']

private theorem reflectedRootFactor_on_circle (ξ z : ℂ) (hz : ‖z‖ = 1) :
    ‖(reflectedRootFactor ξ).eval z‖ = ‖z - ξ‖ := by
  unfold reflectedRootFactor
  split
  · simp only [eval_sub,eval_one,eval_mul,eval_C,eval_X]
    have h := Complex.mul_conj' z
    rw [hz] at h
    have he : 1 - conj ξ * z = z * conj (z - ξ) := by
      rw [map_sub,mul_sub,h]
      push_cast
      ring
    rw [he,norm_mul,hz,one_mul,norm_conj]
  · simp

private theorem square_sum_on_range (P : ℂ[X]) (m : ℕ) (hm : P.natDegree ≤ m) :
    (∑ j ∈ range (m+1), ‖P.coeff j‖^2) = Real.circleAverage (fun z => ‖P.eval z‖^2) 0 1 := by
  have he := P.sum_over_range' (f := fun _ c => ‖c‖^2) (by simp) (m+1) (by omega)
  change (∑ j ∈ P.support, ‖P.coeff j‖^2) = _ at he
  exact he.symm.trans P.sum_sq_norm_coeff_eq_circleAverage

private theorem square_sum_endpoints (m : ℕ) (hm : 0<m) (f : ℕ → ℝ) :
    (∑ j ∈ range (m+1), f j) = f 0 + (∑ j ∈ range (m-1), f (j+1)) + f m := by
  rw [sum_range_succ]
  congr 1
  conv_lhs => rw [show m=(m-1)+1 by omega,sum_range_succ']
  exact add_comm _ _

/-- Gonçalves' inequality for a monic polynomial with constant coefficient of
modulus one. Each zero outside the disk is reflected in the unit circle
before Parseval's formula is applied. Roots are counted with multiplicity. -/
theorem goncalves_root_product (P : ℂ[X]) {m : ℕ} (hm : 0 < m)
    (hmonic : P.Monic) (hdeg : P.natDegree = m) (hconst : ‖P.coeff 0‖ = 1)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    let J := ∏ i, max 1 ‖ξ i‖
    J^2 + (J⁻¹)^2 ≤ 2 + ∑ j ∈ range (m-1), ‖P.coeff (j+1)‖^2 := by
  classical
  let J := ∏ i, max 1 ‖ξ i‖
  let Q := ∏ i, reflectedRootFactor (ξ i)
  change J^2 + (J⁻¹)^2 ≤ _
  have hfac := (IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hmonic
  rw [← hξ] at hfac
  have hprod : (∏ i, ‖ξ i‖) = 1 := by
    rw [hfac] at hconst
    simpa only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,
      Multiset.prod_coe,List.prod_ofFn,norm_prod] using hconst
  have hj : 0 < J := prod_pos fun i _ => lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hmin : (∏ i, min 1 ‖ξ i‖) = J⁻¹ := by
    have he : (∏ i, min 1 ‖ξ i‖) * J = 1 := by
      dsimp [J]
      rw [←prod_mul_distrib]
      refine Eq.trans ?_ hprod
      apply prod_congr rfl
      intro i _
      rcases le_total 1 ‖ξ i‖ with h|h
      · rw [min_eq_left h,max_eq_right h,one_mul]
      · rw [min_eq_right h,max_eq_left h,mul_one]
    apply (mul_right_cancel₀ hj.ne')
    simpa [hj.ne'] using he
  have hQ0 : ‖Q.coeff 0‖ = J⁻¹ := by
    change ‖(∏ i, reflectedRootFactor (ξ i)).coeff 0‖ = _
    rw [coeff_zero_prod,norm_prod,←hmin]
    exact prod_congr rfl fun i _ => (reflectedRootFactor_endpoints (ξ i)).1
  have hQm : ‖Q.coeff m‖ = J := by
    have he := coeff_prod_of_natDegree_le (s:=univ) (fun i => reflectedRootFactor (ξ i)) 1
      (fun i _ => reflectedRootFactor_degree (ξ i))
    simp only [card_univ,Fintype.card_fin,mul_one] at he
    change ‖(∏ i, reflectedRootFactor (ξ i)).coeff m‖ = _
    rw [he,norm_prod]
    exact prod_congr rfl fun i _ => (reflectedRootFactor_endpoints (ξ i)).2
  have hQdeg : Q.natDegree ≤ m := by
    apply (natDegree_prod_le (s:=univ) (fun i => reflectedRootFactor (ξ i))).trans
    exact (sum_le_sum (fun i _ => reflectedRootFactor_degree (ξ i))).trans_eq (by simp)
  have he : (∑ j ∈ range (m+1), ‖Q.coeff j‖^2) = ∑ j ∈ range (m+1), ‖P.coeff j‖^2 := by
    rw [square_sum_on_range _ _ hQdeg,square_sum_on_range _ _ hdeg.le]
    apply Real.circleAverage_congr_sphere
    intro z hz
    have hz' : ‖z‖ = 1 := by simpa using (mem_sphere_zero_iff_norm.mp hz)
    have hEval := (IsAlgClosed.splits P).eval_eq_prod_roots_of_monic hmonic z
    rw [←hξ] at hEval
    change ‖(∏ i, reflectedRootFactor (ξ i)).eval z‖^2 = ‖P.eval z‖^2
    simp only [eval_prod,hEval,Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,
      Function.comp_apply,norm_prod,reflectedRootFactor_on_circle _ _ hz']
  have hpTop : ‖P.coeff m‖ = 1 := by
    rw [←hdeg,coeff_natDegree,hmonic.leadingCoeff,norm_one]
  rw [square_sum_endpoints m hm,square_sum_endpoints m hm,hQ0,hQm,hconst,hpTop] at he
  have hnon : 0 ≤ ∑ j ∈ range (m-1), ‖Q.coeff (j+1)‖^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [he,hnon]

end EHP
