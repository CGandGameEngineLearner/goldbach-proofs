module

public import EHP.CenteredRootProductLower
public import EHP.FiniteRootDiskGrowth

@[expose] public section
noncomputable section
open Polynomial Complex Finset

namespace EHP

/-- Reverse the coefficients after division by the leading power of the
evaluation point. The radius used later is strictly positive. -/
theorem eval_div_power_eq_reverse_sum (P : ℂ[X]) (d : ℕ) (hd : P.natDegree≤d)
    (z : ℂ) (hz : z≠0) :
    P.eval z/z^d=∑ i∈range (d+1), P.coeff (d-i)/z^i := by
  rw [Polynomial.eval_eq_sum_range' (p:=P) (hd.trans_lt (Nat.lt_succ_self d)),
    Finset.sum_div,←Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i≤d := by simpa only [mem_range,Nat.lt_succ_iff] using hi
  change P.coeff (d-i)*z^(d-i)/z^d=P.coeff (d-i)/z^i
  apply (div_eq_div_iff (pow_ne_zero _ hz) (pow_ne_zero _ hz)).mpr
  rw [mul_assoc,←pow_add,Nat.sub_add_cancel hi']

/-- The reciprocal polynomial evaluated at a dilated inverse radius is
the product of the corresponding normalized linear factors. -/
theorem dilated_root_product_expansion (G : ℂ[X]) (hG : G.Monic)
    (ξ : Fin G.natDegree → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=G.roots)
    (a z : ℂ) (ha : a≠0) (hz : z≠0) :
    (∏ i,(1-(a/z)*ξ i))=∑ i∈range (G.natDegree+1), G.coeff (G.natDegree-i)*a^i/z^i := by
  let y := z/a
  have hy : y≠0 := div_ne_zero hz ha
  have he : G.eval y=∏ i,(y-ξ i) := by
    rw [(IsAlgClosed.splits G).eval_eq_prod_roots_of_monic hG,←hξ]
    simp only [Multiset.map_coe,List.map_ofFn,Multiset.prod_coe,List.prod_ofFn,Function.comp_apply]
  calc
    _ = ∏ i,((y-ξ i)/y) := by
      apply prod_congr rfl
      intro i _
      dsimp only [y]
      field_simp
    _ = G.eval y/y^G.natDegree := by simp only [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,he]
    _ = _ := by
      rw [eval_div_power_eq_reverse_sum G G.natDegree le_rfl y hy]
      apply sum_congr rfl
      intro i _
      dsimp only [y]
      rw [div_pow,div_div_eq_mul_div]

/-- A lower bound uniform throughout the exterior disk. The translation
term in the product cancels because the higher derivative is centered. -/
theorem dilated_root_product_lower {m : ℕ} (ξ : Fin m → ℂ) (hcent : ∑ i,ξ i=0)
    (a r A P₂ : ℝ) (ha : 0≤a) (hr : 0<r) (hA : ∀ i,‖ξ i‖≤A)
    (hP₂ : (∑ i,‖ξ i‖^2)≤P₂) (hsep : (a/r*A)^2≤1)
    (z : ℂ) (hz : r≤‖z‖) :
    (1-(a/r*A)^2)*(1+(a/r*A)^2-(a/r)^2*P₂)≤‖∏ i,(1-((a:ℂ)/z)*ξ i)‖ := by
  let u := (a:ℂ)/z
  have hu : ‖u‖≤a/r := by
    rw [show ‖u‖=a/‖z‖ by simp [u,abs_of_nonneg ha]]
    exact div_le_div_of_nonneg_left ha hr hz
  have haq : 0≤a/r := div_nonneg ha hr.le
  apply centered_root_product_lower (fun i => u*ξ i) (by rw [←mul_sum,hcent,mul_zero])
    _ _ (sq_nonneg _) hsep
  · intro i
    rw [norm_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul hu (hA i) (norm_nonneg _) haq) 2
  · simp only [norm_mul,mul_pow,←Finset.mul_sum]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu 2) hP₂ (sum_nonneg (fun i _ => sq_nonneg _))
      (sq_nonneg _)

end EHP
