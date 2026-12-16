module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Tactic

@[expose] public section
noncomputable section
open Finset Complex

namespace EHP

private theorem product_one_sub_pair_bound {ι : Type*} (y : ι → ℝ) (c : ℝ)
    (_hc₀ : 0≤c) (hc : c≤1) (hy₀ : ∀ i, 0≤y i) (hy : ∀ i, y i≤c) (s : Finset ι) :
    1-(∑ i∈s,y i)≤∏ i∈s,(1-y i) ∧
    (1-c)*(1+c-(∑ i∈s,y i))≤∏ i∈s,(1-y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty,prod_empty,sub_zero]
    exact ⟨le_rfl,by nlinarith only [sq_nonneg c]⟩
  | insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi]
    let T := ∑ j∈s,y j
    have hT : 0≤T := sum_nonneg fun j _ => hy₀ j
    have hfac : 0≤1-y i := sub_nonneg.mpr ((hy i).trans hc)
    have h₁ := mul_le_mul_of_nonneg_left ih.1 hfac
    have h₂ := mul_le_mul_of_nonneg_left ih.2 hfac
    change (1-y i)*(1-T)≤_ at h₁
    change (1-y i)*((1-c)*(1+c-T))≤_ at h₂
    change 1-(y i+T)≤_ ∧ (1-c)*(1+c-(y i+T))≤_
    constructor
    · exact le_trans (by nlinarith only [mul_nonneg (hy₀ i) hT]) h₁
    · rcases le_total T c with ht|ht
      · exact le_trans (by nlinarith only [mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr (hy i))]) h₁
      · have hpos := mul_nonneg (mul_nonneg (sub_nonneg.mpr hc) (hy₀ i)) (sub_nonneg.mpr ht)
        exact le_trans (by nlinarith only [hpos]) h₂

private theorem one_sub_sq_le_norm_mul_exp (w : ℂ) (hw : ‖w‖≤1) :
    1-‖w‖^2≤‖1-w‖*Real.exp w.re := by
  have habs := Complex.abs_re_le_norm w
  have hre : w.re≤1 := (Complex.re_le_norm w).trans hw
  have hneg : -1≤w.re := (abs_le.mp (habs.trans hw)).1
  have hnorm : 1-w.re≤‖1-w‖ := by simpa using Complex.re_le_norm (1-w)
  have hexp : 1+w.re≤Real.exp w.re := by simpa only [add_comm] using Real.add_one_le_exp w.re
  calc
    _ ≤ (1-w.re)*(1+w.re) := by
      have hs := pow_le_pow_left₀ (abs_nonneg w.re) habs 2
      rw [sq_abs] at hs
      nlinarith only [hs]
    _ ≤ _ := mul_le_mul hnorm hexp (by linarith only [hneg]) (norm_nonneg _)

/-- The zero barycenter cancels the product of the exponential factors.
The remaining real product is bounded in terms of the total and maximal
squared moduli, including the case of points on the unit circle. -/
theorem centered_root_product_lower {m : ℕ} (w : Fin m → ℂ)
    (hcent : ∑ i,w i=0) (c X : ℝ) (hc₀ : 0≤c) (hc : c≤1)
    (hw : ∀ i, ‖w i‖^2≤c) (hX : (∑ i,‖w i‖^2)≤X) :
    (1-c)*(1+c-X)≤‖∏ i,(1-w i)‖ := by
  have hreal : ∑ i,(w i).re=0 := by simp only [←Complex.re_sum,hcent,Complex.zero_re]
  have hprod := (product_one_sub_pair_bound (fun i => ‖w i‖^2) c hc₀ hc
    (fun i => sq_nonneg _) hw univ).2
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left hX (1+c)) (sub_nonneg.mpr hc)).trans
  apply hprod.trans
  have hp : (∏ i,(1-‖w i‖^2))≤∏ i,(‖1-w i‖*Real.exp (w i).re) := by
    apply Finset.prod_le_prod₀
    · exact fun i _ => sub_nonneg.mpr ((hw i).trans hc)
    · intro i _
      apply one_sub_sq_le_norm_mul_exp
      nlinarith only [(hw i).trans hc,sq_nonneg (‖w i‖-1)]
  simpa only [prod_mul_distrib,←Real.exp_sum,hreal,Real.exp_zero,mul_one,norm_prod] using hp

end EHP
