module

public import EHP.HighPartBetaDerivative

@[expose] public section

noncomputable section

open Polynomial Finset Complex

namespace EHP

theorem exp_neg_ratio_le_one_sub (t:ℝ) (_ht:0≤t) (ht1:t<1) :
    Real.exp (-t/(1-t))≤1-t := by
  have hpos:0<1-t:=sub_pos.mpr ht1
  have hlog:=Real.one_sub_inv_le_log_of_pos hpos
  have he:1-(1-t)⁻¹=-t/(1-t):=by field_simp; ring
  rw [he] at hlog
  simpa only [Real.exp_log hpos] using Real.exp_le_exp.mpr hlog

theorem separated_root_factor_bounds (a R r:ℝ) (ha:0≤a) (hr:0<r) (hsep:a*R<r)
    (ξ z:ℂ) (hξ:‖ξ‖≤R) (hz:r≤‖z‖) :
    z-(a:ℂ)*ξ≠0 ∧
    ‖(a:ℂ)*ξ/(z-(a:ℂ)*ξ)‖≤a*‖ξ‖/(r-a*R) ∧
    ‖z‖*Real.exp (-(a*‖ξ‖/(r-a*R)))≤‖z-(a:ℂ)*ξ‖ := by
  have hzpos:0<‖z‖:=hr.trans_le hz
  have hD:0<r-a*R:=sub_pos.mpr hsep
  have hax:a*‖ξ‖≤a*R:=mul_le_mul_of_nonneg_left hξ ha
  have hax0:0≤a*‖ξ‖:=mul_nonneg ha (norm_nonneg _)
  have hn:‖(a:ℂ)*ξ‖=a*‖ξ‖:=by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha]
  have hlower:r-a*R≤‖z-(a:ℂ)*ξ‖:=by
    have hh:=norm_sub_norm_le z ((a:ℂ)*ξ)
    rw [hn] at hh
    linarith
  have hnonzero:z-(a:ℂ)*ξ≠0:=norm_pos_iff.mp (hD.trans_le hlower)
  refine ⟨hnonzero,?_,?_⟩
  · rw [norm_div,hn]
    exact div_le_div_of_nonneg_left hax0 hD hlower
  · have hpoint:0<‖z‖-a*‖ξ‖:=by linarith
    have ht:a*‖ξ‖/‖z‖<1:=(div_lt_one hzpos).mpr (by linarith)
    have hexp:=exp_neg_ratio_le_one_sub (a*‖ξ‖/‖z‖) (div_nonneg hax0 hzpos.le) ht
    have he:(-(a*‖ξ‖/‖z‖))/(1-a*‖ξ‖/‖z‖)=-(a*‖ξ‖/(‖z‖-a*‖ξ‖)):=by field_simp
    rw [he] at hexp
    have hratio:a*‖ξ‖/(‖z‖-a*‖ξ‖)≤a*‖ξ‖/(r-a*R):=
      div_le_div_of_nonneg_left hax0 hD (by linarith)
    calc
      _≤‖z‖*Real.exp (-(a*‖ξ‖/(‖z‖-a*‖ξ‖))) := by
        gcongr
      _≤‖z‖*(1-a*‖ξ‖/‖z‖):=mul_le_mul_of_nonneg_left hexp hzpos.le
      _=‖z‖-a*‖ξ‖:=by field_simp
      _≤‖z-(a:ℂ)*ξ‖:=by simpa only [hn] using norm_sub_norm_le z ((a:ℂ)*ξ)

theorem separated_root_product_bounds (m:ℕ) (ξ:Fin m→ℂ)
    (a R r S:ℝ) (ha:0≤a) (hr:0<r) (hsep:a*R<r)
    (hξ:∀ i,‖ξ i‖≤R) (hS:∑ i,‖ξ i‖≤S) (z:ℂ) (hz:r≤‖z‖) :
    (∀ i,z-(a:ℂ)*ξ i≠0) ∧
    (∑ i,‖(a:ℂ)*ξ i/(z-(a:ℂ)*ξ i)‖)≤a*S/(r-a*R) ∧
    ‖z‖^m*Real.exp (-(a*S/(r-a*R)))≤‖∏ i,(z-(a:ℂ)*ξ i)‖ := by
  have hf:=fun i => separated_root_factor_bounds a R r ha hr hsep (ξ i) z (hξ i) hz
  have hD:0<r-a*R:=sub_pos.mpr hsep
  have hsum:a*(∑ i,‖ξ i‖)/(r-a*R)≤a*S/(r-a*R):=by gcongr
  refine ⟨fun i => (hf i).1,?_,?_⟩
  · calc
      _≤∑ i,a*‖ξ i‖/(r-a*R):=Finset.sum_le_sum fun i _ => (hf i).2.1
      _=a*(∑ i,‖ξ i‖)/(r-a*R):=by rw [← sum_div,← mul_sum]
      _≤_:=hsum
  · have hprod:(∏ i:Fin m,‖z‖*Real.exp (-(a*‖ξ i‖/(r-a*R))))≤
        ∏ i:Fin m,‖z-(a:ℂ)*ξ i‖ := by
      apply Finset.prod_le_prod₀
      · intros; positivity
      · intro i _; exact (hf i).2.2
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_sum,
      ← norm_prod] at hprod
    have he:(∑ i:Fin m,-(a*‖ξ i‖/(r-a*R)))=-(a*(∑ i,‖ξ i‖)/(r-a*R)):=by
      rw [sum_neg_distrib,← sum_div,← mul_sum]
    rw [he] at hprod
    apply le_trans _ hprod
    gcongr

end EHP
