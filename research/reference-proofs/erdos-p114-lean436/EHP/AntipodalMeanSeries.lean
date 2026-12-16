module

public import EHP.AntipodalPairMean
public import EHP.AntipodalTaylor

@[expose] public section
noncomputable section
open Complex Filter Metric Set MeasureTheory Finset
open scoped ENNReal Topology BigOperators

namespace EHP

private theorem antipodal_norm_sq (x : ℝ) (z : ℂ) :
    ‖antipodalAnalytic x z‖^2 = ‖1-z^2‖^(-x) := by
  rw [antipodalAnalytic, Complex.norm_cpow_real, ←Real.rpow_natCast _ 2,
    ←Real.rpow_mul (norm_nonneg _)]
  congr 1; push_cast; ring

private theorem antipodal_kernel_eq (x : ℝ) (z : ℂ) :
    mobiusPairKernel 1 (-1) x z = ‖1-z^2‖^(-x) := by
  simp only [mobiusPairKernel,mul_one,mul_neg,sub_neg_eq_add,←norm_mul]
  congr 2
  ring

private theorem radial_antipodal_bound (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : ‖z‖=1) :
    r*‖1-z^2‖ ≤ ‖1-((r:ℂ)*z)^2‖ := by
  apply (sq_le_sq₀ (mul_nonneg hr.le (norm_nonneg _)) (norm_nonneg _)).mp
  rw [mul_pow,mul_pow,←Complex.ofReal_pow,←Complex.real_smul,
    norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_right,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg r),norm_pow,hz,one_pow,norm_one]
  nlinarith only [sq_nonneg (1-r^2)]

private theorem antipodal_radial_parseval_lower (x r : ℝ) (hr : 0<r) (hr₁ : r<1) (J : ℕ) :
    (∑ j ∈ range J, pochhammerCoefficient (x/2) j ^ 2 * r^(4*j)) ≤
      Real.circleAverage (fun z => ‖antipodalAnalytic x z‖^2) 0 r := by
  classical
  let f := antipodalAnalytic x
  have ha := (antipodalAnalytic_analytic x).mono (closedBall_subset_ball hr₁)
  have h := analytic_circle_parseval f r hr ha
  have hsub := h.summable.sum_le_tsum ((range J).image (fun j : ℕ => 2*j)) (fun j _ => by positivity)
  rw [h.tsum_eq,Finset.sum_image (by
    intro i _ j _ hij
    change 2*i=2*j at hij
    omega)] at hsub
  apply le_of_eq_of_le _ hsub
  apply sum_congr rfl
  intro j _
  rw [←analyticTaylorSeries_coeff,antipodalAnalytic_even_coefficient,
    Complex.norm_real, Real.norm_eq_abs,sq_abs,show 2*(2*j)=4*j by omega]

/-- The first J terms of the antipodal binomial series give a lower
bound for the averaged magnification of every pair on the unit circle. -/
theorem mobius_pair_mean_series_lower (a b : ℂ) (ha : ‖a‖=1) (hb : ‖b‖=1)
    (x : ℝ) (hx : 0≤x) (J : ℕ) :
    ENNReal.ofReal (∑ j∈range J, pochhammerCoefficient (x/2) j^2) ≤
      ∫⁻ z, ENNReal.ofReal (mobiusPairKernel a b x z) ∂unitCircleProbability := by
  apply le_trans _ (mobius_pair_mean_antipodal_minimum a b ha hb x hx)
  let S (r : ℝ) := ∑ j∈range J, pochhammerCoefficient (x/2) j^2*r^(4*j)
  let B := ∫⁻ z, ENNReal.ofReal (mobiusPairKernel 1 (-1) x z) ∂unitCircleProbability
  have hrad (r : ℝ) (hr : 0<r) (hr₁ : r<1) : ENNReal.ofReal (r^x*S r) ≤ B := by
    let K (z : ℂ) := ‖1-((r:ℂ)*z)^2‖^(-x)
    have hmeas : Measurable K := by dsimp [K]; fun_prop
    have ha := (antipodalAnalytic_analytic x).mono (closedBall_subset_ball hr₁)
    have hi : Integrable K unitCircleProbability := by
      apply integrable_unitCircleProbability_of_circleIntegrable K hmeas
      apply ContinuousOn.circleIntegrable zero_le_one
      have hmap : MapsTo (fun z : ℂ => (r:ℂ)*z) (sphere 0 1) (closedBall 0 r) := by
        intro z hz
        rw [mem_closedBall_zero_iff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
          mem_sphere_zero_iff_norm.mp hz,mul_one]
      exact (((ha.continuousOn.comp (by fun_prop) hmap).norm.pow 2)).congr
        (fun z _ => (antipodal_norm_sq x _).symm)
    have hav : ENNReal.ofReal (S r) ≤ ∫⁻ z, ENNReal.ofReal (K z) ∂unitCircleProbability := by
      rw [←ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun z => Real.rpow_nonneg (norm_nonneg _) _)),
        integral_unitCircleProbability_eq_circleAverage K hmeas]
      apply ENNReal.ofReal_le_ofReal
      have h := antipodal_radial_parseval_lower x r hr hr₁ J
      rw [Real.circleAverage_eq_circleAverage_zero_one] at h
      simpa only [add_zero,antipodal_norm_sq] using h
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    apply (mul_le_mul' (le_refl (ENNReal.ofReal (r^x))) hav).trans
    have hmeas' : Measurable (fun z => ENNReal.ofReal (K z)) := ENNReal.measurable_ofReal.comp hmeas
    rw [←lintegral_const_mul _ hmeas']
    apply lintegral_mono_ae
    have hu : ∀ᵐ z ∂unitCircleProbability, ‖z‖=1 := by
      apply Measure.ae_smul_measure
      filter_upwards [ae_restrict_mem (isClosed_sphere (x:=(0:ℂ)) (ε:=1)).measurableSet] with z hz
      exact mem_sphere_zero_iff_norm.mp hz
    filter_upwards [hu,unitCircleProbability.ae_ne (1:ℂ),unitCircleProbability.ae_ne (-1:ℂ)] with z hz hp hm
    have hden : 0<‖1-z^2‖ := by
      apply norm_pos_iff.mpr
      intro hzero
      have hfactor : (z-1)*(z+1)=0 := by linear_combination -hzero
      rcases mul_eq_zero.mp hfactor with h | h
      · exact hp (sub_eq_zero.mp h)
      · exact hm (by linear_combination h)
    have hc := Real.rpow_le_rpow_of_nonpos (mul_pos hr hden)
      (radial_antipodal_bound r hr z hz) (neg_nonpos.mpr hx)
    rw [Real.mul_rpow hr.le hden.le,Real.rpow_neg hr.le] at hc
    rw [←ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), antipodal_kernel_eq]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_left hc (Real.rpow_nonneg hr.le _)).trans_eq
      (by rw [←mul_assoc,mul_inv_cancel₀ (Real.rpow_pos_of_pos hr x).ne',one_mul])
  have hc : Continuous S := by dsimp [S]; fun_prop
  have hlim : Tendsto (fun r : ℝ => ENNReal.ofReal (r^x*S r)) (𝓝[<] 1)
      (𝓝 (ENNReal.ofReal (∑ j∈range J, pochhammerCoefficient (x/2) j^2))) := by
    have h := ENNReal.continuous_ofReal.continuousAt.comp
      ((Real.continuousAt_rpow_const 1 x (Or.inl one_ne_zero)).mul hc.continuousAt)
    simpa [S,Function.comp_def] using h.tendsto.mono_left nhdsWithin_le_nhds
  apply le_of_tendsto hlim
  filter_upwards [Ioo_mem_nhdsLT (a:=0) (b:=1) zero_lt_one] with r hr
  exact hrad r hr.1 hr.2

end EHP
