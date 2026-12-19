module

public import EHP.MeanHorizontalRootDrop
public import EHP.FiniteDerivativeSliceCounts

@[expose] public section
noncomputable section
open Complex MeasureTheory Set Filter
open scoped ENNReal NNReal

namespace EHP

private theorem ofReal_integral_full_turn (f : ℝ → ℝ)
    (hf : IntervalIntegrable f volume 0 (2*Real.pi)) (hpos : ∀ᵐ θ : ℝ, 0≤f θ) :
    ENNReal.ofReal (∫ θ in (0:ℝ)..2*Real.pi, f θ)=
      ∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (f θ) := by
  rw [intervalIntegral.integral_of_le (by positivity),←Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact ofReal_integral_eq_lintegral_ofReal hf.1 (ae_restrict_of_ae hpos)

theorem rotatingRootDrop_lt_pi (ξ : ℂ) (s h θ : ℝ) (he : normalProjection θ ξ≠h) :
    rotatingRootDrop ξ s h θ<Real.pi := by
  apply (abs_lt.mp (horizontal_drop_abs_lt_pi (((-s:ℝ):ℂ)+(h:ℂ)*I)
    ((s:ℂ)+(h:ℂ)*I) (Complex.exp (-(θ:ℂ)*I)*ξ) (by simp)
    (by simpa [normalProjection] using he))).2

/-- Angular integral of the loss for one root. The first term is the loss
of the zero root, bounded at height h by 4h/s. -/
theorem lintegral_angular_root_phase_loss (ξ : ℂ) (s h : ℝ) (hs : 0<s) (hh : 0<h) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ENNReal.ofReal (1-rotatingRootDrop ξ s h θ/Real.pi)) ≤
      ENNReal.ofReal (4*h/s)+2*∫⁻ θ in Icc (0:ℝ) (2*Real.pi),
        if h<normalProjection θ ξ then (1:ℝ≥0∞) else 0 := by
  let f := fun θ : ℝ => 1-rotatingRootDrop ξ s h θ/Real.pi
  let b := fun θ : ℝ => if h<normalProjection θ ξ then (1:ℝ) else 0
  have hi := intervalIntegrable_rotatingRootDrop ξ s h 0 (2*Real.pi)
  have hi' : IntervalIntegrable f volume 0 (2*Real.pi) :=
    intervalIntegrable_const.sub (by simpa only [div_eq_mul_inv] using hi.mul_const Real.pi⁻¹)
  have hfpos : ∀ᵐ θ : ℝ, 0≤f θ := by
    filter_upwards [ae_rotating_root_height ξ h hh] with θ hθ
    exact sub_nonneg.mpr ((div_le_one Real.pi_pos).mpr (rotatingRootDrop_lt_pi ξ s h θ hθ).le)
  have hbpos (θ : ℝ) : 0≤b θ := by dsimp only [b]; split_ifs <;> norm_num
  have hdiff := rotatingRootDrop_integral_lower ξ s h hs hh
  have hangle := Real.arctan_inv_of_pos (div_pos hh hs)
  rw [inv_div] at hangle
  have hn : (∫ θ in (0:ℝ)..2*Real.pi, f θ) ≤ 4*h/s+2*∫ θ in (0:ℝ)..2*Real.pi,b θ := by
    dsimp only [f]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        (by simpa only [div_eq_mul_inv] using hi.mul_const Real.pi⁻¹),
      intervalIntegral.integral_div,intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_one]
    have hdiv := div_le_div_of_nonneg_right hdiff Real.pi_pos.le
    change (2*Real.pi*(2*Real.arctan (s/h))-2*Real.pi*
      (∫ θ in (0:ℝ)..2*Real.pi, b θ))/Real.pi ≤ _ at hdiv
    rw [show (2*Real.pi*(2*Real.arctan (s/h))-2*Real.pi*
      (∫ θ in (0:ℝ)..2*Real.pi, b θ))/Real.pi =
      4*Real.arctan (s/h)-2*(∫ θ in (0:ℝ)..2*Real.pi, b θ) by
        field_simp; ring] at hdiv
    have h₁ := Real.arctan_le_self (div_nonneg hh.le hs.le)
    rw [mul_div_assoc]
    linarith only [hdiv,hangle,h₁]
  have hbo := ofReal_integral_full_turn b (intervalIntegrable_above_root _ _ _ _)
    (Eventually.of_forall hbpos)
  have hstep (θ : ℝ) : ENNReal.ofReal (b θ)=
      (if h<normalProjection θ ξ then (1:ℝ≥0∞) else 0) := by dsimp only [b]; split_ifs <;> simp
  simp_rw [hstep] at hbo
  have hout := ENNReal.ofReal_le_ofReal hn
  rw [ofReal_integral_full_turn f hi' hfpos,
    ENNReal.ofReal_add (by positivity) (mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg_of_forall (by positivity) hbpos)),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),hbo] at hout
  simpa only [f,ENNReal.ofReal_ofNat] using hout

/-- Tonelli's theorem combines the angular estimate with the integral of
the positive normal projection of the root. -/
theorem lintegral_root_phase_loss (ξ : ℂ) (s H : ℝ) (hs : 0<s) (hH : 0<H) :
    (∫⁻ θ in Icc (0:ℝ) (2*Real.pi), ∫⁻ h in Ioo (0:ℝ) H,
      ENNReal.ofReal (1-rotatingRootDrop ξ s h θ/Real.pi)) ≤
        ENNReal.ofReal (2*H^2/s)+4*(‖ξ‖₊:ℝ≥0∞) := by
  let A := Icc (0:ℝ) (2*Real.pi)
  let B := Ioo (0:ℝ) H
  let loss := fun θ h : ℝ => ENNReal.ofReal (1-rotatingRootDrop ξ s h θ/Real.pi)
  let above := fun θ h : ℝ => if h<normalProjection θ ξ then (1:ℝ≥0∞) else 0
  have hm : Measurable (Function.uncurry loss) := ENNReal.measurable_ofReal.comp
    (measurable_const.sub ((measurable_rotatingRootDrop ξ s).div_const Real.pi))
  have hma : Measurable (Function.uncurry above) := by
    apply Measurable.ite
    · unfold normalProjection; exact measurableSet_lt (by fun_prop) (by fun_prop)
    · exact measurable_const
    · exact measurable_const
  have hswap : (∫⁻ θ in A, ∫⁻ h in B, loss θ h)=∫⁻ h in B, ∫⁻ θ in A, loss θ h :=
    lintegral_lintegral_swap hm.aemeasurable
  have hswap' : (∫⁻ h in B, ∫⁻ θ in A, above θ h)=∫⁻ θ in A, ∫⁻ h in B, above θ h :=
    (lintegral_lintegral_swap hma.aemeasurable).symm
  have hr : (∫⁻ h in B, ENNReal.ofReal (4*h/s))=ENNReal.ofReal (2*H^2/s) := by
    dsimp only [B]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    have hi : IntervalIntegrable (fun h : ℝ => 4*h/s) volume 0 H :=
      (by fun_prop : Continuous (fun h : ℝ => 4*h/s)).intervalIntegrable _ _
    have hnn : ∀ᵐ h : ℝ ∂volume.restrict (Ioc 0 H), 0≤4*h/s :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun h hh => div_nonneg (mul_nonneg (by norm_num) hh.1.le) hs.le)
    rw [←ofReal_integral_eq_lintegral_ofReal hi.1 hnn,←intervalIntegral.integral_of_le hH.le,
      intervalIntegral.integral_div,intervalIntegral.integral_const_mul,integral_id]
    congr 1
    ring
  change (∫⁻ θ in A, ∫⁻ h in B, loss θ h)≤_
  rw [hswap]
  refine (lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono
    (fun h hh => lintegral_angular_root_phase_loss ξ s h hs hh.1))).trans ?_
  change (∫⁻ h in B, ENNReal.ofReal (4*h/s)+2*∫⁻ θ in A, above θ h)≤_
  rw [lintegral_add_left (by fun_prop),lintegral_const_mul' _ _ (by norm_num),hr,hswap']
  refine add_le_add le_rfl ?_
  calc
    2*∫⁻ θ in A, ∫⁻ h in B, above θ h ≤ 2*(2*(‖ξ‖₊:ℝ≥0∞)) :=
      mul_le_mul_right (lintegral_root_above_height_le ξ H) 2
    _ = _ := by ring

end EHP
