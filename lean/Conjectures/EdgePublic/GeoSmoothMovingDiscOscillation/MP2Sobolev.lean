import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.Defs

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

/-- 1D `L^∞` bound from `L²` and derivative `L²` on `[a, b]` with `b - a ≥ 1`. -/
lemma sq_le_two_l2_add_deriv_l2 {a b : ℝ} (hab : 1 ≤ b - a) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf'c : ContinuousOn f' (Set.Icc a b)) :
    ∀ x ∈ Set.Icc a b,
      f x ^ 2 ≤ 2 * (∫ t in a..b, f t ^ 2) + ∫ t in a..b, f' t ^ 2 := by
  have hle : a ≤ b := by linarith only [hab]
  have hne : (Set.Icc a b).Nonempty := ⟨a, Set.left_mem_Icc.mpr hle⟩
  obtain ⟨x0, hx0, hmin⟩ := isCompact_Icc.exists_isMinOn hne (hfc.pow 2)
  have hI_f2 : IntervalIntegrable (fun t => f t ^ 2) volume a b :=
    (hfc.pow 2).intervalIntegrable_of_Icc hle
  have hI_f'2 : IntervalIntegrable (fun t => f' t ^ 2) volume a b :=
    (hf'c.pow 2).intervalIntegrable_of_Icc hle
  have hfx0 : f x0 ^ 2 ≤ ∫ t in a..b, f t ^ 2 := by
    have h1 : (b - a) * f x0 ^ 2 ≤ ∫ t in a..b, f t ^ 2 := by
      calc (b - a) * f x0 ^ 2 = ∫ _t in a..b, f x0 ^ 2 := by simp
        _ ≤ ∫ t in a..b, f t ^ 2 :=
          intervalIntegral.integral_mono_on hle intervalIntegrable_const hI_f2 fun t ht => hmin ht
    nlinarith only [h1, hab, sq_nonneg (f x0)]
  intro x hx
  have hderiv2 : ∀ t ∈ Set.Icc a b, HasDerivAt (fun s => f s ^ 2) (2 * f t * f' t) t :=
    fun t ht => by
      have := (hf t ht).pow 2
      convert this using 1; ring
  have hI_prod : IntervalIntegrable (fun t => 2 * f t * f' t) volume x0 x := by
    have hsub : Set.uIcc x0 x ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx0 hx
    exact (((continuousOn_const.mul hfc).mul hf'c).mono hsub).intervalIntegrable
  have hftc : ∫ t in x0..x, 2 * f t * f' t = f x ^ 2 - f x0 ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv2 t (Set.uIcc_subset_Icc hx0 hx ht)) hI_prod
  have hbd : f x ^ 2 - f x0 ^ 2 ≤ ∫ t in a..b, (f t ^ 2 + f' t ^ 2) := by
    rw [← hftc]
    have h2 : |∫ t in x0..x, 2 * f t * f' t| ≤ ∫ t in a..b, (f t ^ 2 + f' t ^ 2) := by
      have hsub : Set.uIcc x0 x ⊆ Set.uIcc a b := by rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hx0 hx
      by_cases hox : x0 ≤ x
      · calc |∫ t in x0..x, 2 * f t * f' t|
            ≤ ∫ t in x0..x, |2 * f t * f' t| := intervalIntegral.abs_integral_le_integral_abs hox
          _ ≤ ∫ t in x0..x, (f t ^ 2 + f' t ^ 2) :=
              intervalIntegral.integral_mono_on hox hI_prod.abs ((hI_f2.add hI_f'2).mono_set hsub)
                fun t _ => by
                  rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (f t - f' t), sq_nonneg (f t + f' t)]
          _ ≤ ∫ t in a..b, (f t ^ 2 + f' t ^ 2) := by
              rw [intervalIntegral.integral_of_le hox, intervalIntegral.integral_of_le hle]
              exact setIntegral_mono_set ((hfc.pow 2 |>.add (hf'c.pow 2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                (Filter.Eventually.of_forall fun t => by positivity)
                (Filter.Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx0.1 ht.1, ht.2.trans hx.2⟩)
      · push Not at hox
        rw [intervalIntegral.integral_symm, abs_neg]
        have hsub' : Set.uIcc x x0 ⊆ Set.uIcc a b := by rw [Set.uIcc_of_le hle]; exact Set.uIcc_subset_Icc hx hx0
        calc |∫ t in x..x0, 2 * f t * f' t|
            ≤ ∫ t in x..x0, |2 * f t * f' t| := intervalIntegral.abs_integral_le_integral_abs hox.le
          _ ≤ ∫ t in x..x0, (f t ^ 2 + f' t ^ 2) :=
              intervalIntegral.integral_mono_on hox.le hI_prod.symm.abs ((hI_f2.add hI_f'2).mono_set hsub')
                fun t _ => by
                  rw [abs_le]; constructor <;> nlinarith only [sq_nonneg (f t - f' t), sq_nonneg (f t + f' t)]
          _ ≤ ∫ t in a..b, (f t ^ 2 + f' t ^ 2) := by
              rw [intervalIntegral.integral_of_le hox.le, intervalIntegral.integral_of_le hle]
              exact setIntegral_mono_set ((hfc.pow 2 |>.add (hf'c.pow 2)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
                (Filter.Eventually.of_forall fun t => by positivity)
                (Filter.Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, ht.2.trans hx0.2⟩)
    exact (le_abs_self _).trans h2
  rw [intervalIntegral.integral_add hI_f2 hI_f'2] at hbd
  linarith only [hfx0, hbd]

/-- Complex version of 1D `L^∞` bound on `[a, b]` with `b - a ≥ 1`. -/
lemma norm_sq_le_two_l2_add_deriv_l2 {a b : ℝ} (hab : 1 ≤ b - a) {f f' : ℝ → ℂ}
    (hf : ∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hf'c : ContinuousOn f' (Set.Icc a b)) :
    ∀ x ∈ Set.Icc a b,
      ‖f x‖ ^ 2 ≤ 2 * (∫ t in a..b, ‖f t‖ ^ 2) + ∫ t in a..b, ‖f' t‖ ^ 2 := by
  have hre := sq_le_two_l2_add_deriv_l2 hab
    (fun t ht => Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht))
    (Complex.continuous_re.comp_continuousOn hfc)
    (Complex.continuous_re.comp_continuousOn hf'c)
  have him := sq_le_two_l2_add_deriv_l2 hab
    (fun t ht => Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht))
    (Complex.continuous_im.comp_continuousOn hfc)
    (Complex.continuous_im.comp_continuousOn hf'c)
  intro x hx
  have hns : ∀ c : ℂ, ‖c‖ ^ 2 = c.re ^ 2 + c.im ^ 2 := fun c => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hle : a ≤ b := by linarith only [hab]
  rw [hns (f x)]
  have h1 := hre x hx; have h2 := him x hx
  simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
  have hi_re : IntervalIntegrable (fun t => (f t).re ^ 2) volume a b :=
    ((Complex.continuous_re.comp_continuousOn hfc).pow 2).intervalIntegrable_of_Icc hle
  have hi_im : IntervalIntegrable (fun t => (f t).im ^ 2) volume a b :=
    ((Complex.continuous_im.comp_continuousOn hfc).pow 2).intervalIntegrable_of_Icc hle
  have hi_re' : IntervalIntegrable (fun t => (f' t).re ^ 2) volume a b :=
    ((Complex.continuous_re.comp_continuousOn hf'c).pow 2).intervalIntegrable_of_Icc hle
  have hi_im' : IntervalIntegrable (fun t => (f' t).im ^ 2) volume a b :=
    ((Complex.continuous_im.comp_continuousOn hf'c).pow 2).intervalIntegrable_of_Icc hle
  have hs1 : (∫ t in a..b, (f t).re ^ 2) + ∫ t in a..b, (f t).im ^ 2 = ∫ t in a..b, ‖f t‖ ^ 2 := by
    rw [← intervalIntegral.integral_add hi_re hi_im]; congr 1; ext t; exact (hns (f t)).symm
  have hs2 : (∫ t in a..b, (f' t).re ^ 2) + ∫ t in a..b, (f' t).im ^ 2 = ∫ t in a..b, ‖f' t‖ ^ 2 := by
    rw [← intervalIntegral.integral_add hi_re' hi_im']; congr 1; ext t; exact (hns (f' t)).symm
  linarith only [h1, h2, hs1, hs2]

private lemma contOn_intervalIntegral_snd {a b c d : ℝ} (hcd : c ≤ d) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun s => ∫ t in c..d, g (s, t)) (Set.Icc a b) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  simp_rw [intervalIntegral.integral_of_le hcd]
  exact continuousOn_of_dominated (μ := volume.restrict (Set.Ioc c d)) (bound := fun _ => M)
    (fun s hs => (hg.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht => ⟨hs, Set.Ioc_subset_Icc_self ht⟩).aestronglyMeasurable measurableSet_Ioc)
    (fun s hs => (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hM (s, t) ⟨hs, Set.Ioc_subset_Icc_self ht⟩)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((ae_restrict_mem measurableSet_Ioc).mono fun t ht =>
      hg.comp (continuous_id.prodMk continuous_const).continuousOn
        fun s hs => ⟨hs, Set.Ioc_subset_Icc_self ht⟩)

private lemma contOn_intervalIntegral_fst {a b c d : ℝ} (hab : a ≤ b) {g : ℝ × ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d)) :
    ContinuousOn (fun t => ∫ s in a..b, g (s, t)) (Set.Icc c d) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  simp_rw [intervalIntegral.integral_of_le hab]
  exact continuousOn_of_dominated (μ := volume.restrict (Set.Ioc a b)) (bound := fun _ => M)
    (fun t ht => (hg.comp (continuous_id.prodMk continuous_const).continuousOn
      fun s hs => ⟨Set.Ioc_subset_Icc_self hs, ht⟩).aestronglyMeasurable measurableSet_Ioc)
    (fun t ht => (ae_restrict_mem measurableSet_Ioc).mono fun s hs => hM (s, t) ⟨Set.Ioc_subset_Icc_self hs, ht⟩)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs =>
      hg.comp (continuous_const.prodMk continuous_id).continuousOn
        fun t ht => ⟨Set.Ioc_subset_Icc_self hs, ht⟩)

/-- 2D anisotropic Sobolev `H^{1,1} ↪ L^∞` on `[a, b] × [c, d]` with `b - a ≥ 1`, `d - c ≥ 1`. -/
lemma rect_sobolev_linf {a b c d : ℝ} (hab : 1 ≤ b - a) (hcd : 1 ≤ d - c)
    {f fx fy fxy : ℝ × ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d))
    (hfxc : ContinuousOn fx (Set.Icc a b ×ˢ Set.Icc c d))
    (hfyc : ContinuousOn fy (Set.Icc a b ×ˢ Set.Icc c d))
    (hfxyc : ContinuousOn fxy (Set.Icc a b ×ˢ Set.Icc c d))
    (hdx : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x)
    (hdy : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => f (x, t)) (fy (x, y)) y)
    (hdxy : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => fx (x, t)) (fxy (x, y)) y) :
    ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d,
      f (x, y) ^ 2 ≤
        4 * (∫ s in a..b, ∫ t in c..d, f (s, t) ^ 2) +
        2 * (∫ s in a..b, ∫ t in c..d, fy (s, t) ^ 2) +
        2 * (∫ s in a..b, ∫ t in c..d, fx (s, t) ^ 2) +
        (∫ s in a..b, ∫ t in c..d, fxy (s, t) ^ 2) := by
  intro x hx y hy
  have hle_ab : a ≤ b := by linarith only [hab]
  have hle_cd : c ≤ d := by linarith only [hcd]
  have hstep1 := sq_le_two_l2_add_deriv_l2 hab
    (fun s hs => hdx s hs y hy)
    (hfc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hy⟩)
    (hfxc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hy⟩) x hx
  have hstep2_f : ∀ s ∈ Set.Icc a b,
      f (s, y) ^ 2 ≤ 2 * (∫ t in c..d, f (s, t) ^ 2) + ∫ t in c..d, fy (s, t) ^ 2 := fun s hs =>
    sq_le_two_l2_add_deriv_l2 hcd
      (fun t ht => hdy s hs t ht)
      (hfc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩)
      (hfyc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩) y hy
  have hstep2_fx : ∀ s ∈ Set.Icc a b,
      fx (s, y) ^ 2 ≤ 2 * (∫ t in c..d, fx (s, t) ^ 2) + ∫ t in c..d, fxy (s, t) ^ 2 := fun s hs =>
    sq_le_two_l2_add_deriv_l2 hcd
      (fun t ht => hdxy s hs t ht)
      (hfxc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩)
      (hfxyc.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩) y hy
  have hi_f := ((hfc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hy⟩).pow 2).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hi_fx := ((hfxc.comp (continuous_id.prodMk continuous_const).continuousOn fun s hs => ⟨hs, hy⟩).pow 2).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hi_f_i := (contOn_intervalIntegral_snd hle_cd (hfc.pow 2)).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hi_fy_i := (contOn_intervalIntegral_snd hle_cd (hfyc.pow 2)).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hi_fx_i := (contOn_intervalIntegral_snd hle_cd (hfxc.pow 2)).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hi_fxy_i := (contOn_intervalIntegral_snd hle_cd (hfxyc.pow 2)).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hm1 : ∫ s in a..b, f (s, y) ^ 2 ≤
      2 * (∫ s in a..b, ∫ t in c..d, f (s, t) ^ 2) + ∫ s in a..b, ∫ t in c..d, fy (s, t) ^ 2 := by
    have hadd := intervalIntegral.integral_add (μ := volume) (a := a) (b := b) (hi_f_i.const_mul 2) hi_fy_i
    have hmul := intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b) (2 : ℝ) (fun s => ∫ t in c..d, f (s, t) ^ 2)
    have hle1 := intervalIntegral.integral_mono_on (μ := volume) hle_ab hi_f ((hi_f_i.const_mul 2).add hi_fy_i) hstep2_f
    simp only [Pi.pow_apply, Function.comp_apply, id_eq] at hadd hle1
    linarith only [hle1, hadd, hmul]
  have hm2 : ∫ s in a..b, fx (s, y) ^ 2 ≤
      2 * (∫ s in a..b, ∫ t in c..d, fx (s, t) ^ 2) + ∫ s in a..b, ∫ t in c..d, fxy (s, t) ^ 2 := by
    have hadd := intervalIntegral.integral_add (μ := volume) (a := a) (b := b) (hi_fx_i.const_mul 2) hi_fxy_i
    have hmul := intervalIntegral.integral_const_mul (μ := volume) (a := a) (b := b) (2 : ℝ) (fun s => ∫ t in c..d, fx (s, t) ^ 2)
    have hle1 := intervalIntegral.integral_mono_on (μ := volume) hle_ab hi_fx ((hi_fx_i.const_mul 2).add hi_fxy_i) hstep2_fx
    simp only [Pi.pow_apply, Function.comp_apply, id_eq] at hadd hle1
    linarith only [hle1, hadd, hmul]
  linarith only [hstep1, hm1, hm2]

private lemma rect_lady_pt {a b c d : ℝ} (hab : 1 ≤ b - a) (hcd : 1 ≤ d - c)
    {f fx fy : ℝ × ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d))
    (hfxc : ContinuousOn fx (Set.Icc a b ×ˢ Set.Icc c d))
    (hfyc : ContinuousOn fy (Set.Icc a b ×ˢ Set.Icc c d))
    (hdx : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x)
    (hdy : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => f (x, t)) (fy (x, y)) y)
    {s t : ℝ} (hs : s ∈ Set.Icc a b) (ht : t ∈ Set.Icc c d) :
    f (s, t) ^ 4 ≤
      (2 * (∫ u in a..b, f (u, t) ^ 2) + ∫ u in a..b, fx (u, t) ^ 2) *
      (2 * (∫ v in c..d, f (s, v) ^ 2) + ∫ v in c..d, fy (s, v) ^ 2) := by
  have hle_ab : a ≤ b := by linarith only [hab]
  have h1 := sq_le_two_l2_add_deriv_l2 hab (fun u hu => hdx u hu t ht)
    (hfc.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, ht⟩)
    (hfxc.comp (continuous_id.prodMk continuous_const).continuousOn fun u hu => ⟨hu, ht⟩) s hs
  have h2 := sq_le_two_l2_add_deriv_l2 hcd (fun v hv => hdy s hs v hv)
    (hfc.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv => ⟨hs, hv⟩)
    (hfyc.comp (continuous_const.prodMk continuous_id).continuousOn fun v hv => ⟨hs, hv⟩) t ht
  rw [show f (s, t) ^ 4 = f (s, t) ^ 2 * f (s, t) ^ 2 by ring]
  exact mul_le_mul h1 h2 (sq_nonneg _)
    (add_nonneg (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hle_ab fun _ _ => sq_nonneg _))
      (intervalIntegral.integral_nonneg hle_ab fun _ _ => sq_nonneg _))

private lemma rect_fub {a b c d : ℝ} (hle_ab : a ≤ b) (hle_cd : c ≤ d)
    {g : ℝ × ℝ → ℝ} (hg : ContinuousOn g (Set.Icc a b ×ˢ Set.Icc c d)) :
    ∫ t in c..d, ∫ s in a..b, g (s, t) = ∫ s in a..b, ∫ t in c..d, g (s, t) := by
  have hI : Integrable g ((volume.restrict (Set.Ioc a b)).prod (volume.restrict (Set.Ioc c d))) := by
    rw [Measure.prod_restrict]
    exact (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  simpa only [intervalIntegral.integral_of_le hle_ab, intervalIntegral.integral_of_le hle_cd] using
    (MeasureTheory.integral_integral_swap (f := fun s t => g (s, t)) hI).symm

private lemma rect_lady_int {a b c d : ℝ} (hle_ab : a ≤ b) (hle_cd : c ≤ d)
    {F : ℝ × ℝ → ℝ} {A : ℝ → ℝ} {B : ℝ → ℝ}
    (hF : ContinuousOn F (Set.Icc a b ×ˢ Set.Icc c d))
    (hAc : ContinuousOn A (Set.Icc c d)) (hBc : ContinuousOn B (Set.Icc a b))
    (hpt : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, F (s, t) ≤ A t * B s) :
    ∫ s in a..b, ∫ t in c..d, F (s, t) ≤ (∫ s in a..b, B s) * (∫ t in c..d, A t) := by
  have h1 : ∀ s ∈ Set.Icc a b, ∫ t in c..d, F (s, t) ≤ B s * ∫ t in c..d, A t := fun s hs => by
    have hif : IntervalIntegrable (fun t => F (s, t)) volume c d :=
      (hF.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht => ⟨hs, ht⟩).intervalIntegrable_of_Icc (μ := volume) hle_cd
    have hiA : IntervalIntegrable (fun t => A t * B s) volume c d :=
      (hAc.intervalIntegrable_of_Icc (μ := volume) hle_cd).mul_const (B s)
    have hle1 := intervalIntegral.integral_mono_on (μ := volume) hle_cd hif hiA fun t ht => hpt s hs t ht
    have hmul := intervalIntegral.integral_mul_const (μ := volume) (a := c) (b := d) (B s) A
    linarith only [hle1, hmul]
  have hiFs : IntervalIntegrable (fun s => ∫ t in c..d, F (s, t)) volume a b :=
    (contOn_intervalIntegral_snd hle_cd hF).intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hiB : IntervalIntegrable B volume a b := hBc.intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hle1 := intervalIntegral.integral_mono_on (μ := volume) hle_ab hiFs (hiB.mul_const (∫ t in c..d, A t)) h1
  have hmul := intervalIntegral.integral_mul_const (μ := volume) (a := a) (b := b) (∫ t in c..d, A t) B
  linarith only [hle1, hmul]

/-- 2D Ladyzhenskaya inequality on `[a, b] × [c, d]` with `b - a ≥ 1`, `d - c ≥ 1`. -/
lemma rect_ladyzhenskaya {a b c d : ℝ} (hab : 1 ≤ b - a) (hcd : 1 ≤ d - c)
    {f fx fy : ℝ × ℝ → ℝ}
    (hfc : ContinuousOn f (Set.Icc a b ×ˢ Set.Icc c d))
    (hfxc : ContinuousOn fx (Set.Icc a b ×ˢ Set.Icc c d))
    (hfyc : ContinuousOn fy (Set.Icc a b ×ˢ Set.Icc c d))
    (hdx : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun s => f (s, y)) (fx (x, y)) x)
    (hdy : ∀ x ∈ Set.Icc a b, ∀ y ∈ Set.Icc c d, HasDerivAt (fun t => f (x, t)) (fy (x, y)) y) :
    ∫ s in a..b, ∫ t in c..d, f (s, t) ^ 4 ≤
      (2 * (∫ s in a..b, ∫ t in c..d, f (s, t) ^ 2) + ∫ s in a..b, ∫ t in c..d, fx (s, t) ^ 2) *
      (2 * (∫ s in a..b, ∫ t in c..d, f (s, t) ^ 2) + ∫ s in a..b, ∫ t in c..d, fy (s, t) ^ 2) := by
  have hle_ab : a ≤ b := by linarith only [hab]
  have hle_cd : c ≤ d := by linarith only [hcd]
  have hfc2 : ContinuousOn (fun p => f p ^ 2) (Set.Icc a b ×ˢ Set.Icc c d) := (continuous_pow 2).comp_continuousOn hfc
  have hfxc2 : ContinuousOn (fun p => fx p ^ 2) (Set.Icc a b ×ˢ Set.Icc c d) := (continuous_pow 2).comp_continuousOn hfxc
  have hfyc2 : ContinuousOn (fun p => fy p ^ 2) (Set.Icc a b ×ˢ Set.Icc c d) := (continuous_pow 2).comp_continuousOn hfyc
  have hfc4 : ContinuousOn (fun p => f p ^ 4) (Set.Icc a b ×ˢ Set.Icc c d) := (continuous_pow 4).comp_continuousOn hfc
  have hAc2 : ContinuousOn (fun t => ∫ u in a..b, f (u, t) ^ 2) (Set.Icc c d) :=
    contOn_intervalIntegral_fst (g := fun p => f p ^ 2) hle_ab hfc2
  have hAx2 : ContinuousOn (fun t => ∫ u in a..b, fx (u, t) ^ 2) (Set.Icc c d) :=
    contOn_intervalIntegral_fst (g := fun p => fx p ^ 2) hle_ab hfxc2
  have hBc2 : ContinuousOn (fun s => ∫ v in c..d, f (s, v) ^ 2) (Set.Icc a b) :=
    contOn_intervalIntegral_snd (g := fun p => f p ^ 2) hle_cd hfc2
  have hBy2 : ContinuousOn (fun s => ∫ v in c..d, fy (s, v) ^ 2) (Set.Icc a b) :=
    contOn_intervalIntegral_snd (g := fun p => fy p ^ 2) hle_cd hfyc2
  have hmain := rect_lady_int hle_ab hle_cd (F := fun p => f p ^ 4)
    (A := fun t => 2 * (∫ u in a..b, f (u, t) ^ 2) + ∫ u in a..b, fx (u, t) ^ 2)
    (B := fun s => 2 * (∫ v in c..d, f (s, v) ^ 2) + ∫ v in c..d, fy (s, v) ^ 2)
    hfc4 ((continuousOn_const.mul hAc2).add hAx2) ((continuousOn_const.mul hBc2).add hBy2)
    (fun _ hs _ ht => rect_lady_pt hab hcd hfc hfxc hfyc hdx hdy hs ht)
  have hAc2i := (hAc2.intervalIntegrable_of_Icc (μ := volume) hle_cd).const_mul 2
  have hAx2i := hAx2.intervalIntegrable_of_Icc (μ := volume) hle_cd
  have hBc2i := (hBc2.intervalIntegrable_of_Icc (μ := volume) hle_ab).const_mul 2
  have hBy2i := hBy2.intervalIntegrable_of_Icc (μ := volume) hle_ab
  have hswap : ∫ t in c..d, (2 * (∫ u in a..b, f (u, t) ^ 2) + ∫ u in a..b, fx (u, t) ^ 2) =
      2 * (∫ s in a..b, ∫ t in c..d, f (s, t) ^ 2) + ∫ s in a..b, ∫ t in c..d, fx (s, t) ^ 2 := by
    rw [intervalIntegral.integral_add hAc2i hAx2i, intervalIntegral.integral_const_mul,
        rect_fub hle_ab hle_cd hfc2, rect_fub hle_ab hle_cd hfxc2]
  have hB_eq : ∫ s in a..b, (2 * (∫ v in c..d, f (s, v) ^ 2) + ∫ v in c..d, fy (s, v) ^ 2) =
      2 * (∫ s in a..b, ∫ t in c..d, f (s, t) ^ 2) + ∫ s in a..b, ∫ t in c..d, fy (s, t) ^ 2 := by
    rw [intervalIntegral.integral_add hBc2i hBy2i, intervalIntegral.integral_const_mul]
  rw [mul_comm, hswap, hB_eq] at hmain
  exact hmain

end GeoMovingDisc