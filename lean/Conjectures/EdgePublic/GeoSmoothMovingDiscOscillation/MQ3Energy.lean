import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ3Test
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.HomogDefs

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- Complex `x` and `y` coordinate derivatives of a `C^∞` map `ℂ → ℂ`. -/
noncomputable def cdx (f : ℂ → ℂ) (w : ℂ) : ℂ := deriv (fun t : ℝ => f (w + (t : ℂ))) 0
noncomputable def cdy (f : ℂ → ℂ) (w : ℂ) : ℂ := deriv (fun t : ℝ => f (w + Complex.I * (t : ℂ))) 0

private lemma tendsto_add_ofReal (w : ℂ) : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := by
  have hc : ContinuousAt (fun s : ℝ => w + (s : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
  simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto

private lemma tendsto_add_I_ofReal (w : ℂ) : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := by
  have hc : ContinuousAt (fun s : ℝ => w + Complex.I * (s : ℂ)) 0 :=
    (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
  simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto

lemma contDiff_cdx {f : ℂ → ℂ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (cdx f) := by
  have heq : cdx f = fun w => fderiv ℝ f w 1 := funext fun w => deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero w)
  have hle : smTop + 1 ≤ smTop := by
    change WithTop.some (⊤ : ℕ∞) + 1 ≤ WithTop.some (⊤ : ℕ∞)
    exact le_of_eq (by simp)
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℂ)).contDiff.comp (hf.fderiv_right hle)

lemma contDiff_cdy {f : ℂ → ℂ} (hf : ContDiff ℝ smTop f) : ContDiff ℝ smTop (cdy f) := by
  have heq : cdy f = fun w => fderiv ℝ f w Complex.I := funext fun w => deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero w)
  have hle : smTop + 1 ≤ smTop := by
    change WithTop.some (⊤ : ℕ∞) + 1 ≤ WithTop.some (⊤ : ℕ∞)
    exact le_of_eq (by simp)
  rw [heq]; exact (ContinuousLinearMap.apply ℝ ℂ Complex.I).contDiff.comp (hf.fderiv_right hle)

private lemma cgrad_comp_bound {g : ℂ → ℂ} {f : ℂ → ℂ} (hg : ContDiff ℝ smTop g) (hf : ContDiff ℝ smTop f) (w : ℂ) :
    ‖cdx (fun z => g (f z)) w‖ ^ 2 + ‖cdy (fun z => g (f z)) w‖ ^ 2 ≤
      ‖fderiv ℝ g (f w)‖ ^ 2 * (‖cdx f w‖ ^ 2 + ‖cdy f w‖ ^ 2) := by
  have hx : cdx (fun z => g (f z)) w = fderiv ℝ g (f w) (cdx f w) := by
    have h1 : HasDerivAt (fun t : ℝ => f (w + (t : ℂ))) (cdx f w) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hf.differentiable smTop_ne_zero w).hasFDerivAt)
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w)).congr_deriv
        (deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
    have h2 : HasFDerivAt g (fderiv ℝ g (f w)) (f (w + ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, add_zero] using (hg.differentiable smTop_ne_zero (f w)).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
  have hy : cdy (fun z => g (f z)) w = fderiv ℝ g (f w) (cdy f w) := by
    have h1 : HasDerivAt (fun t : ℝ => f (w + Complex.I * (t : ℂ))) (cdy f w) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hf.differentiable smTop_ne_zero w).hasFDerivAt)
        (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w)).congr_deriv
        (deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
    have h2 : HasFDerivAt g (fderiv ℝ g (f w)) (f (w + Complex.I * ((0 : ℝ) : ℂ))) := by
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hg.differentiable smTop_ne_zero (f w)).hasFDerivAt
    exact (h2.comp_hasDerivAt (0 : ℝ) h1).deriv
  rw [hx, hy]
  have b1 : ‖fderiv ℝ g (f w) (cdx f w)‖ ^ 2 ≤ ‖fderiv ℝ g (f w)‖ ^ 2 * ‖cdx f w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  have b2 : ‖fderiv ℝ g (f w) (cdy f w)‖ ^ 2 ≤ ‖fderiv ℝ g (f w)‖ ^ 2 * ‖cdy f w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2
  linarith only [b1, b2]

private lemma cgrad_mix_bound {s : ℂ → ℝ} {f g : ℂ → ℂ}
    (hs : ContDiff ℝ smTop s) (hf : ContDiff ℝ smTop f) (hg : ContDiff ℝ smTop g)
    {w : ℂ} (hs_m : s w ∈ Set.Icc (0 : ℝ) 1) :
    ‖cdx (fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z) w‖ ^ 2 +
    ‖cdy (fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z) w‖ ^ 2 ≤
      4 * (‖cdx f w‖ ^ 2 + ‖cdy f w‖ ^ 2) +
      4 * (‖cdx g w‖ ^ 2 + ‖cdy g w‖ ^ 2) +
      4 * (dx s w ^ 2 + dy s w ^ 2) * ‖f w - g w‖ ^ 2 := by
  have hx_eq : cdx (fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z) w =
      (s w : ℂ) * cdx f w + ((1 - s w : ℝ) : ℂ) * cdx g w + (dx s w : ℂ) * (f w - g w) := by
    have hds : HasDerivAt (fun t : ℝ => s (w + (t : ℂ))) (dx s w) 0 :=
      (hasDerivAt_x_comp (hs.differentiable smTop_ne_zero w)).congr_deriv
        (dx_eq_fderiv (hs.differentiable smTop_ne_zero w)).symm
    have hdf : HasDerivAt (fun t : ℝ => f (w + (t : ℂ))) (cdx f w) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hf.differentiable smTop_ne_zero w).hasFDerivAt)
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w)).congr_deriv
        (deriv_x_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
    have hdg : HasDerivAt (fun t : ℝ => g (w + (t : ℂ))) (cdx g w) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hg.differentiable smTop_ne_zero w).hasFDerivAt)
        (by simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add w)).congr_deriv
        (deriv_x_eq_fderiv (hg.differentiable smTop_ne_zero w)).symm
    have hd := (((hds.ofReal_comp).mul hdf).add (((hds.const_sub 1).ofReal_comp).mul hdg)).deriv
    change cdx (fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z) w = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, add_zero]; push_cast; ring
  have hy_eq : cdy (fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z) w =
      (s w : ℂ) * cdy f w + ((1 - s w : ℝ) : ℂ) * cdy g w + (dy s w : ℂ) * (f w - g w) := by
    have hds : HasDerivAt (fun t : ℝ => s (w + Complex.I * (t : ℂ))) (dy s w) 0 :=
      (hasDerivAt_y_comp (hs.differentiable smTop_ne_zero w)).congr_deriv
        (dy_eq_fderiv (hs.differentiable smTop_ne_zero w)).symm
    have hdf : HasDerivAt (fun t : ℝ => f (w + Complex.I * (t : ℂ))) (cdy f w) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hf.differentiable smTop_ne_zero w).hasFDerivAt)
        (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w)).congr_deriv
        (deriv_y_eq_fderiv (hf.differentiable smTop_ne_zero w)).symm
    have hdg : HasDerivAt (fun t : ℝ => g (w + Complex.I * (t : ℂ))) (cdy g w) 0 :=
      (HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by simpa using (hg.differentiable smTop_ne_zero w).hasFDerivAt)
        (by simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add w)).congr_deriv
        (deriv_y_eq_fderiv (hg.differentiable smTop_ne_zero w)).symm
    have hd := (((hds.ofReal_comp).mul hdf).add (((hds.const_sub 1).ofReal_comp).mul hdg)).deriv
    change cdy (fun z => (s z : ℂ) * f z + ((1 - s z : ℝ) : ℂ) * g z) w = _ at hd
    rw [hd]; simp only [Complex.ofReal_zero, mul_zero, add_zero]; push_cast; ring
  have htri : ∀ (a b c : ℂ) (t d : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      ‖(t : ℂ) * a + ((1 - t : ℝ) : ℂ) * b + (d : ℂ) * c‖ ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * d ^ 2 * ‖c‖ ^ 2 :=
    fun a b c t d ht => by
      have h1 : ‖(t : ℂ) * a + ((1 - t : ℝ) : ℂ) * b + (d : ℂ) * c‖ ≤ ‖a‖ + ‖b‖ + |d| * ‖c‖ := by
        calc _ ≤ ‖(t : ℂ) * a + ((1 - t : ℝ) : ℂ) * b‖ + ‖(d : ℂ) * c‖ := norm_add_le _ _
          _ ≤ ‖(t : ℂ) * a‖ + ‖((1 - t : ℝ) : ℂ) * b‖ + ‖(d : ℂ) * c‖ := add_le_add (norm_add_le _ _) le_rfl
          _ = t * ‖a‖ + (1 - t) * ‖b‖ + |d| * ‖c‖ := by
              rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1,
                  Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht.2), Complex.norm_real, Real.norm_eq_abs]
          _ ≤ ‖a‖ + ‖b‖ + |d| * ‖c‖ := by nlinarith only [ht.1, ht.2, norm_nonneg a, norm_nonneg b]
      have hsq : (‖a‖ + ‖b‖ + |d| * ‖c‖) ^ 2 ≤ 4 * ‖a‖ ^ 2 + 4 * ‖b‖ ^ 2 + 4 * d ^ 2 * ‖c‖ ^ 2 := by
        have : |d| ^ 2 = d ^ 2 := sq_abs d
        nlinarith only [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - |d| * ‖c‖), sq_nonneg (‖b‖ - |d| * ‖c‖), this]
      exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans hsq
  rw [hx_eq, hy_eq]
  have b1 := htri (cdx f w) (cdx g w) (f w - g w) (s w) (dx s w) hs_m
  have b2 := htri (cdy f w) (cdy g w) (f w - g w) (s w) (dy s w) hs_m
  linarith only [b1, b2]

private lemma mq3_smNorm'_grad_le {w : ℂ} (hw : 3 / 8 < ‖w‖) :
    dx smNorm' w ^ 2 + dy smNorm' w ^ 2 ≤ 1 := by
  have hopen : ∀ᶠ z in 𝓝 w, 3 / 8 < ‖z‖ := (isOpen_lt continuous_const continuous_norm).mem_nhds hw
  have hwn : 0 < ‖w‖ := by linarith only [hw]
  have hev : smNorm' =ᶠ[𝓝 w] fun z => Real.sqrt (z.re ^ 2 + z.im ^ 2) :=
    hopen.mono fun z hz => by
      rw [smNorm'_eq_norm hz.le, ← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hns : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq_pos : 0 < w.re ^ 2 + w.im ^ 2 := by rw [hns]; positivity
  have hx : dx smNorm' w = w.re / ‖w‖ := by
    have h1 : HasDerivAt (fun t : ℝ => (w.re + t) ^ 2 + w.im ^ 2) (2 * w.re) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add w.re).pow 2).add_const (w.im ^ 2)).congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2)) (w.re / ‖w‖) 0 :=
      (h1.sqrt (by simpa using hsq_pos.ne')).congr_deriv (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
    have htx : Tendsto (fun t : ℝ => w + (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := (continuous_const.add Complex.continuous_ofReal).continuousAt
      simpa only [Complex.ofReal_zero, add_zero] using hc.tendsto
    have h3 : (fun t : ℝ => smNorm' (w + (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun t => Real.sqrt ((w.re + t) ^ 2 + w.im ^ 2) :=
      (hev.comp_tendsto htx).mono fun t ht => by simpa using ht
    exact h3.deriv_eq.trans h2.deriv
  have hy : dy smNorm' w = w.im / ‖w‖ := by
    have h1 : HasDerivAt (fun t : ℝ => w.re ^ 2 + (w.im + t) ^ 2) (2 * w.im) 0 :=
      ((((hasDerivAt_id (0 : ℝ)).const_add w.im).pow 2).const_add (w.re ^ 2)).congr_deriv (by dsimp; ring)
    have h2 : HasDerivAt (fun t : ℝ => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2)) (w.im / ‖w‖) 0 :=
      (h1.sqrt (by simpa using hsq_pos.ne')).congr_deriv (by simp [hns, Real.sqrt_sq hwn.le]; field_simp [hwn.ne'])
    have hty : Tendsto (fun t : ℝ => w + Complex.I * (t : ℂ)) (𝓝 0) (𝓝 w) := by
      have hc : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      simpa only [Complex.ofReal_zero, mul_zero, add_zero] using hc.tendsto
    have h3 : (fun t : ℝ => smNorm' (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 (0 : ℝ)] fun t => Real.sqrt (w.re ^ 2 + (w.im + t) ^ 2) :=
      (hev.comp_tendsto hty).mono fun t ht => by simpa using ht
    exact h3.deriv_eq.trans h2.deriv
  rw [hx, hy, div_pow, div_pow, ← add_div, hns, div_self (pow_ne_zero 2 hwn.ne')]

private lemma ramp_comp_grad_le {C_r c b : ℝ} (hCr : ∀ u, |deriv ramp u| ≤ C_r) (_hc : 0 ≤ c)
    {w : ℂ} (hw : 3 / 8 < ‖w‖) :
    dx (fun z => ramp (c * (smNorm' z - b))) w ^ 2 + dy (fun z => ramp (c * (smNorm' z - b))) w ^ 2 ≤
      C_r ^ 2 * c ^ 2 := by
  have h1 : deriv (fun t : ℝ => ramp (c * (smNorm' (w + (t : ℂ)) - b))) 0 =
      deriv ramp (c * (smNorm' w - b)) * (c * dx smNorm' w) := by
    have hdx := (hasDerivAt_x_comp (contDiff_smNorm'.differentiable smTop_ne_zero w)).congr_deriv
      (dx_eq_fderiv (contDiff_smNorm'.differentiable smTop_ne_zero w)).symm
    have hlin := (hdx.sub_const b).const_mul c
    have hval : c * (smNorm' (w + ((0 : ℝ) : ℂ)) - b) = c * (smNorm' w - b) := by simp
    have hd : HasDerivAt ramp (deriv ramp (c * (smNorm' w - b))) (c * (smNorm' (w + ((0 : ℝ) : ℂ)) - b)) := by
      rw [hval]; exact (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt
    exact (hd.comp (0 : ℝ) hlin).deriv
  have h2 : deriv (fun t : ℝ => ramp (c * (smNorm' (w + Complex.I * (t : ℂ)) - b))) 0 =
      deriv ramp (c * (smNorm' w - b)) * (c * dy smNorm' w) := by
    have hdy := (hasDerivAt_y_comp (contDiff_smNorm'.differentiable smTop_ne_zero w)).congr_deriv
      (dy_eq_fderiv (contDiff_smNorm'.differentiable smTop_ne_zero w)).symm
    have hlin := (hdy.sub_const b).const_mul c
    have hval : c * (smNorm' (w + Complex.I * ((0 : ℝ) : ℂ)) - b) = c * (smNorm' w - b) := by simp
    have hd : HasDerivAt ramp (deriv ramp (c * (smNorm' w - b))) (c * (smNorm' (w + Complex.I * ((0 : ℝ) : ℂ)) - b)) := by
      rw [hval]; exact (contDiff_ramp.differentiable smTop_ne_zero _).hasDerivAt
    exact (hd.comp (0 : ℝ) hlin).deriv
  change deriv (fun t : ℝ => ramp (c * (smNorm' (w + (t : ℂ)) - b))) 0 ^ 2 +
    deriv (fun t : ℝ => ramp (c * (smNorm' (w + Complex.I * (t : ℂ)) - b))) 0 ^ 2 ≤ _
  rw [h1, h2]
  have hd : deriv ramp (c * (smNorm' w - b)) ^ 2 ≤ C_r ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCr _) 2
  have hg := mq3_smNorm'_grad_le hw
  calc (deriv ramp (c * (smNorm' w - b)) * (c * dx smNorm' w)) ^ 2 +
       (deriv ramp (c * (smNorm' w - b)) * (c * dy smNorm' w)) ^ 2
      = deriv ramp (c * (smNorm' w - b)) ^ 2 * c ^ 2 * (dx smNorm' w ^ 2 + dy smNorm' w ^ 2) := by ring
    _ ≤ C_r ^ 2 * c ^ 2 * 1 := mul_le_mul (mul_le_mul_of_nonneg_right hd (sq_nonneg c)) hg (by positivity) (by positivity)
    _ = _ := mul_one _

private lemma mq3_p_grad_polar {Pg : ℂ → ℂ} (hPg : ContDiff ℝ smTop Pg)
    {t ρ θ : ℝ} (ht : 0 < t) (hρ : 3 / 8 < ρ) :
    let w := Complex.polarCoord.symm (ρ, θ)
    ‖cdx (fun z => Pg (smProj t z)) w‖ ^ 2 + ‖cdy (fun z => Pg (smProj t z)) w‖ ^ 2 ≤
      (t / ρ) ^ 2 * (‖cdx Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 + ‖cdy Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2) := by
  intro w
  have hρ_pos : 0 < ρ := by linarith only [hρ]
  have hcd : ContDiff ℝ smTop (fun z => Pg (smProj t z)) := hPg.comp (contDiff_smProj t)
  rw [show ‖cdx (fun z => Pg (smProj t z)) w‖ ^ 2 + ‖cdy (fun z => Pg (smProj t z)) w‖ ^ 2 =
      ‖deriv (fun s : ℝ => Pg (smProj t (Complex.polarCoord.symm (s, θ)))) ρ‖ ^ 2 +
      ρ⁻¹ ^ 2 * ‖deriv (fun ψ : ℝ => Pg (smProj t (Complex.polarCoord.symm (ρ, ψ)))) θ‖ ^ 2 from
      grad_sq_polar hcd hρ_pos]
  have hsm_pol : ∀ {s ψ : ℝ}, 3 / 8 < s → smProj t (Complex.polarCoord.symm (s, ψ)) = Complex.polarCoord.symm (t, ψ) :=
    fun {s ψ} hs => by
      have hs_pos : 0 < s := by linarith only [hs]
      have hns : ‖Complex.polarCoord.symm (s, ψ)‖ = s := by simp [Complex.polarCoord_symm_apply, abs_of_pos hs_pos]
      dsimp only [smProj]
      rw [smNorm'_eq_norm (by linarith only [hs, hns]), hns, Complex.real_smul, Complex.polarCoord_symm_apply,
          Complex.polarCoord_symm_apply, ← mul_assoc, Complex.ofReal_div,
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hs_pos.ne')]
  have hev_s : (fun s : ℝ => Pg (smProj t (Complex.polarCoord.symm (s, θ)))) =ᶠ[𝓝 ρ]
      fun _ => Pg (Complex.polarCoord.symm (t, θ)) :=
    Filter.eventually_of_mem (Ioi_mem_nhds hρ) fun s hs => congrArg Pg (hsm_pol hs)
  have hψ_eq : (fun ψ : ℝ => Pg (smProj t (Complex.polarCoord.symm (ρ, ψ)))) =
      fun ψ => Pg (Complex.polarCoord.symm (t, ψ)) := funext fun ψ => congrArg Pg (hsm_pol hρ)
  rw [hev_s.deriv_eq, deriv_const, norm_zero, zero_pow (by norm_num), zero_add, hψ_eq]
  have hgp := grad_sq_polar hPg ht (θ := θ)
  dsimp only [cdx, cdy]; rw [hgp]
  have hfac : ρ⁻¹ ^ 2 = (t / ρ) ^ 2 * t⁻¹ ^ 2 := by field_simp [ht.ne', hρ_pos.ne']
  rw [hfac, mul_assoc]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg ‖deriv (fun s : ℝ => Pg (Complex.polarCoord.symm (s, θ))) t‖]) (sq_nonneg _)

/-- Energy density of a complex map `P : ℂ → ℂ` at scale `Q`. -/
noncomputable def pgDens (Q : ℝ) (P : ℂ → ℂ) (w : ℂ) : ℝ :=
  ‖cdx P w‖ ^ 2 + ‖cdy P w‖ ^ 2 + Q ^ 2 * (1 - ‖P w‖ ^ 2) ^ 2

lemma cont_pgDens {Q : ℝ} {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) : Continuous (pgDens Q P) :=
  (((contDiff_cdx hP).continuous.norm.pow 2).add ((contDiff_cdy hP).continuous.norm.pow 2)).add
    (continuous_const.mul ((continuous_const.sub (hP.continuous.norm.pow 2)).pow 2))

lemma pgDens_nonneg (Q : ℝ) (P : ℂ → ℂ) (w : ℂ) : 0 ≤ pgDens Q P w := by
  dsimp [pgDens]; positivity

private lemma setIntegral_union_le' {f : ℂ → ℝ} {s t : Set ℂ}
    (hs_m : MeasurableSet s) (ht_m : MeasurableSet t)
    (hs : IntegrableOn f s) (ht : IntegrableOn f t) (hf : ∀ w, 0 ≤ f w) :
    ∫ w in s ∪ t, f w ≤ (∫ w in s, f w) + ∫ w in t, f w := by
  have heq : s ∪ t = s ∪ (t \ s) := Set.union_sdiff_self.symm
  have hd : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have ht' : IntegrableOn f (t \ s) := ht.mono_set Set.sdiff_subset
  rw [heq, setIntegral_union hd (ht_m.diff hs_m) hs ht']
  have hle : ∫ w in t \ s, f w ≤ ∫ w in t, f w :=
    setIntegral_mono_set ht (Eventually.of_forall hf) (Eventually.of_forall Set.sdiff_subset)
  linarith only [hle]

private lemma one_sub_norm_sq_diff {z₁ z₂ : ℂ} (h1 : ‖z₁‖ ≤ 1) (h2 : ‖z₂‖ ≤ 1) :
    (1 - ‖z₁‖ ^ 2) ^ 2 ≤ 8 * ‖z₁ - z₂‖ ^ 2 + 2 * (1 - ‖z₂‖ ^ 2) ^ 2 := by
  have hd : ‖z₂‖ - ‖z₁‖ ≤ ‖z₁ - z₂‖ := by
    have := norm_sub_norm_le z₂ z₁; rwa [norm_sub_rev] at this
  have hle : 1 - ‖z₁‖ ^ 2 ≤ 2 * ‖z₁ - z₂‖ + (1 - ‖z₂‖ ^ 2) := by
    have hnn : 0 ≤ ‖z₁‖ + ‖z₂‖ := by positivity
    have hsum : ‖z₁‖ + ‖z₂‖ ≤ 2 := by linarith only [h1, h2]
    have : (‖z₂‖ ^ 2 - ‖z₁‖ ^ 2) = (‖z₂‖ - ‖z₁‖) * (‖z₁‖ + ‖z₂‖) := by ring
    nlinarith only [hd, hnn, hsum, this, norm_nonneg (z₁ - z₂)]
  have hnn : 0 ≤ 1 - ‖z₁‖ ^ 2 := by nlinarith only [h1, norm_nonneg z₁]
  have hsq := pow_le_pow_left₀ hnn hle 2
  nlinarith only [hsq, sq_nonneg (2 * ‖z₁ - z₂‖ - (1 - ‖z₂‖ ^ 2))]

private lemma mix_norm_le_one {s : ℝ} {z₁ z₂ : ℂ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (h1 : ‖z₁‖ ≤ 1) (h2 : ‖z₂‖ ≤ 1) :
    ‖(s : ℂ) * z₁ + ((1 - s : ℝ) : ℂ) * z₂‖ ≤ 1 := by
  calc _ ≤ ‖(s : ℂ) * z₁‖ + ‖((1 - s : ℝ) : ℂ) * z₂‖ := norm_add_le _ _
    _ = s * ‖z₁‖ + (1 - s) * ‖z₂‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1,
            Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    _ ≤ s * 1 + (1 - s) * 1 := add_le_add (mul_le_mul_of_nonneg_left h1 hs.1) (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr hs.2))
    _ = 1 := by ring

private lemma one_sub_norm_sq_mix_close {s : ℝ} {z₁ z₂ : ℂ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) (h1 : ‖z₁‖ ≤ 1) (h2 : ‖z₂‖ ≤ 1) :
    (1 - ‖(s : ℂ) * z₁ + ((1 - s : ℝ) : ℂ) * z₂‖ ^ 2) ^ 2 ≤
      8 * ‖z₂ - z₁‖ ^ 2 + 2 * (1 - ‖z₁‖ ^ 2) ^ 2 := by
  set z := (s : ℂ) * z₁ + ((1 - s : ℝ) : ℂ) * z₂
  have hzn : ‖z‖ ≤ 1 := mix_norm_le_one hs h1 h2
  have hdiff_eq : z - z₁ = ((1 - s : ℝ) : ℂ) * (z₂ - z₁) := by dsimp [z]; push_cast; ring
  have hdiff : ‖z - z₁‖ ≤ ‖z₂ - z₁‖ := by
    rw [hdiff_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hs.1])
  have h1' := one_sub_norm_sq_diff hzn h1
  nlinarith only [h1', pow_le_pow_left₀ (norm_nonneg _) hdiff 2]

private lemma polar_symm_cont : Continuous (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
  have heq : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) =
      fun p => (p.1 : ℂ) * ((Real.cos p.2 : ℂ) + (Real.sin p.2 : ℂ) * Complex.I) :=
    funext fun p => Complex.polarCoord_symm_apply p
  rw [heq]; fun_prop

private lemma int_avg_swap_le {A : Set ℂ} (hA : IsCompact A) {g : ℂ → ℂ} {h : ℂ → ℝ}
    {Q C_r : ℝ} (hQ : 4 ≤ Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hg : ContDiff ℝ smTop g) (hg1 : ∀ w ∈ A, ‖g w‖ ≤ 1)
    (hh : Continuous h) (hh_nn : ∀ w ∈ A, 0 ≤ h w) :
    let K_R : ℝ := 3 * C_r * Real.sqrt 2 + 16
    ∫ α in Metric.closedBall (0 : ℂ) (1 / 4),
      (∫ w in A, (‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2 * h w + Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2)) ≤
    K_R ^ 2 * (8 * Real.pi * Real.log Q) * (∫ w in A, h w) + Real.pi * (volume A).toReal := by
  intro K_R
  have hQ_pos : 0 < Q := by linarith only [hQ]
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 4)
  have hB : IsCompact B := isCompact_closedBall 0 (1 / 4)
  let F : ℂ × ℂ → ℝ := fun p =>
    ‖fderiv ℝ (regRet Q p.1) (g p.2)‖ ^ 2 * h p.2 + Q ^ 2 * (1 - ‖regRet Q p.1 (g p.2)‖ ^ 2) ^ 2
  have hF_cont : ContinuousOn F (B ×ˢ A) := by
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, g p.2)) (B ×ˢ A) (B ×ˢ Set.univ) :=
      fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hc1 : ContinuousOn (fun p : ℂ × ℂ => ‖fderiv ℝ (regRet Q p.1) (g p.2)‖ ^ 2 * h p.2) (B ×ˢ A) :=
      ((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).continuousOn hmap).mul
        (hh.comp continuous_snd).continuousOn
    have hc2 : ContinuousOn (fun p : ℂ × ℂ => Q ^ 2 * (1 - ‖regRet Q p.1 (g p.2)‖ ^ 2) ^ 2) (B ×ˢ A) :=
      continuousOn_const.mul ((continuousOn_const.sub
        (((contOn_regRet_joint hQ_pos).comp (continuous_fst.prodMk (hg.continuous.comp continuous_snd)).continuousOn hmap).norm.pow 2)).pow 2)
    exact hc1.add hc2
  have hF_int : Integrable F ((volume.restrict B).prod (volume.restrict A)) := by
    rw [Measure.prod_restrict]; exact hF_cont.integrableOn_compact (hB.prod hA)
  have hswap : ∫ α in B, ∫ w in A, F (α, w) = ∫ w in A, ∫ α in B, F (α, w) :=
    integral_integral_swap hF_int
  change ∫ α in B, ∫ w in A, F (α, w) ≤ _
  rw [hswap]
  have hpt : ∀ w ∈ A, ∫ α in B, F (α, w) ≤ K_R ^ 2 * (8 * Real.pi * Real.log Q) * h w + Real.pi := fun w hw => by
    obtain ⟨hb1, hb2⟩ := regRet_avg_bounds hQ hCr (hg1 w hw)
    have h1i : IntegrableOn (fun α : ℂ => ‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2 * h w) B :=
      (((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun α hα => ⟨hα, Set.mem_univ _⟩)).mul continuousOn_const).integrableOn_compact hB
    have h2i : IntegrableOn (fun α : ℂ => Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2) B :=
      (continuousOn_const.mul ((continuousOn_const.sub
        (((contOn_regRet_joint hQ_pos).comp (continuous_id.prodMk continuous_const).continuousOn
          (fun α hα => ⟨hα, Set.mem_univ _⟩)).norm.pow 2)).pow 2)).integrableOn_compact hB
    have hadd := integral_add (f := fun α : ℂ => ‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2 * h w)
      (g := fun α : ℂ => Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2) h1i h2i
    change ∫ α in B, (‖fderiv ℝ (regRet Q α) (g w)‖ ^ 2 * h w + Q ^ 2 * (1 - ‖regRet Q α (g w)‖ ^ 2) ^ 2) ≤ _
    rw [hadd, integral_mul_const]
    exact add_le_add (mul_le_mul_of_nonneg_right hb1 (hh_nn w hw)) hb2
  have hI_lhs : IntegrableOn (fun w : ℂ => ∫ α in B, F (α, w)) A :=
    hF_int.swap.integral_prod_left
  have hI_rhs : IntegrableOn (fun w : ℂ => K_R ^ 2 * (8 * Real.pi * Real.log Q) * h w + Real.pi) A :=
    ((hh.continuousOn.integrableOn_compact hA).const_mul _).add (integrableOn_const hA.measure_lt_top.ne)
  refine (setIntegral_mono_on hI_lhs hI_rhs hA.measurableSet hpt).trans_eq ?_
  rw [integral_add ((hh.continuousOn.integrableOn_compact hA).const_mul _) (integrableOn_const hA.measure_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real, mul_comm (volume A).toReal Real.pi]

private lemma mq3_diff_int_annulus {Q r₁ t S : ℝ} {Pg : ℂ → ℂ}
    (hQ_pos : 0 < Q) (hr_pos : 0 < r₁) (hrt : r₁ ≤ t) (hlen : t - r₁ = 1 / Q)
    (hPg : ContDiff ℝ smTop Pg)
    (hcol_S : ∫ s in r₁..t, (∫ θ in (-Real.pi)..Real.pi, pgDens Q Pg (Complex.polarCoord.symm (s, θ))) ≤ S / Q) :
    ∫ ρ in r₁..t, ∫ θ in (-Real.pi)..Real.pi,
      ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 ≤ (1 / Q) ^ 2 * (S / Q) := by
  have hpi : -Real.pi ≤ Real.pi := by linarith only [Real.pi_pos]
  let D : ℝ × ℝ → ℝ := fun p => ‖Pg (Complex.polarCoord.symm (p.1, p.2)) - Pg (Complex.polarCoord.symm (t, p.2))‖ ^ 2
  let G : ℝ × ℝ → ℝ := fun p => pgDens Q Pg (Complex.polarCoord.symm (p.1, p.2))
  have hD_c : Continuous D :=
    ((hPg.continuous.comp polar_symm_cont).sub (hPg.continuous.comp (polar_symm_cont.comp (continuous_const.prodMk continuous_snd)))).norm.pow 2
  have hG_c : Continuous G := (cont_pgDens hPg).comp polar_symm_cont
  have hprod_i : Integrable D ((volume.restrict (Set.Ioc r₁ t)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hD_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hprod_d : Integrable G ((volume.restrict (Set.Ioc r₁ t)).prod (volume.restrict (Set.Ioc (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    exact (hG_c.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  have hsw1 : ∫ ρ in r₁..t, ∫ θ in (-Real.pi)..Real.pi, D (ρ, θ) =
      ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r₁..t, D (ρ, θ) := by
    simp_rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hpi]
    exact integral_integral_swap (f := fun ρ θ => D (ρ, θ)) hprod_i
  have hsw2 : ∫ θ in (-Real.pi)..Real.pi, ∫ s in r₁..t, G (s, θ) =
      ∫ s in r₁..t, ∫ θ in (-Real.pi)..Real.pi, G (s, θ) := by
    simp_rw [intervalIntegral.integral_of_le hrt, intervalIntegral.integral_of_le hpi]
    exact (integral_integral_swap (f := fun s θ => G (s, θ)) hprod_d).symm
  have hθ_bd : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi,
      ∫ ρ in r₁..t, D (ρ, θ) ≤ (1 / Q) ^ 2 * ∫ s in r₁..t, G (s, θ) := fun θ _ => by
    let e_r : ℂ := (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I
    let p' : ℝ → ℂ := fun s => fderiv ℝ Pg (Complex.polarCoord.symm (s, θ)) e_r
    have hhd : ∀ s ∈ Set.Icc r₁ t, HasDerivAt (fun ρ => Pg (Complex.polarCoord.symm (ρ, θ))) (p' s) s := fun s _ => by
      have hs : HasDerivAt (fun ρ : ℝ => (ρ : ℂ) * e_r) e_r s := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const e_r
      have heq : (fun ρ : ℝ => Pg (Complex.polarCoord.symm (ρ, θ))) = fun ρ : ℝ => Pg ((ρ : ℂ) * e_r) :=
        funext fun ρ => congrArg Pg (Complex.polarCoord_symm_apply (ρ, θ))
      have hfp : HasFDerivAt Pg (fderiv ℝ Pg (Complex.polarCoord.symm (s, θ))) ((s : ℂ) * e_r) := by
        rw [show (s : ℂ) * e_r = Complex.polarCoord.symm (s, θ) from (Complex.polarCoord_symm_apply (s, θ)).symm]
        exact (hPg.differentiable smTop_ne_zero _).hasFDerivAt
      rw [heq]; exact hfp.comp_hasDerivAt s hs
    have hp'c : ContinuousOn p' (Set.Icc r₁ t) :=
      ((ContinuousLinearMap.apply ℝ ℂ e_r).continuous.comp
        ((hPg.continuous_fderiv smTop_ne_zero).comp (polar_symm_cont.comp (continuous_id.prodMk continuous_const)))).continuousOn
    have hdif := mq3_diff_int_sq hrt hhd hp'c
    rw [hlen] at hdif
    refine hdif.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    exact intervalIntegral.integral_mono_on (μ := volume) hrt
      ((hp'c.norm.pow 2).intervalIntegrable_of_Icc hrt)
      ((hG_c.comp (continuous_id.prodMk continuous_const)).intervalIntegrable r₁ t)
      fun s hs => by
        have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hs.1
        have hgp := grad_sq_polar hPg hs_pos (θ := θ)
        have hdeq : deriv (fun ρ => Pg (Complex.polarCoord.symm (ρ, θ))) s = p' s := (hhd s hs).deriv
        dsimp only [G, pgDens, cdx, cdy]; rw [hgp, hdeq]
        have : 0 ≤ s⁻¹ ^ 2 * ‖deriv (fun ψ => Pg (Complex.polarCoord.symm (s, ψ))) θ‖ ^ 2 := by positivity
        linarith only [this, show 0 ≤ Q ^ 2 * (1 - ‖Pg (Complex.polarCoord.symm (s, θ))‖ ^ 2) ^ 2 by positivity]
  have hmono : ∫ θ in (-Real.pi)..Real.pi, ∫ ρ in r₁..t, D (ρ, θ) ≤
      ∫ θ in (-Real.pi)..Real.pi, (1 / Q) ^ 2 * ∫ s in r₁..t, G (s, θ) :=
    intervalIntegral.integral_mono_on (μ := volume) hpi
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
        ((hprod_i.integral_prod_right).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ =>
          (intervalIntegral.integral_of_le hrt).symm)))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hpi).mpr
        (((hprod_d.integral_prod_right).const_mul ((1 / Q) ^ 2)).congr (ae_restrict_of_forall_mem measurableSet_Ioc fun θ _ => by
          dsimp only; rw [intervalIntegral.integral_of_le hrt])))
      hθ_bd
  have hfac : ∫ θ in (-Real.pi)..Real.pi, (1 / Q) ^ 2 * ∫ s in r₁..t, G (s, θ) =
      (1 / Q) ^ 2 * ∫ s in r₁..t, ∫ θ in (-Real.pi)..Real.pi, G (s, θ) := by
    rw [intervalIntegral.integral_const_mul (μ := volume), hsw2]
  change ∫ ρ in r₁..t, ∫ θ in (-Real.pi)..Real.pi, D (ρ, θ) ≤ _
  rw [hsw1]
  exact (hmono.trans_eq hfac).trans (mul_le_mul_of_nonneg_left hcol_S (sq_nonneg _))

private lemma mq3_energy_step_alg {C_r C_L C_a12 C_a3_e C₁ c₁ C_add Q d E_b S δ E_t : ℝ}
    (hCr_pos : 0 < C_r) (hCL_pos : 0 < C_L) (hCa12 : C_a12 = (32 / 3) * (220 + 272 * C_r ^ 2 + 128 * C_L))
    (hCa3 : C_a3_e = (32 / 3) * (64 * C_L)) (hC1_def : C₁ = max 16 (2 ^ 12 * C_a12))
    (hc1_def : c₁ = min (1 / 8) (2 ^ 13 * C_a3_e)⁻¹)
    (hCadd_def : C_add = 8 * (220 + 272 * C_r ^ 2 + 128 * C_L + 256 * Real.pi + 64 * C_L * c₁ +
      32 * Real.pi * C_r ^ 2 * C_L / c₁ + 32 * Real.pi) + 1)
    (hQ : 4 ≤ Q) (hlog_gt1 : 1 < Real.log Q) (hd : C₁ * Real.log Q / Q ≤ d)
    (hd_pos : 0 < d) (hd_le1 : d ≤ 1) (hEb_nn : 0 ≤ E_b)
    (hS_def : S = 1 + (32 / 3) * E_b / d) (hδ_def : δ = c₁ * d / Real.log Q)
    (hδ_le : δ ≤ d / 8)
    (hsum_bd : E_t ≤ (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q + 256 * Real.pi / Q +
      C_L * Real.log Q * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + 32 * Real.pi * δ) :
    8 * E_t ≤ (2 : ℝ)⁻¹ ^ 8 * E_b + C_add * Real.log Q ^ 2 / d := by
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  have hC1_16 : 16 ≤ C₁ := hC1_def ▸ le_max_left _ _
  have hc₁_pos : 0 < c₁ := by rw [hc1_def]; exact lt_min (by norm_num) (by rw [hCa3]; positivity)
  have hS_pos : 0 < S := by rw [hS_def]; positivity
  have hδ_pos : 0 < δ := by rw [hδ_def]; positivity
  have hcoef1 : 8 * (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q ≤
      (2 : ℝ)⁻¹ ^ 9 * E_b + 8 * (220 + 272 * C_r ^ 2 + 128 * C_L) * Real.log Q ^ 2 / d := by
    have h1 : 220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q ≤ (220 + 272 * C_r ^ 2 + 128 * C_L) * Real.log Q := by
      nlinarith only [hlog_gt1, sq_nonneg C_r, hCL_pos]
    have h2 : 8 * ((220 + 272 * C_r ^ 2 + 128 * C_L) * (32 / 3) * (Real.log Q / (d * Q))) ≤ (2 : ℝ)⁻¹ ^ 9 := by
      have hC_ge : 2 ^ 12 * C_a12 ≤ C₁ := hC1_def ▸ le_max_right _ _
      have hrat : Real.log Q / (d * Q) ≤ 1 / C₁ := by
        rw [div_le_div_iff₀ (mul_pos hd_pos hQ_pos) (by linarith only [hC1_16])]
        have := (div_le_iff₀ hQ_pos).mp hd; nlinarith only [this]
      calc 8 * ((220 + 272 * C_r ^ 2 + 128 * C_L) * (32 / 3) * (Real.log Q / (d * Q)))
          = 8 * (C_a12 * (Real.log Q / (d * Q))) := by rw [hCa12]; ring
        _ ≤ 8 * (C_a12 * (1 / C₁)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrat (by rw [hCa12]; positivity)) (by norm_num)
        _ ≤ 8 * (1 / 2 ^ 12) := by
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            rw [mul_one_div, div_le_div_iff₀ (by linarith only [hC1_16]) (by norm_num : (0 : ℝ) < 2 ^ 12)]
            linarith only [hC_ge]
        _ = (2 : ℝ)⁻¹ ^ 9 := by norm_num
    have h3 : Real.log Q / Q ≤ Real.log Q ^ 2 / d := by
      rw [div_le_div_iff₀ hQ_pos hd_pos]
      have h1' : d ≤ Q := by linarith only [hd_le1, hQ]
      have h2' : 1 ≤ Real.log Q := hlog_gt1.le
      calc Real.log Q * d ≤ Real.log Q * Q := mul_le_mul_of_nonneg_left h1' hlog_pos.le
        _ ≤ (Real.log Q * Real.log Q) * Q := mul_le_mul_of_nonneg_right (by nlinarith only [h2', hlog_pos]) hQ_pos.le
        _ = Real.log Q ^ 2 * Q := by ring
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 8)) (div_nonneg hS_pos.le hQ_pos.le)
    have hexp : 8 * ((220 + 272 * C_r ^ 2 + 128 * C_L) * Real.log Q) * (S / Q) =
        8 * (220 + 272 * C_r ^ 2 + 128 * C_L) * (Real.log Q / Q) +
        8 * ((220 + 272 * C_r ^ 2 + 128 * C_L) * (32 / 3) * (Real.log Q / (d * Q))) * E_b := by rw [hS_def]; ring
    have ht1 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 8 * (220 + 272 * C_r ^ 2 + 128 * C_L) by positivity)
    have ht2 := mul_le_mul_of_nonneg_right h2 hEb_nn
    calc 8 * (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q
        = 8 * (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * (S / Q) := mul_div_assoc _ S Q
      _ ≤ 8 * ((220 + 272 * C_r ^ 2 + 128 * C_L) * Real.log Q) * (S / Q) := hmul
      _ = 8 * (220 + 272 * C_r ^ 2 + 128 * C_L) * (Real.log Q / Q) +
          8 * ((220 + 272 * C_r ^ 2 + 128 * C_L) * (32 / 3) * (Real.log Q / (d * Q))) * E_b := hexp
      _ ≤ 8 * (220 + 272 * C_r ^ 2 + 128 * C_L) * (Real.log Q ^ 2 / d) + (2 : ℝ)⁻¹ ^ 9 * E_b := add_le_add ht1 ht2
      _ = (2 : ℝ)⁻¹ ^ 9 * E_b + 8 * (220 + 272 * C_r ^ 2 + 128 * C_L) * Real.log Q ^ 2 / d := by
          rw [add_comm, mul_div_assoc]
  have hcoef3 : 8 * (C_L * Real.log Q * (64 * δ * S)) ≤
      (2 : ℝ)⁻¹ ^ 9 * E_b + 8 * (64 * C_L * c₁) * Real.log Q ^ 2 / d := by
    have heq : 8 * (C_L * Real.log Q * (64 * δ * S)) =
        8 * (C_a3_e * c₁) * E_b + 8 * (64 * C_L * c₁) * d := by
      rw [hδ_def, hS_def, hCa3]; field_simp [hlog_pos.ne', hd_pos.ne']; ring
    have hc1_bd : 8 * (C_a3_e * c₁) ≤ (2 : ℝ)⁻¹ ^ 9 := by
      have h1 : c₁ ≤ (2 ^ 13 * C_a3_e)⁻¹ := hc1_def ▸ min_le_right _ _
      calc 8 * (C_a3_e * c₁) ≤ 8 * (C_a3_e * (2 ^ 13 * C_a3_e)⁻¹) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by rw [hCa3]; positivity)) (by norm_num)
        _ = 8 / 2 ^ 13 := by field_simp [show C_a3_e ≠ 0 by rw [hCa3]; positivity]
        _ ≤ (2 : ℝ)⁻¹ ^ 9 := by norm_num
    have hd_bd : d ≤ Real.log Q ^ 2 / d := by
      rw [le_div_iff₀ hd_pos]
      calc d * d ≤ 1 * 1 := mul_le_mul hd_le1 hd_le1 hd_pos.le zero_le_one
        _ ≤ Real.log Q * Real.log Q := mul_le_mul hlog_gt1.le hlog_gt1.le zero_le_one hlog_pos.le
        _ = Real.log Q ^ 2 := by ring
    rw [heq]
    exact add_le_add (mul_le_mul_of_nonneg_right hc1_bd hEb_nn)
      ((mul_le_mul_of_nonneg_left hd_bd (by positivity)).trans_eq (by ring))
  have hrem1 : 8 * (256 * Real.pi / Q) ≤ 8 * (256 * Real.pi) * Real.log Q ^ 2 / d := by
    have h1 : 1 / Q ≤ Real.log Q ^ 2 / d := by
      rw [div_le_div_iff₀ hQ_pos hd_pos]
      calc 1 * d ≤ 1 * Q := by linarith only [hd_le1, hQ]
        _ ≤ Real.log Q ^ 2 * Q := mul_le_mul_of_nonneg_right (by nlinarith only [hlog_gt1]) hQ_pos.le
    calc 8 * (256 * Real.pi / Q) = 8 * (256 * Real.pi) * (1 / Q) := by ring
      _ ≤ 8 * (256 * Real.pi) * (Real.log Q ^ 2 / d) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * (256 * Real.pi) * Real.log Q ^ 2 / d := by ring
  have hrem2 : 8 * (C_L * Real.log Q * (32 * Real.pi * C_r ^ 2 / δ)) =
      8 * (32 * Real.pi * C_r ^ 2 * C_L / c₁) * Real.log Q ^ 2 / d := by
    rw [hδ_def]; field_simp [hc₁_pos.ne', hlog_pos.ne', hd_pos.ne']
  have hrem3 : 8 * (32 * Real.pi * δ) ≤ 8 * (32 * Real.pi) * Real.log Q ^ 2 / d := by
    have h1 : δ ≤ Real.log Q ^ 2 / d := by
      rw [le_div_iff₀ hd_pos]
      calc δ * d ≤ (d / 8) * d := mul_le_mul_of_nonneg_right hδ_le hd_pos.le
        _ ≤ 1 * 1 := mul_le_mul (by linarith only [hd_le1]) hd_le1 hd_pos.le zero_le_one
        _ ≤ Real.log Q * Real.log Q := mul_le_mul hlog_gt1.le hlog_gt1.le zero_le_one hlog_pos.le
        _ = Real.log Q ^ 2 := by ring
    calc 8 * (32 * Real.pi * δ) = 8 * (32 * Real.pi) * δ := by ring
      _ ≤ 8 * (32 * Real.pi) * (Real.log Q ^ 2 / d) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * (32 * Real.pi) * Real.log Q ^ 2 / d := by ring
  have hsum_add : (8 * (220 + 272 * C_r ^ 2 + 128 * C_L) + 8 * (256 * Real.pi) + 8 * (64 * C_L * c₁) +
      8 * (32 * Real.pi * C_r ^ 2 * C_L / c₁) + 8 * (32 * Real.pi)) * (Real.log Q ^ 2 / d) ≤
      C_add * (Real.log Q ^ 2 / d) :=
    mul_le_mul_of_nonneg_right (by rw [hCadd_def]; linarith only []) (div_nonneg (sq_nonneg _) hd_pos.le)
  have hm := mul_le_mul_of_nonneg_left hsum_bd (by norm_num : (0 : ℝ) ≤ 8)
  have hdist : 8 * ((220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q + 256 * Real.pi / Q +
      C_L * Real.log Q * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + 32 * Real.pi * δ) =
      8 * (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q + 8 * (256 * Real.pi / Q) +
      8 * (C_L * Real.log Q * (64 * δ * S)) + 8 * (C_L * Real.log Q * (32 * Real.pi * C_r ^ 2 / δ)) +
      8 * (32 * Real.pi * δ) := by ring
  have ha := add_le_add (add_le_add (add_le_add (add_le_add hcoef1 hrem1) hcoef3) hrem2.le) hrem3
  calc 8 * E_t
      ≤ _ := hm
    _ = _ := hdist
    _ ≤ _ := ha
    _ = ((2 : ℝ)⁻¹ ^ 9 + (2 : ℝ)⁻¹ ^ 9) * E_b +
        (8 * (220 + 272 * C_r ^ 2 + 128 * C_L) + 8 * (256 * Real.pi) + 8 * (64 * C_L * c₁) +
          8 * (32 * Real.pi * C_r ^ 2 * C_L / c₁) + 8 * (32 * Real.pi)) * (Real.log Q ^ 2 / d) := by ring
    _ = (2 : ℝ)⁻¹ ^ 8 * E_b +
        (8 * (220 + 272 * C_r ^ 2 + 128 * C_L) + 8 * (256 * Real.pi) + 8 * (64 * C_L * c₁) +
          8 * (32 * Real.pi * C_r ^ 2 * C_L / c₁) + 8 * (32 * Real.pi)) * (Real.log Q ^ 2 / d) := by norm_num
    _ ≤ (2 : ℝ)⁻¹ ^ 8 * E_b + C_add * (Real.log Q ^ 2 / d) := add_le_add le_rfl hsum_add
    _ = (2 : ℝ)⁻¹ ^ 8 * E_b + C_add * Real.log Q ^ 2 / d := by ring

private lemma mq3_avg_simp {K_R C_L Q S δ C_r lQ : ℝ} (hCL : C_L = 128 * K_R ^ 2) (hQ : 0 < Q) (hδ : 0 < δ) :
    (16 / Real.pi) *
        (8 * (K_R ^ 2 * (8 * Real.pi * lQ) * (16 * (1 / Q) * S) + Real.pi * (2 * Real.pi * (1 / Q))) +
         (K_R ^ 2 * (8 * Real.pi * lQ) * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + Real.pi * (2 * Real.pi * δ))) =
        128 * C_L * lQ * S / Q + 256 * Real.pi / Q +
        C_L * lQ * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + 32 * Real.pi * δ := by
  rw [hCL]; field_simp [Real.pi_pos.ne', hQ.ne', hδ.ne']; ring

private lemma mq3_a2_det_alg {I1 I2 C_r S Q : ℝ} (hQ : 0 < Q) (hS : 0 < S)
    (h1 : I1 ≤ 16 * (1 / Q) * S) (h2 : I2 ≤ S / Q) :
    4 * I1 + (16 * C_r ^ 2 + 34) * I2 ≤ (192 + 256 * C_r ^ 2) * S / Q := by
  have hd1 : 4 * I1 ≤ 64 * (S / Q) := by
    have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
    calc 4 * I1 ≤ 4 * (16 * (1 / Q) * S) := this
      _ = 64 * (S / Q) := by ring
  have hd2 : (16 * C_r ^ 2 + 34) * I2 ≤ (16 * C_r ^ 2 + 34) * (S / Q) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have hsq : 0 ≤ S / Q := div_nonneg hS.le hQ.le
  calc 4 * I1 + (16 * C_r ^ 2 + 34) * I2
      ≤ 64 * (S / Q) + (16 * C_r ^ 2 + 34) * (S / Q) := add_le_add hd1 hd2
    _ = (98 + 16 * C_r ^ 2) * (S / Q) := by ring
    _ ≤ (192 + 256 * C_r ^ 2) * (S / Q) := mul_le_mul_of_nonneg_right (by linarith only [sq_nonneg C_r]) hsq
    _ = (192 + 256 * C_r ^ 2) * S / Q := by ring

private lemma mq3_a3_q_grad_bd {C_r t Q δ : ℝ} {p_fn : ℂ → ℂ} {w : ℂ}
    (hCr : ∀ u, |deriv ramp u| ≤ C_r) (hδ_pos : 0 < δ)
    (hp_cd : ContDiff ℝ smTop p_fn) (hp1 : ‖p_fn w‖ ≤ 1)
    (h38 : 3 / 8 < ‖w‖) :
    ‖cdx (fun z => ((1 - mq3U t Q δ z : ℝ) : ℂ) * p_fn z + ((mq3U t Q δ z : ℝ) : ℂ)) w‖ ^ 2 +
    ‖cdy (fun z => ((1 - mq3U t Q δ z : ℝ) : ℂ) * p_fn z + ((mq3U t Q δ z : ℝ) : ℂ)) w‖ ^ 2 ≤
      4 * (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2) + 16 * C_r ^ 2 / δ ^ 2 := by
  let r₃ := t - 2 / Q - δ
  have hu_cd : ContDiff ℝ smTop (mq3U t Q δ) :=
    contDiff_const.sub (contDiff_ramp.comp ((contDiff_smNorm'.sub contDiff_const).div_const _))
  have h1u_cd : ContDiff ℝ smTop (fun z => 1 - mq3U t Q δ z) := (contDiff_const (c := (1 : ℝ))).sub hu_cd
  have hu_m : 1 - mq3U t Q δ w ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [mq3U]; rw [sub_sub_cancel]; exact ramp_mem_Icc _
  have hq_mix := cgrad_mix_bound (s := fun z => 1 - mq3U t Q δ z) (f := p_fn) (g := fun _ => (1 : ℂ))
    h1u_cd hp_cd contDiff_const (w := w) hu_m
  have hdu_le : dx (fun z => 1 - mq3U t Q δ z) w ^ 2 + dy (fun z => 1 - mq3U t Q δ z) w ^ 2 ≤ C_r ^ 2 / δ ^ 2 := by
    have heq_u : (fun z => 1 - mq3U t Q δ z) = fun z => ramp (δ⁻¹ * (smNorm' z - r₃)) :=
      funext fun z => by dsimp [mq3U, r₃]; rw [sub_sub_cancel, div_eq_inv_mul]
    rw [heq_u]
    exact (ramp_comp_grad_le hCr (inv_pos.mpr hδ_pos).le (b := r₃) (w := w) h38).trans_eq (by rw [inv_pow, div_eq_mul_inv])
  have hp_diff : ‖p_fn w - 1‖ ^ 2 ≤ 4 := by
    have h1 : ‖p_fn w - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith only [hp1, show ‖(1 : ℂ)‖ = 1 by simp])
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by norm_num)
  have hfn : (fun z => ((1 - mq3U t Q δ z : ℝ) : ℂ) * p_fn z + ((mq3U t Q δ z : ℝ) : ℂ)) =
      fun z => ((1 - mq3U t Q δ z : ℝ) : ℂ) * p_fn z + ((1 - (1 - mq3U t Q δ z) : ℝ) : ℂ) * (1 : ℂ) :=
    funext fun z => by ring
  rw [hfn]
  have h0c : cdx (fun _ : ℂ => (1 : ℂ)) w = 0 := by dsimp [cdx]; exact deriv_const 0 1
  have h0y : cdy (fun _ : ℂ => (1 : ℂ)) w = 0 := by dsimp [cdy]; exact deriv_const 0 1
  rw [h0c, h0y] at hq_mix
  have hprod : 4 * (dx (fun z => 1 - mq3U t Q δ z) w ^ 2 + dy (fun z => 1 - mq3U t Q δ z) w ^ 2) * ‖p_fn w - 1‖ ^ 2 ≤
      16 * C_r ^ 2 / δ ^ 2 := by
    calc 4 * (dx (fun z => 1 - mq3U t Q δ z) w ^ 2 + dy (fun z => 1 - mq3U t Q δ z) w ^ 2) * ‖p_fn w - 1‖ ^ 2
        ≤ 4 * (C_r ^ 2 / δ ^ 2) * 4 := mul_le_mul (mul_le_mul_of_nonneg_left hdu_le (by norm_num)) hp_diff (sq_nonneg _) (by positivity)
      _ = 16 * C_r ^ 2 / δ ^ 2 := by ring
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, mul_zero] at hq_mix
  exact hq_mix.trans (add_le_add le_rfl hprod)

private lemma pgDens_congr_of_eventuallyEq {Q : ℝ} {f g : ℂ → ℂ} {w : ℂ} (h : f =ᶠ[𝓝 w] g) :
    pgDens Q f w = pgDens Q g w := by
  have hx : cdx f w = cdx g w := Filter.EventuallyEq.deriv_eq ((tendsto_add_ofReal w).eventually h)
  have hy : cdy f w = cdy g w := Filter.EventuallyEq.deriv_eq ((tendsto_add_I_ofReal w).eventually h)
  dsimp only [pgDens]; rw [hx, hy, h.eq_of_nhds]

private lemma mq3_closedBall_split {r₃ r₂ r₁ t : ℝ} {g : ℂ → ℝ}
    (hg : Continuous g) (hnn : ∀ w, 0 ≤ g w) (h12 : r₃ ≤ r₂) (h23 : r₂ ≤ r₁) (h34 : r₁ ≤ t) :
    ∫ w in Metric.closedBall (0 : ℂ) t, g w ≤
      (∫ w in Metric.closedBall (0 : ℂ) r₃, g w) +
      (∫ w in {w : ℂ | r₃ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}, g w) +
      (∫ w in {w : ℂ | r₂ ≤ ‖w‖ ∧ ‖w‖ ≤ r₁}, g w) +
      (∫ w in {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ t}, g w) := by
  let S0 := Metric.closedBall (0 : ℂ) r₃
  let S3 := {w : ℂ | r₃ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}
  let S2 := {w : ℂ | r₂ ≤ ‖w‖ ∧ ‖w‖ ≤ r₁}
  let S1 := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ t}
  have hsub : Metric.closedBall (0 : ℂ) t ⊆ S0 ∪ S3 ∪ S2 ∪ S1 := fun w hw => by
    have hwn : ‖w‖ ≤ t := by simpa [Metric.mem_closedBall] using hw
    by_cases h1 : ‖w‖ ≤ r₃
    · exact Or.inl (Or.inl (Or.inl (by simpa [S0, Metric.mem_closedBall] using h1)))
    · by_cases h2 : ‖w‖ ≤ r₂
      · exact Or.inl (Or.inl (Or.inr ⟨(not_le.mp h1).le, h2⟩))
      · by_cases h3 : ‖w‖ ≤ r₁
        · exact Or.inl (Or.inr ⟨(not_le.mp h2).le, h3⟩)
        · exact Or.inr ⟨not_le.mp h3, hwn⟩
  have hIc : ∀ s : Set ℂ, s ⊆ Metric.closedBall (0 : ℂ) t → IntegrableOn g s volume := fun s hs =>
    (hg.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall 0 t)).mono_set hs
  have hI0' := hIc S0 (Metric.closedBall_subset_closedBall (h12.trans (h23.trans h34)))
  have hI3' := hIc S3 (fun w hw => by simpa [Metric.mem_closedBall] using hw.2.trans (h23.trans h34))
  have hI2' := hIc S2 (fun w hw => by simpa [Metric.mem_closedBall] using hw.2.trans h34)
  have hI1' := hIc S1 (fun w hw => by simpa [Metric.mem_closedBall] using hw.2)
  have hm1 := setIntegral_mono_set (((hI0'.union hI3').union hI2').union hI1')
    (Eventually.of_forall hnn) (Filter.Eventually.of_forall hsub)
  have hm_r3 : MeasurableSet S0 := measurableSet_closedBall
  have hm_a3 : MeasurableSet S3 := (isClosed_le continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have hm_a2 : MeasurableSet S2 := (isClosed_le continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have hm_a1 : MeasurableSet S1 := (isOpen_lt continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet
  have hu1 := setIntegral_union_le' ((hm_r3.union hm_a3).union hm_a2) hm_a1 ((hI0'.union hI3').union hI2') hI1' hnn
  have hu2 := setIntegral_union_le' (hm_r3.union hm_a3) hm_a2 (hI0'.union hI3') hI2' hnn
  have hu3 := setIntegral_union_le' hm_r3 hm_a3 hI0' hI3' hnn
  linarith only [hm1, hu1, hu2, hu3]

private lemma cont_polar_int {h : ℂ → ℝ} (hh : Continuous h) :
    Continuous (fun ρ => ∫ θ in (-Real.pi)..Real.pi, h (Complex.polarCoord.symm (ρ, θ))) := by
  have hc : Continuous (fun p : ℝ × ℝ => h (Complex.polarCoord.symm p)) := hh.comp polar_symm_cont
  exact continuous_iff_continuousAt.mpr fun ρ₀ => by
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := ρ₀ - 1) (b := ρ₀ + 1)).prod
      (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn hc.continuousOn
    have h1 : ContinuousAt (fun ρ => ∫ θ in Set.Ioc (-Real.pi) Real.pi, h (Complex.polarCoord.symm (ρ, θ))) ρ₀ :=
      continuousAt_of_dominated (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (bound := fun _ => M)
        (Eventually.of_forall fun ρ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        (Filter.eventually_of_mem (Metric.ball_mem_nhds ρ₀ one_pos) fun ρ hρ =>
          (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => hM (ρ, θ) (by
            have hd' : |ρ - ρ₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hρ
            exact ⟨⟨by linarith only [(abs_lt.mp hd').1], by linarith only [(abs_lt.mp hd').2]⟩,
              Set.Ioc_subset_Icc_self hθ⟩))
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
        (Eventually.of_forall fun θ => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
    exact h1.congr (Eventually.of_forall fun ρ => (intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)).symm)

private lemma mq3_a1_bound {C_r Q t δ S : ℝ} {Pg : ℂ → ℂ} {α : ℂ}
    (hQ_pos : 0 < Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r)
    (hPg : ContDiff ℝ smTop Pg) (hPg1 : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖Pg w‖ ≤ 1)
    (ht_pos : 0 < t) (ht_lt1 : t < 1) (hr3_ge : 1 / 2 ≤ t - 2 / Q - δ)
    (hr_ord : 3 / 8 < t - 2 / Q - δ ∧ t - 2 / Q - δ < t - 2 / Q ∧ t - 2 / Q < t - 1 / Q ∧ t - 1 / Q < t)
    (hS_pos : 0 < S)
    (hft_S : (∫ θ in (-Real.pi)..Real.pi, pgDens Q Pg (Complex.polarCoord.symm (t, θ))) ≤ S)
    (hcol_S : (∫ s in (t - 1 / Q)..t, ∫ θ in (-Real.pi)..Real.pi, pgDens Q Pg (Complex.polarCoord.symm (s, θ))) ≤ S / Q)
    (hα : α ∈ Metric.closedBall (0 : ℂ) (1 / 4)) :
    ∫ w in {w : ℂ | t - 1 / Q < ‖w‖ ∧ ‖w‖ ≤ t}, pgDens Q (mq3TestP Pg t Q δ α) w ≤ (28 + 16 * C_r ^ 2) * S / Q := by
  let r₁ := t - 1 / Q
  let f : ℝ → ℝ := fun ρ => ∫ θ in (-Real.pi)..Real.pi, pgDens Q Pg (Complex.polarCoord.symm (ρ, θ))
  have hf_cont : Continuous f := cont_polar_int (cont_pgDens hPg)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ =>
    intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => pgDens_nonneg _ _ _
  have hs1_cd : ContDiff ℝ smTop (mq3S1 t Q) := contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  let p_fn : ℂ → ℂ := fun w => Pg (smProj t w)
  have hp_cd : ContDiff ℝ smTop p_fn := hPg.comp (contDiff_smProj t)
  have hp1_all : ∀ w, ‖p_fn w‖ ≤ 1 := fun w =>
    hPg1 _ (by simpa [Metric.mem_closedBall] using (smProj_norm_le ht_pos.le w).trans ht_lt1.le)
  have hsmN : ∀ {w : ℂ}, 3 / 8 ≤ ‖w‖ → smNorm' w = ‖w‖ := fun hw => smNorm'_eq_norm hw
  let A1 : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ t}
  have hpt : ∀ w, r₁ < ‖w‖ → ‖w‖ < t →
      pgDens Q (mq3TestP Pg t Q δ α) w ≤
        4 * pgDens Q Pg w + 4 * (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2) + (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖Pg w - p_fn w‖ ^ 2 := fun w hlo hhi => by
    have hev : mq3TestP Pg t Q δ α =ᶠ[𝓝 w] fun z => (mq3S1 t Q z : ℂ) * Pg z + ((1 - mq3S1 t Q z : ℝ) : ℂ) * p_fn z :=
      Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hlo) fun z hz => by
        have hz' : r₁ < ‖z‖ := hz
        have hs2 : mq3S2 t Q z = 1 := ramp_one_of_ge_one (by
          rw [hsmN (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1, hz'])]
          have h1q : 1 / Q ≤ ‖z‖ - (t - 2 / Q) := by
            dsimp [r₁] at hz'; rw [show (2 : ℝ) / Q = 2 * (1 / Q) by ring]; linarith only [hz']
          have hsub := mul_le_mul_of_nonneg_left h1q hQ_pos.le
          rw [show Q * (1 / Q) = 1 by field_simp [hQ_pos.ne']] at hsub
          exact hsub)
        dsimp [mq3TestP, p_fn]; rw [hs2]; simp
    have hcdx_eq : cdx (mq3TestP Pg t Q δ α) w = cdx (fun z => (mq3S1 t Q z : ℂ) * Pg z + ((1 - mq3S1 t Q z : ℝ) : ℂ) * p_fn z) w :=
      (hev.comp_tendsto (tendsto_add_ofReal w)).deriv_eq
    have hcdy_eq : cdy (mq3TestP Pg t Q δ α) w = cdy (fun z => (mq3S1 t Q z : ℂ) * Pg z + ((1 - mq3S1 t Q z : ℝ) : ℂ) * p_fn z) w :=
      (hev.comp_tendsto (tendsto_add_I_ofReal w)).deriv_eq
    have hmix_g := cgrad_mix_bound hs1_cd hPg hp_cd (w := w) (ramp_mem_Icc _)
    have hs1_g := ramp_comp_grad_le hCr hQ_pos.le (b := t - 1 / Q) (w := w) (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1, hlo])
    have hPg_w : ‖Pg w‖ ≤ 1 := hPg1 w (by simpa [Metric.mem_closedBall] using hhi.le.trans ht_lt1.le)
    have hmix_p := one_sub_norm_sq_diff (z₁ := (mq3S1 t Q w : ℂ) * Pg w + ((1 - mq3S1 t Q w : ℝ) : ℂ) * p_fn w)
      (z₂ := Pg w) (mix_norm_le_one (ramp_mem_Icc _) hPg_w (hp1_all w)) hPg_w
    have hdiff_le : ‖(mq3S1 t Q w : ℂ) * Pg w + ((1 - mq3S1 t Q w : ℝ) : ℂ) * p_fn w - Pg w‖ ≤ ‖Pg w - p_fn w‖ := by
      have heq : (mq3S1 t Q w : ℂ) * Pg w + ((1 - mq3S1 t Q w : ℝ) : ℂ) * p_fn w - Pg w =
          -((1 - mq3S1 t Q w : ℝ) : ℂ) * (Pg w - p_fn w) := by push_cast; ring
      have hm := ramp_mem_Icc (Q * (smNorm' w - (t - 1 / Q)))
      have hle1 : 1 - mq3S1 t Q w ≤ 1 := by dsimp only [mq3S1]; linarith only [hm.1]
      have hnn : 0 ≤ 1 - mq3S1 t Q w := by dsimp only [mq3S1]; linarith only [hm.2]
      rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_of_le_one_left (norm_nonneg _) hle1
    have hdiff_sq := pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    dsimp only [pgDens]; rw [hcdx_eq, hcdy_eq, hev.eq_of_nhds]
    have hg_s1 : 4 * (dx (mq3S1 t Q) w ^ 2 + dy (mq3S1 t Q) w ^ 2) * ‖Pg w - p_fn w‖ ^ 2 ≤
        4 * C_r ^ 2 * Q ^ 2 * ‖Pg w - p_fn w‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1_g (by norm_num)) (sq_nonneg _) |>.trans_eq (by ring)
    have hp_s1 : Q ^ 2 * (1 - ‖(mq3S1 t Q w : ℂ) * Pg w + ((1 - mq3S1 t Q w : ℝ) : ℂ) * p_fn w‖ ^ 2) ^ 2 ≤
        8 * Q ^ 2 * ‖Pg w - p_fn w‖ ^ 2 + 2 * Q ^ 2 * (1 - ‖Pg w‖ ^ 2) ^ 2 := by
      nlinarith only [hmix_p, hdiff_sq, sq_nonneg Q]
    linarith only [hmix_g, hg_s1, hp_s1, pgDens_nonneg Q Pg w, sq_nonneg (Q * (1 - ‖Pg w‖ ^ 2))]
  let g1 : ℂ → ℝ := fun w => 4 * pgDens Q Pg w + 4 * (‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2) + (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖Pg w - p_fn w‖ ^ 2
  have hg1_c : Continuous g1 :=
    ((continuous_const.mul (cont_pgDens hPg)).add
      (continuous_const.mul (((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)))).add
      (continuous_const.mul ((hPg.continuous.sub hp_cd.continuous).norm.pow 2))
  have hsp : volume (Metric.sphere (0 : ℂ) t) = 0 := MeasureTheory.Measure.addHaar_sphere volume 0 t
  have hle1 : ∫ w in A1, pgDens Q (mq3TestP Pg t Q δ α) w ≤ ∫ w in A1, g1 w :=
    setIntegral_mono_ae_restrict
      (((cont_pgDens (contDiff_mq3TestP hPg hQ_pos (by simpa [Metric.mem_closedBall] using hα))).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 t)).mono_set fun w hw => by simpa [Metric.mem_closedBall] using hw.2)
      ((hg1_c.continuousOn.integrableOn_compact (isCompact_closedBall 0 t)).mono_set fun w hw => by simpa [Metric.mem_closedBall] using hw.2)
      (((ae_restrict_mem ((isOpen_lt continuous_const continuous_norm).measurableSet.inter
        (isClosed_le continuous_norm continuous_const).measurableSet)).and
        (ae_restrict_of_ae (show ∀ᵐ w ∂volume, w ∉ Metric.sphere (0 : ℂ) t by
          rw [ae_iff]; exact measure_mono_null (fun w hw => by simpa [Classical.not_not] using hw) hsp))).mono fun w ⟨hw, hns⟩ =>
          hpt w hw.1 (lt_of_le_of_ne hw.2 fun heq => hns (by simpa [Metric.mem_sphere] using heq)))
  rw [mq3_polar_annulus (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1]) hr_ord.2.2.2.le hg1_c] at hle1
  have hI_ρ : ∀ ρ ∈ Set.Icc r₁ t,
      ρ * ∫ θ in (-Real.pi)..Real.pi, g1 (Complex.polarCoord.symm (ρ, θ)) ≤
        4 * f ρ + 16 * f t + (4 * C_r ^ 2 + 8) * Q ^ 2 * ∫ θ in (-Real.pi)..Real.pi, ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 := fun ρ hρ => by
    have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1]) hρ.1
    have hρ_le1 : ρ ≤ 1 := hρ.2.trans ht_lt1.le
    have htr2 : (t / ρ) ^ 2 ≤ 4 := by
      have hhalf : 1 / 2 ≤ ρ := by dsimp only [r₁] at hρ; linarith only [hr3_ge, hr_ord.2.1, hr_ord.2.2.1, hρ.1]
      have h1 : t / ρ ≤ 2 := (div_le_iff₀ hρ_pos).mpr (by linarith only [hhalf, ht_lt1])
      exact (pow_le_pow_left₀ (by positivity) h1 2).trans_eq (by norm_num)
    have hθ_eq : ∀ θ : ℝ, g1 (Complex.polarCoord.symm (ρ, θ)) ≤
        4 * pgDens Q Pg (Complex.polarCoord.symm (ρ, θ)) +
        16 * pgDens Q Pg (Complex.polarCoord.symm (t, θ)) +
        (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 := fun θ => by
      have hpg := mq3_p_grad_polar hPg ht_pos (ρ := ρ) (θ := θ) (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1, hρ.1])
      have hsp_eq : p_fn (Complex.polarCoord.symm (ρ, θ)) = Pg (Complex.polarCoord.symm (t, θ)) := by
        have hns : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by simp [Complex.polarCoord_symm_apply, abs_of_pos hρ_pos]
        dsimp [p_fn, smProj]; congr 1
        rw [hsmN (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1, hρ.1, hns]), hns, Complex.polarCoord_symm_apply,
            Complex.polarCoord_symm_apply]
        dsimp only
        rw [← mul_assoc]; congr 1; push_cast; field_simp [hρ_pos.ne']
      dsimp only [g1]; rw [hsp_eq]
      have h2 : 4 * (‖cdx p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2 + ‖cdy p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ≤
          16 * pgDens Q Pg (Complex.polarCoord.symm (t, θ)) := by
        have hgd_le : ‖cdx Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 + ‖cdy Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 ≤
            pgDens Q Pg (Complex.polarCoord.symm (t, θ)) := by
          dsimp only [pgDens]; linarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2))]
        calc _ ≤ 4 * ((t / ρ) ^ 2 * (‖cdx Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 + ‖cdy Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hpg (by norm_num)
          _ ≤ 4 * (4 * pgDens Q Pg (Complex.polarCoord.symm (t, θ))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul htr2 hgd_le (by positivity) (by norm_num)) (by norm_num)
          _ = _ := by ring
      linarith only [h2]
    have hint_θ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
      ((hg1_c.comp (polar_symm_cont.comp ((continuous_const (y := ρ)).prodMk continuous_id))).intervalIntegrable _ _)
      (((((cont_pgDens hPg).comp (polar_symm_cont.comp ((continuous_const (y := ρ)).prodMk continuous_id))).const_mul 4).add
        (((cont_pgDens hPg).comp (polar_symm_cont.comp ((continuous_const (y := t)).prodMk continuous_id))).const_mul 16)).add
        (((hPg.continuous.comp (polar_symm_cont.comp ((continuous_const (y := ρ)).prodMk continuous_id))).sub
          (hPg.continuous.comp (polar_symm_cont.comp ((continuous_const (y := t)).prodMk continuous_id)))).norm.pow 2 |>.const_mul ((4 * C_r ^ 2 + 8) * Q ^ 2))
        |>.intervalIntegrable _ _) (fun θ _ => hθ_eq θ)
    have hsplit : ∫ θ in (-Real.pi)..Real.pi,
        (4 * pgDens Q Pg (Complex.polarCoord.symm (ρ, θ)) + 16 * pgDens Q Pg (Complex.polarCoord.symm (t, θ)) +
          (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2) =
        4 * f ρ + 16 * f t + (4 * C_r ^ 2 + 8) * Q ^ 2 * ∫ θ in (-Real.pi)..Real.pi,
          ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 := by
      have i1 : IntervalIntegrable (fun θ => 4 * pgDens Q Pg (Complex.polarCoord.symm (ρ, θ))) volume (-Real.pi) Real.pi :=
        (((cont_pgDens hPg).comp (polar_symm_cont.comp ((continuous_const (y := ρ)).prodMk continuous_id))).const_mul 4).intervalIntegrable (-Real.pi) Real.pi
      have i2 : IntervalIntegrable (fun θ => 16 * pgDens Q Pg (Complex.polarCoord.symm (t, θ))) volume (-Real.pi) Real.pi :=
        (((cont_pgDens hPg).comp (polar_symm_cont.comp ((continuous_const (y := t)).prodMk continuous_id))).const_mul 16).intervalIntegrable (-Real.pi) Real.pi
      have i3 : IntervalIntegrable (fun θ => (4 * C_r ^ 2 + 8) * Q ^ 2 * ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2) volume (-Real.pi) Real.pi :=
        (((((hPg.continuous.comp (polar_symm_cont.comp ((continuous_const (y := ρ)).prodMk continuous_id))).sub
          (hPg.continuous.comp (polar_symm_cont.comp ((continuous_const (y := t)).prodMk continuous_id)))).norm.pow 2).const_mul ((4 * C_r ^ 2 + 8) * Q ^ 2))).intervalIntegrable (-Real.pi) Real.pi
      rw [intervalIntegral.integral_add (μ := volume) (i1.add i2) i3, intervalIntegral.integral_add (μ := volume) i1 i2,
          intervalIntegral.integral_const_mul (μ := volume), intervalIntegral.integral_const_mul (μ := volume),
          intervalIntegral.integral_const_mul (μ := volume)]
    dsimp only [Function.comp_apply, Pi.add_apply, Pi.pow_apply, Pi.sub_apply, id_eq] at hint_θ
    rw [hsplit] at hint_θ
    have hnn_θ : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, g1 (Complex.polarCoord.symm (ρ, θ)) :=
      intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun θ _ => by
        dsimp only [g1]
        exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) (pgDens_nonneg _ _ _))
          (mul_nonneg (by norm_num) (add_nonneg (sq_nonneg _) (sq_nonneg _))))
          (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (sq_nonneg _))
    exact (mul_le_of_le_one_left hnn_θ hρ_le1).trans hint_θ
  have hdiff_i : ∫ ρ in r₁..t, ∫ θ in (-Real.pi)..Real.pi,
      ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 ≤ (1 / Q) ^ 2 * (S / Q) :=
    mq3_diff_int_annulus hQ_pos (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1]) hr_ord.2.2.2.le
      (by dsimp [r₁]; ring) hPg hcol_S
  have hcont_diff : Continuous (fun ρ => ∫ θ in (-Real.pi)..Real.pi, ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2) := by
    have hc : Continuous (fun p : ℝ × ℝ => ‖Pg (Complex.polarCoord.symm (p.1, p.2)) - Pg (Complex.polarCoord.symm (t, p.2))‖ ^ 2) :=
      ((hPg.continuous.comp polar_symm_cont).sub (hPg.continuous.comp (polar_symm_cont.comp (continuous_const.prodMk continuous_snd)))).norm.pow 2
    exact continuous_iff_continuousAt.mpr fun ρ₀ => by
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := ρ₀ - 1) (b := ρ₀ + 1)).prod
        (isCompact_Icc (a := -Real.pi) (b := Real.pi))).exists_bound_of_continuousOn hc.continuousOn
      have h1 : ContinuousAt (fun ρ => ∫ θ in Set.Ioc (-Real.pi) Real.pi, ‖Pg (Complex.polarCoord.symm (ρ, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2) ρ₀ :=
        continuousAt_of_dominated (μ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)) (bound := fun _ => M)
          (Eventually.of_forall fun ρ => (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Filter.eventually_of_mem (Metric.ball_mem_nhds ρ₀ one_pos) fun ρ hρ =>
            (ae_restrict_mem measurableSet_Ioc).mono fun θ hθ => hM (ρ, θ) (by
              have hd' : |ρ - ρ₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hρ
              exact ⟨⟨by linarith only [(abs_lt.mp hd').1], by linarith only [(abs_lt.mp hd').2]⟩, Set.Ioc_subset_Icc_self hθ⟩))
          (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
          (Eventually.of_forall fun θ => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt)
      exact h1.congr (Eventually.of_forall fun ρ => (intervalIntegral.integral_of_le (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)).symm)
  have hcont_g1i : Continuous (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, g1 (Complex.polarCoord.symm (ρ, θ))) :=
    continuous_id.mul (cont_polar_int hg1_c)
  have hfin := intervalIntegral.integral_mono_on (μ := volume) hr_ord.2.2.2.le
    (hcont_g1i.intervalIntegrable r₁ t)
    ((((hf_cont.const_mul 4).add (continuous_const (y := 16 * f t))).add (hcont_diff.const_mul ((4 * C_r ^ 2 + 8) * Q ^ 2))).intervalIntegrable r₁ t) hI_ρ
  dsimp only [Pi.add_apply] at hfin
  rw [intervalIntegral.integral_add (μ := volume)
        (f := fun u => 4 * f u + 16 * f t)
        (g := fun u => (4 * C_r ^ 2 + 8) * Q ^ 2 *
          ∫ θ in (-Real.pi)..Real.pi, ‖Pg (Complex.polarCoord.symm (u, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2)
        ((show Continuous (fun u => 4 * f u + 16 * f t) from (hf_cont.const_mul 4).add continuous_const).intervalIntegrable r₁ t)
        ((show Continuous (fun u => (4 * C_r ^ 2 + 8) * Q ^ 2 *
          ∫ θ in (-Real.pi)..Real.pi, ‖Pg (Complex.polarCoord.symm (u, θ)) - Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2) from
            hcont_diff.const_mul ((4 * C_r ^ 2 + 8) * Q ^ 2)).intervalIntegrable r₁ t),
      intervalIntegral.integral_add (μ := volume)
        (f := fun u => 4 * f u) (g := fun _ => 16 * f t)
        ((show Continuous (fun u => 4 * f u) from hf_cont.const_mul 4).intervalIntegrable r₁ t) intervalIntegrable_const,
      intervalIntegral.integral_const_mul (μ := volume), intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_const_mul (μ := volume)] at hfin
  have hlen : t - r₁ = 1 / Q := by dsimp [r₁]; ring
  rw [hlen] at hfin
  have hq2 : (4 * C_r ^ 2 + 8) * Q ^ 2 * ((1 / Q) ^ 2 * (S / Q)) = (4 * C_r ^ 2 + 8) * (S / Q) := by
    field_simp [hQ_pos.ne']
  have hq_d := mul_le_mul_of_nonneg_left hdiff_i (by positivity : 0 ≤ (4 * C_r ^ 2 + 8) * Q ^ 2)
  have hft_m : 1 / Q * (16 * f t) ≤ 16 * (S / Q) := by
    calc 1 / Q * (16 * f t) = (16 / Q) * f t := by ring
      _ ≤ (16 / Q) * S := mul_le_mul_of_nonneg_left hft_S (by positivity)
      _ = 16 * (S / Q) := by ring
  have h4col : 4 * (∫ s in r₁..t, f s) ≤ 4 * (S / Q) := mul_le_mul_of_nonneg_left hcol_S (by norm_num)
  have hCr_nn : 0 ≤ C_r ^ 2 * (S / Q) := mul_nonneg (sq_nonneg C_r) (div_nonneg hS_pos.le hQ_pos.le)
  calc ∫ w in A1, pgDens Q (mq3TestP Pg t Q δ α) w
      ≤ _ := hle1
    _ ≤ _ := hfin
    _ ≤ 4 * (S / Q) + 16 * (S / Q) + (4 * C_r ^ 2 + 8) * (S / Q) := by
        rw [hq2] at hq_d; linarith only [h4col, hft_m, hq_d]
    _ = (28 + 4 * C_r ^ 2) * (S / Q) := by ring
    _ ≤ (28 + 16 * C_r ^ 2) * (S / Q) := by linarith only [hCr_nn]
    _ = (28 + 16 * C_r ^ 2) * S / Q := by ring

private lemma mq3_a2_i2_bound {C_r Q t δ S : ℝ} {Pg : ℂ → ℂ} {α : ℂ}
    (hQ : 4 ≤ Q) (hQ_pos : 0 < Q) (hCr : ∀ u, |deriv ramp u| ≤ C_r) (hδ_pos : 0 < δ)
    (hPg : ContDiff ℝ smTop Pg) (hPg1 : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖Pg w‖ ≤ 1)
    (ht_pos : 0 < t) (ht_lt1 : t < 1) (hS_pos : 0 < S) (hαn : ‖α‖ ≤ 1 / 4)
    (hr_ord : 3 / 8 < t - 2 / Q - δ ∧ t - 2 / Q - δ < t - 2 / Q ∧ t - 2 / Q < t - 1 / Q ∧ t - 1 / Q < t)
    (hA2_p : ∫ w in {w : ℂ | t - 2 / Q ≤ ‖w‖ ∧ ‖w‖ ≤ t - 1 / Q},
      (‖cdx (fun z => Pg (smProj t z)) w‖ ^ 2 + ‖cdy (fun z => Pg (smProj t z)) w‖ ^ 2) ≤ 16 * (1 / Q) * S)
    (hA2_pot : ∫ w in {w : ℂ | t - 2 / Q ≤ ‖w‖ ∧ ‖w‖ ≤ t - 1 / Q},
      Q ^ 2 * (1 - ‖Pg (smProj t w)‖ ^ 2) ^ 2 ≤ S / Q) :
    ∫ w in {w : ℂ | t - 2 / Q ≤ ‖w‖ ∧ ‖w‖ ≤ t - 1 / Q}, pgDens Q (mq3TestP Pg t Q δ α) w ≤
      (192 + 256 * C_r ^ 2) * S / Q +
      8 * ∫ w in {w : ℂ | t - 2 / Q ≤ ‖w‖ ∧ ‖w‖ ≤ t - 1 / Q},
        (‖fderiv ℝ (regRet Q α) (Pg (smProj t w))‖ ^ 2 *
          (‖cdx (fun z => Pg (smProj t z)) w‖ ^ 2 + ‖cdy (fun z => Pg (smProj t z)) w‖ ^ 2) +
          Q ^ 2 * (1 - ‖regRet Q α (Pg (smProj t w))‖ ^ 2) ^ 2) := by
  let r₁ := t - 1 / Q; let r₂ := t - 2 / Q; let r₃ := t - 2 / Q - δ
  let p_fn : ℂ → ℂ := fun w => Pg (smProj t w)
  let hp_sq : ℂ → ℝ := fun w => ‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2
  let hA2_k : Set ℂ := {w : ℂ | r₂ ≤ ‖w‖ ∧ ‖w‖ ≤ r₁}
  let P_t := mq3TestP Pg t Q δ α
  have hp_cd : ContDiff ℝ smTop p_fn := hPg.comp (contDiff_smProj t)
  have hp_sq_c : Continuous hp_sq := ((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)
  have hp1_all : ∀ w, ‖p_fn w‖ ≤ 1 := fun w =>
    hPg1 _ (by simpa [Metric.mem_closedBall] using (smProj_norm_le ht_pos.le w).trans ht_lt1.le)
  have hs2_cd : ContDiff ℝ smTop (mq3S2 t Q) := contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hPt_cd : ContDiff ℝ smTop P_t := contDiff_mq3TestP hPg hQ_pos hαn
  have hA2_cpct : IsCompact hA2_k := (isCompact_closedBall 0 r₁).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hsmN : ∀ {w : ℂ}, 3 / 8 ≤ ‖w‖ → smNorm' w = ‖w‖ := fun hw => smNorm'_eq_norm hw
  have hsp1 : volume (Metric.sphere (0 : ℂ) r₁) = 0 := MeasureTheory.Measure.addHaar_sphere volume 0 r₁
  have hsp2 : volume (Metric.sphere (0 : ℂ) r₂) = 0 := MeasureTheory.Measure.addHaar_sphere volume 0 r₂
  have hi1 : IntegrableOn (fun w => 4 * hp_sq w + (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) hA2_k volume :=
    ((continuous_const.mul hp_sq_c).add (continuous_const.mul ((continuous_const.sub (hp_cd.continuous.norm.pow 2)).pow 2))).continuousOn.integrableOn_compact (μ := volume) hA2_cpct
  have hi2 : IntegrableOn (fun w => ‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2) hA2_k volume :=
    ((((contDiff_regRet hQ_pos hαn).continuous_fderiv smTop_ne_zero).comp hp_cd.continuous).norm.pow 2 |>.mul hp_sq_c |>.add
      (continuous_const.mul ((continuous_const.sub (((contDiff_regRet hQ_pos hαn).continuous.comp hp_cd.continuous).norm.pow 2)).pow 2))).continuousOn.integrableOn_compact (μ := volume) hA2_cpct
  have hmono : ∫ w in hA2_k, pgDens Q P_t w ≤
      (∫ w in hA2_k, (4 * hp_sq w + (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2)) +
      8 * ∫ w in hA2_k, (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2) := by
    rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul 8)]
    refine setIntegral_mono_ae_restrict ((cont_pgDens hPt_cd).continuousOn.integrableOn_compact (μ := volume) hA2_cpct) (hi1.add (hi2.const_mul 8)) ?_
    refine ((ae_restrict_mem ((isClosed_le continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet)).and
      (ae_restrict_of_ae (show ∀ᵐ w ∂volume, w ∉ Metric.sphere (0 : ℂ) r₁ ∪ Metric.sphere (0 : ℂ) r₂ by
        rw [ae_iff]; exact measure_mono_null (fun w hw => Classical.not_not.mp hw) (measure_union_null hsp1 hsp2)))).mono ?_
    intro w ⟨hw, hns⟩
    have hlo : r₂ < ‖w‖ := lt_of_le_of_ne hw.1 fun h => hns (Or.inr (by simpa [Metric.mem_sphere] using h.symm))
    have hhi : ‖w‖ < r₁ := lt_of_le_of_ne hw.2 fun h => hns (Or.inl (by simpa [Metric.mem_sphere] using h))
    have hev : P_t =ᶠ[𝓝 w] fun z => (mq3S2 t Q z : ℂ) * p_fn z + ((1 - mq3S2 t Q z : ℝ) : ℂ) * regRet Q α (p_fn z) :=
      Filter.eventually_of_mem (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hlo, hhi⟩) fun z hz => by
        have hz' : r₂ < ‖z‖ ∧ ‖z‖ < r₁ := hz
        have hs1 : mq3S1 t Q z = 0 := ramp_zero_of_nonpos (by rw [hsmN (by linarith only [hr_ord.1, hr_ord.2.1, hz'.1])]; exact mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (by dsimp [r₁] at hz'; linarith only [hz'.2]))
        have hu0 : mq3U t Q δ z = 0 := by
          dsimp [mq3U]; rw [ramp_one_of_ge_one (by rw [hsmN (by linarith only [hr_ord.1, hr_ord.2.1, hz'.1]), one_le_div hδ_pos]; dsimp [r₂, r₃] at hz' ⊢; linarith only [hz'.1]), sub_self]
        dsimp [P_t, mq3TestP, p_fn]; rw [hs1, hu0]; simp
    have hmix_g := cgrad_mix_bound hs2_cd hp_cd ((contDiff_regRet hQ_pos hαn).comp hp_cd) (w := w) (ramp_mem_Icc _)
    have hcomp_g := cgrad_comp_bound (contDiff_regRet hQ_pos hαn) hp_cd w
    have hs2_g := ramp_comp_grad_le hCr hQ_pos.le (b := t - 2 / Q) (w := w) (by linarith only [hr_ord.1, hr_ord.2.1, hlo])
    have hdist_sq : ‖regRet Q α (p_fn w) - p_fn w‖ ^ 2 ≤ 4 * (1 - ‖p_fn w‖ ^ 2) ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) (regRet_dist_le hQ hαn (hp1_all w)) 2).trans_eq (by ring)
    have hdist_sq' : ‖p_fn w - regRet Q α (p_fn w)‖ ^ 2 ≤ 4 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
      rw [norm_sub_rev]; exact hdist_sq
    have hmix_p := one_sub_norm_sq_mix_close (s := mq3S2 t Q w) (z₁ := p_fn w) (z₂ := regRet Q α (p_fn w))
      (ramp_mem_Icc _) (hp1_all w) (regRet_norm_le_one hαn _)
    have h2 : 4 * (‖cdx (fun z => regRet Q α (p_fn z)) w‖ ^ 2 + ‖cdy (fun z => regRet Q α (p_fn z)) w‖ ^ 2) ≤
        8 * (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w) := by
      have hnn : 0 ≤ ‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w := by dsimp [hp_sq]; positivity
      calc 4 * (‖cdx (fun z => regRet Q α (p_fn z)) w‖ ^ 2 + ‖cdy (fun z => regRet Q α (p_fn z)) w‖ ^ 2)
          ≤ 4 * (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w) := mul_le_mul_of_nonneg_left hcomp_g (by norm_num)
        _ ≤ 8 * (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w) := by linarith only [hnn]
    have h3 : 4 * (dx (mq3S2 t Q) w ^ 2 + dy (mq3S2 t Q) w ^ 2) * ‖p_fn w - regRet Q α (p_fn w)‖ ^ 2 ≤
        16 * C_r ^ 2 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
      calc 4 * (dx (mq3S2 t Q) w ^ 2 + dy (mq3S2 t Q) w ^ 2) * ‖p_fn w - regRet Q α (p_fn w)‖ ^ 2
          ≤ 4 * (C_r ^ 2 * Q ^ 2) * (4 * (1 - ‖p_fn w‖ ^ 2) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hs2_g (by norm_num)) hdist_sq' (sq_nonneg _) (by positivity)
        _ = 16 * C_r ^ 2 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by ring
    have h4 : Q ^ 2 * (1 - ‖(mq3S2 t Q w : ℂ) * p_fn w + ((1 - mq3S2 t Q w : ℝ) : ℂ) * regRet Q α (p_fn w)‖ ^ 2) ^ 2 ≤
        34 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by
      have hq : (1 - ‖(mq3S2 t Q w : ℂ) * p_fn w + ((1 - mq3S2 t Q w : ℝ) : ℂ) * regRet Q α (p_fn w)‖ ^ 2) ^ 2 ≤
          34 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by linarith only [hmix_p, hdist_sq]
      calc Q ^ 2 * _ ≤ Q ^ 2 * (34 * (1 - ‖p_fn w‖ ^ 2) ^ 2) := mul_le_mul_of_nonneg_left hq (sq_nonneg _)
        _ = 34 * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 := by ring
    have h5 : 0 ≤ Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2 := by positivity
    rw [pgDens_congr_of_eventuallyEq hev]
    dsimp only [Function.comp_def] at hmix_g
    refine (add_le_add hmix_g h4).trans ?_
    dsimp only [hp_sq] at h2 h3 h5 ⊢
    linarith only [h2, h3, h5]
  have hdet : ∫ w in hA2_k, (4 * hp_sq w + (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) ≤ (192 + 256 * C_r ^ 2) * S / Q := by
    have ha1 := (hp_sq_c.continuousOn.integrableOn_compact (μ := volume) hA2_cpct).const_mul 4
    have ha2 : IntegrableOn (fun w => (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) hA2_k volume :=
      ((continuous_const.mul ((continuous_const.sub (hp_cd.continuous.norm.pow 2)).pow 2))).continuousOn.integrableOn_compact (μ := volume) hA2_cpct
    rw [integral_add ha1 ha2, integral_const_mul,
        show ∫ w in hA2_k, (16 * C_r ^ 2 + 34) * Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 =
          (16 * C_r ^ 2 + 34) * ∫ w in hA2_k, Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 by rw [← integral_const_mul]; congr 1; ext w; ring]
    exact mq3_a2_det_alg hQ_pos hS_pos hA2_p hA2_pot
  exact hmono.trans (add_le_add hdet le_rfl)

/-- Core single-step contraction inequality on `closedBall 0 a ⊆ closedBall 0 b` (`1/2 ≤ a < b < 1`). -/
lemma mq3_energy_step {C_r : ℝ} (hCr_pos : 0 < C_r) (hCr : ∀ u, |deriv ramp u| ≤ C_r) :
    ∃ (C₁ c₁ C_add : ℝ), 16 ≤ C₁ ∧ 0 < c₁ ∧ c₁ ≤ 1 / 8 ∧ 0 < C_add ∧
      ∀ {Q a b : ℝ} {Pg : ℂ → ℂ},
        4 ≤ Q → 1 / 2 ≤ a → a < b → b < 1 →
        C₁ * Real.log Q / Q ≤ b - a →
        ContDiff ℝ smTop Pg → (∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖Pg w‖ ≤ 1) →
        ∃ (t : ℝ) (P_t : ℂ → ℂ),
          t ∈ Set.Icc (a + 5 * (b - a) / 8) b ∧
          ContDiff ℝ smTop P_t ∧
          (∀ w ∈ Metric.closedBall (0 : ℂ) 1, ‖P_t w‖ ≤ 1) ∧
          (∀ w, t ≤ ‖w‖ → P_t w = Pg w) ∧
          8 * (∫ w in Metric.closedBall (0 : ℂ) t, pgDens Q P_t w) ≤
            (2 : ℝ)⁻¹ ^ 8 * (∫ w in Metric.closedBall (0 : ℂ) b, pgDens Q Pg w) +
            C_add * Real.log Q ^ 2 / (b - a) := by
  let K_R : ℝ := 3 * C_r * Real.sqrt 2 + 16
  let C_L : ℝ := 128 * K_R ^ 2
  have hCL_pos : 0 < C_L := by positivity
  let C_a12 : ℝ := (32 / 3) * (220 + 272 * C_r ^ 2 + 128 * C_L)
  let C_a3_e : ℝ := (32 / 3) * (64 * C_L)
  let C₁ : ℝ := max 16 (2 ^ 12 * C_a12)
  let c₁ : ℝ := min (1 / 8) (2 ^ 13 * C_a3_e)⁻¹
  have hc₁_pos : 0 < c₁ := lt_min (by norm_num) (by positivity)
  have hC1_16 : 16 ≤ C₁ := le_max_left _ _
  have hlog4 : 1 < Real.log 4 := by
    have h2 : Real.exp 1 < 4 := by linarith only [Real.exp_one_lt_d9]
    exact (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1) h2
  let C_add : ℝ :=
    8 * (220 + 272 * C_r ^ 2 + 128 * C_L + 256 * Real.pi + 64 * C_L * c₁ +
      32 * Real.pi * C_r ^ 2 * C_L / c₁ + 32 * Real.pi) + 1
  refine ⟨C₁, c₁, C_add, hC1_16, hc₁_pos, min_le_left _ _, by positivity, ?_⟩
  intro Q a b Pg hQ ha hab hb hd hPg hPg1
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hlog_gt1 : 1 < Real.log Q := lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) hQ)
  have hlog_pos : 0 < Real.log Q := by linarith only [hlog_gt1]
  set d := b - a
  have hd_pos : 0 < d := sub_pos.mpr hab
  have hd_le1 : d ≤ 1 := by dsimp [d]; linarith only [ha, hb]
  have hd16 : 16 / Q ≤ d :=
    (div_le_div_of_nonneg_right (by nlinarith only [hC1_16, hlog_gt1]) hQ_pos.le).trans hd
  let f : ℝ → ℝ := fun ρ => ∫ θ in (-Real.pi)..Real.pi, pgDens Q Pg (Complex.polarCoord.symm (ρ, θ))
  have hf_cont : Continuous f := cont_polar_int (cont_pgDens hPg)
  have hf_nn : ∀ ρ, 0 ≤ f ρ := fun ρ =>
    intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => pgDens_nonneg _ _ _
  obtain ⟨t, ht, hft, hcol⟩ := mq3_exists_good_radius hQ_pos hd16 hf_cont hf_nn
  have ht_pos : 0 < t := by linarith only [ht.1, ha, hd_pos]
  have ht_lt1 : t < 1 := lt_of_le_of_lt ht.2 hb
  set E_b := ∫ w in Metric.closedBall (0 : ℂ) b, pgDens Q Pg w
  have hI_eb : ∫ s in (a + d / 2)..b, f s ≤ 2 * E_b := by
    have hlo : 1 / 2 ≤ a + d / 2 := by linarith only [ha, hd_pos]
    have h1 : (1 / 2 : ℝ) * ∫ s in (a + d / 2)..b, f s ≤ ∫ s in (a + d / 2)..b, s * f s := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_mono_on (by dsimp [d]; linarith only [hd_pos] : a + d / 2 ≤ b)
        ((hf_cont.intervalIntegrable _ _).const_mul _) ((continuous_id.mul hf_cont).intervalIntegrable _ _)
        fun s hs => mul_le_mul_of_nonneg_right (hlo.trans hs.1) (hf_nn s)
    have h2 : ∫ s in (a + d / 2)..b, s * f s ≤ ∫ s in (0 : ℝ)..b, s * f s := by
      rw [intervalIntegral.integral_of_le (by dsimp [d]; linarith only [hd_pos] : a + d / 2 ≤ b),
          intervalIntegral.integral_of_le (by linarith only [ha, hab] : (0 : ℝ) ≤ b)]
      exact setIntegral_mono_set ((continuous_id.mul hf_cont).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs => mul_nonneg hs.1.le (hf_nn s))
        (Eventually.of_forall fun s hs => ⟨lt_of_lt_of_le (by linarith only [hlo] : 0 < a + d / 2) hs.1.le, hs.2⟩)
    rw [show E_b = ∫ s in (0 : ℝ)..b, s * f s from mq3_polar_ball (by linarith only [ha, hab]) (cont_pgDens hPg)]
    linarith only [h1, h2]
  set S := 1 + (32 / 3) * E_b / d
  have hS_pos : 0 < S := by
    have : 0 ≤ E_b := setIntegral_nonneg measurableSet_closedBall fun _ _ => pgDens_nonneg _ _ _
    positivity
  have hft_S : f t ≤ S := by
    have h1 : (16 / (3 * d)) * ∫ s in (a + d / 2)..b, f s ≤ (32 / 3) * E_b / d :=
      (mul_le_mul_of_nonneg_left hI_eb (by positivity)).trans_eq (by ring)
    linarith only [hft, h1]
  have hcol_S : ∫ s in (t - 1 / Q)..t, f s ≤ S / Q := by
    have h1 : (16 / (3 * d * Q)) * ∫ s in (a + d / 2)..b, f s ≤ (32 / 3) * E_b / d / Q :=
      (mul_le_mul_of_nonneg_left hI_eb (by positivity)).trans_eq (by ring)
    have h2 : S / Q = 1 / Q + (32 / 3) * E_b / d / Q := by dsimp [S]; ring
    linarith only [hcol, h1, h2, show (0 : ℝ) ≤ 1 / Q by positivity]
  let δ : ℝ := c₁ * d / Real.log Q
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : δ ≤ d / 8 := by
    have h1 : c₁ / Real.log Q ≤ 1 / 8 :=
      ((div_le_div_of_nonneg_left hc₁_pos.le one_pos hlog_gt1.le).trans_eq (div_one _)).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
    dsimp [δ]; linarith only [h2, show (c₁ / Real.log Q) * d = c₁ * d / Real.log Q by ring]
  set r₁ := t - 1 / Q; set r₂ := t - 2 / Q; set r₃ := t - 2 / Q - δ
  have hr3_ge : 1 / 2 ≤ r₃ := by
    have hq : 1 / Q ≤ d / 16 := by
      rw [div_le_div_iff₀ hQ_pos (by norm_num : (0 : ℝ) < 16)]
      linarith only [(div_le_iff₀ hQ_pos).mp hd16]
    have h2q : 2 / Q ≤ d / 8 := by rw [show (2 : ℝ) / Q = 2 * (1 / Q) by ring]; linarith only [hq]
    dsimp [r₃]; linarith only [ht.1, h2q, hδ_le, ha, hd_pos]
  have hr_ord : 3 / 8 < r₃ ∧ r₃ < r₂ ∧ r₂ < r₁ ∧ r₁ < t :=
    ⟨by linarith only [hr3_ge], by dsimp [r₃, r₂]; linarith only [hδ_pos],
     by dsimp [r₂, r₁]; rw [show (2 : ℝ) / Q = 2 * (1 / Q) by ring]; linarith only [show (0 : ℝ) < 1 / Q by positivity],
     by dsimp [r₁]; linarith only [show (0 : ℝ) < 1 / Q by positivity]⟩
  have hsmN : ∀ {w : ℂ}, 3 / 8 ≤ ‖w‖ → smNorm' w = ‖w‖ := fun hw => smNorm'_eq_norm hw
  have hmatch : ∀ α w, t ≤ ‖w‖ → mq3TestP Pg t Q δ α w = Pg w := fun α w hw => by
    have hs1 : mq3S1 t Q w = 1 := ramp_one_of_ge_one (by
      rw [hsmN (by linarith only [hr_ord.1, hr_ord.2.1, hr_ord.2.2.1, hr_ord.2.2.2, hw])]
      have hsub := mul_le_mul_of_nonneg_left (show 1 / Q ≤ ‖w‖ - (t - 1 / Q) by linarith only [hw]) hQ_pos.le
      rw [show Q * (1 / Q) = 1 by field_simp [hQ_pos.ne']] at hsub
      exact hsub)
    dsimp [mq3TestP]; rw [hs1]; simp
  have hP_norm : ∀ α ∈ Metric.closedBall (0 : ℂ) (1 / 4), ∀ w ∈ Metric.closedBall (0 : ℂ) 1,
      ‖mq3TestP Pg t Q δ α w‖ ≤ 1 := fun α hα w hw => by
    have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
    have hp1 : ‖Pg (smProj t w)‖ ≤ 1 := hPg1 _ (by simpa [Metric.mem_closedBall] using (smProj_norm_le ht_pos.le w).trans ht_lt1.le)
    have hu_m : mq3U t Q δ w ∈ Set.Icc (0 : ℝ) 1 := by
      have := ramp_mem_Icc ((smNorm' w - r₃) / δ); dsimp [mq3U]; exact ⟨by linarith only [this.2], by linarith only [this.1]⟩
    exact mix_norm_le_one (ramp_mem_Icc _) (hPg1 w hw) (mix_norm_le_one (ramp_mem_Icc _) hp1 (regRet_norm_le_one hαn _))
  -- Common smoothness helpers.
  have hs1_cd : ContDiff ℝ smTop (mq3S1 t Q) := contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hs2_cd : ContDiff ℝ smTop (mq3S2 t Q) := contDiff_ramp.comp (contDiff_const.mul (contDiff_smNorm'.sub contDiff_const))
  have hu_cd : ContDiff ℝ smTop (mq3U t Q δ) := contDiff_const.sub (contDiff_ramp.comp ((contDiff_smNorm'.sub contDiff_const).div_const δ))
  let p_fn : ℂ → ℂ := fun w => Pg (smProj t w)
  have hp_cd : ContDiff ℝ smTop p_fn := hPg.comp (contDiff_smProj t)
  have hp1_all : ∀ w, ‖p_fn w‖ ≤ 1 := fun w =>
    hPg1 _ (by simpa [Metric.mem_closedBall] using (smProj_norm_le ht_pos.le w).trans ht_lt1.le)
  let q_fn : ℂ → ℂ := fun w => ((1 - mq3U t Q δ w : ℝ) : ℂ) * p_fn w + (mq3U t Q δ w : ℂ)
  have hq_cd : ContDiff ℝ smTop q_fn :=
    ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hu_cd)).mul hp_cd).add (Complex.ofRealCLM.contDiff.comp hu_cd)
  have hq1_all : ∀ w, ‖q_fn w‖ ≤ 1 := fun w => by
    have := ramp_mem_Icc ((smNorm' w - r₃) / δ)
    have hu_m : 1 - mq3U t Q δ w ∈ Set.Icc (0 : ℝ) 1 := by dsimp [mq3U]; exact ⟨by linarith only [this.1], by linarith only [this.2]⟩
    simpa [q_fn] using mix_norm_le_one hu_m (hp1_all w) (by simp : ‖(1 : ℂ)‖ ≤ 1)
  -- Annulus 1: `[r₁, t]` (independent of `α`).
  let A1 : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ ≤ t}
  let A2 : Set ℂ := {w : ℂ | r₂ < ‖w‖ ∧ ‖w‖ ≤ r₁}
  let A3 : Set ℂ := {w : ℂ | r₃ < ‖w‖ ∧ ‖w‖ ≤ r₂}
  have hA1_bd : ∀ α ∈ Metric.closedBall (0 : ℂ) (1 / 4),
      ∫ w in A1, pgDens Q (mq3TestP Pg t Q δ α) w ≤ (28 + 16 * C_r ^ 2) * S / Q := fun α hα =>
    mq3_a1_bound hQ_pos hCr hPg hPg1 ht_pos ht_lt1 hr3_ge hr_ord hS_pos hft_S hcol_S hα
  -- Annulus 2 and 3 compact sets + dominating `G(α)` for pigeonhole.
  let B : Set ℂ := Metric.closedBall (0 : ℂ) (1 / 4)
  have hB : IsCompact B := isCompact_closedBall 0 (1 / 4)
  let hp_sq : ℂ → ℝ := fun w => ‖cdx p_fn w‖ ^ 2 + ‖cdy p_fn w‖ ^ 2
  have hp_sq_c : Continuous hp_sq := ((contDiff_cdx hp_cd).continuous.norm.pow 2).add ((contDiff_cdy hp_cd).continuous.norm.pow 2)
  have h_ann_p : ∀ (s₁ s₂ : ℝ), r₃ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ t →
      (∫ w in {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}, hp_sq w) ≤ 16 * (s₂ - s₁) * S ∧
      (volume {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}).toReal ≤ 2 * Real.pi * (s₂ - s₁) := fun s₁ s₂ hs1 hs12 hs2t => by
    let Ak : Set ℂ := {w : ℂ | s₁ ≤ ‖w‖ ∧ ‖w‖ ≤ s₂}
    let Ao : Set ℂ := {w : ℂ | s₁ < ‖w‖ ∧ ‖w‖ ≤ s₂}
    have hae : (Ao : Set ℂ) =ᵐ[volume] Ak := by
      have hsub : Ao ⊆ Ak := fun w hw => ⟨hw.1.le, hw.2⟩
      have hd : Ak \ Ao ⊆ Metric.sphere (0 : ℂ) s₁ := fun w hw => by
        simpa [Metric.mem_sphere] using le_antisymm (not_lt.mp fun h => hw.2 ⟨h, hw.1.2⟩) hw.1.1
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 s₁)⟩
    constructor
    · rw [setIntegral_congr_set hae.symm, mq3_polar_annulus (by linarith only [hr3_ge, hs1]) hs12 hp_sq_c]
      have hci : Continuous (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, hp_sq (Complex.polarCoord.symm (ρ, θ))) :=
        continuous_id.mul (cont_polar_int hp_sq_c)
      refine (intervalIntegral.integral_mono_on (g := fun _ => 16 * S) hs12 (hci.intervalIntegrable _ _) intervalIntegrable_const fun ρ hρ => by
        have hρ_pos : 0 < ρ := by linarith only [hr3_ge, hs1, hρ.1]
        have hhalf : 1 / 2 ≤ ρ := by linarith only [hr3_ge, hs1, hρ.1]
        have htr2 : (t / ρ) ^ 2 ≤ 4 :=
          (pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hρ_pos).mpr (show t ≤ 2 * ρ by linarith only [hhalf, ht_lt1])) 2).trans_eq (by norm_num)
        have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
          ((hp_sq_c.comp (polar_symm_cont.comp ((continuous_const (y := ρ)).prodMk continuous_id))).intervalIntegrable _ _)
          (((cont_pgDens hPg).comp (polar_symm_cont.comp ((continuous_const (y := t)).prodMk continuous_id))).const_mul 4 |>.intervalIntegrable _ _)
          fun θ _ => by
            have hgd_le : ‖cdx Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 + ‖cdy Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2 ≤
                pgDens Q Pg (Complex.polarCoord.symm (t, θ)) := by
              dsimp only [pgDens]; linarith only [mul_nonneg (sq_nonneg Q) (sq_nonneg (1 - ‖Pg (Complex.polarCoord.symm (t, θ))‖ ^ 2))]
            have hpg := mq3_p_grad_polar hPg ht_pos (ρ := ρ) (θ := θ) (by linarith only [hr3_ge, hs1, hρ.1])
            exact hpg.trans (mul_le_mul htr2 hgd_le (by positivity) (by norm_num))
        rw [intervalIntegral.integral_const_mul] at hθ
        have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, hp_sq (Complex.polarCoord.symm (ρ, θ)) :=
          intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => by dsimp [hp_sq]; positivity
        calc ρ * _ ≤ 1 * (4 * f t) := mul_le_mul (hρ.2.trans (hs2t.trans ht_lt1.le)) hθ hnn zero_le_one
          _ ≤ 16 * S := by linarith only [hft_S, hf_nn t]).trans_eq
        (by rw [intervalIntegral.integral_const, smul_eq_mul]; ring)
    · have heq : (volume Ak).toReal = Real.pi * (s₂ ^ 2 - s₁ ^ 2) := by
        have hnn_area : 0 ≤ Real.pi * (s₂ ^ 2 - s₁ ^ 2) :=
          mul_nonneg Real.pi_pos.le (by nlinarith only [hr3_ge, hs1, hs12])
        rw [show volume Ak = volume Ao from measure_congr hae.symm]
        have hpol := mq3_polar_annulus (by linarith only [hr3_ge, hs1]) hs12 (f := fun _ => (1 : ℝ)) continuous_const
        have hl : ∫ _w in Ao, (1 : ℝ) = (volume Ao).toReal := by rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real]
        have hr : ∫ ρ in s₁..s₂, ρ * ∫ _θ in (-Real.pi)..Real.pi, (1 : ℝ) = Real.pi * (s₂ ^ 2 - s₁ ^ 2) := by
          simp_rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
          rw [show (fun ρ : ℝ => ρ * (Real.pi - -Real.pi)) = fun ρ => (2 * Real.pi) * ρ from funext fun ρ => by ring,
              intervalIntegral.integral_const_mul, integral_id]; ring
        rw [hl, hr] at hpol; exact hpol
      rw [heq]; have hsum : s₂ + s₁ ≤ 2 := by linarith only [hs12, hs2t, ht_lt1]
      have hfac : s₂ ^ 2 - s₁ ^ 2 = (s₂ - s₁) * (s₂ + s₁) := by ring
      rw [hfac]
      calc Real.pi * ((s₂ - s₁) * (s₂ + s₁)) ≤ Real.pi * ((s₂ - s₁) * 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hs12)) Real.pi_pos.le
        _ = 2 * Real.pi * (s₂ - s₁) := by ring
  let hA2_k : Set ℂ := {w : ℂ | r₂ ≤ ‖w‖ ∧ ‖w‖ ≤ r₁}
  let hA3_k : Set ℂ := {w : ℂ | r₃ ≤ ‖w‖ ∧ ‖w‖ ≤ r₂}
  have hA2_cpct : IsCompact hA2_k := (isCompact_closedBall 0 r₁).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hA3_cpct : IsCompact hA3_k := (isCompact_closedBall 0 r₂).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    fun w hw => by simpa [Metric.mem_closedBall] using hw.2
  have hlen2 : r₁ - r₂ = 1 / Q := by dsimp [r₁, r₂]; ring
  have hlen3 : r₂ - r₃ = δ := by dsimp [r₂, r₃]; ring
  obtain ⟨hA2_p, hA2_v⟩ := h_ann_p r₂ r₁ hr_ord.2.1.le hr_ord.2.2.1.le hr_ord.2.2.2.le
  obtain ⟨hA3_p, hA3_v⟩ := h_ann_p r₃ r₂ le_rfl hr_ord.2.1.le (hr_ord.2.2.1.le.trans hr_ord.2.2.2.le)
  rw [hlen2] at hA2_p hA2_v; rw [hlen3] at hA3_p hA3_v
  have hA2_pot : ∫ w in hA2_k, Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2 ≤ S / Q := by
    have hae : (A2 : Set ℂ) =ᵐ[volume] hA2_k := by
      have hsub : A2 ⊆ hA2_k := fun w hw => ⟨hw.1.le, hw.2⟩
      have hd : hA2_k \ A2 ⊆ Metric.sphere (0 : ℂ) r₂ := fun w hw => by
        simpa [Metric.mem_sphere] using le_antisymm (not_lt.mp fun h => hw.2 ⟨h, hw.1.2⟩) hw.1.1
      exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty],
        measure_mono_null hd (MeasureTheory.Measure.addHaar_sphere volume 0 r₂)⟩
    have hpot_c : Continuous (fun w : ℂ => Q ^ 2 * (1 - ‖p_fn w‖ ^ 2) ^ 2) :=
      continuous_const.mul ((continuous_const.sub (hp_cd.continuous.norm.pow 2)).pow 2)
    rw [setIntegral_congr_set hae.symm, mq3_polar_annulus (by linarith only [hr_ord.1, hr_ord.2.1]) hr_ord.2.2.1.le hpot_c]
    have hci : Continuous (fun ρ => ρ * ∫ θ in (-Real.pi)..Real.pi, Q ^ 2 * (1 - ‖p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2) :=
      continuous_id.mul (cont_polar_int hpot_c)
    refine (intervalIntegral.integral_mono_on hr_ord.2.2.1.le (hci.intervalIntegrable _ _) intervalIntegrable_const fun ρ hρ => by
      have hρ_pos : 0 < ρ := lt_of_lt_of_le (by linarith only [hr_ord.1, hr_ord.2.1]) hρ.1
      have hθ := intervalIntegral.integral_mono_on (μ := volume) (by linarith only [Real.pi_pos] : -Real.pi ≤ Real.pi)
        (f := fun θ => Q ^ 2 * (1 - ‖p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2)
        (g := fun θ => pgDens Q Pg (Complex.polarCoord.symm (t, θ)))
        ((hpot_c.comp (polar_symm_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        (((cont_pgDens hPg).comp (polar_symm_cont.comp (continuous_const.prodMk continuous_id))).intervalIntegrable _ _)
        fun θ _ => by
          have hsp_eq : p_fn (Complex.polarCoord.symm (ρ, θ)) = Pg (Complex.polarCoord.symm (t, θ)) := by
            have hns : ‖Complex.polarCoord.symm (ρ, θ)‖ = ρ := by simp [Complex.polarCoord_symm_apply, abs_of_pos hρ_pos]
            dsimp [p_fn, smProj]; congr 1
            rw [hsmN (by linarith only [hr_ord.1, hr_ord.2.1, hρ.1, hns]), hns, Complex.polarCoord_symm_apply,
                Complex.polarCoord_symm_apply]
            dsimp only
            rw [← mul_assoc, Complex.ofReal_div, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hρ_pos.ne')]
          rw [hsp_eq]; dsimp only [pgDens]; linarith only [sq_nonneg ‖cdx Pg (Complex.polarCoord.symm (t, θ))‖, sq_nonneg ‖cdy Pg (Complex.polarCoord.symm (t, θ))‖]
      have hnn : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, Q ^ 2 * (1 - ‖p_fn (Complex.polarCoord.symm (ρ, θ))‖ ^ 2) ^ 2 :=
        intervalIntegral.integral_nonneg (by linarith only [Real.pi_pos]) fun _ _ => by positivity
      calc ρ * _ ≤ 1 * f t := mul_le_mul (hρ.2.trans (hr_ord.2.2.2.le.trans ht_lt1.le)) hθ hnn zero_le_one
        _ ≤ S := by linarith only [hft_S]).trans_eq (by rw [intervalIntegral.integral_const, smul_eq_mul, hlen2]; ring)
  let hq_bd : ℂ → ℝ := fun w => 4 * hp_sq w + 16 * C_r ^ 2 / δ ^ 2
  have hq_bd_c : Continuous hq_bd := (continuous_const.mul hp_sq_c).add continuous_const
  let G2 : ℂ → ℝ := fun α => 8 * ∫ w in hA2_k, (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2)
  let G3 : ℂ → ℝ := fun α => ∫ w in hA3_k, (‖fderiv ℝ (regRet Q α) (q_fn w)‖ ^ 2 * hq_bd w + Q ^ 2 * (1 - ‖regRet Q α (q_fn w)‖ ^ 2) ^ 2)
  have hG2_i : IntegrableOn G2 B := by
    let F : ℂ × ℂ → ℝ := fun p => ‖fderiv ℝ (regRet Q p.1) (p_fn p.2)‖ ^ 2 * hp_sq p.2 + Q ^ 2 * (1 - ‖regRet Q p.1 (p_fn p.2)‖ ^ 2) ^ 2
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, p_fn p.2)) (B ×ˢ hA2_k) (B ×ˢ Set.univ) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hFc : ContinuousOn F (B ×ˢ hA2_k) :=
      (((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_fst.prodMk (hp_cd.continuous.comp continuous_snd)).continuousOn hmap).mul
        (hp_sq_c.comp continuous_snd).continuousOn).add
      (continuousOn_const.mul ((continuousOn_const.sub
        (((contOn_regRet_joint hQ_pos).comp (continuous_fst.prodMk (hp_cd.continuous.comp continuous_snd)).continuousOn hmap).norm.pow 2)).pow 2))
    exact (show Integrable F ((volume.restrict B).prod (volume.restrict hA2_k)) by
      rw [Measure.prod_restrict]; exact hFc.integrableOn_compact (hB.prod hA2_cpct)).integral_prod_left.const_mul 8
  have hG3_i : IntegrableOn G3 B := by
    let F : ℂ × ℂ → ℝ := fun p => ‖fderiv ℝ (regRet Q p.1) (q_fn p.2)‖ ^ 2 * hq_bd p.2 + Q ^ 2 * (1 - ‖regRet Q p.1 (q_fn p.2)‖ ^ 2) ^ 2
    have hmap : Set.MapsTo (fun p : ℂ × ℂ => (p.1, q_fn p.2)) (B ×ˢ hA3_k) (B ×ˢ Set.univ) := fun p hp => ⟨hp.1, Set.mem_univ _⟩
    have hFc : ContinuousOn F (B ×ˢ hA3_k) :=
      (((contOn_norm_fderiv_regRet hQ_pos).comp (continuous_fst.prodMk (hq_cd.continuous.comp continuous_snd)).continuousOn hmap).mul
        (hq_bd_c.comp continuous_snd).continuousOn).add
      (continuousOn_const.mul ((continuousOn_const.sub
        (((contOn_regRet_joint hQ_pos).comp (continuous_fst.prodMk (hq_cd.continuous.comp continuous_snd)).continuousOn hmap).norm.pow 2)).pow 2))
    exact (show Integrable F ((volume.restrict B).prod (volume.restrict hA3_k)) by
      rw [Measure.prod_restrict]; exact hFc.integrableOn_compact (hB.prod hA3_cpct)).integral_prod_left
  have hG2_ub : ∫ α in B, G2 α ≤
      8 * (K_R ^ 2 * (8 * Real.pi * Real.log Q) * (16 * (1 / Q) * S) + Real.pi * (2 * Real.pi * (1 / Q))) := by
    rw [show ∫ α in B, G2 α = 8 * ∫ α in B, ∫ w in hA2_k,
      (‖fderiv ℝ (regRet Q α) (p_fn w)‖ ^ 2 * hp_sq w + Q ^ 2 * (1 - ‖regRet Q α (p_fn w)‖ ^ 2) ^ 2) from integral_const_mul 8 _]
    exact mul_le_mul_of_nonneg_left
      ((int_avg_swap_le hA2_cpct hQ hCr hp_cd (fun w _ => hp1_all w) hp_sq_c (fun _ _ => by dsimp [hp_sq]; positivity)).trans
        (add_le_add (mul_le_mul_of_nonneg_left hA2_p (by positivity)) (mul_le_mul_of_nonneg_left hA2_v Real.pi_pos.le)))
      (by norm_num)
  have hG3_ub : ∫ α in B, G3 α ≤
      K_R ^ 2 * (8 * Real.pi * Real.log Q) * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + Real.pi * (2 * Real.pi * δ) := by
    have hq_int : ∫ w in hA3_k, hq_bd w ≤ 64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ := by
      have hi1 : IntegrableOn (fun w => 4 * hp_sq w) hA3_k volume :=
        (hp_sq_c.continuousOn.integrableOn_compact (μ := volume) hA3_cpct).const_mul 4
      have hi2 : IntegrableOn (fun _ : ℂ => 16 * C_r ^ 2 / δ ^ 2) hA3_k volume :=
        integrableOn_const (hs := (hA3_cpct.measure_lt_top (μ := volume)).ne)
      rw [show ∫ w in hA3_k, hq_bd w = 4 * (∫ w in hA3_k, hp_sq w) + (volume hA3_k).toReal * (16 * C_r ^ 2 / δ ^ 2) by
        dsimp [hq_bd]; rw [integral_add hi1 hi2, integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real]]
      have h1 : 4 * (∫ w in hA3_k, hp_sq w) ≤ 64 * δ * S := by linarith only [hA3_p]
      have h2 : (volume hA3_k).toReal * (16 * C_r ^ 2 / δ ^ 2) ≤ 32 * Real.pi * C_r ^ 2 / δ :=
        (mul_le_mul_of_nonneg_right hA3_v (by positivity)).trans_eq (by field_simp [hδ_pos.ne']; ring)
      linarith only [h1, h2]
    exact (int_avg_swap_le hA3_cpct hQ hCr hq_cd (fun w _ => hq1_all w) hq_bd_c (fun _ _ => by dsimp [hq_bd, hp_sq]; positivity)).trans
      (add_le_add (mul_le_mul_of_nonneg_left hq_int (by positivity)) (mul_le_mul_of_nonneg_left hA3_v Real.pi_pos.le))
  have hG_sum_ub : ∫ α in B, (G2 α + G3 α) ≤
      8 * (K_R ^ 2 * (8 * Real.pi * Real.log Q) * (16 * (1 / Q) * S) + Real.pi * (2 * Real.pi * (1 / Q))) +
      (K_R ^ 2 * (8 * Real.pi * Real.log Q) * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + Real.pi * (2 * Real.pi * δ)) := by
    rw [integral_add hG2_i hG3_i]; exact add_le_add hG2_ub hG3_ub
  obtain ⟨α, hα, hα_le⟩ := mq3_exists_le_avg (F := fun α => G2 α + G3 α) (hG2_i.add hG3_i) hG_sum_ub
  have hαn : ‖α‖ ≤ 1 / 4 := by simpa [Metric.mem_closedBall] using hα
  let P_t := mq3TestP Pg t Q δ α
  have hPt_cd : ContDiff ℝ smTop P_t := contDiff_mq3TestP hPg hQ_pos hαn
  -- Pointwise bounds for `P_t` on `ball 0 r₃`, `hA2_k`, and `hA3_k`.
  have hI0 : ∫ w in Metric.closedBall (0 : ℂ) r₃, pgDens Q P_t w = 0 := by
    have hsp : volume (Metric.sphere (0 : ℂ) r₃) = 0 := MeasureTheory.Measure.addHaar_sphere volume 0 r₃
    have hzero : ∀ᵐ w ∂(volume.restrict (Metric.closedBall (0 : ℂ) r₃)), pgDens Q P_t w = 0 :=
      ((ae_restrict_mem measurableSet_closedBall).and
        (ae_restrict_of_ae (show ∀ᵐ w ∂volume, w ∉ Metric.sphere (0 : ℂ) r₃ by
          rw [ae_iff]; exact measure_mono_null (fun w hw => by simpa [Classical.not_not] using hw) hsp))).mono fun w ⟨hw, hns⟩ => by
          have hlt : ‖w‖ < r₃ := lt_of_le_of_ne (by simpa [Metric.mem_closedBall] using hw)
            (fun h => hns (by simpa [Metric.mem_sphere] using h))
          have hev : P_t =ᶠ[𝓝 w] fun _ => 1 :=
            Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (show w ∈ Metric.ball (0 : ℂ) r₃ by
              simpa [Metric.mem_ball] using hlt)) fun z hz => by
              have hzn : ‖z‖ < r₃ := by simpa [Metric.mem_ball] using hz
              have hsn_le : smNorm' z ≤ r₃ := by
                by_cases h38 : ‖z‖ ≤ 3 / 8
                · exact (smNorm'_lt_half h38).le.trans hr3_ge
                · rw [hsmN (not_le.mp h38).le]; exact hzn.le
              have hs1 : mq3S1 t Q z = 0 := ramp_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (by linarith only [hsn_le, hr_ord.2.1, hr_ord.2.2.1, hr_ord.2.2.2]))
              have hs2 : mq3S2 t Q z = 0 := ramp_zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (by linarith only [hsn_le, hr_ord.2.1, hr_ord.2.2.1]))
              have hu1 : mq3U t Q δ z = 1 := by
                dsimp [mq3U]; rw [ramp_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hsn_le]) hδ_pos.le), sub_zero]
              dsimp [P_t, mq3TestP]; rw [hs1, hs2, hu1]; simpa using regRet_one hQ hαn
          have htx_eq : (fun s : ℝ => P_t (w + (s : ℂ))) =ᶠ[𝓝 0] fun _ => 1 := hev.comp_tendsto (tendsto_add_ofReal w)
          have hty_eq : (fun s : ℝ => P_t (w + Complex.I * (s : ℂ))) =ᶠ[𝓝 0] fun _ => 1 := hev.comp_tendsto (tendsto_add_I_ofReal w)
          dsimp [pgDens, cdx, cdy]
          rw [htx_eq.deriv_eq, hty_eq.deriv_eq, hev.eq_of_nhds]
          simp
    exact integral_eq_zero_of_ae hzero
  have hI2 : ∫ w in hA2_k, pgDens Q P_t w ≤ (192 + 256 * C_r ^ 2) * S / Q + G2 α :=
    mq3_a2_i2_bound hQ hQ_pos hCr hδ_pos hPg hPg1 ht_pos ht_lt1 hS_pos hαn hr_ord hA2_p hA2_pot
  have hI3 : ∫ w in hA3_k, pgDens Q P_t w ≤ G3 α := by
    have hsp2 : volume (Metric.sphere (0 : ℂ) r₂) = 0 := MeasureTheory.Measure.addHaar_sphere volume 0 r₂
    have hsp3 : volume (Metric.sphere (0 : ℂ) r₃) = 0 := MeasureTheory.Measure.addHaar_sphere volume 0 r₃
    refine setIntegral_mono_ae_restrict ((cont_pgDens hPt_cd).continuousOn.integrableOn_compact (μ := volume) hA3_cpct)
      (((((contDiff_regRet hQ_pos hαn).continuous_fderiv smTop_ne_zero).comp hq_cd.continuous).norm.pow 2 |>.mul hq_bd_c |>.add
        (continuous_const.mul ((continuous_const.sub (((contDiff_regRet hQ_pos hαn).continuous.comp hq_cd.continuous).norm.pow 2)).pow 2))).continuousOn.integrableOn_compact (μ := volume) hA3_cpct) ?_
    have hae_ns : ∀ᵐ w ∂volume, w ∉ Metric.sphere (0 : ℂ) r₂ ∪ Metric.sphere (0 : ℂ) r₃ := by
      rw [ae_iff]; exact measure_mono_null (fun w hw => by by_contra h; exact hw h) (measure_union_null hsp2 hsp3)
    refine ((ae_restrict_mem ((isClosed_le continuous_const continuous_norm).measurableSet.inter (isClosed_le continuous_norm continuous_const).measurableSet)).and
      (ae_restrict_of_ae hae_ns)).mono ?_
    intro w ⟨hw, hns⟩
    have hlo : r₃ < ‖w‖ := lt_of_le_of_ne hw.1 fun h => hns (Or.inr (by simpa [Metric.mem_sphere] using h.symm))
    have hhi : ‖w‖ < r₂ := lt_of_le_of_ne hw.2 fun h => hns (Or.inl (by simpa [Metric.mem_sphere] using h))
    have hev : P_t =ᶠ[𝓝 w] fun z => regRet Q α (q_fn z) :=
      Filter.eventually_of_mem (((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)).mem_nhds ⟨hlo, hhi⟩) fun z hz => by
        have h38 : 3 / 8 ≤ ‖z‖ := (hr_ord.1.trans hz.1).le
        have hsr2 : ‖z‖ ≤ r₂ := hz.2.le
        have hs1_arg : Q * (smNorm' z - (t - 1 / Q)) ≤ 0 := by
          rw [hsmN h38]; exact mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (sub_nonpos.mpr (hsr2.trans hr_ord.2.2.1.le))
        have hs2_arg : Q * (smNorm' z - (t - 2 / Q)) ≤ 0 := by
          rw [hsmN h38]; exact mul_nonpos_of_nonneg_of_nonpos hQ_pos.le (sub_nonpos.mpr hsr2)
        have hs1 : mq3S1 t Q z = 0 := ramp_zero_of_nonpos hs1_arg
        have hs2 : mq3S2 t Q z = 0 := ramp_zero_of_nonpos hs2_arg
        dsimp [P_t, mq3TestP, q_fn, p_fn]; rw [hs1, hs2]; simp
    have htx : Tendsto (fun s : ℝ => w + (s : ℂ)) (𝓝 0) (𝓝 w) := tendsto_add_ofReal w
    have hty : Tendsto (fun s : ℝ => w + Complex.I * (s : ℂ)) (𝓝 0) (𝓝 w) := tendsto_add_I_ofReal w
    have hcomp_g := cgrad_comp_bound (contDiff_regRet hQ_pos hαn) hq_cd w
    have hq_g : ‖cdx q_fn w‖ ^ 2 + ‖cdy q_fn w‖ ^ 2 ≤ hq_bd w :=
      mq3_a3_q_grad_bd hCr hδ_pos hp_cd (hp1_all w) (hr_ord.1.trans hlo)
    rw [pgDens_congr_of_eventuallyEq hev]
    exact add_le_add (hcomp_g.trans (mul_le_mul_of_nonneg_left hq_g (sq_nonneg _))) le_rfl
  -- Combine all 4 pieces on `closedBall 0 t`!
  have htot_eq : ∫ w in Metric.closedBall (0 : ℂ) t, pgDens Q P_t w ≤
      (∫ w in Metric.closedBall (0 : ℂ) r₃, pgDens Q P_t w) +
      (∫ w in hA3_k, pgDens Q P_t w) + (∫ w in hA2_k, pgDens Q P_t w) + (∫ w in A1, pgDens Q P_t w) :=
    mq3_closedBall_split (cont_pgDens hPt_cd) (fun _ => pgDens_nonneg _ _ _) hr_ord.2.1.le hr_ord.2.2.1.le hr_ord.2.2.2.le
  have hsum_bd : ∫ w in Metric.closedBall (0 : ℂ) t, pgDens Q P_t w ≤
      (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q + 256 * Real.pi / Q +
      C_L * Real.log Q * (64 * δ * S + 32 * Real.pi * C_r ^ 2 / δ) + 32 * Real.pi * δ := by
    have h1 := hA1_bd α hα
    have h2 := hα_le
    rw [mq3_avg_simp (K_R := K_R) (C_L := C_L) rfl hQ_pos hδ_pos] at h2
    have hlin : (192 + 256 * C_r ^ 2) * S / Q + (28 + 16 * C_r ^ 2) * S / Q + 128 * C_L * Real.log Q * S / Q =
        (220 + 272 * C_r ^ 2 + 128 * C_L * Real.log Q) * S / Q := by ring
    linarith only [htot_eq, hI0, hI3, hI2, h1, h2, hlin]
  -- Finish contraction algebra!
  refine ⟨t, P_t, ht, hPt_cd, hP_norm α hα, hmatch α, ?_⟩
  have hS_l : S * Real.log Q ≤ Real.log Q + (32 / 3) * (E_b * Real.log Q / d) := by
    have : S * Real.log Q = Real.log Q + (32 / 3) * (E_b * Real.log Q / d) := by dsimp [S]; ring
    linarith only [this]
  exact mq3_energy_step_alg hCr_pos hCL_pos rfl rfl rfl rfl rfl hQ hlog_gt1 hd hd_pos hd_le1
    (setIntegral_nonneg measurableSet_closedBall fun _ _ => pgDens_nonneg _ _ _) rfl rfl hδ_le hsum_bd

end GeoMovingDisc
