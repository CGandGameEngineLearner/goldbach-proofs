import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1Branch

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators ENNReal

namespace GeoMV1

open GeoFreeBdy

/-! ### Elementary polygonal winding number via `arctan` -/

/-- Closed line segment between `a` and `b` in `ℂ`. -/
def closedSeg (a b : ℂ) : Set ℂ :=
  {z : ℂ | ∃ t ∈ Set.Icc (0 : ℝ) 1, z = a + (t : ℂ) * (b - a)}

lemma isCompact_closedSeg (a b : ℂ) : IsCompact (closedSeg a b) := by
  have heq : closedSeg a b = (fun t : ℝ => a + (t : ℂ) * (b - a)) '' Set.Icc 0 1 := by
    ext z; simp [closedSeg, eq_comm]
  rw [heq]
  exact isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))

/-- Signed angle change along the directed segment from `a` to `b` viewed from `z`. -/
noncomputable def segAng (a b z : ℂ) : ℝ :=
  if a = b then 0
  else ∫ t in (0 : ℝ)..1, ((b - a) / (a + (t : ℂ) * (b - a) - z)).im

lemma segAng_eq_arctan {a b z : ℂ} (hab : a ≠ b) (hnot : z ∉ closedSeg a b) :
    let d := b - a
    let u := ((a - z) / d).re
    let v := ((a - z) / d).im
    (v ≠ 0 → segAng a b z = Real.arctan (u / v) - Real.arctan ((u + 1) / v)) ∧
    (0 < u → segAng a b z = Real.arctan (v / (u + 1)) - Real.arctan (v / u)) ∧
    (u < -1 → segAng a b z = Real.arctan (v / (u + 1)) - Real.arctan (v / u)) := by
  intro d u v
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  have hden_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, (u + t) ^ 2 + v ^ 2 ≠ 0 := fun t ht h0 => by
    have h1 : u + t = 0 := by nlinarith [sq_nonneg (u + t), sq_nonneg v]
    have h2 : v = 0 := by nlinarith [sq_nonneg (u + t), sq_nonneg v]
    have hc : (a - z) / d + (t : ℂ) = 0 := by
      apply Complex.ext <;> simp [u, v, h1, h2]
    have hz_eq : z = a + (t : ℂ) * d := by
      have hmul := congrArg (· * d) hc
      rw [zero_mul, add_mul, div_mul_cancel₀ _ hd] at hmul
      linear_combination -hmul
    exact hnot ⟨t, ht, hz_eq⟩
  have hint_eq : segAng a b z = ∫ t in (0 : ℝ)..1, -v / ((u + t) ^ 2 + v ^ 2) := by
    unfold segAng; rw [ite_eq_right hab]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hrew : (b - a) / (a + (t : ℂ) * (b - a) - z) = ((a - z) / d + (t : ℂ))⁻¹ := by
      change d / (a + (t : ℂ) * d - z) = _
      rw [show a + (t : ℂ) * d - z = ((a - z) / d + (t : ℂ)) * d by
        rw [add_mul, div_mul_cancel₀ _ hd]; ring]
      field_simp [hd]
    rw [hrew, Complex.inv_im, Complex.normSq_apply]
    simp [u, v, sq]
  have hcont_int : ContinuousOn (fun t : ℝ => -v / ((u + t) ^ 2 + v ^ 2)) (Set.Icc 0 1) :=
    continuousOn_const.div
      (((continuous_const.add continuous_id).pow 2).add continuous_const).continuousOn hden_nz
  refine ⟨fun hv => ?_, fun hu => ?_, fun hu => ?_⟩
  · rw [hint_eq]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => -Real.arctan ((u + s) / v)) (-v / ((u + t) ^ 2 + v ^ 2)) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => (u + s) / v) (1 / v) t :=
        ((hasDerivAt_id t).const_add u).div_const v
      refine ((Real.hasDerivAt_arctan _).comp t h1).neg.congr_deriv ?_
      have hns : (u + t) ^ 2 + v ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hv]
      field_simp [hv, hns]; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont_int.intervalIntegrable_of_Icc zero_le_one)
    simpa [sub_eq_add_neg, add_comm] using hftc
  · rw [hint_eq]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.arctan (v / (u + s))) (-v / ((u + t) ^ 2 + v ^ 2)) t := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hpos : 0 < u + t := by linarith [ht.1]
      have h1 : HasDerivAt (fun s : ℝ => v / (u + s)) (-v / (u + t) ^ 2) t := by
        have h := (hasDerivAt_const t v).div ((hasDerivAt_id t).const_add u) hpos.ne'
        exact h.congr_deriv (by dsimp only [id]; ring)
      refine ((Real.hasDerivAt_arctan _).comp t h1).congr_deriv ?_
      have hns : (u + t) ^ 2 + v ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos hpos]
      field_simp [hpos.ne', hns]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont_int.intervalIntegrable_of_Icc zero_le_one)
    simpa using hftc
  · rw [hint_eq]
    have hder : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => Real.arctan (v / (u + s))) (-v / ((u + t) ^ 2 + v ^ 2)) t := by
      intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
      have hneg : u + t < 0 := by linarith [ht.2]
      have h1 : HasDerivAt (fun s : ℝ => v / (u + s)) (-v / (u + t) ^ 2) t := by
        have h := (hasDerivAt_const t v).div ((hasDerivAt_id t).const_add u) hneg.ne
        exact h.congr_deriv (by dsimp only [id]; ring)
      refine ((Real.hasDerivAt_arctan _).comp t h1).congr_deriv ?_
      have hns : (u + t) ^ 2 + v ^ 2 ≠ 0 := by nlinarith [sq_pos_of_neg hneg]
      field_simp [hneg.ne, hns]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (hcont_int.intervalIntegrable_of_Icc zero_le_one)
    simpa using hftc

lemma continuousAt_segAng {a b z : ℂ} (hnot : z ∉ closedSeg a b) :
    ContinuousAt (segAng a b) z := by
  by_cases hab : a = b
  · have : segAng a b = fun _ => 0 := funext fun _ => by unfold segAng; rw [ite_eq_left hab]
    rw [this]; exact continuousAt_const
  set d := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  let U : ℂ → ℝ := fun w => ((a - w) / d).re
  let V : ℂ → ℝ := fun w => ((a - w) / d).im
  have hU_c : Continuous U := Complex.continuous_re.comp ((continuous_const.sub continuous_id).div_const d)
  have hV_c : Continuous V := Complex.continuous_im.comp ((continuous_const.sub continuous_id).div_const d)
  have hopen : IsOpen (closedSeg a b)ᶜ := (isCompact_closedSeg a b).isClosed.isOpen_compl
  by_cases hv : V z ≠ 0
  · have hnb : (closedSeg a b)ᶜ ∩ {w | V w ≠ 0} ∈ 𝓝 z :=
      (hopen.inter (isOpen_ne.preimage hV_c)).mem_nhds ⟨hnot, hv⟩
    have hev : segAng a b =ᶠ[𝓝 z] fun w => Real.arctan (U w / V w) - Real.arctan ((U w + 1) / V w) :=
      Filter.eventually_of_mem hnb fun w hw => (segAng_eq_arctan hab hw.1).1 hw.2
    exact ((Real.continuous_arctan.continuousAt.comp (hU_c.continuousAt.div hV_c.continuousAt hv)).sub
      (Real.continuous_arctan.continuousAt.comp ((hU_c.continuousAt.add continuousAt_const).div
        hV_c.continuousAt hv))).congr hev.symm
  · push Not at hv
    have hor : 0 < U z ∨ U z < -1 := by
      by_contra hmid; push Not at hmid
      have ht : -U z ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hc : (a - z) / d + ((-U z : ℝ) : ℂ) = 0 := by
        apply Complex.ext <;> simp [U, V, hv]
      have hz_eq : z = a + ((-U z : ℝ) : ℂ) * d := by
        have hmul := congrArg (· * d) hc
        rw [zero_mul, add_mul, div_mul_cancel₀ _ hd] at hmul; linear_combination -hmul
      exact hnot ⟨-U z, ht, hz_eq⟩
    rcases hor with hu | hu
    · have hnb : (closedSeg a b)ᶜ ∩ {w | 0 < U w} ∈ 𝓝 z :=
        (hopen.inter (isOpen_lt continuous_const hU_c)).mem_nhds ⟨hnot, hu⟩
      have hev : segAng a b =ᶠ[𝓝 z] fun w => Real.arctan (V w / (U w + 1)) - Real.arctan (V w / U w) :=
        Filter.eventually_of_mem hnb fun w hw => (segAng_eq_arctan hab hw.1).2.1 hw.2
      exact ((Real.continuous_arctan.continuousAt.comp
        (hV_c.continuousAt.div (hU_c.continuousAt.add continuousAt_const) (by change U z + 1 ≠ 0; linarith))).sub
        (Real.continuous_arctan.continuousAt.comp (hV_c.continuousAt.div hU_c.continuousAt hu.ne'))).congr hev.symm
    · have hnb : (closedSeg a b)ᶜ ∩ {w | U w < -1} ∈ 𝓝 z :=
        (hopen.inter (isOpen_lt hU_c continuous_const)).mem_nhds ⟨hnot, hu⟩
      have hev : segAng a b =ᶠ[𝓝 z] fun w => Real.arctan (V w / (U w + 1)) - Real.arctan (V w / U w) :=
        Filter.eventually_of_mem hnb fun w hw => (segAng_eq_arctan hab hw.1).2.2 hw.2
      exact ((Real.continuous_arctan.continuousAt.comp
        (hV_c.continuousAt.div (hU_c.continuousAt.add continuousAt_const) (by change U z + 1 ≠ 0; linarith))).sub
        (Real.continuous_arctan.continuousAt.comp (hV_c.continuousAt.div hU_c.continuousAt (by linarith)))).congr hev.symm

private lemma mv1_segAng_const_deriv {a b z : ℂ} (_hab : a ≠ b) (hnot : z ∉ closedSeg a b)
    (w : ℝ → ℂ) (θ : ℝ → ℝ)
    (hw_def : ∀ t : ℝ, w t = a + (t : ℂ) * (b - a) - z)
    (hθ_def : ∀ t : ℝ, θ t = ∫ s in (0 : ℝ)..t, ((b - a) / w s).im) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (θ s : ℂ)) * (w s / (‖w s‖ : ℂ))) 0 t := by
  intro t ht
  set d := b - a
  have hw_nz : ∀ s ∈ Set.Icc (0 : ℝ) 1, w s ≠ 0 := fun s hs h0 =>
    hnot ⟨s, hs, by have := hw_def s; rw [h0] at this; linear_combination this⟩
  have hwc : Continuous w := by
    have : w = fun s : ℝ => a + (s : ℂ) * d - z := funext hw_def
    rw [this]
    exact (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  have hq_c : ContinuousOn (fun s : ℝ => d / w s) (Set.Icc 0 1) :=
    fun s hs => (continuousAt_const.div hwc.continuousAt (hw_nz s hs)).continuousWithinAt
  have hθ_d : HasDerivAt θ (d / w t).im t := by
    have h1 : ∀ s ∈ Set.Icc (0 : ℝ) 1, IntervalIntegrable (fun r => (d / w r).im) volume 0 s :=
      fun s hs => ((Complex.continuous_im.comp_continuousOn hq_c).mono (Set.Icc_subset_Icc le_rfl hs.2)).intervalIntegrable_of_Icc hs.1
    have hnb : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hsm : StronglyMeasurableAtFilter (fun r => (d / w r).im) (𝓝 t) volume :=
      (Complex.continuous_im.measurable.comp (measurable_const.div hwc.measurable)).stronglyMeasurable.stronglyMeasurableAtFilter
    have hθ_eq : θ = fun r => ∫ s in (0 : ℝ)..r, (d / w s).im := funext hθ_def
    rw [hθ_eq]
    exact intervalIntegral.integral_hasDerivAt_right (h1 t ⟨ht.1.le, ht.2.le⟩) hsm
      ((Complex.continuous_im.comp_continuousOn hq_c).continuousAt hnb)
  have hwt : w t ≠ 0 := hw_nz t ⟨ht.1.le, ht.2.le⟩
  have hw_d : HasDerivAt w d t := by
    have hweq : w = fun s : ℝ => a + (s : ℂ) * d - z := funext hw_def
    rw [hweq]
    have h := ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const d).const_add a |>.sub_const z
    simpa using h
  have hwx_d : HasDerivAt (fun s : ℝ => (w s).re) d.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw_d
  have hwy_d : HasDerivAt (fun s : ℝ => (w s).im) d.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw_d
  have hns_pos : 0 < (w t).re ^ 2 + (w t).im ^ 2 := by
    have := Complex.normSq_pos.mpr hwt; rwa [Complex.normSq_apply, ← sq, ← sq] at this
  have hn_ne : ‖w t‖ ≠ 0 := norm_ne_zero_iff.mpr hwt
  have hsqn : ‖w t‖ ^ 2 = (w t).re ^ 2 + (w t).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hsq : HasDerivAt (fun s : ℝ => (w s).re ^ 2 + (w s).im ^ 2)
      (2 * ((w t).re * d.re + (w t).im * d.im)) t :=
    ((hwx_d.pow 2).add (hwy_d.pow 2)).congr_deriv (by ring)
  have hrt : HasDerivAt (fun s : ℝ => ‖w s‖)
      ((1 / (2 * ((w t).re ^ 2 + (w t).im ^ 2).sqrt)) * (2 * ((w t).re * d.re + (w t).im * d.im))) t :=
    ((Real.hasDerivAt_sqrt hns_pos.ne').comp t hsq).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by
        change ‖w s‖ = Real.sqrt ((w s).re ^ 2 + (w s).im ^ 2)
        rw [show (w s).re ^ 2 + (w s).im ^ 2 = ‖w s‖ ^ 2 by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring,
          Real.sqrt_sq (norm_nonneg _)])
  have hnorm_d : HasDerivAt (fun s : ℝ => ‖w s‖) (((w t).re * d.re + (w t).im * d.im) / ‖w t‖) t := by
    refine hrt.congr_deriv ?_
    rw [show Real.sqrt ((w t).re ^ 2 + (w t).im ^ 2) = ‖w t‖ by
      rw [← hsqn, Real.sqrt_sq (norm_nonneg _)]]
    field_simp [hn_ne]
  have hcos_d : HasDerivAt (fun s : ℝ => Real.cos (θ s)) (-Real.sin (θ t) * (d / w t).im) t :=
    (Real.hasDerivAt_cos (θ t)).comp t hθ_d
  have hsin_d : HasDerivAt (fun s : ℝ => Real.sin (θ s)) (Real.cos (θ t) * (d / w t).im) t :=
    (Real.hasDerivAt_sin (θ t)).comp t hθ_d
  have hdiv_re : (w t).re * d.re + (w t).im * d.im = (d / w t).re * ‖w t‖ ^ 2 := by
    rw [Complex.div_re, Complex.normSq_eq_norm_sq]; field_simp [pow_ne_zero 2 hn_ne]
  have hdiv_im : (d / w t).im = (d.im * (w t).re - d.re * (w t).im) / ‖w t‖ ^ 2 := by
    rw [Complex.div_im, Complex.normSq_eq_norm_sq]; ring
  have hnorm_d' : HasDerivAt (fun s : ℝ => ‖w s‖) ((d / w t).re * ‖w t‖) t :=
    hnorm_d.congr_deriv (by rw [hdiv_re]; field_simp [hn_ne])
  have hre_part : HasDerivAt (fun s : ℝ => (Real.cos (θ s) * (w s).re + Real.sin (θ s) * (w s).im) / ‖w s‖) 0 t := by
    refine (((hcos_d.mul hwx_d).add (hsin_d.mul hwy_d)).div hnorm_d' hn_ne).congr_deriv ?_
    have hre1 : (d / w t).re = ((w t).re * d.re + (w t).im * d.im) / ‖w t‖ ^ 2 := by
      rw [hdiv_re]; field_simp [pow_ne_zero 2 hn_ne]
    rw [hre1, hdiv_im]
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    have hn2 : ‖w t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
    field_simp [hn_ne, hn2]
    rw [hsqn]; ring
  have him_part : HasDerivAt (fun s : ℝ => (Real.cos (θ s) * (w s).im - Real.sin (θ s) * (w s).re) / ‖w s‖) 0 t := by
    refine (((hcos_d.mul hwy_d).sub (hsin_d.mul hwx_d)).div hnorm_d' hn_ne).congr_deriv ?_
    have hre1 : (d / w t).re = ((w t).re * d.re + (w t).im * d.im) / ‖w t‖ ^ 2 := by
      rw [hdiv_re]; field_simp [pow_ne_zero 2 hn_ne]
    rw [hre1, hdiv_im]
    dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    have hn2 : ‖w t‖ ^ 2 ≠ 0 := pow_ne_zero 2 hn_ne
    field_simp [hn_ne, hn2]
    rw [hsqn]; ring
  have hF_eq_c : (fun s : ℝ => Complex.exp (-Complex.I * (θ s : ℂ)) * (w s / (‖w s‖ : ℂ))) =
      fun s => (((Real.cos (θ s) * (w s).re + Real.sin (θ s) * (w s).im) / ‖w s‖ : ℝ) : ℂ) +
        (((Real.cos (θ s) * (w s).im - Real.sin (θ s) * (w s).re) / ‖w s‖ : ℝ) : ℂ) * Complex.I := by
    funext s
    have hrew : Complex.exp (-Complex.I * (θ s : ℂ)) = (Real.cos (θ s) : ℂ) - (Real.sin (θ s) : ℂ) * Complex.I := by
      rw [show -Complex.I * (θ s : ℂ) = (-(θ s) : ℝ) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp [sub_eq_add_neg]
    rw [hrew]
    apply Complex.ext <;> simp [Complex.div_ofReal_re, Complex.div_ofReal_im] <;> ring
  rw [hF_eq_c]
  have h1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hre_part
  have h2 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t him_part).mul_const Complex.I
  convert h1.add h2 using 1
  · funext s; simp only [Pi.add_apply, Function.comp_apply, Complex.ofRealCLM_apply]
  · simp only [map_zero, zero_mul, add_zero]

private lemma mv1_eq_of_hasDerivAt_zero {F : ℝ → ℂ} (hFc : ContinuousOn F (Set.Icc 0 1))
    (hFd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 t) : F 1 = F 0 := by
  have hre : (F 1).re = (F 0).re := by
    obtain ⟨_, _, hce⟩ := exists_hasDerivAt_eq_slope (fun s => (F s).re) (fun _ => 0) zero_lt_one
      (Complex.continuous_re.comp_continuousOn hFc)
      (fun t ht => (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hFd t ht)).congr_deriv (map_zero _))
    linarith
  have him : (F 1).im = (F 0).im := by
    obtain ⟨_, _, hce⟩ := exists_hasDerivAt_eq_slope (fun s => (F s).im) (fun _ => 0) zero_lt_one
      (Complex.continuous_im.comp_continuousOn hFc)
      (fun t ht => (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hFd t ht)).congr_deriv (map_zero _))
    linarith
  exact Complex.ext hre him

lemma exp_I_segAng {a b z : ℂ} (hnot : z ∉ closedSeg a b) :
    Complex.exp (Complex.I * (segAng a b z : ℂ)) =
      ((b - z) / (‖b - z‖ : ℂ)) / ((a - z) / (‖a - z‖ : ℂ)) := by
  have ha_nz : a - z ≠ 0 := fun h => hnot ⟨0, ⟨le_rfl, zero_le_one⟩, by
    rw [sub_eq_zero] at h; simp [h]⟩
  have hb_nz : b - z ≠ 0 := fun h => hnot ⟨1, ⟨zero_le_one, le_rfl⟩, by
    rw [sub_eq_zero] at h; simp [h]⟩
  by_cases hab : a = b
  · subst hab; unfold segAng; rw [ite_eq_left rfl]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    exact (div_self (div_ne_zero hb_nz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb_nz)))).symm
  set d := b - a
  let w : ℝ → ℂ := fun t => a + (t : ℂ) * d - z
  have hwc : Continuous w :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).sub continuous_const
  have hw_nz : ∀ t ∈ Set.Icc (0 : ℝ) 1, w t ≠ 0 := fun t ht h0 =>
    hnot ⟨t, ht, by dsimp [w] at h0; linear_combination -h0⟩
  let θ : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, (d / w s).im
  have hq_c : ContinuousOn (fun s : ℝ => d / w s) (Set.Icc 0 1) :=
    fun s hs => (continuousAt_const.div hwc.continuousAt (hw_nz s hs)).continuousWithinAt
  have hconst_d : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ => Complex.exp (-Complex.I * (θ s : ℂ)) * (w s / (‖w s‖ : ℂ))) 0 t :=
    mv1_segAng_const_deriv hab hnot w θ (fun _ => rfl) (fun _ => rfl)
  have hθ_cont : ContinuousOn θ (Set.Icc 0 1) := by
    have hi : IntegrableOn (fun s : ℝ => (d / w s).im) (Set.uIcc 0 1) volume := by
      rw [Set.uIcc_of_le zero_le_one]
      exact (Complex.continuous_im.comp_continuousOn hq_c).integrableOn_Icc
    have h1 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (a := (0 : ℝ)) (b := 1) hi
    rw [Set.uIcc_of_le zero_le_one] at h1
    exact h1
  have hF_cont : ContinuousOn (fun s : ℝ => Complex.exp (-Complex.I * (θ s : ℂ)) * (w s / (‖w s‖ : ℂ))) (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => Complex.exp (-Complex.I * (θ s : ℂ))) (Set.Icc 0 1) :=
      Complex.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hθ_cont))
    have h2 : ContinuousOn (fun s : ℝ => w s / (‖w s‖ : ℂ)) (Set.Icc 0 1) :=
      fun s hs => (hwc.continuousAt.div
        (Complex.continuous_ofReal.comp (continuous_norm.comp hwc)).continuousAt
        (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hw_nz s hs)))).continuousWithinAt
    exact h1.mul h2
  have hF_eq :
      Complex.exp (-Complex.I * (θ 1 : ℂ)) * (w 1 / (‖w 1‖ : ℂ)) =
      Complex.exp (-Complex.I * (θ 0 : ℂ)) * (w 0 / (‖w 0‖ : ℂ)) :=
    mv1_eq_of_hasDerivAt_zero hF_cont hconst_d
  have hθ0 : θ 0 = 0 := by dsimp only [θ]; exact intervalIntegral.integral_same
  have hθ1 : θ 1 = segAng a b z := by unfold segAng; rw [ite_eq_right hab]
  have hw0 : w 0 = a - z := by dsimp only [w]; rw [Complex.ofReal_zero, zero_mul, add_zero]
  have hw1 : w 1 = b - z := by dsimp only [w, d]; rw [Complex.ofReal_one, one_mul]; ring
  rw [hθ0, hθ1, hw0, hw1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at hF_eq
  have hunit_a : (a - z) / (‖a - z‖ : ℂ) ≠ 0 :=
    div_ne_zero ha_nz (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr ha_nz))
  have hexp_inv : Complex.exp (Complex.I * (segAng a b z : ℂ)) * Complex.exp (-Complex.I * (segAng a b z : ℂ)) = 1 := by
    rw [← Complex.exp_add, show Complex.I * (segAng a b z : ℂ) + -Complex.I * (segAng a b z : ℂ) = 0 by ring,
      Complex.exp_zero]
  refine (eq_div_iff hunit_a).mpr ?_
  calc Complex.exp (Complex.I * (segAng a b z : ℂ)) * ((a - z) / (‖a - z‖ : ℂ))
      = Complex.exp (Complex.I * (segAng a b z : ℂ)) *
          (Complex.exp (-Complex.I * (segAng a b z : ℂ)) * ((b - z) / (‖b - z‖ : ℂ))) := by rw [← hF_eq]
    _ = (Complex.exp (Complex.I * (segAng a b z : ℂ)) *
          Complex.exp (-Complex.I * (segAng a b z : ℂ))) * ((b - z) / (‖b - z‖ : ℂ)) := by ring
    _ = (b - z) / (‖b - z‖ : ℂ) := by rw [hexp_inv, one_mul]

/-- Closed polygonal loop image and winding number. -/
def polyImg {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) : Set ℂ :=
  ⋃ i : Fin M, closedSeg (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩)

lemma isCompact_polyImg {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) : IsCompact (polyImg hM v) :=
  isCompact_iUnion fun _ => isCompact_closedSeg _ _

noncomputable def polyWinding {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) (z : ℂ) : ℝ :=
  (∑ i : Fin M, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z) / (2 * Real.pi)

lemma continuousAt_polyWinding {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) {z : ℂ}
    (hnot : z ∉ polyImg hM v) : ContinuousAt (polyWinding hM v) z := by
  have hsum : ContinuousAt (∑ i : Fin M, fun w => segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w) z :=
    Finset.sum_induction (s := Finset.univ)
      (fun i : Fin M => fun w => segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w)
      (fun g : ℂ → ℝ => ContinuousAt g z) (fun _ _ ha hb => ha.add hb) continuousAt_const
      fun i _ => continuousAt_segAng fun hmem => hnot (Set.mem_iUnion.mpr ⟨i, hmem⟩)
  rw [show (∑ i : Fin M, fun w => segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w) =
    fun w => ∑ i : Fin M, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) w from
    funext fun w => Finset.sum_apply w Finset.univ _] at hsum
  exact hsum.div_const _

lemma exists_int_polyWinding {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) {z : ℂ}
    (hnot : z ∉ polyImg hM v) : ∃ k : ℤ, polyWinding hM v z = (k : ℝ) := by
  have hprod : Complex.exp (Complex.I * ((∑ i : Fin M,
      segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z : ℝ) : ℂ)) = 1 := by
    push_cast; rw [Finset.mul_sum, Complex.exp_sum]
    have hterm : ∀ i : Fin M,
        Complex.exp (Complex.I * (segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z : ℂ)) =
        ((v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ - z) / (‖v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ - z‖ : ℂ)) /
        ((v i - z) / (‖v i - z‖ : ℂ)) := fun i =>
      exp_I_segAng fun hmem => hnot (Set.mem_iUnion.mpr ⟨i, hmem⟩)
    simp_rw [hterm]
    let g : Fin M → ℂ := fun i => (v i - z) / (‖v i - z‖ : ℂ)
    have hgnz : ∀ i : Fin M, g i ≠ 0 := fun i => by
      have hnz : v i - z ≠ 0 := fun h => hnot (Set.mem_iUnion.mpr ⟨i, 0, ⟨le_rfl, zero_le_one⟩, by
        rw [sub_eq_zero] at h; simp [h]⟩)
      exact div_ne_zero hnz (by exact_mod_cast (norm_ne_zero_iff.mpr hnz))
    rw [Finset.prod_div_distrib]
    have hperm : ∏ i : Fin M, g ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ = ∏ i : Fin M, g i := by
      let σ : Fin M ≃ Fin M :=
        { toFun := fun i => ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩
          invFun := fun i => ⟨(i.val + M - 1) % M, Nat.mod_lt _ hM⟩
          left_inv := fun i => Fin.ext (by
            have := i.isLt
            dsimp only
            by_cases h : i.val + 1 < M
            · rw [Nat.mod_eq_of_lt h, show i.val + 1 + M - 1 = i.val + M by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt this]
            · have heq : i.val + 1 = M := by omega
              rw [heq, Nat.mod_self, show 0 + M - 1 = M - 1 by omega,
                  Nat.mod_eq_of_lt (by omega)]; omega)
          right_inv := fun i => Fin.ext (by
            have := i.isLt
            dsimp only
            by_cases h : i.val = 0
            · rw [h, show 0 + M - 1 = M - 1 by omega, Nat.mod_eq_of_lt (by omega : M - 1 < M),
                  show M - 1 + 1 = M by omega, Nat.mod_self]
            · rw [show i.val + M - 1 = (i.val - 1) + M by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt (by omega : i.val - 1 < M), show i.val - 1 + 1 = i.val by omega,
                  Nat.mod_eq_of_lt this]) }
      exact Fintype.prod_equiv σ (fun i => g (σ i)) g (fun _ => rfl)
    change (∏ i : Fin M, g ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) / (∏ i : Fin M, g i) = 1
    rw [hperm, div_self (Finset.prod_ne_zero_iff.mpr fun i _ => hgnz i)]
  rw [Complex.exp_eq_one_iff] at hprod
  obtain ⟨k, hk⟩ := hprod
  refine ⟨k, ?_⟩
  unfold polyWinding
  have h1 : Complex.I * ((∑ i : Fin M, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z : ℝ) : ℂ) =
      Complex.I * (((k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
    rw [hk]; push_cast; ring
  have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
  have h3 : ∑ i : Fin M, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z = (k : ℝ) * (2 * Real.pi) :=
    Complex.ofReal_injective h2
  rw [h3]; field_simp [Real.pi_ne_zero]

lemma polyWinding_eq_zero_large {M : ℕ} (hM : 0 < M) (v : Fin M → ℂ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → polyWinding hM v z = 0 := by
  set B : ℝ := 1 + ∑ i : Fin M, ‖v i‖
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hvi_le : ∀ i : Fin M, ‖v i‖ ≤ B := fun i =>
    (Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)).trans (by dsimp [B]; linarith)
  set R : ℝ := 4 * (M : ℝ) * B + 2 * B
  refine ⟨R, by positivity, fun z hz => ?_⟩
  have hnot : z ∉ polyImg hM v := by
    intro hmem; obtain ⟨i, t, ht, hzt⟩ := Set.mem_iUnion.mp hmem
    have hnorm : ‖z‖ ≤ B := by
      rw [hzt, show v i + (t : ℂ) * (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ - v i) =
        ((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩ by push_cast; ring]
      calc _ ≤ ‖((1 - t : ℝ) : ℂ) * v i‖ + ‖(t : ℂ) * v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩‖ := norm_add_le _ _
        _ = (1 - t) * ‖v i‖ + t * ‖v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩‖ := by
            simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1, abs_of_nonneg (sub_nonneg.mpr ht.2)]
        _ ≤ (1 - t) * B + t * B := by nlinarith [ht.1, ht.2, hvi_le i, hvi_le ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩]
        _ = B := by ring
    have : 1 ≤ (M : ℝ) := by exact_mod_cast hM
    nlinarith
  obtain ⟨k, hk⟩ := exists_int_polyWinding hM v hnot
  have hlt1 : |polyWinding hM v z| < 1 := by
    unfold polyWinding; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    have hseg : ∀ i : Fin M, |segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z| ≤
        2 * B / (R - B) := fun i => by
      set j : Fin M := ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩
      have hRB : 0 < R - B := by dsimp [R]; nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]
      unfold segAng; split_ifs
      · simp; positivity
      · have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) 1,
            ‖((v j - v i) / (v i + (t : ℂ) * (v j - v i) - z)).im‖ ≤ 2 * B / (R - B) := by
          intro t ht; rw [Set.uIoc_of_le zero_le_one] at ht
          have ht0 : 0 ≤ t := ht.1.le
          have ht1 : t ≤ 1 := ht.2
          have hnum : ‖v j - v i‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hvi_le i, hvi_le j])
          have hmid : ‖v i + (t : ℂ) * (v j - v i)‖ ≤ B := by
            rw [show v i + (t : ℂ) * (v j - v i) = ((1 - t : ℝ) : ℂ) * v i + (t : ℂ) * v j by push_cast; ring]
            calc _ ≤ (1 - t) * ‖v i‖ + t * ‖v j‖ := by
                  refine (norm_add_le _ _).trans ?_
                  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg (sub_nonneg.mpr ht1), le_refl]
              _ ≤ B := by nlinarith [hvi_le i, hvi_le j]
          have hden : R - B ≤ ‖v i + (t : ℂ) * (v j - v i) - z‖ := by
            have := norm_sub_norm_le z (v i + (t : ℂ) * (v j - v i))
            rw [norm_sub_rev] at this; linarith
          calc _ ≤ ‖(v j - v i) / (v i + (t : ℂ) * (v j - v i) - z)‖ := Complex.abs_im_le_norm _
            _ = ‖v j - v i‖ / ‖v i + (t : ℂ) * (v j - v i) - z‖ := norm_div _ _
            _ ≤ 2 * B / (R - B) := div_le_div₀ (by positivity) hnum hRB hden
        have h := intervalIntegral.norm_integral_le_of_norm_le_const hbd
        simpa [Real.norm_eq_abs] using h
    have hsum : |∑ i : Fin M, segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z| ≤
        (M : ℝ) * (2 * B / (R - B)) := by
      calc _ ≤ ∑ i : Fin M, |segAng (v i) (v ⟨(i.val + 1) % M, Nat.mod_lt _ hM⟩) z| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin M, (2 * B / (R - B)) := Finset.sum_le_sum fun i _ => hseg i
        _ = (M : ℝ) * (2 * B / (R - B)) := by simp
    have hsmall : (M : ℝ) * (2 * B / (R - B)) ≤ 1 := by
      have hRB : 0 < R - B := by dsimp [R]; nlinarith [show (1 : ℝ) ≤ M by exact_mod_cast hM]
      rw [mul_div_assoc', div_le_one hRB]; dsimp [R]; nlinarith
    have hpi : 1 < 2 * Real.pi := by linarith [Real.pi_gt_three]
    rw [div_lt_one (by positivity)]; linarith
  rw [hk] at hlt1
  have hk0 : k = 0 := by
    have : |(k : ℝ)| < 1 := hlt1
    rw [abs_lt] at this
    have h1 : (-1 : ℤ) < k := by exact_mod_cast this.1
    have h2 : k < (1 : ℤ) := by exact_mod_cast this.2
    omega
  rw [hk, hk0]; simp

/-- Finite set with a fixed-point-free involution has even cardinality. -/
lemma even_card_of_invol {α : Type*} [DecidableEq α] (s : Finset α) (τ : α → α)
    (hmap : ∀ x ∈ s, τ x ∈ s) (hinv : ∀ x ∈ s, τ (τ x) = x) (hnf : ∀ x ∈ s, τ x ≠ x) :
    Even s.card := by
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    by_cases he : s = ∅
    · subst he; simp [← hn]
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
      have htx : τ x ∈ s := hmap x hx
      have hne : τ x ≠ x := hnf x hx
      let s' : Finset α := (s.erase x).erase (τ x)
      have hcard_er : s'.card + 2 = s.card := by
        have h1 : τ x ∈ s.erase x := Finset.mem_erase.mpr ⟨hne, htx⟩
        have h2 : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hx
        have h3 : s'.card = (s.erase x).card - 1 := Finset.card_erase_of_mem h1
        have h4 : 2 ≤ s.card := by
          have : ({x, τ x} : Finset α) ⊆ s := by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
          have := Finset.card_le_card this
          rwa [Finset.card_pair hne.symm] at this
        omega
      have hmap' : ∀ y ∈ s', τ y ∈ s' := fun y hy => by
        have hy1 : y ≠ τ x := (Finset.mem_erase.mp hy).1
        have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
        have hys : y ∈ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hmap y hys⟩⟩
        · intro h; exact hy2 (by rw [← hinv y hys, h, hinv x hx])
        · intro h; exact hy1 (by rw [← hinv y hys, h])
      have hev := ih s'.card (by omega) s' hmap'
        (fun y hy => hinv y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2)
        (fun y hy => hnf y (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).2) rfl
      rw [← hn, ← hcard_er]; exact hev.add ⟨1, rfl⟩

/-- Zero set of a rotated local factorization has 2D Lebesgue measure `0`. -/
lemma volume_graph_eq_zero {a b : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioo a b)) :
    volume {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ p.2 = f p.1} = 0 := by
  let S : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioo a b ∧ p.2 = f p.1}
  have hS_meas : MeasurableSet S := by
    let O : Set (ℝ × ℝ) := Set.Ioo a b ×ˢ Set.univ
    have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
    have hdiff_open : IsOpen (O \ S) := by
      have hcont : ContinuousOn (fun p : ℝ × ℝ => p.2 - f p.1) O :=
        continuousOn_snd.sub (hf.comp continuousOn_fst fun _ hp => hp.1)
      have heq : O \ S = O ∩ (fun p : ℝ × ℝ => p.2 - f p.1) ⁻¹' {0}ᶜ := by
        ext p; simp only [O, S, Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
          Set.mem_singleton_iff, sub_eq_zero]
        tauto
      rw [heq]
      exact hcont.isOpen_inter_preimage hO isOpen_compl_singleton
    have hSeq : S = O \ (O \ S) := by
      ext p; simp only [O, S, Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]
      tauto
    rw [hSeq]
    exact hO.measurableSet.diff hdiff_open.measurableSet
  change (volume.prod volume) S = 0
  rw [Measure.prod_apply hS_meas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' S) = 0 := fun x => by
    by_cases hx : x ∈ Set.Ioo a b
    · have : Prod.mk x ⁻¹' S = {f x} := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff, S]
        exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
      rw [this, Real.volume_singleton]
    · have : Prod.mk x ⁻¹' S = ∅ := by
        ext y; simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, S]
        exact fun h => hx h.1
      rw [this, measure_empty]
  simp [hslice]

/-- A real-analytic solution of `SatisfiesEntireGL` with a non-isolated zero has
    zero set of 2D Lebesgue measure `0` on every ball. -/
lemma volume_zero_set_eq_zero {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hne : ¬(∀ z : ℂ, u z = 0)) (R : ℝ) :
    volume {z ∈ Metric.closedBall (0 : ℂ) R | u z = 0} = 0 := by
  have hloc : ∀ z ∈ Metric.closedBall (0 : ℂ) R, u z = 0 →
      ∃ r : ℝ, 0 < r ∧ volume {w ∈ Metric.ball z r | u w = 0} = 0 := by
    intro z _ huz
    have hmt := satisfiesEntireGL_magTrans hgl z
    have hmt0 : magTrans z u 0 = 0 := by simp [magTrans, huz]
    have hmt_ne : ¬(∀ w : ℂ, magTrans z u w = 0) := fun hall => hne fun w => by
      have := hall (w - z); dsimp [magTrans] at this
      rw [show z + (w - z) = w by ring] at this
      exact (mul_eq_zero.mp this).resolve_left (Complex.exp_ne_zero _)
    obtain ⟨θ, c, m, δ_x, δ_y, q, t, _, hm1, hδx, hδy, _, _, hq_nz, ht_an, _, _, hU_eq, _⟩ :=
      entireGL_local_factor hc_pos hmt hmt0 hmt_ne
    set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    have he_norm : ‖e‖ = 1 := by
      dsimp only [e]
      rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
    set r : ℝ := min δ_x δ_y
    refine ⟨r, lt_min hδx hδy, ?_⟩
    have hsub : {w ∈ Metric.ball z r | u w = 0} ⊆
        (fun p : ℝ × ℝ => z + e * ⟨p.1, p.2⟩) ''
          (({(0, 0)} : Set (ℝ × ℝ)) ∪
           ⋃ j : Fin m, {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-δ_x) δ_x ∧ p.2 = p.1 * t j p.1}) := by
      intro w ⟨hw_ball, huw⟩
      set y : ℂ := e⁻¹ * (w - z)
      have hyn : ‖y‖ < r := by
        dsimp [y]; rw [norm_mul, norm_inv, he_norm, inv_one, one_mul]
        simpa [Metric.mem_ball, dist_eq_norm] using hw_ball
      have hre : y.re ∈ Set.Ioo (-δ_x) δ_x := abs_lt.mp <|
        lt_of_le_of_lt (Complex.abs_re_le_norm y) (lt_of_lt_of_le hyn (min_le_left _ _))
      have him : y.im ∈ Set.Ioo (-δ_y) δ_y := abs_lt.mp <|
        lt_of_le_of_lt (Complex.abs_im_le_norm y) (lt_of_lt_of_le hyn (min_le_right _ _))
      have he_ne : e ≠ 0 := Complex.exp_ne_zero _
      have hv0 : magRot θ (fun w' => c * magTrans z u w') ⟨y.re, y.im⟩ = 0 := by
        dsimp [magRot]
        rw [show (⟨y.re, y.im⟩ : ℂ) = y by apply Complex.ext <;> simp,
            show e * y = w - z by dsimp [y]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]]
        simp [magTrans, show z + (w - z) = w by ring, huw]
      have hU0 : (magRot θ (fun w' => c * magTrans z u w') ⟨y.re, y.im⟩).re = 0 := by
        rw [hv0]; simp
      have hfac := hU_eq (y.re, y.im) ⟨hre, him⟩
      dsimp only at hfac
      rw [hU0] at hfac
      have hprod0 := (mul_eq_zero.mp hfac.symm).resolve_left (hq_nz (y.re, y.im) ⟨hre, him⟩)
      obtain ⟨j, _, hj0⟩ := Finset.prod_eq_zero_iff.mp hprod0
      refine ⟨(y.re, y.im), Or.inr (Set.mem_iUnion.mpr ⟨j, hre, by linarith⟩), ?_⟩
      dsimp only; rw [show (⟨y.re, y.im⟩ : ℂ) = y by apply Complex.ext <;> simp,
        show e * y = w - z by dsimp [y]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]]; ring
    refine measure_mono_null hsub ?_
    have hmeas_zero : (volume.prod volume) (({(0, 0)} : Set (ℝ × ℝ)) ∪
        ⋃ j : Fin m, {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-δ_x) δ_x ∧ p.2 = p.1 * t j p.1}) = 0 := by
      refine measure_union_null (by simp) (measure_iUnion_null fun j => ?_)
      exact volume_graph_eq_zero (continuousOn_id.mul (ht_an j).2.continuousOn)
    -- Map `p ↦ z + e * ⟨p.1, p.2⟩` is an isometry (hence measure-preserving!).
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    let rot : ℂ ≃ₗᵢ[ℝ] ℂ :=
      { toFun := fun y => e * y
        invFun := fun y => e⁻¹ * y
        left_inv := fun y => by simp [← mul_assoc, inv_mul_cancel₀ he_ne]
        right_inv := fun y => by simp [← mul_assoc, mul_inv_cancel₀ he_ne]
        map_add' := fun x y => mul_add e x y
        map_smul' := fun r x => by simp [Complex.real_smul]; ring
        norm_map' := fun y => by change ‖e * y‖ = ‖y‖; rw [norm_mul, he_norm, one_mul] }
    let iso : ℝ × ℝ ≃ᵐ ℂ :=
      (Complex.equivRealProdCLM.symm.toHomeomorph.toMeasurableEquiv.trans
        rot.toHomeomorph.toMeasurableEquiv).trans (MeasurableEquiv.addLeft z)
    have hmp : MeasurePreserving iso (volume.prod volume) volume :=
      ((measurePreserving_add_left volume z).comp rot.measurePreserving).comp
        Complex.volume_preserving_equiv_real_prod.symm
    have hT_eq : iso '' (({(0, 0)} : Set (ℝ × ℝ)) ∪
        ⋃ j : Fin m, {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-δ_x) δ_x ∧ p.2 = p.1 * t j p.1}) =
        iso.symm ⁻¹' (({(0, 0)} : Set (ℝ × ℝ)) ∪
        ⋃ j : Fin m, {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-δ_x) δ_x ∧ p.2 = p.1 * t j p.1}) :=
      MeasurableEquiv.image_eq_preimage_symm iso _
    change volume (iso '' _) = 0
    rw [hT_eq]
    have hT_meas : MeasurableSet (({(0, 0)} : Set (ℝ × ℝ)) ∪
        ⋃ j : Fin m, {p : ℝ × ℝ | p.1 ∈ Set.Ioo (-δ_x) δ_x ∧ p.2 = p.1 * t j p.1}) :=
      (measurableSet_singleton _).union (MeasurableSet.iUnion fun j => by
        let O : Set (ℝ × ℝ) := Set.Ioo (-δ_x) δ_x ×ˢ Set.univ
        let Sj : Set (ℝ × ℝ) := {p | p.1 ∈ Set.Ioo (-δ_x) δ_x ∧ p.2 = p.1 * t j p.1}
        have hO : IsOpen O := isOpen_Ioo.prod isOpen_univ
        have hcont : ContinuousOn (fun p : ℝ × ℝ => p.2 - p.1 * t j p.1) O :=
          continuousOn_snd.sub (continuousOn_fst.mul ((ht_an j).2.continuousOn.comp continuousOn_fst fun _ hp => hp.1))
        have hdiff_open : IsOpen (O \ Sj) := by
          rw [show O \ Sj = O ∩ (fun p : ℝ × ℝ => p.2 - p.1 * t j p.1) ⁻¹' {0}ᶜ by
            ext p; simp only [O, Sj, Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true,
              Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
              Set.mem_singleton_iff, sub_eq_zero]; tauto]
          exact hcont.isOpen_inter_preimage hO isOpen_compl_singleton
        change MeasurableSet Sj
        rw [show Sj = O \ (O \ Sj) by
          ext p; simp only [O, Sj, Set.mem_sdiff, Set.mem_prod, Set.mem_univ, and_true, Set.mem_ofPred_eq]; tauto]
        exact hO.measurableSet.diff hdiff_open.measurableSet)
    rw [hmp.symm.measure_preimage hT_meas.nullMeasurableSet]
    exact hmeas_zero
  -- Compactness of `{z ∈ closedBall 0 R | u z = 0}` gives a finite open cover of null balls!
  let K : Set ℂ := {z ∈ Metric.closedBall (0 : ℂ) R | u z = 0}
  have hKc : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).inter_right (isClosed_eq hgl.1.continuous continuous_const)
  choose r hr_pos hr_zero using fun (z : K) => hloc z.1 z.2.1 z.2.2
  obtain ⟨F, hF⟩ := hKc.elim_finite_subcover (fun z : K => Metric.ball z.1 (r z))
    (fun _ => Metric.isOpen_ball) (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩)
  refine measure_mono_null (fun z hz => ?_) (measure_biUnion_null_iff F.countable_toSet |>.mpr
    fun z _ => hr_zero z)
  obtain ⟨i, hi, hzi⟩ := Set.mem_iUnion₂.mp (hF hz)
  exact Set.mem_iUnion₂.mpr ⟨i, hi, hzi, hz.2⟩

/-- Non-isolated zero set `Z'` of `u`. -/
def accumZeros (u : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | u z = 0 ∧ ∀ r : ℝ, 0 < r → ∃ w ∈ Metric.ball z r, w ≠ z ∧ u w = 0}

lemma isClosed_accumZeros {u : ℂ → ℂ} (hu : Continuous u) : IsClosed (accumZeros u) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z hz
  dsimp only [Set.mem_compl_iff, accumZeros, Set.mem_ofPred_eq] at hz
  by_cases huz : u z = 0
  · have hnot : ¬(∀ r : ℝ, 0 < r → ∃ w ∈ Metric.ball z r, w ≠ z ∧ u w = 0) :=
      fun hall => hz ⟨huz, hall⟩
    push Not at hnot
    obtain ⟨r, hr, hno⟩ := hnot
    refine ⟨r, hr, fun w hw hwa => ?_⟩
    by_cases hwz : w = z
    · subst hwz
      obtain ⟨y, hyb, hyw, hy0⟩ := hwa.2 r hr
      exact hno y hyb hyw hy0
    · exact hno w hw hwz hwa.1
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hu) z huz
    exact ⟨r, hr, fun w hw hwa => hball hw hwa.1⟩

private lemma mv1_chart_branch_sep {u : ℂ → ℂ} {z e : ℂ} (he_ne : e ≠ 0)
    {m : ℕ} {δ_x δ_y : ℝ} {t : Fin m → ℝ → ℝ} {S : Finset (Fin m)}
    (ht_cd : ∀ j : Fin m, ContDiffOn ℝ sm (t j) (Set.Ioo (-δ_x) δ_x))
    (ht_mono : ∀ x ∈ Set.Ioo (-δ_x) δ_x, StrictMono fun j => t j x)
    (ht_bd : ∀ j : Fin m, ∀ x ∈ Set.Ioo (-δ_x) δ_x, |x * t j x| < δ_y)
    (hzero_iff : ∀ w : ℂ,
      let y := e⁻¹ * (w - z)
      y.re ∈ Set.Ioo (-δ_x) δ_x → y.im ∈ Set.Ioo (-δ_y) δ_y →
      (u w = 0 ↔ w = z ∨ ∃ j ∈ S, ∃ x ∈ Set.Ioo (-δ_x) δ_x, w = z + e * ⟨x, x * t j x⟩)) :
    ∀ j ∈ S, ∀ x ∈ Set.Ioo (-δ_x) δ_x,
      (z + e * ⟨x, x * t j x⟩) ∈
        {w : ℂ | let y := e⁻¹ * (w - z); y.re ∈ Set.Ioo (-δ_x) δ_x ∧ y.im ∈ Set.Ioo (-δ_y) δ_y} ∧
      (x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball (z + e * ⟨x, x * t j x⟩) r,
        w ∈ accumZeros u ↔ (e⁻¹ * (w - z)).im = (e⁻¹ * (w - z)).re * t j (e⁻¹ * (w - z)).re) := by
  intro j hjS x hx
  have hpt_y : e⁻¹ * (z + e * ⟨x, x * t j x⟩ - z) = ⟨x, x * t j x⟩ := by
    rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
  have hpt_box : z + e * ⟨x, x * t j x⟩ ∈
      {w : ℂ | let y := e⁻¹ * (w - z); y.re ∈ Set.Ioo (-δ_x) δ_x ∧ y.im ∈ Set.Ioo (-δ_y) δ_y} := by
    change (e⁻¹ * _).re ∈ _ ∧ (e⁻¹ * _).im ∈ _
    rw [hpt_y]
    exact ⟨hx, abs_lt.mp (ht_bd j x hx)⟩
  refine ⟨hpt_box, fun hxn => ?_⟩
  have hbox_open : IsOpen {w : ℂ | let y := e⁻¹ * (w - z); y.re ∈ Set.Ioo (-δ_x) δ_x ∧ y.im ∈ Set.Ioo (-δ_y) δ_y} :=
    (isOpen_Ioo.preimage (Complex.continuous_re.comp (continuous_const.mul (continuous_id.sub continuous_const)))).inter
    (isOpen_Ioo.preimage (Complex.continuous_im.comp (continuous_const.mul (continuous_id.sub continuous_const))))
  have hy_c : Continuous (fun w : ℂ => e⁻¹ * (w - z)) :=
    continuous_const.mul (continuous_id.sub continuous_const)
  have hnb1 := hbox_open.mem_nhds hpt_box
  have hnb2 := (isOpen_ne.preimage (Complex.continuous_re.comp hy_c)).mem_nhds (by
    change (e⁻¹ * _).re ≠ 0; rw [hpt_y]; exact hxn)
  have hnb3 : ∀ k : Fin m, k ≠ j → ∀ᶠ w in 𝓝 (z + e * ⟨x, x * t j x⟩),
      (e⁻¹ * (w - z)).im ≠ (e⁻¹ * (w - z)).re * t k (e⁻¹ * (w - z)).re := fun k hkj => by
    have hne0 : x * t j x ≠ x * t k x := fun h => hkj <|
      (ht_mono x hx).injective (mul_left_cancel₀ hxn h.symm)
    have htk_c : ContinuousAt (t k) ((e⁻¹ * (z + e * ⟨x, x * t j x⟩ - z)).re) := by
      rw [hpt_y]
      exact ((ht_cd k).contDiffAt (isOpen_Ioo.mem_nhds hx)).continuousAt
    have hre_c : ContinuousAt (fun w : ℂ => (e⁻¹ * (w - z)).re) (z + e * ⟨x, x * t j x⟩) :=
      (Complex.continuous_re.comp hy_c).continuousAt
    have hck : ContinuousAt (fun w : ℂ => (e⁻¹ * (w - z)).im - (e⁻¹ * (w - z)).re * t k (e⁻¹ * (w - z)).re)
        (z + e * ⟨x, x * t j x⟩) :=
      (Complex.continuous_im.comp hy_c).continuousAt.sub
        (hre_c.mul (htk_c.comp (f := fun w : ℂ => (e⁻¹ * (w - z)).re) hre_c))
    exact (hck.tendsto.eventually (isOpen_ne.mem_nhds (by
      change (e⁻¹ * _).im - (e⁻¹ * _).re * t k (e⁻¹ * _).re ≠ 0
      rw [hpt_y]; exact sub_ne_zero.mpr hne0))).mono fun w hw => sub_ne_zero.mp hw
  have hnb3' : ∀ᶠ w in 𝓝 (z + e * ⟨x, x * t j x⟩),
      ∀ k : Fin m, k ≠ j → (e⁻¹ * (w - z)).im ≠ (e⁻¹ * (w - z)).re * t k (e⁻¹ * (w - z)).re :=
    eventually_all.mpr fun k => by
      by_cases hkj : k = j
      · exact Eventually.of_forall fun _ h => absurd hkj h
      · exact (hnb3 k hkj).mono fun _ h _ => h
  have hgood : ∀ᶠ w in 𝓝 (z + e * ⟨x, x * t j x⟩),
      (let y := e⁻¹ * (w - z)
       y.re ∈ Set.Ioo (-δ_x) δ_x ∧ y.im ∈ Set.Ioo (-δ_y) δ_y ∧
       y.re ≠ 0 ∧ ∀ k : Fin m, k ≠ j → y.im ≠ y.re * t k y.re) := by
    filter_upwards [hnb1, hnb2, hnb3'] with w h1 h2 h3
    exact ⟨h1.1, h1.2, h2, h3⟩
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff.mp hgood
  refine ⟨ρ, hρ_pos, fun w hw => ?_⟩
  obtain ⟨hw_re, hw_im, hw_xn, hw_sep⟩ := hρ hw
  have hwa := hzero_iff w hw_re hw_im
  constructor
  · intro hacc
    rcases hwa.mp hacc.1 with rfl | ⟨k, _, s, _, hs_eq⟩
    · simp at hw_xn
    · have hsy : e⁻¹ * (w - z) = ⟨s, s * t k s⟩ := by
        rw [hs_eq, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
      have hsre : (e⁻¹ * (w - z)).re = s := by rw [hsy]
      have hsim : (e⁻¹ * (w - z)).im = s * t k s := by rw [hsy]
      have hkj : k = j := by
        by_contra hne_kj; exact hw_sep k hne_kj (by rw [hsre, hsim])
      subst hkj; rw [hsre, hsim]
  · intro him_eq
    set s := (e⁻¹ * (w - z)).re
    have hw_eq : w = z + e * ⟨s, s * t j s⟩ := by
      have hy : e⁻¹ * (w - z) = ⟨s, s * t j s⟩ := Complex.ext rfl him_eq
      rw [← hy, ← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]; ring
    refine ⟨hwa.mpr (Or.inr ⟨j, hjS, s, hw_re, hw_eq⟩), fun ε hε => ?_⟩
    let pt : ℝ → ℂ := fun r => z + e * ((r : ℂ) + ((r * t j r : ℝ) : ℂ) * Complex.I)
    have hpt_eq : ∀ r : ℝ, pt r = z + e * ⟨r, r * t j r⟩ := fun r => by
      dsimp only [pt]; congr 1; congr 1; apply Complex.ext <;> simp
    have hcont : ContinuousAt pt s :=
      continuousAt_const.add (continuousAt_const.mul
        (Complex.continuous_ofReal.continuousAt.add
          ((Complex.continuous_ofReal.continuousAt.comp
            (continuousAt_id.mul ((ht_cd j).contDiffAt (isOpen_Ioo.mem_nhds hw_re)).continuousAt)).mul
            continuousAt_const)))
    obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hcont ε hε
    obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.isOpen_iff.mp isOpen_Ioo s hw_re
    set s' := s + min η₁ η₂ / 2
    have hmin_pos : 0 < min η₁ η₂ := lt_min hη₁_pos hη₂_pos
    have hsd : dist s' s < min η₁ η₂ := by
      rw [Real.dist_eq, show s' - s = min η₁ η₂ / 2 by ring, abs_of_pos (half_pos hmin_pos)]; linarith
    have hs'_ball : pt s' ∈ Metric.ball w ε := by
      rw [hw_eq, ← hpt_eq s]; exact Metric.mem_ball.mpr (hη₁ (lt_of_lt_of_le hsd (min_le_left _ _)))
    have hs'_Ioo : s' ∈ Set.Ioo (-δ_x) δ_x :=
      hη₂ (Metric.mem_ball.mpr (lt_of_lt_of_le hsd (min_le_right _ _)))
    refine ⟨pt s', hs'_ball, fun heq => ?_, ?_⟩
    · have h0 : e * (((s' : ℂ) + ((s' * t j s' : ℝ) : ℂ) * Complex.I) -
          ((s : ℂ) + ((s * t j s : ℝ) : ℂ) * Complex.I)) = 0 := by
        rw [hw_eq, ← hpt_eq s] at heq; dsimp only [pt] at heq; linear_combination heq
      have h1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left he_ne)
      have hsx : s' = s := by simpa using congrArg Complex.re h1
      dsimp only [s'] at hsx; linarith
    · have hy' : e⁻¹ * (pt s' - z) = ⟨s', s' * t j s'⟩ := by
        rw [hpt_eq s', add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
      refine (hzero_iff _ (by change (e⁻¹ * _).re ∈ _; rw [hy']; exact hs'_Ioo)
        (by change (e⁻¹ * _).im ∈ _; rw [hy']; exact abs_lt.mp (ht_bd j s' hs'_Ioo))).mpr
        (Or.inr ⟨j, hjS, s', hs'_Ioo, hpt_eq s'⟩)

/-- Local structure of `accumZeros u` around any `z ∈ accumZeros u`:
    rotation `e = exp(I * θ)`, open box `(-δ_x, δ_x) × (-δ_y, δ_y)`, nonempty finite set `S`
    of real-analytic curves `x ↦ z + e * ⟨x, x * t j x⟩` giving the exact zeros in the box. -/
lemma local_accumZeros_chart {c_pot : ℝ} (hc_pos : 0 < c_pot) {u : ℂ → ℂ}
    (hgl : SatisfiesEntireGL c_pot u) (hne : ¬(∀ z : ℂ, u z = 0))
    {z : ℂ} (hz : z ∈ accumZeros u) :
    ∃ (θ : ℝ) (m : ℕ) (δ_x δ_y : ℝ) (t : Fin m → ℝ → ℝ) (S : Finset (Fin m)),
      1 ≤ m ∧ 0 < δ_x ∧ 0 < δ_y ∧ S.Nonempty ∧
      (∀ j : Fin m, AnalyticAt ℝ (t j) 0 ∧ ContDiffOn ℝ sm (t j) (Set.Ioo (-δ_x) δ_x)) ∧
      (∀ x ∈ Set.Ioo (-δ_x) δ_x, StrictMono (fun j => t j x)) ∧
      (∀ j : Fin m, ∀ x ∈ Set.Ioo (-δ_x) δ_x, |x * t j x| < δ_y) ∧
      (let e := Complex.exp (Complex.I * (θ : ℂ))
       let box := {w : ℂ | let y := e⁻¹ * (w - z); y.re ∈ Set.Ioo (-δ_x) δ_x ∧ y.im ∈ Set.Ioo (-δ_y) δ_y}
       (∀ w ∈ box, u w = 0 ↔
         w = z ∨ ∃ j ∈ S, ∃ x ∈ Set.Ioo (-δ_x) δ_x, w = z + e * ⟨x, x * t j x⟩) ∧
       (∀ w ∈ box, w ∈ accumZeros u ↔
         w = z ∨ ∃ j ∈ S, ∃ x ∈ Set.Ioo (-δ_x) δ_x, w = z + e * ⟨x, x * t j x⟩) ∧
       (∀ j ∈ S, ∀ x ∈ Set.Ioo (-δ_x) δ_x,
         (z + e * ⟨x, x * t j x⟩) ∈ box ∧
         (x ≠ 0 → ∃ r : ℝ, 0 < r ∧ ∀ w ∈ Metric.ball (z + e * ⟨x, x * t j x⟩) r,
           w ∈ accumZeros u ↔ (e⁻¹ * (w - z)).im = (e⁻¹ * (w - z)).re * t j (e⁻¹ * (w - z)).re))) := by
  classical
  have hmt := satisfiesEntireGL_magTrans hgl z
  have hmt0 : magTrans z u 0 = 0 := by simp [magTrans, hz.1]
  have hmt_ne : ¬(∀ w : ℂ, magTrans z u w = 0) := fun hall => hne fun w => by
    have := hall (w - z); dsimp [magTrans] at this
    rw [show z + (w - z) = w by ring] at this
    exact (mul_eq_zero.mp this).resolve_left (Complex.exp_ne_zero _)
  obtain ⟨θ, c, m, δ₀, δ_y, q, t, hc_norm, hm1, hδ₀, hδy, hv_gl, _, hq_nz, ht_an, ht_mono, ht_bd, hU_eq, hV_an⟩ :=
    entireGL_local_factor hc_pos hmt hmt0 hmt_ne
  set e : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  set v : ℂ → ℂ := magRot θ (fun w => c * magTrans z u w)
  have hdich : ∀ j : Fin m,
      (∀ᶠ x in 𝓝 (0 : ℝ), (v ⟨x, x * t j x⟩).im = 0) ∨
      (∀ᶠ x in 𝓝[≠] (0 : ℝ), (v ⟨x, x * t j x⟩).im ≠ 0) := fun j =>
    (hV_an j).eventually_eq_zero_or_eventually_ne_zero
  let S : Finset (Fin m) := Finset.univ.filter fun j => ∀ᶠ x in 𝓝 (0 : ℝ), (v ⟨x, x * t j x⟩).im = 0
  have hev_j : ∀ j : Fin m, ∀ᶠ x in 𝓝 (0 : ℝ),
      (j ∈ S → (v ⟨x, x * t j x⟩).im = 0) ∧
      (j ∉ S → x ≠ 0 → (v ⟨x, x * t j x⟩).im ≠ 0) := fun j => by
    by_cases hj : j ∈ S
    · filter_upwards [(Finset.mem_filter.mp hj).2] with x hx
      exact ⟨fun _ => hx, fun h => absurd hj h⟩
    · have hnot : ¬(∀ᶠ x in 𝓝 (0 : ℝ), (v ⟨x, x * t j x⟩).im = 0) :=
        fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hne_ev := (hdich j).resolve_left hnot
      rw [eventually_nhdsWithin_iff] at hne_ev
      filter_upwards [hne_ev] with x hx
      exact ⟨fun h => absurd h hj, fun _ hxn => hx hxn⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.eventually_nhds_iff.mp (eventually_all.mpr hev_j)
  set δ_x : ℝ := min δ₀ δ₁
  have hδx_pos : 0 < δ_x := lt_min hδ₀ hδ₁_pos
  have hδx_le0 : δ_x ≤ δ₀ := min_le_left _ _
  have hδx_le1 : δ_x ≤ δ₁ := min_le_right _ _
  have hzero_iff : ∀ w : ℂ,
      let y := e⁻¹ * (w - z)
      y.re ∈ Set.Ioo (-δ_x) δ_x → y.im ∈ Set.Ioo (-δ_y) δ_y →
      (u w = 0 ↔ w = z ∨ ∃ j ∈ S, ∃ x ∈ Set.Ioo (-δ_x) δ_x, w = z + e * ⟨x, x * t j x⟩) := by
    intro w y hre him
    have hre0 : y.re ∈ Set.Ioo (-δ₀) δ₀ := ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hvw : v ⟨y.re, y.im⟩ = 0 ↔ u w = 0 := by
      dsimp [v, magRot, magTrans]
      rw [show (⟨y.re, y.im⟩ : ℂ) = y by apply Complex.ext <;> simp,
          show e * y = w - z by dsimp [y]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul],
          show z + (w - z) = w by ring]
      constructor
      · intro h0
        have hc_ne : c ≠ 0 := by intro hc0; rw [hc0, norm_zero] at hc_norm; norm_num at hc_norm
        exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hc_ne)).resolve_left (Complex.exp_ne_zero _)
      · intro hu0; simp [hu0]
    rw [← hvw]
    constructor
    · intro hv0
      by_cases hxn : y.re = 0
      · have hU0 := congrArg Complex.re hv0; simp at hU0
        have hfac := hU_eq (y.re, y.im) ⟨hre0, him⟩
        dsimp only at hfac
        rw [hU0, hxn] at hfac; simp only [zero_mul, sub_zero] at hfac
        have hp0 := (mul_eq_zero.mp hfac.symm).resolve_left (by simpa [hxn] using hq_nz (y.re, y.im) ⟨hre0, him⟩)
        have hym : y.im = 0 := by
          obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp0; exact hj
        left
        have hy0 : y = 0 := Complex.ext hxn hym
        have : w - z = 0 := by
          calc w - z = e * y := by dsimp [y]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]
            _ = 0 := by rw [hy0, mul_zero]
        exact sub_eq_zero.mp this
      · have hU0 := congrArg Complex.re hv0; simp at hU0
        have hV0 := congrArg Complex.im hv0; simp at hV0
        have hfac := hU_eq (y.re, y.im) ⟨hre0, him⟩
        dsimp only at hfac
        rw [hU0] at hfac
        have hp0 := (mul_eq_zero.mp hfac.symm).resolve_left (hq_nz (y.re, y.im) ⟨hre0, him⟩)
        obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hp0
        have hyim : y.im = y.re * t j y.re := by linarith
        have hjS : j ∈ S := by
          by_contra hnot
          have hd := hδ₁ (by rw [dist_zero_right, Real.norm_eq_abs]; exact lt_of_lt_of_le (abs_lt.mpr hre) hδx_le1) j
          exact hd.2 hnot hxn (by rwa [← hyim])
        right
        refine ⟨j, hjS, y.re, hre, ?_⟩
        rw [← hyim, show (⟨y.re, y.im⟩ : ℂ) = y by apply Complex.ext <;> simp,
            show e * y = w - z by dsimp [y]; rw [← mul_assoc, mul_inv_cancel₀ he_ne, one_mul]]; ring
    · rintro (rfl | ⟨j, hjS, x, hx, rfl⟩)
      · have hy0 : y = 0 := by simp [y]
        rw [show (⟨y.re, y.im⟩ : ℂ) = 0 by rw [hy0]]
        dsimp [v, magRot, magTrans]; simp [hz.1]
      · have hy_eq : e⁻¹ * (z + e * ⟨x, x * t j x⟩ - z) = ⟨x, x * t j x⟩ := by
          rw [add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
        have hre_x : y.re = x := by change (e⁻¹ * (z + e * ⟨x, x * t j x⟩ - z)).re = x; rw [hy_eq]
        have him_x : y.im = x * t j x := by change (e⁻¹ * (z + e * ⟨x, x * t j x⟩ - z)).im = x * t j x; rw [hy_eq]
        rw [hre_x, him_x]
        apply Complex.ext
        · have hfac := hU_eq (x, x * t j x) ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
            abs_lt.mp (ht_bd j x ⟨by linarith [hx.1], by linarith [hx.2]⟩)⟩
          dsimp only at hfac
          rw [show (∏ k : Fin m, (x * t j x - x * t k x)) = 0 from
            Finset.prod_eq_zero (Finset.mem_univ j) (sub_self _), mul_zero] at hfac
          simpa using hfac
        · have hd := hδ₁ (by rw [dist_zero_right, Real.norm_eq_abs]; exact lt_of_lt_of_le (abs_lt.mpr hx) hδx_le1) j
          simpa using hd.1 hjS
  have hS_ne : S.Nonempty := by
    obtain ⟨w, hwb, hwz, huw⟩ := hz.2 (min δ_x δ_y) (lt_min hδx_pos hδy)
    set y := e⁻¹ * (w - z)
    have hyn : ‖y‖ < min δ_x δ_y := by
      dsimp [y]; rw [norm_mul, norm_inv, he_norm, inv_one, one_mul]
      simpa [Metric.mem_ball, dist_eq_norm] using hwb
    have hre : y.re ∈ Set.Ioo (-δ_x) δ_x := abs_lt.mp <|
      lt_of_le_of_lt (Complex.abs_re_le_norm y) (lt_of_lt_of_le hyn (min_le_left _ _))
    have him : y.im ∈ Set.Ioo (-δ_y) δ_y := abs_lt.mp <|
      lt_of_le_of_lt (Complex.abs_im_le_norm y) (lt_of_lt_of_le hyn (min_le_right _ _))
    rcases (hzero_iff w hre him).mp huw with rfl | ⟨j, hjS, _⟩
    · exact absurd rfl hwz
    · exact ⟨j, hjS⟩
  refine ⟨θ, m, δ_x, δ_y, t, S, hm1, hδx_pos, hδy, hS_ne,
    fun j => ⟨(ht_an j).1, (ht_an j).2.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩⟩,
    fun x hx => ht_mono x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
    fun j x hx => ht_bd j x ⟨by linarith [hx.1], by linarith [hx.2]⟩, ?_, ?_, ?_⟩
  · exact fun w hw => hzero_iff w hw.1 hw.2
  · intro w hw
    constructor
    · intro hwa; exact (hzero_iff w hw.1 hw.2).mp hwa.1
    · rintro (rfl | ⟨j, hjS, x, hx, rfl⟩)
      · exact hz
      · let pt : ℝ → ℂ := fun r => z + e * ((r : ℂ) + ((r * t j r : ℝ) : ℂ) * Complex.I)
        have hpt_eq : ∀ r : ℝ, pt r = z + e * ⟨r, r * t j r⟩ := fun r => by
          dsimp only [pt]; congr 1; congr 1; apply Complex.ext <;> simp
        refine ⟨(hzero_iff _ hw.1 hw.2).mpr (Or.inr ⟨j, hjS, x, hx, rfl⟩), fun ρ hρ => ?_⟩
        have hcont : ContinuousAt pt x :=
          continuousAt_const.add (continuousAt_const.mul
            (Complex.continuous_ofReal.continuousAt.add
              ((Complex.continuous_ofReal.continuousAt.comp
                (continuousAt_id.mul ((ht_an j).2.contDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hx.1], by linarith [hx.2]⟩)).continuousAt)).mul
                continuousAt_const)))
        obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hcont ρ hρ
        obtain ⟨η₂, hη₂_pos, hη₂⟩ := Metric.isOpen_iff.mp isOpen_Ioo x hx
        set s := x + min η₁ η₂ / 2
        have hmin_pos : 0 < min η₁ η₂ := lt_min hη₁_pos hη₂_pos
        have hsd : dist s x < min η₁ η₂ := by
          rw [Real.dist_eq, show s - x = min η₁ η₂ / 2 by ring, abs_of_pos (half_pos hmin_pos)]; linarith
        have hpt_ball : pt s ∈ Metric.ball (pt x) ρ :=
          Metric.mem_ball.mpr (hη₁ (lt_of_lt_of_le hsd (min_le_left _ _)))
        have hs_Ioo : s ∈ Set.Ioo (-δ_x) δ_x :=
          hη₂ (Metric.mem_ball.mpr (lt_of_lt_of_le hsd (min_le_right _ _)))
        refine ⟨pt s, by simpa only [hpt_eq] using hpt_ball, fun heq => ?_, ?_⟩
        · have h0 : e * (((s : ℂ) + ((s * t j s : ℝ) : ℂ) * Complex.I) -
              ((x : ℂ) + ((x * t j x : ℝ) : ℂ) * Complex.I)) = 0 := by
            rw [← hpt_eq x] at heq; dsimp only [pt] at heq; linear_combination heq
          have h1 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left he_ne)
          have hsx : s = x := by simpa using congrArg Complex.re h1
          dsimp only [s] at hsx; linarith
        · have hs_y : (e⁻¹ * (pt s - z)) = ⟨s, s * t j s⟩ := by
            rw [hpt_eq s, add_sub_cancel_left, ← mul_assoc, inv_mul_cancel₀ he_ne, one_mul]
          refine (hzero_iff _ ?_ ?_).mpr (Or.inr ⟨j, hjS, s, hs_Ioo, hpt_eq s⟩)
          · rw [hs_y]; exact hs_Ioo
          · rw [hs_y]
            exact abs_lt.mp (ht_bd j s ⟨by linarith [hs_Ioo.1], by linarith [hs_Ioo.2]⟩)
  · exact mv1_chart_branch_sep he_ne
      (fun j => (ht_an j).2.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun x hx => ht_mono x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (fun j x hx => ht_bd j x ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      hzero_iff

/-- Transverse jump of `segAng a b` along a smooth curve crossing the midpoint of `[a, b]`. -/
lemma segAng_tendsto_across {a b p : ℂ} (hab : a ≠ b)
    (hmid : p = (a + b) / 2)
    {γ : ℝ → ℂ} {x₁ : ℝ} (hγp : γ x₁ = p)
    (hγd : HasDerivAt γ (deriv γ x₁) x₁)
    (htrans : 0 < (deriv γ x₁ / (b - a)).im) :
    Tendsto (fun x => segAng a b (γ x)) (𝓝[>] x₁) (𝓝 Real.pi) ∧
    Tendsto (fun x => segAng a b (γ x)) (𝓝[<] x₁) (𝓝 (-Real.pi)) := by
  set d := b - a
  have hd : d ≠ 0 := sub_ne_zero.mpr hab.symm
  let U : ℝ → ℝ := fun x => ((a - γ x) / d).re
  let V : ℝ → ℝ := fun x => ((a - γ x) / d).im
  have hU0 : U x₁ = -1 / 2 := by
    dsimp [U]; rw [hγp, hmid]
    rw [show (a - (a + b) / 2) / (b - a) = (-1 / 2 : ℂ) by field_simp [hd]; ring]
    norm_num
  have hV0 : V x₁ = 0 := by
    dsimp [V]; rw [hγp, hmid]
    rw [show (a - (a + b) / 2) / (b - a) = (-1 / 2 : ℂ) by field_simp [hd]; ring]
    norm_num
  have hVd : HasDerivAt V (-(deriv γ x₁ / d).im) x₁ := by
    have h1 : HasDerivAt (fun x : ℝ => (a - γ x) / d) (-deriv γ x₁ / d) x₁ :=
      (hγd.const_sub a).div_const d
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x₁ h1).congr_deriv (by
      change (-deriv γ x₁ / d).im = -(deriv γ x₁ / d).im
      rw [neg_div, Complex.neg_im])
  have hU_cont : ContinuousAt U x₁ :=
    (Complex.continuous_re.comp ((continuous_const.sub continuous_id).div_const d)).continuousAt.comp hγd.continuousAt
  have hV_cont : ContinuousAt V x₁ := hVd.continuousAt
  have hV_neg : ∀ᶠ x in 𝓝[>] x₁, V x < 0 := by
    have hslope : Tendsto (fun x => (V x - V x₁) / (x - x₁)) (𝓝[>] x₁) (𝓝 (-(deriv γ x₁ / d).im)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hVd).mono_left
        (nhdsWithin_mono x₁ fun _ (h : _ ∈ Set.Ioi x₁) => (Set.mem_Ioi.mp h).ne')).congr
        fun x => by simp [slope_def_field]
    filter_upwards [hslope.eventually (Iio_mem_nhds (show -(deriv γ x₁ / d).im < 0 by linarith [htrans])), self_mem_nhdsWithin] with x hx hgt
    rw [hV0, sub_zero, div_neg_iff] at hx
    rcases hx with ⟨_, h⟩ | ⟨h, _⟩
    · linarith [Set.mem_Ioi.mp hgt]
    · exact h
  have hV_pos : ∀ᶠ x in 𝓝[<] x₁, 0 < V x := by
    have hslope : Tendsto (fun x => (V x - V x₁) / (x - x₁)) (𝓝[<] x₁) (𝓝 (-(deriv γ x₁ / d).im)) :=
      ((hasDerivAt_iff_tendsto_slope.mp hVd).mono_left
        (nhdsWithin_mono x₁ fun _ (h : _ ∈ Set.Iio x₁) => (Set.mem_Iio.mp h).ne)).congr
        fun x => by simp [slope_def_field]
    filter_upwards [hslope.eventually (Iio_mem_nhds (show -(deriv γ x₁ / d).im < 0 by linarith [htrans])), self_mem_nhdsWithin] with x hx hlt
    rw [hV0, sub_zero, div_neg_iff] at hx
    rcases hx with ⟨h, _⟩ | ⟨_, h⟩
    · exact h
    · linarith [Set.mem_Iio.mp hlt]
  have hU_band : ∀ᶠ x in 𝓝 x₁, U x < -1 / 4 ∧ -3 / 4 < U x :=
    (hU_cont.tendsto.eventually (isOpen_Iio.mem_nhds (by linarith : U x₁ < -1 / 4))).and
    (hU_cont.tendsto.eventually (isOpen_Ioi.mem_nhds (by linarith : -3 / 4 < U x₁)))
  have hnot_of_V : ∀ x, V x ≠ 0 → γ x ∉ closedSeg a b := fun x hv ⟨t, _, ht⟩ => by
    apply hv; dsimp [V]
    rw [ht, show (a - (a + (t : ℂ) * (b - a))) / d = (-(t : ℂ)) by
      have : a - (a + (t : ℂ) * (b - a)) = -(t : ℂ) * d := by dsimp [d]; ring
      rw [this, mul_div_cancel_right₀ _ hd]]
    simp
  constructor
  · have hV_0m : Tendsto V (𝓝[>] x₁) (𝓝[<] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [hV0] using hV_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi x₁))) hV_neg
    have h1 : Tendsto (fun x => U x / V x) (𝓝[>] x₁) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hM' : 0 < max M 1 := by positivity
      set B : ℝ := 1 / (4 * max M 1)
      have hB_pos : 0 < B := by dsimp [B]; positivity
      filter_upwards [nhdsWithin_le_nhds hU_band, hV_neg,
        hV_0m.eventually (nhdsWithin_le_nhds (Ioi_mem_nhds (show -B < 0 by linarith)))]
        with x hU hVn hVb
      have hpos : 0 < -V x := by linarith
      have : M ≤ max M 1 := le_max_left _ _
      have hdiv : (1 / 4 : ℝ) / (-V x) ≥ max M 1 := by
        rw [ge_iff_le, le_div_iff₀ hpos]
        have hlt1 : -V x < B := by linarith
        have hlt2 := mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 4 * max M 1)
        have heq : 4 * max M 1 * B = 1 := by dsimp [B]; field_simp [hM'.ne']
        linarith
      have : (1 / 4 : ℝ) / (-V x) ≤ U x / V x := by
        rw [show U x / V x = (-U x) / (-V x) by ring]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
      linarith
    have h2 : Tendsto (fun x => (U x + 1) / V x) (𝓝[>] x₁) atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      have hM' : 0 < max (-M) 1 := by positivity
      set B : ℝ := 1 / (4 * max (-M) 1)
      have hB_pos : 0 < B := by dsimp [B]; positivity
      filter_upwards [nhdsWithin_le_nhds hU_band, hV_neg,
        hV_0m.eventually (nhdsWithin_le_nhds (Ioi_mem_nhds (show -B < 0 by linarith)))]
        with x hU hVn hVb
      have hpos : 0 < -V x := by linarith
      have : -M ≤ max (-M) 1 := le_max_left _ _
      have hdiv : (1 / 4 : ℝ) / (-V x) ≥ max (-M) 1 := by
        rw [ge_iff_le, le_div_iff₀ hpos]
        have hlt1 : -V x < B := by linarith
        have hlt2 := mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 4 * max (-M) 1)
        have heq : 4 * max (-M) 1 * B = 1 := by dsimp [B]; field_simp [hM'.ne']
        linarith
      have : (U x + 1) / V x ≤ -((1 / 4 : ℝ) / (-V x)) := by
        rw [show (U x + 1) / V x = -(U x + 1) / (-V x) by ring, ← neg_div]
        exact div_le_div_of_nonneg_right (by linarith) hpos.le
      linarith
    have ht1 : Tendsto (fun x => Real.arctan (U x / V x)) (𝓝[>] x₁) (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp h1)
    have ht2 : Tendsto (fun x => Real.arctan ((U x + 1) / V x)) (𝓝[>] x₁) (𝓝 (-(Real.pi / 2))) :=
      tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atBot.comp h2)
    have hev : (fun x => segAng a b (γ x)) =ᶠ[𝓝[>] x₁]
        fun x => Real.arctan (U x / V x) - Real.arctan ((U x + 1) / V x) := by
      filter_upwards [hV_neg] with x hVn
      exact (segAng_eq_arctan hab (hnot_of_V x hVn.ne)).1 hVn.ne
    have ht : Tendsto (fun x => Real.arctan (U x / V x) - Real.arctan ((U x + 1) / V x)) (𝓝[>] x₁) (𝓝 Real.pi) := by
      rw [show Real.pi = Real.pi / 2 - -(Real.pi / 2) by ring]
      exact ht1.sub ht2
    exact ht.congr' hev.symm
  · have hV_0p : Tendsto V (𝓝[<] x₁) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa [hV0] using hV_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio x₁))) hV_pos
    have h1 : Tendsto (fun x => U x / V x) (𝓝[<] x₁) atBot := by
      rw [Filter.tendsto_atBot]
      intro M
      have hM' : 0 < max (-M) 1 := by positivity
      set B : ℝ := 1 / (4 * max (-M) 1)
      have hB_pos : 0 < B := by dsimp [B]; positivity
      filter_upwards [nhdsWithin_le_nhds hU_band, hV_pos,
        hV_0p.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hB_pos))]
        with x hU hVp hVb
      have : -M ≤ max (-M) 1 := le_max_left _ _
      have hdiv : (1 / 4 : ℝ) / V x ≥ max (-M) 1 := by
        rw [ge_iff_le, le_div_iff₀ hVp]
        have hlt1 : V x < B := hVb
        have hlt2 := mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 4 * max (-M) 1)
        have heq : 4 * max (-M) 1 * B = 1 := by dsimp [B]; field_simp [hM'.ne']
        linarith
      have : U x / V x ≤ -((1 / 4 : ℝ) / V x) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (by linarith) hVp.le
      linarith
    have h2 : Tendsto (fun x => (U x + 1) / V x) (𝓝[<] x₁) atTop := by
      rw [Filter.tendsto_atTop]
      intro M
      have hM' : 0 < max M 1 := by positivity
      set B : ℝ := 1 / (4 * max M 1)
      have hB_pos : 0 < B := by dsimp [B]; positivity
      filter_upwards [nhdsWithin_le_nhds hU_band, hV_pos,
        hV_0p.eventually (nhdsWithin_le_nhds (Iio_mem_nhds hB_pos))]
        with x hU hVp hVb
      have : M ≤ max M 1 := le_max_left _ _
      have hdiv : (1 / 4 : ℝ) / V x ≥ max M 1 := by
        rw [ge_iff_le, le_div_iff₀ hVp]
        have hlt1 : V x < B := hVb
        have hlt2 := mul_lt_mul_of_pos_left hlt1 (by positivity : 0 < 4 * max M 1)
        have heq : 4 * max M 1 * B = 1 := by dsimp [B]; field_simp [hM'.ne']
        linarith
      have : (1 / 4 : ℝ) / V x ≤ (U x + 1) / V x :=
        div_le_div_of_nonneg_right (by linarith) hVp.le
      linarith
    have ht1 : Tendsto (fun x => Real.arctan (U x / V x)) (𝓝[<] x₁) (𝓝 (-(Real.pi / 2))) :=
      tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atBot.comp h1)
    have ht2 : Tendsto (fun x => Real.arctan ((U x + 1) / V x)) (𝓝[<] x₁) (𝓝 (Real.pi / 2)) :=
      tendsto_nhds_of_tendsto_nhdsWithin (Real.tendsto_arctan_atTop.comp h2)
    have hev : (fun x => segAng a b (γ x)) =ᶠ[𝓝[<] x₁]
        fun x => Real.arctan (U x / V x) - Real.arctan ((U x + 1) / V x) := by
      filter_upwards [hV_pos] with x hVp
      exact (segAng_eq_arctan hab (hnot_of_V x hVp.ne')).1 hVp.ne'
    have ht : Tendsto (fun x => Real.arctan (U x / V x) - Real.arctan ((U x + 1) / V x)) (𝓝[<] x₁) (𝓝 (-Real.pi)) := by
      rw [show -Real.pi = -(Real.pi / 2) - Real.pi / 2 by ring]
      exact ht1.sub ht2
    exact ht.congr' hev.symm

end GeoMV1
