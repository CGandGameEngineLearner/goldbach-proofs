import Mathlib
import Conjectures.EdgePublic.GeoSmoothSignedWindingDiscCount.MV1NoArcA

open MeasureTheory Filter Topology Real
open scoped ContDiff BigOperators

namespace GeoMV1

open GeoFreeBdy

private lemma mv1_noarc_hpt {b M t : ℝ} (hb_pos : 0 < b) (hM0 : 0 ≤ M) (ht : |t| ≤ 1)
    {uT uTx uTy ψ : ℂ → ℂ} {z : ℂ} (hbd_u : ‖uT z‖ ≤ 1)
    (h3 : ‖dxc ψ z - Complex.I * (A0x z : ℂ) * ψ z‖ ≤ M)
    (h4 : ‖dyc ψ z - Complex.I * (A0y z : ℂ) * ψ z‖ ≤ M)
    (h5 : ‖ψ z‖ ≤ M)
    (hdx_t : dxc (fun w => (t : ℂ) * ψ w) z = (t : ℂ) * dxc ψ z)
    (hdy_t : dyc (fun w => (t : ℂ) * ψ w) z = (t : ℂ) * dyc ψ z) :
    let cx := uTx z - Complex.I * (A0x z : ℂ) * uT z
    let cy := uTy z - Complex.I * (A0y z : ℂ) * uT z
    let px := dxc ψ z - Complex.I * (A0x z : ℂ) * ψ z
    let py := dyc ψ z - Complex.I * (A0y z : ℂ) * ψ z
    let lin := 2 * b * ((cx * starRingEnd ℂ px).re + (cy * starRingEnd ℂ py).re) -
      2 * (1 - ‖uT z‖ ^ 2) * (uT z * starRingEnd ℂ (ψ z)).re
    (b * (‖uTx z + dxc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0x z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2 +
          ‖uTy z + dyc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0y z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2) +
        (1 - ‖uT z + (t : ℂ) * ψ z‖ ^ 2) ^ 2 / 2) -
      (b * (‖cx‖ ^ 2 + ‖cy‖ ^ 2) + (1 - ‖uT z‖ ^ 2) ^ 2 / 2) ≤
      t * lin + t ^ 2 * (2 * b * M ^ 2 + (4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4)) := by
  intro cx cy px py lin
  have hx_eq : uTx z + dxc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0x z : ℂ) * (uT z + (t : ℂ) * ψ z) =
      cx + (t : ℂ) * px := by rw [hdx_t]; dsimp [cx, px]; ring
  have hy_eq : uTy z + dyc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0y z : ℂ) * (uT z + (t : ℂ) * ψ z) =
      cy + (t : ℂ) * py := by rw [hdy_t]; dsimp [cy, py]; ring
  have hsq_exp : ∀ a d : ℂ, ‖a + (t : ℂ) * d‖ ^ 2 = ‖a‖ ^ 2 + 2 * t * (a * starRingEnd ℂ d).re + t ^ 2 * ‖d‖ ^ 2 :=
    fun a d => by
      simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
      ring
  rw [hx_eq, hy_eq, hsq_exp cx px, hsq_exp cy py, hsq_exp (uT z) (ψ z)]
  have hpx2 : ‖px‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
  have hpy2 : ‖py‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h4 2
  have hkin_rem : b * (t ^ 2 * ‖px‖ ^ 2 + t ^ 2 * ‖py‖ ^ 2) ≤ t ^ 2 * (2 * b * M ^ 2) := by
    calc b * (t ^ 2 * ‖px‖ ^ 2 + t ^ 2 * ‖py‖ ^ 2)
        = t ^ 2 * b * (‖px‖ ^ 2 + ‖py‖ ^ 2) := by ring
      _ ≤ t ^ 2 * b * (M ^ 2 + M ^ 2) := mul_le_mul_of_nonneg_left (add_le_add hpx2 hpy2) (by positivity)
      _ = t ^ 2 * (2 * b * M ^ 2) := by ring
  set p := 2 * (uT z * starRingEnd ℂ (ψ z)).re
  set q := ‖ψ z‖ ^ 2
  set a := 1 - ‖uT z‖ ^ 2
  have hp_bd : |p| ≤ 2 * M := by
    dsimp [p]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := Complex.abs_re_le_norm (uT z * starRingEnd ℂ (ψ z))
    rw [norm_mul, Complex.norm_conj] at this
    calc 2 * |(uT z * starRingEnd ℂ (ψ z)).re| ≤ 2 * (‖uT z‖ * ‖ψ z‖) := by linarith
      _ ≤ 2 * (1 * M) := mul_le_mul_of_nonneg_left (mul_le_mul hbd_u h5 (norm_nonneg _) zero_le_one) (by norm_num)
      _ = 2 * M := by ring
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq_bd : q ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h5 2
  have ha_bd : |a| ≤ 1 := abs_le.mpr ⟨by
    have := pow_le_pow_left₀ (norm_nonneg _) hbd_u 2; dsimp [a]; linarith,
    by dsimp [a]; linarith [sq_nonneg ‖uT z‖]⟩
  have hpot_id : ((a - (t * p + t ^ 2 * q)) ^ 2 - a ^ 2) / 2 =
      -t * a * p + t ^ 2 * (p ^ 2 / 2 - a * q + t * p * q + t ^ 2 * q ^ 2 / 2) := by ring
  have hpot_rem : p ^ 2 / 2 - a * q + t * p * q + t ^ 2 * q ^ 2 / 2 ≤
      4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4 := by
    have h1 : p ^ 2 / 2 ≤ 2 * M ^ 2 := by
      have : p ^ 2 ≤ (2 * M) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp_bd 2
      linarith
    have h2 : -a * q ≤ M ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show -a ≤ 1 by linarith [(abs_le.mp ha_bd).1]) hq0
      linarith
    have h3' : t * p * q ≤ 2 * M ^ 3 := by
      have := mul_le_mul (mul_le_mul ht hp_bd (abs_nonneg _) zero_le_one) hq_bd hq0 (by positivity)
      rw [← abs_of_nonneg hq0, ← abs_mul, ← abs_mul] at this
      calc t * p * q ≤ |t * p * q| := le_abs_self _
        _ ≤ 1 * (2 * M) * M ^ 2 := this
        _ = 2 * M ^ 3 := by ring
    have h4' : t ^ 2 * q ^ 2 / 2 ≤ M ^ 4 := by
      have ht2 : t ^ 2 ≤ 1 := by rw [← sq_abs]; simpa using pow_le_pow_left₀ (abs_nonneg _) ht 2
      have hq2 : q ^ 2 ≤ M ^ 4 := by
        calc q ^ 2 ≤ (M ^ 2) ^ 2 := pow_le_pow_left₀ hq0 hq_bd 2
          _ = M ^ 4 := by ring
      have := mul_le_mul ht2 hq2 (sq_nonneg _) zero_le_one
      have hM4 : 0 ≤ M ^ 4 := by positivity
      linarith
    have : 0 ≤ M ^ 2 := sq_nonneg M
    linarith
  have hrew_pot : (1 - (‖uT z‖ ^ 2 + 2 * t * (uT z * starRingEnd ℂ (ψ z)).re + t ^ 2 * ‖ψ z‖ ^ 2)) ^ 2 / 2 -
      (1 - ‖uT z‖ ^ 2) ^ 2 / 2 = ((a - (t * p + t ^ 2 * q)) ^ 2 - a ^ 2) / 2 := by dsimp [a, p, q]; ring
  have hlin_rew : t * lin =
      2 * b * t * (cx * starRingEnd ℂ px).re + 2 * b * t * (cy * starRingEnd ℂ py).re - t * a * p := by
    dsimp [lin, a, p]; ring
  have htr := mul_le_mul_of_nonneg_left hpot_rem (sq_nonneg t)
  linarith

open scoped Classical in
private lemma mv1_noarc_chi_cd_grad {u : ℂ → ℂ} (hu_cd : ContDiff ℝ sm u)
    {U₀ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₀_fr_u0 : ∀ z ∈ frontier U₀, u z = 0)
    {C_st : ℝ} (hCst : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ C_st)
    (χ : ℝ → ℂ → ℝ) (hχ_def : χ = fun ε z => if z ∈ U₀ then Real.smoothTransition (‖u z‖ / ε - 1) else 0) :
    (∀ ε : ℝ, 0 < ε → ContDiff ℝ sm (χ ε)) ∧
    (∀ (ε : ℝ) (_ : 0 < ε) (z : ℂ),
      (‖u z‖ < ε ∨ 2 * ε < ‖u z‖ ∨ z ∉ U₀ → dx (χ ε) z = 0 ∧ dy (χ ε) z = 0) ∧
      (dx (χ ε) z ^ 2 + dy (χ ε) z ^ 2) * ‖u z‖ ^ 2 ≤
        4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2)) := by
  subst hχ_def
  refine ⟨fun ε hε => ?_, fun ε hε z => ?_⟩
  · rw [contDiff_iff_contDiffAt]; intro z
    by_cases hzu : ‖u z‖ < ε
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((isOpen_lt (continuous_norm.comp hu_cd.continuous) continuous_const).mem_nhds hzu)
          fun w hw => ?_)
      dsimp only; split_ifs
      · exact Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact hw.le)
      · rfl
    · by_cases hzU : z ∈ U₀
      · have hpos : 0 < (u z).re ^ 2 + (u z).im ^ 2 := by
          have : (u z).re ^ 2 + (u z).im ^ 2 = ‖u z‖ ^ 2 := by
            rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
          rw [this]; nlinarith [not_lt.mp hzu]
        have hcd_norm : ContDiffAt ℝ sm (fun w : ℂ => ‖u w‖) z := by
          have heq : (fun w : ℂ => ‖u w‖) = fun w => Real.sqrt ((u w).re ^ 2 + (u w).im ^ 2) :=
            funext fun w => by rw [Complex.norm_eq_sqrt_sq_add_sq]
          rw [heq]
          exact (Real.contDiffAt_sqrt (n := smTop) hpos.ne').comp z
            (((Complex.reCLM.contDiff.comp hu_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu_cd).pow 2)).contDiffAt
        exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp z
          ((hcd_norm.div_const ε).sub contDiffAt_const)).congr_of_eventuallyEq
          (Filter.eventually_of_mem (hU₀_open.mem_nhds hzU) fun w hw => ite_eq_left hw)
      · have hz_ext : z ∈ (closure U₀)ᶜ := fun hcl => by
          have hu0 : u z = 0 := hU₀_fr_u0 z ⟨hcl, fun hi => hzU (interior_subset hi)⟩
          exact hzu (by simp [hu0, hε])
        exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hz_ext) fun w hw =>
            ite_eq_right (fun h => hw (subset_closure h)))
  · have hd_const : ∀ (c : ℝ), (∀ᶠ w in 𝓝 z, (if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) = c) →
        dx (fun w => if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) z = 0 ∧
        dy (fun w => if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) z = 0 := fun c hev => by
      have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
      have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
        continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
      have hevx' : ∀ᶠ w in 𝓝 (z + ((0 : ℝ) : ℂ)), (if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) = c := by
        rwa [Complex.ofReal_zero, add_zero]
      have hevy' : ∀ᶠ w in 𝓝 (z + Complex.I * ((0 : ℝ) : ℂ)), (if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) = c := by
        rwa [Complex.ofReal_zero, mul_zero, add_zero]
      have hx : (fun t : ℝ => if z + (t : ℂ) ∈ U₀ then Real.smoothTransition (‖u (z + (t : ℂ))‖ / ε - 1) else 0) =ᶠ[𝓝 0] fun _ => c :=
        hcx.tendsto.eventually hevx'
      have hy : (fun t : ℝ => if z + Complex.I * (t : ℂ) ∈ U₀ then Real.smoothTransition (‖u (z + Complex.I * (t : ℂ))‖ / ε - 1) else 0) =ᶠ[𝓝 0] fun _ => c :=
        hcy.tendsto.eventually hevy'
      exact ⟨by unfold dx; rw [hx.deriv_eq, deriv_const], by unfold dy; rw [hy.deriv_eq, deriv_const]⟩
    have hzero_case : ‖u z‖ < ε ∨ 2 * ε < ‖u z‖ ∨ z ∉ U₀ →
        dx (fun w => if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) z = 0 ∧
        dy (fun w => if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) z = 0 := by
      rintro (hlt | hgt | hnotU)
      · refine hd_const 0 (Filter.eventually_of_mem ((isOpen_lt (continuous_norm.comp hu_cd.continuous) continuous_const).mem_nhds hlt)
          fun w hw => ?_)
        split_ifs
        · exact Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact hw.le)
        · rfl
      · by_cases hzU : z ∈ U₀
        · refine hd_const 1 (Filter.eventually_of_mem ((hU₀_open.inter (isOpen_lt continuous_const (continuous_norm.comp hu_cd.continuous))).mem_nhds ⟨hzU, hgt⟩)
            fun w hw => ?_)
          rw [ite_eq_left hw.1]
          exact Real.smoothTransition.one_of_one_le (by
            have hgtw : 2 * ε < ‖u w‖ := hw.2
            have : 2 ≤ ‖u w‖ / ε := by rw [le_div_iff₀ hε]; linarith
            linarith)
        · have hz_ext : z ∈ (closure U₀)ᶜ := fun hcl => by
            have hu0 : u z = 0 := hU₀_fr_u0 z ⟨hcl, fun hi => hzU (interior_subset hi)⟩
            rw [hu0, norm_zero] at hgt; linarith
          refine hd_const 0 (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hz_ext) fun w hw =>
            ite_eq_right (fun h => hw (subset_closure h)))
      · by_cases hlt : ‖u z‖ < ε
        · refine hd_const 0 (Filter.eventually_of_mem ((isOpen_lt (continuous_norm.comp hu_cd.continuous) continuous_const).mem_nhds hlt)
            fun w hw => ?_)
          split_ifs
          · exact Real.smoothTransition.zero_of_nonpos (by rw [sub_nonpos, div_le_one hε]; exact hw.le)
          · rfl
        · have hz_ext : z ∈ (closure U₀)ᶜ := fun hcl => by
            have hu0 : u z = 0 := hU₀_fr_u0 z ⟨hcl, fun hi => hnotU (interior_subset hi)⟩
            exact hlt (by simp [hu0, hε])
          refine hd_const 0 (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hz_ext) fun w hw =>
            ite_eq_right (fun h => hw (subset_closure h)))
    refine ⟨hzero_case, ?_⟩
    by_cases hmid : ε ≤ ‖u z‖ ∧ ‖u z‖ ≤ 2 * ε ∧ z ∈ U₀
    · obtain ⟨hlo, hhi, hzU⟩ := hmid
      have hpos_sq : 0 < (u z).re ^ 2 + (u z).im ^ 2 := by
        have : (u z).re ^ 2 + (u z).im ^ 2 = ‖u z‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [this]; nlinarith
      have hn_dx : HasDerivAt (fun t : ℝ => ‖u (z + (t : ℂ))‖)
          (((u z).re * (dxc u z).re + (u z).im * (dxc u z).im) / ‖u z‖) 0 := by
        have hdu : HasDerivAt (fun t : ℝ => u (z + (t : ℂ))) (dxc u z) 0 := by
          have hl : HasDerivAt (fun t : ℝ => z + (t : ℂ)) 1 0 :=
            (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
          have hd := (diff_of_sm hu_cd (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
          rwa [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hu_cd z)] at hd
        have hsq : HasDerivAt (fun t : ℝ => (u (z + (t : ℂ))).re ^ 2 + (u (z + (t : ℂ))).im ^ 2)
            (2 * ((u z).re * (dxc u z).re + (u z).im * (dxc u z).im)) 0 := by
          have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdu).pow 2
          have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdu).pow 2
          exact (h1.add h2).congr_deriv (by simp; ring)
        refine ((Real.hasDerivAt_sqrt (by simpa using hpos_sq.ne')).comp (0 : ℝ) hsq).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [sq])
          |>.congr_deriv ?_
        simp only [Complex.ofReal_zero, add_zero]
        have hrt : Real.sqrt ((u z).re ^ 2 + (u z).im ^ 2) = ‖u z‖ := by
          rw [← Complex.norm_eq_sqrt_sq_add_sq]
        rw [hrt]; field_simp [(by linarith : ‖u z‖ ≠ 0)]
      have hn_dy : HasDerivAt (fun t : ℝ => ‖u (z + Complex.I * (t : ℂ))‖)
          (((u z).re * (dyc u z).re + (u z).im * (dyc u z).im) / ‖u z‖) 0 := by
        have hdu : HasDerivAt (fun t : ℝ => u (z + Complex.I * (t : ℂ))) (dyc u z) 0 := by
          have hl : HasDerivAt (fun t : ℝ => z + Complex.I * (t : ℂ)) Complex.I 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
          have hd := (diff_of_sm hu_cd (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
          rwa [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hu_cd z)] at hd
        have hsq : HasDerivAt (fun t : ℝ => (u (z + Complex.I * (t : ℂ))).re ^ 2 + (u (z + Complex.I * (t : ℂ))).im ^ 2)
            (2 * ((u z).re * (dyc u z).re + (u z).im * (dyc u z).im)) 0 := by
          have h1 := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdu).pow 2
          have h2 := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdu).pow 2
          exact (h1.add h2).congr_deriv (by simp; ring)
        refine ((Real.hasDerivAt_sqrt (by simpa using hpos_sq.ne')).comp (0 : ℝ) hsq).congr_of_eventuallyEq
          (Eventually.of_forall fun t => by rw [Complex.norm_eq_sqrt_sq_add_sq]; simp [sq])
          |>.congr_deriv ?_
        simp only [Complex.ofReal_zero, mul_zero, add_zero]
        have hrt : Real.sqrt ((u z).re ^ 2 + (u z).im ^ 2) = ‖u z‖ := by
          rw [← Complex.norm_eq_sqrt_sq_add_sq]
        rw [hrt]; field_simp [(by linarith : ‖u z‖ ≠ 0)]
      have hst_d := ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).differentiable one_ne_zero
        (‖u z‖ / ε - 1)).hasDerivAt
      have hev_x : (fun t : ℝ => if z + (t : ℂ) ∈ U₀ then Real.smoothTransition (‖u (z + (t : ℂ))‖ / ε - 1) else 0) =ᶠ[𝓝 0]
          fun t => Real.smoothTransition (‖u (z + (t : ℂ))‖ / ε - 1) := by
        have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
        have hm : ∀ᶠ w in 𝓝 (z + ((0 : ℝ) : ℂ)), w ∈ U₀ := by
          rw [Complex.ofReal_zero, add_zero]; exact hU₀_open.mem_nhds hzU
        exact (hcx.tendsto.eventually hm).mono fun t ht => ite_eq_left ht
      have hev_y : (fun t : ℝ => if z + Complex.I * (t : ℂ) ∈ U₀ then Real.smoothTransition (‖u (z + Complex.I * (t : ℂ))‖ / ε - 1) else 0) =ᶠ[𝓝 0]
          fun t => Real.smoothTransition (‖u (z + Complex.I * (t : ℂ))‖ / ε - 1) := by
        have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        have hm : ∀ᶠ w in 𝓝 (z + Complex.I * ((0 : ℝ) : ℂ)), w ∈ U₀ := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]; exact hU₀_open.mem_nhds hzU
        exact (hcy.tendsto.eventually hm).mono fun t ht => ite_eq_left ht
      have hdx_val : dx (fun w => if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) z =
          deriv Real.smoothTransition (‖u z‖ / ε - 1) *
          ((((u z).re * (dxc u z).re + (u z).im * (dxc u z).im) / ‖u z‖) / ε) := by
        have h0 : ‖u (z + ((0 : ℝ) : ℂ))‖ / ε - 1 = ‖u z‖ / ε - 1 := by simp
        unfold dx; rw [hev_x.deriv_eq]
        have hd := (HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hst_d) ((hn_dx.div_const ε).sub_const 1)).deriv
        rw [h0] at hd; exact hd
      have hdy_val : dy (fun w => if w ∈ U₀ then Real.smoothTransition (‖u w‖ / ε - 1) else 0) z =
          deriv Real.smoothTransition (‖u z‖ / ε - 1) *
          ((((u z).re * (dyc u z).re + (u z).im * (dyc u z).im) / ‖u z‖) / ε) := by
        have h0 : ‖u (z + Complex.I * ((0 : ℝ) : ℂ))‖ / ε - 1 = ‖u z‖ / ε - 1 := by simp
        unfold dy; rw [hev_y.deriv_eq]
        have hd := (HasDerivAt.comp (0 : ℝ) (h0.symm ▸ hst_d) ((hn_dy.div_const ε).sub_const 1)).deriv
        rw [h0] at hd; exact hd
      rw [hdx_val, hdy_val]
      have hcs : ∀ w : ℂ, ((u z).re * w.re + (u z).im * w.im) ^ 2 ≤ ‖u z‖ ^ 2 * ‖w‖ ^ 2 := fun w => by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        nlinarith [sq_nonneg ((u z).re * w.im - (u z).im * w.re)]
      have hst_sq : deriv Real.smoothTransition (‖u z‖ / ε - 1) ^ 2 ≤ C_st ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hCst _) 2
      have hratio : ‖u z‖ ^ 2 / ε ^ 2 ≤ 4 := by
        rw [div_le_iff₀ (by positivity)]; nlinarith [hhi]
      have h1 : ((((u z).re * (dxc u z).re + (u z).im * (dxc u z).im) / ‖u z‖) / ε) ^ 2 * ‖u z‖ ^ 2 ≤
          4 * ‖dxc u z‖ ^ 2 := by
        have hnz : ‖u z‖ ≠ 0 := by linarith
        rw [div_pow, div_pow, show ((u z).re * (dxc u z).re + (u z).im * (dxc u z).im) ^ 2 / ‖u z‖ ^ 2 / ε ^ 2 * ‖u z‖ ^ 2 =
            ((u z).re * (dxc u z).re + (u z).im * (dxc u z).im) ^ 2 / ε ^ 2 by field_simp [hnz, hε.ne']]
        calc _ ≤ (‖u z‖ ^ 2 * ‖dxc u z‖ ^ 2) / ε ^ 2 := div_le_div_of_nonneg_right (hcs _) (by positivity)
          _ = (‖u z‖ ^ 2 / ε ^ 2) * ‖dxc u z‖ ^ 2 := by ring
          _ ≤ 4 * ‖dxc u z‖ ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      have h2 : ((((u z).re * (dyc u z).re + (u z).im * (dyc u z).im) / ‖u z‖) / ε) ^ 2 * ‖u z‖ ^ 2 ≤
          4 * ‖dyc u z‖ ^ 2 := by
        have hnz : ‖u z‖ ≠ 0 := by linarith
        rw [div_pow, div_pow, show ((u z).re * (dyc u z).re + (u z).im * (dyc u z).im) ^ 2 / ‖u z‖ ^ 2 / ε ^ 2 * ‖u z‖ ^ 2 =
            ((u z).re * (dyc u z).re + (u z).im * (dyc u z).im) ^ 2 / ε ^ 2 by field_simp [hnz, hε.ne']]
        calc _ ≤ (‖u z‖ ^ 2 * ‖dyc u z‖ ^ 2) / ε ^ 2 := div_le_div_of_nonneg_right (hcs _) (by positivity)
          _ = (‖u z‖ ^ 2 / ε ^ 2) * ‖dyc u z‖ ^ 2 := by ring
          _ ≤ 4 * ‖dyc u z‖ ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      calc _ = deriv Real.smoothTransition (‖u z‖ / ε - 1) ^ 2 *
              (((((u z).re * (dxc u z).re + (u z).im * (dxc u z).im) / ‖u z‖) / ε) ^ 2 * ‖u z‖ ^ 2 +
               ((((u z).re * (dyc u z).re + (u z).im * (dyc u z).im) / ‖u z‖) / ε) ^ 2 * ‖u z‖ ^ 2) := by ring
        _ ≤ C_st ^ 2 * (4 * ‖dxc u z‖ ^ 2 + 4 * ‖dyc u z‖ ^ 2) :=
            mul_le_mul hst_sq (add_le_add h1 h2) (by positivity) (by positivity)
        _ = 4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2) := by ring
    · have hor : ‖u z‖ < ε ∨ 2 * ε < ‖u z‖ ∨ z ∉ U₀ := by
        by_contra h; push Not at h; exact hmid ⟨h.1, h.2.1, h.2.2⟩
      obtain ⟨h1, h2⟩ := hzero_case hor; rw [h1, h2]; simp; positivity

open scoped Classical in
private lemma mv1_noarc_hwg_ball {u : ℂ → ℂ} (hu_cd : ContDiff ℝ sm u) (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1)
    {U₀ : Set ℂ} {C_st : ℝ} (hCst1 : 1 ≤ C_st)
    {χ : ℝ → ℂ → ℝ} (hχ_def : χ = fun ε z => if z ∈ U₀ then Real.smoothTransition (‖u z‖ / ε - 1) else 0)
    (hχ_cd : ∀ ε : ℝ, 0 < ε → ContDiff ℝ sm (χ ε))
    (hχ_grad_bd : ∀ (ε : ℝ) (_ : 0 < ε) (z : ℂ),
      (‖u z‖ < ε ∨ 2 * ε < ‖u z‖ ∨ z ∉ U₀ → dx (χ ε) z = 0 ∧ dy (χ ε) z = 0) ∧
      (dx (χ ε) z ^ 2 + dy (χ ε) z ^ 2) * ‖u z‖ ^ 2 ≤
        4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2))
    {uT uTx uTy : ℂ → ℂ}
    (huT_def : uT = fun z => if z ∈ U₀ then -u z else u z)
    (huTx_def : uTx = fun z => if z ∈ U₀ then -dxc u z else dxc u z)
    (huTy_def : uTy = fun z => if z ∈ U₀ then -dyc u z else dyc u z)
    (hnull_u0 : ∀ R₀ : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) R₀), u z ≠ 0) :
    ∀ R₀ : ℝ, 0 < R₀ → GeoFreeBdy.IntReg.HasWeakGrad (Metric.ball (0 : ℂ) R₀) uT uTx uTy := by
  intro R₀ hR₀
  let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hεn_pos : ∀ n, 0 < εn n := fun n => by dsimp [εn]; positivity
  let w : ℕ → ℂ → ℂ := fun n z => Complex.exp (Complex.I * ((Real.pi * χ (εn n) z : ℝ) : ℂ)) * u z
  have hw_cd : ∀ n, ContDiff ℝ sm (w n) := fun n =>
    (Complex.contDiff_exp.comp (contDiff_const.mul
      (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (hχ_cd (εn n) (hεn_pos n)))))).mul hu_cd
  have hw_d : ∀ n z,
      dxc (w n) z = Complex.exp (Complex.I * ((Real.pi * χ (εn n) z : ℝ) : ℂ)) *
        (dxc u z + Complex.I * ((Real.pi * dx (χ (εn n)) z : ℝ) : ℂ) * u z) ∧
      dyc (w n) z = Complex.exp (Complex.I * ((Real.pi * χ (εn n) z : ℝ) : ℂ)) *
        (dyc u z + Complex.I * ((Real.pi * dy (χ (εn n)) z : ℝ) : ℂ) * u z) := fun n z => by
    have he_x : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((Real.pi * χ (εn n) (z + (s : ℂ)) : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((Real.pi * χ (εn n) z : ℝ) : ℂ)) *
          (Complex.I * ((Real.pi * dx (χ (εn n)) z : ℝ) : ℂ))) 0 := by
      have hr : HasDerivAt (fun s : ℝ => Real.pi * χ (εn n) (z + (s : ℂ))) (Real.pi * dx (χ (εn n)) z) 0 := by
        simpa using (hasDerivAt_x (hχ_cd (εn n) (hεn_pos n)) z 0).const_mul Real.pi
      simpa using (hr.ofReal_comp.const_mul Complex.I).cexp
    have he_y : HasDerivAt (fun s : ℝ => Complex.exp (Complex.I * ((Real.pi * χ (εn n) (z + Complex.I * (s : ℂ)) : ℝ) : ℂ)))
        (Complex.exp (Complex.I * ((Real.pi * χ (εn n) z : ℝ) : ℂ)) *
          (Complex.I * ((Real.pi * dy (χ (εn n)) z : ℝ) : ℂ))) 0 := by
      have hr : HasDerivAt (fun s : ℝ => Real.pi * χ (εn n) (z + Complex.I * (s : ℂ))) (Real.pi * dy (χ (εn n)) z) 0 := by
        simpa using (hasDerivAt_y (hχ_cd (εn n) (hεn_pos n)) z 0).const_mul Real.pi
      simpa using (hr.ofReal_comp.const_mul Complex.I).cexp
    have hu_x : HasDerivAt (fun s : ℝ => u (z + (s : ℂ))) (dxc u z) 0 := by
      have hl : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
      have hd := (diff_of_sm hu_cd (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      rwa [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hu_cd z)] at hd
    have hu_y : HasDerivAt (fun s : ℝ => u (z + Complex.I * (s : ℂ))) (dyc u z) 0 := by
      have hl : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) Complex.I 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
      have hd := (diff_of_sm hu_cd (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
      rwa [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hu_cd z)] at hd
    constructor
    · have hd := (he_x.mul hu_x).deriv; simp only [Complex.ofReal_zero, add_zero] at hd
      have hd' : deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) (z + ↑s))) * u (z + ↑s)) 0 =
          Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) z)) * (Complex.I * ↑(Real.pi * dx (χ (εn n)) z)) * u z +
          Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) z)) * dxc u z := hd
      change deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) (z + ↑s))) * u (z + ↑s)) 0 = _
      rw [hd']; ring
    · have hd := (he_y.mul hu_y).deriv; simp only [Complex.ofReal_zero, mul_zero, add_zero] at hd
      have hd' : deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) (z + Complex.I * ↑s))) * u (z + Complex.I * ↑s)) 0 =
          Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) z)) * (Complex.I * ↑(Real.pi * dy (χ (εn n)) z)) * u z +
          Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) z)) * dyc u z := hd
      change deriv (fun s : ℝ => Complex.exp (Complex.I * ↑(Real.pi * χ (εn n) (z + Complex.I * ↑s))) * u (z + Complex.I * ↑s)) 0 = _
      rw [hd']; ring
  obtain ⟨Mdu, hMdu⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (cont_of_sm ((((Complex.reCLM.contDiff.comp (contDiff_dxc hu_cd)).pow 2).add
      ((Complex.imCLM.contDiff.comp (contDiff_dxc hu_cd)).pow 2)).add
      (((Complex.reCLM.contDiff.comp (contDiff_dyc hu_cd)).pow 2).add
       ((Complex.imCLM.contDiff.comp (contDiff_dyc hu_cd)).pow 2)))).continuousOn
  set G := max Mdu 0 + 1
  have hG1 : 1 ≤ G := by dsimp [G]; linarith [le_max_right Mdu 0]
  have hfin_b : volume (Metric.ball (0 : ℂ) R₀) ≠ ⊤ := by
    rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have hdu_bd : ∀ z ∈ Metric.ball (0 : ℂ) R₀, ‖dxc u z‖ ≤ G ∧ ‖dyc u z‖ ≤ G ∧
      ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 ≤ G ^ 2 := fun z hz => by
    have h := hMdu z (Metric.ball_subset_closedBall hz)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h
    have heq : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 =
        ((dxc u z).re ^ 2 + (dxc u z).im ^ 2) + ((dyc u z).re ^ 2 + (dyc u z).im ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]; ring
    have hle : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 ≤ G := by
      rw [heq]; dsimp [G]; linarith [h.trans (le_max_left Mdu 0)]
    have hG_sq : G ≤ G ^ 2 := by nlinarith
    have hle2 : ‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2 ≤ G ^ 2 := hle.trans hG_sq
    exact ⟨by nlinarith [norm_nonneg (dxc u z), sq_nonneg ‖dyc u z‖],
           by nlinarith [norm_nonneg (dyc u z), sq_nonneg ‖dxc u z‖],
           hle2⟩
  have hpair_lim : ∀ (φ : ℂ → ℝ), ContDiff ℝ smTop φ → HasCompactSupport φ →
      tsupport φ ⊆ Metric.ball (0 : ℂ) R₀ →
      (∫ z in Metric.ball (0 : ℂ) R₀, uT z * (dx φ z : ℂ) =
        -∫ z in Metric.ball (0 : ℂ) R₀, uTx z * (φ z : ℂ)) ∧
      (∫ z in Metric.ball (0 : ℂ) R₀, uT z * (dy φ z : ℂ) =
        -∫ z in Metric.ball (0 : ℂ) R₀, uTy z * (φ z : ℂ)) := by
    intro φ hφ_cd _hφ_cs hφ_ts
    have hφ_out : ∀ z ∉ Metric.ball (0 : ℂ) R₀, φ z = 0 :=
      fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_ts hm)
    obtain ⟨Mφ, hMφ⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
    obtain ⟨Mφx, hMφx⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn (cont_of_sm (contDiff_dx hφ_cd)).continuousOn
    obtain ⟨Mφy, hMφy⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn (cont_of_sm (contDiff_dy hφ_cd)).continuousOn
    have hdx_c : ∀ z, dxc (fun y => (φ y : ℂ)) z = (dx φ z : ℂ) := fun z => by
      have hx : HasDerivAt (fun t : ℝ => φ (z + (t : ℂ))) (dx φ z) 0 := by simpa using hasDerivAt_x hφ_cd z 0
      unfold dxc; exact hx.ofReal_comp.deriv
    have hdy_c : ∀ z, dyc (fun y => (φ y : ℂ)) z = (dy φ z : ℂ) := fun z => by
      have hy : HasDerivAt (fun t : ℝ => φ (z + Complex.I * (t : ℂ))) (dy φ z) 0 := by simpa using hasDerivAt_y hφ_cd z 0
      unfold dyc; exact hy.ofReal_comp.deriv
    have hlim_u : ∀ (ψ : ℂ → ℝ) (hψ : Continuous ψ) (Mψ : ℝ) (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R₀, ‖ψ z‖ ≤ Mψ),
        Tendsto (fun n => ∫ z in Metric.ball (0 : ℂ) R₀, w n z * (ψ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball (0 : ℂ) R₀, uT z * (ψ z : ℂ))) := fun ψ hψ Mψ hM =>
      tendsto_integral_of_dominated_convergence (fun _ => max Mψ 0)
        (fun n => ((hw_cd n).continuous.mul (Complex.continuous_ofReal.comp hψ)).aestronglyMeasurable)
        (integrableOn_const hfin_b)
        (fun n => (ae_restrict_mem measurableSet_ball).mono fun z hz => by
          rw [norm_mul, show ‖w n z‖ = ‖u z‖ by dsimp [w]; rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul],
              Complex.norm_real]
          have h1 : ‖u z‖ * ‖ψ z‖ ≤ 1 * max Mψ 0 :=
            mul_le_mul (hbd z) ((hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
              (norm_nonneg _) zero_le_one
          simpa using h1)
        ((hnull_u0 R₀).mono fun z hzu => by
          have hpos : 0 < ‖u z‖ := norm_pos_iff.mpr hzu
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖u z‖)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hgt : 2 * εn n < ‖u z‖ := by
            dsimp [εn]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
            have h1 : 2 / ‖u z‖ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
            linarith [(div_lt_iff₀ hpos).mp h1]
          have hχv : χ (εn n) z = if z ∈ U₀ then 1 else 0 := by
            rw [hχ_def]; dsimp only
            by_cases hU : z ∈ U₀
            · rw [ite_eq_left hU, ite_eq_left hU]
              exact Real.smoothTransition.one_of_one_le (by
                have : 2 ≤ ‖u z‖ / εn n := by rw [le_div_iff₀ (hεn_pos n)]; linarith
                linarith)
            · rw [ite_eq_right hU, ite_eq_right hU]
          have hwv : w n z = uT z := by
            rw [huT_def]; dsimp [w]; rw [hχv]
            by_cases hU : z ∈ U₀ <;> simp [hU, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
          rw [hwv])
    have hlim_d : ∀ (useY : Bool),
        Tendsto (fun n => ∫ z in Metric.ball (0 : ℂ) R₀,
            (if useY then dyc (w n) z else dxc (w n) z) * (φ z : ℂ)) atTop
          (𝓝 (∫ z in Metric.ball (0 : ℂ) R₀, (if useY then uTy z else uTx z) * (φ z : ℂ))) := fun useY =>
      tendsto_integral_of_dominated_convergence (fun _ => (G + 2 * Real.pi * C_st * G) * max Mφ 0)
        (fun n => by
          have hc : Continuous (fun z => if useY then dyc (w n) z else dxc (w n) z) := by
            cases useY <;> dsimp
            · exact cont_of_sm (contDiff_dxc (hw_cd n))
            · exact cont_of_sm (contDiff_dyc (hw_cd n))
          exact (hc.mul (Complex.continuous_ofReal.comp hφ_cd.continuous)).aestronglyMeasurable)
        (integrableOn_const hfin_b)
        (fun n => (ae_restrict_mem measurableSet_ball).mono fun z hz => by
          obtain ⟨hdx_G, hdy_G, hsq_G⟩ := hdu_bd z hz
          have hχ_bd := (hχ_grad_bd (εn n) (hεn_pos n) z).2
          have hdχ_le : ∀ d : ℝ, d ^ 2 ≤ dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2 →
              |d| * ‖u z‖ ≤ 2 * C_st * G := fun d hd => by
            have hsq : (|d| * ‖u z‖) ^ 2 ≤ (2 * C_st * G) ^ 2 := by
              rw [mul_pow, sq_abs]
              calc d ^ 2 * ‖u z‖ ^ 2 ≤ (dx (χ (εn n)) z ^ 2 + dy (χ (εn n)) z ^ 2) * ‖u z‖ ^ 2 :=
                    mul_le_mul_of_nonneg_right hd (sq_nonneg _)
                _ ≤ 4 * C_st ^ 2 * (‖dxc u z‖ ^ 2 + ‖dyc u z‖ ^ 2) := hχ_bd
                _ ≤ 4 * C_st ^ 2 * G ^ 2 := mul_le_mul_of_nonneg_left hsq_G (by positivity)
                _ = (2 * C_st * G) ^ 2 := by ring
            exact le_of_sq_le_sq hsq (by positivity)
          have hdw_le : ‖if useY then dyc (w n) z else dxc (w n) z‖ ≤ G + 2 * Real.pi * C_st * G := by
            cases useY <;> simp only [Bool.false_eq_true, ↓reduceIte]
            · rw [(hw_d n z).1, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
              refine (norm_add_le _ _).trans (add_le_add hdx_G ?_)
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
              exact (mul_le_mul_of_nonneg_left (hdχ_le _ (by linarith [sq_nonneg (dy (χ (εn n)) z)])) Real.pi_pos.le).trans_eq (by ring)
            · rw [(hw_d n z).2, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
              refine (norm_add_le _ _).trans (add_le_add hdy_G ?_)
              rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
                  abs_mul, abs_of_pos Real.pi_pos, mul_assoc]
              exact (mul_le_mul_of_nonneg_left (hdχ_le _ (by linarith [sq_nonneg (dx (χ (εn n)) z)])) Real.pi_pos.le).trans_eq (by ring)
          rw [norm_mul, Complex.norm_real]
          exact mul_le_mul hdw_le ((hMφ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity))
        ((hnull_u0 R₀).mono fun z hzu => by
          have hpos : 0 < ‖u z‖ := norm_pos_iff.mpr hzu
          obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖u z‖)
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn => ?_
          have hgt : 2 * εn n < ‖u z‖ := by
            dsimp [εn]; rw [mul_one_div, div_lt_iff₀ (by positivity)]
            have h1 : 2 / ‖u z‖ < (n : ℝ) + 1 := lt_of_lt_of_le hN (by exact_mod_cast (by omega : N ≤ n + 1))
            linarith [(div_lt_iff₀ hpos).mp h1]
          obtain ⟨hχx0, hχy0⟩ := (hχ_grad_bd (εn n) (hεn_pos n) z).1 (Or.inr (Or.inl hgt))
          have hχv : χ (εn n) z = if z ∈ U₀ then 1 else 0 := by
            rw [hχ_def]; dsimp only
            by_cases hU : z ∈ U₀
            · rw [ite_eq_left hU, ite_eq_left hU]
              exact Real.smoothTransition.one_of_one_le (by
                have : 2 ≤ ‖u z‖ / εn n := by rw [le_div_iff₀ (hεn_pos n)]; linarith
                linarith)
            · rw [ite_eq_right hU, ite_eq_right hU]
          cases useY <;> simp only [Bool.false_eq_true, ↓reduceIte]
          · rw [(hw_d n z).1, hχx0, hχv, huTx_def]; dsimp only
            simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
            by_cases hU : z ∈ U₀ <;> simp [hU, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I]
          · rw [(hw_d n z).2, hχy0, hχv, huTy_def]; dsimp only
            simp only [mul_zero, Complex.ofReal_zero, zero_mul, add_zero]
            by_cases hU : z ∈ U₀ <;> simp [hU, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_pi_mul_I])
    constructor
    · have heq_n : ∀ n, ∫ z in Metric.ball (0 : ℂ) R₀, w n z * (dx φ z : ℂ) =
          -∫ z in Metric.ball (0 : ℂ) R₀, dxc (w n) z * (φ z : ℂ) := fun n => by
        have h := integral_ball_mul_dxc_eq_neg (z₀ := (0 : ℂ)) hR₀ (hw_cd n)
          (Complex.ofRealCLM.contDiff.comp hφ_cd) (fun z hz => by simp [hφ_out z hz])
        have heq_f : (⇑Complex.ofRealCLM ∘ φ) = fun y => (φ y : ℂ) := rfl
        rw [heq_f] at h; simpa only [hdx_c] using h
      exact tendsto_nhds_unique
        (hlim_u (dx φ) (cont_of_sm (contDiff_dx hφ_cd)) Mφx hMφx)
        (((hlim_d false).neg).congr fun n => by simpa using (heq_n n).symm)
    · have heq_n : ∀ n, ∫ z in Metric.ball (0 : ℂ) R₀, w n z * (dy φ z : ℂ) =
          -∫ z in Metric.ball (0 : ℂ) R₀, dyc (w n) z * (φ z : ℂ) := fun n => by
        have h := integral_ball_mul_dyc_eq_neg (z₀ := (0 : ℂ)) hR₀ (hw_cd n)
          (Complex.ofRealCLM.contDiff.comp hφ_cd) (fun z hz => by simp [hφ_out z hz])
        have heq_f : (⇑Complex.ofRealCLM ∘ φ) = fun y => (φ y : ℂ) := rfl
        rw [heq_f] at h; simpa only [hdy_c] using h
      exact tendsto_nhds_unique
        (hlim_u (dy φ) (cont_of_sm (contDiff_dy hφ_cd)) Mφy hMφy)
        (((hlim_d true).neg).congr fun n => by simpa using (heq_n n).symm)
  exact ⟨fun φ h1 h2 h3 => (hpair_lim φ h1 h2 h3).1, fun φ h1 h2 h3 => (hpair_lim φ h1 h2 h3).2⟩

open scoped Classical in
open GeoFreeBdy.IntReg in
private lemma mv1_noarc_lin_c {b R₀ Mx My : ℝ} (hb_pos : 0 < b) (hR₀ : 0 < R₀)
    {u : ℂ → ℂ} (hu_cd : ContDiff ℝ sm u) (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1)
    {U₀ : Set ℂ} {uT uTx uTy : ℂ → ℂ}
    (huTx_def : uTx = fun z => if z ∈ U₀ then -dxc u z else dxc u z)
    (huTy_def : uTy = fun z => if z ∈ U₀ then -dyc u z else dyc u z)
    (huT_cont : Continuous uT) (huT_norm : ∀ z : ℂ, ‖uT z‖ = ‖u z‖)
    (hfin_b : volume (Metric.ball (0 : ℂ) R₀) ≠ ⊤)
    (hA0x_cd : ContDiff ℝ smTop A0x) (hA0y_cd : ContDiff ℝ smTop A0y)
    (hMx : ∀ x ∈ Metric.closedBall (0 : ℂ) R₀, ‖dxc u x‖ ≤ Mx)
    (hMy : ∀ x ∈ Metric.closedBall (0 : ℂ) R₀, ‖dyc u x‖ ≤ My)
    (huTx_l2 : MemLp uTx 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)))
    (huTy_l2 : MemLp uTy 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)))
    (hphase_lim : ∀ (R₀ : ℝ), 0 < R₀ → ∀ (φ : ℂ → ℂ), ContDiff ℝ sm φ → (∀ z, z ∉ Metric.ball (0 : ℂ) R₀ → φ z = 0) →
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z - Complex.I * (A0x z : ℂ) * uT z‖ ^ 2 + ‖uTy z - Complex.I * (A0y z : ℂ) * uT z‖ ^ 2) +
          (1 - ‖uT z‖ ^ 2) ^ 2 / 2)) ≤
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2)))
    {φ : ℂ → ℝ} (hφ_cd : ContDiff ℝ smTop φ) (hφ_out : ∀ z ∉ Metric.ball (0 : ℂ) R₀, φ z = 0) :
    ∀ c : ℂ,
      let ψ : ℂ → ℂ := fun z => c * (φ z : ℂ)
      ∫ z in Metric.ball (0 : ℂ) R₀,
        (2 * b * (((uTx z - Complex.I * (A0x z : ℂ) * uT z) *
            starRingEnd ℂ (dxc ψ z - Complex.I * (A0x z : ℂ) * ψ z)).re +
          ((uTy z - Complex.I * (A0y z : ℂ) * uT z) *
            starRingEnd ℂ (dyc ψ z - Complex.I * (A0y z : ℂ) * ψ z)).re) -
          2 * (1 - ‖u z‖ ^ 2) * (uT z * starRingEnd ℂ (ψ z)).re) = 0 := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_b⟩
  intro c ψ
  have hψ_cd : ContDiff ℝ sm ψ := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hφ_cd)
  have hψ_out : ∀ z ∉ Metric.ball (0 : ℂ) R₀, ψ z = 0 := fun z hz => by simp [ψ, hφ_out z hz]
  set cx : ℂ → ℂ := fun z => uTx z - Complex.I * (A0x z : ℂ) * uT z
  set cy : ℂ → ℂ := fun z => uTy z - Complex.I * (A0y z : ℂ) * uT z
  set px : ℂ → ℂ := fun z => dxc ψ z - Complex.I * (A0x z : ℂ) * ψ z
  set py : ℂ → ℂ := fun z => dyc ψ z - Complex.I * (A0y z : ℂ) * ψ z
  set lin : ℂ → ℝ := fun z =>
    2 * b * ((cx z * starRingEnd ℂ (px z)).re + (cy z * starRingEnd ℂ (py z)).re) -
    2 * (1 - ‖u z‖ ^ 2) * (uT z * starRingEnd ℂ (ψ z)).re
  set L_val : ℝ := ∫ z in Metric.ball (0 : ℂ) R₀, lin z
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Metric.ball (0 : ℂ) R₀,
      ‖cx z‖ ≤ M ∧ ‖cy z‖ ≤ M ∧ ‖px z‖ ≤ M ∧ ‖py z‖ ≤ M ∧ ‖ψ z‖ ≤ M := by
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      (cont_of_sm (contDiff_dxc hψ_cd)).continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      (cont_of_sm (contDiff_dyc hψ_cd)).continuousOn
    obtain ⟨M3, hM3⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    set M : ℝ := max Mx 0 + max My 0 + max M1 0 + max M2 0 + (R₀ + 1) * (max M3 0 + 1) + 1
    refine ⟨M, by positivity, fun z hz => ?_⟩
    have hzc := Metric.ball_subset_closedBall hz
    have hzn : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzc
    have hAx : |A0x z| ≤ R₀ / 2 := by
      dsimp [A0x]; rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(Complex.abs_im_le_norm z).trans hzn]
    have hAy : |A0y z| ≤ R₀ / 2 := by
      dsimp [A0y]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [(Complex.abs_re_le_norm z).trans hzn]
    have huTx_b : ‖uTx z‖ ≤ max Mx 0 := by
      have : ‖uTx z‖ = ‖dxc u z‖ := by rw [huTx_def]; dsimp only; by_cases hU : z ∈ U₀ <;> simp [hU]
      rw [this]; exact (hMx z hzc).trans (le_max_left _ _)
    have huTy_b : ‖uTy z‖ ≤ max My 0 := by
      have : ‖uTy z‖ = ‖dyc u z‖ := by rw [huTy_def]; dsimp only; by_cases hU : z ∈ U₀ <;> simp [hU]
      rw [this]; exact (hMy z hzc).trans (le_max_left _ _)
    have hψ_b : ‖ψ z‖ ≤ max M3 0 := (hM3 z hzc).trans (le_max_left _ _)
    have hM1b : ‖dxc ψ z‖ ≤ max M1 0 := (hM1 z hzc).trans (le_max_left _ _)
    have hM2b : ‖dyc ψ z‖ ≤ max M2 0 := (hM2 z hzc).trans (le_max_left _ _)
    have h0Mx : 0 ≤ max Mx 0 := le_max_right _ _
    have h0My : 0 ≤ max My 0 := le_max_right _ _
    have h0M1 : 0 ≤ max M1 0 := le_max_right _ _
    have h0M2 : 0 ≤ max M2 0 := le_max_right _ _
    have h0M3 : 0 ≤ max M3 0 := le_max_right _ _
    have hR_b : (R₀ / 2) * 1 ≤ (R₀ + 1) * (max M3 0 + 1) := by nlinarith
    have hR_ψ : (R₀ / 2) * ‖ψ z‖ ≤ (R₀ + 1) * (max M3 0 + 1) := by nlinarith
    refine ⟨?_, ?_, ?_, ?_, by dsimp [M]; nlinarith⟩
    · dsimp [cx]; refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, huT_norm]
      have : |A0x z| * ‖u z‖ ≤ (R₀ / 2) * 1 := mul_le_mul hAx (hbd z) (norm_nonneg _) (by positivity)
      dsimp [M]; linarith
    · dsimp [cy]; refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, huT_norm]
      have : |A0y z| * ‖u z‖ ≤ (R₀ / 2) * 1 := mul_le_mul hAy (hbd z) (norm_nonneg _) (by positivity)
      dsimp [M]; linarith
    · dsimp [px]; refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |A0x z| * ‖ψ z‖ ≤ (R₀ / 2) * ‖ψ z‖ := mul_le_mul_of_nonneg_right hAx (norm_nonneg _)
      dsimp [M]; linarith
    · dsimp [py]; refine (norm_sub_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have : |A0y z| * ‖ψ z‖ ≤ (R₀ / 2) * ‖ψ z‖ := mul_le_mul_of_nonneg_right hAy (norm_nonneg _)
      dsimp [M]; linarith
  obtain ⟨M, hM0, hMb⟩ := hbdd
  set C_q : ℝ := (2 * b * M ^ 2 + (4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4)) * (volume (Metric.ball (0 : ℂ) R₀)).toReal
  have hCq_nn : 0 ≤ C_q := by positivity
  have hquad : ∀ t : ℝ, |t| ≤ 1 → 0 ≤ t * L_val + t ^ 2 * C_q := fun t ht => by
    have htψ_cd : ContDiff ℝ sm (fun z => (t : ℂ) * ψ z) := contDiff_const.mul hψ_cd
    have htψ_out : ∀ z ∉ Metric.ball (0 : ℂ) R₀, (t : ℂ) * ψ z = 0 := fun z hz => by simp [hψ_out z hz]
    have hmin_t := hphase_lim R₀ hR₀ (fun z => (t : ℂ) * ψ z) htψ_cd htψ_out
    have hlin_int : IntegrableOn lin (Metric.ball (0 : ℂ) R₀) := by
      have hm_cx := (huTx_l2.aestronglyMeasurable.sub
        ((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I |>.mul huT_cont).aestronglyMeasurable)
      have hm_cy := (huTy_l2.aestronglyMeasurable.sub
        ((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I |>.mul huT_cont).aestronglyMeasurable)
      have hpx_c : Continuous px := (cont_of_sm (contDiff_dxc hψ_cd)).sub
        (((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I).mul hψ_cd.continuous)
      have hpy_c : Continuous py := (cont_of_sm (contDiff_dyc hψ_cd)).sub
        (((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I).mul hψ_cd.continuous)
      have hmeas : AEStronglyMeasurable lin (volume.restrict (Metric.ball (0 : ℂ) R₀)) :=
        (((Complex.continuous_re.comp_aestronglyMeasurable (hm_cx.mul (Complex.continuous_conj.comp_aestronglyMeasurable hpx_c.aestronglyMeasurable))).add
          (Complex.continuous_re.comp_aestronglyMeasurable (hm_cy.mul (Complex.continuous_conj.comp_aestronglyMeasurable hpy_c.aestronglyMeasurable)))).const_mul (2 * b)).sub
          ((continuous_const.sub (continuous_norm.comp hu_cd.continuous |>.pow 2)).const_mul 2 |>.aestronglyMeasurable.mul
            (Complex.continuous_re.comp_aestronglyMeasurable (huT_cont.mul (Complex.continuous_conj.comp hψ_cd.continuous)).aestronglyMeasurable))
      exact (integrableOn_const hfin_b (C := 4 * b * M ^ 2 + 2 * M)).mono' hmeas
        ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
          obtain ⟨h1, h2, h3, h4, h5⟩ := hMb z hz
          have hcxp : |(cx z * starRingEnd ℂ (px z)).re| ≤ M ^ 2 :=
            (Complex.abs_re_le_norm (cx z * starRingEnd ℂ (px z))).trans (by
              rw [norm_mul, Complex.norm_conj]
              calc ‖cx z‖ * ‖px z‖ ≤ M * M := mul_le_mul h1 h3 (norm_nonneg _) hM0
                _ = M ^ 2 := by ring)
          have hcyp : |(cy z * starRingEnd ℂ (py z)).re| ≤ M ^ 2 :=
            (Complex.abs_re_le_norm (cy z * starRingEnd ℂ (py z))).trans (by
              rw [norm_mul, Complex.norm_conj]
              calc ‖cy z‖ * ‖py z‖ ≤ M * M := mul_le_mul h2 h4 (norm_nonneg _) hM0
                _ = M ^ 2 := by ring)
          have hup : |(uT z * starRingEnd ℂ (ψ z)).re| ≤ M :=
            (Complex.abs_re_le_norm (uT z * starRingEnd ℂ (ψ z))).trans (by
              rw [norm_mul, Complex.norm_conj, huT_norm]
              calc ‖u z‖ * ‖ψ z‖ ≤ 1 * M := mul_le_mul (hbd z) h5 (norm_nonneg _) zero_le_one
                _ = M := one_mul _)
          have h1u : |1 - ‖u z‖ ^ 2| ≤ 1 := abs_le.mpr ⟨by
            have := pow_le_pow_left₀ (norm_nonneg _) (hbd z) 2; linarith,
            by linarith [sq_nonneg ‖u z‖]⟩
          dsimp [lin]
          have hterm1 : |2 * b * ((cx z * starRingEnd ℂ (px z)).re + (cy z * starRingEnd ℂ (py z)).re)| ≤ 4 * b * M ^ 2 := by
            rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * b)]
            have ha := (abs_add_le (cx z * starRingEnd ℂ (px z)).re (cy z * starRingEnd ℂ (py z)).re).trans (add_le_add hcxp hcyp)
            calc 2 * b * _ ≤ 2 * b * (M ^ 2 + M ^ 2) := mul_le_mul_of_nonneg_left ha (by positivity)
              _ = 4 * b * M ^ 2 := by ring
          have hterm2 : |2 * (1 - ‖u z‖ ^ 2) * (uT z * starRingEnd ℂ (ψ z)).re| ≤ 2 * M := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hm := mul_le_mul h1u hup (abs_nonneg _) zero_le_one
            linarith
          exact (abs_sub _ _).trans (add_le_add hterm1 hterm2))
    have hpt : ∀ z ∈ Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0x z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2 +
              ‖uTy z + dyc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0y z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2) +
          (1 - ‖uT z + (t : ℂ) * ψ z‖ ^ 2) ^ 2 / 2) -
        (b * (‖cx z‖ ^ 2 + ‖cy z‖ ^ 2) + (1 - ‖uT z‖ ^ 2) ^ 2 / 2) ≤
        t * lin z + t ^ 2 * (2 * b * M ^ 2 + (4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4)) := by
      intro z hz
      obtain ⟨_, _, h3, h4, h5⟩ := hMb z hz
      have hdx_t : dxc (fun w => (t : ℂ) * ψ w) z = (t : ℂ) * dxc ψ z := by
        unfold dxc
        have hl : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
        have hd := ((diff_of_sm hψ_cd (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_mul (t : ℂ)
        rw [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm hψ_cd z)] at hd
        exact hd.deriv
      have hdy_t : dyc (fun w => (t : ℂ) * ψ w) z = (t : ℂ) * dyc ψ z := by
        unfold dyc
        have hl : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) Complex.I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
        have hd := ((diff_of_sm hψ_cd (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_mul (t : ℂ)
        rw [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm hψ_cd z)] at hd
        exact hd.deriv
      have hh := mv1_noarc_hpt (uTx := uTx) (uTy := uTy) hb_pos hM0 ht (by rw [huT_norm]; exact hbd z) h3 h4 h5 hdx_t hdy_t
      simpa only [huT_norm] using hh
    have hi_0 : IntegrableOn (fun z => b * (‖cx z‖ ^ 2 + ‖cy z‖ ^ 2) + (1 - ‖uT z‖ ^ 2) ^ 2 / 2) (Metric.ball (0 : ℂ) R₀) :=
      (integrableOn_const hfin_b (C := 2 * b * M ^ 2 + 1)).mono'
        ((((continuous_norm.comp_aestronglyMeasurable
          (huTx_l2.aestronglyMeasurable.sub (((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I).mul huT_cont).aestronglyMeasurable) |>.pow 2).add
         (continuous_norm.comp_aestronglyMeasurable
          (huTy_l2.aestronglyMeasurable.sub (((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I).mul huT_cont).aestronglyMeasurable) |>.pow 2)).const_mul b).add
         (((continuous_const.sub (continuous_norm.comp huT_cont |>.pow 2)).pow 2).div_const 2).aestronglyMeasurable)
        ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
          obtain ⟨h1, h2, _, _, _⟩ := hMb z hz
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), huT_norm]
          have hc1 : ‖cx z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          have hc2 : ‖cy z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
          have hp1 : (1 - ‖u z‖ ^ 2) ^ 2 ≤ 1 := by
            have h := pow_le_pow_left₀ (norm_nonneg _) (hbd z) 2
            nlinarith [sq_nonneg ‖u z‖]
          have hb1 := mul_le_mul_of_nonneg_left (add_le_add hc1 hc2) hb_pos.le
          linarith)
    have hi_t : IntegrableOn (fun z =>
        b * (‖uTx z + dxc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0x z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2 +
             ‖uTy z + dyc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0y z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2) +
          (1 - ‖uT z + (t : ℂ) * ψ z‖ ^ 2) ^ 2 / 2) (Metric.ball (0 : ℂ) R₀) := by
      have hdt : Continuous (dxc (fun w => (t : ℂ) * ψ w)) := cont_of_sm (contDiff_dxc htψ_cd)
      have hdt' : Continuous (dyc (fun w => (t : ℂ) * ψ w)) := cont_of_sm (contDiff_dyc htψ_cd)
      have hcx_t := (huTx_l2.aestronglyMeasurable.add hdt.aestronglyMeasurable).sub
        ((((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I).aestronglyMeasurable).mul
          (huT_cont.add ((continuous_const (y := (t : ℂ))).mul hψ_cd.continuous)).aestronglyMeasurable)
      have hcy_t := (huTy_l2.aestronglyMeasurable.add hdt'.aestronglyMeasurable).sub
        ((((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I).aestronglyMeasurable).mul
          (huT_cont.add ((continuous_const (y := (t : ℂ))).mul hψ_cd.continuous)).aestronglyMeasurable)
      have hmeas := (((continuous_norm.comp_aestronglyMeasurable hcx_t |>.pow 2).add
        (continuous_norm.comp_aestronglyMeasurable hcy_t |>.pow 2)).const_mul b).add
        ((((continuous_const (y := (1 : ℝ))).sub ((continuous_norm.comp
          (huT_cont.add ((continuous_const (y := (t : ℂ))).mul hψ_cd.continuous))).pow 2)).pow 2).div_const 2).aestronglyMeasurable
      exact ((hi_0.add (hlin_int.const_mul t)).add (integrableOn_const hfin_b
        (C := t ^ 2 * (2 * b * M ^ 2 + (4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4))))).mono' hmeas
        ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
          rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          dsimp only [Pi.add_apply]; linarith [hpt z hz])
    have hsub_le := setIntegral_mono_on (hi_t.sub hi_0)
      ((hlin_int.const_mul t).add (integrableOn_const hfin_b
        (C := t ^ 2 * (2 * b * M ^ 2 + (4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4)))))
      Metric.isOpen_ball.measurableSet hpt
    change ∫ z in Metric.ball (0 : ℂ) R₀,
      ((b * (‖uTx z + dxc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0x z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2 +
             ‖uTy z + dyc (fun w => (t : ℂ) * ψ w) z - Complex.I * (A0y z : ℂ) * (uT z + (t : ℂ) * ψ z)‖ ^ 2) +
          (1 - ‖uT z + (t : ℂ) * ψ z‖ ^ 2) ^ 2 / 2) -
        (b * (‖cx z‖ ^ 2 + ‖cy z‖ ^ 2) + (1 - ‖uT z‖ ^ 2) ^ 2 / 2)) ≤
      ∫ z in Metric.ball (0 : ℂ) R₀,
        (t * lin z + t ^ 2 * (2 * b * M ^ 2 + (4 * M ^ 2 + 2 * M ^ 2 + 2 * M ^ 3 + M ^ 4))) at hsub_le
    rw [integral_sub hi_t hi_0, integral_add (hlin_int.const_mul t) (integrableOn_const hfin_b),
        integral_const_mul, setIntegral_const, smul_eq_mul, Measure.real] at hsub_le
    dsimp [L_val, C_q] at hsub_le ⊢
    linarith [hmin_t, hsub_le]
  by_contra hL_ne
  set δ : ℝ := min 1 (|L_val| / (2 * (C_q + 1)))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos (abs_pos.mpr hL_ne) (by linarith))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_le : δ ≤ |L_val| / (2 * (C_q + 1)) := min_le_right _ _
  by_cases hLp : 0 < L_val
  · have h := hquad (-δ) (by rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le1)
    have hbd1 : (-δ) ^ 2 * C_q < δ * L_val := by
      have : δ * (C_q + 1) ≤ |L_val| / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := (le_div_iff₀ (by linarith : 0 < 2 * (C_q + 1))).mp hδ_le; linarith
      rw [abs_of_pos hLp] at this; nlinarith [hδ_pos]
    linarith
  · have hLn : L_val < 0 := lt_of_le_of_ne (not_lt.mp hLp) hL_ne
    have h := hquad δ (by rw [abs_of_pos hδ_pos]; exact hδ_le1)
    have hbd1 : δ ^ 2 * C_q < δ * (-L_val) := by
      have : δ * (C_q + 1) ≤ |L_val| / 2 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
        have := (le_div_iff₀ (by linarith : 0 < 2 * (C_q + 1))).mp hδ_le; linarith
      rw [abs_of_neg hLn] at this; nlinarith [hδ_pos]
    linarith

open scoped Classical in
open GeoFreeBdy.IntReg in
private lemma mv1_noarc_lap_uT {b R₀ Mx My : ℝ} (hb_pos : 0 < b) (hR₀ : 0 < R₀)
    {u : ℂ → ℂ} (hu_cd : ContDiff ℝ sm u) (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1)
    {U₀ : Set ℂ} {uT uTx uTy : ℂ → ℂ}
    (huTx_def : uTx = fun z => if z ∈ U₀ then -dxc u z else dxc u z)
    (huTy_def : uTy = fun z => if z ∈ U₀ then -dyc u z else dyc u z)
    (huT_cont : Continuous uT) (huT_norm : ∀ z : ℂ, ‖uT z‖ = ‖u z‖)
    (hwg : HasWeakGrad (Metric.ball (0 : ℂ) R₀) uT uTx uTy)
    (hfin_b : volume (Metric.ball (0 : ℂ) R₀) ≠ ⊤)
    (hA0x_cd : ContDiff ℝ smTop A0x) (hA0y_cd : ContDiff ℝ smTop A0y)
    (hMx : ∀ x ∈ Metric.closedBall (0 : ℂ) R₀, ‖dxc u x‖ ≤ Mx)
    (hMy : ∀ x ∈ Metric.closedBall (0 : ℂ) R₀, ‖dyc u x‖ ≤ My)
    (huT_l2 : MemLp uT 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)))
    (huTx_l2 : MemLp uTx 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)))
    (huTy_l2 : MemLp uTy 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)))
    (hF_l2 : MemLp (fun z => (2 * Complex.I * (A0x z : ℂ)) * uTx z + (2 * Complex.I * (A0y z : ℂ)) * uTy z +
      (((A0x z ^ 2 + A0y z ^ 2 - (1 / b) * (1 - ‖u z‖ ^ 2) : ℝ)) : ℂ) * uT z)
      2 (volume.restrict (Metric.ball (0 : ℂ) R₀)))
    (hphase_lim : ∀ (R₀ : ℝ), 0 < R₀ → ∀ (φ : ℂ → ℂ), ContDiff ℝ sm φ → (∀ z, z ∉ Metric.ball (0 : ℂ) R₀ → φ z = 0) →
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z - Complex.I * (A0x z : ℂ) * uT z‖ ^ 2 + ‖uTy z - Complex.I * (A0y z : ℂ) * uT z‖ ^ 2) +
          (1 - ‖uT z‖ ^ 2) ^ 2 / 2)) ≤
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2))) :
    let α₁ : ℂ → ℂ := fun z => 2 * Complex.I * (A0x z : ℂ)
    let α₂ : ℂ → ℂ := fun z => 2 * Complex.I * (A0y z : ℂ)
    let β : ℂ → ℂ := fun z => (((A0x z ^ 2 + A0y z ^ 2 - (1 / b) * (1 - ‖u z‖ ^ 2) : ℝ)) : ℂ)
    let F : ℂ → ℂ := fun z => α₁ z * uTx z + α₂ z * uTy z + β z * uT z
    ∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0 : ℂ) R₀ →
      ∫ z in Metric.ball (0 : ℂ) R₀, (uTx z * (dx φ z : ℂ) + uTy z * (dy φ z : ℂ)) =
      -∫ z in Metric.ball (0 : ℂ) R₀, F z * (φ z : ℂ) := by
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_b⟩
  intro α₁ α₂ β F φ hφ_cd hφ_cs hφ_ts
  have hφ_out : ∀ z ∉ Metric.ball (0 : ℂ) R₀, φ z = 0 :=
    fun z hz => image_eq_zero_of_notMem_tsupport fun hm => hz (hφ_ts hm)
  have hlin_c := mv1_noarc_lin_c hb_pos hR₀ hu_cd hbd huTx_def huTy_def huT_cont huT_norm hfin_b
    hA0x_cd hA0y_cd hMx hMy huTx_l2 huTy_l2 hphase_lim hφ_cd hφ_out
  have hdx_c : ∀ z, dxc (fun y => (φ y : ℂ)) z = (dx φ z : ℂ) := fun z => by
    have hx : HasDerivAt (fun t : ℝ => φ (z + (t : ℂ))) (dx φ z) 0 := by simpa using hasDerivAt_x hφ_cd z 0
    unfold dxc; exact hx.ofReal_comp.deriv
  have hdy_c : ∀ z, dyc (fun y => (φ y : ℂ)) z = (dy φ z : ℂ) := fun z => by
    have hy : HasDerivAt (fun t : ℝ => φ (z + Complex.I * (t : ℂ))) (dy φ z) 0 := by simpa using hasDerivAt_y hφ_cd z 0
    unfold dyc; exact hy.ofReal_comp.deriv
  let G_int : ℂ → ℂ := fun z =>
    (uTx z - Complex.I * (A0x z : ℂ) * uT z) * ((dx φ z : ℂ) + Complex.I * (A0x z : ℂ) * (φ z : ℂ)) +
    (uTy z - Complex.I * (A0y z : ℂ) * uT z) * ((dy φ z : ℂ) + Complex.I * (A0y z : ℂ) * (φ z : ℂ)) -
    (((1 / b) * (1 - ‖u z‖ ^ 2) : ℝ) : ℂ) * uT z * (φ z : ℂ)
  have hG_i : IntegrableOn G_int (Metric.ball (0 : ℂ) R₀) := by
    have hm1 := (huTx_l2.aestronglyMeasurable.sub (((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I).mul huT_cont).aestronglyMeasurable).mul
      ((Complex.continuous_ofReal.comp (cont_of_sm (contDiff_dx hφ_cd))).add (((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).aestronglyMeasurable
    have hm2 := (huTy_l2.aestronglyMeasurable.sub (((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I).mul huT_cont).aestronglyMeasurable).mul
      ((Complex.continuous_ofReal.comp (cont_of_sm (contDiff_dy hφ_cd))).add (((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).aestronglyMeasurable
    have hm3 : AEStronglyMeasurable (fun z => (((1 / b) * (1 - ‖u z‖ ^ 2) : ℝ) : ℂ) * uT z * (φ z : ℂ))
        (volume.restrict (Metric.ball (0 : ℂ) R₀)) :=
      (((Complex.continuous_ofReal.comp ((continuous_const (y := (1 / b : ℝ))).mul
        ((continuous_const (y := (1 : ℝ))).sub ((continuous_norm.comp hu_cd.continuous).pow 2)))).mul
        huT_cont).mul (Complex.continuous_ofReal.comp hφ_cd.continuous)).aestronglyMeasurable
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      ((Complex.continuous_ofReal.comp (cont_of_sm (contDiff_dx hφ_cd))).add (((Complex.continuous_ofReal.comp hA0x_cd.continuous).const_mul Complex.I).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).continuousOn
    obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
      ((Complex.continuous_ofReal.comp (cont_of_sm (contDiff_dy hφ_cd))).add (((Complex.continuous_ofReal.comp hA0y_cd.continuous).const_mul Complex.I).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))).continuousOn
    obtain ⟨M3, hM3⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hφ_cd.continuous.continuousOn
    refine (integrableOn_const hfin_b (C := (max Mx 0 + R₀) * max M1 0 + (max My 0 + R₀) * max M2 0 + (1 / b) * max M3 0)).mono'
      ((hm1.add hm2).sub hm3) ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
    have hzc := Metric.ball_subset_closedBall hz
    have hzn : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hzc
    have hcx_b : ‖uTx z - Complex.I * (A0x z : ℂ) * uT z‖ ≤ max Mx 0 + R₀ :=
      (norm_sub_le _ _).trans (add_le_add (by have : ‖uTx z‖ = ‖dxc u z‖ := by rw [huTx_def]; dsimp only; by_cases hU : z ∈ U₀ <;> simp [hU]
                                              rw [this]; exact (hMx z hzc).trans (le_max_left _ _))
        (by simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, huT_norm, A0x, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 := mul_le_mul ((div_le_div_of_nonneg_right ((Complex.abs_im_le_norm z).trans hzn) (by norm_num : (0 : ℝ) ≤ 2)).trans (by linarith : R₀ / 2 ≤ R₀)) (hbd z) (norm_nonneg _) hR₀.le
            linarith))
    have hcy_b : ‖uTy z - Complex.I * (A0y z : ℂ) * uT z‖ ≤ max My 0 + R₀ :=
      (norm_sub_le _ _).trans (add_le_add (by have : ‖uTy z‖ = ‖dyc u z‖ := by rw [huTy_def]; dsimp only; by_cases hU : z ∈ U₀ <;> simp [hU]
                                              rw [this]; exact (hMy z hzc).trans (le_max_left _ _))
        (by simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, huT_norm, A0y, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            have h1 := mul_le_mul ((div_le_div_of_nonneg_right ((Complex.abs_re_le_norm z).trans hzn) (by norm_num : (0 : ℝ) ≤ 2)).trans (by linarith : R₀ / 2 ≤ R₀)) (hbd z) (norm_nonneg _) hR₀.le
            linarith))
    have h3_b : ‖(((1 / b) * (1 - ‖u z‖ ^ 2) : ℝ) : ℂ) * uT z * (φ z : ℂ)‖ ≤ (1 / b) * max M3 0 := by
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, huT_norm, abs_of_pos (by positivity : 0 < 1 / b)]
      have h1u : |1 - ‖u z‖ ^ 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [hbd z, norm_nonneg (u z)], by nlinarith [norm_nonneg (u z)]⟩
      have hφb : |φ z| ≤ max M3 0 := by
        rw [← Real.norm_eq_abs]; exact (hM3 z hzc).trans (le_max_left _ _)
      calc 1 / b * |1 - ‖u z‖ ^ 2| * ‖u z‖ * |φ z|
          ≤ 1 / b * 1 * 1 * max M3 0 :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left h1u (by positivity))
              (hbd z) (norm_nonneg _) (by positivity)) hφb (abs_nonneg _) (by positivity)
        _ = (1 / b) * max M3 0 := by ring
    refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) h3_b)
    · rw [norm_mul]; exact mul_le_mul hcx_b ((hM1 z hzc).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
    · rw [norm_mul]; exact mul_le_mul hcy_b ((hM2 z hzc).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  have hG_eq : ∫ z in Metric.ball (0 : ℂ) R₀, G_int z = 0 := by
    have hre_0 : (∫ z in Metric.ball (0 : ℂ) R₀, G_int z).re = 0 := by
      have h := hlin_c 1
      have hrew : ∀ z, (2 * b) * (G_int z).re =
          2 * b * (((uTx z - Complex.I * (A0x z : ℂ) * uT z) *
              starRingEnd ℂ (dxc (fun y => (1 : ℂ) * (φ y : ℂ)) z - Complex.I * (A0x z : ℂ) * ((1 : ℂ) * (φ z : ℂ)))).re +
            ((uTy z - Complex.I * (A0y z : ℂ) * uT z) *
              starRingEnd ℂ (dyc (fun y => (1 : ℂ) * (φ y : ℂ)) z - Complex.I * (A0y z : ℂ) * ((1 : ℂ) * (φ z : ℂ)))).re) -
            2 * (1 - ‖u z‖ ^ 2) * (uT z * starRingEnd ℂ ((1 : ℂ) * (φ z : ℂ))).re := fun z => by
        dsimp [G_int]; simp only [one_mul, hdx_c, hdy_c, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hb_pos.ne']; ring
      have hi_re := Complex.reCLM.integral_comp_comm hG_i
      rw [← Complex.reCLM_apply, ← hi_re]
      have : 2 * b * ∫ z in Metric.ball (0 : ℂ) R₀, (G_int z).re = 0 := by
        rw [← integral_const_mul]; simpa only [hrew] using h
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    have him_0 : (∫ z in Metric.ball (0 : ℂ) R₀, G_int z).im = 0 := by
      have h := hlin_c Complex.I
      have hdx_I : ∀ z, dxc (fun y => Complex.I * (φ y : ℂ)) z = Complex.I * (dx φ z : ℂ) := fun z => by
        unfold dxc
        have hl : HasDerivAt (fun s : ℝ => z + (s : ℂ)) 1 0 := (hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add z
        have hd := ((diff_of_sm (Complex.ofRealCLM.contDiff.comp hφ_cd) (z + ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_mul Complex.I
        rw [Complex.ofReal_zero, add_zero, ← deriv_x_eq_fderiv (diff_of_sm (Complex.ofRealCLM.contDiff.comp hφ_cd) z)] at hd
        exact hd.deriv.trans (congrArg (Complex.I * ·) (hdx_c z))
      have hdy_I : ∀ z, dyc (fun y => Complex.I * (φ y : ℂ)) z = Complex.I * (dy φ z : ℂ) := fun z => by
        unfold dyc
        have hl : HasDerivAt (fun s : ℝ => z + Complex.I * (s : ℂ)) Complex.I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul Complex.I).const_add z
        have hd := ((diff_of_sm (Complex.ofRealCLM.contDiff.comp hφ_cd) (z + Complex.I * ((0 : ℝ) : ℂ))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl).const_mul Complex.I
        rw [Complex.ofReal_zero, mul_zero, add_zero, ← deriv_y_eq_fderiv (diff_of_sm (Complex.ofRealCLM.contDiff.comp hφ_cd) z)] at hd
        exact hd.deriv.trans (congrArg (Complex.I * ·) (hdy_c z))
      have hrew : ∀ z, (2 * b) * (G_int z).im =
          2 * b * (((uTx z - Complex.I * (A0x z : ℂ) * uT z) *
              starRingEnd ℂ (dxc (fun y => Complex.I * (φ y : ℂ)) z - Complex.I * (A0x z : ℂ) * (Complex.I * (φ z : ℂ)))).re +
            ((uTy z - Complex.I * (A0y z : ℂ) * uT z) *
              starRingEnd ℂ (dyc (fun y => Complex.I * (φ y : ℂ)) z - Complex.I * (A0y z : ℂ) * (Complex.I * (φ z : ℂ)))).re) -
            2 * (1 - ‖u z‖ ^ 2) * (uT z * starRingEnd ℂ (Complex.I * (φ z : ℂ))).re := fun z => by
        dsimp [G_int]; simp only [hdx_I, hdy_I, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
        simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        field_simp [hb_pos.ne']; ring
      have hi_im := Complex.imCLM.integral_comp_comm hG_i
      rw [← Complex.imCLM_apply, ← hi_im]
      have : 2 * b * ∫ z in Metric.ball (0 : ℂ) R₀, (G_int z).im = 0 := by
        rw [← integral_const_mul]; simpa only [hrew] using h
      exact (mul_eq_zero.mp this).resolve_left (by positivity)
    exact Complex.ext hre_0 him_0
  have hdx_A0x : ∀ z, dx A0x z = 0 := fun z => by
    unfold dx A0x; simp
  have hdy_A0y : ∀ z, dy A0y z = 0 := fun z => by
    unfold dy A0y; simp
  have hibp_Ax : ∫ z in Metric.ball (0 : ℂ) R₀, uT z * ((A0x z * dx φ z : ℝ) : ℂ) =
      -∫ z in Metric.ball (0 : ℂ) R₀, uTx z * ((A0x z * φ z : ℝ) : ℂ) := by
    have h := hwg.1 (fun z => A0x z * φ z) (hA0x_cd.mul hφ_cd) (hφ_cs.mul_left)
      (tsupport_mul_subset_right.trans hφ_ts)
    have hd_eq : ∀ z, dx (fun y => A0x y * φ y) z = A0x z * dx φ z := fun z => by
      rw [dx_mul' hA0x_cd hφ_cd z, hdx_A0x z, zero_mul, zero_add]
    simpa only [hd_eq] using h
  have hibp_Ay : ∫ z in Metric.ball (0 : ℂ) R₀, uT z * ((A0y z * dy φ z : ℝ) : ℂ) =
      -∫ z in Metric.ball (0 : ℂ) R₀, uTy z * ((A0y z * φ z : ℝ) : ℂ) := by
    have h := hwg.2 (fun z => A0y z * φ z) (hA0y_cd.mul hφ_cd) (hφ_cs.mul_left)
      (tsupport_mul_subset_right.trans hφ_ts)
    have hd_eq : ∀ z, dy (fun y => A0y y * φ y) z = A0y z * dy φ z := fun z => by
      rw [dy_mul' hA0y_cd hφ_cd z, hdy_A0y z, zero_mul, zero_add]
    simpa only [hd_eq] using h
  have hi_1 : IntegrableOn (fun z => uTx z * (dx φ z : ℂ) + uTy z * (dy φ z : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
    (integrableOn_mul_ofReal_cont huTx_l2 (cont_of_sm (contDiff_dx hφ_cd))).add
      (integrableOn_mul_ofReal_cont huTy_l2 (cont_of_sm (contDiff_dy hφ_cd)))
  have hi_F : IntegrableOn (fun z => F z * (φ z : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
    integrableOn_mul_ofReal_cont hF_l2 hφ_cd.continuous
  have hi_Ax : IntegrableOn (fun z => uT z * ((A0x z * dx φ z : ℝ) : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
    integrableOn_mul_ofReal_cont huT_l2 (hA0x_cd.continuous.mul (cont_of_sm (contDiff_dx hφ_cd)))
  have hi_Ay : IntegrableOn (fun z => uT z * ((A0y z * dy φ z : ℝ) : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
    integrableOn_mul_ofReal_cont huT_l2 (hA0y_cd.continuous.mul (cont_of_sm (contDiff_dy hφ_cd)))
  have hi_TxA : IntegrableOn (fun z => uTx z * ((A0x z * φ z : ℝ) : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
    integrableOn_mul_ofReal_cont huTx_l2 (hA0x_cd.continuous.mul hφ_cd.continuous)
  have hi_TyA : IntegrableOn (fun z => uTy z * ((A0y z * φ z : ℝ) : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
    integrableOn_mul_ofReal_cont huTy_l2 (hA0y_cd.continuous.mul hφ_cd.continuous)
  have hG_split : ∀ z, G_int z = (uTx z * (dx φ z : ℂ) + uTy z * (dy φ z : ℂ)) +
      F z * (φ z : ℂ) +
      (-Complex.I * (uT z * ((A0x z * dx φ z : ℝ) : ℂ) + uTx z * ((A0x z * φ z : ℝ) : ℂ))) +
      (-Complex.I * (uT z * ((A0y z * dy φ z : ℝ) : ℂ) + uTy z * ((A0y z * φ z : ℝ) : ℂ))) := fun z => by
    dsimp [G_int, F, α₁, α₂, β]; push_cast; ring_nf; simp only [Complex.I_sq]; ring
  have hG_int_eq : ∫ z in Metric.ball (0 : ℂ) R₀, G_int z =
      (∫ z in Metric.ball (0 : ℂ) R₀, (uTx z * (dx φ z : ℂ) + uTy z * (dy φ z : ℂ))) +
      (∫ z in Metric.ball (0 : ℂ) R₀, F z * (φ z : ℂ)) := by
    have hG_rw := setIntegral_congr_fun (μ := volume) (s := Metric.ball (0 : ℂ) R₀)
      Metric.isOpen_ball.measurableSet (fun z _ => hG_split z)
    have hi_1F : IntegrableOn (fun z => (uTx z * (dx φ z : ℂ) + uTy z * (dy φ z : ℂ)) + F z * (φ z : ℂ)) (Metric.ball (0 : ℂ) R₀) :=
      hi_1.add hi_F
    have hi_x : IntegrableOn (fun z => -Complex.I * (uT z * ((A0x z * dx φ z : ℝ) : ℂ) + uTx z * ((A0x z * φ z : ℝ) : ℂ))) (Metric.ball (0 : ℂ) R₀) :=
      (hi_Ax.add hi_TxA).const_mul (-Complex.I)
    have hi_y : IntegrableOn (fun z => -Complex.I * (uT z * ((A0y z * dy φ z : ℝ) : ℂ) + uTy z * ((A0y z * φ z : ℝ) : ℂ))) (Metric.ball (0 : ℂ) R₀) :=
      (hi_Ay.add hi_TyA).const_mul (-Complex.I)
    have h1 := integral_add (hi_1F.add hi_x) hi_y
    have h2 := integral_add hi_1F hi_x
    have h3 := integral_add hi_1 hi_F
    have h4 := integral_add hi_Ax hi_TxA
    have h5 := integral_add hi_Ay hi_TyA
    dsimp only [Pi.add_apply] at h1 h2 h3 h4 h5
    rw [hG_rw, h1, h2, h3, integral_const_mul, integral_const_mul, h4, h5, hibp_Ax, hibp_Ay]
    ring
  linear_combination hG_eq - hG_int_eq

open scoped Classical in
open GeoFreeBdy.IntReg in
private lemma mv1_noarc_smooth_ball {b : ℝ} (hb_pos : 0 < b)
    {u : ℂ → ℂ} (hu_cd : ContDiff ℝ sm u) (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1)
    {Z' U₀ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₀_fr : frontier U₀ ⊆ Z')
    (hZ'_u0 : ∀ z ∈ Z', u z = 0)
    {uT uTx uTy : ℂ → ℂ}
    (huT_def : uT = fun z => if z ∈ U₀ then -u z else u z)
    (huTx_def : uTx = fun z => if z ∈ U₀ then -dxc u z else dxc u z)
    (huTy_def : uTy = fun z => if z ∈ U₀ then -dyc u z else dyc u z)
    (huT_cont : Continuous uT) (huT_norm : ∀ z : ℂ, ‖uT z‖ = ‖u z‖)
    (hnull_u0 : ∀ R₀ : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) R₀), u z ≠ 0)
    (hphase_lim : ∀ (R₀ : ℝ), 0 < R₀ → ∀ (φ : ℂ → ℂ), ContDiff ℝ sm φ → (∀ z, z ∉ Metric.ball (0 : ℂ) R₀ → φ z = 0) →
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z - Complex.I * (A0x z : ℂ) * uT z‖ ^ 2 + ‖uTy z - Complex.I * (A0y z : ℂ) * uT z‖ ^ 2) +
          (1 - ‖uT z‖ ^ 2) ^ 2 / 2)) ≤
      (∫ z in Metric.ball (0 : ℂ) R₀,
        (b * (‖uTx z + dxc φ z - Complex.I * (A0x z : ℂ) * (uT z + φ z)‖ ^ 2 +
              ‖uTy z + dyc φ z - Complex.I * (A0y z : ℂ) * (uT z + φ z)‖ ^ 2) +
          (1 - ‖uT z + φ z‖ ^ 2) ^ 2 / 2)))
    (hcont_zero_of_ibp : ∀ {r : ℝ} {g : ℂ → ℂ}, 0 < r → ContinuousOn g (Metric.ball (0 : ℂ) r) →
      (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0 : ℂ) r →
        ∫ z in Metric.ball (0 : ℂ) r, g z * (φ z : ℂ) = 0) →
      ∀ z ∈ Metric.ball (0 : ℂ) r, g z = 0)
    (hwg_ball : ∀ R₀ : ℝ, 0 < R₀ → HasWeakGrad (Metric.ball (0 : ℂ) R₀) uT uTx uTy) :
    ∀ R₀ : ℝ, 0 < R₀ →
      ∃ u_sm : ℂ → ℂ, ContDiff ℝ smTop u_sm ∧
        (∀ z ∈ Metric.ball (0 : ℂ) (R₀ / 2), u_sm z = uT z) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) (R₀ / 2), lapc u_sm z =
          2 * Complex.I * (((-z.im / 2 : ℝ) : ℂ) * dxc u_sm z + ((z.re / 2 : ℝ) : ℂ) * dyc u_sm z) +
          ((((-z.im / 2) ^ 2 + (z.re / 2) ^ 2 : ℝ)) : ℂ) * u_sm z -
          (((1 / b) * (1 - ‖u_sm z‖ ^ 2) : ℝ) : ℂ) * u_sm z) := by
  intro R₀ hR₀
  have hwg := hwg_ball R₀ hR₀
  have hfin_b : volume (Metric.ball (0 : ℂ) R₀) ≠ ⊤ := by
    rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : ℂ) R₀)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hfin_b⟩
  have hA0x_cd : ContDiff ℝ smTop A0x := Complex.imCLM.contDiff.neg.div_const 2
  have hA0y_cd : ContDiff ℝ smTop A0y := Complex.reCLM.contDiff.div_const 2
  have huT_l2 : MemLp uT 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) :=
    MemLp.of_bound huT_cont.aestronglyMeasurable 1 (Eventually.of_forall fun z => by rw [huT_norm]; exact hbd z)
  obtain ⟨Mx, hMx⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (cont_of_sm (contDiff_dxc hu_cd)).continuousOn
  obtain ⟨My, hMy⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn
    (cont_of_sm (contDiff_dyc hu_cd)).continuousOn
  have huTx_l2 : MemLp uTx 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) := by
    rw [huTx_def]
    exact MemLp.of_bound (Measurable.ite hU₀_open.measurableSet (cont_of_sm (contDiff_dxc hu_cd)).neg.measurable
      (cont_of_sm (contDiff_dxc hu_cd)).measurable).aestronglyMeasurable (max Mx 0)
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
        have : ‖if z ∈ U₀ then -dxc u z else dxc u z‖ = ‖dxc u z‖ := by by_cases hU : z ∈ U₀ <;> simp [hU]
        rw [this]; exact (hMx z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
  have huTy_l2 : MemLp uTy 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) := by
    rw [huTy_def]
    exact MemLp.of_bound (Measurable.ite hU₀_open.measurableSet (cont_of_sm (contDiff_dyc hu_cd)).neg.measurable
      (cont_of_sm (contDiff_dyc hu_cd)).measurable).aestronglyMeasurable (max My 0)
      ((ae_restrict_mem measurableSet_ball).mono fun z hz => by
        have : ‖if z ∈ U₀ then -dyc u z else dyc u z‖ = ‖dyc u z‖ := by by_cases hU : z ∈ U₀ <;> simp [hU]
        rw [this]; exact (hMy z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
  let α₁ : ℂ → ℂ := fun z => 2 * Complex.I * (A0x z : ℂ)
  let α₂ : ℂ → ℂ := fun z => 2 * Complex.I * (A0y z : ℂ)
  let β : ℂ → ℂ := fun z => (((A0x z ^ 2 + A0y z ^ 2 - (1 / b) * (1 - ‖u z‖ ^ 2) : ℝ)) : ℂ)
  let F : ℂ → ℂ := fun z => α₁ z * uTx z + α₂ z * uTy z + β z * uT z
  have hα₁_cd : ContDiff ℝ smTop α₁ := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hA0x_cd)
  have hα₂_cd : ContDiff ℝ smTop α₂ := contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hA0y_cd)
  have hβ_cd : ContDiff ℝ smTop β := by
    have heq : β = fun z => ((A0x z ^ 2 + A0y z ^ 2 - (1 / b) * (1 - ((u z).re ^ 2 + (u z).im ^ 2)) : ℝ) : ℂ) :=
      funext fun z => by dsimp [β]; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [heq]
    exact Complex.ofRealCLM.contDiff.comp
      (((hA0x_cd.pow 2).add (hA0y_cd.pow 2)).sub (contDiff_const.mul
        (contDiff_const.sub (((Complex.reCLM.contDiff.comp hu_cd).pow 2).add ((Complex.imCLM.contDiff.comp hu_cd).pow 2)))))
  have hF_l2 : MemLp F 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) := by
    have hm : ∀ {a v : ℂ → ℂ}, ContDiff ℝ smTop a → MemLp v 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) →
        MemLp (fun z => a z * v z) 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) := fun {a v} ha hv => by
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn ha.continuous.continuousOn
      exact memLp_bdd_mul (c := max M 0) hv ha.continuous.aestronglyMeasurable
        ((ae_restrict_mem measurableSet_ball).mono fun z hz =>
          (hM z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _))
    exact ((hm hα₁_cd huTx_l2).add (hm hα₂_cd huTy_l2)).add (hm hβ_cd huT_l2)
  have hlap_uT := mv1_noarc_lap_uT hb_pos hR₀ hu_cd hbd huTx_def huTy_def huT_cont huT_norm hwg hfin_b
    hA0x_cd hA0y_cd hMx hMy huT_l2 huTx_l2 huTy_l2 hF_l2 hphase_lim
  have hmem_L0 : ∀ {f : ℂ → ℂ}, MemLp f 2 (volume.restrict (Metric.ball (0 : ℂ) R₀)) →
      LocalHs 0 R₀ 0 f (3 * R₀ / 4) := fun {f} hf => by
    let f_ext : ℂ → ℂ := (Metric.ball (0 : ℂ) R₀).indicator f
    have hf_ext : MemLp f_ext 2 volume := by
      change eLpNorm f_ext 2 volume < ⊤
      rw [eLpNorm_indicator_eq_eLpNorm_restrict Metric.isOpen_ball.measurableSet.nullMeasurableSet]
      exact hf.eLpNorm_lt_top
    have hf_sq : MemLp f_ext 2 (volume.restrict (TorusH.sqIoc 0 R₀)) :=
      hf_ext.restrict (TorusH.sqIoc 0 R₀)
    have hgt := TorusH.memLp_toC_sq hR₀ hf_sq
    refine ⟨fun p => f_ext (TorusH.toC_sq 0 R₀ p), hgt,
      (TorusH.hasSum_sq_fcoeff2 hgt).summable.congr fun k => by simp, ?_⟩
    exact Eventually.of_forall fun p hlt =>
      Set.indicator_of_mem (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith)) f
  let r : ℕ → ℝ := fun m => R₀ * (5 / 8 + 1 / (2 : ℝ) ^ (m + 3))
  have hr_pos : ∀ m, 0 < r m := fun m => by dsimp [r]; positivity
  have hr_hi : ∀ m, 5 * R₀ / 8 < r m := fun m => by dsimp [r]; nlinarith [show 0 < 1 / (2 : ℝ) ^ (m + 3) by positivity]
  have hr_lt : ∀ m, r m < R₀ := fun m => by
    dsimp [r]
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (m + 3) := by
      calc (8 : ℝ) = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (m + 3) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_left 3 m)
    nlinarith [one_div_le_one_div_of_le (by norm_num) hpow]
  have hr_step : ∀ m, r (m + 1) < r m := fun m => by
    dsimp [r]
    nlinarith [one_div_lt_one_div_of_lt (by positivity : 0 < (2 : ℝ) ^ (m + 3))
      (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega : m + 3 < m + 1 + 3))]
  have hind : ∀ m : ℕ, LocalHs 0 R₀ m uT (r m) ∧ LocalHs 0 R₀ m uTx (r m) ∧ LocalHs 0 R₀ m uTy (r m) := fun m => by
    induction m with
    | zero =>
      have hr0 : r 0 = 3 * R₀ / 4 := by dsimp [r]; norm_num; ring
      rw [hr0]; exact ⟨hmem_L0 huT_l2, hmem_L0 huTx_l2, hmem_L0 huTy_l2⟩
    | succ m ih =>
      have hF_m : LocalHs 0 R₀ m F (r m) :=
        localHs_add
          (localHs_add
            (localHs_mul_smooth hR₀ (hr_lt m) (hr_pos m) hα₁_cd.contDiffOn ih.2.1)
            (localHs_mul_smooth hR₀ (hr_lt m) (hr_pos m) hα₂_cd.contDiffOn ih.2.2))
          (localHs_mul_smooth hR₀ (hr_lt m) (hr_pos m) hβ_cd.contDiffOn ih.1)
      have hg := localHs_lap_gain hR₀ (hr_pos (m + 1)) (hr_step m) (hr_lt m) hwg hlap_uT
        huT_l2 huTx_l2 huTy_l2 hF_l2 ih.1 ih.2.1 ih.2.2 hF_m
      exact ⟨localHs_mono (Nat.le_succ _) le_rfl hg.1, hg.2.1, hg.2.2⟩
  obtain ⟨u_sm, hu_cd', hu_ae⟩ := smooth_rep_of_localHs hR₀ (half_pos hR₀)
    (by linarith : R₀ / 2 < 5 * R₀ / 8) (by linarith : 5 * R₀ / 8 < R₀)
    (fun m => localHs_mono le_rfl (hr_hi m).le (hind m).1)
  have hu_eq : ∀ z ∈ Metric.ball (0 : ℂ) (R₀ / 2), u_sm z = uT z := fun z hz => by
    by_contra hne_z
    have hpos : 0 < ‖u_sm z - uT z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne_z)
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp ((hu_cd'.continuous.sub huT_cont).continuousAt (x := z)) (‖u_sm z - uT z‖) hpos
    obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    set ρ := min (δ / 2) (δ' / 2)
    have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hδ')
    have hsub_ρ : Metric.ball z ρ ⊆ Metric.ball (0 : ℂ) (R₀ / 2) := fun w hw =>
      hsub' (Metric.mem_ball.mpr (calc dist w z < ρ := Metric.mem_ball.mp hw
        _ ≤ δ' / 2 := min_le_right _ _
        _ < δ' := half_lt_self hδ'))
    have hae_sub : ∀ᵐ w ∂volume.restrict (Metric.ball z ρ), u_sm w = uT w :=
      ae_restrict_of_ae_restrict_of_subset hsub_ρ hu_ae
    have hvol_pos : 0 < volume (Metric.ball z ρ) := by
      rw [Complex.volume_ball]
      exact pos_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hρ).ne')
        (ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp Real.pi_pos.ne')))
    have hne_ae : (Metric.ball z ρ ∩ {w | u_sm w = uT w}).Nonempty := by
      by_contra hem
      have : volume (Metric.ball z ρ) = 0 := by
        rw [ae_iff, Measure.restrict_apply' Metric.isOpen_ball.measurableSet] at hae_sub
        exact measure_mono_null (t := {w | ¬u_sm w = uT w} ∩ Metric.ball z ρ)
          (fun w hw => ⟨fun h => hem ⟨w, hw, h⟩, hw⟩) hae_sub
      exact hvol_pos.ne' this
    obtain ⟨w, hwb, hweq⟩ := hne_ae
    have := hball (Metric.mem_ball.mpr (calc dist w z < ρ := Metric.mem_ball.mp hwb
      _ ≤ δ / 2 := min_le_left _ _
      _ < δ := half_lt_self hδ))
    rw [dist_eq_norm, Pi.sub_apply, Pi.sub_apply, hweq, sub_self, zero_sub, norm_neg] at this; linarith
  have hsub_half : Metric.ball (0 : ℂ) (R₀ / 2) ⊆ Metric.ball (0 : ℂ) R₀ :=
    Metric.ball_subset_ball (by linarith)
  have hdx_eq : dxc u_sm =ᵐ[volume.restrict (Metric.ball (0 : ℂ) (R₀ / 2))] uTx :=
    ((hnull_u0 (R₀ / 2)).mono fun z hzu => hzu).and (ae_restrict_mem Metric.isOpen_ball.measurableSet) |>.mono fun z ⟨hzu, hz⟩ => by
      have hzZ : z ∉ Z' := fun hZ => hzu (hZ'_u0 z hZ)
      by_cases hzU : z ∈ U₀
      · have hev : ∀ᶠ w in 𝓝 (z + ((0 : ℝ) : ℂ)), u_sm w = -u w := by
          rw [Complex.ofReal_zero, add_zero]
          exact Filter.eventually_of_mem ((Metric.isOpen_ball.inter hU₀_open).mem_nhds ⟨hz, hzU⟩) fun w hw => by
            rw [hu_eq w hw.1, huT_def]; dsimp only; exact ite_eq_left hw.2
        have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
        have hte : (fun t : ℝ => u_sm (z + (t : ℂ))) =ᶠ[𝓝 0] fun t => -u (z + (t : ℂ)) := hcx.tendsto.eventually hev
        unfold dxc; rw [hte.deriv_eq, show (fun t : ℝ => -u (z + (t : ℂ))) = -(fun t : ℝ => u (z + (t : ℂ))) from rfl,
          deriv.neg, huTx_def]; dsimp only; rw [ite_eq_left hzU]; rfl
      · have hz_ext : z ∈ (closure U₀)ᶜ := fun hcl => by
          have : z ∈ interior U₀ ∪ frontier U₀ := by rwa [frontier, Set.union_sdiff_cancel interior_subset_closure]
          exact this.elim (fun hi => hzU (interior_subset hi)) (fun hf => hzZ (hU₀_fr hf))
        have hev : ∀ᶠ w in 𝓝 (z + ((0 : ℝ) : ℂ)), u_sm w = u w := by
          rw [Complex.ofReal_zero, add_zero]
          exact Filter.eventually_of_mem ((Metric.isOpen_ball.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hz, hz_ext⟩) fun w hw => by
            rw [hu_eq w hw.1, huT_def]; dsimp only; exact ite_eq_right (fun h => hw.2 (subset_closure h))
        have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
        have hte : (fun t : ℝ => u_sm (z + (t : ℂ))) =ᶠ[𝓝 0] fun t => u (z + (t : ℂ)) := hcx.tendsto.eventually hev
        unfold dxc; rw [hte.deriv_eq, huTx_def]; dsimp only; rw [ite_eq_right hzU]; rfl
  have hdy_eq : dyc u_sm =ᵐ[volume.restrict (Metric.ball (0 : ℂ) (R₀ / 2))] uTy :=
    ((hnull_u0 (R₀ / 2)).mono fun z hzu => hzu).and (ae_restrict_mem Metric.isOpen_ball.measurableSet) |>.mono fun z ⟨hzu, hz⟩ => by
      have hzZ : z ∉ Z' := fun hZ => hzu (hZ'_u0 z hZ)
      by_cases hzU : z ∈ U₀
      · have hev : ∀ᶠ w in 𝓝 (z + Complex.I * ((0 : ℝ) : ℂ)), u_sm w = -u w := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]
          exact Filter.eventually_of_mem ((Metric.isOpen_ball.inter hU₀_open).mem_nhds ⟨hz, hzU⟩) fun w hw => by
            rw [hu_eq w hw.1, huT_def]; dsimp only; exact ite_eq_left hw.2
        have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        have hte : (fun t : ℝ => u_sm (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t => -u (z + Complex.I * (t : ℂ)) := hcy.tendsto.eventually hev
        unfold dyc; rw [hte.deriv_eq, show (fun t : ℝ => -u (z + Complex.I * (t : ℂ))) = -(fun t : ℝ => u (z + Complex.I * (t : ℂ))) from rfl,
          deriv.neg, huTy_def]; dsimp only; rw [ite_eq_left hzU]; rfl
      · have hz_ext : z ∈ (closure U₀)ᶜ := fun hcl => by
          have : z ∈ interior U₀ ∪ frontier U₀ := by rwa [frontier, Set.union_sdiff_cancel interior_subset_closure]
          exact this.elim (fun hi => hzU (interior_subset hi)) (fun hf => hzZ (hU₀_fr hf))
        have hev : ∀ᶠ w in 𝓝 (z + Complex.I * ((0 : ℝ) : ℂ)), u_sm w = u w := by
          rw [Complex.ofReal_zero, mul_zero, add_zero]
          exact Filter.eventually_of_mem ((Metric.isOpen_ball.inter isClosed_closure.isOpen_compl).mem_nhds ⟨hz, hz_ext⟩) fun w hw => by
            rw [hu_eq w hw.1, huT_def]; dsimp only; exact ite_eq_right (fun h => hw.2 (subset_closure h))
        have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        have hte : (fun t : ℝ => u_sm (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t => u (z + Complex.I * (t : ℂ)) := hcy.tendsto.eventually hev
        unfold dyc; rw [hte.deriv_eq, huTy_def]; dsimp only; rw [ite_eq_right hzU]; rfl
  let F_sm : ℂ → ℂ := fun z => α₁ z * dxc u_sm z + α₂ z * dyc u_sm z + β z * u_sm z
  have hFsm_cont : Continuous F_sm :=
    ((hα₁_cd.continuous.mul (cont_of_sm (contDiff_dxc hu_cd'))).add
      (hα₂_cd.continuous.mul (cont_of_sm (contDiff_dyc hu_cd')))).add (hβ_cd.continuous.mul hu_cd'.continuous)
  have hpde_half : ∀ z ∈ Metric.ball (0 : ℂ) (R₀ / 2), lapc u_sm z = F_sm z := by
    intro z hz
    have h_xx_c : Continuous (dxc (dxc u_sm)) := cont_of_sm (contDiff_dxc (contDiff_dxc hu_cd'))
    have h_yy_c : Continuous (dyc (dyc u_sm)) := cont_of_sm (contDiff_dyc (contDiff_dyc hu_cd'))
    have h_lap_c : Continuous (fun w => dxc (dxc u_sm) w + dyc (dyc u_sm) w) := h_xx_c.add h_yy_c
    have h0 := hcont_zero_of_ibp (half_pos hR₀) (h_lap_c.sub hFsm_cont).continuousOn
      (fun φ hφ_cd hφ_cs hφ_ts => by
        have hφ_out : ∀ w ∉ Metric.ball (0 : ℂ) (R₀ / 2), φ w = 0 :=
          fun w hw => image_eq_zero_of_notMem_tsupport fun hm => hw (hφ_ts hm)
        have hdx_c : ∀ w, dxc (fun y => (φ y : ℂ)) w = (dx φ w : ℂ) := fun w => by
          have hx : HasDerivAt (fun t : ℝ => φ (w + (t : ℂ))) (dx φ w) 0 := by simpa using hasDerivAt_x hφ_cd w 0
          unfold dxc; exact hx.ofReal_comp.deriv
        have hdy_c : ∀ w, dyc (fun y => (φ y : ℂ)) w = (dy φ w : ℂ) := fun w => by
          have hy : HasDerivAt (fun t : ℝ => φ (w + Complex.I * (t : ℂ))) (dy φ w) 0 := by simpa using hasDerivAt_y hφ_cd w 0
          unfold dyc; exact hy.ofReal_comp.deriv
        have hx := integral_ball_mul_dxc_eq_neg (z₀ := (0 : ℂ)) (half_pos hR₀) (contDiff_dxc hu_cd')
          (Complex.ofRealCLM.contDiff.comp hφ_cd) (fun w hw => by simp [hφ_out w hw])
        have hy := integral_ball_mul_dyc_eq_neg (z₀ := (0 : ℂ)) (half_pos hR₀) (contDiff_dyc hu_cd')
          (Complex.ofRealCLM.contDiff.comp hφ_cd) (fun w hw => by simp [hφ_out w hw])
        have heq_f : (⇑Complex.ofRealCLM ∘ φ) = fun y => (φ y : ℂ) := rfl
        rw [heq_f] at hx hy; simp_rw [hdx_c] at hx; simp_rw [hdy_c] at hy
        have hl := hlap_uT φ hφ_cd hφ_cs (hφ_ts.trans hsub_half)
        rw [setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
              (fun w _ hn => by
                have hne := isClosed_tsupport φ |>.isOpen_compl.mem_nhds fun hm => hn (hφ_ts hm)
                simp [dx_zero_of_ev_zero (Filter.eventually_of_mem hne fun y hy => image_eq_zero_of_notMem_tsupport hy),
                      dy_zero_of_ev_zero (Filter.eventually_of_mem hne fun y hy => image_eq_zero_of_notMem_tsupport hy)]),
            setIntegral_subset_of_zero Metric.isOpen_ball.measurableSet Metric.isOpen_ball.measurableSet hsub_half
              (fun w _ hn => by simp [hφ_out w hn])] at hl
        have hcongr1 : ∫ w in Metric.ball (0 : ℂ) (R₀ / 2), (dxc u_sm w * (dx φ w : ℂ) + dyc u_sm w * (dy φ w : ℂ)) =
            ∫ w in Metric.ball (0 : ℂ) (R₀ / 2), (uTx w * (dx φ w : ℂ) + uTy w * (dy φ w : ℂ)) :=
          integral_congr_ae (hdx_eq.and hdy_eq |>.mono fun w ⟨h1, h2⟩ => by dsimp only; rw [h1, h2])
        have hcongr2 : ∫ w in Metric.ball (0 : ℂ) (R₀ / 2), F_sm w * (φ w : ℂ) =
            ∫ w in Metric.ball (0 : ℂ) (R₀ / 2), F w * (φ w : ℂ) :=
          integral_congr_ae ((hdx_eq.and hdy_eq |>.and (ae_restrict_mem Metric.isOpen_ball.measurableSet)).mono fun w ⟨⟨h1, h2⟩, hw⟩ => by
            dsimp [F_sm, F]; rw [h1, h2, hu_eq w hw])
        have hic : ∀ f : ℂ → ℂ, Continuous f → IntegrableOn f (Metric.ball (0 : ℂ) (R₀ / 2)) := fun f hf =>
          hf.continuousOn.integrableOn_compact (isCompact_closedBall 0 (R₀ / 2)) |>.mono_set Metric.ball_subset_closedBall
        have hi_lap : IntegrableOn (fun w => (dxc (dxc u_sm) w + dyc (dyc u_sm) w) * (φ w : ℂ)) (Metric.ball (0 : ℂ) (R₀ / 2)) :=
          hic _ (((cont_of_sm (contDiff_dxc (contDiff_dxc hu_cd'))).add (cont_of_sm (contDiff_dyc (contDiff_dyc hu_cd')))).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))
        have hi_Fsm : IntegrableOn (fun w => F_sm w * (φ w : ℂ)) (Metric.ball (0 : ℂ) (R₀ / 2)) :=
          hic _ (hFsm_cont.mul (Complex.continuous_ofReal.comp hφ_cd.continuous))
        have hi_xx : IntegrableOn (fun w => dxc (dxc u_sm) w * (φ w : ℂ)) (Metric.ball (0 : ℂ) (R₀ / 2)) :=
          hic _ ((cont_of_sm (contDiff_dxc (contDiff_dxc hu_cd'))).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))
        have hi_yy : IntegrableOn (fun w => dyc (dyc u_sm) w * (φ w : ℂ)) (Metric.ball (0 : ℂ) (R₀ / 2)) :=
          hic _ ((cont_of_sm (contDiff_dyc (contDiff_dyc hu_cd'))).mul (Complex.continuous_ofReal.comp hφ_cd.continuous))
        have hi_xd : IntegrableOn (fun w => dxc u_sm w * (dx φ w : ℂ)) (Metric.ball (0 : ℂ) (R₀ / 2)) :=
          hic _ ((cont_of_sm (contDiff_dxc hu_cd')).mul (Complex.continuous_ofReal.comp (cont_of_sm (contDiff_dx hφ_cd))))
        have hi_yd : IntegrableOn (fun w => dyc u_sm w * (dy φ w : ℂ)) (Metric.ball (0 : ℂ) (R₀ / 2)) :=
          hic _ ((cont_of_sm (contDiff_dyc hu_cd')).mul (Complex.continuous_ofReal.comp (cont_of_sm (contDiff_dy hφ_cd))))
        simp_rw [Pi.sub_apply, sub_mul]
        rw [integral_sub hi_lap hi_Fsm]
        simp_rw [add_mul]
        rw [integral_add hi_xx hi_yy, hcongr2]
        have hadd_d := integral_add hi_xd hi_yd
        linear_combination hx + hy + hadd_d - hcongr1 - hl)
      z hz
    exact sub_eq_zero.mp h0
  refine ⟨u_sm, hu_cd', hu_eq, fun z hz => ?_⟩
  rw [hpde_half z hz]; dsimp [F_sm, α₁, α₂, β, A0x, A0y]
  have hnorm : ‖u_sm z‖ = ‖u z‖ := by rw [hu_eq z hz, huT_norm]
  rw [hnorm]; push_cast; ring

theorem entire_gl_discrete_zeros {b : ℝ} (hb_pos : 0 < b) (hb_lt : b < 1)
    {u : ℂ → ℂ} (hmin : IsPlanarLocalMin b u) (hbd : ∀ z : ℂ, ‖u z‖ ≤ 1)
    (hgl : SatisfiesEntireGL (1 / b) u) :
    ∀ z₀ : ℂ, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ Metric.ball z₀ r, z ≠ z₀ → u z ≠ 0 := by
  classical
  have hc_pos : 0 < 1 / b := by positivity
  have hne : ¬(∀ z : ℂ, u z = 0) := planarLocalMin_not_identically_zero hb_pos hb_lt hmin
  by_contra hnot; push Not at hnot
  obtain ⟨z₀, hz₀_acc⟩ := hnot
  have hz₀_0 : u z₀ = 0 := by
    by_contra hu0
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.mp (isOpen_ne.preimage hgl.1.continuous) z₀ hu0
    obtain ⟨w, hwb, _, hw0⟩ := hz₀_acc r hr
    exact hb hwb hw0
  have hz₀_Z' : z₀ ∈ accumZeros u := ⟨hz₀_0, hz₀_acc⟩
  obtain ⟨p₁, p₂, hp₁_not, hp₂_not, hp₁_nz, hp₂_nz, hp₂_notin⟩ :=
    exists_separated_side_points hc_pos hgl hne hz₀_Z'
  let Z' := accumZeros u
  have hZ'_cl : IsClosed Z' := isClosed_accumZeros hgl.1.continuous
  let U₀ : Set ℂ := connectedComponentIn Z'ᶜ p₁
  have hU₀_open : IsOpen U₀ := hZ'_cl.isOpen_compl.connectedComponentIn
  have hp₁_U₀ : p₁ ∈ U₀ := mem_connectedComponentIn hp₁_not
  have hU₀_fr : frontier U₀ ⊆ Z' := by
    intro w hw; by_contra hw_not
    have hcomp_eq := hZ'_cl.isOpen_compl.connectedComponentIn (x := w)
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hZ'_cl.isOpen_compl w hw_not
    obtain ⟨y, hy_U₀, hy_b⟩ := Metric.mem_closure_iff.mp hw.1 r hr
    have hwy : w ∈ connectedComponentIn Z'ᶜ y := by
      have hconn_b : IsPreconnected (Metric.ball w r) := (convex_ball w r).isPreconnected
      exact hconn_b.subset_connectedComponentIn (by rwa [Metric.mem_ball, dist_comm]) hsub (Metric.mem_ball_self hr)
    have hU₀_eq : connectedComponentIn Z'ᶜ y = U₀ := (connectedComponentIn_eq hy_U₀).symm
    have hw_U₀ : w ∈ U₀ := hU₀_eq ▸ hwy
    exact hw.2 (by rw [hU₀_open.interior_eq]; exact hw_U₀)
  have hp₂_ext : p₂ ∈ (closure U₀)ᶜ := fun hcl => by
    have : p₂ ∈ interior U₀ ∪ frontier U₀ := by
      rwa [frontier, Set.union_sdiff_cancel interior_subset_closure]
    rcases this with hi | hf
    · exact hp₂_notin (interior_subset hi)
    · exact hp₂_not (hU₀_fr hf)
  obtain ⟨C_st, hCst1, hCst⟩ := exists_smoothTransition_deriv_bound
  obtain ⟨C_log, hClog_pos, hlog_cut⟩ := exists_log_cutoff
  -- Smooth cutoff `χ_ε` equal to `smoothTransition (‖u‖ / ε - 1)` on `U₀` and `0` outside `U₀`.
  let χ : ℝ → ℂ → ℝ := fun ε z => if z ∈ U₀ then Real.smoothTransition (‖u z‖ / ε - 1) else 0
  obtain ⟨hχ_cd, hχ_grad_bd⟩ := mv1_noarc_chi_cd_grad hgl.1 hU₀_open (fun z hz => (hU₀_fr hz).1) hCst χ rfl
  -- Define the sign-flipped field `ũ` and its piecewise derivatives `ũx, ũy`.
  let uT : ℂ → ℂ := fun z => if z ∈ U₀ then -u z else u z
  let uTx : ℂ → ℂ := fun z => if z ∈ U₀ then -dxc u z else dxc u z
  let uTy : ℂ → ℂ := fun z => if z ∈ U₀ then -dyc u z else dyc u z
  have huT_cont : Continuous uT := by
    rw [continuous_iff_continuousAt]; intro z
    by_cases hzU : z ∈ U₀
    · exact hgl.1.continuous.neg.continuousAt.congr
        (Filter.eventually_of_mem (hU₀_open.mem_nhds hzU) fun w hw => by simp [uT, hw])
    · by_cases hcl : z ∈ closure U₀
      · have hu0 : u z = 0 := (hU₀_fr ⟨hcl, fun hi => hzU (interior_subset hi)⟩).1
        rw [Metric.continuousAt_iff]; intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hgl.1.continuous.continuousAt ε hε
        refine ⟨δ, hδ, fun w hw => ?_⟩
        have hnw : ‖u w‖ < ε := by simpa [hu0, dist_zero_right] using hball hw
        simp only [uT, hu0, hzU, ↓reduceIte, dist_zero_right]
        split_ifs <;> simpa
      · exact hgl.1.continuous.continuousAt.congr
          (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hcl) fun w hw => by
            dsimp [uT]; rw [ite_eq_right (fun h => hw (subset_closure h))])
  have huT_norm : ∀ z : ℂ, ‖uT z‖ = ‖u z‖ := fun z => by dsimp [uT]; split_ifs <;> simp
  have hcovX_uT : ∀ z : ℂ, uTx z - Complex.I * (A0x z : ℂ) * uT z = if z ∈ U₀ then -covX0 u z else covX0 u z :=
    fun z => by dsimp [uTx, uT, covX0]; split_ifs <;> ring
  have hcovY_uT : ∀ z : ℂ, uTy z - Complex.I * (A0y z : ℂ) * uT z = if z ∈ U₀ then -covY0 u z else covY0 u z :=
    fun z => by dsimp [uTy, uT, covY0]; split_ifs <;> ring
  -- Measure zero of `{u = 0}` on every ball!
  have hnull_u0 : ∀ R₀ : ℝ, ∀ᵐ z ∂volume.restrict (Metric.ball (0 : ℂ) R₀), u z ≠ 0 := fun R₀ => by
    rw [ae_iff]; simp only [not_not]
    rw [Measure.restrict_apply' measurableSet_ball]
    refine measure_mono_null (fun z hz => ?_) (volume_zero_set_eq_zero hc_pos hgl hne R₀)
    exact ⟨Metric.ball_subset_closedBall hz.2, hz.1⟩
  have hlog_cut' : ∀ R : ℝ, 2 ≤ R →
      ∃ η : ℂ → ℝ, ContDiff ℝ sm η ∧
        (∀ z : ℂ, ‖z‖ ≤ R → η z = 1) ∧
        (∀ z : ℂ, R ^ 2 ≤ ‖z‖ → η z = 0) ∧
        (∀ z : ℂ, 0 ≤ η z ∧ η z ≤ 1) ∧
        (∀ z : ℂ, η z ≠ 0 → ‖z‖ ≤ R ^ 2) ∧
        (∫ z : ℂ, (dx η z ^ 2 + dy η z ^ 2)) ≤ C_log / Real.log R := by
    intro R hR
    obtain ⟨η, hη_cd, hη_01, hη_one, hη_zero, _, hη_en⟩ := hlog_cut R hR
    refine ⟨η, hη_cd, hη_one, hη_zero, hη_01, fun z hz => by
      by_contra h; exact hz (hη_zero z (le_of_lt (not_le.mp h))), ?_⟩
    have hcompl0 : ∀ z ∈ (Metric.ball (0 : ℂ) (R ^ 2))ᶜ, dx η z ^ 2 + dy η z ^ 2 = 0 := fun z hz => by
      have hge : R ^ 2 ≤ ‖z‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      have hout : ∀ w, R ^ 2 < ‖w‖ → dx η w = 0 ∧ dy η w = 0 := fun w hw => by
        have hev : ∀ᶠ y in 𝓝 w, η y = 0 :=
          Filter.eventually_of_mem ((isOpen_lt continuous_const continuous_norm).mem_nhds hw) fun y hy => hη_zero y hy.le
        have hcx : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
        have hcy : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        have hevx' : ∀ᶠ y in 𝓝 (w + ((0 : ℝ) : ℂ)), η y = 0 := by rwa [Complex.ofReal_zero, add_zero]
        have hevy' : ∀ᶠ y in 𝓝 (w + Complex.I * ((0 : ℝ) : ℂ)), η y = 0 := by rwa [Complex.ofReal_zero, mul_zero, add_zero]
        have htx : (fun t : ℝ => η (w + (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := hcx.tendsto.eventually hevx'
        have hty : (fun t : ℝ => η (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun _ => 0 := hcy.tendsto.eventually hevy'
        exact ⟨by unfold dx; rw [htx.deriv_eq, deriv_const],
               by unfold dy; rw [hty.deriv_eq, deriv_const]⟩
      by_cases hgt : R ^ 2 < ‖z‖
      · obtain ⟨h1, h2⟩ := hout z hgt; simp [h1, h2]
      · have heq : ‖z‖ = R ^ 2 := le_antisymm (not_lt.mp hgt) hge
        have hcont_g : Continuous (fun w => dx η w ^ 2 + dy η w ^ 2) :=
          ((cont_of_sm (contDiff_dx hη_cd)).pow 2).add ((cont_of_sm (contDiff_dy hη_cd)).pow 2)
        by_contra hnz
        have hpos : 0 < dx η z ^ 2 + dy η z ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hnz)
        obtain ⟨δ, hδ, hbd_g⟩ := Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := z)) _ hpos
        set w : ℂ := ((R ^ 2 + δ / 2) / R ^ 2 : ℝ) * z
        have hR2_pos : 0 < R ^ 2 := by positivity
        have hRc : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
        have hw_d : dist w z < δ := by
          rw [dist_eq_norm, show w - z = ((δ / 2 / R ^ 2 : ℝ) : ℂ) * z by
            dsimp [w]; push_cast; field_simp [hRc]; ring,
            norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
          calc δ / 2 / R ^ 2 * R ^ 2 = δ / 2 := by field_simp [hR2_pos.ne']
            _ < δ := by linarith
        have hw_gt : R ^ 2 < ‖w‖ := by
          dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), heq]
          field_simp [hR2_pos.ne']; linarith
        obtain ⟨h1, h2⟩ := hout w hw_gt
        have := hbd_g hw_d; rw [h1, h2] at this; simp [Real.dist_eq] at this
        have habs : |-dy η z ^ 2 + -dx η z ^ 2| = dx η z ^ 2 + dy η z ^ 2 := by
          rw [show -dy η z ^ 2 + -dx η z ^ 2 = -(dx η z ^ 2 + dy η z ^ 2) by ring, abs_neg, abs_of_pos hpos]
        rw [habs] at this; linarith
    rwa [← setIntegral_eq_integral_of_forall_compl_eq_zero hcompl0]
  -- Helper: phase-flip sequence `v_{R, n} = exp(i π χ_{1/(n+1)} η_R) * u`.
  have hphase_lim := mv1_noarc_phase_lim hb_pos hb_lt hmin hbd hgl hU₀_open hCst1 hlog_cut' hχ_cd hχ_grad_bd
    rfl rfl rfl rfl hnull_u0
  -- Step 1: Weak gradient `HasWeakGrad (ball 0 R₀) uT uTx uTy` via `v_n = exp(i π χ_{1/(n+1)}) * u`.
  have hcont_zero_of_ibp : ∀ {r : ℝ} {g : ℂ → ℂ}, 0 < r → ContinuousOn g (Metric.ball (0 : ℂ) r) →
      (∀ φ : ℂ → ℝ, ContDiff ℝ smTop φ → HasCompactSupport φ → tsupport φ ⊆ Metric.ball (0 : ℂ) r →
        ∫ z in Metric.ball (0 : ℂ) r, g z * (φ z : ℂ) = 0) →
      ∀ z ∈ Metric.ball (0 : ℂ) r, g z = 0 := by
    intro r g _hr hgc hint z hz
    by_contra hnz
    have hpos : 0 < ‖g z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hnz)
    have hre_cont : ContinuousOn (fun w => (g w * starRingEnd ℂ (g z)).re) (Metric.ball (0 : ℂ) r) :=
      Complex.continuous_re.comp_continuousOn (hgc.mul continuousOn_const)
    have hre_z : (g z * starRingEnd ℂ (g z)).re = ‖g z‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.mul_conj, Complex.ofReal_re]
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
      (hre_cont.continuousAt (Metric.isOpen_ball.mem_nhds hz)) (‖g z‖ ^ 2 / 2) (half_pos hpos)
    obtain ⟨δ', hδ', hsub'⟩ := Metric.isOpen_iff.mp Metric.isOpen_ball z hz
    set ρ : ℝ := min (δ / 2) (δ' / 2)
    have hρ : 0 < ρ := lt_min (half_pos hδ) (half_pos hδ')
    have hsub_ρ : Metric.closedBall z ρ ⊆ Metric.ball (0 : ℂ) r := fun w hw =>
      hsub' (by rw [Metric.mem_ball]; exact lt_of_le_of_lt hw (by linarith [min_le_right (δ / 2) (δ' / 2)]))
    let bm : ContDiffBump z := ⟨ρ / 2, ρ, half_pos hρ, by linarith⟩
    have hbm_cd : ContDiff ℝ smTop (bm : ℂ → ℝ) := bm.contDiff
    have hbm_cs : HasCompactSupport (bm : ℂ → ℝ) := bm.hasCompactSupport
    have hbm_ts : tsupport (bm : ℂ → ℝ) ⊆ Metric.ball (0 : ℂ) r := by
      rw [bm.tsupport_eq]; exact hsub_ρ
    have h0 := hint bm hbm_cd hbm_cs hbm_ts
    have hre0 : ∫ w in Metric.ball (0 : ℂ) r, (g w * starRingEnd ℂ (g z)).re * bm w = 0 := by
      have hi_cb : IntegrableOn (fun w => g w * (bm w : ℂ)) (Metric.closedBall z ρ) :=
        ((hgc.mul (Complex.continuous_ofReal.comp bm.continuous).continuousOn).mono hsub_ρ).integrableOn_compact
          (isCompact_closedBall z ρ)
      have hi_diff : IntegrableOn (fun w => g w * (bm w : ℂ)) (Metric.ball (0 : ℂ) r \ Metric.closedBall z ρ) :=
        (integrableOn_zero (s := Metric.ball (0 : ℂ) r \ Metric.closedBall z ρ)).congr_fun (fun w hw => by
          have : ρ ≤ dist w z := le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall] using hw.2))
          rw [bm.zero_of_le_dist this, Complex.ofReal_zero, mul_zero])
          (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
      have hi : IntegrableOn (fun w => g w * (bm w : ℂ)) (Metric.ball (0 : ℂ) r) := by
        rw [← Set.union_sdiff_cancel hsub_ρ]; exact hi_cb.union hi_diff
      have h1 : ∫ w in Metric.ball (0 : ℂ) r, (g w * (bm w : ℂ)) * starRingEnd ℂ (g z) = 0 := by
        rw [integral_mul_const, h0, zero_mul]
      have h2 := congrArg Complex.re h1
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm (hi.mul_const _), Complex.zero_re] at h2
      refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun w _ => ?_).trans h2
      simp only [Complex.reCLM_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    have hsub_s : Metric.ball z (ρ / 2) ⊆ Metric.ball (0 : ℂ) r :=
      (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans hsub_ρ
    have hge_pt : ∀ w ∈ Metric.ball (0 : ℂ) r, 0 ≤ (g w * starRingEnd ℂ (g z)).re * bm w := fun w _ => by
      by_cases hw : w ∈ Metric.ball z ρ
      · have hdist : dist w z < δ := lt_trans (Metric.mem_ball.mp hw) (by linarith [min_le_left (δ / 2) (δ' / 2)])
        have := hball hdist; rw [Real.dist_eq, hre_z] at this
        exact mul_nonneg (by linarith [(abs_lt.mp this).1]) bm.nonneg
      · rw [bm.zero_of_le_dist (not_lt.mp hw), mul_zero]
    have hlow_pt : ∀ w ∈ Metric.ball z (ρ / 2),
        ‖g z‖ ^ 2 / 2 ≤ (g w * starRingEnd ℂ (g z)).re * bm w := fun w hw => by
      rw [bm.one_of_mem_closedBall (Metric.ball_subset_closedBall hw), mul_one]
      have hdist : dist w z < δ := lt_trans (Metric.mem_ball.mp hw) (by linarith [min_le_left (δ / 2) (δ' / 2)])
      have := hball hdist; rw [Real.dist_eq, hre_z] at this; linarith [(abs_lt.mp this).1]
    have hint_re : IntegrableOn (fun w => (g w * starRingEnd ℂ (g z)).re * bm w) (Metric.ball (0 : ℂ) r) := by
      have hi_cb : IntegrableOn (fun w => (g w * starRingEnd ℂ (g z)).re * bm w) (Metric.closedBall z ρ) volume :=
        ((hre_cont.mul bm.continuous.continuousOn).mono hsub_ρ).integrableOn_compact
          (isCompact_closedBall z ρ)
      have hi_diff : IntegrableOn (fun w => (g w * starRingEnd ℂ (g z)).re * bm w)
          (Metric.ball (0 : ℂ) r \ Metric.closedBall z ρ) :=
        (integrableOn_zero (s := Metric.ball (0 : ℂ) r \ Metric.closedBall z ρ)).congr_fun (fun w hw => by
          have : ρ ≤ dist w z := le_of_lt (not_le.mp (by simpa [Metric.mem_closedBall] using hw.2))
          rw [bm.zero_of_le_dist this, mul_zero])
          (Metric.isOpen_ball.measurableSet.diff Metric.isClosed_closedBall.measurableSet)
      rw [← Set.union_sdiff_cancel hsub_ρ]; exact hi_cb.union hi_diff
    have hpos_int : (‖g z‖ ^ 2 / 2) * (volume (Metric.ball z (ρ / 2))).toReal ≤
        ∫ w in Metric.ball (0 : ℂ) r, (g w * starRingEnd ℂ (g z)).re * bm w := by
      have h1 := setIntegral_mono_set hint_re (Eventually.of_forall fun w => by
        change 0 ≤ (g w * starRingEnd ℂ (g z)).re * bm w
        by_cases hw : w ∈ Metric.ball (0 : ℂ) r; exact hge_pt w hw
        · rw [bm.zero_of_le_dist (not_lt.mp fun hm => hw (hsub_ρ (Metric.ball_subset_closedBall hm))), mul_zero])
        (Eventually.of_forall hsub_s)
      have h2 := setIntegral_mono_on
        (integrableOn_const (by rw [Complex.volume_ball]; exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top))
        (hint_re.mono_set hsub_s) Metric.isOpen_ball.measurableSet hlow_pt
      simp only [setIntegral_const, smul_eq_mul, Measure.real] at h2
      linarith
    have hvol_pos : 0 < (volume (Metric.ball z (ρ / 2))).toReal := by
      rw [Complex.volume_ball]
      have hp1 : ENNReal.ofReal (ρ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 (ENNReal.ofReal_pos.mpr (half_pos hρ)).ne'
      have hp2 : (NNReal.pi : ENNReal) ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp Real.pi_pos.ne')
      exact ENNReal.toReal_pos (mul_ne_zero hp1 hp2)
        (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.coe_ne_top)
    nlinarith
  have hwg_ball := mv1_noarc_hwg_ball hgl.1 hbd hCst1 rfl hχ_cd hχ_grad_bd rfl rfl rfl hnull_u0
  -- Step 2: `uT` is `C^∞` and solves `SatisfiesEntireGL (1/b) uT` on every `ball 0 (R₀ / 2)`!
  have hsmooth_ball := mv1_noarc_smooth_ball hb_pos hgl.1 hbd hU₀_open hU₀_fr (fun z hz => hz.1)
    rfl rfl rfl huT_cont huT_norm hnull_u0 hphase_lim hcont_zero_of_ibp hwg_ball
  -- Step 3: Global `SatisfiesEntireGL (1/b) uT`, real-analyticity, identity theorem, contradiction!
  have huT_gl : SatisfiesEntireGL (1 / b) uT := by
    refine ⟨?_, fun z => by rw [huT_norm]; exact hbd z, fun z => ?_⟩
    · rw [contDiff_iff_contDiffAt]; intro z
      set R₀ := 2 * (‖z‖ + 2)
      obtain ⟨u_sm, hu_cd, hu_eq, _⟩ := hsmooth_ball R₀ (by positivity)
      have hz : z ∈ Metric.ball (0 : ℂ) (R₀ / 2) := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀]; linarith
      exact hu_cd.contDiffAt.congr_of_eventuallyEq
        (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => (hu_eq w hw).symm)
    · set R₀ := 2 * (‖z‖ + 2)
      obtain ⟨u_sm, hu_cd, hu_eq, hpde⟩ := hsmooth_ball R₀ (by positivity)
      have hz : z ∈ Metric.ball (0 : ℂ) (R₀ / 2) := by
        rw [Metric.mem_ball, dist_zero_right]; dsimp [R₀]; linarith
      have hev : u_sm =ᶠ[𝓝 z] uT :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => hu_eq w hw
      have hdx_ev : dxc u_sm =ᶠ[𝓝 z] dxc uT :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
          have hcx : ContinuousAt (fun t : ℝ => w + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
          have hev' : ∀ᶠ y in 𝓝 (w + ((0 : ℝ) : ℂ)), u_sm y = uT y := by
            rw [Complex.ofReal_zero, add_zero]; exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hu_eq
          have hte : (fun t : ℝ => u_sm (w + (t : ℂ))) =ᶠ[𝓝 0] fun t => uT (w + (t : ℂ)) := hcx.tendsto.eventually hev'
          unfold dxc; exact hte.deriv_eq
      have hdy_ev : dyc u_sm =ᶠ[𝓝 z] dyc uT :=
        Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hz) fun w hw => by
          have hcy : ContinuousAt (fun t : ℝ => w + Complex.I * (t : ℂ)) 0 :=
            continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
          have hev' : ∀ᶠ y in 𝓝 (w + Complex.I * ((0 : ℝ) : ℂ)), u_sm y = uT y := by
            rw [Complex.ofReal_zero, mul_zero, add_zero]; exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hw) hu_eq
          have hte : (fun t : ℝ => u_sm (w + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t => uT (w + Complex.I * (t : ℂ)) := hcy.tendsto.eventually hev'
          unfold dyc; exact hte.deriv_eq
      have hxx : dxc (dxc u_sm) z = dxc (dxc uT) z := by
        have hcx : ContinuousAt (fun t : ℝ => z + (t : ℂ)) 0 := continuousAt_const.add Complex.continuous_ofReal.continuousAt
        have hev' : ∀ᶠ y in 𝓝 (z + ((0 : ℝ) : ℂ)), dxc u_sm y = dxc uT y := by rwa [Complex.ofReal_zero, add_zero]
        have hte : (fun t : ℝ => dxc u_sm (z + (t : ℂ))) =ᶠ[𝓝 0] fun t => dxc uT (z + (t : ℂ)) := hcx.tendsto.eventually hev'
        unfold dxc; exact hte.deriv_eq
      have hyy : dyc (dyc u_sm) z = dyc (dyc uT) z := by
        have hcy : ContinuousAt (fun t : ℝ => z + Complex.I * (t : ℂ)) 0 :=
          continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)
        have hev' : ∀ᶠ y in 𝓝 (z + Complex.I * ((0 : ℝ) : ℂ)), dyc u_sm y = dyc uT y := by
          rwa [Complex.ofReal_zero, mul_zero, add_zero]
        have hte : (fun t : ℝ => dyc u_sm (z + Complex.I * (t : ℂ))) =ᶠ[𝓝 0] fun t => dyc uT (z + Complex.I * (t : ℂ)) := hcy.tendsto.eventually hev'
        unfold dyc; exact hte.deriv_eq
      have hlap_eq : lapc u_sm z = lapc uT z := by unfold lapc; rw [hxx, hyy]
      have h := hpde z hz
      rw [hlap_eq, hdx_ev.self_of_nhds, hdy_ev.self_of_nhds, hu_eq z hz] at h
      exact h
  have hdiff_an : ∀ z : ℂ, IsRealAnalyticAt2D (fun w => (uT w - u w).re) z ∧
      IsRealAnalyticAt2D (fun w => (uT w - u w).im) z := fun z => by
    obtain ⟨h1r, h1i⟩ := entireGL_isRealAnalyticAt2D hc_pos huT_gl z
    obtain ⟨h2r, h2i⟩ := entireGL_isRealAnalyticAt2D hc_pos hgl z
    have hsub : ∀ {f g : ℂ → ℝ}, IsRealAnalyticAt2D f z → IsRealAnalyticAt2D g z →
        ContDiff ℝ sm f → ContDiff ℝ sm g → IsRealAnalyticAt2D (fun w => f w - g w) z :=
      fun {f g} ⟨r1, C1, M1, hr1, hC1, hM1, hb1⟩ ⟨r2, C2, M2, hr2, hC2, hM2, hb2⟩ hf hg =>
        ⟨min r1 r2, C1 + C2, max M1 M2, lt_min hr1 hr2, by linarith,
         lt_of_lt_of_le hM1 (le_max_left _ _), fun p q w hw => by
          rw [congrFun (iterD_sub p q hf hg) w]
          have e1 := (hb1 p q w (Metric.ball_subset_ball (min_le_left _ _) hw)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hM1.le (le_max_left M1 M2) _) hC1) (Nat.cast_nonneg _))
          have e2 := (hb2 p q w (Metric.ball_subset_ball (min_le_right _ _) hw)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ hM2.le (le_max_right M1 M2) _) hC2) (Nat.cast_nonneg _))
          exact (abs_sub _ _).trans (calc
            |iterD p q f w| + |iterD p q g w| ≤
                C1 * max M1 M2 ^ (p + q) * ↑(p + q).factorial +
                C2 * max M1 M2 ^ (p + q) * ↑(p + q).factorial := add_le_add e1 e2
            _ = (C1 + C2) * max M1 M2 ^ (p + q) * ↑(p + q).factorial := by ring)⟩
    exact ⟨hsub h1r h2r (Complex.reCLM.contDiff.comp huT_gl.1) (Complex.reCLM.contDiff.comp hgl.1),
           hsub h1i h2i (Complex.imCLM.contDiff.comp huT_gl.1) (Complex.imCLM.contDiff.comp hgl.1)⟩
  obtain ⟨r₂, hr₂, hsub₂⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl p₂ hp₂_ext
  have hz_r : ∀ z : ℂ, (uT z - u z).re = 0 := fun z =>
    eq_zero_of_isRealAnalytic2D_open (Complex.reCLM.contDiff.comp (huT_gl.1.sub hgl.1))
      (fun w => (hdiff_an w).1) Metric.isOpen_ball ⟨p₂, Metric.mem_ball_self hr₂⟩ (fun w hw => by
        dsimp [uT]; rw [ite_eq_right (fun h => hsub₂ hw (subset_closure h))]; simp) z
  have hz_i : ∀ z : ℂ, (uT z - u z).im = 0 := fun z =>
    eq_zero_of_isRealAnalytic2D_open (Complex.imCLM.contDiff.comp (huT_gl.1.sub hgl.1))
      (fun w => (hdiff_an w).2) Metric.isOpen_ball ⟨p₂, Metric.mem_ball_self hr₂⟩ (fun w hw => by
        dsimp [uT]; rw [ite_eq_right (fun h => hsub₂ hw (subset_closure h))]; simp) z
  have heq_p1 : uT p₁ = u p₁ := sub_eq_zero.mp (Complex.ext (hz_r p₁) (hz_i p₁))
  simp only [uT, hp₁_U₀, ↓reduceIte] at heq_p1
  have hu_p1_0 : u p₁ = 0 := by linear_combination -heq_p1 / 2
  exact hp₁_nz hu_p1_0

end GeoMV1
