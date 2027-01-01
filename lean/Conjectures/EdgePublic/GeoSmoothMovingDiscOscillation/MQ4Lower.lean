import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ4Partition
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.MQ3EnergyMain

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy GeoFreeBdy.IntReg

/-- `MQ4` lower bound on the oscillation of `B U` over `ball z₀ t` (`t = A * r * √(log Q)`). -/
lemma mq4_lower {Ω : Set ℂ} (hΩ : SmoothDom Ω) {C_g : ℝ} (hCg : 0 < C_g) :
    ∃ A₀ C_lo : ℝ, 0 < A₀ ∧ 0 < C_lo ∧
      ∀ {K h r Q A : ℝ} {U : Field} {z₀ : ℂ},
        A₀ ≤ A → 1 ≤ K → 0 < h → 0 < r → r ≤ 1 → K * r = Q → 4 ≤ Q →
        1 ≤ Real.log Q → 8 * r ≤ A * r * Real.sqrt (Real.log Q) →
        hMin Ω K h U → Metric.closedBall z₀ (A * r * Real.sqrt (Real.log Q)) ⊆ Ω →
        (∀ z ∈ closure Ω, ‖covX U z‖ ^ 2 + ‖covY U z‖ ^ 2 ≤ (C_g * K) ^ 2) →
        (∀ z ∈ closure Ω, h / 2 ≤ B U z ∧ B U z ≤ 2 * h) →
        h = 1 / r ^ 2 →
        let t := A * r * Real.sqrt (Real.log Q)
        let L := Real.log Q
        L - 2 * Real.log L - C_lo ≤
          sSup ((B U) '' Metric.ball z₀ t) - sInf ((B U) '' Metric.ball z₀ t) := by
  obtain ⟨c₁, C₄, hc₁_pos, hC₄_pos, hmp3⟩ := mp3_cauchy_bound hΩ
  obtain ⟨C₃, hC₃_ge1, hmq3⟩ := mq3_disc_energy hΩ hCg
  obtain ⟨C_pu, C_cnt, hCpu_pos, hCcnt_pos, hpou⟩ := exists_lattice_pou
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_radCut_bounds (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1 / 2)
  let M_ψ : ℝ := max 1 M₀
  have hMψ_pos : 0 < M_ψ := lt_of_lt_of_le one_pos (le_max_left _ _)
  let c₀ : ℝ := Real.pi / 16
  have hc₀_pos : 0 < c₀ := by positivity
  let A₀ : ℝ := max 1 (Real.sqrt (8 * Real.pi * (2 * M₀) / c₀))
  let C_lo : ℝ := max 0 (max (Real.log (C₃ / c₁)) (Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)))) + 1
  have hC_lo_pos : 0 < C_lo := by dsimp [C_lo]; positivity
  refine ⟨A₀, C_lo, lt_of_lt_of_le one_pos (le_max_left _ _), hC_lo_pos, ?_⟩
  intro K h r Q A U z₀ hA hK hh hr hr1 hKQ hQ hL1 h8r hm hball hgrad hBbd hh_r
  intro t L
  have ht_pos : 0 < t := by linarith only [hr, h8r]
  have hQ_pos : 0 < Q := by linarith only [hQ]
  have hL_pos : 0 < L := by linarith only [hL1]
  have ht_sq : h * t ^ 2 = A ^ 2 * L := by
    dsimp [t, L]; rw [hh_r]; field_simp [hr.ne']; rw [Real.sq_sqrt hL_pos.le]
  let vals : Set ℝ := (B U) '' Metric.ball z₀ t
  have hB_cont : Continuous (B U) := (contDiff_B hm.1).continuous
  have hvals_ne : vals.Nonempty := ⟨B U z₀, z₀, Metric.mem_ball_self ht_pos, rfl⟩
  have hcb_cpct : IsCompact (Metric.closedBall z₀ t) := isCompact_closedBall z₀ t
  have hbd_up : BddAbove ((B U) '' Metric.closedBall z₀ t) := (hcb_cpct.image hB_cont).bddAbove
  have hbd_lo : BddBelow ((B U) '' Metric.closedBall z₀ t) := (hcb_cpct.image hB_cont).bddBelow
  have hvals_sub : vals ⊆ (B U) '' Metric.closedBall z₀ t := Set.image_mono Metric.ball_subset_closedBall
  let B_max : ℝ := sSup vals
  let B_min : ℝ := sInf vals
  let M : ℝ := B_max - B_min
  have hB_rng : ∀ z ∈ Metric.closedBall z₀ t, B_min ≤ B U z ∧ B U z ≤ B_max ∧ B U z ≤ 2 / r ^ 2 := fun z hz => by
    have hcl : B U z ∈ closure vals := by
      have : z ∈ closure (Metric.ball z₀ t) := by
        rw [closure_ball z₀ ht_pos.ne']; exact hz
      exact image_closure_subset_closure_image hB_cont (Set.mem_image_of_mem (B U) this)
    have hB_sub : ∀ w ∈ vals, B_min ≤ w ∧ w ≤ B_max := fun w hw =>
      ⟨csInf_le (hbd_lo.mono hvals_sub) hw, le_csSup (hbd_up.mono hvals_sub) hw⟩
    have hle_max : B U z ≤ B_max := (isClosed_Iic.closure_subset_iff.mpr fun w hw => (hB_sub w hw).2) hcl
    have hge_min : B_min ≤ B U z := (isClosed_Ici.closure_subset_iff.mpr fun w hw => (hB_sub w hw).1) hcl
    have hz_Ω : z ∈ closure Ω := subset_closure (hball hz)
    refine ⟨hge_min, hle_max, ?_⟩
    have := (hBbd z hz_Ω).2; rw [hh_r] at this
    linarith only [this, show 2 * (1 / r ^ 2) = 2 / r ^ 2 by ring]
  have hBmin_nn : 0 ≤ B_min := by
    refine le_csInf hvals_ne fun y ⟨x, hx, hxy⟩ => ?_
    rw [← hxy]
    exact (by linarith only [hh, (hBbd x (subset_closure (hball (Metric.ball_subset_closedBall hx)))).1] : 0 ≤ B U x)
  have hM_nn : 0 ≤ M := by
    obtain ⟨w, hw⟩ := hvals_ne
    exact sub_nonneg.mpr ((csInf_le (hbd_lo.mono hvals_sub) hw).trans (le_csSup (hbd_up.mono hvals_sub) hw))
  -- Trivial case: if `M > 2 * L`, then `L - 2 log L - C ≤ L ≤ 2 L < M`!
  by_cases hM_big : 2 * L < M
  · have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg hL1
    have hC1 : 1 ≤ C_lo := by
      have : 0 ≤ max 0 (max (Real.log (C₃ / c₁)) (Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)))) := le_max_left _ _
      dsimp [C_lo]; linarith only [this]
    linarith only [hM_big, hL1, hlogL_nn, hC1]
  have hM_le : M ≤ 2 * L := not_lt.mp hM_big
  -- Also if `ζ = exp(M) * (C₃ * L²) / Q > c₁`, immediate lower bound!
  let E_bd : ℝ := C₃ * L ^ 2
  have hE_ge1 : 1 ≤ E_bd := by dsimp [E_bd]; nlinarith only [hC₃_ge1, hL1]
  let ζ : ℝ := Real.exp M * E_bd / Q
  by_cases hζ_big : c₁ < ζ
  · have h1 : c₁ * Q / E_bd < Real.exp M := by
      rw [div_lt_iff₀ (by linarith only [hE_ge1])]
      have := (lt_div_iff₀ hQ_pos).mp hζ_big; linarith only [this]
    have h2 : Real.log (c₁ * Q / E_bd) < M := by
      calc Real.log (c₁ * Q / E_bd) < Real.log (Real.exp M) :=
            Real.log_lt_log (by positivity) h1
        _ = M := Real.log_exp M
    have h3 : Real.log (c₁ * Q / E_bd) = L - 2 * Real.log L - Real.log (C₃ / c₁) := by
      have heq : c₁ * Q / E_bd = Q / (L ^ 2 * (C₃ / c₁)) := by dsimp [E_bd]; field_simp [hc₁_pos.ne', hC₃_ge1.trans_lt' zero_lt_one |>.ne', hL_pos.ne']
      rw [heq, Real.log_div hQ_pos.ne' (by positivity), Real.log_mul (pow_ne_zero 2 hL_pos.ne') (by positivity),
          Real.log_pow]; push_cast; ring
    have hC_ge : Real.log (C₃ / c₁) ≤ C_lo := by
      have h1 : Real.log (C₃ / c₁) ≤ max 0 (max (Real.log (C₃ / c₁)) (Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)))) :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp [C_lo]; linarith only [h1]
    linarith only [h2, h3, hC_ge]
  have hζ_le : ζ ≤ c₁ := not_lt.mp hζ_big
  -- Construct global test bump `ψ(w) = radCut (1/4) (1/2) ((w - z₀) / t)`.
  let ψ : ℂ → ℝ := fun w => radCut (1 / 4) (1 / 2) ((w - z₀) / (t : ℂ))
  have hψ_cd : ContDiff ℝ smTop ψ :=
    (contDiff_radCut (1 / 4) (1 / 2)).comp ((contDiff_id.sub contDiff_const).div_const _)
  have hψ_ts : tsupport ψ ⊆ Metric.closedBall z₀ (t / 2) :=
    closure_minimal (fun w hw => by
      by_contra hnb
      have hgt : t / 2 < ‖w - z₀‖ := lt_of_not_ge (by simpa [Metric.mem_closedBall, dist_eq_norm] using hnb)
      exact hw (radCut_zero_of_ge (by norm_num) (by norm_num) (by
        rw [norm_div, Complex.norm_of_nonneg ht_pos.le, le_div_iff₀ ht_pos]; linarith only [hgt])))
      Metric.isClosed_closedBall
  have hψ_sc : ∀ w,
      dx ψ w = dx (radCut (1 / 4) (1 / 2)) ((w - z₀) / (t : ℂ)) / t ∧
      dy ψ w = dy (radCut (1 / 4) (1 / 2)) ((w - z₀) / (t : ℂ)) / t ∧
      dx (dx ψ) w = dx (dx (radCut (1 / 4) (1 / 2))) ((w - z₀) / (t : ℂ)) / t ^ 2 ∧
      dy (dy ψ) w = dy (dy (radCut (1 / 4) (1 / 2))) ((w - z₀) / (t : ℂ)) / t ^ 2 := fun w => by
    let ψ₀ := radCut (1 / 4) (1 / 2)
    have hψ₀_cd : ContDiff ℝ smTop ψ₀ := contDiff_radCut (1 / 4) (1 / 2)
    have hd1 : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → ∀ q,
        dx (fun y => g ((y - z₀) / (t : ℂ))) q = dx g ((q - z₀) / (t : ℂ)) / t := fun g hg q => by
      have hl : HasDerivAt (fun u : ℝ => (q + (u : ℂ) - z₀) / (t : ℂ)) ((t⁻¹ : ℝ) • (1 : ℂ)) 0 :=
        (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_add q).sub_const z₀).div_const (t : ℂ)
          |>.congr_deriv (by rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofRealCLM_apply, Complex.ofReal_one, one_div, mul_one])
      have hf : HasFDerivAt g (fderiv ℝ g ((q - z₀) / (t : ℂ))) ((q + ((0 : ℝ) : ℂ) - z₀) / (t : ℂ)) := by
        simpa only [Complex.ofReal_zero, add_zero] using (hg.differentiable smTop_ne_zero _).hasFDerivAt
      change deriv (fun u : ℝ => g ((q + (u : ℂ) - z₀) / (t : ℂ))) 0 = _
      have hd := (hf.comp_hasDerivAt (0 : ℝ) hl).deriv
      change deriv (fun u : ℝ => g ((q + (u : ℂ) - z₀) / (t : ℂ))) 0 = _ at hd
      rw [hd, map_smul, ← dx_eq_fderiv (hg.differentiable smTop_ne_zero _),
          smul_eq_mul, div_eq_inv_mul]; ring
    have hd2 : ∀ g : ℂ → ℝ, ContDiff ℝ smTop g → ∀ q,
        dy (fun y => g ((y - z₀) / (t : ℂ))) q = dy g ((q - z₀) / (t : ℂ)) / t := fun g hg q => by
      have hl : HasDerivAt (fun u : ℝ => (q + Complex.I * (u : ℂ) - z₀) / (t : ℂ)) ((t⁻¹ : ℝ) • Complex.I) 0 :=
        ((((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul Complex.I).const_add q).sub_const z₀).div_const (t : ℂ)
          |>.congr_deriv (by rw [Complex.real_smul, Complex.ofReal_inv, Complex.ofRealCLM_apply, Complex.ofReal_one]; ring)
      have hf : HasFDerivAt g (fderiv ℝ g ((q - z₀) / (t : ℂ))) ((q + Complex.I * ((0 : ℝ) : ℂ) - z₀) / (t : ℂ)) := by
        simpa only [Complex.ofReal_zero, mul_zero, add_zero] using (hg.differentiable smTop_ne_zero _).hasFDerivAt
      change deriv (fun u : ℝ => g ((q + Complex.I * (u : ℂ) - z₀) / (t : ℂ))) 0 = _
      have hd := (hf.comp_hasDerivAt (0 : ℝ) hl).deriv
      change deriv (fun u : ℝ => g ((q + Complex.I * (u : ℂ) - z₀) / (t : ℂ))) 0 = _ at hd
      rw [hd, map_smul, ← dy_eq_fderiv (hg.differentiable smTop_ne_zero _),
          smul_eq_mul, div_eq_inv_mul]; ring
    refine ⟨hd1 ψ₀ hψ₀_cd w, hd2 ψ₀ hψ₀_cd w, ?_, ?_⟩
    · rw [show dx ψ = fun q => dx ψ₀ ((q - z₀) / (t : ℂ)) / t from funext fun q => hd1 ψ₀ hψ₀_cd q]
      have hd_g : Differentiable ℝ (fun q => dx ψ₀ ((q - z₀) / (t : ℂ))) :=
        ((contDiff_dx hψ₀_cd).comp ((contDiff_id.sub contDiff_const).div_const _)).differentiable smTop_ne_zero
      have hc : dx (fun q => dx ψ₀ ((q - z₀) / (t : ℂ)) / t) w = dx (fun q => dx ψ₀ ((q - z₀) / (t : ℂ))) w / t :=
        (((hasDerivAt_x_comp (hd_g w)).congr_deriv (dx_eq_fderiv (hd_g w)).symm).div_const t).deriv
      rw [hc, hd1 (dx ψ₀) (contDiff_dx hψ₀_cd) w]; ring
    · rw [show dy ψ = fun q => dy ψ₀ ((q - z₀) / (t : ℂ)) / t from funext fun q => hd2 ψ₀ hψ₀_cd q]
      have hd_g : Differentiable ℝ (fun q => dy ψ₀ ((q - z₀) / (t : ℂ))) :=
        ((contDiff_dy hψ₀_cd).comp ((contDiff_id.sub contDiff_const).div_const _)).differentiable smTop_ne_zero
      have hc : dy (fun q => dy ψ₀ ((q - z₀) / (t : ℂ)) / t) w = dy (fun q => dy ψ₀ ((q - z₀) / (t : ℂ))) w / t :=
        (((hasDerivAt_y_comp (hd_g w)).congr_deriv (dy_eq_fderiv (hd_g w)).symm).div_const t).deriv
      rw [hc, hd2 (dy ψ₀) (contDiff_dy hψ₀_cd) w]; ring
  have hrt_le1 : r / t ≤ 1 := (div_le_one ht_pos).mpr (by linarith only [h8r, hr])
  have hψ_bd : ∀ w, |ψ w| ≤ M_ψ ∧ r * |dx ψ w| ≤ M_ψ ∧ r * |dy ψ w| ≤ M_ψ ∧
      r ^ 2 * |dx (dx ψ) w| ≤ M_ψ ∧ r ^ 2 * |dy (dy ψ) w| ≤ M_ψ := fun w => by
    obtain ⟨h1, h2, h3, h4⟩ := hψ_sc w
    obtain ⟨b1, b2, b3, _, b5⟩ := hM₀ ((w - z₀) / (t : ℂ))
    have h0 := radCut_mem_Icc (1 / 4) (1 / 2) ((w - z₀) / (t : ℂ))
    refine ⟨by dsimp [ψ]; rw [abs_of_nonneg h0.1]; exact h0.2.trans (le_max_left _ _), ?_, ?_, ?_, ?_⟩
    · rw [h1, abs_div, abs_of_pos ht_pos, show r * (|dx (radCut (1 / 4) (1 / 2)) ((w - z₀) / (t : ℂ))| / t) =
        (r / t) * |dx (radCut (1 / 4) (1 / 2)) ((w - z₀) / (t : ℂ))| by ring]
      calc _ ≤ 1 * M₀ := mul_le_mul hrt_le1 b1 (abs_nonneg _) zero_le_one
        _ ≤ M_ψ := by rw [one_mul]; exact le_max_right _ _
    · rw [h2, abs_div, abs_of_pos ht_pos, show r * (|dy (radCut (1 / 4) (1 / 2)) ((w - z₀) / (t : ℂ))| / t) =
        (r / t) * |dy (radCut (1 / 4) (1 / 2)) ((w - z₀) / (t : ℂ))| by ring]
      calc _ ≤ 1 * M₀ := mul_le_mul hrt_le1 b2 (abs_nonneg _) zero_le_one
        _ ≤ M_ψ := by rw [one_mul]; exact le_max_right _ _
    · rw [h3, abs_div, abs_of_pos (pow_pos ht_pos 2), show r ^ 2 * (|dx (dx (radCut (1 / 4) (1 / 2))) ((w - z₀) / (t : ℂ))| / t ^ 2) =
        (r / t) ^ 2 * |dx (dx (radCut (1 / 4) (1 / 2))) ((w - z₀) / (t : ℂ))| by ring]
      calc _ ≤ 1 * M₀ := mul_le_mul (by nlinarith only [hrt_le1, div_nonneg hr.le ht_pos.le]) b3 (abs_nonneg _) zero_le_one
        _ ≤ M_ψ := by rw [one_mul]; exact le_max_right _ _
    · rw [h4, abs_div, abs_of_pos (pow_pos ht_pos 2), show r ^ 2 * (|dy (dy (radCut (1 / 4) (1 / 2))) ((w - z₀) / (t : ℂ))| / t ^ 2) =
        (r / t) ^ 2 * |dy (dy (radCut (1 / 4) (1 / 2))) ((w - z₀) / (t : ℂ))| by ring]
      calc _ ≤ 1 * M₀ := mul_le_mul (by nlinarith only [hrt_le1, div_nonneg hr.le ht_pos.le]) b5 (abs_nonneg _) zero_le_one
        _ ≤ M_ψ := by rw [one_mul]; exact le_max_right _ _
  -- Lower bound `∫_Ω B U ψ ≥ (c₀ / 2) * A² * L` and upper bound `|∫_Ω B U Δψ| ≤ 2 π M₀ * L`.
  have hI_ψ_lo : (c₀ / 2) * A ^ 2 * L ≤ ∫ z in Ω, B U z * ψ z := by
    have hI_all := intOn_of_contOn_compact hΩ.2.2.1 (hB_cont.mul hψ_cd.continuous).continuousOn
    have hsub : Metric.closedBall z₀ (t / 4) ⊆ Ω := (Metric.closedBall_subset_closedBall (by linarith only [ht_pos])).trans hball
    have hnn : ∀ z ∈ Ω, 0 ≤ B U z * ψ z := fun z hz =>
      mul_nonneg (by linarith only [hh, (hBbd z (subset_closure hz)).1]) (radCut_mem_Icc _ _ _).1
    have hmono := setIntegral_mono_set hI_all ((ae_restrict_mem hΩ.1.measurableSet).mono hnn)
      (Eventually.of_forall hsub)
    have hvol : (volume (Metric.closedBall z₀ (t / 4))).toReal = c₀ * t ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ t / 4), ENNReal.coe_toReal]
      dsimp [c₀]; ring
    have hlo : (c₀ / 2) * A ^ 2 * L ≤ ∫ z in Metric.closedBall z₀ (t / 4), B U z * ψ z := by
      calc (c₀ / 2) * A ^ 2 * L = (c₀ * t ^ 2) * (h / 2) := by rw [mul_assoc, ← ht_sq]; ring
        _ = ∫ _z in Metric.closedBall z₀ (t / 4), h / 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
        _ ≤ ∫ z in Metric.closedBall z₀ (t / 4), B U z * ψ z :=
            setIntegral_mono_on (integrableOn_const measure_closedBall_lt_top.ne)
              (hI_all.mono_set hsub) measurableSet_closedBall fun z hz => by
                have hψ1 : ψ z = 1 := radCut_one_of_le (by norm_num) (by norm_num) (by
                  rw [norm_div, Complex.norm_of_nonneg ht_pos.le, div_le_iff₀ ht_pos]
                  have : ‖z - z₀‖ ≤ t / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
                  linarith only [this])
                rw [hψ1, mul_one]; exact (hBbd z (subset_closure (hsub hz))).1
    exact hlo.trans hmono
  have hI_Δ_hi : |∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z)| ≤ 2 * Real.pi * M₀ * L := by
    let Δψ : ℂ → ℝ := fun z => dx (dx ψ) z + dy (dy ψ) z
    have hΔ_cd : ContDiff ℝ smTop Δψ := (contDiff_dx (contDiff_dx hψ_cd)).add (contDiff_dy (contDiff_dy hψ_cd))
    have hψ_fr : ∀ z ∈ frontier Ω, dx ψ z = 0 ∧ dy ψ z = 0 := fun z hz => by
      have hnt : z ∉ Metric.closedBall z₀ (t / 2) := fun hm =>
        hz.2 (hΩ.1.interior_eq.symm ▸ hball (Metric.closedBall_subset_closedBall (by linarith only [ht_pos]) hm))
      have hnot : z ∉ tsupport ψ := fun h => hnt (hψ_ts h)
      have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
      exact ⟨dx_zero_of_ev_zero hev, dy_zero_of_ev_zero hev⟩
    have hΔ_zero : ∫ z in Ω, Δψ z = 0 := by
      have h1 := EL.integral_dx_eq_zero hΩ (contDiff_dx hψ_cd) (fun z hz => (hψ_fr z hz).1)
      have h2 := EL.integral_dy_eq_zero hΩ (contDiff_dy hψ_cd) (fun z hz => (hψ_fr z hz).2)
      rw [integral_add (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dx (contDiff_dx hψ_cd)).continuous.continuousOn)
          (intOn_of_contOn_compact hΩ.2.2.1 (contDiff_dy (contDiff_dy hψ_cd)).continuous.continuousOn), h1, h2, add_zero]
    have hΔ_eq : ∫ z in Ω, B U z * Δψ z = ∫ z in Ω, (B U z - B_min) * Δψ z := by
      have heq : (fun z => B U z * Δψ z) = fun z => (B U z - B_min) * Δψ z + B_min * Δψ z := funext fun z => by ring
      rw [heq, integral_add (f := fun z => (B U z - B_min) * Δψ z) (g := fun z => B_min * Δψ z)
          (intOn_of_contOn_compact hΩ.2.2.1 ((hB_cont.sub continuous_const).mul hΔ_cd.continuous).continuousOn)
          (intOn_of_contOn_compact hΩ.2.2.1 (continuous_const.mul hΔ_cd.continuous).continuousOn),
          integral_const_mul, hΔ_zero, mul_zero, add_zero]
    rw [hΔ_eq]
    have hΔ_supp : ∀ z, z ∉ Metric.closedBall z₀ (t / 2) → Δψ z = 0 := fun z hz => by
      have hnot : z ∉ tsupport ψ := fun h => hz (hψ_ts h)
      have hdx0 : dx ψ =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
        fun q hq => dx_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp hq)
      have hdy0 : dy ψ =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem ((isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot)
        fun q hq => dy_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp hq)
      dsimp [Δψ]; rw [dx_zero_of_ev_zero hdx0, dy_zero_of_ev_zero hdy0, add_zero]
    have hvol : (volume (Metric.closedBall z₀ (t / 2))).toReal = Real.pi * t ^ 2 / 4 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          ENNReal.toReal_ofReal (by positivity : 0 ≤ t / 2), ENNReal.coe_toReal]
      change (t / 2) ^ 2 * Real.pi = Real.pi * t ^ 2 / 4; ring
    have hres : ∫ z in Ω, (B U z - B_min) * Δψ z = ∫ z in Metric.closedBall z₀ (t / 2), (B U z - B_min) * Δψ z := by
      have hsub := (Metric.closedBall_subset_closedBall (by linarith only [ht_pos] : t / 2 ≤ t)).trans hball
      rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator measurableSet_closedBall]
      congr 1; ext z
      by_cases h1 : z ∈ Metric.closedBall z₀ (t / 2)
      · rw [Set.indicator_of_mem (hsub h1), Set.indicator_of_mem h1]
      · rw [Set.indicator_of_notMem h1]; by_cases h2 : z ∈ Ω
        · rw [Set.indicator_of_mem h2, hΔ_supp z h1, mul_zero]
        · rw [Set.indicator_of_notMem h2]
    rw [hres]
    calc |∫ z in Metric.closedBall z₀ (t / 2), (B U z - B_min) * Δψ z|
        ≤ ∫ z in Metric.closedBall z₀ (t / 2), |(B U z - B_min) * Δψ z| := abs_integral_le_integral_abs
      _ ≤ ∫ _z in Metric.closedBall z₀ (t / 2), M * (2 * M₀ / t ^ 2) :=
          setIntegral_mono_on (((hB_cont.sub continuous_const).mul hΔ_cd.continuous).abs.continuousOn.integrableOn_compact (μ := volume) (isCompact_closedBall z₀ (t / 2)))
            (integrableOn_const measure_closedBall_lt_top.ne) measurableSet_closedBall fun z hz => by
              have hbr := hB_rng z (Metric.closedBall_subset_closedBall (by linarith only [ht_pos]) hz)
              have hΔb : |Δψ z| ≤ 2 * M₀ / t ^ 2 := by
                obtain ⟨_, _, h3, h4⟩ := hψ_sc z
                obtain ⟨_, _, b3, _, b5⟩ := hM₀ ((z - z₀) / (t : ℂ))
                dsimp [Δψ]; rw [h3, h4]
                calc |dx (dx (radCut (1 / 4) (1 / 2))) ((z - z₀) / (t : ℂ)) / t ^ 2 +
                      dy (dy (radCut (1 / 4) (1 / 2))) ((z - z₀) / (t : ℂ)) / t ^ 2|
                    ≤ |dx (dx (radCut (1 / 4) (1 / 2))) ((z - z₀) / (t : ℂ))| / t ^ 2 +
                      |dy (dy (radCut (1 / 4) (1 / 2))) ((z - z₀) / (t : ℂ))| / t ^ 2 :=
                        (abs_add_le _ _).trans_eq (by simp [abs_div, abs_of_pos (pow_pos ht_pos 2)])
                  _ ≤ M₀ / t ^ 2 + M₀ / t ^ 2 := add_le_add (div_le_div_of_nonneg_right b3 (by positivity)) (div_le_div_of_nonneg_right b5 (by positivity))
                  _ = 2 * M₀ / t ^ 2 := by ring
              rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hbr.1)]
              exact mul_le_mul (by dsimp [M]; linarith only [hbr.2.1]) hΔb (abs_nonneg _) hM_nn
      _ = (Real.pi * t ^ 2 / 4) * (M * (2 * M₀ / t ^ 2)) := by rw [setIntegral_const, smul_eq_mul, Measure.real, hvol]
      _ = Real.pi * M₀ * M / 2 := by field_simp [ht_pos.ne']; ring
      _ ≤ 2 * Real.pi * M₀ * L := by
          have hpm : 0 ≤ Real.pi * M₀ := mul_nonneg Real.pi_pos.le hM₀_pos.le
          nlinarith only [hM_le, hpm, hL_pos]
  have hI_lhs : (c₀ / 4) * A ^ 2 * L ≤ |∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z - ψ z)| := by
    have hA_sq : 8 * Real.pi * (2 * M₀) / c₀ ≤ A ^ 2 := by
      have h1 : Real.sqrt (8 * Real.pi * (2 * M₀) / c₀) ≤ A := (le_max_right _ _).trans hA
      have := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
      rwa [Real.sq_sqrt (by positivity)] at this
    have hdom : 2 * Real.pi * M₀ * L ≤ (c₀ / 4) * A ^ 2 * L := by
      have h1 := mul_le_mul_of_nonneg_left hA_sq (by positivity : 0 ≤ c₀ / 4)
      have heq : c₀ / 4 * (8 * Real.pi * (2 * M₀) / c₀) = 4 * Real.pi * M₀ := by field_simp [hc₀_pos.ne']; ring
      have hpm : 0 ≤ Real.pi * M₀ := mul_nonneg Real.pi_pos.le hM₀_pos.le
      have h2 : 2 * Real.pi * M₀ ≤ c₀ / 4 * A ^ 2 := by linarith only [h1, heq, hpm]
      exact mul_le_mul_of_nonneg_right h2 hL_pos.le
    have hsub : ∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z - ψ z) =
        (∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z)) - ∫ z in Ω, B U z * ψ z := by
      have heq : (fun z => B U z * (dx (dx ψ) z + dy (dy ψ) z - ψ z)) =
          fun z => B U z * (dx (dx ψ) z + dy (dy ψ) z) - B U z * ψ z := funext fun z => by ring
      rw [heq, integral_sub (f := fun z => B U z * (dx (dx ψ) z + dy (dy ψ) z)) (g := fun z => B U z * ψ z)
        (intOn_of_contOn_compact hΩ.2.2.1 (hB_cont.mul ((contDiff_dx (contDiff_dx hψ_cd)).add (contDiff_dy (contDiff_dy hψ_cd))).continuous).continuousOn)
        (intOn_of_contOn_compact hΩ.2.2.1 (hB_cont.mul hψ_cd.continuous).continuousOn)]
    rw [hsub]
    have htri : (∫ z in Ω, B U z * ψ z) - |∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z)| ≤
        |(∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z)) - ∫ z in Ω, B U z * ψ z| := by
      have := le_abs_self ((∫ z in Ω, B U z * ψ z) - ∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z))
      rw [abs_sub_comm] at this
      have h2 := le_abs_self (∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z))
      linarith only [this, h2]
    linarith only [hI_ψ_lo, hI_Δ_hi, hdom, htri]
  -- Decompose via the lattice partition of unity `hpou` and apply `MQ3` + `MP3` on every piece.
  obtain ⟨pts, hcard, hsub_ball, hφ_ex⟩ := hpou (z₀ := z₀) hr h8r
  obtain ⟨φ, hφ_prop, hφ_sum⟩ := hφ_ex ψ M_ψ hψ_cd hψ_ts hMψ_pos.le hψ_bd
  let ctr : ℤ × ℤ → ℂ := fun p => z₀ + ((r / 8 * p.1 : ℝ) : ℂ) + ((r / 8 * p.2 : ℝ) : ℂ) * Complex.I
  have hsum_eq : ∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z - ψ z) =
      ∑ p ∈ pts, ∫ z in Metric.ball (ctr p) (r / 4), B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z) := by
    have hpt : ∀ z, dx (dx ψ) z + dy (dy ψ) z - ψ z =
        ∑ p ∈ pts, (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z) := fun z => by
      have hxx : dx (dx ψ) z = ∑ p ∈ pts, dx (dx (φ p)) z := by
        have hx1 : dx ψ = fun q => ∑ p ∈ pts, dx (φ p) q := funext fun q => by
          have := HasDerivAt.fun_sum (u := pts) (A := fun p s => φ p (q + (s : ℂ))) (A' := fun p => dx (φ p) q)
            (x := (0 : ℝ)) fun p hp => (hasDerivAt_x_comp ((hφ_prop p hp).1.differentiable smTop_ne_zero q)).congr_deriv
              (dx_eq_fderiv ((hφ_prop p hp).1.differentiable smTop_ne_zero q)).symm
          dsimp only [dx]
          rw [show (fun s : ℝ => ψ (q + (s : ℂ))) = fun s : ℝ => ∑ p ∈ pts, φ p (q + (s : ℂ)) from
            funext fun s : ℝ => (hφ_sum _).symm]
          exact this.deriv
        rw [hx1]
        dsimp only [dx]
        exact (HasDerivAt.fun_sum (u := pts) (A := fun p s => dx (φ p) (z + (s : ℂ))) (A' := fun p => dx (dx (φ p)) z)
          (x := (0 : ℝ)) fun p hp => (hasDerivAt_x_comp ((contDiff_dx (hφ_prop p hp).1).differentiable smTop_ne_zero z)).congr_deriv
            (dx_eq_fderiv ((contDiff_dx (hφ_prop p hp).1).differentiable smTop_ne_zero z)).symm).deriv
      have hyy : dy (dy ψ) z = ∑ p ∈ pts, dy (dy (φ p)) z := by
        have hy1 : dy ψ = fun q => ∑ p ∈ pts, dy (φ p) q := funext fun q => by
          have := HasDerivAt.fun_sum (u := pts) (A := fun p s => φ p (q + Complex.I * (s : ℂ))) (A' := fun p => dy (φ p) q)
            (x := (0 : ℝ)) fun p hp => (hasDerivAt_y_comp ((hφ_prop p hp).1.differentiable smTop_ne_zero q)).congr_deriv
              (dy_eq_fderiv ((hφ_prop p hp).1.differentiable smTop_ne_zero q)).symm
          dsimp only [dy]
          rw [show (fun s : ℝ => ψ (q + Complex.I * (s : ℂ))) = fun s : ℝ => ∑ p ∈ pts, φ p (q + Complex.I * (s : ℂ)) from
            funext fun s : ℝ => (hφ_sum _).symm]
          exact this.deriv
        rw [hy1]
        dsimp only [dy]
        exact (HasDerivAt.fun_sum (u := pts) (A := fun p s => dy (φ p) (z + Complex.I * (s : ℂ))) (A' := fun p => dy (dy (φ p)) z)
          (x := (0 : ℝ)) fun p hp => (hasDerivAt_y_comp ((contDiff_dy (hφ_prop p hp).1).differentiable smTop_ne_zero z)).congr_deriv
            (dy_eq_fderiv ((contDiff_dy (hφ_prop p hp).1).differentiable smTop_ne_zero z)).symm).deriv
      rw [hxx, hyy, ← hφ_sum z, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    simp_rw [hpt, Finset.mul_sum]
    have hsum_int : ∀ s : Finset (ℤ × ℤ), (∀ p ∈ s, IntegrableOn (fun z => B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z)) Ω volume) →
        IntegrableOn (fun z => ∑ p ∈ s, B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z)) Ω volume ∧
        ∫ z in Ω, ∑ p ∈ s, B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z) =
          ∑ p ∈ s, ∫ z in Ω, B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z) := by
      intro s; classical
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨by simp [integrableOn_zero], by simp⟩
      | @insert a s ha ih =>
        intro hi
        have hih := ih fun p hp => hi p (Finset.mem_insert_of_mem hp)
        have hia := hi a (Finset.mem_insert_self a s)
        refine ⟨by simp_rw [Finset.sum_insert ha]; exact hia.add hih.1, ?_⟩
        simp_rw [Finset.sum_insert ha]
        rw [integral_add hia hih.1, hih.2]
    rw [(hsum_int pts fun p hp => intOn_of_contOn_compact hΩ.2.2.1
      (hB_cont.mul (((contDiff_dx (contDiff_dx (hφ_prop p hp).1)).add (contDiff_dy (contDiff_dy (hφ_prop p hp).1))).sub
        (hφ_prop p hp).1).continuous).continuousOn).2]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hsub_p : Metric.ball (ctr p) (r / 4) ⊆ Ω :=
      Metric.ball_subset_closedBall.trans ((Metric.closedBall_subset_closedBall (by linarith only [hr])).trans
        ((hsub_ball p hp).trans hball))
    have hae_z : ∀ᵐ z ∂volume, z ∈ Ω \ Metric.ball (ctr p) (r / 4) →
        B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z) = 0 := by
      have hfr : volume (Metric.sphere (ctr p) (r / 4)) = 0 :=
        MeasureTheory.Measure.addHaar_sphere volume (ctr p) (r / 4)
      have hnot_s : ∀ᵐ z ∂volume, z ∉ Metric.sphere (ctr p) (r / 4) := by
        rw [ae_iff]; exact measure_mono_null (fun z hz => Classical.not_not.mp hz) hfr
      exact hnot_s.mono fun z hns hz => by
        have hgt : r / 4 < ‖z - ctr p‖ := by
          have hge : r / 4 ≤ ‖z - ctr p‖ := not_lt.mp (by simpa [Metric.mem_ball, dist_eq_norm] using hz.2)
          exact lt_of_le_of_ne hge fun heq => hns (by simpa [Metric.mem_sphere, dist_eq_norm] using heq.symm)
        have hnot : z ∉ tsupport (φ p) := fun h => by
          have := (hφ_prop p hp).2.1 h
          rw [Metric.mem_closedBall, dist_eq_norm] at this; linarith only [this, hgt]
        have hev := notMem_tsupport_iff_eventuallyEq.mp hnot
        have hdx0 : dx (φ p) =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem ((isClosed_tsupport (φ p)).isOpen_compl.mem_nhds hnot)
          fun q hq => dx_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp hq)
        have hdy0 : dy (φ p) =ᶠ[𝓝 z] fun _ => 0 := Filter.eventually_of_mem ((isClosed_tsupport (φ p)).isOpen_compl.mem_nhds hnot)
          fun q hq => dy_zero_of_ev_zero (notMem_tsupport_iff_eventuallyEq.mp hq)
        simp [dx_zero_of_ev_zero hdx0, dy_zero_of_ev_zero hdy0, hev.eq_of_nhds]
    rw [← integral_indicator hΩ.1.measurableSet, ← integral_indicator Metric.isOpen_ball.measurableSet]
    refine MeasureTheory.integral_congr_ae (hae_z.mono fun z hz => ?_)
    by_cases h1 : z ∈ Metric.ball (ctr p) (r / 4)
    · rw [Set.indicator_of_mem (hsub_p h1), Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem h1]; by_cases h2 : z ∈ Ω
      · rw [Set.indicator_of_mem h2, hz ⟨h2, h1⟩]
      · rw [Set.indicator_of_notMem h2]
  have hpiece : ∀ p ∈ pts,
      |∫ z in Metric.ball (ctr p) (r / 4), B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z)| ≤
        C₄ * C_pu * M_ψ * ζ := fun p hp => by
    have hp_sub : Metric.closedBall (ctr p) r ⊆ Ω :=
      Set.Subset.trans (hsub_ball p hp) hball
    have hB_p : ∀ z ∈ Metric.closedBall (ctr p) r, B_min ≤ B U z ∧ B U z ≤ B_max ∧ B U z ≤ 2 / r ^ 2 :=
      fun z hz => hB_rng z (hsub_ball p hp hz)
    have hB_p0 : ∀ z ∈ Metric.closedBall (ctr p) r, 0 ≤ B U z ∧ B U z ≤ 2 / r ^ 2 :=
      fun z hz => ⟨hBmin_nn.trans (hB_p z hz).1, (hB_p z hz).2.2⟩
    have hE_p := hmq3 hK hh hr hr1 hQ hKQ hm hp_sub hgrad hB_p0
    have hmp3_p := hmp3 (lt_of_lt_of_le one_pos hK) hh hr hr1 hQ hKQ hE_ge1 hm hp_sub
      hBmin_nn (by linarith only [hM_nn]) hB_p hE_p hζ_le (hφ_prop p hp).1 (hφ_prop p hp).2.1
      (by positivity) (hφ_prop p hp).2.2
    refine hmp3_p.trans_eq ?_
    change C₄ * r ^ 2 * (Real.exp M * E_bd / Q) * (C_pu * M_ψ / r ^ 2) = C₄ * C_pu * M_ψ * ζ
    dsimp [ζ]; field_simp [hr.ne']
  have htot : (c₀ / 4) * A ^ 2 * L ≤ C_cnt * A ^ 2 * L * (C₄ * C_pu * M_ψ * ζ) := by
    calc (c₀ / 4) * A ^ 2 * L
        ≤ |∫ z in Ω, B U z * (dx (dx ψ) z + dy (dy ψ) z - ψ z)| := hI_lhs
      _ = |∑ p ∈ pts, ∫ z in Metric.ball (ctr p) (r / 4), B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z)| := by rw [hsum_eq]
      _ ≤ ∑ p ∈ pts, |∫ z in Metric.ball (ctr p) (r / 4), B U z * (dx (dx (φ p)) z + dy (dy (φ p)) z - φ p z)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ pts, C₄ * C_pu * M_ψ * ζ := Finset.sum_le_sum hpiece
      _ = (pts.card : ℝ) * (C₄ * C_pu * M_ψ * ζ) := by simp
      _ ≤ (C_cnt * (t / r) ^ 2) * (C₄ * C_pu * M_ψ * ζ) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = C_cnt * A ^ 2 * L * (C₄ * C_pu * M_ψ * ζ) := by
          have : (t / r) ^ 2 = A ^ 2 * L := by dsimp [t]; field_simp [hr.ne']; rw [Real.sq_sqrt hL_pos.le]
          rw [this]; ring
  have hA_pos : 0 < A := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_left _ _)) hA
  have hζ_lb : c₀ / (4 * C_cnt * C₄ * C_pu * M_ψ) ≤ ζ := by
    have hfac : 0 < A ^ 2 * L := by positivity
    have h1 : c₀ / 4 ≤ C_cnt * C₄ * C_pu * M_ψ * ζ := by nlinarith only [htot, hfac]
    rw [div_le_iff₀ (by positivity)]
    linarith only [h1]
  have hexp_lb : Q / (L ^ 2 * (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀))) ≤ Real.exp M := by
    have h1 : c₀ / (4 * C_cnt * C₄ * C_pu * M_ψ) * Q ≤ Real.exp M * (C₃ * L ^ 2) := by
      have := (le_div_iff₀ hQ_pos).mp hζ_lb; exact this
    rw [div_le_iff₀ (by positivity)]
    have h2 : Q ≤ Real.exp M * (C₃ * L ^ 2) * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀) := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 4 * C_cnt * C₄ * C_pu * M_ψ / c₀)
      have hl : c₀ / (4 * C_cnt * C₄ * C_pu * M_ψ) * Q * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀) = Q := by
        field_simp [hc₀_pos.ne', hCcnt_pos.ne', hC₄_pos.ne', hCpu_pos.ne', hMψ_pos.ne']
      linarith only [this, hl]
    linarith only [h2]
  have hlog_lb : L - 2 * Real.log L - Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)) ≤ M := by
    have h1 : Real.log (Q / (L ^ 2 * (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)))) ≤ M := by
      calc _ ≤ Real.log (Real.exp M) := Real.log_le_log (by positivity) hexp_lb
        _ = M := Real.log_exp M
    have h2 : Real.log (Q / (L ^ 2 * (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)))) =
        L - 2 * Real.log L - Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)) := by
      rw [Real.log_div hQ_pos.ne' (by positivity), Real.log_mul (pow_ne_zero 2 hL_pos.ne') (by positivity),
          Real.log_pow]; push_cast; ring
    linarith only [h1, h2]
  have hC_ge : Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)) ≤ C_lo := by
    have h1 : Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)) ≤
        max 0 (max (Real.log (C₃ / c₁)) (Real.log (C₃ * (4 * C_cnt * C₄ * C_pu * M_ψ / c₀)))) :=
      (le_max_right _ _).trans (le_max_right _ _)
    dsimp [C_lo]; linarith only [h1]
  change L - 2 * Real.log L - C_lo ≤ M
  linarith only [hlog_lb, hC_ge]

end GeoMovingDisc
