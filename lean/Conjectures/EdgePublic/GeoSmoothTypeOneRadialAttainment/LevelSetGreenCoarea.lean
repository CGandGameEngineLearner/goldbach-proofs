import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.LevelSetCurves

/-!
  Green's theorem on regular sublevel sets (`green_sublevel`) and the Tonelli coarea formula
  (`coarea_levelSet`) using the flow-box charts and periodic curves from `LevelSetCurves.lean`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal

/-! ### Continuous directional derivatives for `C^1` maps on `ℝ × ℝ` -/

private lemma continuous_gradGx_of_c1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradGx g) :=
  (ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma continuous_gradGy_of_c1 {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) : Continuous (gradGy g) :=
  (ContinuousLinearMap.apply ℝ ℝ (0, 1)).continuous.comp (hg.continuous_fderiv one_ne_zero)

private lemma curl_zero_outside_box {a b d e : ℝ} {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ p, p ∉ Ioo a b ×ˢ Ioo d e → G p = 0) :
    ∀ p, p ∉ Ioo a b ×ˢ Ioo d e →
      gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p = 0 := by
  let G1 : ℝ × ℝ → ℝ := fun q => (G q).1
  let G2 : ℝ × ℝ → ℝ := fun q => (G q).2
  have hG1 : ContDiff ℝ 1 G1 := contDiff_fst.comp hG
  have hG2 : ContDiff ℝ 1 G2 := contDiff_snd.comp hG
  have h0 : ∀ q ∉ Icc a b ×ˢ Icc d e, gradGx G2 q - gradGy G1 q = 0 := fun q hq => by
    have hfd : fderiv ℝ G q = 0 :=
      ((hasFDerivAt_const (0 : ℝ × ℝ) q).congr_of_eventuallyEq
        (by filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hq] with r hr
            exact hG_supp r fun hb => hr ⟨Ioo_subset_Icc_self hb.1, Ioo_subset_Icc_self hb.2⟩)).fderiv
    have hx : gradGx G2 q = 0 := by
      unfold gradGx
      have hcomp := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp q
        ((hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
      change (fderiv ℝ (ContinuousLinearMap.snd ℝ ℝ ℝ ∘ G) q) (1, 0) = 0
      rw [hcomp.fderiv, hfd]; simp
    have hy : gradGy G1 q = 0 := by
      unfold gradGy
      have hcomp := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp q
        ((hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt)
      change (fderiv ℝ (ContinuousLinearMap.fst ℝ ℝ ℝ ∘ G) q) (0, 1) = 0
      rw [hcomp.fderiv, hfd]; simp
    rw [hx, hy, sub_self]
  intro p hp
  by_cases hpc : p ∈ Icc a b ×ˢ Icc d e
  · have hcont : Continuous (fun q => gradGx G2 q - gradGy G1 q) :=
      (continuous_gradGx_of_c1 hG2).sub (continuous_gradGy_of_c1 hG1)
    have hcl : p ∈ closure (Icc a b ×ˢ Icc d e)ᶜ := by
      rw [Metric.mem_closure_iff]; intro δ hδ
      have hbdr : p.1 = a ∨ p.1 = b ∨ p.2 = d ∨ p.2 = e := by
        by_contra hno; push Not at hno
        exact hp ⟨⟨lt_of_le_of_ne hpc.1.1 hno.1.symm, lt_of_le_of_ne hpc.1.2 hno.2.1⟩,
                  ⟨lt_of_le_of_ne hpc.2.1 hno.2.2.1.symm, lt_of_le_of_ne hpc.2.2 hno.2.2.2⟩⟩
      rcases hbdr with h | h | h | h
      · exact ⟨(a - δ / 2, p.2), fun hm => by linarith only [hm.1.1, hδ],
          by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rw [Real.dist_eq, h, abs_lt]; constructor <;> linarith only [hδ], by simp [hδ]⟩⟩
      · exact ⟨(b + δ / 2, p.2), fun hm => by linarith only [hm.1.2, hδ],
          by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by rw [Real.dist_eq, h, abs_lt]; constructor <;> linarith only [hδ], by simp [hδ]⟩⟩
      · exact ⟨(p.1, d - δ / 2), fun hm => by linarith only [hm.2.1, hδ],
          by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hδ], by rw [Real.dist_eq, h, abs_lt]; constructor <;> linarith only [hδ]⟩⟩
      · exact ⟨(p.1, e + δ / 2), fun hm => by linarith only [hm.2.2, hδ],
          by rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simp [hδ], by rw [Real.dist_eq, h, abs_lt]; constructor <;> linarith only [hδ]⟩⟩
    exact (isClosed_eq hcont continuous_const).closure_subset_iff.mpr
      (fun q (hq : q ∈ (Icc a b ×ˢ Icc d e)ᶜ) => h0 q hq) hcl
  · exact h0 p hpc

/-! ### 1D Leibniz rule for `x ↦ ∫ y in d..(h x), G x y` -/

private lemma continuousOn_intervalIntegral_var {a b d e : ℝ} {F : ℝ × ℝ → ℝ}
    (hF : Continuous F) {p q : ℝ → ℝ} (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (hp_in : ∀ x ∈ Icc a b, p x ∈ Icc d e) (hq_in : ∀ x ∈ Icc a b, q x ∈ Icc d e) :
    ContinuousOn (fun x => ∫ y in p x..q x, F (x, y)) (Icc a b) := by
  have hK : IsCompact (Icc a b ×ˢ Icc d e) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hF.continuousOn
  let B' := max B 0
  have hB_bd : ∀ u ∈ Icc a b, ∀ y ∈ Icc d e, |F (u, y)| ≤ B' := fun u hu y hy =>
    le_trans (by simpa [Real.norm_eq_abs] using hB (u, y) ⟨hu, hy⟩) (le_max_left _ _)
  have huc : UniformContinuousOn F (Icc a b ×ˢ Icc d e) := hK.uniformContinuousOn_of_continuous hF.continuousOn
  intro x₀ hx₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  let L : ℝ := |e - d| + 1
  have hL_pos : 0 < L := by positivity
  obtain ⟨δF, hδF, hδF_prop⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (3 * L)) (by positivity)
  have hεB : 0 < ε / (3 * (B' + 1)) := by positivity
  obtain ⟨δp, hδp, hδp_prop⟩ := Metric.continuousWithinAt_iff.mp (hp x₀ hx₀) (ε / (3 * (B' + 1))) hεB
  obtain ⟨δq, hδq, hδq_prop⟩ := Metric.continuousWithinAt_iff.mp (hq x₀ hx₀) (ε / (3 * (B' + 1))) hεB
  refine ⟨min δF (min δp δq), lt_min hδF (lt_min hδp hδq), fun x hx hdist => ?_⟩
  have hdx : dist x x₀ < δF := lt_of_lt_of_le hdist (min_le_left _ _)
  have hdp : |p x - p x₀| < ε / (3 * (B' + 1)) := by
    simpa [Real.dist_eq] using hδp_prop hx (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hdq : |q x - q x₀| < ε / (3 * (B' + 1)) := by
    simpa [Real.dist_eq] using hδq_prop hx (lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hsplit : (∫ y in p x..q x, F (x, y)) - (∫ y in p x₀..q x₀, F (x₀, y)) =
      (∫ y in p x..p x₀, F (x, y)) + (∫ y in p x₀..q x₀, (F (x, y) - F (x₀, y))) +
      (∫ y in q x₀..q x, F (x, y)) := by
    have hi : ∀ u v : ℝ, IntervalIntegrable (fun y => F (x, y)) volume u v := fun _ _ =>
      (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi0 : IntervalIntegrable (fun y => F (x₀, y)) volume (p x₀) (q x₀) :=
      (hF.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi _ _) hi0]
    have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (p x) (p x₀)) (hi (p x₀) (q x₀))
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (p x) (q x₀)) (hi (q x₀) (q x))
    linarith
  have hbd_end : ∀ u v : ℝ, u ∈ Icc d e → v ∈ Icc d e → |∫ y in u..v, F (x, y)| ≤ B' * |v - u| := by
    intro u v hu hv
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := B') (a := u) (b := v)
      fun y hy => by
        rw [Real.norm_eq_abs]; refine hB_bd x hx y ?_
        cases le_total u v with
        | inl hle => rw [uIoc_of_le hle] at hy; exact ⟨le_trans hu.1 hy.1.le, hy.2.trans hv.2⟩
        | inr hle => rw [uIoc_of_ge hle] at hy; exact ⟨le_trans hv.1 hy.1.le, hy.2.trans hu.2⟩
    rwa [Real.norm_eq_abs] at this
  have hbd_mid : |∫ y in p x₀..q x₀, (F (x, y) - F (x₀, y))| ≤ ε / 3 := by
    have hmem : ∀ y ∈ uIcc (p x₀) (q x₀), y ∈ Icc d e := fun y hy => by
      cases le_total (p x₀) (q x₀) with
      | inl hle => rw [uIcc_of_le hle] at hy; exact ⟨le_trans (hp_in x₀ hx₀).1 hy.1, hy.2.trans (hq_in x₀ hx₀).2⟩
      | inr hle => rw [uIcc_of_ge hle] at hy; exact ⟨le_trans (hq_in x₀ hx₀).1 hy.1, hy.2.trans (hp_in x₀ hx₀).2⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (3 * L)) (a := p x₀) (b := q x₀)
      fun y hy => by
        have hym : y ∈ Icc d e := hmem y (by
          cases le_total (p x₀) (q x₀) with
          | inl hle => rw [uIoc_of_le hle] at hy; exact (uIcc_of_le hle).symm ▸ ⟨hy.1.le, hy.2⟩
          | inr hle => rw [uIoc_of_ge hle] at hy; exact (uIcc_of_ge hle).symm ▸ ⟨hy.1.le, hy.2⟩)
        have hd : dist (x, y) (x₀, y) < δF := by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hdx, by simp [hδF]⟩
        rw [Real.norm_eq_abs]
        have hdist_F : dist (F (x, y)) (F (x₀, y)) < ε / (3 * L) := hδF_prop (x, y) ⟨hx, hym⟩ (x₀, y) ⟨hx₀, hym⟩ hd
        rw [Real.dist_eq] at hdist_F; exact hdist_F.le
    rw [Real.norm_eq_abs] at this
    have hlen : |q x₀ - p x₀| ≤ L := by
      have h1 := hp_in x₀ hx₀; have h2 := hq_in x₀ hx₀
      dsimp [L]; rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, abs_nonneg (e - d), le_abs_self (e - d)]
    calc |∫ y in p x₀..q x₀, (F (x, y) - F (x₀, y))|
        ≤ ε / (3 * L) * |q x₀ - p x₀| := this
      _ ≤ ε / (3 * L) * L := mul_le_mul_of_nonneg_left hlen (by positivity)
      _ = ε / 3 := by field_simp [hL_pos.ne']
  have h1 := hbd_end (p x) (p x₀) (hp_in x hx) (hp_in x₀ hx₀)
  have h3 := hbd_end (q x₀) (q x) (hq_in x₀ hx₀) (hq_in x hx)
  rw [abs_sub_comm (p x₀) (p x)] at h1
  have h1' : B' * |p x - p x₀| < ε / 3 := calc
    B' * |p x - p x₀| ≤ (B' + 1) * |p x - p x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (B' + 1) * (ε / (3 * (B' + 1))) := mul_lt_mul_of_pos_left hdp (by positivity)
    _ = ε / 3 := by field_simp [show B' + 1 ≠ 0 by positivity]
  have h3' : B' * |q x - q x₀| < ε / 3 := calc
    B' * |q x - q x₀| ≤ (B' + 1) * |q x - q x₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (B' + 1) * (ε / (3 * (B' + 1))) := mul_lt_mul_of_pos_left hdq (by positivity)
    _ = ε / 3 := by field_simp [show B' + 1 ≠ 0 by positivity]
  rw [Real.dist_eq, hsplit]
  have := abs_add_le ((∫ y in p x..p x₀, F (x, y)) + ∫ y in p x₀..q x₀, (F (x, y) - F (x₀, y))) (∫ y in q x₀..q x, F (x, y))
  have := abs_add_le (∫ y in p x..p x₀, F (x, y)) (∫ y in p x₀..q x₀, (F (x, y) - F (x₀, y)))
  linarith

private lemma hasDerivAt_integral_upper_global {d : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 1 G)
    {h : ℝ → ℝ} {x₀ : ℝ} (hh : HasDerivAt h (deriv h x₀) x₀) :
    HasDerivAt (fun x => ∫ y in d..h x, G (x, y))
      ((∫ y in d..h x₀, gradGx G (x₀, y)) + G (x₀, h x₀) * deriv h x₀) x₀ := by
  -- Split `∫_d^{h x} G(x, y) = ∫_d^{h x₀} G(x, y) + ∫_{h x₀}^{h x} G(x, y)`!
  let I1 : ℝ → ℝ := fun x => ∫ y in d..h x₀, G (x, y)
  let I2 : ℝ → ℝ := fun x => ∫ y in h x₀..h x, G (x, y)
  have heq : (fun x => ∫ y in d..h x, G (x, y)) = fun x => I1 x + I2 x := by
    funext x; dsimp [I1, I2]
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)).symm
  rw [heq]
  have hI1 : HasDerivAt I1 (∫ y in d..h x₀, gradGx G (x₀, y)) x₀ := by
    let K : Set ℝ := uIcc d (h x₀)
    let Kx : Set (ℝ × ℝ) := Icc (x₀ - 1) (x₀ + 1) ×ˢ K
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn
      ((continuous_gradGx_of_c1 hG).continuousOn : ContinuousOn (gradGx G) Kx)
    have hd_all : ∀ x ∈ Icc (x₀ - 1) (x₀ + 1), ∀ y ∈ K,
        HasDerivAt (fun u => G (u, y)) (gradGx G (x, y)) x := fun x _ y _ => by
      have hc := ((hG.differentiable one_ne_zero).differentiableAt.hasFDerivAt (x := (x, y))).comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
      exact hc.congr_deriv (by simp [gradGx])
    have h1 := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun x y => G (x, y)) (F' := fun x y => gradGx G (x, y))
      (s := Icc (x₀ - 1) (x₀ + 1)) (bound := fun _ => max B 0)
      (Icc_mem_nhds (by linarith) (by linarith))
      (Eventually.of_forall fun x => (hG.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      ((hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      (((continuous_gradGx_of_c1 hG).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun y hy x hx => by
          have : y ∈ K := by
            cases le_total d (h x₀) with
            | inl hle => rw [uIoc_of_le hle] at hy; dsimp only [K]; rw [uIcc_of_le hle]; exact ⟨hy.1.le, hy.2⟩
            | inr hle => rw [uIoc_of_ge hle] at hy; dsimp only [K]; rw [uIcc_of_ge hle]; exact ⟨hy.1.le, hy.2⟩
          rw [Real.norm_eq_abs]; have := (hB (x, y) ⟨hx, this⟩).trans (le_max_left B 0); rwa [Real.norm_eq_abs] at this)
      (intervalIntegrable_const (μ := volume))
      (Eventually.of_forall fun y hy x hx => by
          have : y ∈ K := by
            cases le_total d (h x₀) with
            | inl hle => rw [uIoc_of_le hle] at hy; dsimp only [K]; rw [uIcc_of_le hle]; exact ⟨hy.1.le, hy.2⟩
            | inr hle => rw [uIoc_of_ge hle] at hy; dsimp only [K]; rw [uIcc_of_ge hle]; exact ⟨hy.1.le, hy.2⟩
          exact hd_all x hx y this)
    exact h1.2
  have hI2 : HasDerivAt I2 (G (x₀, h x₀) * deriv h x₀) x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hcont : ContinuousAt G (x₀, h x₀) := hG.continuous.continuousAt
    refine Asymptotics.isLittleO_iff.mpr fun ε hε => ?_
    let M : ℝ := |deriv h x₀| + 1
    have hM_pos : 0 < M := by positivity
    obtain ⟨δG, hδG, hδG_prop⟩ := Metric.continuousAt_iff.mp hcont (ε / (2 * M)) (by positivity)
    have hh_lip : ∀ᶠ t : ℝ in nhds 0, |h (x₀ + t) - h x₀| ≤ M * |t| ∧ |h (x₀ + t) - h x₀| < δG := by
      have h1 : ∀ᶠ t : ℝ in nhds 0, |h (x₀ + t) - h x₀| ≤ M * |t| := by
        filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.mp hh).def one_pos] with t ht
        simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at ht
        have := abs_sub_abs_le_abs_sub (h (x₀ + t) - h x₀) (t * deriv h x₀)
        rw [abs_mul] at this
        dsimp only [M]; linarith
      have h2 : ∀ᶠ t : ℝ in nhds 0, |h (x₀ + t) - h x₀| < δG := by
        have hca : ContinuousAt h (x₀ + 0) := by rw [add_zero]; exact hh.continuousAt
        have hct : ContinuousAt (fun t : ℝ => h (x₀ + t)) 0 :=
          hca.comp (continuousAt_const.add continuousAt_id)
        have hmem := hct.eventually (Metric.ball_mem_nhds (h (x₀ + 0)) hδG)
        filter_upwards [hmem] with t ht
        rw [add_zero, Real.dist_eq] at ht; exact ht
      exact h1.and h2
    have hpart2 : ∀ᶠ s : ℝ in nhds 0, |G (x₀, h x₀) * (h (x₀ + s) - h x₀) - s * (G (x₀, h x₀) * deriv h x₀)| ≤ (ε / 2) * |s| := by
      have hden : 0 < |G (x₀, h x₀)| + 1 := by positivity
      filter_upwards [(hasDerivAt_iff_isLittleO_nhds_zero.mp hh).def (by positivity : 0 < ε / (2 * (|G (x₀, h x₀)| + 1)))] with s hs
      simp only [Real.norm_eq_abs, smul_eq_mul] at hs
      rw [show G (x₀, h x₀) * (h (x₀ + s) - h x₀) - s * (G (x₀, h x₀) * deriv h x₀) =
        G (x₀, h x₀) * (h (x₀ + s) - h x₀ - s * deriv h x₀) by ring, abs_mul]
      calc |G (x₀, h x₀)| * |h (x₀ + s) - h x₀ - s * deriv h x₀|
          ≤ (|G (x₀, h x₀)| + 1) * (ε / (2 * (|G (x₀, h x₀)| + 1)) * |s|) :=
            mul_le_mul (by linarith) hs (abs_nonneg _) hden.le
        _ = (ε / 2) * |s| := by field_simp [hden.ne']
    filter_upwards [hh_lip, Metric.ball_mem_nhds (0 : ℝ) hδG, hpart2] with s ⟨hs_lip, hs_hδ⟩ hs_δ hp2
    have hs_abs : |s| < δG := by simpa [Real.dist_eq] using hs_δ
    have hdiff_s : ∀ y ∈ uIcc (h x₀) (h (x₀ + s)), |G (x₀ + s, y) - G (x₀, h x₀)| ≤ ε / (2 * M) := by
      intro y hy
      have hy_bd : |y - h x₀| ≤ |h (x₀ + s) - h x₀| := by
        cases le_total (h x₀) (h (x₀ + s)) with
        | inl hle => rw [uIcc_of_le hle] at hy; exact abs_le.mpr ⟨by linarith [hy.1, abs_nonneg (h (x₀ + s) - h x₀)], by linarith [hy.2, le_abs_self (h (x₀ + s) - h x₀)]⟩
        | inr hle => rw [uIcc_of_ge hle] at hy; exact abs_le.mpr ⟨by linarith [hy.1, neg_le_abs (h (x₀ + s) - h x₀)], by linarith [hy.2, abs_nonneg (h (x₀ + s) - h x₀)]⟩
      have hd : dist (x₀ + s, y) (x₀, h x₀) < δG := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using hs_abs, by rw [Real.dist_eq]; linarith⟩
      have hdg : dist (G (x₀ + s, y)) (G (x₀, h x₀)) < ε / (2 * M) := hδG_prop hd
      rw [Real.dist_eq] at hdg; exact hdg.le
    have hp1 : |I2 (x₀ + s) - G (x₀, h x₀) * (h (x₀ + s) - h x₀)| ≤ (ε / 2) * |s| := by
      have heq1 : I2 (x₀ + s) - G (x₀, h x₀) * (h (x₀ + s) - h x₀) =
          ∫ y in h x₀..h (x₀ + s), (G (x₀ + s, y) - G (x₀, h x₀)) := by
        dsimp only [I2]
        have hiG : IntervalIntegrable (fun y : ℝ => G (x₀ + s, y)) volume (h x₀) (h (x₀ + s)) :=
          (hG.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hiG intervalIntegrable_const,
          intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      rw [heq1]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * M))
        fun y hy => by
          rw [Real.norm_eq_abs]; refine hdiff_s y ?_
          cases le_total (h x₀) (h (x₀ + s)) with
          | inl hle => rw [uIoc_of_le hle] at hy; exact (uIcc_of_le hle).symm ▸ ⟨hy.1.le, hy.2⟩
          | inr hle => rw [uIoc_of_ge hle] at hy; exact (uIcc_of_ge hle).symm ▸ ⟨hy.1.le, hy.2⟩
      rw [Real.norm_eq_abs] at hbd
      calc |∫ y in h x₀..h (x₀ + s), (G (x₀ + s, y) - G (x₀, h x₀))|
          ≤ ε / (2 * M) * |h (x₀ + s) - h x₀| := hbd
        _ ≤ ε / (2 * M) * (M * |s|) := mul_le_mul_of_nonneg_left hs_lip (by positivity)
        _ = (ε / 2) * |s| := by field_simp [hM_pos.ne']
    have htri := abs_add_le (I2 (x₀ + s) - G (x₀, h x₀) * (h (x₀ + s) - h x₀))
      (G (x₀, h x₀) * (h (x₀ + s) - h x₀) - s * (G (x₀, h x₀) * deriv h x₀))
    simp only [Real.norm_eq_abs, smul_eq_mul, sub_zero, I2, intervalIntegral.integral_same] at hp1 hp2 htri ⊢
    calc |(∫ y in h x₀..h (x₀ + s), G (x₀ + s, y)) - s * (G (x₀, h x₀) * deriv h x₀)|
        = |((∫ y in h x₀..h (x₀ + s), G (x₀ + s, y)) - G (x₀, h x₀) * (h (x₀ + s) - h x₀)) +
            (G (x₀, h x₀) * (h (x₀ + s) - h x₀) - s * (G (x₀, h x₀) * deriv h x₀))| := by congr 1; ring
      _ ≤ (ε / 2) * |s| + (ε / 2) * |s| := htri.trans (add_le_add hp1 hp2)
      _ = ε * |s| := by ring
  exact hI1.add hI2

/-! ### Green's theorem on a single chart box -/

private lemma green_box_y_fubini {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    {a b d e : ℝ} {h : ℝ → ℝ} (hpos_sign : Bool)
    (hh_in : ∀ x ∈ Icc a b, h x ∈ Ioo d e)
    (hsub_iff : ∀ p ∈ Ioo a b ×ˢ Ioo d e,
      (p ∈ sublevel2 g R c ↔ if hpos_sign then p.2 < h p.1 else h p.1 < p.2) ∧
      (p ∈ levelSet2 g R c ↔ p.2 = h p.1))
    {F : ℝ × ℝ → ℝ} (hF_int : IntegrableOn F (Icc a b ×ˢ Icc d e)) :
    ∫ p in sublevel2 g R c ∩ (Ioo a b ×ˢ Ioo d e), F p =
    ∫ x in Ioo a b, ∫ y in (if hpos_sign then d else h x)..(if hpos_sign then h x else e), F (x, y) := by
  let S : Set (ℝ × ℝ) := sublevel2 g R c ∩ (Ioo a b ×ˢ Ioo d e)
  have hS_meas : MeasurableSet S :=
    ((isOpen_ball2 R).inter (isOpen_lt hg.continuous continuous_const)).measurableSet.inter
      (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hFi : Integrable (S.indicator F) (volume.prod volume) := by
    rw [show (volume.prod volume : Measure (ℝ × ℝ)) = volume from rfl, integrable_indicator_iff hS_meas]
    exact hF_int.mono_set fun p hp => ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
  rw [← integral_indicator hS_meas, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    integral_prod _ hFi, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Ioo a b
  · rw [Set.indicator_of_mem hx]
    have hhi := hh_in x (Ioo_subset_Icc_self hx)
    cases hpos_sign
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [intervalIntegral.integral_of_le hhi.2.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← integral_indicator isOpen_Ioo.measurableSet]
      congr 1; funext y
      by_cases hy : y ∈ Ioo (h x) e
      · have hy' : y ∈ Ioo d e := ⟨lt_trans hhi.1 hy.1, hy.2⟩
        have hs : (x, y) ∈ S := ⟨(hsub_iff (x, y) ⟨hx, hy'⟩).1.mpr (by simpa using hy.1), hx, hy'⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hy]
      · have hs : (x, y) ∉ S := fun ⟨hpS, _, hpy⟩ =>
          hy ⟨by simpa using (hsub_iff (x, y) ⟨hx, hpy⟩).1.mp hpS, hpy.2⟩
        rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hy]
    · simp only [↓reduceIte]
      rw [intervalIntegral.integral_of_le hhi.1.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← integral_indicator isOpen_Ioo.measurableSet]
      congr 1; funext y
      by_cases hy : y ∈ Ioo d (h x)
      · have hy' : y ∈ Ioo d e := ⟨hy.1, lt_trans hy.2 hhi.2⟩
        have hs : (x, y) ∈ S := ⟨(hsub_iff (x, y) ⟨hx, hy'⟩).1.mpr (by simpa using hy.2), hx, hy'⟩
        rw [Set.indicator_of_mem hs, Set.indicator_of_mem hy]
      · have hs : (x, y) ∉ S := fun ⟨hpS, _, hpy⟩ =>
          hy ⟨hpy.1, by simpa using (hsub_iff (x, y) ⟨hx, hpy⟩).1.mp hpS⟩
        rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hy]
  · rw [Set.indicator_of_notMem hx]
    have h0 : ∀ y : ℝ, S.indicator F (x, y) = 0 := fun y =>
      Set.indicator_of_notMem (s := S) (fun hc => hx hc.2.1) F
    simp [h0]

private lemma green_box_y_lhs {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    {a b d e : ℝ} (hab : a < b) (hde : d < e)
    {h : ℝ → ℝ} (hpos_sign : Bool)
    (hh_in : ∀ x ∈ Icc a b, h x ∈ Ioo d e)
    (hh_d : ∀ x ∈ Icc a b, HasDerivAt h (deriv h x) x)
    (hhd_cont : ContinuousOn (deriv h) (Icc a b))
    (hsub_iff : ∀ p ∈ Ioo a b ×ˢ Ioo d e,
      (p ∈ sublevel2 g R c ↔ if hpos_sign then p.2 < h p.1 else h p.1 < p.2) ∧
      (p ∈ levelSet2 g R c ↔ p.2 = h p.1))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ p, p ∉ Ioo a b ×ˢ Ioo d e → G p = 0) :
    ∫ p in sublevel2 g R c ∩ (Ioo a b ×ˢ Ioo d e),
      (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) =
    (if hpos_sign then (-1 : ℝ) else 1) *
      ∫ x in Ioo a b, ((G (x, h x)).1 + (G (x, h x)).2 * deriv h x) := by
  let B : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo d e
  let G1 : ℝ × ℝ → ℝ := fun q => (G q).1
  let G2 : ℝ × ℝ → ℝ := fun q => (G q).2
  have hG1_cd : ContDiff ℝ 1 G1 := contDiff_fst.comp hG
  have hG2_cd : ContDiff ℝ 1 G2 := contDiff_snd.comp hG
  have hh_cont : ContinuousOn h (Icc a b) := fun x hx => (hh_d x hx).continuousAt.continuousWithinAt
  have h1_box : IntegrableOn (gradGx G2) (Icc a b ×ˢ Icc d e) :=
    (continuous_gradGx_of_c1 hG2_cd).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h2_box : IntegrableOn (gradGy G1) (Icc a b ×ˢ Icc d e) :=
    (continuous_gradGy_of_c1 hG1_cd).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1_int : IntegrableOn (gradGx G2) (sublevel2 g R c ∩ B) :=
    h1_box.mono_set fun _ hp => ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
  have h2_int : IntegrableOn (gradGy G1) (sublevel2 g R c ∩ B) :=
    h2_box.mono_set fun _ hp => ⟨Ioo_subset_Icc_self hp.2.1, Ioo_subset_Icc_self hp.2.2⟩
  rw [integral_sub h1_int h2_int]
  let sgn : ℝ := if hpos_sign then -1 else 1
  have hI_Gy : ∫ p in sublevel2 g R c ∩ B, gradGy G1 p = sgn * ∫ x in Ioo a b, -G1 (x, h x) := by
    rw [green_box_y_fubini hg hpos_sign hh_in hsub_iff h2_box, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x _ => ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y => G1 (x, y)) (f' := fun y => gradGy G1 (x, y))
      (a := if hpos_sign then d else h x) (b := if hpos_sign then h x else e)
      (fun y _ => by
        have := ((hG1_cd.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
        exact this.congr_deriv (by simp [gradGy]))
      (((continuous_gradGy_of_c1 hG1_cd).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
    rw [hftc]
    have hGd : G1 (x, d) = 0 := congr_arg Prod.fst (hG_supp (x, d) fun hb => lt_irrefl d hb.2.1)
    have hGe : G1 (x, e) = 0 := congr_arg Prod.fst (hG_supp (x, e) fun hb => lt_irrefl e hb.2.2)
    cases hpos_sign <;> simp [sgn, hGd, hGe]
  have hI_Gx : ∫ p in sublevel2 g R c ∩ B, gradGx G2 p = sgn * ∫ x in Ioo a b, G2 (x, h x) * deriv h x := by
    rw [green_box_y_fubini hg hpos_sign hh_in hsub_iff h1_box]
    let Φ : ℝ → ℝ := fun x => ∫ y in (if hpos_sign then d else h x)..(if hpos_sign then h x else e), G2 (x, y)
    have hΦ_d : ∀ x ∈ Ioo a b, HasDerivAt Φ
        ((∫ y in (if hpos_sign then d else h x)..(if hpos_sign then h x else e), gradGx G2 (x, y)) -
          sgn * (G2 (x, h x) * deriv h x)) x := fun x hx => by
      cases hpos_sign
      · simp only [Bool.false_eq_true, ↓reduceIte, sgn, one_mul]
        have h1 := hasDerivAt_integral_upper_global (d := e) hG2_cd (hh_d x (Ioo_subset_Icc_self hx))
        have hneg : Φ = fun u => -(∫ y in e..h u, G2 (u, y)) :=
          funext fun u => by dsimp [Φ]; exact intervalIntegral.integral_symm e (h u)
        rw [hneg]
        exact h1.neg.congr_deriv (by rw [intervalIntegral.integral_symm e (h x)]; ring)
      · simp only [↓reduceIte, sgn, neg_one_mul, sub_neg_eq_add]
        exact hasDerivAt_integral_upper_global (d := d) hG2_cd (hh_d x (Ioo_subset_Icc_self hx))
    have hΦ_a : Φ a = 0 := by
      dsimp [Φ]; have : ∀ y, G2 (a, y) = 0 := fun y => congr_arg Prod.snd (hG_supp (a, y) fun hb => lt_irrefl a hb.1.1)
      simp [this]
    have hΦ_b : Φ b = 0 := by
      dsimp [Φ]; have : ∀ y, G2 (b, y) = 0 := fun y => congr_arg Prod.snd (hG_supp (b, y) fun hb => lt_irrefl b hb.1.2)
      simp [this]
    have hΦ_cont : ContinuousOn Φ (Icc a b) := by
      cases hpos_sign
      · exact continuousOn_intervalIntegral_var hG2_cd.continuous hh_cont continuousOn_const
          (fun x hx => Ioo_subset_Icc_self (hh_in x hx)) (fun _ _ => ⟨hde.le, le_rfl⟩)
      · exact continuousOn_intervalIntegral_var hG2_cd.continuous continuousOn_const hh_cont
          (fun _ _ => ⟨le_rfl, hde.le⟩) (fun x hx => Ioo_subset_Icc_self (hh_in x hx))
    have hGx_int_cont : ContinuousOn (fun x =>
        ∫ y in (if hpos_sign then d else h x)..(if hpos_sign then h x else e), gradGx G2 (x, y)) (Icc a b) := by
      cases hpos_sign
      · exact continuousOn_intervalIntegral_var (continuous_gradGx_of_c1 hG2_cd) hh_cont continuousOn_const
          (fun x hx => Ioo_subset_Icc_self (hh_in x hx)) (fun _ _ => ⟨hde.le, le_rfl⟩)
      · exact continuousOn_intervalIntegral_var (continuous_gradGx_of_c1 hG2_cd) continuousOn_const hh_cont
          (fun _ _ => ⟨le_rfl, hde.le⟩) (fun x hx => Ioo_subset_Icc_self (hh_in x hx))
    have hterm_cont : ContinuousOn (fun x => sgn * (G2 (x, h x) * deriv h x)) (Icc a b) :=
      continuousOn_const.mul ((hG2_cd.continuous.comp_continuousOn (continuousOn_id.prodMk hh_cont)).mul hhd_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le hΦ_cont hΦ_d
      ((hGx_int_cont.sub hterm_cont).intervalIntegrable_of_Icc hab.le)
    rw [hΦ_b, hΦ_a, sub_self,
      intervalIntegral.integral_sub (hGx_int_cont.intervalIntegrable_of_Icc hab.le)
        (hterm_cont.intervalIntegrable_of_Icc hab.le),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc,
      intervalIntegral.integral_of_le hab.le, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hftc
    linarith only [hftc]
  have hi_g1 : IntegrableOn (fun x => -G1 (x, h x)) (Ioo a b) :=
    (hG1_cd.continuous.comp_continuousOn (continuousOn_id.prodMk hh_cont)).neg.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hi_g2 : IntegrableOn (fun x => G2 (x, h x) * deriv h x) (Ioo a b) :=
    ((hG2_cd.continuous.comp_continuousOn (continuousOn_id.prodMk hh_cont)).mul hhd_cont).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [hI_Gx, hI_Gy, ← mul_sub, ← integral_sub hi_g2 hi_g1]
  congr 1; exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring

private lemma green_box_y_rhs {g : ℝ × ℝ → ℝ} {R c : ℝ}
    {m : ℕ} {L : Fin m → ℝ} {γ : Fin m → ℝ → ℝ × ℝ}
    (hL : ∀ k, 0 < L k)
    (hγ_per : ∀ k s, γ k (s + L k) = γ k s)
    (hγ_mem : ∀ k s, γ k s ∈ levelSet2 g R c)
    (hγ_der : ∀ k s, HasDerivAt (γ k) (tangG g (γ k s)) s)
    (hγ_inj : ∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂)
    (hγ_disj : ∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂)
    (hγ_cov : (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 g R c)
    {a b d e : ℝ} {h : ℝ → ℝ} (hpos_sign : Bool)
    (hh_in : ∀ x ∈ Icc a b, h x ∈ Ioo d e)
    (hh_cont : ContinuousOn h (Icc a b))
    (hhd_cont : ContinuousOn (deriv h) (Icc a b))
    (hh_eq : ∀ x ∈ Icc a b, (x, h x) ∈ levelSet2 g R c ∧ gradGy g (x, h x) ≠ 0 ∧
      deriv h x = -gradGx g (x, h x) / gradGy g (x, h x) ∧
      (if hpos_sign then 0 < gradGy g (x, h x) else gradGy g (x, h x) < 0))
    (hsub_iff : ∀ p ∈ Ioo a b ×ˢ Ioo d e,
      (p ∈ sublevel2 g R c ↔ if hpos_sign then p.2 < h p.1 else h p.1 < p.2) ∧
      (p ∈ levelSet2 g R c ↔ p.2 = h p.1))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ p, p ∉ Ioo a b ×ˢ Ioo d e → G p = 0) :
    ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) =
    (if hpos_sign then (-1 : ℝ) else 1) *
      ∫ x in Ioo a b, ((G (x, h x)).1 + (G (x, h x)).2 * deriv h x) := by
  let B : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo d e
  let sgn : ℝ := if hpos_sign then -1 else 1
  let F_x : ℝ → ℝ := fun x => (G (x, h x)).1 + (G (x, h x)).2 * deriv h x
  let Ek : Fin m → Set ℝ := fun k => Ico 0 (L k) ∩ (γ k) ⁻¹' B
  let φk : Fin m → ℝ → ℝ := fun k s => (γ k s).1
  have hpiece : ∀ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) =
      sgn * ∫ x in (φk k '' Ek k), F_x x := fun k => by
    have hγk_cont : Continuous (γ k) := continuous_iff_continuousAt.mpr fun s => (hγ_der k s).continuousAt
    have hpre_meas : MeasurableSet ((γ k) ⁻¹' B) := (isOpen_Ioo.prod isOpen_Ioo).preimage hγk_cont |>.measurableSet
    have hEk_meas : MeasurableSet (Ek k) := measurableSet_Ico.inter hpre_meas
    have hred : ∫ s in (0 : ℝ)..L k,
        ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) =
        ∫ s in Ek k, ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) := by
      rw [intervalIntegral.integral_of_le (hL k).le, ← setIntegral_congr_set Ico_ae_eq_Ioc]
      have : ∫ s in Ek k, ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) =
          ∫ s in Ico 0 (L k), ((γ k) ⁻¹' B).indicator
            (fun s => (G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) s := by
        rw [setIntegral_indicator hpre_meas]
      rw [this]
      refine setIntegral_congr_fun measurableSet_Ico fun s _ => ?_
      by_cases hs : γ k s ∈ B
      · exact (Set.indicator_of_mem (s := (γ k) ⁻¹' B) hs
          (fun s => (G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2)).symm
      · rw [Set.indicator_of_notMem (s := (γ k) ⁻¹' B) hs, hG_supp _ hs]; simp
    rw [hred]
    have hinj : Set.InjOn (φk k) (Ek k) := fun s₁ hs₁ s₂ hs₂ heq => by
      dsimp only [φk] at heq
      have hy1 : (γ k s₁).2 = h (γ k s₁).1 := (hsub_iff _ hs₁.2).2.mp (hγ_mem k s₁)
      have hy2 : (γ k s₂).2 = h (γ k s₂).1 := (hsub_iff _ hs₂.2).2.mp (hγ_mem k s₂)
      exact hγ_inj k s₁ s₂ hs₁.1 hs₂.1 (Prod.ext heq (by rw [hy1, hy2, heq]))
    have hder_k : ∀ s ∈ Ek k, HasDerivWithinAt (φk k) (tangG g (γ k s)).1 (Ek k) s := fun s _ =>
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s (hγ_der k s)).hasDerivWithinAt
    rw [integral_image_eq_integral_abs_deriv_smul hEk_meas hder_k hinj F_x, ← integral_const_mul]
    refine setIntegral_congr_fun hEk_meas fun s hs => ?_
    have hx_in : (γ k s).1 ∈ Ioo a b := hs.2.1
    have hy_eq : (γ k s).2 = h (γ k s).1 := (hsub_iff _ hs.2).2.mp (hγ_mem k s)
    have hp_eq : γ k s = ((γ k s).1, h (γ k s).1) := Prod.ext rfl hy_eq
    have ⟨_, hgy_ne, hhd_eq, hsign_k⟩ := hh_eq (γ k s).1 (Ioo_subset_Icc_self hx_in)
    have hng_pos : 0 < normGradG g (γ k s) := by
      unfold normGradG; rw [hp_eq]
      exact Real.sqrt_pos.mpr (by nlinarith only [sq_pos_of_ne_zero hgy_ne, sq_nonneg (gradGx g ((γ k s).1, h (γ k s).1))])
    have ht1_sgn : sgn * |(tangG g (γ k s)).1| = (tangG g (γ k s)).1 := by
      rw [hp_eq] at hng_pos ⊢; unfold tangG
      cases hpos_sign
      · simp only [Bool.false_eq_true, ↓reduceIte] at hsign_k
        have hpos : 0 < -gradGy g ((γ k s).1, h (γ k s).1) / normGradG g ((γ k s).1, h (γ k s).1) :=
          div_pos (neg_pos.mpr hsign_k) hng_pos
        dsimp only [sgn]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul, abs_of_pos hpos]
      · simp only [↓reduceIte] at hsign_k
        have hneg : -gradGy g ((γ k s).1, h (γ k s).1) / normGradG g ((γ k s).1, h (γ k s).1) < 0 :=
          div_neg_of_neg_of_pos (neg_lt_zero.mpr hsign_k) hng_pos
        dsimp only [sgn]; simp only [↓reduceIte, neg_one_mul, abs_of_neg hneg, neg_neg]
    have ht2_eq : (tangG g (γ k s)).2 = (tangG g (γ k s)).1 * deriv h (γ k s).1 := by
      rw [hhd_eq]; rw [hp_eq] at hng_pos ⊢; unfold tangG; field_simp [hgy_ne, hng_pos.ne']
    simp only [smul_eq_mul, F_x, φk]
    rw [← hp_eq]
    calc (G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2
        = (tangG g (γ k s)).1 * ((G (γ k s)).1 + (G (γ k s)).2 * deriv h (γ k s).1) := by rw [ht2_eq]; ring
      _ = (sgn * |(tangG g (γ k s)).1|) * ((G (γ k s)).1 + (G (γ k s)).2 * deriv h (γ k s).1) := by rw [ht1_sgn]
      _ = sgn * (|(tangG g (γ k s)).1| * ((G (γ k s)).1 + (G (γ k s)).2 * deriv h (γ k s).1)) := by ring
  simp_rw [hpiece, ← Finset.mul_sum]
  congr 1
  have hdisj : Pairwise fun k₁ k₂ : Fin m => Disjoint (φk k₁ '' Ek k₁) (φk k₂ '' Ek k₂) := by
    intro k₁ k₂ hne; refine Set.disjoint_left.mpr ?_
    rintro x ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, heq⟩
    dsimp only [φk] at heq
    have hy1 := (hsub_iff _ hs₁.2).2.mp (hγ_mem k₁ s₁)
    have hy2 := (hsub_iff _ hs₂.2).2.mp (hγ_mem k₂ s₂)
    exact hne (hγ_disj k₁ k₂ s₁ s₂ (Prod.ext heq.symm (by rw [hy1, hy2, heq])))
  have hunion : (⋃ k : Fin m, φk k '' Ek k) = Ioo a b := by
    ext x; constructor
    · rintro hx; obtain ⟨k, s, hs, rfl⟩ := Set.mem_iUnion.mp hx; exact hs.2.1
    · intro hx
      have hmem_L : (x, h x) ∈ levelSet2 g R c := (hh_eq x (Ioo_subset_Icc_self hx)).1
      rw [← hγ_cov] at hmem_L
      obtain ⟨k, s, hs, hse⟩ := Set.mem_iUnion.mp hmem_L
      exact Set.mem_iUnion.mpr ⟨k, s, ⟨hs, by rw [Set.mem_preimage, hse]; exact ⟨hx, hh_in x (Ioo_subset_Icc_self hx)⟩⟩, congr_arg Prod.fst hse⟩
  have hmeas_k : ∀ k : Fin m, MeasurableSet (φk k '' Ek k) := fun k => by
    have hγk_cont : Continuous (γ k) := continuous_iff_continuousAt.mpr fun s => (hγ_der k s).continuousAt
    have hcomp_eq : γ k '' Ico 0 (L k) = γ k '' Icc 0 (L k) := by
      ext p; constructor
      · rintro ⟨s, hs, rfl⟩; exact ⟨s, Ico_subset_Icc_self hs, rfl⟩
      · rintro ⟨s, hs, rfl⟩
        rcases eq_or_lt_of_le hs.2 with rfl | hlt
        · exact ⟨0, ⟨le_rfl, hL k⟩, by simpa using (hγ_per k 0).symm⟩
        · exact ⟨s, ⟨hs.1, hlt⟩, rfl⟩
    have hcl_k : IsClosed (γ k '' Ico 0 (L k)) := by
      rw [hcomp_eq]; exact (isCompact_Icc.image hγk_cont).isClosed
    have hEq : φk k '' Ek k = Ioo a b ∩ (Icc a b ∩ (fun x => (x, h x)) ⁻¹' (γ k '' Ico 0 (L k))) := by
      ext x; constructor
      · rintro ⟨s, ⟨hsI, hsB⟩, rfl⟩
        have hy := (hsub_iff _ hsB).2.mp (hγ_mem k s)
        exact ⟨hsB.1, Ioo_subset_Icc_self hsB.1, s, hsI, Prod.ext rfl hy⟩
      · rintro ⟨hx, _, s, hsI, hse⟩
        exact ⟨s, ⟨hsI, by rw [Set.mem_preimage, hse]; exact ⟨hx, hh_in x (Ioo_subset_Icc_self hx)⟩⟩,
          congr_arg Prod.fst hse⟩
    rw [hEq]
    exact isOpen_Ioo.measurableSet.inter
      (((continuousOn_id.prodMk hh_cont).preimage_isClosed_of_isClosed isClosed_Icc hcl_k).measurableSet)
  have hF_int : IntegrableOn F_x (Ioo a b) := by
    have hc1 : ContinuousOn (fun x => (G (x, h x)).1) (Icc a b) :=
      (contDiff_fst.comp hG).continuous.comp_continuousOn (continuousOn_id.prodMk hh_cont)
    have hc2 : ContinuousOn (fun x => (G (x, h x)).2 * deriv h x) (Icc a b) :=
      ((contDiff_snd.comp hG).continuous.comp_continuousOn (continuousOn_id.prodMk hh_cont)).mul hhd_cont
    exact (hc1.add hc2).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [← hunion, integral_iUnion_fintype hmeas_k hdisj
    (fun k => hF_int.mono_set (by rw [← hunion]; exact subset_iUnion (fun k => φk k '' Ek k) k))]

private lemma green_box_y {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    {m : ℕ} {L : Fin m → ℝ} {γ : Fin m → ℝ → ℝ × ℝ}
    (hL : ∀ k, 0 < L k)
    (hγ_per : ∀ k s, γ k (s + L k) = γ k s)
    (hγ_mem : ∀ k s, γ k s ∈ levelSet2 g R c)
    (hγ_der : ∀ k s, HasDerivAt (γ k) (tangG g (γ k s)) s)
    (hγ_inj : ∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂)
    (hγ_disj : ∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂)
    (hγ_cov : (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 g R c)
    {a b d e : ℝ} (hab : a < b) (hde : d < e)
    {h : ℝ → ℝ} (hpos_sign : Bool)
    (hh_in : ∀ x ∈ Icc a b, h x ∈ Ioo d e)
    (hh_d : ∀ x ∈ Icc a b, HasDerivAt h (deriv h x) x)
    (hh_eq : ∀ x ∈ Icc a b, (x, h x) ∈ levelSet2 g R c ∧ gradGy g (x, h x) ≠ 0 ∧
      deriv h x = -gradGx g (x, h x) / gradGy g (x, h x) ∧
      (if hpos_sign then 0 < gradGy g (x, h x) else gradGy g (x, h x) < 0))
    (hsub_iff : ∀ p ∈ Ioo a b ×ˢ Ioo d e,
      (p ∈ sublevel2 g R c ↔ if hpos_sign then p.2 < h p.1 else h p.1 < p.2) ∧
      (p ∈ levelSet2 g R c ↔ p.2 = h p.1))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ p, p ∉ Ioo a b ×ˢ Ioo d e → G p = 0) :
    ∫ p in sublevel2 g R c, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) =
    ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) := by
  let B : Set (ℝ × ℝ) := Ioo a b ×ˢ Ioo d e
  have hcurl_supp : ∀ p, p ∉ B → gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p = 0 :=
    curl_zero_outside_box hG hG_supp
  have hS_meas : MeasurableSet (sublevel2 g R c) :=
    ((isOpen_ball2 R).inter (isOpen_lt hg.continuous continuous_const)).measurableSet
  have hB_meas : MeasurableSet B := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
  have hLHS_eq : ∫ p in sublevel2 g R c, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) =
      ∫ p in sublevel2 g R c ∩ B, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) := by
    rw [← integral_indicator hS_meas, ← integral_indicator (hS_meas.inter hB_meas)]
    congr 1; funext p
    by_cases hp : p ∈ B
    · by_cases hs : p ∈ sublevel2 g R c
      · rw [Set.indicator_of_mem (s := sublevel2 g R c) hs, Set.indicator_of_mem (s := sublevel2 g R c ∩ B) ⟨hs, hp⟩]
      · rw [Set.indicator_of_notMem (s := sublevel2 g R c) hs, Set.indicator_of_notMem (s := sublevel2 g R c ∩ B) fun h => hs h.1]
    · rw [Set.indicator_of_notMem (s := sublevel2 g R c ∩ B) fun h => hp h.2]
      by_cases hs : p ∈ sublevel2 g R c
      · rw [Set.indicator_of_mem (s := sublevel2 g R c) hs, hcurl_supp p hp]
      · rw [Set.indicator_of_notMem (s := sublevel2 g R c) hs]
  have hh_cont : ContinuousOn h (Icc a b) := fun x hx => (hh_d x hx).continuousAt.continuousWithinAt
  have hhd_cont : ContinuousOn (deriv h) (Icc a b) := fun x hx => by
    have ⟨_, hne, heq, _⟩ := hh_eq x hx
    have hc : ContinuousAt (fun u => -gradGx g (u, h u) / gradGy g (u, h u)) x :=
      ((contDiff_gradGx hg).continuous.continuousAt.comp (continuousAt_id.prodMk (hh_d x hx).continuousAt)).neg.div
        ((contDiff_gradGy hg).continuous.continuousAt.comp (continuousAt_id.prodMk (hh_d x hx).continuousAt)) hne
    have hev : deriv h =ᶠ[nhdsWithin x (Icc a b)] fun u => -gradGx g (u, h u) / gradGy g (u, h u) := by
      filter_upwards [self_mem_nhdsWithin] with u hu; exact (hh_eq u hu).2.2.1
    exact hc.continuousWithinAt.congr_of_eventuallyEq hev heq
  rw [hLHS_eq,
    green_box_y_lhs hg hab hde hpos_sign hh_in hh_d hhd_cont hsub_iff hG hG_supp,
    green_box_y_rhs hL hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov hpos_sign hh_in hh_cont hhd_cont hh_eq hsub_iff hG hG_supp]

/-- Swap-coordinate version of `green_box_y` when `gradGx g ≠ 0`. -/
private lemma green_box_x {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    {m : ℕ} {L : Fin m → ℝ} {γ : Fin m → ℝ → ℝ × ℝ}
    (hL : ∀ k, 0 < L k)
    (hγ_per : ∀ k s, γ k (s + L k) = γ k s)
    (hγ_mem : ∀ k s, γ k s ∈ levelSet2 g R c)
    (hγ_der : ∀ k s, HasDerivAt (γ k) (tangG g (γ k s)) s)
    (hγ_inj : ∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂)
    (hγ_disj : ∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂)
    (hγ_cov : (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 g R c)
    {a b d e : ℝ} (hab : a < b) (hde : d < e)
    {h : ℝ → ℝ} (hpos_sign : Bool)
    (hh_in : ∀ y ∈ Icc d e, h y ∈ Ioo a b)
    (hh_d : ∀ y ∈ Icc d e, HasDerivAt h (deriv h y) y)
    (hh_eq : ∀ y ∈ Icc d e, (h y, y) ∈ levelSet2 g R c ∧ gradGx g (h y, y) ≠ 0 ∧
      deriv h y = -gradGy g (h y, y) / gradGx g (h y, y) ∧
      (if hpos_sign then 0 < gradGx g (h y, y) else gradGx g (h y, y) < 0))
    (hsub_iff : ∀ p ∈ Ioo a b ×ˢ Ioo d e,
      (p ∈ sublevel2 g R c ↔ if hpos_sign then p.1 < h p.2 else h p.2 < p.1) ∧
      (p ∈ levelSet2 g R c ↔ p.1 = h p.2))
    {G : ℝ × ℝ → ℝ × ℝ} (hG : ContDiff ℝ 1 G)
    (hG_supp : ∀ p, p ∉ Ioo a b ×ˢ Ioo d e → G p = 0) :
    ∫ p in sublevel2 g R c, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) =
    ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) := by
  let gs : ℝ × ℝ → ℝ := fun q => g q.swap
  have hgs : ContDiff ℝ 2 gs := hg.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff
  have hgx_eq : ∀ q : ℝ × ℝ, gradGy gs q = gradGx g q.swap := fun q => by
    unfold gradGy gradGx
    have hfd := ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    change (fderiv ℝ (g ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) q) (0, 1) = _
    rw [hfd.fderiv]; rfl
  have hgy_eq : ∀ q : ℝ × ℝ, gradGx gs q = gradGy g q.swap := fun q => by
    unfold gradGy gradGx
    have hfd := ((hg.differentiable (by norm_num)).differentiableAt.hasFDerivAt).comp q
      (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
    change (fderiv ℝ (g ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) q) (1, 0) = _
    rw [hfd.fderiv]; rfl
  have hng_eq : ∀ q : ℝ × ℝ, normGradG gs q = normGradG g q.swap := fun q => by
    unfold normGradG; rw [hgx_eq, hgy_eq]; congr 1; ring
  have htang_eq : ∀ q : ℝ × ℝ, tangG gs q = -((tangG g q.swap).swap) := fun q => by
    unfold tangG; rw [hng_eq, hgx_eq, hgy_eq]; ext <;> simp <;> ring
  let γs : Fin m → ℝ → ℝ × ℝ := fun k s => (γ k (L k - s)).swap
  let Gs : ℝ × ℝ → ℝ × ℝ := fun q => (G q.swap).swap
  have hGs_cd : ContDiff ℝ 1 Gs :=
    (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff.comp
      (hG.comp (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).contDiff)
  have hgb := green_box_y hgs (R := R) (c := c) (L := L) (γ := γs) hL
    (fun k s => by
      dsimp only [γs]
      have h1 : L k - (s + L k) = (L k - s) - L k := by ring
      rw [h1]
      have := hγ_per k (L k - s - L k)
      rw [sub_add_cancel] at this
      rw [this])
    (fun k s => ⟨by
      have hm : (γ k (L k - s)).1 ^ 2 + (γ k (L k - s)).2 ^ 2 < R ^ 2 := (hγ_mem k (L k - s)).1
      show (γ k (L k - s)).2 ^ 2 + (γ k (L k - s)).1 ^ 2 < R ^ 2; linarith, (hγ_mem k (L k - s)).2⟩)
    (fun k s => by
      have hd1 : HasDerivAt (fun t : ℝ => γ k (L k - t)) (-(tangG g (γ k (L k - s)))) s := by
        have := (hγ_der k (L k - s)).scomp s ((hasDerivAt_id s).const_sub (L k))
        exact this.congr_deriv (neg_one_smul _ _)
      have hd := (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s hd1
      refine hd.congr_deriv ?_
      rw [htang_eq]; simp [γs])
    (fun k s₁ s₂ hs₁ hs₂ heq => by
      have hsw : γ k (L k - s₁) = γ k (L k - s₂) := congr_arg Prod.swap heq
      have h1 : ∀ s ∈ Ico 0 (L k), s = 0 ∨ L k - s ∈ Ico 0 (L k) := fun s hs => by
        by_cases hz : s = 0; exact Or.inl hz
        exact Or.inr ⟨by linarith [hs.2], by linarith [lt_of_le_of_ne hs.1 (Ne.symm hz)]⟩
      have hval : ∀ s ∈ Ico 0 (L k), γ k (L k - s) = γ k (if s = 0 then 0 else L k - s) := fun s _ => by
        split_ifs with hz; · subst hz; simpa using hγ_per k 0
        · rfl
      rw [hval s₁ hs₁, hval s₂ hs₂] at hsw
      have hI : ∀ s ∈ Ico 0 (L k), (if s = 0 then 0 else L k - s) ∈ Ico 0 (L k) := fun s hs => by
        split_ifs with hz; exact ⟨le_rfl, hL k⟩
        exact ⟨by linarith [hs.2], by linarith [lt_of_le_of_ne hs.1 (Ne.symm hz)]⟩
      have heq_t := hγ_inj k _ _ (hI s₁ hs₁) (hI s₂ hs₂) hsw
      split_ifs at heq_t with h1z h2z <;> linarith [hs₁.1, hs₁.2, hs₂.1, hs₂.2])
    (fun k₁ k₂ s₁ s₂ heq => hγ_disj k₁ k₂ (L k₁ - s₁) (L k₂ - s₂) (congr_arg Prod.swap heq))
    (by
      ext q; constructor
      · rintro hq; obtain ⟨k, s, _, rfl⟩ := Set.mem_iUnion.mp hq
        have hm : (γ k (L k - s)).1 ^ 2 + (γ k (L k - s)).2 ^ 2 < R ^ 2 := (hγ_mem k (L k - s)).1
        exact ⟨show (γ k (L k - s)).2 ^ 2 + (γ k (L k - s)).1 ^ 2 < R ^ 2 by linarith only [hm], (hγ_mem k (L k - s)).2⟩
      · intro hq
        have hq' : q.swap ∈ levelSet2 g R c :=
          ⟨show q.2 ^ 2 + q.1 ^ 2 < R ^ 2 by have hm : q.1 ^ 2 + q.2 ^ 2 < R ^ 2 := hq.1; linarith only [hm], hq.2⟩
        rw [← hγ_cov] at hq'
        obtain ⟨k, s, hs, hse⟩ := Set.mem_iUnion.mp hq'
        by_cases hz : s = 0
        · subst hz; refine Set.mem_iUnion.mpr ⟨k, 0, ⟨le_rfl, hL k⟩, ?_⟩
          dsimp [γs]; rw [sub_zero, show γ k (L k) = γ k 0 by simpa using hγ_per k 0, hse]; simp
        · refine Set.mem_iUnion.mpr ⟨k, L k - s, ⟨by linarith [hs.2], by linarith [lt_of_le_of_ne hs.1 (Ne.symm hz)]⟩, ?_⟩
          dsimp [γs]; rw [sub_sub_cancel, hse]; simp)
    hde hab hpos_sign hh_in hh_d
    (fun y hy => by
      obtain ⟨h1, h2, h3, h4⟩ := hh_eq y hy
      rw [hgx_eq, hgy_eq]
      exact ⟨⟨show y ^ 2 + (h y) ^ 2 < R ^ 2 by have hm : (h y) ^ 2 + y ^ 2 < R ^ 2 := h1.1; linarith only [hm], h1.2⟩, h2, h3, h4⟩)
    (fun q ⟨hqy, hqx⟩ => by
      obtain ⟨h1, h2⟩ := hsub_iff q.swap ⟨hqx, hqy⟩
      exact ⟨by simpa [sublevel2, ball2, gs, add_comm] using h1,
             by simpa [levelSet2, ball2, gs, add_comm] using h2⟩)
    hGs_cd (fun q hq => by
      dsimp [Gs]; rw [hG_supp q.swap (fun hb => hq ⟨hb.2, hb.1⟩)]; rfl)
  -- Both sides of `hgb` are the negatives of our desired LHS and RHS!
  have hLHS_neg : ∫ p in sublevel2 gs R c,
      (gradGx (fun q => (Gs q).2) p - gradGy (fun q => (Gs q).1) p) =
      -∫ p in sublevel2 g R c, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) := by
    have hcurl_sw : ∀ q : ℝ × ℝ,
        gradGx (fun r => (Gs r).2) q - gradGy (fun r => (Gs r).1) q =
        -(gradGx (fun r => (G r).2) q.swap - gradGy (fun r => (G r).1) q.swap) := fun q => by
      have h1 : gradGx (fun r => (Gs r).2) q = gradGy (fun r => (G r).1) q.swap := by
        unfold gradGx gradGy
        have := (((contDiff_fst.comp hG).differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp q
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
        change (fderiv ℝ ((Prod.fst ∘ G) ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) q) (1, 0) = _
        rw [this.fderiv]; rfl
      have h2 : gradGy (fun r => (Gs r).1) q = gradGx (fun r => (G r).2) q.swap := by
        unfold gradGx gradGy
        have := (((contDiff_snd.comp hG).differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp q
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
        change (fderiv ℝ ((Prod.snd ∘ G) ∘ ContinuousLinearEquiv.prodComm ℝ ℝ ℝ) q) (0, 1) = _
        rw [this.fderiv]; rfl
      rw [h1, h2]; ring
    simp_rw [hcurl_sw, integral_neg]; congr 1
    have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
      Measure.measurePreserving_swap
    rw [← hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding _ (sublevel2 g R c)]
    congr 1; ext q; simp [sublevel2, ball2, gs, add_comm]
  have hRHS_neg : ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((Gs (γs k s)).1 * (tangG gs (γs k s)).1 + (Gs (γs k s)).2 * (tangG gs (γs k s)).2) =
      -∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
        ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have heq_f : ∀ s : ℝ,
        (Gs (γs k s)).1 * (tangG gs (γs k s)).1 + (Gs (γs k s)).2 * (tangG gs (γs k s)).2 =
        -((G (γ k (L k - s))).1 * (tangG g (γ k (L k - s))).1 +
          (G (γ k (L k - s))).2 * (tangG g (γ k (L k - s))).2) := fun s => by
      rw [htang_eq]; dsimp [Gs, γs]; simp
    simp_rw [heq_f, intervalIntegral.integral_neg]; congr 1
    have := intervalIntegral.integral_comp_sub_left
      (fun u => (G (γ k u)).1 * (tangG g (γ k u)).1 + (G (γ k u)).2 * (tangG g (γ k u)).2)
      (L k) (a := 0) (b := L k)
    simpa using this
  linarith

private def unitBump (t : ℝ) : ℝ :=
  if |t| < 1 then Real.exp (-1 / (1 - t ^ 2)) else 0

private lemma unitBump_contDiff : ContDiff ℝ (⊤ : ℕ∞) unitBump := by
  have heq : unitBump = fun t => expNegInvGlue (1 - t ^ 2) := funext fun t => by
    unfold unitBump expNegInvGlue
    have hiff : |t| < 1 ↔ 0 < 1 - t ^ 2 := by constructor <;> intro h <;> nlinarith [sq_abs t, abs_nonneg t]
    by_cases ht : |t| < 1
    · rw [ite_eq_left ht, ite_eq_right (not_le.mpr (hiff.mp ht))]; congr 1; ring
    · rw [ite_eq_right ht, ite_eq_left (le_of_not_gt (mt hiff.mpr ht))]
  rw [heq]; exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_id.pow 2))

private lemma unitBump_pos (t : ℝ) : 0 < unitBump t ↔ |t| < 1 := by
  unfold unitBump; split_ifs with h
  · exact ⟨fun _ => h, fun _ => Real.exp_pos _⟩
  · exact ⟨fun h0 => (lt_irrefl _ h0).elim, fun ht => (h ht).elim⟩

private lemma unitBump_nonneg (t : ℝ) : 0 ≤ unitBump t := by
  unfold unitBump; split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

private def boxBump (q : ℝ × ℝ) (rq : ℝ) (p : ℝ × ℝ) : ℝ :=
  unitBump ((p.1 - q.1) / rq) * unitBump ((p.2 - q.2) / rq)

private lemma boxBump_contDiff (q : ℝ × ℝ) (rq : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (boxBump q rq) :=
  (unitBump_contDiff.comp ((contDiff_fst.sub contDiff_const).div_const rq)).mul
    (unitBump_contDiff.comp ((contDiff_snd.sub contDiff_const).div_const rq))

private lemma boxBump_nonneg (q : ℝ × ℝ) (rq : ℝ) (p : ℝ × ℝ) : 0 ≤ boxBump q rq p :=
  mul_nonneg (unitBump_nonneg _) (unitBump_nonneg _)

private lemma boxBump_pos (q : ℝ × ℝ) {rq : ℝ} (hrq : 0 < rq) (p : ℝ × ℝ) :
    0 < boxBump q rq p ↔ p ∈ Ioo (q.1 - rq) (q.1 + rq) ×ˢ Ioo (q.2 - rq) (q.2 + rq) := by
  unfold boxBump; constructor
  · intro hp
    have h12 : 0 < unitBump ((p.1 - q.1) / rq) ∧ 0 < unitBump ((p.2 - q.2) / rq) :=
      (mul_pos_iff.mp hp).elim id fun ⟨hn1, _⟩ => absurd hn1 (not_lt_of_ge (unitBump_nonneg _))
    have h1 := (unitBump_pos _).mp h12.1
    have h2 := (unitBump_pos _).mp h12.2
    rw [abs_div, abs_of_pos hrq, div_lt_one hrq] at h1 h2
    exact ⟨⟨by linarith only [(abs_lt.mp h1).1], by linarith only [(abs_lt.mp h1).2]⟩,
           ⟨by linarith only [(abs_lt.mp h2).1], by linarith only [(abs_lt.mp h2).2]⟩⟩
  · rintro ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    exact mul_pos
      ((unitBump_pos _).mpr (by rw [abs_div, abs_of_pos hrq, div_lt_one hrq]; exact abs_lt.mpr ⟨by linarith only [hx1], by linarith only [hx2]⟩))
      ((unitBump_pos _).mpr (by rw [abs_div, abs_of_pos hrq, div_lt_one hrq]; exact abs_lt.mpr ⟨by linarith only [hy1], by linarith only [hy2]⟩))

private lemma gradG_sum_eq {α : Type} [DecidableEq α] (s : Finset α)
    (g : α → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hg : ∀ j ∈ s, DifferentiableAt ℝ (g j) p)
    (hev : (fun q => ∑ j ∈ s, g j q) =ᶠ[nhds p] f) (v : ℝ × ℝ) :
    (∑ j ∈ s, fderiv ℝ (g j) p v) = fderiv ℝ f p v := by
  have hsum : HasFDerivAt (fun q => ∑ j ∈ s, g j q) (∑ j ∈ s, fderiv ℝ (g j) p) p :=
    HasFDerivAt.fun_sum fun j hj => (hg j hj).hasFDerivAt
  rw [← hev.fderiv_eq, hsum.fderiv]
  simp only [sum_apply]

private lemma integral_finset_sum_fin {α : Type} [MeasurableSpace α] {μ : Measure α} {M : ℕ}
    (f : Fin M → α → ℝ) (hf : ∀ j : Fin M, Integrable (f j) μ) :
    ∫ x, (∑ j : Fin M, f j x) ∂μ = ∑ j : Fin M, ∫ x, f j x ∂μ := by
  have haux : ∀ s : Finset (Fin M),
      Integrable (fun x => ∑ j ∈ s, f j x) μ ∧
      ∫ x, (∑ j ∈ s, f j x) ∂μ = ∑ j ∈ s, ∫ x, f j x ∂μ := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact ⟨(hf a).add ih.1, by rw [integral_add (hf a) ih.1, ih.2]⟩
  exact (haux Finset.univ).2

/-- Green's theorem on a regular sublevel set `sublevel2 g R c`. -/
theorem green_sublevel {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 2 g) {R c : ℝ}
    (hbd : ∀ p ∈ closedBall2 R, p.1 ^ 2 + p.2 ^ 2 = R ^ 2 → c < g p)
    (hreg : ∀ p ∈ levelSet2 g R c, fderiv ℝ g p ≠ 0)
    {m : ℕ} {L : Fin m → ℝ} {γ : Fin m → ℝ → ℝ × ℝ}
    (hL : ∀ k, 0 < L k)
    (hγ_cd : ∀ k, ContDiff ℝ 2 (γ k))
    (hγ_per : ∀ k s, γ k (s + L k) = γ k s)
    (hγ_mem : ∀ k s, γ k s ∈ levelSet2 g R c)
    (hγ_der : ∀ k s, HasDerivAt (γ k) (tangG g (γ k s)) s)
    (hγ_inj : ∀ k s₁ s₂, s₁ ∈ Ico 0 (L k) → s₂ ∈ Ico 0 (L k) → γ k s₁ = γ k s₂ → s₁ = s₂)
    (hγ_disj : ∀ k₁ k₂ s₁ s₂, γ k₁ s₁ = γ k₂ s₂ → k₁ = k₂)
    (hγ_cov : (⋃ k : Fin m, γ k '' Ico 0 (L k)) = levelSet2 g R c)
    {F : ℝ × ℝ → ℝ × ℝ} (hF : ContDiff ℝ 1 F) :
    ∫ p in sublevel2 g R c, (gradGx (fun q => (F q).2) p - gradGy (fun q => (F q).1) p) =
    ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
      ((F (γ k s)).1 * (tangG g (γ k s)).1 + (F (γ k s)).2 * (tangG g (γ k s)).2) := by
  -- For every `p₀ ∈ closedBall2 R`, pick an open box `U p₀`:
  -- Type A: `p₀ ∈ sublevel2 g R c` (box `⊆ sublevel2`).
  -- Type B: `p₀ ∉ sublevel2 g R c ∪ levelSet2 g R c` (i.e. `c < g p₀`, box `⊆ {g > c}`).
  -- Type C: `p₀ ∈ levelSet2 g R c` (flow-box chart from `local_chart_y` or `local_chart_x`).
  have hchart_box : ∀ p₀ ∈ closedBall2 R, ∃ (U : Set (ℝ × ℝ)), IsOpen U ∧ p₀ ∈ U ∧
      ∀ (G : ℝ × ℝ → ℝ × ℝ), ContDiff ℝ 1 G →
        (∃ a b d e : ℝ, a < b ∧ d < e ∧ Icc a b ×ˢ Icc d e ⊆ U ∧
          ∀ p, p ∉ Ioo a b ×ˢ Ioo d e → G p = 0) →
        ∫ p in sublevel2 g R c, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) =
        ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
          ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) := by
    intro p₀ hp₀
    by_cases hlt : g p₀ < c
    · by_cases hB : p₀ ∈ ball2 R
      · -- Type A: `U = sublevel2 g R c`
        refine ⟨sublevel2 g R c, (isOpen_ball2 R).inter (isOpen_lt hg.continuous continuous_const), ⟨hB, hlt⟩, ?_⟩
        rintro G hG ⟨a, b, d, e, hab, hde, hsub, hsupp⟩
        have hRHS : ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
            ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have h0 : ∀ s, G (γ k s) = 0 := fun s => hsupp _ fun hb =>
              (hsub ⟨Ioo_subset_Icc_self hb.1, Ioo_subset_Icc_self hb.2⟩).2.ne (hγ_mem k s).2
            simp [h0]
        rw [hRHS]
        let G1 : ℝ × ℝ → ℝ := fun q => (G q).1
        let G2 : ℝ × ℝ → ℝ := fun q => (G q).2
        have hG1 : ContDiff ℝ 1 G1 := contDiff_fst.comp hG
        have hG2 : ContDiff ℝ 1 G2 := contDiff_snd.comp hG
        have hbox : ∫ p in sublevel2 g R c, (gradGx G2 p - gradGy G1 p) =
            ∫ p in Ioo a b ×ˢ Ioo d e, (gradGx G2 p - gradGy G1 p) := by
          have hS_m : MeasurableSet (sublevel2 g R c) := ((isOpen_ball2 R).inter (isOpen_lt hg.continuous continuous_const)).measurableSet
          have hB_m : MeasurableSet (Ioo a b ×ˢ Ioo d e) := (isOpen_Ioo.prod isOpen_Ioo).measurableSet
          rw [← integral_indicator hS_m, ← integral_indicator hB_m]
          congr 1; funext p
          by_cases hp : p ∈ Ioo a b ×ˢ Ioo d e
          · rw [Set.indicator_of_mem (hsub ⟨Ioo_subset_Icc_self hp.1, Ioo_subset_Icc_self hp.2⟩), Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp]
            by_cases hs : p ∈ sublevel2 g R c
            · rw [Set.indicator_of_mem hs, curl_zero_outside_box hG hsupp p hp]
            · rw [Set.indicator_of_notMem hs]
        rw [hbox]
        have hi1 : IntegrableOn (gradGx G2) (Ioo a b ×ˢ Ioo d e) :=
          ((continuous_gradGx_of_c1 hG2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        have hi2 : IntegrableOn (gradGy G1) (Ioo a b ×ˢ Ioo d e) :=
          ((continuous_gradGy_of_c1 hG1).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
            (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
        have h1 : ∀ y ∈ Ioo d e, ∫ x in Ioo a b, gradGx G2 (x, y) = 0 := fun y _ => by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => G2 (x, y)) (f' := fun x => gradGx G2 (x, y))
              (fun x _ => (((hG2.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt x
                ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).congr_deriv (by simp [gradGx]))
              (((continuous_gradGx_of_c1 hG2).comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
          simp [G2, hsupp (b, y) (fun hb => lt_irrefl b hb.1.2), hsupp (a, y) (fun hb => lt_irrefl a hb.1.1)]
        have h2 : ∀ x ∈ Ioo a b, ∫ y in Ioo d e, gradGy G1 (x, y) = 0 := fun x _ => by
          rw [setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hde.le,
            intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => G1 (x, y)) (f' := fun y => gradGy G1 (x, y))
              (fun y _ => (((hG1.differentiable one_ne_zero).differentiableAt.hasFDerivAt).comp_hasDerivAt y
                ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).congr_deriv (by simp [gradGy]))
              (((continuous_gradGy_of_c1 hG1).comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
          simp [G1, hsupp (x, e) (fun hb => lt_irrefl e hb.2.2), hsupp (x, d) (fun hb => lt_irrefl d hb.2.1)]
        have hi1' : ∫ p in Ioo a b ×ˢ Ioo d e, gradGx G2 p = 0 := by
          have hmp : MeasurePreserving Prod.swap (volume : Measure (ℝ × ℝ)) volume :=
            Measure.measurePreserving_swap
          have hpre : Prod.swap ⁻¹' (Ioo d e ×ˢ Ioo a b) = Ioo a b ×ˢ Ioo d e := by ext q; exact and_comm
          have heq_swap : ∫ p in Ioo a b ×ˢ Ioo d e, gradGx G2 p =
              ∫ p in Ioo d e ×ˢ Ioo a b, gradGx G2 p.swap := by
            have h := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
              (fun p => gradGx G2 p.swap) (Ioo d e ×ˢ Ioo a b)
            rw [hpre] at h; simpa using h
          have hi_sw : IntegrableOn (fun p : ℝ × ℝ => gradGx G2 p.swap) (Ioo d e ×ˢ Ioo a b) (volume.prod volume) := by
            have h := hmp.integrableOn_comp_preimage MeasurableEquiv.prodComm.measurableEmbedding
              (f := fun p => gradGx G2 p.swap) (s := Ioo d e ×ˢ Ioo a b)
            rw [hpre] at h
            exact h.mp (by simpa [Function.comp_def] using hi1)
          rw [heq_swap, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
            setIntegral_prod _ hi_sw]
          exact setIntegral_eq_zero_of_forall_eq_zero fun y hy => h1 y hy
        have hi2' : ∫ p in Ioo a b ×ˢ Ioo d e, gradGy G1 p = 0 := by
          rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, setIntegral_prod _ hi2]
          simp [setIntegral_congr_fun measurableSet_Ioo h2]
        rw [integral_sub hi1 hi2, hi1', hi2', sub_self]
      · -- `p₀` on boundary sphere `p.1^2 + p.2^2 = R^2` contradicts `hbd`!
        have heq_R : p₀.1 ^ 2 + p₀.2 ^ 2 = R ^ 2 := le_antisymm hp₀ (le_of_not_gt hB)
        exact False.elim (by linarith only [hbd p₀ hp₀ heq_R, hlt])
    · by_cases hgt : c < g p₀
      · -- Type B: `U = {p | c < g p}`, disjoint from `sublevel2` and `levelSet2`!
        refine ⟨{p | c < g p}, isOpen_lt continuous_const hg.continuous, hgt, ?_⟩
        rintro G hG ⟨a, b, d, e, _, _, hsub, hsupp⟩
        have hLHS : ∫ p in sublevel2 g R c, (gradGx (fun q => (G q).2) p - gradGy (fun q => (G q).1) p) = 0 :=
          setIntegral_eq_zero_of_forall_eq_zero fun p hp =>
            curl_zero_outside_box hG hsupp p fun hb => by
              linarith only [show c < g p from hsub ⟨Ioo_subset_Icc_self hb.1, Ioo_subset_Icc_self hb.2⟩, hp.2]
        have hRHS : ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
            ((G (γ k s)).1 * (tangG g (γ k s)).1 + (G (γ k s)).2 * (tangG g (γ k s)).2) = 0 :=
          Finset.sum_eq_zero fun k _ => by
            have h0 : ∀ s, G (γ k s) = 0 := fun s => hsupp _ fun hb =>
              (lt_irrefl c (by linarith [show c < g (γ k s) from hsub ⟨Ioo_subset_Icc_self hb.1, Ioo_subset_Icc_self hb.2⟩, (hγ_mem k s).2])).elim
            simp [h0]
        rw [hLHS, hRHS]
      · -- Type C: `g p₀ = c`, so `p₀ ∈ levelSet2 g R c`!
        have heq_c : g p₀ = c := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        have hB : p₀ ∈ ball2 R := lt_of_le_of_ne hp₀ fun hR => by linarith [hbd p₀ hp₀ hR]
        have hr0 : fderiv ℝ g p₀ ≠ 0 := hreg p₀ ⟨hB, heq_c⟩
        by_cases hgy : gradGy g p₀ ≠ 0
        · obtain ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, hx1, hx2, hy1, hy2, hc1, hc2, hprop, huniq⟩ := local_chart_y hg hgy
          rw [heq_c] at hc1 hc2
          let h : ℝ → ℝ := fun x => h2 x c
          have hhp₀ : h p₀.1 = p₀.2 := by
            have := huniq p₀ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ (by rw [heq_c]; exact ⟨hc1, hc2⟩)
            rw [heq_c] at this; exact this.symm
          let U_box : Set (ℝ × ℝ) := (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) ∩ ball2 R ∩ g ⁻¹' Ioo c₁ c₂
          have hU_open : IsOpen U_box :=
            ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_ball2 R)).inter (isOpen_Ioo.preimage hg.continuous)
          have hU_mem : p₀ ∈ U_box := ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hB⟩, by rw [Set.mem_preimage, heq_c]; exact ⟨hc1, hc2⟩⟩
          -- Shrink to a tiny open box `U` so that for all `x` in `U`'s x-projection, `h x` stays strictly inside `U`'s y-projection!
          obtain ⟨δy, hδy, hδy_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hU_mem
          have hhc : ContinuousAt h p₀.1 := by
            have hcd : ContDiffAt ℝ 2 (Function.uncurry h2) (p₀.1, c) := (hprop p₀.1 ⟨hx1, hx2⟩ c ⟨hc1, hc2⟩).2.2.2.2.1
            have hc1' : ContinuousAt (fun x : ℝ => (x, c)) p₀.1 := continuousAt_id.prodMk continuousAt_const
            exact ContinuousAt.comp_of_eq hcd.continuousAt hc1' rfl
          obtain ⟨δx, hδx, hδx_prop⟩ := Metric.continuousAt_iff.mp hhc (δy / 4) (by linarith)
          let δ := min (δx / 2) (δy / 4)
          let U : Set (ℝ × ℝ) := Ioo (p₀.1 - δ) (p₀.1 + δ) ×ˢ Ioo (p₀.2 - δy / 2) (p₀.2 + δy / 2)
          have hU_sub : U ⊆ U_box := fun q ⟨hqx, hqy⟩ => hδy_sub (by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            have h1 : |q.1 - p₀.1| < δ := abs_lt.mpr ⟨by linarith only [hqx.1], by linarith only [hqx.2]⟩
            have h2 : |q.2 - p₀.2| < δy / 2 := abs_lt.mpr ⟨by linarith only [hqy.1], by linarith only [hqy.2]⟩
            exact ⟨by rw [Real.dist_eq]; linarith only [h1, min_le_right (δx / 2) (δy / 4), hδy],
                   by rw [Real.dist_eq]; linarith only [h2, hδy]⟩)
          refine ⟨U, isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by dsimp [δ]; linarith [lt_min (by linarith : 0 < δx / 2) (by linarith : 0 < δy / 4)],
            by dsimp [δ]; linarith [lt_min (by linarith : 0 < δx / 2) (by linarith : 0 < δy / 4)]⟩,
            ⟨by linarith, by linarith⟩⟩, ?_⟩
          rintro G hG ⟨a, b, d, e, hab, hde, hsub, hsupp⟩
          have ha_in : p₀.1 - δ < a := (hsub (show (a, d) ∈ Icc a b ×ˢ Icc d e from ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hde.le⟩⟩)).1.1
          have hb_in : b < p₀.1 + δ := (hsub (show (b, d) ∈ Icc a b ×ˢ Icc d e from ⟨⟨hab.le, le_rfl⟩, ⟨le_rfl, hde.le⟩⟩)).1.2
          have hd_in : p₀.2 - δy / 2 < d := (hsub (show (a, d) ∈ Icc a b ×ˢ Icc d e from ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hde.le⟩⟩)).2.1
          have he_in : e < p₀.2 + δy / 2 := (hsub (show (a, e) ∈ Icc a b ×ˢ Icc d e from ⟨⟨le_rfl, hab.le⟩, ⟨hde.le, le_rfl⟩⟩)).2.2
          let d' := p₀.2 - δy / 2; let e' := p₀.2 + δy / 2
          have hh_in' : ∀ x ∈ Icc a b, h x ∈ Ioo d' e' := fun x hx => by
            have hdx : dist x p₀.1 < δx := by
              rw [Real.dist_eq]
              have h1 : |x - p₀.1| < δ := abs_lt.mpr ⟨by linarith only [hx.1, ha_in], by linarith only [hx.2, hb_in]⟩
              linarith only [h1, min_le_left (δx / 2) (δy / 4), hδx]
            have hdy := hδx_prop hdx; rw [hhp₀, Real.dist_eq] at hdy
            exact ⟨by dsimp [d']; linarith [(abs_lt.mp hdy).1], by dsimp [e']; linarith [(abs_lt.mp hdy).2]⟩
          refine green_box_y hg hL hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov hab (by dsimp [d', e']; linarith)
            (hpos_sign := decide (0 < gradGy g p₀)) hh_in'
            (fun x hx => by
              have hxm : x ∈ Ioo x₁ x₂ := (hU_sub (show (x, p₀.2) ∈ U from
                ⟨⟨by linarith only [hx.1, ha_in], by linarith only [hx.2, hb_in]⟩,
                 ⟨by linarith only [hδy], by linarith only [hδy]⟩⟩)).1.1.1
              have hd := (hprop x hxm c ⟨hc1, hc2⟩).2.2.2.2.2.1
              change HasDerivAt h (-gradGx g (x, h x) / gradGy g (x, h x)) x at hd
              rwa [hd.deriv])
            (fun x hx => by
              have hxm : x ∈ Ioo x₁ x₂ := (hU_sub (show (x, p₀.2) ∈ U from
                ⟨⟨by linarith only [hx.1, ha_in], by linarith only [hx.2, hb_in]⟩,
                 ⟨by linarith only [hδy], by linarith only [hδy]⟩⟩)).1.1.1
              have hpx := hprop x hxm c ⟨hc1, hc2⟩
              have hB' : (x, h x) ∈ ball2 R := (hU_sub (show (x, h x) ∈ U from
                ⟨⟨by linarith only [hx.1, ha_in], by linarith only [hx.2, hb_in]⟩, hh_in' x hx⟩)).1.2
              refine ⟨⟨hB', hpx.2.1⟩, hpx.2.2.1, hpx.2.2.2.2.2.1.deriv, ?_⟩
              by_cases hp : 0 < gradGy g p₀
              · simp only [hp, decide_true, ↓reduceIte]; exact hpx.2.2.2.1.mp hp
              · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact lt_of_le_of_ne (le_of_not_gt fun hpos => hp (hpx.2.2.2.1.mpr hpos)) hpx.2.2.1)
            (fun p ⟨hpx, hpy⟩ => by
              have hpU : p ∈ U_box := hU_sub ⟨⟨by linarith only [hpx.1, ha_in], by linarith only [hpx.2, hb_in]⟩, hpy⟩
              have hpeq : p.2 = h2 p.1 (g p) := huniq p hpU.1.1 hpU.2
              have hp1m : p.1 ∈ Ioo x₁ x₂ := hpU.1.1.1
              refine ⟨?_, ?_⟩
              · constructor
                · intro ⟨_, hlt_p⟩
                  by_cases hp : 0 < gradGy g p₀
                  · simp only [hp, decide_true, ↓reduceIte]; rw [hpeq]
                    exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
                      (fun t ht => (hprop p.1 hp1m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                      (fun t ht => by
                        rw [interior_Ioo] at ht
                        rw [(hprop p.1 hp1m t ht).2.2.2.2.2.2.deriv]
                        exact div_pos one_pos ((hprop p.1 hp1m t ht).2.2.2.1.mp hp))) hpU.2 ⟨hc1, hc2⟩ hlt_p
                  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hpeq]
                    exact (strictAntiOn_of_deriv_neg (convex_Ioo _ _)
                      (fun t ht => (hprop p.1 hp1m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                      (fun t ht => by
                        rw [interior_Ioo] at ht
                        rw [(hprop p.1 hp1m t ht).2.2.2.2.2.2.deriv]
                        exact div_neg_of_pos_of_neg one_pos
                          (lt_of_le_of_ne (le_of_not_gt fun hpos => hp ((hprop p.1 hp1m t ht).2.2.2.1.mpr hpos))
                            (hprop p.1 hp1m t ht).2.2.1))) hpU.2 ⟨hc1, hc2⟩ hlt_p
                · intro hord; refine ⟨hpU.1.2, ?_⟩
                  by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with heq | hgt_p
                  · rw [hpeq, ← heq] at hord
                    by_cases hp : 0 < gradGy g p₀ <;> simp [hp, h] at hord
                  · by_cases hp : 0 < gradGy g p₀
                    · simp only [hp, decide_true, ↓reduceIte] at hord
                      have hm : StrictMonoOn (fun t => h2 p.1 t) (Ioo c₁ c₂) :=
                        strictMonoOn_of_deriv_pos (convex_Ioo _ _)
                          (fun t ht => (hprop p.1 hp1m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                          (fun t ht => by rw [interior_Ioo] at ht; rw [(hprop p.1 hp1m t ht).2.2.2.2.2.2.deriv]; exact div_pos one_pos ((hprop p.1 hp1m t ht).2.2.2.1.mp hp))
                      linarith [hm ⟨hc1, hc2⟩ hpU.2 hgt_p, hpeq]
                    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at hord
                      have ha : StrictAntiOn (fun t => h2 p.1 t) (Ioo c₁ c₂) :=
                        strictAntiOn_of_deriv_neg (convex_Ioo _ _)
                          (fun t ht => (hprop p.1 hp1m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                          (fun t ht => by rw [interior_Ioo] at ht; rw [(hprop p.1 hp1m t ht).2.2.2.2.2.2.deriv]; exact div_neg_of_pos_of_neg one_pos (lt_of_le_of_ne (le_of_not_gt fun hpos => hp ((hprop p.1 hp1m t ht).2.2.2.1.mpr hpos)) (hprop p.1 hp1m t ht).2.2.1))
                      linarith [ha ⟨hc1, hc2⟩ hpU.2 hgt_p, hpeq]
              · constructor
                · intro ⟨_, hgp⟩; rw [hpeq, hgp]
                · intro h2e
                  refine ⟨hpU.1.2, ?_⟩
                  have hgg := (hprop p.1 hp1m c ⟨hc1, hc2⟩).2.1
                  change g (p.1, h p.1) = c at hgg
                  rwa [← h2e] at hgg)
            hG (fun p hp => hsupp p fun hb => hp ⟨hb.1, ⟨lt_trans hd_in hb.2.1, lt_trans hb.2.2 he_in⟩⟩)
        · push Not at hgy
          have hgx : gradGx g p₀ ≠ 0 := by
            intro h0; apply hr0; apply ContinuousLinearMap.ext; intro v
            rw [fderiv_apply_eq_gradG, h0, hgy]; simp
          obtain ⟨x₁, x₂, y₁, y₂, c₁, c₂, h2, hx1, hx2, hy1, hy2, hc1, hc2, hprop, huniq⟩ := local_chart_x hg hgx
          rw [heq_c] at hc1 hc2
          let h : ℝ → ℝ := fun y => h2 y c
          have hhp₀ : h p₀.2 = p₀.1 := by
            have := huniq p₀ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ (by rw [heq_c]; exact ⟨hc1, hc2⟩)
            rw [heq_c] at this; exact this.symm
          let U_box : Set (ℝ × ℝ) := (Ioo x₁ x₂ ×ˢ Ioo y₁ y₂) ∩ ball2 R ∩ g ⁻¹' Ioo c₁ c₂
          have hU_open : IsOpen U_box :=
            ((isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_ball2 R)).inter (isOpen_Ioo.preimage hg.continuous)
          have hU_mem : p₀ ∈ U_box := ⟨⟨⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩, hB⟩, by rw [Set.mem_preimage, heq_c]; exact ⟨hc1, hc2⟩⟩
          obtain ⟨δx, hδx, hδx_sub⟩ := Metric.isOpen_iff.mp hU_open p₀ hU_mem
          have hhc : ContinuousAt h p₀.2 := by
            have hcd : ContDiffAt ℝ 2 (Function.uncurry h2) (p₀.2, c) := (hprop p₀.2 ⟨hy1, hy2⟩ c ⟨hc1, hc2⟩).2.2.2.2.1
            have hc1' : ContinuousAt (fun y : ℝ => (y, c)) p₀.2 := continuousAt_id.prodMk continuousAt_const
            exact ContinuousAt.comp_of_eq hcd.continuousAt hc1' rfl
          obtain ⟨δy, hδy, hδy_prop⟩ := Metric.continuousAt_iff.mp hhc (δx / 4) (by linarith)
          let δ := min (δy / 2) (δx / 4)
          let U : Set (ℝ × ℝ) := Ioo (p₀.1 - δx / 2) (p₀.1 + δx / 2) ×ˢ Ioo (p₀.2 - δ) (p₀.2 + δ)
          have hU_sub : U ⊆ U_box := fun q ⟨hqx, hqy⟩ => hδx_sub (by
            rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
            have h1 : |q.1 - p₀.1| < δx / 2 := abs_lt.mpr ⟨by linarith only [hqx.1], by linarith only [hqx.2]⟩
            have h2 : |q.2 - p₀.2| < δ := abs_lt.mpr ⟨by linarith only [hqy.1], by linarith only [hqy.2]⟩
            exact ⟨by rw [Real.dist_eq]; linarith only [h1, hδx],
                   by rw [Real.dist_eq]; linarith only [h2, min_le_right (δy / 2) (δx / 4), hδx]⟩)
          refine ⟨U, isOpen_Ioo.prod isOpen_Ioo, ⟨⟨by linarith, by linarith⟩,
            ⟨by dsimp [δ]; linarith [lt_min (by linarith : 0 < δy / 2) (by linarith : 0 < δx / 4)],
             by dsimp [δ]; linarith [lt_min (by linarith : 0 < δy / 2) (by linarith : 0 < δx / 4)]⟩⟩, ?_⟩
          rintro G hG ⟨a, b, d, e, hab, hde, hsub, hsupp⟩
          have ha_in : p₀.1 - δx / 2 < a := (hsub (show (a, d) ∈ Icc a b ×ˢ Icc d e from ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hde.le⟩⟩)).1.1
          have hb_in : b < p₀.1 + δx / 2 := (hsub (show (b, d) ∈ Icc a b ×ˢ Icc d e from ⟨⟨hab.le, le_rfl⟩, ⟨le_rfl, hde.le⟩⟩)).1.2
          have hd_in : p₀.2 - δ < d := (hsub (show (a, d) ∈ Icc a b ×ˢ Icc d e from ⟨⟨le_rfl, hab.le⟩, ⟨le_rfl, hde.le⟩⟩)).2.1
          have he_in : e < p₀.2 + δ := (hsub (show (a, e) ∈ Icc a b ×ˢ Icc d e from ⟨⟨le_rfl, hab.le⟩, ⟨hde.le, le_rfl⟩⟩)).2.2
          let a' := p₀.1 - δx / 2; let b' := p₀.1 + δx / 2
          have hh_in' : ∀ y ∈ Icc d e, h y ∈ Ioo a' b' := fun y hy => by
            have hdy : dist y p₀.2 < δy := by
              rw [Real.dist_eq]
              have h1 : |y - p₀.2| < δ := abs_lt.mpr ⟨by linarith only [hy.1, hd_in], by linarith only [hy.2, he_in]⟩
              linarith only [h1, min_le_left (δy / 2) (δx / 4), hδy]
            have hdx := hδy_prop hdy; rw [hhp₀, Real.dist_eq] at hdx
            exact ⟨by dsimp [a']; linarith [(abs_lt.mp hdx).1], by dsimp [b']; linarith [(abs_lt.mp hdx).2]⟩
          refine green_box_x hg hL hγ_per hγ_mem hγ_der hγ_inj hγ_disj hγ_cov (by dsimp [a', b']; linarith) hde
            (hpos_sign := decide (0 < gradGx g p₀)) hh_in'
            (fun y hy => by
              have hym : y ∈ Ioo y₁ y₂ := (hU_sub (show (p₀.1, y) ∈ U from
                ⟨⟨by linarith only [hδx], by linarith only [hδx]⟩,
                 ⟨by linarith only [hy.1, hd_in], by linarith only [hy.2, he_in]⟩⟩)).1.1.2
              have hd := (hprop y hym c ⟨hc1, hc2⟩).2.2.2.2.2.1
              change HasDerivAt h (-gradGy g (h y, y) / gradGx g (h y, y)) y at hd
              rwa [hd.deriv])
            (fun y hy => by
              have hym : y ∈ Ioo y₁ y₂ := (hU_sub (show (p₀.1, y) ∈ U from
                ⟨⟨by linarith only [hδx], by linarith only [hδx]⟩,
                 ⟨by linarith only [hy.1, hd_in], by linarith only [hy.2, he_in]⟩⟩)).1.1.2
              have hpy := hprop y hym c ⟨hc1, hc2⟩
              have hB' : (h y, y) ∈ ball2 R := (hU_sub (show (h y, y) ∈ U from
                ⟨hh_in' y hy, ⟨by linarith only [hy.1, hd_in], by linarith only [hy.2, he_in]⟩⟩)).1.2
              refine ⟨⟨hB', hpy.2.1⟩, hpy.2.2.1, hpy.2.2.2.2.2.1.deriv, ?_⟩
              by_cases hp : 0 < gradGx g p₀
              · simp only [hp, decide_true, ↓reduceIte]; exact hpy.2.2.2.1.mp hp
              · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]
                exact lt_of_le_of_ne (le_of_not_gt fun hpos => hp (hpy.2.2.2.1.mpr hpos)) hpy.2.2.1)
            (fun p ⟨hpx, hpy⟩ => by
              have hpU : p ∈ U_box := hU_sub ⟨hpx, ⟨by linarith only [hpy.1, hd_in], by linarith only [hpy.2, he_in]⟩⟩
              have hpeq : p.1 = h2 p.2 (g p) := huniq p hpU.1.1 hpU.2
              have hp2m : p.2 ∈ Ioo y₁ y₂ := hpU.1.1.2
              refine ⟨?_, ?_⟩
              · constructor
                · intro ⟨_, hlt_p⟩
                  by_cases hp : 0 < gradGx g p₀
                  · simp only [hp, decide_true, ↓reduceIte]; rw [hpeq]
                    exact (strictMonoOn_of_deriv_pos (convex_Ioo _ _)
                      (fun t ht => (hprop p.2 hp2m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                      (fun t ht => by rw [interior_Ioo] at ht; rw [(hprop p.2 hp2m t ht).2.2.2.2.2.2.deriv]; exact div_pos one_pos ((hprop p.2 hp2m t ht).2.2.2.1.mp hp))) hpU.2 ⟨hc1, hc2⟩ hlt_p
                  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte]; rw [hpeq]
                    exact (strictAntiOn_of_deriv_neg (convex_Ioo _ _)
                      (fun t ht => (hprop p.2 hp2m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                      (fun t ht => by rw [interior_Ioo] at ht; rw [(hprop p.2 hp2m t ht).2.2.2.2.2.2.deriv]; exact div_neg_of_pos_of_neg one_pos (lt_of_le_of_ne (le_of_not_gt fun hpos => hp ((hprop p.2 hp2m t ht).2.2.2.1.mpr hpos)) (hprop p.2 hp2m t ht).2.2.1))) hpU.2 ⟨hc1, hc2⟩ hlt_p
                · intro hord; refine ⟨hpU.1.2, ?_⟩
                  by_contra hge; push Not at hge
                  rcases eq_or_lt_of_le hge with heq | hgt_p
                  · rw [hpeq, ← heq] at hord
                    by_cases hp : 0 < gradGx g p₀ <;> simp [hp, h] at hord
                  · by_cases hp : 0 < gradGx g p₀
                    · simp only [hp, decide_true, ↓reduceIte] at hord
                      have hm := strictMonoOn_of_deriv_pos (convex_Ioo _ _)
                        (fun t ht => (hprop p.2 hp2m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                        (fun t ht => by rw [interior_Ioo] at ht; rw [(hprop p.2 hp2m t ht).2.2.2.2.2.2.deriv]; exact div_pos one_pos ((hprop p.2 hp2m t ht).2.2.2.1.mp hp))
                      linarith [hm ⟨hc1, hc2⟩ hpU.2 hgt_p, hpeq]
                    · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at hord
                      have ha := strictAntiOn_of_deriv_neg (convex_Ioo _ _)
                        (fun t ht => (hprop p.2 hp2m t ht).2.2.2.2.2.2.continuousAt.continuousWithinAt)
                        (fun t ht => by rw [interior_Ioo] at ht; rw [(hprop p.2 hp2m t ht).2.2.2.2.2.2.deriv]; exact div_neg_of_pos_of_neg one_pos (lt_of_le_of_ne (le_of_not_gt fun hpos => hp ((hprop p.2 hp2m t ht).2.2.2.1.mpr hpos)) (hprop p.2 hp2m t ht).2.2.1))
                      linarith [ha ⟨hc1, hc2⟩ hpU.2 hgt_p, hpeq]
              · constructor
                · intro ⟨_, hgp⟩; rw [hpeq, hgp]
                · intro h2e
                  refine ⟨hpU.1.2, ?_⟩
                  have hgg := (hprop p.2 hp2m c ⟨hc1, hc2⟩).2.1
                  change g (h p.2, p.2) = c at hgg
                  rwa [← h2e] at hgg)
            hG (fun p hp => hsupp p fun hb => hp ⟨⟨lt_trans ha_in hb.1.1, lt_trans hb.1.2 hb_in⟩, hb.2⟩)
  choose U hUo hUm hUeq using fun p : closedBall2 R => hchart_box p.1 p.2
  have hbox_r : ∀ p : closedBall2 R, ∃ r : ℝ, 0 < r ∧
      Icc (p.1.1 - r) (p.1.1 + r) ×ˢ Icc (p.1.2 - r) (p.1.2 + r) ⊆ U p := fun p => by
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (hUo p) p.1 (hUm p)
    refine ⟨δ / 2, by linarith, fun q hq => hsub ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : |q.1 - p.1.1| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [hq.1.1], by linarith only [hq.1.2]⟩
    have h2 : |q.2 - p.1.2| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [hq.2.1], by linarith only [hq.2.2]⟩
    exact ⟨by rw [Real.dist_eq]; linarith only [h1, hδ],
           by rw [Real.dist_eq]; linarith only [h2, hδ]⟩
  choose r hr_pos hr_sub using hbox_r
  let Bopen : closedBall2 R → Set (ℝ × ℝ) := fun p =>
    Ioo (p.1.1 - r p) (p.1.1 + r p) ×ˢ Ioo (p.1.2 - r p) (p.1.2 + r p)
  obtain ⟨t, ht⟩ := (isCompact_closedBall2 R).elim_finite_subcover Bopen (fun _ => isOpen_Ioo.prod isOpen_Ioo)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨⟨by linarith [hr_pos ⟨p, hp⟩], by linarith [hr_pos ⟨p, hp⟩]⟩,
      ⟨by linarith [hr_pos ⟨p, hp⟩], by linarith [hr_pos ⟨p, hp⟩]⟩⟩⟩)
  let e := t.equivFin
  let M := t.card
  let ctr : Fin M → ℝ × ℝ := fun j => (e.symm j).1.1
  let rad : Fin M → ℝ := fun j => r (e.symm j).1
  let W : Set (ℝ × ℝ) := ⋃ j : Fin M, Ioo ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ
      Ioo ((ctr j).2 - rad j) ((ctr j).2 + rad j)
  have hWo : IsOpen W := isOpen_iUnion fun _ => isOpen_Ioo.prod isOpen_Ioo
  have hKW : closedBall2 R ⊆ W := fun p hp => by
    obtain ⟨q, hqt, hpq⟩ := Set.mem_iUnion₂.mp (ht hp)
    exact Set.mem_iUnion.mpr ⟨e ⟨q, hqt⟩, by simpa [ctr, rad, Bopen] using hpq⟩
  -- Cover compact `(⋃ j, closedBox j) \ W` by finitely many boxes disjoint from `closedBall2 R`!
  let Kbig : Set (ℝ × ℝ) := ⋃ j : Fin M,
    Icc ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ Icc ((ctr j).2 - rad j) ((ctr j).2 + rad j)
  have hKdiff_cpt : IsCompact (Kbig \ W) :=
    (isCompact_iUnion fun _ => isCompact_Icc.prod isCompact_Icc).diff hWo
  have hex_ext : ∀ p : ↑(Kbig \ W), ∃ rp : ℝ, 0 < rp ∧
      Disjoint (Ioo (p.1.1 - rp) (p.1.1 + rp) ×ˢ Ioo (p.1.2 - rp) (p.1.2 + rp)) (closedBall2 R) := fun p => by
    have hnot : p.1 ∉ closedBall2 R := fun hk => p.2.2 (hKW hk)
    obtain ⟨δ, hδ, hδs⟩ := Metric.isOpen_iff.mp (isClosed_closedBall2 R).isOpen_compl p.1 hnot
    refine ⟨δ / 2, by linarith, Set.disjoint_left.mpr fun q hq hk => hδs ?_ hk⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have h1 : |q.1 - p.1.1| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [hq.1.1], by linarith only [hq.1.2]⟩
    have h2 : |q.2 - p.1.2| ≤ δ / 2 := abs_le.mpr ⟨by linarith only [hq.2.1], by linarith only [hq.2.2]⟩
    exact ⟨by rw [Real.dist_eq]; linarith only [h1, hδ],
           by rw [Real.dist_eq]; linarith only [h2, hδ]⟩
  choose re hre_pos hre_disj using hex_ext
  obtain ⟨te, hte⟩ := hKdiff_cpt.elim_finite_subcover
    (fun p : ↑(Kbig \ W) => Ioo (p.1.1 - re p) (p.1.1 + re p) ×ˢ Ioo (p.1.2 - re p) (p.1.2 + re p))
    (fun _ => isOpen_Ioo.prod isOpen_Ioo)
    (fun p hp => Set.mem_iUnion.mpr ⟨⟨p, hp⟩, ⟨⟨by linarith [hre_pos ⟨p, hp⟩], by linarith [hre_pos ⟨p, hp⟩]⟩,
      ⟨by linarith [hre_pos ⟨p, hp⟩], by linarith [hre_pos ⟨p, hp⟩]⟩⟩⟩)
  let S_in : ℝ × ℝ → ℝ := fun p => ∑ j : Fin M, boxBump (ctr j) (rad j) p
  let S_ext : ℝ × ℝ → ℝ := fun p => ∑ q ∈ te, boxBump q.1 (re q) p
  let S_tot : ℝ × ℝ → ℝ := fun p => S_in p + S_ext p
  let W_tot : Set (ℝ × ℝ) := {p | 0 < S_tot p}
  have hS_tot_cd : ContDiff ℝ (⊤ : ℕ∞) S_tot :=
    (ContDiff.sum fun j _ => boxBump_contDiff (ctr j) (rad j)).add (ContDiff.sum fun q _ => boxBump_contDiff q.1 (re q))
  have hW_tot_open : IsOpen W_tot := isOpen_lt continuous_const hS_tot_cd.continuous
  have hKbig_sub : Kbig ⊆ W_tot := fun p hp => by
    change 0 < S_in p + S_ext p
    by_cases hpW : p ∈ W
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpW
      have h1 : 0 < S_in p := lt_of_lt_of_le ((boxBump_pos (ctr j) (hr_pos _) p).mpr hj)
        (Finset.single_le_sum (fun i _ => boxBump_nonneg _ _ _) (Finset.mem_univ j))
      have h2 : 0 ≤ S_ext p := Finset.sum_nonneg fun q _ => boxBump_nonneg _ _ _
      linarith only [h1, h2]
    · obtain ⟨q, hqt, hpq⟩ := Set.mem_iUnion₂.mp (hte ⟨hp, hpW⟩)
      have h1 : 0 ≤ S_in p := Finset.sum_nonneg fun i _ => boxBump_nonneg _ _ _
      have h2 : 0 < S_ext p := lt_of_lt_of_le ((boxBump_pos q.1 (hre_pos q) p).mpr hpq)
        (Finset.single_le_sum (fun i _ => boxBump_nonneg _ _ _) hqt)
      linarith only [h1, h2]
  have hS_ext_zero : ∀ p ∈ closedBall2 R, S_ext p = 0 := fun p hp =>
    Finset.sum_eq_zero fun q _ => le_antisymm
      (le_of_not_gt fun hpos => Set.disjoint_left.mp (hre_disj q) ((boxBump_pos q.1 (hre_pos q) p).mp hpos) hp)
      (boxBump_nonneg _ _ _)
  let ρg : Fin M → ℝ × ℝ → ℝ := fun j p => if p ∈ W_tot then boxBump (ctr j) (rad j) p / S_tot p else 0
  have hρg_supp : ∀ j p, p ∉ Ioo ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ
      Ioo ((ctr j).2 - rad j) ((ctr j).2 + rad j) → ρg j p = 0 := fun j p hp => by
    dsimp [ρg]; split_ifs with hw
    · have hz : boxBump (ctr j) (rad j) p = 0 := le_antisymm
        (le_of_not_gt fun hpos => hp ((boxBump_pos (ctr j) (hr_pos _) p).mp hpos)) (boxBump_nonneg _ _ _)
      rw [hz, zero_div]
    · rfl
  have hρg_cd : ∀ j : Fin M, ContDiff ℝ 1 (ρg j) := fun j =>
    contDiff_iff_contDiffAt.mpr fun p => by
      by_cases hpW : p ∈ W_tot
      · exact (((boxBump_contDiff (ctr j) (rad j)).contDiffAt.div hS_tot_cd.contDiffAt hpW.ne').of_le (by norm_num)).congr_of_eventuallyEq
          (by filter_upwards [hW_tot_open.mem_nhds hpW] with q hq; dsimp [ρg]; exact ite_eq_left hq)
      · have hnotK : p ∉ Kbig := fun hk => hpW (hKbig_sub hk)
        have hnotB : p ∉ Icc ((ctr j).1 - rad j) ((ctr j).1 + rad j) ×ˢ
            Icc ((ctr j).2 - rad j) ((ctr j).2 + rad j) := fun hb => hnotK (Set.mem_iUnion.mpr ⟨j, hb⟩)
        exact contDiffAt_const.congr_of_eventuallyEq
          (by filter_upwards [(isClosed_Icc.prod isClosed_Icc).isOpen_compl.mem_nhds hnotB] with q hq
              exact hρg_supp j q fun hb => hq ⟨Ioo_subset_Icc_self hb.1, Ioo_subset_Icc_self hb.2⟩)
  have hρ_sum : ∀ p ∈ closedBall2 R, ∑ j : Fin M, ρg j p = 1 := fun p hp => by
    have hpW : p ∈ W_tot := hKbig_sub (by
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hKW hp)
      exact Set.mem_iUnion.mpr ⟨j, Ioo_subset_Icc_self hj.1, Ioo_subset_Icc_self hj.2⟩)
    have hse := hS_ext_zero p hp
    have : ∑ j : Fin M, ρg j p = S_in p / (S_in p + S_ext p) := by
      dsimp [ρg, S_in, S_tot]; simp_rw [ite_eq_left hpW]; rw [← Finset.sum_div]
    rw [this, hse, add_zero]
    exact div_self (by have : 0 < S_in p + S_ext p := hpW; linarith)
  -- Sum over `j : Fin M` using `∑ ρg j = 1` on `closedBall2 R`!
  have hstep : ∀ j : Fin M,
      ∫ p in sublevel2 g R c, (gradGx (fun q => ρg j q * (F q).2) p - gradGy (fun q => ρg j q * (F q).1) p) =
      ∑ k : Fin m, ∫ s in (0 : ℝ)..L k,
        (ρg j (γ k s) * ((F (γ k s)).1 * (tangG g (γ k s)).1 + (F (γ k s)).2 * (tangG g (γ k s)).2)) := by
    intro j
    have hGj_cd : ContDiff ℝ 1 (fun q => (ρg j q * (F q).1, ρg j q * (F q).2)) :=
      ((hρg_cd j).mul (contDiff_fst.comp hF)).prodMk ((hρg_cd j).mul (contDiff_snd.comp hF))
    have := hUeq (e.symm j).1 (fun q => (ρg j q * (F q).1, ρg j q * (F q).2)) hGj_cd
      ⟨(ctr j).1 - rad j, (ctr j).1 + rad j, (ctr j).2 - rad j, (ctr j).2 + rad j,
        by linarith [hr_pos (e.symm j).1], by linarith [hr_pos (e.symm j).1],
        hr_sub (e.symm j).1,
        fun p hp => by simp [hρg_supp j p hp]⟩
    convert this using 1
    exact Finset.sum_congr rfl fun k _ => intervalIntegral.integral_congr fun s _ => by ring
  have hsum_eq := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hstep j
  rw [Finset.sum_comm] at hsum_eq
  have hRHS_sum : ∀ k : Fin m, ∑ j : Fin M, ∫ s in (0 : ℝ)..L k,
      (ρg j (γ k s) * ((F (γ k s)).1 * (tangG g (γ k s)).1 + (F (γ k s)).2 * (tangG g (γ k s)).2)) =
      ∫ s in (0 : ℝ)..L k, ((F (γ k s)).1 * (tangG g (γ k s)).1 + (F (γ k s)).2 * (tangG g (γ k s)).2) := by
    intro k
    have htk_cont : Continuous (fun s => tangG g (γ k s)) := by
      have : (fun s => tangG g (γ k s)) = deriv (γ k) := funext fun s => (hγ_der k s).deriv.symm
      rw [this]; exact (hγ_cd k).continuous_deriv (by norm_num)
    simp_rw [intervalIntegral.integral_of_le (hL k).le]
    have hi_k : ∀ j : Fin M, Integrable
        (fun s => ρg j (γ k s) * ((F (γ k s)).1 * (tangG g (γ k s)).1 + (F (γ k s)).2 * (tangG g (γ k s)).2))
        (volume.restrict (Ioc 0 (L k))) := fun j =>
      (((hρg_cd j).continuous.comp (hγ_cd k).continuous).mul
        ((((contDiff_fst.comp hF).continuous.comp (hγ_cd k).continuous).mul (continuous_fst.comp htk_cont)).add
         (((contDiff_snd.comp hF).continuous.comp (hγ_cd k).continuous).mul (continuous_snd.comp htk_cont)))).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [← integral_finset_sum_fin _ hi_k]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [← Finset.sum_mul, hρ_sum (γ k s) (show (γ k s).1 ^ 2 + (γ k s).2 ^ 2 ≤ R ^ 2 from le_of_lt (hγ_mem k s).1), one_mul]
  simp_rw [hRHS_sum] at hsum_eq
  have hi_l : ∀ j : Fin M, Integrable
      (fun p => gradGx (fun q => ρg j q * (F q).2) p - gradGy (fun q => ρg j q * (F q).1) p)
      (volume.restrict (sublevel2 g R c)) := fun j =>
    (((continuous_gradGx_of_c1 ((hρg_cd j).mul (contDiff_snd.comp hF))).sub
      (continuous_gradGy_of_c1 ((hρg_cd j).mul (contDiff_fst.comp hF)))).continuousOn.integrableOn_compact
      (isCompact_closedBall2 R)).mono_set fun p (hp : p ∈ sublevel2 g R c) =>
        show p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 from le_of_lt hp.1
  rw [← hsum_eq, ← integral_finset_sum_fin _ hi_l]
  refine setIntegral_congr_fun ((isOpen_ball2 R).inter (isOpen_lt hg.continuous continuous_const)).measurableSet fun p hp => ?_
  have h1_ev : (fun q => ∑ j : Fin M, ρg j q * (F q).2) =ᶠ[nhds p] fun q => (F q).2 := by
    filter_upwards [(isOpen_ball2 R).mem_nhds hp.1] with q hq
    rw [← Finset.sum_mul, hρ_sum q (show q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 from le_of_lt hq), one_mul]
  have h2_ev : (fun q => ∑ j : Fin M, ρg j q * (F q).1) =ᶠ[nhds p] fun q => (F q).1 := by
    filter_upwards [(isOpen_ball2 R).mem_nhds hp.1] with q hq
    rw [← Finset.sum_mul, hρ_sum q (show q.1 ^ 2 + q.2 ^ 2 ≤ R ^ 2 from le_of_lt hq), one_mul]
  have hx_sum : ∑ j : Fin M, gradGx (fun q => ρg j q * (F q).2) p = gradGx (fun q => (F q).2) p :=
    gradG_sum_eq Finset.univ (fun j q => ρg j q * (F q).2) (fun q => (F q).2)
      (fun j _ => ((hρg_cd j).mul (contDiff_snd.comp hF)).differentiable one_ne_zero p) h1_ev (1, 0)
  have hy_sum : ∑ j : Fin M, gradGy (fun q => ρg j q * (F q).1) p = gradGy (fun q => (F q).1) p :=
    gradG_sum_eq Finset.univ (fun j q => ρg j q * (F q).1) (fun q => (F q).1)
      (fun j _ => ((hρg_cd j).mul (contDiff_fst.comp hF)).differentiable one_ne_zero p) h2_ev (0, 1)
  rw [Finset.sum_sub_distrib, hx_sum, hy_sum]

end GeoSmoothTypeOne
