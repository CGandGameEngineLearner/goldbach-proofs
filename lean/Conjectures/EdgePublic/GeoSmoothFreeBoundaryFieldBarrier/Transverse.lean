import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Transverse

/-- Linear determinant of `fderiv ℝ P z : ℂ →L[ℝ] ℂ` in the `(1, I)` basis. -/
noncomputable def jacDet (P : ℂ → ℂ) (z : ℂ) : ℝ :=
  let u := fderiv ℝ P z 1
  let v := fderiv ℝ P z Complex.I
  u.re * v.im - u.im * v.re

lemma fderiv_apply_eq (L : ℂ →L[ℝ] ℂ) (w : ℂ) :
    L w = w.re • L 1 + w.im • L Complex.I := by
  have hw : w = w.re • (1 : ℂ) + w.im • Complex.I := by
    apply Complex.ext <;> simp
  conv_lhs => rw [hw]
  rw [map_add, map_smul, map_smul]

lemma jacDet_ne_zero_iff_bijective (L : ℂ →L[ℝ] ℂ) :
    ((L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re ≠ 0) ↔ Function.Bijective L := by
  set a := (L 1).re; set b := (L Complex.I).re
  set c := (L 1).im; set d := (L Complex.I).im
  have heq : ∀ w : ℂ, L w = ⟨a * w.re + b * w.im, c * w.re + d * w.im⟩ := fun w => by
    rw [fderiv_apply_eq]; apply Complex.ext <;> simp [a, b, c, d] <;> ring
  constructor
  · intro hdet
    constructor
    · intro w₁ w₂ h
      have h1 := congrArg Complex.re h
      have h2 := congrArg Complex.im h
      rw [heq, heq] at h1 h2; dsimp at h1 h2
      apply Complex.ext
      · have he : (a * d - c * b) * (w₁.re - w₂.re) =
            d * ((a * w₁.re + b * w₁.im) - (a * w₂.re + b * w₂.im)) -
            b * ((c * w₁.re + d * w₁.im) - (c * w₂.re + d * w₂.im)) := by ring
        rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, sub_self] at he
        have := (mul_eq_zero.mp he).resolve_left hdet; linarith
      · have he : (a * d - c * b) * (w₁.im - w₂.im) =
            a * ((c * w₁.re + d * w₁.im) - (c * w₂.re + d * w₂.im)) -
            c * ((a * w₁.re + b * w₁.im) - (a * w₂.re + b * w₂.im)) := by ring
        rw [h1, h2, sub_self, sub_self, mul_zero, mul_zero, sub_self] at he
        have := (mul_eq_zero.mp he).resolve_left hdet; linarith
    · intro y
      let det := a * d - c * b
      refine ⟨⟨(d * y.re - b * y.im) / det, (-c * y.re + a * y.im) / det⟩, ?_⟩
      rw [heq]; apply Complex.ext <;> dsimp
      · change a * ((d * y.re - b * y.im) / det) + b * ((-c * y.re + a * y.im) / det) = y.re
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
        have h' : a * (d * y.re - b * y.im) + b * (-c * y.re + a * y.im) = det * y.re := by dsimp [det]; ring
        rw [h', mul_div_cancel_left₀ y.re hdet]
      · change c * ((d * y.re - b * y.im) / det) + d * ((-c * y.re + a * y.im) / det) = y.im
        rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
        have h' : c * (d * y.re - b * y.im) + d * (-c * y.re + a * y.im) = det * y.im := by dsimp [det]; ring
        rw [h', mul_div_cancel_left₀ y.im hdet]
  · intro ⟨hinj, _⟩ hdet
    by_cases h1 : a = 0 ∧ c = 0
    · have := hinj (show L 1 = L 0 by rw [heq, heq]; apply Complex.ext <;> simp [h1.1, h1.2])
      norm_num at this
    · have : L ⟨-b, a⟩ = L 0 ∧ L ⟨-d, c⟩ = L 0 := by
        constructor <;> (rw [heq, heq]; apply Complex.ext <;> dsimp <;> linarith [hdet])
      have hzero1 := hinj this.1
      have hzero2 := hinj this.2
      have hb0 : b = 0 := by have := congrArg Complex.re hzero1; dsimp at this; linarith
      have ha0 : a = 0 := by have := congrArg Complex.im hzero1; dsimp at this; linarith
      have hc0 : c = 0 := by have := congrArg Complex.im hzero2; dsimp at this; linarith
      exact h1 ⟨ha0, hc0⟩

lemma volume_rot_rect (p u : ℂ) (hu : ‖u‖ = 1) (A B : ℝ) (hA : 0 ≤ A) (_hB : 0 ≤ B) :
    volume {w : ℂ | |((w - p) * starRingEnd ℂ u).re| ≤ A ∧
                    |((w - p) * starRingEnd ℂ u).im| ≤ B} ≤
      ENNReal.ofReal (4 * A * B) := by
  let R : ℂ →ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => z * starRingEnd ℂ u
      map_add' := fun x y => by ring
      map_smul' := fun t x => by simp [Complex.real_smul]; ring
      norm_map' := fun z => by simp [hu] }
  let T : ℂ ≃ₗᵢ[ℝ] ℂ := R.toLinearIsometryEquiv rfl
  have hS_eq : {w : ℂ | |((w - p) * starRingEnd ℂ u).re| ≤ A ∧
                        |((w - p) * starRingEnd ℂ u).im| ≤ B} =
      (fun w => Complex.measurableEquivRealProd (T (w - p))) ⁻¹' (Set.Icc (-A) A ×ˢ Set.Icc (-B) B) := by
    ext w; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_Icc, abs_le, T, R]; rfl
  rw [hS_eq]
  have hmp1 : MeasurePreserving (fun w : ℂ => w - p) volume volume :=
    measurePreserving_sub_right volume p
  have hmp2 : MeasurePreserving T volume volume := T.measurePreserving
  have hmp3 : MeasurePreserving Complex.measurableEquivRealProd volume volume :=
    Complex.volume_preserving_equiv_real_prod
  have hmp : MeasurePreserving (fun w => Complex.measurableEquivRealProd (T (w - p))) volume volume :=
    (hmp3.comp hmp2).comp hmp1
  rw [hmp.measure_preimage (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet]
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  rw [← ENNReal.ofReal_mul (by linarith)]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Elementary 2D Sard theorem: critical values of a `C²` map `P : ℂ → ℂ` on a compact set have
    Lebesgue measure zero. -/
lemma volume_critical_values_zero {K : Set ℂ} (hK : IsCompact K)
    {P : ℂ → ℂ} (hP : ContDiff ℝ smTop P) :
    volume (P '' {z ∈ K | jacDet P z = 0}) = 0 := by
  set Crit := {z ∈ K | jacDet P z = 0}
  have hK1 : IsCompact (Metric.cthickening 1 K) := hK.cthickening
  have hP1 : ContDiff ℝ 1 P := hP.of_le one_le_smTop
  have hDf_cd : ContDiff ℝ 1 (fderiv ℝ P) := by
    have hsm : (1 : WithTop ℕ∞) + 1 ≤ smTop := two_le_smTop
    exact hP.fderiv_right hsm
  obtain ⟨M0, hM0⟩ := hK1.exists_bound_of_continuousOn hDf_cd.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hK1.exists_bound_of_continuousOn
    ((hDf_cd.fderiv_right (show (0 : WithTop ℕ∞) + 1 ≤ 1 by norm_num)).continuous.continuousOn)
  set M := max (max M0 M1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hDf_bd : ∀ z ∈ Metric.cthickening 1 K, ‖fderiv ℝ P z‖ ≤ M := fun z hz =>
    (hM0 z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hD2f_bd : ∀ z ∈ Metric.cthickening 1 K, ‖fderiv ℝ (fderiv ℝ P) z‖ ≤ M := fun z hz =>
    (hM1 z hz).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK_box : ∀ z ∈ K, z.re ∈ Set.Icc (-R) R ∧ z.im ∈ Set.Icc (-R) R := fun z hz => by
    have hzR : ‖z‖ ≤ R := (by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hz : ‖z‖ ≤ R0).trans (le_max_left R0 1)
    exact ⟨abs_le.mp ((Complex.abs_re_le_norm z).trans hzR),
           abs_le.mp ((Complex.abs_im_le_norm z).trans hzR)⟩
  suffices hbound : ∀ N : ℕ, 1 ≤ N → 4 * R ≤ N →
      volume (P '' Crit) ≤ ENNReal.ofReal (2048 * M ^ 2 * R ^ 3 / (N : ℝ)) by
    have htend : Tendsto (fun N : ℕ => ENNReal.ofReal (2048 * M ^ 2 * R ^ 3 / (N : ℝ))) atTop (nhds 0) := by
      have h0 : Tendsto (fun N : ℕ => 2048 * M ^ 2 * R ^ 3 / (N : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ENNReal.tendsto_ofReal h0
    refine le_antisymm ?_ bot_le
    refine ge_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop (max 1 (Nat.ceil (4 * R)))] with N hN
    exact hbound N (le_trans (le_max_left _ _) hN)
      ((Nat.le_ceil (4 * R)).trans (by exact_mod_cast le_trans (le_max_right _ _) hN))
  intro N hN1 hRN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  set δ := 2 * R / (N : ℝ)
  have hδ_pos : 0 < δ := div_pos (by linarith) hNpos
  have hδ_le1 : δ ≤ 1 / 2 := by
    rw [show δ = 2 * R / (N : ℝ) from rfl, div_le_iff₀ hNpos]; linarith
  let cell (p : Fin N × Fin N) : Set ℂ :=
    {w : ℂ | -R + (p.1.1 : ℝ) * δ ≤ w.re ∧ w.re ≤ -R + ((p.1.1 : ℝ) + 1) * δ ∧
             -R + (p.2.1 : ℝ) * δ ≤ w.im ∧ w.im ≤ -R + ((p.2.1 : ℝ) + 1) * δ}
  have hcov : Crit ⊆ ⋃ p : Fin N × Fin N, Crit ∩ cell p := fun z hz => by
    have ⟨hre, him⟩ := hK_box z hz.1
    have hidx : ∀ t : ℝ, t ∈ Set.Icc (-R) R →
        ∃ i : Fin N, -R + (i.1 : ℝ) * δ ≤ t ∧ t ≤ -R + ((i.1 : ℝ) + 1) * δ := fun t ⟨ht1, ht2⟩ => by
      let k := min (N - 1) (Nat.floor ((t + R) / δ))
      refine ⟨⟨k, by omega⟩, ?_, ?_⟩
      · have hk_le : (k : ℝ) ≤ (t + R) / δ :=
          (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (div_nonneg (by linarith) hδ_pos.le))
        have := (le_div_iff₀ hδ_pos).mp hk_le
        linarith
      · by_cases hmin : Nat.floor ((t + R) / δ) ≤ N - 1
        · have hk_eq : k = Nat.floor ((t + R) / δ) := min_eq_right hmin
          have := Nat.lt_floor_add_one ((t + R) / δ)
          rw [← hk_eq] at this
          have := (div_lt_iff₀ hδ_pos).mp this
          linarith
        · have hk_eq : k = N - 1 := min_eq_left (by omega)
          have hk1 : (k : ℝ) + 1 = (N : ℝ) := by
            rw [hk_eq, Nat.cast_sub hN1]; simp
          rw [hk1, show (N : ℝ) * δ = 2 * R by dsimp [δ]; field_simp [hNpos.ne']]
          linarith
    obtain ⟨i, hi⟩ := hidx z.re hre
    obtain ⟨j, hj⟩ := hidx z.im him
    exact Set.mem_iUnion.mpr ⟨(i, j), hz, hi.1, hi.2, hj.1, hj.2⟩
  have hcell_vol : ∀ p : Fin N × Fin N,
      volume (P '' (Crit ∩ cell p)) ≤ ENNReal.ofReal (256 * M ^ 2 * δ ^ 3) := fun p => by
    by_cases hempty : (Crit ∩ cell p).Nonempty
    · obtain ⟨z0, hz0_crit, hz0_cell⟩ := hempty
      have hdiam : ∀ w ∈ cell p, ‖w - z0‖ ≤ 2 * δ := fun w hw => by
        have hre : |(w - z0).re| ≤ δ := abs_le.mpr ⟨by simp only [Complex.sub_re]; linarith [hw.1, hz0_cell.2.1],
          by simp only [Complex.sub_re]; linarith [hw.2.1, hz0_cell.1]⟩
        have him : |(w - z0).im| ≤ δ := abs_le.mpr ⟨by simp only [Complex.sub_im]; linarith [hw.2.2.1, hz0_cell.2.2.2],
          by simp only [Complex.sub_im]; linarith [hw.2.2.2, hz0_cell.2.2.1]⟩
        calc ‖w - z0‖ ≤ |(w - z0).re| + |(w - z0).im| := Complex.norm_le_abs_re_add_abs_im (w - z0)
          _ ≤ 2 * δ := by linarith
      have hball_sub : Metric.closedBall z0 (2 * δ) ⊆ Metric.cthickening 1 K := fun w hw => by
        have hw' : w ∈ Metric.closedBall z0 1 := by
          have h := Metric.mem_closedBall.mp hw
          exact Metric.mem_closedBall.mpr (h.trans (by linarith [hδ_le1]))
        exact Metric.closedBall_subset_cthickening hz0_crit.1 1 hw'
      -- Pick a unit vector u in whose real direction image of fderiv ℝ P z0 lies
      obtain ⟨u, hu_norm, hu_ortho⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧
          ∀ v : ℂ, ((fderiv ℝ P z0 v) * starRingEnd ℂ u).im = 0 := by
        set L := fderiv ℝ P z0
        by_cases h1 : L 1 = 0
        · by_cases h2 : L Complex.I = 0
          · refine ⟨1, by simp, fun v => by rw [fderiv_apply_eq, h1, h2]; simp⟩
          · refine ⟨L Complex.I / (‖L Complex.I‖ : ℂ), ?_, fun v => ?_⟩
            · simp [norm_ne_zero_iff.mpr h2]
            · rw [fderiv_apply_eq, h1, smul_zero, zero_add]
              have hprod_eq : v.im • L Complex.I * starRingEnd ℂ (L Complex.I / (‖L Complex.I‖ : ℂ)) =
                  (((v.im * Complex.normSq (L Complex.I) / ‖L Complex.I‖ : ℝ) : ℂ)) := by
                rw [map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.real_smul,
                  mul_assoc, Complex.mul_conj]
                push_cast; ring
              rw [hprod_eq]; exact Complex.ofReal_im _
        · refine ⟨L 1 / (‖L 1‖ : ℂ), ?_, fun v => ?_⟩
          · simp [norm_ne_zero_iff.mpr h1]
          · have hdet0 : (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re = 0 := hz0_crit.2
            rw [fderiv_apply_eq, map_div₀, Complex.conj_ofReal, mul_div_assoc', Complex.div_ofReal_im]
            have hnum : ((v.re • L 1 + v.im • L Complex.I) * starRingEnd ℂ (L 1)).im = 0 := by
              rw [add_mul, Complex.add_im]
              simp only [Complex.real_smul, Complex.mul_im, Complex.mul_re,
                Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
              ring_nf; linear_combination v.im * hdet0
            rw [hnum, zero_div]
      -- Bound Taylor remainder on `cell p`
      have hrem : ∀ w ∈ cell p, ‖P w - P z0 - fderiv ℝ P z0 (w - z0)‖ ≤ 4 * M * δ ^ 2 := fun w hw => by
        let g : ℂ → ℂ := fun z => P z - fderiv ℝ P z0 z
        have hg_d : ∀ z ∈ Metric.closedBall z0 (2 * δ),
            HasFDerivAt g (fderiv ℝ P z - fderiv ℝ P z0) z := fun z _ =>
          (hP1.differentiable one_ne_zero z).hasFDerivAt.sub (fderiv ℝ P z0).hasFDerivAt
        have hg_bd : ∀ z ∈ Metric.closedBall z0 (2 * δ),
            ‖fderiv ℝ P z - fderiv ℝ P z0‖ ≤ 2 * M * δ := fun z hz => by
          have hz_le : ‖z - z0‖ ≤ 2 * δ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
          have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fderiv ℝ P)
            (fun y _ => (hDf_cd.differentiable one_ne_zero y))
            (fun y hy => hD2f_bd y (hball_sub hy))
            (convex_closedBall z0 (2 * δ)) (Metric.mem_closedBall_self (by linarith)) hz
          exact h1.trans (by rw [mul_comm M]; exact (mul_le_mul_of_nonneg_right hz_le hM_pos.le).trans_eq (by ring))
        have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (f := g)
          (fun z hz => (hg_d z hz).differentiableAt)
          (fun z hz => by rw [(hg_d z hz).fderiv]; exact hg_bd z hz)
          (convex_closedBall z0 (2 * δ)) (Metric.mem_closedBall_self (by linarith))
          (by simpa [Metric.mem_closedBall, dist_eq_norm] using hdiam w hw)
        have hgeq : g w - g z0 = P w - P z0 - fderiv ℝ P z0 (w - z0) := by
          simp only [g, map_sub]; ring
        rw [hgeq] at hmv
        exact hmv.trans (by
          have := mul_le_mul_of_nonneg_left (hdiam w hw) (by positivity : 0 ≤ 2 * M * δ)
          linarith)
      have hsub_rect : P '' (Crit ∩ cell p) ⊆
          {y : ℂ | |((y - P z0) * starRingEnd ℂ u).re| ≤ 8 * M * δ ∧
                   |((y - P z0) * starRingEnd ℂ u).im| ≤ 4 * M * δ ^ 2} := by
        rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
        change |((P w - P z0) * starRingEnd ℂ u).re| ≤ 8 * M * δ ∧
               |((P w - P z0) * starRingEnd ℂ u).im| ≤ 4 * M * δ ^ 2
        have hsplit : P w - P z0 = fderiv ℝ P z0 (w - z0) + (P w - P z0 - fderiv ℝ P z0 (w - z0)) := by ring
        rw [hsplit, add_mul, Complex.add_re, Complex.add_im, hu_ortho (w - z0), zero_add]
        have hr := hrem w hw
        have hr_norm : ‖(P w - P z0 - fderiv ℝ P z0 (w - z0)) * starRingEnd ℂ u‖ ≤ 4 * M * δ ^ 2 := by
          simpa [hu_norm] using hr
        constructor
        · have hl_norm : ‖fderiv ℝ P z0 (w - z0) * starRingEnd ℂ u‖ ≤ 2 * M * δ := by
            simp only [norm_mul, Complex.norm_conj, hu_norm, mul_one]
            calc ‖fderiv ℝ P z0 (w - z0)‖ ≤ ‖fderiv ℝ P z0‖ * ‖w - z0‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ M * (2 * δ) := mul_le_mul (hDf_bd z0 (hball_sub (Metric.mem_closedBall_self (by linarith))))
                  (hdiam w hw) (norm_nonneg _) hM_pos.le
              _ = 2 * M * δ := by ring
          exact (abs_add_le _ _).trans (by
            have h1 := (Complex.abs_re_le_norm _).trans hl_norm
            have h2 := (Complex.abs_re_le_norm _).trans hr_norm
            have hδ2 : δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hδ_le1]
            nlinarith [hM_pos, hδ_pos, hδ2])
        · exact (Complex.abs_im_le_norm _).trans hr_norm
      refine (measure_mono hsub_rect).trans ((volume_rot_rect (P z0) u hu_norm (8 * M * δ) (4 * M * δ ^ 2)
        (by positivity) (by positivity)).trans (ENNReal.ofReal_le_ofReal (by
          have hnn : 0 ≤ M ^ 2 * δ ^ 3 := by positivity
          linarith)))
    · rw [Set.not_nonempty_iff_eq_empty.mp hempty, Set.image_empty, measure_empty]; exact bot_le
  calc volume (P '' Crit)
      ≤ volume (⋃ p : Fin N × Fin N, P '' (Crit ∩ cell p)) := by
          refine measure_mono ?_
          rw [← Set.image_iUnion]; exact Set.image_mono hcov
    _ ≤ ∑ p : Fin N × Fin N, volume (P '' (Crit ∩ cell p)) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _p : Fin N × Fin N, ENNReal.ofReal (256 * M ^ 2 * δ ^ 3) := Finset.sum_le_sum fun p _ => hcell_vol p
    _ = ENNReal.ofReal ((N : ℝ) ^ 2 * (256 * M ^ 2 * δ ^ 3)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; push_cast; ring
    _ ≤ ENNReal.ofReal (2048 * M ^ 2 * R ^ 3 / (N : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
          dsimp [δ]; field_simp [hNpos.ne']; ring

end Transverse
end GeoFreeBdy
