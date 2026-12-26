import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part004
import Conjectures.Erdos.P99.Part021
import Conjectures.Erdos.P99.Part024
import Conjectures.Erdos.P99.Part027

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Dens.WeakDeriv
open MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff
namespace E99Hoop.Dens
lemma exists_bump_line {K U : Set ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ HasCompactSupport φ ∧ (∀ z ∉ U, φ z = 0) ∧ (∀ z, 0 ≤ φ z) ∧ (∀ z, φ z ≤ 1) ∧ ∀ z ∈ K, φ z = 1 := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  obtain ⟨f, hf0, hf1, hf⟩ := exists_contMDiffMap_zero_one_of_isClosed (n := (1 : ℕ∞)) 𝓘(ℝ, ℝ)
    (isOpen_thickening (δ := δ) (E := K)).isClosed_compl hK.isClosed
    (disjoint_compl_left_iff_subset.2 (self_subset_thickening hδ K))
  have h0 : ∀ z ∉ cthickening δ K, f z = 0 := fun z hz => hf0 fun h => hz (thickening_subset_cthickening _ _ h)
  have hs : tsupport f ⊆ cthickening δ K := closure_minimal (fun z hz => by_contra fun h => hz (h0 z h)) isClosed_cthickening
  exact ⟨f, f.contMDiff.contDiff, hK.cthickening.of_isClosed_subset (isClosed_tsupport f) hs, fun z hz => h0 z fun h => hz (hδU h),
    fun z => (hf z).1, fun z => (hf z).2, fun z hz => hf1 hz⟩
section line
variable {Λ : NNReal} {w : ℝ → ℝ}
lemma integral_deriv_mul (hw : LipschitzWith Λ w) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∫ t, deriv w t * φ t = ∫ t, (-deriv φ t) * w t := by
  obtain ⟨D, hD⟩ := hφ.lipschitzWith_of_hasCompactSupport hφc (by norm_num)
  have h := LipschitzWith.integral_lineDeriv_mul_eq (μ := (volume : Measure ℝ)) hw hD hφc 1
  have h1 : ∫ t, deriv w t * φ t = ∫ t, lineDeriv ℝ w t 1 * φ t := by
    refine integral_congr_ae ?_
    filter_upwards [hw.ae_differentiableAt] with t ht
    rw [ht.lineDeriv_eq_fderiv, fderiv_apply_one_eq_deriv]
  rw [h1, h]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  rw [(hφ.differentiable (by norm_num) t).lineDeriv_eq_fderiv, map_neg, fderiv_apply_one_eq_deriv]
lemma integral_deriv_near (hw : LipschitzWith Λ w) {F K U : Set ℝ} (hK : MeasurableSet K) (hF : MeasurableSet F) (hU : MeasurableSet U)
    (hFK : F ⊆ K) (hKU : K ⊆ U) (hUf : volume U ≠ ⊤) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφU : ∀ z ∉ U, φ z = 0)
    (h0 : ∀ z, 0 ≤ φ z) (h1 : ∀ z, φ z ≤ 1) (hφF : ∀ z ∈ F, φ z = 1) :
    |(∫ t in K, deriv w t) - ∫ t, deriv w t * φ t| ≤ Λ * volume.real (U \ F) := by
  have hd : ∀ t, ‖deriv w t‖ ≤ Λ := fun t => norm_deriv_le_of_lipschitz hw
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  have hdm : AEStronglyMeasurable (deriv w) volume := (measurable_deriv w).aestronglyMeasurable
  have hUi : Integrable (U.indicator fun _ => (Λ : ℝ)) volume := (integrable_indicator_iff hU).2 (integrableOn_const hUf)
  have i1 : Integrable (K.indicator (deriv w)) volume := by
    refine hUi.mono' (hdm.indicator hK) (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ K
    · rw [indicator_of_mem ht, indicator_of_mem (hKU ht)]
      exact hd t
    · rw [indicator_of_notMem ht, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
  have i2 : Integrable (fun t => deriv w t * φ t) volume := by
    refine hUi.mono' (hdm.mul hφ.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
    by_cases ht : t ∈ U
    · rw [indicator_of_mem ht, norm_mul, Real.norm_of_nonneg (h0 t)]
      exact (mul_le_mul (hd t) (h1 t) (h0 t) hΛ).trans_eq (mul_one _)
    · rw [hφU t ht, mul_zero, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
  have hUF : volume (U \ F) ≠ ⊤ := ((measure_mono sdiff_subset).trans_lt hUf.lt_top).ne
  have i3 : Integrable ((U \ F).indicator fun _ => (Λ : ℝ)) volume := (integrable_indicator_iff (hU.diff hF)).2 (integrableOn_const hUF)
  rw [← integral_indicator hK, ← integral_sub i1 i2, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i3 (ae_of_all _ fun t => ?_)).trans (le_of_eq ?_)
  · by_cases ht : t ∈ F
    · rw [indicator_of_mem (hFK ht), hφF t ht, mul_one, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
    by_cases htU : t ∈ U
    · rw [indicator_of_mem (show t ∈ U \ F from ⟨htU, ht⟩)]
      have h2 : K.indicator (deriv w) t - deriv w t * φ t = deriv w t * (K.indicator (fun _ => (1 : ℝ)) t - φ t) := by
        by_cases htK : t ∈ K
        · rw [indicator_of_mem htK, indicator_of_mem htK]
          ring
        · rw [indicator_of_notMem htK, indicator_of_notMem htK]
          ring
      have h3 : ‖K.indicator (fun _ => (1 : ℝ)) t - φ t‖ ≤ 1 := by
        rw [Real.norm_eq_abs, abs_le]
        by_cases htK : t ∈ K
        · rw [indicator_of_mem htK]
          constructor <;> linarith [h0 t, h1 t]
        · rw [indicator_of_notMem htK]
          constructor <;> linarith [h0 t, h1 t]
      rw [h2, norm_mul]
      exact (mul_le_mul (hd t) h3 (norm_nonneg _) hΛ).trans_eq (mul_one _)
    · rw [indicator_of_notMem (fun h => htU (hKU h)), hφU t htU, mul_zero, sub_self, norm_zero]
      exact indicator_nonneg (fun _ _ => hΛ) t
  · rw [integral_indicator (hU.diff hF), setIntegral_const, smul_eq_mul, mul_comm]
theorem tendsto_setIntegral_deriv {v : ℝ → ℝ} {W : ℕ → ℝ → ℝ} (hW : ∀ n, LipschitzWith Λ (W n)) (hv : LipschitzWith Λ v) {η : ℕ → ℝ}
    (hη : Tendsto η atTop (𝓝 0)) (hWv : ∀ n t, |W n t - v t| ≤ η n) {K : Set ℝ} (hK : MeasurableSet K) (hKf : volume K ≠ ⊤) :
    Tendsto (fun n => ∫ t in K, deriv (W n) t) atTop (𝓝 (∫ t in K, deriv v t)) := by
  have hΛ : (0 : ℝ) ≤ Λ := Λ.2
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  set ε' := ε / (4 * (Λ + 1)) with hε'
  have hε0 : 0 < ε' := by positivity
  have hεne : ENNReal.ofReal (ε' / 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨F, hFK, hFc, hFv⟩ := hK.exists_isCompact_sdiff_lt hKf hεne
  obtain ⟨U, hKU, hUo, hUv⟩ := K.exists_isOpen_lt_add hKf hεne
  have hUf : volume U ≠ ⊤ := (hUv.trans (ENNReal.add_lt_top.2 ⟨hKf.lt_top, ENNReal.ofReal_lt_top⟩)).ne
  have hUF : volume.real (U \ F) ≤ ε' := by
    have h1 : volume.real (U \ K) ≤ ε' / 2 := by
      rw [measureReal_sdiff hKU hK hUf]
      have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hKf, ENNReal.ofReal_ne_top⟩) hUv.le
      rw [ENNReal.toReal_add hKf ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)] at h3
      simp only [measureReal_def]
      linarith
    have h2 : volume.real (K \ F) ≤ ε' / 2 := by
      have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFv.le
      rwa [ENNReal.toReal_ofReal (by linarith)] at h3
    have h3 : U \ F ⊆ (U \ K) ∪ (K \ F) := fun z hz => by
      by_cases h : z ∈ K
      · exact Or.inr ⟨h, hz.2⟩
      · exact Or.inl ⟨hz.1, h⟩
    have h4 : volume ((U \ K) ∪ (K \ F)) ≠ ⊤ :=
      ((measure_mono (union_subset sdiff_subset (sdiff_subset.trans hKU))).trans_lt hUf.lt_top).ne
    exact (measureReal_mono h3 h4).trans ((measureReal_union_le _ _).trans (by linarith))
  obtain ⟨φ, hφ, hφc, hφU, h0, h1, hφF⟩ := exists_bump_line hFc hUo (hFK.trans hKU)
  have hdc : Continuous fun t => -deriv φ t := (hφ.continuous_deriv (by norm_num)).neg
  have hdcs : HasCompactSupport fun t => -deriv φ t := hφc.deriv.comp_left (g := fun x : ℝ => -x) neg_zero
  have hdi : Integrable (fun t => -deriv φ t) volume := hdc.integrable_of_hasCompactSupport hdcs
  set M := ∫ t, ‖-deriv φ t‖ with hM
  have hM0 : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  have hmid : ∀ n, |(∫ t, deriv (W n) t * φ t) - ∫ t, deriv v t * φ t| ≤ η n * M := by
    intro n
    have hi : ∀ {w : ℝ → ℝ}, Continuous w → Integrable (fun t => (-deriv φ t) * w t) volume := fun hw =>
      (hdc.mul hw).integrable_of_hasCompactSupport hdcs.mul_right
    rw [integral_deriv_mul (hW n) hφ hφc, integral_deriv_mul hv hφ hφc, ← integral_sub (hi (hW n).continuous) (hi hv.continuous),
      ← Real.norm_eq_abs, hM, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hdi.norm.const_mul _) (ae_of_all _ fun t => ?_)
    rw [← mul_sub, norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hWv n t) (norm_nonneg _)
  have hηM : Tendsto (fun n => η n * M) atTop (𝓝 0) := by simpa using hη.mul_const M
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hηM.eventually_lt_const (show 0 < ε / 2 by positivity))
  refine ⟨N, fun n hn => ?_⟩
  have a1 := integral_deriv_near (hW n) hK hFc.measurableSet hUo.measurableSet hFK hKU hUf hφ.continuous hφU h0 h1 hφF
  have a2 := integral_deriv_near hv hK hFc.measurableSet hUo.measurableSet hFK hKU hUf hφ.continuous hφU h0 h1 hφF
  have a3 := hmid n
  have a4 := hN n hn
  have a5 : (Λ : ℝ) * volume.real (U \ F) < ε / 4 := by
    refine (mul_le_mul_of_nonneg_left hUF hΛ).trans_lt ?_
    rw [hε', mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  rw [Real.dist_eq]
  rw [abs_le] at a1 a2 a3
  rw [abs_lt]
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
end line
noncomputable def moll (ρ : ContDiffBump (0 : Pl)) (f : Pl → ℝ) (x : Pl) : ℝ := ∫ t, ρ.normed volume t * f (x - t)
section moll
variable (ρ : ContDiffBump (0 : Pl)) {f : Pl → ℝ} {Λ : NNReal}
lemma moll_integrable (hf : Continuous f) (x : Pl) : Integrable (fun t => ρ.normed volume t * f (x - t)) :=
  (ρ.continuous_normed.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport ρ.hasCompactSupport_normed.mul_right
lemma moll_contDiff (hf : Continuous f) : ContDiff ℝ 2 (moll ρ f) := by
  have h1 : HasCompactSupport (ρ.normed (volume : Measure Pl)) := ρ.hasCompactSupport_normed
  have h2 : ContDiff ℝ (2 : ℕ∞) (ρ.normed (volume : Measure Pl)) := ρ.contDiff_normed
  exact h1.contDiff_convolution_left (μ := (volume : Measure Pl)) (ContinuousLinearMap.lsmul ℝ ℝ) h2 hf.locallyIntegrable
lemma moll_sub {f' : Pl → ℝ} (hf : Continuous f) (hf' : Continuous f') (x : Pl) :
    moll ρ f x - moll ρ f' x = moll ρ (fun z => f z - f' z) x := by
  rw [moll, moll, moll, ← integral_sub (moll_integrable ρ hf x) (moll_integrable ρ hf' x)]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  simp only
  ring
lemma moll_le {f' : Pl → ℝ} (hf : Continuous f) (hf' : Continuous f') {x y : Pl} {D : ℝ}
    (h : ∀ t, ‖t‖ ≤ ρ.rOut → |f (x - t) - f' (y - t)| ≤ D) : |moll ρ f x - moll ρ f' y| ≤ D := by
  have hD : ∫ t, ρ.normed volume t * D = D := by rw [integral_mul_const, ρ.integral_normed, one_mul]
  rw [moll, moll, ← integral_sub (moll_integrable ρ hf x) (moll_integrable ρ hf' y), ← Real.norm_eq_abs, ← hD]
  refine norm_integral_le_of_norm_le (ρ.integrable_normed.mul_const D) (ae_of_all _ fun t => ?_)
  rw [← mul_sub, norm_mul, Real.norm_of_nonneg (ρ.nonneg_normed (μ := (volume : Measure Pl)) t)]
  by_cases ht : t ∈ ball (0 : Pl) ρ.rOut
  · exact mul_le_mul_of_nonneg_left (h t (by rw [mem_ball, dist_zero_right] at ht; exact ht.le)) (ρ.nonneg_normed t)
  · have h0 : ρ.normed volume t = 0 := by
      by_contra h1
      have h2 : t ∈ Function.support (ρ.normed volume) := h1
      rw [ρ.support_normed_eq (μ := (volume : Measure Pl))] at h2
      exact ht h2
    rw [h0, zero_mul, zero_mul]
lemma moll_lipschitz (hf : LipschitzWith Λ f) : LipschitzWith Λ (moll ρ f) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.dist_eq]
  refine moll_le ρ hf.continuous hf.continuous fun t _ => ?_
  have := hf.dist_le_mul (x - t) (y - t)
  rwa [dist_sub_right, Real.dist_eq] at this
lemma moll_near (hf : LipschitzWith Λ f) (x : Pl) : |moll ρ f x - f x| ≤ Λ * ρ.rOut := by
  have h1 : moll ρ (fun _ => f x) x = f x := by rw [moll, integral_mul_const, ρ.integral_normed, one_mul]
  conv_lhs => rw [← h1]
  refine moll_le ρ hf.continuous continuous_const fun t ht => ?_
  have h2 := hf.dist_le_mul (x - t) x
  rw [Real.dist_eq, dist_eq_norm, sub_sub_cancel_left, norm_neg] at h2
  exact h2.trans (mul_le_mul_of_nonneg_left ht Λ.2)
end moll
end E99Hoop.Dens
end

section -- E99Hoop.Delaunay.Edge
open scoped EuclideanGeometry
open Real Set
namespace E99Hoop
noncomputable section
theorem TriOf.exists_edge {T : Finset R2d} {a b c x : R2d} (h : TriOf T a b c) (hx : x ∈ convexHull ℝ (T : Set R2d))
    (hi : x ∉ interior (convexHull ℝ (T : Set R2d))) (hc : x ∉ T) :
    ∃ (p q r : R2d) (l : ℝ), TriOf T p q r ∧ 0 < l ∧ l < 1 ∧ x = (1 - l) • p + l • q := by
  have key : ∀ {a b c : R2d}, TriOf T a b c → 0 ≤ ori b c x → 0 ≤ ori c a x → ori a b x = 0 →
      ∃ (p q r : R2d) (l : ℝ), TriOf T p q r ∧ 0 < l ∧ l < 1 ∧ x = (1 - l) • p + l • q := by
    intro a b c h h1 h2 h0
    obtain ⟨hab, -, -⟩ := ne_of_ori_pos h.2
    obtain ⟨m, hm⟩ := exists_param hab h0
    rw [hm, ori_comb2 _ _ _ _ (by ring)] at h1 h2
    rw [ori_rotate, ori_left, mul_zero, add_zero] at h1
    rw [ori_right, ori_rotate', mul_zero, zero_add] at h2
    have m0 : 0 ≤ m := nonneg_of_mul_nonneg_left h2 h.2
    have m1 : 0 ≤ 1 - m := nonneg_of_mul_nonneg_left h1 h.2
    refine ⟨a, b, c, m, h, m0.lt_of_ne ?_, (sub_nonneg.1 m1).lt_of_ne ?_, hm⟩
    · rintro rfl
      exact hc (by rw [hm]; simpa using h.ha)
    · rintro rfl
      exact hc (by rw [hm]; simpa using h.hb)
  obtain ⟨h1, h2, h3⟩ := h.mem_hull.1 hx
  rw [h.mem_int] at hi
  rcases h1.eq_or_lt with k1 | k1
  · exact key h h2 h3 k1.symm
  rcases h2.eq_or_lt with k2 | k2
  · exact key h.rotate h3 h1 k2.symm
  rcases h3.eq_or_lt with k3 | k3
  · exact key h.rotate.rotate h1 h2 k3.symm
  exact absurd ⟨k1, k2, k3⟩ hi
theorem chords_eq {a b p q O O' x : R2d} {r r' m l : ℝ} (hab : a ≠ b) (hpq : p ≠ q) (ha : dist a O = r) (hb : dist b O = r)
    (hp : dist p O' = r') (hq : dist q O' = r') (hpO : r ≤ dist p O) (hqO : r ≤ dist q O) (haO : r' ≤ dist a O') (hbO : r' ≤ dist b O')
    (hm0 : 0 < m) (hm1 : m < 1) (hl0 : 0 < l) (hl1 : l < 1) (hx : x = (1 - m) • a + m • b) (hx' : x = (1 - l) • p + l • q)
    (hpl : ori a b p = 0) (hql : ori a b q = 0) : (p = a ∧ q = b) ∨ (p = b ∧ q = a) := by
  obtain ⟨s, hs⟩ := exists_param hab hpl
  obtain ⟨t, ht⟩ := exists_param hab hql
  have hr : 0 ≤ r := by rw [← ha]; exact dist_nonneg
  have hr' : 0 ≤ r' := by rw [← hp]; exact dist_nonneg
  have hinj : ∀ u v : ℝ, (1 - u) • a + u • b = (1 - v) • a + v • b → u = v := by
    intro u v h
    have h1 : (u - v) • (b - a) = 0 := by
      have : (u - v) • (b - a) = ((1 - u) • a + u • b) - ((1 - v) • a + v • b) := by module
      rw [this, h, sub_self]
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd (sub_eq_zero.1 h2).symm hab
  have hst : m = (1 - l) * s + l * t := by
    apply hinj
    rw [← hx, hx', hs, ht]
    module
  have hs' : ¬ (0 < s ∧ s < 1) := by
    rw [← chord_lt hab ha hb, ← hs, not_lt]
    gcongr
  have ht' : ¬ (0 < t ∧ t < 1) := by
    rw [← chord_lt hab ha hb, ← ht, not_lt]
    gcongr
  have hne : t - s ≠ 0 := by
    intro h
    apply hpq
    rw [hs, ht, sub_eq_zero.1 h]
  have aux : ∀ κ : ℝ, (1 - κ) • p + κ • q = (1 - ((1 - κ) * s + κ * t)) • a + ((1 - κ) * s + κ * t) • b := by
    intro κ
    rw [hs, ht]
    module
  have ea : a = (1 - (0 - s) / (t - s)) • p + ((0 - s) / (t - s)) • q := by
    have e : (1 - (0 - s) / (t - s)) * s + (0 - s) / (t - s) * t = 0 := by
      field_simp
      ring
    rw [aux, e]
    simp
  have eb : b = (1 - (1 - s) / (t - s)) • p + ((1 - s) / (t - s)) • q := by
    have e : (1 - (1 - s) / (t - s)) * s + (1 - s) / (t - s) * t = 1 := by
      field_simp
      ring
    rw [aux, e]
    simp
  have ha' : ¬ (0 < (0 - s) / (t - s) ∧ (0 - s) / (t - s) < 1) := by
    rw [← chord_lt hpq hp hq, ← ea, not_lt]
    gcongr
  have hb' : ¬ (0 < (1 - s) / (t - s) ∧ (1 - s) / (t - s) < 1) := by
    rw [← chord_lt hpq hp hq, ← eb, not_lt]
    gcongr
  have fin : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := by
    rcases le_or_gt s 0 with s0 | s0
    · have t1 : 1 ≤ t := by
        by_contra hlt
        have t0 : t ≤ 0 := by
          by_contra h0
          exact ht' ⟨not_le.1 h0, not_le.1 hlt⟩
        have := mul_nonneg (sub_pos.2 hl1).le (neg_nonneg.2 s0)
        have := mul_nonneg hl0.le (neg_nonneg.2 t0)
        linarith
      have hd : 0 < t - s := by linarith
      left
      constructor
      · by_contra hs0
        have : s < 0 := lt_of_le_of_ne s0 hs0
        exact ha' ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
      · by_contra ht1
        have : 1 < t := lt_of_le_of_ne t1 (Ne.symm ht1)
        exact hb' ⟨div_pos (by linarith) hd, (div_lt_one hd).2 (by linarith)⟩
    · have s1 : 1 ≤ s := by
        by_contra hlt
        exact hs' ⟨s0, not_le.1 hlt⟩
      have t0 : t ≤ 0 := by
        by_contra h0
        have t1 : 1 ≤ t := by
          by_contra hlt
          exact ht' ⟨not_le.1 h0, not_le.1 hlt⟩
        have := mul_nonneg (sub_pos.2 hl1).le (sub_nonneg.2 s1)
        have := mul_nonneg hl0.le (sub_nonneg.2 t1)
        linarith
      have hd : t - s < 0 := by linarith
      right
      constructor
      · by_contra hs1
        have : 1 < s := lt_of_le_of_ne s1 (Ne.symm hs1)
        exact hb' ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
      · by_contra ht0
        have : t < 0 := lt_of_le_of_ne t0 ht0
        exact ha' ⟨div_pos_of_neg_of_neg (by linarith) hd, (div_lt_one_of_neg hd).2 (by linarith)⟩
  rcases fin with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    exact ⟨by rw [hs]; simp, by rw [ht]; simp⟩
  · right
    exact ⟨by rw [hs]; simp, by rw [ht]; simp⟩
theorem DTri.across {Y S T : Finset R2d} {a b c x : R2d} {m : ℝ} (hS : DTri Y S) (hT : DTri Y T)
    (hd : Disjoint (interior (convexHull ℝ (S : Set R2d))) (interior (convexHull ℝ (T : Set R2d)))) (h : TriOf S a b c)
    (hm0 : 0 < m) (hm1 : m < 1) (hx : x = (1 - m) • a + m • b) (hxT : x ∈ convexHull ℝ (T : Set R2d)) :
    ∃ d, TriOf T b a d := by
  obtain ⟨a', b', c', hT0⟩ := hT.exists_triOf
  obtain ⟨hab, -, -⟩ := ne_of_ori_pos h.2
  obtain ⟨O, r, hr, hO⟩ := h.circum
  obtain ⟨O', r', hr', hO'⟩ := hT0.circum
  have hsubS := subset_convexHull ℝ (S : Set R2d)
  have hsubT := subset_convexHull ℝ (T : Set R2d)
  have hxS : x ∈ convexHull ℝ (S : Set R2d) := by
    rw [hx]
    exact convex_convexHull ℝ _ (hsubS h.ha) (hsubS h.hb) (by linarith) hm0.le (by ring)
  have hneg : ∀ t ∈ T, ori a b t ≤ 0 := by
    intro t ht
    by_contra hlt
    exact Set.not_disjoint_iff_nonempty_inter.2 (inter_of_edge h hm0 hm1 hx (convex_convexHull ℝ _) hT0.int_nonempty hxT (hsubT ht)
      (not_le.1 hlt)) hd
  have hxi : x ∉ interior (convexHull ℝ (T : Set R2d)) := by
    intro hxi
    refine Set.not_disjoint_iff_nonempty_inter.2 ?_ hd
    rw [inter_comm]
    exact interior_inter_of_mem (convex_convexHull ℝ _) h.int_nonempty hxi hxS
  have hxr : dist x O ^ 2 < r ^ 2 := by
    rw [hx]
    exact (chord_lt hab (hO a h.ha) (hO b h.hb)).2 ⟨hm0, hm1⟩
  have hxT' : x ∉ T := by
    intro hxT'
    have := hS.2 O r hO x (hT.sub hxT')
    have : r ^ 2 ≤ dist x O ^ 2 := by gcongr
    linarith
  obtain ⟨p, q, e, l, hT1, l0, l1, hl⟩ := hT0.exists_edge hxT hxi hxT'
  obtain ⟨hpq, -, -⟩ := ne_of_ori_pos hT1.2
  have h0 : ori a b x = 0 := by rw [hx, ori_comb2 _ _ _ _ (by ring)]; simp
  rw [hl, ori_comb2 _ _ _ _ (by ring)] at h0
  have np := hneg p hT1.ha
  have nq := hneg q hT1.hb
  have n1 := mul_nonneg (sub_pos.2 l1).le (neg_nonneg.2 np)
  have n2 := mul_nonneg l0.le (neg_nonneg.2 nq)
  have zp : ori a b p = 0 := (mul_eq_zero.1 (show (1 - l) * ori a b p = 0 by linarith)).resolve_left (by linarith)
  have zq : ori a b q = 0 := (mul_eq_zero.1 (show l * ori a b q = 0 by linarith)).resolve_left l0.ne'
  rcases chords_eq hab hpq (hO a h.ha) (hO b h.hb) (hO' p hT1.ha) (hO' q hT1.hb) (hS.2 O r hO p (hT.sub hT1.ha))
    (hS.2 O r hO q (hT.sub hT1.hb)) (hT.2 O' r' hO' a (hS.sub h.ha)) (hT.2 O' r' hO' b (hS.sub h.hb)) hm0 hm1 l0 l1 hx hl zp zq with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact absurd hT1.2 (not_lt.2 (hneg e hT1.hc))
  · exact ⟨e, hT1⟩
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 : Finset (Finset R2d)}
theorem exists_triOf (h : IsDelaunay Y 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) : ∃ a b c, TriOf T a b c := (h.dtri hT).exists_triOf
theorem eq_of_inter (h : IsDelaunay Y 𝒯) {S T : Finset R2d} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯)
    (hne : (interior (convexHull ℝ (S : Set R2d)) ∩ interior (convexHull ℝ (T : Set R2d))).Nonempty) : S = T := by
  by_contra hST
  exact Set.not_disjoint_iff_nonempty_inter.2 hne (h.disj S hS T hT hST)
theorem edge_unique (h : IsDelaunay Y 𝒯) {S T : Finset R2d} (hS : S ∈ 𝒯) (hT : T ∈ 𝒯) {a b c d : R2d} (h1 : TriOf S a b c)
    (h2 : TriOf T a b d) : S = T := by
  apply h.eq_of_inter hS hT
  have hsub := subset_convexHull ℝ (T : Set R2d)
  refine inter_of_edge h1 (m := 1 / 2) (by norm_num) (by norm_num) rfl (convex_convexHull ℝ _) h2.int_nonempty ?_ (hsub h2.hc) h2.2
  exact convex_convexHull ℝ _ (hsub h2.ha) (hsub h2.hb) (by norm_num) (by norm_num) (by norm_num)
theorem exists_across (h : IsDelaunay Y 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c : R2d} (h1 : TriOf T a b c)
    (hy : ∃ y ∈ convexHull ℝ (Y : Set R2d), ori a b y < 0) : ∃ T' ∈ 𝒯, ∃ d, TriOf T' b a d := by
  classical
  obtain ⟨y, hyY, hy0⟩ := hy
  set x : R2d := (1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b with hx
  suffices hs : ∃ T' ∈ 𝒯, T' ≠ T ∧ x ∈ convexHull ℝ (T' : Set R2d) by
    obtain ⟨T', hT', hne, hxT'⟩ := hs
    obtain ⟨d, hd⟩ := (h.dtri hT).across (h.dtri hT') (h.disj T hT T' hT' hne.symm) h1 (by norm_num) (by norm_num) hx hxT'
    exact ⟨T', hT', d, hd⟩
  by_contra hcon
  push Not at hcon
  have hWc : IsClosed (⋃ T' ∈ 𝒯.erase T, convexHull ℝ (T' : Set R2d)) :=
    (𝒯.erase T).finite_toSet.isClosed_biUnion fun T' _ => T'.finite_toSet.isClosed_convexHull ℝ
  have hxW : x ∈ (⋃ T' ∈ 𝒯.erase T, convexHull ℝ (T' : Set R2d))ᶜ := by
    intro hx'
    obtain ⟨T', hT', hxT'⟩ := mem_iUnion₂.1 hx'
    exact hcon T' (Finset.mem_of_mem_erase hT') (Finset.ne_of_mem_erase hT') hxT'
  obtain ⟨η, hη, hmv⟩ := exists_move hWc.isOpen_compl hxW (y - x)
  set t := min η 1 with ht
  have ht0 : 0 < t := lt_min hη one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have hw := hmv t (by rw [abs_of_pos ht0]; exact min_le_left _ _)
  have hsub := subset_convexHull ℝ (Y : Set R2d)
  have haY : a ∈ Y := (h.dtri hT).sub h1.ha
  have hbY : b ∈ Y := (h.dtri hT).sub h1.hb
  have hxY : x ∈ convexHull ℝ (Y : Set R2d) :=
    convex_convexHull ℝ _ (hsub haY) (hsub hbY) (by norm_num) (by norm_num) (by norm_num)
  have hwY : x + t • (y - x) ∈ convexHull ℝ (Y : Set R2d) := by
    have : x + t • (y - x) = (1 - t) • x + t • y := by module
    rw [this]
    exact convex_convexHull ℝ _ hxY hyY (by linarith) ht0.le (by ring)
  rw [← h.cover] at hwY
  obtain ⟨T', hT', hwT'⟩ := mem_iUnion₂.1 hwY
  by_cases hTT : T' = T
  · subst hTT
    have h2 := (h1.mem_hull.1 hwT').1
    have h0 : ori a b x = 0 := by rw [hx, ori_comb2 _ _ _ _ (by ring)]; simp
    rw [ori_toward, h0, mul_zero, zero_add] at h2
    linarith [mul_neg_of_pos_of_neg ht0 hy0]
  · exact hw (mem_iUnion₂.2 ⟨T', Finset.mem_erase.2 ⟨hTT, hT'⟩, hwT'⟩)
theorem existsUnique_across (h : IsDelaunay Y 𝒯) {T : Finset R2d} (hT : T ∈ 𝒯) {a b c : R2d} (h1 : TriOf T a b c)
    (hy : ∃ y ∈ convexHull ℝ (Y : Set R2d), ori a b y < 0) : ∃! T', T' ∈ 𝒯 ∧ T' ≠ T ∧ a ∈ T' ∧ b ∈ T' := by
  obtain ⟨T', hT', d, hd⟩ := h.exists_across hT h1 hy
  refine ⟨T', ⟨hT', ?_, hd.hb, hd.ha⟩, ?_⟩
  · rintro rfl
    have h2 := h1.2
    have h3 := hd.2
    rcases hd.mem_iff.1 h1.hc with rfl | rfl | rfl
    · simp at h2
    · simp at h2
    · rw [ori_swap] at h3
      linarith
  · rintro S ⟨hS, hne, haS, hbS⟩
    obtain ⟨p, q, r, hS0⟩ := h.exists_triOf hS
    obtain ⟨e, he | he⟩ := exists_triOf_edge hS0 haS hbS (ne_of_ori_pos h1.2).1
    · exact absurd (h.edge_unique hS hT he h1) hne
    · exact h.edge_unique hS hT' he hd
end IsDelaunay
open Classical in
def dE (T : Finset R2d) : Finset (R2d × R2d) := (T ×ˢ T).filter fun e => ∃ c ∈ T, 0 < ori e.1 e.2 c
theorem TriOf.mem_dE {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) {e : R2d × R2d} :
    e ∈ dE T ↔ ∃ d, TriOf T e.1 e.2 d := by
  rw [dE, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨h1, h2⟩, d, hd, hpos⟩
    obtain ⟨hne, -, -⟩ := ne_of_ori_pos hpos
    obtain ⟨r, hr | hr⟩ := exists_triOf_edge h h1 h2 hne
    · exact ⟨r, hr⟩
    · exfalso
      have h3 := hr.2
      rw [ori_swap] at h3
      rcases hr.mem_iff.1 hd with e1 | e1 | e1 <;> rw [e1] at hpos
      · simp at hpos
      · simp at hpos
      · linarith
  · rintro ⟨d, hd⟩
    exact ⟨⟨hd.ha, hd.hb⟩, d, hd.hc, hd.2⟩
theorem TriOf.dE_eq {T : Finset R2d} {a b c : R2d} [DecidableEq (R2d × R2d)] (h : TriOf T a b c) : dE T = {(a, b), (b, c), (c, a)} := by
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  ext ⟨p, q⟩
  rw [h.mem_dE]
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨d, hd⟩
    have hpos := hd.2
    have h1 := h.2
    have h2 : ori b a c < 0 := by rw [ori_swap]; linarith
    have h3 : ori c b a < 0 := by rw [ori_swap, ori_rotate]; linarith
    have h4 : ori a c b < 0 := by rw [ori_swap, ori_rotate']; linarith
    rcases h.mem_iff.1 hd.ha with rfl | rfl | rfl <;> rcases h.mem_iff.1 hd.hb with rfl | rfl | rfl <;>
      rcases h.mem_iff.1 hd.hc with rfl | rfl | rfl <;> simp_all <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨_, h⟩
    · exact ⟨_, h.rotate⟩
    · exact ⟨_, h.rotate.rotate⟩
theorem TriOf.sum_dE {M : Type*} [AddCommMonoid M] {T : Finset R2d} {a b c : R2d} (h : TriOf T a b c) (g : R2d → R2d → M) :
    ∑ e ∈ dE T, g e.1 e.2 = g a b + g b c + g c a := by
  classical
  obtain ⟨hab, hbc, hca⟩ := ne_of_ori_pos h.2
  rw [h.dE_eq, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton, add_assoc]
  · simp [hbc]
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    exact ⟨fun h' => absurd h' hab, fun h' => absurd h'.symm hca⟩
open Classical in
def edges (𝒮 : Finset (Finset R2d)) : Finset (R2d × R2d) := 𝒮.biUnion dE
open Classical in
def bdry (𝒮 : Finset (Finset R2d)) : Finset (R2d × R2d) := (edges 𝒮).filter fun e => (e.2, e.1) ∉ edges 𝒮
namespace IsDelaunay
variable {Y : Finset R2d} {𝒯 𝒮 : Finset (Finset R2d)}
theorem mem_edges (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {e : R2d × R2d} : e ∈ edges 𝒮 ↔ ∃ T ∈ 𝒮, ∃ d, TriOf T e.1 e.2 d := by
  rw [edges, Finset.mem_biUnion]
  constructor
  · rintro ⟨T, hT, he⟩
    obtain ⟨a, b, c, h1⟩ := h.exists_triOf (h𝒮 hT)
    exact ⟨T, hT, h1.mem_dE.1 he⟩
  · rintro ⟨T, hT, d, hd⟩
    exact ⟨T, hT, hd.mem_dE.2 ⟨d, hd⟩⟩
theorem sum_dE_eq_sum_bdry {M : Type*} [AddCommGroup M] (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) (g : R2d → R2d → M)
    (hg : ∀ a b, g b a = -g a b) : ∑ T ∈ 𝒮, ∑ e ∈ dE T, g e.1 e.2 = ∑ e ∈ bdry 𝒮, g e.1 e.2 := by
  classical
  have hdis : (𝒮 : Set (Finset R2d)).PairwiseDisjoint dE := by
    intro S hS T hT hne
    rw [Function.onFun, Finset.disjoint_left]
    intro e heS heT
    obtain ⟨a, b, c, h1⟩ := h.exists_triOf (h𝒮 hS)
    obtain ⟨a', b', c', h2⟩ := h.exists_triOf (h𝒮 hT)
    obtain ⟨d, hd⟩ := h1.mem_dE.1 heS
    obtain ⟨d', hd'⟩ := h2.mem_dE.1 heT
    exact hne (h.edge_unique (h𝒮 hS) (h𝒮 hT) hd hd')
  rw [← Finset.sum_biUnion hdis]
  change ∑ e ∈ edges 𝒮, g e.1 e.2 = _
  rw [← Finset.sum_filter_add_sum_filter_not (edges 𝒮) (fun e => (e.2, e.1) ∉ edges 𝒮)]
  change ∑ e ∈ bdry 𝒮, g e.1 e.2 + _ = _
  rw [add_eq_left]
  refine Finset.sum_involution (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
  · intro e _
    rw [hg e.1 e.2, add_neg_cancel]
  · intro e he _ heq
    obtain ⟨T, hT, d, hd⟩ := (h.mem_edges h𝒮).1 (Finset.mem_filter.1 he).1
    exact (ne_of_ori_pos hd.2).1 (congrArg Prod.snd heq)
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
    rw [Finset.mem_filter]
    exact ⟨not_not.1 h2, not_not.2 h1⟩
  · intro e _
    rfl
theorem hull_of_mem_bdry (h : IsDelaunay Y 𝒯) {e : R2d × R2d} (he : e ∈ bdry 𝒯) :
    ∀ y ∈ convexHull ℝ (Y : Set R2d), 0 ≤ ori e.1 e.2 y := by
  classical
  intro y hy
  by_contra hlt
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
  obtain ⟨T, hT, d, hd⟩ := (h.mem_edges subset_rfl).1 h1
  obtain ⟨T', hT', d', hd'⟩ := h.exists_across hT hd ⟨y, hy, not_le.1 hlt⟩
  exact h2 ((h.mem_edges subset_rfl).2 ⟨T', hT', d', hd'⟩)
theorem mem_bdry (h : IsDelaunay Y 𝒯) (h𝒮 : 𝒮 ⊆ 𝒯) {e : R2d × R2d} : e ∈ bdry 𝒮 ↔
    (∃ T ∈ 𝒮, ∃ d, TriOf T e.1 e.2 d) ∧ ∀ T ∈ 𝒯, ∀ d, TriOf T e.2 e.1 d → T ∉ 𝒮 := by
  classical
  rw [bdry, Finset.mem_filter, h.mem_edges h𝒮, h.mem_edges h𝒮]
  refine and_congr_right fun _ => ⟨fun h1 T _ d hd hTS => h1 ⟨T, hTS, d, hd⟩, ?_⟩
  rintro h1 ⟨T, hT, d, hd⟩
  exact h1 T (h𝒮 hT) d hd hT
end IsDelaunay
end
end E99Hoop
end

section -- E99Hoop.Lattice.Average
open Real
namespace E99Hoop.Lat
noncomputable section
abbrev Sh := AddMonoidAlgebra ℂ G
def shHom : Multiplicative G →* Module.End ℂ (G → ℂ) where
  toFun h := { toFun := fun φ n => φ (n + h.toAdd), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by
    refine LinearMap.ext fun φ => funext fun n => ?_
    simp
  map_mul' g h := by
    refine LinearMap.ext fun φ => funext fun n => ?_
    simp [add_assoc]
def act : Sh →ₐ[ℂ] Module.End ℂ (G → ℂ) := AddMonoidAlgebra.lift ℂ _ G shHom
def X (j : Fin 3) : Sh := AddMonoidAlgebra.single (E j) 1
theorem act_X_pow (j : Fin 3) (t : ℕ) (φ : G → ℂ) (n : G) : act (X j ^ t) φ n = φ (n + t • E j) := by
  rw [X, AddMonoidAlgebra.single_pow, act, AddMonoidAlgebra.lift_single]
  simp [shHom]
theorem act_X (j : Fin 3) (φ : G → ℂ) (n : G) : act (X j) φ n = φ (n + E j) := by
  have h := act_X_pow j 1 φ n
  rwa [pow_one, one_smul] at h
theorem act_mul (p q : Sh) (φ : G → ℂ) : act (p * q) φ = act p (act q φ) := by
  rw [map_mul]
  rfl
theorem act_sub (p q : Sh) (φ : G → ℂ) (n : G) : act (p - q) φ n = act p φ n - act q φ n := by
  rw [map_sub]
  rfl
theorem act_sub_right (p : Sh) (φ ψ : G → ℂ) : act p (φ - ψ) = act p φ - act p ψ := map_sub _ _ _
theorem act_one (φ : G → ℂ) : act 1 φ = φ := by
  rw [map_one]
  rfl
def avg (m : ℕ) (j : Fin 3) : Sh := (1 / (m : ℂ)) • ∑ t ∈ Finset.range m, X j ^ t
theorem act_avg (m : ℕ) (j : Fin 3) (φ : G → ℂ) (n : G) :
    act (avg m j) φ n = (1 / (m : ℂ)) * ∑ t ∈ Finset.range m, φ (n + t • E j) := by
  rw [avg, map_smul, map_sum]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply, act_X_pow, smul_eq_mul]
def KK (m : ℕ) : Sh := (avg m 0 * avg m 1 * avg m 2) ^ 2
def Bd (p : Sh) (B : ℝ) : Prop := ∀ (φ : G → ℂ) (M : ℝ), 0 ≤ M → (∀ n, ‖φ n‖ ≤ M) → ∀ n, ‖act p φ n‖ ≤ B * M
theorem Bd.mul {p q : Sh} {A B : ℝ} (hp : Bd p A) (hq : Bd q B) (hB : 0 ≤ B) : Bd (p * q) (A * B) := by
  intro φ M hM h n
  rw [act_mul, mul_assoc]
  exact hp _ _ (mul_nonneg hB hM) (hq φ M hM h) n
theorem Bd.sub {p q : Sh} {A B : ℝ} (hp : Bd p A) (hq : Bd q B) : Bd (p - q) (A + B) := by
  intro φ M hM h n
  rw [act_sub, add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (hp φ M hM h n) (hq φ M hM h n))
theorem bd_avg {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) : Bd (avg m j) 1 := by
  intro φ M hM h n
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [act_avg, norm_mul, norm_div, norm_one, Complex.norm_natCast, one_mul]
  have h1 : ‖∑ t ∈ Finset.range m, φ (n + t • E j)‖ ≤ m * M := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun t _ => h _).trans ?_
    simp
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * M) := by gcongr
    _ = M := by field_simp
theorem bd_diff_avg {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) : Bd ((X j - 1) * avg m j) (2 / m) := by
  intro φ M hM h n
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e1 : (X j - 1) * avg m j = (1 / (m : ℂ)) • (X j ^ m - 1) := by
    rw [avg, mul_smul_comm, mul_comm, geom_sum_mul]
  have e2 : act ((X j - 1) * avg m j) φ n = (1 / (m : ℂ)) * (φ (n + m • E j) - φ n) := by
    rw [e1, map_smul, LinearMap.smul_apply, Pi.smul_apply, act_sub, act_X_pow, act_one, smul_eq_mul]
  rw [e2, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have h1 : ‖φ (n + m • E j) - φ n‖ ≤ 2 * M := (norm_sub_le _ _).trans (by linarith [h n, h (n + m • E j)])
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (2 * M) := by gcongr
    _ = 2 / m * M := by ring
theorem KK_eq (m : ℕ) (i : Fin 3) : KK m = (avg m i * (avg m (i + 1) * avg m (i + 2))) ^ 2 := by
  rw [KK]
  fin_cases i <;> simp only [Fin.mk_zero, Fin.mk_one, Fin.reduceFinMk, Fin.reduceAdd, zero_add] <;> ring
theorem bd_law {m : ℕ} (hm : 1 ≤ m) (i : Fin 3) : Bd ((X (i + 1) - X (i + 2)) ^ 2 * KK m) (16 / m ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set D := (X (i + 1) - 1) * avg m (i + 1) * avg m (i + 2) - (X (i + 2) - 1) * avg m (i + 2) * avg m (i + 1) with hD
  have e : (X (i + 1) - X (i + 2)) ^ 2 * KK m = (avg m i * avg m i) * (D * D) := by
    rw [KK_eq m i, hD]
    ring
  have b1 : Bd D (4 / m) := by
    have h := ((bd_diff_avg hm (i + 1)).mul (bd_avg hm (i + 2)) zero_le_one).sub
      ((bd_diff_avg hm (i + 2)).mul (bd_avg hm (i + 1)) zero_le_one)
    have h2 : 2 / (m : ℝ) * 1 + 2 / m * 1 = 4 / m := by ring
    rwa [h2] at h
  have b2 := ((bd_avg hm i).mul (bd_avg hm i) zero_le_one).mul (b1.mul b1 (by positivity)) (by positivity)
  rw [e]
  have h2 : (1 : ℝ) * 1 * (4 / m * (4 / m)) = 16 / m ^ 2 := by
    field_simp
    norm_num
  rwa [h2] at b2
def L1 (φ : G → ℂ) (r : ℝ) : ℝ := ∑ n ∈ HX r, ‖φ n‖
theorem L1_nonneg (φ : G → ℂ) (r : ℝ) : 0 ≤ L1 φ r := Finset.sum_nonneg fun _ _ => norm_nonneg _
theorem L1_mono (φ : G → ℂ) {r s : ℝ} (h : r ≤ s) : L1 φ r ≤ L1 φ s :=
  Finset.sum_le_sum_of_subset_of_nonneg (HX_mono h) fun _ _ _ => norm_nonneg _
theorem L1_add (φ ψ : G → ℂ) (r : ℝ) : L1 (φ + ψ) r ≤ L1 φ r + L1 ψ r := by
  rw [L1, L1, L1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => norm_add_le _ _
theorem L1_sub (φ ψ : G → ℂ) (r : ℝ) : L1 (φ - ψ) r ≤ L1 φ r + L1 ψ r := by
  rw [L1, L1, L1, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun n _ => norm_sub_le _ _
theorem L1_tri (φ ψ χ : G → ℂ) (r : ℝ) : L1 (φ - χ) r ≤ L1 (φ - ψ) r + L1 (ψ - χ) r := by
  have h : φ - χ = (φ - ψ) + (ψ - χ) := by abel
  rw [h]
  exact L1_add _ _ _
theorem L1_act_avg {m : ℕ} (hm : 1 ≤ m) (j : Fin 3) (φ : G → ℂ) (r : ℝ) : L1 (act (avg m j) φ) r ≤ L1 φ (r + 2 * m) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [L1]
  have h1 : ∀ n ∈ HX r, ‖act (avg m j) φ n‖ ≤ 1 / (m : ℝ) * ∑ t ∈ Finset.range m, ‖φ (n + t • E j)‖ := by
    intro n _
    rw [act_avg, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    gcongr
    exact norm_sum_le _ _
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  have h2 : ∑ t ∈ Finset.range m, ∑ n ∈ HX r, ‖φ (n + t • E j)‖ ≤ m * L1 φ (r + 2 * m) := by
    have h3 : ∀ t ∈ Finset.range m, ∑ n ∈ HX r, ‖φ (n + t • E j)‖ ≤ L1 φ (r + 2 * m) := by
      intro t ht
      have ht' : (t : ℝ) ≤ m := by exact_mod_cast (Finset.mem_range.1 ht).le
      exact sum_shift_E (f := fun n => ‖φ n‖) (fun _ => norm_nonneg _) t j (by linarith)
    refine (Finset.sum_le_sum h3).trans ?_
    simp
  calc 1 / (m : ℝ) * _ ≤ 1 / (m : ℝ) * (m * L1 φ (r + 2 * m)) := by gcongr
    _ = _ := by field_simp
theorem act_KK (m : ℕ) (φ : G → ℂ) :
    act (KK m) φ = act (avg m 0) (act (avg m 1) (act (avg m 2) (act (avg m 0) (act (avg m 1) (act (avg m 2) φ))))) := by
  rw [KK, sq, act_mul, act_mul, act_mul, act_mul, act_mul]
theorem L1_act_KK {m : ℕ} (hm : 1 ≤ m) (φ : G → ℂ) (r : ℝ) : L1 (act (KK m) φ) r ≤ L1 φ (r + 12 * m) := by
  rw [act_KK]
  refine (L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans
    ((L1_act_avg hm _ _ _).trans ((L1_act_avg hm _ _ _).trans (le_of_eq ?_))))))
  congr 1
  ring
theorem bd_KK {m : ℕ} (hm : 1 ≤ m) : Bd (KK m) 1 := by
  intro φ M hM h
  rw [act_KK, one_mul]
  have b : ∀ (j : Fin 3) (ψ : G → ℂ), (∀ n, ‖ψ n‖ ≤ M) → ∀ n, ‖act (avg m j) ψ n‖ ≤ M := fun j ψ hψ n => by
    have := bd_avg hm j ψ M hM hψ n
    rwa [one_mul] at this
  exact b _ _ (b _ _ (b _ _ (b _ _ (b _ _ (b _ _ h)))))
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Plane
open Real
namespace E99Hoop.Lat
noncomputable section
structure Waves (u : Fin 3 → G → ℂ) (r K ε : ℝ) : Prop where
  K_nonneg : 0 ≤ K
  K_le : K ≤ ε * r ^ 2
  unit : ∀ i n, ‖u i n‖ = 1
  prod : ∀ n, u 0 n * u 1 n * u 2 n = 1
  shift : ∀ (i : Fin 3) (t : ℕ), ShiftLE (u i) r i t K
  mean : ∀ i, ∑ n ∈ HX r, ‖u i n - 1‖ ≤ ε * r ^ 2
def rt (u : Fin 3 → G → ℂ) (i : Fin 3) (t : ℕ) (n : G) : ℂ := u i (n + t • E (i + 1)) * (starRingEnd ℂ) (u i n)
theorem Waves.prod_cyc {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (n : G) : u i n * (u (i + 1) n * u (i + 2) n) = 1 := by
  have h1 := h.prod n
  fin_cases i
  · simpa [mul_assoc] using h1
  · change u 1 n * (u 2 n * u 0 n) = 1
    rw [← h1]
    ring
  · change u 2 n * (u 0 n * u 1 n) = 1
    rw [← h1]
    ring
theorem Waves.eq_conj {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (n : G) :
    u i n = (starRingEnd ℂ) (u (i + 1) n) * (starRingEnd ℂ) (u (i + 2) n) := by
  have h1 := h.prod_cyc i n
  have h2 := conj_mul_self (h.unit (i + 1) n)
  have h3 := conj_mul_self (h.unit (i + 2) n)
  calc u i n = u i n * (((starRingEnd ℂ) (u (i + 1) n) * u (i + 1) n) * ((starRingEnd ℂ) (u (i + 2) n) * u (i + 2) n)) := by rw [h2, h3]; ring
    _ = (u i n * (u (i + 1) n * u (i + 2) n)) * ((starRingEnd ℂ) (u (i + 1) n) * (starRingEnd ℂ) (u (i + 2) n)) := by ring
    _ = _ := by rw [h1, one_mul]
theorem Waves.norm_rt {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (t : ℕ) (n : G) : ‖rt u i t n‖ = 1 := by
  rw [rt, norm_mul, norm_conj', h.unit, h.unit, one_mul]
theorem Waves.rt_shift_self {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) {t : ℕ} (ht : (t : ℝ) ≤ r / 200) (s : ℕ) :
    ShiftLE (rt u i t) (98 / 100 * r) i s (4 * K) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  have h1 := (h.shift i s).translate (r' := 98 / 100 * r) (t • E (i + 1)) (by rw [hN_smul_E]; push_cast; linarith)
  have h2 : ShiftLE (u i) (98 / 100 * r) i s K := (h.shift i s).mono (by linarith) le_rfl
  have hK := h.K_nonneg
  calc ∑ n ∈ (HX (98 / 100 * r)).filter (fun n => n + s • E i ∈ HX (98 / 100 * r)), ‖rt u i t (n + s • E i) - rt u i t n‖
      ≤ ∑ n ∈ (HX (98 / 100 * r)).filter (fun n => n + s • E i ∈ HX (98 / 100 * r)),
          (‖u i (n + t • E (i + 1) + s • E i) - u i (n + t • E (i + 1))‖ + ‖u i (n + s • E i) - u i n‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [rt, rt, add_right_comm n (s • E i)]
        refine (norm_mul_sub_mul (by rw [norm_conj', h.unit]) (by rw [h.unit])).trans ?_
        rw [norm_conj_sub]
    _ ≤ K + K := by
        rw [Finset.sum_add_distrib]
        exact add_le_add h1 h2
    _ ≤ 4 * K := by linarith
theorem Waves.rt_near {u : Fin 3 → G → ℂ} {r K ε : ℝ} (h : Waves u r K ε) (i : Fin 3) (t : ℕ) (n : G) :
    ‖rt u i t n - (starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1))) * u (i + 2) n‖ ≤ ‖u (i + 1) (n + t • E (i + 1)) - u (i + 1) n‖ := by
  set m := n + t • E (i + 1) with hm
  have h1 : rt u i t n = (starRingEnd ℂ) (u (i + 1) m) * u (i + 1) n * ((starRingEnd ℂ) (u (i + 2) m) * u (i + 2) n) := by
    rw [rt, ← hm, h.eq_conj i m, h.eq_conj i n, map_mul, Complex.conj_conj, Complex.conj_conj]
    ring
  have h2 : rt u i t n - (starRingEnd ℂ) (u (i + 2) m) * u (i + 2) n =
      ((starRingEnd ℂ) (u (i + 1) m) - (starRingEnd ℂ) (u (i + 1) n)) * u (i + 1) n * ((starRingEnd ℂ) (u (i + 2) m) * u (i + 2) n) := by
    rw [h1, sub_mul, conj_mul_self (h.unit (i + 1) n)]
    ring
  rw [h2, norm_mul, norm_mul, norm_mul, norm_conj', h.unit, h.unit, h.unit, norm_conj_sub]
  linarith
theorem Waves.rt_shift_two {u : Fin 3 → G → ℂ} {r K ε : ℝ} (hr : 0 ≤ r) (h : Waves u r K ε) (i : Fin 3) {t : ℕ} (ht : (t : ℝ) ≤ r / 200) (s : ℕ) :
    ShiftLE (rt u i t) (98 / 100 * r) (i + 2) s (4 * K) := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  set F := (HX (98 / 100 * r)).filter (fun n => n + s • E (i + 2) ∈ HX (98 / 100 * r)) with hF
  set f : G → ℝ := fun n => ‖u (i + 1) (n + t • E (i + 1)) - u (i + 1) n‖ with hf
  have h1 := (h.shift (i + 2) s).translate (r' := 98 / 100 * r) (t • E (i + 1)) (by rw [hN_smul_E]; push_cast; linarith)
  have h2 : ShiftLE (u (i + 2)) (98 / 100 * r) (i + 2) s K := (h.shift (i + 2) s).mono (by linarith) le_rfl
  have h3 : ∑ n ∈ HX (98 / 100 * r), f n ≤ K := (h.shift (i + 1) t).inner (by linarith)
  have h4 : ∑ n ∈ F, f n ≤ K := (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans h3
  have h5 : ∑ n ∈ F, f (n + s • E (i + 2)) ≤ K := by
    refine le_trans ?_ h3
    rw [← Finset.sum_image (s := F) (g := fun n => n + s • E (i + 2)) (f := f) (fun _ _ _ _ hab => add_right_cancel hab)]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _)
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    exact (Finset.mem_filter.1 hm).2
  calc ∑ n ∈ F, ‖rt u i t (n + s • E (i + 2)) - rt u i t n‖
      ≤ ∑ n ∈ F, (f (n + s • E (i + 2)) + f n + (‖u (i + 2) (n + t • E (i + 1) + s • E (i + 2)) - u (i + 2) (n + t • E (i + 1))‖
          + ‖u (i + 2) (n + s • E (i + 2)) - u (i + 2) n‖)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have a1 := h.rt_near i t (n + s • E (i + 2))
        have a2 := h.rt_near i t n
        have a3 : ‖(starRingEnd ℂ) (u (i + 2) (n + s • E (i + 2) + t • E (i + 1))) * u (i + 2) (n + s • E (i + 2)) -
            (starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1))) * u (i + 2) n‖ ≤ _ :=
          norm_mul_sub_mul (by rw [h.unit]) (by rw [norm_conj', h.unit])
        rw [norm_conj_sub, add_right_comm n (s • E (i + 2))] at a3
        rw [add_right_comm n (s • E (i + 2))] at a1
        have a4 := norm_sub_le_norm_sub_add_norm_sub (rt u i t (n + s • E (i + 2)))
          ((starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1) + s • E (i + 2))) * u (i + 2) (n + s • E (i + 2))) (rt u i t n)
        have a5 := norm_sub_le_norm_sub_add_norm_sub
          ((starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1) + s • E (i + 2))) * u (i + 2) (n + s • E (i + 2)))
          ((starRingEnd ℂ) (u (i + 2) (n + t • E (i + 1))) * u (i + 2) n) (rt u i t n)
        rw [norm_sub_rev (rt u i t n)] at a2
        simp only [hf]
        rw [add_right_comm n (s • E (i + 2))]
        linarith
    _ ≤ K + K + (K + K) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact add_le_add (add_le_add h5 h4) (add_le_add h1 h2)
    _ = 4 * K := by ring
theorem ratio_const (hNC : NearConst) : ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K ε : ℝ), Waves u r K ε → ∀ (i : Fin 3) (t : ℕ),
    (t : ℝ) ≤ r / 200 → ∃ A : ℂ, ‖A‖ = 1 ∧ ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - A‖ ≤ C * K := by
  obtain ⟨C, r₁, hC, h⟩ := nearUnit hNC (τ := 1) one_pos
  refine ⟨4 * C, max (2 * r₁) 0, by positivity, fun r hr u K ε hu i t ht => ?_⟩
  have hr0 : 0 ≤ r := (le_max_right _ _).trans hr
  have hr1 : 2 * r₁ ≤ r := (le_max_left _ _).trans hr
  obtain ⟨A, hA, hS⟩ := h (98 / 100 * r) (by show r₁ ≤ _; linarith) (rt u i t) (4 * K) i (i + 2) (by have := hu.K_nonneg; positivity)
    (by fin_cases i <;> decide) (hu.norm_rt i t) (fun s _ => hu.rt_shift_self i ht s) (fun s _ => hu.rt_shift_two hr0 i ht s)
  refine ⟨A, hA, ?_⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) (fun _ _ _ => norm_nonneg _)).trans (hS.trans (le_of_eq (by ring)))
theorem Waves.rt_mean {u : Fin 3 → G → ℂ} {r K ε : ℝ} (hr : 0 ≤ r) (h : Waves u r K ε) (i : Fin 3) {t : ℕ} (ht : (t : ℝ) ≤ r / 200) :
    ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - 1‖ ≤ 2 * ε * r ^ 2 := by
  have h1 := sum_shift_E (r := r) (r' := 97 / 100 * r) (f := fun n => ‖u i n - 1‖) (fun _ => norm_nonneg _) t (i + 1) (by linarith)
  have h2 : ∑ n ∈ HX (97 / 100 * r), ‖u i n - 1‖ ≤ ∑ n ∈ HX r, ‖u i n - 1‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) (fun _ _ _ => norm_nonneg _)
  have h3 := h.mean i
  calc ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - 1‖ ≤ ∑ n ∈ HX (97 / 100 * r), (‖u i (n + t • E (i + 1)) - 1‖ + ‖u i n - 1‖) := by
        refine Finset.sum_le_sum fun n _ => ?_
        have a1 := norm_mul_sub_mul (a := u i (n + t • E (i + 1))) (b := (starRingEnd ℂ) (u i n)) (a' := 1) (b' := (starRingEnd ℂ) 1)
          (by rw [norm_conj', h.unit]) (by simp)
        rw [norm_conj_sub, map_one, one_mul] at a1
        exact a1
    _ ≤ 2 * ε * r ^ 2 := by
        rw [Finset.sum_add_distrib]
        linarith
theorem rt_add {u : Fin 3 → G → ℂ} (hu : ∀ i n, ‖u i n‖ = 1) (i : Fin 3) (s t : ℕ) (n : G) :
    rt u i (s + t) n = rt u i t (n + s • E (i + 1)) * rt u i s n := by
  have h1 := conj_mul_self (hu i (n + s • E (i + 1)))
  rw [rt, rt, rt, add_nsmul, ← add_assoc]
  calc _ = u i (n + s • E (i + 1) + t • E (i + 1)) * ((starRingEnd ℂ) (u i (n + s • E (i + 1))) * u i (n + s • E (i + 1))) * (starRingEnd ℂ) (u i n) := by
        rw [h1, mul_one]
    _ = _ := by ring
theorem slope (hNC : NearConst) : ∃ C r₁ ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K ε : ℝ), Waves u r K ε → ε ≤ ε₀ → ∀ i : Fin 3,
    ∃ l : ℝ, |l| * r ≤ C * ε ∧ ∀ t : ℕ, (t : ℝ) ≤ r / 200 → ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - ex (l * t)‖ ≤ C * K := by
  obtain ⟨C, r₁, hC, h⟩ := ratio_const hNC
  refine ⟨4000 * (C + 2), max r₁ 400, 1 / (10 * (C + 2)), by positivity, by positivity, fun r hr u K ε hu hε i => ?_⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr4 : 400 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrr : 0 < r ^ 2 := by positivity
  have hK := hu.K_nonneg
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) hrr
    linarith [hu.K_le]
  choose! A hA1 hA2 using h r hr1 u K ε hu i
  set φ : ℕ → ℝ := fun t => Complex.arg (A t) with hφ
  have hexφ : ∀ t : ℕ, (t : ℝ) ≤ r / 200 → ex (φ t) = A t := fun t ht => ex_arg (hA1 t ht)
  have hKr : K / r ^ 2 ≤ ε := (div_le_iff₀ hrr).2 hu.K_le
  have hφs : ∀ t : ℕ, (t : ℝ) ≤ r / 200 → |φ t| ≤ 10 * (C + 2) * ε := by
    intro t ht
    have a1 : ‖A t - 1‖ ≤ 5 * ((C * K + 2 * ε * r ^ 2) / r ^ 2) := by
      refine le_of_sum (r' := 97 / 100 * r) (f := fun n => ‖rt u i t n - A t‖ + ‖rt u i t n - 1‖) hr0 (by linarith) (norm_nonneg _) (fun n _ => ?_) ?_
      · have := norm_sub_le_norm_sub_add_norm_sub (A t) (rt u i t n) 1
        rwa [norm_sub_rev (A t) (rt u i t n)] at this
      · rw [Finset.sum_add_distrib]
        exact add_le_add (hA2 t ht) (hu.rt_mean hr0.le i ht)
    have a2 : (C * K + 2 * ε * r ^ 2) / r ^ 2 = C * (K / r ^ 2) + 2 * ε := by field_simp
    have a3 := mul_le_mul_of_nonneg_left hKr hC
    have a4 := abs_le_of_ex (Complex.abs_arg_le_pi (A t))
    rw [ex_arg (hA1 t ht)] at a4
    rw [a2] at a1
    calc |φ t| ≤ 2 * ‖A t - 1‖ := a4
      _ ≤ 10 * (C + 2) * ε := by linarith
  have hsmall : 10 * (C + 2) * ε ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hε (by positivity : 0 ≤ 10 * (C + 2))
    rwa [mul_one_div_cancel (by positivity)] at this
  set L : ℕ := ⌊r / 200⌋₊ with hL
  have hLle : (L : ℝ) ≤ r / 200 := Nat.floor_le (by positivity)
  have hLge : r / 400 ≤ L := by
    have := Nat.lt_floor_add_one (r / 200)
    rw [← hL] at this
    linarith
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := by linarith
    exact_mod_cast this
  have hLt : ∀ t : ℕ, t ≤ L → (t : ℝ) ≤ r / 200 := fun t ht => le_trans (by exact_mod_cast ht) hLle
  have hadd : ∀ s t, s + t ≤ L → |φ (s + t) - φ s - φ t| ≤ 30 * C * (K / r ^ 2) := by
    intro s t hst
    have hs := hLt s (by omega)
    have ht := hLt t (by omega)
    have hst' := hLt _ hst
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have b1 : |φ (s + t) - φ s - φ t| ≤ π := by
      have c1 := abs_le.1 (hφs _ hst')
      have c2 := abs_le.1 (hφs _ hs)
      have c3 := abs_le.1 (hφs _ ht)
      rw [abs_le]
      constructor <;> linarith [c1.1, c1.2, c2.1, c2.2, c3.1, c3.2, Real.pi_gt_three]
    have b2 := abs_le_of_ex b1
    have b3 : ‖ex (φ (s + t) - φ s - φ t) - 1‖ = ‖A (s + t) - A t * A s‖ := by
      rw [show φ (s + t) - φ s - φ t = φ (s + t) - (φ t + φ s) by ring, ← norm_ex_sub_ex, ex_add, hexφ _ hst', hexφ _ hs, hexφ _ ht]
    have b4 : ‖A (s + t) - A t * A s‖ ≤ 5 * ((C * K + (C * K + C * K)) / r ^ 2) := by
      refine le_of_sum (r' := 95 / 100 * r)
        (f := fun n => ‖rt u i (s + t) n - A (s + t)‖ + (‖rt u i t (n + s • E (i + 1)) - A t‖ + ‖rt u i s n - A s‖)) hr0 le_rfl (norm_nonneg _) (fun n _ => ?_) ?_
      · have c1 := norm_mul_sub_mul (a := rt u i t (n + s • E (i + 1))) (b := rt u i s n) (a' := A t) (b' := A s) (hu.norm_rt i s n).le (hA1 t ht).le
        rw [← rt_add hu.unit] at c1
        have c2 := norm_sub_le_norm_sub_add_norm_sub (A (s + t)) (rt u i (s + t) n) (A t * A s)
        rw [norm_sub_rev (A (s + t)) (rt u i (s + t) n)] at c2
        linarith
      · rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hsub : HX (95 / 100 * r) ⊆ HX (97 / 100 * r) := HX_mono (by linarith)
        have c1 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (hA2 _ hst')
        have c2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (hA2 _ hs)
        have c3 := (sum_shift_E (r := 97 / 100 * r) (r' := 95 / 100 * r) (f := fun n => ‖rt u i t n - A t‖) (fun _ => norm_nonneg _) s (i + 1)
          (by linarith)).trans (hA2 _ ht)
        exact add_le_add c1 (add_le_add c3 c2)
    have b5 : (C * K + (C * K + C * K)) / r ^ 2 = 3 * C * (K / r ^ 2) := by ring
    rw [b5] at b4
    rw [b3] at b2
    linarith
  have hHU := hyers_ulam hLpos hadd
  have hL0 : (0 : ℝ) < L := by exact_mod_cast hLpos
  refine ⟨φ L / L, ?_, fun t ht => ?_⟩
  · rw [abs_div, abs_of_pos hL0, div_mul_eq_mul_div, div_le_iff₀ hL0]
    have d1 := hφs L hLle
    have d2 : |φ L| * r ≤ 10 * (C + 2) * ε * r := mul_le_mul_of_nonneg_right d1 hr0.le
    have d3 : 4000 * (C + 2) * ε * (r / 400) ≤ 4000 * (C + 2) * ε * L := mul_le_mul_of_nonneg_left hLge (by positivity)
    linarith
  · have htL : t ≤ L := Nat.le_floor ht
    have e1 := hHU t htL
    have e2 : ∑ n ∈ HX (97 / 100 * r), ‖rt u i t n - ex (φ L / L * t)‖ ≤
        ∑ n ∈ HX (97 / 100 * r), (‖rt u i t n - A t‖ + 3 * (30 * C * (K / r ^ 2))) := by
      refine Finset.sum_le_sum fun n _ => ?_
      have f1 := norm_ex_sub_ex_le (φ t) (φ L / L * t)
      rw [hexφ t ht] at f1
      have f2 := norm_sub_le_norm_sub_add_norm_sub (rt u i t n) (A t) (ex (φ L / L * t))
      linarith
    rw [Finset.sum_add_distrib] at e2
    have e3 := sum_const_le (r := r) (r' := 97 / 100 * r) (x := 3 * (30 * C * (K / r ^ 2))) (by linarith) (by linarith) (by positivity)
    have e4 : 6 * r ^ 2 * (3 * (30 * C * (K / r ^ 2))) = 540 * (C * K) := by field_simp; ring
    have e5 := hA2 t ht
    have e6 : 0 ≤ C * K := mul_nonneg hC hK
    linarith
theorem single (hNC : NearConst) : ∃ C r₁ ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ r ≥ r₁, ∀ (u : Fin 3 → G → ℂ) (K ε : ℝ), Waves u r K ε → ε ≤ ε₀ → ∀ i : Fin 3,
    ∃ (l : ℝ) (c : ℂ), |l| * r ≤ C * ε ∧ ‖c‖ = 1 ∧ ∑ n ∈ HX (96 / 100 * r), ‖u i n - c * ex (l * ell i n)‖ ≤ C * K := by
  obtain ⟨C, r₁, ε₀, hC, hε₀, h⟩ := slope hNC
  obtain ⟨C', r₂, hC', h'⟩ := nearUnit hNC (τ := 1 / 400) (by norm_num)
  refine ⟨C + C' * (C + 1), max r₁ (max (2 * r₂) 1), ε₀, by positivity, hε₀, fun r hr u K ε hu hε i => ?_⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr2 : 2 * r₂ ≤ r := ((le_max_left _ _).trans (le_max_right _ _)).trans hr
  have hr0 : 1 ≤ r := ((le_max_right _ _).trans (le_max_right _ _)).trans hr
  have hK := hu.K_nonneg
  have hε0 : 0 ≤ ε := by
    by_contra hneg
    have := mul_neg_of_neg_of_pos (not_le.1 hneg) (by positivity : 0 < r ^ 2)
    linarith [hu.K_le]
  obtain ⟨l, hl, hS⟩ := h r hr1 u K ε hu hε i
  set g : G → ℂ := fun n => u i n * ex (-(l * ell i n)) with hg
  have hg1 : ∀ n, ‖g n‖ = 1 := fun n => by simp only [hg]; rw [norm_mul, hu.unit, norm_ex, one_mul]
  have hCK : 0 ≤ C * K := mul_nonneg hC hK
  have hs1 : ∀ t : ℕ, (t : ℝ) ≤ 1 / 400 * (97 / 100 * r) → ShiftLE g (97 / 100 * r) i t ((C + 1) * K) := by
    intro t _
    refine le_trans (le_of_eq ?_) (((hu.shift i t).mono (r' := 97 / 100 * r) (by linarith) (by linarith : K ≤ (C + 1) * K)))
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hg]
    rw [ell_add_smul, ell_self, mul_zero, add_zero, ← sub_mul, norm_mul, norm_ex, mul_one]
  have hs2 : ∀ t : ℕ, (t : ℝ) ≤ 1 / 400 * (97 / 100 * r) → ShiftLE g (97 / 100 * r) (i + 1) t ((C + 1) * K) := by
    intro t ht
    have a1 := hS t (by linarith)
    refine le_trans ?_ (a1.trans (by linarith : C * K ≤ (C + 1) * K))
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => norm_nonneg _)) (le_of_eq ?_)
    refine Finset.sum_congr rfl fun n _ => ?_
    simp only [hg]
    have a2 : ex (-(l * ell i (n + t • E (i + 1)))) = ex (-(l * ell i n)) * ex (-(l * t)) := by
      rw [ell_add_smul, ell_succ, ← ex_add]
      push_cast
      ring_nf
    have a3 := conj_mul_self (hu.unit i n)
    have a4 := ex_mul_neg (l * t)
    have a5 : u i (n + t • E (i + 1)) * ex (-(l * ell i (n + t • E (i + 1)))) - u i n * ex (-(l * ell i n)) =
        (rt u i t n - ex (l * t)) * (u i n * (ex (-(l * ell i n)) * ex (-(l * t)))) := by
      rw [a2, rt]
      linear_combination (-(u i (n + t • E (i + 1)) * ex (-(l * ell i n)) * ex (-(l * t)))) * a3 + u i n * ex (-(l * ell i n)) * a4
    rw [a5, norm_mul, norm_mul, norm_mul, norm_ex, norm_ex, hu.unit, mul_one, mul_one, mul_one]
  obtain ⟨c, hc, hc'⟩ := h' (97 / 100 * r) (by show r₂ ≤ _; linarith) g ((C + 1) * K) i (i + 1) (by positivity) (by fin_cases i <;> decide) hg1 hs1 hs2
  refine ⟨l, c, ?_, hc, ?_⟩
  · refine hl.trans (mul_le_mul_of_nonneg_right ?_ hε0)
    have : 0 ≤ C' * (C + 1) := by positivity
    linarith
  · have b1 : ∑ n ∈ HX (96 / 100 * r), ‖u i n - c * ex (l * ell i n)‖ ≤ ∑ n ∈ HX (99 / 100 * (97 / 100 * r)), ‖g n - c‖ := by
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n _ => ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg (HX_mono (by linarith)) (fun _ _ _ => norm_nonneg _))
      have b2 : u i n - c * ex (l * ell i n) = (g n - c) * ex (l * ell i n) := by
        simp only [hg]
        linear_combination (-(u i n)) * ex_mul_neg (l * ell i n)
      rw [b2, norm_mul, norm_ex, mul_one]
    refine b1.trans (hc'.trans ?_)
    linarith
theorem plane_eq (l : ℝ) (c : Fin 3 → ℂ) (i : Fin 3) (n : G) : plane l c i n = c i * ex (l * ell i n) := rfl
theorem planeWaves (hNC : NearConst) : PlaneWaves := by
  obtain ⟨C, r₁, ε₀, hC, hε₀, h⟩ := single hNC
  set ε₂ : ℝ := min ε₀ (1 / (100 * (C + 1))) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min hε₀ (by positivity)
  have hCε : C * ε₂ ≤ 1 / 100 := by
    have a1 : ε₂ ≤ 1 / (100 * (C + 1)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at a1
    linarith
  refine ⟨ε₂, hε₂0, 2000000 * C, max r₁ 400, by positivity, fun r hr u K hK0 hK hunit hprod hshift hmean => ?_⟩
  have hu : Waves u r K ε₂ := ⟨hK0, hK, hunit, hprod, hshift, hmean⟩
  have hr1 : r₁ ≤ r := (le_max_left _ _).trans hr
  have hr4 : 400 ≤ r := (le_max_right _ _).trans hr
  have hr0 : 0 < r := by linarith
  have hrr : 0 < r ^ 2 := by positivity
  choose l c hl hc hS using h r hr1 u K ε₂ hu (min_le_left _ _)
  have hCK : 0 ≤ C * K := mul_nonneg hC hK0
  set v : Fin 3 → G → ℂ := fun i n => c i * ex (l i * ell i n) with hv
  have hv1 : ∀ i n, ‖v i n‖ = 1 := fun i n => by simp only [hv]; rw [norm_mul, hc, norm_ex, one_mul]
  set P : G → ℂ := fun n => v 0 n * v 1 n * v 2 n with hP
  set S : G → ℝ := fun n => l 0 * ell 0 n + l 1 * ell 1 n + l 2 * ell 2 n with hSdef
  have hPS : ∀ n, P n = c 0 * c 1 * c 2 * ex (S n) := by
    intro n
    simp only [hP, hv, hSdef]
    rw [ex_add, ex_add]
    ring
  have hP1 : ∀ n, ‖P n - 1‖ ≤ ‖u 0 n - v 0 n‖ + ‖u 1 n - v 1 n‖ + ‖u 2 n - v 2 n‖ := by
    intro n
    rw [norm_sub_rev, ← hprod n]
    have a1 := norm_mul_sub_mul (a := u 0 n * u 1 n) (b := u 2 n) (a' := v 0 n * v 1 n) (b' := v 2 n) (hunit 2 n).le
      (by rw [norm_mul, hv1, hv1, one_mul])
    have a2 := norm_mul_sub_mul (a := u 0 n) (b := u 1 n) (a' := v 0 n) (b' := v 1 n) (hunit 1 n).le (hv1 0 n).le
    simp only [hP]
    linarith
  have hPsum : ∑ n ∈ HX (96 / 100 * r), ‖P n - 1‖ ≤ 3 * (C * K) := by
    refine (Finset.sum_le_sum fun n _ => hP1 n).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
    linarith [hS 0, hS 1, hS 2]
  have hsub : HX (95 / 100 * r) ⊆ HX (96 / 100 * r) := HX_mono (by linarith)
  have hPsum' : ∑ n ∈ HX (95 / 100 * r), ‖P n - 1‖ ≤ 3 * (C * K) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans hPsum
  set L : ℕ := ⌊r / 200⌋₊ with hL
  have hLle : (L : ℝ) ≤ r / 200 := Nat.floor_le (by positivity)
  have hLge : r / 400 ≤ L := by
    have := Nat.lt_floor_add_one (r / 200)
    rw [← hL] at this
    linarith
  have hL0 : (0 : ℝ) < L := by linarith
  have hlr : ∀ i, |l i| * r ≤ 1 / 100 := fun i => (hl i).trans hCε
  have hstep : ∀ (j : Fin 3) (x : ℝ), |x| * r ≤ 1 / 50 → (∀ n, S (n + L • E j) = S n + L * x) → |x| * r ≤ 24000 * (C * K / r ^ 2) := by
    intro j x hx hxS
    have a0 : |(L : ℝ) * x| = L * |x| := by rw [abs_mul, abs_of_pos hL0]
    have a1 : |(L : ℝ) * x| ≤ π := by
      rw [a0]
      have := mul_le_mul_of_nonneg_right hLle (abs_nonneg x)
      linarith [Real.pi_gt_three]
    have a2 := abs_le_of_ex a1
    have a3 : ‖ex (L * x) - 1‖ ≤ 5 * ((3 * (C * K) + 3 * (C * K)) / r ^ 2) := by
      refine le_of_sum (r' := 95 / 100 * r) (f := fun n => ‖P (n + L • E j) - 1‖ + ‖P n - 1‖) hr0 le_rfl (norm_nonneg _) (fun n _ => ?_) ?_
      · have b1 : P (n + L • E j) - P n = P n * (ex (L * x) - 1) := by
          rw [hPS, hPS, hxS, ex_add]
          ring
        have b2 : ‖P n‖ = 1 := by simp only [hP]; rw [norm_mul, norm_mul, hv1, hv1, hv1]; norm_num
        have b3 : ‖ex (L * x) - 1‖ = ‖P (n + L • E j) - P n‖ := by rw [b1, norm_mul, b2, one_mul]
        rw [b3]
        have b4 := norm_sub_le_norm_sub_add_norm_sub (P (n + L • E j)) 1 (P n)
        rwa [norm_sub_rev 1 (P n)] at b4
      · rw [Finset.sum_add_distrib]
        refine add_le_add ?_ hPsum'
        exact (sum_shift_E (r := 96 / 100 * r) (r' := 95 / 100 * r) (f := fun n => ‖P n - 1‖) (fun _ => norm_nonneg _) L j (by linarith)).trans hPsum
    rw [a0] at a2
    have a4 : (3 * (C * K) + 3 * (C * K)) / r ^ 2 = 6 * (C * K / r ^ 2) := by ring
    rw [a4] at a3
    have a5 := mul_le_mul_of_nonneg_right hLge (abs_nonneg x)
    linarith
  have hd1 : |l 2 - l 1| * r ≤ 24000 * (C * K / r ^ 2) := by
    refine hstep 0 (l 2 - l 1) ?_ (fun n => ?_)
    · have := mul_le_mul_of_nonneg_right (abs_sub (l 2) (l 1)) hr0.le
      linarith [hlr 2, hlr 1]
    · simp only [hSdef, ell_add_smul]
      simp only [ell, E_zero, Matrix.cons_val]
      push_cast
      ring
  have hd2 : |l 0 - l 2| * r ≤ 24000 * (C * K / r ^ 2) := by
    refine hstep 1 (l 0 - l 2) ?_ (fun n => ?_)
    · have := mul_le_mul_of_nonneg_right (abs_sub (l 0) (l 2)) hr0.le
      linarith [hlr 0, hlr 2]
    · simp only [hSdef, ell_add_smul]
      simp only [ell, E_one, Matrix.cons_val]
      push_cast
      ring
  set D : ℝ := 48000 * (C * K / r ^ 2) with hD
  have hD0 : 0 ≤ D := by positivity
  have hd : ∀ i, |l i - l 0| * r ≤ D := by
    intro i
    fin_cases i
    · simpa using hD0
    · change |l 1 - l 0| * r ≤ D
      have a1 := abs_add_le (l 1 - l 2) (l 2 - l 0)
      rw [abs_sub_comm (l 1) (l 2), abs_sub_comm (l 2) (l 0), show l 1 - l 2 + (l 2 - l 0) = l 1 - l 0 by ring] at a1
      have a2 := mul_le_mul_of_nonneg_right a1 hr0.le
      linarith
    · change |l 2 - l 0| * r ≤ D
      rw [abs_sub_comm]
      have : 0 ≤ C * K / r ^ 2 := by positivity
      linarith
  have hde : ∀ i, ∀ n ∈ HX (95 / 100 * r), |(l i - l 0) * ell i n| ≤ 2 * D := by
    intro i n hn
    have a1 := ell_abs hr0.le (HX_mono (by linarith) hn) i
    rw [abs_mul]
    have a2 := mul_le_mul_of_nonneg_left a1 (abs_nonneg (l i - l 0))
    linarith [hd i]
  have hc3 : ∀ n ∈ HX (95 / 100 * r), ‖c 0 * c 1 * c 2 - 1‖ ≤ ‖P n - 1‖ + 4 * D := by
    intro n hn
    have a1 : |S n| ≤ 4 * D := by
      have b1 : S n = (l 1 - l 0) * ell 1 n + (l 2 - l 0) * ell 2 n := by
        simp only [hSdef, ell, Matrix.cons_val]
        push_cast
        ring
      rw [b1]
      refine (abs_add_le _ _).trans ?_
      linarith [hde 1 n hn, hde 2 n hn]
    have a2 : ‖c 0 * c 1 * c 2 - P n‖ ≤ |S n| := by
      have b1 : c 0 * c 1 * c 2 - P n = c 0 * c 1 * c 2 * (1 - ex (S n)) := by rw [hPS]; ring
      rw [b1, norm_mul, norm_mul, norm_mul, hc, hc, hc, one_mul, one_mul, one_mul, norm_sub_rev]
      exact norm_ex_sub_one_le _
    have a3 := norm_sub_le_norm_sub_add_norm_sub (c 0 * c 1 * c 2) (P n) 1
    linarith
  set c' : Fin 3 → ℂ := ![c 0, c 1, (starRingEnd ℂ) (c 0 * c 1)] with hc'
  have hcc : ‖c 0 * c 1‖ = 1 := by rw [norm_mul, hc, hc, one_mul]
  have hc'd : ∀ i, ‖c i - c' i‖ ≤ ‖c 0 * c 1 * c 2 - 1‖ := by
    intro i
    fin_cases i
    · simp [hc']
    · simp [hc']
    · change ‖c 2 - (starRingEnd ℂ) (c 0 * c 1)‖ ≤ _
      have a1 := conj_mul_self hcc
      have a2 : c 2 - (starRingEnd ℂ) (c 0 * c 1) = (starRingEnd ℂ) (c 0 * c 1) * (c 0 * c 1 * c 2 - 1) := by
        linear_combination (-(c 2)) * a1
      rw [a2, norm_mul, norm_conj', hcc, one_mul]
  refine ⟨l 0, c', ?_, ?_, hlr 0, fun i => ?_⟩
  · intro i
    fin_cases i
    · exact hc 0
    · exact hc 1
    · change ‖(starRingEnd ℂ) (c 0 * c 1)‖ = 1
      rw [norm_conj', hcc]
  · change c 0 * c 1 * (starRingEnd ℂ) (c 0 * c 1) = 1
    rw [mul_comm]
    exact conj_mul_self hcc
  · have a1 : ∑ n ∈ HX (95 / 100 * r), ‖u i n - plane (l 0) c' i n‖ ≤
        ∑ n ∈ HX (95 / 100 * r), (‖u i n - c i * ex (l i * ell i n)‖ + ‖P n - 1‖ + 6 * D) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have b1 := norm_mul_sub_mul (a := c i) (b := ex (l i * ell i n)) (a' := c' i) (b' := ex (l 0 * ell i n)) (norm_ex _).le
        (by
          have d1 := hc'd i
          fin_cases i
          · exact (hc 0).le
          · exact (hc 1).le
          · change ‖(starRingEnd ℂ) (c 0 * c 1)‖ ≤ 1
            rw [norm_conj', hcc])
      have b2 := norm_ex_sub_ex_le (l i * ell i n) (l 0 * ell i n)
      rw [← sub_mul] at b2
      have b3 := norm_sub_le_norm_sub_add_norm_sub (u i n) (c i * ex (l i * ell i n)) (plane (l 0) c' i n)
      rw [plane_eq] at b3 ⊢
      linarith [hc'd i, hc3 n hn, hde i n hn]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at a1
    have a2 := (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)).trans (hS i)
    have a3 := sum_const_le (r := r) (r' := 95 / 100 * r) (x := 6 * D) (by linarith) (by linarith) (by positivity)
    have a4 : 6 * r ^ 2 * (6 * D) = 1728000 * (C * K) := by
      rw [hD]
      field_simp
      ring
    linarith
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Shifts2
open Real
namespace E99Hoop.Lat
noncomputable section
def rho (n : G) : G := (-n.2, n.1 - n.2)
theorem rho_add (n h : G) : rho (n + h) = rho n + rho h := by
  ext <;> simp [rho] <;> ring
theorem rho_smul_E (t : ℤ) (j : Fin 3) : rho (t • E j) = t • E (j + 1) := by
  fin_cases j <;> ext <;> simp [rho, E]
theorem rho_rho_rho (n : G) : rho (rho (rho n)) = n := by
  ext <;> simp [rho]
  ring
theorem rho_injective : Function.Injective rho := fun x y h => by
  rw [← rho_rho_rho x, ← rho_rho_rho y, h]
theorem hN_rho (n : G) : hN (rho n) = hN n := by
  simp only [hN, rho]
  rw [show 2 * -n.2 - (n.1 - n.2) = -(n.1 + n.2) by ring, show 2 * (n.1 - n.2) - -n.2 = 2 * n.1 - n.2 by ring,
    show -n.2 + (n.1 - n.2) = -(2 * n.2 - n.1) by ring, abs_neg, abs_neg]
  rw [max_comm, max_assoc]
theorem rho_mem_HX {r : ℝ} {n : G} : rho n ∈ HX r ↔ n ∈ HX r := by
  rw [mem_HX, mem_HX, hN_rho]
theorem ell_rho (i : Fin 3) (n : G) : ell (i + 1) (rho n) = ell i n := by
  fin_cases i <;> simp [ell, rho]
  ring
theorem image_rho_HX (r : ℝ) : (HX r).image rho = HX r := by
  ext n
  rw [Finset.mem_image]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact rho_mem_HX.2 hm
  · intro hn
    exact ⟨rho (rho n), rho_mem_HX.2 (rho_mem_HX.2 hn), rho_rho_rho n⟩
theorem sum_rho_HX (f : G → ℝ) (r : ℝ) : ∑ n ∈ HX r, f (rho n) = ∑ n ∈ HX r, f n := by
  conv_rhs => rw [← image_rho_HX r]
  rw [Finset.sum_image (fun _ _ _ _ h => rho_injective h)]
theorem Dh_rho (a : G → ℂ) (r : ℝ) (h : G) : Dh (fun n => a (rho n)) r h = Dh a r (rho h) := by
  rw [Dh, Dh, Finset.sum_filter, Finset.sum_filter,
    ← sum_rho_HX (fun n => if n + rho h ∈ HX r then ‖a (n + rho h) - a n‖ else 0) r]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [← rho_add, rho_mem_HX]
theorem shiftLE_rho {a : G → ℂ} {r : ℝ} {j : Fin 3} {t : ℕ} {K : ℝ} (h : ShiftLE a r (j + 1) t K) :
    ShiftLE (fun n => a (rho n)) r j t K := by
  rw [shiftLE_iff] at *
  rw [Dh_rho, rho_smul_E]
  exact h
theorem nearConst01 (τ : ℝ) (hτ : 0 < τ) : ∃ C r₁ : ℝ, 0 ≤ C ∧ ∀ r ≥ r₁, ∀ (a : G → ℂ) (K : ℝ), 0 ≤ K →
    (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r 0 t K) → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r 1 t K) →
    ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K := by
  obtain ⟨c, hc0, hc1, hc2⟩ : ∃ c : ℝ, 0 < c ∧ 2 * c ≤ τ ∧ c ≤ 1 / 200 :=
    ⟨min (τ / 2) (1 / 200), by positivity, by linarith [min_le_left (τ / 2) (1 / 200)], min_le_right _ _⟩
  set M : ℕ := ⌈4 / c⌉₊ with hM
  have hM1 : 4 / c ≤ M := Nat.le_ceil _
  set N : ℝ := 2 * M + 1 with hN
  have hN0 : 0 ≤ N := by positivity
  refine ⟨N * (M + N * (M + N * (M + 4))), max 200 (2 / c), by positivity, ?_⟩
  intro r hr a K hK h0 h1
  have hr1 : 200 ≤ r := (le_max_left _ _).trans hr
  have hr2 : 2 / c ≤ r := (le_max_right _ _).trans hr
  have hr3 : 2 ≤ c * r := by rwa [div_le_iff₀ hc0, mul_comm] at hr2
  set q : ℤ := ⌊c * r⌋ with hq
  have q1 : (q : ℝ) ≤ c * r := Int.floor_le _
  have q2 : c * r < q + 1 := Int.lt_floor_add_one _
  have q3 : (0 : ℝ) < q := by linarith
  have q4 : 0 < q := by exact_mod_cast q3
  have q5 : (q : ℝ) ≤ r / 200 := by nlinarith
  have q6 : 2 * (q : ℝ) ≤ τ * r := by nlinarith
  have q7 : 2 * r ≤ M * q := by
    have e1 : 2 * r = 4 / c * (c * r / 2) := by field_simp; ring
    rw [e1]
    exact mul_le_mul hM1 (by linarith) (by positivity) (by positivity)
  have hs : ∀ j : Fin 3, (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → ∀ s ∈ Finset.Icc (-(M : ℤ)) M, Dh a r ((s * q) • E j) ≤ M * K := by
    intro j hj s hs
    exact Dh_int_mul hK q4.le (Dh_int hj (by rw [abs_of_pos q3]; linarith)) hs
  have hl : ∀ j : Fin 3, (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) → ∀ s ∈ Finset.Icc (-(2 * q)) (2 * q), Dh a r (s • E j) ≤ K := by
    intro j hj s hs
    refine Dh_int hj (le_trans ?_ q6)
    rw [Finset.mem_Icc, ← abs_le] at hs
    exact_mod_cast hs
  have hcard : ((Finset.Icc (-(M : ℤ)) M).card : ℝ) = N := by
    rw [Int.card_Icc, hN]
    have : (((M : ℤ) + 1 - -(M : ℤ)).toNat : ℤ) = 2 * M + 1 := by rw [Int.toNat_of_nonneg (by omega)]; ring
    exact_mod_cast this
  have hBx : Bx q ⊆ HX r := by
    intro n hn
    obtain ⟨b1, b2⟩ := mem_Bx.1 hn
    rw [abs_le] at b1 b2
    rw [mem_HX_iff, abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [b1.1, b1.2, b2.1, b2.2]
  obtain ⟨A, hA⟩ := box hK q4.le hBx (hl 0 h0) (hl 1 h1)
  set S1 := (HX r).filter (fun n => |(n.1 : ℝ)| ≤ 35 / 100 * r) with hS1
  set S2 := (HX r).filter (fun n => |(n.1 : ℝ)| ≤ 35 / 100 * r ∧ |(n.2 : ℝ)| ≤ q) with hS2
  have t3 : ∑ n ∈ S2, ‖a n - A‖ ≤ N * (M * K + ∑ n ∈ Bx q, ‖a n - A‖) := by
    rw [← hcard]
    refine transport _ (fun s => (s * q) • E 0) A (Finset.filter_subset _ _) hBx (hs 0 h0) ?_
    intro n hn
    obtain ⟨_, a1, a2⟩ := Finset.mem_filter.1 hn
    obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.1) (y := 0) (M := M) q4 (by
      push_cast; rw [zero_sub, abs_neg]; linarith)
    refine ⟨s, hs1, mem_Bx.2 ⟨?_, ?_⟩⟩
    · simpa using hs2
    · simpa using a2
  have t2 : ∑ n ∈ S1, ‖a n - A‖ ≤ N * (M * K + ∑ n ∈ S2, ‖a n - A‖) := by
    rw [← hcard]
    refine transport _ (fun s => (s * q) • E 1) A (Finset.filter_subset _ _) (Finset.filter_subset _ _) (hs 1 h1) ?_
    intro n hn
    obtain ⟨a0, a1⟩ := Finset.mem_filter.1 hn
    have a2 := (HX_coord a0).2
    obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.2) (y := 0) (M := M) q4 (by
      push_cast; rw [zero_sub, abs_neg]; linarith)
    have e1 : ((n + (s * q) • E 1).1 : ℝ) = n.1 := by simp
    have e2 : |((n + (s * q) • E 1).2 : ℝ)| ≤ q := by simpa using hs2
    refine ⟨s, hs1, Finset.mem_filter.2 ⟨?_, by rw [e1]; exact a1, e2⟩⟩
    rw [mem_HX_iff, e1]
    rw [abs_le] at a1 e2
    rw [abs_le, abs_le, abs_le]
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [a1.1, a1.2, e2.1, e2.2]
  have t1 : ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ N * (M * K + ∑ n ∈ S1, ‖a n - A‖) := by
    rw [← hcard]
    refine transport _ (fun s => (s * q) • E 0) A (HX_mono (by linarith)) (Finset.filter_subset _ _) (hs 0 h0) ?_
    intro n hn
    obtain ⟨a1, a2⟩ := HX_coord hn
    rw [abs_le] at a1 a2
    have y1 : (2 : ℝ) * ((n.2 / 2 : ℤ) : ℝ) ≤ n.2 := by
      have : 2 * (n.2 / 2) ≤ n.2 := by omega
      exact_mod_cast this
    have y2 : (n.2 : ℝ) ≤ 2 * ((n.2 / 2 : ℤ) : ℝ) + 1 := by
      have : n.2 ≤ 2 * (n.2 / 2) + 1 := by omega
      exact_mod_cast this
    obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.1) (y := n.2 / 2) (M := M) q4 (by
      push_cast
      rw [abs_le]
      constructor <;> linarith [a1.1, a1.2, a2.1, a2.2])
    have e1 : ((n + (s * q) • E 0).2 : ℝ) = n.2 := by simp
    have e2 : ((n + (s * q) • E 0).1 : ℝ) = ((n.1 + s * q : ℤ) : ℝ) := by simp
    set z : ℝ := ((n.1 + s * q : ℤ) : ℝ)
    rw [abs_le] at hs2
    refine ⟨s, hs1, Finset.mem_filter.2 ⟨?_, ?_⟩⟩
    · rw [mem_HX_iff, e1, e2, abs_le, abs_le, abs_le]
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hs2.1, hs2.2, a2.1, a2.2]
    · rw [e2, abs_le]
      constructor <;> linarith [hs2.1, hs2.2, a2.1, a2.2]
  refine ⟨A, ?_⟩
  have u3 : ∑ n ∈ S2, ‖a n - A‖ ≤ N * (M * K + 4 * K) := t3.trans (by gcongr)
  have u2 : ∑ n ∈ S1, ‖a n - A‖ ≤ N * (M * K + N * (M * K + 4 * K)) := t2.trans (by gcongr)
  have u1 : ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ N * (M * K + N * (M * K + N * (M * K + 4 * K))) := t1.trans (by gcongr)
  refine u1.trans (le_of_eq ?_)
  ring
theorem nearConst : NearConst := by
  intro τ hτ
  obtain ⟨C, r₁, hC, h⟩ := nearConst01 τ hτ
  refine ⟨C, r₁, hC, fun r hr => ?_⟩
  have step : ∀ j : Fin 3, (∀ (a : G → ℂ) (K : ℝ), 0 ≤ K → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r j t K) →
      (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r (j + 1) t K) → ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K) →
      ∀ (a : G → ℂ) (K : ℝ), 0 ≤ K → (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r (j + 1) t K) →
      (∀ t : ℕ, (t : ℝ) ≤ τ * r → ShiftLE a r (j + 1 + 1) t K) → ∃ A : ℂ, ∑ n ∈ HX (99 / 100 * r), ‖a n - A‖ ≤ C * K := by
    intro j hj a K hK h1 h2
    obtain ⟨A, hA⟩ := hj (fun n => a (rho n)) K hK (fun t ht => shiftLE_rho (h1 t ht)) (fun t ht => shiftLE_rho (h2 t ht))
    exact ⟨A, by rwa [sum_rho_HX (fun n => ‖a n - A‖)] at hA⟩
  have p0 := h r hr
  have p1 := step 0 p0
  have p2 := step 1 p1
  intro a K j k hK hjk hj hk
  fin_cases j <;> fin_cases k
  · exact absurd rfl hjk
  · exact p0 a K hK hj hk
  · exact p2 a K hK hk hj
  · exact p0 a K hK hk hj
  · exact absurd rfl hjk
  · exact p1 a K hK hj hk
  · exact p2 a K hK hj hk
  · exact p1 a K hK hk hj
  · exact absurd rfl hjk
def Aset (r : ℝ) (i : Fin 3) : Finset G := (HX (115 / 100 * r)).filter fun n => |(ell i n : ℝ)| ≤ 575 / 1000 * r
def Reach (r : ℝ) (q : ℤ) (i : Fin 3) : Prop :=
  ∀ n ∈ Aset r i, ∃ s ∈ Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ), n + (s * q) • E i ∈ HX (9 / 10 * r)
theorem reach_zero {r : ℝ} {q : ℤ} (hr : 200 ≤ r) (q1 : (q : ℝ) ≤ r / 100) (q2 : r / 200 ≤ q) : Reach r q 0 := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
  have h2' : |(n.2 : ℝ)| ≤ 575 / 1000 * r := by simpa [ell] using h2
  have a1 := (HX_coord h1).1
  rw [abs_le] at a1 h2'
  have q3 : (0 : ℝ) < q := by linarith
  have q4 : 0 < q := by exact_mod_cast q3
  have y1 : (2 : ℝ) * ((n.2 / 2 : ℤ) : ℝ) ≤ n.2 := by
    have : 2 * (n.2 / 2) ≤ n.2 := by omega
    exact_mod_cast this
  have y2 : (n.2 : ℝ) ≤ 2 * ((n.2 / 2 : ℤ) : ℝ) + 1 := by
    have : n.2 ≤ 2 * (n.2 / 2) + 1 := by omega
    exact_mod_cast this
  obtain ⟨s, hs1, hs2⟩ := exists_step (x := n.1) (y := n.2 / 2) (M := 400) q4 (by
    push_cast
    rw [abs_le]
    constructor <;> linarith [a1.1, a1.2, h2'.1, h2'.2])
  have e1 : ((n + (s * q) • E 0).2 : ℝ) = n.2 := by simp
  have e2 : ((n + (s * q) • E 0).1 : ℝ) = ((n.1 + s * q : ℤ) : ℝ) := by simp
  refine ⟨s, hs1, ?_⟩
  set z : ℝ := ((n.1 + s * q : ℤ) : ℝ)
  rw [abs_le] at hs2
  rw [mem_HX_iff, e1, e2, abs_le, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hs2.1, hs2.2, h2'.1, h2'.2]
theorem reach_succ {r : ℝ} {q : ℤ} {i : Fin 3} (h : Reach r q i) : Reach r q (i + 1) := by
  intro n hn
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hn
  obtain ⟨m, rfl⟩ : ∃ m, rho m = n := ⟨rho (rho n), rho_rho_rho n⟩
  rw [rho_mem_HX] at h1
  rw [ell_rho] at h2
  obtain ⟨s, hs, hs'⟩ := h m (Finset.mem_filter.2 ⟨h1, h2⟩)
  refine ⟨s, hs, ?_⟩
  rw [← rho_smul_E, ← rho_add, rho_mem_HX]
  exact hs'
theorem reach {r : ℝ} {q : ℤ} (hr : 200 ≤ r) (q1 : (q : ℝ) ≤ r / 100) (q2 : r / 200 ≤ q) (i : Fin 3) : Reach r q i := by
  have h0 := reach_zero hr q1 q2
  have h1 := reach_succ h0
  have h2 := reach_succ h1
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
theorem two_small {r : ℝ} {n : G} (hn : n ∈ HX (115 / 100 * r)) : ∃ i j, i ≠ j ∧ n ∈ Aset r i ∧ n ∈ Aset r j := by
  have hA : ∀ i, |(ell i n : ℝ)| ≤ 575 / 1000 * r → n ∈ Aset r i := fun i h => Finset.mem_filter.2 ⟨hn, h⟩
  obtain ⟨h1, h2, h3⟩ := mem_HX_iff.1 hn
  have e0 : (ell 0 n : ℝ) = n.2 := by simp [ell]
  have e1 : (ell 1 n : ℝ) = -n.1 := by simp [ell]
  have e2 : (ell 2 n : ℝ) = n.1 - n.2 := by simp [ell]
  rw [abs_le] at h1 h2 h3
  by_cases c0 : |(ell 0 n : ℝ)| ≤ 575 / 1000 * r
  · by_cases c1 : |(ell 1 n : ℝ)| ≤ 575 / 1000 * r
    · exact ⟨0, 1, by decide, hA 0 c0, hA 1 c1⟩
    · refine ⟨0, 2, by decide, hA 0 c0, hA 2 ?_⟩
      rw [e1, not_le, lt_abs] at c1
      rw [e2, abs_le]
      rw [e0, abs_le] at c0
      rcases c1 with c | c <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, c0.1, c0.2]
  · rw [e0, not_le, lt_abs] at c0
    refine ⟨1, 2, by decide, hA 1 ?_, hA 2 ?_⟩
    · rw [e1, abs_le]
      rcases c0 with c | c <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    · rw [e2, abs_le]
      rcases c0 with c | c <;> constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
theorem carry : Carry := by
  refine ⟨801, 200, by norm_num, ?_⟩
  intro r hr W K K' hK hK' hW hW'
  set q : ℤ := ⌊r / 100⌋ with hq
  have q1 : (q : ℝ) ≤ r / 100 := Int.floor_le _
  have q2 : r / 100 < q + 1 := Int.lt_floor_add_one _
  have q3 : r / 200 ≤ q := by linarith
  refine ⟨Aset r, fun n hn => two_small hn, fun i => ⟨Finset.filter_subset _ _, ?_⟩⟩
  have hr' : (200 : ℝ) ≤ r := hr
  have h1 := transport (a := W i) (r := 115 / 100 * r) (B := K) (S := Aset r i) (S' := HX (9 / 10 * r))
    (Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ)) (fun s => (s * q) • E i) 1 (Finset.filter_subset _ _) (HX_mono (by linarith))
    (fun s _ => Dh_int (L := |((s * q : ℤ) : ℝ)|) (fun t _ => hW i t) le_rfl) (reach hr' q1 q3 i)
  have hcard : ((Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ)).card : ℝ) = 801 := by
    have h : (Finset.Icc (-((400 : ℕ) : ℤ)) (400 : ℕ)).card = 801 := by
      rw [Int.card_Icc]
      rfl
    rw [h]
    norm_num
  rw [hcard] at h1
  refine h1.trans ?_
  have := hW' i
  gcongr
end
end E99Hoop.Lat
end

section -- E99Hoop.Lattice.Turn
open scoped EuclideanGeometry
open Real
namespace E99Hoop.Lat
noncomputable section
theorem inner_av_dv (θ θ' : ℝ) (i j : Fin 3) :
    inner ℝ (av θ' i) (dv θ j) = 2 / √3 * Real.cos (θ' - θ + 2 * π * (i.val : ℝ) / 3 - 2 * π * (j.val : ℝ) / 3) := by
  rw [av, dv, dv, real_inner_smul_left, inner_e_e]
  congr 2
  ring
theorem phase_step (θ ω : ℝ) (i j : Fin 3) :
    2 * π * (inner ℝ (av (θ + ω) i) (dv θ j) - inner ℝ (av θ i) (dv θ j)) = ph ω (i - j) := by
  have key : ∀ x : ℝ, Real.cos (x + 2 * π * (i.val : ℝ) / 3 - 2 * π * (j.val : ℝ) / 3) = Real.cos (x + 2 * π * ((i - j).val : ℝ) / 3) := by
    intro x
    have h : ∀ a b : Fin 3, (a.val : ℤ) - b.val = (a - b).val ∨ (a.val : ℤ) - b.val + 3 = (a - b).val := by decide
    rcases h i j with h1 | h1
    · have h2 : (i.val : ℝ) - j.val = (i - j).val := by exact_mod_cast h1
      rw [← h2]
      congr 1
      ring
    · have h2 : (i.val : ℝ) - j.val + 3 = (i - j).val := by exact_mod_cast h1
      rw [← h2, ← Real.cos_add_two_pi]
      congr 1
      ring
  have k0 := key 0
  rw [zero_add, zero_add] at k0
  rw [inner_av_dv, inner_av_dv, sub_self, zero_add, add_sub_cancel_left, key ω, k0, ph]
  ring
theorem rel_node (θ ω : ℝ) (o o' x : R2d) (i : Fin 3) (n : G) :
    rel θ o (θ + ω) o' i (nd θ x n) =
      rel θ o (θ + ω) o' i x * Complex.exp (Complex.I * ((n.1 * ph ω (i - 0) + n.2 * ph ω (i - 1) : ℝ) : ℂ)) := by
  rw [rel, rel, ← Complex.exp_add, ← mul_add, ← Complex.ofReal_add]
  congr 3
  rw [← phase_step θ ω i 0, ← phase_step θ ω i 1, nd]
  rw [show x + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) - o' = (x - o') + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) by abel,
    show x + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) - o = (x - o) + ((n.1 : ℝ) • dv θ 0 + (n.2 : ℝ) • dv θ 1) by abel]
  simp only [inner_add_right, real_inner_smul_right]
  ring
theorem dv_sum (θ : ℝ) : dv θ 0 + dv θ 1 + dv θ 2 = 0 := by
  have h1 : ∀ x : ℝ, Real.cos x + Real.cos (x + 2 * π * (1 : ℝ) / 3) + Real.cos (x + 2 * π * (2 : ℝ) / 3) = 0 := by
    intro x
    rw [Real.cos_add, Real.cos_add, cos_third, sin_third, cos_two_third, sin_two_third]
    ring
  have h2 : ∀ x : ℝ, Real.sin x + Real.sin (x + 2 * π * (1 : ℝ) / 3) + Real.sin (x + 2 * π * (2 : ℝ) / 3) = 0 := by
    intro x
    rw [Real.sin_add, Real.sin_add, cos_third, sin_third, cos_two_third, sin_two_third]
    ring
  apply ext2
  · have := h1 (θ + π / 2)
    simpa [dv] using this
  · have := h2 (θ + π / 2)
    simpa [dv] using this
theorem av_sum (θ : ℝ) : av θ 0 + av θ 1 + av θ 2 = 0 := by
  rw [av, av, av, ← smul_add, ← smul_add, dv_sum, smul_zero]
theorem rel_prod (θ : ℝ) (o : R2d) (θ' : ℝ) (o' z : R2d) : rel θ o θ' o' 0 z * rel θ o θ' o' 1 z * rel θ o θ' o' 2 z = 1 := by
  have h : ∀ (α : ℝ) (v : R2d), inner ℝ (av α 0) v + inner ℝ (av α 1) v + inner ℝ (av α 2) v = 0 := by
    intro α v
    rw [← inner_add_left, ← inner_add_left, av_sum, inner_zero_left]
  rw [rel, rel, rel, ← Complex.exp_add, ← Complex.exp_add, ← mul_add, ← mul_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
  rw [show 2 * π * (inner ℝ (av θ' 0) (z - o') - inner ℝ (av θ 0) (z - o)) + 2 * π * (inner ℝ (av θ' 1) (z - o') - inner ℝ (av θ 1) (z - o)) +
      2 * π * (inner ℝ (av θ' 2) (z - o') - inner ℝ (av θ 2) (z - o)) = 0 by
    linear_combination 2 * π * h θ' (z - o') - 2 * π * h θ (z - o)]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
theorem exists_inner_av (θ s t : ℝ) : ∃ w : R2d, inner ℝ (av θ 0) w = s ∧ inner ℝ (av θ 1) w = t := by
  have h00 : inner ℝ (av θ 0) (dv θ 0) = 2 / √3 := by
    rw [inner_av_dv]
    simp
  have h11 : inner ℝ (av θ 1) (dv θ 1) = 2 / √3 := by
    rw [inner_av_dv]
    simp
  have h01 : inner ℝ (av θ 0) (dv θ 1) = 2 / √3 * -(1 / 2) := by
    rw [inner_av_dv, ← cos_third, ← Real.cos_neg]
    congr 2
    simp
  have h10 : inner ℝ (av θ 1) (dv θ 0) = 2 / √3 * -(1 / 2) := by
    rw [inner_av_dv, ← cos_third]
    congr 2
    simp
  have h3 := sqrt3_pos
  refine ⟨(√3 / 2 * (4 / 3) * (s + t / 2)) • dv θ 0 + (√3 / 2 * (4 / 3) * (t + s / 2)) • dv θ 1, ?_, ?_⟩
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h00, h01]
    field_simp
    ring
  · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, h10, h11]
    field_simp
    ring
theorem exists_arg {c : ℂ} (hc : ‖c‖ = 1) : ∃ t : ℝ, c = Complex.exp (Complex.I * (t : ℂ)) := by
  refine ⟨Complex.arg c, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [hc, Complex.ofReal_one, one_mul] at h
  rw [mul_comm, h]
theorem exists_shift (θ θ' : ℝ) (o x : R2d) (c : Fin 3 → ℂ) (hc : ∀ i, ‖c i‖ = 1) (hp : c 0 * c 1 * c 2 = 1) :
    ∃ o' : R2d, ∀ i, rel θ o θ' o' i x = c i := by
  obtain ⟨t0, h0⟩ := exists_arg (hc 0)
  obtain ⟨t1, h1⟩ := exists_arg (hc 1)
  obtain ⟨w, w0, w1⟩ := exists_inner_av θ' (t0 / (2 * π) + inner ℝ (av θ 0) (x - o)) (t1 / (2 * π) + inner ℝ (av θ 1) (x - o))
  have hpi := Real.pi_pos.ne'
  have r0 : rel θ o θ' (x - w) 0 x = c 0 := by
    rw [rel, sub_sub_cancel, w0, h0, add_sub_cancel_right]
    congr 3
    field_simp
  have r1 : rel θ o θ' (x - w) 1 x = c 1 := by
    rw [rel, sub_sub_cancel, w1, h1, add_sub_cancel_right]
    congr 3
    field_simp
  have r2 : rel θ o θ' (x - w) 2 x = c 2 := by
    have h := rel_prod θ o θ' (x - w) x
    rw [r0, r1, ← hp] at h
    refine mul_left_cancel₀ (mul_ne_zero ?_ ?_) h
    · rw [h0]; exact Complex.exp_ne_zero _
    · rw [h1]; exact Complex.exp_ne_zero _
  refine ⟨x - w, fun i => ?_⟩
  fin_cases i
  · exact r0
  · exact r1
  · exact r2
theorem phase_sub_le {ω l : ℝ} (hω : 2 * π * Real.sin ω = l) (n : G) (i : Fin 3) :
    |(n.1 * ph ω (i - 0) + n.2 * ph ω (i - 1)) - l * ell i n| ≤ 4 * (2 * π * √3 / 3 * (1 - Real.cos ω)) * hN n := by
  have hq0 : 0 ≤ 2 * π * √3 / 3 * (1 - Real.cos ω) :=
    mul_nonneg (by positivity) (by linarith [Real.cos_le_one ω])
  have p0 := ph_zero ω
  have p1 := ph_one ω
  have p2 := ph_two ω
  rw [hω] at p1 p2
  set q := 2 * π * √3 / 3 * (1 - Real.cos ω) with hq
  have hn : n ∈ HX (hN n) := mem_HX.2 le_rfl
  obtain ⟨a1, a2⟩ := HX_coord hn
  have hN0 : (0 : ℝ) ≤ hN n := by exact_mod_cast hN_nonneg n
  have b1 := mul_le_mul_of_nonneg_left (abs_le.1 a1).1 hq0
  have b2 := mul_le_mul_of_nonneg_left (abs_le.1 a1).2 hq0
  have b3 := mul_le_mul_of_nonneg_left (abs_le.1 a2).1 hq0
  have b4 := mul_le_mul_of_nonneg_left (abs_le.1 a2).2 hq0
  have b5 := mul_nonneg hq0 hN0
  fin_cases i
  · change |(n.1 * ph ω 0 + n.2 * ph ω 2) - l * (n.2 : ℤ)| ≤ _
    rw [p0, p2, abs_le]
    constructor <;> linarith
  · change |(n.1 * ph ω 1 + n.2 * ph ω 0) - l * ((-n.1 : ℤ) : ℝ)| ≤ _
    rw [p0, p1, abs_le]
    push_cast
    constructor <;> linarith
  · change |(n.1 * ph ω 2 + n.2 * ph ω 1) - l * ((n.1 - n.2 : ℤ) : ℝ)| ≤ _
    rw [p1, p2, abs_le]
    push_cast
    constructor <;> linarith
theorem turnLattice : TurnLattice := by
  refine ⟨4 * (2 * π * √3 / 3), by positivity, fun θ o x l c hl hc hp => ?_⟩
  have hpi := Real.pi_gt_three
  have hl' := abs_le.1 hl
  set ω := Real.arcsin (l / (2 * π)) with hωdef
  have hsin : Real.sin ω = l / (2 * π) := by
    refine Real.sin_arcsin ?_ ?_
    · rw [le_div_iff₀ Real.two_pi_pos]; linarith [hl'.1]
    · rw [div_le_iff₀ Real.two_pi_pos]; linarith [hl'.2]
  have hs : 2 * π * Real.sin ω = l := by
    rw [hsin]
    field_simp
  have hω : |ω| ≤ |l| := by
    have h1 : |ω| ≤ π / 2 := abs_le.2 ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have h2 := Real.mul_abs_le_abs_sin h1
    have h3 : |l| = 2 * π * |Real.sin ω| := by rw [← hs, abs_mul, abs_of_pos Real.two_pi_pos]
    have h4 : 4 * |ω| = 2 * π * (2 / π * |ω|) := by field_simp; ring
    have h5 := mul_le_mul_of_nonneg_left h2 Real.two_pi_pos.le
    linarith [abs_nonneg ω]
  obtain ⟨o', ho'⟩ := exists_shift θ (θ + ω) o x c hc hp
  refine ⟨ω, o', hω, fun n i => ?_⟩
  have hN0 : (0 : ℝ) ≤ hN n := by exact_mod_cast hN_nonneg n
  have hcos : 1 - Real.cos ω ≤ l ^ 2 := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := ω)
    have h2 : ω ^ 2 ≤ l ^ 2 := sq_le_sq.2 hω
    linarith [sq_nonneg ω]
  rw [rel_node, ho', plane, ← mul_sub, norm_mul, hc, one_mul]
  refine (norm_cexp_sub_le _ _).trans ((phase_sub_le hs n i).trans ?_)
  have h3 : 0 ≤ 4 * (2 * π * √3 / 3) := by positivity
  calc 4 * (2 * π * √3 / 3 * (1 - Real.cos ω)) * hN n = 4 * (2 * π * √3 / 3) * (1 - Real.cos ω) * hN n := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcos h3) hN0
end
end E99Hoop.Lat
end

section -- E99Hoop.Wave.Tables
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
structure IntWave where
  p : ℤ
  q : ℤ
  c : ℤ × ℤ
  α : List (ℤ × ℤ)
  β : List (ℤ × ℤ)
def coef20 (x : ℤ × ℤ) : ℂ := ⟨(x.1 : ℝ) / 1048576, (x.2 : ℝ) / 1048576⟩
def IntWave.toCoef (r : IntWave) : WaveCoef where
  p := r.p
  q := r.q
  c := coef20 r.c
  deg := r.α.length
  α j := coef20 (r.α.getD j (0, 0))
  β j := coef20 (r.β.getD j (0, 0))
theorem tableP_int (T : List IntWave) : tableP (T.map IntWave.toCoef) =
    (π / 1048576) • !₂[(((T.map fun r => r.c.1 * r.p).sum : ℤ) : ℝ), (((T.map fun r => r.c.1 * (2 * r.q - r.p)).sum : ℤ) : ℝ) / √3] := by
  induction T with
  | nil =>
    apply ext2 <;> simp [tableP]
  | cons r T ih =>
    have h : tableP ((r :: T).map IntWave.toCoef) = r.toCoef.vecP + tableP (T.map IntWave.toCoef) := by simp [tableP]
    rw [h, ih]
    apply ext2
    · simp [WaveCoef.vecP, WaveCoef.k, IntWave.toCoef, coef20]
      ring
    · simp [WaveCoef.vecP, WaveCoef.k, IntWave.toCoef, coef20]
      ring
def tableR : List IntWave := [
  ⟨-1, 0, (18800, 6625), [(-3375, 513), (1436, 367), (1637, 739)], [(-431, -4675), (-104, 352), (1031, 111)]⟩,
  ⟨1, 1, (18800, 6625), [(3375, -513), (-1436, -367), (-1637, -739)], [(-431, -4675), (-104, 352), (1031, 111)]⟩,
  ⟨0, 1, (23470, -17296), [(0, 0), (0, 0), (0, 0)], [(-27927, 763), (-9901, 1660), (-3732, -516)]⟩,
  ⟨-2, -1, (0, 1150), [(2748, 0), (442, 0), (-1486, 0)], [(0, -4489), (0, -1483), (0, -491)]⟩,
  ⟨-1, 1, (2795, 1779), [(-2526, -3358), (364, 207), (-126, 773)], [(-1153, -5021), (-2194, -154), (-430, -399)]⟩,
  ⟨1, 2, (2795, 1779), [(2526, 3358), (-364, -207), (126, -773)], [(-1153, -5021), (-2194, -154), (-430, -399)]⟩,
  ⟨-2, 0, (1712, -129), [(-611, -1523), (-1088, -243), (-308, -15)], [(-2646, -774), (-1789, 1801), (-382, 158)]⟩,
  ⟨2, 2, (1712, -129), [(611, 1523), (1088, 243), (308, 15)], [(-2646, -774), (-1789, 1801), (-382, 158)]⟩,
  ⟨0, 2, (1009, -2401), [(0, 0), (0, 0), (0, 0)], [(-8090, -2162), (1598, -2028), (-1078, 441)]⟩,
  ⟨-3, -1, (-189, 159), [(-679, 1008), (1200, -146), (518, 162)], [(2105, -2085), (1035, -744), (90, -852)]⟩,
  ⟨3, 2, (-189, 159), [(679, -1008), (-1200, 146), (-518, -162)], [(2105, -2085), (1035, -744), (90, -852)]⟩,
  ⟨-2, 1, (510, 432), [(1098, -179), (928, -438), (-472, 262)], [(-244, -3473), (-1000, -1656), (248, -295)]⟩,
  ⟨2, 3, (510, 432), [(-1098, 179), (-928, 438), (472, -262)], [(-244, -3473), (-1000, -1656), (248, -295)]⟩,
  ⟨-1, 2, (533, 555), [(1347, 351), (-489, -169), (-47, -255)], [(691, -3160), (598, -1144), (-102, 262)]⟩,
  ⟨1, 3, (533, 555), [(-1347, -351), (489, 169), (47, 255)], [(691, -3160), (598, -1144), (-102, 262)]⟩,
  ⟨-3, 0, (-63, 25), [(-216, -31), (-34, 762), (5, 139)], [(1270, 684), (924, 0), (415, 242)]⟩,
  ⟨3, 3, (-63, 25), [(216, 31), (34, -762), (-5, -139)], [(1270, 684), (924, 0), (415, 242)]⟩,
  ⟨0, 3, (110, -132), [(0, 0), (0, 0), (0, 0)], [(-2265, 854), (-674, 355), (114, -811)]⟩,
  ⟨-4, -2, (0, -19), [(-143, 0), (-773, 0), (232, 0)], [(0, 1493), (0, 764), (0, -387)]⟩,
  ⟨-2, 2, (107, 358), [(4, 405), (-108, 399), (-28, -120)], [(2106, -991), (663, -44), (119, 96)]⟩,
  ⟨2, 4, (107, 358), [(-4, -405), (108, -399), (28, 120)], [(2106, -991), (663, -44), (119, 96)]⟩]
def tableA : List IntWave := [
  ⟨0, 1, (0, 18300), [(5843, 0), (316, 0), (923, 0)], [(0, -9523), (0, -10163), (0, -5636)]⟩,
  ⟨1, 1, (21900, -10448), [(1133, 2335), (392, 991), (42, 156)], [(-10574, -4959), (-3407, -118), (-2378, -719)]⟩,
  ⟨1, 0, (21900, -10448), [(-1133, -2335), (-392, -991), (-42, -156)], [(-10574, -4959), (-3407, -118), (-2378, -719)]⟩,
  ⟨1, 2, (-795, 483), [(-1159, -2221), (853, 34), (-742, 438)], [(43, -170), (1808, 248), (1018, 349)]⟩,
  ⟨1, -1, (-795, 483), [(1159, 2221), (-853, -34), (742, -438)], [(43, -170), (1808, 248), (1018, 349)]⟩,
  ⟨2, 1, (4450, -711), [(0, 0), (0, 0), (0, 0)], [(-3302, -3100), (-2016, 3209), (-1661, -644)]⟩,
  ⟨0, 2, (0, 595), [(3474, 0), (-430, 0), (-253, 0)], [(0, -2157), (0, -1871), (0, -718)]⟩,
  ⟨2, 2, (2007, -1856), [(-365, -1750), (234, 63), (351, 311)], [(-3672, -1158), (2004, 350), (-175, -349)]⟩,
  ⟨2, 0, (2007, -1856), [(365, 1750), (-234, -63), (-351, -311)], [(-3672, -1158), (2004, 350), (-175, -349)]⟩,
  ⟨1, 3, (253, -120), [(1438, 1182), (-298, -93), (-299, -204)], [(846, -1059), (1155, 248), (91, -188)]⟩,
  ⟨1, -2, (253, -120), [(-1438, -1182), (298, 93), (299, 204)], [(846, -1059), (1155, 248), (91, -188)]⟩,
  ⟨2, 3, (591, -99), [(417, 872), (-140, -768), (339, 136)], [(-414, -886), (290, 321), (-113, 530)]⟩,
  ⟨2, -1, (591, -99), [(-417, -872), (140, 768), (-339, -136)], [(-414, -886), (290, 321), (-113, 530)]⟩,
  ⟨3, 2, (1517, 1047), [(1591, -1229), (239, -525), (-390, 30)], [(-1315, -4807), (-239, -769), (654, -536)]⟩,
  ⟨3, 1, (1517, 1047), [(-1591, 1229), (-239, 525), (390, -30)], [(-1315, -4807), (-239, -769), (654, -536)]⟩,
  ⟨0, 3, (0, 234), [(-293, 0), (109, 0), (237, 0)], [(0, 1488), (0, 390), (0, 29)]⟩,
  ⟨3, 3, (-102, 400), [(-407, 555), (49, 228), (-40, 655)], [(-1237, -470), (-896, 171), (13, -391)]⟩,
  ⟨3, 0, (-102, 400), [(407, -555), (-49, -228), (40, -655)], [(-1237, -470), (-896, 171), (13, -391)]⟩,
  ⟨2, 4, (99, 109), [(553, 618), (-73, -51), (-16, -161)], [(47, -622), (371, 212), (144, 97)]⟩,
  ⟨2, -2, (99, 109), [(-553, -618), (73, 51), (16, 161)], [(47, -622), (371, 212), (144, 97)]⟩,
  ⟨4, 2, (-117, 735), [(0, 0), (0, 0), (0, 0)], [(2447, -1817), (1026, -104), (73, 571)]⟩]
def phiR : R2d → R2d → ℝ := tablePhi (tableR.map IntWave.toCoef)
def phiA : R2d → R2d → ℝ := tablePhi (tableA.map IntWave.toCoef)
def pR : ℝ := 15349 * π / (131072 * √3)
def pA : ℝ := 35213 * π / 524288
theorem tableP_R : tableP (tableR.map IntWave.toCoef) = pR • e (π / 2) := by
  have h1 : (tableR.map fun r => r.c.1 * r.p).sum = 0 := by decide
  have h2 : (tableR.map fun r => r.c.1 * (2 * r.q - r.p)).sum = 122792 := by decide
  rw [tableP_int, h1, h2]
  apply ext2
  · simp
  · simp [pR]
    ring
theorem tableP_A : tableP (tableA.map IntWave.toCoef) = pA • e 0 := by
  have h1 : (tableA.map fun r => r.c.1 * r.p).sum = 70426 := by decide
  have h2 : (tableA.map fun r => r.c.1 * (2 * r.q - r.p)).sum = 0 := by decide
  rw [tableP_int, h1, h2]
  apply ext2
  · simp [pA]
    ring
  · simp
end
end E99Hoop
end

section -- E99Hoop.Wave.Turn
open scoped EuclideanGeometry
open Real
namespace E99Hoop
noncomputable section
def unturn (θ : ℝ) (o p : R2d) : R2d := rot (-θ) (p - o)
def turnPhi (θ : ℝ) (o : R2d) (Φ : R2d → R2d → ℝ) (p q : R2d) : ℝ := Φ (unturn θ o p) (unturn θ o q)
theorem dist_unturn (θ : ℝ) (o p q : R2d) : dist (unturn θ o p) (unturn θ o q) = dist p q := by
  rw [unturn, unturn, dist_rot, dist_sub_right]
theorem unturn_add (θ : ℝ) (o p v : R2d) : unturn θ o (p + v) = unturn θ o p + rot (-θ) v := by
  rw [unturn, unturn, ← rot_add]
  congr 1
  abel
theorem unturn_add_e (θ : ℝ) (o p : R2d) (t : ℝ) : unturn θ o (p + e t) = unturn θ o p + e (t - θ) := by
  rw [unturn_add, rot_e, sub_eq_add_neg]
theorem unturn_sub (θ : ℝ) (o p q : R2d) : unturn θ o q - unturn θ o p = rot (-θ) (q - p) := by
  rw [unturn, unturn, ← rot_sub, sub_sub_sub_cancel_right]
theorem unturn_mem (θ : ℝ) (o : R2d) {p : R2d} (hp : p ∈ unitLattice θ o) : unturn θ o p ∈ unitLattice 0 0 := by
  have h1 : p - o ∈ unitLattice θ 0 := by
    rw [mem_unitLattice_iff_sub, sub_zero]
    exact mem_unitLattice_iff_sub.1 hp
  have h2 := rot_mem_unitLattice (-θ) h1
  have h3 : rot (-θ) (0 : R2d) = 0 := by simp [rot]
  rwa [h3, add_neg_cancel] at h2
theorem cross_rot (θ : ℝ) (v w : R2d) : cross (rot θ v) (rot θ w) = cross v w := by
  simp only [cross, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord]
  linear_combination (v 0 * w 1 - v 1 * w 0) * Real.sin_sq_add_cos_sq θ
theorem inner_J_rot_neg (θ : ℝ) (P v : R2d) : inner ℝ P (J (rot (-θ) v)) = inner ℝ (rot θ P) (J v) := by
  simp only [inner_eq, rot, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, J_zero_coord, J_one_coord, Real.cos_neg, Real.sin_neg]
  ring
theorem CondC.turn {Φ : R2d → R2d → ℝ} (h : CondC Φ) (θ : ℝ) (o : R2d) : CondC (turnPhi θ o Φ) := by
  intro p q r ha hc
  have h1 := h (unturn θ o p) (unturn θ o q) (unturn θ o r) (ha.map _ (dist_unturn θ o)) (by
    unfold Ccw at hc ⊢
    rwa [unturn_sub, unturn_sub, cross_rot])
  rwa [ex_isometry _ (dist_unturn θ o)] at h1
theorem exists_unit_step {θ : ℝ} {o p q : R2d} (hp : p ∈ unitLattice θ o) (hq : q ∈ unitLattice θ o) (h1 : dist p q = 1) :
    ∃ m : ℤ, q = p + e (θ + m * (π / 3)) := by
  have hn : ‖q - p‖ = 1 := by rwa [← dist_eq_norm, dist_comm]
  obtain ⟨m, -, hm⟩ := exists_e_of_mem_latVec (sub_mem_latVec hq hp) hn
  exact ⟨m, by rw [← sub_eq_iff_eq_add', hm]; simp⟩
theorem PreWave.toWave {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ} (h : PreWave Φ P C) (hC : CondC Φ) (θ : ℝ) (o : R2d) :
    Wave θ o (turnPhi θ o Φ) (rot θ P) C where
  odd p q := h.odd _ _
  bdd p q hpq := h.bdd _ _ (by rwa [dist_unturn])
  lip p q p' q' h1 h2 := by
    have := h.lip (unturn θ o p) (unturn θ o q) (unturn θ o p') (unturn θ o q') (by rwa [dist_unturn]) (by rwa [dist_unturn])
    rwa [dist_unturn, dist_unturn] at this
  cond := hC.turn θ o
  frame p hp q hq h1 := by
    rw [turnPhi, h.frame _ (unturn_mem θ o hp) _ (unturn_mem θ o hq) (by rwa [dist_unturn]), unturn_sub, inner_J_rot_neg]
  turned θ' o' hθ := by
    rw [← tiltDist_sub_zero] at hθ
    obtain ⟨f, hf, h1⟩ := h.turned (θ' - θ) hθ
    refine ⟨fun z => f (unturn θ o z), fun z => ?_, fun p hp q hq hd => ?_⟩
    · rw [← tiltDist_sub_zero]
      exact hf _
    · obtain ⟨m, rfl⟩ := exists_unit_step hp hq hd
      have h2 := h1 (unturn θ o p) m
      rwa [show θ' - θ + m * (π / 3) = θ' + m * (π / 3) - θ by ring, ← unturn_add_e] at h2
  chain z t m ζ hζ h1 h2 h3 h4 ψ := by
    refine h.chain (fun j => unturn θ o (z j)) (fun j => t j - θ) m ζ hζ (fun j hj => ?_) (fun i j hij hj => ?_) (fun j hj => ?_)
      (fun j hj => ?_) ψ
    · rw [h1 j hj, unturn_add_e]
    · exact sub_le_sub_right (h2 i j hij hj) θ
    · linarith [h3 j hj]
    · rw [tiltDist_sub_zero]
      exact h4 j hj
theorem tiltDist_add_int_right (α β : ℝ) (k : ℤ) : tiltDist α (β + k * (π / 3)) = tiltDist α β := by
  rw [tiltDist_comm, tiltDist_add_int_left, tiltDist_comm]
theorem Wave.turn_sixty {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C : ℝ} (j : ℤ) (h : Wave (θ + j * (π / 3)) o Φ P C) :
    Wave θ o Φ P C where
  odd := h.odd
  bdd := h.bdd
  lip := h.lip
  cond := h.cond
  frame := by simpa only [unitLattice_add_int_mul] using h.frame
  turned := by simpa only [tiltDist_add_int_right] using h.turned
  chain := by simpa only [tiltDist_add_int_right] using h.chain
theorem Wave.mono {θ : ℝ} {o : R2d} {Φ : R2d → R2d → ℝ} {P : R2d} {C D : ℝ} (h : Wave θ o Φ P C) (hD : C ≤ D) : Wave θ o Φ P D where
  odd := h.odd
  bdd p q hpq := (h.bdd p q hpq).trans hD
  lip p q p' q' h1 h2 := (h.lip p q p' q' h1 h2).trans (mul_le_mul_of_nonneg_right hD (by positivity))
  cond := h.cond
  frame := h.frame
  turned θ' o' hθ := by
    obtain ⟨f, hf, h1⟩ := h.turned θ' o' hθ
    exact ⟨f, fun z => (hf z).trans (div_le_div_of_nonneg_right hD hθ.le), h1⟩
  chain z t m ζ hζ h1 h2 h3 h4 ψ := (h.chain z t m ζ hζ h1 h2 h3 h4 ψ).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD hζ.le) (by positivity))
end
end E99Hoop
end

section -- E99Hoop.SecOne.Strip
open scoped EuclideanGeometry
open scoped Classical
namespace E99Hoop.SecOne
noncomputable section
def dart (X : Finset R2d) (p : R2d × R2d) (k : ℕ) : R2d × R2d := (stepL X)^[k] p
def midpt (p : R2d × R2d) : R2d := (1 / 2 : ℝ) • (p.1 + p.2)
def mids (X : Finset R2d) (p : R2d × R2d) (k : ℕ) : R2d := midpt (dart X p k)
def revDart (p : R2d × R2d) : R2d × R2d := (p.2, p.1)
def hopLen (X : Finset R2d) (p : R2d × R2d) : ℕ :=
  if h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q then Nat.find h else 0
def IsStrip (X : Finset R2d) (p : R2d × R2d) : Prop := Initial X p ∧ ∃ q, LeftStep X p q
def stripEdges (X : Finset R2d) (p : R2d × R2d) : Finset (Sym2 R2d) :=
  (Finset.range (hopLen X p + 1)).image (fun k => s((dart X p k).1, (dart X p k).2))
@[simp] theorem revDart_fst (p : R2d × R2d) : (revDart p).1 = p.2 := rfl
@[simp] theorem revDart_snd (p : R2d × R2d) : (revDart p).2 = p.1 := rfl
@[simp] theorem revDart_revDart (p : R2d × R2d) : revDart (revDart p) = p := rfl
theorem midpt_revDart (p : R2d × R2d) : midpt (revDart p) = midpt p := by
  simp only [midpt, revDart_fst, revDart_snd, add_comm]
variable {X : Finset R2d} {p q : R2d × R2d}
@[simp] theorem dart_zero : dart X p 0 = p := rfl
theorem dart_succ (k : ℕ) : dart X p (k + 1) = stepL X (dart X p k) := Function.iterate_succ_apply' _ _ _
@[simp] theorem mids_zero : mids X p 0 = midpt p := rfl
theorem dart_sub (k : ℕ) : (dart X p k).2 - (dart X p k).1 = p.2 - p.1 := iterate_stepL_sub p k
theorem leftStep_mem_product (h : LeftStep X p q) : p ∈ X ×ˢ X := by
  obtain ⟨h1, h2, -, -⟩ := h.mem
  exact Finset.mem_product.2 ⟨h1, h2⟩
theorem IsStrip.mem (h : IsStrip X p) : p ∈ X ×ˢ X := by
  obtain ⟨-, q, hq⟩ := h
  exact leftStep_mem_product hq
theorem dart_mem (hp : p ∈ X ×ˢ X) (k : ℕ) : dart X p k ∈ X ×ˢ X := iterate_stepL_mem hp k
theorem leftStep_dart {k : ℕ} (hk : k < hopLen X p) : LeftStep X (dart X p k) (dart X p (k + 1)) := by
  rw [dart_succ]
  apply stepL_spec
  unfold hopLen at hk
  split_ifs at hk with h
  · exact not_not.1 (Nat.find_min h hk)
  · exact absurd hk (Nat.not_lt_zero _)
theorem not_leftStep_last (hp : p ∈ X ×ˢ X) : ¬ ∃ q, LeftStep X (dart X p (hopLen X p)) q := by
  have h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q := ⟨_, hopEnd_terminal hp⟩
  unfold hopLen
  rw [dif_pos h]
  exact Nat.find_spec h
theorem dart_hopLen (hp : p ∈ X ×ˢ X) : dart X p (hopLen X p) = hopEnd X p := by
  have h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q := ⟨_, hopEnd_terminal hp⟩
  have hle : hopLen X p ≤ (X ×ˢ X).card := by
    unfold hopLen
    rw [dif_pos h]
    exact Nat.find_min' h (hopEnd_terminal hp)
  exact (iterate_stepL_stuck (not_leftStep_last hp) _ hle).symm
theorem hopLen_eq {m : ℕ} (h1 : ∀ k < m, ∃ q, LeftStep X (dart X p k) q)
    (h2 : ¬ ∃ q, LeftStep X (dart X p m) q) : hopLen X p = m := by
  have h : ∃ m, ¬ ∃ q, LeftStep X (dart X p m) q := ⟨m, h2⟩
  unfold hopLen
  rw [dif_pos h, Nat.find_eq_iff]
  exact ⟨h2, fun k hk => not_not.2 (h1 k hk)⟩
theorem one_le_hopLen (h : ∃ q, LeftStep X p q) : 1 ≤ hopLen X p := by
  obtain ⟨q, hq⟩ := h
  rw [Nat.one_le_iff_ne_zero]
  intro h0
  apply not_leftStep_last (leftStep_mem_product hq)
  rw [h0]
  exact ⟨q, hq⟩
theorem IsStrip.one_le_hopLen (h : IsStrip X p) : 1 ≤ hopLen X p := SecOne.one_le_hopLen h.2
theorem IsStrip.dart_hopLen (h : IsStrip X p) : dart X p (hopLen X p) = hopEnd X p := SecOne.dart_hopLen h.mem
theorem IsStrip.not_leftStep_last (h : IsStrip X p) : ¬ ∃ q, LeftStep X (dart X p (hopLen X p)) q :=
  SecOne.not_leftStep_last h.mem
theorem midpt_sub (h : LeftStep X p q) : midpt q - midpt p = q.1 - p.1 := by
  have hpar := h.2.2.2.2.2.1
  have e1 : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
  unfold midpt
  rw [e1]
  module
theorem abs_cross_le (v w : R2d) : |cross v w| ≤ ‖v‖ * ‖w‖ := by
  have h := Erdos99.cr_sq_add_inner_sq v w
  have h' : cross v w ^ 2 + inner ℝ v w ^ 2 = (‖v‖ * ‖w‖) ^ 2 := by rw [mul_pow]; exact h
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (inner ℝ v w)]) (by positivity)
section
variable (hX : Erdos99.IsSeparated X) (htri : ¬ Erdos99.HasUnitTriangle X)
include hX htri
theorem leftStep_geom (h : LeftStep X p q) : ‖p.2 - p.1‖ = 1 ∧ ‖q.1 - p.1‖ = 1 ∧
    |inner ℝ (p.2 - p.1) (q.1 - p.1)| < 1 / 2 ∧ √3 / 2 < cross (p.2 - p.1) (q.1 - p.1) := by
  obtain ⟨hR, h1, h2, h3, h4, hpar, hdet⟩ := h
  have hd := Erdos99.rhombusData_of_mem hX htri hR h1 h2 h3 h4
  have hu : ‖p.2 - p.1‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact h1
  have hw : ‖q.1 - p.1‖ = 1 := by rw [← dist_eq_norm]; exact h4
  have hi : |inner ℝ (p.2 - p.1) (q.1 - p.1)| < 1 / 2 := by
    have h := hd.abs_inner_lt
    have e1 : p.1 - p.2 = -(p.2 - p.1) := by abel
    have e2 : p.2 - q.2 = -(q.1 - p.1) := by
      have : q.2 = q.1 + (p.2 - p.1) := by rw [← hpar]; abel
      rw [this]; abel
    rw [e1, e2, inner_neg_neg] at h
    exact h
  refine ⟨hu, hw, hi, ?_⟩
  have hsq : cross (p.2 - p.1) (q.1 - p.1) ^ 2 + inner ℝ (p.2 - p.1) (q.1 - p.1) ^ 2 =
      ‖p.2 - p.1‖ ^ 2 * ‖q.1 - p.1‖ ^ 2 := Erdos99.cr_sq_add_inner_sq _ _
  rw [hu, hw] at hsq
  have hi2 : inner ℝ (p.2 - p.1) (q.1 - p.1) ^ 2 < 1 / 4 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (inner ℝ (p.2 - p.1) (q.1 - p.1))]
  exact Erdos99.aStar_lt_of_sq hdet (by linarith)
theorem mids_step {k : ℕ} (hk : k < hopLen X p) : ‖mids X p (k + 1) - mids X p k‖ = 1 ∧
    |inner ℝ (p.2 - p.1) (mids X p (k + 1) - mids X p k)| < 1 / 2 ∧
    √3 / 2 < cross (p.2 - p.1) (mids X p (k + 1) - mids X p k) := by
  have h := leftStep_dart hk
  obtain ⟨-, h2, h3, h4⟩ := leftStep_geom hX htri h
  rw [dart_sub] at h3 h4
  unfold mids
  rw [midpt_sub h]
  exact ⟨h2, h3, h4⟩
theorem cross_mids_lt {i j : ℕ} (hij : i < j) (hj : j ≤ hopLen X p) :
    ((j : ℝ) - i) * (√3 / 2) < cross (p.2 - p.1) (mids X p j - mids X p i) := by
  induction j, hij using Nat.le_induction with
  | base =>
    have := (mids_step hX htri (show i < hopLen X p by omega)).2.2
    push_cast
    linarith
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := (mids_step hX htri (show j < hopLen X p by omega)).2.2
    have e : mids X p (j + 1) - mids X p i = (mids X p (j + 1) - mids X p j) + (mids X p j - mids X p i) := by abel
    rw [e, cross_add_right]
    push_cast
    linarith
theorem mids_ne {i j : ℕ} (hij : i < j) (hj : j ≤ hopLen X p) : mids X p i ≠ mids X p j := by
  intro h
  have h1 := cross_mids_lt hX htri hij hj
  have h2 : (0 : ℝ) < (j : ℝ) - i := by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  rw [h, sub_self] at h1
  have h3 : cross (p.2 - p.1) (0 : R2d) = 0 := by simp [cross]
  rw [h3] at h1
  have : 0 < ((j : ℝ) - i) * (√3 / 2) := by positivity
  linarith
theorem IsStrip.norm_dir (h : IsStrip X p) : ‖p.2 - p.1‖ = 1 := by
  obtain ⟨-, q, hq⟩ := h
  exact (leftStep_geom hX htri hq).1
theorem IsStrip.hopLen_mul_lt (h : IsStrip X p) : (hopLen X p : ℝ) * (√3 / 2) < Erdos99.diam X := by
  have hm := h.one_le_hopLen
  have h1 := cross_mids_lt hX htri (show 0 < hopLen X p by omega) le_rfl
  have h2 := le_trans (le_abs_self _) (abs_cross_le (p.2 - p.1) (mids X p (hopLen X p) - mids X p 0))
  rw [h.norm_dir hX htri, one_mul] at h2
  have e : mids X p (hopLen X p) - mids X p 0 = (dart X p (hopLen X p)).1 - p.1 := by
    have hs : (dart X p (hopLen X p)).2 = (dart X p (hopLen X p)).1 + (p.2 - p.1) := by
      rw [← dart_sub (X := X) (p := p) (hopLen X p)]; abel
    unfold mids midpt
    rw [hs, dart_zero]
    module
  rw [e, ← dist_eq_norm] at h2
  have h3 : dist (dart X p (hopLen X p)).1 p.1 ≤ Erdos99.diam X :=
    Erdos99.dist_le_diam (Finset.mem_product.1 (dart_mem h.mem _)).1 (Finset.mem_product.1 h.mem).1
  rw [e] at h1
  push_cast at h1
  linarith
theorem IsStrip.hopLen_lt (h : IsStrip X p) : (hopLen X p : ℝ) < 2 / √3 * Erdos99.diam X := by
  have h1 := h.hopLen_mul_lt hX htri
  have h3 : 0 < √3 := by positivity
  rw [div_mul_eq_mul_div, lt_div_iff₀ h3]
  linarith
theorem stepL_eq (h : LeftStep X p q) : stepL X p = q :=
  LeftStep.unique hX htri (stepL_spec ⟨q, h⟩) h
theorem dart_rev (hp : p ∈ X ×ˢ X) : ∀ k ≤ hopLen X p,
    dart X (revDart (hopEnd X p)) k = revDart (dart X p (hopLen X p - k)) := by
  intro k
  induction k with
  | zero => intro _; rw [dart_zero, Nat.sub_zero, dart_hopLen hp]
  | succ k ih =>
    intro hk
    rw [dart_succ, ih (by omega)]
    have h := (leftStep_dart (X := X) (p := p) (k := hopLen X p - (k + 1)) (by omega)).rev
    rw [show hopLen X p - (k + 1) + 1 = hopLen X p - k by omega] at h
    exact stepL_eq hX htri h
omit hX htri in
theorem initial_rev_hopEnd (hp : p ∈ X ×ˢ X) : Initial X (revDart (hopEnd X p)) := by
  rintro ⟨q, hq⟩
  exact hopEnd_terminal hp ⟨_, hq.rev⟩
omit hX htri in
theorem revDart_mem (hp : p ∈ X ×ˢ X) : revDart p ∈ X ×ˢ X := by
  rw [Finset.mem_product] at hp ⊢
  exact ⟨hp.2, hp.1⟩
omit hX htri in
theorem IsStrip.rev (h : IsStrip X p) : IsStrip X (revDart (hopEnd X p)) := by
  refine ⟨initial_rev_hopEnd h.mem, ?_⟩
  have hm := h.one_le_hopLen
  have hs := (leftStep_dart (X := X) (p := p) (k := hopLen X p - 1) (by omega)).rev
  rw [show hopLen X p - 1 + 1 = hopLen X p by omega, h.dart_hopLen] at hs
  exact ⟨_, hs⟩
theorem IsStrip.dart_rev (h : IsStrip X p) {k : ℕ} (hk : k ≤ hopLen X p) :
    dart X (revDart (hopEnd X p)) k = revDart (dart X p (hopLen X p - k)) := SecOne.dart_rev hX htri h.mem k hk
theorem IsStrip.hopLen_rev (h : IsStrip X p) : hopLen X (revDart (hopEnd X p)) = hopLen X p := by
  apply hopLen_eq
  · intro k hk
    rw [h.dart_rev hX htri hk.le]
    have hs := (leftStep_dart (X := X) (p := p) (k := hopLen X p - (k + 1)) (by omega)).rev
    rw [show hopLen X p - (k + 1) + 1 = hopLen X p - k by omega] at hs
    exact ⟨_, hs⟩
  · rw [h.dart_rev hX htri le_rfl, Nat.sub_self, dart_zero]
    rintro ⟨q, hq⟩
    exact h.1 ⟨_, hq.rev⟩
theorem IsStrip.hopEnd_rev (h : IsStrip X p) : hopEnd X (revDart (hopEnd X p)) = revDart p := by
  rw [← h.rev.dart_hopLen, h.hopLen_rev hX htri, h.dart_rev hX htri le_rfl, Nat.sub_self, dart_zero]
theorem IsStrip.mids_rev (h : IsStrip X p) {k : ℕ} (hk : k ≤ hopLen X p) :
    mids X (revDart (hopEnd X p)) k = mids X p (hopLen X p - k) := by
  unfold mids
  rw [h.dart_rev hX htri hk, midpt_revDart]
theorem IsStrip.ne_rev (h : IsStrip X p) : p ≠ revDart (hopEnd X p) := by
  intro he
  have h1 := hopEnd_sub (X := X) p
  have h2 : p.2 - p.1 = -((hopEnd X p).2 - (hopEnd X p).1) := by
    conv_lhs => rw [he]
    rw [revDart_fst, revDart_snd, neg_sub]
  rw [h1] at h2
  have h3 := h.norm_dir hX htri
  have h5 : (2 : ℝ) • (p.2 - p.1) = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h2
  have h4 : p.2 - p.1 = 0 := (smul_eq_zero.1 h5).resolve_left two_ne_zero
  rw [h4, norm_zero] at h3
  exact zero_ne_one h3
theorem oppositeSides_dart {f : Sym2 R2d} (h : Erdos99.OppositeSides X s(p.1, p.2) f) :
    ∃ q : R2d × R2d, f = s(q.1, q.2) ∧ (LeftStep X p q ∨ LeftStep X q p) := by
  obtain ⟨a, b, c, d, hd, he, rfl⟩ := Erdos99.oppositeSides_data hX htri h
  have hu : ‖b - a‖ = 1 := by rw [← dist_eq_norm, dist_comm]; exact hd.hab
  have hw : ‖d - a‖ = 1 := by rw [← dist_eq_norm]; exact hd.hda
  have hc := hd.c_eq
  have hi : |inner ℝ (b - a) (d - a)| < 1 / 2 := by
    have h := hd.abs_inner_lt
    have e1 : a - b = -(b - a) := by abel
    have e2 : b - c = -(d - a) := by rw [hc]; abel
    rw [e1, e2, inner_neg_neg] at h
    exact h
  have hne : Erdos99.det2 (b - a) (d - a) ≠ 0 := Erdos99.cr_ne_zero_of_rep hu hw hi
  have key : LeftStep X (a, b) (d, c) ∨ LeftStep X (d, c) (a, b) := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · right
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · have e : ({d, c, b, a} : Finset R2d) = {a, b, c, d} := by
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        show ({d, c, b, a} : Finset R2d) ∈ _
        rw [e]; exact hd.mem
      · show dist d c = 1
        rw [dist_comm]; exact hd.hcd
      · show dist c b = 1
        rw [dist_comm]; exact hd.hbc
      · show dist b a = 1
        rw [dist_comm]; exact hd.hab
      · show dist a d = 1
        rw [dist_comm]; exact hd.hda
      · show b - a = c - d
        rw [hc]; abel
      · show 0 < Erdos99.det2 (c - d) (a - d)
        have e1 : c - d = b - a := by rw [hc]; abel
        have e2 : a - d = -(d - a) := by abel
        rw [e1, e2, det2_neg_right]; linarith
    · left
      refine ⟨hd.mem, hd.hab, hd.hbc, hd.hcd, hd.hda, ?_, hpos⟩
      show c - d = b - a
      rw [hc]; abel
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨(d, c), Sym2.eq_swap, ?_⟩
    have : p = (a, b) := Prod.ext h1 h2
    rw [this]; exact key
  · refine ⟨(c, d), rfl, ?_⟩
    have : p = (b, a) := Prod.ext h1 h2
    rw [this]
    rcases key with k | k
    · exact Or.inr k.rev
    · exact Or.inl k.rev
omit hX htri in
theorem mem_stripEdges {e : Sym2 R2d} :
    e ∈ stripEdges X p ↔ ∃ k ≤ hopLen X p, e = s((dart X p k).1, (dart X p k).2) := by
  unfold stripEdges
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Nat.lt_succ_iff.1 (Finset.mem_range.1 hk), rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, Finset.mem_range.2 (Nat.lt_succ_iff.2 hk), rfl⟩
omit hX htri in
theorem IsStrip.pred {k : ℕ} (h : IsStrip X p) (hk : k ≤ hopLen X p) (hq : LeftStep X q (dart X p k)) :
    1 ≤ k ∧ LeftStep X (dart X p (k - 1)) (dart X p k) := by
  have h0 : 1 ≤ k := by
    rw [Nat.one_le_iff_ne_zero]
    rintro rfl
    exact h.1 ⟨q, hq⟩
  have := leftStep_dart (X := X) (p := p) (k := k - 1) (by omega)
  rw [show k - 1 + 1 = k by omega] at this
  exact ⟨h0, this⟩
omit hX htri in
theorem IsStrip.lt_of_leftStep {k : ℕ} (h : IsStrip X p) (hk : k ≤ hopLen X p) (hq : LeftStep X (dart X p k) q) :
    k < hopLen X p := by
  rcases Nat.lt_or_eq_of_le hk with h1 | h1
  · exact h1
  · rw [h1] at hq
    exact absurd ⟨q, hq⟩ h.not_leftStep_last
theorem IsStrip.stripEdges_closed (h : IsStrip X p) {e f : Sym2 R2d} (he : e ∈ stripEdges X p)
    (ho : Erdos99.OppositeSides X e f) : f ∈ stripEdges X p := by
  obtain ⟨k, hk, rfl⟩ := mem_stripEdges.1 he
  obtain ⟨q, rfl, hq | hq⟩ := oppositeSides_dart hX htri ho
  · have hlt := h.lt_of_leftStep hk hq
    rw [LeftStep.unique hX htri hq (leftStep_dart hlt)]
    exact mem_stripEdges.2 ⟨k + 1, hlt, rfl⟩
  · obtain ⟨h1, h2⟩ := h.pred hk hq
    rw [LeftStep.unique_pred hX htri hq h2]
    exact mem_stripEdges.2 ⟨k - 1, by omega, rfl⟩
theorem IsStrip.stripEdges_eq (h : IsStrip X p) : stripEdges X p = Erdos99.trackOf X s(p.1, p.2) := by
  have hm := h.one_le_hopLen
  apply Finset.Subset.antisymm
  · intro e he
    obtain ⟨k, hk, rfl⟩ := mem_stripEdges.1 he
    exact iterate_mem_trackOf (fun k hk => ⟨_, leftStep_dart hk⟩) k hk (by omega)
  · intro f hf
    have key : ∀ a b, Relation.EqvGen (Erdos99.OppositeSides X) a b →
        (a ∈ stripEdges X p ↔ b ∈ stripEdges X p) := by
      intro a b hab
      induction hab with
      | rel a b o =>
        exact ⟨fun ha => h.stripEdges_closed hX htri ha o,
          fun hb => h.stripEdges_closed hX htri hb (Erdos99.oppositeSides_symm o)⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key _ _ (Erdos99.mem_trackOf.1 hf).2).1 (mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩)
theorem dartEdge_injOn : Set.InjOn (fun k => s((dart X p k).1, (dart X p k).2))
    (Finset.range (hopLen X p + 1) : Set ℕ) := by
  have key : ∀ i j, i < j → j ≤ hopLen X p →
      s((dart X p i).1, (dart X p i).2) ≠ s((dart X p j).1, (dart X p j).2) := by
    intro i j hij hj he
    apply mids_ne hX htri hij hj
    have := congrArg Erdos99.mid he
    rw [Erdos99.mid_mk, Erdos99.mid_mk] at this
    exact this
  intro i hi j hj he
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h (by omega) he
  · exact key j i h (by omega) he.symm
theorem card_stripEdges : (stripEdges X p).card = hopLen X p + 1 := by
  unfold stripEdges
  rw [Finset.card_image_of_injOn (dartEdge_injOn hX htri), Finset.card_range]
theorem IsStrip.card_trackOf (h : IsStrip X p) : (Erdos99.trackOf X s(p.1, p.2)).card = hopLen X p + 1 := by
  rw [← h.stripEdges_eq hX htri, card_stripEdges hX htri]
omit hX htri in
theorem IsStrip.trackOf_mem (h : IsStrip X p) : Erdos99.trackOf X s(p.1, p.2) ∈ Erdos99.tracks X := by
  obtain ⟨-, q, hq⟩ := h
  exact Erdos99.trackOf_mem_tracks hq.rhombusEdge
theorem IsStrip.stripEdges_mem (h : IsStrip X p) : stripEdges X p ∈ Erdos99.tracks X := by
  rw [h.stripEdges_eq hX htri]; exact h.trackOf_mem
theorem IsStrip.trackLength_trackOf (h : IsStrip X p) :
    Erdos99.trackLength X (Erdos99.trackOf X s(p.1, p.2)) = hopLen X p := by
  have h1 : hopLen X p ≤ Erdos99.trackLength X (Erdos99.trackOf X s(p.1, p.2)) :=
    hopLen_le_srcLen (fun k hk => ⟨_, leftStep_dart hk⟩)
  have h2 := Erdos99.trackLength_add_one_le_card hX htri h.trackOf_mem
  rw [h.card_trackOf hX htri] at h2
  omega
omit hX htri in
theorem IsStrip.eq_or_eq_rev (h : IsStrip X p) (h' : IsStrip X q) (hq : s(q.1, q.2) ∈ stripEdges X p) :
    q = p ∨ q = revDart (hopEnd X p) := by
  obtain ⟨k, hk, he⟩ := mem_stripEdges.1 hq
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    have hqk : q = dart X p k := Prod.ext h1 h2
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact hqk
    · exfalso
      have := leftStep_dart (X := X) (p := p) (k := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, ← hqk] at this
      exact h'.1 ⟨_, this⟩
  · right
    have hqk : q = revDart (dart X p k) := Prod.ext h1 h2
    rcases Nat.lt_or_eq_of_le hk with hlt | heq
    · exfalso
      have := (leftStep_dart hlt).rev
      apply h'.1
      rw [hqk]
      exact ⟨_, this⟩
    · rw [hqk, heq, h.dart_hopLen]
theorem IsStrip.stripEdges_rev (h : IsStrip X p) : stripEdges X (revDart (hopEnd X p)) = stripEdges X p := by
  rw [h.rev.stripEdges_eq hX htri, h.stripEdges_eq hX htri]
  refine (Erdos99.eq_trackOf_of_mem h.trackOf_mem ?_).symm
  rw [← h.stripEdges_eq hX htri]
  refine mem_stripEdges.2 ⟨hopLen X p, le_rfl, ?_⟩
  rw [h.dart_hopLen]
  exact Sym2.eq_swap
theorem exists_strip_of_mem_tracks {T : Finset (Sym2 R2d)} (hT : T ∈ Erdos99.tracks X) :
    ∃ p, IsStrip X p ∧ p ≠ revDart (hopEnd X p) ∧
      ∀ q, (IsStrip X q ∧ stripEdges X q = T) ↔ (q = p ∨ q = revDart (hopEnd X p)) := by
  obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hT
  obtain ⟨-, f, hf⟩ := Finset.mem_filter.1 he
  induction e using Sym2.ind with
  | _ x y =>
  obtain ⟨q0, -, hq0⟩ := oppositeSides_dart (p := (x, y)) hX htri hf
  have hp0 : ((x, y) : R2d × R2d) ∈ X ×ˢ X := by
    rcases hq0 with h | h
    · exact leftStep_mem_product h
    · obtain ⟨-, -, h1, h2⟩ := h.mem
      exact Finset.mem_product.2 ⟨h1, h2⟩
  set r : R2d × R2d := revDart (x, y) with hr
  have hrm : r ∈ X ×ˢ X := revDart_mem hp0
  set p : R2d × R2d := revDart (hopEnd X r) with hp
  have hend : dart X p (hopLen X r) = (x, y) := by
    rw [hp, dart_rev hX htri hrm _ le_rfl, Nat.sub_self, dart_zero, hr, revDart_revDart]
  have hmoves : ∀ k < hopLen X r, LeftStep X (dart X p k) (dart X p (k + 1)) := by
    intro k hk
    rw [hp, dart_rev hX htri hrm k hk.le, dart_rev hX htri hrm (k + 1) hk]
    have := (leftStep_dart (X := X) (p := r) (k := hopLen X r - (k + 1)) (by omega)).rev
    rw [show hopLen X r - (k + 1) + 1 = hopLen X r - k by omega] at this
    exact this
  have hstep : ∃ q, LeftStep X p q := by
    rcases Nat.eq_zero_or_pos (hopLen X r) with h0 | hpos
    · rw [h0, dart_zero] at hend
      rcases hq0 with h | h
      · exact ⟨q0, by rw [hend]; exact h⟩
      · have := one_le_hopLen (X := X) (p := r) ⟨_, h.rev⟩
        omega
    · exact ⟨_, hmoves 0 hpos⟩
  have hs : IsStrip X p := ⟨initial_rev_hopEnd hrm, hstep⟩
  have hle : hopLen X r ≤ hopLen X p := by
    by_contra hlt
    push Not at hlt
    exact hs.not_leftStep_last ⟨_, hmoves _ hlt⟩
  have hmem : s(x, y) ∈ stripEdges X p := mem_stripEdges.2 ⟨_, hle, by rw [hend]⟩
  have hTp : stripEdges X p = Erdos99.trackOf X s(x, y) :=
    Erdos99.eq_trackOf_of_mem (hs.stripEdges_mem hX htri) hmem
  refine ⟨p, hs, hs.ne_rev hX htri, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨hq, hqT⟩
    apply hs.eq_or_eq_rev hq
    rw [hTp, ← hqT]
    exact mem_stripEdges.2 ⟨0, Nat.zero_le _, rfl⟩
  · rintro (rfl | rfl)
    · exact ⟨hs, hTp⟩
    · exact ⟨hs.rev, (hs.stripEdges_rev hX htri).trans hTp⟩
theorem card_strips_of_mem_tracks {T : Finset (Sym2 R2d)} (hT : T ∈ Erdos99.tracks X) :
    ((X ×ˢ X).filter (fun p => IsStrip X p ∧ stripEdges X p = T)).card = 2 := by
  obtain ⟨p, hp, hne, h⟩ := exists_strip_of_mem_tracks hX htri hT
  have : (X ×ˢ X).filter (fun p => IsStrip X p ∧ stripEdges X p = T) = {p, revDart (hopEnd X p)} := by
    ext q
    rw [Finset.mem_filter, h q, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun hq => hq.2, fun hq => ⟨((h q).2 hq).1.mem, hq⟩⟩
  rw [this, Finset.card_pair hne]
end
end
end E99Hoop.SecOne
end
