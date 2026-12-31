import Conjectures.EdgePublic.GeoSmoothTypeOneRadialAttainment.DefsAndWitness

/-!
  1D relaxed radial variational problem (V01/paper.md section JT2, part 1):
  - `wPot`, `relDens`, `radDens`, `prim`, `relEnergy`, `radEnergy`
  - Pointwise inequalities: `relDens_le_radDens`, `relDens_ge_sq`, `relDens_clamp_le`
  - Fubini integration-by-parts `ibp_prim_eq` and `ibp_rel_eq` (second line of (JT2))
  - Hilbert-space weak sequential compactness `exists_weak_subseq_hilbert` (diagonalization + Riesz)
  - Smooth chain rule & clamping `exists_clamp_pair`
  - Existence of a clamped minimizer `(v*, u*)` of `relEnergy` that also minimizes over all
    unclamped admissible `(v, u)`.
-/

noncomputable section
namespace GeoSmoothTypeOne

open MeasureTheory Set Filter Topology Real
open scoped BigOperators Classical ENNReal InnerProductSpace

def wPot (f : ℝ) : ℝ := (1 - f ^ 2) / 2

def relDens (ell n r f v a u : ℝ) : ℝ :=
  r * (max 0 (v - (n - a) * f / r)) ^ 2 + 2 * (n - a) * f * v + u ^ 2 / r + ell * r * wPot f ^ 2

def radDens (ell n r f v a u : ℝ) : ℝ :=
  r * (v - (n - a) * f / r) ^ 2 + 2 * (n - a) * f * v + u ^ 2 / r + ell * r * wPot f ^ 2

def prim (r₀ : ℝ) (v : ℝ → ℝ) (r : ℝ) : ℝ := ∫ s in r₀..r, v s

def relEnergy (ell n r₀ r₁ : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ r in r₀..r₁, relDens ell n r (prim r₀ v r) (v r) (prim r₀ u r) (u r)

def radEnergy (ell n r₀ r₁ : ℝ) (v u : ℝ → ℝ) : ℝ :=
  ∫ r in r₀..r₁, radDens ell n r (prim r₀ v r) (v r) (prim r₀ u r) (u r)

lemma radDens_eq (ell n r f v a u : ℝ) (hr : r ≠ 0) :
    radDens ell n r f v a u =
      r * v ^ 2 + (n - a) ^ 2 * f ^ 2 / r + u ^ 2 / r + ell * r * wPot f ^ 2 := by
  unfold radDens; field_simp [hr]; ring

lemma relDens_le_radDens (ell n r f v a u : ℝ) (hr : 0 ≤ r) :
    relDens ell n r f v a u ≤ radDens ell n r f v a u := by
  unfold relDens radDens
  have h1 : (max 0 (v - (n - a) * f / r)) ^ 2 ≤ (v - (n - a) * f / r) ^ 2 := by
    by_cases h : 0 ≤ v - (n - a) * f / r
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), zero_pow (by decide)]; exact sq_nonneg _
  nlinarith

lemma relDens_ge_sq (ell n r f v a u : ℝ) (hell : 0 ≤ ell) (hr : 0 < r) (_hf : 0 ≤ f) (hv : 0 ≤ v) :
    r * v ^ 2 + u ^ 2 / r ≤ relDens ell n r f v a u := by
  unfold relDens
  set q := n - a
  have hcore : r * v ^ 2 ≤ r * (max 0 (v - q * f / r)) ^ 2 + 2 * q * f * v := by
    by_cases h : 0 ≤ v - q * f / r
    · rw [max_eq_right h]
      have : r * (v - q * f / r) ^ 2 + 2 * q * f * v = r * v ^ 2 + q ^ 2 * f ^ 2 / r := by
        field_simp [hr.ne']; ring
      rw [this]; linarith [show 0 ≤ q ^ 2 * f ^ 2 / r by positivity]
    · rw [max_eq_left (le_of_not_ge h), zero_pow (by decide), mul_zero, zero_add]
      have hqv : r * v < q * f := by
        have := lt_of_not_ge h; rw [sub_lt_zero, lt_div_iff₀ hr] at this; linarith
      nlinarith
  linarith [show 0 ≤ ell * r * wPot f ^ 2 by positivity]

lemma relDens_clamp_le (ell n r f v a u : ℝ) (hn : 0 ≤ n) (hr : 0 < r) (hf : 0 ≤ f) (hv : 0 ≤ v) :
    let a' := max 0 (min n a)
    relDens ell n r f v a' u ≤ relDens ell n r f v a u := by
  intro a'
  unfold relDens
  set q := n - a
  set q' := n - a'
  have hq'_clamp : q' = max 0 (min n q) := by
    dsimp only [q', q, a']
    rcases le_total a 0 with h1 | h1
    · rw [min_eq_right (h1.trans hn), max_eq_left h1, sub_zero, min_eq_left (by linarith), max_eq_right hn]
    · rcases le_total a n with h2 | h2
      · rw [min_eq_right h2, max_eq_right h1, min_eq_right (by linarith), max_eq_right (by linarith)]
      · rw [min_eq_left h2, max_eq_right hn, sub_self, min_eq_right (by linarith), max_eq_left (by linarith)]
  have hg_mono : r * (max 0 (v - q' * f / r)) ^ 2 + 2 * q' * f * v ≤
      r * (max 0 (v - q * f / r)) ^ 2 + 2 * q * f * v := by
    by_cases h1 : q < 0
    · have hq'0 : q' = 0 := by rw [hq'_clamp, min_eq_right (by linarith), max_eq_left h1.le]
      rw [hq'0]; simp only [zero_mul, zero_div, sub_zero, mul_zero, add_zero, max_eq_right hv]
      have hpos : 0 ≤ v - q * f / r := by
        have : q * f / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg h1.le hf) hr.le
        linarith
      rw [max_eq_right hpos]
      have heq : r * (v - q * f / r) ^ 2 + 2 * q * f * v = r * v ^ 2 + q ^ 2 * f ^ 2 / r := by
        field_simp [hr.ne']; ring
      rw [heq]; linarith [show 0 ≤ q ^ 2 * f ^ 2 / r by positivity]
    · push Not at h1
      by_cases h2 : q ≤ n
      · rw [show q' = q by rw [hq'_clamp, min_eq_right h2, max_eq_right h1]]
      · push Not at h2
        have hq'n : q' = n := by rw [hq'_clamp, min_eq_left h2.le, max_eq_right hn]
        rw [hq'n]
        by_cases hA : 0 ≤ v - q * f / r
        · have hB : 0 ≤ v - n * f / r := by
            have : n * f / r ≤ q * f / r := by gcongr
            linarith
          rw [max_eq_right hA, max_eq_right hB]
          have heq1 : r * (v - n * f / r) ^ 2 + 2 * n * f * v = r * v ^ 2 + n ^ 2 * f ^ 2 / r := by
            field_simp [hr.ne']; ring
          have heq2 : r * (v - q * f / r) ^ 2 + 2 * q * f * v = r * v ^ 2 + q ^ 2 * f ^ 2 / r := by
            field_simp [hr.ne']; ring
          rw [heq1, heq2]; gcongr
        · rw [max_eq_left (le_of_not_ge hA), zero_pow (by decide), mul_zero, zero_add]
          by_cases hB : 0 ≤ v - n * f / r
          · rw [max_eq_right hB]
            have heq1 : r * (v - n * f / r) ^ 2 + 2 * n * f * v = r * v ^ 2 + n ^ 2 * f ^ 2 / r := by
              field_simp [hr.ne']; ring
            rw [heq1]
            have hlt : r * v < q * f := by
              have := lt_of_not_ge hA; rw [sub_lt_zero, lt_div_iff₀ hr] at this; linarith
            have hle : n * f ≤ r * v := by
              rw [sub_nonneg, div_le_iff₀ hr] at hB; linarith
            have h1' : r ^ 2 * v ^ 2 ≤ q * f * (r * v) := by
              have : r * v * (r * v) ≤ r * v * (q * f) := mul_le_mul_of_nonneg_left hlt.le (by positivity)
              nlinarith
            have h2' : n ^ 2 * f ^ 2 ≤ q * f * (r * v) := by
              have : n * f * (n * f) ≤ r * v * (r * v) := mul_le_mul hle hle (by positivity) (by positivity)
              nlinarith
            have hsum : r ^ 2 * v ^ 2 + n ^ 2 * f ^ 2 ≤ 2 * q * f * r * v := by linarith
            have := div_le_div_of_nonneg_right hsum hr.le
            calc r * v ^ 2 + n ^ 2 * f ^ 2 / r = (r ^ 2 * v ^ 2 + n ^ 2 * f ^ 2) / r := by field_simp [hr.ne']
              _ ≤ 2 * q * f * r * v / r := this
              _ = 2 * q * f * v := by field_simp [hr.ne']
          · rw [max_eq_left (le_of_not_ge hB), zero_pow (by decide), mul_zero, zero_add]
            nlinarith [mul_le_mul_of_nonneg_right h2.le (mul_nonneg hf hv)]
  linarith

lemma max_zero_sq_ge_tangent (a b : ℝ) :
    (max 0 b) ^ 2 + 2 * max 0 b * (a - b) ≤ (max 0 a) ^ 2 := by
  by_cases hb : 0 ≤ b
  · rw [max_eq_right hb]
    nlinarith [sq_nonneg (max 0 a - b), le_max_left (0 : ℝ) a, le_max_right (0 : ℝ) a]
  · rw [max_eq_left (le_of_not_ge hb)]; simp

/-! ### Fubini integration-by-parts for `prim` -/

lemma ibp_prim_eq {r₀ r₁ : ℝ} (h01 : r₀ ≤ r₁) {g h : ℝ → ℝ}
    (hg : IntegrableOn g (Ioc r₀ r₁)) (hh : IntegrableOn h (Ioc r₀ r₁)) :
    (∫ r in r₀..r₁, g r * prim r₀ h r) + (∫ r in r₀..r₁, prim r₀ g r * h r) =
      prim r₀ g r₁ * prim r₀ h r₁ := by
  have hprod : Integrable (fun p : ℝ × ℝ => g p.1 * h p.2)
      ((volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) := hg.mul_prod hh
  let T1 : Set (ℝ × ℝ) := {p | p.2 ≤ p.1}
  let T2 : Set (ℝ × ℝ) := {p | p.1 < p.2}
  have hT1 : MeasurableSet T1 := isClosed_le continuous_snd continuous_fst |>.measurableSet
  have hT2 : MeasurableSet T2 := isOpen_lt continuous_fst continuous_snd |>.measurableSet
  have htot : (∫ p, g p.1 * h p.2 ∂(volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) =
      prim r₀ g r₁ * prim r₀ h r₁ := by
    rw [integral_prod_mul]; simp only [prim, intervalIntegral.integral_of_le h01]
  have hadd : (∫ p, g p.1 * h p.2 ∂(volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) =
      (∫ p, T1.indicator (fun p => g p.1 * h p.2) p ∂(volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) +
      (∫ p, T2.indicator (fun p => g p.1 * h p.2) p ∂(volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) := by
    rw [← integral_add (hprod.indicator hT1) (hprod.indicator hT2)]
    congr 1; funext p
    by_cases hle : p.2 ≤ p.1
    · rw [Set.indicator_of_mem (show p ∈ T1 from hle), Set.indicator_of_notMem (show p ∉ T2 from not_lt_of_ge hle), add_zero]
    · rw [Set.indicator_of_notMem (show p ∉ T1 from hle), Set.indicator_of_mem (show p ∈ T2 from lt_of_not_ge hle), zero_add]
  have hI1 : (∫ p, T1.indicator (fun p => g p.1 * h p.2) p ∂(volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) =
      ∫ r in r₀..r₁, g r * prim r₀ h r := by
    rw [integral_prod _ (hprod.indicator hT1), intervalIntegral.integral_of_le h01]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
    have heq : (∫ s in Ioc r₀ r₁, T1.indicator (fun p => g p.1 * h p.2) (r, s)) =
        ∫ s in Ioc r₀ r, g r * h s := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      congr 1; funext s
      by_cases hs1 : s ∈ Ioc r₀ r₁
      · rw [Set.indicator_of_mem hs1]
        by_cases hs2 : s ≤ r
        · rw [Set.indicator_of_mem (show (r, s) ∈ T1 from hs2), Set.indicator_of_mem (show s ∈ Ioc r₀ r from ⟨hs1.1, hs2⟩)]
        · rw [Set.indicator_of_notMem (show (r, s) ∉ T1 from hs2), Set.indicator_of_notMem (fun hm : s ∈ Ioc r₀ r => hs2 hm.2)]
      · rw [Set.indicator_of_notMem hs1, Set.indicator_of_notMem (fun hm : s ∈ Ioc r₀ r => hs1 ⟨hm.1, hm.2.trans hr.2⟩)]
    rw [heq, integral_const_mul]; simp only [prim, intervalIntegral.integral_of_le hr.1.le]
  have hI2 : (∫ p, T2.indicator (fun p => g p.1 * h p.2) p ∂(volume.restrict (Ioc r₀ r₁)).prod (volume.restrict (Ioc r₀ r₁))) =
      ∫ s in r₀..r₁, prim r₀ g s * h s := by
    rw [integral_prod_symm _ (hprod.indicator hT2), intervalIntegral.integral_of_le h01]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
    have heq : (∫ r in Ioc r₀ r₁, T2.indicator (fun p => g p.1 * h p.2) (r, s)) =
        ∫ r in Ioo r₀ s, g r * h s := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioo]
      congr 1; funext r
      by_cases hr1 : r ∈ Ioc r₀ r₁
      · rw [Set.indicator_of_mem hr1]
        by_cases hr2 : r < s
        · rw [Set.indicator_of_mem (show (r, s) ∈ T2 from hr2), Set.indicator_of_mem (show r ∈ Ioo r₀ s from ⟨hr1.1, hr2⟩)]
        · rw [Set.indicator_of_notMem (show (r, s) ∉ T2 from hr2), Set.indicator_of_notMem (fun hm : r ∈ Ioo r₀ s => hr2 hm.2)]
      · rw [Set.indicator_of_notMem hr1, Set.indicator_of_notMem (fun hm : r ∈ Ioo r₀ s => hr1 ⟨hm.1, hm.2.le.trans hs.2⟩)]
    rw [heq, integral_mul_const, setIntegral_congr_set Ioo_ae_eq_Ioc]
    simp only [prim, intervalIntegral.integral_of_le hs.1.le]
  linarith

lemma prim_sq_eq {r₀ r₁ : ℝ} (h01 : r₀ ≤ r₁) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioc r₀ r₁)) :
    prim r₀ (fun s => 2 * prim r₀ v s * v s) r₁ = (prim r₀ v r₁) ^ 2 := by
  have h := ibp_prim_eq h01 hv hv
  have heq : (∫ r in r₀..r₁, v r * prim r₀ v r) = ∫ r in r₀..r₁, prim r₀ v r * v r :=
    intervalIntegral.integral_congr fun r _ => mul_comm _ _
  have h2 : prim r₀ (fun s => 2 * prim r₀ v s * v s) r₁ = 2 * ∫ r in r₀..r₁, prim r₀ v r * v r := by
    simp only [prim, mul_assoc, intervalIntegral.integral_const_mul]
  rw [heq] at h; rw [h2]; nlinarith

lemma prim_continuousOn {r₀ r₁ : ℝ} (h01 : r₀ ≤ r₁) {v : ℝ → ℝ}
    (hv : IntegrableOn v (Ioc r₀ r₁)) : ContinuousOn (prim r₀ v) (Icc r₀ r₁) := by
  have hi : IntegrableOn v (uIcc r₀ r₁) volume := by rw [uIcc_of_le h01]; exact hv.congr_set_ae Ioc_ae_eq_Icc.symm
  exact intervalIntegral.continuousOn_primitive_interval hi |>.mono (by rw [uIcc_of_le h01])

lemma memLp_two_of_sq_integrable {r₀ r₁ : ℝ} {v : ℝ → ℝ}
    (hm : AEStronglyMeasurable v (volume.restrict (Ioc r₀ r₁)))
    (hsq : IntegrableOn (fun r => v r ^ 2) (Ioc r₀ r₁)) :
    MemLp v 2 (volume.restrict (Ioc r₀ r₁)) := by
  rw [memLp_two_iff_integrable_sq hm]; exact hsq

lemma integrableOn_Ioc_of_memLp_two {r₀ r₁ : ℝ} {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioc r₀ r₁))) :
    IntegrableOn v (Ioc r₀ r₁) := by
  have : IsFiniteMeasure (volume.restrict (Ioc r₀ r₁)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  exact hv.integrable one_le_two

lemma ibp_rel_eq {ell n r₀ r₁ : ℝ} (hr₀ : 0 < r₀) (h01 : r₀ < r₁) {v u : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioc r₀ r₁)))
    (hu : MemLp u 2 (volume.restrict (Ioc r₀ r₁)))
    (hf1 : prim r₀ v r₁ = 1) (ha1 : prim r₀ u r₁ = n) :
    relEnergy ell n r₀ r₁ v u =
      n + ∫ r in r₀..r₁, r * ((max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 +
        (u r / r - wPot (prim r₀ v r)) ^ 2 - (1 - ell) * wPot (prim r₀ v r) ^ 2) := by
  have hv1 := integrableOn_Ioc_of_memLp_two hv
  have hu1 := integrableOn_Ioc_of_memLp_two hu
  have hfc := prim_continuousOn h01.le hv1
  have hac := prim_continuousOn h01.le hu1
  obtain ⟨Bf, hBf⟩ := isCompact_Icc.exists_bound_of_continuousOn hfc
  obtain ⟨Ba, hBa⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
  have hfv1 : IntegrableOn (fun r => 2 * prim r₀ v r * v r) (Ioc r₀ r₁) :=
    (hv1.norm.const_mul (2 * max Bf 0)).mono'
      (((continuousOn_const.mul (hfc.mono Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc).mul hv1.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
        have : |prim r₀ v r| ≤ max Bf 0 := by
          have := (hBf r (Ioc_subset_Icc_self hr)).trans (le_max_left Bf 0); rwa [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (v r)])
  have hfv_prim : ∀ r ∈ Icc r₀ r₁, prim r₀ (fun s => 2 * prim r₀ v s * v s) r = (prim r₀ v r) ^ 2 :=
    fun r hr => prim_sq_eq hr.1 (hv1.mono_set (Ioc_subset_Ioc_right hr.2))
  have hcross : (∫ r in r₀..r₁, 2 * (n - prim r₀ u r) * prim r₀ v r * v r) =
      n - ∫ r in r₀..r₁, 2 * u r * wPot (prim r₀ v r) := by
    have hibp := ibp_prim_eq h01.le hu1 hfv1
    rw [ha1, hfv_prim r₁ ⟨h01.le, le_rfl⟩, hf1, one_pow, mul_one] at hibp
    have hL : (∫ r in r₀..r₁, 2 * (n - prim r₀ u r) * prim r₀ v r * v r) =
        n * (∫ r in r₀..r₁, 2 * prim r₀ v r * v r) -
          ∫ r in r₀..r₁, prim r₀ u r * (2 * prim r₀ v r * v r) := by
      have hi1 : IntervalIntegrable (fun r => n * (2 * prim r₀ v r * v r)) volume r₀ r₁ :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr (hfv1.const_mul n)
      have hi2 : IntervalIntegrable (fun r => prim r₀ u r * (2 * prim r₀ v r * v r)) volume r₀ r₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le]
        exact (hfv1.norm.const_mul (max Ba 0)).mono'
          ((hac.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul hfv1.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            have : |prim r₀ u r| ≤ max Ba 0 := by
              have := (hBa r (Ioc_subset_Icc_self hr)).trans (le_max_left Ba 0); rwa [Real.norm_eq_abs] at this
            nlinarith [abs_nonneg (2 * prim r₀ v r * v r)])
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi1 hi2]
      exact intervalIntegral.integral_congr fun r _ => by ring
    have hfv_int1 : ∫ r in r₀..r₁, 2 * prim r₀ v r * v r = 1 := by
      have := hfv_prim r₁ ⟨h01.le, le_rfl⟩; rwa [hf1, one_pow] at this
    have hu_sq : (∫ r in r₀..r₁, u r * prim r₀ (fun s => 2 * prim r₀ v s * v s) r) =
        ∫ r in r₀..r₁, u r * (prim r₀ v r) ^ 2 :=
      intervalIntegral.integral_congr fun r hr => by
        rw [uIcc_of_le h01.le] at hr; rw [hfv_prim r hr]
    have hR : n - ∫ r in r₀..r₁, 2 * u r * wPot (prim r₀ v r) =
        ∫ r in r₀..r₁, u r * (prim r₀ v r) ^ 2 := by
      have hi_u : IntervalIntegrable u volume r₀ r₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le).mpr hu1
      have hi_uf : IntervalIntegrable (fun r => u r * (prim r₀ v r) ^ 2) volume r₀ r₁ := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le]
        exact (hu1.norm.const_mul ((max Bf 0) ^ 2)).mono'
          (hu1.aestronglyMeasurable.mul (((hfc.mono Ioc_subset_Icc_self).pow 2).aestronglyMeasurable measurableSet_Ioc))
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow, Real.norm_eq_abs]
            have : |prim r₀ v r| ≤ max Bf 0 := by
              have := (hBf r (Ioc_subset_Icc_self hr)).trans (le_max_left Bf 0); rwa [Real.norm_eq_abs] at this
            calc |u r| * |prim r₀ v r| ^ 2 ≤ |u r| * (max Bf 0) ^ 2 := by gcongr
              _ = (max Bf 0) ^ 2 * |u r| := mul_comm _ _)
      have hsub := intervalIntegral.integral_sub hi_u hi_uf
      rw [show ∫ r in r₀..r₁, u r = n from ha1] at hsub
      have hw : (∫ r in r₀..r₁, 2 * u r * wPot (prim r₀ v r)) =
          ∫ r in r₀..r₁, (u r - u r * (prim r₀ v r) ^ 2) :=
        intervalIntegral.integral_congr fun r _ => by unfold wPot; ring
      linarith
    rw [hL, hfv_int1, mul_one]; rw [hu_sq] at hibp; linarith
  -- Verify integrability of the remaining terms (`r P^2`, `u^2 / r`, `r wPot(f)^2`)!
  have hP_int : IntervalIntegrable (fun r => r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2) volume r₀ r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le]
    have hsq_v : IntegrableOn (fun r => v r ^ 2) (Ioc r₀ r₁) := hv.integrable_sq
    let Cq := (|n| + max Ba 0) * max Bf 0 / r₀
    have hbd : ∀ r ∈ Ioc r₀ r₁,
        ‖r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2‖ ≤ r₁ * (2 * v r ^ 2 + 2 * Cq ^ 2) := by
      intro r hr
      have hrp : 0 < r := lt_trans hr₀ hr.1
      rw [Real.norm_of_nonneg (by positivity)]
      have h1 : |((n - prim r₀ u r) * prim r₀ v r / r)| ≤ Cq := by
        rw [abs_div, abs_mul, abs_of_pos hrp]
        have ha' : |prim r₀ u r| ≤ max Ba 0 := by
          have := (hBa r (Ioc_subset_Icc_self hr)).trans (le_max_left Ba 0); rwa [Real.norm_eq_abs] at this
        have hf' : |prim r₀ v r| ≤ max Bf 0 := by
          have := (hBf r (Ioc_subset_Icc_self hr)).trans (le_max_left Bf 0); rwa [Real.norm_eq_abs] at this
        have hnum : |n - prim r₀ u r| * |prim r₀ v r| ≤ (|n| + max Ba 0) * max Bf 0 :=
          mul_le_mul ((abs_sub n _).trans (by linarith)) hf' (abs_nonneg _) (by positivity)
        calc |n - prim r₀ u r| * |prim r₀ v r| / r
            ≤ (|n| + max Ba 0) * max Bf 0 / r := div_le_div_of_nonneg_right hnum hrp.le
          _ ≤ (|n| + max Ba 0) * max Bf 0 / r₀ := div_le_div_of_nonneg_left (by positivity) hr₀ hr.1.le
      have h2 : (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 ≤ 2 * v r ^ 2 + 2 * Cq ^ 2 := by
        have hm : (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 ≤
            (v r - (n - prim r₀ u r) * prim r₀ v r / r) ^ 2 := by
          by_cases h : 0 ≤ v r - (n - prim r₀ u r) * prim r₀ v r / r
          · rw [max_eq_right h]
          · rw [max_eq_left (le_of_not_ge h), zero_pow (by decide)]; exact sq_nonneg _
        have habs := abs_le.mp h1
        nlinarith [sq_nonneg (v r + (n - prim r₀ u r) * prim r₀ v r / r),
          sq_nonneg (Cq - |(n - prim r₀ u r) * prim r₀ v r / r|), sq_abs ((n - prim r₀ u r) * prim r₀ v r / r)]
      nlinarith [hr.2]
    have hmeas : AEStronglyMeasurable (fun r => r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2)
        (volume.restrict (Ioc r₀ r₁)) := by
      have hq : ContinuousOn (fun r => (n - prim r₀ u r) * prim r₀ v r / r) (Ioc r₀ r₁) :=
        ((continuousOn_const.sub (hac.mono Ioc_subset_Icc_self)).mul (hfc.mono Ioc_subset_Icc_self)).div
          continuousOn_id (fun r hr => (lt_trans hr₀ hr.1).ne')
      exact continuous_id.aestronglyMeasurable.mul
        ((aestronglyMeasurable_const.sup (hv.aestronglyMeasurable.sub (hq.aestronglyMeasurable measurableSet_Ioc))).pow 2)
    have hdom : IntegrableOn (fun r => r₁ * (2 * v r ^ 2 + 2 * Cq ^ 2)) (Ioc r₀ r₁) :=
      ((hsq_v.const_mul 2).add (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).const_mul r₁
    exact hdom.mono' hmeas (ae_restrict_of_forall_mem measurableSet_Ioc hbd)
  have hu2_int : IntervalIntegrable (fun r => u r ^ 2 / r) volume r₀ r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le]
    refine (hu.integrable_sq.div_const r₀).mono'
      ((hu.aestronglyMeasurable.pow 2).mul measurable_id.inv.aestronglyMeasurable |> fun h => h.congr (Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
    have hrp : 0 < r := lt_trans hr₀ hr.1
    rw [Real.norm_of_nonneg (by positivity)]; exact div_le_div_of_nonneg_left (sq_nonneg _) hr₀ hr.1.le
  have hw2_int : IntervalIntegrable (fun r => r * wPot (prim r₀ v r) ^ 2) volume r₀ r₁ := by
    have hc : ContinuousOn (fun r => r * wPot (prim r₀ v r) ^ 2) (Icc r₀ r₁) :=
      continuousOn_id.mul (((continuousOn_const.sub (hfc.pow 2)).div_const 2).pow 2)
    exact hc.intervalIntegrable_of_Icc h01.le
  have huw_int : IntervalIntegrable (fun r => 2 * u r * wPot (prim r₀ v r)) volume r₀ r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le]
    have hwc : ContinuousOn (fun r => wPot (prim r₀ v r)) (Icc r₀ r₁) :=
      (continuousOn_const.sub (hfc.pow 2)).div_const 2
    obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
    exact (hu1.norm.const_mul (2 * max Bw 0)).mono'
      ((aestronglyMeasurable_const.mul hu1.aestronglyMeasurable).mul
        ((hwc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos, Real.norm_eq_abs]
        have : |wPot (prim r₀ v r)| ≤ max Bw 0 := by
          have := (hBw r (Ioc_subset_Icc_self hr)).trans (le_max_left Bw 0); rwa [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (u r)])
  have hcr_int : IntervalIntegrable (fun r => 2 * (n - prim r₀ u r) * prim r₀ v r * v r) volume r₀ r₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h01.le]
    have hqc : ContinuousOn (fun r => 2 * (n - prim r₀ u r) * prim r₀ v r) (Icc r₀ r₁) :=
      (continuousOn_const.mul (continuousOn_const.sub hac)).mul hfc
    obtain ⟨Bq, hBq⟩ := isCompact_Icc.exists_bound_of_continuousOn hqc
    exact (hv1.norm.const_mul (max Bq 0)).mono'
      (((hqc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).mul hv1.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        have : |2 * (n - prim r₀ u r) * prim r₀ v r| ≤ max Bq 0 := by
          have := (hBq r (Ioc_subset_Icc_self hr)).trans (le_max_left Bq 0); rwa [Real.norm_eq_abs] at this
        nlinarith [abs_nonneg (v r)])
  have hLHS : relEnergy ell n r₀ r₁ v u =
      (∫ r in r₀..r₁, r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2) +
      (∫ r in r₀..r₁, 2 * (n - prim r₀ u r) * prim r₀ v r * v r) +
      (∫ r in r₀..r₁, u r ^ 2 / r) +
      ell * (∫ r in r₀..r₁, r * wPot (prim r₀ v r) ^ 2) := by
    unfold relEnergy relDens
    rw [show (fun r => r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 +
        2 * (n - prim r₀ u r) * prim r₀ v r * v r + u r ^ 2 / r + ell * r * wPot (prim r₀ v r) ^ 2) =
      fun r => ((r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 +
        2 * (n - prim r₀ u r) * prim r₀ v r * v r) + u r ^ 2 / r) +
        ell * (r * wPot (prim r₀ v r) ^ 2) from funext fun _ => by ring]
    rw [intervalIntegral.integral_add ((hP_int.add hcr_int).add hu2_int) (hw2_int.const_mul ell),
      intervalIntegral.integral_add (hP_int.add hcr_int) hu2_int,
      intervalIntegral.integral_add hP_int hcr_int,
      intervalIntegral.integral_const_mul]
  have hRHS : (∫ r in r₀..r₁, r * ((max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 +
        (u r / r - wPot (prim r₀ v r)) ^ 2 - (1 - ell) * wPot (prim r₀ v r) ^ 2)) =
      (∫ r in r₀..r₁, r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2) +
      (∫ r in r₀..r₁, u r ^ 2 / r) -
      (∫ r in r₀..r₁, 2 * u r * wPot (prim r₀ v r)) +
      ell * (∫ r in r₀..r₁, r * wPot (prim r₀ v r) ^ 2) := by
    have heq : EqOn (fun r => r * ((max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 +
        (u r / r - wPot (prim r₀ v r)) ^ 2 - (1 - ell) * wPot (prim r₀ v r) ^ 2))
      (fun r => ((r * (max 0 (v r - (n - prim r₀ u r) * prim r₀ v r / r)) ^ 2 + u r ^ 2 / r) -
        2 * u r * wPot (prim r₀ v r)) + ell * (r * wPot (prim r₀ v r) ^ 2)) (uIoc r₀ r₁) := by
      intro r hr; rw [uIoc_of_le h01.le] at hr
      have hrp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'
      field_simp [hrp]; ring
    rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => heq hr),
      intervalIntegral.integral_add ((hP_int.add hu2_int).sub huw_int) (hw2_int.const_mul ell),
      intervalIntegral.integral_sub (hP_int.add hu2_int) huw_int,
      intervalIntegral.integral_add hP_int hu2_int,
      intervalIntegral.integral_const_mul]
  rw [hLHS, hRHS, hcross]; ring

/-! ### Weak sequential compactness in any real Hilbert space (diagonalization + Riesz) -/

lemma exists_weak_subseq_hilbert {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (x : ℕ → H) {M : ℝ} (hM : 0 ≤ M) (hbd : ∀ k : ℕ, ‖x k‖ ≤ M) :
    ∃ (σ : ℕ → ℕ) (xStar : H), StrictMono σ ∧ ‖xStar‖ ≤ M ∧
      ∀ y : H, Tendsto (fun k => ⟪x (σ k), y⟫_ℝ) atTop (nhds ⟪xStar, y⟫_ℝ) := by
  -- Diagonalize `k ↦ ⟪x k, x j⟫` over all `j : ℕ`!
  have hstep : ∀ (j : ℕ) (τ : ℕ → ℕ), StrictMono τ →
      ∃ τ' : ℕ → ℕ, StrictMono τ' ∧ (∀ k, ∃ m ≥ k, τ' k = τ m) ∧
        ∃ L : ℝ, Tendsto (fun k => ⟪x (τ' k), x j⟫_ℝ) atTop (nhds L) := by
    intro j τ hτ
    have hb : ∀ k, ⟪x (τ k), x j⟫_ℝ ∈ Icc (-(M ^ 2)) (M ^ 2) := fun k => by
      have := abs_real_inner_le_norm (x (τ k)) (x j)
      have hprod := mul_le_mul (hbd (τ k)) (hbd j) (norm_nonneg _) hM
      exact abs_le.mp (by nlinarith)
    obtain ⟨L, _, ρ, hρ_mono, hρ_lim⟩ := isCompact_Icc.tendsto_subseq hb
    exact ⟨τ ∘ ρ, hτ.comp hρ_mono, fun k => ⟨ρ k, hρ_mono.id_le k, rfl⟩, L, hρ_lim⟩
  -- Build nested subsequences `sub : ℕ → ℕ → ℕ`
  let sub : ℕ → {f : ℕ → ℕ // StrictMono f} :=
    Nat.rec ⟨id, strictMono_id⟩ fun j p =>
      let h := hstep j p.1 p.2
      ⟨Classical.choose h, (Classical.choose_spec h).1⟩
  have hsub_nest : ∀ j k, ∃ m ≥ k, (sub (j + 1)).1 k = (sub j).1 m := fun j k =>
    (Classical.choose_spec (hstep j (sub j).1 (sub j).2)).2.1 k
  have hsub_conv : ∀ j, ∃ L : ℝ, Tendsto (fun k => ⟪x ((sub (j + 1)).1 k), x j⟫_ℝ) atTop (nhds L) :=
    fun j => (Classical.choose_spec (hstep j (sub j).1 (sub j).2)).2.2
  have hsub_mono_nest : ∀ j i, j ≤ i → ∀ k, ∃ m ≥ k, (sub i).1 k = (sub j).1 m := by
    intro j i hji
    induction hji with
    | refl => exact fun k => ⟨k, le_rfl, rfl⟩
    | step _ ih =>
      intro k
      obtain ⟨m1, hm1, he1⟩ := hsub_nest _ k
      obtain ⟨m2, hm2, he2⟩ := ih m1
      exact ⟨m2, hm1.trans hm2, he1.trans he2⟩
  let σ : ℕ → ℕ := fun k => (sub k).1 k
  have hσ_mono : StrictMono σ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    obtain ⟨m, hm, he⟩ := hsub_nest k (k + 1)
    change (sub k).1 k < (sub (k + 1)).1 (k + 1)
    rw [he]; exact (sub k).2 (by omega)
  -- `k ↦ ⟪x (σ k), x j⟫` converges for every `j : ℕ` (since tail lies in `sub (j + 1)`!)
  have hconv_j : ∀ j : ℕ, ∃ L : ℝ, Tendsto (fun k => ⟪x (σ k), x j⟫_ℝ) atTop (nhds L) := by
    intro j
    obtain ⟨L, hL⟩ := hsub_conv j
    refine ⟨L, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hL ε hε
    refine ⟨max N (j + 1), fun k hk => ?_⟩
    have hj : j + 1 ≤ k := le_trans (le_max_right _ _) hk
    obtain ⟨m, hm, he⟩ := hsub_mono_nest (j + 1) k hj k
    change dist ⟪x ((sub k).1 k), x j⟫_ℝ L < ε
    rw [he]; exact hN m (le_trans (le_max_left _ _) (hk.trans hm))
  -- Extend convergence to `S := closure (span range x)` and then all of `H = S ⊕ Sᗮ`!
  let S : Submodule ℝ H := (Submodule.span ℝ (range x)).topologicalClosure
  have hconv_span : ∀ y ∈ Submodule.span ℝ (range x), CauchySeq (fun k => ⟪x (σ k), y⟫_ℝ) := by
    intro y hy
    refine Submodule.span_induction (fun z hz => ?_) ?_ ?_ ?_ hy
    · rcases hz with ⟨j, rfl⟩
      exact (Classical.choose_spec (hconv_j j)).cauchySeq
    · simp [cauchySeq_const]
    · intro a b _ _ ha hb
      simp_rw [inner_add_right]
      exact ha.add hb
    · intro c a _ ha
      simp_rw [inner_smul_right]
      exact (Metric.cauchySeq_iff.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp ha (ε / (|c| + 1)) (by positivity)
        refine ⟨N, fun m hm k hk => ?_⟩
        rw [Real.dist_eq, show c * ⟪x (σ m), a⟫_ℝ - c * ⟪x (σ k), a⟫_ℝ = c * (⟪x (σ m), a⟫_ℝ - ⟪x (σ k), a⟫_ℝ) by ring, abs_mul]
        have h1 := hN m hm k hk; rw [Real.dist_eq] at h1
        calc |c| * |⟪x (σ m), a⟫_ℝ - ⟪x (σ k), a⟫_ℝ|
            ≤ |c| * (ε / (|c| + 1)) := by gcongr
          _ < (|c| + 1) * (ε / (|c| + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity))
  have hconv_S : ∀ y ∈ S, CauchySeq (fun k => ⟪x (σ k), y⟫_ℝ) := by
    intro y hy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hcl : y ∈ closure (Submodule.span ℝ (range x) : Set H) := hy
    obtain ⟨z, hz_mem, hz_dist⟩ := Metric.mem_closure_iff.mp hcl (ε / (3 * (M + 1))) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (hconv_span z hz_mem) (ε / 3) (by positivity)
    refine ⟨N, fun m hm k hk => ?_⟩
    have h1 : |⟪x (σ m), y⟫_ℝ - ⟪x (σ m), z⟫_ℝ| ≤ M * dist y z := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (by rw [← dist_eq_norm]; gcongr; exact hbd (σ m))
    have h2 : |⟪x (σ k), y⟫_ℝ - ⟪x (σ k), z⟫_ℝ| ≤ M * dist y z := by
      rw [← inner_sub_right]
      exact (abs_real_inner_le_norm _ _).trans (by rw [← dist_eq_norm]; gcongr; exact hbd (σ k))
    have h3 : |⟪x (σ m), z⟫_ℝ - ⟪x (σ k), z⟫_ℝ| < ε / 3 := by simpa [Real.dist_eq] using hN m hm k hk
    have hMd : M * dist y z < ε / 3 := by
      have : M * (ε / (3 * (M + 1))) < ε / 3 := by
        rw [show ε / 3 = (M + 1) * (ε / (3 * (M + 1))) by field_simp [show M + 1 ≠ 0 by positivity]]
        exact mul_lt_mul_of_pos_right (by linarith) (by positivity)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hz_dist.le hM) this
    rw [Real.dist_eq]
    calc |⟪x (σ m), y⟫_ℝ - ⟪x (σ k), y⟫_ℝ|
        = |(⟪x (σ m), y⟫_ℝ - ⟪x (σ m), z⟫_ℝ) + (⟪x (σ m), z⟫_ℝ - ⟪x (σ k), z⟫_ℝ) - (⟪x (σ k), y⟫_ℝ - ⟪x (σ k), z⟫_ℝ)| := by ring_nf
      _ ≤ |⟪x (σ m), y⟫_ℝ - ⟪x (σ m), z⟫_ℝ| + |⟪x (σ m), z⟫_ℝ - ⟪x (σ k), z⟫_ℝ| + |⟪x (σ k), y⟫_ℝ - ⟪x (σ k), z⟫_ℝ| := by
          linarith [abs_sub ((⟪x (σ m), y⟫_ℝ - ⟪x (σ m), z⟫_ℝ) + (⟪x (σ m), z⟫_ℝ - ⟪x (σ k), z⟫_ℝ)) (⟪x (σ k), y⟫_ℝ - ⟪x (σ k), z⟫_ℝ),
            abs_add_le (⟪x (σ m), y⟫_ℝ - ⟪x (σ m), z⟫_ℝ) (⟪x (σ m), z⟫_ℝ - ⟪x (σ k), z⟫_ℝ)]
      _ < ε := by linarith
  have : S.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace S
  have hconv_all : ∀ y : H, ∃ L : ℝ, Tendsto (fun k => ⟪x (σ k), y⟫_ℝ) atTop (nhds L) := by
    intro y
    obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.exists_add_mem_mem_orthogonal (K := S) y
    have hcs : CauchySeq (fun k => ⟪x (σ k), s⟫_ℝ) := hconv_S s hs
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcs
    refine ⟨L, hL.congr fun k => ?_⟩
    have hx_mem : x (σ k) ∈ S := subset_closure (Submodule.subset_span ⟨σ k, rfl⟩)
    rw [inner_add_right, (Submodule.mem_orthogonal S t).mp ht _ hx_mem, add_zero]
  choose ℓ hℓ using hconv_all
  let lin : H →ₗ[ℝ] ℝ := {
    toFun := ℓ
    map_add' := fun y z => tendsto_nhds_unique (hℓ (y + z))
      (by simpa [inner_add_right] using (hℓ y).add (hℓ z))
    map_smul' := fun c y => tendsto_nhds_unique (hℓ (c • y))
      (by simpa [inner_smul_right] using (hℓ y).const_smul c)
  }
  let clm : StrongDual ℝ H := lin.mkContinuous M fun y => by
    rw [Real.norm_eq_abs]
    exact le_of_tendsto (hℓ y).abs (Eventually.of_forall fun k =>
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hbd (σ k)) (norm_nonneg y)))
  let xStar : H := (InnerProductSpace.toDual ℝ H).symm clm
  have hx_inner : ∀ y : H, ⟪xStar, y⟫_ℝ = ℓ y := fun y => by
    change InnerProductSpace.toDual ℝ H xStar y = clm y
    simp [xStar]
  refine ⟨σ, xStar, hσ_mono, ?_, fun y => by rw [hx_inner]; exact hℓ y⟩
  have hnorm_eq : ‖xStar‖ = ‖clm‖ := by
    have := (InnerProductSpace.toDual ℝ H).symm.norm_map clm; exact this
  rw [hnorm_eq]
  exact lin.mkContinuous_norm_le hM _

/-! ### Clamping an `H^1` function `a(r) = ∫_{r₀}^r u` to `[0, n]` -/

private lemma chain_rule_prim {r₀ r₁ : ℝ} (h01 : r₀ ≤ r₁) {u : ℝ → ℝ}
    (hu : IntegrableOn u (Ioc r₀ r₁)) {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ 1 Φ)
    (hΦ_bd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |deriv Φ x| ≤ C) :
    ∀ r ∈ Icc r₀ r₁, Φ (prim r₀ u r) - Φ 0 = ∫ s in r₀..r, deriv Φ (prim r₀ u s) * u s := by
  intro r hr
  let uTilde : ℝ → ℝ := (Ioc r₀ r₁).indicator u
  have huTilde : Integrable uTilde volume := (integrable_indicator_iff measurableSet_Ioc).mpr hu
  obtain ⟨C, hC, hC_bd⟩ := hΦ_bd
  have hΦ_lip : ∀ x y : ℝ, |Φ x - Φ y| ≤ C * |x - y| := fun x y => by
    have := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ => hΦ.differentiable one_ne_zero z)
      (fun z _ => by simpa [Real.norm_eq_abs] using hC_bd z) convex_univ (mem_univ y) (mem_univ x)
    simpa [Real.norm_eq_abs] using this
  have hseq : ∀ k : ℕ, ∃ g : ℝ → ℝ, Continuous g ∧ Integrable g volume ∧
      (∫ s : ℝ, ‖uTilde s - g s‖) ≤ 1 / ((k : ℝ) + 1) := fun k => by
    obtain ⟨g, _, hbd, hcg, hig⟩ := huTilde.exists_hasCompactSupport_integral_sub_le (show 0 < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨g, hcg, hig, hbd⟩
  choose g hg_cont hg_int hg_L1 using hseq
  have hftc_k : ∀ k : ℕ, Φ (prim r₀ (g k) r) - Φ 0 = ∫ s in r₀..r, deriv Φ (prim r₀ (g k) s) * g k s := by
    intro k
    have hd : ∀ s : ℝ, HasDerivAt (fun t => Φ (prim r₀ (g k) t)) (deriv Φ (prim r₀ (g k) s) * g k s) s := fun s =>
      (hΦ.differentiable one_ne_zero (prim r₀ (g k) s)).hasDerivAt.comp s
        (intervalIntegral.integral_hasDerivAt_right ((hg_cont k).intervalIntegrable _ _)
          ((hg_cont k).stronglyMeasurableAtFilter _ _) (hg_cont k).continuousAt)
    have hc : Continuous (fun s => deriv Φ (prim r₀ (g k) s) * g k s) :=
      ((hΦ.continuous_deriv le_rfl).comp
        (intervalIntegral.continuous_primitive (fun a b => (hg_cont k).intervalIntegrable a b) r₀)).mul (hg_cont k)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd s) (hc.intervalIntegrable r₀ r)
    simpa [prim] using h.symm
  have hprim_unif : ∀ k : ℕ, ∀ s ∈ Icc r₀ r₁, |prim r₀ u s - prim r₀ (g k) s| ≤ 1 / ((k : ℝ) + 1) := by
    intro k s hs
    have heq_u : prim r₀ u s = ∫ t in r₀..s, uTilde t :=
      intervalIntegral.integral_congr_ae (ae_of_all _ fun t ht => by
        rw [uIoc_of_le hs.1] at ht; exact (Set.indicator_of_mem (show t ∈ Ioc r₀ r₁ from ⟨ht.1, ht.2.trans hs.2⟩) u).symm)
    rw [heq_u]; unfold prim
    rw [← intervalIntegral.integral_sub (huTilde.intervalIntegrable) ((hg_cont k).intervalIntegrable _ _)]
    calc |∫ t in r₀..s, (uTilde t - g k t)|
        ≤ ∫ t in r₀..s, ‖uTilde t - g k t‖ := by
          simpa [Real.norm_eq_abs] using intervalIntegral.abs_integral_le_integral_abs hs.1
      _ ≤ ∫ t : ℝ, ‖uTilde t - g k t‖ := by
          rw [intervalIntegral.integral_of_le hs.1]
          exact setIntegral_le_integral (huTilde.sub (hg_int k)).norm (Eventually.of_forall fun _ => norm_nonneg _)
      _ ≤ 1 / ((k : ℝ) + 1) := hg_L1 k
  have hLHS : Tendsto (fun k => Φ (prim r₀ (g k) r) - Φ 0) atTop (nhds (Φ (prim r₀ u r) - Φ 0)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
      (by simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C))
    intro k
    rw [Real.norm_eq_abs, show (Φ (prim r₀ (g k) r) - Φ 0) - (Φ (prim r₀ u r) - Φ 0) =
      Φ (prim r₀ (g k) r) - Φ (prim r₀ u r) by ring, abs_sub_comm]
    simpa [one_div] using (hΦ_lip _ _).trans (mul_le_mul_of_nonneg_left (hprim_unif k r hr) hC)
  have hRHS : Tendsto (fun k => ∫ s in r₀..r, deriv Φ (prim r₀ (g k) s) * g k s) atTop
      (nhds (∫ s in r₀..r, deriv Φ (prim r₀ u s) * u s)) := by
    have hac := prim_continuousOn h01 hu
    obtain ⟨Ba, hBa⟩ := isCompact_Icc.exists_bound_of_continuousOn hac
    let K := Icc (-(max Ba 0 + 1)) (max Ba 0 + 1)
    have huc : UniformContinuousOn (deriv Φ) K := isCompact_Icc.uniformContinuousOn_of_continuous (hΦ.continuous_deriv le_rfl).continuousOn
    refine Metric.tendsto_atTop.mpr fun ε hε => ?_
    let Iu : ℝ := ∫ s in Ioc r₀ r, |u s|
    have hIu_nn : 0 ≤ Iu := setIntegral_nonneg measurableSet_Ioc fun _ _ => abs_nonneg _
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (2 * (Iu + 1))) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / δ) (max (2 * C / ε) 1))
    refine ⟨N, fun k hk => ?_⟩
    have h1k_pos : 0 < 1 / ((k : ℝ) + 1) := by positivity
    have h1k_lt_δ : 1 / ((k : ℝ) + 1) < δ := by
      have hgt : 1 / δ < (k : ℝ) + 1 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk))
      rw [div_lt_iff₀ hδ_pos] at hgt; rw [div_lt_iff₀ (by positivity)]; linarith
    have h1k_lt_C : C * (1 / ((k : ℝ) + 1)) < ε / 2 := by
      have hgt : 2 * C / ε < (k : ℝ) + 1 := lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_right _ _))
        (lt_of_lt_of_le hN (by exact_mod_cast Nat.le_succ_of_le hk))
      have h2 : 2 * C < ((k : ℝ) + 1) * ε := by rwa [div_lt_iff₀ hε] at hgt
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) two_pos]; linarith
    have h1k_le_1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      have hgt : 1 ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg k (α := ℝ)]
      exact div_le_one_of_le₀ hgt (by positivity)
    have hsub_u : IntegrableOn u (Ioc r₀ r) := hu.mono_set (Ioc_subset_Ioc_right hr.2)
    have hsub_g : IntegrableOn (g k) (Ioc r₀ r) := (hg_int k).integrableOn
    have hi1 : IntegrableOn (fun s => deriv Φ (prim r₀ (g k) s) * g k s) (Ioc r₀ r) :=
      ((hΦ.continuous_deriv le_rfl).comp
        (intervalIntegral.continuous_primitive (fun a b => (hg_cont k).intervalIntegrable a b) r₀) |>.mul (hg_cont k)).integrableOn_Ioc
    have hi2 : IntegrableOn (fun s => deriv Φ (prim r₀ u s) * u s) (Ioc r₀ r) :=
      (hsub_u.norm.const_mul C).mono'
        ((((hΦ.continuous_deriv le_rfl).continuousOn.comp (hac.mono (Icc_subset_Icc_right hr.2)) (fun _ _ => mem_univ _)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul hsub_u.aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun s _ => by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hC_bd _) (abs_nonneg _))
    rw [Real.dist_eq, intervalIntegral.integral_of_le hr.1, intervalIntegral.integral_of_le hr.1,
      ← integral_sub hi1 hi2]
    have hpt : ∀ s ∈ Ioc r₀ r,
        |deriv Φ (prim r₀ (g k) s) * g k s - deriv Φ (prim r₀ u s) * u s| ≤
        C * ‖uTilde s - g k s‖ + (ε / (2 * (Iu + 1))) * |u s| := by
      intro s hs
      have hs' : s ∈ Icc r₀ r₁ := ⟨hs.1.le, hs.2.trans hr.2⟩
      have ha_bd : |prim r₀ u s| ≤ max Ba 0 := by
        have := (hBa s hs').trans (le_max_left Ba 0); rwa [Real.norm_eq_abs] at this
      have hdiff_s := hprim_unif k s hs'
      have hmem1 : prim r₀ u s ∈ K := abs_le.mp (by linarith)
      have hmem2 : prim r₀ (g k) s ∈ K := abs_le.mp (by
        have := abs_sub_abs_le_abs_sub (prim r₀ (g k) s) (prim r₀ u s)
        rw [abs_sub_comm] at this; linarith)
      have hderiv_diff : |deriv Φ (prim r₀ (g k) s) - deriv Φ (prim r₀ u s)| ≤ ε / (2 * (Iu + 1)) := by
        have hd : dist (prim r₀ (g k) s) (prim r₀ u s) < δ := by
          rw [Real.dist_eq, abs_sub_comm]; exact lt_of_le_of_lt hdiff_s h1k_lt_δ
        exact le_of_lt (by simpa [Real.dist_eq] using hδ _ hmem2 _ hmem1 hd)
      have hu_eq : uTilde s = u s := Set.indicator_of_mem (show s ∈ Ioc r₀ r₁ from ⟨hs.1, hs.2.trans hr.2⟩) u
      calc |deriv Φ (prim r₀ (g k) s) * g k s - deriv Φ (prim r₀ u s) * u s|
          = |deriv Φ (prim r₀ (g k) s) * (g k s - u s) + (deriv Φ (prim r₀ (g k) s) - deriv Φ (prim r₀ u s)) * u s| := by ring_nf
        _ ≤ |deriv Φ (prim r₀ (g k) s) * (g k s - u s)| + |(deriv Φ (prim r₀ (g k) s) - deriv Φ (prim r₀ u s)) * u s| := abs_add_le _ _
        _ = |deriv Φ (prim r₀ (g k) s)| * |u s - g k s| + |deriv Φ (prim r₀ (g k) s) - deriv Φ (prim r₀ u s)| * |u s| := by
            rw [abs_mul, abs_mul, abs_sub_comm (g k s) (u s)]
        _ ≤ C * ‖uTilde s - g k s‖ + (ε / (2 * (Iu + 1))) * |u s| := by
            rw [hu_eq, Real.norm_eq_abs]
            exact add_le_add (mul_le_mul_of_nonneg_right (hC_bd _) (abs_nonneg _))
              (mul_le_mul_of_nonneg_right hderiv_diff (abs_nonneg _))
    have h1 := (norm_integral_le_integral_norm _).trans
      (setIntegral_mono_on (hi1.sub hi2).norm
        (((huTilde.sub (hg_int k)).norm.integrableOn.const_mul C).add (hsub_u.norm.const_mul (ε / (2 * (Iu + 1)))))
        measurableSet_Ioc fun s hs => by simpa [Real.norm_eq_abs] using hpt s hs)
    rw [Real.norm_eq_abs] at h1
    have h1' : |∫ s in Ioc r₀ r, (deriv Φ (prim r₀ (g k) s) * g k s - deriv Φ (prim r₀ u s) * u s)| ≤
      ∫ s in Ioc r₀ r, (C * ‖uTilde s - g k s‖ + (ε / (2 * (Iu + 1))) * ‖u s‖) := h1
    have hadd_eq : (∫ s in Ioc r₀ r, (C * ‖uTilde s - g k s‖ + (ε / (2 * (Iu + 1))) * ‖u s‖)) =
        (∫ s in Ioc r₀ r, C * ‖uTilde s - g k s‖) + ∫ s in Ioc r₀ r, (ε / (2 * (Iu + 1))) * ‖u s‖ :=
      integral_add (f := fun s => C * ‖uTilde s - g k s‖) (g := fun s => (ε / (2 * (Iu + 1))) * ‖u s‖)
        ((huTilde.sub (hg_int k)).norm.integrableOn.const_mul C) (hsub_u.norm.const_mul _)
    rw [hadd_eq, integral_const_mul, integral_const_mul] at h1'
    have h2 : ∫ s in Ioc r₀ r, ‖uTilde s - g k s‖ ≤ 1 / ((k : ℝ) + 1) :=
      (setIntegral_le_integral (huTilde.sub (hg_int k)).norm (Eventually.of_forall fun _ => norm_nonneg _)).trans (hg_L1 k)
    have h3 : (ε / (2 * (Iu + 1))) * Iu < ε / 2 := by
      have : Iu / (Iu + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      have heq : (ε / (2 * (Iu + 1))) * Iu = (ε / 2) * (Iu / (Iu + 1)) := by
        field_simp [show Iu + 1 ≠ 0 by linarith]
      rw [heq]; nlinarith
    have h4 : (∫ s in Ioc r₀ r, ‖u s‖) = Iu := by simp only [Iu, Real.norm_eq_abs]
    rw [h4] at h1'
    exact lt_of_le_of_lt h1' (by linarith [mul_le_mul_of_nonneg_left h2 hC])
  exact tendsto_nhds_unique (hLHS.congr fun k => hftc_k k) hRHS

lemma exists_clamp_pair {r₀ r₁ n : ℝ} (h01 : r₀ < r₁) (hn : 0 ≤ n) {u : ℝ → ℝ}
    (hu : MemLp u 2 (volume.restrict (Ioc r₀ r₁))) (ha1 : prim r₀ u r₁ = n) :
    ∃ u' : ℝ → ℝ, MemLp u' 2 (volume.restrict (Ioc r₀ r₁)) ∧
      (∀ r, |u' r| ≤ |u r|) ∧
      (∀ r ∈ Icc r₀ r₁, prim r₀ u' r = max 0 (min n (prim r₀ u r))) := by
  let u' : ℝ → ℝ := fun r => if 0 < prim r₀ u r ∧ prim r₀ u r < n then u r else 0
  have hu1 := integrableOn_Ioc_of_memLp_two hu
  have hac := prim_continuousOn h01.le hu1
  have hu'_meas : AEStronglyMeasurable u' (volume.restrict (Ioc r₀ r₁)) := by
    let S : Set ℝ := Ioc r₀ r₁ ∩ (prim r₀ u) ⁻¹' Ioo 0 n
    have hS : MeasurableSet S := by
      have hopen : IsOpen ((Ioo r₀ r₁) ∩ (prim r₀ u) ⁻¹' Ioo 0 n) := by
        have hsub : ContinuousOn (prim r₀ u) (Ioo r₀ r₁) := hac.mono Ioo_subset_Icc_self
        exact hsub.isOpen_inter_preimage isOpen_Ioo isOpen_Ioo
      have heq : S = ((Ioo r₀ r₁) ∩ (prim r₀ u) ⁻¹' Ioo 0 n) ∪ ({r₁} ∩ (prim r₀ u) ⁻¹' Ioo 0 n) := by
        ext x; simp only [S, mem_inter_iff, mem_Ioc, mem_union, mem_Ioo, mem_singleton_iff, mem_preimage]
        constructor
        · rintro ⟨⟨h1, h2⟩, h3⟩
          rcases lt_or_eq_of_le h2 with hlt | heq
          · exact Or.inl ⟨⟨h1, hlt⟩, h3⟩
          · exact Or.inr ⟨heq, h3⟩
        · rintro (⟨⟨h1, h2⟩, h3⟩ | ⟨rfl, h3⟩)
          · exact ⟨⟨h1, h2.le⟩, h3⟩
          · exact ⟨⟨h01, le_rfl⟩, h3⟩
      rw [heq]; refine hopen.measurableSet.union ?_
      by_cases h : prim r₀ u r₁ ∈ Ioo 0 n
      · rw [inter_eq_left.mpr (singleton_subset_iff.mpr (show r₁ ∈ (prim r₀ u) ⁻¹' Ioo 0 n from h))]; exact measurableSet_singleton r₁
      · rw [show {r₁} ∩ (prim r₀ u) ⁻¹' Ioo 0 n = ∅ from eq_empty_iff_forall_notMem.mpr fun x ⟨hx1, hx2⟩ =>
          by rw [mem_singleton_iff.mp hx1] at hx2; exact h hx2]; exact MeasurableSet.empty
    have hcongr : u' =ᵐ[volume.restrict (Ioc r₀ r₁)] S.indicator u := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      dsimp only [u', Set.indicator, S]
      by_cases h : 0 < prim r₀ u r ∧ prim r₀ u r < n
      · simp [h, hr]
      · simp [h, hr]
    exact (hu.aestronglyMeasurable.indicator hS).congr hcongr.symm
  have hu'_bd : ∀ r, |u' r| ≤ |u r| := fun r => by dsimp [u']; split_ifs <;> simp [abs_nonneg]
  have hu'_lp : MemLp u' 2 (volume.restrict (Ioc r₀ r₁)) :=
    hu.norm.mono' hu'_meas (Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hu'_bd r)
  refine ⟨u', hu'_lp, hu'_bd, ?_⟩
  intro r hr
  by_cases hn0 : n = 0
  · subst hn0
    have hu'0 : u' = fun _ => 0 := funext fun s => by dsimp [u']; split_ifs with h <;> [linarith; rfl]
    rw [hu'0]; simp [prim]
  have hnpos : 0 < n := lt_of_le_of_ne hn (Ne.symm hn0)
  -- Smooth piecewise-linear cutoff derivatives `φ_m(t) = max 0 (min 1 (min (m t) (m (n - t))))`
  let φ : ℕ → ℝ → ℝ := fun m t =>
    let k : ℝ := max (m : ℝ) (2 / n + 1)
    max 0 (min 1 (min (k * t) (k * (n - t))))
  let Φ : ℕ → ℝ → ℝ := fun m x => ∫ t in (0 : ℝ)..x, φ m t
  have hφ_cont : ∀ m, Continuous (φ m) := fun m => by
    dsimp [φ]
    exact continuous_const.max (continuous_const.min
      ((continuous_const.mul continuous_id).min (continuous_const.mul (continuous_const.sub continuous_id))))
  have hφ_bd : ∀ m t, 0 ≤ φ m t ∧ φ m t ≤ 1 := fun m t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hΦ_deriv : ∀ m x, HasDerivAt (Φ m) (φ m x) x := fun m x =>
    intervalIntegral.integral_hasDerivAt_right ((hφ_cont m).intervalIntegrable _ _)
      ((hφ_cont m).stronglyMeasurableAtFilter _ _) (hφ_cont m).continuousAt
  have hΦ_cd : ∀ m, ContDiff ℝ 1 (Φ m) := fun m =>
    contDiff_one_iff_deriv.mpr ⟨fun x => (hΦ_deriv m x).differentiableAt,
      by rw [show deriv (Φ m) = φ m from funext fun x => (hΦ_deriv m x).deriv]; exact hφ_cont m⟩
  have hφ_tend : ∀ t : ℝ, Tendsto (fun m => φ m t) atTop (nhds (if 0 < t ∧ t < n then (1 : ℝ) else 0)) := by
    intro t
    by_cases ht : 0 < t ∧ t < n
    · rw [ite_eq_left ht]
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / t) (1 / (n - t)))
      filter_upwards [eventually_ge_atTop M] with m hm
      dsimp only [φ]
      have hk1 : 1 / t < max (m : ℝ) (2 / n + 1) :=
        lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hM (le_trans (by exact_mod_cast hm) (le_max_left _ _)))
      have hk2 : 1 / (n - t) < max (m : ℝ) (2 / n + 1) :=
        lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hM (le_trans (by exact_mod_cast hm) (le_max_left _ _)))
      have h1 : 1 ≤ max (m : ℝ) (2 / n + 1) * t := by rw [div_lt_iff₀ ht.1] at hk1; linarith
      have h2 : 1 ≤ max (m : ℝ) (2 / n + 1) * (n - t) := by rw [div_lt_iff₀ (sub_pos.mpr ht.2)] at hk2; linarith
      rw [min_eq_left (le_min h1 h2), max_eq_right zero_le_one]
    · rw [ite_eq_right ht]
      refine tendsto_const_nhds.congr fun m => ?_
      dsimp only [φ]
      have hkp : 0 ≤ max (m : ℝ) (2 / n + 1) := le_trans (by positivity) (le_max_right _ _)
      have hle0 : min (max (m : ℝ) (2 / n + 1) * t) (max (m : ℝ) (2 / n + 1) * (n - t)) ≤ 0 := by
        simp only [not_and_or, not_lt] at ht
        rcases ht with h | h
        · exact (min_le_left _ _).trans (mul_nonpos_of_nonneg_of_nonpos hkp h)
        · exact (min_le_right _ _).trans (mul_nonpos_of_nonneg_of_nonpos hkp (by linarith))
      exact (max_eq_left ((min_le_right _ _).trans hle0)).symm
  have hΦ_tend : ∀ x : ℝ, Tendsto (fun m => Φ m x) atTop (nhds (max 0 (min n x))) := by
    intro x
    have heq_t : max 0 (min n x) = ∫ t in (0 : ℝ)..x, (if 0 < t ∧ t < n then (1 : ℝ) else 0) := by
      rcases le_total x 0 with hx0 | hx0
      · rw [min_eq_right (hx0.trans hnpos.le), max_eq_left hx0, intervalIntegral.integral_of_ge hx0]
        have : ∀ t ∈ Ioc x 0, (if 0 < t ∧ t < n then (1 : ℝ) else 0) = 0 := fun t ht => ite_eq_right fun h => by linarith [ht.2, h.1]
        rw [setIntegral_congr_fun measurableSet_Ioc this, integral_zero, neg_zero]
      · rw [max_eq_right (le_min hnpos.le hx0), intervalIntegral.integral_of_le hx0]
        have heq_ind : Set.EqOn (fun t : ℝ => if 0 < t ∧ t < n then (1 : ℝ) else 0)
            ((Ioo 0 n).indicator fun _ => (1 : ℝ)) (Ioc 0 x) := fun t _ => by
          simp only [Set.indicator, mem_Ioo]
        rw [setIntegral_congr_fun measurableSet_Ioc heq_ind, setIntegral_indicator measurableSet_Ioo]
        have hae_set : (Ioc 0 x ∩ Ioo 0 n : Set ℝ) =ᵐ[volume] Ioo 0 (min n x) := by
          have hsub1 : Ioo 0 (min n x) ⊆ Ioc 0 x ∩ Ioo 0 n := fun t ht =>
            ⟨⟨ht.1, ht.2.le.trans (min_le_right _ _)⟩, ⟨ht.1, lt_of_lt_of_le ht.2 (min_le_left _ _)⟩⟩
          have hsub2 : (Ioc 0 x ∩ Ioo 0 n) \ Ioo 0 (min n x) ⊆ {x} := fun t ⟨⟨ht1, ht2⟩, hnot⟩ => by
            simp only [mem_Ioo, not_and, not_lt] at hnot
            have : min n x ≤ t := hnot ht1.1
            rcases le_total n x with hnx | hnx
            · rw [min_eq_left hnx] at this; linarith [ht2.2]
            · rw [min_eq_right hnx] at this; exact le_antisymm ht1.2 this
          have hdiff0 : volume ((Ioc 0 x ∩ Ioo 0 n) \ Ioo 0 (min n x)) = 0 :=
            measure_mono_null hsub2 Real.volume_singleton
          exact ae_eq_set.mpr ⟨hdiff0, measure_mono_null (sdiff_eq_empty.mpr hsub1 ▸ subset_rfl) measure_empty⟩
        rw [setIntegral_congr_set hae_set]
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (le_min hnpos.le hx0)]
    rw [heq_t]
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun m => (hφ_cont m).aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun t _ => by rw [Real.norm_of_nonneg (hφ_bd m t).1]; exact (hφ_bd m t).2)
      intervalIntegrable_const
      (ae_of_all _ fun t _ => hφ_tend t)
  have hRHS_tend : Tendsto (fun m => ∫ s in r₀..r, deriv (Φ m) (prim r₀ u s) * u s) atTop
      (nhds (prim r₀ u' r)) := by
    have hsub : IntegrableOn u (Ioc r₀ r) := hu1.mono_set (Ioc_subset_Ioc_right hr.2)
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun s => |u s|)
      (Eventually.of_forall fun m => by
        rw [show deriv (Φ m) = φ m from funext fun x => (hΦ_deriv m x).deriv, uIoc_of_le hr.1]
        exact (((hφ_cont m).continuousOn.comp (hac.mono (Icc_subset_Icc_right hr.2)) (fun _ _ => mem_univ _)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc |>.mul hsub.aestronglyMeasurable)
      (Eventually.of_forall fun m => ae_of_all _ fun s _ => by
        rw [show deriv (Φ m) = φ m from funext fun x => (hΦ_deriv m x).deriv, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (hφ_bd m _).1]
        exact mul_le_of_le_one_left (abs_nonneg _) (hφ_bd m _).2)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr hsub.norm)
      (ae_of_all _ fun s _ => by
        have := (hφ_tend (prim r₀ u s)).mul_const (u s)
        have hd_eq : (fun m => deriv (Φ m) (prim r₀ u s) * u s) = fun m => φ m (prim r₀ u s) * u s :=
          funext fun m => by rw [(hΦ_deriv m _).deriv]
        rw [hd_eq]
        refine this.congr' (Eventually.of_forall fun _ => rfl) |>.trans_eq ?_
        dsimp only [u']; split_ifs <;> simp)
  have hchain : ∀ m, Φ m (prim r₀ u r) - Φ m 0 = ∫ s in r₀..r, deriv (Φ m) (prim r₀ u s) * u s := fun m =>
    chain_rule_prim h01.le hu1 (hΦ_cd m)
      ⟨1, zero_le_one, fun x => by
        rw [(hΦ_deriv m x).deriv, abs_of_nonneg (hφ_bd m x).1]; exact (hφ_bd m x).2⟩ r hr
  have hΦ0 : ∀ m, Φ m 0 = 0 := fun m => by simp [Φ]
  exact tendsto_nhds_unique (hRHS_tend.congr fun m => by rw [← hchain m, hΦ0 m, sub_zero]) (hΦ_tend (prim r₀ u r))


private lemma relDens_integrableOn {ell n r₀ r₁ : ℝ} (hell : 0 < ell) (hr₀ : 0 < r₀) (h01 : r₀ < r₁)
    {v w : ℝ → ℝ} (hv : MemLp v 2 (volume.restrict (Ioc r₀ r₁))) (hw : MemLp w 2 (volume.restrict (Ioc r₀ r₁)))
    (hv0 : ∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 ≤ v r)
    (hf_bd : ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ v r ∧ prim r₀ v r ≤ 1) :
    IntegrableOn (fun r => relDens ell n r (prim r₀ v r) (v r) (prim r₀ w r) (w r)) (Ioc r₀ r₁) := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  have hfc := prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two hv)
  have hwc := prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two hw)
  obtain ⟨Bw, hBw⟩ := isCompact_Icc.exists_bound_of_continuousOn hwc
  have hfv := integrableOn_Ioc_of_memLp_two hv
  have hsq_v := hv.integrable_sq
  have hsq_w := hw.integrable_sq
  let Cq : ℝ := (|n| + max Bw 0) / r₀
  let dom : ℝ → ℝ := fun r => r₁ * (2 * v r ^ 2 + 2 * Cq ^ 2) + 2 * (|n| + max Bw 0) * |v r| + w r ^ 2 / r₀ + ell * r₁
  have hdom : IntegrableOn dom (Ioc r₀ r₁) :=
    ((((hsq_v.const_mul 2).add (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))).const_mul r₁).add
      (hfv.norm.const_mul (2 * (|n| + max Bw 0)))).add (hsq_w.div_const r₀) |>.add
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hmeas : AEStronglyMeasurable (fun r => relDens ell n r (prim r₀ v r) (v r) (prim r₀ w r) (w r)) μI := by
    have hfm : AEStronglyMeasurable (prim r₀ v) μI := (hfc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hwm : AEStronglyMeasurable (prim r₀ w) μI := (hwc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    have hqm : AEStronglyMeasurable (fun r => (n - prim r₀ w r) * prim r₀ v r / r) μI :=
      (((aestronglyMeasurable_const.sub hwm).mul hfm).mul measurable_id.inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)
    have hwp : AEStronglyMeasurable (fun r => wPot (prim r₀ v r)) μI :=
      ((aestronglyMeasurable_const (b := (1 : ℝ)) |>.sub (hfm.pow 2)).mul (aestronglyMeasurable_const (b := (2 : ℝ)⁻¹))).congr
        (Eventually.of_forall fun r => by unfold wPot; simp [div_eq_mul_inv])
    unfold relDens
    exact (((continuous_id.aestronglyMeasurable.mul ((aestronglyMeasurable_const.sup (hv.aestronglyMeasurable.sub hqm)).pow 2)).add
      (((aestronglyMeasurable_const.mul (aestronglyMeasurable_const.sub hwm)).mul hfm).mul hv.aestronglyMeasurable)).add
      (((hw.aestronglyMeasurable.pow 2).mul measurable_id.inv.aestronglyMeasurable).congr (Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm))).add
      ((aestronglyMeasurable_const.mul continuous_id.aestronglyMeasurable).mul (hwp.pow 2))
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, hv0] with r hr hvr
  have hrp : 0 < r := lt_trans hr₀ hr.1
  have hfr := hf_bd r (Ioc_subset_Icc_self hr)
  have hwr : |prim r₀ w r| ≤ max Bw 0 := by
    have := (hBw r (Ioc_subset_Icc_self hr)).trans (le_max_left Bw 0); rwa [Real.norm_eq_abs] at this
  have hnn := le_trans (by positivity) (relDens_ge_sq ell n r (prim r₀ v r) (v r) (prim r₀ w r) (w r) hell.le hrp hfr.1 hvr)
  rw [Real.norm_of_nonneg hnn]
  unfold relDens
  have hqbd : |n - prim r₀ w r| ≤ |n| + max Bw 0 := (abs_sub _ _).trans (by linarith)
  have hqfr : |(n - prim r₀ w r) * prim r₀ v r / r| ≤ Cq := by
    rw [abs_div, abs_mul, abs_of_pos hrp, abs_of_nonneg hfr.1]
    calc |n - prim r₀ w r| * prim r₀ v r / r
        ≤ (|n| + max Bw 0) / r := div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hfr.2 |> fun h => h.trans hqbd) hrp.le
      _ ≤ (|n| + max Bw 0) / r₀ := div_le_div_of_nonneg_left (by positivity) hr₀ hr.1.le
  have hP_bd : (max 0 (v r - (n - prim r₀ w r) * prim r₀ v r / r)) ^ 2 ≤ 2 * v r ^ 2 + 2 * Cq ^ 2 := by
    have hm : (max 0 (v r - (n - prim r₀ w r) * prim r₀ v r / r)) ^ 2 ≤ (v r - (n - prim r₀ w r) * prim r₀ v r / r) ^ 2 := by
      by_cases h : 0 ≤ v r - (n - prim r₀ w r) * prim r₀ v r / r
      · rw [max_eq_right h]
      · rw [max_eq_left (le_of_not_ge h), zero_pow (by decide)]; exact sq_nonneg _
    have habs := abs_le.mp hqfr
    nlinarith [sq_nonneg (v r + (n - prim r₀ w r) * prim r₀ v r / r),
      sq_nonneg (Cq - |(n - prim r₀ w r) * prim r₀ v r / r|), sq_abs ((n - prim r₀ w r) * prim r₀ v r / r)]
  have hcr_bd : 2 * (n - prim r₀ w r) * prim r₀ v r * v r ≤ 2 * (|n| + max Bw 0) * |v r| := by
    have := le_abs_self (2 * (n - prim r₀ w r) * prim r₀ v r * v r)
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_nonneg hfr.1] at this
    calc 2 * (n - prim r₀ w r) * prim r₀ v r * v r
        ≤ 2 * |n - prim r₀ w r| * prim r₀ v r * |v r| := this
      _ ≤ 2 * (|n| + max Bw 0) * |v r| := by
          have h1 : |n - prim r₀ w r| * prim r₀ v r ≤ |n| + max Bw 0 := (mul_le_of_le_one_right (abs_nonneg _) hfr.2).trans hqbd
          have h2 : 0 ≤ 2 * |v r| := by positivity
          nlinarith
  have hu2_bd : w r ^ 2 / r ≤ w r ^ 2 / r₀ := div_le_div_of_nonneg_left (sq_nonneg _) hr₀ hr.1.le
  have hw_bd : wPot (prim r₀ v r) ^ 2 ≤ 1 := by
    unfold wPot; have h01f : 0 ≤ 1 - prim r₀ v r ^ 2 ∧ 1 - prim r₀ v r ^ 2 ≤ 1 := ⟨by nlinarith [hfr.1, hfr.2], by nlinarith [hfr.1]⟩
    nlinarith
  have ht1 : r * (max 0 (v r - (n - prim r₀ w r) * prim r₀ v r / r)) ^ 2 ≤ r₁ * (2 * v r ^ 2 + 2 * Cq ^ 2) :=
    mul_le_mul hr.2 hP_bd (sq_nonneg _) (by linarith)
  have ht4 : ell * r * wPot (prim r₀ v r) ^ 2 ≤ ell * r₁ := by
    have hr1_nn : 0 ≤ r₁ := by linarith [hr₀, hr.1, hr.2]
    calc ell * r * wPot (prim r₀ v r) ^ 2 ≤ ell * r₁ * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr.2 hell.le) hw_bd (sq_nonneg _) (mul_nonneg hell.le hr1_nn)
      _ = ell * r₁ := mul_one _
  dsimp only [dom]; linarith

private lemma wPot_prim_aesm {r₀ r₁ : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc r₀ r₁)) :
    AEStronglyMeasurable (fun r => wPot (f r)) (volume.restrict (Ioc r₀ r₁)) := by
  have hc : ContinuousOn (fun r => wPot (f r)) (Icc r₀ r₁) := by
    unfold wPot; exact (continuousOn_const.sub (hf.pow 2)).div_const 2
  exact (hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc

private lemma hquot_prim_aesm {r₀ r₁ n : ℝ} {f a : ℝ → ℝ}
    (hf : ContinuousOn f (Icc r₀ r₁)) (ha : ContinuousOn a (Icc r₀ r₁)) :
    AEStronglyMeasurable (fun r => (n - a r) * f r / r) (volume.restrict (Ioc r₀ r₁)) := by
  have h1 : AEStronglyMeasurable (fun r => (n - a r) * f r) (volume.restrict (Ioc r₀ r₁)) :=
    (((continuousOn_const.sub ha).mul hf).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  exact (h1.mul measurable_id.inv.aestronglyMeasurable).congr
    (Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)

private lemma wPot_sq_le_one {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ wPot x ∧ wPot x ≤ 1 / 2 ∧ wPot x ^ 2 ≤ 1 := by
  unfold wPot
  have hx0 : 0 ≤ 1 - x ^ 2 := by nlinarith
  have hx1 : 1 - x ^ 2 ≤ 1 := by nlinarith
  exact ⟨by linarith, by linarith, by nlinarith⟩

private lemma posPart_sq_int_of_memLp {r₀ r₁ n : ℝ} (hr₀ : 0 < r₀) (hn : 0 < n)
    {v f a : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioc r₀ r₁)))
    (hf : ContinuousOn f (Icc r₀ r₁)) (ha : ContinuousOn a (Icc r₀ r₁))
    (hfb : ∀ r ∈ Icc r₀ r₁, 0 ≤ f r ∧ f r ≤ 1)
    (hab : ∀ r ∈ Icc r₀ r₁, 0 ≤ a r ∧ a r ≤ n) :
    Integrable (fun r => r * (max 0 (v r - (n - a r) * f r / r)) ^ 2) (volume.restrict (Ioc r₀ r₁)) := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  let Cq : ℝ := n / r₀
  have hhm := hquot_prim_aesm (n := n) hf ha
  have hPm : AEStronglyMeasurable (fun r => max 0 (v r - (n - a r) * f r / r)) μI :=
    (continuous_const.max continuous_id).comp_aestronglyMeasurable (hv.aestronglyMeasurable.sub hhm)
  refine (((hv.integrable_sq.const_mul 2).add
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (C := 2 * Cq ^ 2))).const_mul r₁).mono'
    (continuous_id.aestronglyMeasurable.mul (hPm.pow 2)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  have hrp : 0 < r := lt_trans hr₀ hr.1
  have hfr := hfb r (Ioc_subset_Icc_self hr)
  have har := hab r (Ioc_subset_Icc_self hr)
  have hq0 : 0 ≤ (n - a r) * f r / r := div_nonneg (mul_nonneg (by linarith) hfr.1) hrp.le
  have hq1 : (n - a r) * f r / r ≤ Cq := by
    rw [show Cq = n * 1 / r₀ by ring]
    exact div_le_div₀ (by positivity) (mul_le_mul (by linarith) hfr.2 hfr.1 hn.le) hr₀ hr.1.le
  rw [Real.norm_of_nonneg (mul_nonneg hrp.le (sq_nonneg _))]
  have hm : (max 0 (v r - (n - a r) * f r / r)) ^ 2 ≤ (v r - (n - a r) * f r / r) ^ 2 := by
    by_cases h : 0 ≤ v r - (n - a r) * f r / r
    · rw [max_eq_right h]
    · rw [max_eq_left (le_of_not_ge h), zero_pow (by decide)]; exact sq_nonneg _
  dsimp only [Pi.add_apply]
  have hsq : max 0 (v r - (n - a r) * f r / r) ^ 2 ≤ 2 * v r ^ 2 + 2 * Cq ^ 2 := by
    have hq_sq : ((n - a r) * f r / r) ^ 2 ≤ Cq ^ 2 := by nlinarith
    have hdiff : (v r - (n - a r) * f r / r) ^ 2 ≤ 2 * v r ^ 2 + 2 * ((n - a r) * f r / r) ^ 2 := by
      nlinarith [sq_nonneg (v r + (n - a r) * f r / r)]
    linarith
  exact (mul_le_mul_of_nonneg_left hsq hrp.le).trans (mul_le_mul_of_nonneg_right hr.2 (by positivity))

private lemma relEnergy_lsc_step {ell n r₀ r₁ : ℝ} (hn : 0 < n) (hr₀ : 0 < r₀) (h01 : r₀ < r₁)
    {vStar uStar : ℝ → ℝ} {vk uk : ℕ → ℝ → ℝ}
    (hv_lp : MemLp vStar 2 (volume.restrict (Ioc r₀ r₁)))
    (hu_lp : MemLp uStar 2 (volume.restrict (Ioc r₀ r₁)))
    (hvk_lp : ∀ k, MemLp (vk k) 2 (volume.restrict (Ioc r₀ r₁)))
    (huk_lp : ∀ k, MemLp (uk k) 2 (volume.restrict (Ioc r₀ r₁)))
    (hv_int_tend : ∀ (y : ℝ → ℝ), MemLp y 2 (volume.restrict (Ioc r₀ r₁)) →
      Tendsto (fun k => ∫ r, vk k r * y r ∂(volume.restrict (Ioc r₀ r₁))) atTop
        (nhds (∫ r, vStar r * y r ∂(volume.restrict (Ioc r₀ r₁)))))
    (hu_int_tend : ∀ (y : ℝ → ℝ), MemLp y 2 (volume.restrict (Ioc r₀ r₁)) →
      Tendsto (fun k => ∫ r, uk k r * y r ∂(volume.restrict (Ioc r₀ r₁))) atTop
        (nhds (∫ r, uStar r * y r ∂(volume.restrict (Ioc r₀ r₁)))))
    (hprim_v_tend : ∀ r ∈ Icc r₀ r₁, Tendsto (fun k => prim r₀ (vk k) r) atTop (nhds (prim r₀ vStar r)))
    (hprim_u_tend : ∀ r ∈ Icc r₀ r₁, Tendsto (fun k => prim r₀ (uk k) r) atTop (nhds (prim r₀ uStar r)))
    (hf_bd_star : ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ vStar r ∧ prim r₀ vStar r ≤ 1)
    (ha_bd_star : ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ uStar r ∧ prim r₀ uStar r ≤ n)
    (hf_bd_k : ∀ k, ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ (vk k) r ∧ prim r₀ (vk k) r ≤ 1)
    (ha_bd_k : ∀ k, ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ (uk k) r ∧ prim r₀ (uk k) r ≤ n)
    (hf1_star : prim r₀ vStar r₁ = 1) (ha1_star : prim r₀ uStar r₁ = n)
    (hf1_k : ∀ k, prim r₀ (vk k) r₁ = 1) (ha1_k : ∀ k, prim r₀ (uk k) r₁ = n)
    {I : ℝ} (hen : ∀ k, relEnergy ell n r₀ r₁ (vk k) (uk k) ≤ I + 1 / ((k : ℝ) + 1))
    (hconv_I : Tendsto (fun k : ℕ => I + 1 / ((k : ℝ) + 1)) atTop (nhds I)) :
    relEnergy ell n r₀ r₁ vStar uStar ≤ I := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hE_star := ibp_rel_eq (ell := ell) hr₀ h01 hv_lp hu_lp hf1_star ha1_star
  have hE_k : ∀ k, relEnergy ell n r₀ r₁ (vk k) (uk k) =
      n + ∫ r in r₀..r₁, r * ((max 0 (vk k r - (n - prim r₀ (uk k) r) * prim r₀ (vk k) r / r)) ^ 2 +
        (uk k r / r - wPot (prim r₀ (vk k) r)) ^ 2 - (1 - ell) * wPot (prim r₀ (vk k) r) ^ 2) :=
    fun k => ibp_rel_eq hr₀ h01 (hvk_lp k) (huk_lp k) (hf1_k k) (ha1_k k)
  let hStar : ℝ → ℝ := fun r => (n - prim r₀ uStar r) * prim r₀ vStar r / r
  let hk : ℕ → ℝ → ℝ := fun k r => (n - prim r₀ (uk k) r) * prim r₀ (vk k) r / r
  let PStar : ℝ → ℝ := fun r => max 0 (vStar r - hStar r)
  let MStar : ℝ → ℝ := fun r => uStar r / r - wPot (prim r₀ vStar r)
  have hfc_s := prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two hv_lp)
  have hac_s := prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two hu_lp)
  have hfk_c : ∀ k, ContinuousOn (prim r₀ (vk k)) (Icc r₀ r₁) := fun k =>
    prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two (hvk_lp k))
  have hak_c : ∀ k, ContinuousOn (prim r₀ (uk k)) (Icc r₀ r₁) := fun k =>
    prim_continuousOn h01.le (integrableOn_Ioc_of_memLp_two (huk_lp k))
  have hPm_s : AEStronglyMeasurable PStar μI :=
    (continuous_const.max continuous_id).comp_aestronglyMeasurable
      (hv_lp.aestronglyMeasurable.sub (hquot_prim_aesm (n := n) hfc_s hac_s))
  have hPStar_lp : MemLp (fun r => r * PStar r) 2 μI := by
    refine ((hv_lp.norm.const_mul r₁).add (memLp_const (r₁ * (n / r₀)))).mono'
      (continuous_id.aestronglyMeasurable.mul hPm_s) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have hfr := hf_bd_star r (Ioc_subset_Icc_self hr)
    have har := ha_bd_star r (Ioc_subset_Icc_self hr)
    have hh0 : 0 ≤ hStar r := div_nonneg (mul_nonneg (by linarith) hfr.1) hrp.le
    rw [Real.norm_of_nonneg (mul_nonneg hrp.le (le_max_left _ _))]
    have hP_le : PStar r ≤ |vStar r| + n / r₀ := max_le (by positivity)
      (by linarith [le_abs_self (vStar r), show 0 ≤ n / r₀ by positivity])
    calc r * PStar r ≤ r₁ * (|vStar r| + n / r₀) := mul_le_mul hr.2 hP_le (le_max_left _ _) (by linarith)
      _ = r₁ * ‖vStar r‖ + r₁ * (n / r₀) := by rw [Real.norm_eq_abs]; ring
  have hMStar_lp : MemLp MStar 2 μI := by
    have h1 : MemLp (fun r => uStar r / r) 2 μI := (hu_lp.norm.const_mul r₀⁻¹).mono'
      ((hu_lp.aestronglyMeasurable.mul measurable_id.inv.aestronglyMeasurable).congr
        (Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_trans hr₀ hr.1), Real.norm_eq_abs, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left (abs_nonneg _) hr₀ hr.1.le)
    have h2 : MemLp (fun r => wPot (prim r₀ vStar r)) 2 μI := (memLp_const (1 : ℝ)).mono'
      (wPot_prim_aesm hfc_s)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hw := wPot_sq_le_one (hf_bd_star r (Ioc_subset_Icc_self hr)).1 (hf_bd_star r (Ioc_subset_Icc_self hr)).2
          rw [Real.norm_of_nonneg hw.1]; linarith [hw.2.1])
    exact h1.sub h2
  have hi0P : Integrable (fun r => r * PStar r ^ 2) μI :=
    (hPStar_lp.integrable_sq.div_const r₀).mono'
      (continuous_id.aestronglyMeasurable.mul (hPm_s.pow 2))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrp : 0 < r := lt_trans hr₀ hr.1
          rw [Real.norm_of_nonneg (mul_nonneg hrp.le (sq_nonneg _)),
            show (r * PStar r) ^ 2 / r₀ = r * PStar r ^ 2 * (r / r₀) by ring]
          exact le_mul_of_one_le_right (mul_nonneg hrp.le (sq_nonneg _)) ((one_le_div hr₀).mpr hr.1.le))
  have hi0M : Integrable (fun r => r * MStar r ^ 2) μI :=
    (hMStar_lp.integrable_sq.const_mul r₁).mono'
      (continuous_id.aestronglyMeasurable.mul (hMStar_lp.aestronglyMeasurable.pow 2))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (mul_nonneg (lt_trans hr₀ hr.1).le (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_right hr.2 (sq_nonneg _))
  have hi3P : ∀ k, Integrable (fun r => 2 * (r * PStar r) * (hStar r - hk k r)) μI := fun k => by
    refine (((integrableOn_Ioc_of_memLp_two hPStar_lp).norm.const_mul 2).mul_const (2 * n / r₀)).mono'
      ((aestronglyMeasurable_const.mul hPStar_lp.aestronglyMeasurable).mul
        ((hquot_prim_aesm (n := n) hfc_s hac_s).sub (hquot_prim_aesm (n := n) (hfk_c k) (hak_c k)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have hfr := hf_bd_star r (Ioc_subset_Icc_self hr); have har := ha_bd_star r (Ioc_subset_Icc_self hr)
    have hfk' := hf_bd_k k r (Ioc_subset_Icc_self hr); have hak' := ha_bd_k k r (Ioc_subset_Icc_self hr)
    have hh1 : 0 ≤ hStar r ∧ hStar r ≤ n / r₀ := ⟨div_nonneg (mul_nonneg (by linarith) hfr.1) hrp.le,
      by rw [← mul_one n]; exact div_le_div₀ (by positivity) (mul_le_mul (by linarith) hfr.2 hfr.1 hn.le) hr₀ hr.1.le⟩
    have hh2 : 0 ≤ hk k r ∧ hk k r ≤ n / r₀ := ⟨div_nonneg (mul_nonneg (by linarith) hfk'.1) hrp.le,
      by rw [← mul_one n]; exact div_le_div₀ (by positivity) (mul_le_mul (by linarith) hfk'.2 hfk'.1 hn.le) hr₀ hr.1.le⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
    have hd : |hStar r - hk k r| ≤ 2 * n / r₀ := abs_le.mpr
      ⟨by linarith [show n / r₀ ≤ 2 * n / r₀ by gcongr; linarith],
       by linarith [show n / r₀ ≤ 2 * n / r₀ by gcongr; linarith]⟩
    exact mul_le_mul_of_nonneg_left hd (mul_nonneg two_pos.le (abs_nonneg _))
  have hi3M : ∀ k, Integrable (fun r => 2 * r * MStar r * (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))) μI := fun k => by
    refine ((integrableOn_Ioc_of_memLp_two hMStar_lp).norm.const_mul (2 * r₁)).mono'
      (((aestronglyMeasurable_const.mul continuous_id.aestronglyMeasurable).mul hMStar_lp.aestronglyMeasurable).mul
        ((wPot_prim_aesm hfc_s).sub (wPot_prim_aesm (hfk_c k)))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have hw1 := wPot_sq_le_one (hf_bd_star r (Ioc_subset_Icc_self hr)).1 (hf_bd_star r (Ioc_subset_Icc_self hr)).2
    have hw2 := wPot_sq_le_one (hf_bd_k k r (Ioc_subset_Icc_self hr)).1 (hf_bd_k k r (Ioc_subset_Icc_self hr)).2
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hrp, Real.norm_eq_abs]
    have hd : |wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)| ≤ 1 := abs_le.mpr ⟨by linarith [hw1.1, hw2.2.1], by linarith [hw1.2.1, hw2.1]⟩
    have hc : 0 ≤ 2 * r * |MStar r| := mul_nonneg (mul_nonneg two_pos.le hrp.le) (abs_nonneg _)
    calc 2 * r * |MStar r| * |wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)|
        ≤ 2 * r * |MStar r| * 1 := mul_le_mul_of_nonneg_left hd hc
      _ = 2 * r * |MStar r| := mul_one _
      _ ≤ 2 * r₁ * |MStar r| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 two_pos.le) (abs_nonneg _)
  let low_k : ℕ → ℝ := fun k =>
    (∫ r, r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r))) ∂μI) +
    (∫ r, r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)))) ∂μI) -
    (1 - ell) * ∫ r, r * wPot (prim r₀ (vk k) r) ^ 2 ∂μI
  have hterm1 : Tendsto (fun k => ∫ r, r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r))) ∂μI)
      atTop (nhds (∫ r, r * PStar r ^ 2 ∂μI)) := by
    have hwa := hv_int_tend (fun r => 2 * (r * PStar r)) (hPStar_lp.const_mul 2)
    have hws : Tendsto (fun k => ∫ r, 2 * (r * PStar r) * (hStar r - hk k r) ∂μI) atTop (nhds 0) := by
      rw [← integral_zero ℝ ℝ (μ := μI)]
      refine tendsto_integral_of_dominated_convergence (fun r => 2 * |r * PStar r| * (2 * n / r₀))
        (fun k => (hi3P k).aestronglyMeasurable)
        (((integrableOn_Ioc_of_memLp_two hPStar_lp).norm.const_mul 2).mul_const (2 * n / r₀))
        (fun k => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrp : 0 < r := lt_trans hr₀ hr.1
          have hfr := hf_bd_star r (Ioc_subset_Icc_self hr); have har := ha_bd_star r (Ioc_subset_Icc_self hr)
          have hfk' := hf_bd_k k r (Ioc_subset_Icc_self hr); have hak' := ha_bd_k k r (Ioc_subset_Icc_self hr)
          have hh1 : 0 ≤ hStar r ∧ hStar r ≤ n / r₀ := ⟨div_nonneg (mul_nonneg (by linarith) hfr.1) hrp.le,
            by rw [← mul_one n]; exact div_le_div₀ (by positivity) (mul_le_mul (by linarith) hfr.2 hfr.1 hn.le) hr₀ hr.1.le⟩
          have hh2 : 0 ≤ hk k r ∧ hk k r ≤ n / r₀ := ⟨div_nonneg (mul_nonneg (by linarith) hfk'.1) hrp.le,
            by rw [← mul_one n]; exact div_le_div₀ (by positivity) (mul_le_mul (by linarith) hfk'.2 hfk'.1 hn.le) hr₀ hr.1.le⟩
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [show n / r₀ ≤ 2 * n / r₀ by gcongr; linarith], by linarith [show n / r₀ ≤ 2 * n / r₀ by gcongr; linarith]⟩) (mul_nonneg two_pos.le (abs_nonneg _)))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have ht := (((tendsto_const_nhds (x := n)).sub (hprim_u_tend r (Ioc_subset_Icc_self hr))).mul
            (hprim_v_tend r (Ioc_subset_Icc_self hr))).div_const r
          simpa [hStar, hk] using (tendsto_const_nhds (x := 2 * (r * PStar r))).mul ((tendsto_const_nhds (x := hStar r)).sub ht))
    have htot := (tendsto_const_nhds (x := ∫ r, r * PStar r ^ 2 ∂μI)).add
      ((hwa.sub_const (∫ r, vStar r * (2 * (r * PStar r)) ∂μI)).add hws)
    have hlim_val : (∫ r, r * PStar r ^ 2 ∂μI) + ((∫ r, vStar r * (2 * (r * PStar r)) ∂μI) - (∫ r, vStar r * (2 * (r * PStar r)) ∂μI) + 0) =
        ∫ r, r * PStar r ^ 2 ∂μI := by ring
    rw [hlim_val] at htot
    refine htot.congr fun k => ?_
    have hi1 : Integrable (fun r => vk k r * (2 * (r * PStar r))) μI := (hvk_lp k).integrable_mul (hPStar_lp.const_mul 2)
    have hi2 : Integrable (fun r => vStar r * (2 * (r * PStar r))) μI := hv_lp.integrable_mul (hPStar_lp.const_mul 2)
    have h_s1 : (∫ r, vk k r * (2 * (r * PStar r)) ∂μI) - (∫ r, vStar r * (2 * (r * PStar r)) ∂μI) =
        ∫ r, (vk k r * (2 * (r * PStar r)) - vStar r * (2 * (r * PStar r))) ∂μI := (integral_sub hi1 hi2).symm
    have h_s2 : (∫ r, (vk k r * (2 * (r * PStar r)) - vStar r * (2 * (r * PStar r))) ∂μI) +
        (∫ r, 2 * (r * PStar r) * (hStar r - hk k r) ∂μI) =
        ∫ r, ((vk k r * (2 * (r * PStar r)) - vStar r * (2 * (r * PStar r))) + 2 * (r * PStar r) * (hStar r - hk k r)) ∂μI :=
      (integral_add (hi1.sub hi2) (hi3P k)).symm
    have h_s3 : (∫ r, r * PStar r ^ 2 ∂μI) +
        (∫ r, ((vk k r * (2 * (r * PStar r)) - vStar r * (2 * (r * PStar r))) + 2 * (r * PStar r) * (hStar r - hk k r)) ∂μI) =
        ∫ r, (r * PStar r ^ 2 + ((vk k r * (2 * (r * PStar r)) - vStar r * (2 * (r * PStar r))) + 2 * (r * PStar r) * (hStar r - hk k r))) ∂μI :=
      (integral_add hi0P ((hi1.sub hi2).add (hi3P k))).symm
    rw [h_s1, h_s2, h_s3]
    exact integral_congr_ae (Eventually.of_forall fun r => by ring)
  have hterm2 : Tendsto (fun k => ∫ r, r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)))) ∂μI)
      atTop (nhds (∫ r, r * MStar r ^ 2 ∂μI)) := by
    have hwa := hu_int_tend (fun r => 2 * MStar r) (hMStar_lp.const_mul 2)
    have hws : Tendsto (fun k => ∫ r, 2 * r * MStar r * (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)) ∂μI) atTop (nhds 0) := by
      rw [← integral_zero ℝ ℝ (μ := μI)]
      refine tendsto_integral_of_dominated_convergence (fun r => 2 * r₁ * |MStar r|)
        (fun k => (hi3M k).aestronglyMeasurable)
        ((integrableOn_Ioc_of_memLp_two hMStar_lp).norm.const_mul (2 * r₁))
        (fun k => by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrp : 0 < r := lt_trans hr₀ hr.1
          have hw1 := wPot_sq_le_one (hf_bd_star r (Ioc_subset_Icc_self hr)).1 (hf_bd_star r (Ioc_subset_Icc_self hr)).2
          have hw2 := wPot_sq_le_one (hf_bd_k k r (Ioc_subset_Icc_self hr)).1 (hf_bd_k k r (Ioc_subset_Icc_self hr)).2
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos hrp]
          have hd : |wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)| ≤ 1 := abs_le.mpr ⟨by linarith [hw1.1, hw2.2.1], by linarith [hw1.2.1, hw2.1]⟩
          have hc : 0 ≤ 2 * r * |MStar r| := mul_nonneg (mul_nonneg two_pos.le hrp.le) (abs_nonneg _)
          calc 2 * r * |MStar r| * |wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)|
              ≤ 2 * r * |MStar r| * 1 := mul_le_mul_of_nonneg_left hd hc
            _ = 2 * r * |MStar r| := mul_one _
            _ ≤ 2 * r₁ * |MStar r| := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr.2 two_pos.le) (abs_nonneg _))
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have ht : Tendsto (fun k => wPot (prim r₀ (vk k) r)) atTop (nhds (wPot (prim r₀ vStar r))) := by
            unfold wPot; exact (tendsto_const_nhds.sub ((hprim_v_tend r (Ioc_subset_Icc_self hr)).pow 2)).div_const 2
          simpa using (tendsto_const_nhds (x := 2 * r * MStar r)).mul ((tendsto_const_nhds (x := wPot (prim r₀ vStar r))).sub ht))
    have htot := (tendsto_const_nhds (x := ∫ r, r * MStar r ^ 2 ∂μI)).add
      ((hwa.sub_const (∫ r, uStar r * (2 * MStar r) ∂μI)).add hws)
    have hlim_val : (∫ r, r * MStar r ^ 2 ∂μI) + ((∫ r, uStar r * (2 * MStar r) ∂μI) - (∫ r, uStar r * (2 * MStar r) ∂μI) + 0) =
        ∫ r, r * MStar r ^ 2 ∂μI := by ring
    rw [hlim_val] at htot
    refine htot.congr fun k => ?_
    have hi1 : Integrable (fun r => uk k r * (2 * MStar r)) μI := (huk_lp k).integrable_mul (hMStar_lp.const_mul 2)
    have hi2 : Integrable (fun r => uStar r * (2 * MStar r)) μI := hu_lp.integrable_mul (hMStar_lp.const_mul 2)
    have h_s1 : (∫ r, uk k r * (2 * MStar r) ∂μI) - (∫ r, uStar r * (2 * MStar r) ∂μI) =
        ∫ r, (uk k r * (2 * MStar r) - uStar r * (2 * MStar r)) ∂μI := (integral_sub hi1 hi2).symm
    have h_s2 : (∫ r, (uk k r * (2 * MStar r) - uStar r * (2 * MStar r)) ∂μI) +
        (∫ r, 2 * r * MStar r * (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)) ∂μI) =
        ∫ r, ((uk k r * (2 * MStar r) - uStar r * (2 * MStar r)) + 2 * r * MStar r * (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))) ∂μI :=
      (integral_add (hi1.sub hi2) (hi3M k)).symm
    have h_s3 : (∫ r, r * MStar r ^ 2 ∂μI) +
        (∫ r, ((uk k r * (2 * MStar r) - uStar r * (2 * MStar r)) + 2 * r * MStar r * (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))) ∂μI) =
        ∫ r, (r * MStar r ^ 2 + ((uk k r * (2 * MStar r) - uStar r * (2 * MStar r)) + 2 * r * MStar r * (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)))) ∂μI :=
      (integral_add hi0M ((hi1.sub hi2).add (hi3M k))).symm
    rw [h_s1, h_s2, h_s3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'; field_simp [hrp]
  have hterm3 : Tendsto (fun k => ∫ r, r * wPot (prim r₀ (vk k) r) ^ 2 ∂μI)
      atTop (nhds (∫ r, r * wPot (prim r₀ vStar r) ^ 2 ∂μI)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => r₁)
      (fun k => continuous_id.aestronglyMeasurable.mul ((wPot_prim_aesm (hfk_c k)).pow 2))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (fun k => by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have hrp : 0 < r := lt_trans hr₀ hr.1
        have hw := wPot_sq_le_one (hf_bd_k k r (Ioc_subset_Icc_self hr)).1 (hf_bd_k k r (Ioc_subset_Icc_self hr)).2
        rw [Real.norm_of_nonneg (mul_nonneg hrp.le (sq_nonneg _))]
        calc r * wPot (prim r₀ (vk k) r) ^ 2 ≤ r * 1 := mul_le_mul_of_nonneg_left hw.2.2 hrp.le
          _ ≤ r₁ := by rw [mul_one]; exact hr.2)
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        unfold wPot; exact tendsto_const_nhds.mul (((tendsto_const_nhds.sub ((hprim_v_tend r (Ioc_subset_Icc_self hr)).pow 2)).div_const 2).pow 2))
  have hlow_tend : Tendsto low_k atTop (nhds (∫ r in r₀..r₁, r * (PStar r ^ 2 + MStar r ^ 2 - (1 - ell) * wPot (prim r₀ vStar r) ^ 2))) := by
    have hcomb := (hterm1.add hterm2).sub (hterm3.const_mul (1 - ell))
    convert hcomb using 1
    rw [intervalIntegral.integral_of_le h01.le]
    have hi3 : Integrable (fun r => r * wPot (prim r₀ vStar r) ^ 2) μI :=
      (continuousOn_id.mul (((continuousOn_const.sub (hfc_s.pow 2)).div_const 2).pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    congr 1
    rw [show (∫ x in Ioc r₀ r₁, x * (PStar x ^ 2 + MStar x ^ 2 - (1 - ell) * wPot (prim r₀ vStar x) ^ 2) ∂volume) =
        ∫ x, x * (PStar x ^ 2 + MStar x ^ 2 - (1 - ell) * wPot (prim r₀ vStar x) ^ 2) ∂μI from rfl]
    have h_a1 : (∫ r, r * PStar r ^ 2 ∂μI) + (∫ r, r * MStar r ^ 2 ∂μI) =
        ∫ r, (r * PStar r ^ 2 + r * MStar r ^ 2) ∂μI := (integral_add hi0P hi0M).symm
    have h_c3 : (1 - ell) * ∫ r, r * wPot (prim r₀ vStar r) ^ 2 ∂μI =
        ∫ r, (1 - ell) * (r * wPot (prim r₀ vStar r) ^ 2) ∂μI := (integral_const_mul _ _).symm
    have h_s : (∫ r, (r * PStar r ^ 2 + r * MStar r ^ 2) ∂μI) -
        (∫ r, (1 - ell) * (r * wPot (prim r₀ vStar r) ^ 2) ∂μI) =
        ∫ r, ((r * PStar r ^ 2 + r * MStar r ^ 2) - (1 - ell) * (r * wPot (prim r₀ vStar r) ^ 2)) ∂μI :=
      (integral_sub (hi0P.add hi0M) (hi3.const_mul (1 - ell))).symm
    rw [h_a1, h_c3, h_s]
    exact integral_congr_ae (Eventually.of_forall fun r => by ring)
  have hlow_le : ∀ k, n + low_k k ≤ relEnergy ell n r₀ r₁ (vk k) (uk k) := by
    intro k; rw [hE_k k]; gcongr
    rw [intervalIntegral.integral_of_le h01.le]
    have hL1 : Integrable (fun r => r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r)))) μI := by
      have hi1 := (hvk_lp k).integrable_mul (hPStar_lp.const_mul 2)
      have hi2 := hv_lp.integrable_mul (hPStar_lp.const_mul 2)
      exact ((hi0P.add (hi1.sub hi2)).add (hi3P k)).congr (Eventually.of_forall fun r => by dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring)
    have hL2 : Integrable (fun r => r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))))) μI := by
      have hi1 := (huk_lp k).integrable_mul (hMStar_lp.const_mul 2)
      have hi2 := hu_lp.integrable_mul (hMStar_lp.const_mul 2)
      refine ((hi0M.add (hi1.sub hi2)).add (hi3M k)).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrp : r ≠ 0 := (lt_trans hr₀ hr.1).ne'; dsimp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; field_simp [hrp]; ring
    have hL3 : Integrable (fun r => r * wPot (prim r₀ (vk k) r) ^ 2) μI :=
      (continuousOn_id.mul (((continuousOn_const.sub ((hfk_c k).pow 2)).div_const 2).pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hP_i := posPart_sq_int_of_memLp hr₀ hn (hvk_lp k) (hfk_c k) (hak_c k) (hf_bd_k k) (ha_bd_k k)
    have hM_i : Integrable (fun r => r * (uk k r / r - wPot (prim r₀ (vk k) r)) ^ 2) μI := by
      have hqm : AEStronglyMeasurable (fun r => uk k r / r) μI :=
        ((huk_lp k).aestronglyMeasurable.mul measurable_id.inv.aestronglyMeasurable).congr
          (Eventually.of_forall fun r => (div_eq_mul_inv _ _).symm)
      refine ((((huk_lp k).integrable_sq.div_const r₀).const_mul 2).add
        (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) (C := 2 * r₁))).mono'
        (continuous_id.aestronglyMeasurable.mul ((hqm.sub (wPot_prim_aesm (hfk_c k))).pow 2)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      have hrp : 0 < r := lt_trans hr₀ hr.1
      have hw := wPot_sq_le_one (hf_bd_k k r (Ioc_subset_Icc_self hr)).1 (hf_bd_k k r (Ioc_subset_Icc_self hr)).2
      rw [Real.norm_of_nonneg (mul_nonneg hrp.le (sq_nonneg _))]
      have h1 : r * (uk k r / r - wPot (prim r₀ (vk k) r)) ^ 2 ≤
          2 * (uk k r ^ 2 / r) + 2 * r * wPot (prim r₀ (vk k) r) ^ 2 := by
        have h := sq_nonneg (uk k r / r + wPot (prim r₀ (vk k) r))
        have h2 : r * (uk k r / r) ^ 2 = uk k r ^ 2 / r := by field_simp [hrp.ne']
        nlinarith
      have hd : uk k r ^ 2 / r ≤ uk k r ^ 2 / r₀ := div_le_div_of_nonneg_left (sq_nonneg _) hr₀ hr.1.le
      dsimp only [Pi.add_apply]; nlinarith [hr.2, hw.2.2]
    have hR_int : Integrable (fun r => r * ((max 0 (vk k r - hk k r)) ^ 2 +
        (uk k r / r - wPot (prim r₀ (vk k) r)) ^ 2 - (1 - ell) * wPot (prim r₀ (vk k) r) ^ 2)) μI :=
      ((hP_i.add hM_i).sub (hL3.const_mul (1 - ell))).congr (Eventually.of_forall fun r => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    dsimp only [low_k]
    have h_l12 : (∫ r, r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r))) ∂μI) +
        (∫ r, r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)))) ∂μI) =
        ∫ r, (r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r))) +
          r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))))) ∂μI :=
      (integral_add hL1 hL2).symm
    have h_l3 : (1 - ell) * ∫ r, r * wPot (prim r₀ (vk k) r) ^ 2 ∂μI =
        ∫ r, (1 - ell) * (r * wPot (prim r₀ (vk k) r) ^ 2) ∂μI := (integral_const_mul _ _).symm
    have h_sub : (∫ r, (r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r))) +
          r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))))) ∂μI) -
        (∫ r, (1 - ell) * (r * wPot (prim r₀ (vk k) r) ^ 2) ∂μI) =
        ∫ r, ((r * (PStar r ^ 2 + 2 * PStar r * (vk k r - vStar r + (hStar r - hk k r))) +
          r * (MStar r ^ 2 + 2 * MStar r * ((uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r))))) -
          (1 - ell) * (r * wPot (prim r₀ (vk k) r) ^ 2)) ∂μI :=
      (integral_sub (hL1.add hL2) (hL3.const_mul (1 - ell))).symm
    rw [h_l12, h_l3, h_sub]
    refine integral_mono_ae ((hL1.add hL2).sub (hL3.const_mul (1 - ell))) hR_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hrp : 0 < r := lt_trans hr₀ hr.1
    have h1 := max_zero_sq_ge_tangent (vk k r - hk k r) (vStar r - hStar r)
    have h2 : MStar r ^ 2 + 2 * MStar r * ((uk k r / r - wPot (prim r₀ (vk k) r)) - MStar r) ≤
        (uk k r / r - wPot (prim r₀ (vk k) r)) ^ 2 := by
      nlinarith [sq_nonneg ((uk k r / r - wPot (prim r₀ (vk k) r)) - MStar r)]
    have he1 : (vk k r - hk k r) - (vStar r - hStar r) = vk k r - vStar r + (hStar r - hk k r) := by ring
    have he2 : (uk k r / r - wPot (prim r₀ (vk k) r)) - MStar r =
        (uk k r - uStar r) / r + (wPot (prim r₀ vStar r) - wPot (prim r₀ (vk k) r)) := by
      dsimp [MStar]; field_simp [hrp.ne']; ring
    rw [he1] at h1; rw [he2] at h2
    nlinarith
  rw [hE_star]
  exact le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := n)).add hlow_tend) hconv_I
    (Eventually.of_forall fun k => (hlow_le k).trans (hen k))

/-! ### Existence of a clamped minimizer of `relEnergy` -/

lemma exists_relaxed_minimizer {ell n r₀ r₁ : ℝ} (hell : 0 < ell) (hn : 0 < n)
    (hr₀ : 0 < r₀) (h01 : r₀ < r₁) :
    ∃ (v u : ℝ → ℝ),
      MemLp v 2 (volume.restrict (Ioc r₀ r₁)) ∧
      MemLp u 2 (volume.restrict (Ioc r₀ r₁)) ∧
      (∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 ≤ v r) ∧
      prim r₀ v r₁ = 1 ∧ prim r₀ u r₁ = n ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ v r ∧ prim r₀ v r ≤ 1) ∧
      (∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ u r ∧ prim r₀ u r ≤ n) ∧
      (∀ (v' u' : ℝ → ℝ),
        MemLp v' 2 (volume.restrict (Ioc r₀ r₁)) →
        MemLp u' 2 (volume.restrict (Ioc r₀ r₁)) →
        (∀ᵐ r ∂(volume.restrict (Ioc r₀ r₁)), 0 ≤ v' r) →
        prim r₀ v' r₁ = 1 → prim r₀ u' r₁ = n →
        relEnergy ell n r₀ r₁ v u ≤ relEnergy ell n r₀ r₁ v' u') := by
  let μI : Measure ℝ := volume.restrict (Ioc r₀ r₁)
  have : IsFiniteMeasure μI :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let Adm : Set ((ℝ → ℝ) × (ℝ → ℝ)) :=
    {p | MemLp p.1 2 μI ∧ MemLp p.2 2 μI ∧ (∀ᵐ r ∂μI, 0 ≤ p.1 r) ∧
      prim r₀ p.1 r₁ = 1 ∧ prim r₀ p.2 r₁ = n}
  have hf_bounds : ∀ {v : ℝ → ℝ}, MemLp v 2 μI → (∀ᵐ r ∂μI, 0 ≤ v r) → prim r₀ v r₁ = 1 →
      ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ v r ∧ prim r₀ v r ≤ 1 := by
    intro v hv hv0 hf1 r hr
    have hv1 := integrableOn_Ioc_of_memLp_two hv
    have hnn : ∀ a b, r₀ ≤ a → a ≤ b → b ≤ r₁ → 0 ≤ ∫ s in a..b, v s := fun a b ha hab hb => by
      rw [intervalIntegral.integral_of_le hab]
      have hsub : ∀ᵐ s ∂(volume.restrict (Ioc a b)), 0 ≤ v s :=
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc ha hb) hv0
      exact integral_nonneg_of_ae hsub
    have hsplit : (∫ s in r₀..r, v s) + (∫ s in r..r₁, v s) = 1 := by
      rw [intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.1).mpr (hv1.mono_set (Ioc_subset_Ioc_right hr.2)))
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr.2).mpr (hv1.mono_set (Ioc_subset_Ioc_left hr.1)))]
      exact hf1
    have h1 := hnn r₀ r le_rfl hr.1 hr.2
    have h2 := hnn r r₁ hr.1 hr.2 le_rfl
    exact ⟨h1, by unfold prim; linarith⟩
  have hlen : 0 < r₁ - r₀ := sub_pos.mpr h01
  have hne : Adm.Nonempty := by
    refine ⟨(fun _ => 1 / (r₁ - r₀), fun _ => n / (r₁ - r₀)),
      memLp_const _, memLp_const _, Eventually.of_forall fun _ => by positivity, ?_, ?_⟩ <;>
    (unfold prim; rw [intervalIntegral.integral_const, smul_eq_mul]; field_simp [hlen.ne'])
  have hrel_nn : ∀ {v u : ℝ → ℝ}, (v, u) ∈ Adm → 0 ≤ relEnergy ell n r₀ r₁ v u := by
    rintro v u ⟨hv, hu, hv0, hf1, _⟩
    unfold relEnergy; rw [intervalIntegral.integral_of_le h01.le]
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hv0] with r hr hvr
    have hfr := (hf_bounds hv hv0 hf1 r (Ioc_subset_Icc_self hr)).1
    exact le_trans (by positivity [lt_trans hr₀ hr.1])
      (relDens_ge_sq ell n r (prim r₀ v r) (v r) (prim r₀ u r) (u r) hell.le (lt_trans hr₀ hr.1) hfr hvr)
  have hbdd : BddBelow ((fun p => relEnergy ell n r₀ r₁ p.1 p.2) '' Adm) :=
    ⟨0, by rintro _ ⟨⟨v, u⟩, hmem, rfl⟩; exact hrel_nn hmem⟩
  let I : ℝ := sInf ((fun p => relEnergy ell n r₀ r₁ p.1 p.2) '' Adm)
  have hseq : ∀ k : ℕ, ∃ p ∈ Adm, (∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ p.2 r ∧ prim r₀ p.2 r ≤ n) ∧
      relEnergy ell n r₀ r₁ p.1 p.2 < I + 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨_, ⟨⟨v, u⟩, hmem, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hne.image _)
      (show I < I + 1 / ((k : ℝ) + 1) by linarith [show 0 < 1 / ((k : ℝ) + 1) by positivity])
    obtain ⟨hv, hu, hv0, hf1, ha1⟩ := hmem
    obtain ⟨u', hu', hu'_bd, ha'_eq⟩ := exists_clamp_pair h01 hn.le hu ha1
    refine ⟨(v, u'), ⟨hv, hu', hv0, hf1, by rw [ha'_eq r₁ ⟨h01.le, le_rfl⟩, ha1, min_self, max_eq_right hn.le]⟩,
      fun r hr => by rw [ha'_eq r hr]; exact ⟨le_max_left _ _, max_le hn.le (min_le_left _ _)⟩, ?_⟩
    have hrel_int : ∀ (w : ℝ → ℝ), MemLp w 2 μI →
        IntegrableOn (fun r => relDens ell n r (prim r₀ v r) (v r) (prim r₀ w r) (w r)) (Ioc r₀ r₁) :=
      fun w hw => relDens_integrableOn hell hr₀ h01 hv hw hv0 (hf_bounds hv hv0 hf1)
    have hle : relEnergy ell n r₀ r₁ v u' ≤ relEnergy ell n r₀ r₁ v u := by
      unfold relEnergy; rw [intervalIntegral.integral_of_le h01.le, intervalIntegral.integral_of_le h01.le]
      refine integral_mono_ae (hrel_int u' hu') (hrel_int u hu) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc, hv0] with r hr hvr
      have hfr := (hf_bounds hv hv0 hf1 r (Ioc_subset_Icc_self hr)).1
      rw [ha'_eq r (Ioc_subset_Icc_self hr)]
      have hc := relDens_clamp_le ell n r (prim r₀ v r) (v r) (prim r₀ u r) (u r) hn.le (lt_trans hr₀ hr.1) hfr hvr
      have hu_sq : u' r ^ 2 ≤ u r ^ 2 := by
        have := hu'_bd r; nlinarith [sq_abs (u' r), sq_abs (u r), abs_nonneg (u' r), abs_nonneg (u r)]
      unfold relDens at hc ⊢
      have hd : u' r ^ 2 / r ≤ u r ^ 2 / r := div_le_div_of_nonneg_right hu_sq (lt_trans hr₀ hr.1).le
      linarith
    linarith
  choose p hp_adm hp_aclamp hp_en using hseq
  -- Uniform `L^2` bound from `relDens_ge_sq`!
  let E0 := max (I + 1) 0
  let M : ℝ := Real.sqrt (max (E0 / r₀) (r₁ * E0))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  let vL : ℕ → Lp ℝ 2 μI := fun k => (hp_adm k).1.toLp (p k).1
  let uL : ℕ → Lp ℝ 2 μI := fun k => (hp_adm k).2.1.toLp (p k).2
  have hv_norm : ∀ k, ‖vL k‖ ≤ M := by
    intro k
    have hsq : ∫ r, (p k).1 r ^ 2 ∂μI ≤ E0 / r₀ := by
      have h1 : r₀ * ∫ r, (p k).1 r ^ 2 ∂μI ≤ relEnergy ell n r₀ r₁ (p k).1 (p k).2 := by
        rw [← integral_const_mul]; unfold relEnergy; rw [intervalIntegral.integral_of_le h01.le]
        have hdom_l : Integrable (fun r => r₀ * (p k).1 r ^ 2) μI := (hp_adm k).1.integrable_sq.const_mul r₀
        have hrel_k : Integrable (fun r => relDens ell n r (prim r₀ (p k).1 r) ((p k).1 r) (prim r₀ (p k).2 r) ((p k).2 r)) μI :=
          relDens_integrableOn hell hr₀ h01 (hp_adm k).1 (hp_adm k).2.1 (hp_adm k).2.2.1 (hf_bounds (hp_adm k).1 (hp_adm k).2.2.1 (hp_adm k).2.2.2.1)
        refine integral_mono_ae hdom_l hrel_k ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, (hp_adm k).2.2.1] with r hr hvr
        have hfr := (hf_bounds (hp_adm k).1 (hp_adm k).2.2.1 (hp_adm k).2.2.2.1 r (Ioc_subset_Icc_self hr)).1
        have hge := relDens_ge_sq ell n r (prim r₀ (p k).1 r) ((p k).1 r) (prim r₀ (p k).2 r) ((p k).2 r) hell.le (lt_trans hr₀ hr.1) hfr hvr
        have hu0 : 0 ≤ (p k).2 r ^ 2 / r := by positivity [lt_trans hr₀ hr.1]
        nlinarith [hr.1]
      have h1k : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg k (α := ℝ)]) (by positivity)
      have hE : relEnergy ell n r₀ r₁ (p k).1 (p k).2 ≤ E0 := (hp_en k).le.trans (by linarith [le_max_left (I + 1) 0])
      rw [le_div_iff₀ hr₀]; linarith
    have hnorm_sq : ‖vL k‖ ^ 2 = ∫ r, (p k).1 r ^ 2 ∂μI := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hp_adm k).1.coeFn_toLp] with r hr
      simp [vL, hr, sq]
    exact Real.le_sqrt_of_sq_le (by rw [hnorm_sq]; exact hsq.trans (le_max_left _ _))
  have hu_norm : ∀ k, ‖uL k‖ ≤ M := by
    intro k
    have hsq : ∫ r, (p k).2 r ^ 2 ∂μI ≤ r₁ * E0 := by
      have h1 : (1 / r₁) * ∫ r, (p k).2 r ^ 2 ∂μI ≤ relEnergy ell n r₀ r₁ (p k).1 (p k).2 := by
        rw [← integral_const_mul]; unfold relEnergy; rw [intervalIntegral.integral_of_le h01.le]
        have hdom_l : Integrable (fun r => (1 / r₁) * (p k).2 r ^ 2) μI := (hp_adm k).2.1.integrable_sq.const_mul (1 / r₁)
        have hrel_k : Integrable (fun r => relDens ell n r (prim r₀ (p k).1 r) ((p k).1 r) (prim r₀ (p k).2 r) ((p k).2 r)) μI :=
          relDens_integrableOn hell hr₀ h01 (hp_adm k).1 (hp_adm k).2.1 (hp_adm k).2.2.1 (hf_bounds (hp_adm k).1 (hp_adm k).2.2.1 (hp_adm k).2.2.2.1)
        refine integral_mono_ae hdom_l hrel_k ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, (hp_adm k).2.2.1] with r hr hvr
        have hfr := (hf_bounds (hp_adm k).1 (hp_adm k).2.2.1 (hp_adm k).2.2.2.1 r (Ioc_subset_Icc_self hr)).1
        have hge := relDens_ge_sq ell n r (prim r₀ (p k).1 r) ((p k).1 r) (prim r₀ (p k).2 r) ((p k).2 r) hell.le (lt_trans hr₀ hr.1) hfr hvr
        have hv0 : 0 ≤ r * (p k).1 r ^ 2 := by positivity [lt_trans hr₀ hr.1]
        have hd : (1 / r₁) * (p k).2 r ^ 2 ≤ (p k).2 r ^ 2 / r := by
          rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (sq_nonneg _) (lt_trans hr₀ hr.1) hr.2
        linarith
      have h1k : 1 / ((k : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg k (α := ℝ)]) (by positivity)
      have hE : relEnergy ell n r₀ r₁ (p k).1 (p k).2 ≤ E0 := (hp_en k).le.trans (by linarith [le_max_left (I + 1) 0])
      have hmul := mul_le_mul_of_nonneg_left (h1.trans hE) (show 0 ≤ r₁ by linarith)
      rwa [← mul_assoc, mul_one_div_cancel (by linarith : r₁ ≠ 0), one_mul] at hmul
    have hnorm_sq : ‖uL k‖ ^ 2 = ∫ r, (p k).2 r ^ 2 ∂μI := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hp_adm k).2.1.coeFn_toLp] with r hr
      simp [uL, hr, sq]
    exact Real.le_sqrt_of_sq_le (by rw [hnorm_sq]; exact hsq.trans (le_max_right _ _))
  -- Extract weakly convergent subsequence in `L^2 × L^2` (two successive calls to `exists_weak_subseq_hilbert`!)
  obtain ⟨σ₁, vStar, hσ₁_mono, _, hv_weak₁⟩ := exists_weak_subseq_hilbert vL hM_nn hv_norm
  obtain ⟨σ₂, uStar, hσ₂_mono, _, hu_weak⟩ := exists_weak_subseq_hilbert (fun k => uL (σ₁ k)) hM_nn (fun k => hu_norm (σ₁ k))
  let σ := σ₁ ∘ σ₂
  have hv_weak : ∀ y : Lp ℝ 2 μI, Tendsto (fun k => ⟪vL (σ k), y⟫_ℝ) atTop (nhds ⟪vStar, y⟫_ℝ) :=
    fun y => (hv_weak₁ y).comp hσ₂_mono.tendsto_atTop
  have hv_lp : MemLp (vStar : ℝ → ℝ) 2 μI := Lp.memLp vStar
  have hu_lp : MemLp (uStar : ℝ → ℝ) 2 μI := Lp.memLp uStar
  -- Weak convergence of integrals against any `L^2` test function
  have hinner_eq : ∀ (x : Lp ℝ 2 μI) (y : ℝ → ℝ) (hy : MemLp y 2 μI),
      ⟪x, hy.toLp y⟫_ℝ = ∫ r, x r * y r ∂μI := fun x y hy => by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [hy.coeFn_toLp] with r hr; simp [hr, mul_comm]
  have hv_int_tend : ∀ (y : ℝ → ℝ) (hy : MemLp y 2 μI),
      Tendsto (fun k => ∫ r, (p (σ k)).1 r * y r ∂μI) atTop (nhds (∫ r, vStar r * y r ∂μI)) := by
    intro y hy
    have h := hv_weak (hy.toLp y)
    rw [hinner_eq vStar y hy] at h
    refine h.congr fun k => ?_
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hp_adm (σ k)).1.coeFn_toLp, hy.coeFn_toLp] with r hr1 hr2
    simp [vL, hr1, hr2, mul_comm]
  have hu_int_tend : ∀ (y : ℝ → ℝ) (hy : MemLp y 2 μI),
      Tendsto (fun k => ∫ r, (p (σ k)).2 r * y r ∂μI) atTop (nhds (∫ r, uStar r * y r ∂μI)) := by
    intro y hy
    have h := hu_weak (hy.toLp y)
    rw [hinner_eq uStar y hy] at h
    refine h.congr fun k => ?_
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [(hp_adm (σ k)).2.1.coeFn_toLp, hy.coeFn_toLp] with r hr1 hr2
    dsimp [uL, σ] at hr1 ⊢; rw [hr1, hr2, RCLike.conj_to_real, mul_comm]
  -- Preserve `vStar ≥ 0` a.e., `prim vStar r₁ = 1`, `prim uStar r₁ = n`, and pointwise convergence of `f_k, a_k`!
  have hv_nn : ∀ᵐ r ∂μI, 0 ≤ vStar r := by
    obtain ⟨g, hg_meas, hvg⟩ := hv_lp.aestronglyMeasurable
    let Sm : Set ℝ := {r | g r < 0}
    have hSm : MeasurableSet Sm := hg_meas.measurable measurableSet_Iio
    let ym : ℝ → ℝ := Sm.indicator fun _ => (1 : ℝ)
    have hym : MemLp ym 2 μI := (memLp_const (1 : ℝ)).indicator hSm.nullMeasurableSet
    have hlim := hv_int_tend ym hym
    have hge0 : 0 ≤ ∫ r, vStar r * ym r ∂μI := ge_of_tendsto hlim (Eventually.of_forall fun k =>
      integral_nonneg_of_ae (by
        filter_upwards [(hp_adm (σ k)).2.2.1] with r hr
        exact mul_nonneg hr (by dsimp [ym, Set.indicator]; split_ifs <;> norm_num)))
    have hneg_eq : ∫ r, vStar r * ym r ∂μI = ∫ r, Sm.indicator g r ∂μI :=
      integral_congr_ae (by filter_upwards [hvg] with r hr; dsimp [ym, Set.indicator]; split_ifs <;> simp [hr])
    rw [hneg_eq] at hge0
    have hle0 : ∫ r, Sm.indicator g r ∂μI ≤ 0 := integral_nonpos fun r => by
      dsimp [Set.indicator]; split_ifs with h; exact (h : g r < 0).le; exact le_rfl
    have hz : ∫ r, (-Sm.indicator g r) ∂μI = 0 := by rw [integral_neg]; linarith
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun r => by
      change 0 ≤ -(Sm.indicator g r)
      by_cases h : r ∈ Sm
      · rw [Set.indicator_of_mem h]; exact neg_nonneg.mpr (show g r < 0 from h).le
      · rw [Set.indicator_of_notMem h, neg_zero])
      ((integrableOn_Ioc_of_memLp_two (hv_lp.ae_eq hvg)).indicator hSm |>.neg)).mp hz
    filter_upwards [hvg, hae0] with r hr h0
    by_contra hlt; push Not at hlt
    have hm : r ∈ Sm := by change g r < 0; linarith
    have h0' : -(Sm.indicator g r) = 0 := h0
    rw [Set.indicator_of_mem hm] at h0'; have : g r < 0 := hm; linarith
  have hprim_v_tend : ∀ r ∈ Icc r₀ r₁, Tendsto (fun k => prim r₀ (p (σ k)).1 r) atTop (nhds (prim r₀ vStar r)) := by
    intro r hr
    let y : ℝ → ℝ := (Ioc r₀ r).indicator fun _ => (1 : ℝ)
    have hy : MemLp y 2 μI := (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
    have heq : ∀ (w : ℝ → ℝ), prim r₀ w r = ∫ s, w s * y s ∂μI := fun w => by
      unfold prim; rw [intervalIntegral.integral_of_le hr.1]
      symm; rw [show (∫ s, w s * y s ∂μI) = ∫ s, (Ioc r₀ r).indicator w s ∂μI from
        integral_congr_ae (Eventually.of_forall fun s => by dsimp [y, Set.indicator]; split_ifs <;> simp)]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hr.2)]
    simpa [heq] using hv_int_tend y hy
  have hprim_u_tend : ∀ r ∈ Icc r₀ r₁, Tendsto (fun k => prim r₀ (p (σ k)).2 r) atTop (nhds (prim r₀ uStar r)) := by
    intro r hr
    let y : ℝ → ℝ := (Ioc r₀ r).indicator fun _ => (1 : ℝ)
    have hy : MemLp y 2 μI := (memLp_const (1 : ℝ)).indicator measurableSet_Ioc.nullMeasurableSet
    have heq : ∀ (w : ℝ → ℝ), prim r₀ w r = ∫ s, w s * y s ∂μI := fun w => by
      unfold prim; rw [intervalIntegral.integral_of_le hr.1]
      symm; rw [show (∫ s, w s * y s ∂μI) = ∫ s, (Ioc r₀ r).indicator w s ∂μI from
        integral_congr_ae (Eventually.of_forall fun s => by dsimp [y, Set.indicator]; split_ifs <;> simp)]
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr (Ioc_subset_Ioc_right hr.2)]
    simpa [heq] using hu_int_tend y hy
  have hf1_star : prim r₀ vStar r₁ = 1 :=
    tendsto_nhds_unique (hprim_v_tend r₁ ⟨h01.le, le_rfl⟩)
      (tendsto_const_nhds.congr fun k => ((hp_adm (σ k)).2.2.2.1).symm)
  have ha1_star : prim r₀ uStar r₁ = n :=
    tendsto_nhds_unique (hprim_u_tend r₁ ⟨h01.le, le_rfl⟩)
      (tendsto_const_nhds.congr fun k => ((hp_adm (σ k)).2.2.2.2).symm)
  have hf_bd_star : ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ vStar r ∧ prim r₀ vStar r ≤ 1 := hf_bounds hv_lp hv_nn hf1_star
  have ha_bd_star : ∀ r ∈ Icc r₀ r₁, 0 ≤ prim r₀ uStar r ∧ prim r₀ uStar r ≤ n := fun r hr =>
    ⟨ge_of_tendsto (hprim_u_tend r hr) (Eventually.of_forall fun k => (hp_aclamp (σ k) r hr).1),
     le_of_tendsto (hprim_u_tend r hr) (Eventually.of_forall fun k => (hp_aclamp (σ k) r hr).2)⟩
  have hmin : relEnergy ell n r₀ r₁ vStar uStar ≤ I :=
    relEnergy_lsc_step (ell := ell) hn hr₀ h01 hv_lp hu_lp
      (fun k => (hp_adm (σ k)).1) (fun k => (hp_adm (σ k)).2.1)
      hv_int_tend hu_int_tend hprim_v_tend hprim_u_tend hf_bd_star ha_bd_star
      (fun k => hf_bounds (hp_adm (σ k)).1 (hp_adm (σ k)).2.2.1 (hp_adm (σ k)).2.2.2.1)
      (fun k => hp_aclamp (σ k)) hf1_star ha1_star
      (fun k => (hp_adm (σ k)).2.2.2.1) (fun k => (hp_adm (σ k)).2.2.2.2)
      (fun k => (hp_en (σ k)).le.trans (by
        have hge : (k : ℝ) ≤ (σ k : ℝ) := Nat.cast_le.mpr ((hσ₁_mono.comp hσ₂_mono).id_le k)
        have : 1 / ((σ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith))
      (by
        have h0 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (nhds 0) := by
          simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        simpa using (tendsto_const_nhds (x := I)).add h0)
  refine ⟨vStar, uStar, hv_lp, hu_lp, hv_nn, hf1_star, ha1_star, hf_bd_star, ha_bd_star, ?_⟩
  intro v' u' hv' hu' hv0' hf1' ha1'
  exact hmin.trans (csInf_le hbdd ⟨(v', u'), ⟨hv', hu', hv0', hf1', ha1'⟩, rfl⟩)

end GeoSmoothTypeOne
