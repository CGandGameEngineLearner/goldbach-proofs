import Conjectures.QuantumProblems.BmvWordLower.Defs
import Conjectures.QuantumProblems.BmvWordLower.ThresholdHelpers

/-!
Inverse-power moment identity, interval formula (Lemma 3), monotonicity of the lower piece
(Lemma 1), threshold truncation (Proposition), and recovery of `Tr[(A^{n/m} B)^m] ≤ A_{n,m}(A, B)`
for positive definite `A, B` and `n ≥ 1, m ≥ 2`.

Mathematical proof follows Sections 3--5 of Saturnboots (2026),
*The lower bound in the refined Bessis--Moussa--Villani conjecture* (M14).
-/

open scoped ComplexOrder Topology Polynomial
open MeasureTheory Set Filter

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower
open ThresholdInternal

/-! ### Part 5: Interval formula (Lemma 3) and monotonicity of `LNeg` (Lemma 1) -/

private def FFun {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (pd : PinchingData A B a_min a_max b_min b_max) (n m : ℕ) (z : ℝ) : ℝ :=
  if 0 < z then LNeg pd ((n : ℝ) / (m : ℝ)) (z ^ (-(1 : ℝ) / (m : ℝ))) else 0

private lemma FFun_nonneg {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) (n m : ℕ) (z : ℝ) :
    0 ≤ FFun pd n m z := by
  unfold FFun
  split_ifs with hz
  · exact LNeg_nonneg ha hb pd _ (Real.rpow_pos_of_pos hz _)
  · exact le_rfl

private lemma FFun_eq_explicit {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) {n m : ℕ} (hm : 2 ≤ m) {z : ℝ} (hz : 0 < z) :
    FFun pd n m z =
      (∑ i : Fin d, psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ)))) +
      ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  simp only [FFun, hz, ite_true, LNeg]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    congr 1
    rw [Real.mul_rpow hz.le (mul_pos (pow_pos hai n) (pow_pos hdi m)).le,
      Real.mul_rpow (pow_pos hai n).le (pow_pos hdi m).le,
      ← Real.rpow_natCast (pd.a_vec i) n, ← Real.rpow_natCast (pd.d_vec i) m,
      ← Real.rpow_mul hai.le, ← Real.rpow_mul hdi.le]
    have h1 : (n : ℝ) * ((1 : ℝ) / (m : ℝ)) = (n : ℝ) / (m : ℝ) := by ring
    have h2 : (m : ℝ) * ((1 : ℝ) / (m : ℝ)) = 1 := by field_simp [hm0.ne']
    rw [h1, h2, Real.rpow_one, div_eq_mul_inv, ← Real.rpow_neg hz.le]
    have h3 : -(-(1 : ℝ) / (m : ℝ)) = (1 : ℝ) / (m : ℝ) := by ring
    rw [h3]
    ring
  · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hq1 : 0 < q.1 := lt_of_lt_of_le ha hK.1.1
      have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
      have hiff : q.1 ^ ((n : ℝ) / (m : ℝ)) * q.2 < z ^ (-(1 : ℝ) / (m : ℝ)) ↔
          z * (q.1 ^ n * q.2 ^ m) < 1 := by
        have hpos1 : 0 < q.1 ^ ((n : ℝ) / (m : ℝ)) * q.2 :=
          mul_pos (Real.rpow_pos_of_pos hq1 _) hq2
        have hpos2 : 0 < z ^ (-(1 : ℝ) / (m : ℝ)) := Real.rpow_pos_of_pos hz _
        rw [← Real.rpow_lt_rpow_iff hpos1.le hpos2.le hm0]
        rw [Real.mul_rpow (Real.rpow_pos_of_pos hq1 _).le hq2.le,
          ← Real.rpow_mul hq1.le, ← Real.rpow_mul hz.le]
        have he1 : (n : ℝ) / (m : ℝ) * (m : ℝ) = (n : ℝ) := by field_simp [hm0.ne']
        have he2 : -(1 : ℝ) / (m : ℝ) * (m : ℝ) = -1 := by field_simp [hm0.ne']
        rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_neg_one]
        constructor
        · intro hlt
          calc z * (q.1 ^ n * q.2 ^ m) < z * z⁻¹ := mul_lt_mul_of_pos_left hlt hz
            _ = 1 := mul_inv_cancel₀ hz.ne'
        · intro hlt
          have h1 := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hz)
          rw [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul, mul_one] at h1
          exact h1
      simp only [hiff]
    · simp [pd.hk_support q hK]

private lemma FFun_eq_zero_of_gt {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) {n m : ℕ} (hm : 2 ≤ m) {z : ℝ}
    (hz : a_min⁻¹ ^ n * b_min⁻¹ ^ m < z) : FFun pd n m z = 0 := by
  have hM_pos : 0 < a_min⁻¹ ^ n * b_min⁻¹ ^ m :=
    mul_pos (pow_pos (inv_pos.mpr ha) n) (pow_pos (inv_pos.mpr hb) m)
  have hz_pos : 0 < z := lt_trans hM_pos hz
  rw [FFun_eq_explicit ha hb pd hm hz_pos]
  have h1 : ∀ i : Fin d, psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ))) = 0 := by
    intro i
    have hge : a_min ^ n * b_min ^ m ≤ (pd.a_vec i) ^ n * (pd.d_vec i) ^ m :=
      mul_le_mul (pow_le_pow_left₀ ha.le (pd.ha_bounds i).1 n)
        (pow_le_pow_left₀ hb.le (pd.hd_bounds i).1 m) (pow_nonneg hb.le m)
        (pow_nonneg (le_trans ha.le (pd.ha_bounds i).1) n)
    have hgt1 : 1 < z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m) := by
      have hinv : (a_min⁻¹ ^ n * b_min⁻¹ ^ m) * (a_min ^ n * b_min ^ m) = 1 := by
        rw [inv_pow, inv_pow]; field_simp [ha.ne', hb.ne']
      calc (1 : ℝ) = (a_min⁻¹ ^ n * b_min⁻¹ ^ m) * (a_min ^ n * b_min ^ m) := hinv.symm
        _ < z * (a_min ^ n * b_min ^ m) := mul_lt_mul_of_pos_right hz (mul_pos (pow_pos ha n) (pow_pos hb m))
        _ ≤ z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m) := mul_le_mul_of_nonneg_left hge hz_pos.le
    exact psiNeg_eq_zero_of_one_le (Real.one_le_rpow hgt1.le (by positivity))
  have h2 : ∀ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) = 0 := by
    intro q
    by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hge : a_min ^ n * b_min ^ m ≤ q.1 ^ n * q.2 ^ m :=
        mul_le_mul (pow_le_pow_left₀ ha.le hK.1.1 n) (pow_le_pow_left₀ hb.le hK.2.1 m)
          (pow_nonneg hb.le m) (pow_nonneg (le_trans ha.le hK.1.1) n)
      have hgt1 : 1 < z * (q.1 ^ n * q.2 ^ m) := by
        have hinv : (a_min⁻¹ ^ n * b_min⁻¹ ^ m) * (a_min ^ n * b_min ^ m) = 1 := by
          rw [inv_pow, inv_pow]; field_simp [ha.ne', hb.ne']
        calc (1 : ℝ) = (a_min⁻¹ ^ n * b_min⁻¹ ^ m) * (a_min ^ n * b_min ^ m) := hinv.symm
          _ < z * (a_min ^ n * b_min ^ m) := mul_lt_mul_of_pos_right hz (mul_pos (pow_pos ha n) (pow_pos hb m))
          _ ≤ z * (q.1 ^ n * q.2 ^ m) := mul_le_mul_of_nonneg_left hge hz_pos.le
      simp only [not_lt.mpr hgt1.le, ite_false]
    · simp [pd.hk_support q hK]
  simp_rw [h1, h2]
  simp

private lemma continuousOn_FFun {d : ℕ} {A B : Mat d} {a_min a_max b_min b_max : ℝ}
    (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) {n m : ℕ} (hm : 2 ≤ m) :
    ContinuousOn (FFun pd n m) (Ioi 0) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  intro z0 hz0
  have hz0_pos : 0 < z0 := hz0
  have h1 : ContinuousAt (fun z : ℝ =>
      ∑ i : Fin d, psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ)))) z0 := by
    refine continuousAt_sum' Finset.univ fun i _ => ?_
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    have harg_pos : 0 < z0 * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m) :=
      mul_pos hz0_pos (mul_pos (pow_pos hai n) (pow_pos hdi m))
    have hpsi_at : ContinuousAt psiNeg ((z0 * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ))) :=
      continuousOn_psiNeg.continuousAt (Ioi_mem_nhds (Real.rpow_pos_of_pos harg_pos _))
    have hinner : ContinuousAt (fun z : ℝ => (z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ))) z0 :=
      (continuousAt_id.mul continuousAt_const).rpow_const (Or.inl harg_pos.ne')
    exact ContinuousAt.comp (f := fun z : ℝ => (z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ)))
      hpsi_at hinner
  have h2 : ContinuousAt (fun z : ℝ =>
      ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0)) z0 := by
    set g : ℝ → ℝ × ℝ → ℝ := fun z q => if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0
    have hmeas : ∀ z : ℝ, AEStronglyMeasurable (g z) volume := by
      intro z
      have hEq : g z = ({q : ℝ × ℝ | z * (q.1 ^ n * q.2 ^ m) < 1}).indicator
          (fun q => q.2 ^ (-2 : ℤ) * pd.k q) := by ext q; simp [g, Set.indicator]
      rw [hEq]
      have hm_set : MeasurableSet {q : ℝ × ℝ | z * (q.1 ^ n * q.2 ^ m) < 1} :=
        measurableSet_lt (measurable_const.mul ((measurable_fst.pow_const n).mul (measurable_snd.pow_const m)))
          measurable_const
      exact (integrable_b_inv_sq_k hb pd).aestronglyMeasurable.indicator hm_set
    have hbound : ∀ z : ℝ, ∀ᵐ q ∂volume, ‖g z q‖ ≤ q.2 ^ (-2 : ℤ) * pd.k q := by
      intro z
      refine Filter.Eventually.of_forall fun q => ?_
      by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
        have hnn : 0 ≤ q.2 ^ (-2 : ℤ) * pd.k q := mul_nonneg (zpow_nonneg hq2.le _) (pd.hk_nonneg q)
        simp only [g]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        · simpa using hnn
      · simp [g, pd.hk_support q hK]
    have hlim_ae : ∀ᵐ q ∂volume, ContinuousAt (fun z => g z q) z0 := by
      have hnull : volume {q : ℝ × ℝ | q ∈ Icc a_min a_max ×ˢ Icc b_min b_max ∧
          q.1 ^ ((n : ℝ) / (m : ℝ)) * q.2 = z0 ^ (-(1 : ℝ) / (m : ℝ))} = 0 :=
        measure_curve_zero ha
      filter_upwards [ae_not_mem_of_measure_zero hnull] with q hq
      by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq1 : 0 < q.1 := lt_of_lt_of_le ha hK.1.1
        have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
        have hne : z0 * (q.1 ^ n * q.2 ^ m) ≠ 1 := by
          intro heq
          apply hq
          refine ⟨hK, ?_⟩
          have h1 : q.1 ^ n * q.2 ^ m = z0⁻¹ := by
            have := congrArg (fun t => z0⁻¹ * t) heq
            simpa [← mul_assoc, inv_mul_cancel₀ hz0_pos.ne'] using this
          have h2 := congrArg (fun t => t ^ ((1 : ℝ) / (m : ℝ))) h1
          rw [Real.mul_rpow (pow_pos hq1 n).le (pow_pos hq2 m).le,
            ← Real.rpow_natCast q.1 n, ← Real.rpow_natCast q.2 m,
            ← Real.rpow_mul hq1.le, ← Real.rpow_mul hq2.le,
            ← Real.rpow_neg_one z0, ← Real.rpow_mul hz0_pos.le] at h2
          have he1 : (n : ℝ) * (1 / (m : ℝ)) = (n : ℝ) / (m : ℝ) := by ring
          have he2 : (m : ℝ) * (1 / (m : ℝ)) = 1 := by field_simp [hm0.ne']
          have he3 : (-1 : ℝ) * (1 / (m : ℝ)) = -(1 : ℝ) / (m : ℝ) := by ring
          rwa [he1, he2, he3, Real.rpow_one] at h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hev : (fun z => g z q) =ᶠ[𝓝 z0] (fun _ => q.2 ^ (-2 : ℤ) * pd.k q) := by
            have hcont_m : ContinuousAt (fun z : ℝ => z * (q.1 ^ n * q.2 ^ m)) z0 :=
              continuousAt_id.mul continuousAt_const
            filter_upwards [hcont_m.preimage_mem_nhds (Iio_mem_nhds hlt)] with z hz
            have hz1 : z * (q.1 ^ n * q.2 ^ m) < 1 := hz
            simp only [g, hz1, ite_true]
          exact continuousAt_const.congr hev.symm
        · have hev : (fun z => g z q) =ᶠ[𝓝 z0] (fun _ => 0) := by
            have hcont_m : ContinuousAt (fun z : ℝ => z * (q.1 ^ n * q.2 ^ m)) z0 :=
              continuousAt_id.mul continuousAt_const
            filter_upwards [hcont_m.preimage_mem_nhds (Ioi_mem_nhds hgt)] with z hz
            have hz1 : 1 < z * (q.1 ^ n * q.2 ^ m) := hz
            simp only [g, not_lt.mpr hz1.le, ite_false]
          exact continuousAt_const.congr hev.symm
      · have heq : (fun z => g z q) = fun _ => 0 := by ext z; simp [g, pd.hk_support q hK]
        rw [heq]
        exact continuousAt_const
    exact MeasureTheory.continuousAt_of_dominated
      (Filter.Eventually.of_forall hmeas)
      (Filter.Eventually.of_forall hbound)
      (integrable_b_inv_sq_k hb pd)
      hlim_ae
  have hev : FFun pd n m =ᶠ[𝓝 z0] (fun z =>
      (∑ i : Fin d, psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ)))) +
      ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0)) := by
    filter_upwards [Ioi_mem_nhds hz0_pos] with z hz
    exact FFun_eq_explicit ha hb pd hm hz
  exact ((h1.add h2).congr hev.symm).continuousWithinAt

private lemma FFun_moment_eq {d : ℕ} {A B : Mat d} (_hA : A.PosDef) (_hB : B.PosDef)
    {a_min a_max b_min b_max : ℝ} (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) {n m k : ℕ} (_hn : 0 < n) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    IntegrableOn (fun z : ℝ => z ^ (k - 1) * FFun pd n m z) (Ioi 0) ∧
    ∫ z in Ioi (0 : ℝ), z ^ (k - 1) * FFun pd n m z =
      ((∑ i : Fin d, (pd.a_vec i) ^ (-((n * k : ℕ) : ℤ)) * (pd.d_vec i) ^ (-((m * k : ℕ) : ℤ))) +
       ((m * k : ℕ) : ℝ) * (((m * k : ℕ) : ℝ) + 1) *
         ∫ q : ℝ × ℝ, q.1 ^ (-((n * k : ℕ) : ℤ)) * q.2 ^ (-((m * k + 2 : ℕ) : ℤ)) * pd.k q) /
      ((m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set M : ℝ := a_min⁻¹ ^ n * b_min⁻¹ ^ m
  have hM_pos : 0 < M := mul_pos (pow_pos (inv_pos.mpr ha) n) (pow_pos (inv_pos.mpr hb) m)
  have hsum_int : ∀ i : Fin d,
      IntegrableOn (fun z : ℝ => z ^ (k - 1) *
        psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ)))) (Ioi 0) := by
    intro i
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    exact (integral_psiNeg_moment (mul_pos (pow_pos hai n) (pow_pos hdi m)) hm hk).1
  have hsum_val : ∫ z in Ioi (0 : ℝ),
      ∑ i : Fin d, z ^ (k - 1) * psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ))) =
      (∑ i : Fin d, (pd.a_vec i) ^ (-((n * k : ℕ) : ℤ)) * (pd.d_vec i) ^ (-((m * k : ℕ) : ℤ))) /
      ((m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1)) := by
    rw [MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hsum_int i), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    rw [(integral_psiNeg_moment (mul_pos (pow_pos hai n) (pow_pos hdi m)) hm hk).2]
    congr 1
    simp only [zpow_neg, zpow_natCast, mul_pow, mul_inv, ← pow_mul]
  -- Second term via Fubini on Ioc 0 M × ℝ²
  set G : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    if p.1 * (p.2.1 ^ n * p.2.2 ^ m) < 1 then p.1 ^ (k - 1) * (p.2.2 ^ (-2 : ℤ) * pd.k p.2) else 0
  have hG_int : Integrable G ((volume.restrict (Ioc 0 M)).prod volume) := by
    have hdom_z : Integrable (fun _ : ℝ => M ^ (k - 1)) (volume.restrict (Ioc 0 M)) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hdom_q : Integrable (fun q : ℝ × ℝ => q.2 ^ (-2 : ℤ) * pd.k q) volume :=
      integrable_b_inv_sq_k hb pd
    have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) => M ^ (k - 1) * (p.2.2 ^ (-2 : ℤ) * pd.k p.2))
        ((volume.restrict (Ioc 0 M)).prod volume) :=
      Integrable.mul_prod hdom_z hdom_q
    have hG_meas : AEStronglyMeasurable G ((volume.restrict (Ioc 0 M)).prod volume) := by
      have hm_set : MeasurableSet {p : ℝ × (ℝ × ℝ) | p.1 * (p.2.1 ^ n * p.2.2 ^ m) < 1} :=
        measurableSet_lt (measurable_fst.mul (((measurable_fst.comp measurable_snd).pow_const n).mul
          ((measurable_snd.comp measurable_snd).pow_const m))) measurable_const
      have hEq : G = ({p : ℝ × (ℝ × ℝ) | p.1 * (p.2.1 ^ n * p.2.2 ^ m) < 1}).indicator
          (fun p => p.1 ^ (k - 1) * (p.2.2 ^ (-2 : ℤ) * pd.k p.2)) := by
        ext p; simp [G, Set.indicator]
      rw [hEq]
      have hf1 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => p.1 ^ (k - 1))
          ((volume.restrict (Ioc 0 M)).prod volume) :=
        ((continuous_pow (k - 1)).measurable.comp measurable_fst).aestronglyMeasurable
      have hf2 : AEStronglyMeasurable (fun p : ℝ × (ℝ × ℝ) => p.2.2 ^ (-2 : ℤ) * pd.k p.2)
          ((volume.restrict (Ioc 0 M)).prod volume) :=
        hdom_q.aestronglyMeasurable.comp_snd
      exact (hf1.mul hf2).indicator hm_set
    refine hdom.mono' hG_meas ?_
    have hae_p : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioc 0 M)).prod volume), p.1 ∈ Ioc 0 M :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 M)) (ν := volume)).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_p] with p hp
    by_cases hK : p.2 ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hq2 : 0 < p.2.2 := lt_of_lt_of_le hb hK.2.1
      have hnn : 0 ≤ p.2.2 ^ (-2 : ℤ) * pd.k p.2 := mul_nonneg (zpow_nonneg hq2.le _) (pd.hk_nonneg p.2)
      simp only [G]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hp.1.le _), abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.1.le hp.2 _) hnn
      · simpa using mul_nonneg (pow_nonneg hM_pos.le _) hnn
    · simp [G, pd.hk_support p.2 hK]
  have hint2_Ioc : IntegrableOn (fun z : ℝ =>
      z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0))
      (Ioc 0 M) := by
    refine hG_int.integral_prod_left.congr (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext q; simp only [G]; split_ifs <;> ring
  have htail_zero : ∀ z ∈ Ioi M,
      z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) = 0 := by
    intro z hz
    have h0 : ∀ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) = 0 := by
      intro q
      by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hge : a_min ^ n * b_min ^ m ≤ q.1 ^ n * q.2 ^ m :=
          mul_le_mul (pow_le_pow_left₀ ha.le hK.1.1 n) (pow_le_pow_left₀ hb.le hK.2.1 m)
            (pow_nonneg hb.le m) (pow_nonneg (le_trans ha.le hK.1.1) n)
        have hinv : M * (a_min ^ n * b_min ^ m) = 1 := by
          simp only [M, inv_pow]; field_simp [ha.ne', hb.ne']
        have hgt1 : 1 < z * (q.1 ^ n * q.2 ^ m) := by
          calc (1 : ℝ) = M * (a_min ^ n * b_min ^ m) := hinv.symm
            _ < z * (a_min ^ n * b_min ^ m) :=
                mul_lt_mul_of_pos_right hz (mul_pos (pow_pos ha n) (pow_pos hb m))
            _ ≤ z * (q.1 ^ n * q.2 ^ m) := mul_le_mul_of_nonneg_left hge (lt_trans hM_pos hz).le
        simp only [not_lt.mpr hgt1.le, ite_false]
      · simp [pd.hk_support q hK]
    simp_rw [h0]
    simp
  have hint2_tail : IntegrableOn (fun z : ℝ =>
      z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0))
      (Ioi M) :=
    integrableOn_zero.congr_fun (fun z hz => (htail_zero z hz).symm) measurableSet_Ioi
  have hint2_Ioi : IntegrableOn (fun z : ℝ =>
      z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0))
      (Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM_pos.le]
    exact hint2_Ioc.union hint2_tail
  have hval2 : ∫ z in Ioi (0 : ℝ),
      z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) =
      (1 / (k : ℝ)) * ∫ q : ℝ × ℝ, q.1 ^ (-((n * k : ℕ) : ℤ)) * q.2 ^ (-((m * k + 2 : ℕ) : ℤ)) * pd.k q := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hM_pos.le,
      MeasureTheory.setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hint2_Ioc hint2_tail]
    have htail0 : ∫ z in Ioi M,
        z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) = 0 :=
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero htail_zero
    rw [htail0, add_zero]
    have heq_G : ∫ z in Ioc (0 : ℝ) M,
        z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0) =
        ∫ z in Ioc (0 : ℝ) M, ∫ q : ℝ × ℝ, G (z, q) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun z _ => ?_
      rw [← MeasureTheory.integral_const_mul]
      congr 1; ext q; simp only [G]; split_ifs <;> ring
    rw [heq_G, MeasureTheory.integral_integral_swap hG_int, ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hq1 : 0 < q.1 := lt_of_lt_of_le ha hK.1.1
      have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
      set c : ℝ := q.1 ^ n * q.2 ^ m
      have hc : 0 < c := mul_pos (pow_pos hq1 n) (pow_pos hq2 m)
      have hcinv_le : c⁻¹ ≤ M := by
        have hge : a_min ^ n * b_min ^ m ≤ c :=
          mul_le_mul (pow_le_pow_left₀ ha.le hK.1.1 n) (pow_le_pow_left₀ hb.le hK.2.1 m)
            (pow_nonneg hb.le m) (pow_nonneg hq1.le n)
        have hM_eq : M = (a_min ^ n * b_min ^ m)⁻¹ := by
          simp only [M, inv_pow, mul_inv]
        rw [hM_eq]
        exact inv_anti₀ (mul_pos (pow_pos ha n) (pow_pos hb m)) hge
      have hsplit : Ioc (0 : ℝ) M = Ioc 0 c⁻¹ ∪ Ioc c⁻¹ M :=
        (Set.Ioc_union_Ioc_eq_Ioc (inv_pos.mpr hc).le hcinv_le).symm
      have hint_a : IntegrableOn (fun z : ℝ => G (z, q)) (Ioc 0 c⁻¹) := by
        have hEq : Set.EqOn (fun z : ℝ => G (z, q))
            (fun z : ℝ => z ^ (k - 1) * (q.2 ^ (-2 : ℤ) * pd.k q)) (Ioo 0 c⁻¹) := by
          intro z hz
          have hlt : z * c < 1 := by
            calc z * c < c⁻¹ * c := mul_lt_mul_of_pos_right hz.2 hc
              _ = 1 := inv_mul_cancel₀ hc.ne'
          simp [G, c, hlt]
        have hc_int : IntegrableOn (fun z : ℝ => z ^ (k - 1) * (q.2 ^ (-2 : ℤ) * pd.k q)) (Ioc 0 c⁻¹) :=
          ((continuous_pow (k - 1)).mul continuous_const).integrableOn_Ioc
        refine hc_int.congr_fun_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (ae_not_mem_of_measure_zero (Real.volume_singleton (a := c⁻¹)))] with z hz hne
        exact (hEq ⟨hz.1, lt_of_le_of_ne hz.2 hne⟩).symm
      have hint_b : IntegrableOn (fun z : ℝ => G (z, q)) (Ioc c⁻¹ M) := by
        refine integrableOn_zero.congr_fun (fun z hz => ?_) measurableSet_Ioc
        have hge : 1 ≤ z * c := by
          calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
            _ ≤ z * c := mul_le_mul_of_nonneg_right hz.1.le hc.le
        simp [G, c, not_lt.mpr hge]
      rw [hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hint_a hint_b]
      have hzero_b : ∫ z in Ioc c⁻¹ M, G (z, q) = 0 := by
        refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
        have hge : 1 ≤ z * c := by
          calc (1 : ℝ) = c⁻¹ * c := (inv_mul_cancel₀ hc.ne').symm
            _ ≤ z * c := mul_le_mul_of_nonneg_right hz.1.le hc.le
        simp [G, c, not_lt.mpr hge]
      rw [hzero_b, add_zero, MeasureTheory.integral_Ioc_eq_integral_Ioo]
      have hcongr : ∫ z in Ioo (0 : ℝ) c⁻¹, G (z, q) =
          ∫ z in Ioo (0 : ℝ) c⁻¹, z ^ (k - 1) * (q.2 ^ (-2 : ℤ) * pd.k q) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
        have hlt : z * c < 1 := by
          calc z * c < c⁻¹ * c := mul_lt_mul_of_pos_right hz.2 hc
            _ = 1 := inv_mul_cancel₀ hc.ne'
        simp [G, c, hlt]
      rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (inv_pos.mpr hc).le,
        intervalIntegral.integral_mul_const, integral_pow]
      have hk1 : k - 1 + 1 = k := by omega
      have hk1_r : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast hk1
      rw [hk1, hk1_r, zero_pow (by omega : k ≠ 0), sub_zero]
      have hpow : (c⁻¹) ^ k * q.2 ^ (-2 : ℤ) =
          q.1 ^ (-((n * k : ℕ) : ℤ)) * q.2 ^ (-((m * k + 2 : ℕ) : ℤ)) := by
        have hq2_z : q.2 ^ (-2 : ℤ) = (q.2 ^ 2)⁻¹ := by rw [zpow_neg]; norm_cast
        rw [hq2_z, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        simp only [c, inv_pow, mul_pow, ← pow_mul, pow_add]
        field_simp [hq1.ne', hq2.ne']
      calc ((c⁻¹) ^ k / (k : ℝ)) * (q.2 ^ (-2 : ℤ) * pd.k q)
          = (1 / (k : ℝ)) * (((c⁻¹) ^ k * q.2 ^ (-2 : ℤ)) * pd.k q) := by ring
        _ = (1 / (k : ℝ)) * (q.1 ^ (-((n * k : ℕ) : ℤ)) * q.2 ^ (-((m * k + 2 : ℕ) : ℤ)) * pd.k q) := by
              rw [hpow]
    · simp [G, pd.hk_support q hK]
  have heq_Ioi : Set.EqOn (fun z : ℝ => z ^ (k - 1) * FFun pd n m z)
      (fun z : ℝ =>
        (∑ i : Fin d, z ^ (k - 1) * psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ)))) +
        z ^ (k - 1) * ∫ q : ℝ × ℝ, (if z * (q.1 ^ n * q.2 ^ m) < 1 then q.2 ^ (-2 : ℤ) * pd.k q else 0))
      (Ioi 0) := by
    intro z hz
    dsimp only
    rw [FFun_eq_explicit ha hb pd hm hz, mul_add, Finset.mul_sum]
  have hint_sum_all : IntegrableOn (fun z : ℝ =>
      ∑ i : Fin d, z ^ (k - 1) * psiNeg ((z * ((pd.a_vec i) ^ n * (pd.d_vec i) ^ m)) ^ ((1 : ℝ) / (m : ℝ))))
      (Ioi 0) :=
    integrable_sum' Finset.univ (fun i _ => hsum_int i)
  refine ⟨(hint_sum_all.add hint2_Ioi).congr_fun heq_Ioi.symm measurableSet_Ioi, ?_⟩
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq_Ioi,
    MeasureTheory.integral_add hint_sum_all hint2_Ioi, hsum_val, hval2]
  have hmk_pos : (m : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hm0.ne', hk0.ne', hmk_pos]

private lemma deriv_deriv_neg_zpow (N : ℕ) {v : ℝ} (hv : 0 < v) :
    deriv (deriv (fun x : ℝ => x ^ (-(N : ℤ)))) v =
      (N : ℝ) * ((N : ℝ) + 1) * v ^ (-((N + 2 : ℕ) : ℤ)) := by
  have hd1 : deriv (fun x : ℝ => x ^ (-(N : ℤ))) =ᶠ[𝓝 v]
      fun x : ℝ => (-(N : ℝ)) * x ^ (-(N : ℤ) - 1) := by
    filter_upwards [Ioi_mem_nhds hv] with x hx
    have h := (hasDerivAt_zpow (-(N : ℤ)) x (Or.inl hx.ne')).deriv
    simpa using h
  rw [hd1.deriv_eq]
  have hd2 : HasDerivAt (fun x : ℝ => (-(N : ℝ)) * x ^ (-(N : ℤ) - 1))
      ((-(N : ℝ)) * (((-(N : ℤ) - 1 : ℤ) : ℝ) * v ^ (-(N : ℤ) - 1 - 1))) v :=
    (hasDerivAt_zpow (-(N : ℤ) - 1) v (Or.inl hv.ne')).const_mul (-(N : ℝ))
  rw [hd2.deriv]
  have hexp : -(N : ℤ) - 1 - 1 = -((N + 2 : ℕ) : ℤ) := by omega
  rw [hexp]
  push_cast
  ring

private lemma pencil_moment_eq {d : ℕ} {A B : Mat d} (_hA : A.PosDef) (_hB : B.PosDef)
    {a_min a_max b_min b_max : ℝ} (ha : 0 < a_min) (hb : 0 < b_min)
    (pd : PinchingData A B a_min a_max b_min b_max) {n m k : ℕ} (hn : 0 < n) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ∫ t in Ioi (0 : ℝ), t ^ (n * k - 1) *
      (cfc (fun v : ℝ => v ^ (-(((n + m) * k : ℕ) : ℤ))) (t • A + B)).trace.re =
      (((Nat.factorial (n * k - 1) * Nat.factorial (m * k - 1) : ℕ) : ℝ) /
       ((Nat.factorial ((n + m) * k - 1) : ℕ) : ℝ)) *
      ((∑ i : Fin d, (pd.a_vec i) ^ (-((n * k : ℕ) : ℤ)) * (pd.d_vec i) ^ (-((m * k : ℕ) : ℤ))) +
       ((m * k : ℕ) : ℝ) * (((m * k : ℕ) : ℝ) + 1) *
         ∫ q : ℝ × ℝ, q.1 ^ (-((n * k : ℕ) : ℤ)) * q.2 ^ (-((m * k + 2 : ℕ) : ℤ)) * pd.k q) := by
  set a_e : ℕ := n * k
  set b_e : ℕ := m * k
  set N_e : ℕ := (n + m) * k
  have ha_e : 1 ≤ a_e := Nat.mul_pos hn hk
  have hb_e : 1 ≤ b_e := Nat.mul_pos (by omega) hk
  have hNe : N_e = a_e + b_e := by simp only [N_e, a_e, b_e, add_mul]
  have hcd_neg : ContDiffOn ℝ 2 (fun v : ℝ => v ^ (-(N_e : ℤ))) (Ioi 0) := by
    have hEq : (fun v : ℝ => v ^ (-(N_e : ℤ))) = fun v : ℝ => (v ^ N_e)⁻¹ := by
      ext v; rw [zpow_neg, zpow_natCast]
    rw [hEq]
    exact (contDiffOn_id.pow N_e).inv (fun x (hx : 0 < x) => (pow_pos hx N_e).ne')
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      t ^ (a_e - 1) * (cfc (fun v : ℝ => v ^ (-(N_e : ℤ))) (t • A + B)).trace.re =
      (∑ i : Fin d, t ^ (a_e - 1) * (t * pd.a_vec i + pd.d_vec i) ^ (-(N_e : ℤ))) +
      ((N_e : ℝ) * ((N_e : ℝ) + 1)) *
        ∫ q : ℝ × ℝ, t ^ (a_e - 1) * (t * q.1 + q.2) ^ (-((N_e + 2 : ℕ) : ℤ)) * pd.k q := by
    intro t ht
    have ht0 : 0 < t := ht
    have hpinch := pd.hpinch t 1 (Ioi 0) (fun v : ℝ => v ^ (-(N_e : ℤ))) isOpen_Ioi
      (fun a ha' b hb' => by
        simp only [one_mul]
        exact add_pos (mul_pos ht0 (lt_of_lt_of_le ha ha'.1)) (lt_of_lt_of_le hb hb'.1))
      hcd_neg
    simp only [one_smul, one_mul, one_pow] at hpinch
    rw [hpinch, mul_add, Finset.mul_sum, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    congr 1
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    dsimp only
    by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hpos : 0 < t * q.1 + q.2 :=
        id (add_pos (mul_pos ht0 (lt_of_lt_of_le ha hK.1.1)) (lt_of_lt_of_le hb hK.2.1))
      rw [deriv_deriv_neg_zpow N_e hpos]
      ring
    · simp [pd.hk_support q hK]
  have hint_sum : ∀ i : Fin d,
      IntegrableOn (fun t : ℝ => t ^ (a_e - 1) * (t * pd.a_vec i + pd.d_vec i) ^ (-(N_e : ℤ))) (Ioi 0) := by
    intro i
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    rw [hNe]
    exact (beta_kernel_general ha_e hb_e hai hdi).1
  set H : ℝ × (ℝ × ℝ) → ℝ := fun p =>
    p.1 ^ (a_e - 1) * (p.1 * p.2.1 + p.2.2) ^ (-((N_e + 2 : ℕ) : ℤ)) * pd.k p.2
  have hH_int : Integrable H ((volume.restrict (Ioi 0)).prod volume) := by
    have hNe2 : N_e + 2 = a_e + (b_e + 2) := by omega
    have hdom_t : IntegrableOn (fun t : ℝ => t ^ (a_e - 1) * (t * a_min + b_min) ^ (-((N_e + 2 : ℕ) : ℤ))) (Ioi 0) := by
      rw [hNe2]
      exact (beta_kernel_general ha_e (by omega) ha hb).1
    have hdom : Integrable (fun p : ℝ × (ℝ × ℝ) =>
        (p.1 ^ (a_e - 1) * (p.1 * a_min + b_min) ^ (-((N_e + 2 : ℕ) : ℤ))) * pd.k p.2)
        ((volume.restrict (Ioi 0)).prod volume) :=
      Integrable.mul_prod hdom_t pd.hk_integrable
    have hH_meas : AEStronglyMeasurable H ((volume.restrict (Ioi 0)).prod volume) := by
      have hEq : H = fun p : ℝ × (ℝ × ℝ) =>
          (p.1 ^ (a_e - 1) * ((p.1 * p.2.1 + p.2.2) ^ (N_e + 2))⁻¹) * pd.k p.2 := by
        ext p; simp only [H, zpow_neg, zpow_natCast]
      rw [hEq]
      have hm1 : Measurable (fun p : ℝ × (ℝ × ℝ) =>
          p.1 ^ (a_e - 1) * ((p.1 * p.2.1 + p.2.2) ^ (N_e + 2))⁻¹) := by
        fun_prop
      exact hm1.aestronglyMeasurable.mul pd.hk_integrable.aestronglyMeasurable.comp_snd
    refine hdom.mono' hH_meas ?_
    have hae_p : ∀ᵐ p : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioi (0 : ℝ))).prod volume), 0 < p.1 :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioi (0 : ℝ))) (ν := volume)).ae
        (ae_restrict_mem measurableSet_Ioi)
    filter_upwards [hae_p] with p hp
    by_cases hK : p.2 ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hmin : 0 < p.1 * a_min + b_min := add_pos (mul_pos hp ha) hb
      have hle : p.1 * a_min + b_min ≤ p.1 * p.2.1 + p.2.2 :=
        id (add_le_add (mul_le_mul_of_nonneg_left hK.1.1 hp.le) hK.2.1)
      have hq_pos : 0 < p.1 * p.2.1 + p.2.2 := lt_of_lt_of_le hmin hle
      have hpow_le : (p.1 * p.2.1 + p.2.2) ^ (-((N_e + 2 : ℕ) : ℤ)) ≤
          (p.1 * a_min + b_min) ^ (-((N_e + 2 : ℕ) : ℤ)) := by
        rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
        exact inv_anti₀ (pow_pos hmin _) (pow_le_pow_left₀ hmin.le hle _)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (mul_nonneg (pow_nonneg hp.le _) (zpow_nonneg hq_pos.le _)) (pd.hk_nonneg p.2))]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow_le (pow_nonneg hp.le _)) (pd.hk_nonneg p.2)
    · simp [H, pd.hk_support p.2 hK]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_add (integrable_sum' Finset.univ (fun i _ => hint_sum i))
      (hH_int.integral_prod_left.const_mul _),
    MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hint_sum i),
    MeasureTheory.integral_const_mul]
  have hterm1 : ∑ i : Fin d, ∫ t in Ioi (0 : ℝ),
      t ^ (a_e - 1) * (t * pd.a_vec i + pd.d_vec i) ^ (-(N_e : ℤ)) =
      (((Nat.factorial (a_e - 1) * Nat.factorial (b_e - 1) : ℕ) : ℝ) /
       ((Nat.factorial (N_e - 1) : ℕ) : ℝ)) *
      ∑ i : Fin d, (pd.a_vec i) ^ (-(a_e : ℤ)) * (pd.d_vec i) ^ (-(b_e : ℤ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    rw [hNe, (beta_kernel_general ha_e hb_e hai hdi).2]
    ring
  have hterm2 : ((N_e : ℝ) * ((N_e : ℝ) + 1)) *
      ∫ t in Ioi (0 : ℝ), ∫ q : ℝ × ℝ, H (t, q) =
      (((Nat.factorial (a_e - 1) * Nat.factorial (b_e - 1) : ℕ) : ℝ) /
       ((Nat.factorial (N_e - 1) : ℕ) : ℝ)) *
      ((b_e : ℝ) * ((b_e : ℝ) + 1) *
        ∫ q : ℝ × ℝ, q.1 ^ (-(a_e : ℤ)) * q.2 ^ (-((b_e + 2 : ℕ) : ℤ)) * pd.k q) := by
    rw [MeasureTheory.integral_integral_swap hH_int]
    have hinner : ∀ q : ℝ × ℝ, ∫ t in Ioi (0 : ℝ), H (t, q) =
        (((Nat.factorial (a_e - 1) * Nat.factorial (b_e + 1) : ℕ) : ℝ) /
         ((Nat.factorial (N_e + 1) : ℕ) : ℝ)) *
        (q.1 ^ (-(a_e : ℤ)) * q.2 ^ (-((b_e + 2 : ℕ) : ℤ)) * pd.k q) := by
      intro q
      by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq1 : 0 < q.1 := lt_of_lt_of_le ha hK.1.1
        have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
        simp only [H, MeasureTheory.integral_mul_const]
        have hNe2 : N_e + 2 = a_e + (b_e + 2) := by omega
        rw [hNe2, (beta_kernel_general ha_e (by omega) hq1 hq2).2]
        have hs1 : b_e + 2 - 1 = b_e + 1 := by omega
        have hs2 : a_e + (b_e + 2) - 1 = N_e + 1 := by omega
        rw [hs1, hs2]
        ring
      · simp [H, pd.hk_support q hK]
    simp_rw [hinner, MeasureTheory.integral_const_mul]
    have hfact_ratio : ((N_e : ℝ) * ((N_e : ℝ) + 1)) *
        (((Nat.factorial (a_e - 1) * Nat.factorial (b_e + 1) : ℕ) : ℝ) /
         ((Nat.factorial (N_e + 1) : ℕ) : ℝ)) =
        (((Nat.factorial (a_e - 1) * Nat.factorial (b_e - 1) : ℕ) : ℝ) /
         ((Nat.factorial (N_e - 1) : ℕ) : ℝ)) * ((b_e : ℝ) * ((b_e : ℝ) + 1)) := by
      have hN_f : Nat.factorial (N_e + 1) = (N_e + 1) * N_e * Nat.factorial (N_e - 1) := by
        have h1 : N_e = (N_e - 1) + 1 := by omega
        rw [Nat.factorial_succ]
        conv_lhs => rw [h1, Nat.factorial_succ]
        rw [← h1]; ring
      have hb_f : Nat.factorial (b_e + 1) = (b_e + 1) * b_e * Nat.factorial (b_e - 1) := by
        have h1 : b_e = (b_e - 1) + 1 := by omega
        rw [Nat.factorial_succ]
        conv_lhs => rw [h1, Nat.factorial_succ]
        rw [← h1]; ring
      rw [hN_f, hb_f]
      have hne1 : ((Nat.factorial (N_e - 1) : ℕ) : ℝ) ≠ 0 := by
        exact_mod_cast Nat.factorial_ne_zero _
      have hne2 : (N_e : ℝ) ≠ 0 := by exact_mod_cast (by omega : N_e ≠ 0)
      have hne3 : (N_e : ℝ) + 1 ≠ 0 := by positivity
      push_cast
      field_simp [hne1, hne2, hne3]
    calc ((N_e : ℝ) * ((N_e : ℝ) + 1)) *
          ((((Nat.factorial (a_e - 1) * Nat.factorial (b_e + 1) : ℕ) : ℝ) /
            ((Nat.factorial (N_e + 1) : ℕ) : ℝ)) *
           ∫ q : ℝ × ℝ, q.1 ^ (-(a_e : ℤ)) * q.2 ^ (-((b_e + 2 : ℕ) : ℤ)) * pd.k q)
        = (((N_e : ℝ) * ((N_e : ℝ) + 1)) *
           (((Nat.factorial (a_e - 1) * Nat.factorial (b_e + 1) : ℕ) : ℝ) /
            ((Nat.factorial (N_e + 1) : ℕ) : ℝ))) *
          ∫ q : ℝ × ℝ, q.1 ^ (-(a_e : ℤ)) * q.2 ^ (-((b_e + 2 : ℕ) : ℤ)) * pd.k q := by ring
      _ = _ := by rw [hfact_ratio]; ring
  rw [hterm1, hterm2, ← mul_add]

private lemma raney_beta_coeff (n m k : ℕ) (hn : 0 < n) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (1 : ℝ) / ((m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1) *
      (((Nat.factorial (n * k - 1) * Nat.factorial (m * k - 1) : ℕ) : ℝ) /
       ((Nat.factorial ((n + m) * k - 1) : ℕ) : ℝ))) =
    ((n : ℝ) / ((n + m : ℕ) : ℝ)) *
      (((Nat.choose ((n + m) * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ)) / (k : ℝ) := by
  set a := n * k
  set b := m * k
  set N := (n + m) * k
  have ha : 1 ≤ a := Nat.mul_pos hn hk
  have hb : 1 ≤ b := Nat.mul_pos (by omega) hk
  have hN : N = a + b := by simp only [N, a, b, add_mul]
  have hchoose : (Nat.choose N a : ℝ) * ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ)) =
      (Nat.factorial N : ℝ) := by
    have hnat : Nat.choose N a * (Nat.factorial a * Nat.factorial b) = Nat.factorial N := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : a ≤ N)
      have h2 : N - a = b := by omega
      rw [h2] at h1
      linarith
    exact_mod_cast hnat
  have hfa : (Nat.factorial a : ℝ) = (a : ℝ) * (Nat.factorial (a - 1) : ℝ) := by
    have h1 : a = (a - 1) + 1 := by omega
    have hnat : Nat.factorial a = a * Nat.factorial (a - 1) := by
      conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
    exact_mod_cast hnat
  have hfb : (Nat.factorial b : ℝ) = (b : ℝ) * (Nat.factorial (b - 1) : ℝ) := by
    have h1 : b = (b - 1) + 1 := by omega
    have hnat : Nat.factorial b = b * Nat.factorial (b - 1) := by
      conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
    exact_mod_cast hnat
  have hfN : (Nat.factorial N : ℝ) = (N : ℝ) * (Nat.factorial (N - 1) : ℝ) := by
    have h1 : N = (N - 1) + 1 := by omega
    have hnat : Nat.factorial N = N * Nat.factorial (N - 1) := by
      conv_lhs => rw [h1, Nat.factorial_succ]; rw [← h1]
    exact_mod_cast hnat
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hnm0 : ((n + m : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n + m ≠ 0)
  have hmk1 : (m : ℝ) * (k : ℝ) + 1 ≠ 0 := by positivity
  have hfa1 : (Nat.factorial (a - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfb1 : (Nat.factorial (b - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hfN1 : (Nat.factorial (N - 1) : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have hch_eq : (Nat.choose N a : ℝ) =
      ((N : ℝ) * (Nat.factorial (N - 1) : ℝ)) /
      (((a : ℝ) * (Nat.factorial (a - 1) : ℝ)) * ((b : ℝ) * (Nat.factorial (b - 1) : ℝ))) := by
    rw [← hfa, ← hfb, ← hfN, ← hchoose]
    have hfa0 : (Nat.factorial a : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    have hfb0 : (Nat.factorial b : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    field_simp [hfa0, hfb0]
  change (1 : ℝ) / ((m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1) *
      (((Nat.factorial (a - 1) * Nat.factorial (b - 1) : ℕ) : ℝ) /
       ((Nat.factorial (N - 1) : ℕ) : ℝ))) =
    ((n : ℝ) / ((n + m : ℕ) : ℝ)) *
      (((Nat.choose N a : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ)) / (k : ℝ)
  rw [hch_eq]
  have ha_c : (a : ℝ) = (n : ℝ) * (k : ℝ) := by simp [a]
  have hb_c : (b : ℝ) = (m : ℝ) * (k : ℝ) := by simp [b]
  have hN_c : (N : ℝ) = ((n + m : ℕ) : ℝ) * (k : ℝ) := by simp [N]
  rw [ha_c, hb_c, hN_c]
  push_cast
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp [hn0, hm0, hk0, hnm0, hmk1, hfa1, hfb1, hfN1]

private lemma pencil_endpoint_le {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {a_min b_min t : ℝ} (ha : 0 < a_min) (hb : 0 < b_min) (ht : 0 < t) :
    (((n + m : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)) *
      (t ^ n / (t * a_min + b_min) ^ (n + m)) ≤
    a_min⁻¹ ^ n * b_min⁻¹ ^ m := by
  set N : ℕ := n + m
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hw1 : 0 ≤ (n : ℝ) / (N : ℝ) := by positivity
  have hw2 : 0 ≤ (m : ℝ) / (N : ℝ) := by positivity
  have hwsum : (n : ℝ) / (N : ℝ) + (m : ℝ) / (N : ℝ) = 1 := by
    have hN_eq : (N : ℝ) = (n : ℝ) + (m : ℝ) := by simp [N]
    rw [← add_div, ← hN_eq, div_self hN0.ne']
  have hp1 : 0 ≤ ((N : ℝ) / (n : ℝ)) * (t * a_min) := by positivity
  have hp2 : 0 ≤ ((N : ℝ) / (m : ℝ)) * b_min := by positivity
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hp1 hp2 hwsum
  have hrhs : ((n : ℝ) / (N : ℝ)) * (((N : ℝ) / (n : ℝ)) * (t * a_min)) +
      ((m : ℝ) / (N : ℝ)) * (((N : ℝ) / (m : ℝ)) * b_min) = t * a_min + b_min := by
    field_simp [hn0.ne', hm0.ne', hN0.ne']
  rw [hrhs] at hamgm
  have hpow := pow_le_pow_left₀ (by positivity) hamgm N
  rw [mul_pow, ← Real.rpow_natCast _ N, ← Real.rpow_natCast _ N,
    ← Real.rpow_mul hp1, ← Real.rpow_mul hp2] at hpow
  have he1 : (n : ℝ) / (N : ℝ) * (N : ℝ) = (n : ℝ) := by field_simp [hN0.ne']
  have he2 : (m : ℝ) / (N : ℝ) * (N : ℝ) = (m : ℝ) := by field_simp [hN0.ne']
  rw [he1, he2, Real.rpow_natCast, Real.rpow_natCast] at hpow
  have htab_pos : 0 < (t * a_min + b_min) ^ N := pow_pos (add_pos (mul_pos ht ha) hb) N
  have hN_eq : (n : ℝ) + (m : ℝ) = (N : ℝ) := by simp [N]
  rw [hN_eq]
  rw [mul_pow, mul_pow, mul_pow, div_pow, div_pow] at hpow
  have hmain : ((N : ℝ) ^ N / ((n : ℝ) ^ n * (m : ℝ) ^ m)) * t ^ n * (a_min ^ n * b_min ^ m) ≤
      (t * a_min + b_min) ^ N := by
    have hNpow : (N : ℝ) ^ N = (N : ℝ) ^ n * (N : ℝ) ^ m := by
      simp only [N, pow_add]
    rw [hNpow]
    calc ((N : ℝ) ^ n * (N : ℝ) ^ m / ((n : ℝ) ^ n * (m : ℝ) ^ m)) * t ^ n * (a_min ^ n * b_min ^ m)
        = (N : ℝ) ^ n / (n : ℝ) ^ n * (t ^ n * a_min ^ n) * ((N : ℝ) ^ m / (m : ℝ) ^ m * b_min ^ m) := by ring
      _ ≤ (t * a_min + b_min) ^ N := hpow
  have hab_pos : 0 < a_min ^ n * b_min ^ m := mul_pos (pow_pos ha n) (pow_pos hb m)
  rw [inv_pow, inv_pow, ← mul_inv]
  have hdiv1 := div_le_div_of_nonneg_right hmain (mul_pos htab_pos hab_pos).le
  have hL : ((N : ℝ) ^ N / ((n : ℝ) ^ n * (m : ℝ) ^ m)) * t ^ n * (a_min ^ n * b_min ^ m) /
      ((t * a_min + b_min) ^ N * (a_min ^ n * b_min ^ m)) =
      ((N : ℝ) ^ N / ((n : ℝ) ^ n * (m : ℝ) ^ m)) * (t ^ n / (t * a_min + b_min) ^ N) := by
    field_simp [hab_pos.ne', htab_pos.ne']
  have hR : (t * a_min + b_min) ^ N / ((t * a_min + b_min) ^ N * (a_min ^ n * b_min ^ m)) =
      (a_min ^ n * b_min ^ m)⁻¹ := by
    field_simp [htab_pos.ne', hab_pos.ne']
  rwa [hL, hR] at hdiv1

/-- Totalized sorted eigenvalues of `t • A + B` (valid on `t > 0`, dummy at `t ≤ 0`). -/
private def pencilLam {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (j : Fin d) : ℝ :=
  if ht : 0 < t then sortedEigenvalues (linear_comb_posDef hA hB ht).isHermitian j else 1

private lemma pencilLam_eq {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : 0 < t) (j : Fin d) :
    pencilLam hA hB t j = sortedEigenvalues (linear_comb_posDef hA hB ht).isHermitian j := by
  simp only [pencilLam, ht, dite_true]

private lemma pencilLam_measurable {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    (j : Fin d) :
    Measurable (fun t : ℝ => pencilLam hA hB t j) := by
  have ha : 0 < specMin hd hA.isHermitian := specMin_pos_of_posDef hd hA
  have hb : 0 < specMin hd hB.isHermitian := specMin_pos_of_posDef hd hB
  have hmono_zero : Monotone (fun t : ℝ => if ht : 0 < t then
      sortedEigenvalues (linear_comb_posDef hA hB ht).isHermitian j else 0) := by
    intro t₁ t₂ h12
    by_cases h1 : 0 < t₁
    · have h2 : 0 < t₂ := lt_of_lt_of_le h1 h12
      simp only [h1, h2, dite_true]
      have hdiff : (t₂ • A + B) - (t₁ • A + B) = (t₂ - t₁) • A := by
        rw [add_sub_add_right_eq_sub, sub_smul]
      have hpsd : ((t₂ • A + B) - (t₁ • A + B)).PosSemidef := by
        rw [hdiff]
        exact posSemidef_smul_real hA (sub_nonneg.mpr h12)
      exact hMono (linear_comb_posDef hA hB h1).isHermitian
        (linear_comb_posDef hA hB h2).isHermitian hpsd j
    · by_cases h2 : 0 < t₂
      · simp only [h1, h2, dite_false, dite_true]
        have hpos : 0 ≤ t₂ * specMin hd hA.isHermitian + specMin hd hB.isHermitian := by positivity
        exact le_trans hpos (pencil_eigenvalue_lower hd hA hB h2 j)
      · simp only [h1, h2, dite_false, le_rfl]
  have hEq : (fun t : ℝ => pencilLam hA hB t j) =
      fun t : ℝ => if 0 < t then (if ht : 0 < t then
        sortedEigenvalues (linear_comb_posDef hA hB ht).isHermitian j else 0) else 1 := by
    ext t
    by_cases ht : 0 < t
    · simp [pencilLam, ht]
    · simp [pencilLam, ht]
  rw [hEq]
  exact Measurable.ite measurableSet_Ioi hmono_zero.measurable measurable_const

private lemma pencil_rhs_integrable_and_bound {d : ℕ} (hd : 0 < d) {A B : Mat d}
    (hA : A.PosDef) (hB : B.PosDef) {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc 0 ((((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)))ᶜ = 0)
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    {g : ℝ → ℝ} (hg : Continuous g) {ε : ℝ} (hε : 0 ≤ ε)
    (hgb : ∀ z ∈ Icc 0 ((specMin hd hA.isHermitian)⁻¹ ^ n * (specMin hd hB.isHermitian)⁻¹ ^ m), |g z| ≤ ε) :
    let N := n + m
    let M_Y := ((N : ℝ) ^ N) / ((n : ℝ) ^ n * (m : ℝ) ^ m)
    (∀ t : ℝ, 0 < t → Integrable (fun y : ℝ =>
      ∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) μ) ∧
    IntegrableOn (fun t : ℝ =>
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t) (Ioi 0) ∧
    |∫ t in Ioi (0 : ℝ),
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t| ≤
      ε * (d : ℝ) * M_Y *
      ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * (t * specMin hd hA.isHermitian + specMin hd hB.isHermitian) ^ (-(N : ℤ)) := by
  intro N M_Y
  set a_min : ℝ := specMin hd hA.isHermitian
  set b_min : ℝ := specMin hd hB.isHermitian
  have ha : 0 < a_min := specMin_pos_of_posDef hd hA
  have hb : 0 < b_min := specMin_pos_of_posDef hd hB
  have hMY_pos : 0 < M_Y := by
    have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
    positivity
  set M : ℝ := a_min⁻¹ ^ n * b_min⁻¹ ^ m
  have hG_cont : Continuous (fun x : ℝ => ∫ z in (0 : ℝ)..x, g z) :=
    intervalIntegral.continuous_primitive (fun a b => hg.intervalIntegrable a b) 0
  have hinner_bound : ∀ {t : ℝ} (ht : 0 < t) {y : ℝ} (hy : y ∈ Icc 0 M_Y),
      ‖∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z‖ ≤
      ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N) := by
    intro t ht y hy
    calc ‖∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z‖
        ≤ ∑ j : Fin d, ‖∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _j : Fin d, ε * (M_Y * (t ^ n / (t * a_min + b_min) ^ N)) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have htab_pos : 0 < t * a_min + b_min := add_pos (mul_pos ht ha) hb
          have hlow : t * a_min + b_min ≤ pencilLam hA hB t j := by
            rw [pencilLam_eq hA hB ht j]
            exact pencil_eigenvalue_lower hd hA hB ht j
          have hlam_pos : 0 < pencilLam hA hB t j := lt_of_lt_of_le htab_pos hlow
          set x : ℝ := y * t ^ n / (pencilLam hA hB t j) ^ N
          have hx0 : 0 ≤ x := div_nonneg (mul_nonneg hy.1 (pow_nonneg ht.le n)) (pow_nonneg hlam_pos.le N)
          have hx_le1 : x ≤ M_Y * (t ^ n / (t * a_min + b_min) ^ N) := by
            have hnum : y * t ^ n ≤ M_Y * t ^ n :=
              mul_le_mul_of_nonneg_right hy.2 (pow_nonneg ht.le n)
            have hden : (t * a_min + b_min) ^ N ≤ (pencilLam hA hB t j) ^ N :=
              pow_le_pow_left₀ htab_pos.le hlow N
            calc y * t ^ n / (pencilLam hA hB t j) ^ N
                ≤ M_Y * t ^ n / (pencilLam hA hB t j) ^ N :=
                  div_le_div_of_nonneg_right hnum (pow_nonneg hlam_pos.le N)
              _ ≤ M_Y * t ^ n / (t * a_min + b_min) ^ N :=
                  div_le_div_of_nonneg_left (mul_nonneg hMY_pos.le (pow_nonneg ht.le n))
                    (pow_pos htab_pos N) hden
              _ = M_Y * (t ^ n / (t * a_min + b_min) ^ N) := by ring
          have hxM : x ≤ M := by
            refine le_trans hx_le1 ?_
            have hMY_eq : M_Y = ((n + m : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m) := by
              simp [M_Y, N]
            rw [hMY_eq]
            exact pencil_endpoint_le hn hm ha hb ht
          have hle_int : ‖∫ z in (0 : ℝ)..x, g z‖ ≤ ε * |x - 0| := by
            refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => ?_
            rw [Set.uIoc_of_le hx0] at hz
            exact hgb z ⟨hz.1.le, le_trans hz.2 hxM⟩
          rw [sub_zero, abs_of_nonneg hx0] at hle_int
          exact le_trans hle_int (mul_le_mul_of_nonneg_left hx_le1 hε)
      _ = ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  have hint_y : ∀ t : ℝ, 0 < t → Integrable (fun y : ℝ =>
      ∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) μ := by
    intro t ht
    refine (integrable_const (ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N))).mono' ?_ ?_
    · refine (Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ => ?_).aestronglyMeasurable
      exact (hG_cont.measurable.comp
        ((measurable_id.mul measurable_const).div measurable_const)).stronglyMeasurable
    · filter_upwards [ae_mem_of_compl_zero hμ_supp] with y hy
      exact hinner_bound ht hy
  have hmeas_t : AEStronglyMeasurable (fun t : ℝ =>
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t)
      (volume.restrict (Ioi 0)) := by
    set F2 : ℝ × ℝ → ℝ := fun p =>
      ∑ j : Fin d, ∫ z in (0 : ℝ)..(p.2 * p.1 ^ n / (pencilLam hA hB p.1 j) ^ N), g z
    have hF2_meas : StronglyMeasurable F2 := by
      refine Finset.stronglyMeasurable_fun_sum (Finset.univ : Finset (Fin d)) fun j _ => ?_
      have harg : Measurable (fun p : ℝ × ℝ =>
          p.2 * p.1 ^ n / (pencilLam hA hB p.1 j) ^ N) :=
        (measurable_snd.mul (measurable_fst.pow_const n)).div
          (((pencilLam_measurable hd hA hB hMono j).comp measurable_fst).pow_const N)
      exact (hG_cont.measurable.comp harg).stronglyMeasurable
    have hEq : (fun t : ℝ => (∫ y : ℝ, F2 (t, y) ∂μ) / t) =
        fun t : ℝ => (∫ y : ℝ, F2 (t, y) ∂μ) * t⁻¹ := by
      ext t; exact div_eq_mul_inv _ _
    change AEStronglyMeasurable (fun t : ℝ => (∫ y : ℝ, F2 (t, y) ∂μ) / t) (volume.restrict (Ioi 0))
    rw [hEq]
    exact hF2_meas.integral_prod_right'.aestronglyMeasurable.mul measurable_id.inv.aestronglyMeasurable
  have hdom_beta : IntegrableOn (fun t : ℝ => t ^ (n - 1) * (t * a_min + b_min) ^ (-(N : ℤ))) (Ioi 0) :=
    (beta_kernel_general hn (by omega : 1 ≤ m) ha hb).1
  have hbound_t : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
      ‖(∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t‖ ≤
      (ε * (d : ℝ) * M_Y) * (t ^ (n - 1) * (t * a_min + b_min) ^ (-(N : ℤ))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hnorm_y : ‖∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ‖ ≤
        ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N) := by
      calc ‖∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ‖
          ≤ ∫ y : ℝ, ‖∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z‖ ∂μ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ _y : ℝ, (ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N)) ∂μ := by
            refine MeasureTheory.integral_mono_ae (hint_y t ht0).norm (integrable_const _) ?_
            filter_upwards [ae_mem_of_compl_zero hμ_supp] with y hy
            exact hinner_bound ht0 hy
        _ = ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N) := by simp
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht0]
    have hpow_n : t ^ n / t = t ^ (n - 1) := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv_lhs => rw [hn1, pow_succ]
      field_simp [ht0.ne']
    calc ‖∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ‖ / t
        ≤ (ε * (d : ℝ) * M_Y * (t ^ n / (t * a_min + b_min) ^ N)) / t :=
          div_le_div_of_nonneg_right hnorm_y ht0.le
      _ = (ε * (d : ℝ) * M_Y) * ((t ^ n / t) * ((t * a_min + b_min) ^ N)⁻¹) := by ring
      _ = (ε * (d : ℝ) * M_Y) * (t ^ (n - 1) * (t * a_min + b_min) ^ (-(N : ℤ))) := by
          rw [hpow_n, zpow_neg, zpow_natCast]
  have hint_t : IntegrableOn (fun t : ℝ =>
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t) (Ioi 0) :=
    (hdom_beta.const_mul (ε * (d : ℝ) * M_Y)).mono' hmeas_t hbound_t
  refine ⟨hint_y, hint_t, ?_⟩
  calc |∫ t in Ioi (0 : ℝ), (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t|
      ≤ ∫ t in Ioi (0 : ℝ), ‖(∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), g z) ∂μ) / t‖ :=
        MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (0 : ℝ), (ε * (d : ℝ) * M_Y) * (t ^ (n - 1) * (t * a_min + b_min) ^ (-(N : ℤ))) :=
        MeasureTheory.integral_mono_ae hint_t.norm (hdom_beta.const_mul _) hbound_t
    _ = ε * (d : ℝ) * M_Y * ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * (t * a_min + b_min) ^ (-(N : ℤ)) :=
        MeasureTheory.integral_const_mul _ _

private lemma exists_bound_Icc {M : ℝ} (hM : 0 ≤ M) {g : ℝ → ℝ} (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ Icc 0 M, |g z| ≤ C := by
  obtain ⟨z0, -, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hM) hg.abs.continuousOn
  exact ⟨max |g z0| 0, le_max_right _ _, fun z hz => le_trans (hmax hz) (le_max_left _ _)⟩

private lemma interval_formula_monomial {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (pd : PinchingData A B (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
      (specMin hd hB.isHermitian) (specMax hd hB.isHermitian))
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {μ : Measure ℝ}
    (hμ_mom : ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂μ =
      ((Nat.choose ((n + m) * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ))
    (r : ℕ) :
    ∫ z in Ioi (0 : ℝ), z ^ r * FFun pd n m z =
      ((n : ℝ) / ((n + m : ℕ) : ℝ)) * ∫ t in Ioi (0 : ℝ),
        (∫ y : ℝ, (∑ j : Fin d,
          ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), z ^ r) ∂μ) / t := by
  set N : ℕ := n + m
  have ha : 0 < specMin hd hA.isHermitian := specMin_pos_of_posDef hd hA
  have hb : 0 < specMin hd hB.isHermitian := specMin_pos_of_posDef hd hB
  set k : ℕ := r + 1
  have hk : 1 ≤ k := Nat.succ_pos r
  have hL := (FFun_moment_eq hA hB ha hb pd hn hm hk).2
  have hP := pencil_moment_eq hA hB ha hb pd hn hm hk
  have hB_pos : (0 : ℝ) < ((Nat.factorial (n * k - 1) * Nat.factorial (m * k - 1) : ℕ) : ℝ) /
      ((Nat.factorial (N * k - 1) : ℕ) : ℝ) := by
    have : 0 < Nat.factorial (n * k - 1) * Nat.factorial (m * k - 1) :=
      Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
    have : 0 < Nat.factorial (N * k - 1) := Nat.factorial_pos _
    positivity
  have hL_eq : ∫ z in Ioi (0 : ℝ), z ^ r * FFun pd n m z =
      ((n : ℝ) / (N : ℝ)) * (((Nat.choose (N * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ)) / (k : ℝ) *
      ∫ t in Ioi (0 : ℝ), t ^ (n * k - 1) *
        (cfc (fun v : ℝ => v ^ (-((N * k : ℕ) : ℤ))) (t • A + B)).trace.re := by
    have hsub : k - 1 = r := Nat.add_sub_cancel r 1
    rw [← hsub, hL, hP, ← raney_beta_coeff n m k hn hm hk]
    have hmk_ne : (m : ℝ) * (k : ℝ) ^ 2 * ((m : ℝ) * (k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hB_pos.ne', hmk_ne]
  rw [hL_eq]
  have hinner_t : ∀ t ∈ Ioi (0 : ℝ),
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), z ^ r) ∂μ) / t =
      ((((Nat.choose (N * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ)) / (k : ℝ)) *
      (t ^ (n * k - 1) * (cfc (fun v : ℝ => v ^ (-((N * k : ℕ) : ℤ))) (t • A + B)).trace.re) := by
    intro t ht
    have ht0 : 0 < t := ht
    have hint_pow : ∀ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), z ^ r) =
        y ^ k * (((1 : ℝ) / (k : ℝ)) * t ^ (n * k) *
          ∑ j : Fin d, (pencilLam hA hB t j) ^ (-((N * k : ℕ) : ℤ))) := by
      intro y
      have h1 : ∀ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ N), z ^ r =
          y ^ k * ((1 / (k : ℝ)) * t ^ (n * k) * (pencilLam hA hB t j) ^ (-((N * k : ℕ) : ℤ))) := by
        intro j
        rw [integral_pow, zero_pow (by omega : r + 1 ≠ 0), sub_zero]
        have hk_r : (r : ℝ) + 1 = (k : ℝ) := by simp [k]
        rw [hk_r]
        have hpow_div : (y * t ^ n / (pencilLam hA hB t j) ^ N) ^ k =
            y ^ k * t ^ (n * k) * (pencilLam hA hB t j) ^ (-((N * k : ℕ) : ℤ)) := by
          rw [div_pow, mul_pow, ← pow_mul, ← pow_mul, div_eq_mul_inv, zpow_neg, zpow_natCast]
        change (y * t ^ n / (pencilLam hA hB t j) ^ N) ^ k / (k : ℝ) = _
        rw [hpow_div]
        ring
      simp_rw [h1, ← Finset.mul_sum]
    simp_rw [hint_pow, MeasureTheory.integral_mul_const, hμ_mom k]
    have htr : (cfc (fun v : ℝ => v ^ (-((N * k : ℕ) : ℤ))) (t • A + B)).trace.re =
        ∑ j : Fin d, (pencilLam hA hB t j) ^ (-((N * k : ℕ) : ℤ)) := by
      rw [trace_cfc_re (linear_comb_posDef hA hB ht0).isHermitian]
      rw [← sum_sortedEigenvalues (linear_comb_posDef hA hB ht0).isHermitian
        (fun x : ℝ => x ^ (-((N * k : ℕ) : ℤ)))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pencilLam_eq hA hB ht0 j]
    rw [htr]
    have htn : t ^ (n * k) / t = t ^ (n * k - 1) := by
      have hnk1 : n * k = (n * k - 1) + 1 := by
        have := Nat.mul_pos hn hk; omega
      conv_lhs => rw [hnk1, pow_succ]
      field_simp [ht0.ne']
    calc (((Nat.choose (N * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ)) *
          ((1 / (k : ℝ)) * t ^ (n * k) * ∑ j : Fin d, (pencilLam hA hB t j) ^ (-((N * k : ℕ) : ℤ))) / t
        = (((Nat.choose (N * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ)) / (k : ℝ) *
          ((t ^ (n * k) / t) * ∑ j : Fin d, (pencilLam hA hB t j) ^ (-((N * k : ℕ) : ℤ))) := by ring
      _ = _ := by rw [htn]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hinner_t,
    MeasureTheory.integral_const_mul]
  ring

private def pencilRHS {d : ℕ} {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (n m : ℕ) (μ : Measure ℝ) (g : ℝ → ℝ) : ℝ :=
  ((n : ℝ) / ((n + m : ℕ) : ℝ)) * ∫ t in Ioi (0 : ℝ),
    (∫ y : ℝ, (∑ j : Fin d,
      ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), g z) ∂μ) / t

private lemma pencilRHS_add {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc 0 ((((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)))ᶜ = 0)
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    pencilRHS hA hB n m μ (fun z => f z + g z) = pencilRHS hA hB n m μ f + pencilRHS hA hB n m μ g := by
  have ha : 0 < specMin hd hA.isHermitian := specMin_pos_of_posDef hd hA
  have hb : 0 < specMin hd hB.isHermitian := specMin_pos_of_posDef hd hB
  have hM0 : 0 ≤ (specMin hd hA.isHermitian)⁻¹ ^ n * (specMin hd hB.isHermitian)⁻¹ ^ m := by positivity
  obtain ⟨Cf, hCf0, hCf⟩ := exists_bound_Icc hM0 hf
  obtain ⟨Cg, hCg0, hCg⟩ := exists_bound_Icc hM0 hg
  have hbf := pencil_rhs_integrable_and_bound hd hA hB hn hm hμ_supp hMono hf hCf0 hCf
  have hbg := pencil_rhs_integrable_and_bound hd hA hB hn hm hμ_supp hMono hg hCg0 hCg
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), (f z + g z)) ∂μ) / t =
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), f z) ∂μ) / t +
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), g z) ∂μ) / t := by
    intro t ht
    have hsum : ∀ y : ℝ,
        (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), (f z + g z)) =
        (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), f z) +
        (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), g z) := by
      intro y
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ =>
        intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    simp_rw [hsum]
    rw [MeasureTheory.integral_add (hbf.1 t ht) (hbg.1 t ht), add_div]
  simp only [pencilRHS]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_add hbf.2.1 hbg.2.1, mul_add]

private lemma pencilRHS_sub {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc 0 ((((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)))ᶜ = 0)
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    pencilRHS hA hB n m μ (fun z => f z - g z) = pencilRHS hA hB n m μ f - pencilRHS hA hB n m μ g := by
  have ha : 0 < specMin hd hA.isHermitian := specMin_pos_of_posDef hd hA
  have hb : 0 < specMin hd hB.isHermitian := specMin_pos_of_posDef hd hB
  have hM0 : 0 ≤ (specMin hd hA.isHermitian)⁻¹ ^ n * (specMin hd hB.isHermitian)⁻¹ ^ m := by positivity
  obtain ⟨Cf, hCf0, hCf⟩ := exists_bound_Icc hM0 hf
  obtain ⟨Cg, hCg0, hCg⟩ := exists_bound_Icc hM0 hg
  have hbf := pencil_rhs_integrable_and_bound hd hA hB hn hm hμ_supp hMono hf hCf0 hCf
  have hbg := pencil_rhs_integrable_and_bound hd hA hB hn hm hμ_supp hMono hg hCg0 hCg
  have hpoint : ∀ t ∈ Ioi (0 : ℝ),
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), (f z - g z)) ∂μ) / t =
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), f z) ∂μ) / t -
      (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), g z) ∂μ) / t := by
    intro t ht
    have hsum : ∀ y : ℝ,
        (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), (f z - g z)) =
        (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), f z) -
        (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), g z) := by
      intro y
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ =>
        intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    simp_rw [hsum]
    rw [MeasureTheory.integral_sub (hbf.1 t ht) (hbg.1 t ht), sub_div]
  simp only [pencilRHS]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpoint,
    MeasureTheory.integral_sub hbf.2.1 hbg.2.1, mul_sub]

private lemma integrableOn_mul_FFun {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (pd : PinchingData A B (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
      (specMin hd hB.isHermitian) (specMax hd hB.isHermitian))
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m) {g : ℝ → ℝ} (hg : Continuous g) :
    IntegrableOn (fun z => g z * FFun pd n m z) (Ioi 0) := by
  have ha : 0 < specMin hd hA.isHermitian := specMin_pos_of_posDef hd hA
  have hb : 0 < specMin hd hB.isHermitian := specMin_pos_of_posDef hd hB
  set M : ℝ := (specMin hd hA.isHermitian)⁻¹ ^ n * (specMin hd hB.isHermitian)⁻¹ ^ m
  have hM_pos : 0 < M := mul_pos (pow_pos (inv_pos.mpr ha) n) (pow_pos (inv_pos.mpr hb) m)
  have hFFun_int : IntegrableOn (FFun pd n m) (Ioi 0) := by
    simpa using (FFun_moment_eq hA hB ha hb pd hn hm (k := 1) le_rfl).1
  obtain ⟨C, _, hC⟩ := exists_bound_Icc hM_pos.le hg
  refine (hFFun_int.const_mul C).mono'
    (hg.measurable.aestronglyMeasurable.mul hFFun_int.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  by_cases hzM : z ≤ M
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FFun_nonneg ha hb pd n m z)]
    exact mul_le_mul_of_nonneg_right (hC z ⟨hz.le, hzM⟩) (FFun_nonneg ha hb pd n m z)
  · push Not at hzM
    rw [FFun_eq_zero_of_gt ha hb pd hm hzM]
    simp

private lemma interval_formula_poly {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (pd : PinchingData A B (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
      (specMin hd hB.isHermitian) (specMax hd hB.isHermitian))
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc 0 ((((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)))ᶜ = 0)
    (hμ_mom : ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂μ =
      ((Nat.choose ((n + m) * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ))
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    (P : ℝ[X]) :
    ∫ z in Ioi (0 : ℝ), P.eval z * FFun pd n m z = pencilRHS hA hB n m μ (fun z => P.eval z) := by
  refine Polynomial.induction_on' P ?_ ?_
  · intro p q hp hq
    have hL : ∫ z in Ioi (0 : ℝ), (p + q).eval z * FFun pd n m z =
        (∫ z in Ioi (0 : ℝ), p.eval z * FFun pd n m z) + ∫ z in Ioi (0 : ℝ), q.eval z * FFun pd n m z := by
      simp_rw [Polynomial.eval_add, add_mul]
      exact MeasureTheory.integral_add (integrableOn_mul_FFun hd hA hB pd hn hm p.continuous)
        (integrableOn_mul_FFun hd hA hB pd hn hm q.continuous)
    have hR : pencilRHS hA hB n m μ (fun z => (p + q).eval z) =
        pencilRHS hA hB n m μ (fun z => p.eval z) + pencilRHS hA hB n m μ (fun z => q.eval z) := by
      simpa only [Polynomial.eval_add] using
        pencilRHS_add hd hA hB hn hm hμ_supp hMono p.continuous q.continuous
    rw [hL, hR, hp, hq]
  · intro r c
    have hL : ∫ z in Ioi (0 : ℝ), (Polynomial.monomial r c).eval z * FFun pd n m z =
        c * ∫ z in Ioi (0 : ℝ), z ^ r * FFun pd n m z := by
      simp_rw [Polynomial.eval_monomial, mul_assoc]
      exact MeasureTheory.integral_const_mul c _
    have hR : pencilRHS hA hB n m μ (fun z => (Polynomial.monomial r c).eval z) =
        c * pencilRHS hA hB n m μ (fun z => z ^ r) := by
      simp only [pencilRHS, Polynomial.eval_monomial]
      have hstep : ∀ t : ℝ,
          (∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), c * z ^ r) ∂μ) / t =
          c * ((∫ y : ℝ, (∑ j : Fin d, ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB t j) ^ (n + m)), z ^ r) ∂μ) / t) := by
        intro t
        simp_rw [intervalIntegral.integral_const_mul, ← Finset.mul_sum, MeasureTheory.integral_const_mul]
        ring
      simp_rw [hstep, MeasureTheory.integral_const_mul]
      ring
    rw [hL, hR, interval_formula_monomial hd hA hB pd hn hm hμ_mom r]
    rfl

private lemma interval_formula {d : ℕ} (hd : 0 < d) {A B : Mat d} (hA : A.PosDef) (hB : B.PosDef)
    (pd : PinchingData A B (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
      (specMin hd hB.isHermitian) (specMax hd hB.isHermitian))
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc 0 ((((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)))ᶜ = 0)
    (hμ_mom : ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂μ =
      ((Nat.choose ((n + m) * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ))
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z = pencilRHS hA hB n m μ φ := by
  let a_min : ℝ := specMin hd hA.isHermitian
  let b_min : ℝ := specMin hd hB.isHermitian
  have ha : 0 < a_min := specMin_pos_of_posDef hd hA
  have hb : 0 < b_min := specMin_pos_of_posDef hd hB
  let M_Y : ℝ := (((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)
  let M : ℝ := a_min⁻¹ ^ n * b_min⁻¹ ^ m
  have hFFun_int : IntegrableOn (FFun pd n m) (Ioi 0) := by
    simpa using (FFun_moment_eq hA hB ha hb pd hn hm (k := 1) le_rfl).1
  let K1 : ℝ := ∫ z in Ioi (0 : ℝ), FFun pd n m z
  let K2 : ℝ := ((n : ℝ) / ((n + m : ℕ) : ℝ)) * ((d : ℝ) * M_Y *
    ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * (t * a_min + b_min) ^ (-((n + m : ℕ) : ℤ)))
  have hK1_nn : 0 ≤ K1 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun z _ => FFun_nonneg ha hb pd n m z
  have hK2_nn : 0 ≤ K2 := by
    have hMY_nn : 0 ≤ M_Y := by
      have : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
      have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      positivity
    refine mul_nonneg (by positivity) (mul_nonneg (by positivity) ?_)
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun t ht => ?_
    exact mul_nonneg (pow_nonneg ht.le _) (zpow_nonneg (add_pos (mul_pos ht ha) hb).le _)
  have hdiff_zero : |(∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z) - pencilRHS hA hB n m μ φ| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have hden_pos : 0 < K1 + K2 + 1 := add_pos_of_nonneg_of_pos (add_nonneg hK1_nn hK2_nn) zero_lt_one
    set ε : ℝ := δ / (K1 + K2 + 1)
    have hε : 0 < ε := div_pos hδ hden_pos
    obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 M φ hφ.continuousOn ε hε
    have hsub_b : ∀ z ∈ Icc 0 M, |φ z - P.eval z| ≤ ε := fun z hz => by
      rw [abs_sub_comm]; exact (hP z hz).le
    have hL_sub : (∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z) -
        (∫ z in Ioi (0 : ℝ), P.eval z * FFun pd n m z) =
        ∫ z in Ioi (0 : ℝ), (φ z - P.eval z) * FFun pd n m z := by
      rw [← MeasureTheory.integral_sub (integrableOn_mul_FFun hd hA hB pd hn hm hφ)
        (integrableOn_mul_FFun hd hA hB pd hn hm P.continuous)]
      congr 1; ext z; ring
    have hR_sub : pencilRHS hA hB n m μ φ - pencilRHS hA hB n m μ (fun z => P.eval z) =
        pencilRHS hA hB n m μ (fun z => φ z - P.eval z) :=
      (pencilRHS_sub hd hA hB hn hm hμ_supp hMono hφ P.continuous).symm
    have hpoly := interval_formula_poly hd hA hB pd hn hm hμ_supp hμ_mom hMono P
    have htri : |(∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z) - pencilRHS hA hB n m μ φ| ≤
        |∫ z in Ioi (0 : ℝ), (φ z - P.eval z) * FFun pd n m z| +
        |pencilRHS hA hB n m μ (fun z => φ z - P.eval z)| := by
      have heq : (∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z) - pencilRHS hA hB n m μ φ =
          ((∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z) - (∫ z in Ioi (0 : ℝ), P.eval z * FFun pd n m z)) -
          (pencilRHS hA hB n m μ φ - pencilRHS hA hB n m μ (fun z => P.eval z)) := by
        rw [hpoly]; ring
      rw [heq, hL_sub, hR_sub]
      exact abs_sub _ _
    have hb1 : |∫ z in Ioi (0 : ℝ), (φ z - P.eval z) * FFun pd n m z| ≤ ε * K1 := by
      calc |∫ z in Ioi (0 : ℝ), (φ z - P.eval z) * FFun pd n m z|
          ≤ ∫ z in Ioi (0 : ℝ), ‖(φ z - P.eval z) * FFun pd n m z‖ :=
            MeasureTheory.norm_integral_le_integral_norm _
        _ ≤ ∫ z in Ioi (0 : ℝ), ε * FFun pd n m z := by
            refine MeasureTheory.integral_mono_ae
              (integrableOn_mul_FFun hd hA hB pd hn hm (hφ.sub P.continuous)).norm
              (hFFun_int.const_mul ε) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
            by_cases hzM : z ≤ M
            · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FFun_nonneg ha hb pd n m z)]
              exact mul_le_mul_of_nonneg_right (hsub_b z ⟨hz.le, hzM⟩) (FFun_nonneg ha hb pd n m z)
            · push Not at hzM
              rw [FFun_eq_zero_of_gt ha hb pd hm hzM]
              simp
        _ = ε * K1 := MeasureTheory.integral_const_mul _ _
    have hb2_raw := (pencil_rhs_integrable_and_bound hd hA hB hn hm hμ_supp hMono
      (hφ.sub P.continuous) hε.le hsub_b).2.2
    have hb2 : |pencilRHS hA hB n m μ (fun z => φ z - P.eval z)| ≤ ε * K2 := by
      simp only [pencilRHS, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) / ((n + m : ℕ) : ℝ))]
      calc ((n : ℝ) / ((n + m : ℕ) : ℝ)) * _
          ≤ ((n : ℝ) / ((n + m : ℕ) : ℝ)) * (ε * (d : ℝ) * M_Y *
              ∫ t in Ioi (0 : ℝ), t ^ (n - 1) * (t * a_min + b_min) ^ (-((n + m : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left hb2_raw (by positivity)
        _ = ε * K2 := by simp only [K2]; ring
    calc |(∫ z in Ioi (0 : ℝ), φ z * FFun pd n m z) - pencilRHS hA hB n m μ φ|
        ≤ ε * K1 + ε * K2 := le_trans htri (add_le_add hb1 hb2)
      _ = ε * (K1 + K2) := (mul_add ε K1 K2).symm
      _ ≤ ε * (K1 + K2 + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
      _ = δ := div_mul_cancel₀ δ hden_pos.ne'
      _ = 0 + δ := (zero_add δ).symm
  exact sub_eq_zero.mp (abs_eq_zero.mp hdiff_zero)

private lemma LNeg_anti_B {d : ℕ} (hd : 0 < d) {A B₁ B₂ : Mat d}
    (hA : A.PosDef) (hB₁ : B₁.PosDef) (hB₂ : B₂.PosDef) (hle : (B₂ - B₁).PosSemidef)
    (pd₁ : PinchingData A B₁ (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
      (specMin hd hB₁.isHermitian) (specMax hd hB₁.isHermitian))
    (pd₂ : PinchingData A B₂ (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
      (specMin hd hB₂.isHermitian) (specMax hd hB₂.isHermitian))
    {n m : ℕ} (hn : 0 < n) (hm : 2 ≤ m)
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ_supp : μ (Icc 0 ((((n + m : ℕ) : ℝ) ^ (n + m)) / ((n : ℝ) ^ n * (m : ℝ) ^ m)))ᶜ = 0)
    (hμ_mom : ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂μ =
      ((Nat.choose ((n + m) * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ))
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j)
    {r : ℝ} (hr : 0 < r) :
    LNeg pd₂ ((n : ℝ) / (m : ℝ)) r ≤ LNeg pd₁ ((n : ℝ) / (m : ℝ)) r := by
  set N : ℕ := n + m
  have ha : 0 < specMin hd hA.isHermitian := specMin_pos_of_posDef hd hA
  have hb1 : 0 < specMin hd hB₁.isHermitian := specMin_pos_of_posDef hd hB₁
  have hb2 : 0 < specMin hd hB₂.isHermitian := specMin_pos_of_posDef hd hB₂
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  -- First show FFun pd₂ n m z0 ≤ FFun pd₁ n m z0 for all z0 > 0
  have hF_le : ∀ z0 : ℝ, 0 < z0 → FFun pd₂ n m z0 ≤ FFun pd₁ n m z0 := by
    intro z0 hz0
    by_contra hlt
    push Not at hlt
    set g : ℝ → ℝ := fun z => FFun pd₁ n m z - FFun pd₂ n m z
    have hg_cont : ContinuousAt g z0 :=
      ((continuousOn_FFun ha hb1 pd₁ hm).sub (continuousOn_FFun ha hb2 pd₂ hm)).continuousAt
        (Ioi_mem_nhds hz0)
    have hgz0 : g z0 < 0 := sub_neg.mpr hlt
    have hnhds : ∀ᶠ z in 𝓝 z0, g z < g z0 / 2 :=
      hg_cont.eventually (Iio_mem_nhds (by linarith))
    rw [Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ₀, hδ₀, hball⟩ := hnhds
    set δ : ℝ := min (δ₀ / 2) (z0 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by positivity)
    set φ : ℝ → ℝ := fun z => max 0 (1 - |z - z0| / δ)
    have hφ_cont : Continuous φ :=
      continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
    have hφ_nn : ∀ z : ℝ, 0 ≤ φ z := fun z => le_max_left 0 _
    have hφ_le1 : ∀ z : ℝ, |φ z| ≤ 1 := fun z => by
      rw [abs_of_nonneg (hφ_nn z)]
      exact max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (z - z0)) hδ.le])
    have h1 := interval_formula hd hA hB₁ pd₁ hn hm hμ_supp hμ_mom hMono φ hφ_cont
    have h2 := interval_formula hd hA hB₂ pd₂ hn hm hμ_supp hμ_mom hMono φ hφ_cont
    have hb_rhs1 := pencil_rhs_integrable_and_bound hd hA hB₁ hn hm hμ_supp hMono hφ_cont zero_le_one
      (fun z _ => hφ_le1 z)
    have hb_rhs2 := pencil_rhs_integrable_and_bound hd hA hB₂ hn hm hμ_supp hMono hφ_cont zero_le_one
      (fun z _ => hφ_le1 z)
    have hR_le : pencilRHS hA hB₂ n m μ φ ≤ pencilRHS hA hB₁ n m μ φ := by
      simp only [pencilRHS]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine MeasureTheory.setIntegral_mono_on hb_rhs2.2.1 hb_rhs1.2.1 measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := ht
      refine div_le_div_of_nonneg_right ?_ ht0.le
      refine MeasureTheory.integral_mono_ae (hb_rhs2.1 t ht0) (hb_rhs1.1 t ht0) ?_
      filter_upwards [ae_mem_of_compl_zero hμ_supp] with y hy
      refine Finset.sum_le_sum fun j _ => ?_
      have hdiff_t : (t • A + B₂) - (t • A + B₁) = B₂ - B₁ := by abel
      have hlam_le : pencilLam hA hB₁ t j ≤ pencilLam hA hB₂ t j := by
        rw [pencilLam_eq hA hB₁ ht0 j, pencilLam_eq hA hB₂ ht0 j]
        exact hMono (linear_comb_posDef hA hB₁ ht0).isHermitian (linear_comb_posDef hA hB₂ ht0).isHermitian
          (by rwa [hdiff_t]) j
      have hlam1_pos : 0 < pencilLam hA hB₁ t j := by
        rw [pencilLam_eq hA hB₁ ht0 j]
        exact lt_of_lt_of_le (add_pos (mul_pos ht0 ha) hb1) (pencil_eigenvalue_lower hd hA hB₁ ht0 j)
      have hx_le : y * t ^ n / (pencilLam hA hB₂ t j) ^ N ≤ y * t ^ n / (pencilLam hA hB₁ t j) ^ N :=
        div_le_div_of_nonneg_left (mul_nonneg hy.1 (pow_nonneg ht0.le n)) (pow_pos hlam1_pos N)
          (pow_le_pow_left₀ hlam1_pos.le hlam_le N)
      have hsplit_int : ∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB₁ t j) ^ N), φ z =
          (∫ z in (0 : ℝ)..(y * t ^ n / (pencilLam hA hB₂ t j) ^ N), φ z) +
          ∫ z in (y * t ^ n / (pencilLam hA hB₂ t j) ^ N)..(y * t ^ n / (pencilLam hA hB₁ t j) ^ N), φ z :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hφ_cont.intervalIntegrable _ _) (hφ_cont.intervalIntegrable _ _)).symm
      have hpiece_nn : 0 ≤ ∫ z in (y * t ^ n / (pencilLam hA hB₂ t j) ^ N)..(y * t ^ n / (pencilLam hA hB₁ t j) ^ N), φ z :=
        intervalIntegral.integral_nonneg hx_le fun z _ => hφ_nn z
      linarith
    have hint_prod : ∀ {B' : Mat d} (hB' : B'.PosDef) (hb' : 0 < specMin hd hB'.isHermitian)
        (pd' : PinchingData A B' (specMin hd hA.isHermitian) (specMax hd hA.isHermitian)
          (specMin hd hB'.isHermitian) (specMax hd hB'.isHermitian)),
        IntegrableOn (fun z => φ z * FFun pd' n m z) (Ioi 0) := by
      intro B' hB' hb' pd'
      have hF' : IntegrableOn (FFun pd' n m) (Ioi 0) := by
        simpa using (FFun_moment_eq hA hB' ha hb' pd' hn hm (k := 1) le_rfl).1
      refine hF'.mono' (hφ_cont.measurable.aestronglyMeasurable.mul hF'.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (FFun_nonneg ha hb' pd' n m z)]
      exact le_trans (mul_le_mul_of_nonneg_right (hφ_le1 z) (FFun_nonneg ha hb' pd' n m z)) (one_mul _).le
    have hL_nonneg : 0 ≤ ∫ z in Ioi (0 : ℝ), φ z * g z := by
      have hsub_int : ∫ z in Ioi (0 : ℝ), φ z * g z =
          (∫ z in Ioi (0 : ℝ), φ z * FFun pd₁ n m z) - ∫ z in Ioi (0 : ℝ), φ z * FFun pd₂ n m z := by
        rw [← MeasureTheory.integral_sub (hint_prod hB₁ hb1 pd₁) (hint_prod hB₂ hb2 pd₂)]
        congr 1; ext z; simp only [g]; ring
      rw [hsub_int, h1, h2]
      linarith
    have hL_neg : ∫ z in Ioi (0 : ℝ), φ z * g z < 0 := by
      have hφg_le0 : ∀ z ∈ Ioi (0 : ℝ), φ z * g z ≤ 0 := by
        intro z _
        by_cases hdist : |z - z0| < δ
        · have hdist0 : dist z z0 < δ₀ := by
            rw [Real.dist_eq]
            have : δ ≤ δ₀ / 2 := min_le_left _ _
            linarith
          have hgz : g z < 0 := lt_trans (hball hdist0) (by linarith)
          exact mul_nonpos_of_nonneg_of_nonpos (hφ_nn z) hgz.le
        · push Not at hdist
          have hφ0 : φ z = 0 := by
            simp only [φ]
            have : 1 ≤ |z - z0| / δ := (one_le_div hδ).mpr hdist
            exact max_eq_left (by linarith)
          rw [hφ0, zero_mul]
      have hsub_I : Icc (z0 - δ / 2) (z0 + δ / 2) ⊆ Ioi (0 : ℝ) := by
        intro z hz
        have hδz : δ ≤ z0 / 2 := min_le_right _ _
        have hpos_lo : (0 : ℝ) < z0 - δ / 2 := by linarith
        exact lt_of_lt_of_le hpos_lo hz.1
      have hφg_int : IntegrableOn (fun z => φ z * g z) (Ioi 0) := by
        have hEq : (fun z => φ z * g z) = fun z => φ z * FFun pd₁ n m z - φ z * FFun pd₂ n m z := by
          ext z; simp only [g]; ring
        rw [hEq]
        exact (hint_prod hB₁ hb1 pd₁).sub (hint_prod hB₂ hb2 pd₂)
      have hsplit : ∫ z in Ioi (0 : ℝ), φ z * g z =
          (∫ z in Icc (z0 - δ / 2) (z0 + δ / 2), φ z * g z) +
          ∫ z in Ioi (0 : ℝ) \ Icc (z0 - δ / 2) (z0 + δ / 2), φ z * g z := by
        rw [← MeasureTheory.setIntegral_union disjoint_sdiff_self_right
          (measurableSet_Ioi.diff measurableSet_Icc) (hφg_int.mono_set hsub_I)
          (hφg_int.mono_set sdiff_subset), Set.union_sdiff_cancel hsub_I]
      have hrest_le : ∫ z in Ioi (0 : ℝ) \ Icc (z0 - δ / 2) (z0 + δ / 2), φ z * g z ≤ 0 :=
        MeasureTheory.setIntegral_nonpos (measurableSet_Ioi.diff measurableSet_Icc)
          (fun z hz => hφg_le0 z hz.1)
      have hbox_lt : ∫ z in Icc (z0 - δ / 2) (z0 + δ / 2), φ z * g z < 0 := by
        have hupper : ∀ z ∈ Icc (z0 - δ / 2) (z0 + δ / 2), φ z * g z ≤ (1 / 2) * (g z0 / 2) := by
          intro z hz
          have habs : |z - z0| ≤ δ / 2 := abs_sub_le_iff.mpr ⟨by linarith [hz.2], by linarith [hz.1]⟩
          have hφ_ge : 1 / 2 ≤ φ z := by
            simp only [φ]
            refine le_trans ?_ (le_max_right 0 _)
            have hdiv : |z - z0| / δ ≤ 1 / 2 := (div_le_iff₀ hδ).mpr (by linarith)
            linarith
          have hdist0 : dist z z0 < δ₀ := by
            rw [Real.dist_eq]
            have : δ ≤ δ₀ / 2 := min_le_left _ _
            linarith
          have hgz : g z < g z0 / 2 := hball hdist0
          calc φ z * g z ≤ φ z * (g z0 / 2) := mul_le_mul_of_nonneg_left hgz.le (hφ_nn z)
            _ ≤ (1 / 2) * (g z0 / 2) := mul_le_mul_of_nonpos_right hφ_ge (by linarith)
        have hbox_le : ∫ z in Icc (z0 - δ / 2) (z0 + δ / 2), φ z * g z ≤
            ∫ _z in Icc (z0 - δ / 2) (z0 + δ / 2), ((1 / 2) * (g z0 / 2)) :=
          MeasureTheory.setIntegral_mono_on (hφg_int.mono_set hsub_I)
            (integrableOn_const (by simp [Real.volume_Icc])) measurableSet_Icc hupper
        have hconst_val : ∫ _z in Icc (z0 - δ / 2) (z0 + δ / 2), ((1 / 2) * (g z0 / 2)) =
            δ * ((1 / 2) * (g z0 / 2)) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc]
          have hlen : (z0 + δ / 2) - (z0 - δ / 2) = δ := by ring
          rw [hlen, ENNReal.toReal_ofReal hδ.le]
        rw [hconst_val] at hbox_le
        have hneg : δ * ((1 / 2) * (g z0 / 2)) < 0 := mul_neg_of_pos_of_neg hδ (by linarith)
        exact lt_of_le_of_lt hbox_le hneg
      linarith
    linarith
  set z0 : ℝ := r ^ (-(m : ℝ))
  have hz0 : 0 < z0 := Real.rpow_pos_of_pos hr _
  have hr_eq : z0 ^ (-(1 : ℝ) / (m : ℝ)) = r := by
    simp only [z0, ← Real.rpow_mul hr.le]
    have he : -(m : ℝ) * (-(1 : ℝ) / (m : ℝ)) = 1 := by field_simp [hm0.ne']
    rw [he, Real.rpow_one]
  have hF := hF_le z0 hz0
  simpa only [FFun, hz0, ite_true, hr_eq] using hF

/-! ### Part 6: Truncation at threshold `r` and integration of `r^{m-1} δ_p(r)` -/

theorem evenly_spread_le_wordAvg
    {d : ℕ} (hd : 0 < d) (A B : Mat d) (hA : A.PosDef) (hB : B.PosDef)
    (n m : ℕ) (hn : 0 < n) (hm : 2 ≤ m)
    (hPinch : ∀ (M₁ M₂ : Mat d) (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      Nonempty (PinchingData M₁ M₂ (specMin hd h₁) (specMax hd h₁) (specMin hd h₂) (specMax hd h₂)))
    (hRaney :
      let N := n + m
      let M_Y : ℝ := ((N : ℝ) ^ N) / ((n : ℝ) ^ n * (m : ℝ) ^ m)
      ∃ μ : MeasureTheory.Measure ℝ,
        MeasureTheory.IsProbabilityMeasure μ ∧
        μ (Set.Icc 0 M_Y)ᶜ = 0 ∧
        ∀ k : ℕ, ∫ y : ℝ, y ^ k ∂μ =
          ((Nat.choose (N * k) (n * k) : ℕ) : ℝ) / ((m * k + 1 : ℕ) : ℝ))
    (hMono : ∀ {M₁ M₂ : Mat d} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      (M₂ - M₁).PosSemidef → ∀ j : Fin d, sortedEigenvalues h₁ j ≤ sortedEigenvalues h₂ j) :
    let p : ℝ := (n : ℝ) / (m : ℝ)
    let C : Mat d := matPow A (p / 2) * B * matPow A (p / 2)
    (C ^ m).trace.re ≤ (wordAvg n m A B).re := by
  intro p C
  obtain ⟨μ, hμ_prob, hμ_supp, hμ_mom⟩ := hRaney
  have : IsProbabilityMeasure μ := hμ_prob
  obtain ⟨pd⟩ := hPinch A B hA.isHermitian hB.isHermitian
  set a_min := specMin hd hA.isHermitian
  set a_max := specMax hd hA.isHermitian
  set b_min := specMin hd hB.isHermitian
  set b_max := specMax hd hB.isHermitian
  have ha : 0 < a_min := specMin_pos_of_posDef hd hA
  have hb : 0 < b_min := specMin_pos_of_posDef hd hB
  have hC : C.PosDef := conjugate_posDef hB (matPow_posDef hA (p / 2))
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hdelta_nonneg : ∀ r : ℝ, 0 < r →
      0 ≤ LPos pd p r - ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r) := by
    intro r hr
    set C_r : Mat d := cfc (fun x : ℝ => min x r) C
    have hC_r : C_r.PosDef := cfc_posDef_of_pos hC.isHermitian (fun x => min x r)
      (fun i => lt_min (hC.eigenvalues_pos i) hr)
    set B_r : Mat d := matPow A (-(p / 2)) * C_r * matPow A (-(p / 2))
    have hB_r : B_r.PosDef := conjugate_posDef hC_r (matPow_posDef hA (-(p / 2)))
    have hC_sub : (C - C_r).PosSemidef := by
      have hEq : C - C_r = cfc (fun x : ℝ => x) C - cfc (fun x : ℝ => min x r) C := by
        rw [cfc_id_eq hC.isHermitian]
      rw [hEq]
      exact cfc_sub_posSemidef_of_le hC.isHermitian _ _ (fun i => min_le_left _ _)
    have hB_sub : (B - B_r).PosSemidef := by
      have hBack : matPow A (-(p / 2)) * C * matPow A (-(p / 2)) = B := by
        calc matPow A (-(p / 2)) * (matPow A (p / 2) * B * matPow A (p / 2)) * matPow A (-(p / 2))
            = (matPow A (-(p / 2)) * matPow A (p / 2)) * B *
              (matPow A (p / 2) * matPow A (-(p / 2))) := by simp only [Matrix.mul_assoc]
          _ = matPow A 0 * B * matPow A 0 := by
              rw [matPow_mul_matPow hA, matPow_mul_matPow hA, neg_add_cancel, add_neg_cancel]
          _ = B := by rw [matPow_zero hA, Matrix.one_mul, Matrix.mul_one]
      have hEq : B - B_r = matPow A (-(p / 2)) * (C - C_r) * matPow A (-(p / 2)) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, hBack]
      rw [hEq]
      exact conjugate_posSemidef hC_sub (matPow_isHermitian hA (-(p / 2)))
    have hConj_r : matPow A (p / 2) * B_r * matPow A (p / 2) = C_r := by
      calc matPow A (p / 2) * (matPow A (-(p / 2)) * C_r * matPow A (-(p / 2))) * matPow A (p / 2)
          = (matPow A (p / 2) * matPow A (-(p / 2))) * C_r *
            (matPow A (-(p / 2)) * matPow A (p / 2)) := by simp only [Matrix.mul_assoc]
        _ = matPow A 0 * C_r * matPow A 0 := by
            rw [matPow_mul_matPow hA, matPow_mul_matPow hA, add_neg_cancel, neg_add_cancel]
        _ = C_r := by rw [matPow_zero hA, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨pd_r⟩ := hPinch A B_r hA.isHermitian hB_r.isHermitian
    have hbr_pos : 0 < specMin hd hB_r.isHermitian := specMin_pos_of_posDef hd hB_r
    have hexact_B := LNeg_add_LPos_eq hA hB ha hb pd p hr
    have hexact_Br := LNeg_add_LPos_eq hA hB_r ha hbr_pos pd_r p hr
    have hpsi_Cr : ∑ i : Fin d,
        psi ((conjugate_posDef hB_r (matPow_posDef hA (p / 2))).isHermitian.eigenvalues i / r) =
        ∑ i : Fin d, psiNeg (hC.isHermitian.eigenvalues i / r) := by
      have h1 : (cfc (fun x : ℝ => psi (x / r)) (matPow A (p / 2) * B_r * matPow A (p / 2))).trace.re =
          ∑ i : Fin d, psi ((conjugate_posDef hB_r (matPow_posDef hA (p / 2))).isHermitian.eigenvalues i / r) :=
        trace_cfc_re (conjugate_posDef hB_r (matPow_posDef hA (p / 2))).isHermitian (fun x => psi (x / r))
      rw [← h1, hConj_r]
      change (cfc (fun x : ℝ => psi (x / r)) (cfc (fun x : ℝ => min x r) C)).trace.re = _
      rw [cfc_comp_herm hC.isHermitian, trace_cfc_re hC.isHermitian]
      refine Finset.sum_congr rfl fun i _ => psi_min_div_eq_psiNeg hr
    have hsplit_C : ∑ i : Fin d, psi (hC.isHermitian.eigenvalues i / r) =
        (∑ i : Fin d, psiNeg (hC.isHermitian.eigenvalues i / r)) +
        ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => (psiNeg_add_psiPos _).symm
    have hmono_L : LNeg pd p r ≤ LNeg pd_r p r :=
      LNeg_anti_B hd hA hB_r hB hB_sub pd_r pd hn hm hμ_supp hμ_mom hMono hr
    have hLpos_r : 0 ≤ LPos pd_r p r := LPos_nonneg ha hbr_pos pd_r p hr
    linarith [hexact_B, hexact_Br, hpsi_Cr, hsplit_C]
  set R : ℝ := max (a_max ^ p * b_max) (specMax hd hC.isHermitian) + 1
  have ha_max_pos : 0 < a_max := lt_of_lt_of_le ha (by
    have := specMin_le_eigenvalues hd hA.isHermitian ⟨0, hd⟩
    have := eigenvalues_le_specMax hd hA.isHermitian ⟨0, hd⟩
    linarith)
  have hb_max_pos : 0 < b_max := lt_of_lt_of_le hb (by
    have := specMin_le_eigenvalues hd hB.isHermitian ⟨0, hd⟩
    have := eigenvalues_le_specMax hd hB.isHermitian ⟨0, hd⟩
    linarith)
  have hR_pos : 0 < R := by
    have : 0 < a_max ^ p * b_max := mul_pos (Real.rpow_pos_of_pos ha_max_pos p) hb_max_pos
    linarith [le_max_left (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
  have hC_int : IntegrableOn (fun r : ℝ => r ^ (m - 1) * ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r))
      (Ioc 0 R) := by
    have hEq : (fun r : ℝ => r ^ (m - 1) * ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r)) =
        fun r : ℝ => ∑ i : Fin d, r ^ (m - 1) * psiPos (hC.isHermitian.eigenvalues i / r) := by
      ext r; rw [Finset.mul_sum]
    rw [hEq]
    refine integrable_sum' Finset.univ fun i _ => ?_
    have hci_le : hC.isHermitian.eigenvalues i ≤ R := by
      have h1 := eigenvalues_le_specMax hd hC.isHermitian i
      linarith [le_max_right (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
    exact (integral_psiPos_moment (hC.eigenvalues_pos i) hci_le hm).1
  have hC_val : ∫ r in Ioc (0 : ℝ) R, r ^ (m - 1) * ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r) =
      (C ^ m).trace.re / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
    have hEq : (fun r : ℝ => r ^ (m - 1) * ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r)) =
        fun r : ℝ => ∑ i : Fin d, r ^ (m - 1) * psiPos (hC.isHermitian.eigenvalues i / r) := by
      ext r; rw [Finset.mul_sum]
    rw [hEq, MeasureTheory.integral_finsetSum Finset.univ fun i _ => by
      have hci_le : hC.isHermitian.eigenvalues i ≤ R := by
        have h1 := eigenvalues_le_specMax hd hC.isHermitian i
        linarith [le_max_right (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
      exact (integral_psiPos_moment (hC.eigenvalues_pos i) hci_le hm).1]
    rw [trace_pow_re hC.isHermitian m, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hci_le : hC.isHermitian.eigenvalues i ≤ R := by
      have h1 := eigenvalues_le_specMax hd hC.isHermitian i
      linarith [le_max_right (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
    exact (integral_psiPos_moment (hC.eigenvalues_pos i) hci_le hm).2
  have hLpos_sum_int : ∀ i : Fin d,
      IntegrableOn (fun r : ℝ => r ^ (m - 1) * psiPos ((pd.a_vec i) ^ p * pd.d_vec i / r)) (Ioc 0 R) := by
    intro i
    have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
    have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
    have hle_R : (pd.a_vec i) ^ p * pd.d_vec i ≤ R := by
      have hp_nn : 0 ≤ p := by positivity
      have h1 : (pd.a_vec i) ^ p ≤ a_max ^ p := Real.rpow_le_rpow hai.le (pd.ha_bounds i).2 hp_nn
      have h2 : (pd.a_vec i) ^ p * pd.d_vec i ≤ a_max ^ p * b_max :=
        mul_le_mul h1 (pd.hd_bounds i).2 hdi.le (Real.rpow_nonneg ha_max_pos.le p)
      linarith [le_max_left (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
    exact (integral_psiPos_moment (mul_pos (Real.rpow_pos_of_pos hai p) hdi) hle_R hm).1
  set G_up : ℝ × (ℝ × ℝ) → ℝ := fun u =>
    if u.1 < u.2.1 ^ p * u.2.2 then u.1 ^ (m - 1) * (u.2.2 ^ (-2 : ℤ) * pd.k u.2) else 0
  have hGup_int : Integrable G_up ((volume.restrict (Ioc 0 R)).prod volume) := by
    have hdom_r : Integrable (fun _ : ℝ => R ^ (m - 1)) (volume.restrict (Ioc 0 R)) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    have hdom_q : Integrable (fun q : ℝ × ℝ => q.2 ^ (-2 : ℤ) * pd.k q) volume :=
      integrable_b_inv_sq_k hb pd
    have hdom := Integrable.mul_prod hdom_r hdom_q
    have hmeas : AEStronglyMeasurable G_up ((volume.restrict (Ioc 0 R)).prod volume) := by
      have hm_set : MeasurableSet {u : ℝ × (ℝ × ℝ) | u.1 < u.2.1 ^ p * u.2.2} :=
        measurableSet_lt measurable_fst
          (((measurable_fst.comp measurable_snd).pow_const p).mul (measurable_snd.comp measurable_snd))
      have hEq : G_up = ({u : ℝ × (ℝ × ℝ) | u.1 < u.2.1 ^ p * u.2.2}).indicator
          (fun u => u.1 ^ (m - 1) * (u.2.2 ^ (-2 : ℤ) * pd.k u.2)) := by
        ext u; simp [G_up, Set.indicator]
      rw [hEq]
      exact (((continuous_pow (m - 1)).measurable.comp measurable_fst).aestronglyMeasurable.mul
        hdom_q.aestronglyMeasurable.comp_snd).indicator hm_set
    refine hdom.mono' hmeas ?_
    have hae_u : ∀ᵐ u : ℝ × (ℝ × ℝ) ∂((volume.restrict (Ioc 0 R)).prod volume), u.1 ∈ Ioc 0 R :=
      (Measure.quasiMeasurePreserving_fst (μ := volume.restrict (Ioc 0 R)) (ν := volume)).ae
        (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae_u] with u hu
    by_cases hK : u.2 ∈ Icc a_min a_max ×ˢ Icc b_min b_max
    · have hq2 : 0 < u.2.2 := lt_of_lt_of_le hb hK.2.1
      have hnn : 0 ≤ u.2.2 ^ (-2 : ℤ) * pd.k u.2 := mul_nonneg (zpow_nonneg hq2.le _) (pd.hk_nonneg u.2)
      simp only [G_up]
      split_ifs
      · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hu.1.le _), abs_of_nonneg hnn]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hu.1.le hu.2 _) hnn
      · simpa using mul_nonneg (pow_nonneg hR_pos.le _) hnn
    · simp [G_up, pd.hk_support u.2 hK]
  have hLpos_meas_int : IntegrableOn (fun r : ℝ =>
      r ^ (m - 1) * ∫ q : ℝ × ℝ, (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0)) (Ioc 0 R) := by
    refine hGup_int.integral_prod_left.congr (Filter.Eventually.of_forall fun r => ?_)
    dsimp only
    rw [← MeasureTheory.integral_const_mul]
    congr 1; ext q; simp only [G_up]; split_ifs <;> ring
  have hLpos_int : IntegrableOn (fun r : ℝ => r ^ (m - 1) * LPos pd p r) (Ioc 0 R) := by
    have hEq : (fun r : ℝ => r ^ (m - 1) * LPos pd p r) =
        fun r : ℝ => (∑ i : Fin d, r ^ (m - 1) * psiPos ((pd.a_vec i) ^ p * pd.d_vec i / r)) +
          r ^ (m - 1) * ∫ q : ℝ × ℝ, (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0) := by
      ext r; simp only [LPos, mul_add, Finset.mul_sum]
    rw [hEq]
    exact (integrable_sum' Finset.univ (fun i _ => hLpos_sum_int i)).add hLpos_meas_int
  have hLpos_val : ∫ r in Ioc (0 : ℝ) R, r ^ (m - 1) * LPos pd p r =
      (wordAvg n m A B).re / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
    have hEq : (fun r : ℝ => r ^ (m - 1) * LPos pd p r) =
        fun r : ℝ => (∑ i : Fin d, r ^ (m - 1) * psiPos ((pd.a_vec i) ^ p * pd.d_vec i / r)) +
          r ^ (m - 1) * ∫ q : ℝ × ℝ, (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0) := by
      ext r; simp only [LPos, mul_add, Finset.mul_sum]
    rw [hEq, MeasureTheory.integral_add (integrable_sum' Finset.univ (fun i _ => hLpos_sum_int i))
      hLpos_meas_int, MeasureTheory.integral_finsetSum Finset.univ (fun i _ => hLpos_sum_int i)]
    have hpart1 : ∑ i : Fin d, ∫ r in Ioc (0 : ℝ) R, r ^ (m - 1) * psiPos ((pd.a_vec i) ^ p * pd.d_vec i / r) =
        (∑ i : Fin d, (pd.a_vec i) ^ n * (pd.d_vec i) ^ m) / ((m : ℝ) ^ 2 * ((m : ℝ) - 1)) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hai : 0 < pd.a_vec i := lt_of_lt_of_le ha (pd.ha_bounds i).1
      have hdi : 0 < pd.d_vec i := lt_of_lt_of_le hb (pd.hd_bounds i).1
      have hle_R : (pd.a_vec i) ^ p * pd.d_vec i ≤ R := by
        have hp_nn : 0 ≤ p := by positivity
        have h1 : (pd.a_vec i) ^ p ≤ a_max ^ p := Real.rpow_le_rpow hai.le (pd.ha_bounds i).2 hp_nn
        have h2 : (pd.a_vec i) ^ p * pd.d_vec i ≤ a_max ^ p * b_max :=
          mul_le_mul h1 (pd.hd_bounds i).2 hdi.le (Real.rpow_nonneg ha_max_pos.le p)
        linarith [le_max_left (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
      rw [(integral_psiPos_moment (mul_pos (Real.rpow_pos_of_pos hai p) hdi) hle_R hm).2]
      congr 1
      rw [mul_pow, ← Real.rpow_natCast ((pd.a_vec i) ^ p) m, ← Real.rpow_mul hai.le]
      have hpm : p * (m : ℝ) = (n : ℝ) := by simp only [p]; field_simp [hm0.ne']
      rw [hpm, Real.rpow_natCast]
    have hpart2 : ∫ r in Ioc (0 : ℝ) R,
        r ^ (m - 1) * ∫ q : ℝ × ℝ, (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0) =
        (1 / (m : ℝ)) * ∫ q : ℝ × ℝ, q.1 ^ n * q.2 ^ (m - 2) * pd.k q := by
      have heq_G : ∫ r in Ioc (0 : ℝ) R,
          r ^ (m - 1) * ∫ q : ℝ × ℝ, (if r < q.1 ^ p * q.2 then q.2 ^ (-2 : ℤ) * pd.k q else 0) =
          ∫ r in Ioc (0 : ℝ) R, ∫ q : ℝ × ℝ, G_up (r, q) := by
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun r _ => ?_
        rw [← MeasureTheory.integral_const_mul]
        congr 1; ext q; simp only [G_up]; split_ifs <;> ring
      rw [heq_G, MeasureTheory.integral_integral_swap hGup_int, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      dsimp only
      by_cases hK : q ∈ Icc a_min a_max ×ˢ Icc b_min b_max
      · have hq1 : 0 < q.1 := lt_of_lt_of_le ha hK.1.1
        have hq2 : 0 < q.2 := lt_of_lt_of_le hb hK.2.1
        set x : ℝ := q.1 ^ p * q.2
        have hx : 0 < x := mul_pos (Real.rpow_pos_of_pos hq1 p) hq2
        have hxR : x ≤ R := by
          have hp_nn : 0 ≤ p := by positivity
          have h1 : q.1 ^ p ≤ a_max ^ p := Real.rpow_le_rpow hq1.le hK.1.2 hp_nn
          have h2 : x ≤ a_max ^ p * b_max :=
            mul_le_mul h1 hK.2.2 hq2.le (Real.rpow_nonneg ha_max_pos.le p)
          linarith [le_max_left (a_max ^ p * b_max) (specMax hd hC.isHermitian)]
        have hsplit : Ioc (0 : ℝ) R = Ioc 0 x ∪ Ioc x R := (Set.Ioc_union_Ioc_eq_Ioc hx.le hxR).symm
        have hint_a : IntegrableOn (fun r : ℝ => G_up (r, q)) (Ioc 0 x) := by
          have hc_int : IntegrableOn (fun r : ℝ => r ^ (m - 1) * (q.2 ^ (-2 : ℤ) * pd.k q)) (Ioc 0 x) :=
            ((continuous_pow (m - 1)).mul continuous_const).integrableOn_Ioc
          refine hc_int.congr_fun_ae ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc,
            ae_restrict_of_ae (ae_not_mem_of_measure_zero (Real.volume_singleton (a := x)))] with r hr hne
          simp [G_up, x, lt_of_le_of_ne hr.2 hne]
        have hint_b : IntegrableOn (fun r : ℝ => G_up (r, q)) (Ioc x R) :=
          integrableOn_zero.congr_fun (fun r hr => by simp [G_up, x, not_lt.mpr hr.1.le]) measurableSet_Ioc
        rw [hsplit, MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
          measurableSet_Ioc hint_a hint_b]
        have hzero_b : ∫ r in Ioc x R, G_up (r, q) = 0 :=
          MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun r hr => by
            simp [G_up, x, not_lt.mpr hr.1.le]
        rw [hzero_b, add_zero, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        have hcongr : ∫ r in Ioo (0 : ℝ) x, G_up (r, q) =
            ∫ r in Ioo (0 : ℝ) x, r ^ (m - 1) * (q.2 ^ (-2 : ℤ) * pd.k q) :=
          MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun r hr => by simp [G_up, x, hr.2]
        rw [hcongr, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_mul_const, integral_pow]
        have hm_eq : m - 1 + 1 = m := by omega
        have hm_eq_r : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hm_eq
        rw [hm_eq, hm_eq_r, zero_pow (by omega : m ≠ 0), sub_zero]
        have hxm : x ^ m * q.2 ^ (-2 : ℤ) = q.1 ^ n * q.2 ^ (m - 2) := by
          simp only [x, mul_pow, ← Real.rpow_natCast (q.1 ^ p) m, ← Real.rpow_mul hq1.le]
          have hpm : p * (m : ℝ) = (n : ℝ) := by simp only [p]; field_simp [hm0.ne']
          rw [hpm, Real.rpow_natCast, mul_assoc]
          congr 1
          have hm2 : m = (m - 2) + 2 := by omega
          conv_lhs => rw [hm2, pow_add, zpow_neg, zpow_two, ← sq]
          field_simp [hq2.ne']
        calc (x ^ m / (m : ℝ)) * (q.2 ^ (-2 : ℤ) * pd.k q)
            = (1 / (m : ℝ)) * ((x ^ m * q.2 ^ (-2 : ℤ)) * pd.k q) := by ring
          _ = (1 / (m : ℝ)) * (q.1 ^ n * q.2 ^ (m - 2) * pd.k q) := by rw [hxm]
      · simp [G_up, pd.hk_support q hK]
    rw [hpart1, hpart2, wordAvg_re_eq_pinch hA.isHermitian hB.isHermitian pd n m hm]
    field_simp [hm0.ne', hm1.ne']
  have hnonneg_int : 0 ≤ ∫ r in Ioc (0 : ℝ) R,
      (r ^ (m - 1) * LPos pd p r - r ^ (m - 1) * ∑ i : Fin d, psiPos (hC.isHermitian.eigenvalues i / r)) := by
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun r hr => ?_
    rw [← mul_sub]
    exact mul_nonneg (pow_nonneg hr.1.le _) (hdelta_nonneg r hr.1)
  rw [MeasureTheory.integral_sub hLpos_int hC_int, hLpos_val, hC_val] at hnonneg_int
  have hden_pos : (0 : ℝ) < (m : ℝ) ^ 2 * ((m : ℝ) - 1) := by positivity
  have hmul := mul_nonneg hnonneg_int hden_pos.le
  rw [sub_mul, div_mul_cancel₀ _ hden_pos.ne', div_mul_cancel₀ _ hden_pos.ne'] at hmul
  linarith

end Conjectures.QuantumProblems.BmvWordLower
end
