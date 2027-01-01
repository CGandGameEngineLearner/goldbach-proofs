import Mathlib
import Conjectures.EdgePublic.GeoSmoothMovingDiscOscillation.VortexBounds

open MeasureTheory Filter Topology

namespace GeoMovingDisc

open GeoFreeBdy

open scoped Classical in
/-- Globally Lipschitz zero-extension of `f` that vanishes on `frontier Ω` and has gradient bound `L` on `Ω`. -/
lemma zero_ext_lipschitz {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ContDiff ℝ smTop f)
    (hfr : ∀ z ∈ frontier Ω, f z = 0)
    (hgrad : ∀ z ∈ Ω, dx f z ^ 2 + dy f z ^ 2 ≤ L ^ 2) :
    let g : ℂ → ℝ := fun z => if z ∈ Ω then f z else 0
    ∀ z w : ℂ, |g z - g w| ≤ L * ‖z - w‖ := by
  intro g z w
  have hseg : ∀ a b : ℂ, (∀ t ∈ Set.Icc (0 : ℝ) 1, a + (t : ℂ) * (b - a) ∈ Ω) →
      |f b - f a| ≤ L * ‖b - a‖ := fun a b hmem => by
    let φ : ℝ → ℝ := fun t => f (a + (t : ℂ) * (b - a))
    have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt φ (dx f (a + (t : ℂ) * (b - a)) * (b - a).re +
          dy f (a + (t : ℂ) * (b - a)) * (b - a).im) t := fun t _ => by
      have hfd := (hf.differentiable smTop_ne_zero (a + (t : ℂ) * (b - a))).hasFDerivAt
      have hlin : HasDerivAt (fun s : ℝ => a + (s : ℂ) * (b - a)) (b - a) t := by
        have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * (b - a)) (b - a) t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (b - a)
        simpa using h1.const_add a
      have hc : HasDerivAt φ (fderiv ℝ f (a + (t : ℂ) * (b - a)) (b - a)) t := hfd.comp_hasDerivAt t hlin
      refine hc.congr_deriv ?_
      have hsplit : b - a = (b - a).re • (1 : ℂ) + (b - a).im • Complex.I := by
        apply Complex.ext <;> simp
      have hmap : fderiv ℝ f (a + (t : ℂ) * (b - a)) (b - a) =
          (b - a).re * dx f (a + (t : ℂ) * (b - a)) + (b - a).im * dy f (a + (t : ℂ) * (b - a)) := by
        conv_lhs => arg 2; rw [hsplit]
        rw [map_add, map_smul, map_smul,
            ← dx_eq_fderiv (hf.differentiable smTop_ne_zero _),
            ← dy_eq_fderiv (hf.differentiable smTop_ne_zero _)]
        simp [smul_eq_mul]
      linarith only [hmap]
    have hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |dx f (a + (t : ℂ) * (b - a)) * (b - a).re + dy f (a + (t : ℂ) * (b - a)) * (b - a).im| ≤ L * ‖b - a‖ := by
      intro t ht
      have hg := hgrad _ (hmem t ht)
      have hns : (b - a).re ^ 2 + (b - a).im ^ 2 = ‖b - a‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hcs : (dx f (a + (t : ℂ) * (b - a)) * (b - a).re + dy f (a + (t : ℂ) * (b - a)) * (b - a).im) ^ 2 ≤
          (L * ‖b - a‖) ^ 2 := by
        have h1 := sq_nonneg (dx f (a + (t : ℂ) * (b - a)) * (b - a).im - dy f (a + (t : ℂ) * (b - a)) * (b - a).re)
        nlinarith only [h1, hg, hns, mul_nonneg hL (norm_nonneg (b - a))]
      have := Real.sqrt_le_sqrt hcs
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (mul_nonneg hL (norm_nonneg _))] at this
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hderiv t ht).hasDerivWithinAt)
      (fun t ht => by simpa [Real.norm_eq_abs] using hbd t ht)
      (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    simpa [φ, Real.norm_eq_abs] using hmvt
  -- Helper: from `a ∈ Ω` toward `b ∉ Ω`, find first exit point `t* ∈ (0, 1]` on `frontier Ω`
  have hexit : ∀ a b : ℂ, a ∈ Ω → b ∉ Ω → |f a| ≤ L * ‖b - a‖ := fun a b ha hb => by
    let S : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | a + (t : ℂ) * (b - a) ∉ Ω}
    have hSne : S.Nonempty := ⟨1, Set.right_mem_Icc.mpr zero_le_one, by simpa using hb⟩
    have hSbdd : BddBelow S := ⟨0, fun _ h => h.1.1⟩
    let ts : ℝ := sInf S
    have hts_mem : ts ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_csInf hSne fun _ h => h.1.1, (csInf_le hSbdd ⟨Set.right_mem_Icc.mpr zero_le_one, by simpa using hb⟩)⟩
    have hts_out : a + (ts : ℂ) * (b - a) ∉ Ω := by
      have hScl : IsClosed S := isClosed_Icc.inter (hΩ.isClosed_compl.preimage
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
      exact (hScl.csInf_mem hSne hSbdd).2
    have hts_pos : 0 < ts := lt_of_le_of_ne hts_mem.1 fun h0 => hts_out (by simpa [← h0] using ha)
    have hin : ∀ t ∈ Set.Ico (0 : ℝ) ts, a + (t : ℂ) * (b - a) ∈ Ω := fun t ht => by
      by_contra hn
      have : ts ≤ t := csInf_le hSbdd ⟨⟨ht.1, ht.2.le.trans hts_mem.2⟩, hn⟩
      linarith only [this, ht.2]
    have hts_fr : a + (ts : ℂ) * (b - a) ∈ frontier Ω := by
      refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, fun hi => hts_out (interior_subset hi)⟩
      let δ := min (ts / 2) (ε / (2 * (‖b - a‖ + 1)))
      have hδ_pos : 0 < δ := lt_min (half_pos hts_pos) (by positivity)
      refine ⟨a + ((ts - δ : ℝ) : ℂ) * (b - a), hin (ts - δ) ⟨by linarith only [hts_pos, min_le_left (ts / 2) (ε / (2 * (‖b - a‖ + 1)))], by linarith only [hδ_pos]⟩, ?_⟩
      rw [dist_eq_norm, show a + (ts : ℂ) * (b - a) - (a + ((ts - δ : ℝ) : ℂ) * (b - a)) = (δ : ℂ) * (b - a) by push_cast; ring,
          norm_mul, Complex.norm_of_nonneg hδ_pos.le]
      have h1 : δ * (‖b - a‖ + 1) ≤ ε / 2 := by
        have hpos : (0 : ℝ) < ‖b - a‖ + 1 := by positivity
        calc δ * (‖b - a‖ + 1) ≤ (ε / (2 * (‖b - a‖ + 1))) * (‖b - a‖ + 1) :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
          _ = ε / 2 := by field_simp [hpos.ne']
      nlinarith only [h1, hδ_pos, hε]
    have hft : ∀ t ∈ Set.Ico (0 : ℝ) ts, |f (a + (t : ℂ) * (b - a)) - f a| ≤ L * (t * ‖b - a‖) := fun t ht => by
      have h1 := hseg a (a + (t : ℂ) * (b - a)) fun s hs => by
        rw [show a + (s : ℂ) * (a + (t : ℂ) * (b - a) - a) = a + ((s * t : ℝ) : ℂ) * (b - a) by push_cast; ring]
        exact hin (s * t) ⟨mul_nonneg hs.1 ht.1, by nlinarith only [hs.2, ht.1, ht.2]⟩
      simpa only [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg ht.1] using h1
    have htend : Tendsto (fun n : ℕ => ts * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 ts) := by
      have h1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
          dsimp [Function.comp_apply]; push_cast; ring
      simpa using (tendsto_const_nhds (x := ts)).mul ((tendsto_const_nhds (x := (1 : ℝ))).sub h1)
    have hle_lim : |f (a + (ts : ℂ) * (b - a)) - f a| ≤ L * (ts * ‖b - a‖) :=
      le_of_tendsto_of_tendsto
        ((hf.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).sub continuous_const |>.abs.continuousAt.tendsto.comp htend)
        ((htend.mul_const ‖b - a‖).const_mul L)
        (Filter.Eventually.of_forall fun n => hft _ ⟨mul_nonneg hts_pos.le (by
          have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith only [Nat.cast_nonneg (α := ℝ) n]
          linarith only [this]),
          mul_lt_of_lt_one_right hts_pos (by linarith only [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity])⟩)
    rw [hfr _ hts_fr, zero_sub, abs_neg] at hle_lim
    exact hle_lim.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hts_mem.2) hL)
  dsimp [g]
  by_cases hz : z ∈ Ω <;> by_cases hw : w ∈ Ω
  · rw [ite_eq_left hz, ite_eq_left hw]
    by_cases hall : ∀ t ∈ Set.Icc (0 : ℝ) 1, z + (t : ℂ) * (w - z) ∈ Ω
    · rw [abs_sub_comm]; simpa [norm_sub_rev] using hseg z w hall
    · push Not at hall; obtain ⟨t, ht, hnout⟩ := hall
      let p : ℂ := z + (t : ℂ) * (w - z)
      have h1 := hexit z p hz hnout
      have h2 := hexit w p hw hnout
      calc |f z - f w| ≤ |f z| + |f w| := abs_sub _ _
        _ ≤ L * ‖p - z‖ + L * ‖p - w‖ := add_le_add h1 h2
        _ = L * (t * ‖w - z‖ + (1 - t) * ‖w - z‖) := by
            rw [show p - z = (t : ℂ) * (w - z) by dsimp [p]; ring,
                show p - w = -(((1 - t : ℝ) : ℂ) * (w - z)) by dsimp [p]; push_cast; ring,
                norm_mul, norm_neg, norm_mul, Complex.norm_of_nonneg ht.1,
                Complex.norm_of_nonneg (sub_nonneg.mpr ht.2)]; ring
        _ = L * ‖z - w‖ := by rw [norm_sub_rev]; ring
  · rw [ite_eq_left hz, ite_eq_right hw, sub_zero]
    simpa [norm_sub_rev] using hexit z w hz hw
  · rw [ite_eq_right hz, ite_eq_left hw, zero_sub, abs_neg]
    exact hexit w z hw hz
  · rw [ite_eq_right hz, ite_eq_right hw, sub_self, abs_zero]
    exact mul_nonneg hL (norm_nonneg _)

/-- Integrability of `‖z - x‖⁻¹` on any closed ball `Metric.closedBall x R`. -/
lemma integrableOn_inv_norm_ball (x : ℂ) {R : ℝ} (_hR : 0 ≤ R) :
    IntegrableOn (fun z : ℂ => (‖z - x‖)⁻¹) (Metric.closedBall x R) := by
  have hshift : IntegrableOn (fun w : ℂ => (‖w‖)⁻¹) (Metric.closedBall (0 : ℂ) R) := by
    rw [← integrable_indicator_iff measurableSet_closedBall]
    refine ⟨((measurable_norm.inv.indicator measurableSet_closedBall).aestronglyMeasurable), ?_⟩
    rw [HasFiniteIntegral]
    have hpol := Complex.lintegral_comp_polarCoord_symm
      (f := fun w : ℂ => ‖(Metric.closedBall (0 : ℂ) R).indicator (fun u : ℂ => (‖u‖)⁻¹) w‖ₑ)
    rw [← hpol]
    have hle : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
        ‖(Metric.closedBall (0 : ℂ) R).indicator (fun u : ℂ => (‖u‖)⁻¹) (Complex.polarCoord.symm p)‖ₑ ≤
        ∫⁻ _p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ENNReal) := by
      calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
              ‖(Metric.closedBall (0 : ℂ) R).indicator (fun u : ℂ => (‖u‖)⁻¹) (Complex.polarCoord.symm p)‖ₑ
          ≤ ∫⁻ p in polarCoord.target, (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ENNReal)) p := by
            refine lintegral_mono_ae ((ae_restrict_mem polarCoord.open_target.measurableSet).mono fun p hp => ?_)
            have hp1 : 0 < p.1 := hp.1
            have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := by simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
            by_cases hmem : p.1 ≤ R
            · have h1 : Complex.polarCoord.symm p ∈ Metric.closedBall (0 : ℂ) R := by
                simp only [Metric.mem_closedBall, dist_zero_right, hnp, hmem]
              have h2 : p ∈ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨⟨hp1, hmem⟩, hp.2⟩
              rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnp, Real.eNorm_eq_ofReal (by positivity : 0 ≤ p.1⁻¹),
                  ← ENNReal.ofReal_mul hp1.le, mul_inv_cancel₀ hp1.ne', ENNReal.ofReal_one]
            · have h1 : Complex.polarCoord.symm p ∉ Metric.closedBall (0 : ℂ) R := by
                simp only [Metric.mem_closedBall, dist_zero_right, hnp]; exact hmem
              have h2 : p ∉ Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hm => hmem hm.1.2
              rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, eNorm_zero, mul_zero]
        _ ≤ ∫⁻ p, (Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator (fun _ => (1 : ENNReal)) p :=
            setLIntegral_le_lintegral _ _
        _ = ∫⁻ _p in Set.Ioc (0 : ℝ) R ×ˢ Set.Ioo (-Real.pi) Real.pi, (1 : ENNReal) :=
            lintegral_indicator (measurableSet_Ioc.prod measurableSet_Ioo) _
    refine lt_of_le_of_lt hle ?_
    rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [← integrable_indicator_iff measurableSet_closedBall] at hshift ⊢
  have heq : (Metric.closedBall x R).indicator (fun z : ℂ => (‖z - x‖)⁻¹) =
      fun z : ℂ => (Metric.closedBall (0 : ℂ) R).indicator (fun w : ℂ => (‖w‖)⁻¹) (z - x) := funext fun z => by
    by_cases h : z ∈ Metric.closedBall x R
    · have h0 : z - x ∈ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
      simp [Set.indicator_of_mem h, Set.indicator_of_mem h0]
    · have h0 : z - x ∉ Metric.closedBall (0 : ℂ) R := by simpa [Metric.mem_closedBall, dist_eq_norm] using h
      simp [Set.indicator_of_notMem h, Set.indicator_of_notMem h0]
  rw [heq]
  exact hshift.comp_sub_right x

private lemma setIntegral_union_le {s t : Set ℂ} {f : ℂ → ℝ}
    (hs : IntegrableOn f s) (ht : IntegrableOn f t)
    (hs_m : MeasurableSet s) (ht_m : MeasurableSet t)
    (hnn : ∀ z, 0 ≤ f z) :
    ∫ z in s ∪ t, f z ≤ (∫ z in s, f z) + ∫ z in t, f z := by
  have hd : Disjoint s (t \ s) := disjoint_sdiff_self_right
  have hm : MeasurableSet (t \ s) := ht_m.diff hs_m
  have hts : IntegrableOn f (t \ s) := ht.mono_set Set.sdiff_subset
  calc ∫ z in s ∪ t, f z = ∫ z in s ∪ (t \ s), f z := by rw [Set.union_sdiff_self]
    _ = (∫ z in s, f z) + ∫ z in t \ s, f z := setIntegral_union hd hm hs hts
    _ ≤ (∫ z in s, f z) + ∫ z in t, f z := by
        have hle : ∫ z in t \ s, f z ≤ ∫ z in t, f z :=
          setIntegral_mono_set ht (Filter.Eventually.of_forall hnn)
            (Filter.Eventually.of_forall (fun _ hz => hz.1))
        linarith only [hle]

private lemma ann_sub_closedBall (c : ℂ) (r R : ℝ) :
    {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} ⊆ Metric.closedBall c R :=
  fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2

private lemma ann_isCompact (c : ℂ) (r R : ℝ) : IsCompact {z : ℂ | r ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ R} :=
  (isCompact_closedBall c R).of_isClosed_subset
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const))
    (ann_sub_closedBall c r R)

private lemma eta_diff_contOn (x y : ℂ) {s : Set ℂ}
    (hx : ∀ z ∈ s, z ≠ x) (hy : ∀ z ∈ s, z ≠ y) :
    ContinuousOn (fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2) s := by
  have hc1 : Continuous (fun z : ℂ => ‖z - x‖ ^ 2) := (continuous_pow 2).comp (continuous_id.sub continuous_const).norm
  have hc2 : Continuous (fun z : ℂ => ‖z - y‖ ^ 2) := (continuous_pow 2).comp (continuous_id.sub continuous_const).norm
  exact ContinuousOn.congr (f := fun z => ‖x - y‖ ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2))
    (continuousOn_const.div (hc1.mul hc2).continuousOn
      fun z hz => mul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx z hz))))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy z hz)))))
    (fun z hz => eta_diff_sq_eq x y z (hx z hz) (hy z hz))

private lemma eta_diff_aem (x y : ℂ) {s : Set ℂ} (hs : MeasurableSet s)
    (hx : ∀ z ∈ s, z ≠ x) (hy : ∀ z ∈ s, z ≠ y) :
    AEStronglyMeasurable (fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2)
      (volume.restrict s) :=
  (eta_diff_contOn x y hx hy).aestronglyMeasurable hs

private lemma eta_diff_ann_bound {K : ℝ} (hK : 0 < K) (x y : ℂ) (hd : 4 / K < ‖x - y‖) :
    ∫ z in {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ ‖x - y‖ / 2},
      ((etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2) ≤
      2 * Real.pi * Real.log (K * ‖x - y‖) + 9 * Real.pi := by
  let d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := lt_trans (by positivity) hd
  have hlo_le : 1 / (2 * K) ≤ d / 2 := by
    have h1 : 1 / (2 * K) ≤ 2 / K := by
      have : (0 : ℝ) < 2 * K := by positivity
      calc 1 / (2 * K) ≤ 4 / (2 * K) := div_le_div_of_nonneg_right (by norm_num) this.le
        _ = 2 / K := by field_simp [hK.ne']; norm_num
    have h2 : 2 / K ≤ d / 2 := by
      have : 4 / K = 2 * (2 / K) := by ring
      linarith only [hd, this]
    exact h1.trans h2
  let A : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ d / 2}
  let fn : ℂ → ℝ := fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2
  have hA_m : MeasurableSet A :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  have hA_c : IsCompact A := ann_isCompact x (1 / (2 * K)) (d / 2)
  have hA_sub : A ⊆ Metric.closedBall x (d / 2) := ann_sub_closedBall x (1 / (2 * K)) (d / 2)
  have h1i : IntegrableOn (fun z => (‖z - x‖ ^ 2)⁻¹) A :=
    (continuousOn_inv₀.comp ((continuous_id.sub continuous_const).norm.pow 2).continuousOn
      (fun z (hz : z ∈ A) => pow_ne_zero 2 (lt_of_lt_of_le (by positivity) hz.1).ne')).integrableOn_compact hA_c
  have h2i : IntegrableOn (fun z => 4 * (d * ‖z - x‖)⁻¹) A :=
    ((continuousOn_inv₀.comp (continuous_const.mul (continuous_id.sub continuous_const).norm).continuousOn
      (fun z (hz : z ∈ A) => (mul_pos hd_pos (lt_of_lt_of_le (by positivity) hz.1)).ne')).const_mul 4).integrableOn_compact hA_c
  have h3i : IntegrableOn (fun _ : ℂ => 4 * (d ^ 2)⁻¹) A :=
    integrableOn_const ((measure_mono hA_sub).trans_lt measure_closedBall_lt_top).ne
  have hpt : ∀ z ∈ A, fn z ≤ (‖z - x‖ ^ 2)⁻¹ + 4 * (d * ‖z - x‖)⁻¹ + 4 * (d ^ 2)⁻¹ := fun z hz => by
    have hnx_pos : 0 < ‖z - x‖ := lt_of_lt_of_le (by positivity) hz.1
    have hny_ge : d / 2 ≤ ‖z - y‖ := by
      have ht : d ≤ ‖z - x‖ + ‖z - y‖ := by
        calc d = ‖(x - z) + (z - y)‖ := by dsimp [d]; congr 1; ring
          _ ≤ ‖x - z‖ + ‖z - y‖ := norm_add_le _ _
          _ = ‖z - x‖ + ‖z - y‖ := by rw [norm_sub_rev]
      linarith only [ht, hz.2]
    have hnx_ne : z ≠ x := fun h => by rw [h, sub_self, norm_zero] at hnx_pos; exact lt_irrefl 0 hnx_pos
    have hny_ne : z ≠ y := fun h => by rw [h, sub_self, norm_zero] at hny_ge; linarith only [hny_ge, hd_pos]
    have hexp : fn z = (etaX x z ^ 2 + etaY x z ^ 2) + (etaX y z ^ 2 + etaY y z ^ 2) -
        2 * (etaX x z * etaX y z + etaY x z * etaY y z) := by dsimp [fn]; ring
    rw [hexp, eta_sq_eq x z hnx_ne, eta_sq_eq y z hny_ne]
    have hcs : -(etaX x z * etaX y z + etaY x z * etaY y z) ≤ (‖z - x‖ * ‖z - y‖)⁻¹ := by
      have h1 : (etaX x z * etaX y z + etaY x z * etaY y z) ^ 2 ≤
          (etaX x z ^ 2 + etaY x z ^ 2) * (etaX y z ^ 2 + etaY y z ^ 2) := by
        nlinarith only [sq_nonneg (etaX x z * etaY y z - etaY x z * etaX y z)]
      rw [eta_sq_eq x z hnx_ne, eta_sq_eq y z hny_ne, ← mul_inv, ← mul_pow, ← inv_pow] at h1
      have h2 := Real.sqrt_le_sqrt h1
      rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity)] at h2
      exact (neg_le_abs _).trans h2
    have h2_bd : (‖z - y‖ ^ 2)⁻¹ ≤ 4 * (d ^ 2)⁻¹ := by
      rw [show (4 : ℝ) * (d ^ 2)⁻¹ = ((d / 2) ^ 2)⁻¹ by field_simp [hd_pos.ne']; ring]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hny_ge 2)
    have h3_bd : 2 * (‖z - x‖ * ‖z - y‖)⁻¹ ≤ 4 * (d * ‖z - x‖)⁻¹ := by
      rw [show (4 : ℝ) * (d * ‖z - x‖)⁻¹ = 2 * (‖z - x‖ * (d / 2))⁻¹ by field_simp [hd_pos.ne', hnx_pos.ne']; ring]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left hny_ge hnx_pos.le)) (by norm_num)
    linarith only [hcs, h2_bd, h3_bd]
  have hne_x : ∀ z ∈ A, z ≠ x := fun z hz h => by
    have h1 : 1 / (2 * K) ≤ ‖x - x‖ := by simpa [h] using hz.1
    rw [sub_self, norm_zero] at h1; linarith only [h1, show (0 : ℝ) < 1 / (2 * K) by positivity]
  have hne_y : ∀ z ∈ A, z ≠ y := fun z hz h => by
    have h1 : ‖y - x‖ ≤ d / 2 := by simpa [h] using hz.2
    rw [norm_sub_rev] at h1; linarith only [h1, hd_pos]
  have hfn_i : IntegrableOn fn A :=
    ((h1i.add h2i).add h3i).mono' (eta_diff_aem x y hA_m hne_x hne_y)
      ((ae_restrict_mem hA_m).mono fun z hz => by
        rw [Real.norm_of_nonneg (by dsimp [fn]; positivity)]; exact hpt z hz)
  have h1 := setIntegral_mono_on hfn_i ((h1i.add h2i).add h3i) hA_m hpt
  have hi1 : ∫ z in A, (‖z - x‖ ^ 2)⁻¹ = 2 * Real.pi * Real.log (K * d) := by
    rw [integral_inv_norm_sq_annulus x (by positivity) hlo_le]
    congr 2; field_simp [hK.ne']
  have hi2 : ∫ z in A, 4 * (d * ‖z - x‖)⁻¹ ≤ 4 * Real.pi := by
    rw [integral_const_mul]
    have hle : ∫ z in A, (d * ‖z - x‖)⁻¹ ≤ d⁻¹ * ∫ z in Metric.closedBall x (d / 2), (‖z - x‖)⁻¹ := by
      rw [← integral_const_mul]
      refine (setIntegral_congr_fun hA_m fun z _ => by rw [mul_inv]).le.trans ?_
      exact setIntegral_mono_set ((integrableOn_inv_norm_ball x (by linarith only [hd_pos])).const_mul d⁻¹)
        (Filter.Eventually.of_forall fun _ => by positivity) (Filter.Eventually.of_forall hA_sub)
    rw [integral_inv_norm_ball x (by linarith only [hd_pos])] at hle
    calc 4 * ∫ z in A, (d * ‖z - x‖)⁻¹ ≤ 4 * (d⁻¹ * (2 * Real.pi * (d / 2))) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ = 4 * Real.pi := by field_simp [hd_pos.ne']
  have hi3 : ∫ _z in A, 4 * (d ^ 2)⁻¹ ≤ Real.pi := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
    have hv : (volume A).toReal ≤ Real.pi * (d / 2) ^ 2 := by
      have := ENNReal.toReal_mono (measure_closedBall_lt_top (μ := volume) (x := x) (r := d / 2)).ne (measure_mono hA_sub)
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at this
      simpa [mul_comm] using this
    calc (volume A).toReal * (4 * (d ^ 2)⁻¹) ≤ (Real.pi * (d / 2) ^ 2) * (4 * (d ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right hv (by positivity)
      _ = Real.pi := by field_simp [hd_pos.ne']; ring
  have ha1 := MeasureTheory.integral_add h1i h2i
  have ha2 := MeasureTheory.integral_add (h1i.add h2i) h3i
  dsimp only [Pi.add_apply] at h1 ha1 ha2
  change ∫ z in A, fn z ≤ 2 * Real.pi * Real.log (K * d) + 9 * Real.pi
  linarith only [h1, ha1, ha2, hi1, hi2, hi3, Real.pi_pos]

/-- Exterior `L²` bound on `η_x - η_y` outside `B(x, 1/(2K)) ∪ B(y, 1/(2K))` when `‖x - y‖ > 4 / K`. -/
lemma integral_eta_diff_sq_le {K : ℝ} (hK : 0 < K) {x y : ℂ} (hd : 4 / K < ‖x - y‖) :
    ∫ z in {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ 1 / (2 * K) ≤ ‖z - y‖},
      ((etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2) ≤
      4 * Real.pi * Real.log (K * ‖x - y‖) + 84 * Real.pi := by
  let d : ℝ := ‖x - y‖
  have hd_pos : 0 < d := lt_trans (by positivity) hd
  let S : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ 1 / (2 * K) ≤ ‖z - y‖}
  let Ax : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ d / 2}
  let Ay : Set ℂ := {z : ℂ | 1 / (2 * K) ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ d / 2}
  let M' : Set ℂ := {z : ℂ | d / 2 ≤ ‖z - x‖ ∧ ‖z - x‖ ≤ 2 * d ∧ d / 2 ≤ ‖z - y‖}
  let E : Set ℂ := {z : ℂ | 2 * d ≤ ‖z - x‖}
  let fn : ℂ → ℝ := fun z => (etaX x z - etaX y z) ^ 2 + (etaY x z - etaY y z) ^ 2
  have hfn_nn : ∀ z, 0 ≤ fn z := fun z => by dsimp [fn]; positivity
  have hAx_bd : ∫ z in Ax, fn z ≤ 2 * Real.pi * Real.log (K * d) + 9 * Real.pi :=
    eta_diff_ann_bound hK x y hd
  have hAy_bd : ∫ z in Ay, fn z ≤ 2 * Real.pi * Real.log (K * d) + 9 * Real.pi := by
    have hsym : fn = fun z => (etaX y z - etaX x z) ^ 2 + (etaY y z - etaY x z) ^ 2 := funext fun z => by dsimp [fn]; ring
    have hd' : 4 / K < ‖y - x‖ := by rwa [norm_sub_rev]
    have h0 := eta_diff_ann_bound hK y x hd'
    rw [norm_sub_rev y x] at h0
    rwa [hsym]
  have hM'_m : MeasurableSet M' :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     ((isClosed_le (continuous_id.sub continuous_const).norm continuous_const).inter
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))).measurableSet
  have hM'_sub : M' ⊆ Metric.closedBall x (2 * d) := fun _ h => by simpa [Metric.mem_closedBall, dist_eq_norm] using h.2.1
  have hM'_fn_i : IntegrableOn fn M' := by
    have hc : IntegrableOn (fun _ : ℂ => 16 / d ^ 2) M' :=
      integrableOn_const ((measure_mono hM'_sub).trans_lt measure_closedBall_lt_top).ne
    have hnx : ∀ z ∈ M', z ≠ x := fun z hz h => by
      have h1 : d / 2 ≤ ‖x - x‖ := by simpa [h] using hz.1
      rw [sub_self, norm_zero] at h1; linarith only [h1, hd_pos]
    have hny : ∀ z ∈ M', z ≠ y := fun z hz h => by
      have h1 : d / 2 ≤ ‖y - y‖ := by simpa [h] using hz.2.2
      rw [sub_self, norm_zero] at h1; linarith only [h1, hd_pos]
    refine hc.mono' (eta_diff_aem x y hM'_m hnx hny) ((ae_restrict_mem hM'_m).mono fun z hz => by
      rw [Real.norm_of_nonneg (hfn_nn z)]
      dsimp only [fn]
      rw [eta_diff_sq_eq x y z (hnx z hz) (hny z hz)]
      calc d ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) ≤ d ^ 2 / ((d / 2) ^ 2 * (d / 2) ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg d) (by positivity)
              (mul_le_mul (pow_le_pow_left₀ (by positivity) hz.1 2) (pow_le_pow_left₀ (by positivity) hz.2.2 2) (by positivity) (by positivity))
        _ = 16 / d ^ 2 := by field_simp [hd_pos.ne']; ring)
  have hM'_bd : ∫ z in M', fn z ≤ 64 * Real.pi := by
    have hm1 : ∫ z in M', fn z ≤ ∫ _z in M', 16 / d ^ 2 :=
      setIntegral_mono_on hM'_fn_i (integrableOn_const ((measure_mono hM'_sub).trans_lt measure_closedBall_lt_top).ne) hM'_m fun z hz => by
        have hx : z ≠ x := fun h => by
          have h1 : d / 2 ≤ ‖x - x‖ := by simpa [h] using hz.1
          rw [sub_self, norm_zero] at h1; linarith only [h1, hd_pos]
        have hy : z ≠ y := fun h => by
          have h1 : d / 2 ≤ ‖y - y‖ := by simpa [h] using hz.2.2
          rw [sub_self, norm_zero] at h1; linarith only [h1, hd_pos]
        dsimp only [fn]
        rw [eta_diff_sq_eq x y z hx hy]
        calc d ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) ≤ d ^ 2 / ((d / 2) ^ 2 * (d / 2) ^ 2) :=
              div_le_div_of_nonneg_left (sq_nonneg d) (by positivity)
                (mul_le_mul (pow_le_pow_left₀ (by positivity) hz.1 2) (pow_le_pow_left₀ (by positivity) hz.2.2 2) (by positivity) (by positivity))
          _ = 16 / d ^ 2 := by field_simp [hd_pos.ne']; ring
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hm1
    have hv : (volume M').toReal ≤ Real.pi * (2 * d) ^ 2 := by
      have := ENNReal.toReal_mono (measure_closedBall_lt_top (μ := volume) (x := x) (r := 2 * d)).ne (measure_mono hM'_sub)
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)] at this
      simpa [mul_comm] using this
    calc ∫ z in M', fn z ≤ (Real.pi * (2 * d) ^ 2) * (16 / d ^ 2) :=
          hm1.trans (mul_le_mul_of_nonneg_right hv (by positivity))
      _ = 64 * Real.pi := by field_simp [hd_pos.ne']; ring
  -- Exterior `E = {2d ≤ ‖z - x‖}`
  have hE_m : MeasurableSet E := (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).measurableSet
  have hE_dom_i : IntegrableOn (fun z => 4 * d ^ 2 * (‖z - x‖ ^ 4)⁻¹) E := by
    have hfin : ∫⁻ z in E, ENNReal.ofReal ((‖z - x‖ ^ 4)⁻¹) < ⊤ := by
      have hshift : ∫⁻ z in E, ENNReal.ofReal ((‖z - x‖ ^ 4)⁻¹) =
          ∫⁻ w in {w : ℂ | 2 * d ≤ ‖w‖}, ENNReal.ofReal ((‖w‖ ^ 4)⁻¹) := by
        rw [← lintegral_indicator hE_m, ← lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet]
        simpa [sub_eq_add_neg, Set.indicator, E] using
          MeasureTheory.lintegral_add_right_eq_self (μ := volume)
            (fun w : ℂ => ({w : ℂ | 2 * d ≤ ‖w‖}).indicator (fun u => ENNReal.ofReal ((‖u‖ ^ 4)⁻¹)) w) (-x)
      rw [hshift, ← lintegral_indicator (isClosed_le continuous_const continuous_norm).measurableSet,
          ← Complex.lintegral_comp_polarCoord_symm]
      have hle : ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
          ({w : ℂ | 2 * d ≤ ‖w‖}).indicator (fun u => ENNReal.ofReal ((‖u‖ ^ 4)⁻¹)) (Complex.polarCoord.symm p) ≤
          ∫⁻ p in Set.Ici (2 * d) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((p.1 ^ 3)⁻¹) := by
        calc ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 *
                ({w : ℂ | 2 * d ≤ ‖w‖}).indicator (fun u => ENNReal.ofReal ((‖u‖ ^ 4)⁻¹)) (Complex.polarCoord.symm p)
            ≤ ∫⁻ p in polarCoord.target, (Set.Ici (2 * d) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
                (fun p => ENNReal.ofReal ((p.1 ^ 3)⁻¹)) p := by
              refine lintegral_mono_ae ((ae_restrict_mem polarCoord.open_target.measurableSet).mono fun p hp => ?_)
              have hp1 : 0 < p.1 := hp.1
              have hnp : ‖Complex.polarCoord.symm p‖ = p.1 := by simp [Complex.polarCoord_symm_apply, abs_of_pos hp1]
              by_cases hge : 2 * d ≤ p.1
              · have h1 : Complex.polarCoord.symm p ∈ {w : ℂ | 2 * d ≤ ‖w‖} := by
                  show 2 * d ≤ ‖Complex.polarCoord.symm p‖; rwa [hnp]
                have h2 : p ∈ Set.Ici (2 * d) ×ˢ Set.Ioo (-Real.pi) Real.pi := ⟨hge, hp.2⟩
                rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2, hnp, ← ENNReal.ofReal_mul hp1.le]
                exact le_of_eq (congrArg ENNReal.ofReal (by field_simp [hp1.ne']))
              · have h1 : Complex.polarCoord.symm p ∉ {w : ℂ | 2 * d ≤ ‖w‖} := by
                  show ¬ (2 * d ≤ ‖Complex.polarCoord.symm p‖); rwa [hnp]
                have h2 : p ∉ Set.Ici (2 * d) ×ˢ Set.Ioo (-Real.pi) Real.pi := fun hm => hge hm.1
                rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
          _ ≤ ∫⁻ p, (Set.Ici (2 * d) ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
                (fun p => ENNReal.ofReal ((p.1 ^ 3)⁻¹)) p := setLIntegral_le_lintegral _ _
          _ = ∫⁻ p in Set.Ici (2 * d) ×ˢ Set.Ioo (-Real.pi) Real.pi, ENNReal.ofReal ((p.1 ^ 3)⁻¹) :=
              lintegral_indicator (measurableSet_Ici.prod measurableSet_Ioo) _
      refine lt_of_le_of_lt hle ?_
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod _ (by measurability)]
      simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
      rw [lintegral_mul_const _ (by measurability)]
      refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
      have hi_r : IntegrableOn (fun r : ℝ => (r ^ 3)⁻¹) (Set.Ici (2 * d)) volume := by
        rw [integrableOn_Ici_iff_integrableOn_Ioi]
        refine (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 : ℝ) < -1) (by positivity : 0 < 2 * d)).congr_fun
          (fun r hr => by
            dsimp only
            have hp : 0 < r := (by positivity : 0 < 2 * d).trans hr
            rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hp.le, Real.rpow_natCast])
          measurableSet_Ioi
      have hf : ∫⁻ r in Set.Ici (2 * d), ‖(r ^ 3)⁻¹‖ₑ < ⊤ := hi_r.2
      exact lt_of_eq_of_lt (lintegral_congr_ae ((ae_restrict_mem measurableSet_Ici).mono fun r hr => by
        have hr_nn : 0 ≤ r := (by positivity : 0 ≤ 2 * d).trans hr
        rw [Real.eNorm_eq_ofReal (by positivity : 0 ≤ (r ^ 3)⁻¹)])) hf
    refine ⟨(continuousOn_inv₀.comp ((continuous_id.sub continuous_const).norm.pow 4).continuousOn
      (fun z (hz : z ∈ E) => pow_ne_zero 4 (lt_of_lt_of_le (by positivity) hz).ne')).aestronglyMeasurable hE_m |>.const_mul (4 * d ^ 2), ?_⟩
    rw [HasFiniteIntegral]
    have hcongr : ∫⁻ z in E, ‖4 * d ^ 2 * (‖z - x‖ ^ 4)⁻¹‖ₑ =
        ∫⁻ z in E, ENNReal.ofReal (4 * d ^ 2) * ENNReal.ofReal ((‖z - x‖ ^ 4)⁻¹) :=
      lintegral_congr fun z => by
        rw [eNorm_mul, Real.eNorm_eq_ofReal (by positivity : 0 ≤ 4 * d ^ 2),
            Real.eNorm_eq_ofReal (by positivity : 0 ≤ (‖z - x‖ ^ 4)⁻¹)]
    rw [hcongr, lintegral_const_mul _ (by measurability)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  have hE_ne_x : ∀ z ∈ E, z ≠ x := fun z hz h => by
    have h1 : 2 * d ≤ ‖z - x‖ := hz
    rw [h, sub_self, norm_zero] at h1; linarith only [h1, hd_pos]
  have hE_ne_y : ∀ z ∈ E, z ≠ y := fun z hz h => by
    have h1 : 2 * d ≤ ‖z - x‖ := hz
    rw [h, norm_sub_rev] at h1; linarith only [h1, hd_pos]
  have hE_pt : ∀ z ∈ E, fn z ≤ 4 * d ^ 2 * (‖z - x‖ ^ 4)⁻¹ := fun z hz => by
    have hnx_pos : 0 < ‖z - x‖ := lt_of_lt_of_le (by positivity) hz
    have hny_ge : ‖z - x‖ / 2 ≤ ‖z - y‖ := by
      have hge : 2 * d ≤ ‖z - x‖ := hz
      have ht : ‖z - x‖ ≤ ‖z - y‖ + d := by
        calc ‖z - x‖ = ‖(z - y) + (y - x)‖ := by congr 1; ring
          _ ≤ ‖z - y‖ + ‖y - x‖ := norm_add_le _ _
          _ = ‖z - y‖ + d := by rw [norm_sub_rev y x]
      linarith only [ht, hge]
    dsimp only [fn]
    rw [eta_diff_sq_eq x y z (hE_ne_x z hz) (hE_ne_y z hz)]
    calc d ^ 2 / (‖z - x‖ ^ 2 * ‖z - y‖ ^ 2) ≤ d ^ 2 / (‖z - x‖ ^ 2 * (‖z - x‖ / 2) ^ 2) :=
          div_le_div_of_nonneg_left (sq_nonneg d) (by positivity)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hny_ge 2) (by positivity))
      _ = 4 * d ^ 2 * (‖z - x‖ ^ 4)⁻¹ := by field_simp [hnx_pos.ne']; ring
  have hE_i : IntegrableOn fn E :=
    hE_dom_i.mono' (eta_diff_aem x y hE_m hE_ne_x hE_ne_y)
      ((ae_restrict_mem hE_m).mono fun z hz => by rw [Real.norm_of_nonneg (hfn_nn z)]; exact hE_pt z hz)
  have hE_bd : ∫ z in E, fn z ≤ Real.pi := by
    have h1 := setIntegral_mono_on hE_i hE_dom_i hE_m hE_pt
    rw [integral_const_mul, integral_inv_norm_four_ext x (by positivity : 0 < 2 * d)] at h1
    calc ∫ z in E, fn z ≤ 4 * d ^ 2 * (Real.pi / (2 * d) ^ 2) := h1
      _ = Real.pi := by field_simp [hd_pos.ne']; ring
  have hcov' : S ⊆ Ax ∪ Ay ∪ M' ∪ E := fun z hz => by
    by_cases h1 : ‖z - x‖ ≤ d / 2
    · exact Or.inl (Or.inl (Or.inl ⟨hz.1, h1⟩))
    · by_cases h2 : ‖z - y‖ ≤ d / 2
      · exact Or.inl (Or.inl (Or.inr ⟨hz.2, h2⟩))
      · by_cases h3 : ‖z - x‖ ≤ 2 * d
        · exact Or.inl (Or.inr ⟨le_of_not_ge h1, h3, le_of_not_ge h2⟩)
        · exact Or.inr (le_of_not_ge h3)
  have hAx_m : MeasurableSet Ax :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  have hAy_m : MeasurableSet Ay :=
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
     (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)).measurableSet
  have hAx_i : IntegrableOn fn Ax := by
    have hnx : ∀ z ∈ Ax, z ≠ x := fun z hz h => by
      have h1 : 1 / (2 * K) ≤ ‖z - x‖ := hz.1
      rw [h, sub_self, norm_zero] at h1; linarith only [h1, show (0 : ℝ) < 1 / (2 * K) by positivity]
    have hny : ∀ z ∈ Ax, z ≠ y := fun z hz h => by
      have h1 : ‖z - x‖ ≤ d / 2 := hz.2
      rw [h, norm_sub_rev] at h1; linarith only [h1, hd_pos]
    exact (eta_diff_contOn x y hnx hny).integrableOn_compact (ann_isCompact x (1 / (2 * K)) (d / 2))
  have hAy_i : IntegrableOn fn Ay := by
    have hny : ∀ z ∈ Ay, z ≠ y := fun z hz h => by
      have h1 : 1 / (2 * K) ≤ ‖z - y‖ := hz.1
      rw [h, sub_self, norm_zero] at h1; linarith only [h1, show (0 : ℝ) < 1 / (2 * K) by positivity]
    have hnx : ∀ z ∈ Ay, z ≠ x := fun z hz h => by
      have h1 : ‖z - y‖ ≤ d / 2 := hz.2
      rw [h] at h1; linarith only [h1, hd_pos]
    exact (eta_diff_contOn x y hnx hny).integrableOn_compact (ann_isCompact y (1 / (2 * K)) (d / 2))
  have hU_i : IntegrableOn fn (Ax ∪ Ay ∪ M' ∪ E) := ((hAx_i.union hAy_i).union hM'_fn_i).union hE_i
  have hsub_le := setIntegral_mono_set hU_i (Filter.Eventually.of_forall hfn_nn) (Filter.Eventually.of_forall hcov')
  have hu1 := setIntegral_union_le (f := fn) ((hAx_i.union hAy_i).union hM'_fn_i) hE_i ((hAx_m.union hAy_m).union hM'_m) hE_m hfn_nn
  have hu2 := setIntegral_union_le (f := fn) (hAx_i.union hAy_i) hM'_fn_i (hAx_m.union hAy_m) hM'_m hfn_nn
  have hu3 := setIntegral_union_le (f := fn) hAx_i hAy_i hAx_m hAy_m hfn_nn
  linarith only [hsub_le, hu1, hu2, hu3, hAx_bd, hAy_bd, hM'_bd, hE_bd, Real.pi_pos]

end GeoMovingDisc
