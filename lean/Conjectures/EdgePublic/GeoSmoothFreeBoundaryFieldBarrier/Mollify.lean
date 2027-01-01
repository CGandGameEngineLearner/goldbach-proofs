import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs

open MeasureTheory Filter Topology

namespace GeoFreeBdy
namespace Mollify

/-- 2D normalized Gaussian kernel `G_δ(z) = (1 / (π δ²)) exp(-‖z‖² / δ²)`. -/
noncomputable def gauss (δ : ℝ) (z : ℂ) : ℝ :=
  (Real.pi * δ ^ 2)⁻¹ * Real.exp (-(‖z‖ ^ 2) / δ ^ 2)

lemma gauss_pos {δ : ℝ} (hδ : 0 < δ) (z : ℂ) : 0 < gauss δ z := by
  unfold gauss; positivity

lemma norm_sq_contDiff_top : ContDiff ℝ ⊤ (fun z : ℂ => ‖z‖ ^ 2) := by
  have : (fun z : ℂ => ‖z‖ ^ 2) = fun z : ℂ => (Complex.reCLM z) ^ 2 + (Complex.imCLM z) ^ 2 :=
    funext fun z => by simp [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [this]
  exact (Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)

lemma gauss_contDiff_top {δ : ℝ} : ContDiff ℝ ⊤ (gauss δ) := by
  unfold gauss
  exact contDiff_const.mul (Real.contDiff_exp.comp (norm_sq_contDiff_top.neg.div_const (δ ^ 2)))

lemma exp_neg_norm_sq_contDiff_top {δ : ℝ} :
    ContDiff ℝ ⊤ (fun z : ℂ => Real.exp (-(‖z‖ ^ 2) / δ ^ 2)) :=
  Real.contDiff_exp.comp (norm_sq_contDiff_top.neg.div_const (δ ^ 2))

lemma integral_gauss {δ : ℝ} (hδ : 0 < δ) : ∫ z : ℂ, gauss δ z = 1 := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have heq : ∫ p : ℝ × ℝ, gauss δ (Complex.measurableEquivRealProd.symm p) = ∫ z : ℂ, gauss δ z :=
    hmp.integral_comp' (gauss δ)
  rw [← heq]
  have hprod : (fun p : ℝ × ℝ => gauss δ (Complex.measurableEquivRealProd.symm p)) =
      fun p : ℝ × ℝ => ((Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(p.1 ^ 2) / δ ^ 2)) *
                       ((Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(p.2 ^ 2) / δ ^ 2)) := by
    ext ⟨x, y⟩
    change (Real.pi * δ ^ 2)⁻¹ * Real.exp (-(‖(⟨x, y⟩ : ℂ)‖ ^ 2) / δ ^ 2) = _
    have hns : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hns, show -(x ^ 2 + y ^ 2) / δ ^ 2 = -(x ^ 2) / δ ^ 2 + -(y ^ 2) / δ ^ 2 by ring, Real.exp_add]
    have hsq : (Real.sqrt Real.pi * δ)⁻¹ * (Real.sqrt Real.pi * δ)⁻¹ = (Real.pi * δ ^ 2)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt Real.pi_pos.le]; ring
    dsimp only; rw [← hsq]; ring
  rw [hprod]
  have hpm := MeasureTheory.integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => (Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(x ^ 2) / δ ^ 2))
    (fun y : ℝ => (Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(y ^ 2) / δ ^ 2))
  have hvol : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  rw [hvol, hpm]
  have h1d : ∫ x : ℝ, (Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(x ^ 2) / δ ^ 2) = 1 := by
    rw [MeasureTheory.integral_const_mul]
    have hrew : (fun x : ℝ => Real.exp (-(x ^ 2) / δ ^ 2)) =
        fun x : ℝ => Real.exp (-(δ ^ 2)⁻¹ * x ^ 2) := funext fun x => by congr 1; ring
    rw [hrew, integral_gaussian (δ ^ 2)⁻¹]
    rw [div_inv_eq_mul, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hδ.le]
    have : Real.sqrt Real.pi * δ ≠ 0 := by positivity
    exact inv_mul_cancel₀ this
  rw [h1d, mul_one]

lemma integrable_gauss {δ : ℝ} (hδ : 0 < δ) : Integrable (gauss δ) := by
  have hmp : MeasurePreserving Complex.measurableEquivRealProd.symm volume volume :=
    Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hprod : (gauss δ ∘ Complex.measurableEquivRealProd.symm) =
      fun p : ℝ × ℝ => ((Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(δ ^ 2)⁻¹ * p.1 ^ 2)) *
                       ((Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(δ ^ 2)⁻¹ * p.2 ^ 2)) := by
    ext ⟨x, y⟩
    change (Real.pi * δ ^ 2)⁻¹ * Real.exp (-(‖(⟨x, y⟩ : ℂ)‖ ^ 2) / δ ^ 2) = _
    have hns : ‖(⟨x, y⟩ : ℂ)‖ ^ 2 = x ^ 2 + y ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hns, show -(x ^ 2 + y ^ 2) / δ ^ 2 = -(δ ^ 2)⁻¹ * x ^ 2 + -(δ ^ 2)⁻¹ * y ^ 2 by ring, Real.exp_add]
    have hsq : (Real.sqrt Real.pi * δ)⁻¹ * (Real.sqrt Real.pi * δ)⁻¹ = (Real.pi * δ ^ 2)⁻¹ := by
      rw [← mul_inv, mul_mul_mul_comm, Real.mul_self_sqrt Real.pi_pos.le]; ring
    dsimp only; rw [← hsq]; ring
  rw [hprod, Measure.volume_eq_prod]
  have h1d : Integrable (fun x : ℝ => (Real.sqrt Real.pi * δ)⁻¹ * Real.exp (-(δ ^ 2)⁻¹ * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < (δ ^ 2)⁻¹)).const_mul _
  exact h1d.mul_prod h1d

/-- Gaussian convolution `moll δ f z = ∫ w, gauss δ (z - w) • f w`. -/
noncomputable def moll {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : ℝ) (f : ℂ → E) (z : ℂ) : E :=
  ∫ w : ℂ, gauss δ (z - w) • f w

/-- Real inner product on `ℂ`. -/
lemma norm_sub_sq_eq (z w : ℂ) :
    ‖z - w‖ ^ 2 = ‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z.re * w.re + z.im * w.im) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]; ring

/-- Basis monomial `v ↦ (∏_{i < k} (v i).re) * (∏_{i ≥ k} (v i).im)` as a continuous multilinear map. -/
noncomputable def monoCLM (n k : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n => ℂ) ℝ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ).compContinuousLinearMap
    (fun i : Fin n => if i.1 < k then Complex.reCLM else Complex.imCLM)

lemma monoCLM_apply_const (n k : ℕ) (hk : k ≤ n) (z : ℂ) :
    monoCLM n k (fun _ => z) = z.re ^ k * z.im ^ (n - k) := by
  unfold monoCLM
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, Fin.prod_ofFn]
  have h1 : ∀ i : Fin n, (if i.1 < k then Complex.reCLM else Complex.imCLM) z =
      if i.1 < k then z.re else z.im := fun i => by split_ifs <;> rfl
  simp_rw [h1, Finset.prod_ite]
  have hc1 : (Finset.univ.filter fun i : Fin n => i.1 < k).card = k := by
    have hbij : (Finset.univ.filter fun i : Fin n => i.1 < k).image Fin.val = Finset.range k := by
      ext m; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hm => ⟨⟨m, hm.trans_le hk⟩, hm, rfl⟩⟩
    have hc : ((Finset.univ.filter fun i : Fin n => i.1 < k).image Fin.val).card = k := by
      rw [hbij, Finset.card_range]
    rwa [Finset.card_image_of_injective _ Fin.val_injective] at hc
  have hc2 : (Finset.univ.filter fun i : Fin n => ¬ i.1 < k).card = n - k := by
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (p := fun i : Fin n => i.1 < k)
    rw [hc1, Finset.card_fin] at hsum; omega
  rw [Finset.prod_const, Finset.prod_const, hc1, hc2]

lemma norm_monoCLM_le_one (n k : ℕ) : ‖monoCLM n k‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one fun v => ?_
  rw [one_mul]
  unfold monoCLM
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, Fin.prod_ofFn,
    Real.norm_eq_abs, Finset.abs_prod]
  gcongr with i
  split_ifs
  · exact Complex.abs_re_le_norm (v i)
  · exact Complex.abs_im_le_norm (v i)

/-- Real-valued compactly supported `L¹` functions convolved with a Gaussian are real-analytic (`ContDiff ℝ ⊤`). -/
lemma moll_contDiff_top_real {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℝ} {K : Set ℂ} (hK : IsCompact K)
    (hf_int : Integrable f) (hf_supp : ∀ w ∉ K, f w = 0) :
    ContDiff ℝ ⊤ (moll δ f) := by
  obtain ⟨R0, hR0⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R := max R0 1
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK_norm : ∀ w ∈ K, ‖w‖ ≤ R := fun w hw => by
    have h1 : ‖w‖ ≤ R0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR0 hw
    exact h1.trans (le_max_left R0 1)
  let h : ℂ → ℝ := fun w => Real.exp (-(‖w‖ ^ 2) / δ ^ 2) * f w
  have hh_supp : ∀ w ∉ K, h w = 0 := fun w hw => by simp [h, hf_supp w hw]
  have hh_int : Integrable h :=
    hf_int.norm.mono'
      (exp_neg_norm_sq_contDiff_top.continuous.aestronglyMeasurable.mul hf_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_left (abs_nonneg _)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _))))
  let g : ℂ → ℝ := fun z => ∫ w : ℂ, Real.exp (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) * h w
  have hmoll_eq : moll δ f = fun z => ((Real.pi * δ ^ 2)⁻¹ * Real.exp (-(‖z‖ ^ 2) / δ ^ 2)) * g z := by
    ext z; unfold moll gauss g
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    dsimp only [smul_eq_mul, h]
    rw [norm_sub_sq_eq]
    have he : -(‖z‖ ^ 2 + ‖w‖ ^ 2 - 2 * (z.re * w.re + z.im * w.im)) / δ ^ 2 =
        -(‖z‖ ^ 2) / δ ^ 2 + (2 * (z.re * w.re + z.im * w.im) / δ ^ 2 + -(‖w‖ ^ 2) / δ ^ 2) := by ring
    rw [he, Real.exp_add, Real.exp_add]; ring
  rw [hmoll_eq]
  refine (contDiff_const.mul exp_neg_norm_sq_contDiff_top).mul ?_
  let c (n k : ℕ) : ℝ :=
    (2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) *
      ∫ w : ℂ, w.re ^ k * w.im ^ (n - k) * h w
  let p : FormalMultilinearSeries ℝ ℂ ℝ := fun n =>
    ∑ k ∈ Finset.range (n + 1), c n k • monoCLM n k
  have hp_norm : ∀ n, ‖p n‖ ≤ ((4 * R / δ ^ 2) ^ n / (n.factorial : ℝ)) * ∫ w : ℂ, |h w| := fun n => by
    have h1 : ‖p n‖ ≤ ∑ k ∈ Finset.range (n + 1), |c n k| := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_monoCLM_le_one n k)
    have h2 : ∀ k ∈ Finset.range (n + 1),
        |c n k| ≤ (2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) * (R ^ n * ∫ w : ℂ, |h w|) := by
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp only [c]
      rw [abs_mul, abs_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← MeasureTheory.integral_const_mul, ← Real.norm_eq_abs]
      refine (MeasureTheory.norm_integral_le_integral_norm _).trans ?_
      refine MeasureTheory.integral_mono ?_ (hh_int.norm.const_mul (R ^ n)) fun w => ?_
      · refine (hh_int.norm.const_mul (R ^ n)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
        · exact (Continuous.aestronglyMeasurable (by fun_prop) |>.mul hh_int.aestronglyMeasurable).norm
        · rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
          by_cases hw : w ∈ K
          · have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans (hK_norm w hw)
            have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans (hK_norm w hw)
            have hrp : |w.re| ^ k * |w.im| ^ (n - k) ≤ R ^ n := by
              calc |w.re| ^ k * |w.im| ^ (n - k)
                  ≤ R ^ k * R ^ (n - k) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hre k)
                      (pow_le_pow_left₀ (abs_nonneg _) him (n - k)) (by positivity) (by positivity)
                _ = R ^ (k + (n - k)) := (pow_add R k (n - k)).symm
                _ = R ^ n := by rw [Nat.add_sub_of_le hkn]
            exact mul_le_mul_of_nonneg_right hrp (abs_nonneg _)
          · simp [hh_supp w hw]
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
        by_cases hw : w ∈ K
        · have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans (hK_norm w hw)
          have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans (hK_norm w hw)
          have hrp : |w.re| ^ k * |w.im| ^ (n - k) ≤ R ^ n := by
            calc |w.re| ^ k * |w.im| ^ (n - k)
                ≤ R ^ k * R ^ (n - k) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hre k)
                    (pow_le_pow_left₀ (abs_nonneg _) him (n - k)) (by positivity) (by positivity)
              _ = R ^ (k + (n - k)) := (pow_add R k (n - k)).symm
              _ = R ^ n := by rw [Nat.add_sub_of_le hkn]
          exact mul_le_mul_of_nonneg_right hrp (abs_nonneg _)
        · simp [hh_supp w hw]
    calc ‖p n‖ ≤ ∑ k ∈ Finset.range (n + 1),
            (2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) * (R ^ n * ∫ w : ℂ, |h w|) :=
          h1.trans (Finset.sum_le_sum h2)
      _ = (2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) *
            (R ^ n * ∫ w : ℂ, |h w|) := by
          rw [Finset.mul_sum, Finset.sum_mul]
      _ = (4 * R / δ ^ 2) ^ n / (n.factorial : ℝ) * ∫ w : ℂ, |h w| := by
          have hch : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hch, show (4 : ℝ) * R / δ ^ 2 = 2 * (2 / δ ^ 2) * R by ring, mul_pow, mul_pow]; ring
  have hrad : p.radius = ⊤ := by
    refine le_antisymm le_top (le_of_forall_lt fun r hr => ?_)
    have hr_nn : r ≠ ⊤ := ne_top_of_lt hr
    let s : ℝ := r.toReal + 1
    have hs_pos : 0 < s := by positivity
    refine lt_of_lt_of_le ((ENNReal.ofReal_toReal hr_nn).symm ▸ (ENNReal.ofReal_lt_ofReal_iff hs_pos).mpr (by linarith)) ?_
    refine FormalMultilinearSeries.le_radius_of_bound p
      ((∫ w : ℂ, |h w|) * Real.exp (4 * R * s / δ ^ 2)) fun n => ?_
    rw [Real.coe_toNNReal s hs_pos.le]
    calc ‖p n‖ * s ^ n
        ≤ ((4 * R / δ ^ 2) ^ n / (n.factorial : ℝ) * ∫ w : ℂ, |h w|) * s ^ n :=
          mul_le_mul_of_nonneg_right (hp_norm n) (by positivity)
      _ = (∫ w : ℂ, |h w|) * ((4 * R * s / δ ^ 2) ^ n / (n.factorial : ℝ)) := by
          rw [div_pow, div_pow, mul_pow]; ring
      _ ≤ (∫ w : ℂ, |h w|) * Real.exp (4 * R * s / δ ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.pow_div_factorial_le_exp _ (by positivity) n)
            (MeasureTheory.integral_nonneg fun _ => abs_nonneg _)
  have hfps : HasFPowerSeriesOnBall g p 0 ⊤ := by
    refine ⟨by rw [hrad], ENNReal.zero_lt_top, fun {z} _ => ?_⟩
    rw [zero_add]
    have hterm_eq : ∀ n, p n (fun _ => z) =
        ∫ w : ℂ, (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) ^ n / (n.factorial : ℝ) * h w := fun n => by
      dsimp only [p]
      rw [sum_apply]
      have hterm_int : ∀ k ∈ Finset.range (n + 1),
          Integrable (fun w : ℂ => ((2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) *
            (z.re ^ k * z.im ^ (n - k))) * (w.re ^ k * w.im ^ (n - k) * h w)) := fun k hk => by
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        refine Integrable.const_mul ?_ _
        refine (hh_int.norm.const_mul (R ^ n)).mono'
          ((((Complex.continuous_re.pow k).mul (Complex.continuous_im.pow (n - k))).aestronglyMeasurable).mul hh_int.aestronglyMeasurable)
          (Filter.Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_pow]
        by_cases hw : w ∈ K
        · have hre : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans (hK_norm w hw)
          have him : |w.im| ≤ R := (Complex.abs_im_le_norm w).trans (hK_norm w hw)
          have hrp : |w.re| ^ k * |w.im| ^ (n - k) ≤ R ^ n := by
            calc |w.re| ^ k * |w.im| ^ (n - k)
                ≤ R ^ k * R ^ (n - k) := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hre k)
                    (pow_le_pow_left₀ (abs_nonneg _) him (n - k)) (by positivity) (by positivity)
              _ = R ^ (k + (n - k)) := (pow_add R k (n - k)).symm
              _ = R ^ n := by rw [Nat.add_sub_of_le hkn]
          exact mul_le_mul_of_nonneg_right hrp (abs_nonneg _)
        · simp [hh_supp w hw]
      have hlhs : ∑ k ∈ Finset.range (n + 1), (c n k • monoCLM n k) (fun _ => z) =
          ∑ k ∈ Finset.range (n + 1), ∫ w : ℂ, ((2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) *
            (z.re ^ k * z.im ^ (n - k))) * (w.re ^ k * w.im ^ (n - k) * h w) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [smul_apply, smul_eq_mul, monoCLM_apply_const n k hkn z,
          MeasureTheory.integral_const_mul]
        dsimp only [c]; ring
      have hint_sum : ∀ {s : Finset ℕ} {F : ℕ → ℂ → ℝ}, (∀ k ∈ s, Integrable (F k)) →
          Integrable (fun w => ∑ k ∈ s, F k w) ∧ ∑ k ∈ s, ∫ w : ℂ, F k w = ∫ w : ℂ, ∑ k ∈ s, F k w := by
        intro s F hF; classical
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a t ha ih =>
            obtain ⟨hi_t, heq_t⟩ := ih (fun k hk => hF k (Finset.mem_insert_of_mem hk))
            have ha_int := hF a (Finset.mem_insert_self a t)
            refine ⟨(ha_int.add hi_t).congr (Filter.Eventually.of_forall fun w => (Finset.sum_insert ha).symm), ?_⟩
            rw [Finset.sum_insert ha, heq_t, ← MeasureTheory.integral_add ha_int hi_t]
            exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => (Finset.sum_insert ha).symm)
      rw [hlhs, (hint_sum hterm_int).2]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      have hbin : (z.re * w.re + z.im * w.im) ^ n =
          ∑ k ∈ Finset.range (n + 1), (z.re * w.re) ^ k * (z.im * w.im) ^ (n - k) * (n.choose k : ℝ) := add_pow (z.re * w.re) (z.im * w.im) n
      rw [show 2 * (z.re * w.re + z.im * w.im) / δ ^ 2 = (2 / δ ^ 2) * (z.re * w.re + z.im * w.im) by ring,
        mul_pow, hbin]
      symm
      rw [show (2 / δ ^ 2) ^ n * (∑ k ∈ Finset.range (n + 1), (z.re * w.re) ^ k * (z.im * w.im) ^ (n - k) * (n.choose k : ℝ)) /
            (n.factorial : ℝ) * h w =
          ∑ k ∈ Finset.range (n + 1), ((2 / δ ^ 2) ^ n / (n.factorial : ℝ) * (n.choose k : ℝ) *
            (z.re ^ k * z.im ^ (n - k))) * (w.re ^ k * w.im ^ (n - k) * h w) by
          rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, mul_pow]; ring]
    have hterm_bd : ∀ n w, ‖(2 * (z.re * w.re + z.im * w.im) / δ ^ 2) ^ n / (n.factorial : ℝ) * h w‖ ≤
        ((2 * R * ‖z‖ / δ ^ 2) ^ n / (n.factorial : ℝ)) * |h w| := fun n w => by
      have hf_abs : |(n.factorial : ℝ)| = (n.factorial : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
      have hd_abs : |δ ^ 2| = δ ^ 2 := abs_of_nonneg (sq_nonneg δ)
      have h2_abs : |(2 : ℝ)| = 2 := by norm_num
      rw [Real.norm_eq_abs, abs_mul, abs_div, hf_abs, abs_pow, abs_div, hd_abs, abs_mul, h2_abs]
      by_cases hw : w ∈ K
      · have hbi : |z.re * w.re + z.im * w.im| ≤ R * ‖z‖ := by
          have h1 := abs_add_le (z.re * w.re) (z.im * w.im)
          rw [abs_mul, abs_mul] at h1
          have hz' : |z.re| ^ 2 + |z.im| ^ 2 = ‖z‖ ^ 2 := by
            rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
          have hw' : |w.re| ^ 2 + |w.im| ^ 2 = ‖w‖ ^ 2 := by
            rw [sq_abs, sq_abs, Complex.sq_norm, Complex.normSq_apply]; ring
          have hcs : |z.re| * |w.re| + |z.im| * |w.im| ≤ ‖w‖ * ‖z‖ := by
            nlinarith [hz', hw', sq_nonneg (|z.re| * |w.im| - |z.im| * |w.re|),
              sq_nonneg (|z.re| * |w.re| + |z.im| * |w.im| - ‖w‖ * ‖z‖),
              mul_nonneg (norm_nonneg w) (norm_nonneg z),
              abs_nonneg z.re, abs_nonneg z.im, abs_nonneg w.re, abs_nonneg w.im]
          exact (h1.trans hcs).trans (mul_le_mul_of_nonneg_right (hK_norm w hw) (norm_nonneg z))
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      · simp [hh_supp w hw]
    have htsum_eq : HasSum (fun n => ∫ w : ℂ, (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) ^ n / (n.factorial : ℝ) * h w)
        (∫ w : ℂ, ∑' n : ℕ, (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) ^ n / (n.factorial : ℝ) * h w) := by
      refine MeasureTheory.hasSum_integral_of_dominated_convergence
        (fun n w => ((2 * R * ‖z‖ / δ ^ 2) ^ n / (n.factorial : ℝ)) * |h w|)
        (fun n => ((((((Complex.continuous_re.const_mul z.re).add (Complex.continuous_im.const_mul z.im)).const_mul 2).div_const (δ ^ 2)).pow n).div_const (n.factorial : ℝ)).aestronglyMeasurable.mul hh_int.aestronglyMeasurable)
        (fun n => Filter.Eventually.of_forall (hterm_bd n))
        (Filter.Eventually.of_forall fun w => (Real.summable_pow_div_factorial _).mul_right |h w|)
        ?_
        (Filter.Eventually.of_forall fun w => (Summable.of_norm_bounded
          ((Real.summable_pow_div_factorial _).mul_right |h w|) (fun n => hterm_bd n w)).hasSum)
      have heq_b : (fun w : ℂ => ∑' n : ℕ, ((2 * R * ‖z‖ / δ ^ 2) ^ n / (n.factorial : ℝ)) * |h w|) =
          fun w : ℂ => Real.exp (2 * R * ‖z‖ / δ ^ 2) * |h w| := funext fun w => by
        rw [tsum_mul_right, show Real.exp (2 * R * ‖z‖ / δ ^ 2) =
          ∑' n : ℕ, (2 * R * ‖z‖ / δ ^ 2) ^ n / (n.factorial : ℝ) by
            rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
      rw [heq_b]; exact hh_int.norm.const_mul _
    have hg_eq : g z = ∫ w : ℂ, ∑' n : ℕ, (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) ^ n / (n.factorial : ℝ) * h w := by
      dsimp only [g]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      dsimp only
      rw [tsum_mul_right, show Real.exp (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) =
        ∑' n : ℕ, (2 * (z.re * w.re + z.im * w.im) / δ ^ 2) ^ n / (n.factorial : ℝ) by
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]]
    simpa only [hterm_eq, hg_eq] using htsum_eq
  have han : AnalyticOnNhd ℝ g Set.univ := by
    intro z _
    exact hfps.analyticOnNhd z (by simp)
  exact han.contDiff

lemma moll_contDiff_top_complex {δ : ℝ} (hδ : 0 < δ) {f : ℂ → ℂ} {K : Set ℂ} (hK : IsCompact K)
    (hf_int : Integrable f) (hf_supp : ∀ w ∉ K, f w = 0) :
    ContDiff ℝ ⊤ (moll δ f) := by
  have hre := moll_contDiff_top_real hδ hK hf_int.re (fun w hw => by simp [hf_supp w hw])
  have him := moll_contDiff_top_real hδ hK hf_int.im (fun w hw => by simp [hf_supp w hw])
  have heq : moll δ f = fun z => Complex.ofRealCLM (moll δ (fun w => (f w).re) z) +
      Complex.I * Complex.ofRealCLM (moll δ (fun w => (f w).im) z) := by
    ext z; unfold moll
    have hgi : Integrable (fun w : ℂ => gauss δ (z - w) • f w) := by
      refine (hf_int.norm.const_mul ((Real.pi * δ ^ 2)⁻¹)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
      · exact ((gauss_contDiff_top.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
          hf_int.aestronglyMeasurable
      · rw [norm_smul, Real.norm_of_nonneg (gauss_pos hδ _).le]
        refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
        unfold gauss
        exact mul_le_of_le_one_right (by positivity)
          (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (sq_nonneg _)))
    apply Complex.ext
    · have := Complex.reCLM.integral_comp_comm hgi
      have h' : (∫ w : ℂ, gauss δ (z - w) • f w).re = ∫ w : ℂ, gauss δ (z - w) * (f w).re := by
        simpa [Complex.real_smul, smul_eq_mul] using this.symm
      rw [h']; simp [Complex.ofRealCLM_apply]
    · have := Complex.imCLM.integral_comp_comm hgi
      have h' : (∫ w : ℂ, gauss δ (z - w) • f w).im = ∫ w : ℂ, gauss δ (z - w) * (f w).im := by
        simpa [Complex.real_smul, smul_eq_mul] using this.symm
      rw [h']; simp [Complex.ofRealCLM_apply]
  rw [heq]
  exact (Complex.ofRealCLM.contDiff.comp hre).add (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp him))

end Mollify
end GeoFreeBdy
