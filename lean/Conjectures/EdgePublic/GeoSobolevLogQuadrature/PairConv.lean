import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic

noncomputable section
namespace GSQ
open MeasureTheory Metric

def pairDecay (p : ℂ) : ℝ := (1 + ‖p‖) ^ (-(3:ℝ))

def pairConvCost : ℝ := ∫ z : ℂ, pairDecay z

lemma pairDecay_pos (p : ℂ) : 0 < pairDecay p := by
  unfold pairDecay
  positivity

lemma pairDecay_le (p : ℂ) : ‖pairDecay p‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (pairDecay_pos p).le]
  exact Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (norm_nonneg _))
    (by norm_num)

lemma pairDecay_cont : Continuous pairDecay := by
  unfold pairDecay
  exact (continuous_const.add continuous_norm).rpow_const (fun p => Or.inl
    (by positivity : (1:ℝ) + ‖p‖ ≠ 0))

lemma pairDecay_int : Integrable pairDecay :=
  integrable_one_add_norm (by norm_num : (Module.finrank ℝ ℂ : ℝ) < 3)

lemma pairConvCost_pos : 0 < pairConvCost :=
  integral_pos_of_integrable_nonneg_ne_zero pairDecay_cont pairDecay_int
    (fun p => (pairDecay_pos p).le) (pairDecay_pos 0).ne'

lemma pairDecay_row (s : Set ℂ) (p : ℂ) :
    (∫ q in s, pairDecay (p-q)) ≤ pairConvCost := by
  have hi : Integrable (fun q : ℂ => pairDecay (p-q)) := pairDecay_int.comp_sub_left p
  exact (setIntegral_le_integral hi (Filter.Eventually.of_forall fun q =>
    (pairDecay_pos (p-q)).le)).trans_eq (integral_sub_left_eq_self pairDecay volume p)

lemma pair_abs_int {μ : Measure ℂ} [IsFiniteMeasure μ] {F : ℂ → ℝ}
    (hf : Integrable (fun p => (F p)^2) μ) :
    Integrable (fun p => |F p|) μ := by
  have hm : AEStronglyMeasurable (fun p => |F p|) μ := by
    simpa only [Function.comp_def,Real.sqrt_sq_eq_abs] using
      Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
  apply ((integrable_const (μ:=μ) (1:ℝ)).add hf).mono' hm
  filter_upwards with p
  rw [Real.norm_eq_abs,abs_abs]
  change |F p| ≤ 1 + (F p)^2
  nlinarith [sq_nonneg (|F p| - 1),sq_abs (F p)]

lemma pair_conv_integrable {μ : Measure ℂ} [IsFiniteMeasure μ] {F : ℂ → ℝ}
    (hf : Integrable (fun p => (F p)^2) μ) :
    Integrable (fun z : ℂ × ℂ => |F z.1| * |F z.2| * pairDecay (z.1-z.2)) (μ.prod μ) := by
  have hi := pair_abs_int hf
  apply (hi.mul_prod hi).mul_bdd
    (pairDecay_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun z => pairDecay_le _

lemma pair_conv_total {s : Set ℂ} [IsFiniteMeasure (volume.restrict s)] {F : ℂ → ℝ}
    (hf : IntegrableOn (fun p => (F p)^2) s) :
    (∫ z : ℂ × ℂ, |F z.1| * |F z.2| * pairDecay (z.1-z.2)
      ∂(volume.restrict s).prod (volume.restrict s)) ≤
      pairConvCost * ∫ p in s, (F p)^2 := by
  let μ : Measure ℂ := volume.restrict s
  let L (z : ℂ × ℂ) := F z.1 ^ 2 * pairDecay (z.1-z.2)
  have hL : Integrable L (μ.prod μ) := by
    exact ((show Integrable (fun p : ℂ => (F p)^2) μ from hf).comp_fst μ).mul_bdd
      (pairDecay_cont.comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => pairDecay_le _)
  have hbound : (∫ z, L z ∂μ.prod μ) ≤ pairConvCost * ∫ p in s, (F p)^2 := by
    rw [integral_prod L hL,← integral_const_mul]
    apply integral_mono hL.integral_prod_left
      ((show Integrable (fun p : ℂ => (F p)^2) μ from hf).const_mul _)
    intro p
    simp only [L,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (pairDecay_row s p) (sq_nonneg _)).trans_eq
      (mul_comm _ _)
  have hi := pair_conv_integrable (μ:=μ) (F:=F) hf
  have hh : (∫ z : ℂ × ℂ, |F z.1| * |F z.2| * pairDecay (z.1-z.2) ∂μ.prod μ) ≤
      ∫ z, (L z + L z.swap) / 2 ∂μ.prod μ := by
    apply integral_mono hi ((hL.add hL.swap).div_const _)
    intro z
    change _ ≤ (L z + L z.swap) / 2
    simp only [L,Prod.fst_swap,Prod.snd_swap,pairDecay,norm_sub_rev z.2 z.1]
    have he : 2 * (|F z.1| * |F z.2|) ≤ F z.1 ^ 2 + F z.2 ^ 2 := by
      nlinarith only [sq_nonneg (|F z.1| - |F z.2|),sq_abs (F z.1),sq_abs (F z.2)]
    linarith only [mul_le_mul_of_nonneg_right he
      (show 0 ≤ (1+‖z.1-z.2‖)^(-(3:ℝ)) by positivity)]
  have hLs : Integrable (fun z => L z.swap) (μ.prod μ) := hL.swap
  rw [integral_div, integral_add hL hLs,integral_prod_swap L] at hh
  exact hh.trans ((show ((∫ z, L z ∂μ.prod μ) + ∫ z, L z ∂μ.prod μ) / 2 =
    (∫ z, L z ∂μ.prod μ) by ring).le.trans hbound)

theorem pair_conv_ball {F : ℂ → ℝ} {c : ℂ} {D : ℝ}
    (hf : IntegrableOn (fun p => (F p)^2) (ball c D)) :
    (∫ p in ball c D, ∫ q in ball c D, |F p| * |F q| * (1+‖p-q‖)^(-(3:ℝ))) ≤
      pairConvCost * ∫ p in ball c D, (F p)^2 := by
  have : IsFiniteMeasure (volume.restrict (ball c D)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := pair_conv_integrable (μ:=volume.restrict (ball c D)) (F:=F) hf
  exact (integral_prod _ hi).symm.le.trans (pair_conv_total hf)

end GSQ
