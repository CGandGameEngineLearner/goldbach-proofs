import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairConv
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PotSquare

noncomputable section
namespace GSQ
open MeasureTheory Metric

theorem pair_conv_ball_integrable {F : ℂ → ℝ} {c : ℂ} {D : ℝ}
    (hf : IntegrableOn (fun p => (F p)^2) (ball c D)) :
    Integrable (fun z : ℂ × ℂ => |F z.1| * |F z.2| * (1+‖z.1-z.2‖)^(-(3:ℝ)))
      ((volume.restrict (ball c D)).prod (volume.restrict (ball c D))) ∧
    IntegrableOn (fun p => ∫ q in ball c D, |F p| * |F q| * (1+‖p-q‖)^(-(3:ℝ)))
      (ball c D) ∧
    ∀ p, IntegrableOn (fun q => |F p| * |F q| * (1+‖p-q‖)^(-(3:ℝ))) (ball c D) := by
  have : IsFiniteMeasure (volume.restrict (ball c D)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi := pair_conv_integrable (μ:=volume.restrict (ball c D)) (F:=F) hf
  refine ⟨hi,hi.integral_prod_left,fun p => ?_⟩
  exact ((pair_abs_int (μ:=volume.restrict (ball c D)) (F:=F) hf).const_mul |F p|).mul_bdd
    (pairDecay_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => pairDecay_le _)

theorem pair_conv_bound {F : ℂ → ℝ} {K : ℂ → ℂ → ℝ} {c : ℂ} {D A : ℝ}
    (hf : IntegrableOn (fun p => (F p)^2) (ball c D)) (hA : 0 ≤ A)
    (hz : ∀ x y, x ∉ ball c D ∨ y ∉ ball c D → K x y = 0)
    (hK : ∀ x y, |K x y| ≤ A * (1+‖x-y‖)^(-(3:ℝ))) :
    |∫ y, ∫ x, F y * (F x * K x y)| ≤ A * pairConvCost * ∫ y in ball c D, (F y)^2 := by
  obtain ⟨_,ho,hi⟩ := pair_conv_ball_integrable hf
  have he : (∫ y, ∫ x, F y * (F x * K x y)) =
      ∫ y in ball c D, ∫ x in ball c D, F y * (F x * K x y) := by
    have hy (y : ℂ) (h : y ∉ ball c D) : (∫ x, F y * (F x * K x y)) = 0 := by
      simp [fun x => hz x y (.inr h)]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hy]
    apply integral_congr_ae
    filter_upwards with y
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x h => by
      rw [hz x y (.inl h),mul_zero,mul_zero]
  rw [he,← Real.norm_eq_abs,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pair_conv_ball hf) hA)
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (ho.const_mul A)
  filter_upwards with y
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi y).const_mul A)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_mul,abs_mul,norm_sub_rev y x]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hK x y) (abs_nonneg _))
    (abs_nonneg _)).trans_eq (by ring)

theorem pair_conv_local_bound {F : ℂ → ℝ} {K : ℂ → ℂ → ℝ} {c : ℂ} {B T C A Q : ℝ}
    (hf : LocalSq F c (B*T) C) (hA : 0 ≤ A) (hT : 0 < T)
    (hz : ∀ x y, x ∉ ball c (B*T) ∨ y ∉ ball c (B*T) → K x y = 0)
    (hK : ∀ x y, |K x y| ≤ (A / T^2) * (1+‖x-y‖)^(-(3:ℝ)))
    (he : (∫ y, ∫ x, F y * (F x * K x y)) = (2*Real.pi)^2 * Q) :
    |Q| ≤ A * (pairConvCost * C * B^2 / (2*Real.pi)^2) := by
  have hP := pairConvCost_pos
  have h := (pair_conv_bound hf.1 (by positivity) hz hK).trans
    (mul_le_mul_of_nonneg_left hf.2 (by positivity))
  rw [he,abs_mul,abs_of_nonneg (sq_nonneg _),mul_comm ((2*Real.pi)^2)] at h
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity : 0 < (2*Real.pi)^2)).mpr
  exact h.trans_eq (by field_simp)

end GSQ
