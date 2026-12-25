import Conjectures.Bsd.ClosureRcCoreP331V1

open MeasureTheory Finset Conjectures.Bsd.RcCoreP331V1.MwBallet
/- For a nonnegative summable family, if the Bochner integral of
the sum were undefined, the integral series would have sum zero.
Every summand would then vanish almost everywhere. -/

theorem Conjectures.Bsd.RcCoreP331BalletFundsMoment : (Conjectures.Bsd.RcCoreP331V1.MwBallet.BalletMomentSignalsProp) := by
  refine ⟨?_,?_,?_⟩
  · intro X _ μ f g a b hf hg
    constructor
    · refine ⟨hf.integrable.add hg.integrable,?_⟩
      rw [integral_add hf.integrable hg.integrable]
      exact add_le_add hf.bound hg.bound
    · intro hb
      refine ⟨hf.integrable.const_mul b,?_⟩
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hf.bound hb
  · intro X _ μ f c _ hp h _ hc
    have pos (i) : 0 ≤ ∫ x, f i x ∂μ := integral_nonneg (hp i)
    have ss : Summable (fun i => ∫ x, f i x ∂μ) :=
      Summable.of_nonneg_of_le pos (fun i => (h i).bound) hc
    have ns : Summable (fun i => ∫ x, ‖f i x‖ ∂μ) := by
      simpa only [Real.norm_of_nonneg (hp _ _)] using ss
    have eq := integral_tsum_of_summable_integral_norm (fun i => (h i).integrable) ns
    constructor
    · by_contra hn
      rw [integral_undef hn] at eq
      have zero (i) : f i =ᵐ[μ] 0 := by
        apply (integral_eq_zero_iff_of_nonneg (hp i) (h i).integrable).mp
        exact le_antisymm ((ss.le_tsum i fun j _ => pos j).trans eq.le) (pos i)
      apply hn
      apply (integrable_zero X ℝ μ).congr
      filter_upwards [ae_all_iff.mpr zero] with x hx
      simp only [Pi.zero_apply] at hx ⊢
      simp only [hx,tsum_zero]
    · rw [←eq]
      exact ss.tsum_le_tsum (fun i => (h i).bound) hc
  · intro I _ w f s hw hn
    have shift : weightedMean w (fun i => f i + s) = weightedMean w f + s := by
      simp only [weightedMean,mul_add,sum_add_distrib,←sum_mul,hn,one_mul]
    have scale : weightedMean w (fun i => s * f i) = s * weightedMean w f := by
      unfold weightedMean
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring
    unfold weightedVar
    refine ⟨?_,?_,sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _)⟩
    · rw [shift]
      exact sum_congr rfl fun i _ => by ring
    · rw [scale,mul_sum]
      exact sum_congr rfl fun i _ => by ring
