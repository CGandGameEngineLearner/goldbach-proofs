import Conjectures.EdgePublic.TothHiddenClockThreshold.Testing

namespace Hide801
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
open TorusModel BallDecouplingQ31 WindowCouplingQ31
open MeasureTheory Filter Topology Finset Equiv
open scoped Classical
noncomputable section


variable {W : Type} [MeasurableSpace W] (ρ : Measure W) [IsProbabilityMeasure ρ]

def centered (g : W → ℝ) (w : W) := (g w - ∫ v, g v ∂ρ) / 2

lemma ctr_int {g : W → ℝ} (h : TestBound g) : Integrable g ρ :=
  Integrable.of_bound h.1.aestronglyMeasurable 1
    (ae_of_all _ fun w => (Real.norm_eq_abs _).trans_le (h.2 w))

lemma ctr_bound {g : W → ℝ} (h : TestBound g) : |∫ v, g v ∂ρ| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  have hpt : ∀ᵐ v ∂ρ, ‖g v‖ ≤ 1 :=
    ae_of_all _ fun v => (Real.norm_eq_abs _).trans_le (h.2 v)
  simpa using norm_integral_le_of_norm_le_const hpt

lemma centered_bound {g : W → ℝ} (h : TestBound g) : TestBound (centered ρ g) := by
  refine ⟨(h.1.sub measurable_const).div_const _,fun w => ?_⟩
  unfold centered
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_one (by norm_num)]
  exact (abs_sub _ _).trans ((add_le_add (h.2 w) (ctr_bound ρ h)).trans (by norm_num))

lemma centered_zero {g : W → ℝ} (h : TestBound g) :
    (∫ w, centered ρ g w ∂ρ) = 0 := by
  unfold centered
  rw [integral_div,integral_sub (ctr_int ρ h) (integrable_const _)]
  simp

lemma ctr_mul {g F : W → ℝ} (hg : TestBound g) (hF : TestBound F) :
    Integrable (fun w => g w * F w) ρ :=
  Integrable.of_bound (hg.1.mul hF.1).aestronglyMeasurable 1
    (ae_of_all _ fun w => by
      rw [Real.norm_eq_abs,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hg.2 _)).trans (hF.2 _))

lemma ctr_eq {g F : W → ℝ} (hg : TestBound g) (hF : TestBound F) (I : ℝ) :
    (∫ w, g w * (F w - I) ∂ρ) =
    2 * (∫ w, centered ρ g w * F w ∂ρ) +
      (∫ w, g w ∂ρ) * ((∫ w, F w ∂ρ) - I) := by
  simp only [centered,div_mul_eq_mul_div,sub_mul,mul_sub]
  rw [integral_sub (ctr_mul ρ hg hF) ((ctr_int ρ hg).mul_const _),
    integral_div, integral_sub (ctr_mul ρ hg hF) ((ctr_int ρ hF).const_mul _),
    integral_mul_const,integral_const_mul]
  ring

lemma centered_limit {F g : ℕ → W → ℝ} {I : ℝ}
    (hF : ∀ l, TestBound (F l)) (hg : ∀ l, TestBound (g l))
    (ht : Tendsto (fun l => ∫ w, F l w ∂ρ) atTop (𝓝 I))
    (hz : Tendsto (fun l => ∫ w, centered ρ (g l) w * F l w ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun l => ∫ w, g l w * (F l w - I) ∂ρ) atTop (𝓝 0) := by
  have hh : Tendsto (fun l => (∫ w, g l w ∂ρ) * ((∫ w, F l w ∂ρ) - I)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun l => |(∫ w, F l w ∂ρ) - I|) atTop (𝓝 0) := by
      simpa using (ht.sub_const I).abs
    refine squeeze_zero_norm (fun l => ?_) h0
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ctr_bound ρ (hg l))
  have h := (hz.const_mul 2).add hh
  rw [mul_zero,zero_add] at h
  exact h.congr' (Eventually.of_forall fun l => (ctr_eq ρ (hg l) (hF l) I).symm)

end
end Hide801
