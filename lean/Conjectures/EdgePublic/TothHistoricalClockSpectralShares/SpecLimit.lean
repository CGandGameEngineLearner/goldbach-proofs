import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.SpecTaylor

noncomputable section
namespace HC10.Sp
open Finset Filter Topology MeasureTheory

lemma poisson_sum (a x : ℝ) : HasSum (fun n => wt a n 0 * x^n) (Real.exp (-(a * (1-x)))) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (a*x)).mul_left (Real.exp (-a))
  rw [← Real.exp_eq_exp_ℝ, ← Real.exp_add,
    show -a+a*x = -(a*(1-x)) by ring] at h
  refine h.congr_fun (fun n => ?_)
  simp only [wt, mul_pow, sub_zero, mul_one]
  ring

lemma spectral_sum {lam a : ℝ} (hl : 0 < lam) (hL : lam ≤ 1) (ha : 0 ≤ a)
    {w : ℝ → ℝ} (hw : ∀ s, 0 ≤ w s) (hi : IntegrableOn w (Set.Icc (0:ℝ) 2)) (v : ℝ) :
    HasSum (fun n => wt a n 0 * (v * ∫ s in (0:ℝ)..2, (1-lam*s)^n*w s))
      (v * ∫ s in (0:ℝ)..2, w s*Real.exp (-(a*(lam*s)))) := by
  let ρ := volume.restrict (Set.Ioc (0:ℝ) 2)
  have iw : Integrable w ρ := hi.mono_set Set.Ioc_subset_Icc_self
  have hp (s : ℝ) : HasSum (fun n => wt a n 0 * w s) (w s) := by
    simpa using (poisson_sum a 1).mul_right (w s)
  let f (n : ℕ) (s : ℝ) := wt a n 0 * ((1-lam*s)^n * w s)
  let g (s : ℝ) := w s * Real.exp (-(a*(lam*s)))
  have h : HasSum (fun n => ∫ s, f n s ∂ρ) (∫ s, g s ∂ρ) := by
    refine hasSum_integral_of_dominated_convergence (F := f) (f := g)
      (fun n s => wt a n 0 * w s) ?_ ?_ (.of_forall fun s => (hp s).summable) ?_ ?_
    · intro n
      have hC : Continuous (fun s : ℝ => (1-lam*s)^n) := by fun_prop
      exact aestronglyMeasurable_const.mul (hC.aestronglyMeasurable.mul iw.aestronglyMeasurable)
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hn : |1-lam*s| ≤ 1 := by
        have hc := mul_le_mul hL hs.2 hs.1.le (by norm_num)
        exact abs_le.mpr ⟨by linarith, sub_le_self _ (mul_nonneg hl.le hs.1.le)⟩
      have hn' : 0 ≤ wt a n 0 := by unfold wt; simp only [sub_zero, mul_one]; positivity
      unfold f
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_of_nonneg hn', abs_of_nonneg (hw s)]
      exact mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (hw s) (pow_le_one₀ (abs_nonneg _) hn)) hn'
    · simp_rw [fun s => (hp s).tsum_eq]
      exact iw
    · filter_upwards with s
      have he := (poisson_sum a (1-lam*s)).mul_right (w s)
      simpa only [sub_sub_cancel, mul_assoc, mul_comm (Real.exp _), f,g] using he
  simp only [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 2)]
  refine (h.mul_left v).congr_fun (fun n => ?_)
  unfold f
  rw [integral_const_mul]
  unfold ρ
  ring

variable {m : ℕ} {A : Type} [MeasurableSpace A]
variable (μ : Fin m → Measure A) [∀ j, IsProbabilityMeasure (μ j)]
variable {F : Vec m A → ℝ}

def ctr (F : Vec m A → ℝ) (x : Vec m A) := F x - ∫ z, F z ∂Measure.pi μ

omit [∀ j, IsProbabilityMeasure (μ j)] in
lemma mc (hm : Measurable F) : Measurable (ctr μ F) := hm.sub measurable_const

lemma bc (hb : ∀ x, |F x| ≤ 1) (x) : |ctr μ F x| ≤ 2 := by
  have h : |∫ z, F z ∂Measure.pi μ| ≤ 1 := by
    have hh := norm_integral_le_of_norm_le_const (μ := Measure.pi μ) (f := F)
      (C := 1) (Filter.Eventually.of_forall fun z => by simpa using hb z)
    simpa using hh
  exact (abs_sub _ _).trans (by linarith only [hb x,h])

lemma ctr_zero (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    (∫ x, ctr μ F x ∂Measure.pi μ) = 0 := by
  have hi : Integrable F (Measure.pi μ) := Integrable.of_bound hm.aestronglyMeasurable 1
    (.of_forall fun x => by simpa using hb x)
  unfold ctr
  rw [integral_sub hi (integrable_const _)]
  simp

lemma ctr_rms (hm : Measurable F) (hb : ∀ x, |F x| ≤ 1) :
    rms μ (ctr μ F) = rms μ F := by
  rw [rms, ctr_zero μ hm hb]
  simp only [sub_zero]
  rfl

lemma spectrum_limit {m : ℕ → ℕ} {A : ℕ → Type} [∀ l, MeasurableSpace (A l)]
    (μ : ∀ l, Fin (m l) → Measure (A l)) [∀ l j, IsProbabilityMeasure (μ l j)]
    (F : ∀ l, ℕ → Vec (m l) (A l) → ℝ) (D : ℕ → ℝ) (u : ∀ l, Fin (m l) → ℝ)
    {lam a v : ℝ} (hl : 0 < lam) (hL : lam ≤ 1) (ha : 0 ≤ a)
    {w : ℝ → ℝ} (hw : ∀ s, 0 ≤ w s) (hi : IntegrableOn w (Set.Icc (0:ℝ) 2))
    (hD : ∀ l, 0 < D l) (hu : ∀ l i, 0 ≤ u l i)
    (hm : ∀ l n, Measurable (F l n)) (hf : ∀ l n x, |F l n x| ≤ 1)
    (hc : ∀ n, Tendsto (fun l => ∫ x, ctr (μ l) (F l 0) x * F l n x ∂Measure.pi (μ l))
      atTop (𝓝 (v * ∫ s in (0:ℝ)..2, (1-lam*s)^n*w s)))
    (hg : ∀ n, Tendsto (fun l => ∫ x, |gen (μ l) (u l) (D l) (F l n) x -
      a * (F l n x - F l (n+1) x)| ∂Measure.pi (μ l)) atTop (𝓝 0)) :
    Tendsto (fun l => covar (μ l) (u l) (D l) (ctr (μ l) (F l 0)) (F l 0) 1)
      atTop (𝓝 (v * ∫ s in (0:ℝ)..2, w s*Real.exp (-(a*(lam*s))))) := by
  let Y (l n : ℕ) := covar (μ l) (u l) (D l) (ctr (μ l) (F l 0)) (F l n)
  let δ (l n : ℕ) := err (μ l) (u l) (D l) a (F l n) (F l (n+1))
  apply taylor_limit ha Y δ _ _ _ _ (spectral_sum hl hL ha hw hi v)
  · intro l n z hz
    exact covar_bound _ _ _ (hu l) (hD l) (bc (μ l) (hf l 0)) (hf l n) hz.1
  · intro l n z hz
    exact covar_der _ _ _ _ (hu l) (hD l) (mc (μ l) (hm l 0)) (bc (μ l) (hf l 0))
      (hm l n) (hf l n) (hm l (n+1)) (hf l (n+1)) hz.1
  · intro n
    simpa only [δ, err, mul_zero] using (hg n).const_mul 2
  · intro n
    simp only [Y,covar,flow_zero,pair_all]
    exact hc n

end HC10.Sp
end
