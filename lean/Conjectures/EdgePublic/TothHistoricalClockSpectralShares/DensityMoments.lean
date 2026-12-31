import Conjectures.EdgePublic.TothHistoricalClockSpectralShares.DensityLinear

noncomputable section
open RefreshPath MeasureTheory Usha414
open scoped Classical
namespace HC10.Density

def moment (w : ℝ → ℝ) (p : ℝ) (n k : ℕ) : ℝ :=
  ∫ s in (0:ℝ)..2, (1-p*s)^n * (1-s)^k * w s

lemma moment_step {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Icc (0:ℝ) 2)) (p : ℝ) (n k : ℕ) :
    moment w p (n+1) k = (1-p) * moment w p n k + p * moment w p n (k+1) := by
  let F (k : ℕ) (s : ℝ) := (1-p*s)^n * (1-s)^k * w s
  have hi (j : ℕ) : IntervalIntegrable (F j) volume (0:ℝ) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num : (0:ℝ) ≤ 2)]
    exact IntegrableOn.continuousOn_mul
      (g := fun s : ℝ => (1-p*s)^n * (1-s)^j) (by fun_prop) hw isCompact_Icc
  unfold moment
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul p,
    ← intervalIntegral.integral_add ((hi k).const_mul (1-p)) ((hi (k+1)).const_mul p)]
  apply intervalIntegral.integral_congr
  intro x _
  unfold F
  ring

variable {Θ : Type} [MeasurableSpace Θ] {ν : Measure Θ} [IsProbabilityMeasure ν]
    {P : Θ → Y} {u g gc : Y → ℝ} {p : ℝ}

lemma correlation_step (hP : Measurable P) (hs : ∀ᵐ θ ∂ν, State (P θ))
    (hgc : Integrable (fun θ => gc (P θ)) ν) (hu : Col u) (k : ℕ) :
    (∫ θ, gc (P θ) * (kernel^[k] (op p u)) (P θ) ∂ν) =
      (1-p) * (∫ θ, gc (P θ) * (kernel^[k] u) (P θ) ∂ν)
        + p * ∫ θ, gc (P θ) * (kernel^[k+1] u) (P θ) ∂ν := by
  have hi (j : ℕ) : Integrable (fun θ => gc (P θ) * (kernel^[j] u) (P θ)) ν := by
    have h := kernel_it hu j
    exact hgc.mul_bdd (c := 1) (colIntegrable h hP hs).aestronglyMeasurable
      (hs.mono fun θ hθ => (Real.norm_eq_abs _).trans_le (h.2 _ hθ))
  rw [← integral_const_mul, ← integral_const_mul p,
    ← integral_add ((hi k).const_mul (1-p)) ((hi (k+1)).const_mul p)]
  apply integral_congr_ae
  filter_upwards [hs] with θ hθ
  rw [kernel_step hu p k _ hθ]
  ring

lemma mixed_moment (hP : Measurable P) (hs : ∀ᵐ θ ∂ν, State (P θ))
    (hgc : Integrable (fun θ => gc (P θ)) ν)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : Col g)
    {w : ℝ → ℝ} (hw : IntegrableOn w (Set.Icc (0:ℝ) 2))
    (hi : ∀ k : ℕ, (∫ θ, gc (P θ) * (kernel^[k] g) (P θ) ∂ν) =
      ∫ s in (0:ℝ)..2, (1-s)^k * w s)
    (n k : ℕ) :
    (∫ θ, gc (P θ) * (kernel^[k] ((op p)^[n] g)) (P θ) ∂ν) = moment w p n k := by
  induction n generalizing k with
  | zero =>
    simp only [Function.iterate_zero_apply, moment, pow_zero, one_mul, hi]
  | succ n ih =>
    rw [Function.iterate_succ_apply', correlation_step hP hs hgc (op_it hp hp' hg n),
      ih k, ih (k+1), moment_step hw]

lemma correlation_center (hP : Measurable P) (hs : ∀ᵐ θ ∂ν, State (P θ))
    (hgc : Integrable (fun θ => gc (P θ)) ν) (hg : Col g)
    (hz : (∫ θ, gc (P θ) ∂ν) = 0) {a : ℝ} (he : gc = fun z => g z-a) (k : ℕ) :
    (∫ θ, gc (P θ) * (kernel^[k] gc) (P θ) ∂ν) =
      (∫ θ, gc (P θ) * (kernel^[k] g) (P θ) ∂ν) := by
  have h := kernel_it hg k
  have hi : Integrable (fun θ => gc (P θ) * (kernel^[k] g) (P θ)) ν :=
    hgc.mul_bdd (c := 1) (colIntegrable h hP hs).aestronglyMeasurable
      (hs.mono fun θ hθ => (Real.norm_eq_abs _).trans_le (h.2 _ hθ))
  calc
    _ = ∫ θ, gc (P θ) * (kernel^[k] g) (P θ) - gc (P θ) * a ∂ν := by
      apply integral_congr_ae
      filter_upwards [hs] with θ hθ
      rw [he, kernel_center hg a k _ hθ, mul_sub]
    _ = _ := by rw [integral_sub hi (hgc.mul_const a), integral_mul_const, hz, zero_mul, sub_zero]

end HC10.Density
end
