import Mathlib

noncomputable section
namespace GSQ
open MeasureTheory

def bump (s : ℝ) : ℝ := Real.smoothTransition ((4 - s) / 3)

def cap (t u : ℝ) : ℝ := bump (4 * (1 - u) / (max 1 (1 + u) * t ^ 2))

def window (T : ℝ) (p : ℂ) : ℝ := bump (‖p‖ ^ 2 / T ^ 2)

def b (R : ℝ) (p : ℂ) : ℝ := Real.sqrt (1 + ‖p‖ ^ 2 / (4 * R ^ 2))

def rho (R : ℝ) (p : ℂ) : ℝ := 1 / (4 * Real.pi * b R p ^ 4)

def nu {n : ℕ} (x : Fin n → ℂ) (R : ℝ) (f : ℂ → ℝ) : ℝ :=
  (∑ i, f (x i)) - ∫ p : ℂ, f p * rho R p

def pot {n : ℕ} (x : Fin n → ℂ) (R C : ℝ) (p : ℂ) : ℝ :=
  (∑ i, Real.log ‖p - x i‖) - (n : ℝ) * Real.log (b R p) + C

def lap (f : ℂ → ℝ) (p : ℂ) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ f z 1) p 1 +
  fderiv ℝ (fun z => fderiv ℝ f z Complex.I) p Complex.I

lemma b_ge_one (R : ℝ) (p : ℂ) : 1 ≤ b R p := by
  unfold b
  exact Real.one_le_sqrt.mpr (by simp only [le_add_iff_nonneg_right]; positivity)

lemma b_pos (R : ℝ) (p : ℂ) : 0 < b R p := lt_of_lt_of_le zero_lt_one (b_ge_one R p)

lemma b_sq (R : ℝ) (p : ℂ) : b R p ^ 2 = 1 + ‖p‖ ^ 2 / (4 * R ^ 2) :=
  Real.sq_sqrt (by positivity)

lemma rho_pos (R : ℝ) (p : ℂ) : 0 < rho R p := by
  have h := b_pos R p
  unfold rho
  positivity

end GSQ
