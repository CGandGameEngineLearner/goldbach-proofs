import GbFiniteRayPairProjection
import GbProjectedDivisorColumns

namespace GoldbachPoissonColumnWindowNormalization

open OAI.CompletedHeight OAI.FourierBridge Filter Set
open scoped ContDiff Topology

noncomputable def reciprocalSqrtWindow (W : ℝ → ℂ) (x : ℝ) : ℂ := (Real.sqrt x : ℂ)⁻¹ * W x

theorem support_reciprocal_sqrt_window (W : ℝ → ℂ) :
    Function.support (reciprocalSqrtWindow W) ⊆ Function.support W := by
  intro x hx
  apply Function.mem_support.mpr
  intro h
  exact hx (by rw [reciprocalSqrtWindow, h, mul_zero])

theorem reciprocal_sqrt_window_smooth (W : ℝ → ℂ) (a b : ℝ) (ha : 0 < a)
    (hS : Function.support W ⊆ Set.Icc a b) (hW : ContDiff ℝ ∞ W) :
    ContDiff ℝ ∞ (reciprocalSqrtWindow W) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · have hc : ContDiffAt ℝ ∞ (fun t : ℝ => (Real.sqrt t : ℂ)) x :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp x (Real.contDiffAt_sqrt hx.ne')
    exact (hc.inv (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hx).ne')).mul hW.contDiffAt
  · have he : ∀ᶠ t in 𝓝 x, t < a := gt_mem_nhds ((le_of_not_gt hx).trans_lt ha)
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    have hw : W t = 0 := by
      by_contra h
      exact (not_le_of_gt ht) (hS h).1
    rw [reciprocalSqrtWindow, hw, mul_zero]

theorem log_argument_neg (θ x : ℝ) : logPhase θ (-x) = logPhase (-θ) x := by
  unfold logPhase
  congr 1
  push_cast
  ring

/-- The actual inverse square root of the column norm gives one scalar
normalization and a single fixed smooth window for the reciprocal kernel. -/
theorem norm_denom_log_phase_eq (W : ℝ → ℂ) (θ N Y : ℝ) (hN : 0 < N) (hY : 0 < Y) :
    (W (N / Y) / (Real.sqrt N : ℂ)) * logPhase θ (-Real.log (N / Y)) =
      (Real.sqrt Y : ℂ)⁻¹ * normTwistedSource (reciprocalSqrtWindow W) (-θ) (N / Y) := by
  rw [log_argument_neg, normTwistedSource, reciprocalSqrtWindow, Real.sqrt_div hN.le, Complex.ofReal_div]
  have hN0 : (Real.sqrt N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hN).ne'
  have hY0 : (Real.sqrt Y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hY).ne'
  field_simp [hN0, hY0]

theorem supported_column_log_bound {W : ℝ → ℂ} {a b x : ℝ} (ha : 0 < a)
    (hs : Function.support W ⊆ Set.Icc a b) (hx : W x ≠ 0) :
    |Real.log x| ≤ max |Real.log a| |Real.log b| := by
  obtain ⟨hax, hxb⟩ := hs hx
  have h₁ := Real.log_le_log ha hax
  have h₂ := Real.log_le_log (ha.trans_le hax) hxb
  apply abs_le.mpr
  constructor
  · have hA := neg_le_neg (le_max_left |Real.log a| |Real.log b|)
    exact hA.trans ((neg_abs_le _).trans h₁)
  · exact h₂.trans ((le_abs_self _).trans (le_max_right |Real.log a| |Real.log b|))

#print axioms reciprocal_sqrt_window_smooth
#print axioms norm_denom_log_phase_eq
#print axioms supported_column_log_bound

end GoldbachPoissonColumnWindowNormalization
