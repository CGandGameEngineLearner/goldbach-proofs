import Mathlib

/-- Source: EDGE-Public, `function-field-ramanujan-and-reciprocity`,
`04-temperedness/paper.md#L210` (Volume 4, S3; C3 generic temperedness).
A null sequence satisfying `f (n+1) = z * f n` with `1 ≤ ‖z‖` vanishes identically,
in particular on the unit circle. -/
theorem Conjectures.GeneralizedRamanujan.ShiftBoundary : (by
  classical
  exact ∀ (z : ℂ) (f : ℕ → ℂ), 1 ≤ ‖z‖ → (∀ n, f (n+1)=z*f n) → Filter.Tendsto f Filter.atTop (nhds 0) → f=0) := by
  intro z f hz hrec hlim
  -- closed form of the orbit: f n = z^n * f 0
  have hpow : ∀ n : ℕ, f n = z ^ n * f 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hrec n, ih, pow_succ]
      ring
  -- the norms tend to 0
  have hnorm : Filter.Tendsto (fun n => ‖f n‖) Filter.atTop (nhds 0) := by
    have := hlim.norm
    simpa using this
  -- every term dominates the initial term in norm
  have hle : ∀ n : ℕ, ‖f 0‖ ≤ ‖f n‖ := by
    intro n
    rw [hpow n, norm_mul, norm_pow]
    calc ‖f 0‖ = 1 * ‖f 0‖ := by ring
      _ ≤ ‖z‖ ^ n * ‖f 0‖ := by
        gcongr
        exact one_le_pow₀ hz
  -- squeeze: ‖f 0‖ ≤ lim ‖f n‖ = 0
  have h0 : ‖f 0‖ ≤ 0 := ge_of_tendsto' hnorm hle
  have hf0 : f 0 = 0 := by
    have hz0 : ‖f 0‖ = 0 := le_antisymm h0 (norm_nonneg _)
    exact norm_eq_zero.mp hz0
  funext n
  simp [hpow n, hf0]
