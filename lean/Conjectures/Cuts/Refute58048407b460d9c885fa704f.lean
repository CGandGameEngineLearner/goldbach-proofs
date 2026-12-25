import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

theorem Conjectures.Cuts.Refute58048407b460d9c885fa704f : ¬ (Conjectures.Bsd.UpperAirSqVfV1.Ballet.SvStickyMeshInterval) := by
  -- Every element can move right inside the interval, but its supremum is only 1.
  intro h
  have e : sSup (Set.Iio (1 : ℝ)) = 2 := by
    apply h.2.2 2 _ (by norm_num) (show (0 : ℝ) < 1 by norm_num)
    · intro t ht
      change t < 1 at ht
      linarith
    · intro t ht _
      change t < 1 at ht
      refine ⟨(1 - t) / 2, by linarith, by linarith, ?_⟩
      change t + (1 - t) / 2 < 1
      linarith
  have b : sSup (Set.Iio (1 : ℝ)) ≤ 1 := by
    apply csSup_le ⟨0, show (0 : ℝ) < 1 by norm_num⟩
    intro t ht
    exact le_of_lt (show t < 1 from ht)
  linarith
