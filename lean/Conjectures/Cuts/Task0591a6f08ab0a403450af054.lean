import Conjectures.Cuts.Task16e69cc98eb5e79078b13618
import Conjectures.Cuts.Task5aaad173885db78a4f9c8fa7
import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f
import Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed

theorem Conjectures.Cuts.Task0591a6f08ab0a403450af054 :
    (∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) →
      |Chebyshev.psi x1 - x1| ≤ 0.94 * √x1) := by
  intro x1 hlo hhi
  by_cases h8 : x1 ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact abs_le.mpr ⟨Conjectures.Cuts.Task5aaad173885db78a4f9c8fa7 x1 hlo h8,
      Conjectures.Cuts.Task16e69cc98eb5e79078b13618 x1 hlo h8⟩
  · by_cases h9 : x1 ≤ (10 : ℝ) ^ (9 : ℕ)
    · exact Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x1 (le_of_not_ge h8) h9
    · exact Conjectures.Cuts.Task670f9d4e3ff2b80ff35d23ed x1 (le_of_not_ge h9) hhi
