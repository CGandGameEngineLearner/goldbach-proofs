import Mathlib

theorem Conjectures.MolsTen.SchnorrSpecialSoundnessExtraction : ∀ (r x s1 s2 c1 c2 : ℝ), s1 = r + c1 * x → s2 = r + c2 * x → c1 ≠ c2 → x = (s1 - s2) / (c1 - c2) ∧ s1 - s2 = (c1 - c2) * x := by
  intro r x s1 s2 c1 c2 h1 h2 hc
  have hdiff : s1 - s2 = (c1 - c2) * x := by
    rw [h1, h2]
    ring
  refine ⟨?_, hdiff⟩
  rw [eq_div_iff (sub_ne_zero.mpr hc)]
  rw [hdiff]
  ring
