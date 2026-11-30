import Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f
import Conjectures.Cuts.Taska48869ceee23c3f6d0b5034a
import Conjectures.Cuts.Task7297637066adea8289a754b2

theorem Conjectures.Cuts.Taskb3183652d68724342e7abcdc : ∀ (x1 : ℝ), (10 : ℝ) ^ (6 : ℕ) ≤ x1 → x1 ≤ (10 : ℝ) ^ (10 : ℕ) → -(0.94 * √x1) ≤ Chebyshev.psi x1 - x1 ∧ (0 : ℝ) ≤ x1 := by
  intro x hlo hhi
  refine ⟨?_, (by norm_num : (0 : ℝ) ≤ 10 ^ (6 : ℕ)).trans hlo⟩
  apply (abs_le.mp ?_).1
  by_cases small : x ≤ (10 : ℝ) ^ (8 : ℕ)
  · exact Conjectures.Cuts.Task7297637066adea8289a754b2 x hlo small
  have hstart : (10 : ℝ) ^ (8 : ℕ) ≤ x := le_of_not_ge small
  by_cases mid : x ≤ (10 : ℝ) ^ (9 : ℕ)
  · exact Conjectures.Cuts.Taskd0712c4ca43248f8e8510a7f x hstart mid
  · exact (Conjectures.Cuts.Taska48869ceee23c3f6d0b5034a x (le_of_not_ge mid) hhi).1

