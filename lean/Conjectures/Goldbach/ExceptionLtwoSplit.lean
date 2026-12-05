import Mathlib

theorem Conjectures.Goldbach.ExceptionLtwoSplit :
    ∀ (I : Finset ℕ) (e h : ℕ → ℝ),
      Finset.sum I (fun n => (e n+h n)^2) ≤ 2*(Finset.sum I (fun n => (e n)^2)+Finset.sum I (fun n => (h n)^2)) := by
  intro I e h
  have hpt : ∀ n ∈ I, (e n + h n)^2 ≤ 2*((e n)^2 + (h n)^2) := by
    intro n hn
    nlinarith [sq_nonneg (e n - h n)]
  calc Finset.sum I (fun n => (e n+h n)^2)
      ≤ Finset.sum I (fun n => 2*((e n)^2 + (h n)^2)) := Finset.sum_le_sum hpt
  _ = 2*(Finset.sum I (fun n => (e n)^2) + Finset.sum I (fun n => (h n)^2)) := by
      rw [Finset.sum_congr rfl (fun n hn => by ring : ∀ n ∈ I, 2*((e n)^2+(h n)^2) = 2*(e n)^2 + 2*(h n)^2)]
      rw [Finset.sum_add_distrib]
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
