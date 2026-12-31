import Mathlib

theorem Conjectures.Goldbach.FareyDivisorMeanDoubleCount : (∀ n H d : ℕ, H ≤ n →
  let I := Finset.Icc ((n+2)/3) ((2*n)/3)
  let A := fun (y d : ℕ) => (I.filter (fun u => u.Coprime n ∧ d ∣ u*(n-u) ∧
    ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1)).card
  let Y := Finset.range (n-H+1)
  (∑ y ∈ Y, (A y d : ℝ)) =
    ∑ u ∈ I.filter (fun u => u.Coprime n ∧ d ∣ u*(n-u)),
      ((Y.filter (fun y => ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1)).card : ℝ)) := by
  intro n H d _hH
  show (∑ y ∈ Finset.range (n-H+1),
      (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter
        (fun u => u.Coprime n ∧ d ∣ u*(n-u) ∧
          ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1)).card : ℝ)) =
    ∑ u ∈ (Finset.Icc ((n+2)/3) ((2*n)/3)).filter
        (fun u => u.Coprime n ∧ d ∣ u*(n-u)),
      (((Finset.range (n-H+1)).filter
        (fun y => ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1)).card : ℝ)
  have hlhs : (∑ y ∈ Finset.range (n-H+1),
      (((Finset.Icc ((n+2)/3) ((2*n)/3)).filter
        (fun u => u.Coprime n ∧ d ∣ u*(n-u) ∧
          ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1)).card : ℝ)) =
      ∑ y ∈ Finset.range (n-H+1), ∑ u ∈ Finset.Icc ((n+2)/3) ((2*n)/3),
        (if (u.Coprime n ∧ d ∣ u*(n-u) ∧
          ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1) then (1 : ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro y _
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro u _
    by_cases h : u.Coprime n ∧ d ∣ u*(n-u) ∧
        ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1 <;> simp [h]
  have hrhs : (∑ u ∈ (Finset.Icc ((n+2)/3) ((2*n)/3)).filter
        (fun u => u.Coprime n ∧ d ∣ u*(n-u)),
      (((Finset.range (n-H+1)).filter
        (fun y => ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1)).card : ℝ)) =
      ∑ u ∈ Finset.Icc ((n+2)/3) ((2*n)/3),
        ∑ y ∈ Finset.range (n-H+1),
          (if (u.Coprime n ∧ d ∣ u*(n-u) ∧
            ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1) then (1 : ℝ) else 0) := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro u _
    by_cases hcond : u.Coprime n ∧ d ∣ u*(n-u)
    · rw [if_pos hcond, Finset.card_filter]
      push_cast
      apply Finset.sum_congr rfl
      intro y _
      by_cases hq : ∃ a ∈ Finset.Ico y (y+H), a*u % n = 1
      · rw [if_pos hq, if_pos ⟨hcond.1, hcond.2, hq⟩]
      · rw [if_neg hq, if_neg (fun h => hq h.2.2)]
    · rw [if_neg hcond]
      symm
      apply Finset.sum_eq_zero
      intro y _
      rw [if_neg (fun h => hcond ⟨h.1, h.2.1⟩)]
  rw [hlhs, hrhs, Finset.sum_comm]
