import Mathlib
import Conjectures.Oeis.AngeliniPowerEnvelope.PowerBound

theorem Conjectures.Oeis.AngeliniPowerEnvelope : (by
  exact (∃ s : ℝ, 0 < s ∧ s < 1 ∧ ((2:ℝ)^s)^3 = 2*((2:ℝ)^s+1) ∧
    ∀ a : ℕ → ℕ, a 0 = 0 → a 1 = 1 →
    (∀ j : ℕ, a (2*j) = a j) →
    (∀ j : ℕ, 0 < j → a (2*j+1) =
      if a (2*j-1) > a j then a (2*j-1) - a j else a (2*j-1) + a j) →
    ∀ n : ℕ, (a n : ℝ) * (4:ℝ)^s ≤ 2*((n:ℝ)+1)^s ∧
      ((a n : ℝ) * (4:ℝ)^s = 2*((n:ℝ)+1)^s ↔ n = 3))) := by
  obtain ⟨s,h,k,e⟩ := Angelini.cubic
  refine ⟨s,h,k,e,?_⟩
  intro a a₀ a₁ even odd n
  have f : Angelini.Folds a := by
    refine ⟨a₀,a₁,even,?_⟩
    intro j hj
    rw [odd j hj]
    unfold Angelini.Jump
    split <;> omega
  have b := f.pointwise (Angelini.power_profile h k e) n
  unfold Angelini.weight at b
  have t : (0:ℝ) < ((2:ℝ)^s)^2 := by positivity
  rw [Nat.cast_add, Nat.cast_one, le_div_iff₀ t, eq_div_iff t.ne'] at b
  rw [show (4:ℝ)^s = ((2:ℝ)^s)^2 by
    rw [show (4:ℝ) = 2^2 by norm_num, Angelini.rpow_switch (by norm_num)]]
  exact b
