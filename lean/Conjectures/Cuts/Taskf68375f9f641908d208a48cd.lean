import Mathlib

theorem Conjectures.Cuts.Taskf68375f9f641908d208a48cd :
    ∀ (x1 x2 x3 : ℕ), (24 : ℕ) ≤ x1 → Even x1 → (3 : ℕ) ∣ x1 → Odd x2 → Odd x3 → ((3 : ℕ) * x2 ≤ (2 : ℕ) * x1 ∧ (2 : ℕ) * x1 ≤ (6 : ℕ) * x2 ∧ |(↑x2 : ℤ) + (↑x3 : ℤ) - (↑x1 : ℤ)| ≤ (2 : ℤ) ↔ x1 / (3 : ℕ) ≤ x2 ∧ x2 ≤ (2 : ℕ) * x1 / (3 : ℕ) ∧ (x2 + x3 = x1 - (2 : ℕ) ∨ x2 + x3 = x1 ∨ x2 + x3 = x1 + (2 : ℕ))) := by
  intro x1 x2 x3 hx1 heven hd3 hodd2 hodd3
  obtain ⟨a, ha⟩ := heven
  obtain ⟨b, hb⟩ := hodd2
  obtain ⟨c, hc⟩ := hodd3
  obtain ⟨d, hd⟩ := hd3
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [abs_le] at h3
    refine ⟨by omega, by omega, ?_⟩
    omega
  · rintro ⟨h1, h2, h3⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [abs_le]
    omega
