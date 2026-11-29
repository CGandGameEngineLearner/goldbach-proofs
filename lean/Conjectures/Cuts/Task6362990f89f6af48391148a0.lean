import Mathlib

namespace Conjectures.Cuts.Task6362990f89f6af48391148a0_aux

/-- Symmetric rearrangement of a two-prime representation. -/
private theorem swap
    {x1 p q : ℕ} {f : Fin (6 : ℕ) → ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : x1 = p + q + ∑ i : Fin (6 : ℕ), (2 : ℕ) ^ (f i + (1 : ℕ))) :
    ∃ (r : ℕ) (s : ℕ), Nat.Prime r ∧ Nat.Prime s ∧ r ≤ s ∧
      ∃ (g : Fin (6 : ℕ) → ℕ),
        x1 = r + s + ∑ i : Fin (6 : ℕ), (2 : ℕ) ^ (g i + (1 : ℕ)) := by
  by_cases hle : p ≤ q
  · exact ⟨p, q, hp, hq, hle, f, h⟩
  · refine ⟨q, p, hq, hp, Nat.le_of_not_ge hle, f, ?_⟩
    omega

end Conjectures.Cuts.Task6362990f89f6af48391148a0_aux

theorem Conjectures.Cuts.Task6362990f89f6af48391148a0 : ∀ (x1 : ℕ), (∃ (x2 : ℕ) (x3 : ℕ) (x4 : Fin (6 : ℕ) → ℕ), Nat.Prime x2 ∧ Nat.Prime x3 ∧ x1 = x2 + x3 + ∑ x5 : Fin (6 : ℕ), (2 : ℕ) ^ (x4 x5 + (1 : ℕ))) → ∃ (x3 : ℕ) (x4 : ℕ), Nat.Prime x3 ∧ Nat.Prime x4 ∧ x3 ≤ x4 ∧ ∃ (x5 : Fin (6 : ℕ) → ℕ), x1 = x3 + x4 + ∑ x6 : Fin (6 : ℕ), (2 : ℕ) ^ (x5 x6 + (1 : ℕ)) := by
  intro x1 h
  rcases h with ⟨p, q, f, hp, hq, hsum⟩
  exact Conjectures.Cuts.Task6362990f89f6af48391148a0_aux.swap hp hq hsum
