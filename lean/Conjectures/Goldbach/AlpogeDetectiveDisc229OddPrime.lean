import Mathlib.Data.Nat.Prime.Basic

theorem Conjectures.Goldbach.AlpogeDetectiveDisc229OddPrime : (∀ p N : ℕ,
  p.Prime → Nat.Coprime p N → Even N → 4 ≤ N → 1 ≤ p → p < N →
  Odd p ∧ p ≠ 2 ∧ 3 ≤ p ∧ ¬ 2 ∣ p) := by
  intro p N hp hc he _ _ _
  have h : p ≠ 2 := by
    intro h
    subst p
    exact (hp.coprime_iff_not_dvd.mp hc) (even_iff_two_dvd.mp he)
  have ho := hp.odd_of_ne_two h
  exact ⟨ho,h,hp.odd_iff.mp ho,by rw [Nat.odd_iff] at ho; omega⟩
