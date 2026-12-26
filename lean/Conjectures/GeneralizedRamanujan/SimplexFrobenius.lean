import Mathlib

theorem Conjectures.GeneralizedRamanujan.SimplexFrobenius : (by
  classical
  exact ∀ (R : Type) [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p] (m n : ℕ) (x : Fin n → R) (t : R), (∑ i, x i)=1 → let y := fun i => (1-t)*(x i)^(p^m)+t*x i; (∑ i, y i)=1 ∧ ∀ i, x i=0 → y i=0) := by
  classical
  intro R hComm p hPrime hChar m n x t hx
  dsimp only
  constructor
  · calc
      ∑ i, ((1 - t) * (x i) ^ (p ^ m) + t * x i)
          = ∑ i, (1 - t) * (x i) ^ (p ^ m) + ∑ i, t * x i := by
              rw [Finset.sum_add_distrib]
      _ = (1 - t) * ∑ i, (x i) ^ (p ^ m) + t * ∑ i, x i := by
              rw [← Finset.mul_sum, ← Finset.mul_sum]
      _ = (1 - t) * (∑ i, x i) ^ (p ^ m) + t * ∑ i, x i := by
              rw [← sum_pow_char_pow]
      _ = 1 := by
              rw [hx]
              ring
  · intro i hi
    rw [hi]
    simp [zero_pow (pow_ne_zero m (Fact.out : p.Prime).ne_zero)]
