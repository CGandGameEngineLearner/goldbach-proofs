import Mathlib

theorem Conjectures.CenterManuscripts.NodeChartMultiplicity : (by
  classical
  exact ∀ (K : Type) [Field K] (a : K) (m n : ℕ), (Ideal.span ({(Polynomial.X - Polynomial.C a)^m} : Set (Polynomial K)) = Ideal.span ({(Polynomial.X - Polynomial.C a)^n} : Set (Polynomial K)) ↔ m = n)) := by
  intro K _ a m n
  let p : Polynomial K := Polynomial.X - Polynomial.C a
  have hn : p ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have aux (i j : ℕ) (h : p ^ i ∣ p ^ j) : i ≤ j := by
    have b := Polynomial.natDegree_le_of_dvd h (pow_ne_zero j hn)
    simpa [p, Polynomial.natDegree_pow] using b
  constructor
  · intro h
    have h' := Ideal.span_singleton_eq_span_singleton.mp h
    exact Nat.le_antisymm (aux m n h'.dvd) (aux n m h'.symm.dvd)
  · rintro rfl
    rfl
