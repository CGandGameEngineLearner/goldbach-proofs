import Mathlib

theorem Conjectures.MolsTen.BentFunctionEvenDimension : ∀ (m : ℕ) (f : (Fin m → Bool) → Bool), 0 < m → (∑ x : Fin m → Bool, if f x then (-1 : ℤ) else 1) ^ 2 = 2 ^ m → Even m := by
  intro m f hm h
  set W : ℤ := ∑ x : Fin m → Bool, if f x then (-1 : ℤ) else 1 with hW
  have hWne : W ≠ 0 := by
    intro h0
    rw [h0] at h
    have hpos : (0 : ℤ) < 2 ^ m := pow_pos (by norm_num) m
    omega
  have hnat : W.natAbs ^ 2 = 2 ^ m := by
    have h2 := congrArg Int.natAbs h
    simpa [Int.natAbs_pow] using h2
  have hfact := congrArg (fun n : ℕ => n.factorization 2) hnat
  rw [Nat.factorization_pow, Nat.factorization_pow,
    Nat.Prime.factorization Nat.prime_two] at hfact
  simp at hfact
  exact ⟨W.natAbs.factorization 2, by omega⟩
