import Mathlib

theorem V4Elim.weight {k H : Type} [Field k] [CharZero k] [Group H] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) k) (A : H →* Matrix (Fin d) (Fin d) k) (w : Fin d → ℤ)
    (hw : ∃ i, w i = 1) (hb : ∀ i j, B i j ≠ 0 → w i + w j = 0)
    (ha : ∀ g i j, A g i j ≠ 0 → w i = w j) :
    Set.Infinite {u : Matrix (Fin d) (Fin d) k | IsUnit u ∧ u.transpose * B * u = B ∧
      ∀ g, u * A g = A g * u} := by
  let t (n : ℕ) : k := ↑(n+1)
  have ht (n : ℕ) : t n ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  let f (n : ℕ) := Matrix.diagonal fun i => t n ^ w i
  have inj : Function.Injective f := by
    obtain ⟨i,hi⟩ := hw
    intro n m h
    have e := congrArg (fun M : Matrix (Fin d) (Fin d) k => M i i) h
    simp only [f,Matrix.diagonal_apply_eq,hi,zpow_one,t] at e
    exact Nat.succ.inj (Nat.cast_injective (R := k) e)
  apply (Set.infinite_range_of_injective inj).mono
  rintro _ ⟨n,rfl⟩
  refine ⟨?_,?_,?_⟩
  · exact Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun i =>
      isUnit_iff_ne_zero.mpr (zpow_ne_zero _ (ht n)))
  · apply Matrix.ext
    intro i j
    unfold f
    rw [Matrix.diagonal_transpose,Matrix.mul_diagonal,Matrix.diagonal_mul]
    by_cases h : B i j = 0
    · simp [h]
    · rw [mul_comm _ (B i j),mul_assoc,← zpow_add₀ (ht n),hb i j h,zpow_zero,mul_one]
  · intro g
    apply Matrix.ext
    intro i j
    unfold f
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases h : A g i j = 0
    · simp [h]
    · rw [ha g i j h,mul_comm]
