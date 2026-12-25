import Mathlib

theorem Conjectures.Goldbach.RoughIharaNonbacktrackingAndBlockSchur : (by
  classical
  exact
    (∀ (R : Type) [CommRing R] (n : ℕ) (A De : Matrix (Fin n) (Fin n) R)
      (Q : ℕ → Matrix (Fin n) (Fin n) R),
      Q 0 = 1 → Q 1 = A → Q 2 = A * A - De →
      (∀ j : ℕ, Q (j + 3) = A * Q (j + 2) - (De - 1) * Q (j + 1)) →
      ∀ (h : R) (L : ℕ),
        ((1 : Matrix (Fin n) (Fin n) R) - h • A + (h ^ 2) • (De - 1)) *
            (∑ j ∈ Finset.range (L + 2), (h ^ j) • Q j) =
          (1 - h ^ 2) • (1 : Matrix (Fin n) (Fin n) R) -
            (h ^ (L + 2)) • Q (L + 2) + (h ^ (L + 3)) • ((De - 1) * Q (L + 1))) ∧
    (∀ (R : Type) [CommRing R] (m k : ℕ) (A Ainv : Matrix (Fin m) (Fin m) R)
      (B : Matrix (Fin m) (Fin k) R) (D : Matrix (Fin k) (Fin k) R),
      A.IsSymm → Ainv * A = 1 → A * Ainv = 1 →
      let Lmat : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R := Matrix.fromBlocks 1 (-Ainv * B) 0 1;
      let Rmat : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) R := Matrix.fromBlocks 1 (Ainv * B) 0 1;
      Lmat.transpose * Matrix.fromBlocks A B B.transpose D * Lmat =
        Matrix.fromBlocks A 0 0 (D - B.transpose * Ainv * B) ∧
      Lmat * Rmat = 1 ∧ Rmat * Lmat = 1) ∧
    (∀ (n : ℕ) (q σ h : ℝ) (A D : Matrix (Fin n) (Fin n) ℝ), h ≠ 0 →
      let M : ℝ → Matrix (Fin n) (Fin n) ℝ :=
        fun t => (t⁻¹ + q * t) • (1 : Matrix (Fin n) (Fin n) ℝ) - σ • A - t • D;
      ∀ i j : Fin n,
        HasDerivAt (fun t => M t i j)
          (-(D i j + ((1 - q * h ^ 2) / h ^ 2) * (if i = j then (1 : ℝ) else 0))) h)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro R _ n A De Q h0 h1 h2 hrec h L
    let P := (1 : Matrix (Fin n) (Fin n) R) - h • A + (h^2) • (De-1)
    change P * (∑ j ∈ Finset.range (L+2), (h^j) • Q j) = _
    have hP (j : ℕ) :
        P * ((h^j) • Q j) = (h^j) • Q j - (h^(j+1)) • (A*Q j) +
          (h^(j+2)) • ((De-1)*Q j) := by
      dsimp [P]
      simp only [add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, smul_smul, one_mul]
      have e1 : h*h^j = h^(j+1) := by rw [pow_succ, mul_comm]
      have e2 : h^2*h^j = h^(j+2) := by rw [← pow_add, Nat.add_comm]
      have e1' : h^j*h = h^(j+1) := (pow_succ h j).symm
      have e2' : h^j*h^2 = h^(j+2) := (pow_add h j 2).symm
      module
    induction L with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, mul_add, hP]
      norm_num [h0,h1,h2,smul_sub,sub_smul]
      all_goals abel
    | succ L ih =>
      rw [show L+1+2 = (L+2)+1 by omega, Finset.sum_range_succ, mul_add, ih, hP]
      rw [hrec L, smul_sub]
      abel
  · intro R _ m k A Ainv B D hSymm hleft hright
    dsimp only
    have htr : A * Ainv.transpose = 1 := by
      have hh := congrArg Matrix.transpose hleft
      simpa only [Matrix.transpose_mul, Matrix.transpose_one, hSymm.eq] using hh
    have hAi : Ainv.transpose = Ainv := by
      calc
        Ainv.transpose = (1 : Matrix (Fin m) (Fin m) R)*Ainv.transpose := by simp
        _ = (Ainv*A)*Ainv.transpose := by rw [hleft]
        _ = Ainv*(A*Ainv.transpose) := by rw [mul_assoc]
        _ = Ainv := by rw [htr, mul_one]
    have hAB : A*(Ainv*B) = B := by rw [← Matrix.mul_assoc, hright, Matrix.one_mul]
    have hBA : B.transpose*Ainv*A = B.transpose := by rw [Matrix.mul_assoc,hleft,Matrix.mul_one]
    have hp :
        Matrix.fromBlocks A B B.transpose D * Matrix.fromBlocks 1 (-Ainv*B) 0 1 =
          Matrix.fromBlocks A 0 B.transpose (D - B.transpose*Ainv*B) := by
      rw [Matrix.fromBlocks_multiply]
      simp [hAB,← Matrix.mul_assoc,hright,sub_eq_add_neg,add_comm]
    refine ⟨?_, ?_, ?_⟩
    · rw [mul_assoc, hp, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
      simp [Matrix.transpose_mul,Matrix.transpose_neg,hAi,← Matrix.mul_assoc,hBA]
    · rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
    · rw [Matrix.fromBlocks_multiply]
      simp [Matrix.fromBlocks_one]
  · intro n q σ h A D hh M i j
    have hfun : HasDerivAt (fun t : ℝ => t⁻¹ + q*t) (-(h^2)⁻¹ + q) h :=
      (hasDerivAt_inv hh).add (hasDerivAt_const_mul q)
    have ht := ((hfun.mul_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)).sub
        (hasDerivAt_const h (σ * A i j))).sub ((hasDerivAt_id' h).mul_const (D i j))
    convert ht using 1
    · ext t
      simp [M, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    · rw [Matrix.one_apply]
      field_simp [hh] <;> ring
