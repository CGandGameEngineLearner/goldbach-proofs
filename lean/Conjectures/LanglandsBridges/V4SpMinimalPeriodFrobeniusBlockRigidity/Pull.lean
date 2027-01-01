import Mathlib

theorem MF.pull {k H I J : Type} [Field k] [Group H] [Fintype I] [DecidableEq I]
    [Fintype J] [DecidableEq J] (δ : H →* Matrix I I k) (s : H → Matrix J J k)
    (D : Matrix J (I ⊕ Fin 2) k)
    (hi : ∀ g, s g * D = D * Matrix.fromBlocks (δ g) 0 0 (1 : Matrix (Fin 2) (Fin 2) k))
    (h₁ : ∀ A : Matrix I I k, A.transpose = -A → (∀ g, (δ g).transpose * A * δ g = A) → A = 0)
    (h₂ : ∀ A : Matrix I (Fin 2) k, (∀ g, (δ g).transpose * A = A) → A = 0)
    (A : Matrix J J k) (ha : A.transpose = -A)
    (hA : ∀ g, (s g).transpose * A * s g = A) :
    ∃ C : Matrix (Fin 2) (Fin 2) k, D.transpose * A * D = Matrix.fromBlocks 0 0 0 C := by
  let M := D.transpose * A * D
  let L := fun g => Matrix.fromBlocks (δ g) 0 0 (1 : Matrix (Fin 2) (Fin 2) k)
  have ht : M.transpose = -M := by
    unfold M
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ha,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hv (g : H) : (L g).transpose * M * L g = M := by
    calc
      _ = (D * L g).transpose * A * (D * L g) := by
        simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (s g * D).transpose * A * (s g * D) := by rw [hi]
      _ = D.transpose * ((s g).transpose * A * s g) * D := by
        simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = M := by rw [hA]
  have hb := Matrix.fromBlocks_toBlocks M
  rw [← hb, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_inj] at ht
  have hin (g : H) : (δ g).transpose * M.toBlocks₁₁ * δ g = M.toBlocks₁₁ ∧
      (δ g).transpose * M.toBlocks₁₂ = M.toBlocks₁₂ := by
    have h := hv g
    rw [← hb] at h
    simp only [L,Matrix.fromBlocks_transpose,Matrix.fromBlocks_multiply,
      Matrix.transpose_zero,Matrix.transpose_one,Matrix.zero_mul,Matrix.mul_zero,add_zero,
      zero_add,Matrix.mul_one,Matrix.one_mul,Matrix.fromBlocks_inj] at h
    exact ⟨h.1,h.2.1⟩
  have h11 := h₁ _ ht.1 (fun g => (hin g).1)
  have h12 := h₂ _ (fun g => (hin g).2)
  have h21 := ht.2.2.1
  rw [h12,Matrix.transpose_zero] at h21
  have h21' : M.toBlocks₂₁ = 0 := neg_eq_zero.mp h21.symm
  rw [h11,h12,h21'] at hb
  exact ⟨_,hb.symm⟩
