import Mathlib
namespace MF

private theorem J_pres {k H : Type} [Field k] [Group H] {n : ℕ}
    (f : H →* Matrix (Fin n) (Fin n) k) (g : H) :
    let a := Matrix.fromBlocks (f g) 0 0 (f g⁻¹).transpose
    a.transpose * Matrix.J (Fin n) k * a = Matrix.J (Fin n) k := by
  have h : f g⁻¹ * f g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have ht : (f g).transpose * (f g⁻¹).transpose = 1 := by
    rw [← Matrix.transpose_mul,h,Matrix.transpose_one]
  simp [Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, h, ht]

set_option maxHeartbeats 400000 in
theorem limit {k H : Type} [Field k] [Group H] (n : ℕ)
    (δ : H →* Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (l n₀ : ℕ) (d : Fin l → ℕ) (σ : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) k)
    (σ₀ : H →* Matrix (Fin (2*n₀+1)) (Fin (2*n₀+1)) k) :
    let I := Fin (2*n+1)
    let J := (Σ i : Fin l, Fin (d i) ⊕ Fin (d i)) ⊕ Fin (2*n₀+1)
    let plus := fun g => Matrix.fromBlocks (δ g) 0 0 (1 : Matrix (Fin 2) (Fin 2) k)
    let levi := fun g : H => Matrix.fromBlocks
          (Matrix.blockDiagonal' (fun i : Fin l => Matrix.fromBlocks (σ i g) 0 0 (σ i g⁻¹).transpose))
          0 0 (σ₀ g)
    ∀ (D : Matrix J (I ⊕ Fin 2) k) (E : Matrix (I ⊕ Fin 2) J k),
    D * E = 1 → E * D = 1 → (∀ g, levi g * D = D * plus g) →
    (∀ A : Matrix J J k, A.transpose = -A → (∀ g, (levi g).transpose * A * levi g = A) →
      ∃ C : Matrix (Fin 2) (Fin 2) k, D.transpose * A * D = Matrix.fromBlocks 0 0 0 C) →
    (∑ i, d i) ≤ 1 ∧ ∀ i g, σ i g = 1 := by
  intro I J plus levi D E hde hed hi h
  let L := Σ i : Fin l, Fin (d i) ⊕ Fin (d i)
  let X : Matrix L L k := Matrix.blockDiagonal' (fun i => Matrix.J (Fin (d i)) k)
  let A := Matrix.fromBlocks X 0 0 (0 : Matrix (Fin (2*n₀+1)) (Fin (2*n₀+1)) k)
  have htX : X.transpose = -X := by
    unfold X
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_neg]
    congr 1
    funext i
    exact Matrix.J_transpose _ _
  have ht : A.transpose = -A := by
    simp [A, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, htX]
  have hiX : X.transpose * X = 1 := by
    unfold X
    rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul]
    refine Eq.trans ?_ (Matrix.blockDiagonal'_one (m' := fun i : Fin l => Fin (d i) ⊕ Fin (d i)))
    congr 1
    funext i
    simp only [Matrix.J_transpose, Matrix.neg_mul, Matrix.J_squared, neg_neg, Pi.one_apply]
  have hv (g : H) : (levi g).transpose * A * levi g = A := by
    let R := fun i : Fin l => Matrix.fromBlocks (σ i g) 0 0 (σ i g⁻¹).transpose
    let Z : Matrix L L k := Matrix.blockDiagonal' R
    have he : Z.transpose * X * Z = X := by
      unfold Z X
      rw [Matrix.blockDiagonal'_transpose, ← Matrix.blockDiagonal'_mul, ← Matrix.blockDiagonal'_mul]
      congr 1
      funext i
      exact J_pres (σ i) g
    change (Matrix.fromBlocks Z 0 0 (σ₀ g)).transpose * A * Matrix.fromBlocks Z 0 0 (σ₀ g) = A
    simp [A, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, he]
  obtain ⟨C,hC⟩ := h A ht hv
  have hlim : (D.transpose * A * D).rank ≤ 2 := by
    let T := Matrix.fromRows (0 : Matrix I (Fin 2) k) (1 : Matrix (Fin 2) (Fin 2) k)
    let U := Matrix.fromCols (0 : Matrix (Fin 2) I k) C
    have eq : D.transpose * A * D = T * U := by
      rw [hC]
      unfold T U
      rw [Matrix.fromRows_mul_fromCols]
      simp
    rw [eq]
    exact (Matrix.rank_mul_le_left _ _).trans
      (T.rank_le_card_width.trans_eq (Fintype.card_fin 2))
  have hx : E.transpose * (D.transpose * A * D) * E = A := by
    calc
      _ = (D * E).transpose * A * (D * E) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = A := by rw [hde, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
  constructor
  · have hA : A.rank ≤ 2 := by
      rw [← hx]
      exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hlim)
    have hX : X.rank ≤ A.rank := Matrix.rank_submatrix_le A
      (Sum.inl : L → J) (Sum.inl : L → J)
    have hc : Fintype.card L ≤ 2 := by
      rw [← Matrix.rank_one (R := k), ← hiX]
      exact (Matrix.rank_mul_le_right _ _).trans (hX.trans hA)
    simp only [L,Fintype.card_sigma,Fintype.card_sum,Fintype.card_fin,Finset.sum_add_distrib] at hc
    omega
  · intro i g
    have hh : A * levi g = A := by
      have hpull : (D.transpose * A * D) * plus g = D.transpose * A * D := by
        rw [hC]
        simp [plus,Matrix.fromBlocks_multiply]
      calc
        A * levi g = E.transpose * ((D.transpose * A * D) * plus g) * E := by
          rw [Matrix.mul_assoc (D.transpose * A), ← hi]
          calc
            _ = (D * E).transpose * A * levi g * (D * E) := by
              rw [hde,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_one]
            _ = _ := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
        _ = A := by rw [hpull,hx]
    let R := fun j : Fin l => Matrix.fromBlocks (σ j g) 0 0 (σ j g⁻¹).transpose
    have hz : X * Matrix.blockDiagonal' R = X := by
      have hs := congrArg Matrix.toBlocks₁₁ hh
      dsimp only [levi,A] at hs
      rw [Matrix.fromBlocks_multiply] at hs
      simpa using hs
    have hR : Matrix.blockDiagonal' R = 1 := by
      have hs := congrArg (X.transpose * ·) hz
      rwa [← Matrix.mul_assoc, hiX, Matrix.one_mul] at hs
    have hr : R = 1 := Matrix.blockDiagonal'_injective (hR.trans Matrix.blockDiagonal'_one.symm)
    have hi' : R i = Matrix.fromBlocks 1 0 0 1 := (congrFun hr i).trans Matrix.fromBlocks_one.symm
    exact (Matrix.fromBlocks_inj.mp hi').1

end MF
