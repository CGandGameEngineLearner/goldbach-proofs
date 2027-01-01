import Conjectures.LanglandsBridges.V4SpOrthogonalLineSwitch.Defs

namespace OL

theorem remove {k Γ L J : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group Γ]
    [Fintype L] [DecidableEq L] [Fintype J] [DecidableEq J]
    (B : Matrix L L k) (D : Matrix J J k) (ρ : Rep k Γ J) (hB : IsUnit B)
    (hp : preserve D (mat ρ))
    (T : Matrix J (L ⊕ Fin 1) k) (U : Matrix (L ⊕ Fin 1) J k)
    (htu : T * U = 1) (hut : U * T = 1) (he : T.transpose * D * T = add B)
    (hf : fixed (mat ρ) (T.col (Sum.inr 0))) :
    ∃ σ : Rep k Γ L, ∀ g, mat ρ g * T = T * add (mat σ g) := by
  let A := fun g => U * (mat ρ g * T)
  have ha : ∀ g, T * A g = mat ρ g * T := by
    intro g
    unfold A
    rw [← Matrix.mul_assoc, htu, Matrix.one_mul]
  have hi : ∀ g, (A g).transpose * add B * A g = add B := by
    intro g
    rw [← he]
    calc
      _ = (T * A g).transpose * D * (T * A g) := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (mat ρ g * T).transpose * D * (mat ρ g * T) := by rw [ha]
      _ = T.transpose * ((mat ρ g).transpose * D * mat ρ g) * T := by
        simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [(hp g).1]
  have hcol : ∀ g, (A g).col (Sum.inr 0) =
      (1 : Matrix (L ⊕ Fin 1) (L ⊕ Fin 1) k).col (Sum.inr 0) := by
    intro g
    unfold A
    rw [Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col, hf g,
      ← Matrix.col_mul_eq_mulVec_col, hut]
  let P := fun g => (A g).toBlocks₁₁
  have hP : ∀ g, A g = add (P g) := by
    intro g
    have h₁ : (A g).toBlocks₁₂ = 0 := by
      ext i j
      have heq := congrFun (hcol g) (.inl i)
      rw [Subsingleton.elim j 0]
      change A g (.inl i) (.inr 0) = 0
      simpa [Matrix.col, Matrix.one_apply] using heq
    have h₂ : (A g).toBlocks₂₂ = 1 := by
      ext i j
      have heq := congrFun (hcol g) (.inr i)
      rw [Subsingleton.elim j 0]
      change A g (.inr i) (.inr 0) = (1 : Matrix (Fin 1) (Fin 1) k) i 0
      simpa [Matrix.col, Matrix.one_apply] using heq
    have h₃ := Matrix.fromBlocks_toBlocks (A g)
    rw [h₁,h₂] at h₃
    have h₄ := hi g
    rw [← h₃] at h₄
    have h₅ := congrArg Matrix.toBlocks₂₁ h₄
    simp [add, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply] at h₅
    rw [h₅] at h₃
    exact h₃.symm
  have hone : P 1 = 1 := by
    have hh : A 1 = 1 := by
      simp [A,mat,hut]
    rw [hP] at hh
    have h' : add (P 1) = add (1 : Matrix L L k) := hh.trans Matrix.fromBlocks_one.symm
    exact congrArg Matrix.toBlocks₁₁ h'
  have hmul : ∀ g q, P (g*q) = P g * P q := by
    intro g q
    have hh : A (g*q) = A g * A q := by
      change U * (mat ρ (g*q) * T) = (U * (mat ρ g * T)) * A q
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ha]
      simp only [mat,map_mul,Units.val_mul,Matrix.mul_assoc]
    rw [hP, hP, hP] at hh
    have h' := congrArg Matrix.toBlocks₁₁ hh
    simpa [add, Matrix.fromBlocks_multiply] using h'
  let τ : Γ →* Matrix L L k := ⟨⟨P,hone⟩,hmul⟩
  exact ⟨τ.toHomUnits, fun g => by
    change mat ρ g * T = T * add (P g)
    rw [← hP, ha]⟩

end OL
