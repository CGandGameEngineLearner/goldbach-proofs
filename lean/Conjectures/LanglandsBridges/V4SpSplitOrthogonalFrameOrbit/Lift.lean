import Conjectures.LanglandsBridges.V4SpSplitOrthogonalFrameOrbit.Upper
namespace SFrame
open Matrix
theorem upLift {F : Type} [NontriviallyNormedField F] [CompleteSpace F] {m : ℕ}
    (last : Fin m) (hl : ∀ i, i ≤ last) (c : F) (a : L F m) (ha : upper a.val) :
    ∃ g : H F m, special g ∧ g.val * Z last c = Z last c * a.val := by
  let b := (a⁻¹).val
  have hb : upper b := (unip F m).inv_mem ha
  have ab : a.val*b = 1 := a.val_inv
  have ba : b*a.val = 1 := a.inv_val
  let g : H F m := ⟨fromBlocks a.val 0 0 bᵀ,fromBlocks b 0 0 a.valᵀ,by
    rw [fromBlocks_multiply,← transpose_mul,ab]
    simp [fromBlocks_one],by
    rw [fromBlocks_multiply,← transpose_mul,ba]
    simp [fromBlocks_one]⟩
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro x
    change Q (fromBlocks a.val 0 0 bᵀ *ᵥ x) = _
    rw [fromBlocks_mulVec,zero_mulVec,zero_mulVec,add_zero,zero_add]
    change (a.val *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (bᵀ *ᵥ (x ∘ Sum.inr)) = _
    rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec,ba,one_mulVec]
    rfl
  · have e : C g = 0 := by ext i j; rfl
    rw [e,rank_zero]
    exact ⟨0,rfl⟩
  · have z : Z last c = fromRows (1 : Matrix (Fin m) (Fin m) F) (Matrix.single last last c) := by
      ext i j
      rcases i with i|i
      · rw [fromRows_apply_inl,Matrix.one_apply]; rfl
      · simp [Z,Matrix.single_apply,eq_comm]
    have e : bᵀ * Matrix.single last last c = Matrix.single last last c * a.val := by
      ext i j
      by_cases hi : i = last
      · subst i
        rw [Matrix.single_mul_apply_same,upperEq.mp ha last j (hl j)]
        by_cases hj : j = last
        · subst j
          rw [Matrix.mul_single_apply_same,transpose_apply,hb.1,one_apply_eq,one_mul,mul_one]
        · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj, one_apply_ne (Ne.symm hj),mul_zero]
      · rw [Matrix.single_mul_apply_of_ne _ _ _ _ _ hi]
        by_cases hj : j = last
        · subst j
          rw [Matrix.mul_single_apply_same,transpose_apply,upperEq.mp hb last i (hl i),
            one_apply_ne (Ne.symm hi),zero_mul]
        · rw [Matrix.mul_single_apply_of_ne _ _ _ _ _ hj]
    change fromBlocks a.val 0 0 bᵀ * Z last c = _
    rw [z,fromBlocks_mul_fromRows,fromRows_mul,e]
    simp
end SFrame