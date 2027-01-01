import Conjectures.LanglandsBridges.V4SpMinimalPeriodFrobeniusBlockRigidity.Defs

namespace MF
open Matrix

theorem noEmpty {k H : Type} [Field k] [Group H] (n : ℕ)
    (δ : H →* Matrix (Fin (2*n+1)) (Fin (2*n+1)) k)
    (l n₀ : ℕ) (d : Fin l → ℕ) (σ : ∀ i, H →* Matrix (Fin (d i)) (Fin (d i)) k)
    (σ₀ : H →* Matrix (Fin (2*n₀+1)) (Fin (2*n₀+1)) k)
    (D : Matrix ((Σ i : Fin l, Fin (d i) ⊕ Fin (d i)) ⊕ Fin (2*n₀+1)) (Fin (2*n+1) ⊕ Fin 2) k)
    (E : Matrix (Fin (2*n+1) ⊕ Fin 2) ((Σ i : Fin l, Fin (d i) ⊕ Fin (d i)) ⊕ Fin (2*n₀+1)) k)
    (_hde : D * E = 1) (hed : E * D = 1)
    (hi : ∀ g, Matrix.fromBlocks
          (Matrix.blockDiagonal' (fun i : Fin l => Matrix.fromBlocks (σ i g) 0 0 (σ i g⁻¹).transpose))
          0 0 (σ₀ g) * D = D * Matrix.fromBlocks (δ g) 0 0 (1 : Matrix (Fin 2) (Fin 2) k))
    (h : l = 0 → ∀ x y : Fin (2*n₀+1) → k, x ≠ 0 →
      (∀ g, (σ₀ g).mulVec x = x) → (∀ g, (σ₀ g).mulVec y = y) → ∃ t : k, y = t • x) : l ≠ 0 := by
  intro hl
  letI : IsEmpty (Σ i : Fin l, Fin (d i) ⊕ Fin (d i)) :=
    ⟨fun z => by have h := z.1.isLt; omega⟩
  have hED : E.toBlocks₂₂ * D.toBlocks₂₂ = 1 := by
    ext i j
    have e := congrFun (congrFun hed (Sum.inr i)) (Sum.inr j)
    simpa [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, Matrix.toBlocks₂₂] using e
  have hf (g : H) : σ₀ g * D.toBlocks₂₂ = D.toBlocks₂₂ := by
    have e := hi g
    rw [← fromBlocks_toBlocks D, fromBlocks_multiply, fromBlocks_multiply] at e
    simpa using congrArg Matrix.toBlocks₂₂ e
  have hc (i : Fin 2) (g : H) :
      (σ₀ g).mulVec (D.toBlocks₂₂.col i) = D.toBlocks₂₂.col i :=
    congrArg (fun M => Matrix.col M i) (hf g)
  have he (i : Fin 2) : E.toBlocks₂₂.mulVec (D.toBlocks₂₂.col i) =
      (1 : Matrix (Fin 2) (Fin 2) k).col i :=
    congrArg (fun M => Matrix.col M i) hED
  have hn : D.toBlocks₂₂.col 0 ≠ 0 := by
    intro hz
    have e := he 0
    rw [hz,mulVec_zero] at e
    have e' := congrFun e 0
    change 0 = (1 : Matrix (Fin 2) (Fin 2) k) 0 0 at e'
    simpa using e'
  obtain ⟨t,ht⟩ := h hl _ _ hn (hc 0) (hc 1)
  have e := he 1
  rw [ht,mulVec_smul, he] at e
  have e' := congrFun e 1
  change t * (1 : Matrix (Fin 2) (Fin 2) k) 1 0 = (1 : Matrix (Fin 2) (Fin 2) k) 1 1 at e'
  simpa [Matrix.one_apply] using e'

end MF
