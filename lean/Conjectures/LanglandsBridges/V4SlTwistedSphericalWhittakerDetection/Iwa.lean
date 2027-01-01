import Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa
import Conjectures.LanglandsBridges.V4SlTwistedSphericalWhittakerDetection.Defs

namespace TW
theorem iwa {F : Type} [Field F] {n : ℕ} (O : ValuationSubring F) (ϖ : Fˣ)
    (hun : ∀ x : Fˣ, ∃! a : ℤ, ((x * ϖ ^ (-a) : Fˣ) : F) ∈ O ∧
      (((x * ϖ ^ (-a))⁻¹ : Fˣ) : F) ∈ O) (g : G F n) :
    ∃ (a : Fin n → ℤ) (u k : G F n), N u ∧ K O k ∧ g = u * D ϖ a * k := by
  classical
  obtain ⟨b,k,hg,hb,_,hk,cmp⟩ :=
    (Conjectures.LanglandsBridges.V3SplitGlValuationFlagIwasawa F O n).1 g
  have h1 : ∀ i j, (g⁻¹*g).val i j ∈ O ∧ ((g⁻¹*g)⁻¹).val i j ∈ O := by
    intro i j
    simp only [inv_mul_cancel,inv_one,Units.val_one,Matrix.one_apply]
    split <;> simp
  let x (i : Fin n) : Fˣ := Units.mk0 (b.val i i) (cmp g b k hg hb hk h1 i).1
  choose a ha using fun i => (hun (x i)).exists
  let δ (v : Fin n → Fˣ) : G F n :=
    ⟨Matrix.diagonal (fun i => (v i : F)),Matrix.diagonal (fun i => (↑((v i)⁻¹) : F)),
      by rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]; congr 1; funext i; exact (v i).val_inv,
      by rw [Matrix.diagonal_mul_diagonal,← Matrix.diagonal_one]; congr 1; funext i; exact (v i).inv_val⟩
  let y (i : Fin n) := x i * ϖ ^ (-a i)
  have hD : D ϖ a * δ y = δ x := by
    apply Units.ext
    rw [Units.val_mul]
    change Matrix.diagonal (fun i => (↑(ϖ ^ a i) : F)) * Matrix.diagonal (fun i => (y i : F)) =
      Matrix.diagonal (fun i => (x i : F))
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    change ((ϖ ^ a i * y i : Fˣ) : F) = _
    rw [show ϖ ^ a i * y i = x i by unfold y; rw [zpow_neg,mul_left_comm,mul_inv_cancel,mul_one]]
  refine ⟨a,b*(δ x)⁻¹,δ y*k,⟨?_,?_⟩,?_,?_⟩
  · intro i j hij
    rw [Units.val_mul]
    change (b.val * Matrix.diagonal (fun i => (↑((x i)⁻¹) : F))) i j = 0
    rw [Matrix.mul_diagonal,hb i j hij,zero_mul]
  · intro i
    rw [Units.val_mul]
    change (b.val * Matrix.diagonal (fun i => (↑((x i)⁻¹) : F))) i i = 1
    rw [Matrix.mul_diagonal]
    exact (x i).val_inv
  · intro i j
    rw [mul_inv_rev,Units.val_mul,Units.val_mul]
    change (Matrix.diagonal (fun i => (y i : F)) * k.val) i j ∈ O ∧
      ((k⁻¹).val * Matrix.diagonal (fun i => (↑((y i)⁻¹) : F))) i j ∈ O
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    exact ⟨mul_mem (ha i).1 (hk i j).1,mul_mem (hk i j).2 (ha j).2⟩
  · rw [← mul_assoc,mul_assoc (b * (δ x)⁻¹),hD,inv_mul_cancel_right,hg]
end TW
