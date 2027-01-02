import Conjectures.LanglandsBridges.Assembly.LiuV4.RationalModels
namespace LiuGlobalTransfer.Twisted
variable {B F Γ : Type} [Field F] [Field B] [Algebra F B] [Group Γ] {n : ℕ}
theorem desc_iff (G : Subgroup (Mat B n)ˣ) (σ : Γ →* Equiv.Perm (Fin n))
    (γ : Γ → B ≃+* B) (a : Γ → G) (x : G) :
    ((∀ i j, IsSeparable F (x.val.val i j)) ∧
      ∀ g, (a g).val.val * (Matrix.of fun i j =>
        γ g (x.val.val (σ g⁻¹ i) (σ g⁻¹ j))) * (a g).val.inv = x.val.val) ↔
    (∀ i j, IsSeparable F (x.val.val i j)) ∧ x ∈ fixed G σ γ a := by
  rw [mem_fixed]
  refine and_congr_right fun _ => forall_congr' fun g => ?_
  let b := a g
  let y : Mat B n := Matrix.of fun i j => γ g (x.val.val (σ g⁻¹ i) (σ g⁻¹ j))
  have h : b.val.val * y * b.val.inv = x.val.val ↔
      (b⁻¹ * x * b).val.val = y := by
    change _ ↔ b.val.inv * x.val.val * b.val.val = y
    constructor
    · intro he
      rw [← he, ← mul_assoc, ← mul_assoc, b.val.inv_val, one_mul, mul_assoc, b.val.inv_val, mul_one]
    · intro he
      rw [← he, ← mul_assoc, ← mul_assoc, b.val.val_inv, one_mul, mul_assoc, b.val.val_inv, mul_one]
  rw [h]
  constructor
  · intro he i j
    change (b⁻¹ * x * b).val.val (σ g i) (σ g j) = _
    rw [he]
    simp [y]
  · intro he
    ext i j
    simpa [b,y] using he (σ g⁻¹ i) (σ g⁻¹ j)
#print axioms desc_iff
end LiuGlobalTransfer.Twisted
