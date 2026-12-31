import Conjectures.LanglandsBridges.Assembly.StandardLevi
namespace V1Assembly
noncomputable section
variable {H Δ : Type} [Group H] [Group Δ]
    {α : Δ →* MulAut H} {M : Subgroup (SemidirectProduct H Δ α)}

structure StandardPosition (M : Subgroup (SemidirectProduct H Δ α)) where
  g : H
  b : ℂˣ →* H
  fixed : ∀ δ t, α δ (b t) = b t
  test : ∀ x : SemidirectProduct H Δ α,
    x ∈ M ↔ g * x.left * (α x.right g)⁻¹ ∈ coCentral b
  stable : ∀ δ, ∀ x ∈ coCentral b, α δ x ∈ coCentral b

namespace StandardPosition
variable (P : StandardPosition M)
def act : Δ →* MulAut (coCentral P.b) where
  toFun δ := {
    toFun := fun x => ⟨α δ x.val,P.stable δ _ x.property⟩
    invFun := fun x => ⟨α δ⁻¹ x.val,P.stable δ⁻¹ _ x.property⟩
    left_inv := by intro x; apply Subtype.ext; dsimp; rw [map_inv]; exact (α δ).symm_apply_apply _
    right_inv := by intro x; apply Subtype.ext; dsimp; rw [map_inv]; exact (α δ).apply_symm_apply _
    map_mul' := by intro x y; apply Subtype.ext; exact map_mul (α δ) _ _ }
  map_one' := by
    apply MulEquiv.ext; intro x; apply Subtype.ext
    change α 1 x.val = x.val
    rw [map_one]; rfl
  map_mul' := by
    intro a b; apply MulEquiv.ext; intro x; apply Subtype.ext
    change α (a*b) x.val = α a (α b x.val)
    rw [map_mul]; rfl

abbrev Target := SemidirectProduct (coCentral P.b) Δ P.act

def iso : M ≃* P.Target where
  toFun x := ⟨⟨_,(P.test x.val).mp x.property⟩,x.val.right⟩
  invFun y := ⟨⟨P.g⁻¹ * y.left.val * α y.right P.g, y.right⟩,by
    apply (P.test _).mpr
    change P.g * (P.g⁻¹ * y.left.val * α y.right P.g) * (α y.right P.g)⁻¹ ∈ coCentral P.b
    simpa only [← mul_assoc,mul_inv_cancel,one_mul,mul_inv_cancel_right] using y.left.property⟩
  left_inv := by
    intro x
    apply Subtype.ext
    apply SemidirectProduct.ext
    · change P.g⁻¹ * (P.g * x.val.left * (α x.val.right P.g)⁻¹) * α x.val.right P.g = x.val.left
      group
    · rfl
  right_inv := by
    intro y
    apply SemidirectProduct.ext
    · apply Subtype.ext
      change P.g * (P.g⁻¹ * y.left.val * α y.right P.g) * (α y.right P.g)⁻¹ = y.left.val
      group
    · rfl
  map_mul' := by
    intro x y
    apply SemidirectProduct.ext
    · apply Subtype.ext
      change P.g * (x.val.left * α x.val.right y.val.left) * (α (x.val.right * y.val.right) P.g)⁻¹ =
        P.g * x.val.left * (α x.val.right P.g)⁻¹ *
          α x.val.right (P.g * y.val.left * (α y.val.right P.g)⁻¹)
      rw [map_mul α]
      simp only [map_mul,map_inv,MulAut.mul_apply]
      group
    · rfl

theorem conjugate (x : M) :
    Twisted (α x.val.right) (P.iso x).left.val x.val.left := ⟨P.g,rfl⟩
#print axioms iso
#print axioms conjugate
end StandardPosition
end
end V1Assembly
