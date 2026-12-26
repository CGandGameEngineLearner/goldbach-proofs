/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Inverse mates and composition of left adjoints

Consider three adjunctions `Pᵢⱼ ⊣ Qⱼᵢ` on one side, three adjunctions `Lᵢⱼ ⊣ Sⱼᵢ` on the other,
comparison functors `Ψᵢ` and squares `βⱼᵢ : Qⱼᵢ ⋙ Ψᵢ ⟶ Ψⱼ ⋙ Sⱼᵢ` of right adjoints. If the
squares are compatible with composition isomorphisms `Q₃₂ ⋙ Q₂₁ ≅ Q₃₁` and
`S₃₂ ⋙ S₂₁ ≅ S₃₁`, then their inverse mates are compatible with the conjugate composition
isomorphisms of the left adjoints (`Adjunction.leftAdjointCompIso`).

## Main statements

* `CategoryTheory.mateEquiv_symm_app_comp_leftAdjointCompIso_inv`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

open CategoryTheory

namespace CategoryTheory

variable {A₁ A₂ A₃ C₁ C₂ C₃ : Type*} [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* C₁] [Category* C₂] [Category* C₃]
  {P₁₂ : A₁ ⥤ A₂} {Q₂₁ : A₂ ⥤ A₁} {P₂₃ : A₂ ⥤ A₃} {Q₃₂ : A₃ ⥤ A₂}
  {P₁₃ : A₁ ⥤ A₃} {Q₃₁ : A₃ ⥤ A₁}
  {L₁₂ : C₁ ⥤ C₂} {S₂₁ : C₂ ⥤ C₁} {L₂₃ : C₂ ⥤ C₃} {S₃₂ : C₃ ⥤ C₂}
  {L₁₃ : C₁ ⥤ C₃} {S₃₁ : C₃ ⥤ C₁}

/-- If the comparison squares of three right adjoints are compatible with composition
isomorphisms of the right adjoints, then the inverse mates of these squares are compatible
with the left adjoint composition isomorphisms conjugate to them. -/
theorem mateEquiv_symm_app_comp_leftAdjointCompIso_inv
    (a₁₂ : P₁₂ ⊣ Q₂₁) (a₂₃ : P₂₃ ⊣ Q₃₂) (a₁₃ : P₁₃ ⊣ Q₃₁)
    (b₁₂ : L₁₂ ⊣ S₂₁) (b₂₃ : L₂₃ ⊣ S₃₂) (b₁₃ : L₁₃ ⊣ S₃₁)
    (Ψ₁ : A₁ ⥤ C₁) (Ψ₂ : A₂ ⥤ C₂) (Ψ₃ : A₃ ⥤ C₃)
    (d : Q₃₂ ⋙ Q₂₁ ≅ Q₃₁) (e : S₃₂ ⋙ S₂₁ ≅ S₃₁)
    (β₁₂ : TwoSquare Q₂₁ Ψ₂ Ψ₁ S₂₁) (β₂₃ : TwoSquare Q₃₂ Ψ₃ Ψ₂ S₃₂)
    (β₁₃ : TwoSquare Q₃₁ Ψ₃ Ψ₁ S₃₁)
    (h : ∀ N, Ψ₁.map (d.hom.app N) ≫ β₁₃.app N =
      β₁₂.app (Q₃₂.obj N) ≫ S₂₁.map (β₂₃.app N) ≫ e.hom.app (Ψ₃.obj N))
    (M : A₁) :
    ((mateEquiv a₁₃ b₁₃).symm β₁₃).app M ≫
        Ψ₃.map ((Adjunction.leftAdjointCompIso a₁₂ a₂₃ a₁₃ d).inv.app M) =
      (Adjunction.leftAdjointCompIso b₁₂ b₂₃ b₁₃ e).inv.app (Ψ₁.obj M) ≫
        L₂₃.map (((mateEquiv a₁₂ b₁₂).symm β₁₂).app M) ≫
        ((mateEquiv a₂₃ b₂₃).symm β₂₃).app (P₁₂.obj M) := by
  have key : ((mateEquiv a₁₃ b₁₃).symm β₁₃).whiskerLeft
        (Adjunction.leftAdjointCompIso a₁₂ a₂₃ a₁₃ d).inv =
      (TwoSquare.vComp ((mateEquiv a₁₂ b₁₂).symm β₁₂)
        ((mateEquiv a₂₃ b₂₃).symm β₂₃)).whiskerRight
        (Adjunction.leftAdjointCompIso b₁₂ b₂₃ b₁₃ e).inv := by
    apply (mateEquiv (a₁₂.comp a₂₃) b₁₃).injective
    rw [conjugateEquiv_mateEquiv_vcomp _ a₁₃, mateEquiv_conjugateEquiv_vcomp _ (b₁₂.comp b₂₃),
      mateEquiv_hcomp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, Adjunction.conjugateEquiv_leftAdjointCompIso_inv,
      Adjunction.conjugateEquiv_leftAdjointCompIso_inv]
    ext N
    simpa using h N
  simpa using congr_app key M

end CategoryTheory
