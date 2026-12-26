/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates of composite squares, up to identification

`CategoryTheory.mateEquiv_hcomp` computes the mate of a vertical composite of squares along
composite adjunctions. In applications the composite adjunctions, functors and square are often
given by name and only equal to the composite ones; `CategoryTheory.mateEquiv_heq_hComp_of_heq`
takes each of these identifications as a separate hypothesis, so that none of them unfolds an
adjunction.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

namespace CategoryTheory

/-- `CategoryTheory.mateEquiv_hcomp` for composite adjunctions, functors and a square given by
name, each identified with the composite one by its own equality, so that none of these
identifications unfolds an adjunction. -/
lemma mateEquiv_heq_hComp_of_heq
    {A₁ A₂ A₃ B₁ B₂ B₃ : Type*} [Category A₁] [Category A₂] [Category A₃] [Category B₁]
    [Category B₂] [Category B₃] {G : A₁ ⥤ B₁} {H : A₂ ⥤ B₂} {K : A₃ ⥤ B₃}
    {L₁ : A₁ ⥤ A₂} {R₁ : A₂ ⥤ A₁} {L₂ : B₁ ⥤ B₂} {R₂ : B₂ ⥤ B₁}
    {L₃ : A₂ ⥤ A₃} {R₃ : A₃ ⥤ A₂} {L₄ : B₂ ⥤ B₃} {R₄ : B₃ ⥤ B₂}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
    (α : TwoSquare G L₁ L₂ H) (β : TwoSquare H L₃ L₄ K)
    {L₁₃ : A₁ ⥤ A₃} {R₃₁ : A₃ ⥤ A₁} {L₂₄ : B₁ ⥤ B₃} {R₄₂ : B₃ ⥤ B₁}
    (adj₁₃ : L₁₃ ⊣ R₃₁) (adj₂₄ : L₂₄ ⊣ R₄₂) (γ : TwoSquare G L₁₃ L₂₄ K)
    (hL₁₃ : L₁₃ = L₁ ⋙ L₃) (hR₃₁ : R₃₁ = R₃ ⋙ R₁) (hL₂₄ : L₂₄ = L₂ ⋙ L₄)
    (hR₄₂ : R₄₂ = R₄ ⋙ R₂) (hadj₁₃ : HEq adj₁₃ (adj₁.comp adj₃))
    (hadj₂₄ : HEq adj₂₄ (adj₂.comp adj₄)) (hγ : HEq γ (TwoSquare.vComp α β)) :
    HEq (mateEquiv adj₁₃ adj₂₄ γ)
      (TwoSquare.hComp (mateEquiv adj₃ adj₄ β) (mateEquiv adj₁ adj₂ α)) := by
  subst hL₁₃ hR₃₁ hL₂₄ hR₄₂
  obtain rfl := eq_of_heq hadj₁₃
  obtain rfl := eq_of_heq hadj₂₄
  obtain rfl := eq_of_heq hγ
  exact heq_of_eq (mateEquiv_hcomp adj₁ adj₂ adj₃ adj₄ α β)

end CategoryTheory
