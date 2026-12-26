/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.SiteTensorFunctoriality

/-!
# Local pure tensors in the general-site tensor product

Morphisms out of the site sheaf tensor product `M ⊗ N` are determined by their values on local
pure tensors `x ⊗ y`, and the tensor product of a morphism with `N` acts on local pure tensors
in the first factor.

## Main statements

* `SheafOfModules.siteSheafTensorRight_obj_hom_ext`
* `SheafOfModules.siteSheafTensorRight_map_tmul`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe v c m u

open CategoryTheory

namespace SheafOfModules

variable {C : Type c} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{m}] [HasWeakSheafify J AddCommGrpCat.{m}]
  {A : Sheaf J CommRingCat.{u}}

/-- Two maps out of a site sheaf tensor product agree if they agree on local pure tensors. -/
theorem siteSheafTensorRight_obj_hom_ext
    {M N K : SheafOfModules.{m} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj A)}
    {f g : (siteSheafTensorRight N).obj M ⟶ K}
    (h : ∀ (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U),
      f.val.app U (siteSheafTensorTmul M N U x y) =
        g.val.app U (siteSheafTensorTmul M N U x y)) : f = g := by
  apply ((PresheafOfModules.sheafificationAdjunction
    (R := (sheafCompose J (forget₂ CommRingCat RingCat)).obj A) (𝟙 _)).homEquiv
    (siteTensorPresheaf M.val N.val) K).injective
  ext U : 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro x y
  exact h U x y

/-- The site sheaf tensor of a morphism, on local pure tensors. -/
theorem siteSheafTensorRight_map_tmul
    {M M' : SheafOfModules.{m} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj A)}
    (N : SheafOfModules.{m} ((sheafCompose J (forget₂ CommRingCat RingCat)).obj A))
    (f : M ⟶ M') (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    ((siteSheafTensorRight N).map f).val.app U (siteSheafTensorTmul M N U x y) =
      siteSheafTensorTmul M' N U (f.val.app U x) y := by
  have h := (PresheafOfModules.sheafificationAdjunction
    (R := (sheafCompose J (forget₂ CommRingCat RingCat)).obj A) (𝟙 _)).unit.naturality
    (siteTensorHom f.val N.val)
  exact (congrArg (fun k ↦ k.app U (x ⊗ₜ[A.obj.obj U] y)) h).symm

end SheafOfModules
