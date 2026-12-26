/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Finite.Coefficient.FiniteCoefficientSections
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.WeilSheaf.ProfiniteCoefficientInverseImageSupplement

/-!
# Compatible identifications with the constant coefficient ring

`FiniteSectionCompatible Λ f c eY eX` says that identifications `eY`, `eX` of ring sheaves with
the constant ring `Λ` are compatible with a coefficient identification `c : f⁻¹ R_Y ≅ R_X`.
This file gives its inverse-image form, its behaviour under composition, and the transport of an
identification along a coefficient identification.

## Main definitions

* `AlgebraicGeometry.Scheme.finiteSectionTransport`

## Main statements

* `AlgebraicGeometry.Scheme.finiteSectionCompatible_iff`
* `AlgebraicGeometry.Scheme.FiniteSectionCompatible.comp`
* `AlgebraicGeometry.Scheme.FiniteSectionCompatible.of_comp`
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

section

variable {X Y : Scheme.{u}} (f : X ⟶ Y) {RY : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
  {RX : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
  (c : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RY ≅ RX)
  (eY : etaleOriginRing Y Λ ≅ RY) (eX : etaleOriginRing X Λ ≅ RX)

/-- Compatibility in inverse-image form: the inverse image of `eY` followed by `c` is the
canonical constant comparison followed by `eX`. -/
theorem finiteSectionCompatible_iff :
    FiniteSectionCompatible Λ f c eY eX ↔
      (proEtaleSheafInverseImage f CommRingCat.{u + 1}).map eY.hom ≫ c.hom =
        (proEtaleConstantComparison f).app (CommRingCat.of Λ) ≫ eX.hom := by
  unfold FiniteSectionCompatible
  conv_rhs =>
    rw [← ((proEtaleSheafAdjunction f CommRingCat.{u + 1}).homEquiv _ _).apply_eq_iff_eq]
  have hD : (proEtaleConstantComparison f).app (CommRingCat.of Λ) =
      ((proEtaleSheafAdjunction f CommRingCat.{u + 1}).homEquiv _ _).symm
        (proEtaleConstantDirectImageMap f CommRingCat.{u + 1} (CommRingCat.of Λ)) := by
    rw [Adjunction.homEquiv_counit]
    rfl
  rw [hD, Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    Equiv.apply_symm_apply, Adjunction.homEquiv_unit, proEtaleRingDirectImageMap]
  simp

variable [Finite Λ]

/-- The identification of the constant ring with `R_X` transported from `eY` along `c`. -/
def finiteSectionTransport : etaleOriginRing X Λ ≅ RX :=
  let : ∀ n : ℕᵒᵖ, Finite (((Functor.const ℕᵒᵖ).obj (CommRingCat.of Λ)).obj n) :=
    fun _ ↦ inferInstanceAs (Finite Λ)
  (@asIso _ _ _ _ ((proEtaleConstantComparison f).app (CommRingCat.of Λ))
    ((proEtale_profinite_coefficient_inverse_image
      ((Functor.const ℕᵒᵖ).obj (CommRingCat.of Λ))).1 X Y f (op 0))).symm ≪≫
    (proEtaleSheafInverseImage f CommRingCat.{u + 1}).mapIso eY ≪≫ c

/-- The transported identification is compatible with the coefficient identification. -/
theorem finiteSectionTransport_compatible :
    FiniteSectionCompatible Λ f c eY (finiteSectionTransport Λ f c eY) := by
  rw [finiteSectionCompatible_iff]
  simp [finiteSectionTransport]

end

variable [Finite Λ] {V W Z : Scheme.{u}} (h : Z ⟶ W) (k : W ⟶ V)
  {RV : Sheaf (ProEt.topology V) CommRingCat.{u + 1}}
  {RW : Sheaf (ProEt.topology W) CommRingCat.{u + 1}}
  {RZ : Sheaf (ProEt.topology Z) CommRingCat.{u + 1}}
  (ck : (proEtaleSheafInverseImage k CommRingCat.{u + 1}).obj RV ≅ RW)
  (ch : (proEtaleSheafInverseImage h CommRingCat.{u + 1}).obj RW ≅ RZ)
  (eV : etaleOriginRing V Λ ≅ RV) (eW : etaleOriginRing W Λ ≅ RW)
  (eZ : etaleOriginRing Z Λ ≅ RZ)

variable {Λ h k ck ch eV eW eZ}

/-- The constant comparison of a composite factors through the comparisons of the factors. -/
private theorem constantComparison_comp_app :
    (proEtaleConstantComparison (h ≫ k)).app (CommRingCat.of Λ) =
      (proEtaleRingInverseImageComp h k).hom.app (etaleOriginRing V Λ) ≫
        (proEtaleSheafInverseImage h CommRingCat.{u + 1}).map
          ((proEtaleConstantComparison k).app (CommRingCat.of Λ)) ≫
        (proEtaleConstantComparison h).app (CommRingCat.of Λ) := by
  let Q := (Functor.const ℕᵒᵖ).obj (CommRingCat.of Λ)
  let : ∀ n : ℕᵒᵖ, Finite (Q.obj n) := fun _ ↦ inferInstanceAs (Finite Λ)
  have hc := (proEtale_profinite_coefficient_inverse_image Q).2.2.2.2.2.2.2.2.2.1
    Z W V h k (Opposite.op 0)
  dsimp [Q, proEtaleCoefficientTower] at hc
  exact hc

omit [Finite Λ] in
/-- The inverse image of `eV` followed by the composite coefficient identification. -/
private theorem inverseImage_comp_compositeCoefficients :
    (proEtaleSheafInverseImage (h ≫ k) CommRingCat.{u + 1}).map eV.hom ≫
        (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch).hom =
      (proEtaleRingInverseImageComp h k).hom.app (etaleOriginRing V Λ) ≫
        (proEtaleSheafInverseImage h CommRingCat.{u + 1}).map
          ((proEtaleSheafInverseImage k CommRingCat.{u + 1}).map eV.hom ≫ ck.hom) ≫ ch.hom := by
  have hn := (proEtaleRingInverseImageComp h k).hom.naturality eV.hom
  simp only [Functor.comp_map] at hn
  simp [proEtaleRingCompositeCoefficients, reassoc_of% hn]

/-- Compatibility is preserved by composition of coefficient identifications. -/
theorem FiniteSectionCompatible.comp (hk : FiniteSectionCompatible Λ k ck eV eW)
    (hh : FiniteSectionCompatible Λ h ch eW eZ) :
    FiniteSectionCompatible Λ (h ≫ k)
      (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch) eV eZ := by
  rw [finiteSectionCompatible_iff] at hk hh ⊢
  rw [inverseImage_comp_compositeCoefficients, hk, Functor.map_comp, Category.assoc, hh,
    constantComparison_comp_app]
  simp

/-- Compatibility of a composite and of its second factor gives compatibility of the first
factor. -/
theorem FiniteSectionCompatible.of_comp (hk : FiniteSectionCompatible Λ k ck eV eW)
    (hhk : FiniteSectionCompatible Λ (h ≫ k)
      (proEtaleRingCompositeCoefficients h k RV RW RZ ck ch) eV eZ) :
    FiniteSectionCompatible Λ h ch eW eZ := by
  let : ∀ n : ℕᵒᵖ, Finite (((Functor.const ℕᵒᵖ).obj (CommRingCat.of Λ)).obj n) :=
    fun _ ↦ inferInstanceAs (Finite Λ)
  have : IsIso ((proEtaleConstantComparison k).app (CommRingCat.of Λ)) :=
    (proEtale_profinite_coefficient_inverse_image
      ((Functor.const ℕᵒᵖ).obj (CommRingCat.of Λ))).1 W V k (op 0)
  rw [finiteSectionCompatible_iff] at hk hhk ⊢
  rw [inverseImage_comp_compositeCoefficients, hk, constantComparison_comp_app] at hhk
  simp only [Functor.map_comp, Category.assoc, cancel_epi] at hhk
  exact hhk

omit [Finite Λ] in
/-- Compatibility transports along equal morphisms with heterogeneously equal coefficient
identifications. -/
theorem FiniteSectionCompatible.congr {X Y : Scheme.{u}} {q₁ q₂ : X ⟶ Y}
    {RY : Sheaf (ProEt.topology Y) CommRingCat.{u + 1}}
    {RX : Sheaf (ProEt.topology X) CommRingCat.{u + 1}}
    {c₁ : (proEtaleSheafInverseImage q₁ CommRingCat.{u + 1}).obj RY ≅ RX}
    {c₂ : (proEtaleSheafInverseImage q₂ CommRingCat.{u + 1}).obj RY ≅ RX}
    {eY : etaleOriginRing Y Λ ≅ RY} {eX : etaleOriginRing X Λ ≅ RX} (hq : q₁ = q₂)
    (hc : HEq c₁ c₂) (h : FiniteSectionCompatible Λ q₁ c₁ eY eX) :
    FiniteSectionCompatible Λ q₂ c₂ eY eX := by
  subst hq
  obtain rfl := eq_of_heq hc
  exact h

end AlgebraicGeometry.Scheme
