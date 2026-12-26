/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.CommutativeSiteDerivedConstantModuleFunctor
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientPerfectModelConstant
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.DerivedCategory.ProjectiveHom
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.Additive
import Mathlib.Algebra.Homology.QuasiIso

/-!
# Constant models of perfect quotient coefficients

Source: Stacks Project, Tags 0657 and 093J.

If `A/I^(n+1)` is a perfect `A`-module, it has a bounded resolution `P` by finitely generated
projective `A`-modules. The constant sheaf functor is exact, so on every site the constant
complex of `P` is a bounded resolution of the constant quotient sheaf `A/I^(n+1)` whose terms
are direct summands of finite free modules. Such complexes are K-flat, also after inverse
image along a morphism of sites.

## Main statements

- `Site.exists_perfectQuotientModel`: a bounded complex with terms direct summands of finite
  free modules, quasi-isomorphic to the quotient `A/I^(n+1)`.
- `Site.isKFlat_of_retract_free`: such bounded complexes are K-flat.
- `Morphism.pull_retract_free`: inverse image preserves direct summands of finite free modules.
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace CategoryTheory.AdicSites

/-- The constant sheaf of a finitely generated projective `A`-module is a direct summand of a
finite free module. -/
theorem Site.exists_retract_constantModule (T : Site.{u}) (A : Type u) [CommRing A]
    (M : ModuleCat.{u} A) [Module.Finite A M] [Module.Projective A M] :
    ∃ m : ℕ, Nonempty (Retract ((T.constantModule A).obj M)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (T.ring A)))) := by
  let G := T.constantModule A
  obtain ⟨m, f, g, _, _, hfg⟩ := Module.Finite.exists_comp_eq_id_of_projective A M
  let V := fun _ : Fin m ↦ ModuleCat.of A A
  let j : ModuleCat.of A (Fin m → A) ≅ ∐ V :=
    (ModuleCat.piIsoPi V).symm ≪≫ biproductIso V
  let e : G.obj (∐ V) ≅
      ∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (T.ring A)) :=
    PreservesCoproduct.iso G V ≪≫ Sigma.mapIso (fun _ ↦ T.constantModuleUnitIso A) ≪≫
      (biproductIso _).symm
  refine ⟨m, ⟨⟨G.map (ModuleCat.ofHom g ≫ j.hom) ≫ e.hom,
    e.inv ≫ G.map (j.inv ≫ ModuleCat.ofHom f), ?_⟩⟩⟩
  rw [Category.assoc, Iso.hom_inv_id_assoc, ← G.map_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← ModuleCat.ofHom_comp, hfg, ModuleCat.ofHom_id, G.map_id]

/-- A perfect quotient `A/I^(n+1)` has a constant bounded model whose terms are direct
summands of finite free modules. -/
theorem Site.exists_perfectQuotientModel (T : Site.{u}) (A : Type u) [CommRing A]
    (I : Ideal A) (hperfect : PerfectQuotients A I) (n : ℕ) :
    ∃ (N : CochainComplex (T.modules A) ℤ) (a b : ℤ), N.IsStrictlyGE a ∧ N.IsStrictlyLE b ∧
      (∀ q : ℤ, ∃ m : ℕ, Nonempty (Retract (N.X q)
        (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (T.ring A))))) ∧
      ∃ aug : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n),
        QuasiIso aug := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  obtain ⟨P, a, b, ha, hb, hP, ⟨eP⟩⟩ := hperfect n
  have (i : ℤ) : Module.Projective A (P.X i) := (hP i).1
  have (i : ℤ) : Module.Finite A (P.X i) := (hP i).2
  let B := ModuleCat.of A (A ⧸ I ^ (n + 1))
  obtain ⟨q, hq⟩ := DerivedCategory.Q_map_surjective_of_projective P
    ((HomologicalComplex.single _ (.up ℤ) 0).obj B) b eP.inv
  have : IsIso (DerivedCategory.Q.map q) := by
    rw [hq]
    infer_instance
  have hq' : QuasiIso q := (DerivedCategory.isIso_Q_map_iff_quasiIso _ q).mp inferInstance
  let G := T.constantModule A
  let F := G.mapHomologicalComplex (.up ℤ)
  refine ⟨F.obj P, a, b, ?_, ?_, fun i ↦ T.exists_retract_constantModule A (P.X i),
    F.map q ≫ (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app B ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map (T.constantModuleQuotientIso A I n).hom, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ G.map_isZero (P.isZero_of_isStrictlyGE a i hi)
  · rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ G.map_isZero (P.isZero_of_isStrictlyLE b i hi)
  · infer_instance

/-- A bounded above complex whose terms are direct summands of finite free modules is
K-flat. -/
theorem Site.isKFlat_of_retract_free (T : Site.{u}) (A : Type u) [CommRing A]
    (N : CochainComplex (T.modules A) ℤ) (b : ℤ) [N.IsStrictlyLE b]
    (hN : ∀ q : ℤ, ∃ m : ℕ, Nonempty (Retract (N.X q)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (T.ring A))))) :
    N.IsKFlatIndependentCoefficients := by
  let R := T.ring A
  let := SheafOfModules.monoidalCategory R
  let := SheafOfModules.tensorPreadditive R
  refine SheafOfModules.isKFlatIndependentCoefficients_of_boundedAbove_flatOnSite R N b
    fun q ↦ ?_
  obtain ⟨m, ⟨r⟩⟩ := hN q
  have hfree : ObjectProperty.flat
      (∏ᶜ fun _ : Fin m ↦ 𝟙_ (SheafOfModules.{u} (siteModuleRings R))) :=
    ObjectProperty.flat.prop_pi _ (fun _ ↦ ObjectProperty.prop_unit _)
  exact (exactFunctor _ _).prop_of_iso (SheafOfModules.siteSheafTensorRightIso R (N.X q)).symm
    (ObjectProperty.prop_of_retract _ r hfree).2

/-- Inverse image preserves direct summands of finite free modules. -/
theorem Morphism.pull_retract_free {V U : Site.{u}} (f : Morphism V U) (A : Type u)
    [CommRing A] (M : V.modules A) (m : ℕ)
    (r : Retract M (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (V.ring A)))) :
    Nonempty (Retract ((f.modulePull A).obj M)
      (∏ᶜ fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (U.ring A)))) := by
  have := (f.modulePull_properties A).1
  let e := PreservesProduct.iso (f.modulePull A)
      (fun _ : Fin m ↦ SheafOfModules.unit (siteModuleRings (V.ring A))) ≪≫
        Pi.mapIso fun _ ↦ f.unitPullIso A
  exact ⟨⟨(f.modulePull A).map r.i ≫ e.hom, e.inv ≫ (f.modulePull A).map r.r, by
    simp [← Functor.map_comp]⟩⟩

end CategoryTheory.AdicSites
