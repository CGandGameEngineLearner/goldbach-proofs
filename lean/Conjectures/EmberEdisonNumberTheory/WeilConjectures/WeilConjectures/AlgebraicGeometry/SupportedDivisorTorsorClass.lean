/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.OrdinarySupportedKummerBoundary

/-!
# The class of `O(D)` as a boundary of the supported unit

Let `i : D ⟶ T` be a closed immersion with invertible ideal, so that `O(D)`, the dual of the
ideal, is invertible. Let `0 → 𝔾ₘ → E → i_* ℤ → 0` be an extension of abelian sheaves on the
small étale site of `T`, together with a `𝔾ₘ`-equivariant map from the frame torsor `Isom(𝒪, O(D))`
to `E` lying over the supported section one. Then the class of `O(D)` in `H¹(T, 𝔾ₘ)` is the
pullback of the extension class along the supported integral unit `ℤ ⟶ i_* ℤ`.

## Main statements

* `AlgebraicGeometry.Etale.equiv₀_symm_supportedIntegralOne`: the degree zero class of a map out
  of the constant sheaf `ℤ` is determined by the image of one.
* `AlgebraicGeometry.Etale.toCohomologicalPicardGroup_dual_eq_comp_extClass`: the class of `O(D)`
  is the supported unit followed by the extension class.

## References

* [Stacks, Tag 03PL]
* [Stacks, Tag 0A45]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Etale

/-- The degree zero cohomology class of the section `f(1)` is the class of `f`. -/
theorem equiv₀_symm_supportedIntegralOne (T : Scheme.{u})
    (F : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1})
    (f : supportedIntegralConstant T ⟶ F) :
    (Sheaf.H.equiv₀ F (MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale T)).symm
      (f.hom.app (op (Scheme.Etale.mk (𝟙 T))) (supportedIntegralOne T)) = Ext.mk₀ f := by
  apply (Sheaf.H.equiv₀ F
    (MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale T)).injective
  rw [AddEquiv.apply_symm_apply]
  simp only [Sheaf.H.equiv₀, AddEquiv.trans_apply]
  rw [show Ext.addEquiv₀ (Ext.mk₀ f) = f from Ext.addEquiv₀.apply_symm_apply _]
  rw [Adjunction.homAddEquiv_apply, constantSheafAdj_homEquiv_apply]
  rfl

/-- The class of `O(D)` in `H¹(T, 𝔾ₘ)` is the supported integral unit followed by the class of
any extension `0 → 𝔾ₘ → E → i_* ℤ → 0` receiving an equivariant map from the frame torsor of
`O(D)` over the supported section one. -/
theorem toCohomologicalPicardGroup_dual_eq_comp_extClass {D T : Scheme.{u}} (i : D ⟶ T)
    [Scheme.Modules.IsInvertible (Scheme.Modules.dual i.ker.toModules)]
    [SheafOfModules.IsInvertible.{u, u, u} (Scheme.Modules.dual i.ker.toModules)]
    {E : Sheaf T.smallEtaleTopology AddCommGrpCat.{u + 1}} {a : T.gmSheaf ⟶ E}
    {b : E ⟶ (lowerStar AddCommGrpCat.{u + 1} i).obj (supportedIntegralConstant D)}
    {hab : a ≫ b = 0} (hE : (ShortComplex.mk a b hab).ShortExact)
    (f : (Scheme.Modules.etaleIsoTorsor (Scheme.Modules.dual i.ker.toModules)).sheaf ⟶
      (sheafCompose T.smallEtaleTopology (forget AddCommGrpCat.{u + 1})).obj E)
    (hf : ∀ (U : T.Etaleᵒᵖ) (g : T.gmSheaf.obj.obj U)
      (p : (Scheme.Modules.etaleIsoTorsor
        (Scheme.Modules.dual i.ker.toModules)).sheaf.obj.obj U),
      @id (E.obj.obj U) (f.hom.app U ((Scheme.Modules.etaleIsoTorsor
        (Scheme.Modules.dual i.ker.toModules)).vadd U g p)) =
        a.hom.app U g + (@id (E.obj.obj U) (f.hom.app U p)))
    (hb : ∀ (U : T.Etaleᵒᵖ) (p : (Scheme.Modules.etaleIsoTorsor
        (Scheme.Modules.dual i.ker.toModules)).sheaf.obj.obj U),
      b.hom.app U (f.hom.app U p) =
        ((lowerStar AddCommGrpCat.{u + 1} i).obj (supportedIntegralConstant D)).obj.map
          ((MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale T).from U.unop).op
          ((supportedIntegralUnit i).hom.app (op (Scheme.Etale.mk (𝟙 T)))
            (supportedIntegralOne T))) :
    Scheme.Pic.toCohomologicalPicardGroup T
        (Scheme.Pic.ofIsInvertible (Scheme.Modules.dual i.ker.toModules)) =
      (Ext.mk₀ (supportedIntegralUnit i)).comp hE.extClass (zero_add 1) := by
  let P := Scheme.Modules.etaleIsoTorsor (Scheme.Modules.dual i.ker.toModules)
  let terminal := MorphismProperty.Over.mkIdTerminal @AlgebraicGeometry.Etale T
  let s := (supportedIntegralUnit i).hom.app (op (Scheme.Etale.mk (𝟙 T)))
    (supportedIntegralOne T)
  let Q := Sheaf.Torsor.lifts terminal hE s
  have hp : Sheaf.Torsor.classH1 T.gmSheaf terminal ⟦P⟧ =
      Sheaf.H.δSections hE terminal s := by
    have heq := Sheaf.Torsor.classH1_eq_map_of_equivariant terminal (𝟙 T.gmSheaf) P Q
      (fun U p ↦ ⟨f.hom.app U p, hb U p⟩)
      (fun U V g p ↦ Subtype.ext (by
        change E.obj.map g (f.hom.app U p) = f.hom.app V (P.sheaf.obj.map g p)
        exact ConcreteCategory.congr_hom (f.hom.naturality g).symm p))
      (fun U g p ↦ Subtype.ext (by
        change f.hom.app U (P.vadd U g p) = (@id (E.obj.obj U) (f.hom.app U p)) + a.hom.app U g
        simpa only [id_eq, P, add_comm] using hf U g p))
    rw [Sheaf.Torsor.classH1_lifts] at heq
    simpa only [Sheaf.H.map_apply, Ext.comp_mk₀_id] using heq.symm
  rw [Scheme.Pic.toCohomologicalPicardGroup_apply, Scheme.Pic.ofIsInvertible,
    Scheme.Pic.etaleTorsorClass_mk]
  refine hp.trans ?_
  rw [Sheaf.H.δ_apply]
  exact congrArg (fun x ↦ x.comp hE.extClass (zero_add 1))
    (equiv₀_symm_supportedIntegralOne T _ (supportedIntegralUnit i))

end AlgebraicGeometry.Etale
