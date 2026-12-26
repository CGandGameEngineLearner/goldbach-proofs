/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.OrdinarySupportedKummerBoundary
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.SupportedDivisorTorsorClass

/-!
# Chern normalization of the supported Cartier Kummer class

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
open scoped CategoryTheory.Functor
namespace AlgebraicGeometry.Etale

-- Match the stored instances of the boundary and scalar interfaces.
set_option linter.auxLemma false in
attribute [local instance 100000] DerivedCategoryModule._proof_1 DerivedCategoryModule._proof_2

/-- Forgetting support in the normalized relative boundary gives the positive Kummer
Chern class of the dual Cartier ideal, with the canonical integral constant unit. -/
theorem supported_kummer_chern_realization (T : Scheme.{u}) (N : ℕ)
    (A : Type (u + 1)) [CommRing A] (hA : (N : A) = 0)
    (hT : IsUnit (N : Γ(T, ⊤))) {D : Scheme.{u}} (i : D ⟶ T)
    [IsClosedImmersion i] (hI : i.ker.IsInvertible)
    (κ : Ext ((lowerStar (ModuleCat.{u + 1} A) i).obj (ordinaryFiniteConstant A D))
      (Scheme.finiteEtaleTateLine T N A hA) 2)
    (hκ : SupportedKummerBoundary A N hA i hI hT κ) :
    (Ext.mk₀ (supportedIntegralUnit i)).comp
      ((Ext.mk₀ (supportedIntegralGenerator A i)).comp
        (κ.mapExactFunctor (moduleAbelianForget A T)) (zero_add 2))
      (zero_add 2) = supportedKummerChern A N hA i hI hT := by
  classical
  let := hI.isInvertible_dual_toModules
  let := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible
    (Scheme.Modules.dual i.ker.toModules)
  let W : T.Opens :=
    ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  unfold SupportedKummerBoundary at hκ
  obtain ⟨τ, E, a, b, hab, hE, f, hτ, hf, hb, hzero, hext⟩ := hκ W rfl
  have hpic := toCohomologicalPicardGroup_dual_eq_comp_extClass i hE f hf hb
  have hchern : supportedKummerChern A N hA i hI hT =
      ((Ext.mk₀ (supportedIntegralUnit i)).comp
        (hE.extClass.comp (T.kummerSequence_shortExact N hT).extClass
          (rfl : 1 + 1 = 2)) (zero_add 2)).comp
        (Ext.mk₀ (ordinaryFiniteRootMap A N hA T)) (add_zero 2) := by
    unfold supportedKummerChern
    rw [hpic]
    change Sheaf.H.map _ 2
      (((Ext.mk₀ (supportedIntegralUnit i)).comp hE.extClass (zero_add 1)).comp
        (T.kummerSequence_shortExact N hT).extClass (rfl : 1 + 1 = 2)) = _
    simp only [Sheaf.H.map_apply, Ext.comp_assoc]
  rw [hext]
  simpa only [Ext.comp_assoc] using hchern.symm

end AlgebraicGeometry.Etale
