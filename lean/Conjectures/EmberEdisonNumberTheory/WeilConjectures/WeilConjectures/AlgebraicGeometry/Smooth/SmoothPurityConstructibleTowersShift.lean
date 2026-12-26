/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeShift
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.SixFunctors.Integral.IntegralReductionDevissage

/-!
# Shifts of constructible coefficient towers

We show that constructible finite-Tor coefficient towers are stable under shifts
(`AlgebraicGeometry.ProEtale.SpTowerCalculus.spConstructibleTorTowers_shift`).
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (T : Scheme.{u})

/-- Level evaluation on derived coefficient towers commutes with shifts. -/
noncomputable instance commShift_spDerivedCoefficientEvaluation
    (D : SpCoefficientTowersAbelian l E T) (m : ℕ) :
    (spDerivedCoefficientEvaluation l E T D m).CommShift ℤ := by
  letI := D.hasDerived
  letI : (spCoefficientEvaluation l E T D.equivalence m).Additive :=
    Functor.additive_of_preserves_binary_products _
  exact @Functor.instCommShiftDerivedCategoryMapDerivedCategoryInt _ _ _ D.hasDerived _ _ _
    (HasDerivedCategory.standard _) _ _ (D.evaluationLimits m) (D.evaluationColimits m)

/-- The `i`-th homology sheaf of a level of `K⟦n⟧` is the `(n + i)`-th homology sheaf of the
same level of `K`. -/
noncomputable def spDerivedCoefficientEvaluationHomologyShiftIso
    (D : SpCoefficientTowersAbelian l E T) (m : ℕ) (K : spDerivedCoefficientTowers l E T D)
    (n i : ℤ) :
    (@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))))
      _ _ (HasDerivedCategory.standard _) i).obj
      ((spDerivedCoefficientEvaluation l E T D m).obj (K⟦n⟧)) ≅
    (@DerivedCategory.homologyFunctor
      (Scheme.proEtaleRingModules T (Scheme.proEtaleConstantRing T
        (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (m + 1))))
      _ _ (HasDerivedCategory.standard _) (n + i)).obj
      ((spDerivedCoefficientEvaluation l E T D m).obj K) :=
  (DerivedCategory.homologyFunctor _ i).mapIso
      (((spDerivedCoefficientEvaluation l E T D m).commShiftIso n).app K) ≪≫
    ((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app _

/-- Shifts preserve constructible complexes of finite Tor dimension. -/
theorem spFiniteConstructibleTor_shift {T : Scheme.{u}} {A : Type u} [CommRing A] [Finite A]
    {K : Scheme.proEtaleDerivedCategory T A} (hK : spFiniteConstructibleTor T A K) (n : ℤ) :
    spFiniteConstructibleTor T A (K⟦n⟧) := by
  obtain ⟨⟨a, b, hab, hz⟩, hcons, c, d, ht⟩ := hK
  have e (i : ℤ) := ((DerivedCategory.homologyFunctor _ 0).shiftIso n i (n + i) rfl).app K
  exact ⟨⟨a - n, b - n, by omega, fun i hi ↦ (e i).isZero_iff.2 (hz (n + i) (by omega))⟩,
    fun i ↦ WeilConjectures.isConstructibleProEtaleModuleSheaf_of_iso T (e i).symm
      (hcons (n + i)), c - n, d - n, ht.shift n⟩

namespace SpTowerCalculus

/-- Constructible towers are stable under shifts. -/
theorem spConstructibleTorTowers_shift {T : Scheme.{u}} (a : SpCoefficientTowersAbelian l E T)
    {K : spDerivedCoefficientTowers l E T a} (hK : spConstructibleTorTowers l E T a K) (n : ℤ) :
    spConstructibleTorTowers l E T a (K⟦n⟧) := by
  obtain ⟨hlev, b₁, b₂, c, d, hb, hcd, hbd⟩ := hK
  refine ⟨fun m ↦ ?_, b₁ - n, b₂ - n, c - n, d - n, by omega, by omega,
    fun m ↦ ⟨fun i hi ↦ ?_, ?_⟩⟩
  · obtain ⟨⟨b₁', b₂', hb', hz⟩, hcons, c', d', ht⟩ := hlev m
    refine ⟨⟨b₁' - n, b₂' - n, by omega, fun i hi ↦ ?_⟩, fun i ↦ ?_,
      c' - n, d' - n, ?_⟩
    · exact (spDerivedCoefficientEvaluationHomologyShiftIso l E T a m K n i).isZero_iff.2
        (hz (n + i) (by omega))
    · exact WeilConjectures.isConstructibleProEtaleModuleSheaf_of_iso T
        (spDerivedCoefficientEvaluationHomologyShiftIso l E T a m K n i).symm (hcons (n + i))
    · exact (ht.shift n).of_iso
        (((spDerivedCoefficientEvaluation l E T a m).commShiftIso n).app K).symm
  · exact (spDerivedCoefficientEvaluationHomologyShiftIso l E T a m K n i).isZero_iff.2
      ((hbd m).1 (n + i) (by omega))
  · exact ((hbd m).2.shift n).of_iso
      (((spDerivedCoefficientEvaluation l E T a m).commShiftIso n).app K).symm

end SpTowerCalculus

end AlgebraicGeometry.ProEtale
