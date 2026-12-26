/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.MPseudoCoherent
public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.RingPseudoCoherent
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.RingTheory.Localization.Away.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.MPseudoCoherentVanishingBase
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.PseudoCoherentDistinguishedTriangle
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.PseudoCoherentIffAllM
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.HomologyVanishingLocalizationSpan
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.MPseudoCoherentLocalizationConeStep

/-!
# Gluing pseudo-coherence over a finite standard-open cover

For finitely many elements of a commutative ring generating the unit ideal, a complex of
modules is (`m`-)pseudo-coherent as soon as all its localizations at these elements are.

## References

* [Stacks, Tag 066D]
* [Stacks, Tag 064P]
* [Stacks, Tag 064U]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3


@[expose] public section

universe w₁ w₂ v₁ u₁

open CategoryTheory

namespace DerivedCategory

private theorem isMPseudoCoherent_boundedAbove
    {R : Type u₁} [CommRing R] [HasDerivedCategory.{w₁} (ModuleCat.{v₁} R)]
    (m : ℤ) (C : DerivedCategory (ModuleCat.{v₁} R)) (hC : IsMPseudoCoherent m C) :
    ∃ n : ℤ, ∀ j : ℤ, n < j → Limits.IsZero ((homologyFunctor (ModuleCat.{v₁} R) j).obj C) := by
  obtain ⟨E, a, b, hge, hle, hfree, α, hiso, hepi⟩ := hC
  have : E.IsStrictlyLE b := hle
  have : (Q.obj E).IsLE b := inferInstance
  refine ⟨max m b, fun j hj ↦ ?_⟩
  have : IsIso ((homologyFunctor (ModuleCat.{v₁} R) j).map α) :=
    hiso j (lt_of_le_of_lt (le_max_left m b) hj)
  exact (isZero_of_isLE (Q.obj E) b j
    (lt_of_le_of_lt (le_max_right m b) hj)).of_iso
      (asIso ((homologyFunctor (ModuleCat.{v₁} R) j).map α)).symm

/-- Pseudo-coherence, including fixed-degree pseudo-coherence, glues under localization at
finitely many elements generating the unit ideal. -/
theorem ringPseudoCoherent_localization_glue
    {A : Type u₁} [CommRing A] [HasDerivedCategory.{w₁} (ModuleCat.{max u₁ v₁} A)]
    (m : ℤ) (M : CochainComplex (ModuleCat.{max u₁ v₁} A) ℤ)
    (r : ℕ) (f : Fin r → A)
    [∀ i : Fin r, HasDerivedCategory.{w₂} (ModuleCat.{max u₁ v₁} (Localization.Away (f i)))]
    (hf : Ideal.span (Set.range f) = ⊤) :
    ((∀ i : Fin r, IsMPseudoCoherent m
        (Q.obj ((Functor.mapHomologicalComplex
          (ModuleCat.extendScalars (algebraMap A (Localization.Away (f i))))
          (ComplexShape.up ℤ)).obj M))) →
      IsMPseudoCoherent m (Q.obj M)) ∧
    ((∀ i : Fin r, IsPseudoCoherent
        (Q.obj ((Functor.mapHomologicalComplex
          (ModuleCat.extendScalars (algebraMap A (Localization.Away (f i))))
          (ComplexShape.up ℤ)).obj M))) →
      IsPseudoCoherent (Q.obj M)) := by
  classical
  have glue (m : ℤ) (M : CochainComplex (ModuleCat.{max u₁ v₁} A) ℤ)
      (hlocal : ∀ i : Fin r, IsMPseudoCoherent m
        (Q.obj ((Functor.mapHomologicalComplex
          (ModuleCat.extendScalars (algebraMap A (Localization.Away (f i))))
          (ComplexShape.up ℤ)).obj M))) : IsMPseudoCoherent m (Q.obj M) := by
    have bounded : ∃ n : ℤ, ∀ j : ℤ, n < j →
        Limits.IsZero ((homologyFunctor (ModuleCat.{max u₁ v₁} A) j).obj (Q.obj M)) := by
      have hb (i : Fin r) := isMPseudoCoherent_boundedAbove m _ (hlocal i)
      choose bound hbound using hb
      obtain ⟨n, hn⟩ := (Set.finite_range bound).bddAbove
      refine ⟨n, fun j hj ↦ homology_vanishes_of_localization_span M r f hf j ?_⟩
      intro i
      exact hbound i j (lt_of_le_of_lt (hn (Set.mem_range_self i)) hj)
    have descent (k : ℕ) :
        ∀ (K : CochainComplex (ModuleCat.{max u₁ v₁} A) ℤ),
        (∀ i : Fin r, IsMPseudoCoherent m
          (Q.obj ((Functor.mapHomologicalComplex
            (ModuleCat.extendScalars (algebraMap A (Localization.Away (f i))))
            (ComplexShape.up ℤ)).obj K))) →
        (∀ j : ℤ, m + (k : ℤ) ≤ j →
          Limits.IsZero ((homologyFunctor (ModuleCat.{max u₁ v₁} A) j).obj (Q.obj K))) →
        IsMPseudoCoherent m (Q.obj K) := by
      induction k with
      | zero =>
        intro K hK hvan
        exact isMPseudoCoherent_of_homology_vanishes m (Q.obj K)
          (fun j hj ↦ hvan j (by simpa using hj))
      | succ k ih =>
        intro K hK hvan
        obtain ⟨E, N, a, b, c, hT, hE, hNvan, hNlocal⟩ :=
          isMPseudoCoherent_localization_cone_step K r f hf m (m + (k : ℤ))
            (by omega) (fun j hj ↦ hvan j (by omega)) hK
        have hN := ih N hNlocal (fun j hj ↦ hNvan j (by omega))
        exact (isMPseudoCoherent_of_distinguished_triangle A m
          (Pretriangulated.Triangle.mk a b c) hT).2.1 hE hN
    obtain ⟨n, hn⟩ := bounded
    exact descent (n - m + 1).toNat M hlocal (fun j hj ↦ hn j (by omega))
  refine ⟨glue m M, ?_⟩
  intro hlocal
  apply (isPseudoCoherent_iff_forall_isMPseudoCoherent A M).2
  intro k
  apply glue k M
  intro i
  exact (isPseudoCoherent_iff_forall_isMPseudoCoherent (Localization.Away (f i))
    ((Functor.mapHomologicalComplex
      (ModuleCat.extendScalars (algebraMap A (Localization.Away (f i))))
      (ComplexShape.up ℤ)).obj M)).1 (hlocal i) k

end DerivedCategory
