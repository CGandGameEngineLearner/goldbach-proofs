import Mathlib
import Conjectures.MathEncyclopedia.PerfectFieldResolution.Book030

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math (25d68c071b4859f800ddbe07a3d51f37830104d2).
-- Modules Book000 through Book030 combine and update its proof of positive-characteristic
-- supported log resolution for version 4.36.0 and Mathlib.

open AlgebraicGeometry CategoryTheory

theorem Conjectures.MathEncyclopedia.PerfectFieldResolution : (by
  classical
  exact
    ∀ (k : Type*) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (X : AlgebraicGeometry.Scheme)
     (s : Quiver.Hom X (AlgebraicGeometry.Spec (CommRingCat.of k))) [AlgebraicGeometry.IsIntegral X]
     [AlgebraicGeometry.LocallyOfFiniteType s] [AlgebraicGeometry.QuasiCompact s] [AlgebraicGeometry.IsSeparated s],
     ∃ (Y : AlgebraicGeometry.Scheme) (f : Quiver.Hom Y X), AlgebraicGeometry.IsIntegral Y ∧ AlgebraicGeometry.IsProper f ∧
     AlgebraicGeometry.Smooth (CategoryTheory.CategoryStruct.comp f s) ∧ AlgebraicGeometry.Scheme.BirationalOver f (CategoryTheory.CategoryStruct.id X)) := by
  classical
  intro k _ _ p _ _ X s _ _ _ _
  have hp : 0 < ringChar k := by
    rw [ringChar.eq k p]
    exact (Fact.out : p.Prime).pos
  have : LocallyOfFinitePresentation s :=
    LocallyOfFinitePresentation.iff_locallyOfFiniteType.mpr inferInstance
  let U : X.Opens := s.smoothLocus
  have hU_dense : Dense (U : Set X) := s.dense_smoothLocus_of_perfectField
  let a : X.IdealSheafData := Scheme.IdealSheafData.vanishingIdeal U.compl
  have ha_supp : a.support = U.compl := by
    ext x
    exact Set.ext_iff.mp (Scheme.IdealSheafData.coe_support_vanishingIdeal (X := X) U.compl) x
  have ha_ne : a ≠ ⊥ := by
    intro h
    have htop : a.support = ⊤ := Scheme.IdealSheafData.support_eq_top_iff.mpr h
    obtain ⟨x, hx⟩ := hU_dense.nonempty
    have hxc : x ∈ (U.compl : Set X) := by
      rw [← ha_supp, htop]
      trivial
    exact hxc hx
  have hreg : ∀ x : X, x ∉ a.support → IsRegularLocalRing (X.presheaf.stalk x) := by
    intro x hx
    rw [ha_supp] at hx
    have hxs : x ∈ s.smoothLocus := by
      by_contra h
      exact hx h
    exact (OAI.AlgebraicGeometry.Smooth.mem_smoothLocus_iff_regular s x).mp hxs
  obtain ⟨I, Y, f, -, -, hres, -⟩ :=
    OAI.AlgebraicGeometry.Resolution.supported_log_resolution k hp X s a ha_ne hreg ∅ Set.finite_empty (by simp)
  have hbir : Scheme.BirationalOver f (CategoryStruct.id X) := by
    refine ⟨{
      source := f ⁻¹ᵁ a.support.compl
      dense_source := hres.densePreimage
      target := a.support.compl
      dense_target := hres.dense
      iso := @asIso _ _ _ _ (f ∣_ a.support.compl) hres.iso
    }, ?_⟩
    simp [Scheme.PartialIso.IsOver, morphismRestrict_ι]
  exact ⟨Y, f, hres.integral, hres.proper, hres.smooth, hbir⟩
