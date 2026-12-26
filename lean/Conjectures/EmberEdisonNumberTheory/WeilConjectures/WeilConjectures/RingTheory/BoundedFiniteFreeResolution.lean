/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.GlobalDimension
public import Mathlib.RingTheory.Noetherian.Defs
public import Mathlib.RingTheory.LocalRing.Module
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.CohenMacaulayFreeResolutionConstruction
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.ProjectiveResolutionKernelProjective
import Mathlib.RingTheory.Noetherian.Basic
import Conjectures.EmberEdisonNumberTheory.WeilConjectures.WeilConjectures.RingTheory.FiniteFreeExactSequenceResolution

/-!
# Bounded finite free resolutions

A finite module `M` over a noetherian local ring with a projective resolution of length at most
`d` has a finite free resolution of length at most `d`
(`ModuleCat.exists_bounded_finite_free_resolution`).

## Implementation details

If `d = 0`, `M` is projective, hence free, and is its own resolution. If `d > 0`, resolve `M` by
finite free modules and let `K` be the kernel of the map out of degree `d - 1`. By the length
bound `K` is projective; it is finite as a submodule of a finite module over a noetherian ring,
hence free. Replacing the degree `d` term by `K` and truncating above gives the resolution.

## References

* [Stacks, Tag 0CXF]
* [Stacks, Tag 00NX]
* [Stacks, Tag 00LP]
* [Stacks, Tag 00O5]
* [Stacks, Tag 00IK]
-/

set_option relaxedAutoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxSynthPendingDepth 3

@[expose] public section
universe u v
open CategoryTheory CategoryTheory.Limits
namespace ModuleCat
/-- A finite module over a noetherian local ring with a projective resolution of length at most
`d` has a projective resolution by finite free modules vanishing above degree `d`. -/
theorem exists_bounded_finite_free_resolution {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : ModuleCat.{max u v} R) [Module.Finite R M]
    (d : ℕ) (h : HasProjectiveResolutionLE M d) :
    ∃ P : ProjectiveResolution M,
      (∀ i : ℕ, d < i → IsZero (P.complex.X i)) ∧
      (∀ i : ℕ, Module.Finite R (P.complex.X i) ∧ Module.Free R (P.complex.X i)) := by
  classical
  cases d with
  | zero =>
    let : Module.Projective R M := projective_of_projective_resolution_length_zero M h
    let : Module.Free R M := Module.free_of_flat_of_isLocalRing
    refine ⟨ProjectiveResolution.self M, ?_, ?_⟩
    · intro i hi
      exact HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
    · intro i
      cases i with
      | zero =>
        change Module.Finite R (((ChainComplex.single₀ _).obj M).X 0) ∧
          Module.Free R (((ChainComplex.single₀ _).obj M).X 0)
        rw [ChainComplex.single₀_obj_zero]
        exact ⟨inferInstance, inferInstance⟩
      | succ i =>
        have hz : IsZero ((ProjectiveResolution.self M).complex.X (i + 1)) :=
          HomologicalComplex.isZero_single_obj_X _ _ _ _ (by omega)
        let := ModuleCat.subsingleton_of_isZero hz
        exact ⟨inferInstance, inferInstance⟩
  | succ k =>
    obtain ⟨T, hT, hzero, hlast, ⟨e⟩, hfree⟩ :=
      IsLocalRing.exists_finite_free_resolution_data (R := R) M (k + 1)
    let S := (ComposableArrows.natAddLEFunctor
      (n := k + 1 + 3) (k := 2) (l := k + 1) (by omega)).obj T
    let j : T.obj' 1 ⟶ S.left := T.map' 1 2
    have hj : Mono j := (hT.exact 0).mono_g (hzero.eq_of_src _ _)
    let := hj
    have hpre : (S.precomp j).Exact := by
      refine ComposableArrows.exact_of_δ₀ ?_ ?_
      · refine ComposableArrows.exact₂_mk _ ?_ ?_
        · change T.map' 1 2 ≫ T.map' 2 3 = 0
          exact hT.toIsComplex.zero 1
        · exact hT.exact 1
      · exact ComposableArrows.natAddLEFunctor_obj_exact _ hT
    have hepi : Epi (S.map' k (k + 1)) := by
      change Epi (T.map' (2 + k) (2 + (k + 1)))
      have hg : T.map' (2 + (k + 1)) (k + 4) = 0 := hlast.eq_of_tgt _ _
      exact (hT.exact' (2 + k) (2 + (k + 1)) (k + 4)
        (by omega) (by omega) (by omega)).epi_f hg
    let := hepi
    have hM : HasProjectiveResolutionLE S.right (k + 1) := by
      change HasProjectiveResolutionLE (T.obj' (2 + (k + 1))) (k + 1)
      have he : 2 + (k + 1) = k + 1 + 2 := by omega
      simp only [ComposableArrows.obj', he]
      obtain ⟨P, hP⟩ := h
      let Q : ProjectiveResolution (T.obj' (k + 1 + 2)) :=
        { complex := P.complex
          projective := P.projective
          π := P.π ≫ (ChainComplex.single₀ _).map e.toModuleIso.inv }
      exact ⟨Q, hP⟩
    have hF (i : ℕ) (hi : i < k + 1) :
        Module.Projective R (S.obj' i (Nat.le_of_lt hi)) := by
      change Module.Projective R (T.obj' (2 + i) (by omega))
      have he : 2 + i = i + 2 := by omega
      have heX : T.obj' (2 + i) (by omega) = T.obj' (i + 2) (by omega) := by
        exact congrArg T.obj (Fin.ext he)
      rw [heX]
      let : Module.Free R (T.obj' (i + 2) (by omega)) := (hfree ⟨i, hi⟩).1
      infer_instance
    let : Epi (S.map' ((k + 1) - 1) (k + 1)) := by
      simpa only [Nat.add_sub_cancel] using hepi
    let : Module.Projective R (T.obj' 1) :=
      projective_of_exact_partial_projective_resolution (k + 1) (by omega)
        S hM _ j hpre hF
    let : Module.Finite R S.left := (hfree ⟨0, by omega⟩).2
    let : Module.Finite R (T.obj' 1) :=
      Module.Finite.of_injective j.hom ((ModuleCat.mono_iff_injective j).1 hj)
    let : Module.Free R (T.obj' 1) := Module.free_of_flat_of_isLocalRing
    have hf (i : ℕ) (hi : i ≤ k + 1) :
        Module.Finite R (T.obj' (i + 1) (by omega)) ∧
          Module.Free R (T.obj' (i + 1) (by omega)) := by
      cases i with
      | zero => exact ⟨inferInstance, inferInstance⟩
      | succ i =>
        have hi' : i < k + 1 := by omega
        exact ⟨(hfree ⟨i, hi'⟩).2, (hfree ⟨i, hi'⟩).1⟩
    obtain ⟨P, hP, hfin⟩ :=
      exists_bounded_finite_free_resolution_of_exact_sequence (k + 1) T hT hzero hlast hf
    let Q : ProjectiveResolution M :=
      { complex := P.complex
        projective := P.projective
        π := P.π ≫ (ChainComplex.single₀ _).map e.toModuleIso.hom }
    exact ⟨Q, hP, hfin⟩
end ModuleCat
