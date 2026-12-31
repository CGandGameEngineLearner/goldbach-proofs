import Conjectures.Goldbach.BlueKloostermanModulationV2.Pack42
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
-- SPDX-License-Identifier: Apache-2.0

/-
Copyright (c) 2026 The Erdős 287 contributors. All rights reserved.
Adapted from github.com/Galuisss/erdos-287-lean, commit
5c8d4de04cfcc78f4fe458a526186930c3f3a6ef, Apache-2.0.
The declarations already furnished by BlueKloostermanModulationV2 are omitted.
-/

-- Adapted from Erdos287/TauCetiPort/Smooth/ClassicalEquation.lean, modified.
namespace Erdos287.TauCetiPort.Smooth
open MeasureTheory Set MaassPoincare Filter
open scoped ContDiff Topology

theorem smallEigenvectorSmoothRepresentative_laplacian {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (hlam0 : 0 ≤ lam) (hlam : lam ≤ 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val) (z : UpperHalfPlane) :
    hyperbolicLaplacian (smallEigenvectorSmoothRepresentative hN u lam hlam0 hlam heig).val z =
      (lam : ℂ) * (smallEigenvectorSmoothRepresentative hN u lam hlam0 hlam heig).val z := by
  have he : surfaceLaplacian hN u = ((1 / 4 - complementaryOrder lam ^ 2 : ℝ) : ℂ) • u.val := by
    rwa [complementaryOrder_eigenvalue hlam]
  change hyperbolicLaplacian (originalEigenfunction hN u (complementaryOrder lam) he) z =
    (lam : ℂ) * originalEigenfunction hN u (complementaryOrder lam) he z
  have h := originalEigenfunction_laplacian hN u (complementaryOrder_nonneg lam)
    (complementaryOrder_le_one hlam0) he z
  rwa [complementaryOrder_eigenvalue hlam] at h

end Erdos287.TauCetiPort.Smooth

-- Adapted from Erdos287/SpectralGap/AllCuspResolvent.lean, modified.
namespace Erdos287.SpectralGap
open MeasureTheory Set MaassPoincare

theorem surfaceSpectralProjection_mem_allCuspSurfaceSpace {N : ℕ} (hN : 0 < N)
    (B : Set ℝ) (hB : MeasurableSet B) (u : Lp ℂ 2 (quotientArea N))
    (hu : u ∈ allCuspSurfaceSpace hN) :
    surfaceSpectralProjection hN B hB u ∈ allCuspSurfaceSpace hN := by
  have hcomm : Commute (surfaceResolvent hN) (allCuspProjection hN) := by
    apply ContinuousLinearMap.ext
    intro f
    exact (allCuspProjection_surfaceResolvent hN f).symm
  have he := KuznetsovRadial.surfaceSpectralProjection_commuting hN (allCuspProjection hN) hcomm B hB u
  have hfix : allCuspProjection hN u = u :=
    (allCuspSurfaceSpace hN).starProjection_eq_self_iff.mpr hu
  rw [hfix] at he
  rw [he]
  exact (allCuspSurfaceSpace hN).starProjection_apply_mem _

end Erdos287.SpectralGap

-- Adapted from Erdos287/SpectralGap/OldNew/CommutingExtraction.lean, modified.
section
namespace Erdos287.SpectralGap.OldNew

open Module.End

theorem exists_complex_joint_eigenvector {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] [Nontrivial E] (T : ι → Module.End ℂ E)
    (hcomm : Pairwise (fun i j => Commute (T i) (T j))) :
    ∃ (χ : ι → ℂ) (u : E), u ≠ 0 ∧ ∀ i, T i u = χ i • u := by
  classical
  suffices ∀ n, Module.finrank ℂ E = n →
      ∃ (χ : ι → ℂ) (u : E), u ≠ 0 ∧ ∀ i, T i u = χ i • u by
    exact this _ rfl
  intro n hn
  induction n using Nat.strongRecOn generalizing E with
  | ind n ih =>
    by_cases hall : ∀ i, ∃ μ, eigenspace (T i) μ = ⊤
    · choose χ hχ using hall
      obtain ⟨u, hu⟩ := exists_ne (0 : E)
      refine ⟨χ, u, hu, ?_⟩
      intro i
      apply mem_eigenspace_iff.mp
      rw [hχ i]
      trivial
    · push_neg at hall
      obtain ⟨i, hi⟩ := hall
      obtain ⟨μ, hμ⟩ := (T i).exists_eigenvalue
      let W := eigenspace (T i) μ
      letI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hμ
      have hW : Module.finrank ℂ W < n := by
        rw [← hn]
        exact Submodule.finrank_lt (hi μ)
      have hc (j : ι) : Commute (T i) (T j) := by
        by_cases hij : i = j
        · subst j
          rfl
        · exact hcomm hij
      have hinv (j : ι) : Set.MapsTo (T j) W W := by
        intro x hx
        apply mem_eigenspace_iff.mpr
        calc
          T i (T j x) = T j (T i x) := congrArg (fun A : Module.End ℂ E => A x) (hc j).eq
          _ = T j (μ • x) := congrArg (T j) (mem_eigenspace_iff.mp hx)
          _ = μ • T j x := map_smul _ _ _
      let S : ι → Module.End ℂ W := fun j => (T j).restrict (hinv j)
      have hS : Pairwise (fun j k => Commute (S j) (S k)) := by
        intro j k hjk
        exact LinearMap.restrict_commute (hcomm hjk) (hinv j) (hinv k)
      obtain ⟨χ, u, hu, he⟩ := ih (Module.finrank ℂ W) hW S hS rfl
      refine ⟨χ, u.val, (fun hz => hu (Subtype.ext hz)), ?_⟩
      intro j
      exact congrArg Subtype.val (he j)
end Erdos287.SpectralGap.OldNew
end

-- Adapted from Erdos287/SpectralGap/Residual/HeckeMean.lean, modified.
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory MaassPoincare CuspNormalizer TauCetiPort.Hecke
open scoped MatrixGroups

noncomputable section


lemma modularCusp_row_periodic {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    Function.Periodic (fun x => modularCuspChart hN F g (horocyclePoint x y hy)) 1 := by
  intro x
  have hh := modularCuspChart_periodic hN F g 1 (horocyclePoint x y hy)
  have he : (1 : ℝ) +ᵥ horocyclePoint x y hy = horocyclePoint (x + 1) y hy := by
    simpa only [Int.cast_one] using (horocyclePoint_add_int 1 x y hy).symm
  simpa only [Int.cast_one, he] using hh

lemma modularCusp_row_continuous {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    Continuous (fun x => modularCuspChart hN F g (horocyclePoint x y hy)) := by
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  simpa only [hcoord] using
    ((modularCuspChart_coordinateSmooth hN F g).horizontal y hy).continuous

lemma modularCusp_mean_eq_integral {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN F g) 0 y =
      ∫ x in (0 : ℝ)..1, modularCuspChart hN F g (horocyclePoint x y hy) := by
  unfold heightFourierCoefficient
  simp only [phase, neg_zero, Int.cast_zero, zero_mul, Complex.exp_zero, mul_one]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [UpperHalfPlane.ofComplex_apply_of_im_pos (z := (⟨x, y⟩ : ℂ)) hy]
  rfl

lemma modularCusp_affine_integral {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) {y a : ℝ} (hy : 0 < y) (ha : 0 < a)
    (t L : ℝ) (k : ℕ) (hk : a * L = k) :
    (∫ x in (0 : ℝ)..L,
      modularCuspChart hN F g
        (horocyclePoint (a * x + t) (a * y) (mul_pos ha hy))) =
      (L : ℂ) * heightFourierCoefficient (modularCuspChart hN F g) 0 (a * y) := by
  rw [modularCusp_mean_eq_integral hN F g (mul_pos ha hy)]
  apply periodic_integral_affine ?_ (modularCusp_row_periodic hN F g (mul_pos ha hy))
    ha.ne' t L k hk
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, a * y⟩ : ℂ) =
      horocyclePoint x (a * y) (mul_pos ha hy) := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos (mul_pos ha hy)]
    rfl
  simpa only [hcoord] using
    ((modularCuspChart_coordinateSmooth hN F g).horizontal (a * y) (mul_pos ha hy)).continuous

def primeCuspTarget {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (i : Option (Fin p)) : SL(2, ℤ) :=
  (primeReal_mul_upper_factor hp i g).choose

def primeCuspUpper {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (i : Option (Fin p)) :
    UpperIntegral p :=
  (primeReal_mul_upper_factor hp i g).choose_spec.choose

lemma primeCusp_factor {p : ℕ} (hp : 0 < p) (g : SL(2, ℤ)) (i : Option (Fin p)) :
    primeReal hp i * realEmbedding g =
      realEmbedding (primeCuspTarget hp g i) * (primeCuspUpper hp g i).element hp :=
  (primeReal_mul_upper_factor hp i g).choose_spec.choose_spec

theorem prime_branch_cusp_mean {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (F : smoothL2Domain N) (g : SL(2, ℤ)) (i : Option (Fin p))
    {y : ℝ} (hy : 0 < y) :
    (∫ x in (0 : ℝ)..(p : ℝ), F.val
      (primeReal hp i • (g • (widthDilation hN • horocyclePoint x y hy)))) =
      (p : ℂ) * heightFourierCoefficient
        (modularCuspChart hN F (primeCuspTarget hp g i)) 0
        ((primeCuspUpper hp g i).affineScale * y) := by
  let U := primeCuspUpper hp g i
  have ha : (0 : ℝ) < U.affineScale := by exact_mod_cast U.affineScale_pos
  have hk : (U.affineScale : ℝ) * (p : ℝ) = ((U.a ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast U.affineScale_mul_level
  have he (x : ℝ) : F.val
      (primeReal hp i • (g • (widthDilation hN • horocyclePoint x y hy))) =
        modularCuspChart hN F (primeCuspTarget hp g i) (horocyclePoint
          ((U.affineScale : ℝ) * x + (U.affineShift : ℝ) / N)
          ((U.affineScale : ℝ) * y) (mul_pos ha hy)) := by
    rw [← realEmbedding_smul g, ← mul_smul, primeCusp_factor hp g i, mul_smul,
      realEmbedding_smul, Hecke.upperIntegral_normalized_row hN hp U]
    rfl
  simp_rw [he]
  exact modularCusp_affine_integral hN F (primeCuspTarget hp g i) hy ha
    ((U.affineShift : ℝ) / N) (p : ℝ) (U.a ^ 2) hk

theorem smoothHecke_cusp_mean {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) (g : SL(2, ℤ))
    {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient
      (modularCuspChart hN (Hecke.smoothHeckeCorrespondence hN hp.pos F) g) 0 y =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
        heightFourierCoefficient (modularCuspChart hN F (primeCuspTarget hp.pos g i)) 0
          ((primeCuspUpper hp.pos g i).affineScale * y) := by
  let G := Hecke.smoothHeckeCorrespondence hN hp.pos F
  let row : ℝ → ℂ := fun x => modularCuspChart hN G g (horocyclePoint x y hy)
  have hcoord (x : ℝ) : UpperHalfPlane.ofComplex (⟨x, y⟩ : ℂ) = horocyclePoint x y hy := by
    rw [UpperHalfPlane.ofComplex_apply_of_im_pos hy]
    rfl
  have hrow : Continuous row := by
    simpa only [hcoord] using
      ((modularCuspChart_coordinateSmooth hN G g).horizontal y hy).continuous
  have hlong := (modularCusp_row_periodic hN G g hy).intervalIntegral_add_zsmul_eq
    (p : ℤ) 0 (fun u v => hrow.intervalIntegrable u v)
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hlong
  have he (x : ℝ) : row x = (Real.sqrt (p : ℝ) : ℂ)⁻¹ *
      ∑ i : Option (Fin p), F.val (primeReal hp.pos i •
        (g • (widthDilation hN • horocyclePoint x y hy))) := by
    change G.val (g • (widthDilation hN • horocyclePoint x y hy)) = _
    rw [show G.val = normalisedPrimeFunction hp.pos F.val from
      Hecke.smoothHeckeCorrespondence_val hN hp hpN F]
    exact congrArg ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * ·) (Hecke.primeFunction_eq_sum hp.pos F.val _)
  have hsum : (∫ x in (0 : ℝ)..(p : ℝ), row x) =
      (p : ℂ) * ((Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
        heightFourierCoefficient (modularCuspChart hN F (primeCuspTarget hp.pos g i)) 0
          ((primeCuspUpper hp.pos g i).affineScale * y)) := by
    simp_rw [he]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
    · simp_rw [prime_branch_cusp_mean hN hp.pos F g _ hy]
      rw [← Finset.mul_sum]
      ring
    · intro i _
      have hs := (coordinateSmooth_realMobius
        ((coordinateSmooth_realMobius F.property.2.1 (primeReal hp.pos i)).mobius g)
        (widthDilation hN)).horizontal y hy
      have hc : Continuous (fun x : ℝ => F.val (primeReal hp.pos i •
          (g • (widthDilation hN • horocyclePoint x y hy)))) := by
        simpa only [hcoord] using hs.continuous
      exact hc.intervalIntegrable 0 p
  rw [modularCusp_mean_eq_integral hN G g hy]
  apply mul_left_cancel₀ (show (p : ℂ) ≠ 0 by exact_mod_cast hp.ne_zero)
  exact hlong.symm.trans hsum
end

end Erdos287.SpectralGap.Residual
end

-- Adapted from Erdos287/SpectralGap/Residual/CuspPower.lean, modified.
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups ContDiff

noncomputable section


theorem allCuspidal_iff_cuspMeanCoefficient_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    IsAllCuspidal hN F ↔ ∀ g, cuspMeanCoefficient hN F g = 0 := by
  refine ⟨fun hc g => hc g 1 zero_lt_one, fun hc g y hy => ?_⟩
  rw [cuspMean_eq_power hN F g hr hF hy, hc g, zero_mul]

theorem smallEigenvector_cuspMean_eq_power {N : ℕ} (hN : 0 < N)
    (u : (surfaceLaplacian hN).domain) (lam : ℝ) (h0 : 0 ≤ lam) (hlt : lam < 1 / 4)
    (heig : surfaceLaplacian hN u = (lam : ℂ) • u.val)
    (g : SL(2, ℤ)) {y : ℝ} (hy : 0 < y) :
    heightFourierCoefficient (modularCuspChart hN
      (TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN u lam h0 hlt.le heig) g) 0 y =
      cuspMeanCoefficient hN
        (TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN u lam h0 hlt.le heig) g *
      ZeroMode.power (1 / 2 - TauCetiPort.Smooth.complementaryOrder lam) y := by
  apply cuspMean_eq_power hN _ g (r := TauCetiPort.Smooth.complementaryOrder lam)
    (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) _ hy
  intro z
  rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
  exact TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_laplacian
    hN u lam h0 hlt.le heig z

theorem smoothHecke_cuspMeanCoefficient {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) (g : SL(2, ℤ)) :
    cuspMeanCoefficient hN (Hecke.smoothHeckeCorrespondence hN hp.pos F) g =
      (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
        cuspMeanCoefficient hN F (primeCuspTarget hp.pos g i) *
          ZeroMode.power (1 / 2 - r) ((primeCuspUpper hp.pos g i).affineScale : ℝ) := by
  rw [cuspMeanCoefficient, smoothHecke_cusp_mean hN hp hpN F g zero_lt_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have ha : (0 : ℝ) < (primeCuspUpper hp.pos g i).affineScale := by
    exact_mod_cast (primeCuspUpper hp.pos g i).affineScale_pos
  simpa only [mul_one] using cuspMean_eq_power hN F (primeCuspTarget hp.pos g i) hr hF
    (mul_pos ha zero_lt_one)
end

end Erdos287.SpectralGap.Residual
end

-- Adapted from Erdos287/SpectralGap/Residual/EigenCoefficients.lean, modified.
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare
open scoped MatrixGroups

noncomputable section


def residualEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℂ) :
    Submodule ℂ (Lp ℂ 2 (quotientArea N)) :=
  originalEigenSpace hN lam ⊓ (allCuspSurfaceSpace hN)ᗮ

def eigenDomain {N : ℕ} (hN : 0 < N) (lam : ℂ) (u : originalEigenSpace hN lam) :
    (surfaceLaplacian hN).domain :=
  ⟨u.val, LinearPMap.mem_domain_of_mem_graph (originalEigenSpace_graph hN lam u)⟩

lemma eigenDomain_eigen {N : ℕ} (hN : 0 < N) (lam : ℂ) (u : originalEigenSpace hN lam) :
    surfaceLaplacian hN (eigenDomain hN lam u) = lam • u.val :=
  ((LinearPMap.image_iff (eigenDomain hN lam u).property).mpr
    (originalEigenSpace_graph hN lam u)).symm

def eigenSmooth {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    originalEigenSpace hN (lam : ℂ) →ₗ[ℂ] smoothL2Domain N where
  toFun u := TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative hN
    (eigenDomain hN (lam : ℂ) u) lam h0 hle (eigenDomain_eigen hN (lam : ℂ) u)
  map_add' u v := by
    apply smoothL2Embedding_injective N
    simp only [map_add]
    have eh (v : originalEigenSpace hN (lam:ℂ)) :=
      TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding hN
        (eigenDomain hN (lam:ℂ) v) lam h0 hle (eigenDomain_eigen hN (lam:ℂ) v)
    exact (eh (u+v)).trans (congrArg₂ (· + ·) (eh u) (eh v)).symm
  map_smul' c u := by
    apply smoothL2Embedding_injective N
    simp only [map_smul]
    have eh (v : originalEigenSpace hN (lam:ℂ)) :=
      TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding hN
        (eigenDomain hN (lam:ℂ) v) lam h0 hle (eigenDomain_eigen hN (lam:ℂ) v)
    exact (eh (c • u)).trans (congrArg (c • ·) (eh u)).symm

lemma eigenSmooth_embedding {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) :
    smoothL2Embedding N (eigenSmooth hN lam h0 hle u) = u.val :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_embedding hN
    (eigenDomain hN (lam : ℂ) u) lam h0 hle (eigenDomain_eigen hN (lam : ℂ) u)

lemma eigenSmooth_laplacian {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) (z : UpperHalfPlane) :
    hyperbolicLaplacian (eigenSmooth hN lam h0 hle u).val z =
      (lam : ℂ) * (eigenSmooth hN lam h0 hle u).val z :=
  TauCetiPort.Smooth.smallEigenvectorSmoothRepresentative_laplacian hN
    (eigenDomain hN (lam : ℂ) u) lam h0 hle (eigenDomain_eigen hN (lam : ℂ) u) z

lemma cuspChart_eq_of_congruenceClass_eq {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    {g h : SL(2, ℤ)}
    (he : congruenceClass (N := N) (effectiveProjection g) =
      congruenceClass (effectiveProjection h)) :
    modularCuspChart hN F g = modularCuspChart hN F h := by
  have hm : effectiveProjection h * (effectiveProjection g)⁻¹ ∈ effectiveGamma0 N :=
    QuotientGroup.rightRel_apply.mp (Quotient.exact he)
  funext z
  have hh := F.property.1 ⟨effectiveProjection h * (effectiveProjection g)⁻¹, hm⟩
    (effectiveProjection g • (widthDilation hN • z))
  simp only [Subgroup.mk_smul, mul_smul, inv_smul_smul] at hh
  simpa only [effectiveProjection_smul,
    modularCuspChart] using hh.symm

def cuspChartRepresentative {N : ℕ} (q : CongruenceCoset N) : SL(2, ℤ) :=
  effectiveRepresentative q.out

lemma cuspChart_eq_representative {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) :
    modularCuspChart hN F g = modularCuspChart hN F
      (cuspChartRepresentative (congruenceClass (N := N) (effectiveProjection g))) := by
  apply cuspChart_eq_of_congruenceClass_eq
  rw [cuspChartRepresentative, effectiveRepresentative_spec]
  exact (Quotient.out_eq _).symm

def cuspMeanLinear {N : ℕ} (hN : 0 < N) (g : SL(2, ℤ)) : smoothL2Domain N →ₗ[ℂ] ℂ where
  toFun F := cuspMeanCoefficient hN F g
  map_add' F G := by
    simp only [cuspMeanCoefficient, modularCusp_mean_eq_integral hN _ g zero_lt_one]
    change (∫ x in (0 : ℝ)..1, (F.val (g • (widthDilation hN • horocyclePoint x 1 zero_lt_one)) +
      G.val (g • (widthDilation hN • horocyclePoint x 1 zero_lt_one)))) = _
    apply intervalIntegral.integral_add
    · exact (modularCusp_row_continuous hN F g zero_lt_one).intervalIntegrable 0 1
    · exact (modularCusp_row_continuous hN G g zero_lt_one).intervalIntegrable 0 1
  map_smul' c F := by
    simp only [cuspMeanCoefficient, modularCusp_mean_eq_integral hN _ g zero_lt_one]
    change (∫ x in (0 : ℝ)..1,
      c * F.val (g • (widthDilation hN • horocyclePoint x 1 zero_lt_one))) = _
    exact intervalIntegral.integral_const_mul c _

def smoothCuspCoefficients {N : ℕ} (hN : 0 < N) :
    smoothL2Domain N →ₗ[ℂ] (CongruenceCoset N → ℂ) :=
  LinearMap.pi (fun q => cuspMeanLinear hN (cuspChartRepresentative q))

lemma cuspMeanCoefficient_eq_finite {N : ℕ} (hN : 0 < N) (F : smoothL2Domain N)
    (g : SL(2, ℤ)) :
    cuspMeanCoefficient hN F g =
      smoothCuspCoefficients hN F (congruenceClass (N := N) (effectiveProjection g)) := by
  change heightFourierCoefficient (modularCuspChart hN F g) 0 1 = _
  rw [cuspChart_eq_representative hN F g]
  rfl

theorem allCuspidal_iff_finiteCuspCoefficients_zero {N : ℕ} (hN : 0 < N)
    (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    IsAllCuspidal hN F ↔ smoothCuspCoefficients hN F = 0 := by
  rw [allCuspidal_iff_cuspMeanCoefficient_zero hN F hr hF]
  refine ⟨fun hc => funext (fun q => hc (cuspChartRepresentative q)), fun hc g => ?_⟩
  rw [cuspMeanCoefficient_eq_finite hN F g, hc]
  rfl

def eigenCuspCoefficients {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    originalEigenSpace hN (lam : ℂ) →ₗ[ℂ] (CongruenceCoset N → ℂ) :=
  (smoothCuspCoefficients hN).comp (eigenSmooth hN lam h0 hle)

def residualCuspCoefficients {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam)
    (hle : lam ≤ 1 / 4) :
    residualEigenSpace hN (lam : ℂ) →ₗ[ℂ] (CongruenceCoset N → ℂ) :=
  (eigenCuspCoefficients hN lam h0 hle).comp
    (Submodule.inclusion (show residualEigenSpace hN (lam : ℂ) ≤ originalEigenSpace hN (lam : ℂ)
      from inf_le_left))

theorem residualCuspCoefficients_injective {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) :
    Function.Injective (residualCuspCoefficients hN lam h0 hlt.le) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro u hu
  apply Subtype.ext
  have hcoef : smoothCuspCoefficients hN
      (eigenSmooth hN lam h0 hlt.le ⟨u.val, u.property.1⟩) = 0 := hu
  have hclass : IsAllCuspidal hN (eigenSmooth hN lam h0 hlt.le ⟨u.val, u.property.1⟩) := by
    apply (allCuspidal_iff_finiteCuspCoefficients_zero hN _
      (r := TauCetiPort.Smooth.complementaryOrder lam)
      (Real.sqrt_pos.mpr (sub_pos.mpr hlt)) _).mpr hcoef
    intro z
    rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
    exact eigenSmooth_laplacian hN lam h0 hlt.le _ z
  have hc : u.val ∈ allCuspSurfaceSpace hN := by
    have hh := smooth_mem_allCuspSurfaceSpace hN _ hclass
    rwa [eigenSmooth_embedding] at hh
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal hc u.property.2)

theorem finiteDimensional_residualEigenSpace {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) :
    FiniteDimensional ℂ (residualEigenSpace hN (lam : ℂ)) := by
  letI : NeZero N := ⟨hN.ne'⟩
  letI := Fintype.ofFinite (CongruenceCoset N)
  exact FiniteDimensional.of_injective (residualCuspCoefficients hN lam h0 hlt.le)
    (residualCuspCoefficients_injective hN lam h0 hlt)
end

end Erdos287.SpectralGap.Residual
end

-- Adapted from Erdos287/SpectralGap/Residual/HeckeAction.lean, modified.
section
namespace Erdos287.SpectralGap.Residual

open MeasureTheory Set MaassPoincare Hecke
open scoped MatrixGroups

noncomputable section


theorem prime_upper_scale_cases {p : ℕ} (hp : p.Prime) (U : TauCetiPort.Hecke.UpperIntegral p) :
    U.affineScale = (p : ℚ) ∨ U.affineScale = (p : ℚ)⁻¹ := by
  have hdvd : U.a ∣ p := ⟨U.d, U.det.symm⟩
  rcases hp.eq_one_or_self_of_dvd U.a hdvd with h | h
  · right
    have hd : U.d = p := by simpa only [h, one_mul] using U.det
    simp [TauCetiPort.Hecke.UpperIntegral.affineScale, h, hd]
  · left
    have hd : U.d = 1 := by
      have he := U.det
      rw [h] at he
      exact (Nat.mul_left_cancel hp.pos (he.trans (Nat.mul_one p).symm))
    simp [TauCetiPort.Hecke.UpperIntegral.affineScale, h, hd]

lemma hecke_mem_originalEigenSpace {N p : ℕ} (hN : 0 < N) (hp : 0 < p)
    (lam : ℂ) (u : originalEigenSpace hN lam) :
    heckeCorrespondence hN hp u.val ∈ originalEigenSpace hN lam := by
  have hd := heckeCorrespondence_mem_surfaceLaplacian_domain hN hp (eigenDomain hN lam u)
  apply (LinearPMap.image_iff hd).mp
  have he := heckeCorrespondence_surfaceLaplacian hN hp (eigenDomain hN lam u)
  rw [eigenDomain_eigen, map_smul] at he
  exact he.symm

def originalEigenHecke {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (lam : ℂ) :
    originalEigenSpace hN lam →L[ℂ] originalEigenSpace hN lam :=
  ((heckeCorrespondence hN hp).domRestrict _).codRestrict _
    (hecke_mem_originalEigenSpace hN hp lam)

theorem hecke_mem_residualEigenSpace {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (u : residualEigenSpace hN (lam : ℂ)) :
    heckeCorrespondence hN hp.pos u.val ∈ residualEigenSpace hN (lam : ℂ) := by
  have hg := hecke_mem_originalEigenSpace hN hp.pos (lam : ℂ) ⟨u.val, u.property.1⟩
  refine ⟨hg, (Submodule.mem_orthogonal _ _).mpr ?_⟩
  intro v hv
  let P := surfaceSpectralProjection hN {lam} (measurableSet_singleton lam)
  have hTu : P (heckeCorrespondence hN hp.pos u.val) = heckeCorrespondence hN hp.pos u.val := by
    simpa only [mem_singleton_iff, ite_true, LinearMap.id_apply] using
      FullBand.projection_eigengraph hN h0 (heckeCorrespondence hN hp.pos u.val) hg
        {lam} (measurableSet_singleton lam)
  have hvP : P v ∈ allCuspLaplacianEigenSpace hN (lam : ℂ) :=
    ⟨surfaceSpectralProjection_mem_allCuspSurfaceSpace hN _ _ v hv,
      surfaceSpectralProjection_singleton_graph hN lam v⟩
  have hTv : heckeCorrespondence hN hp.pos (P v) ∈ allCuspSurfaceSpace hN :=
    (heckeCorrespondence_mem_allCuspLaplacianEigenSpace hN hp hpN lam h0 hle ⟨P v, hvP⟩).1
  calc
    inner ℂ v (heckeCorrespondence hN hp.pos u.val) =
        inner ℂ v (P (heckeCorrespondence hN hp.pos u.val)) := congrArg (inner ℂ v) hTu.symm
    _ = inner ℂ (P v) (heckeCorrespondence hN hp.pos u.val) :=
      ((surfaceSpectralProjection_isStarProjection hN _ _).isSelfAdjoint.isSymmetric _ _).symm
    _ = inner ℂ (heckeCorrespondence hN hp.pos (P v)) u.val :=
      (heckeCorrespondence_isSelfAdjoint hN hp.pos hpN).isSymmetric _ _ |>.symm
    _ = 0 := Submodule.inner_right_of_mem_orthogonal hTv u.property.2

def residualEigenHecke {N : ℕ} (hN : 0 < N) (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4)
    (p : GoodPrime N) : residualEigenSpace hN (lam : ℂ) →L[ℂ] residualEigenSpace hN (lam : ℂ) :=
  ((heckeCorrespondence hN p.property.1.pos).domRestrict _).codRestrict _
    (hecke_mem_residualEigenSpace hN p.property.1 p.property.2 lam h0 hle)

lemma residualEigenHecke_isSymmetric {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (p : GoodPrime N) :
    (residualEigenHecke hN lam h0 hle p).toLinearMap.IsSymmetric := by
  intro u v
  exact (heckeCorrespondence_isSelfAdjoint hN p.property.1.pos p.property.2).isSymmetric u.val v.val

lemma residualEigenHecke_pairwise_commute {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) :
    Pairwise (fun p q : GoodPrime N => Commute (residualEigenHecke hN lam h0 hle p).toLinearMap
      (residualEigenHecke hN lam h0 hle q).toLinearMap) := by
  intro p q hpq
  have hn : p.val ≠ q.val := fun h => hpq (Subtype.ext h)
  have hc := heckeCorrespondence_commute hN p.property.1 q.property.1 p.property.2 q.property.2
    ((Nat.coprime_primes p.property.1 q.property.1).mpr hn)
  apply LinearMap.ext
  intro u
  apply Subtype.ext
  exact congrArg (fun T : Lp ℂ 2 (quotientArea N) →L[ℂ] _ => T u.val) hc.eq

def finiteCuspHecke {N p : ℕ} (hN : 0 < N) (hp : 0 < p) (r : ℝ) :
    (CongruenceCoset N → ℂ) →ₗ[ℂ] (CongruenceCoset N → ℂ) where
  toFun c q := (Real.sqrt (p : ℝ) : ℂ)⁻¹ * ∑ i : Option (Fin p),
    c (congruenceClass (N := N) (effectiveProjection
      (primeCuspTarget hp (cuspChartRepresentative q) i))) *
      ZeroMode.power (1 / 2 - r) ((primeCuspUpper hp (cuspChartRepresentative q) i).affineScale : ℝ)
  map_add' c d := by
    funext q
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a c := by
    funext q
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
    ring

theorem smoothCuspCoefficients_hecke {N p : ℕ} (hN : 0 < N) (hp : p.Prime)
    (hpN : p.Coprime N) (F : smoothL2Domain N) {r : ℝ} (hr : 0 < r)
    (hF : ∀ z, hyperbolicLaplacian F.val z =
      ((1 / 4 - r ^ 2 : ℝ) : ℂ) * F.val z) :
    smoothCuspCoefficients hN (smoothHeckeCorrespondence hN hp.pos F) =
      finiteCuspHecke hN hp.pos r (smoothCuspCoefficients hN F) := by
  funext q
  change cuspMeanCoefficient hN (smoothHeckeCorrespondence hN hp.pos F) (cuspChartRepresentative q) = _
  rw [smoothHecke_cuspMeanCoefficient hN hp hpN F hr hF]
  simp only [cuspMeanCoefficient_eq_finite hN F]
  rfl

lemma eigenSmooth_hecke {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hle : lam ≤ 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) :
    eigenSmooth hN lam h0 hle (originalEigenHecke hN hp.pos (lam : ℂ) u) =
      smoothHeckeCorrespondence hN hp.pos (eigenSmooth hN lam h0 hle u) := by
  apply smoothL2Embedding_injective N
  rw [eigenSmooth_embedding, smoothHeckeCorrespondence_embedding, eigenSmooth_embedding]
  rfl

theorem eigenCuspCoefficients_hecke {N p : ℕ} (hN : 0 < N) (hp : p.Prime) (hpN : p.Coprime N)
    (lam : ℝ) (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) (u : originalEigenSpace hN (lam : ℂ)) :
    eigenCuspCoefficients hN lam h0 hlt.le (originalEigenHecke hN hp.pos (lam : ℂ) u) =
      finiteCuspHecke hN hp.pos (TauCetiPort.Smooth.complementaryOrder lam)
        (eigenCuspCoefficients hN lam h0 hlt.le u) := by
  change smoothCuspCoefficients hN (eigenSmooth hN lam h0 hlt.le _) = _
  rw [eigenSmooth_hecke hN hp hpN]
  apply smoothCuspCoefficients_hecke hN hp hpN _
    (r := TauCetiPort.Smooth.complementaryOrder lam) (Real.sqrt_pos.mpr (sub_pos.mpr hlt))
  intro z
  rw [TauCetiPort.Smooth.complementaryOrder_eigenvalue hlt.le]
  exact eigenSmooth_laplacian hN lam h0 hlt.le u z

theorem exists_residual_jointEigenvector {N : ℕ} (hN : 0 < N) (lam : ℝ)
    (h0 : 0 ≤ lam) (hlt : lam < 1 / 4) (hne : residualEigenSpace hN (lam : ℂ) ≠ ⊥) :
    ∃ (χ : GoodPrime N → ℂ) (u : residualEigenSpace hN (lam : ℂ)),
      u.val ≠ 0 ∧ residualCuspCoefficients hN lam h0 hlt.le u ≠ 0 ∧
        ∀ p, heckeCorrespondence hN p.property.1.pos u.val = χ p • u.val := by
  letI := finiteDimensional_residualEigenSpace hN lam h0 hlt
  letI : Nontrivial (residualEigenSpace hN (lam : ℂ)) := Submodule.nontrivial_iff_ne_bot.mpr hne
  obtain ⟨χ, u, hu, he⟩ := OldNew.exists_complex_joint_eigenvector
    (fun p => (residualEigenHecke hN lam h0 hlt.le p).toLinearMap)
    (residualEigenHecke_pairwise_commute hN lam h0 hlt.le)
  refine ⟨χ, u, fun h => hu (Subtype.ext h), ?_, fun p => congrArg Subtype.val (he p)⟩
  intro hz
  apply hu
  apply residualCuspCoefficients_injective hN lam h0 hlt
  simpa only [map_zero] using hz
end

end Erdos287.SpectralGap.Residual
end
