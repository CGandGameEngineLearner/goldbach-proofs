import GbActualSmallCommonFrequencyTail
import GbActualFarGramMasks
import GbActualMaskedPairKernel

namespace GoldbachRawFinitePrefixPair

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CanonicalQuadraticSieve (Supported)
open OAI.CompletedGauss (primaryGenerator)
open OAI.DisjointSexticGauss
open OAI.EisensteinSchwartzPoisson (paperRadialFourier)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals)
open GoldbachActualFarGramShift GoldbachActualMaskedPairKernel
open GoldbachActualSmallCommonFrequencyTail GoldbachSexticDirectDetector GoldbachSexticGcdEnergy
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))

theorem residual_pairs_eq (S : Finset Id) (D : ℕ)
    (hSp : ∀ P ∈ S, Prime P) (b X : ℝ) (hBX : 1 ≤ b * X) (hD : b * X ≤ D)
    (G : Id) (hG : G ∈ outsideSquarefreeIdeals S D) (hBY : 1 ≤ b * (X / N[G])) :
    residualPairs (outsideColumns S D b X) G =
      coprimePairs (outsideColumns (primeSupport G ∪ S) D b (X / N[G])) := by
  have hCols : residualCols (outsideColumns S D b X) G =
      outsideColumns (primeSupport G ∪ S) D b (X / N[G]) := by
    ext A
    rw [mem_residual_outside_columns_iff S D hSp b X hBX hD G hG,
      outsideColumns, Finset.mem_filter, outsideColumnCap, max_eq_right hBY, Finset.union_comm]
  ext p
  simp only [residualPairs, coprimePairs, Finset.mem_filter, Finset.mem_offDiag,
    Finset.mem_product, hCols]
  tauto

set_option maxHeartbeats 1200000 in
theorem cut_pair_term_eq_reduced (S : Finset Id) (Ψ : O →* ℂ) (m f : O)
    (W : ℝ → ℂ) (Φ : 𝓢(ℝ, ℂ)) (X K : ℝ) (G E A B : Id)
    (hG : Supported G) (hA : Supported A) (hB : Supported B)
    (hGsq : Squarefree G) (hAsq : Squarefree A) (hBsq : Squarefree B)
    (hGA : Squarefree (G * A)) (hGB : Squarefree (G * B))
    (hGcA : IsCoprime G A) (hGcB : IsCoprime G B)
    (hY : X / N[G] ≠ 0) (j h : O)
    (hsplit : primaryGenerator G = ConcretePrimeRowBridge.idealGenerator E * j) :
    let c := outsideCoefficient S Ψ m f W X
    let cf := commonSourceFactor S Ψ m f G
    let e := ConcretePrimeRowBridge.idealGenerator E
    let shift := f ^ 2 * e * j ^ 2
    let Y := X / N[G]
    let R := K / N[E]
    (c (G * A) * star (c (G * B))) * (cutPairWeight K E A B * actualDualTerm Φ R A B h) =
      ((moebius E : ℂ) * (R : ℂ) * (cf * star cf)) *
        (MixedCrossSeparation.quadraticRayPair (residue (primaryGenerator A)) (residue (primaryGenerator B)) *
          ((reducedDualCoefficient S Ψ m shift h W Y false A / (Real.sqrt N[A] : ℂ)) *
            star (reducedDualCoefficient S Ψ m shift h W Y true B / (Real.sqrt N[B] : ℂ))) *
          paperRadialFourier Φ ((R * N[J[h]] / Y ^ 2) / ((N[A] / Y) * (N[B] / Y)))) := by
  let Y := X / N[G]
  let R := K / N[E]
  let e := ConcretePrimeRowBridge.idealGenerator E
  let c := outsideCoefficient S Ψ m f W X
  let cf := commonSourceFactor S Ψ m f G
  let ray := MixedCrossSeparation.quadraticRayPair
    (residue (primaryGenerator A)) (residue (primaryGenerator B))
  let cl := reducedDualCoefficient S Ψ m (f ^ 2 * e * j ^ 2) h W Y false A
  let cr := reducedDualCoefficient S Ψ m (f ^ 2 * e * j ^ 2) h W Y true B
  have hgeo := squarefree_dual_geometry A B hA hB hAsq hBsq R h
  have hterm := squarefree_dual_pair_factor S Ψ m f W X G A B hG hA hB hGsq hAsq hBsq
    hGA hGB hGcA hGcB e j h hsplit
  change (c (G * A) * star (c (G * B))) * (idealRowHom e A * star (idealRowHom e B)) *
    (fixedPairRoot A B * oppositeExcessPhase A B) *
    (star (idealRowHom h A) * idealRowHom h B) = (cf * star cf) * ray * (cl * star cr) at hterm
  have hrad : dualRadialArgument R A B h =
      (R * N[J[h]] / Y ^ 2) / ((N[A] / Y) * (N[B] / Y)) := by
    rw [hgeo.2.2.1]
    rw [div_mul_div_comm, ← pow_two, div_div_div_cancel_right₀ (pow_ne_zero 2 hY)]
  let F := paperRadialFourier Φ (dualRadialArgument R A B h)
  change (c (G * A) * star (c (G * B))) * (cutPairWeight K E A B * actualDualTerm Φ R A B h) =
    ((moebius E : ℂ) * (R : ℂ) * (cf * star cf)) *
      (ray * ((cl / (Real.sqrt N[A] : ℂ)) * star (cr / (Real.sqrt N[B] : ℂ))) *
        paperRadialFourier Φ ((R * N[J[h]] / Y ^ 2) / ((N[A] / Y) * (N[B] / Y))))
  rw [← hrad]
  calc
    _ = ((moebius E : ℂ) * (R : ℂ) * F /
        ((Real.sqrt N[A] : ℂ) * (Real.sqrt N[B] : ℂ))) *
        ((c (G * A) * star (c (G * B))) * (idealRowHom e A * star (idealRowHom e B)) *
          (fixedPairRoot A B * oppositeExcessPhase A B) * (star (idealRowHom h A) * idealRowHom h B)) := by
      unfold cutPairWeight actualDualTerm
      dsimp only
      rw [hgeo.1, hgeo.2.1, Complex.ofReal_mul]
      change (c (G * A) * star (c (G * B))) *
        (((moebius E : ℂ) * (idealRowHom e A * star (idealRowHom e B)) *
          ((R : ℂ) * fixedPairRoot A B * oppositeExcessPhase A B /
            ((Real.sqrt N[A] : ℂ) * (Real.sqrt N[B] : ℂ)))) *
          (star (idealRowHom h A) * idealRowHom h B * F)) = _
      simp only [div_eq_mul_inv, mul_inv]
      ring
    _ = _ := by
      rw [hterm, star_div₀]
      change _ = ((moebius E : ℂ) * (R : ℂ) * (cf * star cf)) *
        (ray * (cl / (Real.sqrt N[A] : ℂ) * (star cr / conj (Real.sqrt N[B] : ℂ))) * F)
      simp only [Complex.conj_ofReal, div_eq_mul_inv, mul_inv]
      ring

end GoldbachRawFinitePrefixPair

#print axioms GoldbachRawFinitePrefixPair.residual_pairs_eq
#print axioms GoldbachRawFinitePrefixPair.cut_pair_term_eq_reduced
