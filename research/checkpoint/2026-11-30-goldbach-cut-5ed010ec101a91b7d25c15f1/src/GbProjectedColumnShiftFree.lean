import GbProjectedLargeDualBand
import GbSecondaryDivisorDirectRows
import GbProjectedBroadDualBound

namespace GoldbachProjectedLargeDualBand

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CompletedHeight
open OAI.EisensteinEPrimaryPhase (Coord odd)
open OAI.ActualEisensteinCoordinates (residue)
open OAI.CompletedGauss (primaryGenerator)
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes supported_primaryGenerator_ne_zero)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open OAI.FourierBridge (logPhase_norm)
open GoldbachActualDualGaussRaySaving GoldbachSexticDirectDetector GoldbachFarPoissonScale
open GoldbachActualLargeGramDetector GoldbachDualResidualBandTransfer
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

noncomputable section

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)
local notation "J[" z "]" => (Ideal.span ({z} : Set O))

/-- The original projected column is estimated by the arbitrary-coefficient
direct detector, with no norm cost for the mask. -/
theorem projected_column_direct_bound_shift_free {q : ℕ} (χ : DirichletCharacter ℂ q)
    {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hOp : HasDetectorLatticeBound (directDetectorEnvelope ε) C)
    (W : ℝ → ℂ) (θ b Y L R B M : ℝ) (hY : 0 < Y)
    (hR : 1 ≤ R) (hL : 1 ≤ L) (hBY : b * Y ≤ L)
    (hB : 0 ≤ B) (hM : 0 ≤ M) (hW : Function.support W ⊆ Set.Iic b)
    (hMW : ∀ s, ‖W s‖ ≤ M) (D : ℕ) (P : ProjectedProfile)
    (hPhase : ∀ v, odd v → ‖P.phase v‖ ≤ B)
    (rows : Finset O) (hr : ∀ z ∈ rows, z ≠ 0 ∧ N[J[z]] ≤ R) :
    (∑ z ∈ rows, ‖projectedColumn χ D W θ Y P z‖ ^ 2) ≤
      512 * C * B ^ 2 * M ^ 2 * directDetectorEnvelope ε R L * L := by
  let S := primeSupport P.mask ∪ reflectionExcludedPrimes q
  let cols := (outsideSquarefreeIdeals S D).filter (fun I => N[I] ≤ L)
  let a (I : Id) := (moebius I : ℂ) * star (χ I.absNorm) *
    sourceDualRayWeight P.right P.phase (residue (primaryGenerator I)) *
    normTwistedSource W θ (N[I] / Y) * star (idealRowHom P.shift I)
  have hbad : fixedBadPrimes ⊆ S :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hCols (I : Id) (hI : I ∈ cols) : Supported I ∧ Squarefree I :=
    let h := outsideSquarefree_admissible S D hbad I (Finset.mem_filter.mp hI).1
    ⟨⟨h.1,h.2.2⟩,h.2.1⟩
  have hCap (I : Id) (hI : I ∈ cols) : N[I] ≤ L := (Finset.mem_filter.mp hI).2
  have hEq (z : O) : projectedColumn χ D W θ Y P z =
      ∑ I ∈ cols, a I * star (idealRowHom (((1 : O) * z) * (1 : O) ^ 6) I) := by
    unfold projectedColumn
    trans ∑ I ∈ cols, (moebius I : ℂ) * star (χ I.absNorm) *
      star (idealRowHom (P.shift * z) I) * sourceDualRayWeight P.right P.phase
      (residue (primaryGenerator I)) * normTwistedSource W θ (N[I] / Y)
    · symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro I hI hnot
      have hN : L < N[I] := lt_of_not_ge (fun hr => hnot (Finset.mem_filter.mpr ⟨hI,hr⟩))
      have hZero : normTwistedSource W θ (N[I] / Y) = 0 := by
        by_contra hne
        have hs := ((normTwistedSource_support W θ).trans hW) hne
        exact (not_le_of_gt hN) (((div_le_iff₀ hY).mp hs).trans hBY)
      rw [hZero, mul_zero]
    · apply Finset.sum_congr rfl
      intro I _
      simp only [a, one_pow, one_mul, mul_one, idealRowHom_argument_mul P.shift z, star_mul]
      ring
  have hA (I : Id) (hI : I ∈ cols) : ‖a I‖ ≤ 2 * B * M := by
    have hs := (hCols I hI).1
    have hGen := (OAI.CompletedGauss.primaryGenerator_spec I (supported_primaryGenerator_ne_zero I hs)).1
    have hOdd := supported_residue_odd (primaryGenerator I) (hGen.symm ▸ hs)
    have hRay := norm_sourceDualRayWeight P.right P.phase B hPhase _ hOdd
    have hFirst : ‖(moebius I : ℂ) * star (χ I.absNorm)‖ ≤ 1 := by
      rw [norm_mul, norm_star]
      exact (mul_le_mul (OAI.QuadraticInitialBound.norm_ideal_moebius_le_one I)
        (χ.norm_le_one _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hTw : ‖normTwistedSource W θ (N[I] / Y)‖ ≤ M := by
      rw [normTwistedSource, norm_mul, logPhase_norm, one_mul]
      exact hMW _
    have hShift := idealRowHom_norm P.shift I
    dsimp only [a]
    rw [norm_mul, norm_mul, norm_mul, norm_star]
    apply (mul_le_of_le_one_right (by positivity) hShift).trans
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hFirst |>.trans hRay)
      hTw (norm_nonneg _) (by positivity)
  have hCount := OAI.DescentFiberCost.finite_ideal_count_real cols L hL
    (fun I hI => (hCols I hI).1.1) hCap
  have hMass : (∑ I ∈ cols, ‖a I‖ ^ 2) ≤ 128 * L * (2 * B * M) ^ 2 := by
    calc
      _ ≤ ∑ _I ∈ cols, (2 * B * M) ^ 2 :=
        Finset.sum_le_sum (fun I hI => pow_le_pow_left₀ (norm_nonneg _) (hA I hI) 2)
      _ = (cols.card : ℝ) * (2 * B * M) ^ 2 := by simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hCount (sq_nonneg _)
  have hK0 : 0 ≤ R := zero_le_one.trans hR
  have _ := hε
  have hE0 := directDetectorEnvelope_nonneg (ε := ε) hK0 (zero_le_one.trans hL)
  simp_rw [hEq]
  calc
    _ ≤ C * directDetectorEnvelope ε R L * ∑ I ∈ cols, ‖a I‖ ^ 2 :=
      by simpa only [Ideal.span_singleton_one, Ideal.absNorm_top, Nat.cast_one, one_mul] using
        (shifted_coprime_dual_rows_direct_of_detector hC hOp (1 : O) 1 one_ne_zero R L hR hL rows hr cols hCols hCap a)
    _ ≤ C * directDetectorEnvelope ε R L * (128 * L * (2 * B * M) ^ 2) :=
      mul_le_mul le_rfl hMass
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg hC hE0)
    _ = _ := by ring


#print axioms projected_column_direct_bound_shift_free
end
end GoldbachProjectedLargeDualBand



