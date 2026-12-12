import SexticDirectDetector
import GbSexticActualBootstrap

namespace GoldbachSexticDirectDetector

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve hiding O
open OAI.CanonicalRowCompletion
open OAI.ConcretePrimeRowBridge (rowNormDisk)
open OAI.SecondPassArithmetic (rowMajorant radialFromLog)
open UniqueFactorizationMonoid (normalizedFactors squarefree_iff_nodup_normalizedFactors)
open GoldbachSexticActualBootstrap
open GoldbachSexticCumulativeBootstrap (nextExponent)
open GoldbachSexticFreeBootstrap (UniformTransposedCapacity forwardEnvelope)
open GoldbachSexticDivisorAssembly (disk coeffMass)
open scoped BigOperators Classical ContDiff SchwartzMap

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

/-- Both orientations apply on the same actual lattice and squarefree columns. -/
theorem sharpened_detector_of_uniform (hU : UniformTransposedCapacity (7 / 6))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ HasDetectorLatticeBound (directDetectorEnvelope ε) C := by
  obtain ⟨C₁, hC₁, hOne⟩ := detectorLatticeBound_of_uniform hU ε hε
  obtain ⟨C₂, hC₂, hForward⟩ := improved_lattice_row_bound (α := 7 / 6) le_rfl hU ε hε
  have hTwo : HasDetectorLatticeBound (forwardEnvelope (7 / 6) ε) C₂ := by
    intro K L hK hL cols hcols hNorm a
    have hfree (J : Id) (hJ : J ∈ cols) (P : Id) : (normalizedFactors J).count P < 6 :=
      ((Multiset.nodup_iff_count_le_one.mp
        ((squarefree_iff_nodup_normalizedFactors (hcols J hJ).1.1).mp (hcols J hJ).2)) P).trans_lt
        (by decide)
    have h := hForward K L hK hL (rowNormDisk ⌊K⌋₊) cols a
      (show rowNormDisk ⌊K⌋₊ ⊆ disk K from fun _ hz => hz)
      (fun J hJ => (hcols J hJ).1) hfree hNorm
    have hexp : nextExponent (7 / 6) = 7 / 6 := by norm_num [nextExponent]
    simpa only [mul_comm, hexp, coeffMass] using h
  exact detectorLatticeBound_of_two hC₁ hC₂ hOne hTwo

/-- The original logarithmic detector energy with the sharpened direct envelope. -/
theorem outsideLogEnergy_le_actual (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m : O)
      (labels : Finset Id) (V : ℝ → ℂ) (hVs : ContDiff ℝ ∞ V) (A : ℝ)
      (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (X F K M : ℝ),
      0 < X → 1 ≤ F → 1 ≤ 2 * K → 0 ≤ M →
      Real.exp A * X ≤ D → (∀ I ∈ labels, I ≠ 0) → (∀ I ∈ labels, N[I] ≤ F) →
      (∀ t, ‖radialFromLog V hVs A hV t‖ ≤ M) →
      outsideLogEnergy S D hbad Ψ m labels V X K ≤
        C * SchwartzMap.seminorm ℝ 0 0 rowMajorant *
          F * directDetectorEnvelope ε (2 * K) (outsideColumnCap (Real.exp A) X) *
          (outsideColumnCap (Real.exp A) X * M ^ 2) := by
  obtain ⟨C, hC, hOp⟩ := sharpened_detector_of_uniform actual_uniform_transposed_endpoint ε hε
  exact ⟨128 * (128 * C), by positivity, outsideLogEnergy_le_of_operator hC.le
    (fun _ _ hK hL => directDetectorEnvelope_nonneg (zero_le_one.trans hK) (zero_le_one.trans hL)) hOp⟩

theorem outsideLogEnergy_eq_zero_of_subunit
    (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (Ψ : O →* ℂ) (m : O) (labels : Finset Id) (V : ℝ → ℂ)
    (hVs : ContDiff ℝ ∞ V) (A : ℝ) (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (X K : ℝ)
    (hX : 0 < X) (hK : 0 < K) (hsmall : Real.exp A * X < 1) :
    outsideLogEnergy S D hbad Ψ m labels V X K = 0 := by
  have hz (f z : O) :
      outsideCanonicalRow S D hbad Ψ m f z (radialFromLog V hVs A hV) X = 0 :=
    outsideCanonicalRow_zero_of_subunit S D hbad Ψ m f z (radialFromLog V hVs A hV)
      (Real.exp A) X hX (fun t ht => (OAI.SecondPassArithmetic.radialFromLog_support V hVs A hV t ht).2) hsmall
  rw [outsideLogEnergy_eq_completed S D hbad Ψ m labels V hVs A hV X K hX,
    rowFamilyEnergy_eq_sum labels _ K hK]
  simp only [hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, Finset.sum_const_zero]

/-- The nonzero column scale may be used directly, including subunit windows. -/
theorem outsideLogEnergy_le_actual_raw_cap (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Id) (D : ℕ) (hbad : fixedBadPrimes ⊆ S),
      (∀ P ∈ S, Prime P) → ∀ (Ψ : O →* ℂ), (∀ z, ‖Ψ z‖ ≤ 1) → ∀ (m : O)
      (labels : Finset Id) (V : ℝ → ℂ) (hVs : ContDiff ℝ ∞ V) (A : ℝ)
      (hV : ∀ t, V t ≠ 0 → |t| ≤ A) (X F K M : ℝ),
      0 < X → 1 ≤ F → 1 ≤ 2 * K → 0 ≤ M →
      Real.exp A * X ≤ D → (∀ I ∈ labels, I ≠ 0) → (∀ I ∈ labels, N[I] ≤ F) →
      (∀ t, ‖radialFromLog V hVs A hV t‖ ≤ M) →
      outsideLogEnergy S D hbad Ψ m labels V X K ≤
        C * SchwartzMap.seminorm ℝ 0 0 rowMajorant *
          F * directDetectorEnvelope ε (2 * K) (Real.exp A * X) *
          (Real.exp A * X * M ^ 2) := by
  obtain ⟨C, hC, hEst⟩ := outsideLogEnergy_le_actual ε hε
  refine ⟨C, hC, ?_⟩
  intro S D hbad hSp Ψ hΨ m labels V hVs A hV X F K M hX hF hK hM hD hNZ hNorm hWM
  by_cases hL : 1 ≤ Real.exp A * X
  · simpa only [outsideColumnCap, max_eq_right hL] using
      hEst S D hbad hSp Ψ hΨ m labels V hVs A hV X F K M hX hF hK hM hD hNZ hNorm hWM
  · rw [outsideLogEnergy_eq_zero_of_subunit S D hbad Ψ m labels V hVs A hV X K hX
      (by linarith) (lt_of_not_ge hL)]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hC.le (apply_nonneg _ _)) (zero_le_one.trans hF))
        (directDetectorEnvelope_nonneg (zero_le_one.trans hK) (by positivity)))
      (mul_nonneg (by positivity) (sq_nonneg _))

end GoldbachSexticDirectDetector

#print axioms GoldbachSexticDirectDetector.sharpened_detector_of_uniform
#print axioms GoldbachSexticDirectDetector.outsideLogEnergy_le_actual
#print axioms GoldbachSexticDirectDetector.outsideLogEnergy_le_actual_raw_cap
