import GbProjectedCommonDivisor
import GbActualFarGramMasks

namespace GoldbachProjectedDivisorColumns

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.CompletedHeight
open OAI.CompletedGauss (norm_at_least_one)
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes ideals_coprime_of_relprime)
open OAI.InitialMeanSquare (outsideSquarefreeIdeals outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachSexticGcdEnergy GoldbachSexticDirectDetector GoldbachActualFarGramShift
open GoldbachProjectedLargeDualBand GoldbachProjectedCommonDivisor
open UniqueFactorizationMonoid (moebius normalizedFactors_mul prime_of_normalized_factor)
open scoped Classical BigOperators ComplexConjugate

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

set_option maxHeartbeats 1400000 in
/-- The divisor restriction in a projected column shrinks its norm scale and
adds the common divisor to its mask. The extracted coefficient carries the
common divisor's original Möbius, norm-character and row phases. -/
theorem projected_restricted_column_eq {q : ℕ} (χ : DirichletCharacter ℂ q) (cap : ℕ)
    (W : ℝ → ℂ) (θ b Y : ℝ) (hY : 0 < Y) (hBY : 1 ≤ b * Y) (hcap : b * Y ≤ cap)
    (hW : Function.support W ⊆ Set.Iic b) (P : ProjectedProfile) (d : O)
    (Q : Id) (hQ : Q ∈ outsideSquarefreeIdeals (primeSupport P.mask ∪ reflectionExcludedPrimes q) cap) :
    let S := primeSupport P.mask ∪ reflectionExcludedPrimes q
    let hQ₀ : Q ≠ 0 := (Finset.mem_filter.mp hQ).2.ne_zero
    (∑ A ∈ (outsideColumns S cap b Y).filter (fun A => Q ∣ A), projectTerm χ W θ Y P d A) =
      ((moebius Q : ℂ) * star (χ Q.absNorm) * star (idealRowHom (P.shift * d) Q)) *
        projectedColumn χ cap W θ (Y / N[Q]) (removeCommon hQ₀ P) d := by
  let S := primeSupport P.mask ∪ reflectionExcludedPrimes q
  let hQ₀ : Q ≠ 0 := (Finset.mem_filter.mp hQ).2.ne_zero
  let P' := removeCommon hQ₀ P
  let Y' := Y / N[Q]
  let cols := outsideColumns S cap b Y
  let R := residualCols cols Q
  let T := outsideSquarefreeIdeals (primeSupport P'.mask ∪ reflectionExcludedPrimes q) cap
  let a := (moebius Q : ℂ) * star (χ Q.absNorm) * star (idealRowHom (P.shift * d) Q)
  have hY' : 0 < Y' := div_pos hY (zero_lt_one.trans_le (norm_at_least_one _ hQ₀))
  have hSp (I : Id) (hI : I ∈ S) : Prime I := (Finset.mem_union.mp hI).elim
    (fun h => prime_of_normalized_factor I (Multiset.mem_toFinset.mp h)) (reflectionExcludedPrimes_prime q I)
  have hmask : primeSupport P'.mask ∪ reflectionExcludedPrimes q = S ∪ primeSupport Q := by
    change primeSupport (Q * P.mask) ∪ reflectionExcludedPrimes q = _
    simp only [S, primeSupport, normalizedFactors_mul hQ₀ P.mask_ne_zero, Multiset.toFinset_add,
      Finset.union_assoc, Finset.union_comm]
  have hR (I : Id) : I ∈ R ↔ I ∈ T ∧ N[I] ≤ b * Y' := by
    change I ∈ residualCols (outsideColumns S cap b Y) Q ↔
      I ∈ outsideSquarefreeIdeals (primeSupport P'.mask ∪ reflectionExcludedPrimes q) cap ∧ N[I] ≤ b * Y'
    rw [hmask]
    exact mem_residual_outside_columns_iff S cap hSp b Y hBY hcap Q hQ I
  have hBad : fixedBadPrimes ⊆ primeSupport P'.mask ∪ reflectionExcludedPrimes q :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hSub : R ⊆ T := fun I hI => ((hR I).mp hI).1
  change (∑ A ∈ cols.filter (fun A => Q ∣ A), projectTerm χ W θ Y P d A) =
    a * ∑ I ∈ T, projectTerm χ W θ Y' P' d I
  rw [Finset.mul_sum]
  calc
    _ = ∑ I ∈ R, projectTerm χ W θ Y P d (Q * I) := by
      symm
      apply Finset.sum_bij (fun I _ => Q * I)
      · intro I hI
        exact Finset.mem_filter.mpr ⟨(mem_residualCols _ _ _ hQ₀).mp hI, dvd_mul_right _ _⟩
      · intro I _ J _ h
        exact mul_left_cancel₀ hQ₀ h
      · intro A hA
        obtain ⟨hA', ⟨I, hI⟩⟩ := Finset.mem_filter.mp hA
        exact ⟨I, (mem_residualCols _ _ _ hQ₀).mpr (hI ▸ hA'), hI.symm⟩
      · intro I _
        rfl
    _ = ∑ I ∈ R, a * projectTerm χ W θ Y' P' d I := by
      apply Finset.sum_congr rfl
      intro I hI
      have hdata := outsideSquarefree_admissible (primeSupport P'.mask ∪ reflectionExcludedPrimes q) cap hBad I (hSub hI)
      have hSup : Supported I := ⟨hdata.1, hdata.2.2⟩
      have hMul := (mem_residualCols _ _ _ hQ₀).mp hI
      have hSq : Squarefree (Q * I) := (Finset.mem_filter.mp (Finset.mem_filter.mp hMul).1).2
      exact projected_term_factor_common χ W θ Y P d Q I hQ₀ hSup
        (ideals_coprime_of_relprime Q I (squarefree_mul_iff.mp hSq).1)
    _ = _ := by
      apply Finset.sum_subset hSub
      intro I hI hNot
      have hN : ¬ N[I] ≤ b * Y' := fun h => hNot ((hR I).mpr ⟨hI, h⟩)
      have hW' := (normTwistedSource_support W θ).trans hW
      have hz : normTwistedSource W θ (N[I] / Y') = 0 := by
        by_contra hh
        exact hN ((div_le_iff₀ hY').mp (hW' hh))
      rw [projectTerm, hz, mul_zero, mul_zero]

#print axioms projected_restricted_column_eq

end GoldbachProjectedDivisorColumns
