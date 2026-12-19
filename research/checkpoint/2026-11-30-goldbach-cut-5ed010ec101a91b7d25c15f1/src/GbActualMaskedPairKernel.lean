import GbActualMovingDivisorPool

namespace GoldbachActualMaskedPairKernel

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion OAI.EisensteinEPrimaryPhase
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open OAI.InitialMeanSquare (outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport)
open GoldbachActualSixthProjectionMask GoldbachActualFarGramShift GoldbachSexticDirectDetector
open GoldbachProjectedCommonDivisor GoldbachProjectedLargeDualBand
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "J[" a "]" => Ideal.span ({a} : Set O)

noncomputable def coprimePairs (T : Finset Id) : Finset (Id × Id) :=
  (T ×ˢ T).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2)

theorem coprime_pairs_mono {T U : Finset Id} (hT : T ⊆ U) : coprimePairs T ⊆ coprimePairs U := by
  intro p hp
  obtain ⟨hin, hcop⟩ := Finset.mem_filter.mp hp
  obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hin
  exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hT h₁, hT h₂⟩, hcop⟩

set_option maxHeartbeats 1000000 in
/-- The source and sixth-root masks restrict the original pair sum to the
exact common projected domain, while an arbitrary original kernel stays fixed. -/
theorem reduced_dual_pair_sum_eq_project_term {q : ℕ} (χ : DirichletCharacter ℂ q) (Ψ : O →* ℂ)
    (m t d u : O) (hu : u ≠ 0) (cap : ℕ) (b Y : ℝ) (W₁ W₂ : ℝ → ℂ)
    (G : Id) (hG : G ≠ 0) (hs : m * excludedGenerator (reflectionExcludedPrimes q) ≠ 0)
    (P₁ P₂ : ProjectedProfile) (h₁ : P₁.shift = t) (h₂ : P₂.shift = t)
    (hP : ∀ z : O, Ψ z = star (χ (Ideal.absNorm J[z])) * P₁.phase (OAI.ActualEisensteinCoordinates.residue z))
    (hP' : ∀ z : O, Ψ z = star (χ (Ideal.absNorm J[z])) * P₂.phase (OAI.ActualEisensteinCoordinates.residue z))
    (hMask : P₁.mask = actualProjectionMask G (m * excludedGenerator (reflectionExcludedPrimes q)) u)
    (K : Id → Id → ℂ) :
    let S := reflectionExcludedPrimes q
    let T₀ := outsideColumns (primeSupport G ∪ S) cap b Y
    let T := outsideColumns (primeSupport P₁.mask ∪ S) cap b Y
    (∑ p ∈ coprimePairs T₀,
      K p.1 p.2 *
        (reducedDualCoefficient S Ψ m t (d * u ^ 6) W₁ Y P₁.right p.1 *
          star (reducedDualCoefficient S Ψ m t (d * u ^ 6) W₂ Y P₂.right p.2))) =
      ∑ p ∈ coprimePairs T, K p.1 p.2 *
        (projectTerm χ W₁ 0 Y P₁ d p.1 * star (projectTerm χ W₂ 0 Y P₂ d p.2)) := by
  let S := reflectionExcludedPrimes q
  let s := m * excludedGenerator S
  let T₀ := outsideColumns (primeSupport G ∪ S) cap b Y
  let T := outsideColumns (primeSupport P₁.mask ∪ S) cap b Y
  have hMem {I : Id} : I ∈ T ↔ I ∈ T₀ ∧ IsCoprime J[s] I ∧ IsCoprime J[u] I := by
    change I ∈ outsideColumns (primeSupport P₁.mask ∪ S) cap b Y ↔ _
    rw [hMask]
    exact mem_actual_sixth_projection_iff S cap b Y G hG s u hs hu I
  have hGood : fixedBadPrimes ⊆ primeSupport G ∪ S :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  have hS (I : Id) (hI : I ∈ T₀) : Supported I := by
    have h := outsideSquarefree_admissible (primeSupport G ∪ S) cap hGood I (Finset.mem_filter.mp hI).1
    exact ⟨h.1, h.2.2⟩
  let C₁ (I : Id) := reducedDualCoefficient S Ψ m t (d * u ^ 6) W₁ Y P₁.right I
  let C₂ (I : Id) := reducedDualCoefficient S Ψ m t (d * u ^ 6) W₂ Y P₂.right I
  have hC₁ (I : Id) (hI : I ∈ T₀) :
      C₁ I = if IsCoprime J[s] I ∧ IsCoprime J[u] I then projectTerm χ W₁ 0 Y P₁ d I else 0 :=
    reduced_dual_coefficient_eq_masked_project_term χ S Ψ m t d u W₁ Y P₁ h₁ hP I (hS I hI)
  have hC₂ (I : Id) (hI : I ∈ T₀) :
      C₂ I = if IsCoprime J[s] I ∧ IsCoprime J[u] I then projectTerm χ W₂ 0 Y P₂ d I else 0 :=
    reduced_dual_coefficient_eq_masked_project_term χ S Ψ m t d u W₂ Y P₂ h₂ hP' I (hS I hI)
  have hsub : coprimePairs T ⊆ coprimePairs T₀ := coprime_pairs_mono (fun I hI => (hMem.mp hI).1)
  change (∑ p ∈ coprimePairs T₀, K p.1 p.2 * (C₁ p.1 * star (C₂ p.2))) = _
  calc
    _ = ∑ p ∈ coprimePairs T, K p.1 p.2 * (C₁ p.1 * star (C₂ p.2)) := by
      symm
      apply Finset.sum_subset hsub
      intro p hp hnot
      obtain ⟨hAB, hcop⟩ := Finset.mem_filter.mp hp
      obtain ⟨hA, hB⟩ := Finset.mem_product.mp hAB
      by_cases hA' : IsCoprime J[s] p.1 ∧ IsCoprime J[u] p.1
      · have hB' : ¬(IsCoprime J[s] p.2 ∧ IsCoprime J[u] p.2) := by
          intro hB'
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hMem.mpr ⟨hA,hA'⟩, hMem.mpr ⟨hB,hB'⟩⟩, hcop⟩)
        rw [hC₂ _ hB, ite_eq_right hB', star_zero, mul_zero, mul_zero]
      · rw [hC₁ _ hA, ite_eq_right hA', zero_mul, mul_zero]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hA,hB⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hA₀,hA'⟩ := hMem.mp hA
      obtain ⟨hB₀,hB'⟩ := hMem.mp hB
      rw [hC₁ _ hA₀, hC₂ _ hB₀, ite_eq_left hA', ite_eq_left hB']

#print axioms reduced_dual_pair_sum_eq_project_term

end GoldbachActualMaskedPairKernel
