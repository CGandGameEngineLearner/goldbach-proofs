import GbActualSixthProjectionMask
import GbActualLargeGcdRegroup

namespace GoldbachActualMovingDivisorPool

open OAI OAI.ActualEisensteinCubic OAI.CanonicalRowCompletion
open OAI.CanonicalQuadraticSieve (Supported fixedBadPrimes)
open OAI.InitialMeanSquare (outsideSquarefree_admissible)
open OAI.IdealMobiusDivisorSum (primeSupport idealDivisors mem_idealDivisors)
open GoldbachActualSixthProjectionMask GoldbachActualLargeGcdRegroup GoldbachSexticDirectDetector
open UniqueFactorizationMonoid (mem_normalizedFactors_iff)
open scoped Classical BigOperators

local notation "Id" => Ideal O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

theorem divisor_pool_mono {T₁ T₂ : Finset Id} (h : T₁ ⊆ T₂) : divisorPool T₁ ⊆ divisorPool T₂ := by
  intro Q hQ
  obtain ⟨A, hA, hQA⟩ := Finset.mem_biUnion.mp hQ
  exact Finset.mem_biUnion.mpr ⟨A, h hA, hQA⟩

theorem actual_divisor_pool_subset (q D : ℕ) (b Y : ℝ)
    {G : Id} (hG : G ≠ 0) {s u : O} (hs : s ≠ 0) (hu : u ≠ 0) :
    divisorPool (outsideColumns (primeSupport (actualProjectionMask G s u) ∪ reflectionExcludedPrimes q) D b Y) ⊆
      divisorPool (outsideColumns (primeSupport G ∪ reflectionExcludedPrimes q) D b Y) := by
  apply divisor_pool_mono
  intro A hA
  exact ((mem_actual_sixth_projection_iff (reflectionExcludedPrimes q) D b Y G hG s u hs hu A).mp hA).1

theorem actual_divisor_pool_support_cap (q D : ℕ) (b Y : ℝ) (hBY : 1 ≤ b * Y) (G : Id)
    {Q : Id} (hQ : Q ∈ divisorPool (outsideColumns (primeSupport G ∪ reflectionExcludedPrimes q) D b Y)) :
    Supported Q ∧ N[Q] ≤ b * Y := by
  let S := primeSupport G ∪ reflectionExcludedPrimes q
  have hBad : fixedBadPrimes ⊆ S :=
    (reflectionExcludedPrimes_bad q).trans Finset.subset_union_right
  obtain ⟨A, hA, hQd⟩ := Finset.mem_biUnion.mp hQ
  obtain ⟨hA', hN⟩ := Finset.mem_filter.mp hA
  have ha := outsideSquarefree_admissible S D hBad A hA'
  have hQA : Q ∣ A := (mem_idealDivisors ha.1).mp hQd
  have hnQ : Q ≠ 0 := by
    intro h
    rcases hQA with ⟨I, hI⟩
    exact ha.1 (by simpa only [h, zero_mul] using hI)
  have hSupported : Supported Q := by
    refine ⟨hnQ, fun P hP => ?_⟩
    obtain ⟨hPr, hPQ⟩ := (mem_normalizedFactors_iff hnQ).mp hP
    exact ha.2.2 P ((mem_normalizedFactors_iff ha.1).mpr ⟨hPr, hPQ.trans hQA⟩)
  have hNorm : Q.absNorm ≤ A.absNorm :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha.1)) (map_dvd Ideal.absNorm hQA)
  change N[A] ≤ max 1 (b * Y) at hN
  rw [max_eq_right hBY] at hN
  exact ⟨hSupported, (Nat.cast_le.mpr hNorm).trans hN⟩

theorem finite_moving_divisor_sum (U : Finset O) (F : O → Finset O)
    (T : O → Finset Id) (T₀ : Finset Id) (hT : ∀ u ∈ U, T u ⊆ T₀) (f : O → O → Id → ℂ) :
    (∑ u ∈ U, ∑ d ∈ F u, ∑ Q ∈ T u, f u d Q) =
      ∑ Q ∈ T₀, ∑ u ∈ U, ∑ d ∈ F u, if Q ∈ T u then f u d Q else 0 := by
  calc
    _ = ∑ u ∈ U, ∑ d ∈ F u, ∑ Q ∈ T₀, if Q ∈ T u then f u d Q else 0 := by
      apply Finset.sum_congr rfl
      intro u hu
      apply Finset.sum_congr rfl
      intro d _
      apply Eq.symm
      calc
        _ = ∑ Q ∈ T u, if Q ∈ T u then f u d Q else 0 := by
          symm
          exact Finset.sum_subset (hT u hu) (fun Q _ hQ => ite_eq_right hQ)
        _ = _ := Finset.sum_congr rfl (fun Q hQ => ite_eq_left hQ)
    _ = ∑ u ∈ U, ∑ Q ∈ T₀, ∑ d ∈ F u, if Q ∈ T u then f u d Q else 0 :=
      Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

#print axioms actual_divisor_pool_subset
#print axioms actual_divisor_pool_support_cap
#print axioms finite_moving_divisor_sum

end GoldbachActualMovingDivisorPool
