import SexticFreeSeed
import GbSexticActualPairPV

namespace GoldbachSexticFreeBootstrap

open OAI OAI.ActualEisensteinCubic
open OAI.CanonicalQuadraticSieve (mem_fullRange)
open OAI.QuadraticInitialBound (pvControl pvControl_nonneg sieveCutoff)
open GoldbachSexticEisensteinCompletion (freeRange)
open GoldbachSexticBandOperatorCompletion (TransposedFreeCapacity)
open GoldbachSexticActualPairPV (actual_ideal_pair_pv)
open scoped Classical

theorem actual_transposed_seed (ε : ℝ) (hε : 0 ≤ ε) :
    ∃ T : ℝ, 0 < T ∧ TransposedFreeCapacity 2 ε T := by
  have hoff : ∀ X A : ℝ, 1 ≤ X → 1 ≤ A → ∀ I ∈ freeRange X, ∀ J ∈ freeRange X,
      I ≠ J → ‖freePairKernel A I J‖ ≤ pvControl sieveCutoff * X ^ (1 : ℝ) := by
    intro X A hX hA I hI J hJ hne
    obtain ⟨hIf, hI6⟩ := Finset.mem_filter.mp hI
    obtain ⟨hJf, hJ6⟩ := Finset.mem_filter.mp hJ
    obtain ⟨hIs, hIN⟩ := mem_fullRange.mp hIf
    obtain ⟨hJs, hJN⟩ := mem_fullRange.mp hJf
    rw [Real.rpow_one]
    exact actual_ideal_pair_pv sieveCutoff A (zero_lt_one.trans_le hA) X
      (zero_le_one.trans hX) I J hIs hJs hne hI6.2 hJ6.2 hIN hJN
  simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
    transposed_seed_of_pair_bound (pvControl_nonneg sieveCutoff) hε hoff

end GoldbachSexticFreeBootstrap

#print axioms GoldbachSexticFreeBootstrap.actual_transposed_seed
