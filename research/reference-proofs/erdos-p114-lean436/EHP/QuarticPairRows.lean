module

public import EHP.QuarticKernelMajorant
public import EHP.QuarticGeometricTail

@[expose] public section

noncomputable section
set_option maxHeartbeats 4000000

open scoped BigOperators

namespace EHP

/-- An exact rational check of eighteen rows and forty entries per row.
The infinite remainder is bounded separately below. -/
theorem quartic_pair_prefix_bound (j : ℕ) (hj : j < 18) :
    (∑ k ∈ Finset.range 40, quarticPairMajorant (j+2) (k+2)) ≤ (14/5:ℝ) := by
  simp only [quarticPairMajorant, ZMod.natCast_eq_natCast_iff']
  interval_cases j <;> norm_num [Finset.sum_range_succ]

theorem quartic_pair_row_summable (j : ℕ) :
    Summable (fun k => quarticPairMajorant (j+2) (k+2)) :=
  Summable.of_nonneg_of_le
    (fun k => quarticPairMajorant_nonneg (j+2) (k+2))
    (fun k => quarticPairMajorant_coarse (j+2) (k+2))
    (hasSum_quartic_coarse_row (j+2) 2).summable

theorem quartic_pair_row_bound (j : ℕ) :
    (∑' k, quarticPairMajorant (j+2) (k+2)) ≤ 3 := by
  have hsum := quartic_pair_row_summable j
  by_cases hj : j < 18
  · have ht : (∑' k, quarticPairMajorant (j+2) (k+40+2)) ≤
        (70+10*((j+2+42:ℕ):ℝ))*(4/5:ℝ)^(j+2+42) := by
      have hmajor := hasSum_quartic_coarse_row (j+2) 42
      have hsmall : Summable (fun k => quarticPairMajorant (j+2) (k+40+2)) :=
        (summable_nat_add_iff 40).mpr hsum
      apply (hsmall.tsum_le_tsum (fun k => ?_) hmajor.summable).trans_eq hmajor.tsum_eq
      convert! quarticPairMajorant_coarse (j+2) (k+42) using 1
    have htail : (∑' k, quarticPairMajorant (j+2) (k+40+2)) ≤ (1/5:ℝ) := by
      apply ht.trans
      apply (quartic_coarse_row_antitone (show 44 ≤ j+2+42 by omega)).trans
      norm_num
    have he := hsum.sum_add_tsum_nat_add 40
    have hp := quartic_pair_prefix_bound j hj
    linarith
  · have hm := hasSum_quartic_coarse_row (j+2) 2
    apply (hsum.tsum_le_tsum (fun k => quarticPairMajorant_coarse (j+2) (k+2))
      hm.summable).trans
    rw [hm.tsum_eq]
    apply (quartic_coarse_row_antitone (show 22 ≤ j+2+2 by omega)).trans
    norm_num

theorem quartic_high_pair_rows (s : ℝ) (hs : (625/256:ℝ) ≤ s) :
    (∀ j, Summable (fun k => highPairKernel 4 (1/4) s (j+2) (k+2))) ∧
      (∀ j, (∑' k, highPairKernel 4 (1/4) s (j+2) (k+2)) ≤ 3) := by
  have hs0 : 0 ≤ s := le_trans (by norm_num : (0:ℝ)≤625/256) hs
  have hi (j : ℕ) : Summable (fun k => highPairKernel 4 (1/4) s (j+2) (k+2)) :=
    Summable.of_nonneg_of_le
      (fun k => highPairKernel_nonneg 4 (1/4) s hs0 (j+2) (k+2))
      (fun k => quartic_highPairKernel_le s hs (j+2) (k+2))
      (quartic_pair_row_summable j)
  exact ⟨hi, fun j => ((hi j).tsum_le_tsum
    (fun k => quartic_highPairKernel_le s hs (j+2) (k+2))
    (quartic_pair_row_summable j)).trans (quartic_pair_row_bound j)⟩

end EHP

