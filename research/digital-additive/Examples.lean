import Combinatorics.PairedDigitLoss
import NumberTheory.RationalResonance

namespace DigitalAdditiveExamples

open DigitalCentralArchive.PairedDigitLoss

/-- The window [8, 11] contains just one odd prime. -/
private theorem window : oddWindow 8 3 = {11} := by
  have h : Finset.Icc 8 11 = ({8, 9, 10, 11} : Finset ℕ) := by decide
  unfold oddWindow
  rw [show 8 + 3 = 11 by decide, h]
  norm_num [Finset.filter_insert, Finset.filter_singleton, Nat.odd_iff]

/-- Among the two-digit decimal targets 20 and 22, the pair (11,11)
survives the first digit exactly for 22. -/
theorem firstDigitLoss :
    digitLayers 10 0 2 {20, 22}
      (fun v A => pairedCharge 10 0 v.2 (oddWindow (2*2*v.1) (2*2-1)) A) = 1 := by
  classical
  rw [paired_level_exact 10 0 2 (by decide)]
  have lost : lostAtDigit 10 (by decide) 0 (oddWindow (targetCellStart 2 20) 3) 20 := by
    change lostAtDigit 10 _ 0 (oddWindow 8 3) 20
    rw [window, lostAtDigit_iff]
    norm_num [compatiblePairs, gapFreq, Finset.filter_singleton]
  have kept : ¬ lostAtDigit 10 (by decide) 0 (oddWindow (targetCellStart 2 22) 3) 22 := by
    change ¬ lostAtDigit 10 _ 0 (oddWindow 8 3) 22
    rw [window, lostAtDigit_iff]
    norm_num [compatiblePairs, gapFreq, Finset.filter_singleton]
  simp [Finset.filter_insert, Finset.filter_singleton, lost, kept]

open DigitalCentralArchive.RationalResonance in
/-- The set {1,2,4,5} misses 0 modulo 3. One of the two nonzero
frequencies has amplitude at least 4/(3-1) = 2. -/
theorem modThreePeak :
    ∃ a : ZMod 3, a ≠ 0 ∧
      2 ≤ ‖primeWave {1, 2, 4, 5} (a.val / (3 : ℝ))‖ := by
  have h := missing_class_peak 3 (by decide) {1, 2, 4, 5} (by decide)
  norm_num at h
  exact h

end DigitalAdditiveExamples
