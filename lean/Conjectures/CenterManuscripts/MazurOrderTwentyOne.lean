import Mathlib
import Conjectures.CenterManuscripts.MazurCompositeExclusions

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over the Rationals,
   §5, v7.2, 6a1c1f1dbf. We specialize the verified community theorem
   MazurCompositeExclusions, submission sub_3e1ae2a81d6e8cf08281c8652042078c,
   SHA-256 908b06c6f550e88e8be5171818e2fd79f7425fec36438804895a74aa6a8f05b9.
   The mathematical exclusion is due to that proof and its cited sources. -/

theorem Conjectures.CenterManuscripts.MazurOrderTwentyOne : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ P : E.toAffine.Point, addOrderOf P ≠ 21) := by
  intro E _ P h
  apply Conjectures.CenterManuscripts.MazurCompositeExclusions E P
  rw [h]
  decide
