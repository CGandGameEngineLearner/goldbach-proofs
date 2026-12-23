import Mathlib
import Conjectures.ArxivProblems.KuperbergArea.ExistenceMaximizer
import Conjectures.ArxivProblems.KuperbergArea.Sec3Bridge
import Conjectures.ArxivProblems.KuperbergArea.QuadBridge
import Conjectures.ArxivProblems.KuperbergArea.PentagonBound
import Conjectures.ArxivProblems.KuperbergArea.Sec5Bridge

theorem Conjectures.ArxivProblems.KuperbergArea : (by
  classical
  exact
    let P := EuclideanSpace ℝ (Fin 2)
    ∀ K : Set P, Convex ℝ K → IsCompact K → (interior K).Nonempty →
    ∃ q : Fin 4 → P, K ⊆ convexHull ℝ (Set.range q) ∧ MeasureTheory.volume (convexHull ℝ (Set.range q)) ≤ ENNReal.ofReal (3 / Real.sqrt 5) * MeasureTheory.volume K) := by
  refine KuperbergArea.kuperberg_of_pt_bound ?_
  intro K0 hK0
  by_contra hlt0
  push Not at hlt0
  obtain ⟨K, hK, _, hkappa, harea_lt, hmax⟩ :=
    KuperbergArea.exists_normalized_maximizer_of_gt ⟨K0, hK0, hlt0⟩
  obtain ⟨F⟩ := KuperbergArea.exists_moving_frame_of_maximizer hK harea_lt hmax
  exact KuperbergArea.sec5_strict_contradiction hK hkappa
    (KuperbergArea.prop_4_1_of_body hK F)
    (KuperbergArea.prop_4_2_homog hK (le_of_lt hkappa) F)
