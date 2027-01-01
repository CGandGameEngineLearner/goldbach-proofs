import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Basic

noncomputable section
namespace GSQ

lemma bump_nonneg (s : ℝ) : 0 ≤ bump s :=
  Real.smoothTransition.nonneg _

lemma bump_le_one (s : ℝ) : bump s ≤ 1 :=
  Real.smoothTransition.le_one _

lemma bump_eq_one {s : ℝ} (hs : s ≤ 1) : bump s = 1 :=
  Real.smoothTransition.one_of_one_le (show 1 ≤ (4 - s) / 3 by linarith)

lemma bump_eq_zero {s : ℝ} (hs : 4 ≤ s) : bump s = 0 :=
  Real.smoothTransition.zero_of_nonpos (show (4 - s) / 3 ≤ 0 by linarith)

end GSQ
