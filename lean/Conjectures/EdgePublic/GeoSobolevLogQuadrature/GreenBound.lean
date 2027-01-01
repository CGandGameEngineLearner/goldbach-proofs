import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenPair
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairConvBound

noncomputable section
namespace GSQ
open Set MeasureTheory Metric

lemma GreenPairData.lapPair_eq_zero {H : ℂ → ℂ → ℝ} {c : ℂ} {D : ℝ}
    (h : GreenPairData H c D) (p q : ℂ) (hz : p ∉ ball c D ∨ q ∉ ball c D) :
    lapPair H p q = 0 := by
  rcases hz with hp|hq
  · exact h.col_cut p q hp
  · have he : (fun z => lapY H z q) = fun _ => 0 := funext fun z => h.row_cut z q hq
    rw [lapPair, he]
    simp [lap]

theorem green_pair_bound {n : ℕ} (x : Fin n → ℂ) {R : ℝ} (hR : 0 < R) (hn : (n:ℝ) = R^2)
    (C : ℝ) {H : ℂ → ℂ → ℝ} {c : ℂ} {B T K A : ℝ}
    (h : GreenPairData H c (B*T)) (hf : LocalSq (pot x R C) c (B*T) K)
    (hA : 0 ≤ A) (hT : 0 < T)
    (hK : ∀ p q, |lapPair H p q| ≤ (A / T^2) * (1 + ‖p-q‖)^(-(3:ℝ))) :
    |nu x R (fun p => nu x R (H p))| ≤ A * (pairConvCost * K * B^2 / (2 * Real.pi)^2) :=
  pair_conv_local_bound hf hA hT h.lapPair_eq_zero hK (green_pair x hR hn C h hf.1)

end GSQ
