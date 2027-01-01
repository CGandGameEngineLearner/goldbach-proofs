import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSwap
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.EllSpinPair

noncomputable section
namespace GSQ
open MeasureTheory

variable {η : ℂ} {W T R : ℝ} {f : ℂ → ℝ}

lemma ellPair_ok (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) :
    PairOK R (ellPair η W T f) := by
  obtain ⟨M,hM⟩ := ellPair_bound he hW hT hf hs
  exact PairOK.of_bounded_measurable hR (ellPair_meas η W T hf) hM

lemma ellPair_div {n : ℕ} (x : Fin n → ℂ) (K : ℂ → ℂ → ℝ) (d : ℝ) :
    pairVal x R (fun p q => K p q / d) = pairVal x R K / d := by
  have h (g : ℂ → ℝ) : nu x R (fun p => g p / d) = nu x R g / d := by
    simp only [nu, div_mul_eq_mul_div, integral_div, ← Finset.sum_div, sub_div]
  unfold pairVal
  simp only [h]

lemma ellPair_val {n : ℕ} (x : Fin n → ℂ) (he : ‖η‖ ≤ 1/4) (hW : 0 < W) (hT : 0 < T)
    (hR : 0 < R) (hf : Continuous f) (hs : HasCompactSupport f) :
    pairVal x R (fun p q => (W^2)⁻¹ * ∫ z, ellTest η W T f p q z ∂ellMeasure) =
      pairVal x R (ellPair η W T f) := by
  have hi := ellPair_ok he hW hT hR hf hs
  have h1 := pair_add x hi hi.swap
  have h2 := pair_swap x hi
  simp only [ellTest_integral he hW _ _ T hf]
  rw [ellPair_div, h1, ← h2]
  ring

end GSQ
