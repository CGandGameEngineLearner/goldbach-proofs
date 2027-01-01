import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairConvMicro
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.PairAlgebra
import Conjectures.EdgePublic.GeoSobolevLogQuadrature.GreenBound

noncomputable section
namespace GSQ
open MeasureTheory Metric

variable {n : ℕ} {x : Fin n → ℂ} {K H : ℂ → ℂ → ℝ} {R D B T A : ℝ}

lemma pair_micro_change (c : ℂ) (hx : MicroMass x R D) (hi : Function.Injective x)
    (hD : 0 ≤ D) (hBT : 1 ≤ B*T) (hA : 0 ≤ A)
    (hk : PairOK R K) (hh : PairOK R H)
    (hfar : ∀ p q, 2 ≤ ‖p-q‖ → K p q = H p q)
    (hz : ∀ p q, p ∉ ball c (B*T) → q ∉ ball c (B*T) → K p q = H p q)
    (hb : ∀ p q, p ≠ q → ‖p-q‖ < 2 → |K p q - H p q| ≤ A) :
    |pairVal x R K - pairVal x R H - ∑ i, (K (x i) (x i) - H (x i) (x i))| ≤
      36 * D^2 * B^2 * A * T^2 := by
  classical
  let J (p q : ℂ) := if p = q then 0 else K p q - H p q
  have he : pairVal x R (fun p q => K p q - H p q) = pairVal x R K - pairVal x R H := by
    rw [eq_sub_iff_add_eq, ← pair_add x (hk.sub hh) hh]
    simp only [sub_add_cancel]
  have hd : pairVal x R J =
      pairVal x R (fun p q => K p q - H p q) - ∑ i, (K (x i) (x i) - H (x i) (x i)) :=
    pair_nu_offdiag R hi (fun p => by simp [J]) (fun p q h => by simp [J,h])
  rw [← he,← hd]
  refine pair_micro_bound (K:=J) c hx hD hBT hA ?_ ?_ ?_
  · intro p q h
    simp only [J,hfar _ _ h,sub_self,ite_self]
  · intro p q hp hq
    simp only [J,hz _ _ hp hq,sub_self,ite_self]
  · intro p q
    by_cases h : p = q
    · simpa [J,h] using hA
    rw [show J p q = K p q - H p q from ite_eq_right h]
    rcases lt_or_ge ‖p-q‖ 2 with hl|hl
    · exact hb _ _ h hl
    rw [hfar _ _ hl, sub_self, abs_zero]
    exact hA

theorem pair_conv_recover {c : ℂ} {M C E : ℝ}
    (hR : 0 < R) (hn : (n:ℝ) = R^2) (hx : MicroMass x R D) (hi : Function.Injective x)
    (hD : 0 ≤ D) (hBT : 1 ≤ B*T) (hT : 0 < T) (hA : 0 ≤ A) (hE : 0 ≤ E)
    (hk : PairOK R K) (hh : PairOK R H)
    (hfar : ∀ p q, 2 ≤ ‖p-q‖ → K p q = H p q)
    (hz : ∀ p q, p ∉ ball c (B*T) → q ∉ ball c (B*T) → K p q = H p q)
    (hb : ∀ p q, p ≠ q → ‖p-q‖ < 2 → |K p q - H p q| ≤ A / T^2)
    (hg : GreenPairData H c (B*T)) (hf : LocalSq (pot x R C) c (B*T) M)
    (hl : ∀ p q, |lapPair H p q| ≤ (E / T^2) * (1 + ‖p-q‖)^(-(3:ℝ))) :
    |pairVal x R K - ∑ i, (K (x i) (x i) - H (x i) (x i))| ≤
      36 * D^2 * B^2 * A + E * (pairConvCost * M * B^2 / (2 * Real.pi)^2) := by
  have h1 := pair_micro_change c hx hi hD hBT (by positivity) hk hh hfar hz hb
  have h2 := green_pair_bound x hR hn C hg hf hE hT hl
  rw [show 36 * D^2 * B^2 * (A/T^2) * T^2 = 36 * D^2 * B^2 * A by field_simp] at h1
  rw [← sub_add_cancel (pairVal x R K) (pairVal x R H),add_sub_right_comm]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

end GSQ
