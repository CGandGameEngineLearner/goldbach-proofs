module

public import EHP.RootResolventAnalytic
public import EHP.AnnulusAverage

@[expose] public section

noncomputable section

open Complex Real MeasureTheory Filter Set Metric Finset
open scoped Topology ComplexConjugate

namespace EHP

theorem rootResolvent_ratio_bounds {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (k : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (ht : ‖t‖ ≤ r) :
    ‖rootResolvent ξ t ^ k / rootProduct ξ t‖ ≤ (1-r)⁻¹ ^ (m+k) ∧
    ‖rootProduct ξ t / rootResolvent ξ t ^ k‖ ≤ (1+r) ^ (m+k) := by
  have hA := rootResolvent_norm_bounds hm ξ hξ t r hr hr1 ht
  have hB := rootProduct_bounds ξ hξ t r hr hr1 ht
  have hminus : 0 < 1-r := by linarith
  have hplus : 0 < 1+r := by positivity
  have hAp : 0 < ‖rootResolvent ξ t‖ := (by positivity : 0 < 1/(1+r)).trans_le hA.1
  have hBp : 0 < ‖rootProduct ξ t‖ := (pow_pos hminus m).trans_le hB.1
  simp only [norm_div,norm_pow]
  constructor
  · calc
      ‖rootResolvent ξ t‖^k / ‖rootProduct ξ t‖
          ≤ (1/(1-r))^k / (1-r)^m := by
        exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hA.2 k)
          (pow_pos hminus m) hB.1
      _ = (1-r)⁻¹^(m+k) := by rw [one_div,pow_add,div_eq_mul_inv,inv_pow]; ring
  · calc
      ‖rootProduct ξ t‖ / ‖rootResolvent ξ t‖^k
          ≤ (1+r)^m / (1/(1+r))^k := by
        exact div_le_div₀ (by positivity) hB.2 (pow_pos (by positivity) k)
          (pow_le_pow_left₀ (by positivity) hA.1 k)
      _ = (1+r)^(m+k) := by rw [one_div,inv_pow,div_inv_eq_mul,pow_add]

def exteriorModePlus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootResolvent ξ t ^ k / rootProduct ξ t)^q

def exteriorModeMinus {m : ℕ} (ξ : Fin m → ℂ) (H : ℂ → ℂ) (k q : ℕ) (t : ℂ) : ℂ :=
  H t * (rootProduct ξ t / rootResolvent ξ t ^ k)^q

theorem exterior_modes_analytic {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ)
    (hH : AnalyticOnNhd ℂ H (ball (0 : ℂ) 1)) (k q : ℕ) :
    AnalyticOnNhd ℂ (exteriorModePlus ξ H k q) (ball (0 : ℂ) 1) ∧
    AnalyticOnNhd ℂ (exteriorModeMinus ξ H k q) (ball (0 : ℂ) 1) := by
  constructor <;> intro t ht
  · exact (hH t ht).mul (((rootResolvent_analytic ξ hξ t ht).pow k).div
      (rootProduct_analytic ξ t) (rootProduct_ne_zero ξ hξ t (mem_ball_zero_iff.mp ht)) |>.pow q)
  · exact (hH t ht).mul (((rootProduct_analytic ξ t).div
      ((rootResolvent_analytic ξ hξ t ht).pow k)
      (pow_ne_zero k (rootResolvent_ne_zero hm ξ hξ t (mem_ball_zero_iff.mp ht)))).pow q)

theorem exterior_modes_norm_bounds {m : ℕ} (hm : 0 < m)
    (ξ : Fin m → ℂ) (hξ : ∀ j, ‖ξ j‖ ≤ 1) (H : ℂ → ℂ) (k q : ℕ)
    (t : ℂ) (r : ℝ) (hr : 0 ≤ r) (hr1 : r < 1) (ht : ‖t‖ ≤ r) :
    ‖exteriorModePlus ξ H k q t‖ ≤ ‖H t‖ * ((1-r)⁻¹ ^ (m+k))^q ∧
    ‖exteriorModeMinus ξ H k q t‖ ≤ ‖H t‖ * ((1+r) ^ (m+k))^q := by
  have hb := rootResolvent_ratio_bounds hm ξ hξ k t r hr hr1 ht
  simp only [exteriorModePlus,exteriorModeMinus,norm_mul,norm_pow]
  exact ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.1 q) (norm_nonneg _),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb.2 q) (norm_nonneg _)⟩

end EHP
