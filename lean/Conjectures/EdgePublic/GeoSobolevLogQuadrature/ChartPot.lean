import Conjectures.EdgePublic.GeoSobolevLogQuadrature.Nodes

noncomputable section
namespace GSQ
open GeoLogCrit MeasureTheory

variable {n : ℕ} {R : ℝ}

def offset (x : Fin n → ℂ) (R : ℝ) : ℝ :=
  (n:ℝ)*(1/2 - Real.log 2 - Real.log R) - ∑ i, Real.log (b R (x i))

lemma pot_measurable (x : Fin n → ℂ) (R C : ℝ) : Measurable (pot x R C) := by
  unfold pot b
  fun_prop

lemma chart_pot (x : Fin n → ℂ) (a : S 2) (hR : 0 < R) {p : ℂ} (h : ∀ i, p ≠ x i) :
    pot x R (offset x R) p = centred (chart a R ∘ x) (chart a R p) := by
  simp only [pot, offset, centred, Function.comp_apply, chart_log a hR (h _),
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

lemma b_upper (hR : 0 < R) (p : ℂ) : b R p ≤ 1 + ‖p‖ / R := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [b_sq]
  have h := div_nonneg (norm_nonneg p) hR.le
  have he : ‖p‖ ^ 2 / (4 * R^2) = (‖p‖ / R)^2 / 4 := by field_simp
  rw [he]
  nlinarith

lemma chart_lower (a : S 2) (hR : 1 ≤ R) {K : ℝ} (hK : 1 ≤ K)
    {p : ℂ} (hp : ‖p‖ ≤ (K-1)*R) (q : ℂ) :
    min 1 ‖p-q‖ / (K * (K + 1)) ≤ dist (chart a R p) (chart a R q) * R := by
  have hr := zero_lt_one.trans_le hR
  have hk := zero_lt_one.trans_le hK
  have hp' : ‖p‖ / R ≤ K - 1 := (div_le_iff₀ hr).mpr hp
  have hbp : b R p ≤ K := by linarith [b_upper hr p]
  have hq : ‖q‖ ≤ ‖p‖ + ‖p-q‖ := by simpa using norm_sub_le p (p-q)
  have hq' : ‖q‖ / R ≤ K - 1 + ‖p-q‖ := by
    apply (div_le_iff₀ hr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hR (norm_nonneg (p-q))]
  have hbq : b R q ≤ K + ‖p-q‖ := by linarith [b_upper hr q]
  rw [chart_dist a hr]
  apply (div_le_div_iff₀ (by positivity) (mul_pos (b_pos R p) (b_pos R q))).mpr
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hbp hbq (b_pos R q).le hk.le) (by positivity : 0 ≤ min 1 ‖p-q‖)).trans ?_
  rw [← mul_assoc, mul_comm (min _ _), mul_assoc, mul_comm ‖p-q‖, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.le
  rcases le_total 1 ‖p-q‖ with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith [norm_nonneg (p-q)]

end GSQ
