import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelPinskerBretagnolleApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 → 0 ≤ ∑ i, q i * Real.log (q i / p i)) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, q i) = 1 → Real.exp (-(∑ i, q i * Real.log (q i / p i)) / 2) ≤ ∑ i, Real.sqrt (p i * q i)) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 → (∑ i, |p i - q i|) ^ 2 ≤ 8 * (1 - ∑ i, Real.sqrt (p i * q i))) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 → (∑ i, |p i - q i|) ^ 2 ≤ 8 * (1 - Real.exp (-(∑ i, q i * Real.log (q i / p i)) / 2)) ∧ (∑ i, |p i - q i|) ^ 2 ≤ 4 * ∑ i, q i * Real.log (q i / p i) ∧ Real.exp (-(∑ i, q i * Real.log (q i / p i)) / 2) ≤ ∑ i, Real.sqrt (p i * q i)))) := by
  intro R _ _ α β _ _
  have kl [Fintype α] {p q : α → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
      (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
      0 ≤ ∑ i, q i * Real.log (q i / p i) := by
    calc
      0 = ∑ i, (q i - p i) := by rw [Finset.sum_sub_distrib, sq, sp, sub_self]
      _ ≤ _ := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hp i) (hq i))) (hq i).le
        rw [mul_sub, mul_div_cancel₀ _ (hq i).ne',mul_one,← inv_div,Real.log_inv] at h
        linarith
  have affinity [Fintype α] {p q : α → ℝ} (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i)
      (sq : ∑ i, q i = 1) :
      Real.exp (-(∑ i, q i * Real.log (q i / p i)) / 2) ≤ ∑ i, Real.sqrt (p i * q i) := by
    let x := fun i => -Real.log (q i / p i) / 2
    have j := convexOn_exp.map_sum_le (p := x) (fun i _ => (hq i).le) sq
      (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at j
    have ex : (∑ i, q i * x i) = -(∑ i, q i * Real.log (q i / p i)) / 2 := by
      simp only [x, ← mul_div_assoc, mul_neg, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [ex] at j
    apply j.trans
    refine Finset.sum_le_sum fun i _ => le_of_eq ?_
    dsimp only [x]
    rw [Real.exp_half, Real.exp_neg, Real.exp_log (div_pos (hq i) (hp i)), inv_div]
    have h := hq i
    rw [← Real.sqrt_sq h.le, ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h.le]
    congr 1
    field_simp
  have variation [Fintype α] {p q : α → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
      (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1) :
      (∑ i, |p i - q i|) ^ 2 ≤ 8 * (1 - ∑ i, Real.sqrt (p i * q i)) := by
    let f := fun i => |Real.sqrt (p i) - Real.sqrt (q i)|
    let g := fun i => Real.sqrt (p i) + Real.sqrt (q i)
    have prod (i : α) : f i * g i = |p i - q i| := by
      have hg : 0 ≤ g i := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      change |_ - _| * g i = _
      rw [← abs_of_nonneg hg, ← abs_mul]
      unfold g
      rw [mul_comm, ← sq_sub_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i)]
    have a (i : α) : f i ^ 2 = p i + q i - 2 * Real.sqrt (p i * q i) := by
      unfold f
      rw [sq_abs, sub_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i),Real.sqrt_mul (hp i)]
      ring
    have b (i : α) : g i ^ 2 = p i + q i + 2 * Real.sqrt (p i * q i) := by
      unfold g
      rw [add_sq, Real.sq_sqrt (hp i), Real.sq_sqrt (hq i),Real.sqrt_mul (hp i)]
      ring
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    simp only [prod, a, b, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, sp, sq] at h
    apply h.trans
    nlinarith [sq_nonneg (1 - ∑ i, Real.sqrt (p i * q i))]
  refine ⟨@kl, @affinity, @variation, ?_⟩
  intro _ p q hp hq sp sq
  have ha := affinity hp hq sq
  have hv := variation (fun i => (hp i).le) (fun i => (hq i).le) sp sq
  refine ⟨by linarith, ?_, ha⟩
  linarith [Real.add_one_le_exp (-(∑ i, q i * Real.log (q i / p i)) / 2)]
