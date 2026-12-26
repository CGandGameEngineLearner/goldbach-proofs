import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelUniformIntegrabilityApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] {p : α → ℝ} {f : ℕ → α → ℝ} {φ : ℝ → ℝ} {K M C : ℝ}, (∀ i, 0 ≤ p i) → 0 < M → (∀ n i, K < |f n i| → |f n i| ≤ φ (|f n i|) / M) → (∀ n, (∑ i, p i * φ (|f n i|)) ≤ C) → (∀ n i, 0 ≤ φ (|f n i|)) → ∀ n : ℕ, (∑ i, (if K < |f n i| then p i * |f n i| else 0)) ≤ C / M) ∧ (∀ [Fintype α] {p : α → ℝ} {f : ℕ → α → ℝ} {K C : ℝ}, (∀ i, 0 ≤ p i) → 0 < K → (∀ n, (∑ i, p i * (f n i) ^ 2) ≤ C) → ∀ n : ℕ, (∑ i, (if K < |f n i| then p i * |f n i| else 0)) ≤ C / K) ∧ (∀ [Fintype α] {p f : α → ℝ} {K : ℝ}, (∀ i, 0 ≤ p i) → 0 ≤ K → |(∑ i, p i * f i) - ∑ i, p i * (if K < f i then K else if f i < -K then -K else f i)| ≤ ∑ i, (if K < |f i| then p i * |f i| else 0)) ∧ (∀ [Fintype α] {p f : α → ℝ} {K : ℝ}, (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → 0 ≤ K → (∑ i, p i * |f i|) ≤ K + ∑ i, (if K < |f i| then p i * |f i| else 0)) ∧ (∀ {a b L ε : ℝ}, 0 ≤ ε → |a - b| ≤ ε → |b - L| ≤ ε → |a - L| ≤ 2 * ε))) := by
  intro R _ _ α β _ _
  have tail [Fintype α] {p : α → ℝ} {f : ℕ → α → ℝ} {φ : ℝ → ℝ} {K M C : ℝ}
      (hp : ∀ i, 0 ≤ p i) (hM : 0 < M)
      (h : ∀ n i, K < |f n i| → |f n i| ≤ φ (|f n i|) / M)
      (hc : ∀ n, (∑ i, p i * φ (|f n i|)) ≤ C)
      (hn : ∀ n i, 0 ≤ φ (|f n i|)) (n : ℕ) :
      (∑ i, if K < |f n i| then p i * |f n i| else 0) ≤ C / M := by
    apply le_trans _ (div_le_div_of_nonneg_right (hc n) hM.le)
    rw [Finset.sum_div]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_div_assoc]
    split
    · exact mul_le_mul_of_nonneg_left (h n i ‹_›) (hp i)
    · exact mul_nonneg (hp i) (div_nonneg (hn n i) hM.le)
  refine ⟨@tail, ?_, ?_, ?_, ?_⟩
  · intro _ p f K C hp hK hc
    apply tail (φ := fun x => x ^ 2) hp hK
    · intro n i hi
      exact (le_div_iff₀ hK).mpr (by nlinarith [abs_nonneg (f n i)])
    · simpa only [sq_abs] using hc
    · exact fun n i => sq_nonneg _
  · intro _ p f K hp hK
    rw [← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub, abs_mul, abs_of_nonneg (hp i)]
    by_cases hu : K < f i
    · rw [if_pos hu, if_pos (hu.trans_le (le_abs_self _)), abs_of_pos (sub_pos.mpr hu)]
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ hK).trans (le_abs_self _)) (hp i)
    rw [if_neg hu]
    by_cases hl : f i < -K
    · have hf : f i < 0 := by linarith
      rw [if_pos hl, abs_of_neg hf, if_pos (by linarith : K < -f i),
        abs_of_neg (sub_neg.mpr hl)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hp i)
    · have hi : |f i| ≤ K := abs_le.mpr ⟨le_of_not_gt hl, le_of_not_gt hu⟩
      simp [hl, not_lt.mpr hi]
  · intro _ p f K hp h1 hK
    have eq : ∑ i, p i * K = K := by rw [← Finset.sum_mul,h1,one_mul]
    conv_rhs => lhs; rw [← eq]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_add_of_nonneg_left (mul_nonneg (hp i) hK)
    · rw [add_zero]
      exact mul_le_mul_of_nonneg_left (le_of_not_gt ‹_›) (hp i)
  · intro a b L ε _ ha hb
    linarith [abs_sub_le a b L]
