import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelGirsanovRnApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] {p q f : α → ℝ}, (∀ i, 0 < p i) → (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → (∑ i, p i * (q i / p i)) = 1 ∧ (∑ i, p i * (q i / p i) * f i) = ∑ i, q i * f i ∧ ∀ i, 0 ≤ q i / p i ∧ q i = p i * (q i / p i)) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 ≤ p i) → (∀ i, 0 ≤ q i) → (∀ i, p i = 0 → q i = 0) → ∃ L : α → ℝ, (∀ i, q i = p i * L i) ∧ ∀ f : α → ℝ, (∑ i, q i * f i) = ∑ i, p i * L i * f i) ∧ (∀ [Fintype α] {p : α → ℝ} {L r : ℕ → α → ℝ}, (∀ t i, L (t + 1) i = L t i * r t i) → (∀ t, (∑ i, p i * L t i * (r t i - 1)) = 0) → (∑ i, p i * L 0 i) = 1 → ∀ n : ℕ, (∑ i, p i * L n i) = 1) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < p i) → (∑ i, (q i - p i) ^ 2 / p i) = ∑ i, p i * (q i / p i - 1) ^ 2 ∧ 0 ≤ ∑ i, p i * (q i / p i - 1) ^ 2) ∧ (∀ [Fintype α] {p q : α → ℝ}, (∀ i, 0 < p i) → (∀ i, 0 < q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 → (∑ i, q i * Real.log (q i / p i)) = ∑ i, q i * Real.log (q i / p i) ∧ (∑ i, p i * Real.log (q i / p i)) ≤ 0 ∧ 0 ≤ ∑ i, q i * Real.log (q i / p i)))) := by
  intro R _ _ α β _ _
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro _ p q f hp hq hs
    have eq (i : α) : p i * (q i / p i) = q i :=
      mul_div_cancel₀ _ (hp i).ne'
    simp only [eq,hs, true_and, and_true]
    exact fun i => div_nonneg (hq i) (hp i).le
  · intro _ p q _ _ ha
    have eq (i : α) : q i = p i * (q i / p i) := by
      by_cases h : p i = 0
      · simp [h,ha i h]
      · exact (mul_div_cancel₀ _ h).symm
    exact ⟨fun i => q i / p i,eq,fun f => Finset.sum_congr rfl fun i _ =>
      congrArg (· * f i) (eq i)⟩
  · intro _ p L r h e init n
    induction n with
    | zero => exact init
    | succ n ih =>
      have a := e n
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, ih, sub_eq_zero] at a
      simpa only [h,mul_assoc] using a
  · intro _ p q hp
    refine ⟨Finset.sum_congr rfl fun i _ => ?_, Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp i).le (sq_nonneg _)⟩
    have hi := hp i
    field_simp
    <;> ring
  intro _ p q hp hq sp sq
  have kl (a b : α → ℝ) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
      (sa : ∑ i, a i = 1) (sb : ∑ i, b i = 1) :
      (∑ i, a i * Real.log (b i / a i)) ≤ 0 := by
    calc
      _ ≤ ∑ i, (b i - a i) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have e := mul_le_mul_of_nonneg_left
          (Real.log_le_sub_one_of_pos (div_pos (hb i) (ha i))) (ha i).le
        rwa [mul_sub, mul_div_cancel₀ _ (ha i).ne', mul_one] at e
      _ = 0 := by rw [Finset.sum_sub_distrib,sb,sa,sub_self]
  refine ⟨rfl,kl p q hp hq sp sq,?_⟩
  have e := kl q p hq hp sq sp
  have f (i : α) : Real.log (p i / q i) = -Real.log (q i / p i) := by
    rw [← Real.log_inv, inv_div]
  simpa only [f, mul_neg, Finset.sum_neg_distrib, neg_nonpos] using e
