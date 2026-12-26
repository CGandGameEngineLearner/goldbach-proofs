import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelLittleRenewalRewardApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] {T : ℕ} {a d : α → ℕ}, (∑ t ∈ Finset.range T, ∑ i, (if a i ≤ t ∧ t < d i then (1 : ℝ) else 0)) = ∑ i, ∑ t ∈ Finset.range T, (if a i ≤ t ∧ t < d i then (1 : ℝ) else 0) ∧ (T ≠ 0 → Fintype.card α ≠ 0 → (1 / (T : ℝ)) * (∑ t ∈ Finset.range T, ∑ i, (if a i ≤ t ∧ t < d i then (1 : ℝ) else 0)) = ((Fintype.card α : ℝ) / (T : ℝ)) * ((1 / (Fintype.card α : ℝ)) * ∑ i, ∑ t ∈ Finset.range T, (if a i ≤ t ∧ t < d i then (1 : ℝ) else 0)))) ∧ (∀ [Fintype α] {ℓ r : α → ℝ} {c1 c2 : ℝ}, (∀ i, c1 * ℓ i ≤ r i) → (∀ i, r i ≤ c2 * ℓ i) → 0 < ∑ i, ℓ i → c1 ≤ (∑ i, r i) / (∑ i, ℓ i) ∧ (∑ i, r i) / (∑ i, ℓ i) ≤ c2) ∧ (∀ [Fintype α] {q ℓ r : α → ℝ} {c1 c2 : ℝ}, (∀ i, 0 ≤ q i) → (∀ i, c1 * ℓ i ≤ r i) → (∀ i, r i ≤ c2 * ℓ i) → 0 < ∑ i, q i * ℓ i → c1 ≤ (∑ i, q i * r i) / (∑ i, q i * ℓ i) ∧ (∑ i, q i * r i) / (∑ i, q i * ℓ i) ≤ c2) ∧ (∀ {W s a : ℕ → ℝ}, (∀ n, W (n + 1) = max (W n + s n - a n) 0) → ∀ n : ℕ, W (n + 1) = W n + s n - a n + max (a n - s n - W n) 0 ∧ max (a n - s n - W n) 0 * W (n + 1) = 0 ∧ 0 ≤ W (n + 1) ∧ W n + s n - a n ≤ W (n + 1)) ∧ (∀ {W s a : ℕ → ℝ}, (∀ n, W (n + 1) = max (W n + s n - a n) 0) → 0 ≤ W 0 → ∀ n : ℕ, W n ≤ W 0 + ∑ i ∈ Finset.range n, max (s i - a i) 0 ∧ ((∀ i, s i ≤ a i) → W n ≤ W 0) ∧ (∀ {ε : ℝ}, s n - a n ≤ -ε → W (n + 1) ≤ max (W n - ε) 0)))) := by
  intro R _ _ α β _ _
  have ratio [Fintype α] (l r : α → ℝ) (a b : ℝ)
      (lo : ∀ i, a * l i ≤ r i) (hi : ∀ i, r i ≤ b * l i) (p : 0 < ∑ i, l i) :
      a ≤ (∑ i, r i) / (∑ i, l i) ∧ (∑ i, r i) / (∑ i, l i) ≤ b := by
    rw [le_div_iff₀ p, div_le_iff₀ p, Finset.mul_sum, Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun i _ => lo i, Finset.sum_le_sum fun i _ => hi i⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro _ T a d
    rw [Finset.sum_comm]
    refine ⟨rfl, ?_⟩
    intro ht ha
    field_simp
  · intro _ l r c d
    exact ratio l r c d
  · intro _ q l r c d h x y p
    apply ratio (fun i => q i * l i) (fun i => q i * r i) c d _ _ p
    · intro i
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (x i) (h i)
    · intro i
      rw [mul_left_comm d]
      exact mul_le_mul_of_nonneg_left (y i) (h i)
  · intro W s a h n
    rw [h]
    refine ⟨?_,?_,le_max_right _ _,le_max_left _ _⟩
    · by_cases e : W n + s n - a n ≤ 0
      · rw [max_eq_right e, max_eq_left (by linarith : 0 ≤ a n - s n - W n)]
        ring
      · rw [max_eq_left (le_of_not_ge e),max_eq_right (by linarith : a n - s n - W n ≤ 0),add_zero]
    · rcases le_total (W n + s n - a n) 0 with e|e
      · rw [max_eq_right e,mul_zero]
      · rw [max_eq_right (by linarith : a n - s n - W n ≤ 0),zero_mul]
  · intro W s a h w n
    have bd (m : ℕ) : W m ≤ W 0 + ∑ i ∈ Finset.range m, max (s i - a i) 0 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [h,Finset.sum_range_succ]
        apply max_le
        · linarith [le_max_left (s m - a m) 0]
        · positivity
    refine ⟨bd n,?_,?_⟩
    · intro u
      have eq (i) := max_eq_right (sub_nonpos.mpr (u i))
      simpa [eq] using bd n
    · intro ε e
      rw [h]
      exact max_le_max (by linarith) le_rfl
