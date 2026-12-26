import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC04C06
import Conjectures.Bsd.ClosureExportRadcomMegaC07C08
import Conjectures.Bsd.ClosureLowerSweetSpotV1

theorem Conjectures.Bsd.ClosureLabelRaoBlackwellSufficientApi : ((∀ {R : Type} [Ring R] [MetricSpace R] {α β : Type} [instα : MeasurableSpace α] [MeasurableSpace β], (∀ [Fintype α] [Fintype β] [DecidableEq β] {p f : α → ℝ} {T : α → β} {h : β → ℝ}, (∀ b, ∑ i ∈ Finset.univ.filter (fun i => T i = b), p i * (f i - h b) = 0) → ∀ k : β → ℝ, ∑ i, p i * (f i - h (T i)) * k (T i) = 0) ∧ (∀ [Fintype α] [Fintype β] [DecidableEq β] {p f : α → ℝ} {T : α → β} {h : β → ℝ}, (∀ i, 0 ≤ p i) → (∀ b, ∑ i ∈ Finset.univ.filter (fun i => T i = b), p i * (f i - h b) = 0) → ∀ c : ℝ, (∑ i, p i * h (T i)) = ∑ i, p i * f i ∧ (∑ i, p i * (f i - c) ^ 2) = (∑ i, p i * (f i - h (T i)) ^ 2) + ∑ i, p i * (h (T i) - c) ^ 2 ∧ (∑ i, p i * (h (T i) - c) ^ 2) ≤ ∑ i, p i * (f i - c) ^ 2 ∧ (0 < ∑ i, p i * (f i - h (T i)) ^ 2 → (∑ i, p i * (h (T i) - c) ^ 2) < ∑ i, p i * (f i - c) ^ 2)) ∧ (∀ [Fintype α] [Fintype β] [DecidableEq β] {p : α → ℝ} {T : α → β} {h : β → ℝ} (b : β), ∑ i ∈ Finset.univ.filter (fun i => T i = b), p i * (h (T i) - h b) = 0) ∧ (∀ [Fintype α] [Fintype β] [DecidableEq β] {ι : Type} {T : α → β} {g : ι → β → ℝ} {h : α → ℝ} {p : ι → α → ℝ}, (∀ t i, p t i = g t (T i) * h i) → ∀ (t : ι) (i : α), (∑ j ∈ Finset.univ.filter (fun j => T j = T i), p t j) = g t (T i) * ∑ j ∈ Finset.univ.filter (fun j => T j = T i), h j ∧ (∑ j ∈ Finset.univ.filter (fun j => T j = T i), h j) * p t i = h i * ∑ j ∈ Finset.univ.filter (fun j => T j = T i), p t j) ∧ (∀ [Fintype α] [Fintype β] [DecidableEq β] {ι : Type} {T : α → β} {g : ι → β → ℝ} {h : α → ℝ} {p : ι → α → ℝ}, (∀ t i, p t i = g t (T i) * h i) → ∀ (t : ι) (i : α), g t (T i) ≠ 0 → (∑ j ∈ Finset.univ.filter (fun j => T j = T i), h j) ≠ 0 → p t i / (∑ j ∈ Finset.univ.filter (fun j => T j = T i), p t j) = h i / ∑ j ∈ Finset.univ.filter (fun j => T j = T i), h j))) := by
  intro R _ _ α β _ _
  have ortho [Fintype α] [Fintype β] [DecidableEq β] {p f : α → ℝ} {T : α → β} {h : β → ℝ}
      (e : ∀ b, ∑ i ∈ Finset.univ.filter (fun i => T i = b), p i * (f i - h b) = 0)
      (k : β → ℝ) : ∑ i, p i * (f i - h (T i)) * k (T i) = 0 := by
    rw [← Finset.sum_fiberwise _ T]
    apply Finset.sum_eq_zero
    intro b _
    rw [show (0 : ℝ) = (∑ i ∈ Finset.univ.filter (fun i => T i = b), p i * (f i - h b)) * k b by rw [e,zero_mul],
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
  have fac [Fintype α] [DecidableEq β] {ι : Type} {T : α → β}
      {g : ι → β → ℝ} {h : α → ℝ} {p : ι → α → ℝ}
      (e : ∀ t i, p t i = g t (T i) * h i) (t : ι) (i : α) :
      (∑ j ∈ Finset.univ.filter (fun j => T j = T i), p t j) =
      g t (T i) * ∑ j ∈ Finset.univ.filter (fun j => T j = T i), h j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj => by rw [e, (Finset.mem_filter.mp hj).2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro _ _ _ p f T h e k
    exact ortho e k
  · intro _ _ _ p f T h hp e c
    have a := ortho e (fun _ => 1)
    simp only [mul_one, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at a
    have b := ortho e (fun t => 2 * (h t - c))
    have id : (∑ i, p i * (f i - c)^2) = (∑ i, p i * (f i - h (T i))^2) +
        ∑ i, p i * (h (T i) - c)^2 := by
      rw [← add_zero ((∑ i, p i * (f i - h (T i))^2) + _), ← b,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨a.symm,id,?_,fun t => by linarith⟩
    rw [id]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (sq_nonneg _))
  · intro _ _ _ p T h b
    exact Finset.sum_eq_zero fun i hi => by rw [(Finset.mem_filter.mp hi).2,sub_self,mul_zero]
  · intro _ _ _ ι T g h p e t i
    exact ⟨fac e t i, by rw [fac e t i,e]; ring⟩
  · intro _ _ _ ι T g h p e t i h1 _
    rw [fac e t i,e,mul_div_mul_left _ _ h1]
