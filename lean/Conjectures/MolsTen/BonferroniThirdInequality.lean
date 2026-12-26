import Mathlib

open Finset

theorem Conjectures.MolsTen.BonferroniThirdInequality : (∀ (n m : ℕ) (w : Fin m → ℝ) (e : Fin n → Fin m → ℝ), (∀ x, 0 ≤ w x) → (∀ i x, e i x = 0 ∨ e i x = 1) → ∑ x, w x * (if ∃ i, e i x = 1 then 1 else 0) ≤ (∑ i, ∑ x, w x * e i x) - (∑ A ∈ Finset.powersetCard 2 Finset.univ, ∑ x, w x * ∏ i ∈ A, e i x) + ∑ A ∈ Finset.powersetCard 3 Finset.univ, ∑ x, w x * ∏ i ∈ A, e i x) := by
  classical
  intro n m w e hw he
  rw [sum_comm (s := @univ (Fin n) _), sum_comm (s := powersetCard 2 _),
    sum_comm (s := powersetCard 3 _), ←sum_sub_distrib, ←sum_add_distrib]
  apply sum_le_sum
  intro x _
  let S := univ.filter (fun i => e i x = 1)
  have row (i) : e i x = if i ∈ S then 1 else 0 := by
    rcases he i x with h|h <;> simp [S,h]
  have col (k : ℕ) : (∑ A ∈ powersetCard k univ, ∏ i ∈ A, e i x) =
      (S.card.choose k : ℝ) := by
    have f : (powersetCard k univ).filter (fun A => ∀ i ∈ A, i ∈ S) =
        powersetCard k S := by
      ext A
      rw [mem_filter,mem_powersetCard,mem_powersetCard]
      simp [Finset.subset_iff, and_comm]
    simp_rw [row,prod_ite_zero,prod_const_one]
    rw [← sum_filter, f, sum_const, card_powersetCard, nsmul_eq_mul,mul_one]
  have first : ∑ i, e i x = (S.card : ℝ) := by simp_rw [row]; simp
  simp only [← Finset.mul_sum, col, first,←mul_sub,←mul_add]
  apply mul_le_mul_of_nonneg_left _ (hw x)
  by_cases h : ∃ i, e i x = 1
  · rw [if_pos h]
    obtain ⟨i,hi⟩ := h
    have p : 0 < S.card := card_pos.mpr ⟨i,by simp [S,hi]⟩
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
    rw [ha,Nat.choose_succ_succ,Nat.choose_succ_succ,Nat.choose_one_right]
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) (a.choose 3)]
  · have emp : S = ∅ := by ext i; simp [S,show e i x ≠ 1 from fun q => h ⟨i,q⟩]
    simp [h,emp]
