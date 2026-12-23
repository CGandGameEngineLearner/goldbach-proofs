import Mathlib

theorem Conjectures.InfoInequalities.Monotone : (by
  classical
  exact
    let H : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Finset (Fin n) → ℝ :=
      fun n k p S => ∑ x : Fin n → Fin k,
        -(p x * Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y))
    let Dist : (n k : ℕ) → ((Fin n → Fin k) → ℝ) → Prop :=
      fun n k p => (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1
    ∀ (n k : ℕ) (p : (Fin n → Fin k) → ℝ) (S T : Finset (Fin n)), Dist n k p → S ⊆ T → H n k p S ≤ H n k p T) := by
  intro H Dist n k p S T hD hST
  dsimp only [H, Dist] at hD ⊢
  have hle (x : Fin n → Fin k) :
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ T, y i = x i), p y) ≤
      (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun y _ _ => hD.1 y)
    intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    intro i hi
    exact hy i (hST hi)
  refine Finset.sum_le_sum (fun x _ => ?_)
  by_cases hpx : p x = 0
  · simp [hpx]
  have hpx_pos : 0 < p x := lt_of_le_of_ne (hD.1 x) (Ne.symm hpx)
  let Tset := Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ T, y i = x i)
  have hxmem : x ∈ Tset := by
    simp [Tset]
  have hpT_pos : 0 < ∑ y ∈ Tset, p y :=
    Finset.sum_pos' (fun y _ => hD.1 y) ⟨x, hxmem, hpx_pos⟩
  have hlog : Real.log (∑ y ∈ Tset, p y) ≤
      Real.log (∑ y ∈ Finset.univ.filter (fun y : Fin n → Fin k => ∀ i ∈ S, y i = x i), p y) :=
    Real.log_le_log hpT_pos (hle x)
  have hmul := mul_le_mul_of_nonneg_left hlog hpx_pos.le
  linarith

