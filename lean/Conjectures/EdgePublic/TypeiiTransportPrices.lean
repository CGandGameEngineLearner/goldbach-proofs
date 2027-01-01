import Mathlib

theorem Conjectures.EdgePublic.TypeiiTransportPrices : (by
  classical
  exact (∀ (p q : ℕ) (c : Fin p → ℝ) (d : Fin q → ℝ) (w α : Fin p → Fin q → ℝ)
    (a : Fin p → ℝ) (u : Fin q → ℝ),
  (∀ i j, 0 ≤ w i j ∧ 0 ≤ α i j ∧ u j ≤ a i + w i j) →
  (∀ i, 0 ≤ a i ∧ ∑ j, α i j ≤ c i) →
  (∀ j, ∑ i, α i j = d j) →
  (∑ i, ∑ j, w i j * α i j) = (∑ j, d j * u j) - ∑ i, c i * a i →
  let r := fun i => c i - ∑ j, α i j
  (∑ i, r i) = (∑ i, c i) - ∑ j, d j ∧
  (∀ i, 0 ≤ r i ∧ (0 < r i → a i = 0)) ∧
  ∀ i j, 0 < α i j → a i + w i j = u j ∧ ∀ k, a i + w i j ≤ a k + w k j)) := by
  intro p q c d w α a u hf hr hc heq
  dsimp only
  let r := fun i => c i - ∑ j, α i j
  let e := fun i j => (a i + w i j - u j) * α i j
  have hR (i) : 0 ≤ r i := sub_nonneg.mpr (hr i).2
  have hE (i j) : 0 ≤ e i j :=
    mul_nonneg (sub_nonneg.mpr (hf i j).2.2) (hf i j).2.1
  have hRA (i) : 0 ≤ r i * a i := mul_nonneg (hR i) (hr i).1
  have hrow (i) : r i * a i + ∑ j, e i j =
      c i * a i + (∑ j, w i j * α i j) - ∑ j, α i j * u j := by
    have ht : (∑ j, e i j) = a i * (∑ j, α i j) +
        (∑ j, w i j * α i j) - ∑ j, α i j * u j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [e]
      ring
    rw [ht]
    dsimp [r]
    ring
  have hcols : (∑ i, ∑ j, α i j * u j) = ∑ j, d j * u j := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.sum_mul, hc j]
  have hgap : (∑ i, r i * a i) + (∑ i, ∑ j, e i j) = 0 := by
    rw [← Finset.sum_add_distrib]
    simp_rw [hrow]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hcols, heq]
    ring
  have hRn : 0 ≤ ∑ i, r i * a i := Finset.sum_nonneg (fun i _ => hRA i)
  have hEn : 0 ≤ ∑ i, ∑ j, e i j :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hE i j))
  have hRz : (∑ i, r i * a i) = 0 := by linarith
  have hEz : (∑ i, ∑ j, e i j) = 0 := by linarith
  have hRi (i) : r i * a i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hRA i)).mp hRz i (Finset.mem_univ i)
  have hEi (i) : (∑ j, e i j) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => Finset.sum_nonneg (fun j _ => hE i j))).mp hEz i (Finset.mem_univ i)
  have hEij (i j) : e i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hE i j)).mp (hEi i) j (Finset.mem_univ j)
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, Finset.sum_comm]
    simp_rw [hc]
  · intro i
    change 0 ≤ r i ∧ (0 < r i → a i = 0)
    exact ⟨hR i, fun hi => (mul_eq_zero.mp (hRi i)).resolve_left (ne_of_gt hi)⟩
  · intro i j hij
    have hz : a i + w i j - u j = 0 :=
      (mul_eq_zero.mp (hEij i j)).resolve_right (ne_of_gt hij)
    have hu : a i + w i j = u j := by linarith
    exact ⟨hu, fun k => by linarith [(hf k j).2.2]⟩
