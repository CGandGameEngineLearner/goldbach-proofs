import Mathlib
open scoped BigOperators

theorem Conjectures.Goldbach.RoughEvenPredBandFactorialAndLogCoord : (by
  classical
  exact
    ((∀ r0 k : ℕ, k ≤ r0 → Nat.choose r0 k * Nat.factorial k * Nat.factorial (r0 - k) = Nat.factorial r0) ∧
      (∀ (B r0 : ℕ) (S : Fin B → Finset ℕ), (∀ i, (S i).card = r0) →
        (∏ i : Fin B, Fintype.card (Equiv.Perm {x // x ∈ S i})) = (Nat.factorial r0) ^ B)) ∧
    (∀ t j0 : ℕ,
      (∀ m : Fin t → ℕ, (∑ i : Fin t, m i) = j0 →
        (∏ i : Fin t, Nat.factorial (m i)) ∣ Nat.factorial j0 ∧
        Nat.factorial j0 / (∏ i : Fin t, Nat.factorial (m i)) ≤ Nat.factorial j0) ∧
      (∑ m ∈ (Fintype.piFinset (fun _ : Fin t => Finset.range (j0 + 1))).filter
          (fun m => (∑ i : Fin t, m i) = j0),
        (Nat.factorial j0 / (∏ i : Fin t, Nat.factorial (m i))) ^ 2) ≤
        Nat.factorial j0 * t ^ j0) ∧
    (∀ m m2 z U Z V E k : ℝ,
      0 < m → 0 < m2 → 0 < z → 0 < U → 0 < Z → 0 < V → 0 < E → k ≠ 0 →
      let t1 : ℝ := Real.log (m / U)
      let t2 : ℝ := Real.log (m2 / U)
      let t3 : ℝ := Real.log (z / Z)
      (m2 - m) / (2 * k * E) = (U / (2 * k * E)) * (Real.exp t2 - Real.exp t1) ∧
      (1 / V) * ((m2 - m) * z / (k * m * m2) + 1 / m) =
        (Z / (k * U * V)) * Real.exp t3 * (Real.exp (-t1) - Real.exp (-t2)) +
          (1 / (U * V)) * Real.exp (-t1) ∧
      (m2 - m) / (m * m2) = (1 / U) * (Real.exp (-t1) - Real.exp (-t2)))) := by
  classical
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro n k h
    exact Nat.choose_mul_factorial_mul_factorial h
  · intro B r S h
    simp [Fintype.card_perm, h]
  · intro t j
    have hd (m : Fin t → ℕ) (hm : (∑ i, m i) = j) :
        (∏ i, (m i).factorial) ∣ j.factorial := by
      rw [← hm]
      first | exact Nat.prod_factorial_dvd_factorial_sum _ _ | exact Nat.prod_factorial_dvd_factorial_sum _
    refine ⟨fun m hm => ⟨hd m hm, Nat.div_le_self _ _⟩, ?_⟩
    let A := (Fintype.piFinset (fun _ : Fin t => Finset.range (j+1))).filter
      (fun m => (∑ i, m i) = j)
    have he : (∑ m ∈ A, j.factorial / (∏ i, (m i).factorial)) = t ^ j := by
      have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin t)) (fun _ => (1 : ℕ)) j
      simp at h
      have hp : A = (Finset.univ : Finset (Fin t)).piAntidiag j := by
        ext m
        have hs : m ∈ (Finset.univ : Finset (Fin t)).piAntidiag j ↔ (∑ i, m i) = j := by
          simp [Finset.mem_piAntidiag]
        rw [hs]
        simp only [A, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
        refine ⟨fun e => e.2, fun e => ⟨fun i => ?_, e⟩⟩
        have hi : m i ≤ ∑ a, m a := Finset.single_le_sum (fun a _ => Nat.zero_le (m a)) (Finset.mem_univ i)
        omega
      rw [h, ← hp]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hj := (Finset.mem_filter.mp hm).2
      simp [Nat.multinomial, hj]
    change (∑ m ∈ A, (j.factorial / (∏ i, (m i).factorial)) ^ 2) ≤ _
    rw [← he, Finset.mul_sum]
    exact Finset.sum_le_sum fun m _ => by
      rw [sq]
      exact Nat.mul_le_mul_right _ (Nat.div_le_self _ _)
  · intro m m2 z U Z V E k hm hm2 hz hU hZ hV hE hk
    dsimp only
    simp only [Real.exp_neg, Real.exp_log (div_pos hm hU), Real.exp_log (div_pos hm2 hU),
      Real.exp_log (div_pos hz hZ), inv_div]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
