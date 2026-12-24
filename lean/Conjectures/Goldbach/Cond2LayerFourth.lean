import Mathlib

set_option maxHeartbeats 2000000 in
theorem Conjectures.Goldbach.Cond2LayerFourth : (∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 ≤ w i) →
  let q := fun i => w i / (1 + w i)
  let v := fun i => q i * (1 - q i)
  let μ := ∑ i, q i
  (∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
    (∏ i ∈ s, w i) * ((s.card : ℝ) - μ) ^ 4) =
  (∏ i, (1 + w i)) * (3 * (∑ i, v i) ^ 2 + ∑ i, v i * (1 - 6 * v i))) := by
  intro n w hw q v μ
  let M (s : Finset (Fin n)) (k : ℕ) :=
    ∑ t ∈ s.powerset, (∏ j ∈ t, w j) * ((t.card : ℝ) - ∑ j ∈ s, q j)^k
  let Z (s : Finset (Fin n)) := ∏ j ∈ s, (1 + w j)
  let V (s : Finset (Fin n)) := ∑ j ∈ s, v j
  let C (s : Finset (Fin n)) := ∑ j ∈ s, v j * (1 - 6*v j)
  have allM (s : Finset (Fin n)) :
      M s 0 = Z s ∧ M s 1 = 0 ∧ M s 2 = Z s * V s ∧ M s 4 = Z s * (3 * V s ^ 2 + C s) := by
    induction s using Finset.induction_on with
    | empty => simp [M,Z,V,C]
    | @insert i s hi ih =>
      obtain ⟨h0,h1,h2,h4⟩ := ih
      have nz : 1 + w i ≠ 0 := by linarith [hw i]
      have step (k : ℕ) (a b c d : ℝ)
          (h : ∀ x : ℝ, (x - q i)^k + w i * (x + 1 - q i)^k =
            a*x^4 + b*x^2 + c*x + d) :
          M (insert i s) k = a * M s 4 + b * M s 2 + c * M s 1 + d * M s 0 := by
        unfold M
        rw [Finset.sum_powerset_insert hi,← Finset.sum_add_distrib]
        simp only [Finset.mul_sum,← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun t ht => ?_
        have hit : i ∉ t := fun hh => hi ((Finset.mem_powerset.mp ht) hh)
        rw [Finset.card_insert_of_notMem hit, Nat.cast_add,Nat.cast_one,
          Finset.prod_insert hit,Finset.sum_insert hi]
        linear_combination (∏ j ∈ t, w j) * h ((t.card : ℝ) - ∑ j ∈ s, q j)
      have e0 := step 0 0 0 0 (1+w i) (by intro x; ring)
      have e1 := step 1 0 0 (1+w i) 0 (by intro x; dsimp [q]; field_simp; ring)
      have e2 := step 2 0 (1+w i) 0 ((1+w i)*v i)
        (by intro x; dsimp [v,q]; field_simp; ring)
      have e4 := step 4 (1+w i) (6*(1+w i)*v i) (4*(1+w i)*v i*(1-2*q i))
          ((1+w i)*v i*(1-3*v i))
        (by intro x; dsimp [v,q]; field_simp; ring)
      rw [e0,e1,e2,e4,h0,h1,h2,h4]
      simp only [Z,V,C,Finset.prod_insert hi,Finset.sum_insert hi]
      exact ⟨by ring,by ring,by ring,by ring⟩
  exact (allM Finset.univ).2.2.2
