import Mathlib

theorem Conjectures.Erdos.Hgt2SliceEnergy : (∀ (V I : Type) [DecidableEq V] (W : Finset V) (L : Finset I)
  (E : I → Finset V) (w : I → ℝ) (m : ℕ) (b : ℝ), (∀ i ∈ L, E i ⊆ W) →
  let c := fun T : Finset V =>
    if T.card ≤ m then ((W.card - T.card).choose (m - T.card) : ℝ) else 0
  (∑ X ∈ W.powersetCard m, (b - ∑ i ∈ L with E i ⊆ X, w i)^2) =
    (W.card.choose m : ℝ) * b^2 - 2 * b * (∑ i ∈ L, w i * c (E i)) +
      ∑ i ∈ L, ∑ j ∈ L, w i * w j * c (E i ∪ E j)) := by
  classical
  intro V I _ W L E w m b h c
  let A := W.powersetCard m
  let u := fun (X : Finset V) (i : I) => if E i ⊆ X then w i else 0
  have count (T : Finset V) (hT : T ⊆ W) (z : ℝ) :
      (∑ X ∈ A, if T ⊆ X then z else 0) = z * c T := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    by_cases t : T.card ≤ m
    · unfold A c
      rw [Finset.card_filter_powersetCard_subset T W m hT t, if_pos t]
    · have he : (A.filter (T ⊆ ·)) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro X hx
        obtain ⟨xx,e⟩ := Finset.mem_filter.mp hx
        exact t ((Finset.card_le_card e).trans_eq (Finset.mem_powersetCard.mp xx).2)
      simp [he,c,t]
  have s1 : (∑ X ∈ A, ∑ i ∈ L, u X i) = ∑ i ∈ L, w i * c (E i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun i hi => count (E i) (h i hi) (w i))
  have s2 : (∑ X ∈ A, (∑ i ∈ L, u X i)^2) =
      ∑ i ∈ L, ∑ j ∈ L, w i*w j*c (E i ∪ E j) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← count _ (Finset.union_subset (h i hi) (h j hj))]
    apply Finset.sum_congr rfl
    intro X _
    by_cases a : E i ⊆ X <;> by_cases d : E j ⊆ X <;>
      simp [u,Finset.union_subset_iff,a,d,mul_comm]
  simp only [Finset.sum_filter]
  change (∑ X ∈ A, (b - ∑ i ∈ L, u X i)^2) = _
  simp only [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [←Finset.mul_sum,s1,s2,Finset.sum_const,nsmul_eq_mul]
  simp only [A,Finset.card_powersetCard]
