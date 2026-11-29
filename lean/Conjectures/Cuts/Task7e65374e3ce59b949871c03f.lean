import Mathlib

namespace Conjectures.Cuts.Task7e65374e3ce59b949871c03f_aux

private lemma card_fiber_sum {α : Type*} (s : Finset α) {n : ℕ} (g : α → Fin n) :
    ∑ c : Fin n, (s.filter (fun i => g i = c)).card = s.card := by
  classical
  calc ∑ c : Fin n, (s.filter (fun i => g i = c)).card
      = ∑ c : Fin n, ∑ i ∈ s, if g i = c then (1 : ℕ) else 0 := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.card_filter]
    _ = ∑ i ∈ s, ∑ c : Fin n, if g i = c then (1 : ℕ) else 0 := by
        rw [Finset.sum_comm]
    _ = ∑ _i ∈ s, (1 : ℕ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp
    _ = s.card := by simp

private lemma exists_big_fiber {α : Type*} (s : Finset α) {n : ℕ} (hn : 0 < n)
    (g : α → Fin n) :
    ∃ c : Fin n, s.card ≤ n * (s.filter (fun i => g i = c)).card := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    exact ⟨⟨0, Nat.zero_lt_succ m⟩, Finset.mem_univ _⟩
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun c => (s.filter (fun i => g i = c)).card) hne
  refine ⟨c, ?_⟩
  have hsum := card_fiber_sum s g
  calc s.card = ∑ c' : Fin n, (s.filter (fun i => g i = c')).card := hsum.symm
    _ ≤ ∑ _c' : Fin n, (s.filter (fun i => g i = c)).card := by
        refine Finset.sum_le_sum fun c' _ => hc c' (Finset.mem_univ c')
    _ = n * (s.filter (fun i => g i = c)).card := by
        simp [Finset.card_univ, Fintype.card_fin]

/-- On a rectangle `A ×ˢ J` whose columns all carry the value `v` of the row pattern `f i`,
the number of entries of `M` differing from `v` is small. -/
private lemma rect_bound {x1 x2 x4 : ℕ} (M : Matrix (Fin x1) (Fin x2) ℝ)
    (A : Finset (Fin x1)) (J : Finset (Fin x2)) (x7 : Finset (Fin x2))
    (v : ℝ) (f : Fin x1 → Fin x2 → ℝ)
    (hval : ∀ i ∈ A, ∀ j ∈ J, f i j = v)
    (hrow : ∀ i ∈ A, 2 * x4 * (x7.filter (fun j => M i j ≠ f i j)).card ≤ x7.card)
    (hJ : J ⊆ x7)
    (hsize : x7.card ≤ J.card * 2) :
    x4 * ((A.product J).filter (fun p => M p.1 p.2 ≠ v)).card ≤ A.card * J.card := by
  classical
  have hE : ((A.product J).filter (fun p => M p.1 p.2 ≠ v)).card =
      ∑ i ∈ A, (J.filter (fun j => M i j ≠ v)).card := by
    rw [Finset.card_filter, Finset.product_eq_sprod, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.card_filter]
  have hsub : ∀ i ∈ A, (J.filter (fun j => M i j ≠ v)) ⊆
      x7.filter (fun j => M i j ≠ f i j) := by
    intro i hi j hj
    simp only [Finset.mem_filter] at hj ⊢
    refine ⟨hJ hj.1, ?_⟩
    rw [hval i hi j hj.1]
    exact hj.2
  have key : 2 * (x4 * ((A.product J).filter (fun p => M p.1 p.2 ≠ v)).card) ≤
      2 * (A.card * J.card) := by
    rw [hE]
    calc 2 * (x4 * ∑ i ∈ A, (J.filter (fun j => M i j ≠ v)).card)
        = ∑ i ∈ A, 2 * (x4 * (J.filter (fun j => M i j ≠ v)).card) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ i ∈ A, 2 * x4 * (x7.filter (fun j => M i j ≠ f i j)).card := by
          refine Finset.sum_le_sum fun i hi => ?_
          have h := Nat.mul_le_mul_left x4 (Finset.card_le_card (hsub i hi))
          simpa [mul_assoc] using Nat.mul_le_mul_left 2 h
      _ ≤ ∑ _i ∈ A, x7.card := Finset.sum_le_sum fun i hi => hrow i hi
      _ = A.card * x7.card := by simp [Finset.sum_const]
      _ ≤ A.card * (J.card * 2) := Nat.mul_le_mul_left _ hsize
      _ = 2 * (A.card * J.card) := by ring
  exact Nat.le_of_mul_le_mul_left key (by norm_num)

end Conjectures.Cuts.Task7e65374e3ce59b949871c03f_aux

theorem Conjectures.Cuts.Task7e65374e3ce59b949871c03f :
    ∀ (x1 x2 x3 x4 : ℕ) (x5 : Matrix (Fin x1) (Fin x2) ℝ) (x6 : Finset (Fin x1))
      (x7 : Finset (Fin x2)) (x8 : Fin x3 → Fin x2 → ℝ) (x9 : Fin x1 → Fin x3),
      (0 : ℕ) < x3 →
      (∀ (x11 : Fin x3), ∀ x12 ∈ x7, x8 x11 x12 = (0 : ℝ) ∨ x8 x11 x12 = (1 : ℝ)) →
      (∀ x12 ∈ x6, (2 : ℕ) * x4 * {x14 ∈ x7 | x5 x12 x14 ≠ x8 (x9 x12) x14}.card ≤ x7.card) →
      ∃ (x13 : Finset (Fin x1)) (x14 : Finset (Fin x2)) (x15 : ℝ),
        x13 ⊆ x6 ∧ x14 ⊆ x7 ∧ (x15 = (0 : ℝ) ∨ x15 = (1 : ℝ)) ∧
        x4 * {x16 ∈ x13.product x14 | x5 x16.1 x16.2 ≠ x15}.card ≤ x13.card * x14.card ∧
        x6.card * x7.card ≤ (2 : ℕ) * x3 * (x13.card * x14.card) := by
  intro x1 x2 x3 x4 x5 x6 x7 x8 x9 hx3 hbin hrow
  classical
  by_cases h6 : x6.Nonempty
  · by_cases h7 : x7.Nonempty
    · obtain ⟨c, hc⟩ := Conjectures.Cuts.Task7e65374e3ce59b949871c03f_aux.exists_big_fiber
        x6 hx3 x9
      set A := x6.filter (fun i => x9 i = c)
      set J0 := x7.filter (fun j => x8 c j = 0)
      set J1 := x7.filter (fun j => x8 c j = 1)
      have hA : A = x6.filter (fun i => x9 i = c) := rfl
      have hJ0 : J0 = x7.filter (fun j => x8 c j = 0) := rfl
      have hJ1 : J1 = x7.filter (fun j => x8 c j = 1) := rfl
      have hsplit : x7 = J0 ∪ J1 := by
        ext j
        simp only [Finset.mem_union, hJ0, hJ1, Finset.mem_filter]
        constructor
        · intro hj
          rcases hbin c j hj with h | h
          · exact Or.inl ⟨hj, h⟩
          · exact Or.inr ⟨hj, h⟩
        · rintro (⟨hj, _⟩ | ⟨hj, _⟩)
          · exact hj
          · exact hj
      have hdisj : Disjoint J0 J1 := by
        rw [Finset.disjoint_left]
        intro j hj0 hj1
        simp only [hJ0, hJ1, Finset.mem_filter] at hj0 hj1
        linarith [hj0.2, hj1.2]
      have hcard7 : x7.card = J0.card + J1.card := by
        rw [hsplit, Finset.card_union_of_disjoint hdisj]
      have hAsub : A ⊆ x6 := by rw [hA]; exact Finset.filter_subset _ _
      have hJ0sub : J0 ⊆ x7 := by rw [hJ0]; exact Finset.filter_subset _ _
      have hJ1sub : J1 ⊆ x7 := by rw [hJ1]; exact Finset.filter_subset _ _
      have hval0 : ∀ i ∈ A, ∀ j ∈ J0, x8 (x9 i) j = 0 := by
        intro i hi j hj
        rw [hA] at hi
        rw [hJ0] at hj
        simp only [Finset.mem_filter] at hi hj
        rw [hi.2, hj.2]
      have hval1 : ∀ i ∈ A, ∀ j ∈ J1, x8 (x9 i) j = 1 := by
        intro i hi j hj
        rw [hA] at hi
        rw [hJ1] at hj
        simp only [Finset.mem_filter] at hi hj
        rw [hi.2, hj.2]
      have hrowA : ∀ i ∈ A, 2 * x4 * (x7.filter (fun j => x5 i j ≠ x8 (x9 i) j)).card ≤
          x7.card := by
        intro i hi
        exact hrow i (hAsub hi)
      by_cases hle : J1.card ≤ J0.card
      · refine ⟨A, J0, 0, hAsub, hJ0sub, Or.inl rfl, ?_, ?_⟩
        · exact Conjectures.Cuts.Task7e65374e3ce59b949871c03f_aux.rect_bound
            x5 A J0 x7 0 (fun i j => x8 (x9 i) j) hval0 hrowA hJ0sub (by omega)
        · calc x6.card * x7.card ≤ (x3 * A.card) * (J0.card * 2) :=
              Nat.mul_le_mul hc (by omega)
            _ = 2 * x3 * (A.card * J0.card) := by ring
      · refine ⟨A, J1, 1, hAsub, hJ1sub, Or.inr rfl, ?_, ?_⟩
        · exact Conjectures.Cuts.Task7e65374e3ce59b949871c03f_aux.rect_bound
            x5 A J1 x7 1 (fun i j => x8 (x9 i) j) hval1 hrowA hJ1sub (by omega)
        · calc x6.card * x7.card ≤ (x3 * A.card) * (J1.card * 2) :=
              Nat.mul_le_mul hc (by omega)
            _ = 2 * x3 * (A.card * J1.card) := by ring
    · have h7e : x7 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h7
      refine ⟨∅, ∅, 0, by simp, by simp, Or.inl rfl, ?_, ?_⟩
      · simp
      · simp [h7e]
  · have h6e : x6 = ∅ := Finset.not_nonempty_iff_eq_empty.mp h6
    refine ⟨∅, ∅, 0, by simp, by simp, Or.inl rfl, ?_, ?_⟩
    · simp
    · simp [h6e]
