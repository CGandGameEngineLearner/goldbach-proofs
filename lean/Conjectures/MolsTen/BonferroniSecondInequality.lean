import Mathlib

theorem Conjectures.MolsTen.BonferroniSecondInequality : ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [DecidableEq α] (A : ι → Finset α), 2 * (∑ i, (A i).card : ℤ) - ∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ) ≤ 2 * ((Finset.univ.biUnion A).card : ℤ) := by
  intro ι α _ _ _ A
  classical
  set U : Finset α := Finset.univ.biUnion A with hU
  set ind : α → ι → ℤ := fun x i => if x ∈ A i then 1 else 0 with hind
  have hcard : ∀ i, ((A i).card : ℤ) = ∑ x ∈ U, ind x i := by
    intro i
    have hsub : A i ⊆ U := by
      intro x hx
      rw [hU, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hx⟩
    rw [hind]
    simp only
    rw [← Finset.sum_filter]
    have hfilter : U.filter (fun x => x ∈ A i) = A i := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hsub h, h⟩
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard_inter : ∀ i j, ((A i ∩ A j).card : ℤ) = ∑ x ∈ U, ind x i * ind x j := by
    intro i j
    have hsub : A i ∩ A j ⊆ U := by
      intro x hx
      rw [Finset.mem_inter] at hx
      rw [hU, Finset.mem_biUnion]
      exact ⟨i, Finset.mem_univ i, hx.1⟩
    have heq : ∀ x ∈ U, ind x i * ind x j = if x ∈ A i ∩ A j then 1 else 0 := by
      intro x _
      rw [hind]
      simp only
      by_cases hi : x ∈ A i <;> by_cases hj : x ∈ A j <;> simp [hi, hj]
    rw [Finset.sum_congr rfl heq, ← Finset.sum_filter]
    have hfilter : U.filter (fun x => x ∈ A i ∩ A j) = A i ∩ A j := by
      ext x
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.2
      · intro h; exact ⟨hsub h, h⟩
    rw [hfilter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hsum1 : (∑ i, (A i).card : ℤ) = ∑ x ∈ U, ∑ i, ind x i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [hcard i]
  have hsum2 : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
      = ∑ x ∈ U, ((∑ i, ind x i) * (∑ i, ind x i) - ∑ i, ind x i) := by
    have herase : ∀ i, (∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
        = ∑ j, (if j ≠ i then ∑ x ∈ U, ind x i * ind x j else 0) := by
      intro i
      rw [← Finset.sum_filter]
      have hfilter : Finset.univ.filter (fun j => ¬ j = i) = Finset.univ.erase i := by
        ext j
        simp [Finset.mem_erase, eq_comm]
      rw [hfilter]
      apply Finset.sum_congr rfl
      intro j _
      rw [hcard_inter i j]
    have step1 : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
        = ∑ x ∈ U, ∑ i, ∑ j, (if j ≠ i then ind x i * ind x j else 0) := by
      have e0 : (∑ i, ∑ j ∈ Finset.univ.erase i, ((A i ∩ A j).card : ℤ))
          = ∑ i, ∑ j, ∑ x ∈ U, (if j ≠ i then ind x i * ind x j else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [herase i]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hji : j = i <;> simp [hji]
      have e1 : (∑ i, ∑ j, ∑ x ∈ U, (if j ≠ i then ind x i * ind x j else 0))
          = ∑ i, ∑ x ∈ U, ∑ j, (if j ≠ i then ind x i * ind x j else 0) :=
        Finset.sum_congr rfl (fun i _ => Finset.sum_comm)
      have e2 : (∑ i, ∑ x ∈ U, ∑ j, (if j ≠ i then ind x i * ind x j else 0))
          = ∑ x ∈ U, ∑ i, ∑ j, (if j ≠ i then ind x i * ind x j else 0) :=
        Finset.sum_comm
      rw [e0, e1, e2]
    rw [step1]
    apply Finset.sum_congr rfl
    intro x _
    have hdiag : ∀ i, ind x i * ind x i = ind x i := by
      intro i
      rw [hind]
      simp only
      by_cases hi : x ∈ A i <;> simp [hi]
    have hprod : (∑ i, ind x i) * (∑ i, ind x i)
        = (∑ i, ∑ j, (if j ≠ i then ind x i * ind x j else 0)) + ∑ i, ind x i := by
      rw [Finset.sum_mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hsplit : (∑ j, ind x i * ind x j)
          = (∑ j, (if j ≠ i then ind x i * ind x j else 0)) + ind x i := by
        have h := Finset.sum_erase_add Finset.univ (fun j => ind x i * ind x j) (Finset.mem_univ i)
        rw [hdiag i] at h
        have herase2 : (∑ j ∈ Finset.univ.erase i, ind x i * ind x j)
            = ∑ j, (if j ≠ i then ind x i * ind x j else 0) := by
          rw [← Finset.sum_filter]
          have hfilter : Finset.univ.filter (fun j => ¬ j = i) = Finset.univ.erase i := by
            ext j
            simp [Finset.mem_erase, eq_comm]
          rw [hfilter]
        rw [herase2] at h
        linarith [h]
      exact hsplit
    linarith [hprod]
  have hUcard : (U.card : ℤ) = ∑ x ∈ U, (1 : ℤ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum1, hsum2, hUcard, Finset.mul_sum, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x hx
  set m : ℤ := ∑ i, ind x i with hm
  have hm1 : 1 ≤ m := by
    rw [hU, Finset.mem_biUnion] at hx
    obtain ⟨i, _, hi⟩ := hx
    have hterm : ind x i = 1 := by
      rw [hind]
      simp only
      rw [if_pos hi]
    have hle : ind x i ≤ m := by
      apply Finset.single_le_sum (fun j _ => by
        rw [hind]
        simp only
        split <;> norm_num) (Finset.mem_univ i)
    rw [hterm] at hle
    exact hle
  have hnonneg : 0 ≤ (m - 1) * (m - 2) := by
    rcases eq_or_lt_of_le hm1 with h | h
    · have : m = 1 := h.symm
      rw [this]
      norm_num
    · have h2 : 2 ≤ m := h
      exact mul_nonneg (by linarith) (by linarith)
  nlinarith [hnonneg]
