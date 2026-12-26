import Mathlib

theorem Conjectures.MolsTen.MantelTriangleFreeBound : ∀ (n : ℕ) (adj : Fin n → Fin n → Bool), (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) → (∀ u v w, adj u v = true → adj v w = true → adj u w = true → False) → 2 * ∑ v, (Finset.univ.filter (fun w => adj v w = true)).card ≤ n ^ 2 := by
  intro n adj _hdiag hsymm htri
  classical
  set d : Fin n → ℝ := fun v => ((Finset.univ.filter (fun w => adj v w = true)).card : ℝ) with hd
  have hdeg : ∀ u v, adj u v = true → d u + d v ≤ (n : ℝ) := by
    intro u v huv
    have hdisj : Disjoint (Finset.univ.filter (fun w => adj u w = true))
        (Finset.univ.filter (fun w => adj v w = true)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw1 hw2
      exact htri u v w huv hw2 hw1
    have hle : (Finset.univ.filter (fun w => adj u w = true)).card
        + (Finset.univ.filter (fun w => adj v w = true)).card ≤ n := by
      calc (Finset.univ.filter (fun w => adj u w = true)).card
            + (Finset.univ.filter (fun w => adj v w = true)).card
          = ((Finset.univ.filter (fun w => adj u w = true))
              ∪ (Finset.univ.filter (fun w => adj v w = true))).card :=
            (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ Finset.univ.card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    simp only [hd]
    exact_mod_cast hle
  have hswap : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), d w
      = ∑ v, (d v) ^ 2 := by
    have h1 : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), d w
        = ∑ v, ∑ w, (if adj v w = true then d w else 0) := by
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_filter]
    have h2 : ∑ w, ∑ v, (if adj v w = true then d w else 0)
        = ∑ w, (d w) ^ 2 := by
      apply Finset.sum_congr rfl
      intro w _
      rw [← Finset.sum_filter]
      rw [Finset.sum_const, nsmul_eq_mul]
      have hcard : (Finset.univ.filter (fun v => adj v w = true)).card
          = (Finset.univ.filter (fun v => adj w v = true)).card := by
        congr 1
        apply Finset.filter_congr
        intro v _
        rw [hsymm v w]
      rw [hcard]
      simp [hd, pow_two]
    rw [h1, Finset.sum_comm]
    exact h2
  have hkey : 2 * ∑ v, (d v) ^ 2 ≤ (n : ℝ) * ∑ v, d v := by
    have hsum : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), (d v + d w)
        ≤ ∑ v, ∑ _w ∈ Finset.univ.filter (fun w => adj v w = true), (n : ℝ) := by
      apply Finset.sum_le_sum
      intro v _
      apply Finset.sum_le_sum
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      exact hdeg v w hw
    have hL : ∑ v, ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), (d v + d w)
        = 2 * ∑ v, (d v) ^ 2 := by
      have hexpand : ∀ v : Fin n,
          ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), (d v + d w)
            = (d v) ^ 2 + ∑ w ∈ Finset.univ.filter (fun w => adj v w = true), d w := by
        intro v
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        simp [hd, sq]
      rw [Finset.sum_congr rfl (fun v _ => hexpand v), Finset.sum_add_distrib, hswap]
      ring
    have hR : ∑ v, ∑ _w ∈ Finset.univ.filter (fun w => adj v w = true), (n : ℝ)
        = (n : ℝ) * ∑ v, d v := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      rw [Finset.sum_const, nsmul_eq_mul]
      simp [hd, mul_comm]
    rw [hL, hR] at hsum
    exact hsum
  have hcauchy : (∑ v, d v) ^ 2 ≤ (n : ℝ) * ∑ v, (d v) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ)) d
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h
    exact h
  have hDnn : 0 ≤ ∑ v, d v := by
    apply Finset.sum_nonneg
    intro v _
    simp [hd]
  have hreal : 2 * ∑ v, d v ≤ (n : ℝ) ^ 2 := by
    by_cases hD : ∑ v, d v = 0
    · rw [hD]
      nlinarith [sq_nonneg (n : ℝ)]
    · have hDpos : 0 < ∑ v, d v := lt_of_le_of_ne hDnn (Ne.symm hD)
      have step1 : 2 * (∑ v, d v) ^ 2 ≤ (n : ℝ) * (2 * ∑ v, (d v) ^ 2) := by
        linarith [hcauchy]
      have step2 : (n : ℝ) * (2 * ∑ v, (d v) ^ 2) ≤ (n : ℝ) * ((n : ℝ) * ∑ v, d v) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
      have step3 : (∑ v, d v) * (2 * ∑ v, d v) ≤ (∑ v, d v) * (n : ℝ) ^ 2 := by
        nlinarith [step1, step2]
      exact le_of_mul_le_mul_left step3 hDpos
  have hcast : ((2 * ∑ v, (Finset.univ.filter (fun w => adj v w = true)).card : ℕ) : ℝ)
      ≤ ((n ^ 2 : ℕ) : ℝ) := by
    push_cast
    simp only [hd] at hreal
    push_cast at hreal
    linarith [hreal]
  exact_mod_cast hcast
