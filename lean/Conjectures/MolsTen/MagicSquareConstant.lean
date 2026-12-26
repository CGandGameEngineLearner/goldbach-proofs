import Mathlib

theorem Conjectures.MolsTen.MagicSquareConstant : ∀ (n : ℕ) (L : Fin n → Fin n → ℕ) (s : ℕ), 0 < n → (∀ i : Fin n, ∑ j : Fin n, L i j = s) → (∀ p q : Fin n × Fin n, L p.1 p.2 = L q.1 q.2 → p = q) → (∀ v : ℕ, 1 ≤ v → v ≤ n * n → ∃ p : Fin n × Fin n, L p.1 p.2 = v) → (∀ i j : Fin n, 1 ≤ L i j ∧ L i j ≤ n * n) → 2 * s = n * (n * n + 1) := by
  intro n L s hn hrow hinj hsurj hrange
  classical
  have htotal1 : ∑ p : Fin n × Fin n, L p.1 p.2 = n * s := by
    rw [Fintype.sum_prod_type]
    simp [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have himage : Finset.univ.image (fun p : Fin n × Fin n => L p.1 p.2)
      = Finset.Icc 1 (n * n) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
    constructor
    · rintro ⟨p, hp⟩
      rw [← hp]
      exact hrange p.1 p.2
    · rintro ⟨h1, h2⟩
      exact hsurj v h1 h2
  have htotal2 : ∑ p : Fin n × Fin n, L p.1 p.2
      = ∑ v ∈ Finset.Icc 1 (n * n), v := by
    rw [← himage, Finset.sum_image]
    intro p _ q _ h
    exact hinj p q h
  have hgauss : 2 * ∑ v ∈ Finset.Icc 1 (n * n), v = (n * n) * (n * n + 1) := by
    have h := Finset.sum_range_id_mul_two (n * n + 1)
    have hset : Finset.range (n * n + 1) = insert 0 (Finset.Icc 1 (n * n)) := by
      ext v
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hIcc : ∑ v ∈ Finset.range (n * n + 1), v
        = ∑ v ∈ Finset.Icc 1 (n * n), v := by
      rw [hset, Finset.sum_insert (by simp)]
      simp
    rw [← hIcc]
    calc 2 * ∑ v ∈ Finset.range (n * n + 1), v
        = (∑ v ∈ Finset.range (n * n + 1), v) * 2 := by ring
      _ = (n * n + 1) * (n * n) := by simpa using h
      _ = (n * n) * (n * n + 1) := by ring
  have hkey : n * (2 * s) = n * (n * (n * n + 1)) := by
    have h1 : 2 * (n * s) = (n * n) * (n * n + 1) := by
      rw [← htotal1, htotal2]; exact hgauss
    nlinarith [h1]
  exact Nat.eq_of_mul_eq_mul_left hn hkey
