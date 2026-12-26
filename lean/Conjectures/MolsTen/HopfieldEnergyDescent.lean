import Mathlib

theorem Conjectures.MolsTen.HopfieldEnergyDescent : ∀ (n : ℕ) (w : Fin n → Fin n → ℝ) (s : Fin n → ℝ) (i : Fin n), (∀ j k, w j k = w k j) → (∀ j, w j j = 0) → s i * (∑ j, w i j * s j) ≤ 0 → -(1 / 2) * ∑ j, ∑ k, w j k * (Function.update s i (-s i)) j * (Function.update s i (-s i)) k ≤ -(1 / 2) * ∑ j, ∑ k, w j k * s j * s k := by
  intro n w s i hsymm hdiag hfield
  set B : ℝ := ∑ k ∈ Finset.univ.erase i, w i k * s k with hB
  set A : ℝ := ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, w j k * s j * s k with hA
  have hfieldB : ∑ j, w i j * s j = B := by
    rw [← Finset.add_sum_erase Finset.univ (fun j => w i j * s j) (Finset.mem_univ i)]
    simp [hdiag i, hB]
  have htot : ∀ u : Fin n → ℝ, (∀ j ≠ i, u j = s j) →
      ∑ j, ∑ k, w j k * u j * u k = A + 2 * (u i) * B := by
    intro u hu
    have hi : ∑ k, w i k * u i * u k = u i * B := by
      rw [← Finset.add_sum_erase Finset.univ (fun k => w i k * u i * u k) (Finset.mem_univ i)]
      have herase : ∑ k ∈ Finset.univ.erase i, w i k * u i * u k = u i * B := by
        rw [hB, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun k hk => by
          rw [hu k (Finset.mem_erase.mp hk).1]; ring)
      rw [herase]
      simp [hdiag i]
    have hrest : ∑ j ∈ Finset.univ.erase i, ∑ k, w j k * u j * u k = A + u i * B := by
      have hstep : ∀ j ∈ Finset.univ.erase i, ∑ k, w j k * u j * u k =
          w j i * s j * u i + ∑ k ∈ Finset.univ.erase i, w j k * s j * s k := by
        intro j hj
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        rw [← Finset.add_sum_erase Finset.univ (fun k => w j k * u j * u k) (Finset.mem_univ i),
          hu j hji]
        congr 1
        exact Finset.sum_congr rfl (fun k hk => by
          rw [hu k (Finset.mem_erase.mp hk).1])
      have hfirst : ∑ j ∈ Finset.univ.erase i, w j i * s j * u i = u i * B := by
        rw [hB, Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by
          rw [hsymm j i]; ring)
      rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, ← hA, hfirst]
      ring
    rw [← Finset.add_sum_erase Finset.univ (fun j => ∑ k, w j k * u j * u k)
      (Finset.mem_univ i), hi, hrest]
    ring
  have hs_tot := htot s (fun j _ => rfl)
  have ht_tot := htot (Function.update s i (-s i)) (fun j hj => Function.update_of_ne hj _ _)
  have hti : Function.update s i (-s i) i = -s i := Function.update_self i _ _
  rw [hti] at ht_tot
  rw [hfieldB] at hfield
  rw [hs_tot, ht_tot]
  linarith [hfield]
