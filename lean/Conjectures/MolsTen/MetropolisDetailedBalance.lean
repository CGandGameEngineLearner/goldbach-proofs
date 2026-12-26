import Mathlib

theorem Conjectures.MolsTen.MetropolisDetailedBalance : ∀ (ι : Type) (π : ι → ℝ) (q : ι → ι → ℝ), (∀ i, 0 < π i) → (∀ i j, q i j = q j i) → ∀ i j, π i * (q i j * min 1 (π j / π i)) = π j * (q j i * min 1 (π i / π j)) := by
  intro ι π q hπ hq i j
  rw [hq j i]
  have hπi : π i ≠ 0 := ne_of_gt (hπ i)
  have hπj : π j ≠ 0 := ne_of_gt (hπ j)
  rcases le_total (π j) (π i) with h | h
  · have h1 : min 1 (π j / π i) = π j / π i :=
      min_eq_right ((div_le_one (hπ i)).mpr h)
    have h2 : min 1 (π i / π j) = 1 :=
      min_eq_left (by rw [le_div_iff₀ (hπ j)]; simpa using h)
    rw [h1, h2]
    field_simp
  · have h1 : min 1 (π j / π i) = 1 :=
      min_eq_left (by rw [le_div_iff₀ (hπ i)]; simpa using h)
    have h2 : min 1 (π i / π j) = π i / π j :=
      min_eq_right ((div_le_one (hπ j)).mpr h)
    rw [h1, h2]
    field_simp
