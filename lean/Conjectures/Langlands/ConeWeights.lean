import Mathlib

/-!
Correspondence with the manuscript: EDGE-Public volume 1
(01-exceptional-descent/paper.md, commit 9eae387a), item I.7 (10).
Among the four indices `0,1,2,3` delete at most one; the surviving set `S`
has `3 ≤ S.card`, and two survivors `a < b` carry weights `u, v ≥ 2/21`
with `u + v = 4/7` and `u * a + v * b = 6/7`.
-/

theorem Conjectures.Langlands.ConeWeights : (by
  classical
  exact ∀ S : Finset ℕ, S ⊆ Finset.range 4 → 3 ≤ S.card → ∃ a ∈ S, ∃ b ∈ S, a < b ∧ ∃ u v : ℚ, 2/21 ≤ u ∧ 2/21 ≤ v ∧ u+v=4/7 ∧ u*a+v*b=6/7) := by
  intro S hS hcard
  have hlt : ∀ x ∈ S, x < 4 := fun x hx => Finset.mem_range.mp (hS hx)
  have key : (0 ∈ S ∧ 2 ∈ S) ∨ (0 ∈ S ∧ 3 ∈ S) ∨ (1 ∈ S ∧ 2 ∈ S) ∨ (1 ∈ S ∧ 3 ∈ S) := by
    by_contra h
    have h02 : ¬ (0 ∈ S ∧ 2 ∈ S) := fun hc => h (Or.inl hc)
    have h03 : ¬ (0 ∈ S ∧ 3 ∈ S) := fun hc => h (Or.inr (Or.inl hc))
    have h12 : ¬ (1 ∈ S ∧ 2 ∈ S) := fun hc => h (Or.inr (Or.inr (Or.inl hc)))
    have h13 : ¬ (1 ∈ S ∧ 3 ∈ S) := fun hc => h (Or.inr (Or.inr (Or.inr hc)))
    by_cases h0 : 0 ∈ S
    · have h2 : 2 ∉ S := fun h2 => h02 ⟨h0, h2⟩
      have h3 : 3 ∉ S := fun h3 => h03 ⟨h0, h3⟩
      have hsub : S ⊆ ({0, 1} : Finset ℕ) := by
        intro x hx
        have hx4 := hlt x hx
        have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
        rcases hx' with rfl | rfl | rfl | rfl
        · simp
        · simp
        · exact absurd hx h2
        · exact absurd hx h3
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    · by_cases h1 : 1 ∈ S
      · have h2 : 2 ∉ S := fun h2 => h12 ⟨h1, h2⟩
        have h3 : 3 ∉ S := fun h3 => h13 ⟨h1, h3⟩
        have hsub : S ⊆ ({1} : Finset ℕ) := by
          intro x hx
          have hx4 := hlt x hx
          have hx0 : x ≠ 0 := fun hx0 => h0 (hx0 ▸ hx)
          have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases hx' with rfl | rfl | rfl | rfl
          · exact absurd rfl hx0
          · simp
          · exact absurd hx h2
          · exact absurd hx h3
        have hc := Finset.card_le_card hsub
        simp at hc
        omega
      · have hsub : S ⊆ ({2, 3} : Finset ℕ) := by
          intro x hx
          have hx4 := hlt x hx
          have hx0 : x ≠ 0 := fun hx0 => h0 (hx0 ▸ hx)
          have hx1 : x ≠ 1 := fun hx1 => h1 (hx1 ▸ hx)
          have hx' : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by omega
          rcases hx' with rfl | rfl | rfl | rfl
          · exact absurd rfl hx0
          · exact absurd rfl hx1
          · simp
          · simp
        have hc := Finset.card_le_card hsub
        simp at hc
        omega
  rcases key with ⟨h0, h2⟩ | ⟨h0, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h3⟩
  · exact ⟨0, h0, 2, h2, by norm_num, 1/7, 3/7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨0, h0, 3, h3, by norm_num, 2/7, 2/7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, h1, 2, h2, by norm_num, 2/7, 2/7, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨1, h1, 3, h3, by norm_num, 3/7, 1/7, by norm_num, by norm_num, by norm_num, by norm_num⟩
