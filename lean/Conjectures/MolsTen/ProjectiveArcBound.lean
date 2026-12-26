import Mathlib

theorem Conjectures.MolsTen.ProjectiveArcBound : ∀ (α : Type) [Fintype α] [DecidableEq α] (lines : Finset (Finset α)) (A : Finset α) (p : α) (q : ℕ), p ∈ A → (lines.filter (fun ℓ : Finset α => p ∈ ℓ)).card = q + 1 → (∀ x ∈ A, x ≠ p → ∃ ℓ ∈ lines, p ∈ ℓ ∧ x ∈ ℓ) → (∀ ℓ ∈ lines, (A ∩ ℓ).card ≤ 2) → A.card ≤ q + 2 := by
  intro α _ _ lines A p q hpA hlines hjoin harc
  classical
  have hex : ∀ x ∈ A.erase p, ∃ ℓ : Finset α,
      ℓ ∈ lines.filter (fun ℓ : Finset α => p ∈ ℓ) ∧ x ∈ ℓ := by
    intro x hx
    rw [Finset.mem_erase] at hx
    obtain ⟨ℓ, hℓ, hpℓ, hxℓ⟩ := hjoin x hx.2 hx.1
    exact ⟨ℓ, Finset.mem_filter.mpr ⟨hℓ, hpℓ⟩, hxℓ⟩
  choose! f hf using hex
  have hcardle : (A.erase p).card ≤ q + 1 := by
    rw [← hlines]
    apply Finset.card_le_card_of_injOn f
    · intro x hx
      exact (hf x hx).1
    · intro x hx y hy hxy
      by_contra hne
      have hxA : x ∈ A := (Finset.mem_erase.mp hx).2
      have hyA : y ∈ A := (Finset.mem_erase.mp hy).2
      have hxp : x ≠ p := (Finset.mem_erase.mp hx).1
      have hyp : y ≠ p := (Finset.mem_erase.mp hy).1
      have hℓlines : f x ∈ lines := (Finset.mem_filter.mp (hf x hx).1).1
      have hpℓ : p ∈ f x := (Finset.mem_filter.mp (hf x hx).1).2
      have hxℓ : x ∈ f x := (hf x hx).2
      have hyℓ : y ∈ f x := hxy ▸ (hf y hy).2
      have hsub : ({p, x, y} : Finset α) ⊆ A ∩ f x := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [Finset.mem_inter]
        rcases hz with rfl | rfl | rfl
        · exact ⟨hpA, hpℓ⟩
        · exact ⟨hxA, hxℓ⟩
        · exact ⟨hyA, hyℓ⟩
      have h3 : ({p, x, y} : Finset α).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hne]
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hxp h.symm, fun h => hyp h.symm⟩
      have hle := Finset.card_le_card hsub
      rw [h3] at hle
      have := harc (f x) hℓlines
      omega
  rw [Finset.card_erase_of_mem hpA] at hcardle
  have hApos : 1 ≤ A.card := Finset.card_pos.mpr ⟨p, hpA⟩
  omega
