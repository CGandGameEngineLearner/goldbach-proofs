import Mathlib

theorem Conjectures.MolsTen.CodeShorteningDistance : ∀ (α : Type) [DecidableEq α] (n d : ℕ) (C : Finset (Fin n → α)), (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i => x i ≠ y i)).card) → ∀ (i₀ : Fin n) (a : α), ∀ u ∈ (C.filter (fun x => x i₀ = a)).image (fun (x : Fin n → α) (i : {i // i ≠ i₀}) => x i.val), ∀ v ∈ (C.filter (fun x => x i₀ = a)).image (fun (x : Fin n → α) (i : {i // i ≠ i₀}) => x i.val), u ≠ v → d ≤ (Finset.univ.filter (fun i : {i // i ≠ i₀} => u i ≠ v i)).card := by
  intro α _ n d C hdist i₀ a u hu v hv huv
  classical
  simp only [Finset.mem_image, Finset.mem_filter] at hu hv
  obtain ⟨x, ⟨hxC, hxi⟩, rfl⟩ := hu
  obtain ⟨y, ⟨hyC, hyi⟩, rfl⟩ := hv
  have hxy : x ≠ y := by
    intro h
    apply huv
    rw [h]
  have hcard : (Finset.univ.filter (fun i : {i // i ≠ i₀} => x i.val ≠ y i.val)).card
      = (Finset.univ.filter (fun i => x i ≠ y i)).card := by
    apply Finset.card_bij (fun i _ => i.val)
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · intro i _ j _ h
      exact Subtype.ext h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      have hj0 : j ≠ i₀ := by
        intro h
        apply hj
        rw [h, hxi, hyi]
      exact ⟨⟨j, hj0⟩, by simp [hj], rfl⟩
  rw [hcard]
  exact hdist x hxC y hyC hxy
