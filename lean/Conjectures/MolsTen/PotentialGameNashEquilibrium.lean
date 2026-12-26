import Mathlib

theorem Conjectures.MolsTen.PotentialGameNashEquilibrium : ∀ (n m : ℕ), 0 < m → ∀ (u : Fin n → (Fin n → Fin m) → ℝ) (Φ : (Fin n → Fin m) → ℝ), (∀ (i : Fin n) (p : Fin n → Fin m) (a : Fin m), u i (Function.update p i a) - u i p = Φ (Function.update p i a) - Φ p) → ∃ p : Fin n → Fin m, ∀ (i : Fin n) (a : Fin m), u i (Function.update p i a) ≤ u i p := by
  intro n m hm u Φ hpot
  obtain ⟨p, -, hmax⟩ := Finset.exists_max_image Finset.univ Φ
    ⟨fun _ => ⟨0, hm⟩, Finset.mem_univ _⟩
  exact ⟨p, fun i a => by
    have h := hmax (Function.update p i a) (Finset.mem_univ _)
    have h2 := hpot i p a
    linarith⟩
