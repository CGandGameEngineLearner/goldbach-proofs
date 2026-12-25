import Mathlib

theorem Conjectures.MolsTen.CompleteMappingSumZero : (∀ (G : Type) [AddCommGroup G] [Fintype G] (φ : G → G), (∀ r₁ r₂ : G, φ r₁ = φ r₂ → r₁ = r₂) → (∀ r₁ r₂ : G, φ r₁ - r₁ = φ r₂ - r₂ → r₁ = r₂) → ∑ r : G, r = 0) := by
  classical
  intro G _ _ φ hφ hd
  let g : G → G := fun r => φ r - r
  have hinj : Function.Injective φ := fun _ _ h => hφ _ _ h
  have ginj : Function.Injective g := fun _ _ h => hd _ _ h
  let e := Equiv.ofBijective φ ⟨hinj, Finite.surjective_of_injective hinj⟩
  let e' := Equiv.ofBijective g ⟨ginj, Finite.surjective_of_injective ginj⟩
  have hp : (∑ r : G, φ r) = ∑ r : G, r :=
    Equiv.sum_comp e (fun r => r)
  have hg : (∑ r : G, (φ r - r)) = ∑ r : G, r :=
    Equiv.sum_comp e' (fun r => r)
  rw [Finset.sum_sub_distrib, hp, sub_self] at hg
  exact hg.symm
