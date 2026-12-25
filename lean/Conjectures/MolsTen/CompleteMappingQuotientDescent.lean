import Mathlib



theorem Conjectures.MolsTen.CompleteMappingQuotientDescent : (∀ (G Q : Type) [Group G] [Group Q] [Fintype G] [Fintype Q] (H : Subgroup G) (π : G →* Q) (φ : G → G), (∀ q : Q, ∃ x : G, π x = q) → (∀ x y : G, π x = π y ↔ x⁻¹ * y ∈ H) → (∀ x y : G, φ x = φ y → x = y) → (∀ x y : G, φ x * x⁻¹ = φ y * y⁻¹ → x = y) → (∀ x y : G, x⁻¹ * y ∈ H → (φ x)⁻¹ * φ y ∈ H) → ∃ ψ : Q → Q, (∀ x : G, ψ (π x) = π (φ x)) ∧ (∀ a b : Q, ψ a = ψ b → a = b) ∧ (∀ a b : Q, ψ a * a⁻¹ = ψ b * b⁻¹ → a = b)) := by
  intro G Q _ _ _ _ H π φ sur ker inj diff comp
  have proj := sur
  choose s hs using proj
  let ψ := fun q => π (φ (s q))
  have eq (x : G) : ψ (π x) = π (φ x) :=
    (ker _ _).mpr (comp _ _ ((ker _ _).mp (hs _)))
  refine ⟨ψ,eq,?_,?_⟩
  · suffices Function.Surjective ψ from fun _ _ h => Finite.injective_iff_surjective.mpr this h
    intro q
    obtain ⟨y,rfl⟩ := sur q
    obtain ⟨x,rfl⟩ := Finite.surjective_of_injective (show Function.Injective φ from
      fun a b => inj a b) y
    exact ⟨π x,eq x⟩
  · suffices Function.Surjective (fun x => ψ x * x⁻¹) from
      fun _ _ h => Finite.injective_iff_surjective.mpr this h
    intro q
    obtain ⟨y,rfl⟩ := sur q
    obtain ⟨x,rfl⟩ := Finite.surjective_of_injective
      (show Function.Injective (fun a => φ a * a⁻¹) from fun a b => diff a b) y
    exact ⟨π x,by simp only [eq, map_mul, map_inv]⟩
