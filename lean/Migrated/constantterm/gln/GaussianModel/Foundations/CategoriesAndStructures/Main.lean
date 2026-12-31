-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.Foundations.CategoriesAndStructures.Constants
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Code
import GaussianModel.Foundations.Limit.Main
import GaussianModel.Foundations.Sheaves.Main
import GaussianModel.Foundations.Sheaves.Reduction.Primes

namespace GaussianFoundations.Bridge
open CategoryTheory Statement Filter Topology

variable {C P : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C] {U : C} {Y Y' : Subobject U}

theorem exists_embeds_of_isConstant (τ : Twists C P) (h : IsConstant U) :
    ∃ (L : Lin) (_ : World L) (δ : PrimeDivisors L P) (n : ℕ) (φ : Subobject U → L.Sub (Fin n)), Embeds τ δ φ :=
  let ⟨L, _, δ, _, k⟩ := exists_structure_realizing_tensor_products τ; ⟨L, _, δ, exists_embeds (fun s => ⟨_, (k (0 : ℝ) s).1⟩) h⟩

theorem liouville (τ : Twists C P) (h : IsConstant U) (b : IsSubbundle Y) (b' : IsSubbundle Y') {s : Finset P} {Δ : P → ℝ} (pos : ∀ p ∈ s, 0 < Δ p) :
    ∑ p ∈ s, Δ p * (distance Y Y' - τ.distance p (Δ p) Y Y') ≤ 2 * height Y + 2 * height Y' := by
  obtain ⟨L, _, δ, n, φ, e⟩ := exists_embeds_of_isConstant τ h
  rw [← e.ht_eq b, ← e.ht_eq b']
  refine (Finset.sum_congr rfl fun p m => ?_).trans_le (_root_.GaussianFoundations.Reduction.liouville δ (fun p m => (pos p m).le) (e.bdl Y) (e.bdl Y'))
  rw [e.dist_eq, e.distAt_eq p b b' (pos p m)]

end GaussianFoundations.Bridge
