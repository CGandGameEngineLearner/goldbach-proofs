import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.B_043

namespace BaysBundleBridge

theorem main_result :
    ∀ n : ℕ, 0 < n → let P := (Fin n → ℂ) × (Fin n → ℂ)
    let χ := fun (u : Fin n → ℤ) (y : Fin n → ℂ) => ∏ i, y i ^ u i
    ∀ V : Set P, let R := Algebra.adjoin ℂ (Set.range (fun i : Fin n => fun p : V => p.val.1 i) ∪ Set.range (fun i : Fin n => fun p : V => p.val.2 i) ∪ Set.range (fun u : Fin n → ℤ => fun p : V => χ u p.val.2))
    V.Nonempty → (∀ f g : V → ℂ, f ∈ R → g ∈ R → f ≠ 0 → g ≠ 0 → f*g ≠ 0) →
    (∀ u : Fin n → ℤ, u ≠ 0 → ∀ c : ℂ, ∃ p : V, χ u p.val.2 ≠ c) →
    (∀ f : Option (Fin n) → V → ℂ, (∀ i, f i ∈ R) → ¬ AlgebraicIndependent ℂ f) →
    ∀ Λ : AddSubgroup (Fin n → ℂ), Λ.FG → (∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) →
    ∃ f : V → ℂ, f ∈ R ∧ f ≠ 0 ∧ ∀ x ∈ Λ, ∀ h : (x, fun i => Complex.exp (x i)) ∈ V, f ⟨_,h⟩ = 0 := by
  intro n hn
  dsimp only
  intro V
  intro hir1 hir2 hfree hd Λ hfg halg
  have hir : Q475.Irred V := ⟨hir1, hir2⟩
  have hfree' : Q475.MultFree V := hfree
  have hd' : Q475.DimLE V n := hd
  have hnd := Q475.dagger_unconditional hn V hir hfree' hd' Λ hfg halg
  unfold Q475.DenseGraph at hnd
  push_neg at hnd
  obtain ⟨f, hfR, hfne, hf⟩ := hnd
  refine ⟨f, hfR, hfne, ?_⟩
  intro x hx hmem
  exact hf x hx hmem

end BaysBundleBridge
