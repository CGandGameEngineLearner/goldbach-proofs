import LevelTrace
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A I : Type} [Group A] (Γ Ξ K L : Subgroup A) {d : ℕ} (t : Fin d → A)

theorem trace_single (hz : Ξ ≤ Subgroup.center A) (hl : L ≤ K)
    (ht : ∀ i, t i ∈ K)
    (hp : ∀ u ∈ K, ∃ p : Equiv.Perm (Fin d), ∀ i, (t (p i))⁻¹ * (u * t i) ∈ L)
    (i : I) :
    (∑ r, rightMove (t r) (Pi.single i (deltaCell Γ Ξ L 1) : I → A → ℂ)) =
      (fiberCount Γ Ξ L t : ℂ) • (Pi.single i (deltaCell Γ Ξ K 1) : I → A → ℂ) := by
  funext j g
  rw [Finset.sum_apply,Finset.sum_apply]
  let f (W : Subgroup A) : I → A → ℂ := Pi.single i (deltaCell Γ Ξ W 1)
  change (∑ r, f L j (g*t r)) = (fiberCount Γ Ξ L t : ℂ) * f K j g
  by_cases e : j = i
  · subst j
    simp only [f,Pi.single_eq_same]
    exact trace_cell Γ Ξ K L t hz hl ht hp g
  · simp [f,Pi.single_eq_of_ne e]
