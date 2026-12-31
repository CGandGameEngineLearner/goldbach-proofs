-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import GaussianModel.QuaternionForms.Statement.Threefold
import GaussianModel.QuaternionForms.Threefold.OrdinaryLines.Gluing

noncomputable section
namespace QuaternionForms.Threefold.IsHermitian
open Walls Set Filter Topology MeasureTheory
open scoped Quaternion
set_option linter.unusedSectionVars false

variable {X κ : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [T2Space X] {H : Set (X → ENNReal)} [Boxed H] {U : Set X}
  {Γ : (φ f g : X → ℝ) → ℝ} {Δ : (φ f : X → ℝ) → ℝ} {Ω : (φ f g : X → ℝ) → ℍ} {g : X → ℝ}

theorem measure_neg {L : (X → ℝ) → ℝ} (m : IsMeasureOn L U) : IsMeasureOn (fun φ => ((-L φ : ℝ) : ℍ)) U := m.clm (algebraMapCLM ℝ ℍ ∘L (-1))

theorem measure_green (h : IsHermitian H U Γ Δ Ω) (G : SmoothOn H g U) : IsMeasureOn (fun φ => ((-Δ φ g : ℝ) : ℍ)) U :=
  measure_neg ((h.laplacian g).mono fun x m => ⟨m, G x m⟩)

theorem isAdditive (h : IsHermitian H U Γ Δ Ω) {V} (G : SmoothOn H g V) (s : V ⊆ U := by rfl) : Brackets.IsAdditive H (Ω · · g) V :=
  ⟨fun f => (h.measure f g).mono fun x m => ⟨s m.1, m.2, G x m.1⟩, fun {κ} _ φ f u t a e => by
    let σ := (Fintype.equivFin κ).symm
    rw [h.linear (h := u ∘ σ) (Φ := fun y => ∑ i, y i) ⟨t.1, t.2.trans s⟩ (fun _ => a _) (fun x m => G x (t.2 m)) (by fun_prop)
      fun x m => (e x m).mono fun y e => e.trans (σ.sum_comp (u · y)).symm, ← σ.sum_comp]
    simp [pd, (HasFDerivAt.fun_sum fun i _ => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin _ => ℝ) i _).fderiv]⟩

end QuaternionForms.Threefold.IsHermitian
