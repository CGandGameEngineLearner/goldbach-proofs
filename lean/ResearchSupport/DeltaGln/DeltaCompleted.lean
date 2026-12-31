import ResearchSupport.DeltaGln.DeltaPL
import ResearchSupport.DeltaGln.DeltaGamma
import ResearchSupport.DeltaGln.DeltaInfinity
import ResearchSupport.DeltaGln.DeltaEulerHalf
import ResearchSupport.DeltaGln.DeltaEulerBoundary
import ResearchSupport.DeltaGln.CtrGrowth

/-!
A specialization of the pole-free part of the upstream completion statements.
All assertions about the existence of the completion are explicit hypotheses.
The analytic consequences below are proved in Lean independently of the upstream library.
-/
set_option autoImplicit false
noncomputable section
namespace GoldbachGL
open DeltaEuler DeltaGamma

/-- The standard, uncompleted Euler product with the two analytic properties used
in the prime sum. Only nonvanishing strictly right of the line is used. -/
structure RegularTwist (θ : ℕ → ℝ) (m : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d)
    (F : ℂ → ℂ) : Prop where
  euler : EulerOn θ m χ F
  holo : Differentiable ℂ F
  nonzero : ∀ z : ℂ, 1/2 < z.re → F z ≠ 0
  growth : ∀ z : ℂ, -1/2 ≤ z.re →
    ‖F z‖ ≤ Real.exp (8 * ((m:ℝ)+1)) * ((d:ℝ) * (12 * ((m:ℝ)+1) + 2) * ‖z+2‖)^(m+1)

/-- The order convention of gln, Results/Clauses/LFunctions/GrandRiemannHypothesis/Steps.lean. -/
def OrderOne (Ξ : ℂ → ℂ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℝ, ∀ s, ‖Ξ s‖ ≤ K * Real.exp (‖s‖ ^ (1 + δ))

/-- Conductors are outside the completed function. The inverse archimedean factors
are included when comparing it to the Euler product. -/
def CompletedAt (θ : ℕ → ℝ) (m : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : Prop :=
  ∃ (μ : Fin (m+1) → ℝ) (Ξ Ξ' : ℂ → ℂ) (η : ℂ),
    (∀ j, 0 ≤ μ j ∧ μ j ≤ 12 * ((m+1:ℕ):ℝ)) ∧
    Differentiable ℂ Ξ ∧ OrderOne Ξ ∧
    EulerOn θ m χ (strip Ξ μ) ∧ EulerOn θ m χ⁻¹ (strip Ξ' μ) ∧
    ‖η‖ = 1 ∧
    (∀ z, Ξ z = η * ((((d:ℝ)^(m+1) : ℝ) : ℂ) ^ (1/2 - z)) * Ξ' (1-z)) ∧
    ∀ z : ℂ, 1/2 < z.re → Ξ z ≠ 0

def CompletedFamily (θ : ℕ → ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ d : ℕ, 0 < d → ∀ χ : DirichletCharacter ℂ d,
    χ.IsPrimitive → CompletedAt θ m χ

theorem CompletedAt.regular {θ : ℕ → ℝ} {m d : ℕ} {χ : DirichletCharacter ℂ d}
    (h : CompletedAt θ m χ) (hd : 0 < d) : ∃ F, RegularTwist θ m χ F := by
  obtain ⟨μ,Ξ,Ξ',η,hμ,hΞ,ho,he,he',hη,hfe,hz⟩ := h
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hD : ((m+1:ℕ):ℝ) = (m:ℝ)+1 := by simp
  have hd₁ : (0:ℝ) < d := by linarith
  have hl (w : ℂ) := left_bound (s:=w) hd₁ hμ hη hfe (fun z hz => by
    rw [hD]
    exact euler_upper_three_halves θ m χ⁻¹ he' hz.ge)
  have hr (z : ℂ) (hz : 3/2 ≤ z.re) : ‖strip Ξ μ z‖ ≤ Real.exp (8 * ((m+1:ℕ):ℝ)) := by
    rw [hD]
    exact euler_upper_three_halves θ m χ he hz
  have hg : VerticalGrowth (strip Ξ μ) := strip_growth (μ:=μ) ho
  have hf := strip_differentiable hΞ μ
  refine ⟨strip Ξ μ,he,hf,?_,?_⟩
  · intro z hz'
    exact mul_ne_zero (hz z hz') (arch_ne_zero (fun j => (hμ j).1) (by linarith))
  · intro z hzr
    rw [← hD]
    exact from_boundaries hd' hf hg hl hr hzr

/-- A version referring directly to the mixed Γℂ and Γℝ factors of weight twelve. -/
def MixedCompletedAt (θ : ℕ → ℝ) (m : ℕ) {d : ℕ} (χ : DirichletCharacter ℂ d) : Prop :=
  ∃ (ε : ℕ) (Ξ Ξ' : ℂ → ℂ) (η : ℂ),
    ε ≤ 1 ∧ Differentiable ℂ Ξ ∧ OrderOne Ξ ∧
    EulerOn θ m χ (fun s => Ξ s * mixedArch m ε s) ∧
    EulerOn θ m χ⁻¹ (fun s => Ξ' s * mixedArch m ε s) ∧
    ‖η‖ = 1 ∧
    (∀ z, Ξ z = η * ((((d:ℝ)^(m+1) : ℝ) : ℂ) ^ (1/2 - z)) * Ξ' (1-z)) ∧
    ∀ z : ℂ, Ξ z = 0 → z.re = 1/2

theorem MixedCompletedAt.completed {θ : ℕ → ℝ} {m d : ℕ} {χ : DirichletCharacter ℂ d}
    (h : MixedCompletedAt θ m χ) : CompletedAt θ m χ := by
  obtain ⟨ε,Ξ,Ξ',η,hε,hΞ,ho,he,he',hη,hfe,hz⟩ := h
  refine ⟨shifts m ε, Ξ, Ξ', η, shifts_bounds m hε,hΞ,ho,?_,?_,hη,hfe,?_⟩
  · intro s hs
    rw [strip_shifts]
    exact he s hs
  · intro s hs
    rw [strip_shifts]
    exact he' s hs
  · exact fun z hz' hzero => hz'.ne (hz z hzero).symm

end GoldbachGL
