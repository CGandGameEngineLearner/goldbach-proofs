import Conjectures.LanglandsBridges.Assembly.WhittakerTest
import Conjectures.LanglandsBridges.BridgeV1ChamberAnnihilatorToAutomorphicQuotient

namespace LiuCuspLink
open MeasureTheory AdjointSatake LiuAssembly
noncomputable section
variable {I X : Type}

def evaluate (f : X → ℂ) : (X →₀ ℂ) →ₗ[ℂ] ℂ := Finsupp.linearCombination ℂ f

theorem momentsToEigen [Module (MvPolynomial I ℂ) (X →₀ ℂ)]
    [IsScalarTower ℂ (MvPolynomial I ℂ) (X →₀ ℂ)] [Module.Finite (MvPolynomial I ℂ) (X →₀ ℂ)]
    (c : I → ℂ) (f : X → ℂ) (b : X →₀ ℂ) (ne : evaluate f b ≠ 0)
    (mom : ∀ p : MvPolynomial I ℂ, evaluate f (p • b) = MvPolynomial.aeval c p * evaluate f b) :
    ∃ h : X → ℂ, h ≠ 0 ∧ ∀ i x,
      evaluate h ((MvPolynomial.X i : MvPolynomial I ℂ) • Finsupp.single x 1) = c i * h x := by
  have ann (p : MvPolynomial I ℂ) (hp : ∀ z : X →₀ ℂ, p • z = 0) : MvPolynomial.aeval c p = 0 := by
    apply (mul_eq_zero.mp _).resolve_right ne
    rw [← mom,hp,map_zero]
  obtain ⟨l,nl,eq⟩ := ca_nak c ann
  let h := fun x => l (Finsupp.single x 1)
  have repr : evaluate h = l := by
    ext x
    change evaluate h (Finsupp.single x 1) = l (Finsupp.single x 1)
    simp [evaluate,h]
  refine ⟨h,?_,?_⟩
  · intro hz
    apply nl
    rw [← repr,hz]
    ext x
    change evaluate (0 : X → ℂ) (Finsupp.single x 1) = 0
    simp [evaluate]
  · intro i x
    rw [repr]; exact eq i _

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ K : Subgroup G)
local instance quotientMeasurable (N : Subgroup G) : MeasurableSpace (PeriodDomain Γ N) := borel _

/-- Conditional shortcut for the nonzero Hecke eigenfunction used in Step 5
of Proposition 6.6. No Whittaker assertion is made for the output vector. -/
theorem fromWhittakerMoments [Module (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    [IsScalarTower ℂ (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    [Module.Finite (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    (ho : IsOpen (K : Set G)) (d : Period Γ) (g : G)
    (w : PeriodDomain Γ d.N → ℂ) (hw : Integrable w d.μ)
    (c : I → ℂ) (f : Orbit Γ K → ℂ)
    (T : MvPolynomial I ℂ → Module.End ℂ (Orbit Γ K → ℂ))
    (pair : ∀ p h b, evaluate (T p h) b = evaluate h (p • b))
    (ne : (∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ) ≠ 0)
    (mom : ∀ p, (∫ x, w x * T p f (periodClass Γ K d.N g x) ∂d.μ) =
      MvPolynomial.aeval c p * ∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ) :
    ∃ h : Orbit Γ K → ℂ, h ≠ 0 ∧ ∀ i, T (MvPolynomial.X i) h = c i • h := by
  obtain ⟨b,_,integral⟩ := whittakerTest Γ K ho d g w hw
  have ev (h) : (∫ x, w x * h (periodClass Γ K d.N g x) ∂d.μ) = evaluate h b := by
    simp only [integral,evaluate,Finsupp.linearCombination_apply,smul_eq_mul]
  rw [ev] at ne
  obtain ⟨h,nh,eq⟩ := momentsToEigen c f b ne (by
    intro p
    rw [← pair,← ev,← ev,mom])
  refine ⟨h,nh,?_⟩
  intro i
  funext x
  have z := eq i x
  rw [← pair] at z
  simpa [evaluate] using z

#print axioms fromWhittakerMoments
end
end LiuCuspLink
