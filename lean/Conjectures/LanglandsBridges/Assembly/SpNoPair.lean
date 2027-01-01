import Conjectures.LanglandsBridges.Assembly.SpBlocks
import Conjectures.LanglandsBridges.Assembly.WhittakerWords

open scoped Classical
open MeasureTheory AdjointSatake LiuAssembly MvPolynomial LiuCuspLink
namespace LiuSpBlocks
noncomputable section
variable {k H : Type} [Field k] [IsAlgClosed k] [CharZero k] [Group H] {n : ℕ}

theorem SOParam.noPair (δ : SOParam k H n) (hf : δ.finiteCent)
    (τ : Class k H) (rest : Multiset (Class k H)) :
    δ.stdRep ≠ τ ::ₘ dual τ ::ₘ rest := by
  intro eq
  have hm : τ ∈ δ.stdRep := by rw [eq]; simp
  have hc := (δ.fields hf).1 τ
  rw [eq,(δ.fields hf).2 τ hm] at hc
  simp only [Multiset.count_cons_self] at hc
  omega

variable {I G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ K : Subgroup G)
attribute [local instance] LiuCuspLink.quotientMeasurable

/-- In Case 1 the standard parameter has a trivial line. Avoid the false
no-invariants premise: a proper Levi would contribute a dual pair instead.
Boundary recognition, theta moments and finite generation remain inputs. -/
theorem noBoundaryFromWords [Module (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    [IsScalarTower ℂ (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    [Module.Finite (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    (δ : SOParam k H n) (hf : δ.finiteCent)
    (ho : IsOpen (K : Set G)) (d : Period Γ) (g : G)
    (w : PeriodDomain Γ d.N → ℂ) (hw : Integrable w d.μ)
    (c : I → ℂ) (f : Orbit Γ K → ℂ)
    (T : I → Module.End ℂ (Orbit Γ K → ℂ))
    (pair : ∀ i h b, evaluate (T i h) b = evaluate h ((X i : MvPolynomial I ℂ) • b))
    (ne : (∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ) ≠ 0)
    (mom : ∀ s : List I, (∫ x, w x * (s.map T).prod f (periodClass Γ K d.N g x) ∂d.μ) =
      (s.map c).prod * ∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ)
    {P : Type} (ct : P → (Orbit Γ K → ℂ) → G → ℂ)
    (boundary : ∀ h, (∀ i, T i h = c i • h) → (∃ p, ct p h ≠ 0) →
      ∃ τ rest, δ.stdRep = τ ::ₘ dual τ ::ₘ rest) :
    ∃ h : Orbit Γ K → ℂ, h ≠ 0 ∧ (∀ i, T i h = c i • h) ∧ (∀ p, ct p h = 0) ∧
      ∀ a ∈ K, ∀ x, leftFunction h (QuotientGroup.mk (x*a)⁻¹) = leftFunction h (QuotientGroup.mk x⁻¹) := by
  obtain ⟨h,hn,ht⟩ := fromWhittakerWords Γ K ho d g w hw c f T pair ne mom
  refine ⟨h,hn,ht,?_,fun a ha x => leftFunction_right h x a ha⟩
  intro p
  by_contra he
  obtain ⟨τ,rest,eq⟩ := boundary h ht ⟨p,he⟩
  exact δ.noPair hf τ rest eq

#print axioms noBoundaryFromWords
end
end LiuSpBlocks
