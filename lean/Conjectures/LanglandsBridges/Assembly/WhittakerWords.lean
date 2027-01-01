import Conjectures.LanglandsBridges.Assembly.WhittakerMoments

namespace LiuCuspLink
open MeasureTheory AdjointSatake LiuAssembly MvPolynomial
noncomputable section
variable {I : Type} {M : Type} [AddCommGroup M] [Module ℂ M]
  [Module (MvPolynomial I ℂ) M] [IsScalarTower ℂ (MvPolynomial I ℂ) M]

/-- No Noetherian hypothesis on the possibly infinite set of places. -/
theorem wordMoments (c : I → ℂ) (b : M) (l : M →ₗ[ℂ] ℂ)
    (words : ∀ s : List I, l ((s.map (X : I → MvPolynomial I ℂ)).prod • b) = (s.map c).prod * l b)
    (p : MvPolynomial I ℂ) : l (p • b) = aeval c p * l b := by
  have gen (q : MvPolynomial I ℂ) : ∀ s : List I,
      l ((q * (s.map X).prod) • b) = aeval c q * ((s.map c).prod * l b) := by
    induction q using MvPolynomial.induction_on with
    | C a =>
      intro s
      rw [mul_smul, show (C a : MvPolynomial I ℂ) = algebraMap ℂ _ a from rfl,
        IsScalarTower.algebraMap_smul, map_smul,words,AlgHom.commutes]
      rfl
    | add q t hq ht =>
      intro s
      rw [add_mul,add_smul,map_add,hq,ht,map_add,add_mul]
    | mul_X q i hq =>
      intro s
      simpa only [List.map_cons,List.prod_cons,map_mul,aeval_X,mul_assoc] using hq (i::s)
  simpa using gen p []

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (Γ K : Subgroup G)
attribute [local instance] quotientMeasurable

theorem fromWhittakerWords [Module (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    [IsScalarTower ℂ (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    [Module.Finite (MvPolynomial I ℂ) (Orbit Γ K →₀ ℂ)]
    (ho : IsOpen (K : Set G)) (d : Period Γ) (g : G)
    (w : PeriodDomain Γ d.N → ℂ) (hw : Integrable w d.μ)
    (c : I → ℂ) (f : Orbit Γ K → ℂ)
    (T : I → Module.End ℂ (Orbit Γ K → ℂ))
    (pair : ∀ i h b, evaluate (T i h) b = evaluate h ((X i : MvPolynomial I ℂ) • b))
    (ne : (∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ) ≠ 0)
    (mom : ∀ s : List I, (∫ x, w x * (s.map T).prod f (periodClass Γ K d.N g x) ∂d.μ) =
      (s.map c).prod * ∫ x, w x * f (periodClass Γ K d.N g x) ∂d.μ) :
    ∃ h : Orbit Γ K → ℂ, h ≠ 0 ∧ ∀ i, T i h = c i • h := by
  obtain ⟨b,_,integral⟩ := whittakerTest Γ K ho d g w hw
  have ev (h) : (∫ x, w x * h (periodClass Γ K d.N g x) ∂d.μ) = evaluate h b := by
    simp only [integral,evaluate,Finsupp.linearCombination_apply,smul_eq_mul]
  rw [ev] at ne
  have prodPair (s : List I) (u : Orbit Γ K →₀ ℂ) :
      evaluate ((s.map T).prod f) u = evaluate f ((s.map (X : I → MvPolynomial I ℂ)).prod • u) := by
    induction s generalizing u with
    | nil => simp
    | cons a s ih =>
      simp only [List.map_cons,List.prod_cons,mul_apply_eq_comp,pair,ih,← mul_smul]
      rw [mul_comm (X a)]
  have words (s : List I) := mom s
  obtain ⟨h,nh,eq⟩ := momentsToEigen c f b ne (wordMoments c b (evaluate f) (by
    intro s; rw [← prodPair,← ev,← ev,words]))
  refine ⟨h,nh,?_⟩
  intro i
  funext x
  have z := eq i x
  rw [← pair] at z
  simpa [evaluate] using z

#print axioms fromWhittakerWords
end
end LiuCuspLink
