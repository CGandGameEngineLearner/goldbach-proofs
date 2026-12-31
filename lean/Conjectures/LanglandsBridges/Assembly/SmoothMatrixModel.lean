import Conjectures.LanglandsBridges.Assembly.EquationPoints
namespace V1Assembly
open MvPolynomial
variable (k : Type) [Field k] {K : Type} [Group K] (s : K →* K)
  (q : ℕ) {G : ℕ → Type} [∀ n, Group (G n)]
  (p : ∀ n, G (n+1) →* G n) (r : ∀ n, K →* G n) (φ : ∀ n, G n →* G n)

def SmoothMatrixModel : Prop :=
  ∃ (m : ℕ) (σ : k →+* k) (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k)))
    (b : K →* Matrix (Fin m) (Fin m) (PowerSeries k))
    (ρ : ∀ n, G n →* Matrix (Fin m) (Fin m) (JetRing k n)),
    Algebra.FormallySmooth (PowerSeries k) (eqRing P) ∧
    Function.Injective b ∧
    (∀ A : Matrix (Fin m) (Fin m) (PowerSeries k),
      (∀ f ∈ P, eval (fun a : Fin m × Fin m => A a.1 a.2) f = 0) ↔ ∃ x, b x = A) ∧
    (∀ n x i j, ρ n (r n x) i j = truncJet k n (b x i j)) ∧
    (∀ x i j, b (s x) i j = PowerSeries.map σ (b x i j)) ∧
    (∀ a, σ a = a^q) ∧ (∀ n, Function.Injective (ρ n)) ∧
    (∀ n x i j, ρ n (p n x) i j = jetRed k n (ρ (n+1) x i j)) ∧
    (∀ n x i j, ρ n (φ n x) i j = jetFrob k n σ (ρ n x i j)) ∧
    PrimeModel (matrixCoords (residualMatrix k (ρ 0))) ∧
    ∀ n (A : Matrix (Fin m) (Fin m) (JetRing k n)),
      (∀ f ∈ P, MvPolynomial.eval (fun a : Fin m × Fin m => A a.1 a.2)
        (MvPolynomial.map (truncJet k n) f) = 0) ↔ ∃ x, ρ n x = A



theorem modelCharts (h : SmoothMatrixModel k s q p r φ) :
    ArcChart k p r ∧ (∀ n x, r n (s x) = φ n (r n x)) ∧ IntegralMatrices k q p φ := by
  obtain ⟨m,σ,P,b,ρ,smooth,ib,ab,rb,sb,pow,inj,red,fr,prime,im⟩ := h
  refine ⟨?_,?_,m,σ,P,ρ,pow,inj,red,fr,prime,im⟩
  · obtain ⟨arc,ha⟩ := matrixEquations P b ib ab
    have jetExists (n : ℕ) := matrixEquations P (ρ n) (inj n) (fun A => by
      have hm := im n A
      simp only [eval_map] at hm
      exact hm)
    choose jet hj using jetExists
    refine ⟨eqRing P,inferInstance,inferInstance,smooth,arc,jet,?_,?_⟩
    · intro n x
      apply point_ext
      intro i j
      rw [hj,red,reduceJet,AlgHom.comp_apply,hj]
      rfl
    · intro n x
      apply point_ext
      intro i j
      rw [hj,rb,AlgHom.comp_apply,ha]
      rfl
  · intro n x
    apply inj n
    ext i j
    rw [rb,sb,fr,rb]
    rfl
#print axioms modelCharts
end V1Assembly
