import Conjectures.LanglandsBridges.Assembly.FibrePrime
import Conjectures.LanglandsBridges.Assembly.MatrixInput
import Conjectures.LanglandsBridges.BridgeV1SmoothArcJetGroups
namespace V1Assembly
variable (k : Type) [Field k] [IsAlgClosed k] {K : Type} [Group K] (s : K →* K) (q : ℕ)
def IntegralPresentation : Prop :=
  ∃ (m : ℕ) (σ : k →+* k) (P : Set (MvPolynomial (Fin m × Fin m) (PowerSeries k)))
    (b : K →* Matrix (Fin m) (Fin m) (PowerSeries k)),
    Algebra.FormallySmooth (PowerSeries k) (eqRing P) ∧
    (fibreIdeal P).IsPrime ∧
    Function.Injective b ∧
    (∀ A : Matrix (Fin m) (Fin m) (PowerSeries k),
      (∀ f ∈ P, MvPolynomial.eval (fun a : Fin m × Fin m => A a.1 a.2) f = 0) ↔ ∃ x, b x = A) ∧
    (∀ x i j, b (s x) i j = PowerSeries.map σ (b x i j)) ∧
    (∀ a, σ a = a^q)

theorem allJets (pres : IntegralPresentation k s q) :
    ∃ (G : ℕ → Type) (_ : ∀ n, Group (G n))
      (p : ∀ n, G (n+1) →* G n) (r : ∀ n, K →* G n) (φ : ∀ n, G n →* G n),
      SmoothMatrixModel k s q p r φ := by
  obtain ⟨m,σ,P,b,smooth,hp,inj,im,fr,pow⟩ := pres
  obtain ⟨G,gr,r,p,φ,ρ,faith,tr,cut,sur,_,red,act,_,_⟩ :=
    Conjectures.LanglandsBridges.BridgeV1SmoothArcJetGroups k K m P b s σ smooth inj im fr
  refine ⟨G,gr,p,r,φ,m,σ,P,b,ρ,smooth,inj,im,tr,fr,pow,faith,?_,?_,
    fibrePrime P (ρ 0) hp (cut 0),cut⟩
  · intro n x i j
    obtain ⟨a,rfl⟩ := sur (n+1) x
    rw [red]
    exact (tr n a i j).trans (congrArg (jetRed k n) (tr (n+1) a i j)).symm
  · intro n x i j
    obtain ⟨a,rfl⟩ := sur n x
    rw [act]
    refine (tr n (s a) i j).trans ?_
    rw [fr]
    exact (congrArg (jetFrob k n σ) (tr n a i j)).symm
#print axioms allJets
#print axioms Conjectures.LanglandsBridges.BridgeV1SmoothArcJetGroups
end V1Assembly
