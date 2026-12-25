import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.DenseGeometryEstimates.PrimeNeZeroCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.SpanUnivGtAdd

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.DenseGeometryEstimates
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory RadialMetricAction

namespace PrimeNeZeroCondition_19
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] {D : PrimeDigitModel W} {η : ℝ} {l : ℝ≥0} {n : ℕ}

theorem zModGtSub (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) (i : Fin n) :
    IsCenteredEquivariant (fun A : MixedSampleSpace → ZMod (p ^ n) => toNNRealSubmodule_2 η l • (L.G (n - i)).up n A) ∧
      Le (fun A : MixedSampleSpace → ZMod (p ^ n) => toNNRealSubmodule_2 η l • (L.G (n - i)).up n A) fun A => toNNRealSubmodule_2 η l • entropyFiltration W A := by
  obtain ⟨eqvRefl, -, le, -⟩ := IsGoodRule.matrixGtIndicatorBase h (L.good (n - i)) (Nat.sub_le n i)
  exact ⟨⟨fun g E hE => by rw [smul_comm, eqvRefl.eqv g E hE], fun E hE => (eqvRefl.isCentered E hE).smul _⟩, le.smul _⟩

theorem eqvUniv (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) : Eqv (univInProof L n) := fun g E hE => by
  rw [univInProof, univInProof, spanIdentity_2]
  exact spanIdentity fun i _ => (zModGtSub h L i).1.eqv g _ (((iffCardSubmoduleIndep (E := fun i ω => E ω i)).1 hE).1 i)

theorem univBound_3 (h : ResidueGeometry.IsAdmissibleWindow p η l) (L : GoodRuleTower D η l) : Le (univInProof L n) fun E => toNNRealSubmodule_2 η l • entropyFiltration W E :=
    fun E E' hE => by
  have mvPolynomialLeCard : IsUniformLocal fun ω (i : Fin n) => (E ω i, E' ω i) :=
    ExportDependsOnTheory.submoduleIndep hE (Equiv.arrowProdEquivProdArrow _ _ _).symm
  obtain ⟨valuationIdentity_2, ind⟩ := (iffCardSubmoduleIndep (E := fun i ω => (E ω i, E' ω i))).1 mvPolynomialLeCard
  have one := fun i => indepIff.1 (valuationIdentity_2 i)
  have existsMatrixFull := fun i => ENNRealIsDenseTheory.shift (one i).1 (one i).2.2 (ENNRealIsDenseTheory.submoduleInjectiveSubmodule (fun ω => E' ω i))
  beta_reduce
  rw [spanIdentity_18 (W := W) (e := fun i ω => E' ω i) (indepIff.1 hE).2.1 Finset.univ (Z := E')
    fun ω ω' => by simp [funext_iff]]
  have split : ∀ A : MixedSampleSpace → Fin n → ZMod (p ^ n), (∀ i, IsUniformLocal (fun ω => A ω i) ∧ Indep (fun ω => A ω i) (fun ω => E' ω i) ∧
      IsDeterminedBy (fun ω => A ω i) fun ω => (E ω i, E' ω i)) →
      univInProof L n A ⊞₂ toNNRealSubmodule_2 η l • boxSum Finset.univ (fun i => entropyFiltration W fun ω => E' ω i) =
        boxSum Finset.univ fun i : Fin n => toNNRealSubmodule_2 η l • (L.G (n - i)).up n (fun ω => A ω i) ⊞₂ toNNRealSubmodule_2 η l • entropyFiltration W fun ω => E' ω i :=
    fun A hA => by
    have hx := fun i => (zModGtSub h L i).1.eqv.aevalEqU (hA i).1
    have hV := fun i => submoduleMatrix_3 (W := W) (one i).2.1.1
    refine spanIdentity_41 ind (fun i => ⟨(zModGtSub h L i).1.isCentered _ (hA i).1, (hx i).mono (hA i).2.2⟩)
      (fun i => ⟨matrixCondition (one i).2.1.1, (hV i).mono (ENNRealIsDenseTheory.submoduleInjective_2 _ _)⟩) (fun i => ?_) _
    exact (polynomialIffMatrixCondition (hA i).2.1 ((zModGtSub h L i).1.isCentered _ (hA i).1) (hx i) (hV i)).2 (matrixCondition (one i).2.1.1)
  rw [split (fun ω => E ω + E' ω) fun i => ⟨(existsMatrixFull i).1, (existsMatrixFull i).2, fun _ _ e => by
      simp only [Prod.mk.injEq] at e; simp only [Pi.add_apply, e.1, e.2]⟩,
    split E fun i => ⟨(one i).1, (one i).2.2, ENNRealIsDenseTheory.submoduleInjective _ _⟩]
  exact spanIdentity fun i _ => addIdentity_10 (zModGtSub h L i).1.eqv (zModGtSub h L i).2 (one i).1 (one i).2.2 id

end PrimeNeZeroCondition_19

theorem namesSubmoduleSize : PrimeNeZeroCondition_19 := by
  intro p _ _ W _ n l θ R t J η D L q _ ch I _ h _ _ hI E hE hind
  have names : IsDeterminedBy (fun ω (i : Fin n) => ch.X i ω) (submoduleSize I) := fun ω ω' e => funext fun i => by
    have := congrFun e ⟨ch.name i, hI i i.2⟩
    show ((ω (ch.name i) : ℕ) : ZMod (q i)) = ((ω' (ch.name i) : ℕ) : ZMod (q i))
    rw [show ω (ch.name i) = ω' (ch.name i) from this]
  refine (dist_eq_zero.2 ?_).le
  exact addIdentity_10 (PrimeNeZeroCondition_19.eqvUniv h L) (PrimeNeZeroCondition_19.univBound_3 h L) hE (hind.mono (ENNRealIsDenseTheory.submoduleInjectiveSubmodule E) names)
    fun z i => (((z i).val : ℤ) : ZMod (p ^ n))

end Arithmetic.E.DenseGeometryEstimates
