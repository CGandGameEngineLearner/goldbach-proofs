module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCellGeometry.CellGeometry
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.EvalEqZero

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

abbrev fIff : WittCoordinatePolynomials.elimInr dep → ℕ := fun β => β.1.2
variable {dep}
def aevalEqZero_3 (dep : ι → ℕ) (T : Finset ι) : Finset (WittCoordinatePolynomials.elimInr dep) := Finset.univ.filter fun β => β.1.1 ∈ T
def toLexInProof (p : ℕ) (dep : ι → ℕ) (N : ℝ) : Type := {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep // WittCoordinatePolynomials.finsuppWeight p 1 a < N}
theorem depInProof_94 (p : ℕ) [Fact p.Prime] (N : ℝ) : Finite (toLexInProof p dep N) := by
  let w (b : WittCoordinatePolynomials.elimInr dep) : ℝ :=
    (1 : ι → ℝ) b.1.1 / (p : ℝ) ^ b.1.2
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hw (b : WittCoordinatePolynomials.elimInr dep) : 0 < w b :=
    div_pos one_pos (pow_pos hp b.1.2)
  have hsub : {a : WittCoordinatePolynomials.ProjectiveVarietiesCondition dep |
      WittCoordinatePolynomials.finsuppWeight p 1 a < N} ⊆
      {a | Finsupp.weight w a ≤ N} := by
    intro a ha
    change Finsupp.weight w a < N at ha
    exact ha.le
  exact ((WittCoordinatePolynomials.finsuppBound_2 hw N).subset hsub).to_subtype
instance (p : ℕ) [Fact p.Prime] (N : ℝ) : Fintype (toLexInProof p dep N) := @Fintype.ofFinite _ (depInProof_94 p N)

structure PrimeDepDepData (p : ℕ) [Fact p.Prime] {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] (T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (WittCoordinatePolynomials.elimInrDep dep) →₀ A) (D : ℕ)
    (N : ℝ) where
  π : ∀ N : ℝ, WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₗ[intermediateFieldAlgebraicClosure p] WittCoordinatePolynomials.DualSubmoduleDepCarrier p dep (intermediateFieldAlgebraicClosure p) N
  e : (ι → ℤ) → WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep
  ϱ : WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₐ[intermediateFieldAlgebraicClosure p] A
  μ : WittCoordinatePolynomials.idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₐ[intermediateFieldAlgebraicClosure p] A
  dist : WittCoordinatePolynomials.DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π e
  lift : WittCoordinatePolynomials.Lift p (intermediateFieldAlgebraicClosure p) D T e ϱ fun β => μ (MvPolynomial.X β)
  bas : Module.Basis (toLexInProof p dep N) (intermediateFieldAlgebraicClosure p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier p dep (intermediateFieldAlgebraicClosure p) N)
  xEqY_25 : ∀ a, bas a = π N (MvPolynomial.monomial a.1 1)

structure SubringGenEvalCanData (dep : ι → ℕ) where
  p : ℕ
  [hp : Fact p.Prime]
  Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  κ : ℝ
  X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ
  P : IdealIndRenameBindData
  ok : P.SubringLamCondition (fIff dep) κ
  ddImpl : ℕ
  m : distLeAdd X P ddImpl
  cut : P.R + P.Δ + 3 ≤ p
  h : PrimeDepDepData p (dep := dep) m.a.T ddImpl P.N
attribute [instance] SubringGenEvalCanData.hp

namespace SubringGenEvalCanData
variable (S : SubringGenEvalCanData dep)
def elimInrDep_6 : ℝ := ∏ β : WittCoordinatePolynomials.elimInr dep, (S.p : ℝ) ^ β.1.2
def submoduleInProof_35 : ℕ := ⌈S.P.N⌉₊
def integralBound (t : WittCoordinatePolynomials.elimInr dep → ℕ) : Set (WittCoordinatePolynomials.elimInr dep → ℕ) := {d | ∀ β, d β / S.p ^ S.ddImpl = t β}
def oneLeValuation (t : WittCoordinatePolynomials.elimInr dep → ℕ) : S.m.N.Sub Unit := S.m.a.G.intermediateFieldGt (S.integralBound t)
def MatrixAlgCondition (s : WittCoordinatePolynomials.elimInr dep → ℕ) (f : S.m.N.toSubmoduleSystem.subalgebraEnd) : Prop :=
  ∀ d, f * S.m.a.G.π d = S.m.a.G.π (d + S.p ^ S.ddImpl • s) * f
def mulIdentity (β : WittCoordinatePolynomials.elimInr dep) : S.m.N.toSubmoduleSystem.subalgebraEnd := S.h.μ (MvPolynomial.X β) ^ S.p ^ β.1.2
def cardEqLinearMap : S.m.N.Sub Unit := Sub.subInProof_18 (S.h.μ (∏ β, MvPolynomial.X β ^ (S.p ^ β.1.2 * S.submoduleInProof_35))) ⊥
structure GeneralPositionImpl (t : WittCoordinatePolynomials.elimInr dep → ℕ) (C : ℝ) : Prop where
  low : ∀ β, 2 * S.P.Δ ≤ t β / (S.p : ℝ) ^ β.1.2
  high : ∀ β, t β / (S.p : ℝ) ^ β.1.2 < 3 * S.P.Δ
  mass : |S.elimInrDep_6 * rank (S.oneLeValuation t) - S.P.r| ≤ C * S.P.ε * S.P.r
  ker : S.elimInrDep_6 * rank (S.oneLeValuation t ⊓ S.cardEqLinearMap) ≤ C * S.P.ε * S.P.r
def matrixDep_2 : Matrix Unit (toLexInProof S.p dep S.P.N) S.m.N.toSubmoduleSystem.subalgebraEnd := fun _ a => S.h.ϱ (MvPolynomial.monomial a.1 1)
def existsAlgebraicIndepOnInjective (t : WittCoordinatePolynomials.elimInr dep → ℕ) (Z : S.Ω.Sub Unit) : S.m.N.Sub (toLexInProof S.p dep S.P.N) :=
  (S.oneLeValuation t).pow _ ⊓ Sub.subInProof_53 S.matrixDep_2 (S.m.lift Z)
def subDep (t : WittCoordinatePolynomials.elimInr dep → ℕ) (b : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N)) : S.m.N.Sub (toLexInProof S.p dep S.P.N) :=
  singleIdentity_2 (b.map S.h.bas.equivFun.toLinearMap) (S.oneLeValuation t)
def subInProof_73 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : S.Ω.Sub Unit :=
  S.X.M S.P ⊓ S.X.Y (fun β => z β.1.1) (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 ((aevalEqZero_3 dep T).card * S.P.A - θ) ⊔ S.X.idealMvPowerSeries S.P
def submoduleDep_11 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N) :=
  WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N (WittCoordinatePolynomials.submoduleDep_4 dep (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.wittVector_2 S.p (intermediateFieldAlgebraicClosure S.p) z) (WittCoordinatePolynomials.valuationLtOne_2 T) θ)
def subInProof_74 (ω : ι → ℝ≥0) (γ : ℝ) : S.Ω.Sub Unit := S.X.M S.P ⊓ S.X.Y 0 0 (fun β => ω β.1.1) γ ⊔ S.X.idealMvPowerSeries S.P
def submoduleDep_12 (ω : ι → ℝ≥0) (γ : ℝ) : Submodule (intermediateFieldAlgebraicClosure S.p) (WittCoordinatePolynomials.DualSubmoduleDepCarrier S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N) :=
  WittCoordinatePolynomials.natDegreeEqPolynomial S.p dep (intermediateFieldAlgebraicClosure S.p) S.P.N (WittCoordinatePolynomials.submoduleDep_6 S.p dep (intermediateFieldAlgebraicClosure S.p) (fun l => ω l) γ)
end SubringGenEvalCanData

def DepCondition_6 (dep : ι → ℕ) (Q : SubringGenEvalCanData dep → ℝ → Prop) : Prop :=
  ∃ C ε₀ : ℝ, 0 ≤ C ∧ 0 < ε₀ ∧ ∀ S : SubringGenEvalCanData dep, S.P.ε ≤ ε₀ → Q S C

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
