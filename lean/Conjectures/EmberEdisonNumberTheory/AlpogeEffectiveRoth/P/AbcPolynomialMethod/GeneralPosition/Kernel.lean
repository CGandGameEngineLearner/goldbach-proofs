import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.TowerConstants.DepthCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.MvPolynomialEqZero
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.AMemIntermediateField
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GeneralPosition.GeneralPosition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.SubspaceAuxiliaryPolynomial.RulesDep
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.PrimeSubmodule
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.VanishingRuleSystems.SubalgebraMvPolynomial
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.DerivativeIdealElimination.GrpOver

open Filter MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework ArithmeticProofFramework.FiniteMassSubmoduleSystem ArithmeticProofFramework.SubmoduleSystem
open ArithmeticProofFramework.PrimePowerModules (submoduleInProof_6)
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure subringInProof aevalIdentity_3 SubalgebraEndIdemSupportIdentityData SubReadSurjReadData SubalgebraEndRepCellData MatrixMvPolynomialMatrixZeroLocus IdealIndRenameBindData idealSpan fIff aevalEqZero_3)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (ProjectiveVarietiesCondition elimInr idealMvPowerSeries wittVector_2 finsuppWeight DepSurjSurjectiveDepData submoduleDep_6 submoduleDep_4 valuationLtOne_2)

section Blocks
variable (p : ℕ) [Fact p.Prime] {B : Type} [Fintype B] [DecidableEq B]
structure SubComapBoundInfLeDepData (Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (j : B → ℕ) (κ : ℝ) extends MatrixMvPolynomialMatrixZeroLocus p Ω j κ where
  Ξ : B → ℝ → Ω.Sub Unit
  comapBound : ∀ β c, C.MeasurableSetCellCondition (Ξ β c)
  inf_le : ∀ β a a', C.cell {ω | a ≤ (ω β).1} ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a' ≤ Ξ β (a + a')
  tail : ∀ β (E : Set (subringInProof B)) (c s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ c) →
    rank (C.cell E ⊓ Ξ β c) ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

variable {p} {j : B → ℕ} {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}
structure LiftSubLiftInfDepData {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ} (w : SubReadSurjReadData M j c) (s : ℕ) (η : ℝ) where
  N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  a : SubalgebraEndRepCellData N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  length : ∀ S, rank S ≤ rank (lift S) ∧ rank (lift S) ≤ (1 + η) * rank S
  submoduleIdentity : ∀ S, w.G.IsLocalRingIdealCondition S → a.G.IsLocalRingIdealCondition (lift S)
  le_lift : ∀ d, a.G.intermediateFieldGt {d} ≤ lift (w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s})
  lift_le : ∀ H, lift (w.G.intermediateFieldGt H) ≤ a.G.intermediateFieldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β + s ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan a.T ε) ≤ lift ((w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + s}).subInProof_3 (w.U ε).1)

structure LiftSubMonoDepData (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (η : ℝ) {N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} (G : SubalgebraEndIdemSupportIdentityData N (B → ℕ))
    (τ : (B → ℕ) → B → ℝ) (r : ℝ) where
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.submoduleMatrix_5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftIdentity : ∀ S, lift (S ⊓ X.M P ⊔ X.submoduleMatrix_5 P) = lift S
  length : ∀ S, rank (lift S) - (rank (S ⊓ X.M P) - rank (S ⊓ X.submoduleMatrix_5 P)) ∈ Set.Icc 0 η
  submoduleIdentity : ∀ S, X.C.MeasurableSetCellCondition S → G.IsLocalRingIdealCondition (lift S)
  top : ∀ d, G.π d ≠ 0 → ∀ β, τ d β ≤ P.R + P.Δ + r
  le_lift : ∀ d, G.intermediateFieldGt {d} ≤ lift (X.C.cell (P.subringPadicAlgCl ∩ {ω | ∀ β, |P.y ω β - τ d β| ≤ r}))
  lift_le : ∀ E, MeasurableSet E → lift (X.C.cell E) ≤ G.intermediateFieldGt {d | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, |P.y ω β - τ d β| ≤ r}

structure ComapMoveIdealSpanDepData (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (D : ℕ) (η : ℝ) where
  N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  a : SubalgebraEndRepCellData N j
  L : LiftSubMonoDepData X P η a.G (PrimePowerModules.WittCellGeometry.comapInProof p j D) 2
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - PrimePowerModules.WittCellGeometry.comapInProof p j D d β) →
    (a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan a.T (wittVector_2 p (intermediateFieldAlgebraicClosure p) z)) ≤ L.lift (X.Y z (aevalIdentity_3 T) 0 c)
end Blocks

section BGtPrimePrimeSetoidData
variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}
def elimInrDep_5 (p : ℕ) (t : elimInr dep → ℕ) (β : elimInr dep) : ℝ := t β / (p : ℝ) ^ β.1.2
def depInProof_31 (p : ℕ) (ω : ι → ℝ) (t : elimInr dep → ℕ) : ℝ := ∑ β, ω β.1.1 * elimInrDep_5 p t β

structure PrimeDepElimInrDepData (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) where
  N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  G : SubalgebraEndIdemSupportIdentityData N (elimInr dep → ℕ)
  ϱ : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep →ₐ[intermediateFieldAlgebraicClosure p] N.toSubmoduleSystem.subalgebraEnd
  ν : elimInr dep → N.toSubmoduleSystem.subalgebraEnd
  r : elimInr dep → ProjectiveVarietiesCondition dep →₀ N.toSubmoduleSystem.subalgebraEnd
  generator : ∀ β, ϱ (MvPolynomial.X β) = ν β + (r β).sum fun _ f => f
  atTopAlgebraMap : ∀ β t, ν β * G.π t = G.π (t + Pi.single β 1) * ν β
  hMulEqAdd : ∀ β s t, r β s * G.π t = G.π (t + s) * r β s
  hSupportMembership : ∀ β, ∀ s ∈ (r β).support,
    (∀ β' ∈ s.support, β'.1.1 = β.1.1 ∧ β.1.2 < β'.1.2) ∧ finsuppWeight p 1 s = 1 / (p : ℝ) ^ β.1.2
  commute : ∀ β β' s s', Commute (ν β) (ν β') ∧ Commute (ν β) (r β' s') ∧ Commute (r β s) (r β' s')

namespace PrimeDepElimInrDepData
variable (Z : PrimeDepElimInrDepData p dep)
def box (a a' : ℝ) : Z.N.Sub Unit := Z.G.intermediateFieldGt {t | ∀ β, a ≤ elimInrDep_5 p t β ∧ elimInrDep_5 p t β < a'}
def kernel (h : ℕ) : Z.N.Sub Unit :=
  Sub.subInProof_18 ((Finset.univ : Finset (elimInr dep)).toList.map fun β => Z.ν β ^ (p ^ β.1.2 * h)).prod ⊥
structure DepSubalgebraEndDegreeDepData (h : ℕ) where
  π : ProjectiveVarietiesCondition dep →₀ Z.N.toSubmoduleSystem.subalgebraEnd
  degree : ∀ a t, π a * Z.G.π t ≠ 0 → ∀ l, finsuppWeight p (valuationLtOne_2 {l}) a = ∑ β ∈ aevalEqZero_3 dep {l}, elimInrDep_5 p t β
  linear : ∀ β a, finsuppWeight p 1 a ≤ h →
    π a * Z.ϱ (MvPolynomial.X β) = if a β = 0 then 0 else π (a - Finsupp.single β 1)
  short : ∀ (H : Set (elimInr dep → ℕ)) (S : Z.N.Sub Unit), (∀ t ∈ H, ∀ β, elimInrDep_5 p t β ≤ h) → S ≤ Z.G.intermediateFieldGt H →
    (∀ t ∈ H, S.subInProof_3 (π (Finsupp.equivFunOnFinite.symm t)) = ⊥) → rank S ≤ rank (Z.G.intermediateFieldGt H ⊓ Z.kernel h)
end PrimeDepElimInrDepData

variable {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ}
structure FIffDepPointDepData (X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ) (P : IdealIndRenameBindData) (η : ℝ) (e : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep)
    extends PrimeDepElimInrDepData p dep where
  L : LiftSubMonoDepData X P η G (elimInrDep_5 p) 3
  point : ∀ (z : ι → ℤ) (T : Finset (elimInr dep)) t (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 6 - elimInrDep_5 p t β) →
    (G.intermediateFieldGt {t}).subInProof_3 (ϱ (e z)) ≤ L.lift (X.Y (fun β => z β.1.1) (aevalIdentity_3 T) 0 c)
  last : ∀ β, ∃ f : Polynomial (intermediateFieldAlgebraicClosure p), f.coeff 0 = 1 ∧ ∀ t (c : ℝ), c ≤ P.A + P.Δ - 6 - elimInrDep_5 p t β →
    (G.intermediateFieldGt {t}).subInProof_3 (Polynomial.aeval (ν β ^ p ^ β.1.2) f) ≤ L.lift (X.Y (Pi.single β (p ^ β.1.2)) (Pi.single β 1) 0 c)

def sizeZMod (X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ) (P : IdealIndRenameBindData) : IhCases ι (ι → ℤ) → Ω.Sub Unit
  | .t z T θ => X.M P ⊓ X.Y (fun β => z β.1.1) (aevalIdentity_3 (aevalEqZero_3 dep T)) 0 ((aevalEqZero_3 dep T).card * P.A - θ * P.N) ⊔ X.idealMvPowerSeries P
  | .c ω γ => X.M P ⊓ X.Y 0 0 (fun β => ω β.1.1) (γ * P.N) ⊔ X.idealMvPowerSeries P
def FIffDepPointDepData.cardIdentity {X : MatrixMvPolynomialMatrixZeroLocus p Ω (fIff dep) κ} {P : IdealIndRenameBindData} {η : ℝ} {e : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep}
    (Z : FIffDepPointDepData X P η e) : IhCases ι (ι → ℤ) → Z.N.Sub Unit
  | .t z T θ => (Z.G.intermediateFieldGt {t | ∑ β ∈ aevalEqZero_3 dep T, (elimInrDep_5 p t β - P.Δ + 6) ≤ θ * P.N}).subInProof_3 (Z.ϱ (e z)) ⊔
      Z.L.lift (X.idealMvPowerSeries P)
  | .c ω γ => Z.L.lift (sizeZMod X P (.c ω γ))
def NatAbsMinCondition : IhCases ι (ι → ℤ) → Prop
  | .t _ T _ => T.Nonempty
  | .c ω _ => ∀ l, ω l ≤ 1
def negLeNegTransLt (e : ℝ) : IhCases ι (ι → ℤ) → IhCases ι (ι → ℤ)
  | .t z T θ => .t z T (θ + e)
  | .c ω γ => .c ω (γ - e)
def submoduleSubmodule_4 (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N N' : ℝ) :
    submoduleInProof_6 (IhCases ι (ι → ℤ)) → Submodule (intermediateFieldAlgebraicClosure p) (idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep)
  | .atom (.t z T θ) => submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 T) (θ * N) ⊓ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 N'
  | .atom (.c ω γ) => submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) (fun l => (ω l : ℝ)) (γ * N) ⊓ submoduleDep_6 p dep (intermediateFieldAlgebraicClosure p) 1 N'
  | .sup x y => submoduleSubmodule_4 p dep N N' x ⊓ submoduleSubmodule_4 p dep N N' y
  | .inf x y => submoduleSubmodule_4 p dep N N' x ⊔ submoduleSubmodule_4 p dep N N' y
end BGtPrimePrimeSetoidData

def distBound_6 (b n : ℕ) (a e σ : ℝ) : IdealIndRenameBindData :=
  ⟨n * a * σ, e / (2 * b) / (n * a) * σ, e / (2 * b) * (e / (2 * b) / (n * a) * σ), σ ^ 2, e / (2 * b), 1, (a - 1) * σ⟩
def elimInrDep_9 {ι : Type} [Fintype ι] (dep : ι → ℕ) (n : ℕ) (a e : ℝ) : ℝ :=
  (∏ β : elimInr dep, Real.exp (-(n * a) ^ 2 / (2 * (β.1.2 + 1))) *
    ((e / (2 * Fintype.card (elimInr dep))) ^ 2 / (n * a)) ^ 2 / (8 * (β.1.2 + 1))) / 2

structure PairFilterLogUpdateCommData (b n : ℕ) (a e σ : ℝ) : Prop where
  blocks : 1 ≤ b
  order : 1 ≤ n
  completionIdentity : 0 < e ∧ e ≤ 1 / 4
  tail : 3 ≤ a ∧ 6 * (b : ℝ) ≤ Real.exp ((a - 1) ^ 2 / 4)
  largeImpl : 320 * (b : ℝ) ^ 3 * n * a / e ^ 2 ≤ σ

structure PrimeDepDepthDepData (p : ℕ) [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ) where
  depth : ∀ l, 0 < dep l ∧ dep l ≤ n
  sizes : PairFilterLogUpdateCommData (Fintype.card (elimInr dep)) n a e σ
  prime : σ ^ 3 ≤ p
  Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  X : SubComapBoundInfLeDepData p Ω (fIff dep) (σ ^ 2)
  E : (ι → ℤ) → idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep
  dist : ∃ π, DepSurjSurjectiveDepData p dep (intermediateFieldAlgebraicClosure p) π E
  Z : FIffDepPointDepData X.toMatrixMvPolynomialMatrixZeroLocus (distBound_6 (Fintype.card (elimInr dep)) n a e σ) (1 / (4 * σ)) E

def PrimeDepCondition_24 (Q : ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ)
    (a e σ : ℝ), PrimeDepDepthDepData p dep n a e σ → ℝ → IdealIndRenameBindData → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n : ℕ) (a e σ : ℝ)
    (S : PrimeDepDepthDepData p dep n a e σ), Q p ι dep n a e σ S (Fintype.card (elimInr dep)) (distBound_6 (Fintype.card (elimInr dep)) n a e σ)

end Arithmetic.AbcPolynomialMethod
