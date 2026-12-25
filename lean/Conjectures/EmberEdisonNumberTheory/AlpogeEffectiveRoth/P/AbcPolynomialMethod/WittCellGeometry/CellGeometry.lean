module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.MetricUltralimits.UltraproductsAndIdempotents.SubalgebraSubalgebraEnd
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittGroupRepresentations.AffineHeight

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
open FiniteMassSubmoduleSystem SubmoduleSystem

abbrev intermediateFieldAlgebraicClosure (p : ℕ) [Fact p.Prime] : Type := AlgebraicClosure (ZMod p)

section CoeffCondition
variable {B : Type} [Fintype B]
abbrev subringInProof (B : Type) : Type := B → ℝ × ℝ
def existsCastSubmatrix (j : B → ℕ) (κ : ℝ) : Measure (subringInProof B) := Measure.pi fun β =>
  (gaussianReal 0 ((j β + 1) * κ).toNNReal).prod (gaussianReal 0 ((j β + 1) * κ).toNNReal)
def natDegreeNeEval (s t : B → ℝ≥0) (ω : subringInProof B) : ℝ := ∑ β, (s β * (ω β).1 + t β * (ω β).2)
def morGt (ω : subringInProof B) (β : B) : ℝ := (ω β).1 + (ω β).2
def aevalIdentity_3 [DecidableEq B] (T : Finset B) : B → ℝ≥0 := fun β => if β ∈ T then 1 else 0

structure IdealIndRenameBindData where
  A : ℝ
  N : ℝ
  Δ : ℝ
  R : ℝ
  ε : ℝ
  r : ℝ
  s : ℝ

namespace IdealIndRenameBindData
variable (P : IdealIndRenameBindData)
def subringInProof_28 : Set (subringInProof B) := {ω | ∀ β, P.A ≤ morGt ω β ∧ 0 ≤ (ω β).2}
def subringInProof_50 : Set (subringInProof B) := P.subringInProof_28 ∩ ({ω | ∃ β, P.A + P.Δ ≤ morGt ω β} ∪ {ω | P.N ≤ ∑ β, (ω β).2})
def subringInProof_49 : Set (subringInProof B) := {ω | ∀ β, P.A ≤ morGt ω β ∧ morGt ω β < P.A + P.Δ}
def subringPadicAlgCl : Set (subringInProof B) := P.subringInProof_49 ∩ {ω | ∀ β, 0 ≤ (ω β).2 ∧ (ω β).2 < P.R}
def y (ω : subringInProof B) (β : B) : ℝ := P.A + P.Δ - (ω β).1
def subringInProof_55 (G : Set (B → ℝ)) : Set (subringInProof B) := P.subringInProof_49 ∩ {ω | (fun β => (ω β).2) ∈ G}
def subringInProof_124 (G : Set (B → ℝ)) : Set (subringInProof B) := P.subringInProof_49 ∩ {ω | P.y ω ∈ G}
structure SubringLamCondition (j : B → ℕ) (κ : ℝ) : Prop where
  ε_pos : 0 < P.ε
  cardDepLe : 100 * (Fintype.card B + 1) * P.ε ≤ 1
  variableChangeEq : P.Δ = P.ε * P.N
  factorialBound : 8 ≤ P.ε * P.Δ
  cartanMatrixPosDef : 0 < P.A
  hMulBound_2 : 5 * P.N ≤ P.R
  r_pos : 0 < P.r
  hMulBound_9 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(existsCastSubmatrix j κ).real (P.subringInProof_55 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  hMulBound_18 : ∀ G : Set (B → ℝ), MeasurableSet G → (∀ x ∈ G, ∀ β, 0 ≤ x β ∧ x β ≤ 4 * P.N) →
    |(existsCastSubmatrix j κ).real (P.subringInProof_124 G) - P.r * volume.real G| ≤ 10 * Fintype.card B * P.ε * (P.r * volume.real G)
  tail : (existsCastSubmatrix j κ).real {ω | ∃ β, P.R ≤ (ω β).2} ≤ P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  hValueNonneg_16 : 0 ≤ P.s
  completionIdentity : ∀ β, P.s ≤ (P.A + P.Δ) / (j β + 1) - 5 * P.N - 15
  small : Real.exp (-P.s ^ 2 / (4 * κ)) * (3 * P.N) ^ Fintype.card B ≤ P.ε ^ 2 * P.Δ ^ Fintype.card B
end IdealIndRenameBindData

def CoeffEvalCondition (τ : B → ℝ) (c N : ℝ) : Set (B → ℝ) := {x | (∀ β, 0 ≤ x β) ∧ ∑ β, x β < N ∧ ∑ β, τ β * x β ≤ c}
def coeffCondition (B : Type) [Fintype B] (N : ℝ) : Set (B → ℝ) := CoeffEvalCondition 0 0 N
end CoeffCondition

section Geometry
variable {B : Type} [Fintype B] [DecidableEq B] (p : ℕ) [Fact p.Prime]

structure MatrixMvPolynomialMatrixZeroLocus (Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (j : B → ℕ) (κ : ℝ) where
  C : MeasurableSpaceMeasureFinCellData (subringInProof B) (Ω.Sub Unit)
  law : C.ν = existsCastSubmatrix j κ
  Y : (B → ℤ) → (B → ℝ≥0) → (B → ℝ≥0) → ℝ → Ω.Sub Unit
  oneIdentity_7 : ∀ s t c, Y 0 s t c = C.cell {ω | c ≤ natDegreeNeEval s t ω}
  fix : ∀ z s t c, s ≤ t → Y z s t c = Y 0 s t c
  move : ∀ z, ∃ g : Ω.Sub Unit ≃o Ω.Sub Unit, (∀ S, rank (g S) = rank S) ∧ ∀ s t c, g (Y 0 s t c) = Y z s t c
  singleIdentity_26 : ∀ β c (F : Set (B → ℝ)), MeasurableSet F →
    Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c =
      Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (morGt ⁻¹' F) ⊔
        Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 c ⊓ C.cell (morGt ⁻¹' F)ᶜ
  meet : ∀ β (E : Set (subringInProof B)) (a a' s : ℝ), MeasurableSet E → 0 ≤ s →
    (∀ ω ∈ E, a ≤ (ω β).1 ∧ (ω β).1 + (j β * (ω β).1 + (ω β).2) / (j β + 1) + s ≤ a + a') →
    rank (C.cell E ⊓ Y (Pi.single β (p ^ j β)) (Pi.single β 1) 0 a') ≤ Real.exp (-s ^ 2 / (4 * κ)) * C.ν.real E

abbrev elimInrDep (j : B → ℕ) : B → ℕ := fun β => j β + 1

variable {p} {j : B → ℕ}
abbrev idealSpan {A : Type} [Ring A] [Algebra (intermediateFieldAlgebraicClosure p) A] (T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ A) (ε : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p)) : A :=
  WittCoordinatePolynomials.val T ε

namespace MatrixMvPolynomialMatrixZeroLocus
variable {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ)
def e : Set (subringInProof B) → Ω.toSubmoduleSystem.subalgebraEnd := (submoduleSystemLeS X.C).choose
def maxIdentity (D : ℕ) (k : B → ℤ) : Set (subringInProof B) := {ω | ∀ β, ⌊(ω β).1 * (p : ℝ) ^ D⌋ = k β}
def M (P : IdealIndRenameBindData) : Ω.Sub Unit := X.C.cell P.subringInProof_28
def idealMvPowerSeries (P : IdealIndRenameBindData) : Ω.Sub Unit := X.C.cell P.subringInProof_50
def submoduleMatrix_5 (P : IdealIndRenameBindData) : Ω.Sub Unit := X.C.cell (P.subringInProof_28 \ P.subringPadicAlgCl)
def analyticAtInProof (P : IdealIndRenameBindData) : ℝ := RealValuedLattice.rel (X.M P) (X.idealMvPowerSeries P)
def SubalgebraEndSupportCondition (D : ℕ) (F : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → Ω.toSubmoduleSystem.subalgebraEnd) : Prop :=
  ∀ k k' : B → ℤ, ∃ co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ Ω.toSubmoduleSystem.subalgebraEnd,
    (∀ I ∈ co.support, ∀ β, (WittCoordinatePolynomials.mapDomainEqDegree p I β : ℤ) = (k β - k' β) * p ^ j β) ∧
    ∀ ξ, X.e (maxIdentity (p := p) D k') * F ξ * X.e (maxIdentity (p := p) D k) = idealSpan co ξ
end MatrixMvPolynomialMatrixZeroLocus

structure SubalgebraEndPolyMeasurableSetCell {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (D c : ℕ) where
  U : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → Ω.toSubmoduleSystem.subalgebraEndˣ
  zero : U 0 = 1
  poly : X.SubalgebraEndSupportCondition D fun ξ => (U ξ).1
  hGt_5 : X.SubalgebraEndSupportCondition D fun ξ => (U ξ)⁻¹.1
  measurableSetCommute : ∀ ξ (F : Set (B → ℝ)), MeasurableSet F → Commute (U ξ).1 (X.e (morGt ⁻¹' F))
  hCellIdentity_3 : ∀ ξ β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).2}).subInProof_3 (U ξ).1 = X.C.cell {ω | a ≤ (ω β).2}
  castGtDistinct : ∀ ξ ε β (a : ℝ), (X.C.cell {ω | a ≤ (ω β).1}).subInProof_3 ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 ≤
    X.C.cell {ω | a - c / (p : ℝ) ^ D ≤ (ω β).1}
  pt : ∀ (z : B → ℤ) (T : Finset B) (a : ℝ), (X.Y 0 (aevalIdentity_3 T) 0 a).subInProof_3 (U (WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)).1 ≤
    X.Y z (aevalIdentity_3 T) 0 (a - c / (p : ℝ) ^ D)

structure SubReadSurjReadData (M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (j : B → ℕ) (c : ℕ) where
  G : SubalgebraEndIdemSupportIdentityData M (B → ℕ)
  U : WittCoordinatePolynomials.Pt p B (intermediateFieldAlgebraicClosure p) → M.toSubmoduleSystem.subalgebraEndˣ
  zero : U 0 = 1
  co : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd
  optionEquivLeftCoeff : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ M.toSubmoduleSystem.subalgebraEnd
  U_eq : ∀ ξ, (U ξ).1 = idealSpan co ξ
  inv_eq : ∀ ξ, (U ξ)⁻¹.1 = idealSpan optionEquivLeftCoeff ξ
  hom : ∀ I h h', G.π h' * co I * G.π h ≠ 0 ∨ G.π h' * optionEquivLeftCoeff I * G.π h ≠ 0 →
    ∀ β, h' β * p ^ j β = h β * p ^ j β + WittCoordinatePolynomials.mapDomainEqDegree p I β
  castGtDistinct : ∀ ξ ε h h' β, h β + c < h' β → G.π h' * ((U ε)⁻¹ * (U ξ)⁻¹ * U (ξ + ε)).1 * G.π h = 0

structure SubalgebraEndRepCellData (N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)) (j : B → ℕ) where
  G : SubalgebraEndIdemSupportIdentityData N (B → ℕ)
  T : WittCoordinatePolynomials.ProjectiveVarietiesCondition (elimInrDep j) →₀ N.toSubmoduleSystem.subalgebraEnd
  rep : WittCoordinatePolynomials.SubmoduleFinrankBoundCondition p (intermediateFieldAlgebraicClosure p) T
  hMulEqAdd_2 : ∀ I d, T I * G.π d = G.π (d + WittCoordinatePolynomials.mapDomainEqDegree p I) * T I

structure LiftSubLiftInfCellData {M : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {c : ℕ} (w : SubReadSurjReadData M j c) (s : ℕ) (η : ℝ) where
  N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  a : SubalgebraEndRepCellData N j
  lift : M.Sub Unit → N.Sub Unit
  lift_inf : ∀ S S', lift (S ⊓ S') = lift S ⊓ lift S'
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank S ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ (1 + η) * rank S
  liftBound : ∀ d, a.G.intermediateFieldGt {d} ≤ lift (w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s})
  liftLePow : ∀ H : Set (B → ℕ),
    lift (w.G.intermediateFieldGt H) ≤ a.G.intermediateFieldGt {d | ∃ h ∈ H, ∀ β, h β * p ^ j β ≤ d β ∧ d β ≤ h β * p ^ j β + s}
  move : ∀ ε d, (a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan a.T ε) ≤
    lift ((w.G.intermediateFieldGt {h | ∀ β, h β * p ^ j β ≤ d β + c * p ^ j β}).subInProof_3 (w.U ε).1)

def comapInProof (p : ℕ) (j : B → ℕ) (D : ℕ) (d : B → ℕ) (β : B) : ℝ := d β / (p : ℝ) ^ (D + j β)

structure distLeAdd {Ω : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)} {κ : ℝ} (X : MatrixMvPolynomialMatrixZeroLocus p Ω j κ) (P : IdealIndRenameBindData) (D : ℕ) where
  N : FiniteMassSubmoduleSystem.{0} (intermediateFieldAlgebraicClosure p)
  a : SubalgebraEndRepCellData N j
  lift : Ω.Sub Unit → N.Sub Unit
  mono : Monotone lift
  lift_inf : ∀ S S', X.submoduleMatrix_5 P ≤ S' → lift (S ⊓ S') = lift S ⊓ lift S'
  hLiftIdentity : ∀ S, lift (S ⊓ X.M P ⊔ X.submoduleMatrix_5 P) = lift S
  lift_top : lift ⊤ = ⊤
  hLiftBound : ∀ S, rank (S ⊓ X.M P) - rank (S ⊓ X.submoduleMatrix_5 P) ≤ rank (lift S)
  logLePow : ∀ S, rank (lift S) ≤ rank (S ⊓ X.M P) - rank (S ⊓ X.submoduleMatrix_5 P) + P.ε ^ 2 * (P.r * P.Δ ^ Fintype.card B)
  top : ∀ d, a.G.π d ≠ 0 → ∀ β, comapInProof p j D d β ≤ P.R + P.Δ + 2
  liftBound_2 : ∀ d, a.G.intermediateFieldGt {d} ≤ lift (X.C.cell (P.subringPadicAlgCl ∩ {ω | ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2}))
  liftLeComap : ∀ E, MeasurableSet E →
    lift (X.C.cell E) ≤ a.G.intermediateFieldGt {d | ∃ ω ∈ E ∩ P.subringPadicAlgCl, ∀ β, |P.y ω β - comapInProof p j D d β| ≤ 2}
  move : ∀ (z : B → ℤ) (T : Finset B) d (c : ℝ), c ≤ ∑ β ∈ T, (P.A + P.Δ - 3 - comapInProof p j D d β) →
    (a.G.intermediateFieldGt {d}).subInProof_3 (idealSpan a.T (WittCoordinatePolynomials.wittVector_2 p (intermediateFieldAlgebraicClosure p) z)) ≤ lift (X.Y z (aevalIdentity_3 T) 0 c)
end Geometry

end ArithmeticProofFramework.PrimePowerModules.WittCellGeometry
