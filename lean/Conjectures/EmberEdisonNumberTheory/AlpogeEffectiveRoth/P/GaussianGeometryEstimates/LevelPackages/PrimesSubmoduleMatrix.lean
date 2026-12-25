import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.LevelPackages.NumFactorialBoundRootAckLevelData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.DistLePow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.IndependenceAndRenaming.SubmoduleConditionCondition

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.PrimeLevels
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction Arithmetic
open Arithmetic.G (FamElimInrDepNilData matrixInProof_2)

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

structure DepCardDepData (K : LevelLevelData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) : Prop where
  hDepPos_2 : ∀ l, 0 < dep l ∧ dep l ≤ n
  hOneBound_13 : ∀ l, τ l ≤ 1
  hCardBound_10 : Fintype.card (FamElimInrDepNilData dep) ≤ K.Q

def arithmeticAllDegreesForm_8 {n : ℕ} (o i : ℕ) (j : Fin n) : ℝ≥0 :=
  if (j : ℕ) = o then i else if (j : ℕ) < o then 1 else 0

section depInProof_150
variable (K : LevelLevelData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0)

abbrev DepCarrier_2 : Type := FamElimInrDepNilData dep × Fin (K.Q ^ 13 + 1)

abbrev DepCarrierDepCarrier : Type := DepCarrier_2 K dep ⊕ matrixInProof_2 dep

def depInProof_29 (l : ι) : ℕ := ⌈(τ l : ℝ) * (K.Q : ℝ) ^ 13⌉₊ + 1

def zModGtSub (β : FamElimInrDepNilData dep) : ℕ → DepCarrierDepCarrier K dep
  | 0 => .inr (β, false)
  | i + 1 => .inl (β, Fin.ofNat _ i)

def depInProof_35 : DepCarrierDepCarrier K dep → ℝ
  | .inl x => K.realInProof_22 + (((x.2 : ℕ) + 1 : ℕ) : ℝ) * K.levelInProof_2
  | .inr (_, false) => K.realInProof_22
  | .inr (_, true) => K.realInProof_15

def submatrixIdentityMatrixDep (x : DepCarrier_2 K dep × Fin n) : ℝ≥0 :=
  if (x.1.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity x.1.1) then
    arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep x.1.1) ((x.1.2 : ℕ) + 1) x.2
  else 0

def depInProof_32 : DepCarrierDepCarrier K dep × Fin n → ℝ≥0
  | (.inl x, j) => submatrixIdentityMatrixDep K dep τ (x, j)
  | (.inr _, _) => 0

def depInProof_61 : DepCarrierDepCarrier K dep × Fin n → ℝ≥0
  | (.inl x, j) => submatrixIdentityMatrixDep K dep τ (x, j)
  | (.inr (β, false), j) => arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) 0 j
  | (.inr (_, true), _) => 0

def matrixDep_6 : matrixInProof_2 dep → DepCarrierDepCarrier K dep
  | (β, false) => zModGtSub K dep β (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β))
  | (β, true) => .inr (β, true)

def matrixDep_8 (ω : ι → ℝ≥0) : matrixInProof_2 dep × Fin n → ℝ≥0
  | ((β, true), j) =>
    if ω (G.FamElimInrDepNilData.submatrixIdentity β) = τ (G.FamElimInrDepNilData.submatrixIdentity β) then arithmeticAllDegreesForm_8 (G.FamElimInrDepNilData.matrixDep β) (depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β)) j
    else 0
  | ((_, false), _) => 0

def depInProof_72 (ω : ι → ℝ≥0) : DepCarrierDepCarrier K dep × Fin n → ℝ≥0
  | (.inl _, _) => 0
  | (.inr x, j) => matrixDep_8 K dep τ ω (x, j)

def univInProof (u : ℤ) (v : DepCarrierDepCarrier K dep → ℤ) : DepCarrierDepCarrier K dep → ℤ
  | .inl x => if (x.2 : ℕ) + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity x.1) then
      ∑ k ∈ Finset.range ((x.2 : ℕ) + 2), u ^ ((x.2 : ℕ) + 1 - k) * v (zModGtSub K dep x.1 k)
    else v (.inl x)
  | .inr x => v (.inr x)

def depInProof_52 (z : ι → ℤ) : (DepCarrierDepCarrier K dep → ℤ) → DepCarrierDepCarrier K dep → ℤ :=
  topBot_5 (fun β : FamElimInrDepNilData dep => matrixDep_6 K dep τ (β, false)) (fun β => .inr (β, true))
    fun β => z (G.FamElimInrDepNilData.submatrixIdentity β)

def depInProof_70 (y : ι → ℤ) : (DepCarrierDepCarrier K dep → ℤ) → DepCarrierDepCarrier K dep → ℤ :=
  topBot_5 (fun β : FamElimInrDepNilData dep => (Sum.inr (β, false) : DepCarrierDepCarrier K dep)) (fun β => .inr (β, true))
    fun β => y (G.FamElimInrDepNilData.submatrixIdentity β)

structure DepSubmoduleDisjointSpanDepData where
  I : Finset MixedAlphabetIndex
  I' : Finset MixedAlphabetIndex
  Z : DepCarrierDepCarrier K dep → submoduleInProof_63
  y₀ : A.M.F
  yp : A.M.F
  Θ : (ι → ℝ≥0) → A.M.F
  disjointSpan : Disjoint I I'
  dependsOnInl : ∀ x, DependsOn (Z (.inl x)) (I : Set MixedAlphabetIndex)
  dependsOnInr : ∀ x, DependsOn (Z (.inr x)) (I' : Set MixedAlphabetIndex)
  hElimGt : LocMeasureCondition_4 Z (depInProof_35 K dep) 0
  depFilter : LocMeasureCondition_4 (Z ∘ matrixDep_6 K dep τ) (depInProof_35 K dep ∘ matrixDep_6 K dep τ) 0
  inlDep : K.LevelCondition (Z ∘ Sum.inl) (submatrixIdentityMatrixDep K dep τ) y₀ (K.logFinrank_3 60) 100 1
  depInProof_9 : K.LevelCondition Z (depInProof_32 K dep τ) y₀ (K.logFinrank_3 60) 100 1
  toPDet : K.SupportMonomialCondition_5 yp ∧ K.LevelCondition Z (depInProof_61 K dep τ) yp (K.logFinrank_3 60) 100 1
  depMatrix : ∀ ω, K.LevelCondition (Z ∘ matrixDep_6 K dep τ) (matrixDep_8 K dep τ ω) (Θ ω) (K.logFinrank_3 60) 100 1
  depInProof_16 : ∀ ω, K.LevelCondition Z (depInProof_72 K dep τ ω) (Θ ω) (K.logFinrank_3 60) 100 1

variable {K dep τ}

def DepSubmoduleDisjointSpanDepData.fieldIdentity (R : DepSubmoduleDisjointSpanDepData K dep τ) : matrixInProof_2 dep → submoduleInProof_63 := R.Z ∘ matrixDep_6 K dep τ

def DepSubmoduleDisjointSpanDepData.iffLinearIndependentSubmodule (R : DepSubmoduleDisjointSpanDepData K dep τ) (q : Nat.Primes) (m : ℕ) : A.X q :=
  (A.pl q).isUnitIffEval ((m : ℝ≥0) • R.y₀)

def DepSubmoduleDisjointSpanDepData.depInProof_68 (R : DepSubmoduleDisjointSpanDepData K dep τ) (q : Nat.Primes) (m : ℕ)
    (ω : ι → ℝ≥0) : A.X q :=
  (A.pl q).isUnitIffEval ((m : ℝ≥0) • (R.y₀ ⊞₂ R.Θ ω))

structure ValuationCondition_4 (R : DepSubmoduleDisjointSpanDepData K dep τ) (q : Nat.Primes) (m : ℕ) : Prop where
  mem : q ∈ K.level.idealNeZero
  pos : 0 < m
  lo : K.levelInProof_2 - K.J / (K.Q : ℝ) ^ 60 ≤ m * Real.log (q : ℕ)
  hi : m * Real.log (q : ℕ) ≤ K.levelInProof_2 - K.realInProof_15
  step : ∀ (β : FamElimInrDepNilData dep) (i : ℕ), i + 1 ≤ depInProof_29 K τ (G.FamElimInrDepNilData.submatrixIdentity β) →
    SubgroupEquivDistCondition (A := A) (q := q) R.Z ((A.pl q).isUnitIffEval ((m : ℝ≥0) • R.yp))
      (fun v => Function.update v (zModGtSub K dep β (i + 1))
        (v (zModGtSub K dep β (i + 1)) + ((q : ℕ) : ℤ) ^ m * v (zModGtSub K dep β i)))
      (K.π / (K.Q : ℝ) ^ 20) (m * K.logFinrank_3 59)

def DepSubmoduleDisjointSpanDepData.ScalarColumnImageLevelCondition (R : DepSubmoduleDisjointSpanDepData K dep τ) (q : Nat.Primes) (ω : ι → ℝ≥0) : Prop :=
  A.scalarColumnImage q (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η

def DepSubmoduleDisjointSpanDepData.UnivDepCondition (R : DepSubmoduleDisjointSpanDepData K dep τ) (q : Nat.Primes) (m : ℕ) : Prop :=
  SubgroupEquivDistCondition R.Z (R.iffLinearIndependentSubmodule q m) (univInProof K dep τ (((q : ℕ) : ℤ) ^ m)) (K.π / 4)
    (m * (2 * (K.Q : ℝ) ^ 2 * K.levelLam))

end depInProof_150

section Laws
variable (K : LevelLevelData d n) {dep : ι → ℕ} (q : Nat.Primes) (PrimrecConstCondition : ι → ℕ) (Λ : A.X q)
  (F : matrixInProof_2 dep → submoduleInProof_63)

def ExpCondition_31 (z : ι → ℤ) : Prop :=
  ∀ l, |(z l : ℝ)| ≤ ((q : ℕ) : ℝ) ^ PrimrecConstCondition l * Real.exp (K.J / (K.Q : ℝ) ^ 12)

def ExpCondition_19 (z : ι → ℤ) : Prop :=
  ∃ y : ι → ℤ, (∀ l, |(y l : ℝ)| ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12)) ∧
    z = fun l => y l * ((q : ℕ) : ℤ) ^ PrimrecConstCondition l

def LogDistCondition_2 : Prop := Real.log (q : ℕ) * dist Λ L2Point.o ≤ (K.Q : ℝ) ^ 8 * K.levelLam * K.J

def LevelLogCondition : Prop :=
  ∀ (y : A.M.F) (e : ℝ), K.ArithmeticHyperbolicCondition_9 y → 0 ≤ e →
    DependsOnRenamingTheory.NatDegreeBoundedDegreeCondition_2 K.level F y e (10 * K.π) ((K.Q : ℝ) ^ 10 * K.μ) →
    -PrimesStepTheory.logInProof_34 d q Λ y ≤ K.logFinrank_3 10 * K.J * radius y.shiftByNegFirstMoment + (K.Q : ℝ) ^ 11 *
        K.levelLam * K.J * e +
      K.logFinrank_3 40 * K.J

def DepMatrixCondition_5 (wittVector_4 : matrixInProof_2 dep → ℝ) : Prop :=
  ∀ (N : ℕ) (s t : FamElimInrDepNilData dep → ℝ≥0) (y : A.M.F), 0 < N → (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    K.LevelCondition F ((N : ℝ≥0) • G.wt dep s t) y (N * K.logFinrank_3 50) 10 (K.Q ^ 10) →
    N * (K.logHeightFinrank_2 wittVector_4 (G.wt dep s t) - K.logFinrank_3 9 * K.levelLam * K.J) ≤
      Real.log (q : ℕ) * (A.pl q).b y Λ

def ExpConditionSubgroupEquivCondition : Prop :=
  ∀ z, ExpCondition_19 K q PrimrecConstCondition z → ∃ h : subgroupEquiv,
    Real.log (q : ℕ) * dist (h • Λ) Λ ≤ K.logFinrank_3 10 * K.J ∧ ExplicitBoundsCondition (submoduleInProof_91 h F) (G.finrankIdentity dep z
        F) K.π

def LevelConditionDepCondition (ω : ι → ℝ≥0) (p : A.X q) : Prop :=
  ∀ x : A.M.F, K.LevelCondition F (G.wt dep 0 fun β => ω (G.FamElimInrDepNilData.submatrixIdentity β)) x (K.logFinrank_3 50) 10 (K.Q ^ 10) →
    Real.log (q : ℕ) * dist p Λ ≤ K.J * (radius x.shiftByNegFirstMoment + K.logFinrank_3 10) ∧ ∀ v : A.M.F,
      Real.log (q : ℕ) * (A.pl q).b v Λ + K.J * conePairing v.shiftByNegFirstMoment x.shiftByNegFirstMoment - K.logFinrank_3 10 * K.J * radius v.shiftByNegFirstMoment ≤
        Real.log (q : ℕ) * (A.pl q).b v p

end Laws

structure DepPrimesMatrixDepData (K : LevelLevelData d n) (dep : ι → ℕ) (τ : ι → ℝ≥0) where
  q : Nat.Primes
  Λ : A.X q
  frame : matrixInProof_2 dep → submoduleInProof_63
  infinitePlaceInProof_3 : matrixInProof_2 dep → ℝ
  naturalInProof_13 : ι → ℕ
  move : (ι → ℤ) → subgroupEquiv
  mem : q ∈ K.level.idealNeZero
  integralIdentity : (A.pl q).integralIdentity Λ = 0
  hElimGt : LocMeasureCondition_4 frame infinitePlaceInProof_3 0
  size : ∀ α, infinitePlaceInProof_3 α ∈ K.level.sizes ∧ K.realInProof_15 ≤ infinitePlaceInProof_3 α
  completionIdentity : ∀ β, infinitePlaceInProof_3 (β, true) + K.realInProof_15 ≤ infinitePlaceInProof_3 (β, false)
  hMulLeLog_3 : ∀ l, τ l * K.J ≤ naturalInProof_13 l * Real.log (q : ℕ) ∧
    naturalInProof_13 l * Real.log (q : ℕ) ≤ 2 * K.J
  aevalIffIdentity_2 : move 0 = 1
  imageIdentity_2 : ∀ z, ExpCondition_31 K q naturalInProof_13 z →
    ExplicitBoundsCondition (submoduleInProof_91 (move z) frame) (G.finrankIdentity dep z frame) K.π
  evalBoundInProof : LogDistCondition_2 K q Λ
  top : LevelLogCondition K q Λ frame
  mvPolynomialInProof_4 : DepMatrixCondition_5 K q Λ frame infinitePlaceInProof_3
  small : ExpConditionSubgroupEquivCondition K q naturalInProof_13 Λ frame

def matrixDep_9 {dep : ι → ℕ} {N : ℕ} (q : ℕ) (PrimrecConstCondition : ι → ℕ) (z : ι → ℤ)
    (E : matrixInProof_2 dep → MixedSampleSpace → ZMod N) : matrixInProof_2 dep → MixedSampleSpace → ZMod N
  | (β, false) => fun ω => E (β, false) ω + (z (G.FamElimInrDepNilData.submatrixIdentity β) : ZMod N) * E (β, true) ω
  | (β, true) => fun ω => (q : ZMod N) ^ PrimrecConstCondition (G.FamElimInrDepNilData.submatrixIdentity β) * E (β, true) ω

abbrev primesSubmodule (A : ArithmeticGaussianGeometry) (n : ℕ) (σ : Type) :=
  ∀ P : Nat.Primes, (σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)) → (A.res P).M.Sub Unit

def DepCondition_13 {dep : ι → ℕ} (s t : FamElimInrDepNilData dep → ℝ≥0) : Prop :=
  (∀ β, s β ≤ 1 ∧ t β ≤ 1) ∧ ∃ β, 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β

namespace DepPrimesMatrixDepData
variable {K : LevelLevelData d n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : DepPrimesMatrixDepData K dep τ)

abbrev NatAbsMinCondition (z : ι → ℤ) : Prop := ExpCondition_31 K a.q a.naturalInProof_13 z

def IntegralIdentityFrameCondition (ω : ι → ℝ≥0) : Prop :=
  ∃ p : A.X a.q, (A.pl a.q).integralIdentity p = 0 ∧ LevelConditionDepCondition K a.q a.Λ a.frame ω p ∧
    ∀ z, a.NatAbsMinCondition z → (∀ l, ω l ≠ τ l → z l = 0) →
      Real.log (a.q : ℕ) * dist (a.move z • p) p ≤ K.logFinrank_3 10 * K.J

def DepConditionCondition_24 (x : G.DepTightData dep (ι → ℤ)) : Prop := a.NatAbsMinCondition x.y ∧ DepCondition_13 x.s x.t

def degLog (z : ι → ℤ) (T : A.M.Sub Unit) : ℝ := PrimesStepTheory.degLog d a.q (a.move z •
    a.Λ) T

def primesSubmoduleMatrix (z : ι → ℤ) (s t : FamElimInrDepNilData dep → ℝ≥0) (b : ℝ) : primesSubmodule A n (matrixInProof_2 dep) :=
  fun P E => (K.level.hResIdentity P (matrixDep_9 a.q a.naturalInProof_13 z E) (G.wt dep s t)).step b

def HasFDerivAtFderivCondition (T : A.M.Sub Unit) (U : primesSubmodule A n (matrixInProof_2 dep)) (ϱ : ℝ) (c : ℕ) : Prop :=
  A.IsStepGenerated T ∧ -d.deg T + 4 ≤ c * K.D₀ ∧ K.level.PrimesCardCondition_2 (c * K.μ) fun P => P ≠ a.q ∧
    ∀ E, ZModCondition_2 ((P : ℕ) ^ n) a.frame E (90 * K.π) → RealValuedLattice.rankDistance (A.red P T) (U P E) ≤ ϱ

def LevelSubgroupEquivCondition (U : primesSubmodule A n (matrixInProof_2 dep)) : Prop :=
  ∀ P ∈ K.level.idealNeZero, P ≠ a.q → ∀ E, IsUniformLocal (fun ω α => E α ω) →
    ∀ h : subgroupEquiv, (∀ α, moveVar h (E α) = E α) → ((A.res P).act.hom h).app Unit (U P E) = U P E

structure IterateClass where
  rep : (FamElimInrDepNilData dep → ℝ≥0) → (FamElimInrDepNilData dep → ℝ≥0) → A.M.F
  level : (FamElimInrDepNilData dep → ℝ≥0) → (FamElimInrDepNilData dep → ℝ≥0) → ℝ → ℤ
  repInProof_3 : ∀ s t, A.IsFiniteStepGenerated (rep s t)
  rep_spec : ∀ s t, (∀ β, s β ≤ 1 ∧ t β ≤ 1) → K.SupportMonomialCondition_5 (rep s t) ∧
    K.LevelCondition a.frame (G.wt dep s t) (rep s t) (K.logFinrank_3 60) 100 1 ∧
    d.D (rep s t) ≤
      K.logHeightFinrank_2 a.infinitePlaceInProof_3 (G.wt dep s t) + K.logFinrank_3 60 * K.levelLam * K.J ∧
    radius (rep s t).shiftByNegFirstMoment ≤ K.Q * K.levelLam ∧
    PrimesStepTheory.logInProof_34 d a.q a.Λ (rep s t) ≤ 2 * K.logFinrank_3 9 * K.levelLam * K.J
  hLevelBound : ∀ s t b, b * K.levelInProof_5 ≤ level s t b ∧
    level s t b ≤ b * K.levelInProof_5 + 2 * K.logFinrank_3 4
  hLe_43 : ∀ s t b, (∀ β, s β ≤ 1 ∧ t β ≤ 1) →
    -(K.logFinrank_3 4 * K.J) ≤ PrimesStepTheory.degLog d a.q a.Λ ((rep s t).step (level s t b))

variable {a}

def IterateClass.subInProof_29 (V : a.IterateClass) (x : G.DepTightData dep (ι → ℤ)) : A.M.Sub Unit :=
  PrimesStepTheory.subInProof_99 A (a.move x.y) ((V.rep x.s x.t).step (V.level x.s x.t x.β))

def IterateClass.primesSubmoduleMatrix_2 (V : a.IterateClass) (x : G.DepTightData dep (ι → ℤ)) :
    primesSubmodule A n (matrixInProof_2 dep) :=
  a.primesSubmoduleMatrix x.y x.s x.t (V.level x.s x.t x.β)

end DepPrimesMatrixDepData

end ExplicitBounds.PrimeLevels
