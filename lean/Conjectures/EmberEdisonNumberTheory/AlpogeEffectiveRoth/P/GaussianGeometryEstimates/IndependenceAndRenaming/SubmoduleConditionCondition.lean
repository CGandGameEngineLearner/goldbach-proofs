import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.CardRootAck

open scoped NNReal BigOperators
noncomputable section
namespace ExplicitBounds.DependsOnRenamingTheory
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ}

def DisjointRenamingCondition_2 (I : Finset MixedAlphabetIndex) (g : subgroupEquiv) : Prop := ∃ K : Finset MixedAlphabetIndex, Disjoint I K ∧ Renaming g.1 K

def SubmoduleResCondition (S : RootAckPrimesLogSizesData d n) (I : Finset MixedAlphabetIndex) (y : A.M.F) (e m : ℝ) : Prop :=
  S.PrimesCardCondition_2 m fun P => ∃ (Γ : Type) (E : MixedSampleSpace → Γ) (w : (A.res P).M.F), Indep E (ResidueGeometry.submoduleSize I) ∧
    (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def NatDegreeBoundedDegreeCondition_2 (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (F : σ → submoduleInProof_63) (y :
    A.M.F)
    (e p m : ℝ) : Prop :=
  S.PrimesCardCondition_2 m fun P => ∀ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 ((P : ℕ) ^ n) F E p →
    ∃ w : (A.res P).M.F, (∀ h : subgroupEquiv, (∀ α, moveVar h (E α) = E α) → h • w = w) ∧ dist (A.reduceFiltration P y) w ≤ e

def SubmoduleZModCondition_30 (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ] (I : Finset MixedAlphabetIndex)
    (F : σ → submoduleInProof_63) (g : subgroupEquiv) (p m : ℝ) : Prop :=
  S.PrimesCardCondition_2 m fun P => ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), ZModCondition_2 ((P : ℕ) ^ n) F E p ∧
    Indep (fun ω α => moveVar g⁻¹ (E α) ω) (ResidueGeometry.submoduleSize I)

structure NumberFieldOrderReductionCondition (S : RootAckPrimesLogSizesData d n) (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) (a a' μ : ℝ) : Prop where
  box : ∀ y z : A.M.F, S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 z → Φ y + Φ z - μ ≤ Φ (y ⊞₂ z)
  inv : ∀ (g : subgroupEquiv) (y : A.M.F), DisjointRenamingCondition_2 I g → S.NumberFieldLogHeightCondition_3 y → Φ y - a' * radius y.shiftByNegFirstMoment ≤ Φ (g • y)
  le : ∀ y : A.M.F, S.NumberFieldLogHeightCondition_3 y → Φ y ≤ a * radius y.shiftByNegFirstMoment

def SubmoduleSubgroupEquivCondition_12 : Prop :=
  ∀ {Γ : Type} (E : MixedSampleSpace → Γ) (I K K' : Finset MixedAlphabetIndex) (g : subgroupEquiv), Disjoint I (K ∪ K') → Disjoint K' K →
    DependsOn E ((I ∪ K : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) → ResidueGeometry.EquivPermCondition g K K' →
      Indep E (ResidueGeometry.submoduleSize I) →
    Indep (moveVar g E) E ∧ Indep (ResidueGeometry.pairVariables (moveVar g E) E) (ResidueGeometry.submoduleSize I)

def MetricSpaceMulActionCondition_2 : Prop :=
  ∀ {X : Type} [MetricSpace X] [MulAction subgroupEquiv X] [IsIsometricSMul subgroupEquiv X] {Γ : Type} (E : MixedSampleSpace → Γ)
    (w : X) (g g' : subgroupEquiv), (∀ h : subgroupEquiv, moveVar h E = E → h • w = w) → Indep (moveVar g E) E →
    Indep (moveVar g' E) E → dist w (g • w) = dist w (g' • w)

def SubgroupEquivDisjointCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} (y : A.M.F), A.IsFiniteStepGenerated y → ∀ N : Finset MixedAlphabetIndex, ∃ (g : subgroupEquiv)
    (N' : Finset MixedAlphabetIndex), Disjoint N N' ∧ dist y (g • y) ^ 2 = 2 * radius y.shiftByNegFirstMoment ^ 2 ∧
    ∀ {Γ : Type} (E : MixedSampleSpace → Γ), DependsOn E (N : Set MixedAlphabetIndex) → DependsOn (moveVar g E) (N' : Set MixedAlphabetIndex)

def RootAckCardCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (I : Finset MixedAlphabetIndex) (y : A.M.F) (e m : ℝ),
    S.NumberFieldLogHeightCondition_3 y → SubmoduleResCondition S I y e m → 0 ≤ e → m + 2 * S.rootAck_2 < S.idealNeZero.card →
    ∃ g : subgroupEquiv, DisjointRenamingCondition_2 I g ∧ radius (y ⊞₂ g • y).shiftByNegFirstMoment ≤ Real.sqrt 2 * radius y.shiftByNegFirstMoment + (4 * e +
        S.dimCondition_2) ∧
      SubmoduleResCondition S I (y ⊞₂ g • y) (2 * e + S.dimCondition_2) (m + S.rootAck_2)

def SumIdentityCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (I : Finset MixedAlphabetIndex) (Φ : A.M.F → ℝ) (a a'
      μ : ℝ),
    NumberFieldOrderReductionCondition S I Φ a a' μ → 0 ≤ a → 0 ≤ a' → 0 ≤ μ → 0 ≤ S.rootAck_2 → ∀ (j : ℕ) (y : A.M.F) (ρ :
        ℕ)
      (D e m : ℝ), A.IsFiniteStepGenerated y → BinaryForms.IsIntegerStepWithin y ρ → d.D y ≤ D → 2 ^ j * ρ ≤ S.dimCondition →
      2 ^ j * (D + 2 * S.rootAck * (S.dimCondition : ℝ) ^ 2) ≤ S.ackCondition → SubmoduleResCondition S I y
          e m → 0 ≤ e →
      m + 2 * j * S.rootAck_2 < S.idealNeZero.card →
      Φ y ≤ (a / Real.sqrt 2 ^ j + 2 * a') * radius y.shiftByNegFirstMoment + 4 * j * (a + 2 * a') * (e +
          S.dimCondition_2) + μ

def ExplicitBoundsCondition_28 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) (I : Finset MixedAlphabetIndex) (y : A.M.F) (e m e' m'
      : ℝ),
    SubmoduleResCondition S I y e m → e ≤ e' → m ≤ m' → SubmoduleResCondition S I y e' m'

def NeZeroSubmoduleCondition_13 : Prop :=
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q] (V : σ → submoduleInProof_63) (I I' : Finset
      MixedAlphabetIndex)
    (E₀ : σ → MixedSampleSpace → ZMod q) (p : ℝ), (∀ α, DependsOn (V α) (I' : Set MixedAlphabetIndex)) → Disjoint I I' →
    ZModCondition_2 q V E₀ p →
      ∃ E : σ → MixedSampleSpace → ZMod q, ZModCondition_2 q V E p ∧ Indep (fun ω α => E α ω) (ResidueGeometry.submoduleSize I)

def SubgroupEquivCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (I : Finset MixedAlphabetIndex) (F : σ → submoduleInProof_63) (g : subgroupEquiv) (y : A.M.F) (e p m m' : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m
        →
    SubmoduleZModCondition_30 S I F g p m' → SubmoduleResCondition S I (g⁻¹ • y) e (m + m')

def PrimesSubmodulePrimesCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    {τ : Type} [Fintype τ] [DecidableEq τ] (F : σ → submoduleInProof_63) (Z : τ → submoduleInProof_63) (w :
        SubalgebraDifferentiableOnCondition.primesSubmodule_2 A n τ) (y : A.M.F)
      (e p m m' : ℝ) (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    SubalgebraDifferentiableOnCondition.HasFDerivAtFderivCondition S Z w y e p m → SubalgebraDifferentiableOnCondition.SubgroupEquivLocCondition_2 S w → S.PrimesCardCondition_2 m'
        (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (F α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Z β ω : ZMod ((P : ℕ) ^ n))) →
    NatDegreeBoundedDegreeCondition_2 S F y e p (m + m')

def RootAckCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → submoduleInProof_63) (y y' : A.M.F) (e e' p m m' : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → NatDegreeBoundedDegreeCondition_2 S F y' e' p
        m' →
    S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' → NatDegreeBoundedDegreeCondition_2 S F (y ⊞₂ y') (e + e' + S.dimCondition_2) p (m + m' +
        S.rootAck_2)

def SubmoduleCondition_26 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → submoduleInProof_63) (y : A.M.F) (e p m : ℝ) (ξ : ℝ≥0), NatDegreeBoundedDegreeCondition_2 S F y e p m →
    NatDegreeBoundedDegreeCondition_2 S F (ξ • y) (ξ * e) p m

def SubmoduleDistCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → submoduleInProof_63) (y y' : A.M.F) (e e' p m : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → dist y' y ≤ e' →
    NatDegreeBoundedDegreeCondition_2 S F y' (e + e') p m

def SubmoduleCondition_24 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → submoduleInProof_63) (y : A.M.F) (e p m e' p' m' : ℝ), NatDegreeBoundedDegreeCondition_2 S F y e p m → e ≤ e' → p' ≤ p → m
        ≤ m' →
    NatDegreeBoundedDegreeCondition_2 S F y e' p' m'

def SubmoduleLipschitzWithCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
    (F : σ → submoduleInProof_63) (y : A.M.F) (e p m : ℝ) (φ : ℝ → ℝ) (hφ : ArithmeticProofFramework.L2Filtration.PrimesPminLogPminData φ), LipschitzWith 1
        φ →
    NatDegreeBoundedDegreeCondition_2 S F y e p m → NatDegreeBoundedDegreeCondition_2 S F (ArithmeticProofFramework.L2Filtration.comp φ hφ y) e p m

def SubmoduleConditionCondition_44 : Prop :=
  SubmoduleSubgroupEquivCondition_12 ∧ MetricSpaceMulActionCondition_2 ∧ SubgroupEquivDisjointCondition_2 ∧ RootAckCardCondition ∧ SumIdentityCondition ∧ ExplicitBoundsCondition_28 ∧
    NeZeroSubmoduleCondition_13 ∧ SubgroupEquivCondition_4 ∧ PrimesSubmodulePrimesCondition ∧ RootAckCondition_2 ∧ SubmoduleCondition_26 ∧ SubmoduleDistCondition ∧
    SubmoduleCondition_24 ∧ SubmoduleLipschitzWithCondition

end ExplicitBounds.DependsOnRenamingTheory
