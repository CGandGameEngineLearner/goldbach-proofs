import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ScalarColumnImageDistCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.InjectiveGtMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.CAT0Geometry.TendstoLimUnderEqGe2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExpIsUnitCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.SubmoduleCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.NeZeroSubmoduleCondition

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

def SubmodulePrimesSubmoduleCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (e' p' m' : ℝ),
      HasFDerivAtFderivCondition S Z w y e p m → e ≤ e' → p' ≤ p → m ≤ m' → HasFDerivAtFderivCondition S Z w y e' p' m'

theorem explicitBounds_54 : SubmodulePrimesSubmoduleCondition_2 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP logHeightInProof_8 E hE => (h P hP logHeightInProof_8 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

def SubmodulePrimesSubmoduleCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ), HasFDerivAtFderivCondition S Z w y e p m →
      HasFDerivAtFderivCondition S Z (fun P E => (w P E).shiftByNegFirstMoment) y.shiftByNegFirstMoment e p m

theorem liftDistBound : SubmodulePrimesSubmoduleCondition_3 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  rw [ResidueGeometry.Lift.resIdentity_6]
  exact (L2Filtration.distBound_2 (show ArithmeticProofFramework.totalRank ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
    (h P hP logHeightInProof_8 E hE)

def SubmodulePrimesSubmoduleCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (Z' : σ → submoduleInProof_63) (π :
          ℝ),
      HasFDerivAtFderivCondition S Z w y e p m → ExplicitBoundsCondition Z Z' π → HasFDerivAtFderivCondition S Z' w y e (p - π) m

theorem submoduleCondition_33 : SubmodulePrimesSubmoduleCondition := by
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => h P hP logHeightInProof_8 E ?_⟩
  simpa using addBoundAddLeAdd _ Z' Z E (p - π) π hE (submoduleCondition_13 Z Z' π hoff)

def DistCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (y' : A.M.F) (e' : ℝ),
      HasFDerivAtFderivCondition S Z w y e p m → dist y' y ≤ e' → HasFDerivAtFderivCondition S Z w y' (e + e') p m

theorem distCondition_2 : DistCondition_7 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  have hred : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) (w P E), h P hP logHeightInProof_8 E hE]

def DistCondition_8 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (w' : primesSubmodule_2 A n σ) (e' :
          ℝ),
      HasFDerivAtFderivCondition S Z w y e p m →
    (∀ P ∈ S.idealNeZero, ∀ E, IsUniformLocal (fun ω α => E α ω) → dist (w P E) (w' P E) ≤ e') →
        HasFDerivAtFderivCondition S Z w' y (e + e') p m

theorem distCondition_4 : DistCondition_8 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  linarith [dist_triangle (A.reduceFiltration P y) (w P E) (w' P E), h P hP logHeightInProof_8 E hE, hw P hP E hE.1]

def LocSubgroupEquivCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ), HasFDerivAtFderivCondition S Z w y e p m →
      SubgroupEquivLocCondition_2 S w → (∀ α, Loc (Z α)) →
    S.PrimesCardCondition_2 m fun P => ∀ (g : subgroupEquiv) E, ZModCondition_2 ((P : ℕ) ^ n) (submoduleInProof_91 g Z) E p →
        dist (A.reduceFiltration P (g • y)) (w P E) ≤ e

theorem eIdentityHE : LocSubgroupEquivCondition_2 := by
  intro A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 g E hE => ?_⟩
  have hZImpl : submoduleInProof_91 g⁻¹ (submoduleInProof_91 g Z) = Z := funext
      fun α => ResidueGeometry.ILeSqrtOfSqLeTheory.eIdentity g (Z α)
  have hEImpl : ZModCondition_2 ((P : ℕ) ^ n) Z (fun α => moveVar g⁻¹ (E α)) p := by
    simpa [hZImpl] using locZMod _ (submoduleInProof_91 g Z) E p hE (fun α => (hL α).locInProof g) g⁻¹
  have hEE : (fun α => moveVar g (moveVar g⁻¹ (E α))) = E := funext fun α => by
    simpa using ResidueGeometry.ILeSqrtOfSqLeTheory.eIdentity g⁻¹ (E α)
  have key := hw P hP (fun α => moveVar g⁻¹ (E α)) g hEImpl.1
  rw [hEE] at key
  have hred : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := ArithmeticGaussianGeometry.resIdentity_5 P g y
  rw [← key, hred, _root_.dist_smul]
  exact h P hP logHeightInProof_8 _ hEImpl

def SubgroupEquivLocCondition_3 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (g : subgroupEquiv), HasFDerivAtFderivCondition S Z w y e
          p m →
      SubgroupEquivLocCondition_2 S w → (∀ α, Loc (Z α)) → HasFDerivAtFderivCondition S (submoduleInProof_91 g Z) w (g • y) e p m

theorem explicitBounds_76 : SubgroupEquivLocCondition_3 := by
  intro A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h⟩ := eIdentityHE S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP logHeightInProof_8 E hE => h P hP logHeightInProof_8 g E hE⟩

def PrimesZModCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      {τ : Type} [Fintype τ] [DecidableEq τ] (Z : σ → submoduleInProof_63) (Y : τ → submoduleInProof_63) (v :
          primesSubmodule_2 A n τ)
      (y : A.M.F) (e p m m' : ℝ)
    (Φ : ∀ P : Nat.Primes, (σ → ZMod ((P : ℕ) ^ n)) →+ (τ → ZMod ((P : ℕ) ^ n))),
    HasFDerivAtFderivCondition S Y v y e p m →
    S.PrimesCardCondition_2 m' (fun P => Function.Surjective (Φ P) ∧
      ∀ ω, Φ P (fun α => (Z α ω : ZMod ((P : ℕ) ^ n))) = fun β => (Y β ω : ZMod ((P : ℕ) ^ n))) →
    HasFDerivAtFderivCondition S Z (fun P E => v P fun β ω => Φ P (fun α => E α ω) β) y e p (m + m')

theorem leRfl_16 : PrimesZModCondition := by
  intro A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ h hΦ
  refine primesCondition_3 S _ _ _ _ (primesCondition S _ _ _ _ h hΦ) le_rfl fun P _ hP E hE => ?_
  exact hP.1 _ (pushNotInProof_5 _ Z E p Y (Φ P) hE hP.2.1 hP.2.2)

def PrimesResCondition_2 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (f : A.M.F → A.M.F)
      (mvPolynomialPowerSeries : ∀ P : Nat.Primes, (A.res P).M.F → (A.res P).M.F),
    (∀ P ∈ S.idealNeZero, LipschitzWith 1 (mvPolynomialPowerSeries P)) → (∀ P ∈ S.idealNeZero, ∀ x, A.reduceFiltration P (f x) = mvPolynomialPowerSeries P (A.reduceFiltration P
        x)) →
    HasFDerivAtFderivCondition S Z w y e p m → HasFDerivAtFderivCondition S Z (fun P E => mvPolynomialPowerSeries P (w P E)) (f y) e p m

theorem distLeMul_56 : PrimesResCondition_2 := by
  intro A d n S σ _ _ Z w y e p m f mvPolynomialPowerSeries hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP logHeightInProof_8 E hE)

def SubmodulePrimesSubmoduleCondition_4 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (w' : primesSubmodule_2 A n σ) (y' :
          A.M.F)
      (e' m' : ℝ),
    HasFDerivAtFderivCondition S Z w y e p m → HasFDerivAtFderivCondition S Z w' y' e' p m' → S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' →
    HasFDerivAtFderivCondition S Z
        (fun P E => w P E ⊞₂ w' P E) (y ⊞₂ y') (e + e' + S.dimCondition_2) p (m + m' + S.rootAck_2)

theorem hyHyPrimes : SubmodulePrimesSubmoduleCondition_4 := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' h h' hy hy'
  refine primesCondition_3 S _ _ _ _ (primesCondition S _ _ _ _ (primesCondition S _ _ _ _ h h')
    (hyPrimes S y y' hy hy')) le_rfl fun P _ ⟨⟨hw, hw'⟩, ht⟩ E hE => ?_
  linarith [hw E hE, hw' E hE, ht.2.1, distBound (A.reduceFiltration P y) (A.reduceFiltration P y') (w P E) (w' P E),
    dist_triangle (A.reduceFiltration P (y ⊞₂ y')) (A.reduceFiltration P y ⊞₂ A.reduceFiltration P y') (w P E ⊞₂ w' P E)]

def MCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (w : primesSubmodule_2 A n σ) (y : A.M.F) (e p m : ℝ) (w' : primesSubmodule_2 A n σ) (y' :
          A.M.F)
      (e' m' m'' : ℝ),
    HasFDerivAtFderivCondition S Z w y e p m → HasFDerivAtFderivCondition S Z w' y' e' p m' → S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' → AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m'' →
    m + m' + m'' + S.rootAck_2 < S.idealNeZero.card →
    ∃ P ∈ S.idealNeZero, ∃ E, IsUniformLocal
        (fun ω α => E α ω) ∧ |dist y y' - dist (w P E) (w' P E)| ≤ e + e' + S.dimCondition_2

theorem mCondition : MCondition := by
  intro A d n S σ _ _ Z w y e p m w' y' e' m' m'' h h' hy hy' hZImpl hlt
  obtain ⟨P, hP, ⟨⟨hw, hw'⟩, ⟨E, hE⟩⟩, ht⟩ := cardModCast S _ _
    (primesCondition S _ _ _ _ (primesCondition S _ _ _ _ (primesCondition S _ _ _ _ h h') hZImpl)
      (hyPrimes S y y' hy hy')) hlt
  have hred : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul y y'
  refine ⟨P, hP, E, hE.1, abs_le.2 ⟨?_, ?_⟩⟩ <;>
  linarith [hw E hE, hw' E hE, ht.2.2.1,
    dist_triangle4 (w P E) (A.reduceFiltration P y) (A.reduceFiltration P y') (w' P E),
    dist_triangle4 (A.reduceFiltration P y) (w P E) (w' P E) (A.reduceFiltration P y'), dist_comm (w P E) (A.reduceFiltration P y),
    dist_comm (w' P E) (A.reduceFiltration P y')]

end ExplicitBounds.SubalgebraDifferentiableOnCondition
