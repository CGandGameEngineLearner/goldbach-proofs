import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.MCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.ExplicitBoundsCondition2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SubHI
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.MapDegreeDefects.ScalarColumnImage

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.SubalgebraDifferentiableOnCondition

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction

section mInProof_4

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} {S : RootAckPrimesLogSizesData d n} {σ : Type} [Fintype σ] [DecidableEq
    σ]

private theorem eBound_15 {P : Nat.Primes} (hP : P ∈ S.idealNeZero)
    {E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n)} (hU : IsUniformLocal fun ω α => E α ω) {a : σ × Fin n → ℝ≥0}
    {y : A.M.F} {e : ℝ} (hd : dist (A.reduceFiltration P y) (S.matrixNeZero P E a) ≤ e) : |y.firstMoment| ≤ e := by
  have h := L2Filtration.subLeDist_2 (L := (A.res P).M.Sub Unit) (A.res P).mass (A.reduceFiltration P y)
    (S.matrixNeZero P E a)
  rw [ArithmeticGaussianGeometry.resIdentity_2, (S.lamInProof_16 P hP).mean E a hU, sub_zero] at h
  exact h.trans hd

private theorem zModLeDist_4 {Z : σ → submoduleInProof_63} {a b : σ × Fin n → ℝ≥0}
    {y y' : A.M.F} {e e' p m m' m'' : ℝ} (h : ExplicitBoundsCondition_2 S Z a y e p m)
    (h' : ExplicitBoundsCondition_2 S Z b y' e' p m') (hy : S.NumberFieldLogHeightCondition_3 y) (hy' : S.NumberFieldLogHeightCondition_3 y')
    (hF : AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m'') (hlt : m + m' + m'' + S.rootAck_2 < S.idealNeZero.card) :
    ∃ P ∈ S.idealNeZero, ∃ E : σ → MixedSampleSpace → ZMod ((P : ℕ) ^ n), (IsUniformLocal fun ω α => E α ω) ∧
      dist (A.reduceFiltration P y) (S.matrixNeZero P E a) ≤ e ∧ dist (A.reduceFiltration P y') (S.matrixNeZero P E b) ≤ e' ∧
      dist y y' ≤ dist (A.reduceFiltration P y) (A.reduceFiltration P y') + S.dimCondition_2 ∧
      conePairing (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ conePairing y y' + S.dimCondition_2 ^ 2 / 2 := by
  have hM := primesCondition S _ _ _ _ (primesCondition S _ _ _ _ (primesCondition S _ _ _ _ h h') hF)
    (hyPrimes S y y' hy hy')
  obtain ⟨P, hP, ⟨⟨h₁, h₂⟩, E, hE⟩, -, -, hd, hip⟩ := cardModCast S _ _ hM (by linarith)
  exact ⟨P, hP, E, hE.1, h₁ E hE, h₂ E hE, hd, hip⟩

end mInProof_4

def SubmoduleCondition_64 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m → ExplicitBoundsCondition_2 S Z b y' e' p m' → S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' →
    ExplicitBoundsCondition_2 S Z (a + b) (y ⊞₂ y') (e + e' + S.dimCondition_2) p (m + m' + S.rootAck_2)

theorem submoduleCondition_40 : SubmoduleCondition_64 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' h h' hy hy'
  obtain ⟨B, hB, hT⟩ := hyHyPrimes S Z _ y e p m _ y' e' m' h h' hy hy'
  refine ⟨B, hB, fun P hP logHeightInProof_8 E hE => ?_⟩
  change dist (A.reduceFiltration P (y ⊞₂ y')) (S.matrixNeZero P E (a + b)) ≤ _
  rw [(S.lamInProof_16 P hP).add E a b hE.1]
  exact hT P hP logHeightInProof_8 E hE

def SubmoduleMCondition_5 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m → ExplicitBoundsCondition_2 S Z b y' e' p m' → S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' →
        AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m'' →
    m + m' + m'' + S.rootAck_2 < S.idealNeZero.card →
    |dist y y' - extIffInProof S a b| ≤ e + e' + S.dimCondition_2 ∧
      |conePairing y y' - extIffInProof_2 S (fun x => (a x : ℝ)) fun x =>
               (b x : ℝ)| ≤ e * extIffInProof S b 0 + e' * radius y + S.dimCondition_2 ^ 2 / 2

theorem submoduleMCondition : SubmoduleMCondition_5 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  obtain ⟨P, hP, E, hU, d₁, d₂, hd, hip⟩ := zModLeDist_4 h h' hy hy' hF hlt
  obtain ⟨hdist, -, transvectionInProof_6⟩ := matrixLam S P E a b hP hU
  have hnb := (matrixLam S P E b a hP hU).2.1
  have hlip : dist (A.reduceFiltration P y) (A.reduceFiltration P y') ≤ dist y y' := by
    simpa using (ArithmeticGaussianGeometry.distBound_3 P).dist_le_mul y y'
  have hMatrixIdentity_9 := ArithmeticGaussianGeometry.matrixBound_4 P y y'
  constructor
  · have q := dist_dist_dist_le (A.reduceFiltration P y) (A.reduceFiltration P y') (S.matrixNeZero P E a) (S.matrixNeZero P E b)
    rw [Real.dist_eq] at q
    replace q := abs_le.1 q
    rw [← hdist, abs_le]
    constructor <;> linarith [q.1, q.2]
  · have i₁ := abs_le.1 (matrixLeDist_2 (A.reduceFiltration P y) (A.reduceFiltration P y') (S.matrixNeZero P E b))
    have i₂ := abs_le.1 (matrixLeDist_2 (S.matrixNeZero P E b) (A.reduceFiltration P y) (S.matrixNeZero P E a))
    rw [matrixIdentity (S.matrixNeZero P E b), matrixIdentity (S.matrixNeZero P E b), hnb] at i₂
    rw [ArithmeticGaussianGeometry.resIdentity_3] at i₁
    have m₁ : radius y * dist (A.reduceFiltration P y') (S.matrixNeZero P E b) ≤ e' * radius y := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₂ (valueNonneg _)
    have m₂ : extIffInProof S b 0 * dist (A.reduceFiltration P y) (S.matrixNeZero P E a) ≤ e * extIffInProof S b 0 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right d₁ (Real.sqrt_nonneg _)
    rw [← transvectionInProof_6, abs_le]
    generalize S.dimCondition_2 ^ 2 / 2 = t at hip ⊢
    constructor <;> linarith [i₁.1, i₁.2, i₂.1, i₂.2]

def SubmoduleMCondition_6 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a : σ × Fin n → ℝ≥0) (y : A.M.F) (e p m m'' : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m → AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m'' → m + m'' < S.idealNeZero.card →
    |radius y - extIffInProof S a 0| ≤ e ∧ |radius y.shiftByNegFirstMoment - extIffInProof S a 0| ≤ e ∧ |y.firstMoment| ≤ e

theorem submoduleMCondition_3 : SubmoduleMCondition_6 := by
  intro A d n S σ _ _ Z a y e p m m'' h hF hlt
  obtain ⟨P, hP, hT, E, hE⟩ := cardModCast S _ _ (primesCondition S _ _ _ _ h hF) hlt
  have hd : dist (A.reduceFiltration P y) (S.matrixNeZero P E a) ≤ e := hT E hE
  have hn := (matrixLam S P E a a hP hE.1).2.1
  have hm : (S.matrixNeZero P E a).firstMoment = 0 := (S.lamInProof_16 P hP).mean E a hE.1
  have hyc : A.reduceFiltration P y.shiftByNegFirstMoment = (A.reduceFiltration P y).shiftByNegFirstMoment := by
    rw [show y.shiftByNegFirstMoment = y.shift (-y.firstMoment) from rfl, ArithmeticGaussianGeometry.resIdentity_9, ← ArithmeticGaussianGeometry.resIdentity_2 P y]
    rfl
  have hXInProof : (S.matrixNeZero P E a).shiftByNegFirstMoment = S.matrixNeZero P E a := by
    rw [show (S.matrixNeZero P E a).shiftByNegFirstMoment = (S.matrixNeZero P E a).shift (-(S.matrixNeZero P E a).firstMoment) from rfl, hm,
        neg_zero]
    simp
  refine ⟨?_, ?_, eBound_15 hP hE.1 hd⟩
  · rw [← ArithmeticGaussianGeometry.resIdentity_3 P y, ← hn]
    exact (abs_dist_sub_le _ _ 0).trans hd
  · rw [← ArithmeticGaussianGeometry.resIdentity_3 P y.shiftByNegFirstMoment, hyc, ← hn, ← hXInProof]
    exact (abs_dist_sub_le _ _ 0).trans
      ((L2Filtration.distBound_2 (L := (A.res P).M.Sub Unit) (A.res P).mass _ _).trans hd)

def SubmoduleMCondition_7 : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {n : ℕ} (S : RootAckPrimesLogSizesData d n) {σ : Type} [Fintype σ] [DecidableEq σ]
      (Z : σ → submoduleInProof_63) (a b : σ × Fin n → ℝ≥0) (y y' : A.M.F) (e e' p m m' m'' : ℝ),
    ExplicitBoundsCondition_2 S Z a y e p m → ExplicitBoundsCondition_2 S Z b y' e' p m' → S.NumberFieldLogHeightCondition_3 y → S.NumberFieldLogHeightCondition_3 y' →
        AddSubmonoidIsOpenIsOpenAnalyticOn S Z p m'' →
    m + m' + m'' + S.rootAck_2 < S.idealNeZero.card →
    |conePairing y.shiftByNegFirstMoment y'.shiftByNegFirstMoment - extIffInProof_2 S (fun x => (a x : ℝ)) fun x =>
             (b x : ℝ)| ≤ e * extIffInProof S b 0 + e' * radius y + S.dimCondition_2 ^ 2 / 2 + e * e'

theorem submoduleMCondition_2 : SubmoduleMCondition_7 := by
  intro A d n S σ _ _ Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt
  have hip := abs_le.1 (submoduleMCondition S Z a b y y' e e' p m m' m'' h h' hy hy' hF hlt).2
  obtain ⟨P, hP, E, hU, d₁, d₂, -⟩ := zModLeDist_4 h h' hy hy' hF hlt
  have hymImpl := eBound_15 hP hU d₁
  have hprodImpl := abs_le.1 <| (abs_mul y.firstMoment y'.firstMoment).trans_le <|
    mul_le_mul hymImpl (eBound_15 hP hU d₂) (abs_nonneg _) ((abs_nonneg _).trans hymImpl)
  rw [L2Filtration.matrixIdentity_23 (show ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 from A.mass), abs_le]
  generalize S.dimCondition_2 ^ 2 / 2 = t at hip ⊢
  constructor <;> linarith [hip.1, hip.2, hprodImpl.1, hprodImpl.2]

end ExplicitBounds.SubalgebraDifferentiableOnCondition
