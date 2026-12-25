module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.L2FiltrationFlat
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.MatrixBound

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
open RadialMetricAction L2Filtration
variable {L : Type*} [CompleteRankLattice L]

def measureInProof_8 (c : ℝ) : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac c + Measure.dirac (-c))

theorem measureEqIndicator (c : ℝ) (s : Set ℝ) : measureInProof_8 c s = (s.indicator 1 c + s.indicator 1 (-c)) / 2 := by
  simp [measureInProof_8, ENNReal.div_eq_inv_mul, mul_add]

instance (c : ℝ) : IsProbabilityMeasure (measureInProof_8 c) :=
  ⟨by rw [measureEqIndicator, indicator_univ, Pi.one_apply, Pi.one_apply, one_add_one_eq_two,
    ENNReal.div_self (by simp) (by simp)]⟩

theorem measureEqAdd (c a : ℝ) :
    (measureInProof_8 c).real (Ici a) = ((if a ≤ c then 1 else 0) + if a ≤ -c then 1 else 0) / 2 := by
  rw [Measure.real, measureEqIndicator]
  by_cases h : a ≤ c <;> by_cases h' : a ≤ -c <;> simp [h, h', one_add_one_eq_two, ENNReal.div_self]

def mulMemOfReal (S : L) : L2Filtration L := (ofLatticeElement S).shift (-(1 / 2))

theorem stepEqBot_8 (S : L) (a : ℝ) : (mulMemOfReal S).step a = if a ≤ -(1 / 2) then ⊤ else if a ≤ 1 / 2 then S else ⊥ := by
  rw [mulMemOfReal, natAbsEqStep, stepEqBot_2]
  congr 1
  · exact propext ⟨fun h => by linarith, fun h => by linarith⟩
  · congr 1
    exact propext ⟨fun h => by linarith, fun h => by linarith⟩

theorem lowIteEqLeft_2 (S : L) : LowStepFtopData (mulMemOfReal S) (1 / 2) where
  low a ha := by rw [stepEqBot_8, ite_eq_left ha]
  high a ha := by rw [stepEqBot_8, ite_eq_right (by linarith), ite_eq_right ha.not_ge]

theorem matrixIdentity_533 (z : L2Filtration L) (S : L) : conePairing z (mulMemOfReal S) = conePairing z (ofLatticeElement S) - z.firstMoment / 2 := by
  rw [mulMemOfReal, matrixIdentity_26]; ring

theorem matrixIdentity_286 {S T U : L} (hS : val (U ⊓ S) = val U / 2) (hT : val (U ⊓ T) = val U / 2) :
    PairingsCancelAt (mulMemOfReal S) (mulMemOfReal T) U := by
  rw [PairingsCancelAt, matrixIdentity_533, matrixIdentity_533, matrixIdentity_29, matrixIdentity_29, matrixIdentityEq, hS, hT]; ring

variable (hm : totalRank L = 1) {S T : L} (hS : val S = 1 / 2)
include hm hS

theorem valueEqZero_746 : (mulMemOfReal S).firstMoment = 0 := by rw [mulMemOfReal, natAbsEqAdd, matrixIdentityEq, hm, hS]; ring

theorem matrixEqSub_4 (hT : val T = 1 / 2) : conePairing (mulMemOfReal S) (mulMemOfReal T) = val (S ⊓ T) - 1 / 4 := by
  rw [matrixIdentity_533, valueEqZero_746 hm hS, matrixIdentity, matrixIdentity_533, matrixIdentity_29, matrixIdentityEq, hT, inf_comm]; ring

theorem sqEqSqValueNonnegEq_3 : radius (mulMemOfReal S) = 1 / 2 := by
  refine (sq_eq_sq₀ (valueNonneg _) (by norm_num)).1 ?_
  rw [← matrixEqPow, matrixEqSub_4 hm hS hS, inf_idem, hS]; norm_num

theorem valBot (hT : val T = 1 / 2) (h : S ⊓ T = ⊥) : IsOpposite (mulMemOfReal S) (mulMemOfReal T) :=
  valueEqZero_68 (by rw [sqEqSqValueNonnegEq_3 hm hS, sqEqSqValueNonnegEq_3 hm hT])
    (by rw [matrixEqSub_4 hm hS hT, h, CompleteRankLattice.val_bot, sqEqSqValueNonnegEq_3 hm hS]; norm_num)

theorem subEqStep : (mulMemOfReal S).rankMeasure = measureInProof_8 (1 / 2) :=
  measureExtOfIciEq _ fun a => by
    rw [measureEqAdd, stepEqBot_8]
    by_cases h : a ≤ -(1 / 2)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_left (by linarith), ← totalRank, hm]; norm_num
    · by_cases h' : a ≤ 1 / 2 <;> simp only [h, h', ite_true, ite_false, hS, CompleteRankLattice.val_bot] <;> norm_num

omit hm hS

theorem measureIdentity_27 {x : L2Filtration L} {r : ℝ} (hx : x.rankMeasure = measureInProof_8 r) {c : ℝ≥0} (hc : c ≠ 0) :
    (c • x).rankMeasure = measureInProof_8 (c * r) :=
  measureExtOfIciEq _ fun a => by
    have pos : (0 : ℝ) < c := by positivity
    simp only [stepBoundInProof hc, ← rankMeasure_Ici_eq_val_step, hx, measureEqAdd, div_le_iff₀' pos, mul_neg]

theorem LowStepFtopData.box {x y : L2Filtration L} {R R' : ℝ} (hx : LowStepFtopData x R) (hy : LowStepFtopData y R') : LowStepFtopData (x ⊞₂ y) (R + R') where
  low a ha := top_unique <| by
    refine le_trans ?_ ((x ⊞₂ y).anti (ha.trans_eq (neg_add R R')))
    simpa [hx.low _ le_rfl, hy.low _ le_rfl] using stepBoundInProof_3 x y (-R) (-R')
  high a ha := bot_unique <| by
    refine (stepBoundInProof_5 (z := const (R + R')) (fun b c => ?_) a).trans (constEqBot_3 ha).le
    by_cases hb : R < b
    · simp [hx.high b hb]
    by_cases hc : R' < c
    · simp [hy.high c hc]
    rw [constEqTop_2 (by linarith)]
    exact le_top

theorem LowStepFtopData.isometryOfDistEq {L' : Type*} [CompleteRankLattice L'] (f : L →o L') (hvImpl) (ht) {x : L2Filtration L} {R : ℝ} (hx : LowStepFtopData x R) :
    LowStepFtopData (mapRankPreserving f hvImpl ht x) R where
  low a ha := by rw [stepIdentity_2, hx.low a ha, ht]
  high a ha := by rw [stepIdentity_2, hx.high a ha, botIdentity_2 f hvImpl]

theorem realEqStep_3 (x : L2Filtration L) {a b : ℝ} (h : a ≤ b) : x.rankMeasure.real (Ico a b) = val (x.step a) - val (x.step b) := by
  rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 h) measurableSet_Ici, rankMeasure_Ici_eq_val_step, rankMeasure_Ici_eq_val_step]
end ArithmeticProofFramework.ResidueGeometry.DiracSFiniteTheory
