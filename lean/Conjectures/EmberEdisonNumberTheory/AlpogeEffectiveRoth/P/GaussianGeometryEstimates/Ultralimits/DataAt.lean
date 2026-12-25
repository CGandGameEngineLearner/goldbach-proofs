module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.SubfieldLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
open IndepCondition (valueEqZero_7)

def submoduleInProof_112 (m : ℕ) (ℓ : Nat.Primes) : ℝ := Real.log ℓ / Real.log m

theorem submoduleNonneg (m : ℕ) (ℓ : Nat.Primes) : 0 ≤ submoduleInProof_112 m ℓ :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

theorem factorizationStrictBound {m : ℕ} (ℓ : valueEqZero_7 m) : (0 : ℝ) < m.factorization ℓ.1 := by
  have mem : (ℓ.1 : ℕ) ∈ m.factorization.support := Finset.mem_subtype.1 ℓ.2
  exact_mod_cast Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 mem)

theorem submodulePos_2 {m : ℕ} (ℓ : valueEqZero_7 m) : 0 < submoduleInProof_112 m ℓ.1 := by
  have le : (ℓ.1 : ℕ) ≤ m := Nat.le_of_mem_primeFactors (Finset.mem_subtype.1 ℓ.2)
  have one : 1 < (ℓ.1 : ℕ) := ℓ.1.2.one_lt
  exact div_pos (Real.log_pos (by exact_mod_cast one)) (Real.log_pos (by exact_mod_cast one.trans_le le))

theorem submoduleEqOne {m : ℕ} (hm : 2 ≤ m) : ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 * m.factorization ℓ.1 = 1 := by
  have pos : 0 < Real.log m := Real.log_pos (by exact_mod_cast hm)
  have e := Finset.sum_subtype_of_mem (s := m.primeFactors) (fun p : ℕ => Real.log p / Real.log m * m.factorization p)
    (p := Nat.Prime) fun p hp => Nat.prime_of_mem_primeFactors hp
  refine (Finset.sum_coe_sort (valueEqZero_7 m) fun ℓ => submoduleInProof_112 m ℓ * m.factorization ℓ).trans (e.trans ?_)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [div_eq_one_iff_eq pos.ne', Real.log_nat_eq_sum_factorization]
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

def evalIff {m : ℕ} (ℓ : valueEqZero_7 m) : {c : ℝ // 0 < c} :=
  ⟨√(submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1), Real.sqrt_pos.2 (div_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ))⟩

variable (A : ArithmeticGaussianGeometry)
abbrev IntegralIdentityPrimesCarrier (ℓ : Nat.Primes) : Type := {n ∈ (A.pl ℓ).B | (A.pl ℓ).integralIdentity n = 0}
instance (ℓ : Nat.Primes) : IsCompleteCAT0 (IntegralIdentityPrimesCarrier A ℓ) := (A.pl ℓ).integralIdentityIdentity_5.iccHaveI
def PiLpEvalIffCarrier (m : ℕ) : Type := PiLp 2 fun ℓ : valueEqZero_7 m => metricSpaceDist (evalIff ℓ) (IntegralIdentityPrimesCarrier A ℓ.1)
instance (m : ℕ) : MetricSpace (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (MetricSpace (PiLp 2 fun ℓ : valueEqZero_7 m => metricSpaceDist (evalIff ℓ) (IntegralIdentityPrimesCarrier A ℓ.1)))
instance (m : ℕ) : IsCompleteCAT0 (PiLpEvalIffCarrier A m) :=
  inferInstanceAs (IsCompleteCAT0 (PiLp 2 fun ℓ : valueEqZero_7 m => metricSpaceDist (evalIff ℓ) (IntegralIdentityPrimesCarrier A ℓ.1)))

namespace PiLpEvalIffCarrier
variable {A} {m : ℕ}
def coordImpl (p : PiLpEvalIffCarrier A m) (ℓ : valueEqZero_7 m) : A.X ℓ.1 := (show IntegralIdentityPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).1
theorem integralIdentityEqZero_4 (p : PiLpEvalIffCarrier A m) (ℓ : valueEqZero_7 m) : (A.pl ℓ.1).integralIdentity (p.coordImpl ℓ) = 0 :=
  (show IntegralIdentityPrimesCarrier A ℓ.1 from WithLp.ofLp p ℓ).2.2
theorem nMemIntegralIdentity {ℓ : Nat.Primes} {n : A.X ℓ} (h : (A.pl ℓ).integralIdentity n = 0) :
    n ∈ {n ∈ (A.pl ℓ).B | (A.pl ℓ).integralIdentity n = 0} := ⟨A.B_pl_eq_univ ℓ ▸ Set.mem_univ n, h⟩
def mk (n : ∀ ℓ : valueEqZero_7 m, A.X ℓ.1) (h : ∀ ℓ, (A.pl ℓ.1).integralIdentity (n ℓ) = 0) : PiLpEvalIffCarrier A m :=
  WithLp.toLp 2 fun ℓ => (⟨n ℓ, nMemIntegralIdentity (h ℓ)⟩ : IntegralIdentityPrimesCarrier A ℓ.1)
@[simp] theorem coordIdentity_15 (n : ∀ ℓ : valueEqZero_7 m, A.X ℓ.1) (h) (ℓ : valueEqZero_7 m) : (mk n h).coordImpl ℓ = n ℓ := rfl
theorem ext {p q : PiLpEvalIffCarrier A m} (h : ∀ ℓ, p.coordImpl ℓ = q.coordImpl ℓ) : p = q := PiLp.ext fun ℓ => Subtype.ext (h ℓ)

theorem distEqSubmodule (p q : PiLpEvalIffCarrier A m) :
    dist p q ^ 2 = ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1 * dist (p.coordImpl ℓ) (q.coordImpl ℓ) ^ 2 := by
  have e : dist p q = _ := PiLp.dist_eq_sum (p := 2) (by norm_num) p q
  rw [e, ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Real.rpow_two, ← Real.sq_sqrt (div_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ)).le, ← mul_pow]
  rfl

theorem coordIdentity_13 (p q : PiLpEvalIffCarrier A m) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) (ℓ : valueEqZero_7 m) :
    (IsCompleteCAT0.geodesicPoint p q t).coordImpl ℓ = IsCompleteCAT0.geodesicPoint (p.coordImpl ℓ) (q.coordImpl ℓ) t :=
  (congrArg Subtype.val ((IsCompleteCAT0.ofLpIdentity p q ht ℓ).trans 
    (IsCompleteCAT0.pIdentityDist (evalIff ℓ) (X := IntegralIdentityPrimesCarrier A ℓ.1) _ _ ht))).trans
    ((A.pl ℓ.1).integralIdentityIdentity_5.haveIInProof _ _ ht)

theorem distLeLam_2 (hm : 2 ≤ m) (p q : PiLpEvalIffCarrier A m) :
    ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 * dist (p.coordImpl ℓ) (q.coordImpl ℓ) ≤ dist p q := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSubmodule, ← one_mul (∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1 * _), ← submoduleEqOne hm]
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun ℓ _ => (mul_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ)).le)
    (fun ℓ _ => mul_nonneg (div_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ)).le (sq_nonneg _)) fun ℓ _ => le_of_eq ?_
  field_simp [(factorizationStrictBound ℓ).ne']

def valuationStrictBound (g : subgroupEquiv) (p : PiLpEvalIffCarrier A m) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => g • p.coordImpl ℓ) fun ℓ => (A.integralIdentityIdentity_3 ℓ.1 g _).1.trans (p.integralIdentityEqZero_4 ℓ)
theorem nIdentity_2 (p : PiLpEvalIffCarrier A m) : valuationStrictBound 1 p = p := ext fun ℓ => one_smul _ (p.coordImpl ℓ)
theorem mulIdentity_18 (g h : subgroupEquiv) (p : PiLpEvalIffCarrier A m) : valuationStrictBound (g * h) p = valuationStrictBound g (valuationStrictBound h p) := ext fun ℓ => mul_smul g h (p.coordImpl ℓ)
instance : MulAction subgroupEquiv (PiLpEvalIffCarrier A m) where
  smul := valuationStrictBound
  one_smul := nIdentity_2
  mul_smul := mulIdentity_18
@[simp] theorem coordIdentity_2 (g : subgroupEquiv) (p : PiLpEvalIffCarrier A m) (ℓ : valueEqZero_7 m) : (g • p).coordImpl ℓ = g • p.coordImpl ℓ := rfl
theorem isometryGt_2 (g : subgroupEquiv) : Isometry fun p : PiLpEvalIffCarrier A m => g • p := Isometry.of_dist_eq fun p q => by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distEqSubmodule, distEqSubmodule]
  simp only [coordIdentity_2, dist_smul]
instance : IsIsometricSMul subgroupEquiv (PiLpEvalIffCarrier A m) := ⟨isometryGt_2⟩
def algebraMapIdentity : PiLpEvalIffCarrier A m := mk (fun _ => L2Point.o) fun ℓ => (A.pl ℓ.1).integralIdentityEqZero
theorem factorizationSubmoduleEq (g : subgroupEquiv) : g • (algebraMapIdentity : PiLpEvalIffCarrier A m) = algebraMapIdentity := ext fun ℓ => (A.integralIdentityIdentity_3 ℓ.1 g L2Point.o).2
def isUnitIffEval (y : A.M.F) : PiLpEvalIffCarrier A m :=
  mk (fun ℓ => (A.pl ℓ.1).isUnitIffEval ((m.factorization ℓ.1 : ℝ≥0) • y)) fun ℓ => ((A.pl ℓ.1).integralIdentityIdentity _ 0).2.1
def b (y : A.M.F) (p : PiLpEvalIffCarrier A m) : ℝ := ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 * (A.pl ℓ.1).b y (p.coordImpl ℓ)

variable (hm : 2 ≤ m)

private theorem mulIdentity_823 (ℓ : Nat.Primes) (t : ℝ≥0) (y : A.M.F) (n : A.X ℓ) :
    (A.pl ℓ).b (t • y) n = t * (A.pl ℓ).b y n := by
  rw [← (A.pl ℓ).natAbsEqMul t 0, L2Filtration.natAbsEqX]

include hm in
private theorem submoduleEqPow_3 (a : ℝ) :
    ∑ ℓ : valueEqZero_7 m, submoduleInProof_112 m ℓ.1 / m.factorization ℓ.1 * (m.factorization ℓ.1 * a) ^ 2 = a ^ 2 := by
  rw [← one_mul (a ^ 2), ← submoduleEqOne hm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  field_simp [(factorizationStrictBound ℓ).ne']

include hm in
private theorem distBound_26 (y y' : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) (isUnitIffEval y') ≤ dist y y' := by
  refine le_of_sq_le_sq ?_ dist_nonneg
  rw [distEqSubmodule, ← submoduleEqPow_3 hm]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ?_ 2)
    (div_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ)).le
  exact (((A.pl ℓ.1).integralIdentityIdentity _ _).1.trans (L2Filtration.distBound_2 (A.pl ℓ.1).totalRank_eq_one _ _)).trans_eq (RadialMetricAction.distIdentity _ y y')

include hm in
private theorem distIdentity_145 (y : A.M.F) : dist (isUnitIffEval y : PiLpEvalIffCarrier A m) algebraMapIdentity = RadialMetricAction.radius y.shiftByNegFirstMoment := by
  rw [← sq_eq_sq₀ dist_nonneg (RadialMetricAction.valueNonneg _), distEqSubmodule, ← submoduleEqPow_3 hm]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  simp only [isUnitIffEval, algebraMapIdentity, coordIdentity_15, GeometryPlace.distIdentity_5, L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.valuationIdentity_3, NNReal.coe_natCast]

include hm in
private theorem subLeDist_3 (y y' : A.M.F) (p q : PiLpEvalIffCarrier A m) :
    (b y p - b y' p) - (b y q - b y' q) ≤ dist y y' * dist p q := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (distLeLam_2 hm p q) dist_nonneg)
  simp only [b, ← Finset.sum_sub_distrib, ← mul_sub, Finset.mul_sum, mul_left_comm (dist y y')]
  refine Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ?_ (submoduleNonneg _ _)
  exact (le_of_abs_le (((A.pl ℓ.1).integralIdentityIdentity y y').2.2.2.2 _ _ (p.integralIdentityEqZero_4 ℓ) (q.integralIdentityEqZero_4 ℓ))).trans
    (mul_le_mul_of_nonneg_right (L2Filtration.distBound_2 (A.pl ℓ.1).totalRank_eq_one _ _) dist_nonneg)

include hm in
private theorem matrixBound_9 (y z : A.M.F) : RadialMetricAction.conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ b y (isUnitIffEval z : PiLpEvalIffCarrier A m) := by
  rw [← one_mul (RadialMetricAction.conePairing _ _), ← submoduleEqOne hm, Finset.sum_mul]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorizationIdentity_2 := ((A.pl ℓ.1).matrixEqDist y ((m.factorization ℓ.1 : ℝ≥0) • z)).1
  rw [L2Filtration.eqOrNeFieldSimpEq, RadialMetricAction.matrixIdentity_2, NNReal.coe_natCast] at hFactorizationIdentity_2
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hFactorizationIdentity_2 (submoduleNonneg _ _)

include hm in
private theorem distBound_124 (y : A.M.F) (p : PiLpEvalIffCarrier A m) :
    dist p (isUnitIffEval y) ^ 2 ≤ dist p algebraMapIdentity ^ 2 + RadialMetricAction.radius y ^ 2 - 2 * b y p := by
  rw [distEqSubmodule, distEqSubmodule, ← submoduleEqPow_3 hm (RadialMetricAction.radius y), b, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun ℓ _ => ?_
  have hFactorizationIdentity_2 := ((A.pl ℓ.1).matrixEqDist ((m.factorization ℓ.1 : ℝ≥0) • y) 0).2 _ (p.integralIdentityEqZero_4 ℓ)
  have isMaximalIffAlgebraMap := pow_le_pow_left₀ (RadialMetricAction.valueNonneg _)
    (L2Filtration.rBound_2 (A.pl ℓ.1).totalRank_eq_one ((m.factorization ℓ.1 : ℝ≥0) • y)) 2
  rw [mulIdentity_823, NNReal.coe_natCast] at hFactorizationIdentity_2
  rw [RadialMetricAction.valuationIdentity_3, NNReal.coe_natCast] at isMaximalIffAlgebraMap
  refine (mul_le_mul_of_nonneg_left (hFactorizationIdentity_2.trans (sub_le_sub_right (add_le_add_right isMaximalIffAlgebraMap _) _))
    (div_pos (submodulePos_2 ℓ) (factorizationStrictBound ℓ)).le).trans_eq ?_
  simp only [algebraMapIdentity, coordIdentity_15]
  field_simp [(factorizationStrictBound ℓ).ne']

private theorem placeEq (g : subgroupEquiv) (y : A.M.F) : (isUnitIffEval (g • y) : PiLpEvalIffCarrier A m) = g • isUnitIffEval y := ext fun ℓ => by
  refine Eq.trans ?_ (A.placeEq ℓ.1 g ((m.factorization ℓ.1 : ℝ≥0) • y) 0 L2Point.o).1
  rw [GaussianGeometry.subgroupEquivNatAbsEq]
  rfl

private theorem distSubZero (y : A.M.F) : IsCompleteCAT0.IsGeodesicallyConcave (b y : PiLpEvalIffCarrier A m → ℝ) := fun p q t ht => by
  simp only [b, Finset.mul_sum, ← Finset.sum_add_distrib, coordIdentity_13 _ _ ht, mul_left_comm _ (submoduleInProof_112 m _), ← mul_add]
  exact Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left ((A.pl ℓ.1).distSubZero y _ _ t ht) (submoduleNonneg _ _)

private theorem valueEqZero_54 (y : A.M.F) : b y (algebraMapIdentity : PiLpEvalIffCarrier A m) = 0 :=
  Finset.sum_eq_zero fun ℓ _ => mul_eq_zero_of_right _ ((A.pl ℓ.1).valueEqZero_16 y)

private theorem natAbsEqMul (t : ℝ≥0) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (t • y) p = t * b y p := by
  simp only [b, mulIdentity_823, Finset.mul_sum, mul_left_comm]

private theorem sumCongrEq (g : subgroupEquiv) (y : A.M.F) (p : PiLpEvalIffCarrier A m) : b (g • y) (g • p) = b y p :=
  Finset.sum_congr rfl fun ℓ _ => congrArg _ (A.placeEq ℓ.1 g 0 y _).2
end PiLpEvalIffCarrier

def dataAt (m : ℕ) : MetricSpaceCountablePolynomialDep A :=
  { P := PiLpEvalIffCarrier A m, o := .algebraMapIdentity, hOIdentity := PiLpEvalIffCarrier.factorizationSubmoduleEq, ν := PiLpEvalIffCarrier.isUnitIffEval, b := PiLpEvalIffCarrier.b }

theorem dataAt_2 {m : ℕ} (hm : 2 ≤ m) : (dataAt A m).ModelCondition where
  subgroupEquiv_5 := PiLpEvalIffCarrier.placeEq
  hDistBound := PiLpEvalIffCarrier.distBound_26 hm
  hDistIdentity_3 := PiLpEvalIffCarrier.distIdentity_145 hm
  distSubZero := PiLpEvalIffCarrier.distSubZero
  valueEqZero_54 := PiLpEvalIffCarrier.valueEqZero_54 (A := A) (m := m)
  natAbsEqMul := PiLpEvalIffCarrier.natAbsEqMul
  subgroupEquiv_6 := PiLpEvalIffCarrier.sumCongrEq
  subLeDist_3 := PiLpEvalIffCarrier.subLeDist_3 hm
  matrixBound_9 := PiLpEvalIffCarrier.matrixBound_9 hm
  hDistBound_4 := PiLpEvalIffCarrier.distBound_124 hm

end ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
