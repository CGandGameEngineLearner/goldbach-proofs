module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.RepFactorization
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.OfApply
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.Ultralimits.LamIdentity

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
open TransIsBigOCeilLtAddOneTheory

structure MetricSpaceCountablePolynomialDep (A : ArithmeticGaussianGeometry) : Type 1 where
  P : Type
  [endInProof_4 : MetricSpace P]
  [countablePolynomial : IsCompleteCAT0 P]
  [depInProof_5 : MulAction subgroupEquiv P]
  [hEvalDistinctEqPull : IsIsometricSMul subgroupEquiv P]
  o : P
  hOIdentity : ∀ g : subgroupEquiv, g • o = o
  ν : A.M.F → P
  b : A.M.F → P → ℝ
attribute [instance] MetricSpaceCountablePolynomialDep.endInProof_4 MetricSpaceCountablePolynomialDep.countablePolynomial MetricSpaceCountablePolynomialDep.depInProof_5 MetricSpaceCountablePolynomialDep.hEvalDistinctEqPull

structure MetricSpaceCountablePolynomialDep.ModelCondition {A : ArithmeticGaussianGeometry} (T : MetricSpaceCountablePolynomialDep A) : Prop where
  subgroupEquiv_5 : ∀ (g : subgroupEquiv) y, T.ν (g • y) = g • T.ν y
  hDistBound : ∀ y y', dist (T.ν y) (T.ν y') ≤ dist y y'
  hDistIdentity_3 : ∀ y, dist (T.ν y) T.o = RadialMetricAction.radius y.shiftByNegFirstMoment
  distSubZero : ∀ y, IsCompleteCAT0.IsGeodesicallyConcave (T.b y)
  valueEqZero_54 : ∀ y, T.b y T.o = 0
  natAbsEqMul : ∀ (t : ℝ≥0) y p, T.b (t • y) p = t * T.b y p
  subgroupEquiv_6 : ∀ (g : subgroupEquiv) y p, T.b (g • y) (g • p) = T.b y p
  subLeDist_3 : ∀ y y' p q, (T.b y p - T.b y' p) - (T.b y q - T.b y' q) ≤ dist y y' * dist p q
  matrixBound_9 : ∀ y z, RadialMetricAction.conePairing y.shiftByNegFirstMoment z.shiftByNegFirstMoment ≤ T.b y (T.ν z)
  hDistBound_4 : ∀ y p, dist p (T.ν y) ^ 2 ≤ dist p T.o ^ 2 + RadialMetricAction.radius y ^ 2 - 2 * T.b y p

namespace MetricSpaceCountablePolynomialDep.ModelCondition
variable {A : ArithmeticGaussianGeometry} {T : MetricSpaceCountablePolynomialDep A} (h : T.ModelCondition)
include h

theorem distEqZeroEq : T.ν 0 = T.o := dist_eq_zero.1 (by rw [h.hDistIdentity_3, L2Filtration.valueEqZero_42, RadialMetricAction.valueEqZero_8])

theorem boundedDegreeMvPolynomial_7 (p : T.P) : T.b 0 p = 0 := by simpa using h.natAbsEqMul 0 0 p

theorem distDistComm (y y' : A.M.F) (p q : T.P) :
    |T.b y p - T.b y' q| ≤ dist y y' * dist p T.o + dist y' 0 * dist p q := by
  have h₁ := h.subLeDist_3 y y' p T.o
  have h₂ := h.subLeDist_3 y' y p T.o
  have h₃ := h.subLeDist_3 y' 0 p q
  have h₄ := h.subLeDist_3 y' 0 q p
  simp only [h.valueEqZero_54, h.boundedDegreeMvPolynomial_7] at h₁ h₂ h₃ h₄
  rw [dist_comm y'] at h₂
  rw [dist_comm q] at h₄
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem distBound_13 (y : A.M.F) (p : T.P) : |T.b y p| ≤ dist y 0 * dist p T.o := by
  simpa [h.boundedDegreeMvPolynomial_7] using h.distDistComm y 0 p p
end MetricSpaceCountablePolynomialDep.ModelCondition

variable {R : UltrafilterFilterAtTopUniformOnData} (S : IndepCondition R) (T : ℕ → MetricSpaceCountablePolynomialDep S.A)

abbrev lamSubmodule_3 := UltrafilterMetricSpaceBddData R.U (fun _ => S.A.M.F) (fun _ => 0) fun i => 1 / (S.lam i : ℝ)
abbrev submoduleInProof_22 := UltrafilterMetricSpaceBddData R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)
abbrev subfieldInProof_3 := separationQuotientUltrafilter R.U (fun i => (T i).P) (fun i => (T i).o) fun i => 1 / (S.lam i : ℝ)

variable {S T}
theorem submoduleInProof_22.filterLeC_4 (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist (g i • p.val i) (T i).o ≤ C :=
  p.bdd.imp fun _ h => h.mono fun i hi => by rwa [← (T i).hOIdentity (g i), dist_smul]
def submoduleInProof_22.valuationStrictBound (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) : submoduleInProof_22 S T := ⟨fun i => g i • p.val i, p.filterLeC_4 g⟩
def submoduleInProof_22.algebraMapIdentity : submoduleInProof_22 S T := ⟨fun i => (T i).o, 0, .of_forall fun _ => by rw [dist_self, mul_zero]⟩

theorem subfieldIdentity_25 (g : ProjectiveVarietiesImpl) : ∃ F : subfieldInProof_3 S T → subfieldInProof_3 S T, ∀ p : submoduleInProof_22 S T, F (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valuationStrictBound g) :=
  (separationQuotientUltrafilter.injectiveEqIsPushout (fun i p => g i • p) 1 (fun i => (isometry_smul _ (g i)).lipschitzWith) (submoduleInProof_22.algebraMapIdentity.filterLeC_4 g)).imp
    fun _ h p => h.2 p _ fun _ => rfl
def subfieldInProof_8 (g : ProjectiveVarietiesImpl) : subfieldInProof_3 S T → subfieldInProof_3 S T := (subfieldIdentity_25 g).choose
theorem subfieldIdentity_18 (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) : subfieldInProof_8 g (separationQuotientUltrafilter.mk p) = separationQuotientUltrafilter.mk (p.valuationStrictBound g) := (subfieldIdentity_25 g).choose_spec p
theorem subfieldEqP (p : subfieldInProof_3 S T) : subfieldInProof_8 1 p = p := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  exact (subfieldIdentity_18 1 p).trans (separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => one_smul _ (p.val i)))
theorem subfieldIdentity_28 (g h : ProjectiveVarietiesImpl) (p : subfieldInProof_3 S T) : subfieldInProof_8 (g * h) p = subfieldInProof_8 g (subfieldInProof_8 h p) := by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  rw [subfieldIdentity_18, subfieldIdentity_18, subfieldIdentity_18]
  exact separationQuotientUltrafilter.mk_congrImpl (.of_forall fun i => mul_smul (g i) (h i) (p.val i))
theorem isometrySubfield (g : ProjectiveVarietiesImpl) : Isometry (subfieldInProof_8 g : subfieldInProof_3 S T → subfieldInProof_3 S T) := Isometry.of_dist_eq fun p q => by
  obtain ⟨p, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 p
  obtain ⟨q, rfl⟩ := separationQuotientUltrafilter.surjectiveInProof_2 q
  rw [subfieldIdentity_18, subfieldIdentity_18, separationQuotientUltrafilter.distIdentity_35, separationQuotientUltrafilter.distIdentity_35]
  simp only [submoduleInProof_22.valuationStrictBound, dist_smul]
instance : MulAction ProjectiveVarietiesImpl (subfieldInProof_3 S T) where
  smul := subfieldInProof_8
  one_smul := subfieldEqP
  mul_smul := subfieldIdentity_28
instance : IsIsometricSMul ProjectiveVarietiesImpl (subfieldInProof_3 S T) := ⟨isometrySubfield⟩
theorem subfieldIdentityEq (g : ProjectiveVarietiesImpl) (p : submoduleInProof_22 S T) : g • separationQuotientUltrafilter.mk p = separationQuotientUltrafilter.mk (p.valuationStrictBound g) := subfieldIdentity_18 g p

def lamInProof_26 (x : S.filterInProof_6) (p : subfieldInProof_3 S T) : ℝ := ultralimit R.U fun i =>
  (T i).b ((separationQuotientUltrafilter.surjectiveInProof_2 x).choose.val i) ((separationQuotientUltrafilter.surjectiveInProof_2 p).choose.val i) / (S.lam i : ℝ) ^ 2

private theorem lamBound_68 {a b c : ℝ} (i : ℕ) (h : a ≤ b * c) :
    a / (S.lam i : ℝ) ^ 2 ≤ |1 / (S.lam i : ℝ)| * b * (|1 / (S.lam i : ℝ)| * c) := by
  rw [lamIdentity_14, lamIdentity_14, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right h (sq_nonneg _)

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).ModelCondition)
include H

theorem subfieldIdentity_4 : ∃ F : S.filterInProof_6 → subfieldInProof_3 S T, LipschitzWith 1 F ∧
    (∀ y : lamSubmodule_3 S, ∃ p : submoduleInProof_22 S T, ∀ i, p.val i = (T i).ν (y.val i)) ∧
    ∀ (y : lamSubmodule_3 S) (p : submoduleInProof_22 S T), (∀ᶠ i in (R.U : Filter ℕ), p.val i = (T i).ν (y.val i)) →
      F (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk p :=
  separationQuotientUltrafilter.lipschitzWithIdentity (fun i => (T i).ν) 1
    (H.mono fun i hi a b => by
      rw [NNReal.coe_one, one_mul]
      exact mul_le_mul_of_nonneg_left (hi.hDistBound a b) (abs_nonneg _))
    ⟨0, H.mono fun i hi => by rw [hi.distEqZeroEq, dist_self, mul_zero]⟩
def subfieldInProof_6 : S.filterInProof_6 → subfieldInProof_3 S T := (subfieldIdentity_4 H).choose
theorem filterLeC_6 (y : lamSubmodule_3 S) :
    ∃ C, ∀ᶠ i in (R.U : Filter ℕ), |1 / (S.lam i : ℝ)| * dist ((T i).ν (y.val i)) (T i).o ≤ C := by
  obtain ⟨p, hp⟩ := (subfieldIdentity_4 H).choose_spec.2.1 y
  simpa only [hp] using p.bdd
def submoduleInProof_208 (y : lamSubmodule_3 S) : submoduleInProof_22 S T := ⟨fun i => (T i).ν (y.val i), filterLeC_6 H y⟩
theorem subfieldEqSubmodule (y : lamSubmodule_3 S) : subfieldInProof_6 H (separationQuotientUltrafilter.mk y) = separationQuotientUltrafilter.mk (submoduleInProof_208 H y) :=
  (subfieldIdentity_4 H).choose_spec.2.2 y _ (.of_forall fun _ => rfl)
theorem subfieldEqSubmodule_2 : subfieldInProof_6 H 0 = separationQuotientUltrafilter.mk submoduleInProof_22.algebraMapIdentity :=
  (subfieldIdentity_4 H).choose_spec.2.2 _ _ (H.mono fun _ hi => hi.distEqZeroEq.symm)

theorem tendstoGtLam_12 (y : lamSubmodule_3 S) (q : submoduleInProof_22 S T) : Tendsto (fun i => (T i).b (y.val i) (q.val i) / (S.lam i : ℝ) ^ 2)
    (R.U : Filter ℕ) (𝓝 (lamInProof_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
  set y' := (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk y)).choose
  set q' := (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk q)).choose
  have eyImpl : separationQuotientUltrafilter.mk y' = separationQuotientUltrafilter.mk y := (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk y)).choose_spec
  have eq : separationQuotientUltrafilter.mk q' = separationQuotientUltrafilter.mk q := (separationQuotientUltrafilter.surjectiveInProof_2 (separationQuotientUltrafilter.mk q)).choose_spec
  obtain ⟨C, hC⟩ := y'.bdd
  obtain ⟨D, hD⟩ := q'.bdd
  have lim : Tendsto (fun i => (T i).b (y'.val i) (q'.val i) / (S.lam i : ℝ) ^ 2)
      (R.U : Filter ℕ) (𝓝 (lamInProof_26 (separationQuotientUltrafilter.mk y) (separationQuotientUltrafilter.mk q))) := by
    refine tendstoTendstoGt R.U (C := C * D) ?_
    filter_upwards [H, hC, hD] with i hi h₁ h₂
    rw [abs_div, abs_sq]
    exact (lamBound_68 i (hi.distBound_13 _ _)).trans
      (mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁))
  have small := ((separationQuotientUltrafilter.mk_eq_mkImpl.1 eyImpl).mul (separationQuotientUltrafilter.tendstoGtDist q' submoduleInProof_22.algebraMapIdentity)).add
    ((separationQuotientUltrafilter.tendstoGtLam y).mul (separationQuotientUltrafilter.mk_eq_mkImpl.1 eq))
  rw [zero_mul, mul_zero, add_zero] at small
  refine lim.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) (H.mono fun i hi => ?_) small)
  rw [Real.dist_eq, ← sub_div, abs_div, abs_sq]
  refine (div_le_div_of_nonneg_right (hi.distDistComm _ _ _ _) (sq_nonneg _)).trans ?_
  rw [add_div]
  exact add_le_add (lamBound_68 i le_rfl) (lamBound_68 i le_rfl)

def subfieldLam : S.MetricSpaceBotGtMulActionRepData := { B := subfieldInProof_3 S T, ν := fun x => subfieldInProof_6 H x.1, limUnderAtTop := fun x => lamInProof_26 x.1 }

end ArithmeticProofFramework.Ultralimits.OfDistEqIsIsometricSMulTheory
