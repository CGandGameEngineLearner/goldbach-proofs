module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.MatrixIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisGaussianGeometry.MassAdditivity.FoundationsLemmas
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LowStepFtopDataMono

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace OfLeAddMulInfiniteTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

theorem matrixNeZero_4 (v : OnePoint K) : (toZeroMatrix v).det ≠ 0 := by
  rw [matrixEqOne_2]
  exact one_ne_zero

theorem mulDistinct_5 {v w : OnePoint K} (h : v ≠ w) :
    toZeroMatrix v 0 0 * toZeroMatrix w 0 1 ≠ toZeroMatrix v 0 1 * toZeroMatrix w 0 0 := by
  induction v using OnePoint.rec <;> induction w using OnePoint.rec
  · exact absurd rfl h
  · simp [toZeroMatrix]
  · simp [toZeroMatrix]
  · simpa [toZeroMatrix] using fun e => h (congrArg _ e.symm)

structure OnePointInjInjectiveData (N : Finset (OnePoint K)) (nd : Fin k → OnePoint K) : Prop where
  inj : Function.Injective nd
  mem : ∀ v, v ∈ N ↔ v ∈ Set.range nd

omit [Field K] in
theorem cardGtEquivFin (N : Finset (OnePoint K)) : OnePointInjInjectiveData N fun i : Fin N.card => (N.equivFin.symm i).1 where
  inj := Subtype.val_injective.comp N.equivFin.symm.injective
  mem v := ⟨fun h => ⟨N.equivFin ⟨v, h⟩, by simp⟩, by rintro ⟨i, rfl⟩; exact (N.equivFin.symm i).2⟩

omit [Field K] in
theorem OnePointInjInjectiveData.supportEqHeight {N : Finset (OnePoint K)} {nd : Fin k → OnePoint K} (h : OnePointInjInjectiveData N nd) (F : OnePoint K → ℝ) :
    ∑ v ∈ N, F v = ∑ i, F (nd i) :=
  (Finset.sum_bij (fun i _ => nd i) (fun i _ => (h.mem _).2 ⟨i, rfl⟩) (fun _ _ _ _ e => h.inj e)
    (fun v hvImpl => by simpa using (h.mem v).1 hvImpl) fun _ _ => rfl).symm

def dataInProof {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStepWithin (z v) (R v)) : Data M k where
  g v := toZeroMatrix (nd v)
  det _ := matrixNeZero_4 _
  pairwise_point_ne _ _ h := mulDistinct_5 (inj.ne h)
  z := z
  R := R
  int := int

def matrixInProof_240 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v, 𝔟.isIntegralToSubring (toZeroMatrix (nd v)) (z v) - 𝔟.degree

theorem dataEqMatrix {nd : Fin k → OnePoint K} (inj : Function.Injective nd) (z : Fin k → M.F) (R : Fin k → ℕ)
    (int : ∀ v, IsIntegerStepWithin (z v) (R v)) (𝔟 : SaturatedFamily M) : (dataInProof inj z R int).matrixInProof_240 𝔟 = matrixInProof_240 nd z 𝔟 := by
  simp only [matrixInProof_240, 𝔟.natAbsInlBoundEq (matrixNeZero_4 _) (int _)]
  rfl

def natAbsInlBound (θ : ℝ) (z : M.F) : M.F := (z.shift θ).discretize 1 0 one_pos

theorem stepIdentity_20 (θ : ℝ) (z : M.F) (a : ℝ) : (natAbsInlBound θ z).step a = z.step (⌈a⌉ - θ) := by
  simp [natAbsInlBound]

theorem stepIdentityCeilIntCast {z : M.F} {R : ℝ} (h : z.LowStepFtopData R) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerStepWithin (natAbsInlBound θ z) (⌈R⌉₊ + 1) := by
  refine ⟨fun a => by simp only [stepIdentity_20, Int.ceil_intCast], ?_, ?_⟩ <;> rw [stepIdentity_20]
  · refine h.low _ ?_
    rw [← Int.cast_natCast, ← Int.cast_neg, Int.ceil_intCast]
    push_cast
    linarith [Nat.le_ceil R, hθ.1]
  · refine h.high _ ?_
    have := Int.le_ceil (((⌈R⌉₊ + 1 : ℕ) : ℝ) + 1)
    push_cast at this ⊢
    linarith [Nat.le_ceil R, hθ.2]

theorem intervalIntegrableGtMatrix_2 (𝔟 : SaturatedFamily M) (v : OnePoint K) (z : M.F) :
    IntervalIntegrable (fun θ => 𝔟.isIntegralToSubring (toZeroMatrix v) (natAbsInlBound θ z)) volume 0 1 := by
  refine Monotone.intervalIntegrable fun θ θ' h => 𝔟.stepLeOfTendstoOfTendstoLe (matrixNeZero_4 v) fun a => ?_
  rw [stepIdentity_20, stepIdentity_20]
  exact z.anti (sub_le_sub_left h _)

theorem intervalIntegrableGtMatrix_4 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => ∑ v, 𝔟.isIntegralToSubring (toZeroMatrix (nd v)) (natAbsInlBound θ (z v))) volume 0 1 := by
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum Finset.univ
    fun v _ => intervalIntegrableGtMatrix_2 𝔟 (nd v) (z v)

theorem intervalIntegrableGtMatrix_5 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    IntervalIntegrable (fun θ => matrixInProof_240 nd (fun v => natAbsInlBound θ (z v)) 𝔟) volume 0 1 :=
  (intervalIntegrableGtMatrix_4 nd z 𝔟).sub intervalIntegrable_const

theorem matrixIdentity_775 (nd : Fin k → OnePoint K) (z : Fin k → M.F) (𝔟 : SaturatedFamily M) :
    matrixInProof_240 nd z 𝔟 = ∫ θ in (0 : ℝ)..1, matrixInProof_240 nd (fun v => natAbsInlBound θ (z v)) 𝔟 := by
  simp only [matrixInProof_240]
  rw [intervalIntegral.integral_sub (intervalIntegrableGtMatrix_4 nd z 𝔟) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum fun v _ => intervalIntegrableGtMatrix_2 𝔟 (nd v) (z v)]
  simp only [𝔟.natAbsIdentity_8 (matrixNeZero_4 _) (z _), natAbsInlBound, intervalIntegral.integral_const, sub_zero, one_smul]

variable [Infinite K] {nd : Fin k → OnePoint K} {z : Fin k → M.F} {R : ℝ} {𝔟 limInProof_3 : SaturatedFamily M}

theorem addBound_203 (inj : Function.Injective nd) (hz : ∀ v, (z v).LowStepFtopData R) (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    matrixInProof_240 nd z 𝔟 + matrixInProof_240 nd z limInProof_3 ≤ matrixInProof_240 nd z (𝔟.algebraicIndependentAlgebraic limInProof_3) + matrixInProof_240 nd z (𝔟.degreeOfLeN limInProof_3) := by
  simp only [matrixIdentity_775 nd z,
    ← intervalIntegral.integral_add (intervalIntegrableGtMatrix_5 nd z _) (intervalIntegrableGtMatrix_5 nd z _)]
  refine intervalIntegral.integral_mono_on zero_le_one
    ((intervalIntegrableGtMatrix_5 nd z _).add (intervalIntegrableGtMatrix_5 nd z _))
    ((intervalIntegrableGtMatrix_5 nd z _).add (intervalIntegrableGtMatrix_5 nd z _)) fun θ hθ => ?_
  simpa only [dataEqMatrix] using
    (dataInProof inj _ _ fun v => stepIdentityCeilIntCast (hz v) hθ).addBound_203 h h'

theorem finLeOfTendstoOfTendstoLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (inj : Function.Injective nd) (hz : ∀ v, (z v).LowStepFtopData R)
    (hz' : ∀ v, (d.mapFiltration (z v)).LowStepFtopData R) (h : 𝔟.HasFiniteDegree) :
    matrixInProof_240 nd z 𝔟 ≤ matrixInProof_240 nd (fun v => d.mapFiltration (z v)) (𝔟.valueNonnegPolynomialLe d) := by
  rw [matrixIdentity_775, matrixIdentity_775 nd fun v => d.mapFiltration (z v)]
  refine intervalIntegral.integral_mono_on zero_le_one (intervalIntegrableGtMatrix_5 nd z _)
    (intervalIntegrableGtMatrix_5 nd _ _) fun θ hθ => ?_
  simpa only [dataEqMatrix] using (dataInProof inj _ _ fun v => stepIdentityCeilIntCast (hz v) hθ).finLeOfTendstoOfTendstoLe d
    (dataInProof inj _ _ fun v => stepIdentityCeilIntCast (hz' v) hθ) rfl rfl (fun _ => rfl) h

variable (Λ : Frobenius K)

omit [Infinite K] in
theorem oneIdentity_54 : Λ.Q 0 = 1 := by simp [Frobenius.Q]
omit [Infinite K] in
theorem addEqMul_6 (f : ℕ) : Λ.Q (f + 1) = Λ.q * Λ.Q f := by simp [Frobenius.Q, pow_succ']
omit [Infinite K] in
theorem injectiveInProof_24 (f : ℕ) : Function.Injective (Λ.down f) := Function.LeftInverse.injective (Λ.sIdentity_5 f)

def onePoint (N : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) : ℝ :=
  ∑ v ∈ N, 𝔟.submonoidEndSupportMonomial Λ f v (z v) - 𝔟.degree / Λ.Q f

variable {N : Finset (OnePoint K)} {z : OnePoint K → M.F}

omit [Infinite K] in
theorem OnePointInjInjectiveData.matrixIdentity_690 (hN : OnePointInjInjectiveData N nd) (z : OnePoint K → M.F) (f : ℕ) (𝔟 : SaturatedFamily M) :
    onePoint Λ N z f 𝔟 = matrixInProof_240 (Λ.down f ∘ nd) (fun i => Λ.Q f • z (nd i)) 𝔟 / Λ.Q f := by
  rw [onePoint, matrixInProof_240, hN.supportEqHeight, sub_div, Finset.sum_div]
  rfl

theorem addBound_137 (hz : ∀ v, (z v).LowStepFtopData R) (f : ℕ) (h : 𝔟.HasFiniteDegree) (h' : limInProof_3.HasFiniteDegree) :
    onePoint Λ N z f 𝔟 + onePoint Λ N z f limInProof_3 ≤ onePoint Λ N z f (𝔟.algebraicIndependentAlgebraic limInProof_3) + onePoint Λ N z f (𝔟.degreeOfLeN limInProof_3) := by
  simp only [(cardGtEquivFin N).matrixIdentity_690, ← add_div]
  exact div_le_div_of_nonneg_right (addBound_203 ((injectiveInProof_24 Λ f).comp (cardGtEquivFin N).inj)
    (fun _ => (hz _).smul _) h h') (Λ.Q f).coe_nonneg

omit [Infinite K] in
theorem lowBotIdentity {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') {y : M.F} (h : y.LowStepFtopData R) : (d.mapFiltration y).LowStepFtopData R where
  low a ha := (congrArg (d.app Unit) (h.low a ha)).trans (d.app_top Unit)
  high a ha := (congrArg (d.app Unit) (h.high a ha)).trans (L2Filtration.botIdentity_2 _ (d.rank_app Unit))

theorem matrixIdentityDivLeDivOfNonnegLe {M' : FiniteMassSubmoduleSystem.{0} K} (d : FiniteMassSubmoduleSystem.LaxHom M M') (hz : ∀ v, (z v).LowStepFtopData R) (f : ℕ) (h : 𝔟.HasFiniteDegree) :
    onePoint Λ N z f 𝔟 ≤ onePoint Λ N (fun v => d.mapFiltration (z v)) f (𝔟.valueNonnegPolynomialLe d) := by
  simp only [(cardGtEquivFin N).matrixIdentity_690, FiniteMassSubmoduleSystem.LaxHom.mapFiltration, ← L2Filtration.lipschitzWithMkOneEq]
  exact div_le_div_of_nonneg_right (finLeOfTendstoOfTendstoLe d ((injectiveInProof_24 Λ f).comp (cardGtEquivFin N).inj)
    (fun _ => (hz _).smul _) (fun _ => lowBotIdentity d ((hz _).smul _)) h) (Λ.Q f).coe_nonneg

end OfLeAddMulInfiniteTheory
end BinaryForms
end ArithmeticProofFramework
