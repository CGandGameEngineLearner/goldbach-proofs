import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.StepConditionEvalIdentityLipschitz
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.LipschitzStepBounds.Shift
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.Const
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.MeasureLeScalarColumnImage
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MidLeDist

open scoped NNReal
noncomputable section
namespace ExplicitBounds.PrimesStepTheory
open ArithmeticProofFramework ArithmeticProofFramework.ArithmeticGaussianGeometry RadialMetricAction

private theorem iocIdentity_7 (f : ℤ → ℝ) {m n k : ℤ} (hmn : m ≤ n) (hnk : n ≤ k) :
    ∑ i ∈ Finset.Ioc m k, f i = ∑ i ∈ Finset.Ioc m n, f i + ∑ i ∈ Finset.Ioc n k, f i := by
  rw [← Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),
    Finset.Ioc_union_Ioc_eq_Ioc hmn hnk]

private theorem iocIdentity_8 (f : ℤ → ℝ) (m n c : ℤ) :
    ∑ i ∈ Finset.Ioc m n, f (i + c) = ∑ j ∈ Finset.Ioc (m + c) (n + c), f j := by
  rw [← Finset.map_add_right_Ioc, Finset.sum_map]
  rfl

private theorem stepIdentity_31 {A : ArithmeticGaussianGeometry} (y : A.M.F) (a i : ℤ) (L : ℕ) :
    (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step (i : ℝ) =
      if i ≤ a then y.step (i : ℝ) else y.step ((i + L : ℤ) : ℝ) := by
  rw [Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10]
  simp only [Int.cast_le, NNReal.coe_natCast, Int.cast_add, Int.cast_natCast]

private theorem stepIdentity_58 {A : ArithmeticGaussianGeometry} {y : A.M.F} {R : ℕ}
    (hy : BinaryForms.IsIntegerStepWithin y R) (a : ℤ) (L : ℕ) (χ : A.M.Sub Unit → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) :
    ∫ c, χ (y.step c) = (∫ c, χ ((Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y).step c)) +
      ∑ i ∈ Finset.Ioc a (a + L), χ (y.step (i : ℝ)) := by
  set z := Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y
  set N := R + L + a.natAbs
  have hN : (N : ℤ) = R + L + |a| := by simp only [N, Nat.cast_add, Int.natCast_natAbs]
  have ha := abs_nonneg a
  have halImpl := neg_abs_le a
  have hau := le_abs_self a
  rw [(hy.lamInProof_2 (by omega : R ≤ N)).stepEqIoc χ h₀ h₁,
    ((Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10 a L hy).lamInProof_2 (by omega : R + L ≤ N)).stepEqIoc χ h₀ h₁, hN]
  set M : ℤ := R + L + |a|
  have high : ∑ j ∈ Finset.Ioc M (M + L), χ (y.step (j : ℝ)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have hj : (R : ℝ) < j := by exact_mod_cast (show (R : ℤ) < j by grind)
      rw [hy.existsComputableEffectiveCase.high _ hj, h₀]
  have below : ∑ i ∈ Finset.Ioc (-M) a, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc (-M) a, χ (y.step (i : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by simp [z, stepIdentity_31, (Finset.mem_Ioc.1 hi).2]
  have above : ∑ i ∈ Finset.Ioc a M, χ (z.step (i : ℝ)) =
      ∑ i ∈ Finset.Ioc a M, χ (y.step ((i + (L : ℤ) : ℤ) : ℝ)) :=
    Finset.sum_congr rfl fun i hi => by
      simp [z, stepIdentity_31, not_le.2 (Finset.mem_Ioc.1 hi).1]
  have := iocIdentity_8 (fun j => χ (y.step (j : ℝ))) a M L
  have := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  have := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) (by omega : a ≤ a + L)
    (by omega : a + L ≤ M)
  have := iocIdentity_7 (fun i => χ (y.step (i : ℝ))) (by omega : a + L ≤ M)
    (by omega : M ≤ M + L)
  have := iocIdentity_7 (fun i => χ (z.step (i : ℝ))) (by omega : -M ≤ a) (by omega : a ≤ M)
  linarith

private theorem constIdentity_7 {A : ArithmeticGaussianGeometry} (a c : ℝ) (k : ℝ≥0) :
    Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 a k (L2Filtration.const c : A.M.F) = L2Filtration.const (max (min c a) (c - k)) := by
  ext1
  funext t
  simp only [Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10, L2Filtration.constEqBot]
  have hk : (0 : ℝ) ≤ k := k.coe_nonneg
  split_ifs <;> grind

theorem stepIdentityDeg : PrimesIntegralIdentityCondition_8 := by
  intro A d q n y R L a hn hfin hlab hL
  have hStepIdentityIdentity := stepIdentity_58 hlab a L d.deg d.degEqZero d.degEqZero_2
  have fEqSum := stepIdentity_58 hlab a L (fun S => A.grpOverPrimes q S n)
    (subEqZero_5 q n) (subEqZero_4 q hn)
  set z := Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) y
  have hz : A.IsFiniteStepGenerated z := hfin.subBound_6 Ultralimits.AddMonoidAlgebraCondition.stepCondition_5
  have hm : ArithmeticProofFramework.totalRank (A.M.Sub Unit) = 1 := A.mass
  have logPos : ∑ i ∈ Finset.Ioc a (a + L), d.deg (y.step (i : ℝ)) ≤ 0 :=
    Finset.sum_nonpos fun i _ => d.nonpos _ (hfin.2 _)
  refine ⟨hz, Ultralimits.AddMonoidAlgebraCondition.supportMonomial_10 a L hlab, ?_, ?_, fun P => ?_, ?_⟩
  · simp only [ArakelovDegree.D]
    linarith
  · have center : dist y (L2Filtration.const (L2Filtration.firstMoment y)) = radius y.shiftByNegFirstMoment := by
      have e := L2Filtration.distEqPow_3 hm y (L2Filtration.firstMoment y)
      rw [sub_self, zero_pow two_ne_zero, add_zero] at e
      exact (pow_left_inj₀ dist_nonneg (valueNonneg _) two_ne_zero).1 e
    calc radius z.shiftByNegFirstMoment
        ≤ dist z (L2Filtration.const (max (min (L2Filtration.firstMoment y) (a : ℝ)) (L2Filtration.firstMoment y - (L : ℝ≥0)))) :=
          L2Filtration.distBound_72 hm _ _
      _ = dist z (Ultralimits.AddMonoidAlgebraCondition.sumMemSubmodule_2 (a : ℝ) (L : ℝ≥0) (L2Filtration.const (L2Filtration.firstMoment y) : A.M.F)) := by
          rw [constIdentity_7]
      _ ≤ dist y (L2Filtration.const (L2Filtration.firstMoment y)) := Ultralimits.AddMonoidAlgebraCondition.distBound_62 _ _
      _ = radius y.shiftByNegFirstMoment := center
  · ext1
    funext c
    rw [ArithmeticGaussianGeometry.resEqRed, Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10, Ultralimits.AddMonoidAlgebraCondition.stepIdentity_10]
    split_ifs <;> rfl
  · obtain ⟨c, hc, powMemO⟩ := (Finset.Ioc a (a + L)).exists_max_image
      (fun j : ℤ => degLog d q n (y.step (j : ℝ))) ⟨a + L, by simp [hL]⟩
    refine ⟨c, (Finset.mem_Ioc.1 hc).1, (Finset.mem_Ioc.1 hc).2, ?_⟩
    have total := Finset.sum_le_card_nsmul _ _ _ powMemO
    rw [Int.card_Ioc, add_sub_cancel_left, Int.toNat_natCast, nsmul_eq_mul] at total
    simp only [degLog, Finset.sum_add_distrib, ← Finset.mul_sum] at total
    simp only [logInProof_34, degLog, ArakelovDegree.D]
    rw [stepIdentity_5 q hz.1 hn, stepIdentity_5 q hfin.1 hn, fEqSum, mul_add]
    linarith

end ExplicitBounds.PrimesStepTheory
