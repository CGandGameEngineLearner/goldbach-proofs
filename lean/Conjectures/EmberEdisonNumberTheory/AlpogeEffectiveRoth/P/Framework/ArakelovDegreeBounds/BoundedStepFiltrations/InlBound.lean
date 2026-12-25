module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.UnivFilterCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
namespace ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
open RadialMetricAction

variable {L : Type*} [CompleteRankLattice L] {x z : L2Filtration L} {R ϑ : ℝ} {r : ℕ}

theorem negNonposTransLt (hR : 0 ≤ R) : StepCondition (0 : L2Filtration L) R :=
  ⟨L2Filtration.constEqTop_2 (neg_nonpos.2 hR), fun _ ha => L2Filtration.constEqBot_3 (hR.trans_lt ha)⟩

theorem rBound_6 (hL : totalRank L = 1) (hR : 0 ≤ R) (hx : StepCondition x R) : radius x ≤ R := by
  have := L2Filtration.powBoundInProof_60 hx.1 hx.2
  rw [hL, mul_one] at this
  exact (abs_le_of_sq_le_sq' this hR).2

theorem oneBound_3 (hL : totalRank L = 1) (S : L) : radius (L2Filtration.ofLatticeElement S) ≤ 1 := by
  have := L2Filtration.leTopOrdNonnegLe S
  rw [hL, ← L2Filtration.powIdentity_5, ← one_pow 2] at this
  exact (abs_le_of_sq_le_sq' this zero_le_one).2

theorem mulLeOfLeOneLeftOneBoundLe (hL : totalRank L = 1) (S : L) (x : L2Filtration L) : |conePairing (L2Filtration.ofLatticeElement S) x| ≤ radius x :=
  (matrixLeMul _ _).trans (mul_le_of_le_one_left (valueNonneg x) (oneBound_3 hL S))

theorem rBound_5 (hL : totalRank L = 1) (x : L2Filtration L) : |x.firstMoment| ≤ radius x := by
  simpa [L2Filtration.topEqConst, L2Filtration.matrixEqMul] using mulLeOfLeOneLeftOneBoundLe hL ⊤ x

theorem stepIdentity_18 (hValuePos_4 : 0 < ϑ) (hz : StepStepConditionCondition z ϑ (r * ϑ)) (u : L2Filtration L) :
    conePairing z u = -(r * ϑ) * u.firstMoment + ϑ * ∑ v : Fin (2 * r), conePairing (L2Filtration.ofLatticeElement (z.step (((v : ℕ) + 1 - r) * ϑ))) u := by
  have measurableSetLeVolume := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := 2 * r)
    (a := fun k : ℕ => ((k : ℝ) - r) * ϑ) fun k _ => L2Filtration.intervalIntegrableGtMatrix z u _ _
  have iteratedPreimage : ∀ k : ℕ, ∫ a in ((k : ℝ) - r) * ϑ..(((k + 1 : ℕ) : ℝ) - r) * ϑ, conePairing (L2Filtration.ofLatticeElement (z.step a)) u =
      ϑ * conePairing (L2Filtration.ofLatticeElement (z.step (((k : ℝ) + 1 - r) * ϑ))) u := fun k => by
    have le : ((k : ℝ) - r) * ϑ ≤ (((k + 1 : ℕ) : ℝ) - r) * ϑ := by push_cast; nlinarith
    rw [intervalIntegral.integral_congr_ae (g := fun _ => conePairing (L2Filtration.ofLatticeElement (z.step (((k : ℝ) + 1 - r) * ϑ))) u)
      (ae_of_all _ fun a ha => ?_), intervalIntegral.integral_const, smul_eq_mul]
    · push_cast; ring
    rw [Set.uIoc_of_le le] at ha
    have ceil : ⌈a / ϑ⌉ = (k : ℤ) + 1 - r := by
      rw [Int.ceil_eq_iff, lt_div_iff₀ hValuePos_4, div_le_iff₀ hValuePos_4]
      push_cast at ha ⊢
      exact ⟨by linarith [ha.1], ha.2⟩
    rw [hz.1 a, ceil, mul_comm]
    push_cast
    rfl
  rw [L2Filtration.matrixIdentity_60 (by positivity) hz.2.1 hz.2.2, Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k : ℕ => ϑ * conePairing (L2Filtration.ofLatticeElement (z.step (((k : ℝ) + 1 - r) * ϑ))) u),
    ← Finset.sum_congr rfl fun k _ => iteratedPreimage k, measurableSetLeVolume]
  congr 2 <;> push_cast <;> ring

theorem inlBound_4 (hValuePos_4 : 0 < ϑ) (hz : StepCondition z R) (hr : R ≤ r * ϑ) : StepStepConditionCondition (z.discretize ϑ 0 hValuePos_4) ϑ (r * ϑ) := by
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · simp [mul_div_cancel_left₀ _ hValuePos_4.ne']
  · have : -(r * ϑ) / ϑ = ((-r : ℤ) : ℝ) := by push_cast; field_simp
    rw [L2Filtration.inlBoundEqStep, sub_zero, this, Int.ceil_intCast, eq_top_iff, ← hz.1]
    exact z.anti (by push_cast; linarith)
  · refine hz.2 _ ?_
    have := Int.le_ceil (a / ϑ)
    rw [div_le_iff₀ hValuePos_4] at this
    rw [sub_zero]
    linarith

end ArithmeticProofFramework.ResidueGeometry.ExpectSumCommExpectConstTheory
